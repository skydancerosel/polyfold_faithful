import SFT.Perturbation.DiscFieldChart
import SFT.Perturbation.DiscCombination
import SFT.Perturbation.DiscFieldGerm
import SFT.Building.IndexGlueC1
import SFT.Building.BundleTransitionCore

/-!
# Fields of discs in a chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 12 and Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.7 and Theorem 2.19.

A field of discs gives, for every building of an open set and every free puncture, a class of holomorphic coordinates up to constant factors (`DiscAt`).  In a chart `X` of the space of buildings the discs
of the family `𝓕` at the free punctures `z` are coordinates `h_z` of all glued surfaces.  With respect to these a field `d` is of the form `ζ ↦ ζ exp G(λ, ζ)`, where `G` is smooth and holomorphic in `ζ`
(`IsHolFam`), and `λ = λ((ã, v), ũ)` is a function with finitely many values which satisfies `LevelSmoothOn`; the parameters `v` of the structures are part of `λ`.

* `Reads`: the coordinate `h` of `d` at `[z]` satisfies `h([y]) = k(h_z(y))`; `Reads.isCoord`, `Reads.congr`, `Reads.sameDisc`, `Reads.unique`, `exists_reads`; **`Reads.pull`**: isomorphisms.
* **`HasDiscForm`**: the local form of a field of discs; `HasDiscForm.of_finiteDimensional`.  `HasLevelForm`: the same for functions with values in a vector space.
* `Change.exists_read`: the isomorphisms over a transition, near a free puncture, are `ζ ↦ κ(θ, ζ)`, `κ` an `IsHolFam`, `θ` smooth on every level.
* **`HasDiscForm.change`**, `HasLevelForm.change`: the forms do not depend on the chart.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

/-! ## 1. Germs -/

theorem IsCoord.congr {k k' : ℂ → ℂ} (h : IsCoord k) (he : k' =ᶠ[𝓝 0] k) : IsCoord k' :=
  ⟨h.1.congr he.symm, he.eq_of_nhds.trans h.2.1, by rw [he.deriv_eq]; exact h.2.2⟩

theorem IsCoord.tendsto {k : ℂ → ℂ} (h : IsCoord k) : Tendsto k (𝓝 0) (𝓝 0) := by
  have := h.1.continuousAt.tendsto; rwa [h.2.1] at this

theorem IsCoord.comp {k κ : ℂ → ℂ} (h : IsCoord k) (hκ : IsCoord κ) : IsCoord fun z => k (κ z) := by
  have h1 : AnalyticAt ℂ k (κ 0) := by rw [hκ.2.1]; exact h.1
  refine ⟨h1.comp hκ.1, (congrArg k hκ.2.1).trans h.2.1, ?_⟩
  have h2 : HasDerivAt (fun z => k (κ z)) (deriv k (κ 0) * deriv κ 0) 0 := HasDerivAt.comp (0 : ℂ) h1.differentiableAt.hasDerivAt hκ.1.differentiableAt.hasDerivAt
  rw [h2.deriv, hκ.2.1]; exact mul_ne_zero h.2.2 hκ.2.2

theorem sameDisc_of_eventuallyEq {k k' : ℂ → ℂ} (he : k =ᶠ[𝓝 0] k') : SameDisc k k' := ⟨1, one_ne_zero, he.trans (Eventually.of_forall fun _ => (one_mul _).symm)⟩

/-- The members of an `IsHolFam` with `g_w(0) = 0`, `g_{w₀}'(0) ≠ 0` are coordinates. -/
theorem IsHolFam.eventually_isCoord {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {g : W × ℂ → ℂ} {w₀ : W} (h : IsHolFam g w₀) (h0 : ∀ᶠ w in 𝓝 w₀, g (w, 0) = 0)
    (h1 : deriv (fun z => g (w₀, z)) 0 ≠ 0) : ∀ᶠ w in 𝓝 w₀, IsCoord fun z => g (w, z) := by
  obtain ⟨V, hV, he⟩ := h.exists_log h0 h1
  filter_upwards [hV.analyticAt, eventually_slices he] with w a b
  exact isCoord_mul_exp (a := 1) one_ne_zero a (b.mono fun z hz => hz.trans (one_mul _).symm)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

attribute [local instance] marksFintype

/-! ## 2. Coordinates at the free punctures of the glued surfaces -/

variable (δ) in
/-- A class of coordinates at every point of every building.  Only the free punctures matter. -/
abbrev DiscFam : Type 1 := ∀ (α : Building H 3 (δ.δ 0).δ) (x : α.dom.S), DiscAt α.dom x

/-- The glued surface of the parameter `p`. -/
abbrev surf (X : ChartData δ) (p : X.Sp 0) : NodedSurface := MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)

variable {X X' : ChartData δ}

theorem free_mem_core {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) (p : X.Sp 0) : z ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1) :=
  X.𝓕.𝔅.free_subset_core _ (hz.elim (fun h => Or.inl (Or.inl h)) Or.inr)

theorem free_symm_zero {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) : (X.𝓕.𝔅.free z hz).symm 0 = z := by
  have h := X.𝓕.𝔅.free_hol z hz
  rw [← h.2.1]; exact (X.𝓕.𝔅.free z hz).left_inv h.1

theorem eventually_right_inv {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) : ∀ᶠ w in 𝓝 (0 : ℂ), X.𝓕.𝔅.free z hz ((X.𝓕.𝔅.free z hz).symm w) = w := by
  filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with w hw using (X.𝓕.𝔅.free z hz).right_inv (X.𝓕.𝔅.free_target z hz hw)

/-- **The discs of the family at the free punctures** are holomorphic coordinates of the glued surfaces. -/
theorem exists_discChart (p : X.Sp 0) {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) :
    ∃ φ : OpenPartialHomeomorph (surf X p).S ℂ, (surf X p).IsHolChart φ (X.pr p z) ∧ (∀ w, φ.symm w = X.pr p ((X.𝓕.𝔅.free z hz).symm w)) ∧ ∀ᶠ y in 𝓝 z, φ (X.pr p y) = X.𝓕.𝔅.free z hz y := by
  have : Nonempty (NodedSurface.sigma X.Y).S := ⟨z⟩
  have : Nonempty (NodedSurface.sigma fun c => (markedPieces X.B X.P c).X).S := ⟨z⟩
  have hc := free_mem_core hz p
  have hh := X.𝓕.𝔅.free_hol z hz
  have hU : ∀ᶠ y : (NodedSurface.sigma X.Y).S in 𝓝 z, ((X.𝓕.S.G y.1).𝔡.j (X.𝓕.parO p y.1).1.2).J y.2 = (X.Y y.1).j.J y.2 := by
    filter_upwards [eventually_left_inv hh, (tendsto_chart hh).eventually (closedBall_mem_nhds (0 : ℂ) one_pos)] with y a b
    exact X.𝓕.free_agrees z hz y.1 y.2 ⟨_, b, a⟩ _ ((X.𝓕.T.F y.1).v_mem (X.𝓕.parO p y.1))
  obtain ⟨U, hU, hUo, hzU⟩ := _root_.eventually_nhds_iff.1 hU
  set φ₁ := (X.𝓕.𝔅.free z hz).restrOpen U hUo with hφ₁
  have hs : φ₁.source = (X.𝓕.𝔅.free z hz).source ∩ U := OpenPartialHomeomorph.restrOpen_source _ _ _
  have h1 : (NodedSurface.sigma X.Y).IsHolChart φ₁ z := ⟨hs ▸ ⟨hh.1, hzU⟩, hh.2.1, fun y hy => hh.2.2 y (hs ▸ hy : y ∈ (X.𝓕.𝔅.free z hz).source ∩ U).1⟩
  have h2 := MultiDisks.isHolChart_withK (k := fun c => (X.𝓕.S.G c).𝔡.j (X.𝓕.parO p c).1.2) h1 fun y hy => hU y (hs ▸ hy : y ∈ (X.𝓕.𝔅.free z hz).source ∩ U).2
  refine ⟨_, MultiDisks.pushChart_isHolChart (X.𝓕.agrees_parO p) hc h2, fun w => rfl, ?_⟩
  filter_upwards [MultiDisks.isOpen_core.mem_nhds hc] with y hy using MultiDisks.pushChart_proj (X.𝓕.agrees_parO p) hy

/-- **The class `D` at the puncture `[z]` is given by `k`** in the disc of the family: `h([y]) = k(h_z(y))` near `z`. -/
def Reads (X : ChartData δ) (p : X.Sp 0) {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) (D : ∀ ζ : (surf X p).S, DiscAt (surf X p) ζ) (k : ℂ → ℂ) : Prop :=
  ∃ h : CoordAt (surf X p) (X.pr p z), D (X.pr p z) = DiscAt.mk h ∧ ∀ᶠ y in 𝓝 z, h.1 (X.pr p y) = k (X.𝓕.𝔅.free z hz y)

section Reads

variable {p : X.Sp 0} {z : (NodedSurface.sigma X.Y).S} {hz : z ∈ X.B.neg ∪ X.B.pos} {D D' : ∀ ζ : (surf X p).S, DiscAt (surf X p) ζ} {k k' : ℂ → ℂ}

theorem reads_iff {φ : OpenPartialHomeomorph (surf X p).S ℂ} (hφ : (surf X p).IsHolChart φ (X.pr p z)) (h1 : ∀ w, φ.symm w = X.pr p ((X.𝓕.𝔅.free z hz).symm w))
    (h2 : ∀ᶠ y in 𝓝 z, φ (X.pr p y) = X.𝓕.𝔅.free z hz y) : Reads X p hz D k ↔ ∃ hk : IsCoord k, D (X.pr p z) = DiscAt.mk (CoordAt.ofIsCoord hφ hk) := by
  constructor
  · rintro ⟨h, hD, he⟩
    have h3 : k =ᶠ[𝓝 0] fun w => h.1 (φ.symm w) := by
      filter_upwards [(tendsto_chart_symm (X.𝓕.𝔅.free_hol z hz)).eventually he, eventually_right_inv hz] with w a b
      rw [h1, a, b]
    refine ⟨(h.isCoord hφ).congr h3, hD.trans (DiscAt.mk_eq.2 ⟨1, one_ne_zero, ?_⟩)⟩
    filter_upwards [(tendsto_chart hφ).eventually h3, eventually_left_inv hφ] with y a b
    change h.1 y = 1 * k (φ y)
    rw [a, b, one_mul]
  · rintro ⟨hk, hD⟩
    exact ⟨_, hD, h2.mono fun y hy => congrArg k hy⟩

theorem Reads.isCoord (h : Reads X p hz D k) : IsCoord k := by
  obtain ⟨φ, a, b, c⟩ := exists_discChart p hz
  exact ((reads_iff a b c).1 h).1

theorem Reads.congr (h : Reads X p hz D k) (hk : IsCoord k') (hs : SameDisc k k') : Reads X p hz D k' := by
  obtain ⟨φ, a, b, c⟩ := exists_discChart p hz
  obtain ⟨h1, h2⟩ := (reads_iff a b c).1 h
  exact (reads_iff a b c).2 ⟨hk, h2.trans (DiscAt.mk_eq.2 (sameAt_of_sameDisc a hs))⟩

theorem Reads.sameDisc (h : Reads X p hz D k) (h' : Reads X p hz D k') : SameDisc k k' := by
  obtain ⟨φ, a, b, c⟩ := exists_discChart p hz
  obtain ⟨h1, h2⟩ := (reads_iff a b c).1 h
  obtain ⟨h3, h4⟩ := (reads_iff a b c).1 h'
  obtain ⟨C, hC, he⟩ := sameDisc_of_sameAt a (DiscAt.mk_eq.1 (h2.symm.trans h4))
  refine ⟨C, hC, ?_⟩
  have h5 : ∀ᶠ w in 𝓝 (0 : ℂ), φ (φ.symm w) = w := by
    filter_upwards [φ.open_target.mem_nhds (by rw [← a.2.1]; exact φ.map_source a.1)] with w hw using φ.right_inv hw
  filter_upwards [he, h5] with w e1 e2
  have e3 : k (φ (φ.symm w)) = C * k' (φ (φ.symm w)) := e1
  rwa [e2] at e3

theorem Reads.unique (h : Reads X p hz D k) (h' : Reads X p hz D' k') (hs : SameDisc k k') : D (X.pr p z) = D' (X.pr p z) := by
  obtain ⟨φ, a, b, c⟩ := exists_discChart p hz
  obtain ⟨h1, h2⟩ := (reads_iff a b c).1 h
  obtain ⟨h3, h4⟩ := (reads_iff a b c).1 h'
  exact h2.trans ((DiscAt.mk_eq.2 (sameAt_of_sameDisc a hs)).trans h4.symm)

variable (hz D) in
/-- Every class is given by some coordinate. -/
theorem exists_reads : ∃ k, Reads X p hz D k := by
  obtain ⟨h, hh⟩ := Quotient.exists_rep (D (X.pr p z))
  obtain ⟨φ, a, b, c⟩ := exists_discChart p hz
  refine ⟨fun w => h.1 (φ.symm w), h, hh.symm, ?_⟩
  have t : Tendsto (X.pr p) (𝓝 z) (𝓝 (X.pr p z)) := MultiDisks.continuousAt_proj _ (MultiDisks.core_subset_dom (free_mem_core hz p))
  filter_upwards [c, t.eventually (eventually_left_inv a)] with y e1 e2
  rw [← e1, e2]

variable (hz) in
/-- Every coordinate gives a class. -/
theorem exists_disc (hk : IsCoord k) : ∃ d : DiscAt (surf X p) (X.pr p z), ∀ D : ∀ ζ : (surf X p).S, DiscAt (surf X p) ζ, D (X.pr p z) = d → Reads X p hz D k := by
  obtain ⟨φ, a, b, c⟩ := exists_discChart p hz
  exact ⟨_, fun D hD => (reads_iff a b c).2 ⟨hk, hD⟩⟩

/-- **Isomorphisms.** If `e([h_z⁻¹(w)]) = [h_{z'}⁻¹(κ(w))]` near `0` and `D'` is given by `k'`, then the pullback `e^* D'` is given by `k' ∘ κ`. -/
theorem Reads.pull {p' : X'.Sp 0} {z' : (NodedSurface.sigma X'.Y).S} {hz' : z' ∈ X'.B.neg ∪ X'.B.pos} (e : (surf X p).Iso (surf X' p')) {κ : ℂ → ℂ} (hκ : IsCoord κ)
    (he : ∀ᶠ w in 𝓝 (0 : ℂ), e.φ (X.pr p ((X.𝓕.𝔅.free z hz).symm w)) = X'.pr p' ((X'.𝓕.𝔅.free z' hz').symm (κ w))) {D' : ∀ ζ : (surf X' p').S, DiscAt (surf X' p') ζ} {k' : ℂ → ℂ} (h : Reads X' p' hz' D' k') :
    Reads X p hz (fun ζ => DiscAt.pull e (D' (e.φ ζ))) fun w => k' (κ w) := by
  obtain ⟨h, hD, hh⟩ := h
  have hpt : e.φ (X.pr p z) = X'.pr p' z' := by
    have := he.self_of_nhds
    rwa [free_symm_zero, hκ.2.1, free_symm_zero] at this
  obtain ⟨h₁, h2, h3⟩ : ∃ h₁ : CoordAt (surf X' p') (e.φ (X.pr p z)), D' (e.φ (X.pr p z)) = DiscAt.mk h₁ ∧ h₁.1 = h.1 := by rw [hpt]; exact ⟨h, hD, rfl⟩
  refine ⟨CoordAt.pull e h₁, (congrArg (DiscAt.pull e) h2).trans (DiscAt.pull_mk e h₁), ?_⟩
  have t1 := tendsto_chart (X.𝓕.𝔅.free_hol z hz)
  have t2 := hκ.tendsto.comp t1
  filter_upwards [t1.eventually he, eventually_left_inv (X.𝓕.𝔅.free_hol z hz), t2.eventually ((tendsto_chart_symm (X'.𝓕.𝔅.free_hol z' hz')).eventually hh), t2.eventually (eventually_right_inv hz')] with y a b c d
  change h₁.1 (e.φ (X.pr p y)) = _
  rw [h3]
  rw [b] at a
  rw [a]
  exact c.trans (congrArg k' d)

end Reads

/-! ## 3. The local forms -/

/-- **The local form of a field of discs** near `p₀ ∈ O` at the free puncture `z` of the chart: `d = [ζ ↦ ζ exp G(λ, ζ)]` in the disc of the family, with a smooth `G`, holomorphic in `ζ`,
and `λ = λ((ã, v), ũ) ∈ ℝ^m`, a function which satisfies `LevelSmoothOn` for a compact part of the core. -/
def HasDiscForm (X : ChartData δ) (p₀ : X.Sp 0) {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) (d : DiscFam δ) : Prop :=
  ∃ (m : ℕ) (K : Set (NodedSurface.sigma X.Y).S) (𝒰 : Set (ParOf X × CoreMap X)) (l : ParOf X → CoreMap X → (Fin m → ℝ)) (G : (Fin m → ℝ) × ℂ → ℂ), Core X K ∧ Visible X K p₀ ∧ LevelSmoothOn K 𝒰 l ∧
    (X.𝓕.famPar p₀, uOf p₀) ∈ 𝒰 ∧ IsHolFam G (l (X.𝓕.famPar p₀) (uOf p₀)) ∧
    ∀ᶠ p in 𝓝 p₀, ∀ hp : p ∈ X.O, Reads X p hz (d (X.glued p hp)) fun ζ => ζ * Complex.exp (G (l (X.𝓕.famPar p) (uOf p), ζ))

/-- **The local form of a function** on the space of buildings near `p₀`: `χ = F((ã, v), ũ)`, `F` satisfies `LevelSmoothOn` for a compact part of the core. -/
def HasLevelForm {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (X : ChartData δ) (p₀ : X.Sp 0) (χ : Building H 3 (δ.δ 0).δ → W) : Prop :=
  ∃ (K : Set (NodedSurface.sigma X.Y).S) (𝒰 : Set (ParOf X × CoreMap X)) (F : ParOf X → CoreMap X → W), Core X K ∧ Visible X K p₀ ∧ LevelSmoothOn K 𝒰 F ∧ (X.𝓕.famPar p₀, uOf p₀) ∈ 𝒰 ∧
    ∀ᶠ p in 𝓝 p₀, ∀ hp : p ∈ X.O, χ (X.glued p hp) = F (X.𝓕.famPar p) (uOf p)

/-- The parameters may be taken in any vector space of finite dimension. -/
theorem HasDiscForm.of_finiteDimensional {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {p₀ : X.Sp 0} {z : (NodedSurface.sigma X.Y).S} {hz : z ∈ X.B.neg ∪ X.B.pos} {d : DiscFam δ}
    {K : Set (NodedSurface.sigma X.Y).S} {𝒰 : Set (ParOf X × CoreMap X)} {l : ParOf X → CoreMap X → Λ} {G : Λ × ℂ → ℂ} (hK : Core X K) (hv : Visible X K p₀) (hl : LevelSmoothOn K 𝒰 l) (hm : (X.𝓕.famPar p₀, uOf p₀) ∈ 𝒰)
    (hG : IsHolFam G (l (X.𝓕.famPar p₀) (uOf p₀))) (h : ∀ᶠ p in 𝓝 p₀, ∀ hp : p ∈ X.O, Reads X p hz (d (X.glued p hp)) fun ζ => ζ * Complex.exp (G (l (X.𝓕.famPar p) (uOf p), ζ))) :
    HasDiscForm X p₀ hz d := by
  let e : Λ ≃L[ℝ] (Fin (Module.finrank ℝ Λ) → ℝ) := (Module.finBasis ℝ Λ).equivFunL
  refine ⟨_, K, 𝒰, fun b u => e (l b u), fun q => G (e.symm q.1, q.2), hK, hv, hl.clm_comp e.toContinuousLinearMap, hm, hG.comp_par (π := e.symm) (e.symm_apply_apply _) (Eventually.of_forall fun _ => e.symm.contDiff.contDiffAt), ?_⟩
  refine h.mono fun p a hp => ?_
  have := a hp
  simpa only [e.symm_apply_apply] using this

/-! ## 4. The isomorphisms near the free punctures -/

/-- A set of buildings which contains with a building all isomorphic ones. -/
def IsoInvariant (V : Set (Building H 3 (δ.δ 0).δ)) : Prop := ∀ α β, Nonempty (Building.Iso α β) → α ∈ V → β ∈ V

/-- **Invariance under isomorphisms**: `Φ^* d_{β, Φ(ζ)} = d_{α, ζ}` for all isomorphisms `Φ : α → β` of buildings of `V` and all free punctures `ζ` of `α`. -/
def Natural (V : Set (Building H 3 (δ.δ 0).δ)) (d : DiscFam δ) : Prop :=
  ∀ α β (Φ : Building.Iso α β), α ∈ V → ∀ ζ ∈ α.data.neg ∪ α.data.pos, DiscAt.pull Φ.φ (d β (Φ.φ.φ ζ)) = d α ζ

theorem free_glued {p : X.Sp 0} (hp : p ∈ X.O) : (X.glued p hp).data.neg ∪ (X.glued p hp).data.pos = X.pr p '' (X.B.neg ∪ X.B.pos) := (image_union _ _ _).symm

theorem pr_center_injective {y y' : (NodedSurface.sigma X.Y).S} (h : X.pr X.center y = X.pr X.center y') : y = y' := by
  obtain ⟨Φ, hΦ⟩ := X.exists_isoCenter
  exact Φ.φ.φ.injective ((hΦ y).trans (h.trans (hΦ y').symm))

theorem image_free {α β : Building H 3 (δ.δ 0).δ} (Φ : Building.Iso α β) {ζ : α.dom.S} (h : ζ ∈ α.data.neg ∪ α.data.pos) : Φ.φ.φ ζ ∈ β.data.neg ∪ β.data.pos :=
  h.elim (fun h => Or.inl (Φ.neg ▸ mem_image_of_mem _ h)) fun h => Or.inr (Φ.pos ▸ mem_image_of_mem _ h)

/-- The free punctures of the centre correspond to those of the second chart. -/
theorem exists_punct {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} (Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')) {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) :
    ∃ z' ∈ X'.B.neg ∪ X'.B.pos, Φ₀.φ.φ (X.pr X.center z) = X'.pr p₀' z' := by
  have h1 : X.pr X.center z ∈ (X.glued X.center X.center_mem).data.neg ∪ (X.glued X.center X.center_mem).data.pos := by rw [free_glued]; exact mem_image_of_mem _ hz
  have h2 := image_free Φ₀ h1
  rw [free_glued] at h2
  obtain ⟨z', a, b⟩ := h2
  exact ⟨z', a, b.symm⟩

variable {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')}

/-- **The isomorphisms over the transition near a free puncture**: `Ψ_p([h_z⁻¹(w)]) = [h_{z'}⁻¹(κ(θ(p), w))]`, with an `IsHolFam` `κ` and the parameters `θ(p) = (ã, v, ξ)` of the isomorphisms. -/
theorem Change.exists_read (C : Change X X' hp' Φ₀) {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) {z' : (NodedSurface.sigma X'.Y).S} (hz' : z' ∈ X'.B.neg ∪ X'.B.pos)
    (h0 : Φ₀.φ.φ (X.pr X.center z) = X'.pr p₀' z') : ∃ (c : X.I) (κ : C.D.WSp c × ℂ → ℂ), IsHolFam κ (C.M.theta X.center c) ∧ (∀ᶠ w in 𝓝 (C.M.theta X.center c), κ (w, 0) = 0) ∧
      deriv (fun ζ => κ (C.M.theta X.center c, ζ)) 0 ≠ 0 ∧ ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, ∃ (hq : C.f p ∈ X'.O) (Ψ : Building.Iso (X.glued p hp) (X'.glued (C.f p) hq)), IsCoord (fun ζ => κ (C.M.theta p c, ζ)) ∧
        ∀ᶠ w in 𝓝 (0 : ℂ), Ψ.φ.φ (X.pr p ((X.𝓕.𝔅.free z hz).symm w)) = X'.pr (C.f p) ((X'.𝓕.𝔅.free z' hz').symm (κ (C.M.theta p c, w))) := by
  obtain ⟨c, y', rfl⟩ := exists_pre C.D.e z'
  obtain ⟨i, rfl, hl, hzi, -⟩ := C.D.free_pre hz'
  -- the puncture of `X`
  have k3 : C.S.ψ.φ (X.𝓕.T.pr (X.𝓕.parO X.center) c (C.D.y c i)) = X'.𝓕.T.pr (X'.𝓕.parO p₀') (C.D.e c) i.1 := (C.D.eq c _).trans (congrArg (Sigma.mk (C.D.e c)) ((C.D.start c).apply i))
  obtain rfl : z = ⟨c, C.D.y c i⟩ := pr_center_injective (Φ₀.φ.φ.injective (h0.trans ((C.start c _ _ _).2 k3).symm))
  have hxu : C.D.y c i ∉ (X.𝓕.S.G c).𝒟.union := X.𝓕.free_notMem_union hz ⟨0, mem_closedBall_self zero_le_one, free_symm_zero hz⟩
  set φ := pieceChart c (X.𝓕.𝔅.free _ hz) with hφd
  set ψ := pieceChart (C.D.e c) (X'.𝓕.𝔅.free _ hz') with hψd
  have cφ : ∀ {w : ℂ}, w ∈ closedBall (0 : ℂ) 1 → (⟨c, φ.symm w⟩ : (NodedSurface.sigma X.Y).S) = (X.𝓕.𝔅.free _ hz).symm w := fun hw => (pieceChart_free_symm X.𝓕.𝔅 hz hw).2
  have cψ : ∀ {w : ℂ}, w ∈ closedBall (0 : ℂ) 1 → (⟨C.D.e c, ψ.symm w⟩ : (NodedSurface.sigma X'.Y).S) = (X'.𝓕.𝔅.free _ hz').symm w := fun hw => (pieceChart_free_symm X'.𝓕.𝔅 hz' hw).2
  obtain ⟨f, f1, f2, f3, f4, f5⟩ := (C.D.g c).exists_fixedRead (C.D.start c) i hxu (pieceChart_isHolChart (X.𝓕.𝔅.free_hol _ hz)) ((pieceChart_source c _ _).2 (X.𝓕.𝔅.free_hol _ hz).1) (X.𝓕.𝔅.free_hol _ hz).2.1
    (pieceChart_isHolChart (X'.𝓕.𝔅.free_hol _ hz')) ((pieceChart_source (C.D.e c) _ _).2 (X'.𝓕.𝔅.free_hol _ hz').1) (X'.𝓕.𝔅.free_hol _ hz').2.1 (X.𝓕.free_agrees_near hz) (X'.𝓕.free_agrees_near hz')
  have hθ0 : C.M.theta X.center c = ((X.𝓕.parO X.center c).1, ptZero (C.D.y c)) := (congrArg (fun ξ => C.D.w X'.K (X.center, ξ) c) C.M.start).trans (C.D.w_base X'.K X'.pts_subset (Change.hO X) c)
  have hθi : ∀ p, (C.M.theta p c).2 i = ptZero (C.D.y c) i := fun p => dif_neg fun h =>
    disjoint_left.1 ((X'.𝓕.T.isUniformizing (C.D.e c)).adm.disjoint _ _ hl) (mem_markLabel _ i) (X'.pts_subset h)
  rw [← hθ0] at f1 f2 f3 f4 f5
  obtain ⟨κ, k1, k2, k4, k5, k6⟩ := (⟨f1, f2⟩ : IsHolFam f (C.M.theta X.center c)).exists_inverse f3 f4
  have ht : Tendsto (fun p => C.M.theta p c) (𝓝 X.center) (𝓝 (C.M.theta X.center c)) := by
    have := ((contDiff_wB (D := C.D) (K' := X'.K) c).continuous.tendsto C.b₀).comp C.tendsto_parAt
    rw [← C.parAt_center] at this; exact this
  have f6 : ∀ᶠ w in 𝓝 (C.M.theta X.center c), ∀ᶠ ζ in 𝓝 (0 : ℂ), _ := eventually_slices f5
  refine ⟨c, κ, k1, k2, k4, ?_⟩
  filter_upwards [C.eventually_iso, ht.eventually f6, ht.eventually (k1.eventually_isCoord k2 k4), ht.eventually (eventually_slices k6)] with p a1 a2 a3 a4 hp
  obtain ⟨-, -, hq, Ψ, hΨ⟩ := a1 hp
  refine ⟨hq, Ψ, a3, ?_⟩
  filter_upwards [a3.tendsto.eventually a2, a4, a3.tendsto.eventually (closedBall_mem_nhds (0 : ℂ) one_pos), closedBall_mem_nhds (0 : ℂ) one_pos] with w b1 b2 b3 b4
  have b5 := (b1 (hθi p)).2
  rw [b2] at b5
  rw [← cφ b4, ← cψ b3]
  exact (hΨ c _ _).2 b5.symm

/-! ## 5. The change of the chart -/

/-- **The local form does not depend on the chart.**  Let `d` be invariant on `V`, and of the local form near the point `p₀'` of the chart `X'`.  Then it is of the local form near the centre of every
chart `X` whose centre is isomorphic to `Ψ'(p₀')`, at the corresponding puncture. -/
theorem HasDiscForm.change (C : Change X X' hp' Φ₀) {V : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ} (hd : Natural V d) (hV : ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, X.glued p hp ∈ V)
    {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) {z' : (NodedSurface.sigma X'.Y).S} (hz' : z' ∈ X'.B.neg ∪ X'.B.pos) (h0 : Φ₀.φ.φ (X.pr X.center z) = X'.pr p₀' z') (h : HasDiscForm X' p₀' hz' d) :
    HasDiscForm X X.center hz d := by
  obtain ⟨m, K', 𝒰', l', G', hK', hv', hl', hm', hG', hr⟩ := h
  obtain ⟨c, κ, k1, k2, k3, k4⟩ := C.exists_read hz hz' h0
  obtain ⟨W, hW, hκW⟩ := k1.exists_log k2 k3
  obtain ⟨K₁, 𝒰₁, F₁, a1, a2, a3⟩ := C.exists_pull hK' hv' hl' hm'
  obtain ⟨K₂, 𝒰₂, F₂, b1, b2, b3⟩ := C.exists_theta c
  have hdom : IsDom (K₁ ∪ K₂) (𝒰₁ ∩ 𝒰₂) := (a2.superset subset_union_left).dom.inter (b2.superset subset_union_right).dom
  have hl : LevelSmoothOn (K₁ ∪ K₂) (𝒰₁ ∩ 𝒰₂) fun (b : ParOf X) (u : CoreMap X) => (F₁ b u, F₂ b u) :=
    ((a2.superset subset_union_left).mono hdom inter_subset_left).prodMk ((b2.superset subset_union_right).mono hdom inter_subset_right)
  obtain ⟨m1, -, m2⟩ := a3.self_of_nhds X.center_mem
  obtain ⟨n1, n2⟩ := b3.self_of_nhds
  rw [C.f_center] at m2
  have w1 : IsHolFam W (F₁ (X.𝓕.famPar X.center) (uOf X.center), F₂ (X.𝓕.famPar X.center) (uOf X.center)).2 := by rw [← n2]; exact hW
  have w2 : IsHolFam κ (F₁ (X.𝓕.famPar X.center) (uOf X.center), F₂ (X.𝓕.famPar X.center) (uOf X.center)).2 := by rw [← n2]; exact k1
  have w3 : IsHolFam G' (F₁ (X.𝓕.famPar X.center) (uOf X.center), F₂ (X.𝓕.famPar X.center) (uOf X.center)).1 := by rw [← m2]; exact hG'
  have w4 : κ ((F₁ (X.𝓕.famPar X.center) (uOf X.center), F₂ (X.𝓕.famPar X.center) (uOf X.center)).2, 0) = 0 := by rw [← n2]; exact k2.self_of_nhds
  have hκ' : IsHolFam (fun q : ((Fin m → ℝ) × C.D.WSp c) × ℂ => κ (q.1.2, q.2)) (F₁ (X.𝓕.famPar X.center) (uOf X.center), F₂ (X.𝓕.famPar X.center) (uOf X.center)) :=
    w2.comp_par (π := Prod.snd) rfl (Eventually.of_forall fun _ => contDiffAt_snd)
  refine HasDiscForm.of_finiteDimensional (G := fun q : ((Fin m → ℝ) × C.D.WSp c) × ℂ => W (q.1.2, q.2) + G' (q.1.1, κ (q.1.2, q.2))) (a1.union b1) (visible_center (a1.union b1)) hl ⟨m1, n1⟩
    ((w1.comp_par (π := Prod.snd) rfl (Eventually.of_forall fun _ => contDiffAt_snd)).add (IsHolFam.comp (π := Prod.fst) rfl w3 (Eventually.of_forall fun _ => contDiffAt_fst) hκ' w4)) ?_
  have ht : Tendsto (fun p => C.M.theta p c) (𝓝 X.center) (𝓝 (C.M.theta X.center c)) := by
    have := ((contDiff_wB (D := C.D) (K' := X'.K) c).continuous.tendsto C.b₀).comp C.tendsto_parAt
    rw [← C.parAt_center] at this; exact this
  filter_upwards [k4, a3, b3, hV, eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually hr), ht.eventually (eventually_slices hκW)] with p e1 e2 e3 e4 e5 e6 hp
  obtain ⟨hq, Ψ, i1, i2⟩ := e1 hp
  have j1 := (e5 hp hq).pull (hz := hz) Ψ.φ i1 i2
  have j2 : Reads X p hz (d (X.glued p hp)) fun w => κ (C.M.theta p c, w) * Complex.exp (G' (l' (X'.𝓕.famPar (C.f p)) (uOf (C.f p)), κ (C.M.theta p c, w))) := by
    obtain ⟨h1, h2, h3⟩ := j1
    exact ⟨h1, (hd _ _ Ψ (e4 hp) _ (by rw [free_glued]; exact mem_image_of_mem _ hz)).symm.trans h2, h3⟩
  have j3 := j2.isCoord
  have j4 : (fun ζ => ζ * Complex.exp (W ((F₁ (X.𝓕.famPar p) (uOf p), F₂ (X.𝓕.famPar p) (uOf p)).2, ζ) + G' ((F₁ (X.𝓕.famPar p) (uOf p), F₂ (X.𝓕.famPar p) (uOf p)).1, κ ((F₁ (X.𝓕.famPar p) (uOf p), F₂ (X.𝓕.famPar p) (uOf p)).2, ζ)))) =ᶠ[𝓝 0]
      fun w => κ (C.M.theta p c, w) * Complex.exp (G' (l' (X'.𝓕.famPar (C.f p)) (uOf (C.f p)), κ (C.M.theta p c, w))) := by
    filter_upwards [e6] with ζ hζ
    have q1 := (e2 hp).2.2
    have q2 := e3.2
    change ζ * Complex.exp (W (F₂ (X.𝓕.famPar p) (uOf p), ζ) + G' (F₁ (X.𝓕.famPar p) (uOf p), κ (F₂ (X.𝓕.famPar p) (uOf p), ζ))) = _
    rw [← q1, ← q2, Complex.exp_add, ← mul_assoc]
    exact congrArg (fun t => t * Complex.exp (G' (l' (X'.𝓕.famPar (C.f p)) (uOf (C.f p)), κ (C.M.theta p c, ζ)))) hζ.symm
  exact j2.congr (j3.congr j4) (sameDisc_of_eventuallyEq j4.symm)

/-- **The same for functions** which are invariant under isomorphisms. -/
theorem HasLevelForm.change {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (C : Change X X' hp' Φ₀) {V : Set (Building H 3 (δ.δ 0).δ)} {χ : Building H 3 (δ.δ 0).δ → W}
    (hχ : ∀ α β, Nonempty (Building.Iso α β) → α ∈ V → χ β = χ α) (hV : ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, X.glued p hp ∈ V) (h : HasLevelForm X' p₀' χ) : HasLevelForm X X.center χ := by
  obtain ⟨K', 𝒰', F', hK', hv', hl', hm', hr⟩ := h
  obtain ⟨K₁, 𝒰₁, F₁, a1, a2, a3⟩ := C.exists_pull hK' hv' hl' hm'
  refine ⟨K₁, 𝒰₁, F₁, a1, visible_center a1, a2, (a3.self_of_nhds X.center_mem).1, ?_⟩
  filter_upwards [C.eventually_iso, a3, hV, eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually hr)] with p e1 e2 e4 e5 hp
  obtain ⟨-, -, hq, Ψ, -⟩ := e1 hp
  exact (hχ _ _ ⟨Ψ⟩ (e4 hp)).symm.trans ((e5 hp hq).trans (e2 hp).2.2)

end SFT.Perturbation
