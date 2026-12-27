import SFT.Perturbation.DecompositionFamily

/-!
# Fields of discs in the parameters of a family with a centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 12 and Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.19.

A field of discs which has the local form of `HasDiscForm` in a chart has this form in the parameters of every family (`CenterFam`) whose centre is the same building, with respect to the discs of the family.
This is used for the pieces of a building near `p`: their domains are given in the coordinates of a chart at `p`.

* `CenterFam.Reads`: a class of coordinates at a free puncture of the glued building, read in the disc of the family.
* `CenterFam.HasDiscForm`, `CenterFam.HasLevelForm`: the local forms.
* **`CenterFam.HasDiscForm.of_chart`**, **`CenterFam.HasLevelForm.of_chart`**: they follow from the local forms in a chart.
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

attribute [local instance] marksFintype

variable {A : CenterFam δ} {X' : ChartData δ}

/-! ## 1. Classes of coordinates in the discs of the family -/

/-- The glued surface of the parameter `p`. -/
abbrev CenterFam.surf (A : CenterFam δ) (p : A.Sp 0) : NodedSurface := MultiDisks.glued A.𝓕.𝔅.𝒟 (gluePar p.1) (A.𝓕.agrees_parO p)


theorem CenterFam.free_mem_core {z : (NodedSurface.sigma A.Y).S} (hz : z ∈ A.B.neg ∪ A.B.pos) (p : A.Sp 0) : z ∈ MultiDisks.core A.𝓕.𝔅.𝒟 (gluePar p.1) :=
  A.𝓕.𝔅.free_subset_core _ (hz.elim (fun h => Or.inl (Or.inl h)) Or.inr)

theorem CenterFam.free_symm_zero {z : (NodedSurface.sigma A.Y).S} (hz : z ∈ A.B.neg ∪ A.B.pos) : (A.𝓕.𝔅.free z hz).symm 0 = z := by
  have h := A.𝓕.𝔅.free_hol z hz
  rw [← h.2.1]; exact (A.𝓕.𝔅.free z hz).left_inv h.1

theorem CenterFam.eventually_right_inv {z : (NodedSurface.sigma A.Y).S} (hz : z ∈ A.B.neg ∪ A.B.pos) : ∀ᶠ w in 𝓝 (0 : ℂ), A.𝓕.𝔅.free z hz ((A.𝓕.𝔅.free z hz).symm w) = w := by
  filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with w hw using (A.𝓕.𝔅.free z hz).right_inv (A.𝓕.𝔅.free_target z hz hw)

/-- **The discs of the family at the free punctures** are holomorphic coordinates of the glued surfaces. -/
theorem CenterFam.exists_discChart (p : A.Sp 0) {z : (NodedSurface.sigma A.Y).S} (hz : z ∈ A.B.neg ∪ A.B.pos) :
    ∃ φ : OpenPartialHomeomorph (CenterFam.surf A p).S ℂ, (CenterFam.surf A p).IsHolChart φ (A.pr p z) ∧ (∀ w, φ.symm w = A.pr p ((A.𝓕.𝔅.free z hz).symm w)) ∧ ∀ᶠ y in 𝓝 z, φ (A.pr p y) = A.𝓕.𝔅.free z hz y := by
  have : Nonempty (NodedSurface.sigma A.Y).S := ⟨z⟩
  have : Nonempty (NodedSurface.sigma fun c => (markedPieces A.B A.P c).X).S := ⟨z⟩
  have hc := CenterFam.free_mem_core hz p
  have hh := A.𝓕.𝔅.free_hol z hz
  have hU : ∀ᶠ y : (NodedSurface.sigma A.Y).S in 𝓝 z, ((A.𝓕.S.G y.1).𝔡.j (A.𝓕.parO p y.1).1.2).J y.2 = (A.Y y.1).j.J y.2 := by
    filter_upwards [eventually_left_inv hh, (tendsto_chart hh).eventually (closedBall_mem_nhds (0 : ℂ) one_pos)] with y a b
    exact A.𝓕.free_agrees z hz y.1 y.2 ⟨_, b, a⟩ _ ((A.𝓕.T.F y.1).v_mem (A.𝓕.parO p y.1))
  obtain ⟨U, hU, hUo, hzU⟩ := _root_.eventually_nhds_iff.1 hU
  set φ₁ := (A.𝓕.𝔅.free z hz).restrOpen U hUo with hφ₁
  have hs : φ₁.source = (A.𝓕.𝔅.free z hz).source ∩ U := OpenPartialHomeomorph.restrOpen_source _ _ _
  have h1 : (NodedSurface.sigma A.Y).IsHolChart φ₁ z := ⟨hs ▸ ⟨hh.1, hzU⟩, hh.2.1, fun y hy => hh.2.2 y (hs ▸ hy : y ∈ (A.𝓕.𝔅.free z hz).source ∩ U).1⟩
  have h2 := MultiDisks.isHolChart_withK (k := fun c => (A.𝓕.S.G c).𝔡.j (A.𝓕.parO p c).1.2) h1 fun y hy => hU y (hs ▸ hy : y ∈ (A.𝓕.𝔅.free z hz).source ∩ U).2
  refine ⟨_, MultiDisks.pushChart_isHolChart (A.𝓕.agrees_parO p) hc h2, fun w => rfl, ?_⟩
  filter_upwards [MultiDisks.isOpen_core.mem_nhds hc] with y hy using MultiDisks.pushChart_proj (A.𝓕.agrees_parO p) hy

/-- **The class `D` at the puncture `[z]` is given by `k`** in the disc of the family: `h([y]) = k(h_z(y))` near `z`. -/
def CenterFam.Reads (A : CenterFam δ) (p : A.Sp 0) {z : (NodedSurface.sigma A.Y).S} (hz : z ∈ A.B.neg ∪ A.B.pos) (D : ∀ ζ : (CenterFam.surf A p).S, DiscAt (CenterFam.surf A p) ζ) (k : ℂ → ℂ) : Prop :=
  ∃ h : CoordAt (CenterFam.surf A p) (A.pr p z), D (A.pr p z) = DiscAt.mk h ∧ ∀ᶠ y in 𝓝 z, h.1 (A.pr p y) = k (A.𝓕.𝔅.free z hz y)

section CenterFam.Reads

variable {p : A.Sp 0} {z : (NodedSurface.sigma A.Y).S} {hz : z ∈ A.B.neg ∪ A.B.pos} {D D' : ∀ ζ : (CenterFam.surf A p).S, DiscAt (CenterFam.surf A p) ζ} {k k' : ℂ → ℂ}

theorem CenterFam.reads_iff {φ : OpenPartialHomeomorph (CenterFam.surf A p).S ℂ} (hφ : (CenterFam.surf A p).IsHolChart φ (A.pr p z)) (h1 : ∀ w, φ.symm w = A.pr p ((A.𝓕.𝔅.free z hz).symm w))
    (h2 : ∀ᶠ y in 𝓝 z, φ (A.pr p y) = A.𝓕.𝔅.free z hz y) : CenterFam.Reads A p hz D k ↔ ∃ hk : IsCoord k, D (A.pr p z) = DiscAt.mk (CoordAt.ofIsCoord hφ hk) := by
  constructor
  · rintro ⟨h, hD, he⟩
    have h3 : k =ᶠ[𝓝 0] fun w => h.1 (φ.symm w) := by
      filter_upwards [(tendsto_chart_symm (A.𝓕.𝔅.free_hol z hz)).eventually he, CenterFam.eventually_right_inv hz] with w a b
      rw [h1, a, b]
    refine ⟨(h.isCoord hφ).congr h3, hD.trans (DiscAt.mk_eq.2 ⟨1, one_ne_zero, ?_⟩)⟩
    filter_upwards [(tendsto_chart hφ).eventually h3, eventually_left_inv hφ] with y a b
    change h.1 y = 1 * k (φ y)
    rw [a, b, one_mul]
  · rintro ⟨hk, hD⟩
    exact ⟨_, hD, h2.mono fun y hy => congrArg k hy⟩

theorem CenterFam.Reads.isCoord (h : CenterFam.Reads A p hz D k) : IsCoord k := by
  obtain ⟨φ, a, b, c⟩ := CenterFam.exists_discChart p hz
  exact ((CenterFam.reads_iff a b c).1 h).1

theorem CenterFam.Reads.congr (h : CenterFam.Reads A p hz D k) (hk : IsCoord k') (hs : SameDisc k k') : CenterFam.Reads A p hz D k' := by
  obtain ⟨φ, a, b, c⟩ := CenterFam.exists_discChart p hz
  obtain ⟨h1, h2⟩ := (CenterFam.reads_iff a b c).1 h
  exact (CenterFam.reads_iff a b c).2 ⟨hk, h2.trans (DiscAt.mk_eq.2 (sameAt_of_sameDisc a hs))⟩

theorem CenterFam.Reads.sameDisc (h : CenterFam.Reads A p hz D k) (h' : CenterFam.Reads A p hz D k') : SameDisc k k' := by
  obtain ⟨φ, a, b, c⟩ := CenterFam.exists_discChart p hz
  obtain ⟨h1, h2⟩ := (CenterFam.reads_iff a b c).1 h
  obtain ⟨h3, h4⟩ := (CenterFam.reads_iff a b c).1 h'
  obtain ⟨C, hC, he⟩ := sameDisc_of_sameAt a (DiscAt.mk_eq.1 (h2.symm.trans h4))
  refine ⟨C, hC, ?_⟩
  have h5 : ∀ᶠ w in 𝓝 (0 : ℂ), φ (φ.symm w) = w := by
    filter_upwards [φ.open_target.mem_nhds (by rw [← a.2.1]; exact φ.map_source a.1)] with w hw using φ.right_inv hw
  filter_upwards [he, h5] with w e1 e2
  have e3 : k (φ (φ.symm w)) = C * k' (φ (φ.symm w)) := e1
  rwa [e2] at e3

theorem CenterFam.Reads.unique (h : CenterFam.Reads A p hz D k) (h' : CenterFam.Reads A p hz D' k') (hs : SameDisc k k') : D (A.pr p z) = D' (A.pr p z) := by
  obtain ⟨φ, a, b, c⟩ := CenterFam.exists_discChart p hz
  obtain ⟨h1, h2⟩ := (CenterFam.reads_iff a b c).1 h
  obtain ⟨h3, h4⟩ := (CenterFam.reads_iff a b c).1 h'
  exact h2.trans ((DiscAt.mk_eq.2 (sameAt_of_sameDisc a hs)).trans h4.symm)

variable (hz D) in
/-- Every class is given by some coordinate. -/
theorem CenterFam.exists_reads : ∃ k, CenterFam.Reads A p hz D k := by
  obtain ⟨h, hh⟩ := Quotient.exists_rep (D (A.pr p z))
  obtain ⟨φ, a, b, c⟩ := CenterFam.exists_discChart p hz
  refine ⟨fun w => h.1 (φ.symm w), h, hh.symm, ?_⟩
  have t : Tendsto (A.pr p) (𝓝 z) (𝓝 (A.pr p z)) := MultiDisks.continuousAt_proj _ (MultiDisks.core_subset_dom (CenterFam.free_mem_core hz p))
  filter_upwards [c, t.eventually (eventually_left_inv a)] with y e1 e2
  rw [← e1, e2]

variable (hz) in
/-- Every coordinate gives a class. -/
theorem CenterFam.exists_disc (hk : IsCoord k) : ∃ d : DiscAt (CenterFam.surf A p) (A.pr p z), ∀ D : ∀ ζ : (CenterFam.surf A p).S, DiscAt (CenterFam.surf A p) ζ, D (A.pr p z) = d → CenterFam.Reads A p hz D k := by
  obtain ⟨φ, a, b, c⟩ := CenterFam.exists_discChart p hz
  exact ⟨_, fun D hD => (CenterFam.reads_iff a b c).2 ⟨hk, hD⟩⟩

/-- **Isomorphisms.** If `e([h_z⁻¹(w)]) = [h_{z'}⁻¹(κ(w))]` near `0` and `D'` is given by `k'`, then the pullback `e^* D'` is given by `k' ∘ κ`. -/
theorem CenterFam.Reads.pull {p' : X'.Sp 0} {z' : (NodedSurface.sigma X'.Y).S} {hz' : z' ∈ X'.B.neg ∪ X'.B.pos} (e : (CenterFam.surf A p).Iso (SFT.Perturbation.surf X' p')) {κ : ℂ → ℂ} (hκ : IsCoord κ)
    (he : ∀ᶠ w in 𝓝 (0 : ℂ), e.φ (A.pr p ((A.𝓕.𝔅.free z hz).symm w)) = X'.pr p' ((X'.𝓕.𝔅.free z' hz').symm (κ w))) {D' : ∀ ζ : (SFT.Perturbation.surf X' p').S, DiscAt (SFT.Perturbation.surf X' p') ζ} {k' : ℂ → ℂ} (h : SFT.Perturbation.Reads X' p' hz' D' k') :
    CenterFam.Reads A p hz (fun ζ => DiscAt.pull e (D' (e.φ ζ))) fun w => k' (κ w) := by
  obtain ⟨h, hD, hh⟩ := h
  have hpt : e.φ (A.pr p z) = X'.pr p' z' := by
    have := he.self_of_nhds
    rwa [CenterFam.free_symm_zero, hκ.2.1, SFT.Perturbation.free_symm_zero] at this
  obtain ⟨h₁, h2, h3⟩ : ∃ h₁ : CoordAt (SFT.Perturbation.surf X' p') (e.φ (A.pr p z)), D' (e.φ (A.pr p z)) = DiscAt.mk h₁ ∧ h₁.1 = h.1 := by rw [hpt]; exact ⟨h, hD, rfl⟩
  refine ⟨CoordAt.pull e h₁, (congrArg (DiscAt.pull e) h2).trans (DiscAt.pull_mk e h₁), ?_⟩
  have t1 := tendsto_chart (A.𝓕.𝔅.free_hol z hz)
  have t2 := hκ.tendsto.comp t1
  filter_upwards [t1.eventually he, eventually_left_inv (A.𝓕.𝔅.free_hol z hz), t2.eventually ((tendsto_chart_symm (X'.𝓕.𝔅.free_hol z' hz')).eventually hh), t2.eventually (SFT.Perturbation.eventually_right_inv hz')] with y a b c d
  change h₁.1 (e.φ (A.pr p y)) = _
  rw [h3]
  rw [b] at a
  rw [a]
  exact c.trans (congrArg k' d)

end CenterFam.Reads

/-! ## 2. The local forms -/

/-- **The local form of a field of discs** near the centre of a family, at the free puncture `z`: `d = [ζ ↦ ζ exp G(λ, ζ)]` in the disc of the family, with a smooth `G`, holomorphic in `ζ`,
and `λ = λ((ã, v), ũ) ∈ ℝ^m`, a function which satisfies `LevelSmoothOn` for a compact part of the core. -/
def CenterFam.HasDiscForm (A : CenterFam δ) {z : (NodedSurface.sigma A.Y).S} (hz : z ∈ A.B.neg ∪ A.B.pos) (d : DiscFam δ) : Prop :=
  ∃ (m : ℕ) (K : Set (NodedSurface.sigma A.Y).S) (𝒰 : Set (A.Par × A.CoreMap)) (l : A.Par → A.CoreMap → (Fin m → ℝ)) (G : (Fin m → ℝ) × ℂ → ℂ), A.Core K ∧ LevelSmoothOn K 𝒰 l ∧
    (A.𝓕.famPar A.center, A.uOf A.center) ∈ 𝒰 ∧ IsHolFam G (l (A.𝓕.famPar A.center) (A.uOf A.center)) ∧
    ∀ᶠ p in 𝓝 A.center, ∀ hp : p ∈ A.O, CenterFam.Reads A p hz (d (A.glued p hp)) fun ζ => ζ * Complex.exp (G (l (A.𝓕.famPar p) (A.uOf p), ζ))

/-- **The local form of a function** on the space of buildings near the centre: `χ = F((ã, v), ũ)`, `F` satisfies `LevelSmoothOn` for a compact part of the core. -/
def CenterFam.HasLevelForm {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (A : CenterFam δ) (χ : Building H 3 (δ.δ 0).δ → W) : Prop :=
  ∃ (K : Set (NodedSurface.sigma A.Y).S) (𝒰 : Set (A.Par × A.CoreMap)) (F : A.Par → A.CoreMap → W), A.Core K ∧ LevelSmoothOn K 𝒰 F ∧ (A.𝓕.famPar A.center, A.uOf A.center) ∈ 𝒰 ∧
    ∀ᶠ p in 𝓝 A.center, ∀ hp : p ∈ A.O, χ (A.glued p hp) = F (A.𝓕.famPar p) (A.uOf p)

/-- The parameters may be taken in any vector space of finite dimension. -/
theorem CenterFam.HasDiscForm.of_finiteDimensional {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {z : (NodedSurface.sigma A.Y).S} {hz : z ∈ A.B.neg ∪ A.B.pos} {d : DiscFam δ}
    {K : Set (NodedSurface.sigma A.Y).S} {𝒰 : Set (A.Par × A.CoreMap)} {l : A.Par → A.CoreMap → Λ} {G : Λ × ℂ → ℂ} (hK : A.Core K) (hl : LevelSmoothOn K 𝒰 l) (hm : (A.𝓕.famPar A.center, A.uOf A.center) ∈ 𝒰)
    (hG : IsHolFam G (l (A.𝓕.famPar A.center) (A.uOf A.center))) (h : ∀ᶠ p in 𝓝 A.center, ∀ hp : p ∈ A.O, CenterFam.Reads A p hz (d (A.glued p hp)) fun ζ => ζ * Complex.exp (G (l (A.𝓕.famPar p) (A.uOf p), ζ))) :
    A.HasDiscForm hz d := by
  let e : Λ ≃L[ℝ] (Fin (Module.finrank ℝ Λ) → ℝ) := (Module.finBasis ℝ Λ).equivFunL
  refine ⟨_, K, 𝒰, fun b u => e (l b u), fun q => G (e.symm q.1, q.2), hK, hl.clm_comp e.toContinuousLinearMap, hm, hG.comp_par (π := e.symm) (e.symm_apply_apply _) (Eventually.of_forall fun _ => e.symm.contDiff.contDiffAt), ?_⟩
  refine h.mono fun p a hp => ?_
  have := a hp
  simpa only [e.symm_apply_apply] using this

/-! ## 4. The isomorphisms near the free punctures -/

theorem CenterFam.free_glued {p : A.Sp 0} (hp : p ∈ A.O) : (A.glued p hp).data.neg ∪ (A.glued p hp).data.pos = A.pr p '' (A.B.neg ∪ A.B.pos) := (image_union _ _ _).symm

theorem CenterFam.pr_center_injective {y y' : (NodedSurface.sigma A.Y).S} (h : A.pr A.center y = A.pr A.center y') : y = y' := by
  have h0 : ∀ c x, (gluePar A.center.1 c).at' x = 0 := fun c x => by rw [CenterFam.gluePar_center_zero]; rfl
  have hd : ∀ y, y ∈ MultiDisks.dom A.𝓕.𝔅.𝒟 (gluePar A.center.1) := fun y x hx => absurd (h0 _ x) hx
  refine ((MultiDisks.proj_eq_iff _ (hd y) (hd y')).1 h).resolve_right ?_
  rintro ⟨c, x, p, q, -, -, hx⟩
  exact hx.1 (h0 c x)

/-- The free punctures of the centre correspond to those of the second chart. -/
theorem CenterFam.exists_punct {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} (Φ₀ : Building.Iso (A.glued A.center A.center_mem) (X'.glued p₀' hp')) {z : (NodedSurface.sigma A.Y).S} (hz : z ∈ A.B.neg ∪ A.B.pos) :
    ∃ z' ∈ X'.B.neg ∪ X'.B.pos, Φ₀.φ.φ (A.pr A.center z) = X'.pr p₀' z' := by
  have h1 : A.pr A.center z ∈ (A.glued A.center A.center_mem).data.neg ∪ (A.glued A.center A.center_mem).data.pos := by rw [CenterFam.free_glued]; exact mem_image_of_mem _ hz
  have h2 := image_free Φ₀ h1
  rw [SFT.Perturbation.free_glued] at h2
  obtain ⟨z', a, b⟩ := h2
  exact ⟨z', a, b.symm⟩

variable {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (A.glued A.center A.center_mem) (X'.glued p₀' hp')}

/-- **The isomorphisms over the transition near a free puncture**: `Ψ_p([h_z⁻¹(w)]) = [h_{z'}⁻¹(κ(θ(p), w))]`, with an `IsHolFam` `κ` and the parameters `θ(p) = (ã, v, ξ)` of the isomorphisms. -/
theorem FamChange.exists_read (C : FamChange A X' hp' Φ₀) {z : (NodedSurface.sigma A.Y).S} (hz : z ∈ A.B.neg ∪ A.B.pos) {z' : (NodedSurface.sigma X'.Y).S} (hz' : z' ∈ X'.B.neg ∪ X'.B.pos)
    (h0 : Φ₀.φ.φ (A.pr A.center z) = X'.pr p₀' z') : ∃ (c : A.I) (κ : C.D.WSp c × ℂ → ℂ), IsHolFam κ (C.M.theta A.center c) ∧ (∀ᶠ w in 𝓝 (C.M.theta A.center c), κ (w, 0) = 0) ∧
      deriv (fun ζ => κ (C.M.theta A.center c, ζ)) 0 ≠ 0 ∧ ∀ᶠ p in 𝓝 A.center, ∀ hp : p ∈ A.O, IsCoord (fun ζ => κ (C.M.theta p c, ζ)) ∧
        ∀ (hq : C.f p ∈ X'.O) (Ψ : Building.Iso (A.glued p hp) (X'.glued (C.f p) hq)), C.Over hp hq Ψ → ∀ᶠ w in 𝓝 (0 : ℂ), Ψ.φ.φ (A.pr p ((A.𝓕.𝔅.free z hz).symm w)) = X'.pr (C.f p) ((X'.𝓕.𝔅.free z' hz').symm (κ (C.M.theta p c, w))) := by
  obtain ⟨c, y', rfl⟩ := exists_pre C.D.e z'
  obtain ⟨i, rfl, hl, hzi, -⟩ := C.D.free_pre hz'
  -- the puncture of `X`
  have k3 : C.S.ψ.φ (A.𝓕.T.pr (A.𝓕.parO A.center) c (C.D.y c i)) = X'.𝓕.T.pr (X'.𝓕.parO p₀') (C.D.e c) i.1 := (C.D.eq c _).trans (congrArg (Sigma.mk (C.D.e c)) ((C.D.start c).apply i))
  obtain rfl : z = ⟨c, C.D.y c i⟩ := CenterFam.pr_center_injective (Φ₀.φ.φ.injective (h0.trans ((C.start c _ _ _).2 k3).symm))
  have hxu : C.D.y c i ∉ (A.𝓕.S.G c).𝒟.union := A.𝓕.free_notMem_union hz ⟨0, mem_closedBall_self zero_le_one, CenterFam.free_symm_zero hz⟩
  set φ := pieceChart c (A.𝓕.𝔅.free _ hz) with hφd
  set ψ := pieceChart (C.D.e c) (X'.𝓕.𝔅.free _ hz') with hψd
  have cφ : ∀ {w : ℂ}, w ∈ closedBall (0 : ℂ) 1 → (⟨c, φ.symm w⟩ : (NodedSurface.sigma A.Y).S) = (A.𝓕.𝔅.free _ hz).symm w := fun hw => (pieceChart_free_symm A.𝓕.𝔅 hz hw).2
  have cψ : ∀ {w : ℂ}, w ∈ closedBall (0 : ℂ) 1 → (⟨C.D.e c, ψ.symm w⟩ : (NodedSurface.sigma X'.Y).S) = (X'.𝓕.𝔅.free _ hz').symm w := fun hw => (pieceChart_free_symm X'.𝓕.𝔅 hz' hw).2
  obtain ⟨f, f1, f2, f3, f4, f5⟩ := (C.D.g c).exists_fixedRead (C.D.start c) i hxu (pieceChart_isHolChart (A.𝓕.𝔅.free_hol _ hz)) ((pieceChart_source c _ _).2 (A.𝓕.𝔅.free_hol _ hz).1) (A.𝓕.𝔅.free_hol _ hz).2.1
    (pieceChart_isHolChart (X'.𝓕.𝔅.free_hol _ hz')) ((pieceChart_source (C.D.e c) _ _).2 (X'.𝓕.𝔅.free_hol _ hz').1) (X'.𝓕.𝔅.free_hol _ hz').2.1 (A.𝓕.free_agrees_near hz) (X'.𝓕.free_agrees_near hz')
  have hθ0 : C.M.theta A.center c = ((A.𝓕.parO A.center c).1, ptZero (C.D.y c)) := (congrArg (fun ξ => C.D.w X'.K (A.center, ξ) c) C.M.start).trans (C.D.w_base X'.K X'.pts_subset A.center_param c)
  have hθi : ∀ p, (C.M.theta p c).2 i = ptZero (C.D.y c) i := fun p => dif_neg fun h =>
    disjoint_left.1 ((X'.𝓕.T.isUniformizing (C.D.e c)).adm.disjoint _ _ hl) (mem_markLabel _ i) (X'.pts_subset h)
  rw [← hθ0] at f1 f2 f3 f4 f5
  obtain ⟨κ, k1, k2, k4, k5, k6⟩ := (⟨f1, f2⟩ : IsHolFam f (C.M.theta A.center c)).exists_inverse f3 f4
  have ht : Tendsto (fun p => C.M.theta p c) (𝓝 A.center) (𝓝 (C.M.theta A.center c)) := by
    have := ((contDiff_wB (D := C.D) (K' := X'.K) c).continuous.tendsto C.b₀).comp C.tendsto_parAt
    rw [← C.parAt_center] at this; exact this
  have f6 : ∀ᶠ w in 𝓝 (C.M.theta A.center c), ∀ᶠ ζ in 𝓝 (0 : ℂ), _ := eventually_slices f5
  refine ⟨c, κ, k1, k2, k4, ?_⟩
  filter_upwards [ht.eventually f6, ht.eventually (k1.eventually_isCoord k2 k4), ht.eventually (eventually_slices k6)] with p a2 a3 a4 hp
  refine ⟨a3, fun hq Ψ hΨ => ?_⟩
  filter_upwards [a3.tendsto.eventually a2, a4, a3.tendsto.eventually (closedBall_mem_nhds (0 : ℂ) one_pos), closedBall_mem_nhds (0 : ℂ) one_pos] with w b1 b2 b3 b4
  have b5 := (b1 (hθi p)).2
  rw [b2] at b5
  rw [← cφ b4, ← cψ b3]
  exact (hΨ c _ _).2 b5.symm

/-! ## 5. The change of the chart -/

/-- **The local form does not depend on the chart.**  Let `d` be invariant on `V`, and of the local form near the point `p₀'` of the chart `X'`.  Then it is of the local form near the centre of every
chart `X` whose centre is isomorphic to `Ψ'(p₀')`, at the corresponding puncture. -/
theorem CenterFam.HasDiscForm.of_chart (C : FamChange A X' hp' Φ₀) {V : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ} (hd : Natural V d) (hV : ∀ᶠ p in 𝓝 A.center, ∀ hp : p ∈ A.O, A.glued p hp ∈ V)
    {z : (NodedSurface.sigma A.Y).S} (hz : z ∈ A.B.neg ∪ A.B.pos) {z' : (NodedSurface.sigma X'.Y).S} (hz' : z' ∈ X'.B.neg ∪ X'.B.pos) (h0 : Φ₀.φ.φ (A.pr A.center z) = X'.pr p₀' z') (h : SFT.Perturbation.HasDiscForm X' p₀' hz' d) :
    A.HasDiscForm hz d := by
  obtain ⟨m, K', 𝒰', l', G', hK', hv', hl', hm', hG', hr⟩ := h
  obtain ⟨c, κ, k1, k2, k3, k4⟩ := C.exists_read hz hz' h0
  obtain ⟨W, hW, hκW⟩ := k1.exists_log k2 k3
  obtain ⟨K₁, 𝒰₁, F₁, a1, a2, a3⟩ := C.exists_pull hK' hv' hl' hm'
  obtain ⟨K₂, 𝒰₂, F₂, b1, b2, b3⟩ := C.exists_theta c
  have hdom : IsDom (K₁ ∪ K₂) (𝒰₁ ∩ 𝒰₂) := (a2.superset subset_union_left).dom.inter (b2.superset subset_union_right).dom
  have hl : LevelSmoothOn (K₁ ∪ K₂) (𝒰₁ ∩ 𝒰₂) fun (b : A.Par) (u : A.CoreMap) => (F₁ b u, F₂ b u) :=
    ((a2.superset subset_union_left).mono hdom inter_subset_left).prodMk ((b2.superset subset_union_right).mono hdom inter_subset_right)
  obtain ⟨m1, -, m2⟩ := a3.self_of_nhds A.center_mem
  obtain ⟨n1, n2⟩ := b3.self_of_nhds
  rw [C.f_center] at m2
  have w1 : IsHolFam W (F₁ (A.𝓕.famPar A.center) (A.uOf A.center), F₂ (A.𝓕.famPar A.center) (A.uOf A.center)).2 := by rw [← n2]; exact hW
  have w2 : IsHolFam κ (F₁ (A.𝓕.famPar A.center) (A.uOf A.center), F₂ (A.𝓕.famPar A.center) (A.uOf A.center)).2 := by rw [← n2]; exact k1
  have w3 : IsHolFam G' (F₁ (A.𝓕.famPar A.center) (A.uOf A.center), F₂ (A.𝓕.famPar A.center) (A.uOf A.center)).1 := by rw [← m2]; exact hG'
  have w4 : κ ((F₁ (A.𝓕.famPar A.center) (A.uOf A.center), F₂ (A.𝓕.famPar A.center) (A.uOf A.center)).2, 0) = 0 := by rw [← n2]; exact k2.self_of_nhds
  have hκ' : IsHolFam (fun q : ((Fin m → ℝ) × C.D.WSp c) × ℂ => κ (q.1.2, q.2)) (F₁ (A.𝓕.famPar A.center) (A.uOf A.center), F₂ (A.𝓕.famPar A.center) (A.uOf A.center)) :=
    w2.comp_par (π := Prod.snd) rfl (Eventually.of_forall fun _ => contDiffAt_snd)
  refine CenterFam.HasDiscForm.of_finiteDimensional (G := fun q : ((Fin m → ℝ) × C.D.WSp c) × ℂ => W (q.1.2, q.2) + G' (q.1.1, κ (q.1.2, q.2))) (a1.union b1) hl ⟨m1, n1⟩
    ((w1.comp_par (π := Prod.snd) rfl (Eventually.of_forall fun _ => contDiffAt_snd)).add (IsHolFam.comp (π := Prod.fst) rfl w3 (Eventually.of_forall fun _ => contDiffAt_fst) hκ' w4)) ?_
  have ht : Tendsto (fun p => C.M.theta p c) (𝓝 A.center) (𝓝 (C.M.theta A.center c)) := by
    have := ((contDiff_wB (D := C.D) (K' := X'.K) c).continuous.tendsto C.b₀).comp C.tendsto_parAt
    rw [← C.parAt_center] at this; exact this
  filter_upwards [C.eventually_iso, k4, a3, b3, hV, eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually hr), ht.eventually (eventually_slices hκW)] with p e0 e1 e2 e3 e4 e5 e6 hp
  obtain ⟨-, -, hq, Ψ, hΨ⟩ := e0 hp
  obtain ⟨i1, i2⟩ := e1 hp
  have i2 := i2 hq Ψ hΨ
  have j1 := CenterFam.Reads.pull (hz := hz) Ψ.φ i1 i2 (e5 hp hq)
  have j2 : CenterFam.Reads A p hz (d (A.glued p hp)) fun w => κ (C.M.theta p c, w) * Complex.exp (G' (l' (X'.𝓕.famPar (C.f p)) (SFT.Perturbation.uOf (C.f p)), κ (C.M.theta p c, w))) := by
    obtain ⟨h1, h2, h3⟩ := j1
    exact ⟨h1, (hd _ _ Ψ (e4 hp) _ (by rw [CenterFam.free_glued]; exact mem_image_of_mem _ hz)).symm.trans h2, h3⟩
  have j3 := j2.isCoord
  have j4 : (fun ζ => ζ * Complex.exp (W ((F₁ (A.𝓕.famPar p) (A.uOf p), F₂ (A.𝓕.famPar p) (A.uOf p)).2, ζ) + G' ((F₁ (A.𝓕.famPar p) (A.uOf p), F₂ (A.𝓕.famPar p) (A.uOf p)).1, κ ((F₁ (A.𝓕.famPar p) (A.uOf p), F₂ (A.𝓕.famPar p) (A.uOf p)).2, ζ)))) =ᶠ[𝓝 0]
      fun w => κ (C.M.theta p c, w) * Complex.exp (G' (l' (X'.𝓕.famPar (C.f p)) (SFT.Perturbation.uOf (C.f p)), κ (C.M.theta p c, w))) := by
    filter_upwards [e6] with ζ hζ
    have q1 := (e2 hp).2.2
    have q2 := e3.2
    change ζ * Complex.exp (W (F₂ (A.𝓕.famPar p) (A.uOf p), ζ) + G' (F₁ (A.𝓕.famPar p) (A.uOf p), κ (F₂ (A.𝓕.famPar p) (A.uOf p), ζ))) = _
    rw [← q1, ← q2, Complex.exp_add, ← mul_assoc]
    exact congrArg (fun t => t * Complex.exp (G' (l' (X'.𝓕.famPar (C.f p)) (SFT.Perturbation.uOf (C.f p)), κ (C.M.theta p c, ζ)))) hζ.symm
  exact j2.congr (j3.congr j4) (sameDisc_of_eventuallyEq j4.symm)

/-- **The same for functions** which are invariant under isomorphisms. -/
theorem CenterFam.HasLevelForm.of_chart {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (C : FamChange A X' hp' Φ₀) {V : Set (Building H 3 (δ.δ 0).δ)} {χ : Building H 3 (δ.δ 0).δ → W}
    (hχ : ∀ α β, Nonempty (Building.Iso α β) → α ∈ V → χ β = χ α) (hV : ∀ᶠ p in 𝓝 A.center, ∀ hp : p ∈ A.O, A.glued p hp ∈ V) (h : SFT.Perturbation.HasLevelForm X' p₀' χ) : A.HasLevelForm χ := by
  obtain ⟨K', 𝒰', F', hK', hv', hl', hm', hr⟩ := h
  obtain ⟨K₁, 𝒰₁, F₁, a1, a2, a3⟩ := C.exists_pull hK' hv' hl' hm'
  refine ⟨K₁, 𝒰₁, F₁, a1, a2, (a3.self_of_nhds A.center_mem).1, ?_⟩
  filter_upwards [C.eventually_iso, a3, hV, eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually hr)] with p e1 e2 e4 e5 hp
  obtain ⟨-, -, hq, Ψ, -⟩ := e1 hp
  exact (hχ _ _ ⟨Ψ⟩ (e4 hp)).symm.trans ((e5 hp hq).trans (e2 hp).2.2)

end SFT.Perturbation
