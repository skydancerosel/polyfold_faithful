import SFT.Perturbation.DiscFieldForm

/-!
# Fields of discs on the space of buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 12 and Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.7 and Theorem 2.19.

A field of discs on an open invariant set `V` of buildings chooses at every free puncture a class of holomorphic coordinates up to constant factors, invariantly under isomorphisms, which is in the charts of
the local form `HasDiscForm`: `[ζ ↦ ζ exp G(λ, ζ)]` with `λ` smooth on every level.

* `IsLevelOpen`, `IsLevelFun`, **`IsDiscField`**.  `IsDiscField.of_exists`: it is sufficient to have at every building of `V` one chart, and one point of it, with the local form.
* `Reads.comb`, **`HasDiscForm.comb`**, **`IsDiscField.comb`**: affine combinations `∏ h_i^{χ_i}` with functions `χ_i`, `∑ χ_i = 1`, where the field `d_i` is needed only near the support of `χ_i`.
* **`exists_isDiscField`**: over a closed manifold every building has a neighbourhood with a field of discs.  At the centre of a full chart the discs of the family are averaged over the automorphisms.
* **`exists_nodalDiscs`**, `HasDiscForm.exists_common`: germs `ζ exp G_x(λ, ζ)` at the nodal points `x` give a family `NodalDiscs` for `λ` near `λ₀`, with the same discs, as it is used in `exists_varyGluing`.
* `exists_isDiscField_ellipsoid`: an example.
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

/-! ## 1. Classes of coordinates -/

section Disc

variable {X Y Z : NodedSurface} {x : X.S} {ι : Type*} [Fintype ι]

/-- Terms with weight `0` do not matter. -/
theorem DiscAt.comb_congr_weight {w : ι → ℝ} {d d' : ι → DiscAt X x} (h : ∀ i, w i = 0 ∨ d i = d' i) : DiscAt.comb w d = DiscAt.comb w d' := by
  unfold DiscAt.comb
  refine congrArg DiscAt.mk (Subtype.ext (funext fun y => ?_))
  change Perturbation.comb w _ _ = Perturbation.comb w _ _
  unfold Perturbation.comb
  refine congrArg (fun t => _ * Complex.exp t) (Finset.sum_congr rfl fun i _ => ?_)
  rcases h i with h | h
  · simp [h]
  · exact congrArg (fun t : DiscAt X x => (w i : ℂ) * logU (fun z => (Quotient.out (s := coordSetoid X x) t).1 ((exists_isHolChart X x).choose.symm z)) _) h

/-- Another order of the terms. -/
theorem DiscAt.comb_reindex (σ : ι ≃ ι) (w : ι → ℝ) (d : ι → DiscAt X x) : DiscAt.comb (fun i => w (σ i)) (fun i => d (σ i)) = DiscAt.comb w d := by
  unfold DiscAt.comb
  refine congrArg DiscAt.mk (Subtype.ext (funext fun y => ?_))
  change Perturbation.comb _ _ _ = Perturbation.comb w _ _
  unfold Perturbation.comb
  exact congrArg (fun t => _ * Complex.exp t) (Equiv.sum_comp σ fun i => (w i : ℂ) * logU (fun z => (d i).out.1 ((exists_isHolChart X x).choose.symm z)) _)

theorem DiscAt.pull_trans (e : X.Iso Y) (e' : Y.Iso Z) (d : DiscAt Z (e'.φ (e.φ x))) : DiscAt.pull e (DiscAt.pull e' d) = DiscAt.pull (x := x) (e.trans e') d := by
  obtain ⟨h, rfl⟩ := Quotient.exists_rep d
  rfl

/-- The pullback of a family of classes depends only on the values of the isomorphism. -/
theorem DiscAt.pull_congr {e e' : X.Iso Y} (h : ∀ y, e.φ y = e'.φ y) (D : ∀ y : Y.S, DiscAt Y y) : DiscAt.pull e (D (e.φ x)) = DiscAt.pull e' (D (e'.φ x)) := by
  obtain rfl : e = e' := by ext y; exact h y
  rfl

/-- Every class has a representative `ζ exp L(ζ)` in a given coordinate. -/
theorem DiscAt.exists_exp {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) (d : DiscAt X x) :
    ∃ (L : ℂ → ℂ) (_ : AnalyticAt ℂ L 0) (hk : IsCoord fun ζ => ζ * Complex.exp (L ζ)), d = DiscAt.mk (CoordAt.ofIsCoord hφ hk) := by
  obtain ⟨h, rfl⟩ := Quotient.exists_rep d
  obtain ⟨h1, -, h3⟩ := (h.isCoord hφ).normal
  have h4 : IsCoord fun ζ => ζ * Complex.exp (logU (fun z => h.1 (φ.symm z)) ζ) := isCoord_mul_exp (a := 1) one_ne_zero h1 (Eventually.of_forall fun z => (one_mul _).symm)
  refine ⟨_, h1, h4, DiscAt.mk_eq.2 ⟨_, (h.isCoord hφ).2.2, ?_⟩⟩
  filter_upwards [(tendsto_chart hφ).eventually h3, eventually_left_inv hφ] with y a b
  rw [b] at a
  exact a

end Disc

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

variable {X X' : ChartData δ}

/-! ## 2. Affine combinations in a chart -/

/-- **The combination in the disc of the family**: classes given by `ζ exp g_i(ζ)` give `ζ exp (∑ w_i g_i(ζ))`. -/
theorem Reads.comb {ι : Type*} [Fintype ι] {p : X.Sp 0} {z : (NodedSurface.sigma X.Y).S} {hz : z ∈ X.B.neg ∪ X.B.pos} {D : ι → ∀ ζ : (surf X p).S, DiscAt (surf X p) ζ} {w : ι → ℝ} (hw : ∑ i, w i = 1)
    {g : ι → ℂ → ℂ} (hg : ∀ i, AnalyticAt ℂ (g i) 0) (h : ∀ i, w i = 0 ∨ Reads X p hz (D i) fun ζ => ζ * Complex.exp (g i ζ)) :
    Reads X p hz (fun ζ => DiscAt.comb w fun i => D i ζ) fun ζ => ζ * Complex.exp (∑ i, (w i : ℂ) * g i ζ) := by
  obtain ⟨φ, a, b, c⟩ := exists_discChart p hz
  have hk : ∀ {g : ℂ → ℂ}, AnalyticAt ℂ g 0 → IsCoord fun ζ => ζ * Complex.exp (g ζ) := fun hg => isCoord_mul_exp (a := 1) one_ne_zero hg (Eventually.of_forall fun z => (one_mul _).symm)
  have h1 := hk (analyticAt_sum w hg)
  refine (reads_iff a b c).2 ⟨h1, ?_⟩
  refine (DiscAt.comb_congr_weight (d' := fun i => DiscAt.mk (CoordAt.ofIsCoord a (hk (hg i)))) fun i => (h i).imp id fun h => ((reads_iff a b c).1 h).2).trans ?_
  exact DiscAt.comb_eq a hw (CoordAt.ofChart a) _ (c := fun _ => 1) (fun _ => one_ne_zero) hg (fun i => Eventually.of_forall fun y => (one_mul _).symm) _ (Eventually.of_forall fun y => rfl)

/-- Finitely many functions which are smooth on every level form one such function. -/
theorem exists_common {ι : Type} [Fintype ι] {W : ι → Type} [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)] {p₀ : X.Sp 0} {K : ι → Set (NodedSurface.sigma X.Y).S}
    {𝒰 : ι → Set (ParOf X × CoreMap X)} {l : ∀ i, ParOf X → CoreMap X → W i} (h : ∀ i, Core X (K i) ∧ Visible X (K i) p₀ ∧ LevelSmoothOn (K i) (𝒰 i) (l i) ∧ (X.𝓕.famPar p₀, uOf p₀) ∈ 𝒰 i) :
    Core X (⋃ i, K i) ∧ Visible X (⋃ i, K i) p₀ ∧ LevelSmoothOn (⋃ i, K i) {q | ∀ i, q ∈ 𝒰 i} (fun b u i => l i b u) := by
  have h1 : ∀ i, LevelSmoothOn (⋃ i, K i) (𝒰 i) (l i) := fun i => (h i).2.2.1.superset (subset_iUnion K i)
  have h2 : IsDom (⋃ i, K i) {q | ∀ i, q ∈ 𝒰 i} := IsDom.forall fun i => (h1 i).dom
  refine ⟨⟨isCompact_iUnion fun i => (h i).1.1, fun x hx => ?_⟩, ?_, LevelSmoothOn.pi h2 fun i => (h1 i).mono h2 fun q hq => hq i⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx; exact (h i).1.2 x hi
  · filter_upwards [eventually_all.2 fun i => (h i).2.1] with p a hp x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx; exact a i hp x hi

/-- The combination of fields of discs with functions as weights. -/
def combFam {ι : Type*} [Fintype ι] (χ : ι → Building H 3 (δ.δ 0).δ → ℝ) (d : ι → DiscFam δ) : DiscFam δ := fun α ζ => DiscAt.comb (fun i => χ i α) fun i => d i α ζ

/-- **Affine combinations have the local form.**  Near `p₀` a field `d_i` without a local form must have the weight `0`. -/
theorem HasDiscForm.comb {ι : Type} [Fintype ι] {p₀ : X.Sp 0} (hp₀ : p₀ ∈ X.O) {z : (NodedSurface.sigma X.Y).S} {hz : z ∈ X.B.neg ∪ X.B.pos} {χ : ι → Building H 3 (δ.δ 0).δ → ℝ} {d : ι → DiscFam δ}
    (hχ : ∀ i, HasLevelForm X p₀ (χ i)) (hs : ∀ᶠ p in 𝓝 p₀, ∀ hp : p ∈ X.O, ∑ i, χ i (X.glued p hp) = 1)
    (h : ∀ i, HasDiscForm X p₀ hz (d i) ∨ ∀ᶠ p in 𝓝 p₀, ∀ hp : p ∈ X.O, χ i (X.glued p hp) = 0) : HasDiscForm X p₀ hz (combFam χ d) := by
  have h' : ∀ i, ∃ (m : ℕ) (K : Set (NodedSurface.sigma X.Y).S) (𝒰 : Set (ParOf X × CoreMap X)) (l : ParOf X → CoreMap X → (Fin m → ℝ)) (G : (Fin m → ℝ) × ℂ → ℂ),
      (Core X K ∧ Visible X K p₀ ∧ LevelSmoothOn K 𝒰 l ∧ (X.𝓕.famPar p₀, uOf p₀) ∈ 𝒰) ∧ IsHolFam G (l (X.𝓕.famPar p₀) (uOf p₀)) ∧
      ∀ᶠ p in 𝓝 p₀, ∀ hp : p ∈ X.O, χ i (X.glued p hp) = 0 ∨ Reads X p hz (d i (X.glued p hp)) fun ζ => ζ * Complex.exp (G (l (X.𝓕.famPar p) (uOf p), ζ)) := fun i => by
    rcases h i with ⟨m, K, 𝒰, l, G, a1, a2, a3, a4, a5, a6⟩ | h
    · exact ⟨m, K, 𝒰, l, G, ⟨a1, a2, a3, a4⟩, a5, a6.mono fun p a hp => Or.inr (a hp)⟩
    · exact ⟨0, ∅, univ, fun _ _ => 0, fun _ => 0, ⟨core_empty X, visible_empty p₀, levelSmoothOn_const _, mem_univ _⟩, .const 0, h.mono fun p a hp => Or.inl (a hp)⟩
  choose m K 𝒰 l G a1 a2 a3 using h'
  choose K' 𝒰' F b1 b2 b3 b4 b5 using hχ
  have c1 := exists_common a1
  have c2 := exists_common (W := fun _ => ℝ) fun i => ⟨b1 i, b2 i, b3 i, b4 i⟩
  have hdom := (c1.2.2.superset (subset_union_left (t := ⋃ i, K' i))).dom.inter (c2.2.2.superset (subset_union_right (s := ⋃ i, K i))).dom
  have hl := ((c1.2.2.superset (subset_union_left (t := ⋃ i, K' i))).mono hdom inter_subset_left).prodMk ((c2.2.2.superset (subset_union_right (s := ⋃ i, K i))).mono hdom inter_subset_right)
  have hG : IsHolFam (fun q : ((∀ i, Fin (m i) → ℝ) × (ι → ℝ)) × ℂ => ∑ i, (q.1.2 i : ℂ) * G i (q.1.1 i, q.2)) (fun i => l i (X.𝓕.famPar p₀) (uOf p₀), fun i => F i (X.𝓕.famPar p₀) (uOf p₀)) := by
    refine IsHolFam.sum _ fun i _ => IsHolFam.mul (.of_par (f := fun w : (∀ i, Fin (m i) → ℝ) × (ι → ℝ) => (w.2 i : ℂ)) (Eventually.of_forall fun w => ?_)) ((a2 i).comp_par (π := fun w : (∀ i, Fin (m i) → ℝ) × (ι → ℝ) => w.1 i) rfl
      (Eventually.of_forall fun w => (show ContDiff ℝ ∞ fun w : (∀ i, Fin (m i) → ℝ) × (ι → ℝ) => w.1 i from (contDiff_pi.1 contDiff_fst) i).contDiffAt))
    exact (Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ i).comp contDiff_snd)).contDiffAt
  refine HasDiscForm.of_finiteDimensional (c1.1.union c2.1) (c1.2.1.union c2.2.1) hl ⟨fun i => (a1 i).2.2.2, b4⟩ hG ?_
  have e1 : ∀ i, ∀ᶠ p in 𝓝 p₀, AnalyticAt ℂ (fun ζ => G i (l i (X.𝓕.famPar p) (uOf p), ζ)) 0 := fun i => by
    have t : Tendsto (fun p : X.Sp 0 => l i (X.𝓕.famPar p) (uOf p)) (𝓝 p₀) (𝓝 (l i (X.𝓕.famPar p₀) (uOf p₀))) :=
      ((a1 i).2.2.1.contDiffAt le_rfl (Change.isFam_uOf X (a1 i).1 hp₀) (a1 i).2.2.2).continuousAt
    exact t.eventually (a2 i).analyticAt
  filter_upwards [hs, eventually_all.2 e1, eventually_all.2 a3, eventually_all.2 b5] with p f1 f2 f3 f4 hp
  have f5 := Reads.comb (D := fun i => d i (X.glued p hp)) (f1 hp) f2 fun i => f3 i hp
  refine f5.congr (f5.isCoord.congr ?_) (sameDisc_of_eventuallyEq ?_) <;>
  · refine Eventually.of_forall fun ζ => congrArg (fun t => ζ * Complex.exp t) (Finset.sum_congr rfl fun i _ => ?_)
    simp only [f4 i hp]

/-! ## 3. Fields of discs -/

/-- An invariant set of buildings which is open in the charts. -/
structure IsLevelOpen (V : Set (Building H 3 (δ.δ 0).δ)) : Prop where
  invariant : IsoInvariant V
  near : ∀ X : ChartData δ, X.glued X.center X.center_mem ∈ V → ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, X.glued p hp ∈ V

/-- **A function on `V` which is smooth on every level**: invariant, and of the local form in the charts at the points of `V`. -/
structure IsLevelFun {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (V : Set (Building H 3 (δ.δ 0).δ)) (χ : Building H 3 (δ.δ 0).δ → W) : Prop where
  invariant : ∀ α β, Nonempty (Building.Iso α β) → α ∈ V → χ β = χ α
  form : ∀ X : ChartData δ, X.glued X.center X.center_mem ∈ V → HasLevelForm X X.center χ

/-- **A field of discs on `V`**: a class of coordinates at every free puncture of the buildings of `V`, invariant under isomorphisms, with the local form `ζ exp G(λ((ã, v), ũ), ζ)` in every chart
whose centre is in `V`. -/
structure IsDiscField (V : Set (Building H 3 (δ.δ 0).δ)) (d : DiscFam δ) : Prop extends IsLevelOpen V where
  natural : Natural V d
  form : ∀ X : ChartData δ, X.glued X.center X.center_mem ∈ V → ∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), HasDiscForm X X.center hz d

/-- Restriction to a smaller open set. -/
theorem IsDiscField.mono {V V' : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ} (h : IsDiscField V d) (hV : IsLevelOpen V') (hs : V' ⊆ V) : IsDiscField V' d :=
  ⟨hV, fun α β Φ hα => h.natural α β Φ (hs hα), fun X hX => h.form X (hs hX)⟩

/-- **One chart at every building is sufficient**, for the open sets. -/
theorem IsLevelOpen.of_exists [CompactSpace Q] {V : Set (Building H 3 (δ.δ 0).δ)} (hV : IsoInvariant V)
    (h : ∀ α ∈ V, ∃ (X : ChartData δ) (p₀ : X.Sp 0) (hp₀ : p₀ ∈ X.O), Nonempty (Building.Iso α (X.glued p₀ hp₀)) ∧ ∀ᶠ p in 𝓝 p₀, ∀ hp : p ∈ X.O, X.glued p hp ∈ V) : IsLevelOpen V := by
  refine ⟨hV, fun X hX => ?_⟩
  obtain ⟨X', p₀', hp', ⟨Φ₀⟩, hn⟩ := h _ hX
  obtain ⟨C⟩ := Change.nonempty hp' Φ₀
  filter_upwards [C.eventually_iso, eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually hn)] with p a b hp
  obtain ⟨-, -, hq, Ψ, -⟩ := a hp
  exact hV _ _ ⟨Ψ.symm⟩ (b hp hq)

/-- **One chart at every building is sufficient.**  Let `d` be invariant on `V`.  If every building of `V` is isomorphic to some `Ψ(p₀)`, for a chart in which `V` contains a neighbourhood of `p₀` and `d` has the
local form near `p₀`, then `d` is a field of discs on `V`. -/
theorem IsDiscField.of_exists [CompactSpace Q] {V : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ} (hV : IsoInvariant V) (hd : Natural V d)
    (h : ∀ α ∈ V, ∃ (X : ChartData δ) (p₀ : X.Sp 0) (hp₀ : p₀ ∈ X.O), Nonempty (Building.Iso α (X.glued p₀ hp₀)) ∧ (∀ᶠ p in 𝓝 p₀, ∀ hp : p ∈ X.O, X.glued p hp ∈ V) ∧
      ∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), HasDiscForm X p₀ hz d) : IsDiscField V d := by
  have h1 : IsLevelOpen V := .of_exists hV fun α hα => let ⟨X, p₀, hp₀, a, b, _⟩ := h α hα; ⟨X, p₀, hp₀, a, b⟩
  refine ⟨h1, hd, fun X hX z hz => ?_⟩
  obtain ⟨X', p₀', hp', ⟨Φ₀⟩, -, hf⟩ := h _ hX
  obtain ⟨C⟩ := Change.nonempty hp' Φ₀
  obtain ⟨z', hz', h0⟩ := exists_punct Φ₀ hz
  exact (hf z' hz').change C hd (h1.near X hX) hz hz' h0

/-- The same for functions. -/
theorem IsLevelFun.of_exists [CompactSpace Q] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {V : Set (Building H 3 (δ.δ 0).δ)} {χ : Building H 3 (δ.δ 0).δ → W} (hV : IsLevelOpen V)
    (hχ : ∀ α β, Nonempty (Building.Iso α β) → α ∈ V → χ β = χ α)
    (h : ∀ α ∈ V, ∃ (X : ChartData δ) (p₀ : X.Sp 0) (hp₀ : p₀ ∈ X.O), Nonempty (Building.Iso α (X.glued p₀ hp₀)) ∧ HasLevelForm X p₀ χ) : IsLevelFun V χ := by
  refine ⟨hχ, fun X hX => ?_⟩
  obtain ⟨X', p₀', hp', ⟨Φ₀⟩, hf⟩ := h _ hX
  obtain ⟨C⟩ := Change.nonempty hp' Φ₀
  exact hf.change C hχ (hV.near X hX)

/-- Every building is the centre of a chart. -/
theorem exists_center [CompactSpace Q] (α : Building H 3 (δ.δ 0).δ) : ∃ X : ChartData δ, X.IsFull ∧ Nonempty (Building.Iso α (X.glued X.center X.center_mem)) := by
  obtain ⟨X, -, ⟨e⟩, -, h⟩ := α.exists_full_chartData δ Neck.isCutoff_stdCutoff
  obtain ⟨Φ, -⟩ := X.exists_isoCenter
  exact ⟨X, h, ⟨e.symm.trans Φ⟩⟩

/-- **Affine combinations of fields of discs with cut-off functions.**  Let `d_i` be a field of discs on `U_i`, and let `χ_i` be functions on `V`, smooth on every level, with `∑ χ_i = 1`.  If every building of
`V` is in `U_i` or has a neighbourhood on which `χ_i = 0`, then `∏ h_i^{χ_i}` is a field of discs on `V`. -/
theorem IsDiscField.comb [CompactSpace Q] {ι : Type} [Fintype ι] {V : Set (Building H 3 (δ.δ 0).δ)} (hV : IsLevelOpen V) {U : ι → Set (Building H 3 (δ.δ 0).δ)} {d : ι → DiscFam δ} (hd : ∀ i, IsDiscField (U i) (d i))
    {χ : ι → Building H 3 (δ.δ 0).δ → ℝ} (hχ : ∀ i, IsLevelFun V (χ i)) (hs : ∀ α ∈ V, ∑ i, χ i α = 1)
    (hsupp : ∀ i, ∀ X : ChartData δ, X.glued X.center X.center_mem ∈ V → X.glued X.center X.center_mem ∈ U i ∨ ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, χ i (X.glued p hp) = 0) :
    IsDiscField V (combFam χ d) := by
  have h1 : ∀ i, ∀ α ∈ V, χ i α = 0 ∨ α ∈ U i := fun i α hα => by
    obtain ⟨X, -, ⟨e⟩⟩ := exists_center α
    have hX := hV.invariant _ _ ⟨e⟩ hα
    rcases hsupp i X hX with h | h
    · exact Or.inr ((hd i).invariant _ _ ⟨e.symm⟩ h)
    · exact Or.inl (((hχ i).invariant _ _ ⟨e.symm⟩ hX).trans (h.self_of_nhds X.center_mem))
  refine ⟨hV, fun α β Φ hα ζ hζ => ?_, fun X hX z hz => ?_⟩
  · have h2 : (fun i => χ i β) = fun i => χ i α := funext fun i => (hχ i).invariant _ _ ⟨Φ⟩ hα
    change DiscAt.pull Φ.φ (DiscAt.comb (fun i => χ i β) fun i => d i β (Φ.φ.φ ζ)) = DiscAt.comb (fun i => χ i α) fun i => d i α ζ
    rw [h2, DiscAt.pull_comb _ (hs α hα)]
    exact DiscAt.comb_congr_weight fun i => (h1 i α hα).imp id fun h => (hd i).natural _ _ Φ h ζ hζ
  · refine HasDiscForm.comb X.center_mem (fun i => (hχ i).form X hX) ((hV.near X hX).mono fun p a hp => hs _ (a hp)) fun i => ?_
    exact (hsupp i X hX).imp (fun h => (hd i).form X h z hz) id

/-! ## 4. Existence at every building -/

section Average

attribute [local instance] marksFintype

variable (X)

instance : Finite X.Aut := Building.finite_aut le_rfl (fun o => ((δ.δ 0).pos o).le) (δ.δ 0).lt (bld X.hB)

/-- The automorphisms form a finite set. -/
@[instance_reducible] def autFintype : Fintype X.Aut := Fintype.ofFinite _

attribute [local instance] autFintype

open Classical in
/-- The discs of the family at the free punctures of the centre. -/
def baseDisc (z : (NodedSurface.sigma X.Y).S) : DiscAt (NodedSurface.sigma X.Y) z :=
  if h : z ∈ X.B.neg ∪ X.B.pos then DiscAt.mk (CoordAt.ofChart (X.𝓕.𝔅.free_hol z h)) else Classical.arbitrary _

/-- **The averages of the discs over the automorphisms** of the centre. -/
def avgDisc (z : (NodedSurface.sigma X.Y).S) : DiscAt (NodedSurface.sigma X.Y) z :=
  DiscAt.comb (fun _ : X.Aut => (Fintype.card X.Aut : ℝ)⁻¹) fun g => DiscAt.pull g.φ (baseDisc X (g.φ.φ z))

theorem sum_avg : ∑ _ : X.Aut, (Fintype.card X.Aut : ℝ)⁻¹ = 1 := by
  have : Nonempty X.Aut := ⟨Building.Iso.refl _⟩
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- The composition with an automorphism permutes the automorphisms. -/
def autEquiv (f : X.Aut) : X.Aut ≃ X.Aut where
  toFun g := f.trans g
  invFun g := f.symm.trans g
  left_inv g := Building.Iso.ext (NodedSurface.Iso.ext fun y => congrArg g.φ.φ (f.φ.φ.apply_symm_apply y))
  right_inv g := Building.Iso.ext (NodedSurface.Iso.ext fun y => congrArg g.φ.φ (f.φ.φ.symm_apply_apply y))

/-- **The averages are invariant.** -/
theorem pull_avgDisc (f : X.Aut) (z : (NodedSurface.sigma X.Y).S) : DiscAt.pull f.φ (avgDisc X (f.φ.φ z)) = avgDisc X z := by
  unfold avgDisc
  rw [DiscAt.pull_comb _ (sum_avg X)]
  refine (congrArg (DiscAt.comb _) (funext fun g => ?_)).trans (DiscAt.comb_reindex (autEquiv X f) (fun _ => (Fintype.card X.Aut : ℝ)⁻¹) fun g => DiscAt.pull g.φ (baseDisc X (g.φ.φ z)))
  exact DiscAt.pull_trans f.φ g.φ (baseDisc X (g.φ.φ (f.φ.φ z)))

/-- The averages are `ζ exp L_z(ζ)` in the discs of the family. -/
theorem exists_avgGerm : ∃ L : (NodedSurface.sigma X.Y).S → ℂ → ℂ, ∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), AnalyticAt ℂ (L z) 0 ∧
    ∃ hk : IsCoord fun ζ => ζ * Complex.exp (L z ζ), avgDisc X z = DiscAt.mk (CoordAt.ofIsCoord (X.𝓕.𝔅.free_hol z hz) hk) := by
  have h : ∀ z, ∃ L : ℂ → ℂ, ∀ hz : z ∈ X.B.neg ∪ X.B.pos, AnalyticAt ℂ L 0 ∧ ∃ hk : IsCoord fun ζ => ζ * Complex.exp (L ζ), avgDisc X z = DiscAt.mk (CoordAt.ofIsCoord (X.𝓕.𝔅.free_hol z hz) hk) := fun z => by
    by_cases hz : z ∈ X.B.neg ∪ X.B.pos
    · obtain ⟨L, a, b, c⟩ := DiscAt.exists_exp (X.𝓕.𝔅.free_hol z hz) (avgDisc X z)
      exact ⟨L, fun _ => ⟨a, b, c⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose L hL using h
  exact ⟨L, hL⟩

variable {X}

/-- Classes with given coordinates at the free punctures of a glued surface. -/
theorem exists_family (p : X.Sp 0) {k : (NodedSurface.sigma X.Y).S → ℂ → ℂ} (hk : ∀ z ∈ X.B.neg ∪ X.B.pos, IsCoord (k z)) :
    ∃ D : ∀ ζ : (surf X p).S, DiscAt (surf X p) ζ, ∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), Reads X p hz D (k z) := by
  have h : ∀ ζ : (surf X p).S, ∃ d : DiscAt (surf X p) ζ, ∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), X.pr p z = ζ → ∀ D : ∀ ζ : (surf X p).S, DiscAt (surf X p) ζ, D ζ = d → Reads X p hz D (k z) := fun ζ => by
    by_cases h : ∃ z ∈ X.B.neg ∪ X.B.pos, X.pr p z = ζ
    · obtain ⟨z, hz, rfl⟩ := h
      obtain ⟨d, hd⟩ := exists_disc (p := p) hz (hk z hz)
      refine ⟨d, fun z' hz' he D hD => ?_⟩
      obtain rfl : z' = z := MultiDisks.injOn_core (X.𝓕.agrees_parO p) (free_mem_core hz' p) (free_mem_core hz p) he
      exact hd D hD
    · exact ⟨Classical.arbitrary _, fun z hz he => absurd ⟨z, hz, he⟩ h⟩
  choose D hD using h
  exact ⟨D, fun z hz => hD _ z hz rfl D rfl⟩

/-- **The averages on the glued surfaces** are invariant under all isomorphisms, if the chart is full. -/
theorem pull_glued (hX : X.IsFull) {L : (NodedSurface.sigma X.Y).S → ℂ → ℂ} (hL : ∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), AnalyticAt ℂ (L z) 0 ∧
      ∃ hk : IsCoord fun ζ => ζ * Complex.exp (L z ζ), avgDisc X z = DiscAt.mk (CoordAt.ofIsCoord (X.𝓕.𝔅.free_hol z hz) hk))
    {p p' : X.Sp 0} (hp : p ∈ X.O) (hp' : p' ∈ X.O) {D : ∀ ζ : (surf X p).S, DiscAt (surf X p) ζ} {D' : ∀ ζ : (surf X p').S, DiscAt (surf X p') ζ}
    (hD : ∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), Reads X p hz D fun ζ => ζ * Complex.exp (L z ζ)) (hD' : ∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), Reads X p' hz D' fun ζ => ζ * Complex.exp (L z ζ))
    (Φ : Building.Iso (X.glued p hp) (X.glued p' hp')) {ζ : (surf X p).S} (hζ : ζ ∈ (X.glued p hp).data.neg ∪ (X.glued p hp).data.pos) : DiscAt.pull Φ.φ (D' (Φ.φ.φ ζ)) = D ζ := by
  rw [free_glued] at hζ
  obtain ⟨z, hz, rfl⟩ := hζ
  obtain ⟨f, -, hf⟩ := hX p p' hp hp' Φ
  have hfz : f.φ.φ z ∈ X.B.neg ∪ X.B.pos := image_free f hz
  have h1 := X.𝓕.𝔅.free_hol z hz
  have h2 := X.𝓕.𝔅.free_hol (f.φ.φ z) hfz
  have hκ : IsCoord fun w => X.𝓕.𝔅.free (f.φ.φ z) hfz (f.φ.φ ((X.𝓕.𝔅.free z hz).symm w)) := (CoordAt.pull f.φ (CoordAt.ofChart h2)).isCoord h1
  have t1 := tendsto_chart_symm h1
  have t2 : Tendsto f.φ.φ (𝓝 z) (𝓝 (f.φ.φ z)) := f.φ.φ.continuous.tendsto z
  have h3 : ∀ᶠ w in 𝓝 (0 : ℂ), Φ.φ.φ (X.pr p ((X.𝓕.𝔅.free z hz).symm w)) = X.pr p' ((X.𝓕.𝔅.free (f.φ.φ z) hfz).symm (X.𝓕.𝔅.free (f.φ.φ z) hfz (f.φ.φ ((X.𝓕.𝔅.free z hz).symm w)))) := by
    filter_upwards [t1.eventually (MultiDisks.isOpen_core.mem_nhds (free_mem_core hz p)), (t2.comp t1).eventually (eventually_left_inv h2)] with w a b
    exact (hf _ (MultiDisks.core_subset_dom a)).trans (congrArg (X.pr p') b).symm
  have h4 := (hD' _ hfz).pull (hz := hz) Φ.φ hκ h3
  refine h4.unique (hD z hz) ?_
  -- the invariance of the averages
  obtain ⟨-, k1, e1⟩ := hL z hz
  obtain ⟨-, k2, e2⟩ := hL _ hfz
  have h5 := pull_avgDisc X f z
  rw [e1, e2, DiscAt.pull_mk] at h5
  refine (sameDisc_of_sameAt h1 (DiscAt.mk_eq.1 h5)).trans (sameDisc_of_eventuallyEq ?_)
  filter_upwards [eventually_right_inv hz] with w hw
  change (fun ζ => ζ * Complex.exp (L z ζ)) (X.𝓕.𝔅.free z hz ((X.𝓕.𝔅.free z hz).symm w)) = _
  rw [hw]

/-- The buildings which are isomorphic to members of a chart. -/
def members (X : ChartData δ) : Set (Building H 3 (δ.δ 0).δ) := {β | ∃ (p : X.Sp 0) (hp : p ∈ X.O), Nonempty (Building.Iso β (X.glued p hp))}

theorem glued_mem_members {p : X.Sp 0} (hp : p ∈ X.O) : X.glued p hp ∈ members X := ⟨p, hp, ⟨Building.Iso.refl _⟩⟩

/-- **A full chart has a field of discs**: on the buildings which are isomorphic to members of the chart. -/
theorem exists_isDiscField_members [CompactSpace Q] (hX : X.IsFull) : ∃ d : DiscFam δ, IsDiscField (members X) d := by
  classical
  obtain ⟨L, hL⟩ := exists_avgGerm X
  choose D hD using fun p : X.Sp 0 => exists_family p (k := fun z ζ => ζ * Complex.exp (L z ζ)) fun z hz => (hL z hz).2.1
  let d : DiscFam δ := fun β ζ => if h : ∃ (p : X.Sp 0) (hp : p ∈ X.O), Nonempty (Building.Iso β (X.glued p hp)) then
    DiscAt.pull h.choose_spec.choose_spec.some.φ (D h.choose (h.choose_spec.choose_spec.some.φ.φ ζ)) else Classical.arbitrary _
  -- the values, for any isomorphism
  have hd : ∀ (β : Building H 3 (δ.δ 0).δ) (p : X.Sp 0) (hp : p ∈ X.O) (Φ : Building.Iso β (X.glued p hp)), ∀ ζ ∈ β.data.neg ∪ β.data.pos, d β ζ = DiscAt.pull Φ.φ (D p (Φ.φ.φ ζ)) := fun β p hp Φ ζ hζ => by
    have h : ∃ (p : X.Sp 0) (hp : p ∈ X.O), Nonempty (Building.Iso β (X.glued p hp)) := ⟨p, hp, ⟨Φ⟩⟩
    have e1 : d β ζ = DiscAt.pull h.choose_spec.choose_spec.some.φ (D h.choose (h.choose_spec.choose_spec.some.φ.φ ζ)) := dif_pos h
    rw [e1]
    set Φ₁ := h.choose_spec.choose_spec.some
    have e2 := pull_glued hX hL h.choose_spec.choose hp (hD _) (hD p) (Φ₁.symm.trans Φ) (image_free Φ₁ hζ)
    refine (congrArg (DiscAt.pull Φ₁.φ) e2.symm).trans ((DiscAt.pull_trans _ _ _).trans ?_)
    exact DiscAt.pull_congr (e := Φ₁.φ.trans (Φ₁.symm.trans Φ).φ) (e' := Φ.φ) (fun y => congrArg Φ.φ.φ (Φ₁.φ.φ.symm_apply_apply y)) (D p)
  have hinv : IsoInvariant (members X) := fun α β ⟨Φ⟩ ⟨p, hp, ⟨Ψ⟩⟩ => ⟨p, hp, ⟨Φ.symm.trans Ψ⟩⟩
  have hnat : Natural (members X) d := fun α β Φ ⟨p, hp, ⟨Ψ⟩⟩ ζ hζ => by
    rw [hd α p hp Ψ ζ hζ, hd β p hp (Φ.symm.trans Ψ) _ (image_free Φ hζ)]
    refine (DiscAt.pull_trans _ _ _).trans ?_
    exact DiscAt.pull_congr (e := Φ.φ.trans (Φ.symm.trans Ψ).φ) (e' := Ψ.φ) (fun y => congrArg Ψ.φ.φ (Φ.φ.φ.symm_apply_apply y)) (D p)
  refine ⟨d, .of_exists hinv hnat fun α ⟨p₀, hp₀, Φ⟩ => ⟨X, p₀, hp₀, Φ, Eventually.of_forall fun p hp => glued_mem_members hp, fun z hz => ?_⟩⟩
  refine ⟨0, ∅, univ, fun _ _ => 0, fun q => L z q.2, core_empty X, visible_empty p₀, levelSmoothOn_const _, mem_univ _, .of_analyticAt (hL z hz).1, Eventually.of_forall fun p hp => ?_⟩
  obtain ⟨h, h1, h2⟩ := hD p z hz
  refine ⟨h, ((hd _ p hp (Building.Iso.refl _) _ (by rw [free_glued]; exact mem_image_of_mem _ hz)).trans ?_).trans h1, h2⟩
  obtain ⟨h', e⟩ := Quotient.exists_rep (D p (X.pr p z))
  have e3 : D p ((Building.Iso.refl (X.glued p hp)).φ.φ (X.pr p z)) = DiscAt.mk h' := e.symm
  exact (congrArg _ e3).trans e

end Average

/-- **Every building has a neighbourhood with a field of discs.** -/
theorem exists_isDiscField [CompactSpace Q] (α : Building H 3 (δ.δ 0).δ) : ∃ (V : Set (Building H 3 (δ.δ 0).δ)) (d : DiscFam δ), α ∈ V ∧ IsDiscField V d := by
  obtain ⟨X, hX, h⟩ := exists_center α
  obtain ⟨d, hd⟩ := exists_isDiscField_members hX
  exact ⟨members X, d, ⟨X.center, X.center_mem, h⟩, hd⟩

/-! ## 5. The families of coordinates at the nodal points -/

/-- The free punctures of the centre are a finite set. -/
@[instance_reducible] def freeFintype (X : ChartData δ) : Fintype (X.B.neg ∪ X.B.pos : Set (NodedSurface.sigma X.Y).S) := (X.hB.finite_neg.union X.hB.finite_pos).fintype

attribute [local instance] freeFintype

/-- **The local forms at all free punctures** with the same parameters `λ`. -/
theorem HasDiscForm.exists_common {p₀ : X.Sp 0} {d : DiscFam δ} (h : ∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), HasDiscForm X p₀ hz d) :
    ∃ (m : (X.B.neg ∪ X.B.pos : Set _) → ℕ) (K : Set (NodedSurface.sigma X.Y).S) (𝒰 : Set (ParOf X × CoreMap X)) (l : ParOf X → CoreMap X → ∀ i, Fin (m i) → ℝ)
      (G : (X.B.neg ∪ X.B.pos : Set _) → (∀ i, Fin (m i) → ℝ) × ℂ → ℂ), Core X K ∧ Visible X K p₀ ∧ LevelSmoothOn K 𝒰 l ∧ (X.𝓕.famPar p₀, uOf p₀) ∈ 𝒰 ∧ (∀ z, IsHolFam (G z) (l (X.𝓕.famPar p₀) (uOf p₀))) ∧
      ∀ᶠ p in 𝓝 p₀, ∀ hp : p ∈ X.O, ∀ z : (X.B.neg ∪ X.B.pos : Set _), Reads X p z.2 (d (X.glued p hp)) fun ζ => ζ * Complex.exp (G z (l (X.𝓕.famPar p) (uOf p), ζ)) := by
  choose m K 𝒰 l G a1 a2 a3 a4 a5 a6 using fun i : (X.B.neg ∪ X.B.pos : Set (NodedSurface.sigma X.Y).S) => h i.1 i.2
  obtain ⟨c1, c2, c3⟩ := Perturbation.exists_common fun i => ⟨a1 i, a2 i, a3 i, a4 i⟩
  refine ⟨m, _, _, _, fun z q => G z (q.1 z, q.2), c1, c2, c3, a4, fun z => (a5 z).comp_par (π := fun w : (∀ i, Fin (m i) → ℝ) => w z) rfl (Eventually.of_forall fun w => ((contDiff_pi.1 contDiff_id) z).contDiffAt), ?_⟩
  exact (eventually_all.2 a6).mono fun p a hp z => a z hp

/-- **The families of coordinates at the nodal points** (`NodalDiscs`) from local forms: if `G_x` is an `IsHolFam` at `w₀` for every nodal point `x`, then near `w₀` the discs `ζ exp G_x(w, ζ)` are, up to
constant factors, the germs of a family `NodalDiscs`. -/
theorem exists_nodalDiscs {Y : NodalSurface 0} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {G : nodalPts Y → W × ℂ → ℂ} {w₀ : W} (h : ∀ x, IsHolFam (G x) w₀) :
    ∃ (O : Set W) (N : NodalDiscs Y W O) (r : ℝ), IsOpen O ∧ w₀ ∈ O ∧ 0 < r ∧ (∀ x, ∀ w ∈ O, ∀ ζ, ‖ζ‖ ≤ r → (N.Γ x).G (w, ζ) = ζ * Complex.exp (G x (w, ζ) - G x (w, 0))) ∧
      ∀ x, ∀ w ∈ O, SameDisc (fun ζ => ζ * Complex.exp (G x (w, ζ))) fun ζ => (N.Γ x).G (w, ζ) := by
  choose O Γ Γ' r hO h0 hr h1 h2 h3 using fun x => (h x).exists_discFamily
  have hO' : IsOpen (⋂ x, O x) := isOpen_iInter_of_finite hO
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ > 0, ∀ x, ρ ≤ r x := by
    have : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x, ρ ≤ r x := eventually_all.2 fun x => nhdsWithin_le_nhds ((eventually_lt_nhds (hr x)).mono fun _ a => a.le)
    obtain ⟨ρ, a, b⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ρ, b, a⟩
  have hm : ∀ x, MapsTo (id : W → W) (⋂ x, O x) (O x) := fun x w hw => mem_iInter.1 hw x
  let N : NodalDiscs Y W (⋂ x, O x) := ⟨fun x => (Γ x).compPar id hO' contDiffOn_id (hm x), fun x => (Γ' x).compPar id hO' contDiffOn_id (hm x), fun x w hw => h1 x w (hm x hw), fun x w hw => h2 x w (hm x hw)⟩
  have h4 : ∀ x, ∀ w ∈ ⋂ x, O x, ∀ ζ, ‖ζ‖ ≤ ρ → (N.Γ x).G (w, ζ) = ζ * Complex.exp (G x (w, ζ) - G x (w, 0)) := fun x w hw ζ hζ => h3 x w (hm x hw) ζ (hζ.trans (hρr x))
  refine ⟨_, N, ρ, hO', mem_iInter.2 h0, hρ, h4, fun x w hw => ⟨Complex.exp (G x (w, 0)), Complex.exp_ne_zero _, ?_⟩⟩
  filter_upwards [closedBall_mem_nhds (0 : ℂ) hρ] with ζ hζ
  rw [h4 x w hw ζ (mem_closedBall_zero_iff.1 hζ), Complex.exp_sub]
  field_simp

/-! ## 6. An example -/

open Ellipsoid in
/-- **An example**: over the ellipsoid `S³` with an irrational parameter there are a building of height two, a neighbourhood and a field of discs on it, and affine combinations of this field. -/
theorem exists_isDiscField_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (X : ChartData δ) (d : DiscFam δ), X.B.top = 1 ∧ IsDiscField (members X) d ∧ X.glued X.center X.center_mem ∈ members X ∧
      IsDiscField (members X) (combFam (fun (i : Fin 2) _ => if i = 0 then (3 : ℝ) else -2) fun _ => d) := by
  obtain ⟨δ, X, h1, h2, -⟩ := exists_full_chartData_ellipsoid hb hirr
  obtain ⟨d, hd⟩ := exists_isDiscField_members h2
  refine ⟨δ, X, d, h1, hd, glued_mem_members X.center_mem, IsDiscField.comb hd.toIsLevelOpen (U := fun _ => members X) (fun _ => hd) (fun i => ⟨fun _ _ _ _ => rfl, fun Y _ => ?_⟩) (fun _ _ => ?_) fun _ _ h => Or.inl h⟩
  · exact ⟨∅, univ, fun _ _ => if i = 0 then (3 : ℝ) else -2, core_empty Y, visible_empty _, levelSmoothOn_const _, mem_univ _, Eventually.of_forall fun _ _ => rfl⟩
  · rw [Fin.sum_univ_two]; norm_num

end SFT.Perturbation
