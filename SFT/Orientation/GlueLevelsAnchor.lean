import SFT.Orientation.GlueLevels
import SFT.Orientation.VariationsAnchors

/-!
# The difference of the levels when the fields do not vanish at the anchors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

As in `GlueLevels`, `y` is a building with one floor near a building with two floors, and `ℓ_u - ℓ_v` is the difference of the levels at the anchors of the two floors. If the vector fields between the glued family of variations and the family at `y` do not vanish at the anchors, then the difference changes by a linear
function `μ` of the variation. The variation of the glued element is a linear function of the element of the chart, `(1 + S)⁻¹`, so a linear function of the chart accounts for this.

* `levAnchor`: the adjusted difference, a linear function on the variables of the floor at `y`.
* **`IsRelated.levAnchor_eq`**: its value is `(ℓ_u - ℓ_v) (w₁)` for the glued element `w₁`.
* **`levAnchor_shift`**: it is `0` for the shift of the floor.
* `CentreSetup.HasLevelDiffFree`, **`CentreSetup.HasLevelDiffFree.eq`**: the same for the elements of the chart centred at `y`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler SecCoord RetractBundle SFT.Orientation

/-! ## 1. The adjusted difference of two levels -/

section Diff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  {𝒜 : Ambient J Φ} {a : X.S → ℝ} {u : X.S → Q} {h : W.IsSmoothCylMap J.Jtilde a u} [Fintype W.Γ] {D₀ D₁ : PunctChoice W J a u} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}
  {Z Z' Z₀ : Set X.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
  {𝒱 : DomainVar X.j Z V} {𝒱' : DomainVar X.j Z' V'}
  {I : Type} [Fintype I] [DecidableEq I] {𝓁 : FloorLevels W I} {P P' : Type} [Fintype P] [Fintype P'] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)]
  {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)] [∀ p, CompleteSpace (N' p)] {𝒦 : PointCon 𝓁 ι P N} {𝒦' : FreeCon W ι P' N'}
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  (c : ConstraintCut (𝒦.conV 𝒜 h D₁ hℓ m V) X₁) (c' : ConstraintCut (conFree (V' := V') 𝒜 h D₁ hℓ m 𝒦 𝒦') X₂) (Θ : X₂ ≃L[ℝ] X₁) (𝓁u 𝓁v : FloorLevels W I) (S : V' →L[ℝ] V') (hi : ∀ v, v + S v = 0 → v = 0) (μ : V' →L[ℝ] (I → ℝ)) (i : I)

/-- **The adjusted difference of two levels**: `x ↦ (ℓ_u - ℓ_v) (x) - μ ((1 + S)⁻¹ v)`, where `v` is the variation of `Θ⁻¹ x`. -/
def levAnchor : X₁ →L[ℝ] ℝ :=
  levDiff 𝒜 h D₁ hℓ m 𝓁u 𝓁v i ∘L ContinuousLinearMap.snd ℝ V (Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) ∘L c.incl -
    ContinuousLinearMap.proj i ∘L μ ∘L ((addOne S hi).symm : V' →L[ℝ] V') ∘L ContinuousLinearMap.fst ℝ V' (Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) ∘L c'.incl ∘L (Θ.symm : X₁ →L[ℝ] X₂)

theorem levAnchor_apply (x : X₁) : levAnchor c c' Θ 𝓁u 𝓁v S hi μ i x = levDiff 𝒜 h D₁ hℓ m 𝓁u 𝓁v i (c.incl x).2 - μ ((addOne S hi).symm (c'.incl (Θ.symm x)).1) i := rfl

variable {c c' Θ 𝓁u 𝓁v S μ}

/-- **The value of the adjusted difference** at an element which is related to `w₁` is `(ℓ_u - ℓ_v) (w₁)`. -/
theorem IsRelated.levAnchor_eq {w₁ : V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {x : X₁} (hr : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱' 𝒱 𝓁 w₁ (c.incl x) 1)
    (hZ : Z = Z₀ ∪ range 𝒦.pt) (hZf : Z.Finite) (hZ' : Z' = Z ∪ range 𝒦'.pt) (hoff : ∀ p, 𝒦'.pt p ∉ Z) (hol : holFields X.j Z = ⊥) (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ a u)
    (hl : (∀ p, 𝒦.pt p ∉ 𝓁.cyl) ∨ 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ (c.incl x).2 = 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2)
    (h₁ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 = 0) (h₁' : 𝒦'.con 𝒜 h D₀ hℓ m w₁.2 = 0) (hcyl : ∀ p, 𝒦'.pt p ∉ 𝓁.cyl) (hcyl' : ∀ p, ∀ x ∈ 𝒦'.Υ p, x ∉ 𝓁.cyl ∧ 𝓁.fl x = 𝓁.fl (𝒦'.pt p))
    {C : V' →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 𝒱' (c'.incl x).1, (c'.incl x).2 + C (c'.incl x).1))
    (hC : ∀ v (Y : X.S → E2), SmoothVectorField Y → (∀ x ∈ Z, Y x = 0) → IsDbar X.j Y (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val → ∀ p, 𝒦'.con 𝒜 h D₁ hℓ m (C v) p = 𝒦'.tan Φ a u p ((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y (𝒦'.pt p))))
    (hS : IsAnchorMap 𝒱 𝒱' 𝒦' Φ a u S) (hμ : IsLevelMap 𝒱 𝒱' 𝓁u 𝓁v Φ a u μ) (hu : 𝓁u.fl = 𝓁.fl) (hv : 𝓁v.fl = 𝓁.fl) (cu : 𝓁u.cyl = 𝓁.cyl) (cv : 𝓁v.cyl = 𝓁.cyl) :
    levAnchor c c' Θ 𝓁u 𝓁v S hi μ i x = levDiff 𝒜 h D₀ hℓ m 𝓁u 𝓁v i w₁.2 := by
  have e1 : (c'.incl (Θ.symm x)).1 = addOne S hi w₁.1 := hr.fst_symm_anchor hZ hZf hZ' hoff hol ht ht' hl h₁ h₁' hcyl hcyl' hΘ hC hS
  have e2 : levDiff 𝒜 h D₁ hℓ m 𝓁u 𝓁v i (c.incl x).2 = levDiff 𝒜 h D₀ hℓ m 𝓁u 𝓁v i w₁.2 + μ w₁.1 i :=
    congrFun (hr.lev_sub_levelMap (𝒦 := 𝒦) (𝒦' := 𝒦') hZ hol ht hZf hZ' hoff hl h₁ (c.e_incl x) hu hv cu cv hμ) i
  rw [levAnchor_apply, e1, e2, (addOne S hi).symm_apply_apply, add_sub_cancel_right]

/-- **The adjusted difference is `0` for the shift** of a surface with one floor. -/
theorem levAnchor_shift [Unique I] {C : V' →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 𝒱' (c'.incl x).1, (c'.incl x).2 + C (c'.incl x).1))
    (hu : 𝓁.fl = 𝓁u.fl) (hv : 𝓁.fl = 𝓁v.fl) (w : I → ℝ) : levAnchor c c' Θ 𝓁u 𝓁v S hi μ i (cutShift c (floorShiftMap 𝒜 h D₁ hℓ m 𝓁) w) = 0 := by
  have e1 : c.incl (cutShift c (floorShiftMap 𝒜 h D₁ hℓ m 𝓁) w) = (0, floorShiftMap 𝒜 h D₁ hℓ m 𝓁 w) := incl_cutShift c _ (conV_shift 𝒜 h D₁ hℓ m 𝒦) w
  have e2 : c'.incl (c'.toE (0, floorShiftMap 𝒜 h D₁ hℓ m 𝓁 w)).2 = (0, floorShiftMap 𝒜 h D₁ hℓ m 𝓁 w) := c'.incl_snd (conFree_shift 𝒜 h D₁ hℓ m 𝒦 𝒦' w)
  have e3 : Θ (c'.toE (0, floorShiftMap 𝒜 h D₁ hℓ m 𝓁 w)).2 = cutShift c (floorShiftMap 𝒜 h D₁ hℓ m 𝓁) w := c.incl_injective (by
    rw [hΘ, e2, e1]
    refine Prod.ext (map_zero _) ?_
    change _ + C 0 = _
    rw [map_zero, add_zero])
  have e4 : (c'.incl (Θ.symm (cutShift c (floorShiftMap 𝒜 h D₁ hℓ m 𝓁) w))).1 = 0 := by
    rw [← e3, Θ.symm_apply_apply, e2]
  rw [levAnchor_apply, e4, e1, map_zero, map_zero, Pi.zero_apply, sub_zero]
  exact levDiff_shift 𝒜 h D₁ hℓ m 𝓁u 𝓁v i hu hv w

end Diff

/-! ## 2. The levels in the chart centred at the glued building -/

section Setup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy)

variable {𝓁 : FloorLevels (endSystem δ S.T.i.X.hB) (Fin (S.T.i.X.B.top + 1))} (hfl : 𝓁.fl = S.T.i.X.floorLev.fl) (hcyl₀ : 𝓁.cyl = S.T.i.X.floorLev.cyl)
  {Z Z' : Set S.T.i.X.Srf.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
  (𝒱 : DomainVar S.T.i.X.Srf.j Z V) (𝒱' : DomainVar S.T.i.X.Srf.j Z' V')
  {P P' : Type} [Fintype P] [Fintype P'] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)]
  {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)] [∀ p, CompleteSpace (N' p)]
  (𝒦 : PointCon 𝓁 (Fin S.T.i.X.N) P N) (𝒦' : FreeCon (endSystem δ S.T.i.X.hB) (Fin S.T.i.X.N) P' N') (D₁ D₀' : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u) {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  (𝓁u 𝓁v : FloorLevels (endSystem δ S.T.i.X.hB) (Fin (S.T.i.X.B.top + 1))) (i : Fin (S.T.i.X.B.top + 1))

/-- **The element `x` of the chart centred at `y` is the reading of a glued element with `ℓ_u - ℓ_v = t`** (`HasLevelDiff`), which also satisfies the constraints at the points which are not kept. -/
def HasLevelDiffFree (x : CutKer S.c) (t : ℝ) : Prop :=
  ∃ w₁ : V' × Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2),
    IsRelated S.𝒜 S.h D₀' S.D₀ (le_refl 2) 0 S.T.i.X.B.special 𝒱' S.T.i.X.𝓕.domainVar S.T.i.X.floorLev w₁ (S.c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c).incl x)) 1 ∧
    𝒦.con 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) w₁.2 = 0 ∧ 𝒦'.con S.𝒜 S.h D₀' (le_refl 2) 0 w₁.2 = 0 ∧
    ((∀ p, 𝒦.pt p ∉ 𝓁.cyl) ∨ 𝓁.lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) w₁.2 = 0) ∧
    levDiff S.𝒜 S.h D₀' (le_refl 2) 0 𝓁u 𝓁v i w₁.2 = t

variable {𝓁u 𝓁v 𝒱 𝒱' 𝒦 𝒦' D₁ D₀'}
  (hW : (endSystem δ S.T.i.X.hB).pts ⊆ Z) (c : ConstraintCut (𝒦.conV S.𝒜 S.h D₁ (le_refl 2) 0 V) X₁) (c' : ConstraintCut (conFree (V' := V') S.𝒜 S.h D₁ (le_refl 2) 0 𝒦 𝒦') X₂) (Θ : X₂ ≃L[ℝ] X₁)
  (R : V' →L[ℝ] V') (hi : ∀ v, v + R v = 0 → v = 0) (μ : V' →L[ℝ] (Fin (S.T.i.X.B.top + 1) → ℝ))
  {Θ₀ : CutKer S.c ≃L[ℝ] LinearMap.ker (cutLevel c (𝓁.lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₁.fields S.𝒜 S.h) (le_refl 2)) : X₁ →ₗ[ℝ] Fin (S.T.i.X.B.top + 1) → ℝ)}

include hfl hcyl₀ in
/-- **The adjusted difference of the levels does not change** under the passage from the glued element to the chart centred at `y` and to the restricted glued family. `Θ₀` is the isomorphism of `exists_glue_real`, `Θ` the one which frees the points of `𝒦'`. -/
theorem HasLevelDiffFree.eq (hZ : Z = S.T.i.X.B.special ∪ range 𝒦.pt) (hZf : Z.Finite) (hZ' : Z' = Z ∪ range 𝒦'.pt) (hoff : ∀ p, 𝒦'.pt p ∉ Z) (hol : holFields S.T.i.X.Srf.j Z = ⊥)
    (ht : 𝒦.IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u) (ht' : 𝒦'.IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u)
    (hcyl : ∀ p, 𝒦'.pt p ∉ 𝓁.cyl) (hcyl' : ∀ p, ∀ x ∈ 𝒦'.Υ p, x ∉ 𝓁.cyl ∧ 𝓁.fl x = 𝓁.fl (𝒦'.pt p))
    {C : V' →L[ℝ] Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)} (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 𝒱' (c'.incl x).1, (c'.incl x).2 + C (c'.incl x).1))
    (hC : ∀ v (Y : S.T.i.X.Srf.S → E2), SmoothVectorField Y → (∀ x ∈ Z, Y x = 0) → IsDbar S.T.i.X.Srf.j Y (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val → ∀ p, 𝒦'.con S.𝒜 S.h D₁ (le_refl 2) 0 (C v) p = 𝒦'.tan (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u p ((1 / 2 : ℝ) • S.T.i.X.Srf.j.J (𝒦'.pt p) (Y (𝒦'.pt p))))
    (hR : IsAnchorMap 𝒱 𝒱' 𝒦' (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u R) (hμ : IsLevelMap 𝒱 𝒱' 𝓁u 𝓁v (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u μ) (hu : 𝓁u.fl = 𝓁.fl) (hv : 𝓁v.fl = 𝓁.fl) (cu : 𝓁u.cyl = 𝓁.cyl) (cv : 𝓁v.cyl = 𝓁.cyl)
    (hΘ₀ : ∀ x, IsRelated S.𝒜 S.h S.D₀ D₁ (le_refl 2) 0 S.T.i.X.B.special S.T.i.X.𝓕.domainVar 𝒱 S.T.i.X.floorLev (S.c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c).incl x))
        (c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds D₁ (le_refl 2) 0 𝒱 𝒦 hW c).incl (Θ₀ x))) 1)
    {x : CutKer S.c} {t : ℝ} (hx : S.HasLevelDiffFree 𝒱' 𝒦 𝒦' D₀' 𝓁u 𝓁v i x t) :
    levAnchor c c' Θ 𝓁u 𝓁v R hi μ i ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds D₁ (le_refl 2) 0 𝒱 𝒦 hW c).incl (Θ₀ x)) = t := by
  have e0 : (floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds D₁ (le_refl 2) 0 𝒱 𝒦 hW c).incl (Θ₀ x) = (Θ₀ x : X₁) :=
    (congrArg (· + (Θ₀ x : X₁)) (map_zero (cutShift c (floorShiftMap S.𝒜 S.h D₁ (le_refl 2) 0 𝓁)))).trans (zero_add _)
  have l2 : 𝓁.lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₁.fields S.𝒜 S.h) (le_refl 2) (c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds D₁ (le_refl 2) 0 𝒱 𝒦 hW c).incl (Θ₀ x))).2 = 0 := by rw [e0]; exact (Θ₀ x).2
  obtain ⟨w₁, h1, h2, h3, h4, h5⟩ := hx
  exact (((h1.trans (hΘ₀ x)).congr (𝓁 := 𝓁) hfl.symm hcyl₀.symm).levAnchor_eq (𝒦 := 𝒦) (𝒦' := 𝒦') hi i hZ hZf hZ' hoff hol ht ht' (h4.imp id fun h => l2.trans h.symm) h2 h3 hcyl hcyl' hΘ hC hR hμ hu hv cu cv).trans h5

end CentreSetup

end Setup

end SFT
