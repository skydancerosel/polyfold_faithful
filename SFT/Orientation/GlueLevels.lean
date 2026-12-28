import SFT.Orientation.BreakLevels
import SFT.Orientation.MatchGluing

/-!
# The difference of the levels of the two floors at the glued building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `y` be a building with one floor near a building with two floors, and let `λ = ℓ_u - ℓ_v` be the difference of the levels at the anchors of the upper and of the lower floor. A tangent vector at `y` is given in two ways: by the glued element `w₁`, for the glued family of variations, and in the chart centred at `y`.

* `CentreSetup.HasLevelDiff S x t`: the element `x` of the chart centred at `y` is related to a glued element with `λ = t`, which satisfies the constraints.
* **`CentreSetup.HasLevelDiff.eq`**: then `λ = t` also after the passage to the restricted glued family (`DomainVar.exists_restrict`).
* `levDiff_shift`: `λ = 0` for the common shift.
* `CentreSetup.levD`, `CentreSetup.levD_shift`: `λ` as a linear map on the variables at `y`; `λ = 0` for the common shift.

For one interface `λ = φ'(r) ṙ`, where `φ(r) = e^{1/r} - e` is the gluing profile and `φ' < 0` (`hasLevelDiffFree_iface` in `BreakConstraints`). So `λ` is positive in the direction in which `r` decreases, which is the outward direction at the boundary `r = 0`; this is the condition `lev_param` of `IsFloorGluing`.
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

/-! ## 1. The difference of two levels -/

section Diff

variable {X : NodedSurface} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  {I : Type} [Fintype I] [DecidableEq I] (𝓁u 𝓁v : FloorLevels W I) (i : I)

/-- **The difference `λ = ℓ_u - ℓ_v` of two levels** on the floor `i`. -/
def levDiff : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i) ∘L (𝓁u.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ - 𝓁v.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ)

theorem levDiff_apply (w : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) :
    levDiff 𝒜 h D₀ hℓ m 𝓁u 𝓁v i w = 𝓁u.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w i - 𝓁v.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w i := rfl

/-- `λ = 0` for the common shift of the floor. -/
theorem levDiff_shift {𝓁 : FloorLevels W I} (hu : 𝓁.fl = 𝓁u.fl) (hv : 𝓁.fl = 𝓁v.fl) (w : I → ℝ) : levDiff 𝒜 h D₀ hℓ m 𝓁u 𝓁v i (floorShiftMap 𝒜 h D₀ hℓ m 𝓁 w) = 0 := by
  have key : ∀ 𝓁' : FloorLevels W I, 𝓁.fl = 𝓁'.fl → 𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (floorShiftMap 𝒜 h D₀ hℓ m 𝓁 w) = w := fun 𝓁' hfl => funext fun i => by
    rw [(reps_floorShift 𝒜 h D₀ hℓ m 𝓁 w).lev, FloorLevels.shiftF_congr hfl, 𝓁'.lvl_shiftF]
  rw [levDiff_apply, key 𝓁u hu, key 𝓁v hv, sub_self]

variable {𝒜 h D₀ hℓ m 𝓁u 𝓁v} {D₁ : PunctChoice W J a u} {𝓁 : FloorLevels W I} {Z Z' Z₀ T : Set X.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
  {𝒱 : DomainVar X.j Z V} {𝒱' : DomainVar X.j Z' V'} {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] {𝒦 : PointCon 𝓁 ι P N}
  {w₁ : V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w₂ : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ}

/-- `λ` has the same value for related pairs, the second one with the level `0` (`IsRelated.lev_sub_eq`). -/
theorem IsRelated.levDiff_eq (hr : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱' 𝒱 𝓁 w₁ w₂ 1) (hZ : Z = Z₀ ∪ range 𝒦.pt) (hol : holFields X.j Z = ⊥) (ht : 𝒦.IsTransversal Φ a u) (hT : FieldsVanish 𝒱 𝒱' T)
    (hl : (∀ p, 𝒦.pt p ∉ 𝓁.cyl) ∨ 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 = 0) (l₂ : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₂.2 = 0)
    (h₁ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 = 0) (h₂ : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₂.2 = 0)
    (hu : 𝓁u.fl = 𝓁.fl) (hv : 𝓁v.fl = 𝓁.fl) (cu : 𝓁u.cyl = 𝓁.cyl) (cv : 𝓁v.cyl = 𝓁.cyl) (hTu : ∀ i, (𝓁u.Υ i : Set X.S) ⊆ T) (hTv : ∀ i, (𝓁v.Υ i : Set X.S) ⊆ T) (i : I) :
    levDiff 𝒜 h D₁ hℓ m 𝓁u 𝓁v i w₂.2 = levDiff 𝒜 h D₀ hℓ m 𝓁u 𝓁v i w₁.2 :=
  congrFun (hr.lev_sub_eq (𝒦 := 𝒦) hZ hol ht hT (hl.imp id fun h => l₂.trans h.symm) h₁ h₂ hu hv cu cv hTu hTv) i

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

variable {𝓁 : FloorLevels (endSystem δ S.T.i.X.hB) (Fin (S.T.i.X.B.top + 1))} (hfl : 𝓁.fl = S.T.i.X.floorLev.fl) (hcyl : 𝓁.cyl = S.T.i.X.floorLev.cyl)
  {Z Z' : Set S.T.i.X.Srf.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
  (𝒱 : DomainVar S.T.i.X.Srf.j Z V) (𝒱' : DomainVar S.T.i.X.Srf.j Z' V')
  {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)]
  (𝒦 : PointCon 𝓁 (Fin S.T.i.X.N) P N) (D₁ D₀' : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u) {X₂ : Type} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  (hW : (endSystem δ S.T.i.X.hB).pts ⊆ Z) (ht : 𝒦.IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u) (c : ConstraintCut (𝒦.conV S.𝒜 S.h D₁ (le_refl 2) 0 V) X₂)
  (𝓁u 𝓁v : FloorLevels (endSystem δ S.T.i.X.hB) (Fin (S.T.i.X.B.top + 1))) (i : Fin (S.T.i.X.B.top + 1))

/-- **The element `x` of the chart centred at `y` is the reading of a glued element with `ℓ_u - ℓ_v = t`.** The glued element `w₁` belongs to the glued family `𝒱'` and to the data `D₀'` at the punctures, it satisfies the constraints at the points `P`, and `x` is related to it: they differ by a vector field which vanishes
at the special points and by a shift. If a point of `P` lies on a trivial cylinder, then `w₁` has the level `0`; a shift gives this. -/
def HasLevelDiff (x : CutKer S.c) (t : ℝ) : Prop :=
  ∃ w₁ : V' × Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2),
    IsRelated S.𝒜 S.h D₀' S.D₀ (le_refl 2) 0 S.T.i.X.B.special 𝒱' S.T.i.X.𝓕.domainVar S.T.i.X.floorLev w₁ (S.c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c).incl x)) 1 ∧
    𝒦.con 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) w₁.2 = 0 ∧
    ((∀ p, 𝒦.pt p ∉ 𝓁.cyl) ∨ 𝓁.lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) w₁.2 = 0) ∧
    levDiff S.𝒜 S.h D₀' (le_refl 2) 0 𝓁u 𝓁v i w₁.2 = t

/-- The difference `λ` on the variables of the floor at `y`, for the new points. -/
def levD : X₂ →L[ℝ] ℝ := levDiff S.𝒜 S.h D₁ (le_refl 2) 0 𝓁u 𝓁v i ∘L (ContinuousLinearMap.snd ℝ V (Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2))) ∘L c.incl

variable {𝓁u 𝓁v}

/-- `λ = 0` for the common shift. -/
theorem levD_shift (hu : 𝓁.fl = 𝓁u.fl) (hv : 𝓁.fl = 𝓁v.fl) (w : Fin (S.T.i.X.B.top + 1) → ℝ) : S.levD 𝒦 D₁ c 𝓁u 𝓁v i ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds D₁ (le_refl 2) 0 𝒱 𝒦 hW c).shift w) = 0 := by
  have e : c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds D₁ (le_refl 2) 0 𝒱 𝒦 hW c).shift w) = (0, floorShiftMap S.𝒜 S.h D₁ (le_refl 2) 0 𝓁 w) := by
    rw [floorSplit, cutSplit_shift]; exact incl_cutShift c _ (conV_shift S.𝒜 S.h D₁ (le_refl 2) 0 𝒦) w
  change levDiff S.𝒜 S.h D₁ (le_refl 2) 0 𝓁u 𝓁v i (c.incl _).2 = 0
  rw [e]; exact levDiff_shift S.𝒜 S.h D₁ (le_refl 2) 0 𝓁u 𝓁v i hu hv w

variable {𝒱 𝒱' 𝒦 D₁ D₀' c}
  {Θ : CutKer S.c ≃L[ℝ] LinearMap.ker (cutLevel c (𝓁.lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₁.fields S.𝒜 S.h) (le_refl 2)) : X₂ →ₗ[ℝ] Fin (S.T.i.X.B.top + 1) → ℝ)}

include hfl hcyl ht in
/-- **The difference of the levels does not change** under the passage from the glued element to the chart centred at `y` and to the restricted glued family. `Θ` is the isomorphism of `exists_glue_real`. -/
theorem HasLevelDiff.eq (hZ : Z = S.T.i.X.B.special ∪ range 𝒦.pt) (hol : holFields S.T.i.X.Srf.j Z = ⊥) {T : Set S.T.i.X.Srf.S} (hT : FieldsVanish 𝒱 𝒱' T)
    (hu : 𝓁u.fl = 𝓁.fl) (hv : 𝓁v.fl = 𝓁.fl) (cu : 𝓁u.cyl = 𝓁.cyl) (cv : 𝓁v.cyl = 𝓁.cyl) (hTu : ∀ i, (𝓁u.Υ i : Set S.T.i.X.Srf.S) ⊆ T) (hTv : ∀ i, (𝓁v.Υ i : Set S.T.i.X.Srf.S) ⊆ T)
    (hΘ : ∀ x, IsRelated S.𝒜 S.h S.D₀ D₁ (le_refl 2) 0 S.T.i.X.B.special S.T.i.X.𝓕.domainVar 𝒱 S.T.i.X.floorLev (S.c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c).incl x))
        (c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds D₁ (le_refl 2) 0 𝒱 𝒦 hW c).incl (Θ x))) 1)
    {x : CutKer S.c} {t : ℝ} (hx : S.HasLevelDiff 𝒱' 𝒦 D₀' 𝓁u 𝓁v i x t) : S.levD 𝒦 D₁ c 𝓁u 𝓁v i ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds D₁ (le_refl 2) 0 𝒱 𝒦 hW c).incl (Θ x)) = t := by
  have e0 : (floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds D₁ (le_refl 2) 0 𝒱 𝒦 hW c).incl (Θ x) = (Θ x : X₂) :=
    (congrArg (· + (Θ x : X₂)) (map_zero (cutShift c (floorShiftMap S.𝒜 S.h D₁ (le_refl 2) 0 𝓁)))).trans (zero_add _)
  have l2 : 𝓁.lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₁.fields S.𝒜 S.h) (le_refl 2) (c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds D₁ (le_refl 2) 0 𝒱 𝒦 hW c).incl (Θ x))).2 = 0 := by rw [e0]; exact (Θ x).2
  exact hx.elim fun w₁ hx => (((hx.1.trans (hΘ x)).congr (𝓁 := 𝓁) hfl.symm hcyl.symm).levDiff_eq (𝒦 := 𝒦) hZ hol ht hT hx.2.2.1 l2 hx.2.1 (c.e_incl _) hu hv cu cv hTu hTv i).trans hx.2.2.2

end CentreSetup

end Setup

end SFT
