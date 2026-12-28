import SFT.Perturbation.ZeroOnClasses
import SFT.SectionIndex.BuildingIndex
import SFT.Invariance.SphereSign

/-!
# The branches of a perturbation which is zero near a holomorphic building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 to 18; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, 15.1.

* `Building.IsHolomorphic.isLevel`: a holomorphic building is of all classes.
* **`exists_branchSum_eq`**: if the multisection `Λ` is the zero section near a holomorphic building, then there is exactly one branch, with weight `1`, so the signed count of the branches is the sign of one operator.
* **`BranchSigns.count_eq_or_of_zero`**: the signed count is `1` or `-1`.
* `PerturbationData.eq_zeroMultisection`: the case of a perturbation with `Λ_a = zeroForms δ` for one class `a`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization SFT.Perturbation StrongPolyfoldBundle Building ConsistentPerturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J} {R : CRRep δ} {α : Building H 3 (δ.δ 0).δ}

/-! ## 1. Smoothness -/

section Smooth

variable (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F)

include hR hF

/-- At a holomorphic building the section is zero. -/
theorem section_eq_zero_of_isHolomorphic (h : α.IsHolomorphic) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ α) : R.F x = fiberZero R.S.A.P x := by
  classical
  have h1 : 0 < pullΛ R (zeroForms δ) (R.F x) := by rw [pullΛ_section hR hF.1.1.1 _ hx]; exact zeroForms_pos.2 (cr_eq_zero_iff.2 h)
  rw [pullΛ_zeroForms, zeroMultisection, show R.S.A.P (R.F x) = x from hF.1.1.1 x] at h1
  by_contra h2
  rw [if_neg h2] at h1
  exact lt_irrefl _ h1

omit hR in
/-- The zeros of the section are the holomorphic buildings. -/
theorem isHolomorphic_of_mem_solutionSet (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ α) (h : x ∈ solutionSet R.S.A.P R.F) : α.IsHolomorphic := by
  classical
  have h2 : R.F x = fiberZero R.S.A.P x := h
  have h1 : 0 < pullΛ R (zeroForms δ) (R.F x) := by
    rw [pullΛ_zeroForms, zeroMultisection, show R.S.A.P (R.F x) = x from hF.1.1.1 x, if_pos h2]
    exact one_pos
  rw [pullΛ_section hR hF.1.1.1 _ hx] at h1
  exact cr_eq_zero_iff.1 (zeroForms_pos.1 h1)

/-- The objects over a holomorphic building are smooth points. -/
theorem mem_smoothSet_of_isHolomorphic (h : α.IsHolomorphic) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ α) : x ∈ R.S.A.X.PObj.smoothSet := by
  have h1 := section_eq_zero_of_isHolomorphic hR hF h hx
  refine mem_smoothSet_of_mem_scaledSol hF.2 (Θ := {1}) (Λ := zeroMultisection R.S.A) ⟨univ, _, _, _, isOpen_univ, mem_univ _, isLocalRepOn_zeroMultisection isOpen_univ⟩ ((mem_scaledSol_one hF.1.1.1).2 ?_)
  classical
  rw [zeroMultisection, show R.S.A.P (R.F x) = x from hF.1.1.1 x, if_pos h1]
  exact one_pos

/-- **Holomorphic buildings are of all classes.** -/
theorem Building.IsHolomorphic.isLevel (h : α.IsHolomorphic) (m : ℕ) : α.IsLevel δ m := by
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
  obtain ⟨T⟩ := ChartTriv.nonempty R x
  obtain ⟨e⟩ := buildingClass_eq.1 ((buildingClass_bld T T.mem).trans hx)
  exact e.isLevel_near (T.isLevel_of_smooth T.mem (mem_smoothSet_of_isHolomorphic hR hF h hx) m)

/-- There is an object of level one over a holomorphic building. -/
theorem Building.IsHolomorphic.exists_level (h : α.IsHolomorphic) : ∃ x : R.S.A.X.PObj.Level 1, R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α := by
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
  have h1 : x ∈ R.S.A.X.PObj.levelSet 1 := mem_iInter.1 (mem_smoothSet_of_isHolomorphic hR hF h hx) 1
  exact ⟨R.S.A.X.PObj.levelMk 1 x h1, by rw [R.S.A.X.PObj.levelVal_levelMk 1 x h1]; exact hx⟩

/-- General position at the holomorphic buildings of a class, from general position at the objects of level one. -/
theorem isInGeneralPositionAt_of_level {a : BClass H} (h : ∀ α : Building H 3 (δ.δ 0).δ, α.IsHolomorphic → α.cls = a → ∀ x : R.S.A.X.PObj.Level 1, R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α → IsInGeneralPositionAt R.F (zeroMultisection R.S.A) (R.S.A.X.PObj.levelVal 1 x))
    {x : R.S.A.Obj} (hx : x ∈ solutionSet R.S.A.P R.F) (hxa : R.g x ∈ classSet δ a) : IsInGeneralPositionAt R.F (zeroMultisection R.S.A) x := by
  obtain ⟨α, hα⟩ := exists_buildingClass (R.g x)
  have hh := isHolomorphic_of_mem_solutionSet hF hR hα.symm hx
  have h1 : x ∈ R.S.A.X.PObj.levelSet 1 := mem_iInter.1 (mem_smoothSet_of_isHolomorphic hR hF hh hα.symm) 1
  have h2 := R.S.A.X.PObj.levelVal_levelMk 1 x h1
  have h3 := h α hh (mem_classSet_iff.1 (hα ▸ hxa)) (R.S.A.X.PObj.levelMk 1 x h1) (by rw [h2]; exact hα.symm)
  rwa [h2] at h3

end Smooth

/-! ## 2. One branch -/

variable {Λ : FormSpace δ → ℚ≥0} {O : Set R.S.A.Obj}

/-- **One branch.** If `Λ` is the multisection of the zero section over an open set `O`, and the section is zero at `x ∈ O`, then the signed count of the branches at `x` is the sign of one operator. -/
theorem exists_branchSum_eq (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hO : IsOpen O) (hΛ : ∀ w, R.S.A.P w ∈ O → pullΛ R Λ w = zeroMultisection R.S.A w) {x : R.S.A.X.PObj.Level 1} (hx : R.S.A.X.PObj.levelVal 1 x ∈ O)
    (h0 : R.F (R.S.A.X.PObj.levelVal 1 x) = fiberZero R.S.A.P (R.S.A.X.PObj.levelVal 1 x)) : ∃ L ∈ branchOps R Λ x, ∀ s : Op R x → ℚ, branchSum R Λ s = s L := by
  classical
  obtain ⟨c, hc, hxc⟩ := StrongBundle.exists_chart_mem R.S.A.B (R.S.A.X.PObj.levelVal 1 x)
  have hrep := ((isLocalRepOn_zeroMultisection (A := R.S.A) isOpen_univ).mono hO (subset_univ _)).congr_fun hΛ
  let d : LocalLinData R.S.A (pullΛ R Λ) x := ⟨O, hO, _, _, _, hrep, c.restrict (s := c.φ.source ∩ O) inter_subset_left (c.φ.isOpen_source.inter hO), (R.S.A.B.isChart_of_mem hc).restrict _ _, fun _ hy => hy.2, ⟨hxc, hx⟩⟩
  have h1 : ∀ s : Op R x → ℚ, (∀ L, s L = 1) → branchSum R Λ s = 1 := fun s hs => by
    rw [branchSum_one hF d hs, hΛ _ (by rw [show R.S.A.P (R.F _) = _ from hF.1.1.1 _]; exact hx), zeroMultisection, show R.S.A.P (R.F _) = _ from hF.1.1.1 _, if_pos h0, NNRat.cast_one]
  have h2 : ∀ L ∈ branchOps R Λ x, ∀ L' ∈ branchOps R Λ x, L = L' := fun L hL L' hL' => by
    change L ∈ (linearization R.F (pullΛ R Λ) x).support at hL
    change L' ∈ (linearization R.F (pullΛ R Λ) x).support at hL'
    rw [linearization_eq hF d] at hL hL'
    obtain ⟨i, -, rfl⟩ := (mem_support_linSumIntr_iff hF.1.1.1 d.rep.1 (fun i z hz => (d.rep.2.1 i).1 z hz) d.sub d.mem L).1 hL
    obtain ⟨j, -, rfl⟩ := (mem_support_linSumIntr_iff hF.1.1.1 d.rep.1 (fun i z hz => (d.rep.2.1 i).1 z hz) d.sub d.mem L').1 hL'
    rfl
  have h3 : (branchOps R Λ x).Nonempty := by
    by_contra h3
    rw [Finset.not_nonempty_iff_eq_empty] at h3
    have h4 := h1 (fun _ => 1) fun _ => rfl
    have h5 : linearization R.F (pullΛ R Λ) x = 0 := Finsupp.support_eq_empty.1 h3
    rw [ConsistentPerturbation.branchSum, h5, Finsupp.sum_zero_index] at h4
    exact zero_ne_one h4
  obtain ⟨L, hL⟩ := h3
  have h4 : ∀ s : Op R x → ℚ, branchSum R Λ s = (linearization R.F (pullΛ R Λ) x L : ℚ) * s L := fun s =>
    Finset.sum_eq_single_of_mem L hL fun L' hL' hne => absurd (h2 L' hL' L hL) hne
  refine ⟨L, hL, fun s => ?_⟩
  have h5 := h1 (fun _ => 1) fun _ => rfl
  rw [h4, mul_one] at h5
  rw [h4, h5, one_mul]

variable {par : orbits H → ZMod 2} {bp : orbits H → Q} {P : Building H 3 (δ.δ 0).δ → Prop}

/-- **The signed count at a holomorphic building is `1` or `-1`**, if `Λ` is the zero section near it. -/
theorem BranchSigns.count_eq_or_of_zero (S : BranchSigns R Λ par bp P) (hP : IsCountable R Λ P) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hO : IsOpen O)
    (hΛ : ∀ w, R.S.A.P w ∈ O → pullΛ R Λ w = zeroMultisection R.S.A w) (hα : P α) (h : α.IsHolomorphic) (hx : ∀ x, R.g x = buildingClass δ α → x ∈ O) (d : Deco bp α) : S.count α d = 1 ∨ S.count α d = -1 := by
  obtain ⟨x, T, ⟨f⟩⟩ := hP.exists_triv hα
  have hxα : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α := (buildingClass_bld T T.mem).symm.trans (buildingClass_eq.2 ⟨f.symm⟩)
  rw [S.count_eq hP hF hα (Deco.Along.map f d)]
  have hO' : R.S.A.X.PObj.levelVal 1 x ∈ O := hx _ hxα
  have h0 := section_eq_zero_of_isHolomorphic hR hF h hxα
  obtain ⟨L, hL, h1⟩ := exists_branchSum_eq (Λ := Λ) (x := x) hF hO hΛ hO' h0
  rw [h1]
  exact S.unit x T _ (hP.iso hα f) L hL

/-! ## 3. Perturbations which are zero on one class -/

/-- **A perturbation which is zero on the class `a` is the zero section over the objects of this class.** -/
theorem PerturbationData.eq_zeroMultisection {𝒟 : BClass H → ClassData δ} {a : BClass H} (h0 : (𝒟 a).Λ = zeroForms δ) (w : R.S.A.W) (hw : R.S.A.P w ∈ R.over (classSet δ a)) : pullΛ R (unionΛ 𝒟) w = zeroMultisection R.S.A w := by
  obtain ⟨T⟩ := ChartTriv.nonempty R (R.S.A.P w)
  have h1 : (T.bld (R.S.A.P w)).cls = a := mem_classSet_iff.1 (by rw [buildingClass_bld T T.mem]; exact hw)
  rw [← pullΛ_zeroForms]
  refine (pullΛ_eq_form R _ T ⟨w, rfl⟩).trans (Eq.trans ?_ (pullΛ_eq_form R _ T ⟨w, rfl⟩).symm)
  exact (unionΛ_formClass 𝒟 _ _).trans (congrFun ((congrArg (fun b => (𝒟 b).Λ) h1).trans h0) _)

end SFT
