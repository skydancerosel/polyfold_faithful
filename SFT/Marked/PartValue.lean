import SFT.Marked.ReversedOrientation
import SFT.Marked.FloorOrientation
import SFT.Marked.EvaluationForms
import SFT.Hamiltonian.IndexOneFinite
import SFT.Invariance.BlockSigns

/-!
# The value of a form on the solutions of a class

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 9.5.6, Theorem 15.4.1; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 16, 18.

Let `Λ` be a consistent perturbation of `∂̄_J̃` over `𝒰`, `a` a class of buildings, and `o` an orientation of `∂̄_J̃` over the part `V` of index `m` of the class `a`, that is `ind D = m + 1`. Let `η` be a form of degree `m` on the ep-groupoid of the buildings.

* **`PerturbationOver.partValue`**: for `m > 0` the branched integral of `η` over the solutions in `V`, with the orientation given by `o`; the factor `1/#Aut` is contained in the measure. For `m = 0` the sum over the isomorphism classes of the solutions, `∑ (1/#Aut) · (∑ weight · sign) · η`. Here marked points are allowed.
* `bldValue_eq`: for `m = 0` the term of a solution does not depend on the object which represents it.
* **`partValue_congr`**: the value depends on `o` only over `V`; **`partValue_neg`**: the reversed orientation gives the opposite value; `partValue_smul`: the value is homogeneous in `η`; `partValue_eq_zero`: it is `0` if `η` vanishes at the solutions in `V`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building
open ConsistentPerturbation (branchSum)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

variable {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

variable (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)

/-- Orientations of `∂̄_J̃` at the smooth objects. -/
abbrev PtOrientation (R : CRRep δ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) : Type _ := ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F (isTameFredholm_rep hn hR).1.2 y hy

/-- `o` is an orientation of `∂̄_J̃` over `V`. -/
abbrev IsOrOver {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} (V : Set R.S.A.Obj) (o : PtOrientation R hn hR) : Prop :=
  IsOrientationOver (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) V o

/-- The forms of degree `m` on the ep-groupoid of the buildings. -/
abbrev EpForm (R : CRRep δ) (m : ℕ) : Type _ := ↥(R.S.A.baseEP.X.epForms m)

/-! ## 1. The solutions of index zero, with signs -/

/-- The sign of an operator at `x` for the orientation `o`. -/
def ptSign {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} (o : PtOrientation R hn hR) (x : R.S.A.X.PObj.Level 1) (L : Op R x) : ℚ :=
  open Classical in if hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet then isoSign (isTameFredholm_rep hn hR).1.2 hys (o _ hys) L else 0

/-- **The value at `x`**: the sum of the weights of the branches with their signs, times the value of the function `η` at `x`. (For a form `η` of positive degree it is `0`.) -/
def ptValue {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} (Λ : FormSpace δ → ℚ≥0) (o : PtOrientation R hn hR) {m : ℕ} (η : EpForm R m) (x : R.S.A.X.PObj.Level 1) : ℝ :=
  (branchSum R Λ (ptSign o x) : ℝ) * η.1 x fun _ => 0

open Classical in
/-- The value at a building `α`, taken at an object over `α`. -/
def bldValue {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} (Λ : FormSpace δ → ℚ≥0) (o : PtOrientation R hn hR) {m : ℕ} (η : EpForm R m) (α : Building H 3 (δ.δ 0).δ) : ℝ :=
  if hx : ∃ x : R.S.A.X.PObj.Level 1, R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α then ptValue Λ o η hx.choose else 0

variable (R 𝒰 Λ) in
/-- The isomorphism classes of the solutions with `ind D = 1` in the class `a`; marked points are allowed. -/
def oneSolutions (a : BClass H) : Set (Cl H 3 (δ.δ 0).δ) := {z | z.out.cls = a ∧ IsSolutionFor 𝒰 Λ z.out ∧ HasInd R z.out 1}

variable (𝒰) in
/-- **The sum over the solutions with `ind D = 1`** in the class `a`: each isomorphism class with the weight `1/#Aut`. -/
def zeroSum {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} (Λ : FormSpace δ → ℚ≥0) (a : BClass H) (o : PtOrientation R hn hR) {m : ℕ} (η : EpForm R m) : ℝ :=
  ∑ᶠ z ∈ oneSolutions R 𝒰 Λ a, (wt z.out : ℝ) * bldValue Λ o η z.out

omit [CompactSpace Q] [HasProperEmbedding E Q] in
theorem _root_.Polyfold.EpGroupoid.epForm_mor {A : EP.{1}} {m : ℕ} (η : ↥(A.X.epForms m)) (φ : A.Mor) {x y : A.X.PObj.Level 1} (hx : A.X.PObj.levelVal 1 x = A.X.src φ) (hy : A.X.PObj.levelVal 1 y = A.X.tgt φ) :
    (η.1 y fun _ => 0) = η.1 x fun _ => 0 := by
  let ψ : A.X.PMor.Level 1 := A.X.PMor.levelMk 1 φ ((A.X.mem_levelSet_src_iff (m := 1) φ).1 (hx ▸ A.X.PObj.levelVal_mem x))
  have hψ : A.X.PMor.levelVal 1 ψ = φ := A.X.PMor.levelVal_levelMk 1 _ _
  have e1 : liftLevelOneMap A.X.isScSmoothMap_src ψ = x := A.X.PObj.levelVal_injective 1 ((A.X.PObj.levelVal_levelMk 1 _ _).trans ((congrArg _ hψ).trans hx.symm))
  have e2 : liftLevelOneMap A.X.isScSmoothMap_tgt ψ = y := A.X.PObj.levelVal_injective 1 ((A.X.PObj.levelVal_levelMk 1 _ _).trans ((congrArg _ hψ).trans hy.symm))
  have h1 := congrFun (A.X.isMorCompatible_iff_formPullback.1 η.2.2) ψ
  have h2 := DFunLike.congr_fun h1 fun _ => 0
  have key : ∀ {f : A.Mor → A.Obj} (hf : A.X.PMor.IsScSmoothMap A.X.PObj f), (formPullback hf η.1 ψ fun _ => 0) = η.1 (liftLevelOneMap hf ψ) fun _ => 0 := fun hf => by
    change (η.1 (liftLevelOneMap hf ψ)) (fun i => tangentFiberMap hf ψ 0) = _
    simp only [map_zero]
  rw [key, key, e1, e2] at h2
  exact h2.symm

/-- The canonical orientation at `y` depends on `o` only through its value at `y`. -/
theorem _root_.Polyfold.SBLocalization.canonicalOrientation_congr {A : SEP.{1}} {f : A.Obj → A.W} (Λ : A.W → ℚ≥0) (hf : A.B.IsScFredholmSection f) (hsec : A.B.HasScPlusSectionsThrough) {o o' : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hf y hy}
    {y : A.Obj} (h : ∀ hy, o y hy = o' y hy) : canonicalOrientation Λ hf hsec o y = canonicalOrientation Λ hf hsec o' y := by
  classical
  unfold canonicalOrientation
  split_ifs with hK
  · unfold KernelBranching.canonSum
    refine Finset.sum_congr rfl fun i _ => congrArg (fun g => Finsupp.single g _) ?_
    unfold KernelBranching.orTangent
    congr 1
    unfold KernelBranching.frames
    simp only [h]
  · rfl

theorem finsupp_sum_neg {α : Type*} (F : α →₀ ℚ≥0) (s : α → ℚ) : (F.sum fun L q => (q : ℚ) * -s L) = -F.sum fun L q => (q : ℚ) * s L := by
  rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun L _ => mul_neg _ _

theorem _root_.Polyfold.EpGroupoid.FormEval.tameBranchedIntegral_smul {Obj Mor : Type 1} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
    {m : ℕ} {Θ : Obj → ℚ} {T : Obj → X.PObj.OrTangent →₀ ℚ} {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] (F : X.FormEval m Ω) (hm : 0 < m) (hΘ : X.IsBranchedEpSubgroupoid Θ) (hcpt : X.IsCompactBranched Θ) (hT : X.IsOrientation Θ T)
    (hloc : ∀ x ∈ EpGroupoid.supp Θ, ∃ C : X.OrientedTameStructure m Θ x, C.Represents T) (c : ℝ) (η : Ω) : F.tameBranchedIntegral hm hΘ hcpt hT hloc (c • η) = c * F.tameBranchedIntegral hm hΘ hcpt hT hloc η := by
  simp only [FormEval.tameBranchedIntegral, FormEval.concreteBranchedIntegral, branchedIntegral, map_smul]
  rfl

theorem _root_.Polyfold.EP.epFormsInftyOf_smul (A : EP.{1}) (m : ℕ) (c : ℝ) (η : ↥(A.X.epForms m)) : A.epFormsInftyOf m 0 (c • η) = c • A.epFormsInftyOf m 0 η := map_smul (A.epFormsInftyOf m 0) c η

namespace PerturbationOver

variable {hn hR} {a : BClass H} {m : ℕ} {o o' : PtOrientation R hn hR}

include h in
theorem ptValue_mor {V : Set R.S.A.Obj} (ho : IsOrOver V o) (η : EpForm R m) (φ : R.S.A.Mor) {x y : R.S.A.X.PObj.Level 1} (hxV : R.S.A.X.PObj.levelVal 1 x ∈ V) (hU : R.g (R.S.A.X.PObj.levelVal 1 x) ∈ 𝒰)
    (hx : R.S.A.X.PObj.levelVal 1 x = R.S.A.X.src φ) (hy : R.S.A.X.PObj.levelVal 1 y = R.S.A.X.tgt φ) (hxs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hys : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) :
    ptValue Λ o η y = ptValue Λ o η x := by
  have key : ∀ {p q : R.S.A.Obj} (h1 : R.S.A.X.src φ = p) (h2 : R.S.A.X.tgt φ = q) (hp : p ∈ R.S.A.X.PObj.smoothSet) (hq : q ∈ R.S.A.X.PObj.smoothSet), p ∈ V →
      R.S.A.E.orMor (isTameFredholm_rep hn hR).1 (hasScPlusSectionsThrough_rep R) φ h1 h2 hp hq (o p hp) = o q hq := by
    rintro _ _ rfl rfl hp hq hV
    exact ho.invariant φ hV hp hq
  unfold ptValue
  rw [epForm_mor (A := R.S.A.baseEP) η φ hx hy, _root_.SFT.branchSum_mor_of (isTameFredholm_rep hn hR).1 φ (h.nonempty_localLinData hU) hx hy (s := ptSign o x) (s' := ptSign o y) fun L _ => ?_]
  unfold ptSign
  rw [dif_pos hys, dif_pos hxs, ← key hx.symm hy.symm hxs hys hxV]
  exact isoSign_conjOp _ _ φ _ hx hy hxs hys _ L

include h in
theorem mem_zeroPart {α : Building H 3 (δ.δ 0).δ} (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hα : IsSolutionFor 𝒰 Λ α) (hi : HasInd R α 1) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) :
    R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 α.cls ((0 : ℕ) : ℤ) :=
  h.mem_indexClassPart_of_solution hn hR hα (k := ((0 : ℕ) : ℤ)) (by simpa using hi) hx

include h in
/-- **The value at a solution does not depend on the object over it.** -/
theorem bldValue_eq {α : Building H 3 (δ.δ 0).δ} (ho : IsOrOver (indexClassPart R 𝒰 α.cls ((0 : ℕ) : ℤ)) o) (η : EpForm R m) (hα : IsSolutionFor 𝒰 Λ α) (hi : HasInd R α 1) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) :
    bldValue Λ o η α = ptValue Λ o η x := by
  have h1 : ∃ x : R.S.A.X.PObj.Level 1, R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α := ⟨x, hx⟩
  rw [bldValue, dif_pos h1]
  obtain ⟨φ, h3, h4⟩ := (GroupoidStr.π_eq_π_iff _).1 ((g_eq_iff R).1 (hx.trans h1.choose_spec.symm))
  exact h.ptValue_mor ho η φ (h.mem_zeroPart hn hR hα hi hx) (hx ▸ hα.1) h3.symm h4.symm (h.exists_level hR (isTameFredholm_rep hn hR).1 hα hx).choose_spec.2.1 (h.exists_level hR (isTameFredholm_rep hn hR).1 hα h1.choose_spec).choose_spec.2.1

include h in
theorem exists_level_obj (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) : ∃ x : R.S.A.X.PObj.Level 1, R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α := by
  obtain ⟨y, hy⟩ := surjective_g R (buildingClass δ α)
  obtain ⟨x, hx, -⟩ := h.exists_level hR (isTameFredholm_rep hn hR).1 hα hy
  exact ⟨x, hx ▸ hy⟩

include h in
theorem finite_oneSolutions (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (a : BClass H) : (oneSolutions R 𝒰 Λ a).Finite := by
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  obtain ⟨h0, h1, h2, h3⟩ := isTameBranched_indicator hF hft (hasScPlusSectionsThrough_rep R) isWFunctor_pullΛ (h.isOpen_indexClassPart (a := a) (0 : ℕ)) (isSaturated_indexClassPart hF (0 : ℕ)) (fun x hx => h.hasRepNear_classPart hx.1)
    (fun x hx hpos => h.generalPos_classPart hx.1 hpos) (fun x hx hpos => h.isIndexAt_of_mem hF hft hx hpos) (h.isCompact_support_index hR hF hft (0 : ℕ))
  have h4 := (finite_orbitSupp_of_dim_zero h0.isFunctorial h1 h2 h3).image R.S.γ
  refine Finite.of_finite_image (f := fun z : Cl H 3 (δ.δ 0).δ => buildingClass δ z.out) (h4.subset ?_) fun z _ w _ hzw => ?_
  · rintro _ ⟨z, ⟨rfl, h6, h7⟩, rfl⟩
    obtain ⟨x, hx⟩ := h.exists_level_obj hn hR h6
    have h10 := h.mem_zeroPart hn hR h6 h7 hx
    refine ⟨_, ⟨_, ?_, rfl⟩, hx⟩
    change (0 : ℚ) < indicator _ _ (R.S.A.X.PObj.levelVal 1 x)
    rw [indicator_of_mem h10]
    exact_mod_cast (h.exists_level hR hF h6 hx).choose_spec.2.2.1
  · have h5 := toCl_eq_iff.2 (buildingClass_eq.1 hzw)
    rwa [toCl_out, toCl_out] at h5

include h in
/-- If the values at all objects over solutions are multiplied by `c`, so is the sum. -/
theorem zeroSum_eq_mul (ho : IsOrOver (indexClassPart R 𝒰 a ((0 : ℕ) : ℤ)) o) (ho' : IsOrOver (indexClassPart R 𝒰 a ((0 : ℕ) : ℤ)) o') {m' : ℕ} (η : EpForm R m) (η' : EpForm R m') (c : ℝ)
    (hc : ∀ x : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 a ((0 : ℕ) : ℤ) → 0 < modelTheta R Λ (R.S.A.X.PObj.levelVal 1 x) → ptValue Λ o' η' x = c * ptValue Λ o η x) :
    zeroSum 𝒰 Λ a o' η' = c * zeroSum 𝒰 Λ a o η := by
  unfold zeroSum
  rw [finsum_mem_eq_finite_toFinset_sum _ (h.finite_oneSolutions hn hR a), finsum_mem_eq_finite_toFinset_sum _ (h.finite_oneSolutions hn hR a), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨rfl, hα, hi⟩ := (h.finite_oneSolutions hn hR _).mem_toFinset.1 hz
  obtain ⟨x, hx⟩ := h.exists_level_obj hn hR hα
  have hpos : 0 < modelTheta R Λ (R.S.A.X.PObj.levelVal 1 x) := by
    have h1 := pullΛ_section hR (isTameFredholm_rep hn hR).1.1.1.1 Λ hx
    have h2 : pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x)) > 0 := h1 ▸ hα.2
    exact_mod_cast h2
  rw [h.bldValue_eq ho η hα hi hx, h.bldValue_eq ho' η' hα hi hx, hc x (h.mem_zeroPart hn hR hα hi hx) hpos]
  ring

/-! ## 2. The value of a form on the solutions of a class -/

/-- **The value of a form `η` of degree `m` on the solutions of index `m` in the class `a`**, for the orientation `o`: the branched integral for `m > 0`, the sum over the solutions for `m = 0`. -/
def partValue (ho : IsOrOver (indexClassPart R 𝒰 a m) o) (η : EpForm R m) : ℝ :=
  if hm : 0 < m then
    (R.S.A.baseEP.epFormsInftyEval m).tameBranchedIntegral hm ((h.tameOrientedOver_of_orientation subset_rfl ho).isBranched (h.isCompact_support_index hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 m))
      ((h.tameOrientedOver_of_orientation subset_rfl ho).isCompactBranched (h.isCompact_support_index hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 m)) (h.tameOrientedOver_of_orientation subset_rfl ho).isOrientation
      (h.tameOrientedOver_of_orientation subset_rfl ho).exists_represents (R.S.A.baseEP.epFormsInftyOf m 0 η)
  else zeroSum 𝒰 Λ a o η

/-- **The value depends only on the orientation over the part of the class.** -/
theorem partValue_congr (ho : IsOrOver (indexClassPart R 𝒰 a m) o) (ho' : IsOrOver (indexClassPart R 𝒰 a m) o') (he : ∀ y ∈ indexClassPart R 𝒰 a m, ∀ hy, o' y hy = o y hy) (η : EpForm R m) : h.partValue ho' η = h.partValue ho η := by
  unfold partValue
  split_ifs with hm
  · refine R.S.A.baseEP.tameBranchedIntegral_congr_orientation hm _ _ _ _ (fun y _ => ?_) _ _ _
    unfold extT
    by_cases hy : y ∈ indexClassPart R 𝒰 a m ∩ EpGroupoid.supp (modelTheta R Λ)
    · rw [indicator_of_mem hy, indicator_of_mem hy]
      exact canonicalOrientation_congr _ _ _ fun hys => he y hy.1 hys
    · rw [indicator_of_notMem hy, indicator_of_notMem hy]
  · obtain rfl : m = 0 := by omega
    refine (h.zeroSum_eq_mul ho ho' η η 1 fun x hx _ => ?_).trans (one_mul _)
    have : ptSign o' x = ptSign o x := by
      funext L
      unfold ptSign
      split_ifs with hys
      · rw [he _ hx hys]
      · rfl
    rw [one_mul, ptValue, ptValue, this]

/-- **The reversed orientation gives the opposite value.** -/
theorem partValue_neg (ho : IsOrOver (indexClassPart R 𝒰 a m) o) (ho' : IsOrOver (indexClassPart R 𝒰 a m) o') (he : ∀ y ∈ indexClassPart R 𝒰 a m, ∀ hy, o' y hy ≠ o y hy) (η : EpForm R m) : h.partValue ho' η = -h.partValue ho η := by
  unfold partValue
  split_ifs with hm
  · refine TameOrientedOver.integral_reversed _ hm (h.tameOrientedOver_of_orientation subset_rfl ho) (h.tameOrientedOver_of_orientation subset_rfl ho') (h.isCompact_support_index hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 m) (fun x hx hpos => ?_) _
    have hpos' : 0 < pullΛ R Λ (R.F x) := by exact_mod_cast hpos
    exact isReversedAt_canonicalOrientation ho ho' he hx (h.hasRepNear_classPart hx.1) hpos' (h.generalPos_classPart hx.1 hpos') (h.isIndexAt_of_mem (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 hx hpos')
  · obtain rfl : m = 0 := by omega
    refine (h.zeroSum_eq_mul ho ho' η η (-1) fun x hx _ => ?_).trans (neg_one_mul _)
    have : branchSum R Λ (ptSign o' x) = -branchSum R Λ (ptSign o x) := by
      refine Eq.trans (congrArg _ (funext fun L => ?_)) (finsupp_sum_neg _ (ptSign o x))
      unfold ptSign
      split_ifs with hys
      · exact isoSign_of_ne _ hys (he _ hx hys) L
      · exact neg_zero.symm
    rw [ptValue, ptValue, this]
    push_cast
    ring

theorem partValue_smul (ho : IsOrOver (indexClassPart R 𝒰 a m) o) (c : ℝ) (η : EpForm R m) : h.partValue ho (c • η) = c * h.partValue ho η := by
  unfold partValue
  split_ifs with hm
  · exact (congrArg _ (EP.epFormsInftyOf_smul R.S.A.baseEP m c η)).trans (FormEval.tameBranchedIntegral_smul _ hm _ _ _ _ c _)
  · obtain rfl : m = 0 := by omega
    refine h.zeroSum_eq_mul ho ho η (c • η) c fun x _ _ => ?_
    unfold ptValue
    have : ((c • η : EpForm R 0).1 x fun _ => 0) = c * η.1 x fun _ => 0 := rfl
    rw [this]
    ring

/-- **The value is `0` if the form vanishes at the solutions in the part.** -/
theorem partValue_eq_zero (ho : IsOrOver (indexClassPart R 𝒰 a m) o) (η : EpForm R m) (h0 : ∀ x : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 a m → 0 < modelTheta R Λ (R.S.A.X.PObj.levelVal 1 x) → η.1 x = 0) : h.partValue ho η = 0 := by
  unfold partValue
  split_ifs with hm
  · refine TameOrientedOver.integral_eq_zero _ hm (h.tameOrientedOver_of_orientation subset_rfl ho) (h.isCompact_support_index hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 m) _ fun y hy hpos N hN hyN α hα => ?_
    rw [R.S.A.baseEP.epFormsInftyEval_of_zero m η hN hyN hα, epFormEval_ev, evalFamily, dif_pos hm]
    split_ifs with hf
    · have h1 : R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.tangentProj (α ⟨0, hm⟩)) = y := (hα ⟨0, hm⟩).1
      rw [h0 _ (h1.symm ▸ hy) (h1.symm ▸ hpos)]
      rfl
    · rfl
  · obtain rfl : m = 0 := by omega
    refine (h.zeroSum_eq_mul ho ho η η 0 fun x hx hpos => ?_).trans (zero_mul _)
    rw [zero_mul, ptValue, h0 x hx hpos]
    exact mul_zero _

end PerturbationOver

/-- The value `PerturbationOver.partValue` for a consistent perturbation. -/
abbrev ConsistentPerturbation.partValue (h : ConsistentPerturbation R 𝒰 Λ) {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {a : BClass H} {m : ℕ} {o : PtOrientation R hn hR} (ho : IsOrOver (indexClassPart R 𝒰 a m) o) (η : EpForm R m) : ℝ := h.over.partValue ho η

end SFT
