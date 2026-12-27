import SFT.Invariance.BoundaryIntegral
import SFT.Lift.SignCount
import GWMemoir.TorusIntegralGlue

/-!
# The boundary degree of a branched suborbifold

HWZ, *Polyfold and Fredholm Theory*, §9.5 (Theorems 9.5.15 and 9.5.17, Stokes' theorem); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 15.

Let `Θ` be a compact oriented tame branched ep⁺-subgroupoid of dimension `m + 1`, `m ≥ 1`, and `ψ = (β, f) : X → ℝ × ℝᵐ` an invariant sc-smooth map. Let `v₀ ∈ ℝᵐ`. Suppose that at the points of `supp Θ` with `f` near `v₀` the function `β` has values in `(-∞, 1/4] ∪ [3/4, ∞)`, and that at the boundary points with `f = v₀` and `β ≥ 3/4` all branches have `d = 1`, `β = 1`, and `Tf` is injective on the tangent spaces of the boundary.

* **`finite_and_sum_boundaryDegree`**: there are finitely many such boundary points up to isomorphism, and the sum of their weights `(#G)⁻¹ ∑ σ_i (± 1)` is zero. The sign compares the orientation of the boundary of the branch with `ℝᵐ` by means of `Tf`.

The proof is Stokes' theorem for the form `ψ^*(h(t) g(v) dv)`, where `h = 0` for `t ≤ 1/3` and `h = 1` for `t ≥ 2/3`, and `g` is a bump function at `v₀` with small support.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory Polyfold Polyfold.MPolyfold Polyfold.EpGroupoid GWMemoir GWMemoir.General

noncomputable section

namespace SFT

universe u

/-! ## 1. The sign of an oriented tangent space of dimension `m + 1` -/

section Sign

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {m : ℕ}

open Classical in
/-- **The boundary sign of `T` on an oriented tangent space `g` of dimension `m + 1`**: `+1` if `T` maps a positive frame of the boundary of `g` to a positive basis of `ℝᵐ`, and `-1` otherwise. The orientation of the boundary is that of HWZ, Definition 9.3.8, with the outward vector first. -/
def bdDeg (T : P.TangentSpace → EuclideanSpace ℝ (Fin m)) (g : OrTangent P) : ℚ :=
  if ∃ (L : Set P.TangentSpace) (O : Set (Fin m → P.TangentSpace)), P.boundaryOp g = ⟨m, L, O⟩ ∧ ∃ v ∈ O, 0 < stdVol m fun k => T (v k) then 1 else -1

theorem bdDeg_eq_degSign {T : P.TangentSpace → EuclideanSpace ℝ (Fin m)} {g : OrTangent P} {L : Set P.TangentSpace} {O : Set (Fin m → P.TangentSpace)} (h : P.boundaryOp g = ⟨m, L, O⟩) : bdDeg T g = degSign T O := by
  classical
  unfold bdDeg degSign
  refine if_congr ⟨?_, fun h1 => ⟨L, O, h, h1⟩⟩ rfl rfl
  rintro ⟨L', O', h1, h2⟩
  have h3 := h.symm.trans h1
  rw [OrTangent.mk.injEq] at h3
  rwa [eq_of_heq h3.2.2]

end Sign

/-! ## 2. The integral near one boundary point -/

section Local

variable {A : EP.{1}} {m : ℕ} {ψ : A.Obj → ULift.{1} (ℝ × EuclideanSpace ℝ (Fin m))} (hψ : A.X.PObj.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) (ℝ × EuclideanSpace ℝ (Fin m)) Homeomorph.ulift.{1}) ψ) (hinv : ∀ φ : A.Mor, ψ (A.X.src φ) = ψ (A.X.tgt φ))
  {Θ : A.Obj → ℚ} {T : A.Obj → A.X.PObj.OrTangent →₀ ℚ}

/-- **The integrals over the boundary sheets near one point.** -/
theorem exists_sum_msInteg_eq (hm : 0 < m) {z : A.Obj} (hz : z ∈ supp Θ) (C : A.X.OrientedTameStructure (m + 1) Θ z) (hCT : C.Represents T) (hS : ∀ i, (C.boundarySheet i).Nonempty → C.boundarySheet i ∈ (A.epFormsInftyEval m).msheets) (h1 : (ψ z).down.1 = 1)
    (hred : ∀ g ∈ (T z).support, A.X.PObj.HasReducedCodim z 1 g ∧ InjOn (sndVec hψ) (A.X.PObj.boundaryCarrier g.carrier)) :
    ∃ W : Set A.Obj, IsOpen W ∧ z ∈ W ∧ (∀ i, ∀ y ∈ C.boundarySheet i ∩ W, (ψ y).down.2 = (ψ z).down.2 → y = z) ∧ ∀ V : Set A.Obj, IsOpen V → z ∈ V → V ⊆ W → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ (h : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin m) → ℝ) (hh : ContDiff ℝ ∞ h) (hg : ContDiff ℝ ∞ g),
      (∀ t, 3 / 4 ≤ t → h t = 1) → support g ⊆ Metric.ball (ψ z).down.2 ρ →
        ∑ i, (C.σ i : ℝ) * (A.epFormsInftyEval m).msInteg (bumpForm hψ hinv hh hg) (C.boundarySheet i) (C.boundaryOrient i).tangent (C.boundarySheet i ∩ V) = ((T z).sum fun g q => q * bdDeg (sndVec hψ) g : ℚ) * ∫ v, g v := by
  classical
  have hzM : ∀ i, z ∈ C.M i := C.mem_M
  obtain ⟨i₀, -⟩ := (C.toLocalBranchingStructure.mem_supp_iff C.mem_U).1 hz
  have hzs : z ∈ A.X.PObj.smoothSet := (C.isSmoothSubmanifold i₀).subset_smoothSet (hzM i₀)
  have hT : T z = ∑ i, Finsupp.single ((C.orient i).tangent z) (C.σ i) := by
    have h2 : T z = ∑ i with z ∈ C.M i, Finsupp.single ((C.orient i).tangent z) (C.σ i) := hCT z C.mem_U hzs
    rwa [Finset.filter_true_of_mem fun i _ => hzM i] at h2
  have hsupp : ∀ i, (C.orient i).tangent z ∈ (T z).support := fun i => by
    rw [Finsupp.mem_support_iff, hT, Finsupp.finsetSum_apply]
    refine (Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩).ne'
    · rw [Finsupp.single_apply]
      split_ifs
      exacts [(C.σ_pos j).le, le_rfl]
    · rw [Finsupp.single_eq_same]
      exact C.σ_pos i
  have hzB : ∀ i, z ∈ C.boundarySheet i := fun i => ((C.orient i).hasReducedCodim_iff_mem_boundaryStratum (hzM i)).1 (hred _ (hsupp i)).1
  choose W hW hzW hW1 hW2 using fun i => exists_msInteg_eq hψ hinv (C.isSubmanifoldOfDim i) (C.hasTameInducedStructure i) (C.orient i) hm (hS i ⟨z, hzB i⟩) (hzB i) h1 (hred _ (hsupp i)).2
  refine ⟨⋂ i, W i, isOpen_iInter_of_finite hW, mem_iInter.2 hzW, fun i y hy hf => hW1 i y ⟨hy.1, mem_iInter.1 hy.2 i⟩ hf, fun V hV hzV hVW => ?_⟩
  filter_upwards [eventually_all.2 fun i => hW2 i V hV hzV (hVW.trans (iInter_subset _ i))] with ρ hρ h g hh hg hh1 hgρ
  have h3 : (T z).sum (fun g q => q * bdDeg (sndVec hψ) g) = ∑ i, C.σ i * degSign (sndVec hψ) ((C.boundaryOrient i).frames z) := by
    rw [hT, ← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by ring)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_single_index (by simp), bdDeg_eq_degSign (C.boundaryOrient_tangent i (hzB i)).symm]
  rw [h3, Rat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Rat.cast_mul, mul_assoc]
  exact congrArg _ (hρ i h g hh hg hh1 hgρ)

/-! ## 3. The form off the points of the fibre -/

/-- The cut-off `h(t)`: `0` for `t ≤ 1/3` and `1` for `t ≥ 2/3`. -/
def cutOff (t : ℝ) : ℝ := Real.smoothTransition (3 * t - 1)

lemma contDiff_cutOff : ContDiff ℝ ∞ cutOff := Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma cutOff_eq_zero {t : ℝ} (ht : t ≤ 1 / 3) : cutOff t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

lemma cutOff_eq_one {t : ℝ} (ht : 2 / 3 ≤ t) : cutOff t = 1 := Real.smoothTransition.one_of_one_le (by linarith)

/-- `d` of the bump form vanishes at the points of the support of `Θ`. -/
theorem extDeriv_bump_eq_zero {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ContDiff ℝ ∞ g) {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsClosed K) (hgK : support g ⊆ K) {p : ℝ × EuclideanSpace ℝ (Fin m)} (hp : p.2 ∈ K → p.1 ≤ 1 / 4 ∨ 3 / 4 ≤ p.1) : _root_.extDeriv (cylForm cutOff g (stdVol m)) p = 0 := by
  by_cases h1 : p.2 ∈ K
  · rcases hp h1 with h2 | h2
    · refine extDeriv_cylForm_eq_zero (by simp) hg _ (a := 0) ?_
      filter_upwards [gt_mem_nhds (show p.1 < 1 / 3 by linarith)] with t ht
      exact cutOff_eq_zero (le_of_lt ht)
    · refine extDeriv_cylForm_eq_zero (by simp) hg _ (a := 1) ?_
      filter_upwards [lt_mem_nhds (show 2 / 3 < p.1 by linarith)] with t ht
      exact cutOff_eq_one (le_of_lt ht)
  · have h2 : cylForm cutOff g (stdVol m) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [continuous_snd.continuousAt.eventually (hK.isOpen_compl.mem_nhds h1)] with x hx
      have h3 : g x.2 = 0 := by
        by_contra h4
        exact hx (hgK h4)
      unfold cylForm
      rw [h3, mul_zero, zero_smul]
    rw [h2.extDeriv_eq]
    simp only [_root_.extDeriv, fderiv_fun_const, Pi.zero_apply]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ℝ × EuclideanSpace ℝ (Fin m)) ℝ)

/-- **The integral of `d` of the bump form is zero**, if `β ≤ 1/4` or `β ≥ 3/4` at the points of `supp Θ` with `f` in the support of `g`. -/
theorem integral_d_bumpForm_eq_zero (hΘ : A.X.IsBranchedEpSubgroupoid Θ) (hcpt : A.X.IsCompactBranched Θ) (hT : A.X.IsOrientation Θ T) (hloc : ∀ x ∈ supp Θ, ∃ C : A.X.OrientedTameStructure (m + 1) Θ x, C.Represents T) {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ContDiff ℝ ∞ g)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsClosed K) (hgK : support g ⊆ K) (hβ : ∀ y ∈ supp Θ, (ψ y).down.2 ∈ K → (ψ y).down.1 ≤ 1 / 4 ∨ 3 / 4 ≤ (ψ y).down.1) :
    (A.epFormsInftyEval (m + 1)).tameBranchedIntegral (Nat.succ_pos m) hΘ hcpt hT hloc (A.epFormsInftyD m (bumpForm hψ hinv contDiff_cutOff hg)) = 0 := by
  refine EpLocal.tameBranchedIntegral_eq_of_local (A.epFormsInftyEval (m + 1)) (Nat.succ_pos m) hΘ hcpt hT hloc _ (fun _ => 0) rfl (fun _ _ _ _ _ => (add_zero 0).symm) ?_
  rintro ⟨s, x, hx, rfl⟩
  obtain ⟨C, hS, hCT⟩ := FormEval.hcov_of_tameOpen (F := A.epFormsInftyEval (m + 1)) (FormEval.tameOpen A.X) hloc x hx
  refine ⟨Subtype.val ⁻¹' (A.X.π '' C.U), (A.X.proposition_7_1_8 _ C.isOpen_U).preimage continuous_subtype_val, ⟨x, C.mem_U, rfl⟩, x, C, hS, hCT, image_preimage_subset _ _, fun K' _ _ => ?_⟩
  have h1 : ∀ i B, (A.epFormsInftyEval (m + 1)).integ (A.epFormsInftyD m (bumpForm hψ hinv contDiff_cutOff hg)) (C.M i) (C.orient i).tangent B = 0 := fun i B => by
    refine FormEval.integ_eq_zero_of_ev_eq_zero _ _ _ fun y hy α hα => ?_
    unfold bumpForm
    rw [epFormsInftyD_pulledForm, pulledForm_ev hψ hinv (Nat.succ_pos m) _ (C.isSmoothSubmanifold i) hy.2 hα, extDeriv_bump_eq_zero hg hK hgK (hβ y (C.toLocalBranchingStructure.M_subset_supp i hy.2))]
    rfl
  unfold OrientedTameStructure.localMeasure OrientedTameStructure.sheetSum
  rw [Finset.sum_eq_zero fun i _ => ?_, mul_zero]
  exact mul_eq_zero_of_right _ (h1 i _)

/-! ## 4. The boundary degree -/

/-- Near `x` a point of `supp Θ` at which all branches have `d = 1` lies in a boundary sheet. -/
theorem exists_boundarySheet_of_mem {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor} {Θ : Obj → ℚ} {T : Obj → X.PObj.OrTangent →₀ ℚ} {m : ℕ} {x : Obj} (C : X.OrientedTameStructure (m + 1) Θ x) (hCT : C.Represents T) {y : Obj} (hyU : y ∈ C.U) (hy : y ∈ supp Θ) (hred : ∀ g ∈ (T y).support, X.PObj.HasReducedCodim y 1 g) : ∃ i, y ∈ C.boundarySheet i := by
  classical
  obtain ⟨i, hi⟩ := (C.toLocalBranchingStructure.mem_supp_iff hyU).1 hy
  refine ⟨i, ((C.orient i).hasReducedCodim_iff_mem_boundaryStratum hi).1 (hred _ ?_)⟩
  have h2 : T y = ∑ i with y ∈ C.M i, Finsupp.single ((C.orient i).tangent y) (C.σ i) := hCT y hyU ((C.isSmoothSubmanifold i).subset_smoothSet hi)
  rw [Finsupp.mem_support_iff, h2, Finsupp.finsetSum_apply]
  refine (Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, ?_⟩).ne'
  · rw [Finsupp.single_apply]
    split_ifs
    exacts [(C.σ_pos j).le, le_rfl]
  · rw [Finsupp.single_eq_same]
    exact C.σ_pos i

/-- Small neighbourhoods which are saturated in the domain of a natural representation. -/
theorem exists_saturated {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor} {z : Obj} (R : X.NaturalRep z) {O : Set Obj} (hO : IsOpen O) (hz : z ∈ O) :
    ∃ V : Set Obj, IsOpen V ∧ z ∈ V ∧ V ⊆ O ∧ V ⊆ R.U ∧ ∀ y ∈ R.U, X.π y ∈ X.π '' V → y ∈ V := by
  have := NatRepConstruction.finite_isotropy X z
  refine ⟨⋂ g, R.U ∩ R.Φ g ⁻¹' O, isOpen_iInter_of_finite fun g => (R.isScDiffeoOn_Φ g).isScSmoothOn.continuousOn.isOpen_inter_preimage R.isOpen_U hO, mem_iInter.2 fun g => ⟨R.mem_U, by rw [mem_preimage, R.Φ_self]; exact hz⟩, fun y hy => ?_, fun y hy => (mem_iInter.1 hy 1).1, fun y hy => ?_⟩
  · have h1 := mem_iInter.1 hy 1
    rw [mem_inter_iff, mem_preimage, R.Φ_one y h1.1] at h1
    exact h1.2
  · rintro ⟨w, hw, hwy⟩
    have hwU : w ∈ R.U := (mem_iInter.1 hw 1).1
    obtain ⟨g, rfl⟩ := R.exists_Φ_eq_of_π_eq hwU hy hwy.symm
    refine mem_iInter.2 fun h => ⟨hy, ?_⟩
    rw [mem_preimage, ← R.Φ_mul h g w hwU]
    exact (mem_iInter.1 hw (h * g)).2

set_option maxHeartbeats 1600000 in
include hinv in
/-- **The boundary degree is zero.** Let `Θ` be a compact oriented tame branched ep⁺-subgroupoid of dimension `m + 1`, and `ψ = (β, f)` an invariant sc-smooth map to `ℝ × ℝᵐ`. At the points of `supp Θ` with `f` near `v₀` let `β ≤ 1/4` or `β ≥ 3/4`. At the boundary points with `f = v₀` and `β ≥ 3/4` let `β = 1`, let all branches have `d = 1`, and let `Tf` be injective on the tangent spaces of their boundaries. Then these boundary points form finitely many orbits, and the sum of `(#G_z)⁻¹ ∑ q · (± 1)` over the orbits is zero, where `q · g` runs over the terms of the orientation at `z` and the sign is `bdDeg (Tf) g`. -/
theorem finite_and_sum_boundaryDegree (hm : 0 < m) (hΘ : A.X.IsBranchedEpSubgroupoid Θ) (hcpt : A.X.IsCompactBranched Θ) (hT : A.X.IsOrientation Θ T) (hloc : ∀ x ∈ supp Θ, ∃ C : A.X.OrientedTameStructure (m + 1) Θ x, C.Represents T)
    {v₀ : EuclideanSpace ℝ (Fin m)} {r : ℝ} (hr : 0 < r) (hβ : ∀ y ∈ supp Θ, (ψ y).down.2 ∈ Metric.closedBall v₀ r → (ψ y).down.1 ≤ 1 / 4 ∨ 3 / 4 ≤ (ψ y).down.1)
    (h1 : ∀ y ∈ supp (A.X.boundaryTheta Θ), (ψ y).down.2 = v₀ → 3 / 4 ≤ (ψ y).down.1 → (ψ y).down.1 = 1 ∧ ∀ g ∈ (T y).support, A.X.PObj.HasReducedCodim y 1 g ∧ InjOn (sndVec hψ) (A.X.PObj.boundaryCarrier g.carrier)) :
    {q : A.X.orbitSupp (A.X.boundaryTheta Θ) | ∃ y, A.X.π y = q.1 ∧ (ψ y).down.2 = v₀ ∧ 3 / 4 ≤ (ψ y).down.1}.Finite ∧
      ∀ z : {q : A.X.orbitSupp (A.X.boundaryTheta Θ) | ∃ y, A.X.π y = q.1 ∧ (ψ y).down.2 = v₀ ∧ 3 / 4 ≤ (ψ y).down.1} → A.Obj, (∀ q, A.X.π (z q) = q.1.1) → ∑ᶠ q, (Nat.card (A.X.Isotropy (z q)) : ℚ)⁻¹ * (T (z q)).sum (fun g q => q * bdDeg (sndVec hψ) g) = 0 := by
  classical
  set S := A.X.orbitSupp (A.X.boundaryTheta Θ) with hS
  set Z : Set S := {q | ∃ y, A.X.π y = q.1 ∧ (ψ y).down.2 = v₀ ∧ 3 / 4 ≤ (ψ y).down.1} with hZ
  have hScpt : CompactSpace S := isCompact_iff_compactSpace.1 (isCompact_orbitSupp_boundaryTheta hΘ (hasIndependentTangentSums Θ) hcpt)
  have hsat : ∀ y, ∀ q : S, A.X.π y = q.1 → y ∈ supp (A.X.boundaryTheta Θ) := fun y q hy => by
    obtain ⟨y', hy', h2⟩ := q.2
    obtain ⟨φ, rfl, rfl⟩ := A.X.π_eq_π_iff.1 (h2.trans hy.symm)
    change 0 < A.X.boundaryTheta Θ _
    rw [← isFunctorial_boundaryTheta hΘ (hasIndependentTangentSums Θ) φ]
    exact hy'
  have hψπ : ∀ y y', A.X.π y = A.X.π y' → ψ y = ψ y' := fun y y' h => by
    obtain ⟨φ, rfl, rfl⟩ := A.X.π_eq_π_iff.1 h
    exact hinv φ
  have hψc : Continuous fun y => (ψ y).down := continuous_uliftDown.comp (continuousOn_univ.1 (hψ.continuousOn.mono (subset_univ _)))
  -- the distance to the fibre
  let F₀ : A.Obj → ℝ := fun y => max (dist (ψ y).down.2 v₀) (3 / 4 - (ψ y).down.1)
  have hF₀ : Continuous F₀ := ((continuous_snd.comp hψc).dist continuous_const).max (continuous_const.sub (continuous_fst.comp hψc))
  obtain ⟨Fq, hFq, hFqπ⟩ : ∃ Fq : A.X.OrbitSpace → ℝ, Continuous Fq ∧ ∀ y, Fq (A.X.π y) = F₀ y := by
    refine ⟨fun q => F₀ (surjInv A.X.surjective_π q), ?_, fun y => ?_⟩
    · have hqm : IsOpenQuotientMap A.X.π := ⟨A.X.surjective_π, A.X.continuous_π, A.X.proposition_7_1_8⟩
      refine hqm.isQuotientMap.continuous_iff.2 (hF₀.congr fun y => ?_)
      change F₀ y = F₀ _
      simp only [F₀]
      rw [hψπ y _ (surjInv_eq A.X.surjective_π (A.X.π y)).symm]
    · simp only [F₀]
      rw [hψπ y _ (surjInv_eq A.X.surjective_π (A.X.π y)).symm]
  have hZF : ∀ q : S, q ∈ Z ↔ Fq q.1 ≤ 0 := fun q => by
    constructor
    · rintro ⟨y, h2, h3, h4⟩
      rw [← h2, hFqπ]
      exact max_le (by rw [h3, dist_self]) (by linarith)
    · intro h2
      obtain ⟨y, hy, h3⟩ := q.2
      rw [← h3, hFqπ] at h2
      exact ⟨y, h3, dist_le_zero.1 ((le_max_left _ _).trans h2), by linarith [(le_max_right _ _).trans h2]⟩
  have hZc : IsClosed Z := by
    have : Z = {q : S | Fq q.1 ≤ 0} := ext hZF
    rw [this]
    exact isClosed_le (hFq.comp continuous_subtype_val) continuous_const
  -- the local data
  have hZz : ∀ (q : Z) (y : A.Obj), A.X.π y = q.1.1 → y ∈ supp (A.X.boundaryTheta Θ) ∧ (ψ y).down.2 = v₀ ∧ 3 / 4 ≤ (ψ y).down.1 := fun q y hy => by
    obtain ⟨y', h2, h3, h4⟩ := q.2
    have h5 := hψπ y y' (hy.trans h2.symm)
    exact ⟨hsat y q.1 hy, by rw [h5]; exact h3, by rw [h5]; exact h4⟩
  have hdata : ∀ y ∈ supp (A.X.boundaryTheta Θ), (ψ y).down.2 = v₀ → 3 / 4 ≤ (ψ y).down.1 → ∃ C : A.X.OrientedTameStructure (m + 1) Θ y, C.Represents T ∧ ∃ W : Set A.Obj, IsOpen W ∧ y ∈ W ∧ (∀ i, ∀ w ∈ C.boundarySheet i ∩ W, (ψ w).down.2 = (ψ y).down.2 → w = y) ∧ ∀ V : Set A.Obj, IsOpen V → y ∈ V → V ⊆ W → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ (h : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin m) → ℝ) (hh : ContDiff ℝ ∞ h) (hg : ContDiff ℝ ∞ g),
      (∀ t, 3 / 4 ≤ t → h t = 1) → support g ⊆ Metric.ball (ψ y).down.2 ρ →
        ∑ i, (C.σ i : ℝ) * (A.epFormsInftyEval m).msInteg (bumpForm hψ hinv hh hg) (C.boundarySheet i) (C.boundaryOrient i).tangent (C.boundarySheet i ∩ V) = ((T y).sum fun g q => q * bdDeg (sndVec hψ) g : ℚ) * ∫ v, g v := fun y hy h2 h3 => by
    have hy' := supp_boundaryTheta_subset _ hy
    obtain ⟨C, hC⟩ := hloc y hy'.2
    exact ⟨C, hC, exists_sum_msInteg_eq hψ hinv hm hy'.2 C hC (fun i hi => A.boundarySheet_mem_msheets_of_loc hm hΘ hcpt hloc C i hi) (h1 y hy h2 h3).1 (h1 y hy h2 h3).2⟩
  have hopen : ∀ V : Set A.Obj, IsOpen V → IsOpen (Subtype.val ⁻¹' (A.X.π '' V) : Set S) := fun V hV => (A.X.proposition_7_1_8 _ hV).preimage continuous_subtype_val
  have hfin : Z.Finite := by
    have h2 : ∀ q ∈ Z, ∃ U ∈ 𝓝 q, ∀ q' ∈ Z, q' ∈ U → q' = q := fun q hq => by
      obtain ⟨y, hy⟩ := A.X.surjective_π q.1
      obtain ⟨h3, h4, h5⟩ := hZz ⟨q, hq⟩ y hy
      obtain ⟨C, hC, W, hW, hyW, hiso, -⟩ := hdata y h3 h4 h5
      refine ⟨_, (hopen (W ∩ C.U) (hW.inter C.isOpen_U)).mem_nhds ⟨y, ⟨hyW, C.mem_U⟩, hy⟩, fun q' hq' h6 => ?_⟩
      obtain ⟨w, hw, hwq⟩ := h6
      obtain ⟨h7, h8, h10⟩ := hZz ⟨q', hq'⟩ w hwq
      obtain ⟨i, hi⟩ := exists_boundarySheet_of_mem C hC hw.2 (supp_boundaryTheta_subset _ h7).2 fun g hg => ((h1 w h7 h8 h10).2 g hg).1
      have h9 := hiso i w ⟨hi, hw.1⟩ (h8.trans h4.symm)
      exact Subtype.ext (hwq.symm.trans ((congrArg A.X.π h9).trans hy))
    choose! U hU hU1 using h2
    obtain ⟨t, ht, htZ⟩ := hZc.isCompact.elim_nhds_subcover U hU
    refine t.finite_toSet.subset fun q hq => ?_
    obtain ⟨q', h3, h4⟩ := mem_iUnion₂.1 (htZ hq)
    rw [hU1 q' (ht q' h3) q hq h4]
    exact h3
  refine ⟨hfin, fun z hz => ?_⟩
  have := hfin.fintype
  choose C hC W hW hzW hiso hint using fun q : Z => hdata (z q) (hZz q (z q) (hz q)).1 (hZz q (z q) (hz q)).2.1 (hZz q (z q) (hz q)).2.2
  obtain ⟨O, hO, hOd⟩ := (hfin.image Subtype.val).t2_separation
  choose V hV hzV hVO hVU hVs using fun q : Z => exists_saturated (C q).rep (O := W q ∩ A.X.π ⁻¹' O q.1.1) ((hW q).inter ((hO q.1.1).2.preimage A.X.continuous_π)) ⟨hzW q, by rw [mem_preimage, hz q]; exact (hO q.1.1).1⟩
  have hVC : ∀ q, V q ⊆ (C q).U := fun q => by rw [(C q).U_eq]; exact hVU q
  let K : Z → Set S := fun q => Subtype.val ⁻¹' (A.X.π '' V q)
  have hKo : ∀ q, IsOpen (K q) := fun q => hopen _ (hV q)
  have hKd : Pairwise (Function.onFun Disjoint K) := fun q q' hqq' => by
    refine Set.disjoint_left.2 fun p hp hp' => ?_
    have h2 := hOd ⟨q.1, q.2, rfl⟩ ⟨q'.1, q'.2, rfl⟩ fun h3 => hqq' (Subtype.ext (Subtype.ext h3))
    obtain ⟨w, hw, hwp⟩ := hp
    obtain ⟨w', hw', hwp'⟩ := hp'
    exact Set.disjoint_left.1 h2 (hwp ▸ (hVO q hw).2 : p.1 ∈ O q.1.1) (hwp' ▸ (hVO q' hw').2 : p.1 ∈ O q'.1.1)
  set D : Set S := (⋃ q, K q)ᶜ with hD
  have hDc : IsClosed D := (isOpen_iUnion hKo).isClosed_compl
  obtain ⟨ρ₀, hρ₀, hρD⟩ := hDc.isCompact.exists_forall_le' (f := fun q : S => Fq q.1) (hFq.comp continuous_subtype_val).continuousOn (a := 0) fun q hq => by
    by_contra h2
    have h3 : q ∈ Z := (hZF q).2 (not_lt.1 h2)
    exact hq (mem_iUnion.2 ⟨⟨q, h3⟩, z ⟨q, h3⟩, hzV _, hz _⟩)
  obtain ⟨ρ, hρ, hρ1⟩ := ((eventually_all.2 fun q => hint q (V q) (hV q) (hzV q) fun y hy => (hVO q hy).1).and (Ioo_mem_nhdsGT (lt_min hr hρ₀))).exists
  have hρr : ρ < r := hρ1.2.trans_le (min_le_left _ _)
  have hρρ : ρ < ρ₀ := hρ1.2.trans_le (min_le_right _ _)
  let b : ContDiffBump v₀ := ⟨ρ / 4, ρ / 2, by linarith [hρ1.1], by linarith [hρ1.1]⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have hbs : support b ⊆ Metric.ball v₀ ρ := by
    rw [b.support_eq]
    exact Metric.ball_subset_ball (show ρ / 2 ≤ ρ by linarith [hρ1.1])
  set ω₀ := bumpForm hψ hinv contDiff_cutOff hb with hω₀
  let _ : MeasurableSpace S := A.X.lebesgueSigmaBoundaryH (m + 1) Θ
  set μ : SignedMeasure S := A.boundaryMeasure hm hΘ hcpt hT hloc ω₀ with hμ
  have hmeas : ∀ U : Set S, IsOpen U → MeasurableSet U := fun U hU => borel_le_lebesgueSigmaBoundaryH (m + 1) Θ _ (MeasurableSpace.measurableSet_generateFrom hU)
  have huniv : μ univ = 0 := (EP.theorem_9_5_17_all A hm hΘ hcpt hT hloc ω₀).symm.trans (integral_d_bumpForm_eq_zero hψ hinv hΘ hcpt hT hloc hb (K := Metric.closedBall v₀ r) Metric.isClosed_closedBall (hbs.trans ((Metric.ball_subset_ball hρr.le).trans Metric.ball_subset_closedBall)) hβ)
  have hDm : MeasurableSet D := (hmeas _ (isOpen_iUnion hKo)).compl
  -- the boundary off the fibre
  have hD0 : μ D = 0 := by
    refine boundaryMeasure_eq_zero_of_integ_eq_zero (A.epFormsInftyEval m) hm hΘ (A.boundaryMeasure hm hΘ hcpt hT hloc) (fun x => (Nat.card (A.X.Isotropy x) : ℝ)⁻¹) (fun _ _ => True) hcpt (T := T) (fun ω' x C hCT hx hS _ K hK hKU => A.boundaryMeasure_spec hm hΘ hcpt hT hloc ω' x C hCT hx hS K hK hKU) (fun x hx => ?_) ω₀ hDm fun x C' hx i B hB => ?_
    · obtain ⟨C', hC'⟩ := hloc x (supp_boundaryTheta_subset _ hx).2
      exact ⟨C', hC', fun i hi => A.boundarySheet_mem_msheets_of_loc hm hΘ hcpt hloc C' i hi, trivial⟩
    · refine FormEval.msInteg_eq_zero_of_ev_eq_zero _ _ _ _ fun y hy N' hN' hyN' α hα => ?_
      obtain ⟨p, hp, hpy⟩ := (hB hy.1).2
      have h2 := hρD p hp
      have h3 : F₀ y = Fq p.1 := by rw [← hFqπ, ← hpy]
      rw [← h3] at h2
      rw [hω₀, pulledForm_ev hψ hinv hm _ hN' hyN' hα, cylForm_apply]
      by_cases h4 : b (ψ y).down.2 = 0
      · rw [h4, mul_zero, zero_mul]
      · have h5 : dist (ψ y).down.2 v₀ < ρ := hbs h4
        have h6 : ρ₀ ≤ 3 / 4 - (ψ y).down.1 := by
          rcases le_max_iff.1 h2 with h7 | h7
          · linarith
          · exact h7
        have h7 := hβ y (C'.toLocalBranchingStructure.M_subset_supp i (C'.boundarySheet_subset i (hB hy.1).1)) (Metric.mem_closedBall.2 (by linarith))
        rw [cutOff_eq_zero (by rcases h7 with h7 | h7 <;> linarith), zero_mul, zero_mul]
  -- the boundary near a point of the fibre
  have hK1 : ∀ q, μ (K q) = (((Nat.card (A.X.Isotropy (z q)) : ℚ)⁻¹ * (T (z q)).sum (fun g q => q * bdDeg (sndVec hψ) g) : ℚ) : ℝ) * ∫ v, b v := fun q => by
    have hzq := hZz q (z q) (hz q)
    have hKU : Subtype.val '' K q ⊆ A.X.π '' (C q).U := by
      rintro _ ⟨p, ⟨w, hw, hwp⟩, rfl⟩
      exact ⟨w, hVC q hw, hwp⟩
    have h2 := A.boundaryMeasure_apply_all hm hΘ hcpt hT hloc ω₀ (z q) (C q) (hC q) hzq.1 (K q) (hmeas _ (hKo q)) hKU
    have h3 := hρ q cutOff b contDiff_cutOff hb (fun t ht => cutOff_eq_one (by linarith)) (by rw [hzq.2.1]; exact hbs)
    refine h2.trans ?_
    rw [Rat.cast_mul, mul_assoc, ← h3]
    push_cast
    congr 1
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_nonempty_eq (C q).boundarySheet (fun i => ((C q).σ i : ℝ) * (A.epFormsInftyEval m).msInteg ω₀ ((C q).boundarySheet i) ((C q).boundaryOrient i).tangent ((C q).boundarySheet i ∩ V q)) fun i hi => ?_)
    swap
    · rw [FormEval.msInteg_of_inter_eq_empty ω₀ _ (by rw [not_nonempty_iff_eq_empty.1 hi, inter_empty]), mul_zero]
    have h4 : A.X.π ⁻¹' (Subtype.val '' K q) ∩ (C q).boundarySheet i.1 = (C q).boundarySheet i.1 ∩ V q := by
      ext y
      constructor
      · rintro ⟨⟨p, hp, hpy⟩, hy⟩
        refine ⟨hy, hVs q y ?_ (by rw [← hpy]; exact hp)⟩
        rw [← (C q).U_eq]
        exact (C q).subset_U i.1 ((C q).boundarySheet_subset i.1 hy)
      · rintro ⟨hy, hyV⟩
        exact ⟨⟨⟨A.X.π y, (C q).π_mem_orbitSupp_boundaryTheta hy⟩, ⟨y, hyV, rfl⟩, rfl⟩, hy⟩
    change _ * (A.epFormsInftyEval m).msInteg ω₀ ((C q).boundarySheet i.1) ((C q).boundaryOrient i.1).tangent (A.X.π ⁻¹' (Subtype.val '' K q) ∩ (C q).boundarySheet i.1) = _
    rw [h4]
    rfl
  have hsum : μ univ = (∑ q, μ (K q)) + μ D := by
    rw [← union_compl_self (⋃ q, K q), VectorMeasure.of_union disjoint_compl_right (hmeas _ (isOpen_iUnion hKo)) hDm, VectorMeasure.of_disjoint_iUnion (fun q => hmeas _ (hKo q)) hKd, tsum_fintype]
  rw [huniv, hD0, add_zero, Finset.sum_congr rfl fun q _ => hK1 q, ← Finset.sum_mul, ← Rat.cast_sum] at hsum
  rw [finsum_eq_sum_of_fintype]
  exact_mod_cast (mul_eq_zero.1 hsum.symm).resolve_right b.integral_pos.ne'

end Local

end SFT
