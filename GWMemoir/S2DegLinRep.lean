import GWMemoir.S2DegLinLev

/-!
# `D f_u(0) = D_Z + S` on level `0` at a smooth centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) and Theorem 4.6 (p. 101) on `sphere3`, `J = jStd`, at a smooth centre `u`.  For a
continuous section `η` of `u*TS²` represented by `v` and `ξ = Ψ_u η`:

* `s2_mfderiv_C2'`: the derivative of a map `S² → ℂ²` read in the chart at `z`, from an
  identity near the point;
* **`s2_formAt_CR`**: `Ψ_u⁻¹ (½ (dξ + i dξ j) + Z ξ)` read in the chart at `z` for the point
  and at `u(z)` for the value is `Q(x, 0)(dc̃) + R̃_u(x) c̃(x)`, by
  `GWMemoir.S2DegLin.s2_conj_dbar`;
* **`s2_isFormRep_DF_sub`**: `D f_u(0) v − S v` represents `Ψ_u⁻¹ (½ (dξ + i dξ j) + Z ξ)`, `S`
  the block multiplier `GWMemoir.S2DegLin.s2DfB`;
* **`s2DF_eq_s2CR_add`**: `D f_u(0) v = D_Z v + S v` for every `v` of the section space, `D_Z`
  the operator `GWMemoir.S2Deg.degCR` of `O(k)` (`P_k = P₂ ∘ u`).

At `u = id` this is `GWMemoir.S2LevRep`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2DegLin

/-- **The derivative of a map `S² → ℂ²` in the chart at `z`**: if `f ∘ φ_z⁻¹ = F` near `x` and
`F` is differentiable at `x`, then `df(φ_z⁻¹ x) ∘ T_{z → y} = dF(x)`. -/
lemma s2_mfderiv_C2' (z : S2) {f : S2 → C2} {F : E2 → C2} {x : E2}
    (hF : DifferentiableAt ℝ F x)
    (hE : ∀ᶠ x' in 𝓝 x, f ((extChartAt 𝓘(ℝ, E2) z).symm x') = F x') (w : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, C2) f ((extChartAt 𝓘(ℝ, E2) z).symm x)
      (tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm x)
        ((extChartAt 𝓘(ℝ, E2) z).symm x) w) = fderiv ℝ F x w := by
  set ψ := extChartAt 𝓘(ℝ, E2) z
  set q := ψ.symm x
  have hq : q ∈ ψ.source := s2_symm_mem_source z x
  have hψq : ψ q = x := ψ.right_inv (s2_mem_target z x)
  have hct : ContinuousAt ψ q :=
    (continuousOn_extChartAt z).continuousAt ((isOpen_extChartAt_source z).mem_nhds hq)
  have hE' : ∀ᶠ y in 𝓝 q, f (ψ.symm (ψ y)) = F (ψ y) :=
    hct.tendsto.eventually (p := fun x' => f (ψ.symm x') = F x') (by rw [hψq]; exact hE)
  have hfe : f =ᶠ[𝓝 q] (F ∘ ψ) := by
    filter_upwards [(isOpen_extChartAt_source z).mem_nhds hq, hE'] with y hy h
    rw [Function.comp_apply, ← h, ψ.left_inv hy]
  have hc := s2_mdifferentiableAt_chart z q hq
  have hF' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, C2) F (ψ q) := by
    rw [hψq]; exact hF.mdifferentiableAt
  rw [hfe.mfderiv_eq, mfderiv_comp q hF' hc, mfderiv_eq_fderiv, s2_mfderiv_chart z q hq, hψq]
  change fderiv ℝ F x (tangentCoordChange 𝓘(ℝ, E2) q z q
    (tangentCoordChange 𝓘(ℝ, E2) z q q w)) = _
  rw [s2_tcc_inv' z q hq]

section Rep

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {k : ℕ} (hk : ∀ y : sphere3.S, projK k y = P2 (u y))
  {Z₀ : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2} (hZ : IsDiscSmooth Z₀) (hZa : IsAntiZ (jC2.J 0) Z₀)

include hu in
variable (Z₀) in
/-- **`Ψ_u⁻¹ (½ (dξ + i dξ j) + Z ξ)` read in two charts**: `Q(p, 0)(dc̃) + R̃_u(p) c̃(p)`, for
`p` in the domain of `U`. -/
theorem s2_formAt_CR (z : S2) (η : Section E2 sphere3) (p w : E2) (hp : p ∈ s2UDom u z)
    (hdiff : DifferentiableAt ℝ (s2C u z η) p) :
    formAt u z (fun y => (s2PsiInv (u y)).comp (s2CRForm Z₀ (fun y => s2Psi (u y) (η y)) y))
      ((extChartAt 𝓘(ℝ, E2) z).symm p) w =
      s2Qm jStd u z (p, 0) (fderiv ℝ (s2C u z η) p) w + s2RCL Z₀ u z p w (s2C u z η p) := by
  have hy := s2_symm_mem_source z p
  have hE : ∀ᶠ p' in 𝓝 p,
      (fun y : S2 => s2Psi (u y) (η y)) ((extChartAt 𝓘(ℝ, E2) z).symm p') =
        s2PsiU u z p' (s2C u z η p') := by
    filter_upwards [(isOpen_s2UDom hu.continuous z).mem_nhds hp] with p' hp'
    exact (s2PsiU_s2C η hp').symm
  have hE' : s2Psi (u ((extChartAt 𝓘(ℝ, E2) z).symm p)) (η ((extChartAt 𝓘(ℝ, E2) z).symm p)) =
      s2PsiU u z p (s2C u z η p) := (s2PsiU_s2C η hp).symm
  have hF : DifferentiableAt ℝ (fun p' => s2PsiU u z p' (s2C u z η p')) p :=
    (differentiableAt_s2PsiU hu hp).clm_apply hdiff
  have hm := s2_mfderiv_C2' z (f := fun y : S2 => s2Psi (u y) (η y)) hF hE
  have hj : jStd.J ((extChartAt 𝓘(ℝ, E2) z).symm p)
      (tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm p)
        ((extChartAt 𝓘(ℝ, E2) z).symm p) w) =
      tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm p)
        ((extChartAt 𝓘(ℝ, E2) z).symm p) (s2J jStd z p w) := by
    simp only [s2J, qJMat, ContinuousLinearMap.comp_apply]
    rw [s2_tcc_inv z _ hy]
  simp only [formAt, ContinuousLinearMap.comp_apply, s2CRForm_apply]
  erw [hj, hm, hm, hE', ← s2PsiInvU_eq hp]
  rw [s2RCL_apply, ← add_assoc, ← s2_conj_dbar hu hp hdiff w, s2PsiInvC_one_sub, ← map_add]
  rfl

include hu hA in
variable (Z₀) in
/-- **The disc block of `Ψ_u⁻¹ (½ (dξ + i dξ j) + Z ξ)` in the charts at the centre.** -/
theorem s2_formDiscRep_CR (η : Section E2 sphere3) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) {x : ℝ × ℝ} (hx : x ∈ KP)
    (hd : ∀ l, DifferentiableAt ℝ (cU A i l η) x) :
    formDiscRep A i d k
        (fun y => (s2PsiInv (u y)).comp (s2CRForm Z₀ (fun y => s2Psi (u y) (η y)) y)) x =
      discCut x * crd k (s2Qm jStd u (A.center i) (sphere3.place (A.center i) (A.ε i) x, 0)
          (fderiv ℝ (s2C u (A.center i) η) (sphere3.place (A.center i) (A.ε i) x))
          (EuclideanSpace.single d 1) +
        s2RCL Z₀ u (A.center i) (sphere3.place (A.center i) (A.ε i) x)
          (EuclideanSpace.single d 1)
          (s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) x))) := by
  have hdiff := (s2C_hasFDerivAt A i η (A.ε_pos i).ne' hd).1
  exact congrArg (fun r => discCut x * crd k r)
    (s2_formAt_CR hu Z₀ (A.center i) η _ (EuclideanSpace.single d 1)
      (place_mem_s2UDom hA i hx) hdiff)

/-- **A tuple of fibre blocks is determined by the form it represents** (no nodes). -/
lemma isFormRep_unique {ζ : Form E2 sphere3} {w w' : (fibreBlocks A δ h0 hmono) 0}
    (h : IsFormRep ζ w) (h' : IsFormRep ζ w') : w = w' := by
  refine Prod.ext (funext fun o => ?_)
    (funext fun jk => (isEmpty_neck_of_nodes_empty rfl A).elim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  exact Lp.ext ((h.1 o.1 o.2.1 o.2.2).trans (h'.1 o.1 o.2.1 o.2.2).symm)

include hZ in
/-- **`D f_u(0) v − S v` represents `Ψ_u⁻¹ (½ (dξ + i dξ j) + Z ξ)`**, `ξ = Ψ_u η`, for `η`
continuous represented by `v`. -/
theorem s2_isFormRep_DF_sub {η : Section E2 sphere3} (hc : IsContSection u η)
    {v : (s2SecSc hu hA δ h0 hmono) 0} (hr : IsRep η v.1) :
    IsFormRep (fun y => (s2PsiInv (u y)).comp (s2CRForm Z₀ (fun y => s2Psi (u y) (η y)) y))
      ((s2DF jStd hu hA G δ h0 hmono v).1 - s2DfB hu hA G δ h0 hmono hZ v.1) := by
  refine ⟨fun i d k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl A).elim j⟩
  have hR : ∀ t : Fin 2 × Fin (Module.finrank ℝ E2),
      (H.val (s2ruL hu hA G δ h0 hmono 0 (i, t.1, t.2) v.1) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
        discCut x * ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1)) := fun t => by
    rw [val_s2ruL_zero]
    exact ruBlock_rep sphere3_chartsOnto hu hA G δ h0 hmono hc hr i t.1 t.2
  filter_upwards [val_sub_ae ((s2DF jStd hu hA G δ h0 hmono v).1.1 (i, d, k))
      ((s2DfB hu hA G δ h0 hmono hZ v.1).1 (i, d, k)),
    coeFn_s2DBlk jStd hu hA G δ h0 hmono 0 v.1 (i, d, k),
    coeFn_s2DfB hu hA G δ h0 hmono hZ v.1 (i, d, k),
    ae_all_iff.2 fun l => recOp_rep sphere3_chartsOnto hu hA G δ h0 hmono hr i l,
    ae_all_iff.2 hR, ae_disc_or_ext] with x h1 h2 h3 h4 h5 h6
  change H.val ((s2DF jStd hu hA G δ h0 hmono v).1.1 (i, d, k) -
    (s2DfB hu hA G δ h0 hmono hZ v.1).1 (i, d, k)) x = _
  have h2' : H.val ((s2DF jStd hu hA G δ h0 hmono v).1.1 (i, d, k)) x = _ := h2
  refine h1.trans ?_
  erw [h2', h3]
  simp only [h5]
  rcases h6 with ⟨-, hxD | hxE⟩
  · have hxc : x ∈ closedDisc := discD_sub_closedDisc hxD
    have hε : A.ε i ≠ 0 := (A.ε_pos i).ne'
    set p := sphere3.place (A.center i) (A.ε i) x
    have hrec : ∀ l, H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono 0
        v.1).1 (i, l)) x = crd l (s2C u (A.center i) η p) := fun l => by
      rw [h4 l, chiP_eq_one hxc, one_mul]; rfl
    have hrec' : ∀ l, H.val (s2recT hu hA G δ h0 hmono 0 v.1 i l) x =
        crd l (s2C u (A.center i) η p) := fun l => hrec l
    simp only [hrec, hrec']
    have D := fun l => (exists_discC1U sphere3_chartsOnto hu hA δ h0 hmono hc hr i
      l).some
    have hd : ∀ l, DifferentiableAt ℝ (cU A i l η) x := fun l => ((D l).cU_deriv hxD).1
    rw [s2_formDiscRep_CR hu hA Z₀ η i d k (closedDisc_sub_KP hxc) hd]
    obtain ⟨-, hder⟩ := s2C_hasFDerivAt A i η hε hd
    have hL : fderiv ℝ (s2C u (A.center i) η) p = ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
        ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1)) • s2Bm t.1 t.2 := by
      refine s2_fderiv_decomp _ (fun d' l => (A.ε i)⁻¹ * fderiv ℝ (cU A i l η) x (dir2 d'))
        fun d' => ?_
      rw [hder d', Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [smul_smul]
    have hQ : ∀ t : Fin 2 × Fin (Module.finrank ℝ E2),
        s2gQ jStd u (A.center i) (A.ε i) (s2BlkEps jStd hu hA) k d t.1 t.2 (s2y0 x) =
          crd k (s2Qm jStd u (A.center i) (p, 0) (s2Bm t.1 t.2)
            (EuclideanSpace.single d 1)) := fun t => by
      exact (s2gQ_y0 (u := u) jStd (A.center i) (A.ε i) (s2BlkEps jStd hu hA)
        (s2BlkEps_pos jStd hu hA) hxc k d t.1 t.2).trans (by erw [s2Qm_zero])
    have hRC : s2RCL Z₀ u (A.center i) p (EuclideanSpace.single d 1)
        (s2C u (A.center i) η p) =
        ∑ l, crd l (s2C u (A.center i) η p) •
          s2RCL Z₀ u (A.center i) p (EuclideanSpace.single d 1) (Module.finBasis ℝ E2 l) := by
      conv_lhs => rw [← (Module.finBasis ℝ E2).sum_repr (s2C u (A.center i) η p)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_smul]; rfl
    simp only [hQ]
    erw [hL, s2Qm_sum, hRC]
    simp only [s2DfCoef, _root_.sum_apply, _root_.smul_apply, map_add, map_sum, map_smul,
      smul_eq_mul]
    have e1 : ∑ l, discCut x * (NcAny.pG
          (s2gP jStd u (A.center i) (A.ε i) (s2BlkEps jStd hu hA) k d)
          (Sum.inr l) (s2y0 x) - crd k (s2RCL Z₀ u (A.center i) p (EuclideanSpace.single d 1)
            (Module.finBasis ℝ E2 l))) * crd l (s2C u (A.center i) η p) =
        discCut x * ∑ l, NcAny.pG
          (s2gP jStd u (A.center i) (A.ε i) (s2BlkEps jStd hu hA) k d)
          (Sum.inr l) (s2y0 x) * crd l (s2C u (A.center i) η p) -
        discCut x * ∑ l, crd l (s2C u (A.center i) η p) *
          crd k (s2RCL Z₀ u (A.center i) p (EuclideanSpace.single d 1)
            (Module.finBasis ℝ E2 l)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    have e2 : ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
        crd k (s2Qm jStd u (A.center i) (p, 0) (s2Bm t.1 t.2) (EuclideanSpace.single d 1)) *
          (discCut x * ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1))) =
        discCut x * ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
          ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1)) *
            crd k (s2Qm jStd u (A.center i) (p, 0) (s2Bm t.1 t.2)
              (EuclideanSpace.single d 1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [e1, e2]
    ring
  · have hcl := not_mem_closedDisc_of_extD hxE
    simp only [formDiscRep, s2DfCoef, discCut_eq_zero hcl, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, sub_zero]

include hZ in
/-- **`D f_u(0) = D_Z + S` on level `0`**: for every `v` of the section space,
`D f_u(0) v = D_Z v + S v` in the fibre blocks. -/
theorem s2DF_eq_s2CR_add (v : (s2SecSc hu hA δ h0 hmono) 0) :
    (s2DF jStd hu hA G δ h0 hmono v).1 =
      (S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa 0 v).1 + s2DfB hu hA G δ h0 hmono hZ v.1 := by
  obtain ⟨η, hc, hr⟩ := s2_exists_rep hu hA δ h0 hmono v
  have h := isFormRep_unique δ h0 hmono (s2_isFormRep_DF_sub hu hA G δ h0 hmono hZ hc hr)
    (s2CR_isFormRep hu hA G δ h0 hmono hk hZ hZa hc hr)
  rw [← h, sub_add_cancel]

end Rep

end S2DegLin

end GWMemoir
