import GWMemoir.P1NCXOp

/-!
# `D f_u(η₀) = D_Z ∘ C + S` on level `0` for a general local addition of `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) at a smooth point `η₀` of the ball, for `f_u` (`GWMemoir.S2Q.qF`) with `Q = S²`,
`J = jStd`, an arbitrary local addition `L`, at a smooth centre `u` on `sphere3`.

* `p1ncx_qQm_zero`: at `c = 0` the first-order coefficient of `L` is the one of the radial local
  addition, `½ (T + J̃(U x) T j̃(x))`;
* `p1ncx_C_Cg`: the chart reading of `C ξ` is `C̃ c̃`; `p1ncx_hasFDerivAt_C_Cg`: its derivative;
* **`p1ncx_isFormRep_DFv_sub`**: `D f_u(η₀) v − S v` represents
  `Ψ_u⁻¹ (½ (dξ' + i dξ' j) + Z ξ')`, `ξ' = Ψ_u C η`, for `η` continuous represented by `v`,
  `S` the block multiplier with the coefficients `p1ncxEtaCoef`;
* **`p1ncx_DFv_eq_add`**: `D f_u(η₀) v = D_Z (C v) + S v` on level `0`, `D_Z` the operator
  `GWMemoir.S2Deg.degCR` (`P_k = P₂ ∘ u`);
* `p1ncxEtaSc`: `S` as an sc⁺-operator.

For the radial local addition this is `GWMemoir.S2DegEtaRep` and the first part of
`GWMemoir.S2DegEtaIdx`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open S2Q

/-! ## 1. The first-order coefficient at `c = 0` -/

lemma p1ncx_qQm_zero (L : LocalAddition E2 S2) {u : sphere3.S → S2} {z : S2} {x : E2}
    (hx : x ∈ qUDom (E := E2) u z) (T : E2 →L[ℝ] E2) :
    qQm jStd L u z (x, 0) T = S2DegLin.s2Qm jStd u z (x, 0) T := by
  rw [qQm_zero jStd L u z hx, S2DegLin.s2Qm_zero]
  rfl

lemma p1ncx_good_fst {L : LocalAddition E2 S2} {u : sphere3.S → S2} {z : S2} {x c : E2}
    (h : (x, c) ∈ qGoodU jStd L u z) : x ∈ qUDom (E := E2) u z := h.1.1

/-! ## 2. The chart reading of `C ξ` -/

section Read

variable (L : LocalAddition E2 S2) {u : sphere3.S → S2} {η₀ η : Section E2 sphere3}

/-- **The chart reading of `C ξ`** is `C̃ c̃`. -/
lemma p1ncx_C_Cg (z : S2) {x : E2} (hx : x ∈ qUDom (E := E2) u z)
    (hdom : qY (E := E2) u z (x, qC u z η₀ x) ∈ S2Q.qDom L (u z)) :
    qC u z (fun y => p1ncxCg L u η₀ y (η y)) x = p1ncxCT L u z η₀ x (qC u z η x) := by
  rw [p1ncx_CT_eq L η₀ hx hdom]
  change _ = tangentCoordChange 𝓘(ℝ, E2) (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) (u z)
    (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) (p1ncxCg L u η₀ ((extChartAt 𝓘(ℝ, E2) z).symm x)
      (tangentCoordChange 𝓘(ℝ, E2) (u z) (u ((extChartAt 𝓘(ℝ, E2) z).symm x))
        (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) (qC u z η x)))
  rw [qC_tcc η hx]
  rfl

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  (hη : ∀ z : S2, ContDiffOn ℝ ∞ (qC u z η₀) (qUDom (E := E2) u z))

include hu hη in
lemma p1ncx_C_Cg_eventually (z : S2) {x : E2} (hg : (x, qC u z η₀ x) ∈ qGoodU jStd L u z) :
    qC u z (fun y => p1ncxCg L u η₀ y (η y)) =ᶠ[𝓝 x]
      fun x' => p1ncxCT L u z η₀ x' (qC u z η x') := by
  filter_upwards [p1ncx_eventually_good L hu hη z hg] with x' hx'
  exact p1ncx_C_Cg L z (p1ncx_good_fst hx') (qGood_sub jStd L (u z) (qGoodU_Y hx'))

include hu hη in
/-- **The derivative of the chart reading of `C ξ`**: `C̃ ∘ Dc̃ + (w ↦ DC̃ w c̃)`. -/
theorem p1ncx_hasFDerivAt_C_Cg (z : S2) {x : E2} (hg : (x, qC u z η₀ x) ∈ qGoodU jStd L u z)
    (hd : DifferentiableAt ℝ (qC u z η) x) :
    HasFDerivAt (qC u z fun y => p1ncxCg L u η₀ y (η y))
      ((p1ncxCT L u z η₀ x).comp (fderiv ℝ (qC u z η) x) +
        (fderiv ℝ (p1ncxCT L u z η₀) x).flip (qC u z η x)) x := by
  have hCT : DifferentiableAt ℝ (p1ncxCT L u z η₀) x :=
    (p1ncx_contDiffAt_CT L hu hη z hg).differentiableAt (by simp)
  have h1 := hCT.hasFDerivAt.clm_apply hd.hasFDerivAt
  exact h1.congr_of_eventuallyEq (p1ncx_C_Cg_eventually L hu hη z hg)

end Read

/-! ## 3. `D f_u(η₀) − S` -/

section Rep

variable (L : LocalAddition E2 S2) {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {Z₀ : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2} (hZ : IsDiscSmooth Z₀)
  {η₀ : Section E2 sphere3} (hη : ∀ z : S2, ContDiffOn ℝ ∞ (qC u z η₀) (qUDom (E := E2) u z))
  (hs : P1NCXSmall L hu hA η₀)

/-- **The zeroth-order part `S` at `η₀`** on level `0`. -/
def p1ncxEtaB : (blocks A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 :=
  S2DegLin.s2MulB hu hA G δ h0 hmono (p1ncx_contDiff_EtaCoef L hu hA hZ hη hs)
    (p1ncx_tsupport_EtaCoef L hu hA)

set_option maxRecDepth 10000 in
include hη hs in
/-- **`D f_u(η₀) v − S v` represents `Ψ⁻¹ (½ (dξ' + i dξ' j) + Z ξ')`**, `ξ' = Ψ C η`, for
`η` continuous represented by `v`, and `η₀` continuous represented by `x₀`. -/
theorem p1ncx_isFormRep_DFv_sub {x₀ : (qSecSc hu hA δ h0 hmono) 0}
    (hb : x₀ ∈ ball 0 (qRad hu hA jStd L))
    (hc₀ : IsContSection u η₀) (hr₀ : IsRep η₀ x₀.1) {η : Section E2 sphere3}
    (hc : IsContSection u η) {v : (qSecSc hu hA δ h0 hmono) 0} (hr : IsRep η v.1) :
    IsFormRep (fun y => (s2PsiInv (u y)).comp
        (s2CRForm Z₀ (fun y => s2Psi (u y) (p1ncxCg L u η₀ y (η y))) y))
      ((p1ncxDFv jStd L hu hA G δ h0 hmono hb v).1 -
        p1ncxEtaB L hu hA G δ h0 hmono hZ hη hs v.1) := by
  refine ⟨fun i d k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl A).elim j⟩
  have hR : ∀ t : Fin 2 × Fin (Module.finrank ℝ E2),
      (H.val (qruL hu hA G δ h0 hmono 0 (i, t.1, t.2) v.1) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
        discCut x * ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1)) := fun t => by
    rw [val_qruL_zero]
    exact ruBlock_rep sphere3_chartsOnto hu hA G δ h0 hmono hc hr i t.1 t.2
  have hR₀ : ∀ t : Fin 2 × Fin (Module.finrank ℝ E2),
      (H.val (qruL hu hA G δ h0 hmono 0 (i, t.1, t.2) x₀.1) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
        discCut x * S2DegLin.s2EtaR A η₀ i t x := fun t => by
    rw [val_qruL_zero]
    exact ruBlock_rep sphere3_chartsOnto hu hA G δ h0 hmono hc₀ hr₀ i t.1 t.2
  filter_upwards [val_sub_ae ((p1ncxDFv jStd L hu hA G δ h0 hmono hb v).1.1 (i, d, k))
      ((p1ncxEtaB L hu hA G δ h0 hmono hZ hη hs v.1).1 (i, d, k)),
    p1ncx_coeFn_DBlkv jStd L hu hA G δ h0 hmono 0 x₀.1 v.1 (i, d, k),
    S2DegLin.coeFn_s2MulB hu hA G δ h0 hmono (p1ncx_contDiff_EtaCoef L hu hA hZ hη hs)
        (p1ncx_tsupport_EtaCoef L hu hA) v.1 (i, d, k),
    ae_all_iff.2 fun l => recOp_rep sphere3_chartsOnto hu hA G δ h0 hmono hr i l,
    ae_all_iff.2 fun l => recOp_rep sphere3_chartsOnto hu hA G δ h0 hmono hr₀ i l,
    ae_all_iff.2 hR, ae_all_iff.2 hR₀, ae_disc_or_ext] with x h1 h2 h3 h4 h5 h6 h7 h8
  change H.val ((p1ncxDFv jStd L hu hA G δ h0 hmono hb v).1.1 (i, d, k) -
    (p1ncxEtaB L hu hA G δ h0 hmono hZ hη hs v.1).1 (i, d, k)) x = _
  have h2' : H.val ((p1ncxDFv jStd L hu hA G δ h0 hmono hb v).1.1 (i, d, k)) x = _ := h2
  have h3' : H.val ((p1ncxEtaB L hu hA G δ h0 hmono hZ hη hs v.1).1 (i, d, k)) x = _ := h3
  refine h1.trans ?_
  rw [h2', h3']
  simp only [h6, h7]
  rcases h8 with ⟨-, hxD | hxE⟩
  · have hxc : x ∈ closedDisc := discD_sub_closedDisc hxD
    have hxK : x ∈ KP := discD_sub_KP hxD
    have hε : A.ε i ≠ 0 := (A.ε_pos i).ne'
    have hY : qyPt hu hA G δ h0 hmono 0 x₀.1 i x = S2DegLin.s2EtaY A η₀ i x := by
      funext m
      cases m with
      | inl m => rfl
      | inr l => exact h5 l
    set z : S2 := A.center i
    set p := sphere3.place (A.center i) (A.ε i) x
    set c := qC u z η p
    set c₀ := qC u z η₀ p
    set η' : Section E2 sphere3 := fun y => p1ncxCg L u η₀ y (η y)
    obtain ⟨hg2, hsm⟩ := hs i x hxK
    have hg : (p, c₀) ∈ qGoodU jStd L u z := qRegSet_good hg2
    have hpU : p ∈ qUDom (E := E2) u z := p1ncx_good_fst hg
    -- the values of the rebuilt coordinates
    have hrec : ∀ l, H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono 0
        v.1).1 (i, l)) x = crd l c := fun l => by
      rw [h4 l, chiP_eq_one hxc, one_mul]; rfl
    have hrec' : ∀ l, H.val (qrecT hu hA G δ h0 hmono 0 v.1 i l) x = crd l c := fun l => hrec l
    have hY' : S2DegLin.s2EtaY A η₀ i x = Sum.elim (fun m => s2aPt m x) fun l => crd l c₀ := by
      funext m
      cases m with
      | inl m => rfl
      | inr l => simp only [S2DegLin.s2EtaY, Sum.elim_inr, chiP_eq_one hxc, one_mul]; rfl
    simp only [hrec, hrec', hY]
    -- the derivative of `c̃`
    have D := fun l => (exists_discC1U sphere3_chartsOnto hu hA δ h0 hmono hc hr i
      l).some
    have hd : ∀ l, DifferentiableAt ℝ (cU A i l η) x := fun l => ((D l).cU_deriv hxD).1
    obtain ⟨hdiff, hder⟩ := qC_hasFDerivAt A i η hε hd
    have hL : fderiv ℝ (qC u z η) p = ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
        ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1)) • qBm t.1 t.2 := by
      refine q_fderiv_decomp _ (fun d' l => (A.ε i)⁻¹ * fderiv ℝ (cU A i l η) x (dir2 d'))
        fun d' => ?_
      rw [hder d', Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [smul_smul]
    -- the chart reading of `C ξ`
    have hF := p1ncx_hasFDerivAt_C_Cg L (η := η) hu hη z hg hdiff
    have hval : qC u z η' p = p1ncxCT L u z η₀ p c :=
      p1ncx_C_Cg L z hpU (qGood_sub jStd L (u z) (qGoodU_Y hg))
    have hd' : ∀ l, DifferentiableAt ℝ (cU A i l η') x := fun l => by
      have e : cU A i l η' = fun x => crdL l (qC u z η' (sphere3.place (A.center i) (A.ε i) x)) :=
        funext fun _ => rfl
      rw [e]
      have hpl : DifferentiableAt ℝ (sphere3.place (A.center i) (A.ε i)) x :=
        (contDiff_place (X := sphere3) (A.center i) (A.ε i)).differentiable (by simp) x
      have h1 : DifferentiableAt ℝ (fun x => qC u z η' (sphere3.place (A.center i) (A.ε i) x)) x :=
        DifferentiableAt.comp (g := qC u z η') x hF.differentiableAt hpl
      exact (crdL l).differentiableAt.comp x h1
    rw [S2DegLin.s2_formDiscRep_CR hu hA Z₀ η' i d k hxK hd']
    have hval' : S2DegLin.s2C u (A.center i) η' (sphere3.place (A.center i) (A.ε i) x) =
        p1ncxCT L u z η₀ p c := hval
    erw [hF.fderiv, hval']
    -- the coefficients `Q(Y)`
    have hQ : ∀ t : Fin 2 × Fin (Module.finrank ℝ E2),
        qgQ jStd L u z (A.ε i) (qBlkEps jStd L hu hA) k d t.1 t.2 (S2DegLin.s2EtaY A η₀ i x) =
          crd k (qQm jStd L u z (p, c₀) (qBm t.1 t.2) (EuclideanSpace.single d 1)) := fun t => by
      have hp' : qpt E2 (S2DegLin.s2EtaY A η₀ i x) = x := by rw [hY']; exact qpt_aPt hxc _
      have hcv : qcv (S2DegLin.s2EtaY A η₀ i x) = c₀ := by
        rw [hY']; exact ncAny_vec_crd c₀
      have hx : qxc z (A.ε i) (S2DegLin.s2EtaY A η₀ i x) = (p, c₀) := by
        unfold qxc; rw [hp', hcv]
      refine (qgQ_eq (J := jStd) (L := L) (u := u) (z := z) (ε := A.ε i)
        (qBlkEps_pos jStd L hu hA) (by rw [hp']; exact hxc) (by rw [hcv]; exact hsm)
        k d t.1 t.2).trans ?_
      rw [hx]
    simp only [hQ]
    -- the right-hand side
    have hRHS : crd k (S2DegLin.s2Qm jStd u z (p, 0) ((p1ncxCT L u z η₀ p).comp
          (fderiv ℝ (qC u z η) p) + (fderiv ℝ (p1ncxCT L u z η₀) p).flip c)
          (EuclideanSpace.single d 1) +
        S2DegLin.s2RCL Z₀ u z p (EuclideanSpace.single d 1) (p1ncxCT L u z η₀ p c)) =
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
          ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1)) *
            crd k (qQm jStd L u z (p, c₀) (qBm t.1 t.2) (EuclideanSpace.single d 1)) +
        ∑ l, crd l c * crd k (p1ncxEtaW L u Z₀ η₀ z l p (EuclideanSpace.single d 1)) := by
      have e1 : (p1ncxCT L u z η₀ p).comp (fderiv ℝ (qC u z η) p) =
          (Ring.inverse (qGam jStd L (u z) (qY (E := E2) u z (p, c₀))) ∘L
            qD2 L (u z) (qY (E := E2) u z (p, c₀))) ∘L fderiv ℝ (qC u z η) p := rfl
      have e2 : (fderiv ℝ (p1ncxCT L u z η₀) p).flip c = ∑ l, crd l c •
          (ContinuousLinearMap.apply ℝ E2 (Module.finBasis ℝ E2 l)).comp
            (fderiv ℝ (p1ncxCT L u z η₀) p) := by
        conv_lhs => rw [← crd_basis_sum c]
        rw [map_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [map_smul]; rfl
      have e3 : S2DegLin.s2RCL Z₀ u z p (EuclideanSpace.single d 1) (p1ncxCT L u z η₀ p c) =
          ∑ l, crd l c • S2DegLin.s2RCL Z₀ u z p (EuclideanSpace.single d 1)
            (p1ncxCT L u z η₀ p (Module.finBasis ℝ E2 l)) := by
        conv_lhs => rw [← crd_basis_sum c]
        rw [map_sum, map_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [map_smul, map_smul]
      rw [S2DegLin.s2Qm_add, ← p1ncx_qQm_zero L hpU, e1, qQm_comp_CT jStd L z hg, hL, e2,
        qQm_sum, S2DegLin.s2Qm_sum, e3]
      simp only [p1ncxEtaW, _root_.add_apply, _root_.sum_apply, _root_.smul_apply,
        map_add, map_sum, map_smul, smul_eq_mul, Finset.sum_add_distrib, mul_add]
      ring
    rw [hRHS]
    simp only [p1ncxEtaCoef]
    exact s2_eta_alg _ _ _ _ _ _ _ _
  · have hcl := not_mem_closedDisc_of_extD hxE
    simp only [formDiscRep, p1ncxEtaCoef, discCut_eq_zero hcl, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, sub_zero]

end Rep

/-! ## 4. `D f_u(η₀) = D_Z ∘ C + S` -/

section Add

variable (L : LocalAddition E2 S2) {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {k : ℕ} (hk : ∀ y : sphere3.S, projK k y = P2 (u y))
  {Z₀ : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2} (hZ : IsDiscSmooth Z₀) (hZa : IsAntiZ (jC2.J 0) Z₀)
  {η₀ : Section E2 sphere3} (hη : ∀ z : S2, ContDiffOn ℝ ∞ (qC u z η₀) (qUDom (E := E2) u z))
  (hs : P1NCXSmall L hu hA η₀)

include hu hA hη hs in
/-- `C η` is continuous for `η` continuous. -/
lemma p1ncx_isCont_Cg {η : Section E2 sphere3} (hc : IsContSection u η) :
    IsContSection u fun y => p1ncxCg L u η₀ y (η y) := by
  have h1 : Continuous fun y : sphere3.S => s2Psi (u y) (η y) :=
    continuous_of_isContSection (X := sphere3) (fun _ => rfl) (S2Deg.isCont_T hu hc)
  have h2 : Continuous fun y : sphere3.S => p1ncxKM L u η₀ y (s2Psi (u y) (η y)) :=
    (p1ncx_isSmoothMat_KM L hu hA hη hs).continuous.clm_apply h1
  have h3 := S2Deg.isCont_S hu (ncJ_isContSection h2)
  have e : (fun y : sphere3.S => s2PsiInv (u y) (p1ncxKM L u η₀ y (s2Psi (u y) (η y)))) =
      fun y => p1ncxCg L u η₀ y (η y) := funext fun y => p1ncx_PsiInv_KM y (η y)
  rwa [e] at h3

include hk hZa in
/-- **`D f_u(η₀) v = D_Z (C v) + S v`** on level `0`, for `η₀` smooth and small, continuous and
represented by `x₀`. -/
theorem p1ncx_DFv_eq_add {x₀ : (qSecSc hu hA δ h0 hmono) 0}
    (hb : x₀ ∈ ball 0 (qRad hu hA jStd L))
    (hc₀ : IsContSection u η₀) (hr₀ : IsRep η₀ x₀.1) (v : (qSecSc hu hA δ h0 hmono) 0) :
    (p1ncxDFv jStd L hu hA G δ h0 hmono hb v).1 =
      (S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa 0 (p1ncxMIso L hu hA δ h0 hmono hη hs 0 v)).1 +
        p1ncxEtaB L hu hA G δ h0 hmono hZ hη hs v.1 := by
  obtain ⟨η, hc, hr⟩ := q_exists_rep hu hA δ h0 hmono v
  have hr' := p1ncx_MIso_isRep L hu hA δ h0 hmono hη hs hr
  have h := S2DegLin.isFormRep_unique δ h0 hmono
    (p1ncx_isFormRep_DFv_sub L hu hA G δ h0 hmono hZ hη hs hb hc₀ hr₀ hc hr)
    (S2DegLin.s2CR_isFormRep hu hA G δ h0 hmono hk hZ hZa
      (p1ncx_isCont_Cg L hu hA hη hs hc) hr')
  rw [← h, sub_add_cancel]

include hk hZa in
lemma p1ncx_EtaB_mem {x₀ : (qSecSc hu hA δ h0 hmono) 0} (hb : x₀ ∈ ball 0 (qRad hu hA jStd L))
    (hc₀ : IsContSection u η₀) (hr₀ : IsRep η₀ x₀.1) (w : (qSecSc hu hA δ h0 hmono) 0) :
    p1ncxEtaB L hu hA G δ h0 hmono hZ hη hs w.1 ∈ fibreSpace jStd A δ h0 hmono := by
  have h := p1ncx_DFv_eq_add L hu hA G δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀ w
  have e : p1ncxEtaB L hu hA G δ h0 hmono hZ hη hs w.1 =
      (p1ncxDFv jStd L hu hA G δ h0 hmono hb w).1 -
      (S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa 0 (p1ncxMIso L hu hA δ h0 hmono hη hs 0 w)).1 := by
    rw [h]; abel
  rw [e]
  exact sub_mem (p1ncxDFv jStd L hu hA G δ h0 hmono hb w).2
    (S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa 0 (p1ncxMIso L hu hA δ h0 hmono hη hs 0 w)).2

variable {x₀ : (qSecSc hu hA δ h0 hmono) 0} (hb : x₀ ∈ ball 0 (qRad hu hA jStd L))
  (hc₀ : IsContSection u η₀) (hr₀ : IsRep η₀ x₀.1)

include hk hZa hb hc₀ hr₀ in
/-- `S` on level `m`, into level `m + 1` of the fibre. -/
def p1ncxEtaLvl (m : ℕ) :
    (qSecSc hu hA δ h0 hmono) m →L[ℝ] (qFibSc jStd hu hA δ h0 hmono) (m + 1) :=
  ((S2DegLin.s2MulL hu hA G δ h0 hmono (p1ncx_contDiff_EtaCoef L hu hA hZ hη hs)
      (p1ncx_tsupport_EtaCoef L hu hA) m).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL).codRestrict
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace jStd A δ h0 hmono) (m + 1))
    fun x => by
      change (fibreBlocks A δ h0 hmono).toBase (m + 1)
        (S2DegLin.s2MulL hu hA G δ h0 hmono (p1ncx_contDiff_EtaCoef L hu hA hZ hη hs)
          (p1ncx_tsupport_EtaCoef L hu hA) m x.1) ∈
        fibreSpace jStd A δ h0 hmono
      rw [S2DegLin.toBase_s2MulL, ← qSec_coe_toBase hu hA δ h0 hmono m x]
      exact p1ncx_EtaB_mem L hu hA G δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀ _

lemma p1ncx_toBase_EtaLvl (m : ℕ) (x : (qSecSc hu hA δ h0 hmono) m) :
    (fibreBlocks A δ h0 hmono).toBase (m + 1)
        (p1ncxEtaLvl L hu hA G δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀ m x).1 =
      p1ncxEtaB L hu hA G δ h0 hmono hZ hη hs ((blocks A δ h0 hmono).toBase m x.1) :=
  S2DegLin.toBase_s2MulL hu hA G δ h0 hmono _ _ m x.1

/-- **`S` is an sc⁺-operator.** -/
def p1ncxEtaSc : ScPlus (qSecSc hu hA δ h0 hmono) (qFibSc jStd hu hA δ h0 hmono) where
  lvl m := p1ncxEtaLvl L hu hA G δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀ m
  incl_comm m x := (qFibSc jStd hu hA δ h0 hmono).toBase_injective (m + 1) (Subtype.ext (by
    rw [qFib_coe_toBase, qFib_coe_toBase]
    change (fibreBlocks A δ h0 hmono).toBase (m + 1 + 1)
        (p1ncxEtaLvl L hu hA G δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀ (m + 1) x).1 =
      (fibreBlocks A δ h0 hmono).toBase (m + 1)
        (p1ncxEtaLvl L hu hA G δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀ m
          ((qSecSc hu hA δ h0 hmono).incl m x)).1
    rw [p1ncx_toBase_EtaLvl, p1ncx_toBase_EtaLvl]
    rfl))

lemma p1ncx_EtaSc_zero_val (v : (qSecSc hu hA δ h0 hmono) 0) :
    ((p1ncxEtaSc L hu hA G δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀).toScOperator 0 v).1 =
      p1ncxEtaB L hu hA G δ h0 hmono hZ hη hs v.1 := rfl

/-- **`D f_u(η₀) = D_Z ∘ C + S`** on level `0`. -/
theorem p1ncx_DFv_eq_add' (v : (qSecSc hu hA δ h0 hmono) 0) :
    p1ncxDFv jStd L hu hA G δ h0 hmono hb v =
      ((S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa).comp
          (p1ncxMIso L hu hA δ h0 hmono hη hs).toScOperator +
        (p1ncxEtaSc L hu hA G δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀).toScOperator) 0 v :=
  Subtype.ext (p1ncx_DFv_eq_add L hu hA G δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀ v)

end Add

end GWMemoir
