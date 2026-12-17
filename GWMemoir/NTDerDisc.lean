import GWMemoir.NTDerPt
import GWMemoir.P1NCXBlk
import GWMemoir.P1NCF2

/-!
# The derivative at `0` of the part of the section of a tree chart on the components

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.23 (1) (p. 118), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, at a normalized centre
`c : NTCentre T` on a tree of round spheres with the data `C : NTChart T c`; the analogue of
`GWMemoir.P1NCF2` §§4–5 (`p1ncf2_factor`) for the components of a tree.

The part of the section on the components is `ntDiscN x = Σ_v R_F qF(R_μ x)`
(`GWMemoir.ntDiscN`).  Each `qF` is Fréchet differentiable on level `0` at `0`
(`GWMemoir.p1ncx_hasFDerivAt_qF`), so `ntDiscN` is.  The derivative is computed in the fibre
blocks: the blocks of `ntDiscN (t x)` represent `ntDerCmp (f_c(t η))` for `t` near `0`
(`GWMemoir.ntDiscN_rep`); on the discs their pointwise derivative at `t = 0` is
`ntDerCmp (ntForm c η)` (`GWMemoir.ntd_hasDerivAt_cmp`), on the necks they vanish; a derivative
in `H^{m,δ}` has the pointwise derivative as its values (`GWMemoir.p1ncf2_val_deriv`).  The
blocks of `ntDerCmp (ntForm c η)` are those of `ntD x − ntNodeLin x` by the partition of the
forms (`GWMemoir.nt_partitionF`).

## Main results

* `ntd_differentiableAt_disc`: `ntDiscN` is Fréchet differentiable at `0`;
* `ntd_formNeckRep_cmp`: the neck representatives of a component part vanish;
* **`ntDer_disc`**: `D ntDiscN(0) x = ntD x − ntNodeLin x` (the component part of `ntD`);
* **`ntDer_scDeriv_disc`**: the same for the sc-derivative on the ball `‖x‖ < ntRad`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

local notation "HD" v => ntCompAtlas_discsInCharts (ntPart_hA C) (ntPart_hs0 C) hcap v
  (ntPart_discsInCharts C)

/-! ## 1. Differentiability at `0` -/

/-- **The part of the section on the component `v` is Fréchet differentiable at `0`.** -/
theorem ntd_differentiableAt_part (v : Fin (T.k + 1)) :
    DifferentiableAt ℝ (ntFiPart C hcap v) 0 := by
  have hq := (p1ncx_hasFDerivAt_qF jStd C.L (c.contMDiff_u v) (HD v) (ntFiGlue C hcap v) C.δ
    C.h0 C.hmono (x₀ := 0) (mem_ball_self (S2Q.qRad_pos (c.contMDiff_u v) (HD v) jStd C.L)))
    |>.differentiableAt
  have hq' : DifferentiableAt ℝ (ntFiQ C hcap v) (ntFiRS C hcap v 0 0) := by
    rw [map_zero]; exact hq
  exact (ntFiRFF C hcap v 0).differentiableAt.comp (0 : (ntEuSc C) 0)
    (hq'.comp (0 : (ntEuSc C) 0) (ntFiRS C hcap v 0).differentiableAt)

/-- **`ntDiscN` is Fréchet differentiable at `0`.** -/
theorem ntd_differentiableAt_disc : DifferentiableAt ℝ (ntDiscN C hcap) 0 := by
  have h := DifferentiableAt.fun_sum (u := Finset.univ) fun v _ =>
    ntd_differentiableAt_part C hcap v
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun x => rfl)

/-! ## 2. The necks -/

/-- **The neck representatives of a component part vanish**: on the points `s > s₀` of a neck,
`1 − Σ χ₄² = 0`. -/
lemma ntd_formNeckRep_cmp (Ξ : Form E2 T.X) (j : Fin C.A.nn) (k : Fin (Module.finrank ℝ E2)) :
    formNeckRep C.ntAtlas j k (ntDerCmp T Ξ) = 0 := by
  funext p
  by_cases hp : C.A.s0 j < p.1
  · obtain ⟨vb, hvb⟩ := nt_node_endPt (A := C.A) j
    obtain ⟨z, hz, hh⟩ := nt_neck_ht C.hA C.hs0 j hvb p hp.le
    have hb : ntIsEnd T vb.1 vb.2 := ntIsEnd_iff.2 (hvb ▸ C.node_nodal j)
    have h0 : ntDerCmp T Ξ (T.X.polar (C.A.hol j) p) = 0 := by
      rw [hz, ntDerCmp_apply, ntCompMulSq_comp, ntCompChiSq_of_ht hb (by linarith), sub_self,
        zero_smul]
    change Real.smoothTransition (p.1 - C.A.s0 j) * crd k (tangentCoordChange 𝓘(ℝ, E2)
        (c.fold (T.X.polar (C.A.hol j) p)) (c.fold (C.A.node j))
        (c.fold (T.X.polar (C.A.hol j) p))
        (ntDerCmp T Ξ (T.X.polar (C.A.hol j) p)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (T.X.polar (C.A.hol j)) p (1, 0)))) = 0
    rw [h0]
    erw [zero_apply]
    rw [map_zero]
    simp [crd]
  · have h0' : Real.smoothTransition (p.1 - C.A.s0 j) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    change Real.smoothTransition (p.1 - C.A.s0 j) * _ = 0
    rw [h0', zero_mul]

/-! ## 3. The discs -/

/-- The evaluation `L ↦ e_k*(A (L (B w)))`, scaled by `a`. -/
def ntdEv (a : ℝ) (k : Fin (Module.finrank ℝ E2)) (A B : E2 →L[ℝ] E2) (w : E2) :
    (E2 →L[ℝ] E2) →L[ℝ] ℝ :=
  a • ((crdL k).comp (A.comp (ContinuousLinearMap.apply ℝ E2 (B w))))

lemma ntdEv_apply (a : ℝ) (k : Fin (Module.finrank ℝ E2)) (A B : E2 →L[ℝ] E2) (w : E2)
    (M : E2 →L[ℝ] E2) : ntdEv a k A B w M = a * crd k (A (M (B w))) := by
  simp [ntdEv, crdL_apply, smul_eq_mul]

variable {C} in
/-- **The reading of `η` at a disc point is differentiable in the charts at the point.** -/
lemma ntd_rd_diff_disc {η : Section E2 T.X} {x : (blocks C.A C.δ C.h0 C.hmono) 0}
    (hc : IsContSection c.fold η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x)
    (i : Fin C.A.nd) {p : ℝ × ℝ} (hpD : p ∈ discD) :
    DifferentiableAt ℝ (ntRd c.fold (c.fold (T.X.discPt (C.A.center i) (C.A.ε i) p))
      (T.X.discPt (C.A.center i) (C.A.ε i) p) η)
      (extChartAt 𝓘(ℝ, E2) (T.X.discPt (C.A.center i) (C.A.ε i) p)
        (T.X.discPt (C.A.center i) (C.A.ε i) p)) := by
  set y := T.X.discPt (C.A.center i) (C.A.ε i) p
  have hb := (nt_rd_hasFDerivAt C i η fun k =>
    ((exists_discC1U T.chartsOnto c.contMDiff_fold (nt_discsInCharts C) C.δ C.h0 C.hmono
      hc hr i k).some.cU_deriv hpD).1).1
  rw [← nt_chart_discPt C i p] at hb
  exact nt_rd_diff T.chartsOnto c.contMDiff_fold η (mem_extChartAt_source y)
    (discPt_mem_source T.chartsOnto _ _ p)
    (C.hdisc i p (closedDisc_sub_KP (discD_sub_closedDisc hpD))) (mem_extChartAt_source _) hb

variable {C} in
/-- **The pointwise derivative of the disc representatives** of the component part. -/
lemma ntd_hasDerivAt_discRep {η : Section E2 T.X} {x : (blocks C.A C.δ C.h0 C.hmono) 0}
    (hc : IsContSection c.fold η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x)
    (i : Fin C.A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E2)) :
    ∀ᵐ p ∂cyl, HasDerivAt
      (fun t : ℝ => formDiscRep C.ntAtlas i d k (ntDerCmp T (ntSecF c C.L (t • η))) p)
      (formDiscRep C.ntAtlas i d k (ntDerCmp T (ntForm c η)) p) 0 := by
  filter_upwards [ae_disc_or_ext] with p hp
  rcases hp.2 with hpD | hpE
  · set y := T.X.discPt (C.A.center i) (C.A.ε i) p with hy
    obtain ⟨v, z, hyz⟩ := NTSph.exists_comp y
    have hd := ntd_rd_diff_disc hc hr i hpD
    rw [← hy, ← hyz] at hd
    have hpt := ntd_hasDerivAt_cmp c C.L v η z fun _ => hd
    rw [hyz] at hpt
    set Λ := ntdEv (discCut p) k (tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (c.fold (C.A.center i))
      (c.fold y)) (tangentCoordChange 𝓘(ℝ, E2) (C.A.center i) y y) (EuclideanSpace.single d 1)
    have h := Λ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpt
    have e : ∀ ξ : Form E2 T.X, formDiscRep C.ntAtlas i d k ξ p = Λ (ξ y) := fun ξ => by
      rw [ntdEv_apply]
      rfl
    rw [e]
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => e _)
  · have h0' := discCut_eq_zero (not_mem_closedDisc_of_extD hpE)
    have hz : ∀ ξ : Form E2 T.X, formDiscRep C.ntAtlas i d k ξ p = 0 := fun ξ => by
      simp [formDiscRep, h0']
    simp only [hz]
    exact hasDerivAt_const _ _

/-! ## 4. The derivative -/

/-- **The derivative of the part of the section on the components at `0` is the component part
of `ntD`**: `D ntDiscN(0) x = ntD x − ntNodeLin x`. -/
theorem ntDer_disc (x : (ntEuSc C) 0) :
    fderiv ℝ (ntDiscN C hcap) 0 x = ntD C 0 x - ntNodeLin C 0 x := by
  obtain ⟨η, hc, -, hr⟩ := (mem_ntFu_iff C).1 (ntEu_le C x.2)
  set D := fderiv ℝ (ntDiscN C hcap) 0
  set sub : (ntFib C) 0 →L[ℝ] (fibreBlocks C.A C.δ C.h0 C.hmono) 0 :=
    ((fibreBlocks C.ntAtlas C.δ C.h0 C.hmono).levelSub
      (fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono) 0).subtypeL with hsub
  have hF : HasFDerivAt (ntDiscN C hcap) D ((0 : ℝ) • x) := by
    rw [zero_smul]; exact (ntd_differentiableAt_disc C hcap).hasFDerivAt
  have hγ : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
  have hd : HasDerivAt (fun t : ℝ => ((ntDiscN C hcap (t • x)).1 :
      (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) 0)) (D x).1 0 :=
    sub.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t • x) (0 : ℝ) hF hγ :
        HasDerivAt (fun t : ℝ => ntDiscN C hcap (t • x)) (D x) 0)
  have hball : ∀ᶠ t : ℝ in 𝓝 0, ‖t • x‖ < ntRad C hcap := by
    have hcn : Continuous fun t : ℝ => ‖t • x‖ := by fun_prop
    refine hcn.continuousAt.eventually_lt continuousAt_const ?_
    simp only [zero_smul, norm_zero]
    exact ntRad_pos C hcap
  have hrep : ∀ᶠ t : ℝ in 𝓝 0,
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (ntDerCmp T (ntSecF c C.L (t • η))) (ntDiscN C hcap (t • x)).1 := by
    filter_upwards [hball] with t ht
    exact ntDiscN_rep C hcap ht (hc.smul t) (hr.smul t)
  have hw : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (ntDerCmp T (ntForm c η)) (ntD C 0 x - ntNodeLin C 0 x).1 := by
    have h0 := ntDN_rep C (ntLD C) x hc hr
    have hp := nt_partitionF C hcap (ntD C 0 x).2
    have e : (ntD C 0 x - ntNodeLin C 0 x).1 = ∑ v, ntPartRFP C hcap v 0 (ntD C 0 x).1 := by
      have e1 : ((ntD C 0 x - ntNodeLin C 0 x).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) =
          (ntD C 0 x).1 - (ntNodeLin C 0 x).1 := rfl
      rw [e1, ntNodeLin_coe]
      exact sub_eq_of_eq_add hp.symm
    rw [e]
    exact ntIsFormRep_finsetSum _ fun v _ =>
      ntRFP_rep (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono h0
  apply Subtype.ext
  refine Prod.ext (funext fun ⟨i, d, k⟩ => ?_) (funext fun ⟨j, k⟩ => ?_)
  · set π : (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) 0 →L[ℝ]
        H 2 (Neck.δ_nonneg C.δ C.h0 C.hmono 0) :=
      (ContinuousLinearMap.proj (i, d, k)).comp (ContinuousLinearMap.fst ℝ _ _)
    have hf := π.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    have hg : ∀ᶠ t in 𝓝 (0 : ℝ), (H.val (π (ntDiscN C hcap (t • x)).1) : ℝ × ℝ → ℝ)
        =ᵐ[cyl] formDiscRep C.ntAtlas i d k (ntDerCmp T (ntSecF c C.L (t • η))) := by
      filter_upwards [hrep] with t ht
      exact ht.1 i d k
    exact H_ext_ae ((p1ncf2_val_deriv hf hg (ntd_hasDerivAt_discRep hc hr i d k)).trans
      (hw.1 i d k).symm)
  · set π : (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) 0 →L[ℝ]
        H 2 (Neck.δ_nonneg C.δ C.h0 C.hmono 0) :=
      (ContinuousLinearMap.proj (j, k)).comp (ContinuousLinearMap.snd ℝ _ _)
    have hf := π.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    have hg : ∀ᶠ t in 𝓝 (0 : ℝ), (H.val (π (ntDiscN C hcap (t • x)).1) : ℝ × ℝ → ℝ)
        =ᵐ[cyl] fun _ => (0 : ℝ) := by
      filter_upwards [hrep] with t ht
      exact (ht.2 j k).trans (EventuallyEq.of_eq (ntd_formNeckRep_cmp C _ j k))
    have hG : ∀ᵐ p ∂cyl, HasDerivAt (fun _ : ℝ => (0 : ℝ)) ((fun _ => (0 : ℝ)) p) 0 :=
      Eventually.of_forall fun _ => hasDerivAt_const _ _
    have h2 := (hw.2 j k).trans (EventuallyEq.of_eq (ntd_formNeckRep_cmp C _ j k))
    exact H_ext_ae ((p1ncf2_val_deriv hf hg hG).trans h2.symm)

/-- **The derivative of `ntDiscN` at `0`**, as a continuous linear map:
`D ntDiscN(0) = ntD − ntNodeLin` on level `0`. -/
theorem ntDer_fderiv_disc : fderiv ℝ (ntDiscN C hcap) 0 = ntD C 0 - ntNodeLin C 0 :=
  ContinuousLinearMap.ext fun x => ntDer_disc C hcap x

/-- **The sc-derivative of `ntDiscN` at `0`** on the ball `‖x‖ < ntRad` is the component part
`ntD − ntNodeLin` of `ntD`. -/
theorem ntDer_scDeriv_disc :
    scDeriv {x : (ntEuSc C) 0 | ‖x‖ < ntRad C hcap} (ntDiscN C hcap) (0 : (ntEuSc C) 1) =
      ntD C 0 - ntNodeLin C 0 := by
  have hU : IsOpen {x : (ntEuSc C) 0 | ‖x‖ < ntRad C hcap} :=
    isOpen_lt continuous_norm continuous_const
  have h0 : (0 : (ntEuSc C) 0) ∈ {x : (ntEuSc C) 0 | ‖x‖ < ntRad C hcap} := by
    change ‖(0 : (ntEuSc C) 0)‖ < ntRad C hcap
    rw [norm_zero]; exact ntRad_pos C hcap
  have hs : IsScSmooth {x : (ntEuSc C) 0 | ‖x‖ < ntRad C hcap} (ntDiscN C hcap) :=
    IsScSmooth.of_subset (relOpen_of_isOpen hU).isScDomain (subset_univ _)
      (isScSmooth_ntDiscN C hcap)
  rw [← ntDer_fderiv_disc C hcap]
  exact scDeriv_zero_eq_of_hasFDerivAt (relOpen_of_isOpen hU) hs.isSc1 h0
    (ntd_differentiableAt_disc C hcap).hasFDerivAt

end GWMemoir
