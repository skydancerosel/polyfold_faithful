import GWMemoir.P1WId10

/-!
# Anti-linear forms in holomorphic polar coordinates

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.1–1.2 (pp. 3–8).

* `p1wiAx`, **`p1wi_hat_of_rd`**: an anti-linear form is given by its value on `∂_s σ`;
  `p1wi_ax_class`: and has the regularity of this value;
* `p1wi_hol_trans`: the transition of two holomorphic charts of `S²` is holomorphic;
* **`p1wi_mu_change`**, **`p1wi_node_change`**: the classes at a nodal point do not depend on the
  holomorphic coordinate.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open AreaR

/-! ## 1. The form from its value on `∂_s σ` -/

/-- The bilinear map `(a, R) ↦ ⟨a, ·⟩ R`. -/
def p1wiTe : E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] E3 :=
  (ContinuousLinearMap.smulRightL ℝ E3 E3).comp (innerSL ℝ (E := E3))

lemma p1wiTe_apply (a R e : E3) : p1wiTe a R e = inner ℝ a e • R := rfl

/-- The anti-linear map `y^⊥ → q^⊥` with the value `R` at `V`. -/
def p1wiAx (V y q R : E3) : E3 →L[ℝ] E3 :=
  p1wiTe ((inner ℝ V V)⁻¹ • V) R - p1wiTe ((inner ℝ V V)⁻¹ • crossL y V) (crossL q R)

/-- **An anti-linear form from its value at `V ≠ 0`.** -/
theorem p1wi_hat_of_rd {y q : S2} {L : E2 →L[ℝ] E2}
    (hL : (jStdMap q).comp L = -(L.comp (jStdMap y))) {V : E3} (hV : V ≠ 0)
    (hy : inner ℝ (y : E3) V = 0) :
    p1wiHat y q L = p1wiAx V y q (p1wiHat y q L V) := by
  have h1 := (p1wi_anti_iff y q L).1 hL
  have h2 : p1wiHat y q L (crossL (y : E3) V) = -crossL (q : E3) (p1wiHat y q L V) := by
    have := congrArg (fun T : E3 →L[ℝ] E3 => T V) h1
    exact eq_neg_of_add_eq_zero_right this
  have hVV : inner ℝ V V ≠ 0 := inner_self_ne_zero.2 hV
  refine ContinuousLinearMap.ext fun e => ?_
  have h3 : p1wiHat y q L e = p1wiHat y q L (p1wiP y e) := by
    rw [p1wiHat_apply, p1wiHat_apply, ← p1wi_incD_retrD, retrD_incD]
  have h4 := congrArg (p1wiHat y q L) (p1wi_frame y V e (p1wi_n y) hy)
  rw [map_smul, map_add, map_smul, map_smul, h2, ← h3] at h4
  have h5 : p1wiHat y q L e = (inner ℝ V V)⁻¹ • inner ℝ V V • p1wiHat y q L e := by
    rw [smul_smul, inv_mul_cancel₀ hVV, one_smul]
  rw [h5, h4, p1wiAx, sub_apply, p1wiTe_apply, p1wiTe_apply, inner_smul_left, inner_smul_left]
  simp only [conj_trivial, smul_add, smul_neg, smul_smul]
  abel

/-- **The regularity of the form from the one of its value.** -/
theorem p1wi_ax_class {V R : ℝ × ℝ → E3} {y q : ℝ × ℝ → S2} {p : ℝ × ℝ} (hV0 : V p ≠ 0)
    (hV : ∀ᶠ v in 𝓝 p, ContDiffAt ℝ ∞ V v)
    (hy : ∀ᶠ v in 𝓝 p, ContDiffAt ℝ ∞ (fun v => (y v : E3)) v)
    (hq : SobInvAt saGL 3 (fun v => (q v : E3)) p) (hR : SobInvAt saGL 2 R p) :
    SobInvAt saGL 2 (fun v => p1wiAx (V v) (y v) (q v) (R v)) p := by
  have h0 : ∀ᶠ v in 𝓝 p, inner ℝ (V v) (V v) ≠ 0 := by
    have hc := hV.self_of_nhds.continuousAt
    exact (hc.inner hc).eventually_ne (inner_self_ne_zero.2 hV0)
  have h1 : SobInvAt saGL 3 (fun v => (inner ℝ (V v) (V v))⁻¹ • V v) p :=
    p1wi_smooth (by
      filter_upwards [hV, h0] with v hv hv0
      exact ((hv.inner ℝ hv).inv hv0).smul hv)
  have h2 : SobInvAt saGL 3 (fun v => -((inner ℝ (V v) (V v))⁻¹ • crossL (y v : E3) (V v))) p :=
    p1wi_smooth (by
      filter_upwards [hV, h0, hy] with v hv hv0 hyv
      exact (((hv.inner ℝ hv).inv hv0).smul
        ((crossL.contDiff.contDiffAt.comp v hyv).clm_apply hv)).neg)
  have h3 : SobInvAt saGL 2 (fun v => crossL (q v : E3) (R v)) p := p1wi_bilin crossL hq hR
  refine ((p1wi_bilin p1wiTe h1 hR).add (p1wi_bilin p1wiTe h2 h3)).congr
    (Eventually.of_forall fun v => ?_)
  simp only [p1wiAx, sub_eq_add_neg, map_neg, neg_apply]; rfl

section Polar

variable {ψ : OpenPartialHomeomorph S2 ℂ}

/-- The derivative of a chart, after its inverse. -/
lemma p1wi_dh_left (hψ : P1WiHol ψ) {w : ℂ} (hw : w ∈ ψ.target) :
    ∃ T : E3 →L[ℝ] ℂ, ∀ v, T (p1wiDh ψ w v) = v := by
  have h1 := hψ.smooth_symm w hw
  have h2 := hψ.smooth _ (ψ.map_target hw)
  refine ⟨(mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ψ (ψ.symm w) : E2 →L[ℝ] ℂ).comp (retrD (ψ.symm w)),
    fun v => ?_⟩
  have h3 := mfderiv_comp w (h2.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))
  have h4 : ψ ∘ ψ.symm =ᶠ[𝓝 w] id := by
    filter_upwards [ψ.open_target.mem_nhds hw] with w' h using ψ.right_inv h
  rw [h4.mfderiv_eq, mfderiv_id] at h3
  rw [p1wi_dh_eq h1]
  refine (congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ψ (ψ.symm w)) (retrD_incD (ψ.symm w)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ψ.symm w v))).trans ?_
  exact (congrArg (fun T : ℂ →L[ℝ] ℂ => T v) h3).symm

lemma p1wi_dh_inj (hψ : P1WiHol ψ) {w : ℂ} (hw : w ∈ ψ.target) : Injective (p1wiDh ψ w) := by
  obtain ⟨T, hT⟩ := p1wi_dh_left hψ hw
  intro a b hab
  rw [← hT a, hab, hT]

lemma p1wi_ve_ne (hψ : P1WiHol ψ) {p : ℝ × ℝ} (hp : expPolar p ∈ ψ.target) : p1wiVe ψ p ≠ 0 := by
  intro h
  have h1 := p1wi_dh_inj hψ hp (h.trans (map_zero _).symm)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp [p1wi_expPolar_ne, hπ] at h1

lemma p1wi_ve_perp (hψ : P1WiHol ψ) {p : ℝ × ℝ} (hp : expPolar p ∈ ψ.target) :
    inner ℝ (p1wiSg ψ p : E3) (p1wiVe ψ p) = 0 := by
  rw [p1wiVe, p1wi_dh_eq (hψ.smooth_symm _ hp)]; exact inner_incD _ _

/-- `D(ψ⁻¹)` is smooth. -/
lemma p1wi_dh_smooth (hψ : P1WiHol ψ) {w : ℂ} (hw : w ∈ ψ.target) :
    ContDiffAt ℝ ∞ (fun w => (ψ.symm w : E3)) w ∧ ContDiffAt ℝ ∞ (p1wiDh ψ) w := by
  have h1 : ∀ w ∈ ψ.target, ContDiffAt ℝ ∞ (fun w => (ψ.symm w : E3)) w := fun w hw =>
    contMDiffAt_iff_contDiffAt.1 ((contMDiff_coe_sphere (m := ∞) (n := 2)).contMDiffAt.comp w
      (hψ.smooth_symm w hw))
  exact ⟨h1 w hw, (h1 w hw).fderiv_right (by simp)⟩

lemma p1wi_sg_smooth (hψ : P1WiHol ψ) {p : ℝ × ℝ} (hp : expPolar p ∈ ψ.target) :
    (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (fun q => (p1wiSg ψ q : E3)) q) ∧
      ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (p1wiVe ψ) q := by
  have h : ∀ᶠ q in 𝓝 p, expPolar q ∈ ψ.target :=
    p1wi_contDiff_expPolar.continuous.continuousAt.preimage_mem_nhds (ψ.open_target.mem_nhds hp)
  have he : ∀ q, ContDiffAt ℝ ∞ expPolar q := fun q => p1wi_contDiff_expPolar.contDiffAt
  exact ⟨h.mono fun q hq => (p1wi_dh_smooth hψ hq).1.comp q (he q), h.mono fun q hq =>
    ((p1wi_dh_smooth hψ hq).2.comp q (he q)).clm_apply (contDiffAt_const.mul (he q))⟩

/-- **The form from its reading in polar coordinates.** -/
theorem p1wi_hat_of_rd' (hψ : P1WiHol ψ) {p : ℝ × ℝ} (hp : expPolar p ∈ ψ.target)
    {u : S2 → S2} {ξ : S2 → E2 →L[ℝ] E2} (ha : (jStdMap (u (p1wiSg ψ p))).comp (ξ (p1wiSg ψ p)) =
      -((ξ (p1wiSg ψ p)).comp (jStdMap (p1wiSg ψ p)))) :
    p1wiHF u ξ (p1wiSg ψ p) = p1wiAx (p1wiVe ψ p) (p1wiSg ψ p) (u (p1wiSg ψ p)) (p1wiRd ψ u ξ p) :=
  p1wi_hat_of_rd ha (p1wi_ve_ne hψ hp) (p1wi_ve_perp hψ hp)

end Polar

/-! ## 2. Transitions -/

section Trans

variable {ψ ψ' : OpenPartialHomeomorph S2 ℂ} {z : S2}

/-- **The transition of two holomorphic charts.** -/
theorem p1wi_hol_trans (hψ : P1WiHol ψ) (hψ' : P1WiHol ψ') (hz : z ∈ ψ.source) (hz' : z ∈ ψ'.source)
    (h0 : ψ z = 0) (h0' : ψ' z = 0) :
    AnalyticAt ℂ (fun w => ψ (ψ'.symm w)) 0 ∧ ψ (ψ'.symm 0) = 0 ∧
      deriv (fun w => ψ (ψ'.symm w)) 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ψ'.target ∧ ψ (ψ'.symm w) ∈ ψ.target ∧
        ψ.symm (ψ (ψ'.symm w)) = ψ'.symm w ∧
        ∀ v : ℂ, p1wiDh ψ' w v =
          p1wiDh ψ (ψ (ψ'.symm w)) (deriv (fun w => ψ (ψ'.symm w)) w * v) := by
  set e : OpenPartialHomeomorph ℂ ℂ := ψ'.symm.trans ψ with he
  have hea : ∀ w, e w = ψ (ψ'.symm w) := fun w => rfl
  have hef : (fun w => ψ (ψ'.symm w)) = e := rfl
  have hes : ∀ w, w ∈ e.source ↔ w ∈ ψ'.target ∧ ψ'.symm w ∈ ψ.source := fun w => by
    rw [he, OpenPartialHomeomorph.trans_source]; rfl
  have ht0 : (0 : ℂ) ∈ ψ'.target := by rw [← h0']; exact ψ'.map_source hz'
  have hs0 : ψ'.symm 0 = z := by rw [← h0', ψ'.left_inv hz']
  have h0s : (0 : ℂ) ∈ e.source := (hes 0).2 ⟨ht0, by rw [hs0]; exact hz⟩
  have hdR : ∀ w ∈ e.source, DifferentiableAt ℝ e w ∧
      ∀ v, p1wiDh ψ' w v = p1wiDh ψ (e w) (fderiv ℝ e w v) := by
    intro w hw
    obtain ⟨h1, h2⟩ := (hes w).1 hw
    have h3 : DifferentiableAt ℝ e w := mdifferentiableAt_iff_differentiableAt.1
      (((hψ.smooth _ h2).mdifferentiableAt (by simp)).comp w
        ((hψ'.smooth_symm w h1).mdifferentiableAt (by simp)))
    refine ⟨h3, fun v => ?_⟩
    have h4 : (fun w => (ψ'.symm w : E3)) =ᶠ[𝓝 w] (fun w => (ψ.symm w : E3)) ∘ e := by
      filter_upwards [e.open_source.mem_nhds hw] with w' hw'
      rw [comp_apply, hea, ψ.left_inv ((hes w').1 hw').2]
    have h5 := h4.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp w ((p1wi_dh_smooth hψ (ψ.map_source h2)).1.differentiableAt (by simp)) h3] at h5
    exact congrArg (fun T : ℂ →L[ℝ] E3 => T v) h5
  have hd : DifferentiableOn ℂ e e.source := by
    intro w hw
    obtain ⟨h1, h2⟩ := (hes w).1 hw
    obtain ⟨h3, h4⟩ := hdR w hw
    refine DifferentiableAt.differentiableWithinAt
      (differentiableAt_complex_iff_differentiableAt_real.2 ⟨h3, ?_⟩)
    have h5 : e w ∈ ψ.target := ψ.map_source h2
    refine p1wi_dh_inj hψ h5 ?_
    have h6 := hψ'.holo w h1 1
    rw [mul_one, h4, h4] at h6
    rw [h6, smul_eq_mul, hψ.holo _ h5, hea, ψ.left_inv h2]
  have han : AnalyticAt ℂ e 0 := hd.analyticAt (e.open_source.mem_nhds h0s)
  refine ⟨han, by rw [hs0, h0], areaQ_deriv_ne_zero han (e.open_source.mem_nhds h0s) e.injOn, ?_⟩
  filter_upwards [e.open_source.mem_nhds h0s] with w hw
  obtain ⟨h1, h2⟩ := (hes w).1 hw
  refine ⟨h1, ψ.map_source h2, ψ.left_inv h2, fun v => ?_⟩
  have h3 :=
    (hd.differentiableAt (e.open_source.mem_nhds hw)).hasDerivAt.complexToReal_fderiv.fderiv
  rw [(hdR w hw).2 v, h3, hef]
  simp [mul_comm, hea]

/-- **A multiplier `f ∘ σ`** does not depend on the holomorphic coordinate. -/
theorem p1wi_mu_change {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hψ : P1WiHol ψ) (hψ' : P1WiHol ψ') (hz : z ∈ ψ.source) (hz' : z ∈ ψ'.source)
    (h0 : ψ z = 0) (h0' : ψ' z = 0) {f : S2 → V} (hf : ContinuousAt f z)
    (h : P1WiMu (fun p => f (p1wiSg ψ p)) (f z)) : P1WiMu (fun p => f (p1wiSg ψ' p)) (f z) := by
  obtain ⟨h1, h2, h3, h4⟩ := p1wi_hol_trans hψ hψ' hz hz' h0 h0'
  have ht0 : (0 : ℂ) ∈ ψ'.target := by rw [← h0']; exact ψ'.map_source hz'
  have hs0 : ψ'.symm 0 = z := by rw [← h0', ψ'.left_inv hz']
  refine ⟨fun U hU => areaR_exists_s_mem (U := {w | f (ψ'.symm w) ∈ U}) ?_, ?_⟩
  · have hc := ψ'.continuousAt_symm ht0
    have hc' : Tendsto ψ'.symm (𝓝 0) (𝓝 z) := by have := hc.tendsto; rwa [hs0] at this
    exact hc'.eventually (hf.preimage_mem_nhds hU)
  · obtain ⟨s₂, hs₂⟩ := areaR_exists_s_mem h4
    refine p1wi_end_transfer h.cls h1 h2 h3 (s₂ := s₂) fun p q hp hq => ?_
    have h5 := (hs₂ p hp).2.2.1
    simp only [p1wiSg]
    rw [hq, h5]

/-- **The class of a form at a nodal point does not depend on the holomorphic coordinate.** -/
theorem p1wi_node_change {δ : ℝ}
    (hψ : P1WiHol ψ) (hψ' : P1WiHol ψ') (hz : z ∈ ψ.source) (hz' : z ∈ ψ'.source)
    (h0 : ψ z = 0) (h0' : ψ' z = 0) {u : S2 → S2} (hu : ContinuousAt u z)
    (hu' : P1WiMu (fun p => (u (p1wiSg ψ p) : E3)) (u z)) {ξ : S2 → E2 →L[ℝ] E2}
    (ha : ∀ᶠ y in 𝓝[≠] z, (jStdMap (u y)).comp (ξ y) = -((ξ y).comp (jStdMap y)))
    (h : P1WiEnd 2 δ (p1wiRd ψ u ξ)) : P1WiEnd 2 δ (p1wiRd ψ' u ξ) := by
  obtain ⟨h1, h2, h3, h4⟩ := p1wi_hol_trans hψ hψ' hz hz' h0 h0'
  have ht0 : (0 : ℂ) ∈ ψ'.target := by rw [← h0']; exact ψ'.map_source hz'
  have hs0 : ψ'.symm 0 = z := by rw [← h0', ψ'.left_inv hz']
  set e : ℂ → ℂ := fun w => ψ (ψ'.symm w) with he
  -- the factor `w e'(w) / e(w)`
  set k : ℂ → ℂ := dslope e 0 with hk
  have hk0 : k 0 = deriv e 0 := dslope_same _ _
  have hka : AnalyticAt ℂ k 0 := by
    obtain ⟨P, hP⟩ := h1
    exact ⟨P.fslope, hP.has_fpower_series_dslope_fslope⟩
  have hek : ∀ w, e w = w * k w := fun w => by
    have := sub_smul_dslope e 0 w
    rw [show e 0 = 0 from h2, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  set g : ℂ → ℂ := fun w => deriv e w / k w with hg
  have hga : AnalyticAt ℂ g 0 := h1.deriv.div hka (by rw [hk0]; exact h3)
  have hgs : ∀ᶠ w in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ g w :=
    hga.eventually_analyticAt.mono fun w hw => hw.contDiffAt.restrict_scalars ℝ
  have hkn : ∀ᶠ w in 𝓝 (0 : ℂ), k w ≠ 0 :=
    hka.continuousAt.eventually_ne (by rw [hk0]; exact h3)
  have hc' : Tendsto ψ'.symm (𝓝 0) (𝓝 z) := by
    have := (ψ'.continuousAt_symm ht0).tendsto; rwa [hs0] at this
  have ha' : ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 → (jStdMap (u (ψ'.symm w))).comp (ξ (ψ'.symm w)) =
      -((ξ (ψ'.symm w)).comp (jStdMap (ψ'.symm w))) := by
    filter_upwards [hc'.eventually (eventually_nhdsWithin_iff.1 ha), h4] with w h5 h6 h7
    refine h5 fun h8 => h7 ?_
    have h9 : ψ'.symm w = z := h8
    rw [← ψ'.right_inv h6.1, h9, h0']
  obtain ⟨s₂, hs₂⟩ := areaR_exists_s_mem (h4.and (hkn.and ha'))
  -- the reading through the other coordinate
  set F : ℝ × ℝ → E3 := fun p => p1wiHF u ξ (p1wiSg ψ' p)
    (p1wiDh ψ (e (expPolar p)) (-2 * Real.pi * e (expPolar p))) with hF
  have hFe : P1WiEnd 2 δ F := by
    refine p1wi_end_transfer h h1 h2 h3 (s₂ := s₂) fun p q hp hq => ?_
    have h5 := (hs₂ p hp).1.2.2.1
    have hq' : expPolar q = e (expPolar p) := hq
    simp only [hF, p1wiRd, p1wiVe, p1wiSg]
    rw [hq', he, h5]
  -- the multiplier
  have hm : P1WiMu (fun p => (g (expPolar p), (u (p1wiSg ψ' p) : E3))) (g 0, (u z : E3)) :=
    (p1wi_mu_smooth hgs).pair (p1wi_mu_change hψ hψ' hz hz' h0 h0'
      (continuous_subtype_val.continuousAt.comp hu) hu')
  have hm' := hm.comp (T := fun x : ℂ × E3 => x.1.re • ContinuousLinearMap.id ℝ E3 -
    x.1.im • crossL x.2) (Eventually.of_forall fun x =>
      ((Complex.reCLM.contDiff.contDiffAt.comp x contDiffAt_fst).smul contDiffAt_const).sub
        ((Complex.imCLM.contDiff.contDiffAt.comp x contDiffAt_fst).smul
          (crossL.contDiff.contDiffAt.comp x contDiffAt_snd)))
  refine (hm'.bilin hFe (ContinuousLinearMap.id ℝ (E3 →L[ℝ] E3))).congr (s₁ := s₂) fun p hp => ?_
  obtain ⟨⟨h5, h6, h7, h8⟩, h9, h10⟩ := hs₂ p hp
  set w := expPolar p with hw
  have hw0 : w ≠ 0 := p1wi_expPolar_ne p
  have h11 := (p1wi_anti_iff _ _ _).1 (h10 hw0)
  have h12 : p1wiVe ψ' p = (g w).re • p1wiDh ψ (e w) (-2 * Real.pi * e w) +
      (g w).im • crossL (ψ'.symm w : E3) (p1wiDh ψ (e w) (-2 * Real.pi * e w)) := by
    have h13 : p1wiVe ψ' p = p1wiDh ψ (e w) (deriv e w * (-2 * Real.pi * w)) := h8 _
    have h14 : deriv e w * (-2 * Real.pi * w) = (g w).re • (-2 * Real.pi * e w : ℂ) +
        (g w).im • (Complex.I * (-2 * Real.pi * e w)) := by
      have h15 : deriv e w * w = g w * e w := by
        rw [hg, hek w]; field_simp
      have h16 : deriv e w * (-2 * Real.pi * w) = g w * (-2 * Real.pi * e w) := by
        linear_combination (-2 * Real.pi : ℂ) * h15
      rw [h16]
      conv_lhs => rw [← Complex.re_add_im (g w)]
      simp only [Complex.real_smul]; ring
    rw [h13, h14, map_add, map_smul, map_smul, hψ.holo _ h6, h7]
  have h17 : ∀ V : E3, p1wiHF u ξ (ψ'.symm w) (crossL (ψ'.symm w : E3) V) =
      -crossL (u (ψ'.symm w) : E3) (p1wiHF u ξ (ψ'.symm w) V) := fun V =>
    eq_neg_of_add_eq_zero_right (congrArg (fun T : E3 →L[ℝ] E3 => T V) h11)
  have h18 : p1wiRd ψ' u ξ p = p1wiHF u ξ (ψ'.symm w) (p1wiVe ψ' p) := rfl
  rw [h18, h12, map_add, map_smul, map_smul, h17, smul_neg, ← sub_eq_add_neg]
  rfl

end Trans

end GWMemoir
