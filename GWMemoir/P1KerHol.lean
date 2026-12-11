import GWMemoir.P1Hol
import GWMemoir.S2DegRegConf

/-!
# Holomorphic vector fields on `S²` vanishing at three points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) for
genus `0`, three marked points, `Q = S²`, `J = jStd`: the kernel of the linearization at
`u = id`, restricted to the sections vanishing at `e₀, e₁, e₂`, is `0`.  This file proves the
function-theoretic part: a vector field of `S²` which is holomorphic in the charts of `S²` and
vanishes at `e₀, e₁, e₂` is `0`.

A section `ξ` of `TS²` (`Section E2 sphere3`, `ξ(y)` read in the chart at `y`) is read in the chart
`ψ_z = extChartAt z` as `c̃_z = s2C z ξ`.  The hypothesis is local: every point `y` lies in the
source of a chart `ψ_z` in which `c̃_z` is differentiable near `ψ_z(y)` with
`D c̃_z J̃ = J̃ D c̃_z`, `J̃ = s2J jStd z` the (constant) reading of the standard structure
(`P1KHol`).

## The proof

* In the holomorphic chart `σ_s` (`s = ±1`) the field reads `F_s(w) = Dσ_s(y) ξ(y)`,
  `y = σ_s⁻¹ w` (`p1kF`).  With `χ = ψ_z ∘ σ_s⁻¹` and `ι : ℝ² → ℂ` complex linear for
  `J̃ = b R`, `χ̂ = ι ∘ χ` is holomorphic (both charts read the same structure), `Dχ(w) F_s(w) =
  c̃_z(χ w)`, so `F_s = ι(c̃_z ∘ χ) / χ̂'` near every point: `F_s` is entire
  (**`p1k_differentiable_F`**).
* The change of charts `σ = 1/τ` gives `F₊(1/w) = -w⁻² F₋(w)` (`p1k_F_inv`).  If `ξ(e₂) = 0`, then
  `F₋(0) = 0`, `|F₋(w)| ≤ M |w|` on the unit disc, and `|F₊(z)| ≤ M |z|` for `|z| > 1`; so `F₊` is
  affine (`GWMemoir.p1h_affine_of_bound`).  It vanishes at `σ(e₀) ≠ σ(e₁)`, so `F₊ = 0` and
  `ξ = 0` (**`p1k_vf_eq_zero`**).

## Main results

* `P1KHol`: the local holomorphy condition;
* `p1k_cdiff_of_comm`: a real-differentiable function `ℂ → ℂ` whose derivative commutes with `i`
  is complex differentiable;
* **`p1k_differentiable_F`**, `p1k_F_inv`;
* **`p1k_vf_eq_zero`**: a holomorphic vector field vanishing at `e₀, e₁, e₂` is `0`;
* `p1k_vf_eq_zero_hyps`: the zero field satisfies the hypotheses.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. Complex differentiability -/

/-- A real-differentiable function `ℂ → ℂ` whose derivative commutes with `i` is complex
differentiable, and its real derivative is multiplication by its complex derivative. -/
lemma p1k_cdiff_of_comm {f : ℂ → ℂ} {w : ℂ} (hf : DifferentiableAt ℝ f w)
    (hI : ∀ v, fderiv ℝ f w (Complex.I * v) = Complex.I * fderiv ℝ f w v) :
    DifferentiableAt ℂ f w ∧ ∀ v, fderiv ℝ f w v = deriv f w * v := by
  set L := fderiv ℝ f w
  have hL : ∀ v, L v = v * L 1 := by
    intro v
    have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
      apply Complex.ext <;> simp
    have hI1 := hI 1
    rw [mul_one] at hI1
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, hI1]
    simp only [Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im v]
    ring
  have hF : HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (L 1)) w := by
    refine hasFDerivAt_of_restrictScalars ℝ hf.hasFDerivAt ?_
    refine ContinuousLinearMap.ext fun v => ?_
    change v • L 1 = L v
    rw [hL v, smul_eq_mul]
  refine ⟨hF.differentiableAt, fun v => ?_⟩
  rw [hF.hasDerivAt.deriv]
  change L v = (1 : ℂ →L[ℂ] ℂ) 1 • L 1 * v
  rw [hL v]
  simp [mul_comm]

/-! ## 2. The complex coordinate of a chart of `S²` -/

/-- `ι_b(v) = v₀ + i b v₁`: complex linear for `b R`, `R` the rotation of `ℝ²` (`b² = 1`). -/
def p1kIota (b : ℝ) : E2 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ((v 0 : ℝ) : ℂ) + ((b * v 1 : ℝ) : ℂ) * Complex.I
      map_add' := fun v w => by
        simp only [PiLp.add_apply, Complex.ofReal_add, mul_add]
        push_cast; ring
      map_smul' := fun c v => by
        simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
          Complex.real_smul]
        ring }

lemma p1kIota_apply (b : ℝ) (v : E2) :
    p1kIota b v = ((v 0 : ℝ) : ℂ) + ((b * v 1 : ℝ) : ℂ) * Complex.I := rfl

lemma p1kIota_rot {b : ℝ} (hb : b ^ 2 = 1) (v : E2) :
    p1kIota b ((b • s2Rot) v) = Complex.I * p1kIota b v := by
  have h0 : (s2Rot v) 0 = -v 1 := by simp [s2Rot]
  have h1 : (s2Rot v) 1 = v 0 := by simp [s2Rot]
  rw [p1kIota_apply, p1kIota_apply, _root_.smul_apply, PiLp.smul_apply,
    PiLp.smul_apply, h0, h1]
  apply Complex.ext
  · simp
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, Complex.mul_re, Complex.add_re, smul_eq_mul]
    linear_combination (v 0) * hb

lemma p1kIota_injective {b : ℝ} (hb : b ^ 2 = 1) : Injective (p1kIota b) := by
  intro v w h
  have hb0 : b ≠ 0 := by rintro rfl; norm_num at hb
  rw [p1kIota_apply, p1kIota_apply] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp at hre him
  ext j
  fin_cases j
  · simpa using hre
  · simpa using him.resolve_right hb0

/-! ## 3. The field in the holomorphic charts -/

/-- **The vector field read in the holomorphic chart `σ_s`**: `F_s(w) = Dσ_s(y) ξ(y)`,
`y = σ_s⁻¹ w`. -/
def p1kF (s : ℝ) (hs : s ^ 2 = 1) (η : Section E2 sphere3) (w : ℂ) : ℂ :=
  DsigS s hs ((holChart s hs).symm w) (η ((holChart s hs).symm w))

/-- **Local holomorphy of a vector field of `S²`**: at every point `y` there is a chart `ψ_z`
containing `y` in which the reading `c̃_z = s2C z ξ` is differentiable near `ψ_z(y)` with
`D c̃_z J̃ = J̃ D c̃_z`, `J̃ = s2J jStd z`. -/
def P1KHol (η : Section E2 sphere3) : Prop :=
  ∀ y : S2, ∃ z : S2, y ∈ (extChartAt 𝓘(ℝ, E2) z).source ∧
    ∀ᶠ x in 𝓝 (extChartAt 𝓘(ℝ, E2) z y), DifferentiableAt ℝ (s2C z η) x ∧
      fderiv ℝ (s2C z η) x ∘L s2J jStd z x = s2J jStd z x ∘L fderiv ℝ (s2C z η) x

/-- `J̃` intertwines the derivative of a chart: `Dψ_z(y) j(y) = J̃(ψ_z y) Dψ_z(y)`. -/
lemma p1k_tcc_j {z y : S2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) (u : E2) :
    tangentCoordChange 𝓘(ℝ, E2) y z y (jStdMap y u) =
      s2J jStd z (extChartAt 𝓘(ℝ, E2) z y) (tangentCoordChange 𝓘(ℝ, E2) y z y u) := by
  have hy' : (extChartAt 𝓘(ℝ, E2) z).symm (extChartAt 𝓘(ℝ, E2) z y) = y :=
    (extChartAt 𝓘(ℝ, E2) z).left_inv hy
  simp only [s2J, qJMat, ContinuousLinearMap.comp_apply, hy']
  rw [s2_tcc_inv z y hy]
  rfl

/-- **The field in `σ_s` is complex differentiable at every point** of a locally holomorphic
field. -/
theorem p1k_differentiableAt_F {η : Section E2 sphere3} (hη : P1KHol η) (s : ℝ) (hs : s ^ 2 = 1)
    (w₀ : ℂ) : DifferentiableAt ℂ (p1kF s hs η) w₀ := by
  set σ := holChart s hs
  set y₀ := σ.symm w₀
  obtain ⟨z, hy₀, hev⟩ := hη y₀
  set ψ := extChartAt 𝓘(ℝ, E2) z
  set c := s2C z η
  obtain ⟨b, hb, hJ⟩ := S2DegLin.s2J_rot_const z
  set ι := p1kIota b
  obtain ⟨V, hVsub, hVo, hxV⟩ := _root_.mem_nhds_iff.1 hev
  set χ : ℂ → E2 := fun w => ψ (σ.symm w)
  have hσc : Continuous σ.symm := by
    have := σ.continuousOn_symm
    rw [show σ.target = univ from rfl] at this
    exact continuousOn_univ.1 this
  set N : Set ℂ := σ.symm ⁻¹' (ψ.source ∩ ψ ⁻¹' V)
  have hNo : IsOpen N :=
    ((continuousOn_extChartAt z).isOpen_inter_preimage (isOpen_extChartAt_source z) hVo).preimage
      hσc
  have hw₀ : w₀ ∈ N := ⟨hy₀, hxV⟩
  -- the derivative of `χ`
  have hχ : ∀ w ∈ N, HasFDerivAt χ ((tangentCoordChange 𝓘(ℝ, E2) (σ.symm w) z (σ.symm w)).comp
      (DtauS s hs w)) w := by
    intro w hw
    have h1 := s2_mdifferentiableAt_chart z (σ.symm w) hw.1
    have h2 := mdifferentiable_holChart_symm s hs w
    have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) χ w := h1.comp w h2
    have h4 := mfderiv_comp w h1 h2
    rw [s2_mfderiv_chart z _ hw.1] at h4
    have h5 := (mdifferentiableAt_iff_differentiableAt.1 h3).hasFDerivAt
    rw [← mfderiv_eq_fderiv] at h5
    change HasFDerivAt χ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (ψ ∘ σ.symm) w) w at h5
    rw [h4] at h5
    exact h5
  -- `Dχ` intertwines `i` and `J̃ = b R`
  have hχI : ∀ w ∈ N, ∀ v, ((tangentCoordChange 𝓘(ℝ, E2) (σ.symm w) z (σ.symm w)).comp
      (DtauS s hs w)) (Complex.I * v) = (b • s2Rot) (((tangentCoordChange 𝓘(ℝ, E2) (σ.symm w) z
        (σ.symm w)).comp (DtauS s hs w)) v) := by
    intro w hw v
    rw [ContinuousLinearMap.comp_apply, DtauS_I, p1k_tcc_j hw.1, hJ]
    rfl
  -- `g₁ = ι ∘ χ` and `g₂ = ι ∘ c ∘ χ` are holomorphic on `N`
  have hg1 : ∀ w ∈ N, DifferentiableAt ℂ (ι ∘ χ) w ∧
      ∀ v, fderiv ℝ (ι ∘ χ) w v = deriv (ι ∘ χ) w * v := by
    intro w hw
    have hd : HasFDerivAt (ι ∘ χ) (ι.comp ((tangentCoordChange 𝓘(ℝ, E2) (σ.symm w) z
        (σ.symm w)).comp (DtauS s hs w))) w := ι.hasFDerivAt.comp w (hχ w hw)
    refine p1k_cdiff_of_comm hd.differentiableAt fun v => ?_
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, hχI w hw, p1kIota_rot hb]
    rfl
  have hcχ : ∀ w ∈ N, HasFDerivAt (c ∘ χ) ((fderiv ℝ c (χ w)).comp
      ((tangentCoordChange 𝓘(ℝ, E2) (σ.symm w) z (σ.symm w)).comp (DtauS s hs w))) w := by
    intro w hw
    exact ((hVsub hw.2).1.hasFDerivAt).comp w (hχ w hw)
  have hg2 : ∀ w ∈ N, DifferentiableAt ℂ (ι ∘ c ∘ χ) w := by
    intro w hw
    have hd : HasFDerivAt (ι ∘ c ∘ χ) (ι.comp ((fderiv ℝ c (χ w)).comp
        ((tangentCoordChange 𝓘(ℝ, E2) (σ.symm w) z (σ.symm w)).comp (DtauS s hs w)))) w :=
      ι.hasFDerivAt.comp w (hcχ w hw)
    refine (p1k_cdiff_of_comm hd.differentiableAt fun v => ?_).1
    have hcomm := (hVsub hw.2).2
    simp only [hJ] at hcomm
    set u := ((tangentCoordChange 𝓘(ℝ, E2) (σ.symm w) z (σ.symm w)).comp (DtauS s hs w)) v
    have e : fderiv ℝ c (χ w) ((b • s2Rot) u) = (b • s2Rot) (fderiv ℝ c (χ w) u) :=
      congrArg (fun T => T u) hcomm
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hχI w hw, e,
      p1kIota_rot hb]
    rfl
  -- `m = (ι ∘ χ)'` is holomorphic on `N` and does not vanish
  set m := deriv (ι ∘ χ)
  have hm : DifferentiableOn ℂ m N :=
    DifferentiableOn.deriv (fun w hw => (hg1 w hw).1.differentiableWithinAt) hNo
  have hm0 : ∀ w ∈ N, m w ≠ 0 := by
    intro w hw h0
    have e := (hg1 w hw).2 1
    rw [mul_one] at e
    have hd : HasFDerivAt (ι ∘ χ) (ι.comp ((tangentCoordChange 𝓘(ℝ, E2) (σ.symm w) z
        (σ.symm w)).comp (DtauS s hs w))) w := ι.hasFDerivAt.comp w (hχ w hw)
    rw [hd.fderiv] at e
    change ι (tangentCoordChange 𝓘(ℝ, E2) (σ.symm w) z (σ.symm w) (DtauS s hs w 1)) = m w at e
    rw [h0, ← map_zero ι] at e
    have e2 := p1kIota_injective hb e
    have e3 := congrArg (tangentCoordChange 𝓘(ℝ, E2) z (σ.symm w) (σ.symm w)) e2
    rw [s2_tcc_inv z _ hw.1, map_zero] at e3
    have e4 := congrArg (DsigS s hs (σ.symm w)) e3
    rw [DsigS_DtauS, map_zero] at e4
    exact one_ne_zero e4
  -- `F = ι(c ∘ χ) / m` on `N`
  have hF : ∀ w ∈ N, p1kF s hs η w = (ι ∘ c ∘ χ) w / m w := by
    intro w hw
    rw [eq_div_iff (hm0 w hw)]
    have e := (hg1 w hw).2 (p1kF s hs η w)
    have hd : HasFDerivAt (ι ∘ χ) (ι.comp ((tangentCoordChange 𝓘(ℝ, E2) (σ.symm w) z
        (σ.symm w)).comp (DtauS s hs w))) w := ι.hasFDerivAt.comp w (hχ w hw)
    rw [hd.fderiv] at e
    rw [mul_comm, ← e]
    simp only [ContinuousLinearMap.comp_apply, p1kF, Function.comp_apply]
    rw [DtauS_DsigS]
    congr 1
    simp only [c, χ, s2C]
    rw [ψ.left_inv hw.1]
  have hev' : p1kF s hs η =ᶠ[𝓝 w₀] fun w => (ι ∘ c ∘ χ) w / m w := by
    filter_upwards [hNo.mem_nhds hw₀] with w hw using hF w hw
  exact (((hg2 w₀ hw₀).div ((hm w₀ hw₀).differentiableAt (hNo.mem_nhds hw₀))
    (hm0 w₀ hw₀))).congr_of_eventuallyEq hev'

theorem p1k_differentiable_F {η : Section E2 sphere3} (hη : P1KHol η) (s : ℝ)
    (hs : s ^ 2 = 1) : Differentiable ℂ (p1kF s hs η) :=
  fun w => p1k_differentiableAt_F hη s hs w

/-- **The change of charts `σ = 1/τ`**: `F₊(1/w) = -w⁻² F₋(w)`. -/
theorem p1k_F_inv (η : Section E2 sphere3) {w : ℂ} (hw : w ≠ 0) :
    p1kF 1 (by norm_num) η w⁻¹ = -(w ^ 2)⁻¹ * p1kF (-1) (by norm_num) η w := by
  set a := p1kF (-1) (by norm_num) η w
  set y := (holChart (-1) (by norm_num : (-1 : ℝ) ^ 2 = 1)).symm w
  have hy : y = sig.symm w⁻¹ := tau_neg_eq hw
  have h1 : η y = DtauS (-1) (by norm_num) w a := (DtauS_DsigS (-1) (by norm_num) w (η y)).symm
  rw [DtauS_neg hw] at h1
  have hy' : (holChart 1 (by norm_num : (1 : ℝ) ^ 2 = 1)).symm w⁻¹ = y := hy.symm
  have h2 : η ((holChart 1 (by norm_num : (1 : ℝ) ^ 2 = 1)).symm w⁻¹) =
      DtauS 1 (by norm_num) w⁻¹ (-(w ^ 2)⁻¹ * a) := by rw [hy', h1]
  unfold p1kF
  rw [h2, DsigS_DtauS]

/-! ## 4. Vanishing at three points -/

/-- **A holomorphic vector field of `S²` vanishing at `e₀, e₁, e₂` is `0`.** -/
theorem p1k_vf_eq_zero {η : Section E2 sphere3} (hη : P1KHol η) (hz : ∀ i, η (pt i) = 0) :
    η = 0 := by
  set Fp := p1kF 1 (by norm_num) η
  set Fm := p1kF (-1) (by norm_num) η
  have hFp : Differentiable ℂ Fp := p1k_differentiable_F hη 1 (by norm_num)
  have hFm : Differentiable ℂ Fm := p1k_differentiable_F hη (-1) (by norm_num)
  have hFm0 : Fm 0 = 0 := by
    change DsigS (-1) _ _ (η _) = 0
    rw [holChart_neg_symm_zero, hz 2, map_zero]
  -- `|F₋(w)| ≤ M |w|` on the unit disc
  set g := dslope Fm 0
  have hg : Differentiable ℂ g :=
    differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 hFm.differentiableOn)
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.continuous.continuousOn
  have hFmg : ∀ w, Fm w = w * g w := fun w => by
    have := sub_smul_dslope Fm 0 w
    rw [hFm0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  -- `|F₊(z)| ≤ M |z|` for `|z| > 1`
  have hbound : ∀ z : ℂ, 1 < ‖z‖ → ‖Fp z‖ ≤ M * ‖z‖ := by
    intro z hz1
    have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz1
    have hw0 : z⁻¹ ≠ 0 := inv_ne_zero hz0
    have e : Fp z = -(z⁻¹ ^ 2)⁻¹ * Fm z⁻¹ := by
      have := p1k_F_inv η hw0
      rwa [inv_inv] at this
    rw [e, hFmg, norm_mul, norm_neg, norm_mul, norm_inv, norm_pow, norm_inv]
    have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hgle : ‖g z⁻¹‖ ≤ M := hM _ (by
      rw [mem_closedBall, dist_zero_right, norm_inv]
      exact (inv_lt_one_of_one_lt₀ hz1).le)
    have : (‖z‖⁻¹ ^ 2)⁻¹ * (‖z‖⁻¹ * ‖g z⁻¹‖) = ‖z‖ * ‖g z⁻¹‖ := by
      field_simp
    rw [this, mul_comm M]
    exact mul_le_mul_of_nonneg_left hgle hzpos.le
  -- `F₊` is affine and vanishes at `σ(e₀) ≠ σ(e₁)`
  obtain ⟨a, b, hab⟩ := p1h_affine_of_bound hFp hbound
  have src : ∀ i : Fin 3, i ≠ 2 → pt i ∈ sig.source := fun i hi =>
    (mem_sig_source_iff _).2 fun h' => hi (pt_injective h')
  have hpt : ∀ i : Fin 3, i ≠ 2 → Fp (sig (pt i)) = 0 := by
    intro i hi
    change DsigS 1 _ (sig.symm (sig (pt i))) (η (sig.symm (sig (pt i)))) = 0
    rw [sig.left_inv (src i hi), hz i, map_zero]
  have hne : sig (pt 0) ≠ sig (pt 1) := fun h' =>
    absurd (pt_injective (sig.injOn (src 0 (by decide)) (src 1 (by decide)) h')) (by decide)
  have e0 := (hab _).symm.trans (hpt 0 (by decide))
  have e1 := (hab _).symm.trans (hpt 1 (by decide))
  have ha : a = 0 := by
    have : (sig (pt 0) - sig (pt 1)) * a = 0 := by linear_combination e0 - e1
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  have hb : b = 0 := by subst ha; linear_combination e0
  have hFp0 : ∀ w, Fp w = 0 := fun w => by rw [hab, ha, hb]; ring
  funext y
  by_cases hy : y = pt 2
  · rw [hy, hz 2]; rfl
  · have hys := (mem_sig_source_iff y).2 hy
    have h1 := DtauS_DsigS 1 (by norm_num) (sig y) (η y)
    rw [show (holChart 1 (by norm_num : (1 : ℝ) ^ 2 = 1)).symm (sig y) = y from
      sig.left_inv hys] at h1
    have h2 : DsigS 1 (by norm_num) y (η y) = 0 := by
      have := hFp0 (sig y)
      change DsigS 1 _ (sig.symm (sig y)) (η (sig.symm (sig y))) = 0 at this
      rwa [sig.left_inv hys] at this
    rw [← h1, h2, map_zero]
    rfl

/-- The zero field satisfies the hypotheses of `p1k_vf_eq_zero`. -/
theorem p1k_vf_eq_zero_hyps : P1KHol (0 : Section E2 sphere3) ∧
    ∀ i, (0 : Section E2 sphere3) (pt i) = 0 := by
  refine ⟨fun y => ⟨y, mem_extChartAt_source y, Eventually.of_forall fun x => ?_⟩,
    fun _ => rfl⟩
  have e : s2C y (0 : Section E2 sphere3) = fun _ => 0 := by
    funext x
    simp only [s2C]
    exact map_zero _
  rw [e, fderiv_fun_const]
  exact ⟨differentiableAt_const _, by simp⟩

end GWMemoir
