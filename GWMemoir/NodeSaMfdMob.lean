import GWMemoir.NodeSaSphere
import GWMemoir.CokernelSphere

/-!
# Möbius maps of the Riemann sphere are holomorphic diffeomorphisms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces
`S_a`, pp. 13, 20), at the nodal pair of `twoSpheres`: the identification of `S_a` with the Riemann
sphere (`GWMemoir.NodeSaSphere`) uses the Möbius maps `z ↦ c/z` (the second core) and `M_c`
(the normalization of the marked points).  Here these maps are shown to be diffeomorphisms of
`S²` which preserve `j`.

* `nodeSaMfd_holo_of_chart`: **a map which reads, in two holomorphic charts `σ_s`, `σ_{s'}`, as
  a complex differentiable function, is smooth and `j`-holomorphic there**: `Tf ∘ j = j ∘ Tf`.
* `nodeSaMfd_mob p q r t`: the Möbius map `z ↦ (pz + q)/(rz + t)` of `S²`, read in the chart
  `χ = σ₋₁`, for `r ≠ 0` and `pt - qr ≠ 0` (`∞ ↦ p/r`, `-t/r ↦ ∞`).
* **`nodeSaMfd_mob_smooth`**: it is smooth and `j`-holomorphic at every point (in the charts
  `χ → χ`, `χ → σ₁` near the pole, `σ₁ → χ` near `∞`).
* **`nodeSaMfd_mobD`**: it is a diffeomorphism of `S²`, with inverse the Möbius map of
  `(t, -q, -r, p)`.
* `nodeSaMfd_mob_eq`: the normalizing map `M_c` of `GWMemoir.NodeSaSphere` is the Möbius map of
  `(1 - i, -(1 - i)c, 1 - c, -(1 - c)i)`; so **`nodeSaMfd_mobC`**: `M_c` is a `j`-holomorphic
  diffeomorphism of `S²` for `c ≠ 1, i`.
* `nodeSaMfd_inv_eq`: away from `e₂`, `y ↦ χ⁻¹(c σ₁(y))` (the identification on the second core)
  is the Möbius map `z ↦ c/z`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. Holomorphic chart expressions -/

section Hol

lemma nodeSaMfd_fderiv_apply {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) (w : ℂ) :
    fderiv ℝ g z w = deriv g z * w := by
  rw [(hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [mul_comm]

variable {s s' : ℝ} (hs : s ^ 2 = 1) (hs' : s' ^ 2 = 1)

/-- **A map which is complex differentiable in the holomorphic charts `σ_s`, `σ_{s'}` is smooth
and `j`-holomorphic**: if `f = σ_{s'}⁻¹ ∘ g ∘ σ_s` near `y`, with `g` complex differentiable
near `σ_s(y)`, then `f` is smooth at `y` and `Tf(y) ∘ j = j ∘ Tf(y)`. -/
theorem nodeSaMfd_holo_of_chart {f : S2 → S2} {y : S2} {g : ℂ → ℂ}
    (hy : y ∈ (holChart s hs).source)
    (hg : ∀ᶠ z in 𝓝 (holChart s hs y), DifferentiableAt ℂ g z)
    (hf : f =ᶠ[𝓝 y] fun y' => (holChart s' hs').symm (g (holChart s hs y'))) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f y ∧
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y).comp (jStdMap y) =
        (jStdMap (f y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y) := by
  set z0 := holChart s hs y with hz0
  obtain ⟨U, hUs, hUo, hzU⟩ := mem_nhds_iff.1 hg
  have hUd : ∀ z ∈ U, DifferentiableAt ℂ g z := fun z hz => hUs hz
  have hgc : ContDiffAt ℝ ∞ g z0 :=
    ((DifferentiableOn.contDiffOn (fun z hz => (hUd z hz).differentiableWithinAt) hUo).contDiffAt
      (hUo.mem_nhds hzU)).restrict_scalars ℝ
  have hσ := contMDiffAt_holChart s hs hy
  have hF : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
      (fun y' => (holChart s' hs').symm (g (holChart s hs y'))) y :=
    (contMDiff_holChart_symm s' hs').contMDiffAt.comp y (hgc.contMDiffAt.comp y hσ)
  refine ⟨hF.congr_of_eventuallyEq hf, ?_⟩
  rw [hf.mfderiv_eq, hf.self_of_nhds]
  have hd1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (holChart s' hs').symm (g z0) :=
    mdifferentiable_holChart_symm s' hs' _
  have hd2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z0 :=
    ((hUd z0 hzU).restrictScalars ℝ).mdifferentiableAt
  have hd3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (holChart s hs) y := (holChart_holo s hs y hy).1
  have e : (fun y' => (holChart s' hs').symm (g (holChart s hs y'))) =
      (holChart s' hs').symm ∘ g ∘ (holChart s hs) := rfl
  have hm : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ((holChart s' hs').symm ∘ g ∘ holChart s hs) y =
      (DtauS s' hs' (g z0)).comp ((fderiv ℝ g z0).comp (DsigS s hs y)) := by
    rw [mfderiv_comp y hd1 (hd2.comp y hd3), mfderiv_comp y hd2 hd3, mfderiv_eq_fderiv]
    rfl
  rw [e, hm]
  refine ContinuousLinearMap.ext fun v => ?_
  change DtauS s' hs' (g z0) (fderiv ℝ g z0 (DsigS s hs y (jStdMap y v))) =
    jStdMap ((holChart s' hs').symm (g z0)) (DtauS s' hs' (g z0) (fderiv ℝ g z0 (DsigS s hs y v)))
  rw [DsigS_j s hs y hy, nodeSaMfd_fderiv_apply (hUd z0 hzU),
    nodeSaMfd_fderiv_apply (hUd z0 hzU),
    show deriv g z0 * (Complex.I * DsigS s hs y v) =
      Complex.I * (deriv g z0 * DsigS s hs y v) by ring, DtauS_I]

end Hol

/-! ## 2. Möbius maps of `S²` -/

section Mob

variable (p q r t : ℂ)

/-- `z ↦ (pz + q)/(rz + t)`. -/
def nodeSaMfd_F (z : ℂ) : ℂ := (p * z + q) / (r * z + t)

/-- **The Möbius map `z ↦ (pz + q)/(rz + t)` of `S²`**, read in the chart `χ`: `∞ = -e₂ ↦ p/r`
and the pole `-t/r ↦ ∞`. -/
def nodeSaMfd_mob (y : S2) : S2 :=
  if y = -pt 2 then nodeU_chart.symm (p / r)
  else if nodeU_chart y = -t / r then -pt 2
  else nodeU_chart.symm (nodeSaMfd_F p q r t (nodeU_chart y))

variable {p q r t}

lemma nodeSaMfd_mob_neg : nodeSaMfd_mob p q r t (-pt 2) = nodeU_chart.symm (p / r) := if_pos rfl

lemma nodeSaMfd_mob_pole {y : S2} (hy : y ≠ -pt 2) (h : nodeU_chart y = -t / r) :
    nodeSaMfd_mob p q r t y = -pt 2 := by
  rw [nodeSaMfd_mob, if_neg hy, if_pos h]

lemma nodeSaMfd_mob_of {y : S2} (hy : y ≠ -pt 2) (h : nodeU_chart y ≠ -t / r) :
    nodeSaMfd_mob p q r t y = nodeU_chart.symm (nodeSaMfd_F p q r t (nodeU_chart y)) := by
  rw [nodeSaMfd_mob, if_neg hy, if_neg h]

lemma nodeSaMfd_F_differentiableAt {z : ℂ} (hz : r * z + t ≠ 0) :
    DifferentiableAt ℂ (nodeSaMfd_F p q r t) z := by
  unfold nodeSaMfd_F
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) hz

lemma nodeSaMfd_chi_ev {y : S2} (hy : y ≠ -pt 2) {V : Set ℂ} (hV : IsOpen V)
    (hyV : nodeU_chart y ∈ V) : ∀ᶠ y' in 𝓝 y, y' ≠ -pt 2 ∧ nodeU_chart y' ∈ V := by
  have hys : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
  filter_upwards [nodeU_chart.open_source.mem_nhds hys,
    (nodeU_chart.continuousAt hys).preimage_mem_nhds (hV.mem_nhds hyV)] with y' h1 h2
  exact ⟨(nodeSa_mem_chi_source_iff y').1 h1, h2⟩

lemma nodeSaMfd_sig_ev {y : S2} (hy : y ≠ pt 2) {V : Set ℂ} (hV : IsOpen V)
    (hyV : sig y ∈ V) : ∀ᶠ y' in 𝓝 y, y' ≠ pt 2 ∧ sig y' ∈ V := by
  have hys : y ∈ sig.source := (mem_sig_source_iff y).2 hy
  filter_upwards [sig.open_source.mem_nhds hys,
    (sig.continuousAt hys).preimage_mem_nhds (hV.mem_nhds hyV)] with y' h1 h2
  exact ⟨(mem_sig_source_iff y').1 h1, h2⟩

lemma nodeSaMfd_isOpen_ne (f : ℂ → ℂ) (hf : Continuous f) : IsOpen {z | f z ≠ 0} :=
  isOpen_ne_fun hf continuous_const

variable (hr : r ≠ 0) (hd : p * t - q * r ≠ 0)

include hr hd in
/-- **The Möbius map is smooth and `j`-holomorphic at every point.** -/
theorem nodeSaMfd_mob_smooth (y : S2) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (nodeSaMfd_mob p q r t) y ∧
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSaMfd_mob p q r t) y).comp (jStdMap y) =
        (jStdMap (nodeSaMfd_mob p q r t y)).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSaMfd_mob p q r t) y) := by
  have hm1 : ((-1 : ℝ)) ^ 2 = 1 := by norm_num
  have hp1 : ((1 : ℝ)) ^ 2 = 1 := by norm_num
  by_cases hy : y = -pt 2
  · -- near `∞`: from `σ₁` to `χ`, `ζ ↦ (p + qζ)/(r + tζ)`
    subst hy
    have hys : (-pt 2 : S2) ∈ sig.source := (mem_sig_source_iff _).2 nodeSa_pt2_ne_neg.symm
    have hV : IsOpen {ζ : ℂ | r + t * ζ ≠ 0} :=
      nodeSaMfd_isOpen_ne (fun ζ => r + t * ζ) (by fun_prop)
    have h0 : sig (-pt 2) ∈ {ζ : ℂ | r + t * ζ ≠ 0} := by
      change r + t * sig (-pt 2) ≠ 0
      rw [nodeSa_sig_neg_pt2, mul_zero, add_zero]; exact hr
    refine nodeSaMfd_holo_of_chart hp1 hm1 (g := fun ζ => (p + q * ζ) / (r + t * ζ)) hys ?_ ?_
    · filter_upwards [hV.mem_nhds h0] with ζ hζ
      exact DifferentiableAt.div (by fun_prop) (by fun_prop) hζ
    · filter_upwards [nodeSaMfd_sig_ev nodeSa_pt2_ne_neg.symm hV h0] with y' ⟨h2, hζ⟩
      change nodeSaMfd_mob p q r t y' = nodeU_chart.symm _
      by_cases hy' : y' = -pt 2
      · subst hy'
        rw [nodeSaMfd_mob_neg, nodeSa_sig_neg_pt2]
        simp
      · have hz0 : nodeU_chart y' ≠ 0 := fun h => h2 ((nodeSa_chi_eq_zero_iff hy').1 h)
        have hsg : sig y' = (nodeU_chart y')⁻¹ := nodeSa_sig_eq_inv hy' h2
        change r + t * sig y' ≠ 0 at hζ
        rw [hsg] at hζ
        have hzt : nodeU_chart y' ≠ -t / r := by
          intro h
          apply hζ
          have ht : t ≠ 0 := by
            rintro rfl; apply hz0; rw [h]; simp
          rw [h]; field_simp; ring
        have hden : r * nodeU_chart y' + t ≠ 0 := by
          intro h; apply hzt; field_simp; linear_combination h
        rw [nodeSaMfd_mob_of hy' hzt, hsg]
        congr 1
        unfold nodeSaMfd_F
        field_simp
  by_cases hyt : nodeU_chart y = -t / r
  · -- near the pole: from `χ` to `σ₁`, `z ↦ (rz + t)/(pz + q)`
    have hys : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
    have hV : IsOpen {z : ℂ | p * z + q ≠ 0} :=
      nodeSaMfd_isOpen_ne (fun z => p * z + q) (by fun_prop)
    have h0 : nodeU_chart y ∈ {z : ℂ | p * z + q ≠ 0} := by
      change p * nodeU_chart y + q ≠ 0
      rw [hyt]
      intro h; apply hd
      field_simp at h
      linear_combination -h
    refine nodeSaMfd_holo_of_chart hm1 hp1 (g := fun z => (r * z + t) / (p * z + q)) hys ?_ ?_
    · filter_upwards [hV.mem_nhds h0] with z hz
      exact DifferentiableAt.div (by fun_prop) (by fun_prop) hz
    · filter_upwards [nodeSaMfd_chi_ev hy hV h0] with y' ⟨hy', hz⟩
      change p * nodeU_chart y' + q ≠ 0 at hz
      change nodeSaMfd_mob p q r t y' = sig.symm _
      by_cases hzt : nodeU_chart y' = -t / r
      · rw [nodeSaMfd_mob_pole hy' hzt, hzt]
        have : r * (-t / r) + t = 0 := by field_simp; ring
        rw [this, zero_div, nodeSa_sig_symm_zero]
      · have hden : r * nodeU_chart y' + t ≠ 0 := by
          intro h; apply hzt; field_simp; linear_combination h
        rw [nodeSaMfd_mob_of hy' hzt, ← nodeSa_chi_symm_inv (div_ne_zero hden hz)]
        congr 1
        unfold nodeSaMfd_F
        rw [inv_div]
  · -- away from `∞` and the pole: `χ → χ`, `z ↦ (pz + q)/(rz + t)`
    have hys : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
    have hV : IsOpen {z : ℂ | z ≠ -t / r} := isOpen_ne
    refine nodeSaMfd_holo_of_chart hm1 hm1 (g := nodeSaMfd_F p q r t) hys ?_ ?_
    · filter_upwards [hV.mem_nhds hyt] with z hz
      refine nodeSaMfd_F_differentiableAt ?_
      intro h; apply hz; field_simp; linear_combination h
    · filter_upwards [nodeSaMfd_chi_ev hy hV hyt] with y' ⟨hy', hz⟩
      change nodeSaMfd_mob p q r t y' = _
      rw [nodeSaMfd_mob_of hy' hz]

include hr hd in
/-- **The Möbius map of `(t, -q, -r, p)` is a left inverse.** -/
theorem nodeSaMfd_mob_inv_mob (y : S2) :
    nodeSaMfd_mob t (-q) (-r) p (nodeSaMfd_mob p q r t y) = y := by
  have hpr : -p / -r = p / r := neg_div_neg_eq p r
  by_cases hy : y = -pt 2
  · subst hy
    rw [nodeSaMfd_mob_neg, nodeSaMfd_mob_pole (nodeSa_chi_symm_ne _)]
    rw [nodeSa_chi_chi_symm, hpr]
  by_cases hyt : nodeU_chart y = -t / r
  · rw [nodeSaMfd_mob_pole hy hyt, nodeSaMfd_mob_neg,
      show t / -r = -t / r by rw [div_neg, neg_div], ← hyt, nodeSa_chi_symm_chi hy]
  · set z := nodeU_chart y with hzdef
    have hden : r * z + t ≠ 0 := by
      intro h; apply hyt; field_simp; linear_combination h
    set w := nodeSaMfd_F p q r t z with hw
    have hwp : w ≠ p / r := by
      intro h
      rw [hw, nodeSaMfd_F, div_eq_div_iff hden hr] at h
      apply hd; linear_combination -h
    have hw' : nodeU_chart (nodeU_chart.symm w) ≠ -p / -r := by
      rw [nodeSa_chi_chi_symm, hpr]; exact hwp
    rw [nodeSaMfd_mob_of hy hyt, ← hw, nodeSaMfd_mob_of (nodeSa_chi_symm_ne _) hw',
      nodeSa_chi_chi_symm]
    have e : nodeSaMfd_F t (-q) (-r) p w = z := by
      have e1 : t * w + -q = z * (p * t - q * r) / (r * z + t) := by
        rw [eq_div_iff hden, hw, nodeSaMfd_F, add_mul, mul_assoc, div_mul_cancel₀ _ hden]; ring
      have e2 : -r * w + p = (p * t - q * r) / (r * z + t) := by
        rw [eq_div_iff hden, hw, nodeSaMfd_F, add_mul, mul_assoc, div_mul_cancel₀ _ hden]; ring
      rw [nodeSaMfd_F, e1, e2, div_div_div_cancel_right₀ hden, mul_div_assoc, div_self hd,
        mul_one]
    rw [e, hzdef, nodeSa_chi_symm_chi hy]

lemma nodeSaMfd_hd' : t * p - -q * -r = p * t - q * r := by ring

/-- **The Möbius map is a diffeomorphism of `S²`**, with inverse the Möbius map of
`(t, -q, -r, p)`. -/
def nodeSaMfd_mobD : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ where
  toFun := nodeSaMfd_mob p q r t
  invFun := nodeSaMfd_mob t (-q) (-r) p
  left_inv := nodeSaMfd_mob_inv_mob hr hd
  right_inv y := by
    have h := nodeSaMfd_mob_inv_mob (p := t) (q := -q) (r := -r) (t := p) (neg_ne_zero.2 hr)
      (by rw [nodeSaMfd_hd']; exact hd) y
    simpa only [neg_neg] using h
  contMDiff_toFun y := (nodeSaMfd_mob_smooth hr hd y).1
  contMDiff_invFun y := (nodeSaMfd_mob_smooth (neg_ne_zero.2 hr)
    (by rw [nodeSaMfd_hd']; exact hd) y).1

lemma nodeSaMfd_mobD_apply (y : S2) : nodeSaMfd_mobD hr hd y = nodeSaMfd_mob p q r t y := rfl

end Mob

/-! ## 3. The maps of `GWMemoir.NodeSaSphere` -/

section Maps

variable {c : ℂ}

lemma nodeSaMfd_det_M (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) :
    (1 - Complex.I) * (-(1 - c) * Complex.I) - (-(1 - Complex.I) * c) * (1 - c) ≠ 0 := by
  have e : (1 - Complex.I) * (-(1 - c) * Complex.I) - (-(1 - Complex.I) * c) * (1 - c) =
      (1 - Complex.I) * (1 - c) * (c - Complex.I) := by ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero nodeSa_one_sub_I_ne (sub_ne_zero.2 (Ne.symm hc1)))
    (sub_ne_zero.2 hcI)

/-- **`M_c` is a Möbius map**: that of `(1 - i, -(1 - i)c, 1 - c, -(1 - c)i)`. -/
theorem nodeSaMfd_mob_eq (hc1 : c ≠ 1) :
    nodeSa_mob c = nodeSaMfd_mob (1 - Complex.I) (-(1 - Complex.I) * c) (1 - c)
      (-(1 - c) * Complex.I) := by
  have h1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
  funext y
  by_cases hy : y = -pt 2
  · rw [nodeSa_mob, if_pos hy, nodeSaMfd_mob, if_pos hy]
    rfl
  have hI : -(-(1 - c) * Complex.I) / (1 - c) = Complex.I := by field_simp
  rw [nodeSa_mob, if_neg hy, nodeSaMfd_mob, if_neg hy, hI]
  by_cases h1y : y = pt 1
  · rw [if_pos h1y, if_pos ((nodeSa_chi_eq_I_iff hy).2 h1y)]
  · rw [if_neg h1y, if_neg (fun h => h1y ((nodeSa_chi_eq_I_iff hy).1 h))]
    congr 1
    unfold nodeSa_M nodeSaMfd_F
    congr 1 <;> ring

/-- **`M_c` is a `j`-holomorphic diffeomorphism of `S²`** for `c ≠ 1, i`. -/
def nodeSaMfd_mobC (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  nodeSaMfd_mobD (sub_ne_zero.2 (Ne.symm hc1)) (nodeSaMfd_det_M hc1 hcI)

lemma nodeSaMfd_mobC_apply (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) (y : S2) :
    nodeSaMfd_mobC hc1 hcI y = nodeSa_mob c y := by
  rw [nodeSaMfd_mob_eq hc1]; rfl

theorem nodeSaMfd_mobC_holo (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSaMfd_mobC hc1 hcI) y).comp (jStdMap y) =
      (jStdMap (nodeSaMfd_mobC hc1 hcI y)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSaMfd_mobC hc1 hcI) y) :=
  (nodeSaMfd_mob_smooth (sub_ne_zero.2 (Ne.symm hc1)) (nodeSaMfd_det_M hc1 hcI) y).2

/-- **The identification on the second core is the Möbius map `z ↦ c/z`** away from `e₂`. -/
theorem nodeSaMfd_inv_eq {y : S2} (hy : y ≠ pt 2) :
    nodeSaMfd_mob 0 c 1 0 y = nodeU_chart.symm (c * sig y) := by
  by_cases hy' : y = -pt 2
  · subst hy'
    rw [nodeSaMfd_mob_neg, nodeSa_sig_neg_pt2]
    simp
  · have hz0 : nodeU_chart y ≠ 0 := fun h => hy ((nodeSa_chi_eq_zero_iff hy').1 h)
    rw [nodeSaMfd_mob_of hy' (by simpa using hz0), nodeSa_sig_eq_inv hy' hy]
    congr 1
    unfold nodeSaMfd_F
    rw [zero_mul, zero_add, one_mul, add_zero, div_eq_mul_inv]

lemma nodeSaMfd_det_inv (hc0 : c ≠ 0) : (0 : ℂ) * 0 - c * 1 ≠ 0 := by simpa using hc0

end Maps

end GWMemoir
