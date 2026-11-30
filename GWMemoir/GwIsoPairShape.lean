import GWMemoir.GwIsoOffTrans

/-!
# The shape `τ(a) - τ₀` near the glued torus `S_{a₀}`, as a smooth function of `a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.11 and
Theorem 3.13 (pp. 68–70), first component of the transition map between the uniformizer `Ψ`
at the self-node of `sphereNode` and the uniformizer `Ψ'` at the glued torus `S_{a₀}`,
`0 < |a₀| < 1/2` (`GWMemoir.GwIsoOffUnif`).

The torus `S_a` is `ℂ / (iℤ + τ(a)ℤ)`, `τ(a) = R(a) + 2 + iϑ(a)`, `ϑ(a) = -arg(a)/2π`
(`gwIsoT_P`).  The twist `ϑ` jumps by `1` across the negative real axis; the torus depends on
`ϑ` only modulo `1`.  Near `a₀ ≠ 0` we take the branch `θ(a) = ϑ(a₀) - arg(a/a₀)/2π` of `ϑ`
(`gwIsoPa_theta`), `C^∞` on the plane `V` slit along the ray opposite to `a₀` (`gwIsoPa_V`),
and the shape `τ̃(a) - τ₀ = (R(a) - R(a₀)) + i(θ(a) - θ(a₀))` (`gwIsoPa_shape`).

* **`gwIsoPa_shape_contDiffOn`**: `a ↦ τ̃(a) - τ₀` is `C^∞` on `V`, with value `0` at `a₀`;
  it agrees with `gwIsoO_shape` modulo `iℤ` (`gwIsoPa_shape_int`).
* `gwIsoPa_W`: the open neighbourhood `{a ∈ V : |a| < 1/2, |τ̃(a) - τ₀| < 1/4}` of `a₀`.
* **`gwIsoPa_shape_of_iso'`**: for `0 < |a| < 1/2`, an isomorphism `S_a ≅ (S_{a₀}, j(b))`
  with `|b| < 1/4` forces `a ∈ W` and `b = τ̃(a) - τ₀`.
* **`gwIsoPa_isoShape`**: for every `a ∈ V`, `0 < |a| < 1/2`, an isomorphism
  `φ_a : S_a ≅ (S_{a₀}, j(τ̃(a) - τ₀))`.  It is induced by the identity of `ℂ` on the lifts
  (`gwIsoPa_isoShape_pi`): the lattices `iℤ + τ(a)ℤ` and `iℤ + (τ₀ + τ̃(a) - τ₀)ℤ` agree, and the
  map of `S¹ × S¹` between the two parametrizations is the shear `(x, y) ↦ (x, y - m x)`
  (`gwIsoPa_torMap`, a diffeomorphism with derivative the identity in the charts).
* **`gwIsoPa_shape_isScSmooth`**: `(a, v) ↦ τ̃(a) - τ₀` is sc-smooth on `V ⊕ X` for every
  sc-Banach space `X`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. A smooth branch of the twist near `a₀ ≠ 0` -/

section Branch

/-- `R(a) = e^{1/|a|} - e` is `C^∞` at every `a ≠ 0`. -/
lemma gwIsoPa_contDiffAt_len {a : ℂ} (ha : a ≠ 0) : ContDiffAt ℝ ∞ glLength a := by
  change ContDiffAt ℝ ∞ (fun a : ℂ => Real.exp ‖a‖⁻¹ - Real.exp 1) a
  exact (Real.contDiff_exp.contDiffAt.comp a
    ((contDiffAt_norm ℝ ha).inv (norm_ne_zero_iff.2 ha))).sub contDiffAt_const

/-- `arg` is `C^∞` on the slit plane. -/
lemma gwIsoPa_contDiffAt_arg {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ Complex.arg z := by
  have e : Complex.arg = fun z => Complex.imCLM (Complex.log z) :=
    funext fun z => (Complex.log_im z).symm
  rw [e]
  exact Complex.imCLM.contDiff.contDiffAt.comp z ((Complex.contDiffAt_log hz).restrict_scalars ℝ)

/-- **The branch of the twist used near `a₀`**: `θ(a) = ϑ(a₀) - arg(a/a₀)/2π`. -/
def gwIsoPa_theta (a₀ a : ℂ) : ℝ := glTwist a₀ - Complex.arg (a / a₀) / (2 * Real.pi)

/-- The plane slit along the ray opposite to `a₀`, on which the branch is `C^∞`. -/
def gwIsoPa_V (a₀ : ℂ) : Set ℂ := {a | a / a₀ ∈ Complex.slitPlane}

lemma gwIsoPa_isOpen_V (a₀ : ℂ) : IsOpen (gwIsoPa_V a₀) :=
  Complex.isOpen_slitPlane.preimage (continuous_id.div_const a₀)

lemma gwIsoPa_mem_V {a₀ : ℂ} (h : a₀ ≠ 0) : a₀ ∈ gwIsoPa_V a₀ := by
  change a₀ / a₀ ∈ Complex.slitPlane
  rw [div_self h]
  exact Complex.one_mem_slitPlane

lemma gwIsoPa_ne_zero_of_mem {a₀ a : ℂ} (h : a ∈ gwIsoPa_V a₀) : a ≠ 0 := by
  rintro rfl
  change 0 / a₀ ∈ Complex.slitPlane at h
  rw [zero_div] at h
  exact Complex.zero_notMem_slitPlane h

/-- **The branch is `C^∞` on `V`.** -/
lemma gwIsoPa_theta_contDiffOn (a₀ : ℂ) : ContDiffOn ℝ ∞ (gwIsoPa_theta a₀) (gwIsoPa_V a₀) := by
  intro z hz
  have h2 : ContDiff ℝ ∞ fun a : ℂ => a / a₀ := contDiff_id.div_const a₀
  have h3 : ContDiffAt ℝ ∞ Complex.arg (z / a₀) := gwIsoPa_contDiffAt_arg hz
  have h1 : ContDiffAt ℝ ∞ (Complex.arg ∘ fun a : ℂ => a / a₀) z := h3.comp z h2.contDiffAt
  exact (contDiffAt_const.sub (h1.div_const _)).contDiffWithinAt

lemma gwIsoPa_theta_self {a₀ : ℂ} (h : a₀ ≠ 0) : gwIsoPa_theta a₀ a₀ = glTwist a₀ := by
  simp [gwIsoPa_theta, div_self h]

/-- **The branch is the twist up to integers.** -/
lemma gwIsoPa_theta_int {a₀ : ℂ} (ha0 : a₀ ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    ∃ j : ℤ, glTwist a = gwIsoPa_theta a₀ a + j := by
  have e := Complex.arg_div_coe_angle ha ha0
  rw [← Real.Angle.coe_sub, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at e
  obtain ⟨j, hj⟩ := e
  refine ⟨j, ?_⟩
  have hpi := Real.pi_pos
  simp only [glTwist, gwIsoPa_theta]
  field_simp
  linarith

end Branch

/-! ## 2. The shape -/

section Shape

/-- **The shape `τ̃(a) - τ₀`** near `a₀`: `(R(a) - R(a₀)) + i(θ(a) - θ(a₀))`, with the branch
`θ` of the twist that is `C^∞` near `a₀`. -/
def gwIsoPa_shape (a₀ a : ℂ) : ℂ :=
  ⟨glLength a - glLength a₀, gwIsoPa_theta a₀ a - gwIsoPa_theta a₀ a₀⟩

lemma gwIsoPa_shape_re (a₀ a : ℂ) : (gwIsoPa_shape a₀ a).re = glLength a - glLength a₀ := rfl

lemma gwIsoPa_shape_im (a₀ a : ℂ) :
    (gwIsoPa_shape a₀ a).im = gwIsoPa_theta a₀ a - gwIsoPa_theta a₀ a₀ := rfl

/-- At `a₀` the shape is `0`. -/
lemma gwIsoPa_shape_self (a₀ : ℂ) : gwIsoPa_shape a₀ a₀ = 0 := by
  apply Complex.ext <;> simp [gwIsoPa_shape]

lemma gwIsoPa_shape_eq (a₀ a : ℂ) :
    gwIsoPa_shape a₀ a = ((glLength a - glLength a₀ : ℝ) : ℂ) +
      ((gwIsoPa_theta a₀ a - gwIsoPa_theta a₀ a₀ : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [gwIsoPa_shape]

/-- **`a ↦ τ̃(a) - τ₀` is `C^∞` on `V`.** -/
theorem gwIsoPa_shape_contDiffOn (a₀ : ℂ) :
    ContDiffOn ℝ ∞ (gwIsoPa_shape a₀) (gwIsoPa_V a₀) := by
  have hL : ContDiffOn ℝ ∞ glLength (gwIsoPa_V a₀) := fun z hz =>
    (gwIsoPa_contDiffAt_len (gwIsoPa_ne_zero_of_mem hz)).contDiffWithinAt
  have h1 : ContDiffOn ℝ ∞ (fun a => ((glLength a - glLength a₀ : ℝ) : ℂ)) (gwIsoPa_V a₀) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hL.sub contDiffOn_const)
  have h2 : ContDiffOn ℝ ∞
      (fun a => ((gwIsoPa_theta a₀ a - gwIsoPa_theta a₀ a₀ : ℝ) : ℂ)) (gwIsoPa_V a₀) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((gwIsoPa_theta_contDiffOn a₀).sub contDiffOn_const)
  have e : gwIsoPa_shape a₀ = fun a => ((glLength a - glLength a₀ : ℝ) : ℂ) +
      ((gwIsoPa_theta a₀ a - gwIsoPa_theta a₀ a₀ : ℝ) : ℂ) * Complex.I :=
    funext (gwIsoPa_shape_eq a₀)
  rw [e]
  exact h1.add (h2.mul contDiffOn_const)

lemma gwIsoPa_shape_continuousOn (a₀ : ℂ) :
    ContinuousOn (gwIsoPa_shape a₀) (gwIsoPa_V a₀) :=
  (gwIsoPa_shape_contDiffOn a₀).continuousOn

/-- **The shape agrees with `gwIsoO_shape` modulo `iℤ`.** -/
lemma gwIsoPa_shape_int {a₀ a : ℂ} (ha0 : a₀ ≠ 0) (ha : a ≠ 0) :
    ∃ m : ℤ, gwIsoO_shape a₀ a = gwIsoPa_shape a₀ a + (m : ℂ) * Complex.I := by
  obtain ⟨j, hj⟩ := gwIsoPa_theta_int ha0 ha
  obtain ⟨j₀, hj₀⟩ := gwIsoPa_theta_int ha0 ha0
  refine ⟨j - j₀, Complex.ext ?_ ?_⟩
  · simp [gwIsoO_shape, gwIsoPa_shape]
  · change glTwist a - glTwist a₀ = _
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
      Complex.intCast_im, mul_zero, mul_one, add_zero, gwIsoPa_shape_im]
    rw [hj, hj₀]
    push_cast
    ring

/-- **The neighbourhood `W` of `a₀`**: `a ∈ V`, `|a| < 1/2`, `|τ̃(a) - τ₀| < 1/4`. -/
def gwIsoPa_W (a₀ : ℂ) : Set ℂ :=
  {a | a ∈ gwIsoPa_V a₀ ∧ ‖a‖ < 1 / 2 ∧ ‖gwIsoPa_shape a₀ a‖ < 1 / 4}

lemma gwIsoPa_isOpen_W (a₀ : ℂ) : IsOpen (gwIsoPa_W a₀) := by
  have h1 : IsOpen (gwIsoPa_V a₀ ∩ {a : ℂ | ‖a‖ < 1 / 2}) :=
    (gwIsoPa_isOpen_V a₀).inter (isOpen_lt continuous_norm continuous_const)
  have h2 := ((gwIsoPa_shape_continuousOn a₀).mono inter_subset_left).isOpen_inter_preimage h1
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1 / 4))
  convert h2 using 1
  ext a
  simp only [gwIsoPa_W, Set.mem_ofPred_eq, mem_inter_iff, mem_preimage, Metric.mem_ball,
    dist_zero_right]
  tauto

lemma gwIsoPa_mem_W {a₀ : ℂ} (h : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2) : a₀ ∈ gwIsoPa_W a₀ :=
  ⟨gwIsoPa_mem_V h, ha, by rw [gwIsoPa_shape_self, norm_zero]; norm_num⟩

lemma gwIsoPa_W_ne {a₀ a : ℂ} (h : a ∈ gwIsoPa_W a₀) : a ≠ 0 := gwIsoPa_ne_zero_of_mem h.1

/-- `W` is a neighbourhood of `a₀`. -/
lemma gwIsoPa_W_mem_nhds {a₀ : ℂ} (h : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2) : gwIsoPa_W a₀ ∈ 𝓝 a₀ :=
  (gwIsoPa_isOpen_W a₀).mem_nhds (gwIsoPa_mem_W h ha)

/-- **An isomorphism `S_a ≅ (S_{a₀}, j(b))`, `|b| < 1/4`, forces `a ∈ W` and
`b = τ̃(a) - τ₀`**, for every `0 < |a| < 1/2`: the twists agree modulo `ℤ`, and
`-arg(a/a₀)/2π ∈ [-1/2, 1/2)`, `|Im b| < 1/4`. -/
theorem gwIsoPa_shape_of_iso' {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2) {a : ℂ}
    (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) {b : ℂ} (hb : ‖b‖ < 1 / 4)
    (f : (gwIsoT_surf ha0' ha').Iso (gwIsoO_dom ha0 ha b)) :
    a ∈ gwIsoPa_W a₀ ∧ b = gwIsoPa_shape a₀ a := by
  obtain ⟨⟨hL, m, hm⟩, -⟩ := gwIsoO_shape_of_iso ha0 ha ha0' ha' hb f
  obtain ⟨j, hj⟩ := gwIsoPa_theta_int ha0 ha0'
  have hbi : |b.im| < 1 / 4 := (Complex.abs_im_le_norm b).trans_lt hb
  have hpi := Real.pi_pos
  set t := Complex.arg (a / a₀) / (2 * Real.pi) with ht
  have htl : -(1 / 2 : ℝ) < t := by
    rw [ht, lt_div_iff₀ (by positivity)]
    linarith [Complex.neg_pi_lt_arg (a / a₀)]
  have htu : t ≤ 1 / 2 := by
    rw [ht, div_le_iff₀ (by positivity)]
    linarith [Complex.arg_le_pi (a / a₀)]
  have key : -t = b.im + ((m - j : ℤ) : ℝ) := by
    have : gwIsoPa_theta a₀ a = glTwist a₀ - t := rfl
    push_cast
    linarith
  have hn : m - j = 0 := by
    have h1 : ((m - j : ℤ) : ℝ) < 1 := by
      have := (abs_lt.1 hbi).1
      linarith
    have h2 : (-1 : ℝ) < ((m - j : ℤ) : ℝ) := by
      have := (abs_lt.1 hbi).2
      linarith
    have h1' : m - j < 1 := by exact_mod_cast h1
    have h2' : -1 < m - j := by exact_mod_cast h2
    omega
  rw [hn, Int.cast_zero, add_zero] at key
  have hb' : b = gwIsoPa_shape a₀ a := by
    apply Complex.ext
    · rw [gwIsoPa_shape_re]
      linarith
    · rw [gwIsoPa_shape_im, gwIsoPa_theta_self ha0]
      change b.im = glTwist a₀ - t - glTwist a₀
      linarith
  refine ⟨⟨?_, ha', hb' ▸ hb⟩, hb'⟩
  have hdiv : a / a₀ ≠ 0 := div_ne_zero ha0' ha0
  refine Complex.mem_slitPlane_iff_arg.2 ⟨fun hπ => ?_, hdiv⟩
  have : t = 1 / 2 := by rw [ht, hπ]; field_simp
  have := (abs_lt.1 hbi).1
  linarith

/-- **For `a ∈ W`, an isomorphism `S_a ≅ (S_{a₀}, j(b))` with `|b| < 1/4` forces
`b = τ̃(a) - τ₀`.** -/
theorem gwIsoPa_shape_of_iso {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2) {a : ℂ}
    (hW : a ∈ gwIsoPa_W a₀) {b : ℂ} (hb : ‖b‖ < 1 / 4)
    (f : (gwIsoT_surf (gwIsoPa_W_ne hW) hW.2.1).Iso (gwIsoO_dom ha0 ha b)) :
    b = gwIsoPa_shape a₀ a :=
  (gwIsoPa_shape_of_iso' ha0 ha (gwIsoPa_W_ne hW) hW.2.1 hb f).2

end Shape

/-! ## 3. The shear between two parametrizations of the same torus -/

section Shear

/-- The shear `(x, y) ↦ (x, y - m x)` of `S¹ × S¹`. -/
def gwIsoPa_sh (m : ℤ) (x : UnitAddCircle × UnitAddCircle) : UnitAddCircle × UnitAddCircle :=
  (x.1, x.2 - m • x.1)

lemma gwIsoPa_sh_sh (m : ℤ) (x : UnitAddCircle × UnitAddCircle) :
    gwIsoPa_sh (-m) (gwIsoPa_sh m x) = x := by
  obtain ⟨x, y⟩ := x
  simp only [gwIsoPa_sh, neg_smul, sub_neg_eq_add, sub_add_cancel]

lemma gwIsoPa_continuous_sh (m : ℤ) : Continuous (gwIsoPa_sh m) :=
  continuous_fst.prodMk (continuous_snd.sub ((continuous_zsmul m).comp continuous_fst))

variable {P Q : GwIsoTP}

/-- **With the same `L` and `ϑ_Q = ϑ_P + m`, the shear maps `π_P` to `π_Q`**: the lattices
`iℤ + (L + iϑ_P)ℤ` and `iℤ + (L + iϑ_Q)ℤ` agree. -/
lemma gwIsoPa_sh_pi (hL : P.L = Q.L) {m : ℤ} (hϑ : Q.ϑ = P.ϑ + m) (ζ : ℂ) :
    (gwIsoPa_sh m (gwIsoT_pi P ζ) : GwIsoTor Q) = gwIsoT_pi Q ζ := by
  rw [gwIsoT_pi_apply, gwIsoT_pi_apply, hϑ, ← hL]
  change (((ζ.re / P.L : ℝ) : UnitAddCircle),
    ((ζ.im - P.ϑ * (ζ.re / P.L) : ℝ) : UnitAddCircle) - m • ((ζ.re / P.L : ℝ) : UnitAddCircle)) =
    (((ζ.re / P.L : ℝ) : UnitAddCircle),
      ((ζ.im - (P.ϑ + m) * (ζ.re / P.L) : ℝ) : UnitAddCircle))
  rw [← AddCircle.coe_zsmul, ← AddCircle.coe_sub, zsmul_eq_mul]
  congr 2
  ring

/-- The chart expression of a continuous map `f : T_P → T_Q` with `f ∘ π_P = π_Q` is a
translation. -/
lemma gwIsoPa_affine (x : GwIsoTor P) (y : GwIsoTor Q) (f : GwIsoTor P → GwIsoTor Q)
    (hf : ∀ ζ, f (gwIsoT_pi P ζ) = gwIsoT_pi Q ζ) :
    ∃ k : ℂ, ∀ w ∈ (gwIsoT_chart P x).target, f ((gwIsoT_chart P x).symm w) ∈
      (gwIsoT_chart Q y).source → gwIsoT_chart Q y (f ((gwIsoT_chart P x).symm w)) =
        gwIsoT_E (gwIsoT_E.symm w + k) := by
  by_cases hne : ∃ w₀ ∈ (gwIsoT_chart P x).target,
      f ((gwIsoT_chart P x).symm w₀) ∈ (gwIsoT_chart Q y).source
  · obtain ⟨w₀, hw₀, hs₀⟩ := hne
    refine ⟨gwIsoT_E.symm (gwIsoT_chart Q y (f ((gwIsoT_chart P x).symm w₀))) -
      gwIsoT_E.symm w₀, fun w hw hs => ?_⟩
    obtain ⟨k1, e1⟩ := gwIsoT_chart_spec Q y _ hs
    obtain ⟨k0, e0⟩ := gwIsoT_chart_spec Q y _ hs₀
    replace e1 := e1.trans (by rw [gwIsoT_chart_symm_apply, hf])
    replace e0 := e0.trans (by rw [gwIsoT_chart_symm_apply, hf])
    have h1 := (gwIsoT_chart_target P x w).1 hw
    have h0 := (gwIsoT_chart_target P x w₀).1 hw₀
    set ξ₁ := gwIsoT_E.symm (gwIsoT_chart Q y (f ((gwIsoT_chart P x).symm w)))
    set ξ₀ := gwIsoT_E.symm (gwIsoT_chart Q y (f ((gwIsoT_chart P x).symm w₀)))
    have key : ξ₁ - gwIsoT_E.symm w = ξ₀ - gwIsoT_E.symm w₀ := by
      refine gwIsoT_eq_of_close Q ?_ ?_
      · rw [map_sub, map_sub, e1, e0, sub_self, sub_self]
      · have hz := gwIsoT_close P h1 h0
        have hx := gwIsoT_close Q k1 k0
        have : ξ₁ - gwIsoT_E.symm w - (ξ₀ - gwIsoT_E.symm w₀) =
            (ξ₁ - ξ₀) - (gwIsoT_E.symm w - gwIsoT_E.symm w₀) := by ring
        rw [this]
        calc ‖(ξ₁ - ξ₀) - (gwIsoT_E.symm w - gwIsoT_E.symm w₀)‖ ≤
              ‖ξ₁ - ξ₀‖ + ‖gwIsoT_E.symm w - gwIsoT_E.symm w₀‖ := norm_sub_le _ _
          _ < 1 := by linarith
    have e2 : ξ₁ = gwIsoT_E.symm w + (ξ₀ - gwIsoT_E.symm w₀) := by
      rw [← key]
      ring
    rw [← e2]
    simp [ξ₁]
  · exact ⟨0, fun w hw hs => absurd ⟨w, hw, hs⟩ hne⟩

variable {f : GwIsoTor P → GwIsoTor Q}

lemma gwIsoPa_written_eventually (hc : Continuous f)
    (hf : ∀ ζ, f (gwIsoT_pi P ζ) = gwIsoT_pi Q ζ) (x : GwIsoTor P) :
    ∃ k : ℂ, writtenInExtChartAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) x f =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E2) x x)]
      fun w => gwIsoT_E (gwIsoT_E.symm w + k) := by
  obtain ⟨k, hk⟩ := gwIsoPa_affine x (f x) f hf
  refine ⟨k, ?_⟩
  rw [gwIsoT_extChart]
  have hx := gwIsoT_mem_chart_source P x
  have ht : gwIsoT_chart P x x ∈ (gwIsoT_chart P x).target := (gwIsoT_chart P x).map_source hx
  have hcont : ContinuousAt (fun w => f ((gwIsoT_chart P x).symm w)) (gwIsoT_chart P x x) :=
    hc.continuousAt.comp ((gwIsoT_chart P x).continuousAt_symm ht)
  have hsrc : (fun w => f ((gwIsoT_chart P x).symm w)) ⁻¹' (gwIsoT_chart Q (f x)).source ∈
      𝓝 (gwIsoT_chart P x x) := by
    refine hcont.preimage_mem_nhds ((gwIsoT_chart Q (f x)).open_source.mem_nhds ?_)
    rw [(gwIsoT_chart P x).left_inv hx]
    exact gwIsoT_mem_chart_source Q (f x)
  filter_upwards [(gwIsoT_chart P x).open_target.mem_nhds ht, hsrc] with w hw hs
  change extChartAt 𝓘(ℝ, E2) (f x) (f ((extChartAt 𝓘(ℝ, E2) x).symm w)) = _
  rw [gwIsoT_extChart, gwIsoT_extChart_symm]
  exact hk w hw hs

/-- **A continuous map with `f ∘ π_P = π_Q` is smooth.** -/
lemma gwIsoPa_contMDiff_of (hc : Continuous f) (hf : ∀ ζ, f (gwIsoT_pi P ζ) = gwIsoT_pi Q ζ) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨hc.continuousAt, ?_⟩
  obtain ⟨k, hk⟩ := gwIsoPa_written_eventually hc hf x
  simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hk
  have : (fun w => gwIsoT_E (gwIsoT_E.symm w + k)) = fun w => w + gwIsoT_E k := by
    funext w; rw [map_add, LinearIsometryEquiv.apply_symm_apply]
  rw [this]
  exact (contDiff_id.add contDiff_const).contDiffAt

/-- **Its derivative is the identity** in the charts. -/
lemma gwIsoPa_mfderiv_of (hc : Continuous f) (hf : ∀ ζ, f (gwIsoT_pi P ζ) = gwIsoT_pi Q ζ)
    (x : GwIsoTor P) : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f x = ContinuousLinearMap.id ℝ E2 := by
  have hmd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f x :=
    (gwIsoPa_contMDiff_of hc hf x).mdifferentiableAt (by simp)
  obtain ⟨k, hk⟩ := gwIsoPa_written_eventually hc hf x
  rw [hmd.mfderiv]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have hk' : writtenInExtChartAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) x f =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E2) x x)]
      fun w => gwIsoT_E (1 * gwIsoT_E.symm w + k) := by
    filter_upwards [hk] with w hw
    rw [hw, one_mul]
  rw [(gwIsoT_hasFDerivAt_affine hk').fderiv, gwIsoT_mulL_one]

/-- **The shear as a diffeomorphism `T_P → T_Q`** (same `L`, `ϑ_Q = ϑ_P + m`). -/
def gwIsoPa_torMap (hL : P.L = Q.L) (m : ℤ) (hϑ : Q.ϑ = P.ϑ + m) :
    Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (GwIsoTor P) (GwIsoTor Q) ∞ where
  toFun := gwIsoPa_sh m
  invFun := gwIsoPa_sh (-m)
  left_inv := gwIsoPa_sh_sh m
  right_inv x := by
    have := gwIsoPa_sh_sh (-m) x
    rwa [neg_neg] at this
  contMDiff_toFun := gwIsoPa_contMDiff_of (gwIsoPa_continuous_sh m) (gwIsoPa_sh_pi hL hϑ)
  contMDiff_invFun := gwIsoPa_contMDiff_of (gwIsoPa_continuous_sh (-m))
    (gwIsoPa_sh_pi hL.symm (by rw [hϑ]; push_cast; ring))

lemma gwIsoPa_torMap_apply (hL : P.L = Q.L) (m : ℤ) (hϑ : Q.ϑ = P.ϑ + m) (x : GwIsoTor P) :
    gwIsoPa_torMap hL m hϑ x = (gwIsoPa_sh m x : GwIsoTor Q) := rfl

lemma gwIsoPa_torMap_pi (hL : P.L = Q.L) (m : ℤ) (hϑ : Q.ϑ = P.ϑ + m) (ζ : ℂ) :
    gwIsoPa_torMap hL m hϑ (gwIsoT_pi P ζ) = gwIsoT_pi Q ζ :=
  gwIsoPa_sh_pi hL hϑ ζ

lemma gwIsoPa_torMap_zero (hL : P.L = Q.L) (m : ℤ) (hϑ : Q.ϑ = P.ϑ + m) :
    gwIsoPa_torMap hL m hϑ 0 = 0 := by
  change (((0 : UnitAddCircle), (0 : UnitAddCircle) - m • (0 : UnitAddCircle)) :
    UnitAddCircle × UnitAddCircle) = (0, 0)
  rw [smul_zero, sub_zero]

lemma gwIsoPa_torMap_mfderiv (hL : P.L = Q.L) (m : ℤ) (hϑ : Q.ϑ = P.ϑ + m) (x : GwIsoTor P) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoPa_torMap hL m hϑ) x = ContinuousLinearMap.id ℝ E2 :=
  gwIsoPa_mfderiv_of (gwIsoPa_continuous_sh m) (gwIsoPa_sh_pi hL hϑ) x

end Shear

/-! ## 4. The isomorphism `φ_a : S_a ≅ (S_{a₀}, j(τ̃(a) - τ₀))` -/

section Iso

variable {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2)

include ha0 ha in
/-- For `a ∈ V`, `0 < |a| < 1/2`, the torus parameters of `S_a` and of `(S_{a₀}, j(b))`,
`b = τ̃(a) - τ₀`, have the same `L` and twists differing by an integer. -/
lemma gwIsoPa_P_rel {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) :
    (gwIsoT_P a).L = (gwIsoO_P a₀ (gwIsoPa_shape a₀ a)).L ∧
      ∃ m : ℤ, (gwIsoO_P a₀ (gwIsoPa_shape a₀ a)).ϑ = (gwIsoT_P a).ϑ + m := by
  have h4 := four_lt_glLength ha0 ha
  have h4' := four_lt_glLength ha0' ha'
  refine ⟨?_, ?_⟩
  · change max (glLength a + 2) 1 =
      max ((gwIsoT_P a₀).L + (gwIsoPa_shape a₀ a).re) 1
    rw [gwIsoT_P_L ha0 ha, gwIsoPa_shape_re, max_eq_left (by linarith),
      max_eq_left (by linarith)]
    ring
  · obtain ⟨j, hj⟩ := gwIsoPa_theta_int ha0 ha0'
    obtain ⟨j₀, hj₀⟩ := gwIsoPa_theta_int ha0 ha0
    refine ⟨j₀ - j, ?_⟩
    change glTwist a₀ + (gwIsoPa_theta a₀ a - gwIsoPa_theta a₀ a₀) = glTwist a + _
    rw [hj, hj₀]
    push_cast
    ring

/-- The integer `m` with `ϑ_Q = ϑ(a) + m`. -/
def gwIsoPa_m {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) : ℤ :=
  (gwIsoPa_P_rel ha0 ha ha0' ha').2.choose

/-- The shear `T_{τ(a)} → T_{τ₀ + τ̃(a) - τ₀}`. -/
def gwIsoPa_torMapA {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) :
    Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (GwIsoTor (gwIsoT_P a))
      (GwIsoTor (gwIsoO_P a₀ (gwIsoPa_shape a₀ a))) ∞ :=
  gwIsoPa_torMap (gwIsoPa_P_rel ha0 ha ha0' ha').1 (gwIsoPa_m ha0 ha ha0' ha')
    (gwIsoPa_P_rel ha0 ha ha0' ha').2.choose_spec

lemma gwIsoPa_torMapA_mfderiv {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2)
    (y : GwIsoTor (gwIsoT_P a)) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoPa_torMapA ha0 ha ha0' ha') y =
      ContinuousLinearMap.id ℝ E2 :=
  gwIsoPa_torMap_mfderiv _ _ _ y

lemma gwIsoPa_torMapA_pi {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (ζ : ℂ) :
    gwIsoPa_torMapA ha0 ha ha0' ha' (gwIsoT_pi (gwIsoT_P a) ζ) =
      gwIsoT_pi (gwIsoO_P a₀ (gwIsoPa_shape a₀ a)) ζ :=
  gwIsoPa_torMap_pi _ _ _ ζ

lemma gwIsoPa_torMapA_zero {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) :
    gwIsoPa_torMapA ha0 ha ha0' ha' 0 = 0 :=
  gwIsoPa_torMap_zero _ _ _

/-- `φ_a` as a diffeomorphism `S_a → (S_{a₀}, j(τ̃(a) - τ₀))`. -/
def gwIsoPa_shapeDiffeo {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) :
    Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (GwIsoTT (gwIsoT_e ha0' ha'))
      (GwIsoTT (gwIsoO_e ha0 ha (gwIsoO_P a₀ (gwIsoPa_shape a₀ a)))) ∞ :=
  (gwIsoTT_diffeo (gwIsoT_e ha0' ha')).trans ((gwIsoPa_torMapA ha0 ha ha0' ha').trans
    (gwIsoTT_diffeo (gwIsoO_e ha0 ha (gwIsoO_P a₀ (gwIsoPa_shape a₀ a)))).symm)

lemma gwIsoPa_shapeDiffeo_mfderiv {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2)
    (x : GwIsoTT (gwIsoT_e ha0' ha')) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoPa_shapeDiffeo ha0 ha ha0' ha') x =
      ContinuousLinearMap.id ℝ E2 := by
  have hd : ∀ {M N : Type} [TopologicalSpace M] [ChartedSpace E2 M]
      [IsManifold 𝓘(ℝ, E2) ∞ M] [TopologicalSpace N] [ChartedSpace E2 N]
      [IsManifold 𝓘(ℝ, E2) ∞ N] (d : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M N ∞) (y : M),
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) d y :=
    fun d y => (d.contMDiff y).mdifferentiableAt (by simp)
  rw [gwIsoPa_shapeDiffeo, Diffeomorph.coe_trans, Diffeomorph.coe_trans,
    mfderiv_comp x ((hd _ _).comp _ (hd _ _)) (hd _ _), mfderiv_comp _ (hd _ _) (hd _ _),
    gwIsoTT_mfderiv, gwIsoTT_mfderiv_symm, gwIsoPa_torMapA_mfderiv]
  rfl

lemma gwIsoPa_shapeDiffeo_holo {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2)
    (x : GwIsoTT (gwIsoT_e ha0' ha')) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoPa_shapeDiffeo ha0 ha ha0' ha') x).comp
        ((gwIsoTT_j (gwIsoT_e ha0' ha')).J x) =
      ((gwIsoTT_j (gwIsoO_e ha0 ha (gwIsoO_P a₀ (gwIsoPa_shape a₀ a)))).J
          (gwIsoPa_shapeDiffeo ha0 ha ha0' ha' x)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoPa_shapeDiffeo ha0 ha ha0' ha') x) := by
  rw [gwIsoPa_shapeDiffeo_mfderiv, gwIsoTT_j_apply, gwIsoTT_j_apply]
  rfl

/-- **The isomorphism `φ_a : S_a ≅ (S_{a₀}, j(τ̃(a) - τ₀))`**, for `a ∈ V`, `0 < |a| < 1/2`:
induced by the identity of `ℂ` on the lifts of `T_{τ(a)}`. -/
def gwIsoPa_isoShape {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) :
    (gwIsoT_surf ha0' ha').Iso (gwIsoO_dom ha0 ha (gwIsoPa_shape a₀ a)) where
  φ := gwIsoPa_shapeDiffeo ha0 ha ha0' ha'
  holo := gwIsoPa_shapeDiffeo_holo ha0 ha ha0' ha'
  marked _ := by
    change (gwIsoO_e ha0 ha (gwIsoO_P a₀ (gwIsoPa_shape a₀ a))).symm
      (gwIsoPa_torMapA ha0 ha ha0' ha' (gwIsoT_e ha0' ha' (gwIsoT_mark a))) = gwIsoT_mark a₀
    rw [Equiv.symm_apply_eq]
    change gwIsoPa_torMapA ha0 ha ha0' ha' (gwIsoT_Phi a (gwIsoT_mark a)) =
      gwIsoT_Phi a₀ (gwIsoT_mark a₀)
    rw [gwIsoT_Phi_mark, gwIsoT_Phi_mark]
    exact gwIsoPa_torMapA_zero ha0 ha ha0' ha'
  nodes := by
    change Sym2.map _ '' (∅ : Set (Sym2 (gwIsoT_Sa a))) = ∅
    exact image_empty _

/-- **On the lifts, `φ_a` is the identity of `ℂ`**: if `Φ_a(x) = π_{τ(a)}(ζ)` then
`Φ_{a₀}(φ_a x) = π_{τ₀ + b}(ζ)`, `b = τ̃(a) - τ₀`. -/
lemma gwIsoPa_isoShape_pi {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (x : gwIsoT_Sa a)
    {ζ : ℂ} (hζ : gwIsoT_e ha0' ha' x = gwIsoT_pi (gwIsoT_P a) ζ) :
    gwIsoO_e ha0 ha (gwIsoO_P a₀ (gwIsoPa_shape a₀ a))
        ((gwIsoPa_isoShape ha0 ha ha0' ha').φ x) =
      gwIsoT_pi (gwIsoO_P a₀ (gwIsoPa_shape a₀ a)) ζ := by
  change gwIsoO_e ha0 ha (gwIsoO_P a₀ (gwIsoPa_shape a₀ a))
    ((gwIsoO_e ha0 ha (gwIsoO_P a₀ (gwIsoPa_shape a₀ a))).symm
      (gwIsoPa_torMapA ha0 ha ha0' ha' (gwIsoT_e ha0' ha' x))) = _
  rw [Equiv.apply_symm_apply, hζ]
  exact gwIsoPa_torMapA_pi ha0 ha ha0' ha' ζ

end Iso

/-! ## 5. The first component of the transition map is sc-smooth -/

section Sc

/-- **`(a, v) ↦ τ̃(a) - τ₀` is sc-smooth on `V ⊕ X`** for every sc-Banach space `X`. -/
theorem gwIsoPa_shape_isScSmooth (a₀ : ℂ) (X : ScBanach) :
    IsScSmooth (F := ScBanach.const ℂ) {p : ((ScBanach.const ℂ).prod X) 0 | p.1 ∈ gwIsoPa_V a₀}
      (fun p => (gwIsoPa_shape a₀ p.1 : (ScBanach.const ℂ) 0)) := by
  have hUo : IsOpen {p : ((ScBanach.const ℂ).prod X) 0 | p.1 ∈ gwIsoPa_V a₀} :=
    (gwIsoPa_isOpen_V a₀).preimage continuous_fst
  have hU : IsScDomain ((ScBanach.const ℂ).prod X) {p | p.1 ∈ gwIsoPa_V a₀} := by
    have := (isScDomain_univ ((ScBanach.const ℂ).prod X)).inter_isOpen hUo
    rwa [univ_inter] at this
  refine IsScSmooth.of_contDiffOn_finiteDimensional hU ?_
  have hfst : ContDiff ℝ ∞ fun p : ((ScBanach.const ℂ).prod X) 0 => (p.1 : ℂ) :=
    (ContinuousLinearMap.fst ℝ ℂ (X 0)).contDiff
  exact (gwIsoPa_shape_contDiffOn a₀).comp hfst.contDiffOn fun p hp => hp

end Sc

end GWMemoir
