import Mathlib

/-!
# The affine data of a pair of pants in the plane

The pair of pants is `ℂ ∖ {0, 1}` with the closed form `dζ = (1/2π)(1/z + 1/(z - 1)) dz`, `ζ = a + it`. For a hyperbolic matrix with the eigenvalues `e^{±μ}` this file contains, for one
eigendirection, the functions from which a map with the affine monodromy `X ↦ B X` around `0` and `X ↦ B (X - v) + v` around `1` is composed; compare the curves in mapping tori in Fish–Hofer,
*Lectures on Polyfolds and Symplectic Field Theory*, §1.1, and Eliashberg–Givental–Hofer, §1.5. Everything is multiplied with `e^{-μt}`, and then it has one value.

* `dt`: the form `dt = Im dζ`; `tD`: the branch of `t` on the plane without `(-∞, 0]` and `[1, ∞)`; `ef μ = e^{-μt}`.
* `ff μ`: the form `e^{-μt} dX` of the base map `X`, smooth with compact support, `0` near `0` and `1` (`contDiff_ff`, `ff_eq_zero`); `ff_closed`: `d(ff) + μ dt ∧ ff = 0`.
* **`integral_wedge_ff`**: `∫ ff μ ∧ ff (-μ) = -(e^μ - 1)/(e^μ + 1)`.
* **`eq_zero_of_flat`**: if `dp + μ p dt + r · ff μ = 0` and `p → 0` at `0` and at `1`, then `r = 0` and `p = 0`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace SFT.Pants

lemma fderiv_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F} {c : F} {z : ℂ} (h : ∀ᶠ w in 𝓝 z, f w = c) : fderiv ℝ f z = 0 := by
  have h1 : f =ᶠ[𝓝 z] fun _ => c := h
  rw [h1.fderiv_eq]; exact fderiv_const_apply _

/-! ## 1. The form `dt` -/

/-- `dζ = g dz`. -/
def gz (z : ℂ) : ℂ := (z⁻¹ + (z - 1)⁻¹) / (2 * Real.pi)

/-- `c ↦ Im (c v)` as a linear map. -/
def imMul (c : ℂ) : ℂ →L[ℝ] ℝ := Complex.imCLM ∘L (ContinuousLinearMap.mul ℝ ℂ c)

lemma imMul_apply (c v : ℂ) : imMul c v = (c * v).im := rfl

/-- The form `dt`. -/
def dt (z : ℂ) : ℂ →L[ℝ] ℝ := imMul (gz z)

lemma dt_apply (z v : ℂ) : dt z v = (gz z * v).im := rfl

lemma contDiffAt_gz {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : ContDiffAt ℝ ∞ gz z :=
  ((contDiffAt_id.inv h0).add ((contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.2 h1))).div_const _

lemma contDiffAt_dt {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : ContDiffAt ℝ ∞ dt z :=
  contDiffAt_const.clm_comp ((ContinuousLinearMap.mul ℝ ℂ).contDiff.contDiffAt.comp z (contDiffAt_gz h0 h1))

/-- The imaginary part of a primitive of `2π dζ`. -/
lemma hasFDerivAt_im {L : ℂ → ℂ} {z : ℂ} (h : HasDerivAt L (z⁻¹ + (z - 1)⁻¹) z) (c : ℝ) : HasFDerivAt (fun w => (L w).im / (2 * Real.pi) + c) (dt z) z := by
  have h1 := ((Complex.imCLM.hasFDerivAt.comp z (h.hasFDerivAt.restrictScalars ℝ)).mul_const ((2 * Real.pi)⁻¹)).add_const c
  refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w => by simp [div_eq_mul_inv])
  ext v
  all_goals
    simp [dt, imMul, gz, div_eq_mul_inv]
    ring

/-! ## 2. The branches of `t` -/

/-- **The branch of `t`** on the plane without the rays `(-∞, 0]` and `[1, ∞)`. -/
def tD (z : ℂ) : ℝ := (Complex.arg z + Complex.arg (1 - z)) / (2 * Real.pi)

/-- The plane without the two rays. -/
def slit : Set ℂ := {z | z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane}

lemma isOpen_slit : IsOpen slit := Complex.isOpen_slitPlane.inter (Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id))

lemma mem_slit {z : ℂ} : z ∈ slit ↔ z.im ≠ 0 ∨ (0 < z.re ∧ z.re < 1) := by
  simp only [slit, mem_ofPred_eq, Complex.mem_slitPlane_iff, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub, sub_pos, ne_eq, neg_eq_zero]
  tauto

/-- **Local branches of `t`.** -/
def IsBranch (τ : ℂ → ℝ) (z : ℂ) : Prop := ContDiffAt ℝ ∞ τ z ∧ ∀ᶠ w in 𝓝 z, HasFDerivAt τ (dt w) w

lemma isBranch_im {L : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (h : ∀ z ∈ U, HasDerivAt L (z⁻¹ + (z - 1)⁻¹) z) (c : ℝ) {z : ℂ} (hz : z ∈ U) :
    IsBranch (fun w => (L w).im / (2 * Real.pi) + c) z := by
  have h1 : DifferentiableOn ℂ L U := fun w hw => (h w hw).differentiableAt.differentiableWithinAt
  have h2 : ContDiffAt ℝ ∞ L z := ((h1.contDiffOn hU).contDiffAt (hU.mem_nhds hz)).restrict_scalars ℝ
  exact ⟨((Complex.imCLM.contDiff.contDiffAt.comp z h2).div_const _).add contDiffAt_const, (hU.eventually_mem hz).mono fun w hw => hasFDerivAt_im (h w hw) c⟩

lemma isBranch_tD {z : ℂ} (hz : z ∈ slit) : IsBranch tD z := by
  have h := isBranch_im (L := fun w => Complex.log w + Complex.log (1 - w)) isOpen_slit (fun w hw => by
    have h1 := (Complex.hasDerivAt_log hw.1).add (((hasDerivAt_id w).const_sub 1).clog hw.2)
    refine h1.congr_deriv ?_
    have : (w - 1)⁻¹ = -(1 - w)⁻¹ := by rw [← neg_sub, inv_neg]
    rw [this]; simp [div_eq_mul_inv]) 0 hz
  have e : (fun w => (Complex.log w + Complex.log (1 - w)).im / (2 * Real.pi) + 0) = tD := by
    funext w; simp [tD, Complex.add_im, Complex.log_im]
  rwa [e] at h

/-- The branch near the ray `(-∞, 0)`. -/
def t0 (z : ℂ) : ℝ := (Complex.arg (-z) + Complex.arg (1 - z)) / (2 * Real.pi) + 1 / 2

/-- The branch near the ray `(1, ∞)`. -/
def t1 (z : ℂ) : ℝ := (Complex.arg z + Complex.arg (z - 1)) / (2 * Real.pi) - 1 / 2

lemma isBranch_t0 {z : ℂ} (hz : z.re < 0) : IsBranch t0 z := by
  have h := isBranch_im (L := fun w => Complex.log (-w) + Complex.log (1 - w)) (U := {w | w.re < 0}) (isOpen_lt Complex.continuous_re continuous_const) (fun w hw => by
    have hw' : w.re < 0 := hw
    have e1 : -w ∈ Complex.slitPlane := Or.inl (by simpa using hw')
    have e2 : 1 - w ∈ Complex.slitPlane := Or.inl (by simp; linarith)
    have h1 := (((hasDerivAt_id w).neg).clog e1).add (((hasDerivAt_id w).const_sub 1).clog e2)
    refine h1.congr_deriv ?_
    have : (w - 1)⁻¹ = -(1 - w)⁻¹ := by rw [← neg_sub, inv_neg]
    rw [this]; simp [div_eq_mul_inv, inv_neg]) (1 / 2) hz
  have e : (fun w => (Complex.log (-w) + Complex.log (1 - w)).im / (2 * Real.pi) + 1 / 2) = t0 := by
    funext w; simp [t0, Complex.add_im, Complex.log_im]
  rwa [e] at h

lemma isBranch_t1 {z : ℂ} (hz : 1 < z.re) : IsBranch t1 z := by
  have h := isBranch_im (L := fun w => Complex.log w + Complex.log (w - 1)) (U := {w | 1 < w.re}) (isOpen_lt continuous_const Complex.continuous_re) (fun w hw => by
    have hw' : 1 < w.re := hw
    have e1 : w ∈ Complex.slitPlane := Or.inl (by linarith)
    have e2 : w - 1 ∈ Complex.slitPlane := Or.inl (by simpa using hw')
    have h1 := (Complex.hasDerivAt_log e1).add (((hasDerivAt_id w).sub_const 1).clog e2)
    refine h1.congr_deriv ?_
    simp [div_eq_mul_inv]) (-(1 / 2)) hz
  have e : (fun w => (Complex.log w + Complex.log (w - 1)).im / (2 * Real.pi) + -(1 / 2)) = t1 := by
    funext w; simp [t1, Complex.add_im, Complex.log_im, sub_eq_add_neg]
  rwa [e] at h

/-- `1` above the real line and on the left part of it, `0` else. -/
def up (z : ℂ) : ℝ := open Classical in if 0 < z.im ∨ (z.im = 0 ∧ z.re < 1 / 2) then 1 else 0

lemma tD_eq_t0 {z : ℂ} (hz : z.re < 0) : tD z = t0 z + up z - 1 := by
  have hπ := Real.pi_pos
  by_cases h : 0 < z.im ∨ (z.im = 0 ∧ z.re < 0)
  · have h1 : up z = 1 := if_pos (h.imp id fun h => ⟨h.1, by linarith [h.2]⟩)
    rw [h1, tD, t0, Complex.arg_neg_eq_arg_sub_pi_iff.2 h]; field_simp; ring
  · have h2 : z.im < 0 := by
      push Not at h
      rcases h.1.lt_or_eq with h3 | h3
      · exact h3
      · exact absurd (h.2 h3) (not_le.2 hz)
    have h1 : up z = 0 := if_neg (by rintro (h3 | h3); exacts [by linarith, by linarith [h3.1]])
    rw [h1, tD, t0, Complex.arg_neg_eq_arg_add_pi_of_im_neg h2]; field_simp; ring

lemma tD_eq_t1 {z : ℂ} (hz : 1 < z.re) : tD z = t1 z + 1 - up z := by
  have hπ := Real.pi_pos
  have e : (1 : ℂ) - z = -(z - 1) := by ring
  by_cases h : 0 < z.im
  · have h1 : up z = 1 := if_pos (Or.inl h)
    rw [h1, tD, t1, e, Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simpa using h)]; field_simp; ring
  · have h1 : up z = 0 := if_neg (by rintro (h3 | h3); exacts [h h3, by linarith [h3.2]])
    have h2 : (z - 1).im < 0 ∨ (z - 1).im = 0 ∧ 0 < (z - 1).re := by
      rcases (not_lt.1 h).lt_or_eq with h3 | h3
      · exact Or.inl (by simpa using h3)
      · exact Or.inr ⟨by simpa using h3, by simpa using hz⟩
    rw [h1, tD, t1, e, Complex.arg_neg_eq_arg_add_pi_iff.2 h2]; field_simp; ring

/-! ## 3. The base map -/

/-- The function of `x` which goes from `0` to `1` between `1/3` and `2/3`. -/
def bx (z : ℂ) : ℝ := Real.smoothTransition (3 * z.re - 1)

/-- `0` for `|x| ≤ 2` and `1` for `x² ≥ 5`. -/
def kk (x : ℝ) : ℝ := Real.smoothTransition (x ^ 2 - 4)

/-- `0` near the square `|x|, |y| ≤ 2`, and `1` far away. -/
def ch (z : ℂ) : ℝ := 1 - (1 - kk z.re) * (1 - kk z.im)

lemma contDiff_kk : ContDiff ℝ ∞ kk := Real.smoothTransition.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const)
lemma contDiff_bx : ContDiff ℝ ∞ bx := Real.smoothTransition.contDiff.comp ((contDiff_const.mul Complex.reCLM.contDiff).sub contDiff_const)
lemma contDiff_ch : ContDiff ℝ ∞ ch :=
  contDiff_const.sub ((contDiff_const.sub (contDiff_kk.comp Complex.reCLM.contDiff)).mul (contDiff_const.sub (contDiff_kk.comp Complex.imCLM.contDiff)))

lemma kk_zero {x : ℝ} (h : |x| ≤ 2) : kk x = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x, abs_nonneg x])
lemma kk_one {x : ℝ} (h : 5 ≤ x ^ 2) : kk x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
lemma ch_zero {z : ℂ} (h1 : |z.re| ≤ 2) (h2 : |z.im| ≤ 2) : ch z = 0 := by rw [ch, kk_zero h1, kk_zero h2]; ring
lemma ch_one {z : ℂ} (h : 5 ≤ z.re ^ 2 ∨ 5 ≤ z.im ^ 2) : ch z = 1 := by
  rcases h with h | h <;> rw [ch, kk_one h] <;> ring
lemma bx_zero {z : ℂ} (h : z.re ≤ 1 / 3) : bx z = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
lemma bx_one {z : ℂ} (h : 2 / 3 ≤ z.re) : bx z = 1 := Real.smoothTransition.one_of_one_le (by linarith)

/-- `e^{-μt}`. -/
def ef (μ : ℝ) (z : ℂ) : ℝ := Real.exp (-μ * tD z)

/-- `e^{-μt}(P - β)`, `P` the values at `∞` in the two half planes. -/
def mf (μ : ℝ) (z : ℂ) : ℝ := ef μ z * (Real.exp (μ * up z) / (1 + Real.exp μ) - bx z)

/-- `χ e^{-μt}(P - β)`. -/
def nf (μ : ℝ) (z : ℂ) : ℝ := ch z * mf μ z

/-- The derivative of `β`. -/
def db (z : ℂ) : ℂ →L[ℝ] ℝ := fderiv ℝ bx z

lemma db_zero {z : ℂ} (h : z.re < 1 / 3 ∨ 2 / 3 < z.re) : ∀ᶠ w in 𝓝 z, db w = 0 := by
  rcases h with h | h
  · filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds h] with w hw
    have : bx =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hw] with y hy using bx_zero (le_of_lt hy)
    rw [db, this.fderiv_eq]; exact fderiv_const_apply _
  · filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h] with w hw
    have : bx =ᶠ[𝓝 w] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw] with y hy using bx_one (le_of_lt hy)
    rw [db, this.fderiv_eq]; exact fderiv_const_apply _

/-- **The form of the function of the base map**: near every point off `[0, 1]` it is `e^{-μτ}(c - β)`, `τ` a branch of `t`, and `e^{-μt} dβ = e^{-μτ} dβ`. -/
lemma exists_local (μ : ℝ) {z : ℂ} (hz : z.im ≠ 0 ∨ z.re < 0 ∨ 1 < z.re) :
    ∃ (τ : ℂ → ℝ) (c : ℝ), IsBranch τ z ∧ ∀ᶠ w in 𝓝 z, mf μ w = Real.exp (-μ * τ w) * (c - bx w) ∧ ef μ w • db w = Real.exp (-μ * τ w) • db w := by
  have hb : 0 < 1 + Real.exp μ := by positivity
  rcases hz with h | h | h
  · refine ⟨tD, Real.exp (μ * up z) / (1 + Real.exp μ), isBranch_tD (mem_slit.2 (Or.inl h)), ?_⟩
    have h1 : ∀ᶠ w in 𝓝 z, up w = up z := by
      rcases lt_or_gt_of_ne h with h | h
      · filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h] with w hw
        have hw' : w.im < 0 := hw
        rw [up, up, if_neg (by rintro (h3 | h3); exacts [by linarith, by linarith [h3.1]]), if_neg (by rintro (h3 | h3); exacts [by linarith, by linarith [h3.1]])]
      · filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h] with w hw
        rw [up, up, if_pos (Or.inl hw), if_pos (Or.inl h)]
    filter_upwards [h1] with w hw
    exact ⟨by rw [mf, ef, hw], rfl⟩
  · refine ⟨t0, Real.exp μ / (1 + Real.exp μ), isBranch_t0 h, ?_⟩
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds h, db_zero (Or.inl (by linarith : z.re < 1 / 3))] with w hw hd
    have hw' : w.re < 0 := hw
    refine ⟨?_, by rw [hd, smul_zero, smul_zero]⟩
    rw [mf, ef, tD_eq_t0 hw, bx_zero (by linarith), sub_zero, sub_zero, mul_div_assoc', mul_div_assoc', ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  · refine ⟨t1, Real.exp μ / (1 + Real.exp μ), isBranch_t1 h, ?_⟩
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h, db_zero (Or.inr (by linarith : 2 / 3 < z.re))] with w hw hd
    have hw' : 1 < w.re := hw
    refine ⟨?_, by rw [hd, smul_zero, smul_zero]⟩
    have e1 : ∀ x : ℝ, x / (1 + Real.exp μ) - 1 = (x - 1 - Real.exp μ) / (1 + Real.exp μ) := fun x => by field_simp; ring
    rw [mf, ef, tD_eq_t1 hw, bx_one (by linarith), e1, e1]
    have e2 : Real.exp (-μ * (t1 w + 1 - up w)) = Real.exp (-μ * t1 w) * Real.exp (-μ * (1 - up w)) := by rw [← Real.exp_add]; congr 1; ring
    rw [e2, mul_assoc]
    congr 1
    rw [mul_div_assoc']
    congr 1
    have e3 : up w = 1 ∨ up w = 0 := by unfold up; split_ifs <;> simp
    rcases e3 with e3 | e3 <;> rw [e3]
    · simp
    · have e4 : Real.exp (-μ * (1 - 0)) * Real.exp μ = 1 := by rw [← Real.exp_add]; simp
      simp only [mul_zero, Real.exp_zero]
      linear_combination -e4

/-- `mf` is smooth off `[0, 1]`, with `d(mf) = -μ mf dt - e^{-μt} dβ`. -/
lemma hasFDerivAt_mf (μ : ℝ) {z : ℂ} (hz : z.im ≠ 0 ∨ z.re < 0 ∨ 1 < z.re) :
    ContDiffAt ℝ ∞ (mf μ) z ∧ ∀ᶠ w in 𝓝 z, HasFDerivAt (mf μ) (-(μ * mf μ w) • dt w - ef μ w • db w) w := by
  obtain ⟨τ, c, ⟨h1, h2⟩, h3⟩ := exists_local μ hz
  have h4 : mf μ =ᶠ[𝓝 z] fun w => Real.exp (-μ * τ w) * (c - bx w) := h3.mono fun w hw => hw.1
  refine ⟨((Real.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul h1)).mul (contDiffAt_const.sub contDiff_bx.contDiffAt)).congr_of_eventuallyEq h4, ?_⟩
  filter_upwards [h2, h3, h4.eventually_nhds] with w hw hw3 hw4
  have h5 := ((hw.const_mul (-μ)).exp).mul ((contDiff_bx.differentiable (by simp) w).hasFDerivAt.const_sub c)
  refine (h5.congr_of_eventuallyEq hw4).congr_fderiv ?_
  rw [hw3.1, hw3.2]
  ext v
  simp only [db, _root_.add_apply, _root_.smul_apply, _root_.neg_apply, _root_.sub_apply, smul_eq_mul]
  ring

/-- Near `[0, 1]` the function `χ` vanishes. -/
lemma ch_near {z : ℂ} (hz : ¬(z.im ≠ 0 ∨ z.re < 0 ∨ 1 < z.re)) : ∀ᶠ w in 𝓝 z, ch w = 0 := by
  push Not at hz
  have h1 : ∀ᶠ w : ℂ in 𝓝 z, |w.re| < 2 := by
    refine (Complex.continuous_re.abs.continuousAt (x := z)).eventually_lt continuousAt_const ?_
    rw [abs_lt]; constructor <;> linarith [hz.2.1, hz.2.2]
  have h2 : ∀ᶠ w : ℂ in 𝓝 z, |w.im| < 2 := by
    refine (Complex.continuous_im.abs.continuousAt (x := z)).eventually_lt continuousAt_const ?_
    rw [hz.1]; norm_num
  filter_upwards [h1, h2] with w a b using ch_zero a.le b.le

lemma contDiff_nf (μ : ℝ) : ContDiff ℝ ∞ (nf μ) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z.im ≠ 0 ∨ z.re < 0 ∨ 1 < z.re
  · exact contDiff_ch.contDiffAt.mul (hasFDerivAt_mf μ hz).1
  · exact contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ((ch_near hz).mono fun w hw => by rw [nf, hw, zero_mul])

/-! ## 4. The form of the base map -/

/-- **The form `e^{-μt} dX`** of the base map `X = χ P + (1 - χ) β` in one eigendirection. -/
def ff (μ : ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ := mf μ z • fderiv ℝ ch z + ((1 - ch z) * ef μ z) • db z

/-- `ff = d(nf) + μ nf dt + e^{-μt} dβ`. -/
lemma hasFDerivAt_nf (μ : ℝ) (z : ℂ) : HasFDerivAt (nf μ) (ff μ z - (μ * nf μ z) • dt z - ef μ z • db z) z := by
  by_cases hz : z.im ≠ 0 ∨ z.re < 0 ∨ 1 < z.re
  · have h := (contDiff_ch.differentiable (by simp) z).hasFDerivAt.mul (hasFDerivAt_mf μ hz).2.self_of_nhds
    refine h.congr_fderiv ?_
    ext v
    simp only [ff, nf, _root_.add_apply, _root_.smul_apply, _root_.sub_apply, smul_eq_mul]
    ring
  · have h := ch_near hz
    have h1 : nf μ =ᶠ[𝓝 z] fun _ => 0 := h.mono fun w hw => by rw [nf, hw, zero_mul]
    have h2 : fderiv ℝ ch z = 0 := fderiv_zero h
    refine ((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq h1).congr_fderiv ?_
    rw [ff, nf, h.self_of_nhds, h2]
    ext v; simp

/-- `e^{-μt} dβ` is smooth. -/
lemma contDiff_ef_db (μ : ℝ) : ContDiff ℝ ∞ fun z => ef μ z • db z := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ slit
  · have h1 : ContDiffAt ℝ ∞ (ef μ) z := Real.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul (isBranch_tD hz).1)
    exact h1.smul (contDiff_bx.fderiv_right (m := ∞) (by simp)).contDiffAt
  · rw [mem_slit] at hz
    push Not at hz
    refine (contDiffAt_const (c := (0 : ℂ →L[ℝ] ℝ))).congr_of_eventuallyEq ((db_zero ?_).mono fun w hw => by beta_reduce; rw [hw, smul_zero])
    by_contra h
    push Not at h
    linarith [hz.2 (by linarith)]

/-- Near `0` and `1` everything vanishes. -/
lemma near_punct {z : ℂ} (hz : z = 0 ∨ z = 1) : ∀ᶠ w in 𝓝 z, ch w = 0 ∧ db w = 0 := by
  refine (ch_near ?_).and (db_zero ?_) <;> rcases hz with rfl | rfl <;> norm_num

lemma ff_near {z : ℂ} (hz : z = 0 ∨ z = 1) (μ : ℝ) : ∀ᶠ w in 𝓝 z, ff μ w = 0 := by
  filter_upwards [near_punct hz, (near_punct hz).eventually_nhds] with w h1 h2
  have h3 : fderiv ℝ ch w = 0 := fderiv_zero (h2.mono fun y hy => hy.1)
  rw [ff, h3, h1.2, smul_zero, smul_zero, add_zero]

lemma contDiffAt_nf_dt (μ : ℝ) (z : ℂ) : ContDiffAt ℝ ∞ (fun z => (μ * nf μ z) • dt z) z := by
  by_cases hz : z = 0 ∨ z = 1
  · exact (contDiffAt_const (c := (0 : ℂ →L[ℝ] ℝ))).congr_of_eventuallyEq ((near_punct hz).mono fun w hw => by simp [nf, hw.1])
  · push Not at hz
    exact (contDiffAt_const.mul (contDiff_nf μ).contDiffAt).smul (contDiffAt_dt hz.1 hz.2)

lemma ff_eq (μ : ℝ) (z : ℂ) : ff μ z = fderiv ℝ (nf μ) z + (μ * nf μ z) • dt z + ef μ z • db z := by
  rw [(hasFDerivAt_nf μ z).fderiv]; abel

theorem contDiff_ff (μ : ℝ) : ContDiff ℝ ∞ (ff μ) := by
  rw [show ff μ = _ from funext (ff_eq μ)]
  exact (((contDiff_nf μ).fderiv_right (m := ∞) (by simp)).add (contDiff_iff_contDiffAt.2 (contDiffAt_nf_dt μ))).add (contDiff_ef_db μ)

/-- The support is contained in the square `|x|, |y| ≤ 3`. -/
theorem ff_eq_zero (μ : ℝ) {z : ℂ} (hz : 3 < |z.re| ∨ 3 < |z.im|) : ff μ z = 0 := by
  have h1 : ∀ᶠ w in 𝓝 z, ch w = 1 := by
    rcases hz with h | h
    · filter_upwards [(isOpen_lt continuous_const Complex.continuous_re.abs).mem_nhds h] with w hw
      exact ch_one (Or.inl (by nlinarith [sq_abs w.re, show 3 < |w.re| from hw]))
    · filter_upwards [(isOpen_lt continuous_const Complex.continuous_im.abs).mem_nhds h] with w hw
      exact ch_one (Or.inr (by nlinarith [sq_abs w.im, show 3 < |w.im| from hw]))
  have h2 : fderiv ℝ ch z = 0 := fderiv_zero h1
  rw [ff, h2, h1.self_of_nhds]; simp

/-- At every point off `0` and `1` the form is `e^{-μτ} dX`, `X` the base map for a branch `τ` of `t`. -/
lemma exists_primitive (μ : ℝ) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    ∃ τ X : ℂ → ℝ, IsBranch τ z ∧ ContDiffAt ℝ ∞ X z ∧ ∀ᶠ w in 𝓝 z, ff μ w = Real.exp (-μ * τ w) • fderiv ℝ X w := by
  obtain ⟨τ, ⟨h2, h3⟩, h4⟩ : ∃ τ : ℂ → ℝ, IsBranch τ z ∧ ∀ᶠ w in 𝓝 z, ef μ w • db w = Real.exp (-μ * τ w) • db w := by
    by_cases hz : z.im ≠ 0 ∨ z.re < 0 ∨ 1 < z.re
    · obtain ⟨τ, c, h2, h3⟩ := exists_local μ hz
      exact ⟨τ, h2, h3.mono fun w hw => hw.2⟩
    · push Not at hz
      refine ⟨tD, isBranch_tD (mem_slit.2 (Or.inr ⟨hz.2.1.lt_of_ne fun h => h0 (Complex.ext h.symm hz.1), hz.2.2.lt_of_ne fun h => h1 (Complex.ext h hz.1)⟩)), Eventually.of_forall fun w => rfl⟩
  refine ⟨τ, fun w => Real.exp (μ * τ w) * nf μ w + bx w, ⟨h2, h3⟩, ((Real.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul h2)).mul (contDiff_nf μ).contDiffAt).add contDiff_bx.contDiffAt, ?_⟩
  filter_upwards [h3, h4] with w h5 h6
  have h7 : HasFDerivAt (fun w => Real.exp (μ * τ w) * nf μ w + bx w) _ w := (((h5.const_mul μ).exp).mul (hasFDerivAt_nf μ w)).add (contDiff_bx.differentiable (by simp) w).hasFDerivAt
  rw [h7.fderiv]
  have e : Real.exp (-μ * τ w) * Real.exp (μ * τ w) = 1 := by rw [← Real.exp_add]; simp
  ext v
  have h8 := congrArg (fun T : ℂ →L[ℝ] ℝ => T v) h6
  simp only [db, _root_.add_apply, _root_.smul_apply, _root_.sub_apply, smul_eq_mul] at h8 ⊢
  linear_combination (-ff μ w v + ef μ w * fderiv ℝ bx w v) * e + h8

/-- **`d(ff) + μ dt ∧ ff = 0`.** -/
theorem ff_closed (μ : ℝ) (z a b : ℂ) : fderiv ℝ (ff μ) z a b - fderiv ℝ (ff μ) z b a = -μ * (dt z a * ff μ z b - dt z b * ff μ z a) := by
  by_cases hz : z = 0 ∨ z = 1
  · rw [fderiv_zero (ff_near hz μ), (ff_near hz μ).self_of_nhds]; simp
  · push Not at hz
    obtain ⟨τ, X, h1, h2, h3⟩ := exists_primitive μ hz.1 hz.2
    have h2' : ContDiffAt ℝ 2 X z := h2.of_le (WithTop.coe_le_coe.2 le_top)
    have h4 : DifferentiableAt ℝ (fderiv ℝ X) z := (h2'.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have h5 : HasFDerivAt (ff μ) _ z := (((h1.2.self_of_nhds.const_mul (-μ)).exp).smul h4.hasFDerivAt).congr_of_eventuallyEq h3
    have h6 : fderiv ℝ (fderiv ℝ X) z a b = fderiv ℝ (fderiv ℝ X) z b a := (h2'.isSymmSndFDerivAt (by simp)) a b
    rw [h5.fderiv, h3.self_of_nhds]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    rw [h6]; ring

/-! ## 5. The integral of the base map -/

/-- `(a ∧ b)(∂_x, ∂_y)`. -/
def wd (a b : ℂ →L[ℝ] ℝ) : ℝ := a 1 * b Complex.I - a Complex.I * b 1

/-- The function of `x` in `ff μ ∧ ff (-μ)`. -/
def b1 (x : ℝ) : ℝ := Real.smoothTransition (3 * x - 1)

/-- `±((1 - k)² - 1)/2`, a primitive of the function of `y`. -/
def yy (y : ℝ) : ℝ := (if 0 < y then 1 else -1) * ((1 - kk y) ^ 2 - 1) / 2

lemma contDiff_b1 : ContDiff ℝ ∞ b1 := Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma kk_near {y : ℝ} (h : |y| < 2) : ∀ᶠ x in 𝓝 y, kk x = 0 :=
  ((continuous_abs.continuousAt).eventually_lt continuousAt_const h).mono fun _ hx => kk_zero (le_of_lt hx)

lemma yy_near (y : ℝ) : yy =ᶠ[𝓝 y] fun x => (if 0 < y then 1 else -1) * ((1 - kk x) ^ 2 - 1) / 2 := by
  rcases lt_trichotomy y 0 with h | h | h
  · filter_upwards [Iio_mem_nhds h] with x hx
    rw [yy, if_neg (not_lt.2 (le_of_lt hx)), if_neg (not_lt.2 h.le)]
  · subst h
    filter_upwards [kk_near (y := 0) (by simp)] with x hx
    rw [yy, hx]; simp
  · filter_upwards [Ioi_mem_nhds h] with x hx
    rw [yy, if_pos (show 0 < x from hx), if_pos h]

lemma contDiff_yy : ContDiff ℝ ∞ yy := contDiff_iff_contDiffAt.2 fun y =>
  (((contDiff_const.mul (((contDiff_const.sub contDiff_kk).pow 2).sub contDiff_const)).div_const _).contDiffAt).congr_of_eventuallyEq (yy_near y)

lemma deriv_yy (y : ℝ) : deriv yy y = -((if 0 < y then 1 else -1) * ((1 - kk y) * deriv kk y)) := by
  rw [(yy_near y).deriv_eq]
  have h := (((((contDiff_kk.differentiable (by simp) y).hasDerivAt.const_sub 1).pow 2).sub_const 1).const_mul (if 0 < y then (1 : ℝ) else -1)).div_const 2
  refine (h.deriv).trans ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

lemma integral_b1 : ∫ x, deriv b1 x = 1 := by
  have hz : ∀ x, x ∉ Icc (0 : ℝ) 1 → deriv b1 x = 0 := fun x hx => by
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · have : b1 =ᶠ[𝓝 x] fun _ => 0 := by filter_upwards [Iio_mem_nhds hx] with y hy using Real.smoothTransition.zero_of_nonpos (by linarith [show y < 0 from hy])
      rw [this.deriv_eq]; exact deriv_const _ _
    · have : b1 =ᶠ[𝓝 x] fun _ => 1 := by filter_upwards [Ioi_mem_nhds hx] with y hy using Real.smoothTransition.one_of_one_le (by linarith [show 1 < y from hy])
      rw [this.deriv_eq]; exact deriv_const _ _
  have h := integral_of_hasDerivAt_of_tendsto (f := b1) (fun x => (contDiff_b1.differentiable (by simp) x).hasDerivAt)
    ((contDiff_b1.continuous_deriv (by simp)).integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc hz)) (m := 0) (n := 1)
    (tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun y hy => (Real.smoothTransition.zero_of_nonpos (by linarith)).symm))
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun y hy => (Real.smoothTransition.one_of_one_le (by linarith)).symm))
  rw [h, sub_zero]

lemma integral_yy : ∫ y, deriv yy y = -1 := by
  have hz : ∀ x, x ∉ Icc (-3 : ℝ) 3 → deriv yy x = 0 := fun x hx => by
    have h9 : 5 ≤ x ^ 2 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx <;> nlinarith
    rw [deriv_yy, kk_one h9]; simp
  have h := integral_of_hasDerivAt_of_tendsto (f := yy) (fun x => (contDiff_yy.differentiable (by simp) x).hasDerivAt)
    ((contDiff_yy.continuous_deriv (by simp)).integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc hz)) (m := 1 / 2) (n := -(1 / 2))
    (tendsto_const_nhds.congr' ((eventually_le_atBot (-3)).mono fun y hy => by rw [yy, kk_one (by nlinarith), if_neg (by linarith)]; norm_num))
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 3).mono fun y hy => by rw [yy, kk_one (by nlinarith), if_pos (by linarith)]; norm_num))
  rw [h]; norm_num

lemma ef_mul (μ : ℝ) (z : ℂ) : ef μ z * ef (-μ) z = 1 := by rw [ef, ef, ← Real.exp_add]; simp

/-- `(e^μ - 1)/(e^μ + 1)`. -/
def kap (μ : ℝ) : ℝ := (Real.exp μ - 1) / (Real.exp μ + 1)

/-- **`ff μ ∧ ff (-μ)`** is a product of a function of `x` and a function of `y`. -/
lemma wd_ff (μ : ℝ) (z : ℂ) : wd (ff μ z) (ff (-μ) z) = deriv b1 z.re * (kap μ * deriv yy z.im) := by
  have d1 : ∀ v : ℂ, db z v = deriv b1 z.re * v.re := fun v => by
    have h : HasFDerivAt bx _ z := ((contDiff_b1.differentiable (by simp) z.re).hasDerivAt.hasFDerivAt).comp z (Complex.reCLM.hasFDerivAt (x := z))
    rw [db, h.fderiv]; simp [mul_comm]
  have d2 : fderiv ℝ ch z Complex.I = (1 - kk z.re) * deriv kk z.im := by
    have h2 : HasFDerivAt (fun w : ℂ => kk w.re) _ z := ((contDiff_kk.differentiable (by simp) z.re).hasDerivAt.hasFDerivAt).comp z (Complex.reCLM.hasFDerivAt (x := z))
    have h3 : HasFDerivAt (fun w : ℂ => kk w.im) _ z := ((contDiff_kk.differentiable (by simp) z.im).hasDerivAt.hasFDerivAt).comp z (Complex.imCLM.hasFDerivAt (x := z))
    have h : HasFDerivAt ch _ z := ((h2.const_sub 1).mul (h3.const_sub 1)).const_sub 1
    rw [h.fderiv]; simp
  have e1 : wd (ff μ z) (ff (-μ) z) = -((1 - ch z) * deriv b1 z.re * fderiv ℝ ch z Complex.I * (mf μ z * ef (-μ) z - mf (-μ) z * ef μ z)) := by
    simp only [wd, ff, _root_.add_apply, _root_.smul_apply, smul_eq_mul, d1, Complex.one_re, Complex.I_re, mul_zero, add_zero, mul_one]
    ring
  by_cases hB : deriv b1 z.re = 0
  · rw [e1, hB]; ring
  have hr : 0 ≤ z.re ∧ z.re ≤ 1 := by
    by_contra h
    refine hB ?_
    rw [not_and_or, not_le, not_le] at h
    rcases h with h | h
    · have : b1 =ᶠ[𝓝 z.re] fun _ => 0 := by filter_upwards [Iio_mem_nhds h] with y hy using Real.smoothTransition.zero_of_nonpos (by linarith [show y < 0 from hy])
      rw [this.deriv_eq]; exact deriv_const _ _
    · have : b1 =ᶠ[𝓝 z.re] fun _ => 1 := by filter_upwards [Ioi_mem_nhds h] with y hy using Real.smoothTransition.one_of_one_le (by linarith [show 1 < y from hy])
      rw [this.deriv_eq]; exact deriv_const _ _
  have hk : kk z.re = 0 := kk_zero (by rw [abs_of_nonneg hr.1]; linarith [hr.2])
  have hc : ch z = kk z.im := by rw [ch, hk]; ring
  have e2 : mf μ z * ef (-μ) z - mf (-μ) z * ef μ z = Real.exp (μ * up z) / (1 + Real.exp μ) - Real.exp (-μ * up z) / (1 + Real.exp (-μ)) := by
    rw [mf, mf]; linear_combination (Real.exp (μ * up z) / (1 + Real.exp μ) - Real.exp (-μ * up z) / (1 + Real.exp (-μ))) * ef_mul μ z
  have e3 : Real.exp (-μ) = (Real.exp μ)⁻¹ := Real.exp_neg μ
  have hp := Real.exp_pos μ
  rw [e1, d2, hk, hc, e2, deriv_yy, kap]
  rcases lt_trichotomy z.im 0 with h | h | h
  · have hu : up z = 0 := if_neg (by rintro (h3 | h3); exacts [by linarith, by linarith [h3.1]])
    rw [hu, if_neg (by linarith)]
    simp only [mul_zero, Real.exp_zero, e3]
    field_simp; ring
  · have h0 : deriv kk z.im = 0 := by
      have : kk =ᶠ[𝓝 z.im] fun _ => 0 := kk_near (by rw [h]; simp)
      rw [this.deriv_eq]; exact deriv_const _ _
    rw [h0]; ring
  · have hu : up z = 1 := if_pos (Or.inl h)
    rw [hu, if_pos h]
    simp only [mul_one, e3]
    field_simp; ring

/-- **The integral of the base map.** -/
theorem integral_wedge_ff (μ : ℝ) : ∫ z : ℂ, wd (ff μ z) (ff (-μ) z) = -kap μ := by
  have h1' : (fun z : ℂ => wd (ff μ z) (ff (-μ) z)) = (fun p : ℝ × ℝ => deriv b1 p.1 * (kap μ * deriv yy p.2)) ∘ Complex.measurableEquivRealProd := funext fun z => wd_ff μ z
  rw [h1']
  refine (Complex.volume_preserving_equiv_real_prod.integral_comp Complex.measurableEquivRealProd.measurableEmbedding (fun p : ℝ × ℝ => deriv b1 p.1 * (kap μ * deriv yy p.2))).trans ?_
  rw [Measure.volume_eq_prod,
    integral_prod_mul (fun x => deriv b1 x) fun y => kap μ * deriv yy y, integral_b1, integral_const_mul, integral_yy]
  ring

/-- `kap μ > 0` for `μ > 0`. -/
lemma kap_pos {μ : ℝ} (h : 0 < μ) : 0 < kap μ := div_pos (by linarith [Real.add_one_lt_exp h.ne']) (by positivity)

/-! ## 6. Flat solutions vanish -/

lemma isPreconnected_slit : IsPreconnected slit := by
  have h : StarConvex ℝ (1 / 2 : ℂ) slit := by
    intro z hz a b ha hb hab
    rw [mem_slit] at hz ⊢
    simp only [Complex.add_im, Complex.add_re, Complex.smul_im, Complex.smul_re, smul_eq_mul]
    norm_num
    rcases hb.eq_or_lt with rfl | hb'
    · right; constructor <;> linarith
    · rcases hz with hz | hz
      · exact Or.inl ⟨hb'.ne', hz⟩
      · right; constructor <;> nlinarith [hz.1, hz.2, mul_pos hb' hz.1, mul_pos hb' (sub_pos.2 hz.2)]
  exact (h.isPathConnected (mem_slit.2 (Or.inr (by norm_num)))).isConnected.isPreconnected

lemma tD_real {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : tD x = 0 := by
  have e : (1 : ℂ) - x = ((1 - x : ℝ) : ℂ) := by push_cast; ring
  rw [tD, e, Complex.arg_ofReal_of_nonneg h0.le, Complex.arg_ofReal_of_nonneg (by linarith)]; simp

/-- **Flat solutions vanish**: `dp + μ p dt + r · ff μ = 0` with `p → 0` at `0` and at `1` gives `r = 0` and `p = 0`. -/
theorem eq_zero_of_flat {μ r : ℝ} {p : ℂ → ℝ} (h : ∀ z, z ≠ 0 → z ≠ 1 → HasFDerivAt p (-(μ * p z) • dt z - r • ff μ z) z) (h0 : Tendsto p (𝓝[≠] 0) (𝓝 0))
    (h1 : Tendsto p (𝓝[≠] 1) (𝓝 0)) : r = 0 ∧ ∀ z, z ≠ 0 → z ≠ 1 → p z = 0 := by
  have hs : ∀ z ∈ slit, z ≠ 0 ∧ z ≠ 1 := fun z hz => by
    rw [mem_slit] at hz
    constructor <;> rintro rfl <;> norm_num at hz
  let Φ : ℂ → ℝ := fun z => Real.exp (μ * tD z) * (p z + r * nf μ z) + r * bx z
  have hΦ : ∀ z ∈ slit, HasFDerivAt Φ (0 : ℂ →L[ℝ] ℝ) z := fun z hz => by
    have h2 := (((isBranch_tD hz).2.self_of_nhds.const_mul μ).exp.mul ((h z (hs z hz).1 (hs z hz).2).add ((hasFDerivAt_nf μ z).const_mul r))).add ((contDiff_bx.differentiable (by simp) z).hasFDerivAt.const_mul r)
    refine h2.congr_fderiv ?_
    have e : Real.exp (μ * tD z) * ef μ z = 1 := by rw [ef, ← Real.exp_add]; simp
    ext v
    simp only [db, _root_.add_apply, _root_.smul_apply, _root_.sub_apply, smul_eq_mul, _root_.zero_apply, Pi.add_apply]
    linear_combination (-r * fderiv ℝ bx z v) * e
  obtain ⟨c, hc⟩ : ∃ c, ∀ z ∈ slit, Φ z = c := by
    refine ⟨Φ (1 / 2), fun z hz => isOpen_slit.is_const_of_fderiv_eq_zero isPreconnected_slit (fun z hz => (hΦ z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hΦ z hz).fderiv) hz ?_⟩
    rw [mem_slit]; right; norm_num
  have t : ∀ a : ℝ, ∀ {s : Set ℝ}, a ∉ s → Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[s] a) (𝓝[≠] (a : ℂ)) := fun a s ha =>
    tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto a).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun x hx => by
      simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]; rintro rfl; exact ha hx⟩
  have c0 : c = 0 := by
    have h2 := h0.comp (by simpa using t 0 (s := Ioi 0) (by simp))
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h2
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)] with x hx
    have hx1 : x < 1 := by linarith [hx.2]
    have h3 := hc x (mem_slit.2 (Or.inr ⟨by simpa using hx.1, by simpa using hx1⟩))
    have h4 : ch x = 0 := ch_zero (by simp [abs_of_pos hx.1]; linarith) (by simp)
    rw [← h3]
    simp only [Φ, comp_apply]
    rw [tD_real hx.1 hx1, nf, h4, bx_zero (by simpa using hx.2.le)]; simp
  have r0 : r = c := by
    have h2 := (h1.comp (by simpa using t 1 (s := Iio 1) (by simp))).add_const r
    rw [zero_add] at h2
    refine (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h2).symm
    filter_upwards [Ioo_mem_nhdsLT (show (2 / 3 : ℝ) < 1 by norm_num)] with x hx
    have hx1 : 0 < x := by linarith [hx.1]
    have h3 := hc x (mem_slit.2 (Or.inr ⟨by simpa using hx1, by simpa using hx.2⟩))
    have h4 : ch x = 0 := ch_zero (by simp [abs_of_pos hx1]; linarith [hx.2]) (by simp)
    rw [← h3]
    simp only [Φ, comp_apply]
    rw [tD_real hx1 hx.2, nf, h4, bx_one (by simpa using hx.1.le)]; simp
  have hr : r = 0 := r0.trans c0
  refine ⟨hr, fun z hz0 hz1 => ?_⟩
  have h2 : ∀ w ∈ slit, p w = 0 := fun w hw => by
    have h3 := hc w hw
    simp only [Φ, hr, c0, zero_mul, add_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_left (Real.exp_pos _).ne'
  by_cases hz : z ∈ slit
  · exact h2 z hz
  · rw [mem_slit] at hz
    push Not at hz
    have h3 : Tendsto (fun ε : ℝ => z + ε * Complex.I) (𝓝[>] 0) (𝓝 z) := by
      have : Continuous fun ε : ℝ => z + ε * Complex.I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique ((h z hz0 hz1).continuousAt.tendsto.comp h3) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    refine (h2 _ (mem_slit.2 (Or.inl ?_))).symm
    simp [hz.1, (show 0 < ε from hε).ne']

end SFT.Pants
