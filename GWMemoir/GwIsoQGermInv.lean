import GWMemoir.GwIsoQGermSm
import GWMemoir.GwIsoQRSc

/-!
# The inverse of the mixed transition map at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (pp. 43–47),
Theorem 3.13 (pp. 69–70), for the pair `{Ψ = gwIsoLF_unif, Ψ' = gwIsoO_unif}`.

* `gwIsoQG_b`: the inverse `σ ↦ b(σ)` of the shape `a ↦ τ̃(a) - τ₀`, explicitly
  `b(σ) = a₀ (r(Re σ)/|a₀|) e^{-2πi Im σ}`, `r(x) = 1/log(x + R(a₀) + e)`.
  `gwIsoQG_b_shape`: `b(τ̃(a) - τ₀) = a` on `W`; `gwIsoQG_shape_b`: `τ̃(b(σ)) - τ₀ = σ` for
  `|σ| < 1/4`; `gwIsoQG_b_contDiffOn`.
* `gwIsoQG_push_sobInvHloc`: `⊕_{a₀} η ∘ φ_b` is locally `H³` on `S_b`.
* **`gwIsoQG_w_surj`**: for `b ∈ W`, `|b| < a₁`, every `w` of the core fibre at `a₀` is `w(b, v)`
  for some `(b, v)` in the core.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The inverse of the shape -/

section ShapeInv

/-- `r(x) = 1/log(x + R(a₀) + e)`, the modulus with `R = x + R(a₀)`. -/
def gwIsoQG_r (a₀ : ℂ) (x : ℝ) : ℝ := 1 / Real.log (x + glLength a₀ + Real.exp 1)

/-- **The inverse of the shape**: `b(σ) = a₀ (r(Re σ)/|a₀|) e^{-2πi Im σ}`. -/
def gwIsoQG_b (a₀ σ : ℂ) : ℂ :=
  a₀ * ((gwIsoQG_r a₀ σ.re / ‖a₀‖ : ℝ) : ℂ) *
    Complex.exp (((-(2 * Real.pi * σ.im)) : ℝ) * Complex.I)

variable {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2)

include ha0 in
lemma gwIsoQG_b_shape (a : ℂ) : gwIsoQG_b a₀ (gwIsoPa_shape a₀ a) = a := by
  have hr : gwIsoQG_r a₀ (gwIsoPa_shape a₀ a).re = ‖a‖ := by
    rw [gwIsoQG_r, gwIsoPa_shape_re,
      show glLength a - glLength a₀ + glLength a₀ + Real.exp 1 = Real.exp ‖a‖⁻¹ by
        simp [glLength, expProfile], Real.log_exp, one_div, inv_inv]
  have hi : -(2 * Real.pi * (gwIsoPa_shape a₀ a).im) = Complex.arg (a / a₀) := by
    rw [gwIsoPa_shape_im]
    simp only [gwIsoPa_theta, div_self ha0, Complex.arg_one]
    have := Real.pi_pos
    field_simp
    ring
  rw [gwIsoQG_b, hr, hi]
  have e : ((‖a‖ / ‖a₀‖ : ℝ) : ℂ) = ((‖a / a₀‖ : ℝ) : ℂ) := by rw [norm_div]
  rw [e, mul_assoc, Complex.norm_mul_exp_arg_mul_I, mul_div_cancel₀ _ ha0]

include ha0 ha in
lemma gwIsoQG_one_lt {σ : ℂ} (hσ : ‖σ‖ < 1 / 4) : 1 < σ.re + glLength a₀ + Real.exp 1 := by
  have h4 := four_lt_glLength ha0 ha
  have hre := (abs_le.1 (Complex.abs_re_le_norm σ)).1
  have he := Real.exp_pos 1
  linarith

include ha0 ha in
lemma gwIsoQG_r_pos {σ : ℂ} (hσ : ‖σ‖ < 1 / 4) : 0 < gwIsoQG_r a₀ σ.re :=
  one_div_pos.2 (Real.log_pos (gwIsoQG_one_lt ha0 ha hσ))

include ha0 ha in
lemma gwIsoQG_norm_b {σ : ℂ} (hσ : ‖σ‖ < 1 / 4) : ‖gwIsoQG_b a₀ σ‖ = gwIsoQG_r a₀ σ.re := by
  have hr := gwIsoQG_r_pos ha0 ha hσ
  have hn : 0 < ‖a₀‖ := norm_pos_iff.2 ha0
  rw [gwIsoQG_b, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (div_pos hr hn)]
  field_simp

include ha0 ha in
lemma gwIsoQG_b_ne {σ : ℂ} (hσ : ‖σ‖ < 1 / 4) : gwIsoQG_b a₀ σ ≠ 0 := by
  intro h
  have := gwIsoQG_norm_b ha0 ha hσ
  rw [h, norm_zero] at this
  exact (gwIsoQG_r_pos ha0 ha hσ).ne this

include ha0 ha in
lemma gwIsoQG_shape_b {σ : ℂ} (hσ : ‖σ‖ < 1 / 4) : gwIsoPa_shape a₀ (gwIsoQG_b a₀ σ) = σ := by
  have hr := gwIsoQG_r_pos ha0 ha hσ
  have hn : 0 < ‖a₀‖ := norm_pos_iff.2 ha0
  have hpi := Real.pi_pos
  apply Complex.ext
  · rw [gwIsoPa_shape_re, glLength, expProfile, gwIsoQG_norm_b ha0 ha hσ, gwIsoQG_r, one_div,
      inv_inv, Real.exp_log ((zero_lt_one).trans (gwIsoQG_one_lt ha0 ha hσ))]
    ring
  · have him := (abs_le.1 (Complex.abs_im_le_norm σ))
    have hx : -(2 * Real.pi * σ.im) ∈ Ioc (-Real.pi) Real.pi := by
      constructor <;> nlinarith
    have harg : Complex.arg (gwIsoQG_b a₀ σ / a₀) = -(2 * Real.pi * σ.im) := by
      rw [gwIsoQG_b, mul_assoc, mul_div_cancel_left₀ _ ha0,
        Complex.arg_real_mul _ (div_pos hr hn), Complex.exp_mul_I,
        Complex.arg_cos_add_sin_mul_I hx]
    rw [gwIsoPa_shape_im]
    simp only [gwIsoPa_theta, div_self ha0, Complex.arg_one, harg]
    field_simp
    ring

include ha0 ha in
/-- **`σ ↦ b(σ)` is `C^∞` on `|σ| < 1/4`.** -/
lemma gwIsoQG_b_contDiffOn : ContDiffOn ℝ ∞ (gwIsoQG_b a₀) (Metric.ball 0 (1 / 4)) := by
  intro σ hσ
  have hσ' : ‖σ‖ < 1 / 4 := by simpa using hσ
  refine ContDiffAt.contDiffWithinAt ?_
  have hlog : ContDiffAt ℝ ∞ (fun τ : ℂ => Real.log (τ.re + glLength a₀ + Real.exp 1)) σ :=
    (Real.contDiffAt_log.2 ((zero_lt_one.trans (gwIsoQG_one_lt ha0 ha hσ')).ne')).comp σ
      ((Complex.reCLM.contDiff.add contDiff_const).add contDiff_const).contDiffAt
  have hr : ContDiffAt ℝ ∞ (fun τ : ℂ => gwIsoQG_r a₀ τ.re / ‖a₀‖) σ :=
    (contDiffAt_const.div hlog
      (Real.log_pos (gwIsoQG_one_lt ha0 ha hσ')).ne').div_const _
  have hv : ContDiffAt ℝ ∞ (fun τ : ℂ => -(2 * Real.pi * τ.im)) σ :=
    (contDiffAt_const.mul Complex.imCLM.contDiff.contDiffAt).neg
  have hexp : ContDiffAt ℝ ∞
      (fun τ : ℂ => Complex.exp (((-(2 * Real.pi * τ.im)) : ℝ) * Complex.I)) σ :=
    ((Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt).comp σ
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp σ hv).mul contDiffAt_const)
  exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp σ hr)).mul hexp

end ShapeInv

/-! ## 2. The push-forward of a glued map by `φ_b` -/

section Push

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2) {β : ℝ → ℝ}

/-- **`⊕_{a₀} η ∘ φ_b`**, a map `S_b → E`. -/
def gwIsoQG_push {b : ℂ} (hb0 : b ≠ 0) (hb : ‖b‖ < 1 / 2) (η : S2 → E)
    (y : (gwIsoT_surf hb0 hb).S) : E :=
  gwIsoG_u β a₀ η ((gwIsoPa_isoShape ha0 ha hb0 hb).φ y)

/-- **The lift of `⊕_{a₀} η ∘ φ_b` is the lift of `⊕_{a₀} η` composed with `gwIsoO_C`.** -/
lemma gwIsoQG_lift_push {b : ℂ} (hb0 : b ≠ 0) (hb : ‖b‖ < 1 / 2) (η : S2 → E) (ζ : ℂ) :
    gwIsoQG_push (β := β) ha0 ha hb0 hb η ((gwIsoT_e hb0 hb).symm (gwIsoT_pi (gwIsoT_P b) ζ)) =
      gwIsoG_lift β ha0 ha η
        (gwIsoO_C (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)) (gwIsoT_P a₀) ζ) := by
  set Q := gwIsoO_P a₀ (gwIsoPa_shape a₀ b)
  have h := gwIsoMix_isoShape_lift ha0 ha hb0 hb (gwIsoO_C Q (gwIsoT_P a₀) ζ)
  rw [gwIsoO_C_C Q (gwIsoT_P a₀) ζ] at h
  unfold gwIsoQG_push
  rw [← h]
  rfl

/-- **`⊕_{a₀} η ∘ φ_b` is locally `H³` at every point of `S_b`.** -/
theorem gwIsoQG_push_sobInvHloc (hβ : IsCutoff β) {b : ℂ} (hb0 : b ≠ 0) (hb : ‖b‖ < 1 / 2)
    {η : S2 → E} (hη : GwIsoGSec η) (y : (gwIsoT_surf hb0 hb).S) :
    SobInvHloc 3 (gwIsoQG_push (β := β) ha0 ha hb0 hb η) y := by
  set P := gwIsoT_P a₀
  set Q := gwIsoO_P a₀ (gwIsoPa_shape a₀ b)
  refine gwIsoMix_sobInvHloc_of_lift hb0 hb (fun ζ => ?_) y
  have hC := gwIsoO_contDiff_C Q P
  have hC' := gwIsoO_contDiff_C P Q
  have hc := (gwIsoG_sobInvAt_lift ha0 ha hβ hη (gwIsoO_C Q P ζ)).comp (L₁ := sobInv_Lℂ)
    (ψ := gwIsoO_C Q P) (φ := gwIsoO_C P Q) rfl
    (Eventually.of_forall fun ξ =>
      ⟨hC.contDiffAt, gwIsoO_C_C Q P ξ, hC'.differentiable (by simp) _⟩)
  refine hc.congr (Eventually.of_forall fun ξ => ?_)
  exact (gwIsoQG_lift_push ha0 ha hb0 hb η ξ).symm

end Push

/-! ## 3. Every point of the core fibre at `a₀` is `w(b, v)` -/

section Surj

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "KK" => ScSplicing.core (gwIsoLS_splicing S j hβ hF hD hδ0)
local notation "WW" => gwIsoPb_w S j hD hF hβ ha0 ha1

include hS hδ0 in
/-- **Surjectivity of `w(b, ·)` onto the core fibre at `a₀`**: for `b ∈ W` with `|b| < a₁`
and `w = π_{a₀} w`, the map `⊕_{a₀} η_w ∘ φ_b` is a glued map `⊕_b η_v` with `(b, v)` in the
core (`gwIsoIC_exists` at `b`), and then `w(b, v) = w`. -/
theorem gwIsoQG_w_surj {b : ℂ} (hW : b ∈ gwIsoPa_W a₀) (hb1 : ‖b‖ < gwIsoKP_a1 A hF)
    {w : SE 0} (hw : gwIsoLS_proj S j hβ hF hD a₀ w = w) :
    ∃ v : SE 0, (b, v) ∈ KK ∧ WW (b, v) = w := by
  have hb0 := gwIsoPa_W_ne hW
  have hη := gwIsoG_sec_eta hD hS w
  obtain ⟨v, hvK, hv⟩ := gwIsoIC_exists S j hD hS hF hδ0 hβ hb0 hb1
    (gwIsoQG_push (β := β) ha0 (ha) hb0 hW.2.1 (gwIsoU_eta hD w))
    (gwIsoQG_push_sobInvHloc ha0 (ha) hβ hb0 hW.2.1 hη)
  refine ⟨v, hvK, ?_⟩
  have hDm := gwIsoMix_mem_D S j hD hS hF hδ0 hβ ha0 ha1 hW v
  obtain ⟨hW', hK2, he2⟩ := gwIsoPb_w_spec S j hD hF hβ ha0 ha1 hDm
  refine (gwIsoPb_trans_w_unique S j hD hS hF hδ0 hβ ha0 ha1 hW.1 hW.2.1 hw hK2
    fun x => ?_).symm
  exact (hv x).symm.trans (he2 x).symm

end Surj

end GWMemoir
