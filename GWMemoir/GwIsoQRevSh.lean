import GWMemoir.GwIsoQShear
import GWMemoir.GwIsoQIn

/-!
# The splicing weight at a moving gluing parameter, composed with the inverse shear

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the splicing
isomorphism, pp. 45–47), Appendix 5.1, Theorem 5.1 (p. 137) and Lemma 5.2, for the reverse
transition `(a, w) ↦ v` at the self-node behind Theorem 3.22 (`gwIsoPr_RevSeq`).

The reverse preimages factor as `w ↦ Out' (Sh'_b (In' w)) + c(w)`.  This file gives the middle
piece, which carries the dependence on the moving gluing parameter `b`.  On the cylinder it is
one operator `u ↦ b_p · (u ∘ ψ̄_p)` of Theorem 5.1, where

* `ψ_p = gwIsoQ_Psi L₀ 0 S 0 p` is the saturated shear of `GWMemoir.GwIsoQShear`; at the
  parameter `p'(b) = (L₀²/L_b, L₀(ϑ₀ - ϑ_b)/L_b)` (`gwIsoQR_pp`) it is, on the band `|s| ≤ S`,
  the inverse `C_b⁻¹` of the lift of the transition map (`gwIsoQR_Psi_band`);
* `b_p(s, t) = ρ_K(s) m_{R(p)}(s)` (`gwIsoQR_coef`) is the splicing weight `m` of
  `GWMemoir.GwIsoIsoSec` at the length `R(p) = L₀²/h(p₁) - 2`, with `h` a smooth positive
  function equal to the identity on `[2ε, ∞)`, so that `R(p'(b)) = L_b - 2 = R_b` near a given
  point, cut off by `ρ_K`.

* `gwIsoQR_contDiff_m`, `gwIsoQR_m_one`, `gwIsoQR_m_zero`: `m_R(x)` is smooth in `(R, x)`, `1`
  for `|x| ≤ R/2` and `0` for `|x| ≥ R/2 + 2` (`R ≥ 0`).
* **`gwIsoQR_c51Hyp`**: the pair satisfies `c51_Hyp` on `B = {p | 0 < p.1}`.
* **`gwIsoQR_Sh_loc`**: the family on `ι → H^{k,δ}` is bounded uniformly near every `p₀ ∈ B` and
  strongly continuous at `p₀`; `gwIsoQR_ShH_ae`, `gwIsoQR_comp_ae`: the almost everywhere
  formula.
* `gwIsoQR_pp`, `gwIsoQR_continuousAt_pp`, `gwIsoQR_Psi_band`, `gwIsoQR_len_pp`: the parameter.
-/

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Function Filter Topology
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Comp51

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The weight `m` as a function of `(R, x)` -/

section Weight

variable {β : ℝ → ℝ}

lemma gwIsoQR_contDiff_b (hβ : IsCutoff β) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => gwIsoIS_b β z.1 z.2 :=
  hβ.smooth.comp ((contDiff_snd.sub contDiff_const).sub (contDiff_fst.div_const 2))

lemma gwIsoQR_contDiff_n (hβ : IsCutoff β) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => gwIsoIS_n β z.1 z.2 :=
  ((gwIsoQR_contDiff_b hβ).pow 2).add ((contDiff_const.sub (gwIsoQR_contDiff_b hβ)).pow 2)

/-- **`m_R(x)` is smooth in `(R, x)`.** -/
lemma gwIsoQR_contDiff_m (hβ : IsCutoff β) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => gwIsoIS_m β z.1 z.2 := by
  have hb := gwIsoQR_contDiff_b hβ
  have hn := gwIsoQR_contDiff_n hβ
  have hs : ContDiff ℝ ∞ fun z : ℝ × ℝ => (z.1, z.2 + (z.1 + 2)) :=
    contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.add contDiff_const))
  exact (hb.div hn fun z => (gwIsoIS_n_pos z.1 z.2).ne').mul
    ((contDiff_const.sub (hb.comp hs)).div (hn.comp hs) fun z => (gwIsoIS_n_pos _ _).ne')

/-- `m_R(x) = 1` for `|x| ≤ R/2`. -/
lemma gwIsoQR_m_one (hβ : IsCutoff β) {R x : ℝ} (hx : |x| ≤ R / 2) : gwIsoIS_m β R x = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have hb : gwIsoIS_b β R x = 1 := gwIsoIS_b_one hβ R h2
  rw [gwIsoIS_m_of_ge hβ R h1, hb, gwIsoIS_n_of_b R (Or.inl hb), div_one]

/-- `m_R(x) = 0` for `|x| ≥ R/2 + 2`, `R ≥ 0`. -/
lemma gwIsoQR_m_zero (hβ : IsCutoff β) {R x : ℝ} (hR : 0 ≤ R) (hx : R / 2 + 2 ≤ |x|) :
    gwIsoIS_m β R x = 0 := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h] at hx
    exact gwIsoIS_m_hi hβ R hR hx
  · rw [abs_of_neg h] at hx
    exact gwIsoIS_m_lo hβ R hR (by linarith)

end Weight

/-! ## 2. The length as a smooth function of the parameter -/

section Len

/-- A smooth function `h_ε ≥ ε`, equal to the identity on `[2ε, ∞)`. -/
def gwIsoQR_h (ε y : ℝ) : ℝ := ε + (y - ε) * Real.smoothTransition ((y - ε) / ε)

lemma gwIsoQR_h_contDiff (ε : ℝ) : ContDiff ℝ ∞ (gwIsoQR_h ε) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε)))

lemma gwIsoQR_h_ge {ε : ℝ} (hε : 0 < ε) (y : ℝ) : ε ≤ gwIsoQR_h ε y := by
  unfold gwIsoQR_h
  rcases le_or_gt y ε with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      hε.le), mul_zero, add_zero]
  · have := Real.smoothTransition.nonneg ((y - ε) / ε)
    nlinarith

lemma gwIsoQR_h_eq {ε : ℝ} (hε : 0 < ε) {y : ℝ} (hy : 2 * ε ≤ y) : gwIsoQR_h ε y = y := by
  unfold gwIsoQR_h
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε]; linarith), mul_one]
  ring

/-- **The length** `R(y) = L₀²/h_ε(y) - 2`. -/
def gwIsoQR_len (L₀ ε y : ℝ) : ℝ := L₀ ^ 2 / gwIsoQR_h ε y - 2

lemma gwIsoQR_len_contDiff (L₀ : ℝ) {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (gwIsoQR_len L₀ ε) :=
  (contDiff_const.div (gwIsoQR_h_contDiff ε) fun y =>
    (lt_of_lt_of_le hε (gwIsoQR_h_ge hε y)).ne').sub contDiff_const

end Len

/-! ## 3. The coefficient and the hypotheses of Theorem 5.1 -/

section Hyp

variable (L₀ ε K : ℝ) (β : ℝ → ℝ)

/-- **The coefficient** `b_p(s, t) = ρ_K(s) m_{R(p₁)}(s)`. -/
def gwIsoQR_coef (p x : ℝ × ℝ) : ℝ :=
  gwIsoQ_rho K x.1 * gwIsoIS_m β (gwIsoQR_len L₀ ε p.1) x.1

variable {L₀ ε K β}

lemma gwIsoQR_coef_contDiff (hε : 0 < ε) (hβ : IsCutoff β) :
    ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (ℝ × ℝ) => gwIsoQR_coef L₀ ε K β q.1 q.2 := by
  have hl : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (ℝ × ℝ) => (gwIsoQR_len L₀ ε q.1.1, q.2.1) :=
    ((gwIsoQR_len_contDiff L₀ hε).comp (contDiff_fst.comp contDiff_fst)).prodMk
      (contDiff_fst.comp contDiff_snd)
  exact ((gwIsoQ_rho_contDiff K).comp (contDiff_fst.comp contDiff_snd)).mul
    ((gwIsoQR_contDiff_m hβ).comp hl)

variable (S : ℝ)

/-- **Theorem 5.1 applies**: `(b, ψ)` satisfies `c51_Hyp` on `B = {p | 0 < p.1}`. -/
theorem gwIsoQR_c51Hyp (hL₀ : 0 < L₀) (hε : 0 < ε) (hβ : IsCutoff β) :
    c51_Hyp gwIsoQ_B (fun q => gwIsoQR_coef L₀ ε K β q.1 q.2)
      (fun q => gwIsoQ_Psi L₀ 0 S 0 q.1 q.2) := by
  have hP := gwIsoQ_c51Hyp (L₀ := L₀) 0 S (β := β) (ρ := gwIsoQ_satD 0) hL₀ hβ.smooth
    (gwIsoQ_contDiff_satD 0) (gwIsoQ_hasCompactSupport_satD 0) 0
  have hg : ContDiff ℝ ∞ fun w : (ℝ × ℝ) × ℝ =>
      gwIsoQ_rho K w.2 * gwIsoIS_m β (gwIsoQR_len L₀ ε w.1.1) w.2 := by
    have hl : ContDiff ℝ ∞ fun w : (ℝ × ℝ) × ℝ => (gwIsoQR_len L₀ ε w.1.1, w.2) :=
      ((gwIsoQR_len_contDiff L₀ hε).comp (contDiff_fst.comp contDiff_fst)).prodMk contDiff_snd
    exact ((gwIsoQ_rho_contDiff K).comp contDiff_snd).mul ((gwIsoQR_contDiff_m hβ).comp hl)
  have h0 := gwIsoQ_c51Bdd_of_vanish (B := gwIsoQ_B) hg (R := K + 1) fun q s hs => by
    simp only
    rw [gwIsoQ_rho_zero hs.le, zero_mul]
  have e : (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      gwIsoQ_rho K z.2.1 * gwIsoIS_m β (gwIsoQR_len L₀ ε z.1.1) z.2.1) =
      fun q => gwIsoQR_coef L₀ ε K β q.1 q.2 := rfl
  rw [e] at h0
  exact ⟨gwIsoQ_isOpen_B, gwIsoQR_coef_contDiff hε hβ, hP.smooth_Ψ,
    fun _ _ _ => by simp only [gwIsoQR_coef],
    hP.per_Ψ, hP.inj, h0, hP.bdd_Ψ, hP.det, hP.disp⟩

end Hyp

/-! ## 4. The family -/

section Sh

variable (L₀ ε K S : ℝ) (β : ℝ → ℝ) (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)

/-- **The family on `H^{k,δ}`**: `u ↦ b_p · (u ∘ ψ̄_p)`. -/
def gwIsoQR_ShH (p : ℝ × ℝ) : H k hδ →L[ℝ] H k hδ :=
  c51_opH (fun x => gwIsoQ_Psi L₀ 0 S 0 p x) k hδ (fun x => gwIsoQR_coef L₀ ε K β p x)

/-- **The family on `ι → H^{k,δ}`**, coordinatewise. -/
def gwIsoQR_Sh (ι : Type*) [Fintype ι] (p : ℝ × ℝ) : (ι → H k hδ) →L[ℝ] (ι → H k hδ) :=
  gwIsoQ_diag ι (gwIsoQR_ShH L₀ ε K S β k hδ p)

lemma gwIsoQR_Sh_apply (ι : Type*) [Fintype ι] (p : ℝ × ℝ) (u : ι → H k hδ) (i : ι) :
    gwIsoQR_Sh L₀ ε K S β k hδ ι p u i = gwIsoQR_ShH L₀ ε K S β k hδ p (u i) := rfl

variable {L₀ ε β}

/-- **The family is bounded uniformly near every `p₀ ∈ B` and strongly continuous at `p₀`.** -/
theorem gwIsoQR_Sh_loc (hL₀ : 0 < L₀) (hε : 0 < ε) (hβ : IsCutoff β) (ι : Type*) [Fintype ι]
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ gwIsoQ_B) : GwIsoQ_Loc (gwIsoQR_Sh L₀ ε K S β k hδ ι) p₀ :=
  gwIsoQ_loc_diag ι (gwIsoQ_c51_loc (gwIsoQR_c51Hyp S hL₀ hε hβ) hp₀ k hδ)

/-- **Almost everywhere**, `Sh'_p u = b_p · (u ∘ ψ̄_p)` for `p ∈ B`. -/
theorem gwIsoQR_ShH_ae (hL₀ : 0 < L₀) (hε : 0 < ε) (hβ : IsCutoff β) {p : ℝ × ℝ}
    (hp : p ∈ gwIsoQ_B) (u : H k hδ) :
    (valCLM k hδ (gwIsoQR_ShH L₀ ε K S β k hδ p u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => gwIsoQR_coef L₀ ε K β p x *
        valCLM k hδ u (c51_bar (fun y => gwIsoQ_Psi L₀ 0 S 0 p y) x) :=
  c51_coeFn_opH ((gwIsoQR_c51Hyp (K := K) S hL₀ hε hβ).ok hp) u

/-- Almost everywhere equal functions agree almost everywhere after composing with `ψ̄_p`. -/
theorem gwIsoQR_comp_ae (hL₀ : 0 < L₀) (hε : 0 < ε) (hβ : IsCutoff β) {p : ℝ × ℝ}
    (hp : p ∈ gwIsoQ_B) {f f' : ℝ × ℝ → ℝ} (hf : f =ᵐ[cyl] f') :
    ∀ᵐ x ∂cyl, f (c51_bar (fun y => gwIsoQ_Psi L₀ 0 S 0 p y) x) =
      f' (c51_bar (fun y => gwIsoQ_Psi L₀ 0 S 0 p y) x) := by
  obtain ⟨c, M, hc⟩ := (gwIsoQR_c51Hyp (K := 0) S hL₀ hε hβ).cond hp
  exact c51_comp_ae hc hf

end Sh

/-! ## 5. The parameter `p'(b)` -/

section Param

/-- **The parameter** `p'(b) = (L₀²/L_b, L₀(ϑ₀ - ϑ_b)/L_b)`, with `(L₀, ϑ₀)` the torus data of
`a₀` and `(L_b, ϑ_b)` those of the deformed torus `(S_{a₀}, j(τ̃(b) - τ₀))`. -/
def gwIsoQR_pp (a₀ b : ℂ) : ℝ × ℝ :=
  ((gwIsoT_P a₀).L ^ 2 / (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).L,
    (gwIsoT_P a₀).L * ((gwIsoT_P a₀).ϑ - (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).ϑ) /
      (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).L)

lemma gwIsoQR_pp_mem_B (a₀ b : ℂ) : gwIsoQR_pp a₀ b ∈ gwIsoQ_B := by
  change 0 < (gwIsoT_P a₀).L ^ 2 / (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).L
  have := gwIsoT_L_pos (gwIsoT_P a₀)
  have := gwIsoT_L_pos (gwIsoO_P a₀ (gwIsoPa_shape a₀ b))
  positivity

lemma gwIsoQR_continuousAt_pp {a₀ a : ℂ} (ha : a ∈ gwIsoPa_V a₀) :
    ContinuousAt (gwIsoQR_pp a₀) a := by
  have hs : ContinuousAt (gwIsoPa_shape a₀) a :=
    (gwIsoPa_shape_continuousOn a₀).continuousAt ((gwIsoPa_isOpen_V a₀).mem_nhds ha)
  have hL : ContinuousAt (fun b => (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).L) a := by
    change ContinuousAt (fun b => max ((gwIsoT_P a₀).L + (gwIsoPa_shape a₀ b).re) 1) a
    exact ((Complex.continuous_re.continuousAt.comp hs).const_add _).max continuousAt_const
  have hϑ : ContinuousAt (fun b => (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).ϑ) a := by
    change ContinuousAt (fun b => (gwIsoT_P a₀).ϑ + (gwIsoPa_shape a₀ b).im) a
    exact (Complex.continuous_im.continuousAt.comp hs).const_add _
  have hne : (gwIsoO_P a₀ (gwIsoPa_shape a₀ a)).L ≠ 0 :=
    (gwIsoT_L_pos (gwIsoO_P a₀ (gwIsoPa_shape a₀ a))).ne'
  exact (continuousAt_const.div hL hne).prodMk
    ((continuousAt_const.mul (continuousAt_const.sub hϑ)).div hL hne)

/-- **On the band `|s| ≤ S`, `ψ_{p'(b)}` is the inverse `C_b⁻¹ = gwIsoO_C Q P` of the lift of
the transition map**, `P` the torus data of `a₀` and `Q` the deformed ones at `b`. -/
lemma gwIsoQR_Psi_band (a₀ b : ℂ) (S : ℝ) {ζ : ℂ} (hζ : |ζ.re| ≤ S) :
    gwIsoQ_Psi (gwIsoT_P a₀).L 0 S 0 (gwIsoQR_pp a₀ b) (ζ.re, ζ.im) =
      ((gwIsoO_C (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)) (gwIsoT_P a₀) ζ).re,
        (gwIsoO_C (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)) (gwIsoT_P a₀) ζ).im) := by
  have hP := (gwIsoT_L_pos (gwIsoT_P a₀)).ne'
  have hQ := (gwIsoT_L_pos (gwIsoO_P a₀ (gwIsoPa_shape a₀ b))).ne'
  rw [gwIsoQ_Psi_band 0 S hP 0 _ hζ, gwIsoO_C_re, gwIsoO_C_im]
  simp only [gwIsoQR_pp, Int.cast_zero, zero_mul, add_zero, sub_zero]
  ext
  · simp only; field_simp
  · simp only; field_simp

/-- At the parameter `p'(b)` the length is `L_b - 2`, once `p'(b)₁ ≥ 2ε`. -/
lemma gwIsoQR_len_pp {a₀ b : ℂ} {ε : ℝ} (hε : 0 < ε) (hb : 2 * ε ≤ (gwIsoQR_pp a₀ b).1) :
    gwIsoQR_len (gwIsoT_P a₀).L ε (gwIsoQR_pp a₀ b).1 =
      (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).L - 2 := by
  have hP := (gwIsoT_L_pos (gwIsoT_P a₀)).ne'
  have hQ := (gwIsoT_L_pos (gwIsoO_P a₀ (gwIsoPa_shape a₀ b))).ne'
  rw [gwIsoQR_len, gwIsoQR_h_eq hε hb]
  simp only [gwIsoQR_pp]
  field_simp

end Param

end GWMemoir
