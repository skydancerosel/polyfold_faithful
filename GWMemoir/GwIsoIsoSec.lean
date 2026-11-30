import GWMemoir.GwIsoIsoLoc
import GWMemoir.GwIsoGlueReg
import GWMemoir.GwIsoFullCore

/-!
# The section of `S²` spliced from a map on the torus

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the splicing
isomorphism, pp. 45–47), at the self-node of `sphereNode`: from a map `w : S_a → E` which is
locally `H³` at every point of the torus `S_a`, `0 < |a| < 1/2`, a section `η` of `S²` with
`⊕_a η = w` and `⊖_a η = 0`.

Write `R = φ(|a|)`, `L = R + 2`, `λ = L + iϑ` and `W : ℂ → E` for the lift of `w`
(`gwIsoIS_W`, periodic for `iℤ + λℤ`).  With `b(x) = β(x - 1 - R/2)` and
`n = b² + (1 - b)² ≥ 1/2`, the weight

  `m(x) = b(x)/n(x) · (1 - b(x + L))/n(x + L)`

is smooth, vanishes for `|x| ≥ R/2 + 2`, and satisfies `b m(x) + (1 - b) m(x - L) = 1` and
`(1 - b) m(x) = b m(x - L)` on `[-R/2, 3R/2 + 2]` (`gwIsoIS_m_glue`, `gwIsoIS_m_anti`).  Put
`c = ∫₀¹ W(L/2 + it) dt` and `η̂(ζ) = c + m(Re ζ) (W(ζ) - c)`; the section is
`η(χ⁻¹(e^{-2πζ})) = η̂(ζ)`, `η(±e₂) = c` (`gwIsoIS_eta`).

* `gwIsoIS_sobInvAt_W`: the lift is locally `H³` at every point of `ℂ`.
* `gwIsoIS_eta_chi`, `gwIsoIS_eta_sig`: the readings of `η` in `χ` and `σ`.
* `gwIsoIS_eta_nhds_pt2`, `gwIsoIS_eta_nhds_neg`: `η = c` near `±e₂`.
* **`gwIsoIS_sobInvHloc`**: `η` is locally `H³` at every point of `S²`; `gwIsoIS_continuous`.
* **`gwIsoIS_Gl`**, **`gwIsoIS_u`**: `⊕_a η = w`.
* **`gwIsoIS_antiC`**: the anti-gluing of the readings of `η` with the constant `c = η(e₂)`
  vanishes identically.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The weight `m` -/

section Weight

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (R : ℝ)

/-- `b(x) = β(x - 1 - R/2)`, the cut-off of the gluing read in `ζ = s + 1 + it`. -/
def gwIsoIS_b (β : ℝ → ℝ) (R x : ℝ) : ℝ := β (x - 1 - R / 2)

/-- `n = b² + (1 - b)²`. -/
def gwIsoIS_n (β : ℝ → ℝ) (R x : ℝ) : ℝ := gwIsoIS_b β R x ^ 2 + (1 - gwIsoIS_b β R x) ^ 2

/-- **The weight** `m(x) = b(x)/n(x) · (1 - b(x + L))/n(x + L)`, `L = R + 2`. -/
def gwIsoIS_m (β : ℝ → ℝ) (R x : ℝ) : ℝ :=
  gwIsoIS_b β R x / gwIsoIS_n β R x *
    ((1 - gwIsoIS_b β R (x + (R + 2))) / gwIsoIS_n β R (x + (R + 2)))

lemma gwIsoIS_n_pos (x : ℝ) : 0 < gwIsoIS_n β R x := by
  unfold gwIsoIS_n
  nlinarith [sq_nonneg (gwIsoIS_b β R x - 1 / 2)]

include hβ in
lemma gwIsoIS_contDiff_b : ContDiff ℝ ∞ (gwIsoIS_b β R) :=
  hβ.smooth.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)

include hβ in
lemma gwIsoIS_contDiff_n : ContDiff ℝ ∞ (gwIsoIS_n β R) :=
  ((gwIsoIS_contDiff_b hβ R).pow 2).add ((contDiff_const.sub (gwIsoIS_contDiff_b hβ R)).pow 2)

include hβ in
lemma gwIsoIS_contDiff_m : ContDiff ℝ ∞ (gwIsoIS_m β R) := by
  have hb := gwIsoIS_contDiff_b hβ R
  have hn := gwIsoIS_contDiff_n hβ R
  have hs : ContDiff ℝ ∞ fun x : ℝ => x + (R + 2) := contDiff_id.add contDiff_const
  exact (hb.div hn fun x => (gwIsoIS_n_pos R x).ne').mul
    ((contDiff_const.sub (hb.comp hs)).div (hn.comp hs) fun x => (gwIsoIS_n_pos R _).ne')

include hβ in
lemma gwIsoIS_b_one {x : ℝ} (hx : x ≤ R / 2) : gwIsoIS_b β R x = 1 :=
  hβ.one_of_le _ (by linarith)

include hβ in
lemma gwIsoIS_b_zero {x : ℝ} (hx : R / 2 + 2 ≤ x) : gwIsoIS_b β R x = 0 :=
  hβ.zero_of_ge (by linarith)

lemma gwIsoIS_n_of_b {x : ℝ} (h : gwIsoIS_b β R x = 1 ∨ gwIsoIS_b β R x = 0) :
    gwIsoIS_n β R x = 1 := by
  unfold gwIsoIS_n; rcases h with h | h <;> rw [h] <;> norm_num

include hβ in
lemma gwIsoIS_m_of_ge {x : ℝ} (hx : -(R / 2) ≤ x) :
    gwIsoIS_m β R x = gwIsoIS_b β R x / gwIsoIS_n β R x := by
  have h0 : gwIsoIS_b β R (x + (R + 2)) = 0 := gwIsoIS_b_zero hβ R (by linarith)
  rw [gwIsoIS_m, h0, gwIsoIS_n_of_b R (Or.inr h0)]
  ring

include hβ in
lemma gwIsoIS_m_of_le {x : ℝ} (hx : x ≤ R / 2) :
    gwIsoIS_m β R x =
      (1 - gwIsoIS_b β R (x + (R + 2))) / gwIsoIS_n β R (x + (R + 2)) := by
  have h1 : gwIsoIS_b β R x = 1 := gwIsoIS_b_one hβ R hx
  rw [gwIsoIS_m, h1, gwIsoIS_n_of_b R (Or.inl h1)]
  ring

include hβ in
lemma gwIsoIS_m_hi {x : ℝ} (hR : 0 ≤ R) (hx : R / 2 + 2 ≤ x) : gwIsoIS_m β R x = 0 := by
  rw [gwIsoIS_m_of_ge hβ R (by linarith), gwIsoIS_b_zero hβ R hx, zero_div]

include hβ in
lemma gwIsoIS_m_lo {x : ℝ} (hR : 0 ≤ R) (hx : x ≤ -(R / 2) - 2) : gwIsoIS_m β R x = 0 := by
  rw [gwIsoIS_m_of_le hβ R (by linarith), gwIsoIS_b_one hβ R (by linarith), sub_self, zero_div]

include hβ in
/-- `m(x - L) = (1 - b(x))/n(x)` for `x ≤ 3R/2 + 2`. -/
lemma gwIsoIS_m_sub {x : ℝ} (hx : x ≤ 3 * R / 2 + 2) :
    gwIsoIS_m β R (x - (R + 2)) = (1 - gwIsoIS_b β R x) / gwIsoIS_n β R x := by
  rw [gwIsoIS_m_of_le hβ R (by linarith), sub_add_cancel]

include hβ in
/-- **`b m(x) + (1 - b) m(x - L) = 1`** on `[-R/2, 3R/2 + 2]`. -/
lemma gwIsoIS_m_glue {x : ℝ} (h1 : -(R / 2) ≤ x) (h2 : x ≤ 3 * R / 2 + 2) :
    gwIsoIS_b β R x * gwIsoIS_m β R x +
      (1 - gwIsoIS_b β R x) * gwIsoIS_m β R (x - (R + 2)) = 1 := by
  rw [gwIsoIS_m_of_ge hβ R h1, gwIsoIS_m_sub hβ R h2]
  have hn := (gwIsoIS_n_pos (β := β) R x).ne'
  field_simp
  rw [gwIsoIS_n]

include hβ in
/-- **`(1 - b) m(x) = b m(x - L)`** on `[-R/2, 3R/2 + 2]`. -/
lemma gwIsoIS_m_anti {x : ℝ} (h1 : -(R / 2) ≤ x) (h2 : x ≤ 3 * R / 2 + 2) :
    (1 - gwIsoIS_b β R x) * gwIsoIS_m β R x =
      gwIsoIS_b β R x * gwIsoIS_m β R (x - (R + 2)) := by
  rw [gwIsoIS_m_of_ge hβ R h1, gwIsoIS_m_sub hβ R h2]
  ring

end Weight

/-! ## 2. The lift of a map on the torus -/

section Lift

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

/-- **The lift of `w : S_a → E` to `ℂ`**, `ζ ↦ w(Φ_a⁻¹(π(ζ)))`. -/
def gwIsoIS_W (w : (gwIsoT_surf ha0 ha).S → E) (ζ : ℂ) : E :=
  w ((gwIsoT_e ha0 ha).symm (gwIsoT_pi (gwIsoT_P a) ζ))

variable {ha0 ha}

lemma gwIsoIS_W_add (w : (gwIsoT_surf ha0 ha).S → E) (ζ d : ℂ)
    (hd : gwIsoT_pi (gwIsoT_P a) d = 0) : gwIsoIS_W ha0 ha w (ζ + d) = gwIsoIS_W ha0 ha w ζ := by
  simp only [gwIsoIS_W, map_add, hd, add_zero]

lemma gwIsoIS_pi_I : gwIsoT_pi (gwIsoT_P a) Complex.I = 0 :=
  (gwIsoT_pi_eq_zero_iff _ _).2 ⟨1, 0, by simp⟩

lemma gwIsoIS_pi_intI (n : ℤ) : gwIsoT_pi (gwIsoT_P a) (n * Complex.I) = 0 := by
  rw [← zsmul_eq_mul, map_zsmul, gwIsoIS_pi_I, smul_zero]

lemma gwIsoIS_W_sub_lam (w : (gwIsoT_surf ha0 ha).S → E) (ζ : ℂ) :
    gwIsoIS_W ha0 ha w (ζ - gwIsoG_lam a) = gwIsoIS_W ha0 ha w ζ := by
  rw [sub_eq_add_neg]
  exact gwIsoIS_W_add w ζ _ (by rw [map_neg, gwIsoG_pi_lam, neg_zero])

/-- **The lift is locally `H³` at every point of `ℂ`.** -/
theorem gwIsoIS_sobInvAt_W {w : (gwIsoT_surf ha0 ha).S → E} (hw : ∀ x, SobInvHloc 3 w x)
    (ζ : ℂ) : SobInvAt sobInv_Lℂ 3 (gwIsoIS_W ha0 ha w) ζ := by
  set x : (gwIsoT_surf ha0 ha).S := (gwIsoT_e ha0 ha).symm (gwIsoT_pi (gwIsoT_P a) ζ)
  set v₀ := extChartAt 𝓘(ℝ, E2) x x
  have h1 : SobInvAt sobInv_LE2 3 (fun v => gwIsoIS_W ha0 ha w (gwIsoT_E.symm v)) v₀ := by
    have := hw x
    unfold SobInvHloc at this
    refine this.congr (Eventually.of_forall fun v => ?_)
    simp only [comp_apply, gwIsoG_extChart_symm]
    rfl
  have hpi : gwIsoT_pi (gwIsoT_P a) (gwIsoT_E.symm v₀) = gwIsoT_pi (gwIsoT_P a) ζ := by
    have := (extChartAt 𝓘(ℝ, E2) x).left_inv (mem_extChartAt_source x)
    rw [gwIsoG_extChart_symm] at this
    exact (gwIsoT_e ha0 ha).symm.injective this
  set ζ₀ := gwIsoT_E.symm v₀
  have h2 : SobInvAt sobInv_Lℂ 3 (gwIsoIS_W ha0 ha w) ζ₀ := by
    have := h1.comp (L₁ := sobInv_Lℂ) (ψ := fun ζ => gwIsoT_E ζ)
      (φ := fun v => gwIsoT_E.symm v) (w := ζ₀) (by simp [ζ₀])
      (Eventually.of_forall fun ζ =>
        ⟨gwIsoT_E.toContinuousLinearEquiv.contDiff.contDiffAt, by simp,
          (gwIsoT_E.symm.toContinuousLinearEquiv : E2 →L[ℝ] ℂ).differentiableAt⟩)
    refine this.congr (Eventually.of_forall fun ζ => ?_)
    simp
  have h3 := h2.comp (L₁ := sobInv_Lℂ) (ψ := fun ξ => ξ + (ζ₀ - ζ))
    (φ := fun ξ => ξ - (ζ₀ - ζ)) (w := ζ) (by ring)
    (Eventually.of_forall fun ξ =>
      ⟨(contDiff_id.add contDiff_const).contDiffAt, by ring, differentiableAt_id.sub_const _⟩)
  refine h3.congr (Eventually.of_forall fun ξ => ?_)
  simp only [comp_apply]
  exact gwIsoIS_W_add w ξ _ (by rw [map_sub, hpi, sub_self])

end Lift

/-! ## 3. The section `η` -/

section Eta

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (β : ℝ → ℝ)

/-- **The constant** `c = ∫₀¹ W(L/2 + it) dt`, the circle average of the lift at the middle. -/
def gwIsoIS_c (w : (gwIsoT_surf ha0 ha).S → E) : E :=
  ∫ t in Ioc (0 : ℝ) 1, gwIsoIS_W ha0 ha w ⟨(gwIsoT_P a).L / 2, t⟩

/-- **`η̂(ζ) = c + m(Re ζ) (W(ζ) - c)`.** -/
def gwIsoIS_hat (w : (gwIsoT_surf ha0 ha).S → E) (ζ : ℂ) : E :=
  gwIsoIS_c ha0 ha w + gwIsoIS_m β (glLength a) ζ.re • (gwIsoIS_W ha0 ha w ζ - gwIsoIS_c ha0 ha w)

open Classical in
/-- **The spliced section**: `η(±e₂) = c`, and `η(y) = η̂(-log(χ(y))/2π)` otherwise. -/
def gwIsoIS_eta (w : (gwIsoT_surf ha0 ha).S → E) (y : S2) : E :=
  if y = pt 2 ∨ y = -pt 2 then gwIsoIS_c ha0 ha w
  else gwIsoIS_hat ha0 ha β w (-(Complex.log (nodeU_chart y)) / (2 * Real.pi))

variable {ha0 ha β} {w : (gwIsoT_surf ha0 ha).S → E}

local notation "W" => gwIsoIS_W ha0 ha w
local notation "cc" => gwIsoIS_c ha0 ha w
local notation "hh" => gwIsoIS_hat ha0 ha β w
local notation "ee" => gwIsoIS_eta ha0 ha β w

lemma gwIsoIS_hat_add_I (ζ : ℂ) (n : ℤ) : hh (ζ + n * Complex.I) = hh ζ := by
  have hre : (ζ + n * Complex.I).re = ζ.re := by simp
  simp only [gwIsoIS_hat, hre, gwIsoIS_W_add w ζ _ (gwIsoIS_pi_intI n)]

lemma gwIsoIS_hat_sub_lam (ζ : ℂ) :
    hh (ζ - gwIsoG_lam a) =
      cc + gwIsoIS_m β (glLength a) (ζ.re - (glLength a + 2)) • (W ζ - cc) := by
  have hre : (ζ - gwIsoG_lam a).re = ζ.re - (glLength a + 2) := by
    rw [Complex.sub_re, gwIsoG_lam_re ha0 ha]
  simp only [gwIsoIS_hat, hre, gwIsoIS_W_sub_lam]

lemma gwIsoIS_hat_hi (hβ : IsCutoff β) {ζ : ℂ} (h : glLength a / 2 + 2 ≤ ζ.re) : hh ζ = cc := by
  rw [gwIsoIS_hat, gwIsoIS_m_hi hβ _ (by linarith [four_lt_glLength ha0 ha]) h, zero_smul,
    add_zero]

lemma gwIsoIS_hat_lo (hβ : IsCutoff β) {ζ : ℂ} (h : ζ.re ≤ -(glLength a / 2) - 2) :
    hh ζ = cc := by
  rw [gwIsoIS_hat, gwIsoIS_m_lo hβ _ (by linarith [four_lt_glLength ha0 ha]) h, zero_smul,
    add_zero]

lemma gwIsoIS_hat_log (ζ : ℂ) :
    hh (-(Complex.log (Complex.exp (-2 * Real.pi * ζ))) / (2 * Real.pi)) = hh ζ := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (Complex.exp_log (Complex.exp_ne_zero (-2 * Real.pi * ζ)))
  have e : -(Complex.log (Complex.exp (-2 * Real.pi * ζ))) / (2 * Real.pi) =
      ζ + ((-n : ℤ) : ℂ) * Complex.I := by
    rw [hn]; push_cast; field_simp; ring
  rw [e, gwIsoIS_hat_add_I]

lemma gwIsoIS_eta_pt2 : ee (pt 2) = cc := if_pos (Or.inl rfl)

lemma gwIsoIS_eta_neg : ee (-pt 2) = cc := if_pos (Or.inr rfl)

lemma gwIsoIS_eta_of_ne {y : S2} (h2 : y ≠ pt 2) (hn : y ≠ -pt 2) :
    ee y = hh (-(Complex.log (nodeU_chart y)) / (2 * Real.pi)) :=
  if_neg (by tauto)

/-- **The reading of `η` in `χ`**: `η(χ⁻¹(e^{-2πζ})) = η̂(ζ)`. -/
lemma gwIsoIS_eta_chi (ζ : ℂ) :
    ee (nodeU_chart.symm (Complex.exp (-2 * Real.pi * ζ))) = hh ζ := by
  have hu := Complex.exp_ne_zero (-2 * Real.pi * ζ)
  rw [gwIsoIS_eta_of_ne (sobInv_chi_symm_ne_pt2 hu) (nodeSa_chi_symm_ne _), nodeSa_chi_chi_symm,
    gwIsoIS_hat_log]

/-- **The reading of `η` in `σ`**: `η(σ⁻¹(e^{2πζ})) = η̂(ζ)`. -/
lemma gwIsoIS_eta_sig (ζ : ℂ) :
    ee (sig.symm (Complex.exp (2 * Real.pi * ζ))) = hh ζ := by
  rw [gwIsoG_sig_symm_eq (Complex.exp_ne_zero _), ← Complex.exp_neg,
    show -(2 * (Real.pi : ℂ) * ζ) = -2 * Real.pi * ζ by ring, gwIsoIS_eta_chi]

/-- The positive reading of `Ψ`: `h⁺(s, t) = η̂(s + 1 + it)`. -/
lemma gwIsoIS_hp (s : ℝ) (hs : 0 ≤ s) (t : ℝ) :
    gwIsoG_hp ee (⟨s, hs⟩, (t : S1)) = hh ⟨s + 1, t⟩ := by
  simp only [gwIsoG_hp, gwIsoG_ep_coe]
  exact gwIsoIS_eta_chi _

/-- The negative reading of `Ψ`: `h⁻(s', t') = η̂(s' - 1 + it')`. -/
lemma gwIsoIS_hm (s : ℝ) (hs : s ≤ 0) (t : ℝ) :
    gwIsoG_hm ee (⟨s, hs⟩, (t : S1)) = hh ⟨s - 1, t⟩ := by
  simp only [gwIsoG_hm]
  rw [← AddCircle.coe_neg, gwIsoG_ep_coe]
  have e : -2 * (Real.pi : ℂ) * (⟨-s + 1, -t⟩ : ℂ) = 2 * Real.pi * (⟨s - 1, t⟩ : ℂ) := by
    apply Complex.ext
    · simp; ring
    · simp
  rw [e]
  exact gwIsoIS_eta_sig _

/-! ### The glued map and the anti-gluing -/

variable (hβ : IsCutoff β)

include hβ in
/-- **The reading `gwIsoG_Gl` of `⊕_a η` is the lift `W`** on `-R/2 ≤ Re ζ ≤ 3R/2 + 2`. -/
theorem gwIsoIS_Gl {ζ : ℂ} (h1 : -(glLength a / 2) ≤ ζ.re) (h2 : ζ.re ≤ 3 * glLength a / 2 + 2) :
    gwIsoG_Gl β a ee ζ = W ζ := by
  have hK : sig.symm (Complex.exp (-2 * Real.pi * (gwIsoG_lam a - ζ))) =
      sig.symm (Complex.exp (2 * Real.pi * (ζ - gwIsoG_lam a))) := by
    congr 2; ring
  rw [gwIsoG_Gl, gwIsoIS_eta_chi, hK, gwIsoIS_eta_sig, gwIsoIS_hat_sub_lam, gwIsoIS_hat]
  have e := gwIsoIS_m_glue hβ (glLength a) h1 h2
  simp only [gwIsoIS_b] at e
  set V := W ζ - cc
  set b := β (ζ.re - 1 - glLength a / 2)
  calc b • (cc + gwIsoIS_m β (glLength a) ζ.re • V) +
        (1 - b) • (cc + gwIsoIS_m β (glLength a) (ζ.re - (glLength a + 2)) • V)
      = cc + (b * gwIsoIS_m β (glLength a) ζ.re +
          (1 - b) * gwIsoIS_m β (glLength a) (ζ.re - (glLength a + 2))) • V := by
        have hc : b • cc + (1 - b) • cc = cc := by rw [← add_smul, add_sub_cancel, one_smul]
        simp only [smul_add, smul_smul, add_smul]
        rw [add_add_add_comm, hc]
    _ = W ζ := by rw [e, one_smul, add_sub_cancel]

include hβ in
/-- **`⊕_a η = w`** on the torus `S_a`. -/
theorem gwIsoIS_u (x : (gwIsoT_surf ha0 ha).S) : gwIsoG_u β a ee x = w x := by
  set L := (gwIsoT_P a).L
  have hL : L = glLength a + 2 := gwIsoT_P_L ha0 ha
  have hL0 : 0 < L := gwIsoT_L_pos _
  have hR := four_lt_glLength ha0 ha
  set ζ₁ := gwIsoT_lift (gwIsoT_P a) (gwIsoT_e ha0 ha x)
  set n : ℤ := ⌊ζ₁.re / L⌋
  set ζ := ζ₁ - n * gwIsoG_lam a
  have hre : ζ.re = ζ₁.re - n * L := by
    simp only [ζ, Complex.sub_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      zero_mul, sub_zero]
    rfl
  have hn1 : (n : ℝ) ≤ ζ₁.re / L := Int.floor_le _
  have hn2 : ζ₁.re / L < n + 1 := Int.lt_floor_add_one _
  have h0 : 0 ≤ ζ.re := by
    rw [hre]; have := (le_div_iff₀ hL0).1 hn1; linarith
  have hlt : ζ.re < L := by
    rw [hre]; have := (div_lt_iff₀ hL0).1 hn2; linarith
  have hx : (gwIsoT_e ha0 ha).symm (gwIsoT_pi (gwIsoT_P a) ζ) = x := by
    rw [gwIsoG_pi_sub_zsmul, gwIsoT_pi_lift]
    exact (gwIsoT_e ha0 ha).symm_apply_apply x
  have e1 := gwIsoG_lift_eq (η := ee) hβ ha0 ha (ζ := ζ) (by linarith) hlt
  rw [gwIsoIS_Gl hβ (by linarith) (by linarith)] at e1
  simp only [gwIsoG_lift, gwIsoIS_W, hx] at e1
  exact e1

include hβ in
/-- **The anti-gluing of the readings of `η` vanishes identically**, with the constant
`c = η(e₂)`, at the length `R = φ(|a|)` and twist `ϑ_a` of the readings of `Ψ`. -/
theorem gwIsoIS_antiC (s t : ℝ) :
    gwIsoFC_antiC β (glLength a) (glTwist a) (ee (pt 2)) (gwIsoG_hp ee, gwIsoG_hm ee)
      (s, (t : S1)) = 0 := by
  set R := glLength a
  have hR := four_lt_glLength ha0 ha
  rw [gwIsoIS_eta_pt2]
  have hsh : sh R (glTwist a) (s, (t : S1)) = (s - R, ((t - glTwist a : ℝ) : S1)) := by
    simp only [sh, AddCircle.coe_sub]
  simp only [gwIsoFC_antiC]
  rw [hsh]
  rcases lt_or_ge s 0 with hs | hs
  · rw [βa_one hβ (by linarith), sub_self, neg_zero, zero_smul, zero_add, one_smul,
      extN_of_nonpos _ (by linarith : s - R ≤ 0), gwIsoIS_hm,
      gwIsoIS_hat_lo hβ (by simp only; linarith), sub_self]
  rcases le_or_gt s R with hs' | hs'
  · rw [extP_of_nonneg _ hs, gwIsoIS_hp, extN_of_nonpos _ (by linarith : s - R ≤ 0), gwIsoIS_hm]
    have hlam : (⟨s - R - 1, t - glTwist a⟩ : ℂ) = ⟨s + 1, t⟩ - gwIsoG_lam a := by
      apply Complex.ext
      · simp only [Complex.sub_re, gwIsoG_lam_re ha0 ha]; ring
      · simp [gwIsoG_lam, gwIsoT_P]
    rw [hlam, gwIsoIS_hat_sub_lam, gwIsoIS_hat]
    have e := gwIsoIS_m_anti hβ R (x := s + 1) (by linarith) (by linarith)
    simp only [gwIsoIS_b, add_sub_cancel_right] at e
    have hb : βa β R s = β (s - R / 2) := rfl
    rw [hb]
    simp only [add_sub_cancel_left, smul_smul]
    rw [← add_smul]
    have e' : -(1 - β (s - R / 2)) * gwIsoIS_m β R (s + 1) +
        β (s - R / 2) * gwIsoIS_m β R (s + 1 - (R + 2)) = 0 := by
      linarith
    rw [e', zero_smul]
  · rw [βa_zero hβ (by linarith), zero_smul, add_zero, sub_zero, extP_of_nonneg _ hs,
      gwIsoIS_hp, gwIsoIS_hat_hi hβ (by simp only; linarith), sub_self, smul_zero]

/-! ### `η` near the nodal points -/

lemma gwIsoIS_re_log (u : ℂ) :
    (-(Complex.log u) / (2 * Real.pi)).re = -Real.log ‖u‖ / (2 * Real.pi) := by
  rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
    Complex.div_ofReal_re, Complex.neg_re, Complex.log_re]

/-- The radius `e^{-2π(R/2 + 2)}`. -/
def gwIsoIS_r (a : ℂ) : ℝ := Real.exp (-(2 * Real.pi) * (glLength a / 2 + 2))

lemma gwIsoIS_r_pos : 0 < gwIsoIS_r a := Real.exp_pos _

lemma gwIsoIS_re_hi {u : ℂ} (hu0 : u ≠ 0) (hu : ‖u‖ < gwIsoIS_r a) :
    glLength a / 2 + 2 ≤ (-(Complex.log u) / (2 * Real.pi)).re := by
  rw [gwIsoIS_re_log, le_div_iff₀ (by positivity)]
  have h := Real.log_lt_log (norm_pos_iff.2 hu0) hu
  rw [gwIsoIS_r, Real.log_exp] at h
  linarith

lemma gwIsoIS_re_lo {u : ℂ} (hu0 : u ≠ 0) (hu : ‖u⁻¹‖ < gwIsoIS_r a) :
    (-(Complex.log u) / (2 * Real.pi)).re ≤ -(glLength a / 2) - 2 := by
  rw [gwIsoIS_re_log, div_le_iff₀ (by positivity)]
  have h := Real.log_lt_log (norm_pos_iff.2 (inv_ne_zero hu0)) hu
  rw [gwIsoIS_r, Real.log_exp, norm_inv, Real.log_inv] at h
  linarith

include hβ in
/-- **`η = c` near `e₂`.** -/
theorem gwIsoIS_eta_nhds_pt2 : ∀ᶠ y in 𝓝 (pt 2), ee y = cc := by
  have hs : pt 2 ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff _).2 nodeSa_pt2_ne_neg
  have h0 : nodeU_chart (pt 2) = 0 := (nodeSa_chi_eq_zero_iff nodeSa_pt2_ne_neg).2 rfl
  have h1 : ∀ᶠ y in 𝓝 (pt 2), ‖nodeU_chart y‖ < gwIsoIS_r a := by
    refine (nodeU_chart.continuousAt hs).eventually (p := fun u => ‖u‖ < gwIsoIS_r a) ?_
    rw [h0]
    exact (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using gwIsoIS_r_pos)
  filter_upwards [h1] with y hy
  by_cases h : y = pt 2 ∨ y = -pt 2
  · exact if_pos h
  push Not at h
  rw [gwIsoIS_eta_of_ne h.1 h.2]
  have hu0 : nodeU_chart y ≠ 0 := fun e => h.1 ((nodeSa_chi_eq_zero_iff h.2).1 e)
  exact gwIsoIS_hat_hi hβ (gwIsoIS_re_hi hu0 hy)

include hβ in
/-- **`η = c` near `-e₂`.** -/
theorem gwIsoIS_eta_nhds_neg : ∀ᶠ y in 𝓝 (-pt 2), ee y = cc := by
  have hs : -pt 2 ∈ sig.source := (mem_sig_source_iff _).2 nodeSa_pt2_ne_neg.symm
  have h1 : ∀ᶠ y in 𝓝 (-pt 2), ‖sig y‖ < gwIsoIS_r a := by
    refine (sig.continuousAt hs).eventually (p := fun u => ‖u‖ < gwIsoIS_r a) ?_
    rw [nodeSa_sig_neg_pt2]
    exact (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using gwIsoIS_r_pos)
  filter_upwards [h1] with y hy
  by_cases h : y = pt 2 ∨ y = -pt 2
  · exact if_pos h
  push Not at h
  rw [gwIsoIS_eta_of_ne h.1 h.2]
  have hu0 : nodeU_chart y ≠ 0 := fun e => h.1 ((nodeSa_chi_eq_zero_iff h.2).1 e)
  rw [nodeSa_sig_eq_inv h.2 h.1] at hy
  exact gwIsoIS_hat_lo hβ (gwIsoIS_re_lo hu0 hy)

/-! ### Regularity -/

variable {hβ} in
include hβ in
/-- **`η̂` is locally `H³` at every point of `ℂ`.** -/
theorem gwIsoIS_sobInvAt_hat (hw : ∀ x, SobInvHloc 3 w x) (ζ : ℂ) :
    SobInvAt sobInv_Lℂ 3 hh ζ := by
  have h1 : SobInvAt sobInv_Lℂ 3 (fun ζ => W ζ - cc) ζ :=
    ((gwIsoIS_sobInvAt_W hw ζ).add (sobInvAt_const sobInv_Lℂ (-cc) ζ)).congr
      (Eventually.of_forall fun _ => by simp [sub_eq_add_neg])
  have h2 := h1.smul (h := fun ζ => gwIsoIS_m β (glLength a) ζ.re)
    (Eventually.of_forall fun _ =>
      ((gwIsoIS_contDiff_m hβ _).comp Complex.reCLM.contDiff).contDiffAt)
  exact ((sobInvAt_const sobInv_Lℂ cc ζ).add h2).congr (Eventually.of_forall fun _ => rfl)

/-- A map equal to a constant near `y` is locally `H³` at `y`. -/
lemma gwIsoIS_sobInvHloc_const {F : S2 → E} {y : S2} {q : E} (h : ∀ᶠ z in 𝓝 y, F z = q) :
    SobInvHloc 3 F y := by
  unfold SobInvHloc
  refine (sobInvAt_const sobInv_LE2 q _).congr ?_
  have hc := continuousAt_extChartAt_symm (I := 𝓘(ℝ, E2)) y
  rw [ContinuousAt, extChartAt_to_inv] at hc
  filter_upwards [hc.eventually h] with v hv
  exact hv.symm

include hβ in
/-- **`η` is locally `H³` at every point of `S²`.** -/
theorem gwIsoIS_sobInvHloc (hw : ∀ x, SobInvHloc 3 w x) (y : S2) : SobInvHloc 3 ee y := by
  by_cases h2 : y = pt 2
  · subst h2; exact gwIsoIS_sobInvHloc_const (gwIsoIS_eta_nhds_pt2 hβ)
  by_cases hn : y = -pt 2
  · subst hn; exact gwIsoIS_sobInvHloc_const (gwIsoIS_eta_nhds_neg hβ)
  rw [sobInvHloc_iff_hol (-1) (by norm_num) ((nodeSa_mem_chi_source_iff y).2 hn)]
  set u₀ := nodeU_chart y
  have hu0 : u₀ ≠ 0 := fun e => h2 ((nodeSa_chi_eq_zero_iff hn).1 e)
  set ζ₀ : ℂ := -(Complex.log u₀) / (2 * Real.pi)
  set p₀ : ℝ × ℝ := (ζ₀.re, ζ₀.im)
  have hLp : ∀ p : ℝ × ℝ, sobInv_Lℂ p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := fun p => by
    rw [sobInv_Lℂ, Complex.equivRealProdCLM_symm_apply]
  have hexp : expPolar p₀ = u₀ := by
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [expPolar, show ((p₀.1 : ℂ) + (p₀.2 : ℂ) * Complex.I) = ζ₀ from Complex.re_add_im ζ₀]
    rw [show -2 * (Real.pi : ℂ) * ζ₀ = Complex.log u₀ by simp only [ζ₀]; field_simp,
      Complex.exp_log hu0]
  have hc : SobInvAt saGL 3 ((ee ∘ nodeU_chart.symm) ∘ expPolar) p₀ := by
    have := (gwIsoIS_sobInvAt_hat (hβ := hβ) hw (sobInv_Lℂ p₀)).comp (L₁ := saGL)
      (ψ := fun p => sobInv_Lℂ p) (φ := fun ζ => sobInv_Lℂ.symm ζ) (w := p₀) rfl
      (Eventually.of_forall fun p => ⟨sobInv_Lℂ.contDiff.contDiffAt, by simp,
        (sobInv_Lℂ.symm : ℂ →L[ℝ] ℝ × ℝ).differentiableAt⟩)
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [comp_apply, hLp]
    exact (gwIsoIS_eta_chi _).symm
  have := saG_sobInvAt_expPolar hc
  rw [hexp] at this
  exact this

include hβ in
theorem gwIsoIS_continuous (hw : ∀ x, SobInvHloc 3 w x) : Continuous ee :=
  continuous_iff_continuousAt.2 fun y => (gwIsoIS_sobInvHloc hβ hw y).continuousAt

end Eta

end GWMemoir
