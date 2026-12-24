import GWMemoir.G3B1

/-!
# The fixed form near the node, and the values of the multisection on the node chart for small `a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 and §3.6, at the self-node
of `sphereNode`.  Data: the scalar data `N` of `GWMemoir.G3A0`.

For `Re τ ≥ h₀` the cut-off `kap_τ` is a bump function around the marked point, of radius
`rad < 1/4`, in the coordinate `ζ = s + it`.  The neck of `S_a` occupies `1 ≤ s ≤ R(a) + 1`; so the
form is supported away from the neck, and it does not depend on `a`.

* `g3b_Pb`: the `i`-periodic bump function on `ℂ`; `g3b_kap_pi`: `kap_τ(π_τ ζ)` is its value at `ζ`
  for `|Re ζ| ≤ Re τ / 2`.
* **`g3b_x0_exists`**: there is `x₀ ∈ X¹`, a smooth point, with the reading `g3b_Pb • e₀`.
* **`g3b_x0_core`**: `x₀` lies in the hat core over every `a`, `0 < |a| < 1/2`;
  **`g3b_x0_H`**: `H_a(x₀) = kap_{τ(a)} e₀` when `Re τ(a) ≥ h₀`.  No condition on the radius beyond
  `rad < 1/4` is used.
* `g3b_x0_act`: the generator of `ℤ/2` sends `x₀` to `-x₀`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The cut-off as a function of the shape in `ℂ`, and the periodic bump function -/

section Bump

variable (N : G3Num)

/-- `kap`, with `0` for `Re τ ≤ 0`. -/
def g3b_kapF (τ : ℂ) (t : G1yaT) : ℝ := if h : 0 < τ.re then N.kap ⟨τ, h⟩ t else 0

lemma g3b_kapF_sh (τ : G1ybSh) (t : G1yaT) : g3b_kapF N τ.1 t = N.kap τ t := dif_pos τ.2

/-- A smooth function `K` with `kap_τ([u], [v]) = K(τ, u, v)`. -/
lemma g3b_kapF_smooth : ∃ K : ℂ × ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ K {z | 0 < z.1.re} ∧
    ∀ τ : ℂ, 0 < τ.re → ∀ p, g3b_kapF N τ (g1ya_mk p) = K (τ, p) := by
  obtain ⟨K, hK, h⟩ := N.kap_smooth
  exact ⟨K, hK, fun τ hτ p => (g3b_kapF_sh N ⟨τ, hτ⟩ _).trans (h ⟨τ, hτ⟩ p)⟩

/-- **The `i`-periodic bump function.** -/
def g3b_Pb (ζ : ℂ) : ℝ := N.bump ‖(⟨ζ.re, ζ.im - round ζ.im⟩ : ℂ)‖

lemma g3b_abs_round (x : ℝ) {n : ℤ} (h : |x - n| ≤ 1 / 2) : |x - n| = |x - round x| := by
  refine le_antisymm ?_ (round_le x n)
  by_cases hn : round x = n
  · rw [hn]
  · have h1 : (1 : ℝ) ≤ |((round x - n : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hn)
    have h2 : |((round x - n : ℤ) : ℝ)| ≤ |x - n| + |x - round x| := by
      push_cast
      rw [show (round x : ℝ) - n = (x - n) - (x - round x) by ring]
      exact abs_sub _ _
    linarith

lemma g3b_norm_congr {x y y' : ℝ} (h : |y| = |y'|) : ‖(⟨x, y⟩ : ℂ)‖ = ‖(⟨x, y'⟩ : ℂ)‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
  simp only [← sq_abs y, h, sq_abs]

lemma g3b_Pb_of {ζ : ℂ} {n : ℤ} (h : |ζ.im - n| ≤ 1 / 2) :
    g3b_Pb N ζ = N.bump ‖ζ - n * Complex.I‖ := by
  have e : ζ - n * Complex.I = ⟨ζ.re, ζ.im - n⟩ := Complex.ext (by simp) (by simp)
  rw [g3b_Pb, e, g3b_norm_congr (g3b_abs_round _ h)]

lemma g3b_Pb_neg (ζ : ℂ) : g3b_Pb N (-ζ) = g3b_Pb N ζ := by
  have h := abs_sub_round ζ.im
  have h1 : |(-ζ).im - ((-round ζ.im : ℤ) : ℝ)| ≤ 1 / 2 := by
    rw [Complex.neg_im, Int.cast_neg, ← neg_add', ← sub_eq_add_neg, abs_neg]
    exact h
  rw [g3b_Pb_of N h1, g3b_Pb_of N h]
  congr 1
  rw [← norm_neg]
  congr 1
  push_cast
  ring

lemma g3b_Pb_zero {ζ : ℂ} (h : N.rad ≤ |ζ.re|) : g3b_Pb N ζ = 0 :=
  N.bump_supp _ (h.trans (Complex.abs_re_le_norm ⟨ζ.re, ζ.im - round ζ.im⟩))

lemma g3b_pi_intI (τ : G1ybSh) (n : ℤ) : g1yb_pi τ (n * Complex.I) = 0 :=
  (g1yb_pi_eq_zero_iff τ _).2 ⟨0, n, by simp⟩

lemma g3b_pi_self (τ : G1ybSh) : g1yb_pi τ τ.1 = 0 :=
  (g1yb_pi_eq_zero_iff τ _).2 ⟨1, 0, by simp⟩

/-- **`kap_τ(π_τ ζ)` for `|Re ζ| ≤ Re τ / 2`, `Re τ ≥ h₀`.** -/
theorem g3b_kap_pi {τ : G1ybSh} (hτ : N.h₀ ≤ τ.1.re) {ζ : ℂ} (h : |ζ.re| ≤ τ.1.re / 2) :
    N.kap τ (g1yb_pi τ ζ) = g3b_Pb N ζ := by
  have h1 := abs_sub_round ζ.im
  have e : g1yb_pi τ (ζ - round ζ.im * Complex.I) = g1yb_pi τ ζ := by
    rw [map_sub, g3b_pi_intI, sub_zero]
  rw [g3b_Pb_of N h1, ← e]
  exact N.kap_cusp τ hτ _ (by simpa using h) (by simpa using h1)

/-- **`kap_τ(π_τ ζ) = 0` for `rad ≤ |Re ζ| ≤ Re τ - rad`, `Re τ ≥ h₀`.** -/
theorem g3b_kap_pi_zero {τ : G1ybSh} (hτ : N.h₀ ≤ τ.1.re) {ζ : ℂ} (h : N.rad ≤ |ζ.re|)
    (h' : |ζ.re| ≤ τ.1.re - N.rad) : N.kap τ (g1yb_pi τ ζ) = 0 := by
  have hr := N.rad_pos
  by_cases h2 : |ζ.re| ≤ τ.1.re / 2
  · rw [g3b_kap_pi N hτ h2, g3b_Pb_zero N h]
  push Not at h2
  rcases le_or_gt 0 ζ.re with h3 | h3
  · rw [abs_of_nonneg h3] at h' h2
    have e : g1yb_pi τ (ζ - τ.1) = g1yb_pi τ ζ := by rw [map_sub, g3b_pi_self, sub_zero]
    have h4 : |(ζ - τ.1).re| = τ.1.re - ζ.re := by
      rw [Complex.sub_re, abs_of_nonpos (by linarith)]; ring
    rw [← e, g3b_kap_pi N hτ (by rw [h4]; linarith), g3b_Pb_zero N (by rw [h4]; linarith)]
  · rw [abs_of_neg h3] at h' h2
    have e : g1yb_pi τ (ζ + τ.1) = g1yb_pi τ ζ := by rw [map_add, g3b_pi_self, add_zero]
    have h4 : |(ζ + τ.1).re| = τ.1.re + ζ.re := by
      rw [Complex.add_re, abs_of_nonneg (by linarith)]; ring
    rw [← e, g3b_kap_pi N hτ (by rw [h4]; linarith), g3b_Pb_zero N (by rw [h4]; linarith)]

/-- The bump function is not zero at the centre. -/
theorem g3b_bump_pos : 0 < N.bump 0 := by
  have h : N.kap ⟨(N.h₀ : ℂ), by simpa using N.h₀_pos⟩ (g1yb_pi _ 0) = N.bump ‖(0 : ℂ)‖ :=
    N.kap_cusp _ (by simp) 0 (by simpa using (half_pos N.h₀_pos).le) (by simp)
  rw [map_zero, norm_zero] at h
  rw [← h]
  exact N.kap_pos _

end Bump

/-! ## 2. The fixed vector -/

section X0

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (N : G3Num) (e₀ : E)

local notation "XX" => G1zaX J δ h0 hmono hS hF

include hβ in
/-- **The fixed vector `x₀ ∈ X¹`**, a smooth point of `X`, with the reading `ζ ↦ Pb(ζ) e₀`. -/
theorem g3b_x0_exists : ∃ x : (XX).shift 0,
    IsScSmooth (E := ScBanach.const ℂ) (F := (XX).shift) univ (fun _ => x) ∧
      ∀ ζ, gwIsoFHG_F (g1za_f J F hS hF ((XX).toBase 1 x)) ζ = g3b_Pb N ζ • e₀ := by
  obtain ⟨K, hK, hκ⟩ := g3b_kapF_smooth N
  set r : ℝ := max N.h₀ 4 with hr
  have hr4 : 4 ≤ r := le_max_right _ _
  have hrh : N.h₀ ≤ r := le_max_left _ _
  set τ : G1ybSh := ⟨(r : ℂ), by rw [Complex.ofReal_re]; linarith⟩ with hτ
  have hτr : τ.1.re = r := Complex.ofReal_re r
  have hp : (τ.1, τ.1) ∈ g3b_B := ⟨by change 2 < τ.1.re; rw [hτr]; linarith, τ.2⟩
  obtain ⟨U, T, hU, hp₀, -, hT, hread, -⟩ := g3b_fam_exists J F (h0 := h0) (hmono := hmono)
    hS hF hβ hK hκ hp
  refine ⟨T (τ.1, τ.1) 1 e₀, g3b_shift_smooth hU hT isOpen_univ contDiffOn_const
    (fun _ _ => hp₀) contDiffOn_const, fun ζ => ?_⟩
  have e : (XX).toBase 1 (T (τ.1, τ.1) 1 e₀) = T (τ.1, τ.1) 0 e₀ :=
    (T (τ.1, τ.1)).toBase_comm 1 e₀
  have hk : ∀ ζ, g3b_kapF N τ.1 (g1ya_pi τ.1 ζ) = N.kap τ (g1yb_pi τ ζ) := fun ζ =>
    g3b_kapF_sh N τ _
  rw [e, hread _ hp₀, g1za_F_spl]
  · simp only [g1za_cut, hτr, hk]
    rw [smul_smul]
    congr 1
    have hrad := N.rad_lt
    by_cases h1 : |ζ.re| ≤ r / 2
    · rw [g3b_kap_pi N (by rw [hτr]; exact hrh) (by rw [hτr]; exact h1)]
      by_cases h2 : |ζ.re| ≤ (r - 2) / 2
      · rw [gwIsoQR_m_one hβ h2, one_mul]
      · rw [g3b_Pb_zero N (by push Not at h2; linarith), mul_zero]
    · push Not at h1
      rw [g3b_Pb_zero N (by linarith)]
      by_cases h2 : |ζ.re| ≤ r - N.rad
      · rw [g3b_kap_pi_zero N (by rw [hτr]; exact hrh) (by linarith) (by rw [hτr]; exact h2),
          mul_zero]
      · rw [gwIsoQR_m_zero hβ (by linarith) (by push Not at h2; linarith), zero_mul]
  · intro ζ n
    refine g1za_cut_per (fun ζ n => ?_) ζ n
    rw [hk, hk, map_add, g3b_pi_intI, add_zero]

variable {N e₀}

include hβ in
/-- **The fixed vector lies in the hat core over every `a ≠ 0`.** -/
theorem g3b_x0_core {x : (XX) 0}
    (hx : ∀ ζ, gwIsoFHG_F (g1za_f J F hS hF x) ζ = g3b_Pb N ζ • e₀) {a : ℂ} (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) : G1zaCore J F hS hF β a x := by
  intro ζ
  have hR := four_lt_glLength ha0 ha
  have hrad := N.rad_lt
  have hlam := gwIsoG_lam_re ha0 ha
  rw [hx, hx]
  have h1 : (1 - gwIsoIS_b β (glLength a) ζ.re) • (g3b_Pb N ζ • e₀) = 0 := by
    by_cases h : N.rad ≤ |ζ.re|
    · rw [g3b_Pb_zero N h, zero_smul, smul_zero]
    · push Not at h
      rw [gwIsoIS_b_one hβ _ (by linarith [le_abs_self ζ.re]), sub_self, zero_smul]
  have h2 : gwIsoIS_b β (glLength a) ζ.re • (g3b_Pb N (ζ - gwIsoG_lam a) • e₀) = 0 := by
    by_cases h : N.rad ≤ |(ζ - gwIsoG_lam a).re|
    · rw [g3b_Pb_zero N h, zero_smul, smul_zero]
    · push Not at h
      rw [Complex.sub_re, hlam] at h
      rw [gwIsoIS_b_zero hβ _ (by linarith [neg_abs_le (ζ.re - (glLength a + 2))]), zero_smul]
  rw [h1, h2]

include hβ in
/-- **`H_a(x₀) = kap_{τ(a)} e₀`** when `Re τ(a) ≥ h₀`. -/
theorem g3b_x0_H {x : (XX) 0}
    (hx : ∀ ζ, gwIsoFHG_F (g1za_f J F hS hF x) ζ = g3b_Pb N ζ • e₀) {a : ℂ} (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) (hh : N.h₀ ≤ glLength a + 2) (t : G1yaT) :
    g1za_H J F hS hF β ha0 ha x t = N.kap (g1yb_sa a) t • e₀ := by
  have hR := four_lt_glLength ha0 ha
  have hrad := N.rad_lt
  have hlam := gwIsoG_lam_re ha0 ha
  have hre : (g1yb_sa a).1.re = glLength a + 2 := g1yb_sa_re ha0 ha
  have hL : (gwIsoT_P a).L = glLength a + 2 := gwIsoT_P_L ha0 ha
  have hτ : N.h₀ ≤ (g1yb_sa a).1.re := by rw [hre]; exact hh
  -- the values at `ζ` with `-1 < Re ζ < L`
  have key : ∀ ζ : ℂ, -1 < ζ.re → ζ.re < glLength a + 2 →
      g1za_H J F hS hF β ha0 ha x (g1yb_pi (g1yb_sa a) ζ) =
        N.kap (g1yb_sa a) (g1yb_pi (g1yb_sa a) ζ) • e₀ := by
    intro ζ h1 h2
    have e1 : g1za_H J F hS hF β ha0 ha x (g1yb_pi (g1yb_sa a) ζ) =
        gwIsoG_Gl β a (g1za_f J F hS hF x) ζ :=
      gwIsoG_lift_eq hβ ha0 ha h1 (by rw [hL]; exact h2)
    rw [e1, gwIsoFHG_Gl_eq, hx, hx]
    by_cases h3 : ζ.re ≤ (glLength a + 2) / 2
    · have h4 : g3b_Pb N (ζ - gwIsoG_lam a) = 0 := g3b_Pb_zero N (by
        rw [Complex.sub_re, hlam, abs_of_nonpos (by linarith)]; linarith)
      rw [h4, zero_smul, smul_zero, add_zero, g3b_kap_pi N hτ (by
        rw [hre, abs_le]; constructor <;> linarith)]
      by_cases h5 : N.rad ≤ |ζ.re|
      · rw [g3b_Pb_zero N h5, zero_smul, smul_zero]
      · push Not at h5
        rw [gwIsoIS_b_one hβ _ (by linarith [le_abs_self ζ.re]), one_smul]
    · push Not at h3
      have h4 : g3b_Pb N ζ = 0 := g3b_Pb_zero N (by
        rw [abs_of_nonneg (by linarith)]; linarith)
      have e2 : g1yb_pi (g1yb_sa a) (ζ - gwIsoG_lam a) = g1yb_pi (g1yb_sa a) ζ := by
        rw [map_sub]
        have : g1yb_pi (g1yb_sa a) (gwIsoG_lam a) = 0 := g3b_pi_self (g1yb_sa a)
        rw [this, sub_zero]
      have h6 : |(ζ - gwIsoG_lam a).re| = glLength a + 2 - ζ.re := by
        rw [Complex.sub_re, hlam, abs_of_nonpos (by linarith)]; ring
      rw [h4, zero_smul, smul_zero, zero_add, ← e2, g3b_kap_pi N hτ (by rw [hre, h6]; linarith)]
      by_cases h5 : N.rad ≤ |(ζ - gwIsoG_lam a).re|
      · rw [g3b_Pb_zero N h5, zero_smul, smul_zero]
      · push Not at h5
        rw [h6] at h5
        rw [gwIsoIS_b_zero hβ _ (by linarith), sub_zero, one_smul]
  obtain ⟨ζ, rfl⟩ := g1yb_pi_surjective (g1yb_sa a) t
  set n : ℤ := ⌊(ζ.re + 1 / 2) / (glLength a + 2)⌋ with hn
  have hpos : 0 < glLength a + 2 := by linarith
  have h1 := Int.floor_le ((ζ.re + 1 / 2) / (glLength a + 2))
  have h2 := Int.lt_floor_add_one ((ζ.re + 1 / 2) / (glLength a + 2))
  rw [le_div_iff₀ hpos] at h1
  rw [div_lt_iff₀ hpos] at h2
  have e2 : g1yb_pi (g1yb_sa a) (ζ - n * gwIsoG_lam a) = g1yb_pi (g1yb_sa a) ζ :=
    gwIsoG_pi_sub_zsmul ζ n
  have h3 : (ζ - n * gwIsoG_lam a).re = ζ.re - n * (glLength a + 2) := by
    simp [hlam]
  rw [← e2]
  exact key _ (by rw [h3]; linarith) (by rw [h3]; linarith)

/-- **The generator of `ℤ/2` sends the fixed vector to its negative.** -/
theorem g3b_x0_act (S : gwIso_Sym A) {x : (XX) 0}
    (hx : ∀ ζ, gwIsoFHG_F (g1za_f J F hS hF x) ζ = g3b_Pb N ζ • e₀)
    {g : Multiplicative (ZMod 2)} (hg : Multiplicative.toAdd g ≠ 0) :
    gwIsoFA_actG J A S δ h0 hmono (gwIsoFD_formsDense J hF hS δ h0 hmono) g 0 x = -x := by
  refine g1za_f_inj J F hS hF ?_
  have e : g1za_f J F hS hF (-x) = -g1za_f J F hS hF x := (g1za_fL J F hS hF).map_neg x
  rw [g2d_f_act J S F hS hF hg, e]
  have hv := g2d_f_vals J F hS hF x
  refine g1za_eq_of_F ?_ ?_ fun ζ => ?_
  · simp only [gwIsoFHG_act, gwIso_R_pt2, Pi.neg_apply, hv.1, hv.2]
  · simp only [gwIsoFHG_act, gwIso_R_neg_pt2, Pi.neg_apply, hv.1, hv.2]
  · rw [gwIsoFHG_F_act, hx, g3b_Pb_neg, ← hx]
    rfl

/-- **The fixed vector is not zero** for `e₀ ≠ 0`. -/
theorem g3b_x0_ne {x : (XX) 0}
    (hx : ∀ ζ, gwIsoFHG_F (g1za_f J F hS hF x) ζ = g3b_Pb N ζ • e₀) (he : e₀ ≠ 0) : x ≠ 0 := by
  rintro rfl
  have h1 := hx 0
  have h2 : g1za_f J F hS hF (0 : (XX) 0) = 0 := (g1za_fL J F hS hF).map_zero
  have h3 : g3b_Pb N 0 = N.bump 0 := by
    rw [g3b_Pb_of N (n := 0) (by simp)]; simp
  rw [h2, h3] at h1
  exact (smul_ne_zero (g3b_bump_pos N).ne' he) h1.symm

end X0

/-- **`Re τ(a) → ∞` as `a → 0`.** -/
theorem g3b_len_large (h : ℝ) : ∃ ρ > 0, ∀ a : ℂ, a ≠ 0 → ‖a‖ < ρ → h ≤ glLength a + 2 := by
  refine ⟨(|h| + Real.exp 1 + 1)⁻¹, by positivity, fun a ha0 ha => ?_⟩
  have hp : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have h1 : |h| + Real.exp 1 + 1 < ‖a‖⁻¹ := by
    rw [lt_inv_comm₀ (by positivity) hp]; exact ha
  have h2 := Real.add_one_le_exp ‖a‖⁻¹
  have h3 : glLength a = Real.exp ‖a‖⁻¹ - Real.exp 1 := rfl
  rw [h3]
  linarith [le_abs_self h]

end GWMemoir
