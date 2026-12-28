import SFT.Examples.PantsUniqueSection

/-!
# Every holomorphic sphere with three ends comes from a solution on the plane

For holomorphic spheres in `ℝ × Q_A` with negative ends of period `1` at `0, 1` and a positive end of period `2` at `∞`, as in Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §3.1.

* `PantsMap.xiF`: the difference of the lift and the base map, in the coordinates `e^{-μt} U`, `e^{μt} S`.
* `PantsMap.Lifts.isSol`: it solves the equation of `PantsEnergy.lean` and decays at the punctures.
* **`PantsMap.exists_pantsLift`**: the map is the map of a `PantsLift`, up to a shift of `a`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff MatrixGroups
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open Pants hiding dt pt
open MappingTorus E3 QuotientMfd

local notation "pt" => Pants.pt

variable {A : SL(2, ℤ)}

namespace EigenBasis

variable (e : EigenBasis A)

/-- The derivative of `a (e^{mτ} n + β) + e^{m(τ + θ)} p` for a branch `τ` of `t`. -/
theorem hasFDerivAt_branch (m θ a : ℝ) {τ p : ℂ → ℝ} {w : ℂ} (hτ : HasFDerivAt τ (Pants.dt w) w) (hdb : db w = 0 ∨ τ w = tD w) (hp : DifferentiableAt ℝ p w) :
    HasFDerivAt (fun z => a * (Real.exp (m * τ z) * nf m z + bx z) + Real.exp (m * (τ z + θ)) * p z) (Real.exp (m * (τ w + θ)) • al m (Real.exp (-m * θ) * a) p w) w := by
  have hefdb : Real.exp (m * τ w) • (ef m w • db w) = db w := by
    rcases hdb with h | h
    · rw [h, smul_zero, smul_zero]
    · rw [h, ef, smul_smul, ← Real.exp_add]; simp
  have h1 := (((hτ.const_mul m).exp.mul (hasFDerivAt_nf m w)).add (contDiff_bx.differentiable (by simp) w).hasFDerivAt).const_mul a
  have h2 := (((hτ.add_const θ).const_mul m).exp).mul hp.hasFDerivAt
  refine (h1.add h2).congr_fderiv ?_
  ext v
  have h3 := congrArg (fun T : ℂ →L[ℝ] ℝ => T v) hefdb
  have h4 : Real.exp (m * (τ w + θ)) * Real.exp (-m * θ) = Real.exp (m * τ w) := by rw [← Real.exp_add]; congr 1; ring
  simp only [db, al, _root_.add_apply, _root_.smul_apply, _root_.sub_apply, smul_eq_mul] at h3 ⊢
  linear_combination -a * h3 - a * ff m w v * h4

theorem U_mv {g : DeckGroup A} (V x : E3) : e.U (mv g x) = Real.exp (e.μ * g.k) * (e.U x - e.U V) + e.U (mv g V) := by
  rw [← e.U_smul V x, smul_eq_mv, map_add, map_smul, e.U_bas, smul_zero, add_zero]
theorem S_mv {g : DeckGroup A} (V x : E3) : e.S (mv g x) = Real.exp (-e.μ * g.k) * (e.S x - e.S V) + e.S (mv g V) := by
  rw [← e.S_smul V x, smul_eq_mv, map_add, map_smul, e.S_bas, smul_zero, add_zero]

/-- The values at `∞` are determined by the two elements of the group. -/
theorem infty_values {m a b x : ℝ} (hm : m ≠ 0) (h1 : a = Real.exp m * b) (h2 : a = Real.exp (-m) * (b - x) + x) : a = x * (Real.exp m / (1 + Real.exp m)) ∧ b = x * (1 / (1 + Real.exp m)) := by
  have hE := Real.exp_pos m
  have h3 : Real.exp (-m) = (Real.exp m)⁻¹ := Real.exp_neg m
  have h4 : Real.exp m - 1 ≠ 0 := sub_ne_zero.2 fun h => hm (Real.exp_eq_one_iff m |>.1 h)
  have hb : b = x * (1 / (1 + Real.exp m)) := by
    rw [h3] at h2
    have h5 : Real.exp m * a = b - x + Real.exp m * x := by rw [h2]; field_simp
    rw [h1] at h5
    have h6 : (Real.exp m - 1) * ((1 + Real.exp m) * b) = (Real.exp m - 1) * x := by linear_combination h5
    have h7 := mul_left_cancel₀ h4 h6
    field_simp; linarith
  refine ⟨?_, hb⟩
  rw [h1, hb]; ring

namespace PantsMap

open EigenBasis.PantsLift (aM aM_pt)

variable {e} {P₀ P₁ P₂ : PeriodicOrbit E3 (MappingTorus A)} {δ₀ δ₁ δ₂ : ℝ} {a : dom.S → ℝ} {u : dom.S → MappingTorus A}

/-- The scaled difference of a coordinate and the base map, for the value `T` of `t` and the value `τ` of the branch. -/
def dff (m θ x X T z' : ℝ) (z : ℂ) : ℝ := Real.exp (-m * (T + θ)) * (X - x * (Real.exp (m * T) * nf m z + z'))

variable (e) in
/-- **The section**: the difference of the lift and the base map. -/
def xiF (θ : ℝ) (v : E3) (F : ℂ → E3) (z : ℂ) : ℂ := ⟨dff e.μ θ (e.U v) (e.U (F z)) (tD z) (bx z) z, dff (-e.μ) θ (e.S v) (e.S (F z)) (tD z) (bx z) z⟩

theorem dff_shift (m θ x X T z' j : ℝ) (z : ℂ) : dff m θ x (Real.exp (m * j) * (X - x * z') + x * z') (T + j) z' z = dff m θ x X T z' z := by
  have h1 : Real.exp (m * (T + j)) = Real.exp (m * j) * Real.exp (m * T) := by rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-m * (T + j + θ)) * Real.exp (m * j) = Real.exp (-m * (T + θ)) := by rw [← Real.exp_add]; congr 1; ring
  rw [dff, dff, h1, ← h2]; ring

theorem dff_inv (m θ x X T z' : ℝ) (z : ℂ) : x * (Real.exp (m * T) * nf m z + z') + Real.exp (m * (T + θ)) * dff m θ x X T z' z = X := by
  have h2 : Real.exp (m * (T + θ)) * Real.exp (-m * (T + θ)) = 1 := by rw [← Real.exp_add]; simp
  rw [dff]; linear_combination (X - x * (Real.exp (m * T) * nf m z + z')) * h2

variable {θ : ℝ} {v Wp Wm : E3} {f₀ q₀ f₁ q₁ f₂ q₂ : MappingTorus A → ℝ} {R : ℝ} {F F₂ F₃ : ℂ → E3} {g₀ g₁ : DeckGroup A} (H : Lifts e u θ v Wp Wm f₀ q₀ f₁ q₁ f₂ q₂ R F F₂ F₃ g₀ g₁)
include H

/-- **Near every point off the punctures the section comes from a continuous lift** and a branch of `t`. -/
theorem Lifts.exists_branch {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : ∃ (τ : ℂ → ℝ) (G : ℂ → E3), IsBranch τ z ∧ ContinuousAt G z ∧ (∀ᶠ w in 𝓝 z, proj (DeckGroup A) (G w) = u (pt w)) ∧ (db z = 0 ∨ τ z = tD z) ∧
    ∀ᶠ w in 𝓝 z, t (G w) = τ w + θ ∧ (xiF e θ v F w).re = dff e.μ θ (e.U v) (e.U (G w)) (τ w) (bx w) w ∧ (xiF e θ v F w).im = dff (-e.μ) θ (e.S v) (e.S (G w)) (τ w) (bx w) w := by
  have ne : ∀ᶠ w in 𝓝 z, w ≠ 0 ∧ w ≠ 1 := (isOpen_ne.eventually_mem h0).and (isOpen_ne.eventually_mem h1)
  have up01 : ∀ w, up w = 1 ∨ up w = 0 := fun w => by unfold up; split_ifs <;> simp
  by_cases hz : z ∈ slit
  · refine ⟨tD, F, isBranch_tD hz, H.cont.continuousAt (isOpen_slit.mem_nhds hz), ne.mono fun w hw => H.proj_eq w hw.1 hw.2, Or.inr rfl, ne.mono fun w hw => ⟨H.t_eq w hw.1 hw.2, rfl, rfl⟩⟩
  rw [mem_slit] at hz
  push Not at hz
  by_cases hr : z.re < 0
  · have hn : ∀ᶠ w : ℂ in 𝓝 z, w.re < 0 := (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hr
    refine ⟨t0, F₂, isBranch_t0 hr, H.cont₂.continuousAt (isOpen_cutR.mem_nhds (Or.inr hr)), ?_, Or.inl (db_zero (Or.inl (by linarith : z.re < 1 / 3))).self_of_nhds, ?_⟩
    · filter_upwards [hn, ne] with w hw hne
      rw [H.eq₂ w (Or.inr hw), apply_ite (proj (DeckGroup A)), proj_smul, ite_self, H.proj_eq w hne.1 hne.2]
    · filter_upwards [hn, ne] with w hw hne
      have hb : bx w = 0 := bx_zero (by linarith)
      rw [H.eq₂ w (Or.inr hw)]
      rcases up01 w with h | h
      · have ht : t0 w = tD w := by rw [tD_eq_t0 hw, h]; ring
        rw [if_pos h, ht]; exact ⟨H.t_eq w hne.1 hne.2, rfl, rfl⟩
      · have ht : t0 w = tD w + 1 := by rw [tD_eq_t0 hw, h]; ring
        have hk : (g₀.k : ℝ) = 1 := by rw [H.k₀]; norm_num
        rw [if_neg (by rw [h]; norm_num), ht, t_smul, H.t_eq w hne.1 hne.2, hk, hb]
        refine ⟨by ring, ?_, ?_⟩
        · refine Eq.trans ?_ (dff_shift e.μ θ (e.U v) (e.U (F w)) (tD w) 0 1 w).symm |>.trans (congrArg (fun X => dff e.μ θ (e.U v) X (tD w + 1) 0 w) ?_)
          · rw [xiF, hb]
          · rw [e.U_smul 0, H.fix₀, hk, map_zero]; ring
        · refine Eq.trans ?_ (dff_shift (-e.μ) θ (e.S v) (e.S (F w)) (tD w) 0 1 w).symm |>.trans (congrArg (fun X => dff (-e.μ) θ (e.S v) X (tD w + 1) 0 w) ?_)
          · rw [xiF, hb]
          · rw [e.S_smul 0, H.fix₀, hk, map_zero]; ring
  · have hr' : 1 < z.re := by
      by_contra h3
      push Not at h3 hr
      have h4 : 0 < z.re := lt_of_le_of_ne hr fun h => h0 (Complex.ext h.symm hz.1)
      exact h1 (Complex.ext (le_antisymm h3 (hz.2 h4)) hz.1)
    have hn : ∀ᶠ w : ℂ in 𝓝 z, 1 < w.re := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hr'
    refine ⟨t1, F₃, isBranch_t1 hr', H.cont₃.continuousAt (isOpen_cutL.mem_nhds (Or.inr hr')), ?_, Or.inl (db_zero (Or.inr (by linarith : 2 / 3 < z.re))).self_of_nhds, ?_⟩
    · filter_upwards [hn, ne] with w hw hne
      rw [H.eq₃ w (Or.inr hw), apply_ite (proj (DeckGroup A)), proj_smul, ite_self, H.proj_eq w hne.1 hne.2]
    · filter_upwards [hn, ne] with w hw hne
      have hb : bx w = 1 := bx_one (by linarith)
      rw [H.eq₃ w (Or.inr hw)]
      rcases up01 w with h | h
      · have ht : t1 w = tD w := by rw [tD_eq_t1 hw, h]; ring
        rw [if_pos h, ht]; exact ⟨H.t_eq w hne.1 hne.2, rfl, rfl⟩
      · have ht : t1 w = tD w + -1 := by rw [tD_eq_t1 hw, h]; ring
        have hk : (g₁.k : ℝ) = -1 := by rw [H.k₁]; norm_num
        rw [if_neg (by rw [h]; norm_num), ht, t_smul, H.t_eq w hne.1 hne.2, hk, hb]
        refine ⟨by ring, ?_, ?_⟩
        · refine Eq.trans ?_ (dff_shift e.μ θ (e.U v) (e.U (F w)) (tD w) 1 (-1) w).symm |>.trans (congrArg (fun X => dff e.μ θ (e.U v) X (tD w + -1) 1 w) ?_)
          · rw [xiF, hb]
          · rw [e.U_smul v, H.fix₁, hk]; ring
        · refine Eq.trans ?_ (dff_shift (-e.μ) θ (e.S v) (e.S (F w)) (tD w) 1 (-1) w).symm |>.trans (congrArg (fun X => dff (-e.μ) θ (e.S v) X (tD w + -1) 1 w) ?_)
          · rw [xiF, hb]
          · rw [e.S_smul v, H.fix₁, hk]; ring

omit H in
theorem contDiffAt_dff {m x : ℝ} {τ X : ℂ → ℝ} {z : ℂ} (hτ : ContDiffAt ℝ ∞ τ z) (hX : ContDiffAt ℝ ∞ X z) : ContDiffAt ℝ ∞ (fun w => dff m θ x (X w) (τ w) (bx w) w) z :=
  (Real.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul (hτ.add contDiffAt_const))).mul
    (hX.sub (contDiffAt_const.mul (((Real.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul hτ)).mul (contDiff_nf m).contDiffAt).add contDiff_bx.contDiffAt)))

/-- **The section is smooth and solves the equation.** -/
theorem Lifts.smooth_eq (h : e.PantsMap P₀ P₁ P₂ δ₀ δ₁ δ₂ a u) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    ContDiffAt ℝ ∞ (xiF e θ v F) z ∧ al e.μ (Real.exp (-e.μ * θ) * e.U v) (fun z => (xiF e θ v F z).re) z 1 = al (-e.μ) (Real.exp (e.μ * θ) * e.S v) (fun z => (xiF e θ v F z).im) z Complex.I ∧
      al e.μ (Real.exp (-e.μ * θ) * e.U v) (fun z => (xiF e θ v F z).re) z Complex.I = -al (-e.μ) (Real.exp (e.μ * θ) * e.S v) (fun z => (xiF e θ v F z).im) z 1 := by
  obtain ⟨τ, G, hτ, hc, hG, hdb, hw⟩ := H.exists_branch h0 h1
  have hs := h.lift_smooth h0 h1 hc hG
  have hp : ContDiffAt ℝ ∞ (fun z => (xiF e θ v F z).re) z := (contDiffAt_dff (m := e.μ) hτ.1 (e.U.contDiff.contDiffAt.comp z hs)).congr_of_eventuallyEq (hw.mono fun w hw => hw.2.1)
  have hq : ContDiffAt ℝ ∞ (fun z => (xiF e θ v F z).im) z := (contDiffAt_dff (m := -e.μ) hτ.1 (e.S.contDiff.contDiffAt.comp z hs)).congr_of_eventuallyEq (hw.mono fun w hw => hw.2.2)
  have hd := (hs.differentiableAt (by simp)).hasFDerivAt
  have a1 := hasFDerivAt_branch e.μ θ (e.U v) hτ.2.self_of_nhds hdb (hp.differentiableAt (by simp))
  have a2 := hasFDerivAt_branch (-e.μ) θ (e.S v) hτ.2.self_of_nhds hdb (hq.differentiableAt (by simp))
  have b1 := (a1.congr_of_eventuallyEq (f₁ := fun w => e.U (G w)) (hw.mono fun w hw => by beta_reduce; rw [hw.2.1]; exact (dff_inv _ _ _ _ _ _ _).symm)).unique (e.U.hasFDerivAt.comp z hd)
  have b2 := (a2.congr_of_eventuallyEq (f₁ := fun w => e.S (G w)) (hw.mono fun w hw => by beta_reduce; rw [hw.2.2]; exact (dff_inv _ _ _ _ _ _ _).symm)).unique (e.S.hasFDerivAt.comp z hd)
  rw [neg_neg] at b2
  have c1 : ∀ c, e.U (fderiv ℝ G z c) = Real.exp (e.μ * (τ z + θ)) * al e.μ (Real.exp (-e.μ * θ) * e.U v) (fun z => (xiF e θ v F z).re) z c := fun c => (congrArg (fun T : ℂ →L[ℝ] ℝ => T c) b1).symm
  have c2 : ∀ c, e.S (fderiv ℝ G z c) = Real.exp (-e.μ * (τ z + θ)) * al (-e.μ) (Real.exp (e.μ * θ) * e.S v) (fun z => (xiF e θ v F z).im) z c := fun c => (congrArg (fun T : ℂ →L[ℝ] ℝ => T c) b2).symm
  obtain ⟨-, -, d1, d2⟩ := h.lift_eq h0 h1 hc hG 1
  rw [mul_one, hw.self_of_nhds.1, c1, c2] at d1 d2
  have x1 : Real.exp (-(2 * e.μ * (τ z + θ))) * Real.exp (e.μ * (τ z + θ)) = Real.exp (-e.μ * (τ z + θ)) := by rw [← Real.exp_add]; congr 1; ring
  have x2 : Real.exp (2 * e.μ * (τ z + θ)) * Real.exp (-e.μ * (τ z + θ)) = Real.exp (e.μ * (τ z + θ)) := by rw [← Real.exp_add]; congr 1; ring
  rw [← mul_assoc, x2, ← mul_neg] at d1
  rw [← mul_assoc, x1] at d2
  refine ⟨?_, (mul_left_cancel₀ (Real.exp_pos _).ne' d2).symm, mul_left_cancel₀ (Real.exp_pos _).ne' d1⟩
  have h5 : xiF e θ v F = fun z => (Complex.equivRealProdCLM.symm ((xiF e θ v F z).re, (xiF e θ v F z).im)) := by
    funext w
    apply Complex.ext <;> simp
  rw [h5]
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z (hp.prodMk hq)

/-- Near `0` and `1` and `∞` the section is given by the coordinates of the ends. -/
theorem Lifts.xi_zero {z : ℂ} (h0 : z ≠ 0) (hz : ‖z‖ < min R (1 / 3)) : xiF e θ v F z = ⟨f₀ (u (pt z)), q₀ (u (pt z))⟩ := by
  have hz3 : ‖z‖ < 1 / 3 := hz.trans_le (min_le_right _ _)
  have h1 := (Complex.abs_re_le_norm z).trans hz3.le
  have h2 := (Complex.abs_im_le_norm z).trans hz3.le
  have h3 : Pants.ch z = 0 := ch_zero (by linarith) (by linarith)
  have h4 : bx z = 0 := bx_zero (abs_le.1 h1).2
  have hz1 : z ≠ 1 := fun h => by rw [h, norm_one] at hz3; norm_num at hz3
  have h5 := H.near₀ z h0 (hz.trans_le (min_le_left _ _))
  rw [H.t_eq z h0 hz1] at h5
  have hU : e.U (F z) = Real.exp (e.μ * (tD z + θ)) * f₀ (u (pt z)) := by rw [h5, U_nearP, map_zero, zero_add]
  have hS : e.S (F z) = Real.exp (-e.μ * (tD z + θ)) * q₀ (u (pt z)) := by rw [h5, S_nearP, map_zero, zero_add]
  have x : ∀ m : ℝ, Real.exp (-m * (tD z + θ)) * Real.exp (m * (tD z + θ)) = 1 := fun m => by rw [← Real.exp_add]; simp
  refine Complex.ext ?_ ?_
  · change dff _ _ _ _ _ _ _ = _
    rw [dff, nf, h3, h4, hU]; linear_combination f₀ (u (pt z)) * x e.μ
  · change dff _ _ _ _ _ _ _ = _
    rw [dff, nf, h3, h4, hS]; linear_combination q₀ (u (pt z)) * x (-e.μ)

theorem Lifts.xi_one {z : ℂ} (h1' : z ≠ 1) (hz : ‖z - 1‖ < min R (1 / 3)) : xiF e θ v F z = ⟨f₁ (u (pt z)), q₁ (u (pt z))⟩ := by
  have hz3 : ‖z - 1‖ < 1 / 3 := hz.trans_le (min_le_right _ _)
  have h1 := (Complex.abs_re_le_norm (z - 1)).trans hz3.le
  have h2 := (Complex.abs_im_le_norm (z - 1)).trans hz3.le
  rw [Complex.sub_re, Complex.one_re, abs_le] at h1
  rw [Complex.sub_im, Complex.one_im, sub_zero] at h2
  have h3 : Pants.ch z = 0 := ch_zero (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
  have h4 : bx z = 1 := bx_one (by linarith)
  have h0 : z ≠ 0 := fun h => by rw [h, zero_sub, norm_neg, norm_one] at hz3; norm_num at hz3
  have h5 := H.near₁ z h1' (hz.trans_le (min_le_left _ _))
  rw [H.t_eq z h0 h1'] at h5
  have hU : e.U (F z) = e.U v + Real.exp (e.μ * (tD z + θ)) * f₁ (u (pt z)) := by rw [h5, U_nearP]
  have hS : e.S (F z) = e.S v + Real.exp (-e.μ * (tD z + θ)) * q₁ (u (pt z)) := by rw [h5, S_nearP]
  have x : ∀ m : ℝ, Real.exp (-m * (tD z + θ)) * Real.exp (m * (tD z + θ)) = 1 := fun m => by rw [← Real.exp_add]; simp
  refine Complex.ext ?_ ?_
  · change dff _ _ _ _ _ _ _ = _
    rw [dff, nf, h3, h4, hU]; linear_combination f₁ (u (pt z)) * x e.μ
  · change dff _ _ _ _ _ _ _ = _
    rw [dff, nf, h3, h4, hS]; linear_combination q₁ (u (pt z)) * x (-e.μ)

theorem Lifts.xi_infty {z : ℂ} (hz : max R⁻¹ 4 < ‖z‖) : xiF e θ v F z = ⟨f₂ (u (pt z)), q₂ (u (pt z))⟩ := by
  have hz4 : 4 < ‖z‖ := (le_max_right _ _).trans_lt hz
  have h0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have h1 : z ≠ 1 := fun h => by rw [h, norm_one] at hz4; linarith
  have h3 : Pants.ch z = 1 := by
    refine ch_one ?_
    by_contra h
    push Not at h
    have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith [h.1, h.2]
  have key : ∀ m : ℝ, Real.exp (m * tD z) * nf m z + bx z = Real.exp (m * up z) / (1 + Real.exp m) := fun m => by
    rw [nf, h3, one_mul, mf, ef, ← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]; ring
  have k0 : (g₀.k : ℝ) = 1 := by rw [H.k₀]; norm_num
  have k1 : (g₁.k : ℝ) = -1 := by rw [H.k₁]; norm_num
  have hUi := infty_values e.pos.ne' (a := e.U Wp) (b := e.U Wm) (x := e.U v) (by rw [← H.mv₀, e.U_mv 0, H.fix₀, k0, map_zero]; ring_nf) (by rw [← H.mv₁, e.U_mv v, H.fix₁, k1]; ring_nf)
  have hSi := infty_values (neg_ne_zero.2 e.pos.ne') (a := e.S Wp) (b := e.S Wm) (x := e.S v) (by rw [← H.mv₀, e.S_mv 0, H.fix₀, k0, map_zero]; ring_nf) (by rw [← H.mv₁, e.S_mv v, H.fix₁, k1]; ring_nf)
  have up01 : up z = 1 ∨ up z = 0 := by unfold up; split_ifs <;> simp
  have hWU : e.U (if up z = 1 then Wp else Wm) = e.U v * (Real.exp (e.μ * tD z) * nf e.μ z + bx z) := by
    rw [key]; rcases up01 with h | h
    · rw [if_pos h, hUi.1, h, mul_one]
    · rw [if_neg (by rw [h]; norm_num), hUi.2, h, mul_zero, Real.exp_zero]
  have hWS : e.S (if up z = 1 then Wp else Wm) = e.S v * (Real.exp (-e.μ * tD z) * nf (-e.μ) z + bx z) := by
    rw [key]; rcases up01 with h | h
    · rw [if_pos h, hSi.1, h, mul_one]
    · rw [if_neg (by rw [h]; norm_num), hSi.2, h, mul_zero, Real.exp_zero]
  have h5 := H.near₂ z ((le_max_left _ _).trans_lt hz)
  rw [H.t_eq z h0 h1] at h5
  have hU : e.U (F z) = e.U v * (Real.exp (e.μ * tD z) * nf e.μ z + bx z) + Real.exp (e.μ * (tD z + θ)) * f₂ (u (pt z)) := by
    rw [← hWU, h5, U_nearP]
  have hS : e.S (F z) = e.S v * (Real.exp (-e.μ * tD z) * nf (-e.μ) z + bx z) + Real.exp (-e.μ * (tD z + θ)) * q₂ (u (pt z)) := by
    rw [← hWS, h5, S_nearP]
  have x : ∀ m : ℝ, Real.exp (-m * (tD z + θ)) * Real.exp (m * (tD z + θ)) = 1 := fun m => by rw [← Real.exp_add]; simp
  refine Complex.ext ?_ ?_
  · change dff _ _ _ _ _ _ _ = _
    rw [dff, hU]; linear_combination f₂ (u (pt z)) * x e.μ
  · change dff _ _ _ _ _ _ _ = _
    rw [dff, hS]; linear_combination q₂ (u (pt z)) * x (-e.μ)

omit H in
theorem end_pair {k : ℕ} {δ : ℝ} {f g : ℝ × ℝ → ℝ} (hf : P1WiEnd k δ f) (hg : P1WiEnd k δ g) : P1WiEnd k δ fun p => (⟨f p, g p⟩ : ℂ) :=
  ((hf.clm Complex.ofRealCLM).add (hg.clm (Complex.I • Complex.ofRealCLM))).congr (s₁ := 0) fun p _ => by
    apply Complex.ext <;> simp

omit H in
/-- `e^{-2π(s+it)}` is small. -/
theorem small {r : ℝ} (hr : 0 < r) : ∃ s₁ : ℝ, ∀ p : ℝ × ℝ, s₁ ≤ p.1 → ‖expPolar p‖ < r := by
  refine ⟨-Real.log r / (2 * Real.pi) + 1, fun p hp => ?_⟩
  have hπ := Real.pi_pos
  rw [← Real.log_lt_log_iff (norm_pos_iff.2 (expPolar_ne_zero p)) hr, PantsLift.log_norm_expPolar]
  have h1 : -Real.log r / (2 * Real.pi) < p.1 := by linarith
  rw [div_lt_iff₀ (by positivity)] at h1
  linarith

/-- **The section, on the sphere, is a solution** for `(e^{-μθ} U(v), e^{μθ} S(v))`. -/
theorem Lifts.isSol (h : e.PantsMap P₀ P₁ P₂ δ₀ δ₁ δ₂ a u) (hδ : 0 < δ₀ ∧ 0 < δ₁ ∧ 0 < δ₂) {V₁ V₂ : E3} {r₀ r₁ r₂ : ℝ} (n₀ : Near e u (pt 0) δ₀ 0 f₀ q₀ r₀) (n₁ : Near e u (pt 1) δ₁ V₁ f₁ q₁ r₁) (n₂ : Near e u inft δ₂ V₂ f₂ q₂ r₂) :
    IsSol e.μ (Real.exp (-e.μ * θ) * e.U v) (Real.exp (e.μ * θ) * e.S v) fun y => xiF e θ v F (Zc y) := by
  refine ⟨fun y hy => ?_, fun x hx => ?_, fun z h0 h1 => ?_⟩
  · obtain ⟨z, h0, h1, rfl⟩ := not_punct.1 hy
    exact ContMDiffAt.comp (g := xiF e θ v F) (pt z) (by rw [Zc_pt]; exact (H.smooth_eq h h0 h1).1.contMDiffAt) (hol_Zc.smooth _ (pt_mem z))
  · have hx' : x = pt 0 ∨ x = pt 1 ∨ x = inft := by simpa [punct] using hx
    rcases hx' with rfl | rfl | rfl
    · obtain ⟨s, hs⟩ := small (r := min R (1 / 3)) (lt_min H.Rpos (by norm_num))
      refine ⟨δ₀, hδ.1, (end_pair n₀.ef n₀.eg).congr (s₁ := s) fun p hp => ?_⟩
      rw [polar_zero, Zc_pt, H.xi_zero (expPolar_ne_zero p) (hs p hp)]
    · obtain ⟨s, hs⟩ := small (r := min R (1 / 3)) (lt_min H.Rpos (by norm_num))
      refine ⟨δ₁, hδ.2.1, (end_pair n₁.ef n₁.eg).congr (s₁ := s) fun p hp => ?_⟩
      rw [polar_one, Zc_pt, H.xi_one (by simpa using expPolar_ne_zero p) (by rw [add_sub_cancel_right]; exact hs p hp)]
    · obtain ⟨s, hs⟩ := small (r := (max R⁻¹ 4)⁻¹) (by positivity)
      refine ⟨δ₂, hδ.2.2, (end_pair n₂.ef n₂.eg).congr (s₁ := s) fun p hp => ?_⟩
      rw [polar_inft, Zc_pt, H.xi_infty (by rw [norm_inv]; exact (lt_inv_comm₀ (norm_pos_iff.2 (expPolar_ne_zero p)) (by positivity)).1 (hs p hp))]
  · simp only [Zc_pt]
    exact (H.smooth_eq h h0 h1).2

omit H in
/-- **Every such map comes from a solution**: up to a shift of `a` it is the map of a `PantsLift`, with a vector `v` on the orbit at `1`. -/
theorem exists_pantsLift (h : e.PantsMap P₀ P₁ P₂ δ₀ δ₁ δ₂ a u) (hδ : 0 < δ₀ ∧ 0 < δ₁ ∧ 0 < δ₂) (hP₀ : IsReebOrbit (mappingTorusSH A) P₀) (hP₁ : IsReebOrbit (mappingTorusSH A) P₁) (hP₂ : IsReebOrbit (mappingTorusSH A) P₂)
    (m₀ : ∃ γ ∈ P₀.reps, ∃ c, γ.1 c = proj (DeckGroup A) 0) {v₁ : E3} (hv₁ : t v₁ = 0) (m₁ : ∃ γ ∈ P₁.reps, ∃ c, γ.1 c = proj (DeckGroup A) v₁) :
    ∃ (L : e.PantsLift) (c : ℝ), (∃ d : DeckGroup A, L.v = mv d v₁) ∧ ∀ y ∉ punct, u y = L.uM y ∧ a y = aM y + c := by
  obtain ⟨θ, d, V₂, Wp, Wm, f₀, q₀, f₁, q₁, f₂, q₂, R, r₀, r₁, r₂, F, F₂, F₃, g₀, g₁, n₀, n₁, n₂, H⟩ := h.exists_lifts hP₀ hP₁ hP₂ m₀ hv₁ m₁
  obtain ⟨c, -, hc, -⟩ := h.exists_shift
  have hcl : proj (DeckGroup A) (mv d v₁ + ((1 : ℤ) : ℝ) • dt) = proj _ (mv d v₁) := by
    have h1 : proj (DeckGroup A) (mv d v₁ + ((-1 : ℤ) : ℝ) • dt) = proj _ (mv d v₁) := by
      have h2 := smul_eq_mv g₁ (mv d v₁)
      rw [H.fix₁, H.k₁] at h2
      rw [← h2, proj_smul]
    have h3 := proj_add_mul h1 (-1)
    rwa [show (-1 : ℤ) * -1 = 1 by norm_num] at h3
  let L : e.PantsLift := ⟨mv d v₁, t_mv hv₁, hcl, θ, _, H.isSol h hδ n₀ n₁ n₂⟩
  refine ⟨L, c, ⟨d, rfl⟩, fun y hy => ?_⟩
  obtain ⟨z, h0, h1, rfl⟩ := not_punct.1 hy
  refine ⟨?_, hc z h0 h1⟩
  rw [PantsLift.uM, Zc_pt, ← H.proj_eq z h0 h1]
  refine congrArg _ (e.ext_tUS ?_ ?_ ?_)
  · rw [H.t_eq z h0 h1, PantsLift.lft, e.t_lineP rfl]
  · rw [PantsLift.lft, lineP, zero_add, map_add, map_add, map_smul, map_smul, map_smul, U_eU, U_eS, show e.U MappingTorus.dt = 0 from e.U_bas, PantsLift.cU, smul_zero, zero_add, smul_zero, add_zero, smul_eq_mul, mul_one]
    change _ = e.U (mv d v₁) * _ + _ * (xiF e θ (mv d v₁) F (Zc (pt z))).re
    rw [Zc_pt]
    exact (dff_inv _ _ _ _ _ _ _).symm
  · rw [PantsLift.lft, lineP, zero_add, map_add, map_add, map_smul, map_smul, map_smul, S_eU, S_eS, show e.S MappingTorus.dt = 0 from e.S_bas, PantsLift.cS, smul_zero, zero_add, smul_zero, zero_add, smul_eq_mul, mul_one]
    change _ = e.S (mv d v₁) * _ + _ * (xiF e θ (mv d v₁) F (Zc (pt z))).im
    rw [Zc_pt]
    exact (dff_inv _ _ _ _ _ _ _).symm

end PantsMap

end EigenBasis

end SFT
