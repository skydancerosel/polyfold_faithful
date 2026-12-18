import GWMemoir.P1NN11
import GWMemoir.P1NSmTo6
import GWMemoir.NTTreeSB

/-!
# Two ghost-bubble charts of one stratum: the background of the far neck map and the lift bound

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type), §3.1 (p. 66, the neck blocks) and Appendix 5.1, for
the ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The far neck map `GWMemoir.p1nnFar` composes with a *background*: the reading of the centre
`u₀ = p1NFold` in the chart `φ` of `S²` at `e₂`, as a smooth point of `(H^{3+m,δ_m})²`.  Here:

* `p1nnXi`: `ξ(y) = κ(u₀ y) φ(u₀ y)`, `κ` the height cut-off `p1nsCut (−1/2) (1/2)` (`1` near
  `e₂`, `0` near `−e₂`), a smooth map `S² ⊔ S² → ℝ²` (`contMDiff_p1nnXi`) vanishing at the nodal
  points (`p1nnXi_node`);
* `p1nnBg A j`: the neck representatives of `ξ` at the nodal point `j` of an atlas `A` with
  the standard neck charts, on level `0`; **`p1nnBg_mem_smooth`**: a point of `E_∞` for weights
  `δ_m < 2π` (Memoir p. 66: smooth sections decay like `e^{−2πs}`); `p1nnBg_val`: its values;
* **`p1nnBg_val_main`**: on the neck at `inl e₂` with `s₀ = 1`, for `s ≥ 0`, the background is
  `β(s) · e_l*(φ(χ⁻¹(e^{−2π((s + 1) + it)})))`, the reading of `u₀` itself.

The lift `ψ_p = id + d(p) + r̂(p, ·)` of `GWMemoir.p1nn_neck_nf` moves the first coordinate by at
most `‖d(p)‖ + 1/4` (**`p1nn_lift_fst`**, from `|r̂| ≤ 2|Λ − 1| ≤ 1/4`), and `‖d(λ)‖ ≤ 1/8` for
`|λ − 1| ≤ 1/8` (`p1nn_norm_D_le`).  So on `s ≥ s₁ + 3/8` the pull-back by `ψ_p` reads the old
block where `s ≥ s₁` (the far region, where the cut-off of the old block is `1`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold MeasureTheory
open Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck.Trans257 (lift257_η)

/-! ## 1. The lift moves the first coordinate by a bounded amount -/

section Lift

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {Λ : ℂ × W → ℂ}

/-- `|r̂(p, z)| ≤ 2|Λ(p) − 1|` for all `z`. -/
lemma p1nn_norm_Rc_le (hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8) (p : ℂ × W) (z : ℂ) :
    ‖p1nnRc Λ p z‖ ≤ 2 * ‖Λ p - 1‖ := by
  unfold p1nnRc Neck.Trans257.lift257_cut
  obtain ⟨hk0, hk1⟩ := Neck.Trans257.lift257_κ_mem (1 * z.re)
  by_cases hz : -1 ≤ z.re
  · have h := (p1nn_Rt_small hΛb p hz).1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk0]
    calc Neck.Trans257.lift257_κ (1 * z.re) * ‖p1nnRt Λ p z‖ ≤ 1 * ‖p1nnRt Λ p z‖ :=
          mul_le_mul_of_nonneg_right hk1 (norm_nonneg _)
      _ ≤ 2 * ‖Λ p - 1‖ := by linarith
  · rw [Neck.Trans257.lift257_κ_zero (by linarith), zero_smul, norm_zero]
    positivity

/-- **`‖d(λ)‖ ≤ 1/8`** for `|λ − 1| ≤ 1/8`. -/
lemma p1nn_norm_D_le {l : ℂ} (hl : ‖l - 1‖ ≤ 1 / 8) : ‖p1nnD l‖ ≤ 1 / 8 := by
  have hpi := Real.pi_gt_three
  have h1 : ‖Complex.log (1 + (l - 1))‖ ≤ 3 / 2 * ‖l - 1‖ :=
    Complex.norm_log_one_add_half_le_self (hl.trans (by norm_num))
  rw [add_sub_cancel] at h1
  unfold p1nnD
  rw [norm_div, norm_neg]
  have h2 : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; norm_num
  rw [h2, div_le_iff₀ (by positivity)]
  nlinarith

/-- **The lift moves the first coordinate by at most `‖d(p)‖ + 1/4`**:
`|ψ_p(x)₁ − x₁| ≤ ‖d(p)‖ + 2|Λ(p) − 1| ≤ ‖d(p)‖ + 1/4`. -/
theorem p1nn_lift_fst (hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8) (dd : ℂ × W → ℂ) (p : ℂ × W)
    (x : ℝ × ℝ) :
    |(Neck.Trans257.lift257_Ψ dd (p1nnRc Λ) (p, x)).1 - x.1| ≤ ‖dd p‖ + 1 / 4 := by
  rw [Neck.Trans257.lift257_Ψ_eq]
  simp only [Neck.Trans257.pull257_vec, Complex.add_re, Neck.Trans257.lift257_toC_re]
  have h1 := Complex.abs_re_le_norm (dd p)
  have h2 := Complex.abs_re_le_norm (p1nnRc Λ p (Neck.Trans257.lift257_toC x))
  have h3 := p1nn_norm_Rc_le hΛb p (Neck.Trans257.lift257_toC x)
  have h4 := hΛb p
  have e : x.1 + (dd p).re + (p1nnRc Λ p (Neck.Trans257.lift257_toC x)).re - x.1 =
      (dd p).re + (p1nnRc Λ p (Neck.Trans257.lift257_toC x)).re := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- **Witness**: for `Λ = 1` and `d = 0` the lift is the identity, so the bound holds with
`‖d‖ = 0`. -/
theorem p1nn_lift_fst_witness (p : ℂ × W) (x : ℝ × ℝ) :
    (Neck.Trans257.lift257_Ψ (fun _ => (0 : ℂ)) (p1nnRc fun _ => (1 : ℂ)) (p, x)) = x := by
  rw [Neck.Trans257.lift257_Ψ_eq]
  have hR : p1nnRc (fun _ : ℂ × W => (1 : ℂ)) p (Neck.Trans257.lift257_toC x) = 0 := by
    unfold p1nnRc Neck.Trans257.lift257_cut p1nnRt p1nnR
    simp
  rw [hR]
  simp [Neck.Trans257.pull257_vec, Neck.Trans257.lift257_toC_apply]

end Lift

/-! ## 2. The reading of the centre in the chart at `e₂` -/

section Xi

/-- **The reading of `u₀` in the chart at `e₂`, cut off away from `e₂`**:
`ξ(y) = κ(u₀ y) φ(u₀ y)`. -/
def p1nnXi (y : S22) : E2 :=
  p1nsCut (-1 / 2) (1 / 2) (p1NFold y) • extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1NFold y)

lemma contMDiff_p1nnXi0 :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
      fun y : S2 => p1nsCut (-1 / 2) (1 / 2) y • extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y := by
  intro y
  by_cases hy : y = -pt 2
  · have hev : (fun y : S2 => p1nsCut (-1 / 2) (1 / 2) y • extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y)
        =ᶠ[𝓝 y] fun _ => (0 : E2) := by
      have ho : IsOpen {y : S2 | p1nsHt y < -1 / 2} :=
        isOpen_lt contMDiff_p1nsHt.continuous continuous_const
      have hy' : p1nsHt y < -1 / 2 := by rw [hy, p1nsHt_neg_two]; norm_num
      filter_upwards [ho.mem_nhds hy'] with z hz
      rw [p1nsCut_eq_zero (by norm_num) (le_of_lt hz), zero_smul]
    exact contMDiffAt_const.congr_of_eventuallyEq hev
  · have hs : y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := p1ns_mem_source hy
    rw [extChartAt_source] at hs
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)) y :=
      (contMDiffOn_extChartAt (n := ∞)).contMDiffAt
        ((chartAt E2 (pt 2 : S2)).open_source.mem_nhds hs)
    exact (contMDiff_p1nsCut _ _ y).smul h1

/-- `ξ` is smooth. -/
theorem contMDiff_p1nnXi : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ p1nnXi :=
  contMDiff_p1nnXi0.comp contMDiff_p1NFold

/-- `ξ` vanishes at the points over `e₂`, in particular at the nodal points. -/
theorem p1nnXi_of_fold {y : S22} (hy : p1NFold y = pt 2) : p1nnXi y = 0 := by
  rw [p1nnXi, hy, gwIso_extChartAt_self, smul_zero]

/-- `ξ = φ ∘ u₀` where the height of `u₀` is at least `1/2`. -/
theorem p1nnXi_eq {y : S22} (hy : 1 / 2 ≤ p1nsHt (p1NFold y)) :
    p1nnXi y = extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1NFold y) := by
  rw [p1nnXi, p1nsCut_eq_one (by norm_num) hy, one_smul]

end Xi

/-! ## 3. The background as a smooth point -/

section Bg

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hA in
lemma p1nn_neckSymm : NTNeckSymmSmooth A := fun j => by
  rw [hA j]; exact contMDiff_nodeChart_symm _

/-- **The background on level `M`**: the neck representatives of `ξ` at the nodal point `j`. -/
def p1nnBgL (hδ : ∀ n, δ n < 2 * Real.pi) (j : Fin A.nn) (M : ℕ) : (p1mcNU δ h0 hmono) M :=
  fun l => ntNeckHL contMDiff_p1nnXi (p1nn_neckSymm hA) δ h0 hmono M (hδ M) j l

/-- **The background**, on level `0`. -/
abbrev p1nnBg (hδ : ∀ n, δ n < 2 * Real.pi) (j : Fin A.nn) : (p1mcNU δ h0 hmono) 0 :=
  p1nnBgL hA δ h0 hmono hδ j 0

lemma p1nnBgL_toBase (hδ : ∀ n, δ n < 2 * Real.pi) (j : Fin A.nn) (M : ℕ) :
    (p1mcNU δ h0 hmono).toBase M (p1nnBgL hA δ h0 hmono hδ j M) = p1nnBg hA δ h0 hmono hδ j := by
  funext l
  rw [nt_pi_toBase]
  apply valCLM_injective (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  exact Neck.val_toBase δ h0 hmono M _

/-- **The background is a smooth point** of `(H^{3+m,δ_m})²`. -/
theorem p1nnBg_mem_smooth (hδ : ∀ n, δ n < 2 * Real.pi) (j : Fin A.nn) :
    p1nnBg hA δ h0 hmono hδ j ∈ (p1mcNU δ h0 hmono).smooth :=
  (p1mcNU δ h0 hmono).mem_smooth_iff.2 fun M =>
    ⟨p1nnBgL hA δ h0 hmono hδ j M, p1nnBgL_toBase hA δ h0 hmono hδ j M⟩

/-- The values of the background: the neck representatives of `ξ`. -/
theorem p1nnBg_val (hδ : ∀ n, δ n < 2 * Real.pi) (j : Fin A.nn) (l : Fin p1mcN) :
    (H.val (p1nnBg hA δ h0 hmono hδ j l) : ℝ × ℝ → ℝ) =ᵐ[cyl] neckRep A j l p1nnXi :=
  (ntMemLp_neckRep contMDiff_p1nnXi (p1nn_neckSymm hA) j l).coeFn_toLp

/-- The polar coordinates at `inl e₂`: `σ(s, t) = inl(χ⁻¹(e^{−2π(s + it)}))`. -/
lemma p1nn_polar_inl (p : ℝ × ℝ) :
    twoSpheres.polar holChartInl p = (Sum.inl (nodeU_chart.symm (expPolar p)) : S22) := by
  change holChartInl.symm (expPolar p) = _
  exact nodeSec_holChartInl_symm _

/-- The height of `χ⁻¹(e^{−2π(s + it)})` is at least `1/2` for `s ≥ 1`. -/
lemma p1nn_ht_polar {p : ℝ × ℝ} (hp : 1 ≤ p.1) :
    1 / 2 ≤ p1nsHt (nodeU_chart.symm (expPolar p)) := by
  rw [p1nsHt_symm]
  have hn : ‖expPolar p‖ = Real.exp (-2 * Real.pi * p.1) := by
    rw [← p1nn_E_expPolar, p1nn_norm_E]; simp
  have hpi := Real.pi_gt_three
  have he : Real.exp (-2 * Real.pi * p.1) ≤ 1 / 2 := by
    have h1 : -2 * Real.pi * p.1 ≤ -1 := by nlinarith
    calc Real.exp (-2 * Real.pi * p.1) ≤ Real.exp (-1) := Real.exp_le_exp.2 h1
      _ ≤ 1 / 2 := by
        have := Real.exp_one_gt_d9
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith
  rw [hn, le_div_iff₀ (by positivity)]
  have h0 := (Real.exp_pos (-2 * Real.pi * p.1)).le
  nlinarith

include hA in
/-- **The background on the neck at `inl e₂`**: for `s₀ = 1` and `s ≥ 0`, the neck
representative of `ξ` is `β(s) · e_l*(φ(χ⁻¹(e^{−2π((s + 1) + it)})))`. -/
theorem p1nn_neckRep_xi {j : Fin A.nn} (hj : A.node j = Sum.inl (pt 2)) (hs : A.s0 j = 1)
    (l : Fin p1mcN) {x : ℝ × ℝ} (hx : 0 ≤ x.1) :
    neckRep A j l p1nnXi x = Real.smoothTransition x.1 *
      crd l (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm (expPolar (x.1 + 1, x.2)))) := by
  have hhol : A.hol j = holChartInl := by rw [hA j, hj]; rfl
  have hnode : p1nnXi (A.node j) = 0 := p1nnXi_of_fold (by rw [hj]; rfl)
  have hsrc : (pt 2 : S2) ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := mem_extChartAt_source _
  simp only [neckRep, neckConst, hnode, map_zero, sub_zero, hhol, hs]
  rw [tangentCoordChange_self hsrc, p1nn_polar_inl, p1nnXi_eq]
  · rfl
  · exact p1nn_ht_polar (by simp; linarith)

/-- **The background on the neck at `inl e₂`**, almost everywhere on `s ≥ 0`. -/
theorem p1nnBg_val_main (hδ : ∀ n, δ n < 2 * Real.pi) {j : Fin A.nn}
    (hj : A.node j = Sum.inl (pt 2)) (hs : A.s0 j = 1) (l : Fin p1mcN) :
    ∀ᵐ x ∂cyl, 0 ≤ x.1 → (H.val (p1nnBg hA δ h0 hmono hδ j l) : ℝ × ℝ → ℝ) x =
      Real.smoothTransition x.1 *
        crd l (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm (expPolar (x.1 + 1, x.2)))) := by
  filter_upwards [p1nnBg_val hA δ h0 hmono hδ j l] with x hx hx0
  rw [hx, p1nn_neckRep_xi hA hj hs l hx0]

/-- **Witness** for the hypotheses of this section: an atlas with the standard neck charts
exists (`exists_stdNeck_atlas`), and the weights `δ_m = 2π(1 − 1/(m + 2))` are nonnegative,
strictly increasing and `< 2π`. -/
theorem p1nnBg_witness :
    (∃ A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2)), IsStdNeck A) ∧
      ∃ δ : ℕ → ℝ, 0 ≤ δ 0 ∧ StrictMono δ ∧ ∀ n, δ n < 2 * Real.pi := by
  refine ⟨exists_stdNeck_atlas _, fun n => 2 * Real.pi * (1 - 1 / ((n : ℝ) + 2)), ?_, ?_, ?_⟩
  · have := Real.pi_pos
    simp only [Nat.cast_zero, zero_add]
    nlinarith
  · intro a b hab
    have hpi := Real.pi_pos
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have h1 : 1 / ((b : ℝ) + 2) < 1 / ((a : ℝ) + 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    simp only
    nlinarith
  · intro n
    have hpi := Real.pi_pos
    have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith

end Bg

end GWMemoir
