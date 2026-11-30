import GWMemoir.AreaPGlued
import GWMemoir.NeckNegWeight

/-!
# A section of class `(3, δ₀)` at the nodal points which is not `C¹` there

For `0 < δ₀ < d < 2π` the section `η = areaPEta d` of `twoSpheres → ℝ²` is, in the chart `σ₋₁`
of the first sphere, `w ↦ A(-log|w| / 2π) e₀` with `A(s) = β(s - 1) e^{-d s}` (`β` the smooth
transition), and `0` on the second sphere.  Near `w = 0` it is `|w|^{d/2π} e₀`.

* **`areaPEta_sobInvSec`**, **`areaPEta_classStd`**: `η` is of class `H^{3,δ₀}` (`SobInvSec`) and
  of class `(3, δ₀)` in the standard charts at the nodal points (`AreaPClassStd`); its polar
  reading is `A(s) ℓ(e₀)`.
* **`areaPEta_not_contMDiffAt`**: `η` is not `C¹` at the nodal point `inl e₂`, since
  `|w|^{d/2π}` with `d/2π < 1` is not differentiable at `0`.
* `areaP_isHlocNear_of_eventually`: a map which is smooth near `x` is `H^k_loc` near `x`.
* **`areaP_glued_witness`**: for every cut-off `β`, `(0, η)` lies in the splicing core and the
  glued map over `a = 0` is a stable map into `(ℝ², ω₀)` with vanishing area, by
  `areaP_glued_stableMap_node_sob`; the condition `C¹` at the nodal points of
  `memoir_glued_stableMap_node_sob` does not hold for it.
-/

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The profile `A(s) = β(s - 1) e^{-d s}` -/

section Profile

/-- The transition `s ↦ β(s - 1)`: `0` for `s ≤ 1`, `1` for `s ≥ 2`. -/
def areaPTr (s : ℝ) : ℝ := Real.smoothTransition (s - 1)

lemma areaPTr_contDiff : ContDiff ℝ ∞ areaPTr :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

/-- The profile `A(s) = β(s - 1) e^{-d s}`. -/
def areaPA (d s : ℝ) : ℝ := areaPTr s * Real.exp (d * s * (-1))

lemma areaPA_contDiff (d : ℝ) : ContDiff ℝ ∞ (areaPA d) := by
  unfold areaPA
  exact areaPTr_contDiff.mul (Real.contDiff_exp.comp (by fun_prop))

lemma areaPA_eq_zero {d s : ℝ} (hs : s ≤ 1) : areaPA d s = 0 := by
  rw [areaPA, areaPTr, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

lemma areaPA_eq_exp {d s : ℝ} (hs : 2 ≤ s) : areaPA d s = Real.exp (-(d * s)) := by
  rw [areaPA, areaPTr, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  congr 1; ring

lemma abs_areaPA_le (d s : ℝ) : |areaPA d s| ≤ Real.exp (-(d * s)) := by
  rw [areaPA, abs_mul, areaPTr, abs_of_nonneg (Real.smoothTransition.nonneg _),
    abs_of_pos (Real.exp_pos _)]
  calc Real.smoothTransition (s - 1) * Real.exp (d * s * (-1)) ≤ 1 * Real.exp (d * s * (-1)) :=
        mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (Real.exp_pos _).le
    _ = Real.exp (-(d * s)) := by rw [one_mul]; congr 1; ring

lemma areaPTr_mul_areaPA (d s : ℝ) : Real.smoothTransition s * areaPA d s = areaPA d s := by
  by_cases hs : s ≤ 1
  · rw [areaPA_eq_zero hs, mul_zero]
  · rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- On an open set where `f` vanishes, all its derivatives vanish. -/
lemma areaP_iteratedDeriv_eq_zero {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ∀ s ∈ U, f s = 0) : ∀ n, ∀ s ∈ U, iteratedDeriv n f s = 0 := by
  intro n
  induction n with
  | zero => intro s hs; simpa using hf s hs
  | succ n ih =>
    intro s hs
    rw [iteratedDeriv_succ]
    have h : iteratedDeriv n f =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [hU.mem_nhds hs] with y hy using ih y hy
    rw [h.deriv_eq, deriv_const]

lemma areaPTr_deriv_bdd (i : ℕ) : ∃ B, ∀ s, |iteratedDeriv i areaPTr s| ≤ B := by
  rcases i with _ | j
  · refine ⟨1, fun s => ?_⟩
    simp only [iteratedDeriv_zero, areaPTr]
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · have hcs : HasCompactSupport (deriv areaPTr) := by
      refine HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := 2)) fun s hs => ?_
      simp only [mem_Icc, not_and_or, not_le] at hs
      rcases hs with hs | hs
      · have h : areaPTr =ᶠ[𝓝 s] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds hs] with y hy
          rw [areaPTr, Real.smoothTransition.zero_of_nonpos (by simp at hy; linarith)]
        rw [h.deriv_eq, deriv_const]
      · have h : areaPTr =ᶠ[𝓝 s] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds hs] with y hy
          rw [areaPTr, Real.smoothTransition.one_of_one_le (by simp at hy; linarith)]
        rw [h.deriv_eq, deriv_const]
    have hcs' : ∀ m : ℕ, HasCompactSupport (deriv^[m] (deriv areaPTr)) := by
      intro m
      induction m with
      | zero => exact hcs
      | succ m ih => rw [Function.iterate_succ_apply']; exact ih.deriv
    have hc : Continuous (iteratedDeriv (j + 1) areaPTr) :=
      areaPTr_contDiff.continuous_iteratedDeriv _ (by exact_mod_cast le_top)
    rw [iteratedDeriv_succ', iteratedDeriv_eq_iterate] at hc ⊢
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support (hcs' j)
    exact ⟨C, fun s => by simpa [Real.norm_eq_abs] using hC s⟩

/-- **Derivative bounds of the profile**: `|A^{(n)}(s)| ≤ M e^{-d|s|}`. -/
lemma areaPA_deriv_bound {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ s, |iteratedDeriv n (areaPA d) s| ≤ M * Real.exp (-d * |s|) := by
  choose B hB using areaPTr_deriv_bdd
  set M := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |B i| * d ^ (n - i) with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨M, hM0, fun s => ?_⟩
  by_cases hs : s < 1
  · rw [areaP_iteratedDeriv_eq_zero isOpen_Iio (fun y hy => areaPA_eq_zero (le_of_lt hy)) n s hs,
      abs_zero]
    positivity
  push Not at hs
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ s)]
  have hexp : ContDiff ℝ ∞ fun s : ℝ => Real.exp (d * s * (-1)) :=
    Real.contDiff_exp.comp (by fun_prop)
  have h := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) areaPTr_contDiff hexp s
    (n := n) (by exact_mod_cast le_top)
  have hg : ∀ j, ‖iteratedFDeriv ℝ j (fun s : ℝ => Real.exp (d * s * (-1))) s‖ =
      d ^ j * Real.exp (-d * s) := by
    intro j
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have e : (fun s : ℝ => Real.exp (d * s * (-1))) = fun s => Real.exp ((-d) * s) := by
      funext s; congr 1; ring
    rw [e, iteratedDeriv_exp_const_mul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
      abs_of_nonneg hd, abs_of_pos (Real.exp_pos _)]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hg] at h
  rw [← Real.norm_eq_abs]
  refine h.trans ?_
  rw [hM, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hBi : ‖iteratedDeriv i areaPTr s‖ ≤ |B i| := (hB i s).trans (le_abs_self _)
  calc (n.choose i : ℝ) * ‖iteratedDeriv i areaPTr s‖ * (d ^ (n - i) * Real.exp (-d * s))
      ≤ (n.choose i : ℝ) * |B i| * (d ^ (n - i) * Real.exp (-d * s)) := by gcongr
    _ = (n.choose i : ℝ) * |B i| * d ^ (n - i) * Real.exp (-d * s) := by ring

/-- A function of `s` whose derivatives decay like `e^{-d|s|}` lies in `H^{m,δ}` for `δ < d`. -/
lemma areaP_smoothW_fun_s {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {δ d : ℝ} (hδd : δ < d)
    (hb : ∀ i, ∃ M, 0 ≤ M ∧ ∀ s, |iteratedDeriv i χ s| ≤ M * Real.exp (-d * |s|)) :
    SmoothW δ (fun x : ℝ × ℝ => χ x.1) where
  smPer := ⟨hχ.comp contDiff_fst, fun _ _ => rfl⟩
  memLp a b := by
    rw [NeckNeg.pD_fun_s hχ]
    split_ifs with h
    · obtain ⟨M, hM0, hM⟩ := hb a
      have hc : Continuous fun x : ℝ × ℝ => wt δ x * iteratedDeriv a χ x.1 :=
        (continuous_wt δ).mul
          ((hχ.continuous_iteratedDeriv a (by exact_mod_cast le_top)).comp continuous_fst)
      refine ((memLp_wt_neg (sub_pos.2 hδd)).const_mul M).of_le hc.aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (wt_pos δ x)]
      rw [abs_of_nonneg hM0, abs_of_pos (wt_pos _ x)]
      calc wt δ x * |iteratedDeriv a χ x.1| ≤ wt δ x * (M * Real.exp (-d * |x.1|)) :=
            mul_le_mul_of_nonneg_left (hM x.1) (wt_pos δ x).le
        _ = M * wt (-(d - δ)) x := by
            simp only [wt]
            rw [mul_left_comm, ← Real.exp_add]
            congr 2; ring
    · convert (MemLp.zero : MemLp (0 : ℝ × ℝ → ℝ) 2 cyl) using 1
      funext x; simp

lemma MemH.areaP_const_mul {k : ℕ} {δ : ℝ} {F : ℝ × ℝ → ℝ} (h : MemH k δ F) (c : ℝ) :
    MemH k δ fun x => c * F x := fun a b hab => by
  obtain ⟨g, hg, hw⟩ := h a b hab
  exact ⟨fun x => c * g x, hg.const_mul c,
    MemLp.ae_eq (ae_of_all _ fun x => by simp only; ring) (hw.const_mul c)⟩

lemma areaP_memH_zero (k : ℕ) (δ : ℝ) : MemH k δ (fun _ : ℝ × ℝ => (0 : ℝ)) := fun a b _ =>
  ⟨0, fun φ _ => by simp, by simpa using (MemLp.zero : MemLp (0 : ℝ × ℝ → ℝ) 2 cyl)⟩

end Profile

/-! ## 2. `H^k_loc` near points where the map is smooth -/

section Hloc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A map smooth near `x` is of class `H^k_loc` near `x`**, on a surface whose charts are onto
`ℝ²`: the placement of a small disc lies where the map is smooth. -/
theorem areaP_isHlocNear_of_eventually {m : ℕ} (X : NodalSurface m)
    (hX : ∀ x : X.S, (extChartAt 𝓘(ℝ, E2) x).target = univ) {u : X.S → E} {x : X.S}
    (hu : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u z) (k : ℕ) :
    X.IsHlocNear (E := E) k u x := by
  set φ := extChartAt 𝓘(ℝ, E2) x with hφ
  set y₀ := φ x with hy₀
  have hsymm : ∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ φ.symm y := fun y =>
    (contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt (by rw [hX]; exact univ_mem)
  have hx : φ.symm y₀ = x := extChartAt_to_inv x
  have hv : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ (u ∘ φ.symm) y := by
    have hc : Tendsto φ.symm (𝓝 y₀) (𝓝 x) := by
      have := (hsymm y₀).continuousAt.tendsto
      rwa [hx] at this
    filter_upwards [hc.eventually hu] with y hy
    exact contMDiffAt_iff_contDiffAt.1 (hy.comp y (hsymm y))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hv
  set ε := r / 2 with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨ε, hε0, fun _ _ => ⟨by rw [hX]; trivial, by
    rw [extChartAt_model_space_eq_id]; trivial⟩, fun ℓ => ?_⟩
  have hs : ∀ i : Fin 2, ContDiff ℝ ∞ fun r : ℝ => EuclideanSpace.single i r := fun i => by
    have : (fun r : ℝ => EuclideanSpace.single i r) = fun r => r • EuclideanSpace.single i 1 := by
      funext r; ext j; simp [PiLp.single_apply]
    rw [this]; exact contDiff_id.smul contDiff_const
  have hP : ContDiff ℝ ∞ (X.place x ε) := by
    unfold NodalSurface.place
    have h01 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (EuclideanSpace.single (0 : Fin 2) p.1 : E2) +
        EuclideanSpace.single (1 : Fin 2) (p.2 - 1/2) :=
      ((hs 0).comp contDiff_fst).add ((hs 1).comp (contDiff_snd.sub contDiff_const))
    exact contDiff_const.add (h01.const_smul ε)
  set R : ℝ × ℝ → ℝ := fun p => p.1 ^ 2 + (p.2 - 1/2) ^ 2 with hR
  have hRc : Continuous R := by fun_prop
  set G : ℝ × ℝ → ℝ := fun p =>
    Real.smoothTransition (2 - 4 * R p) * ℓ (u (φ.symm (X.place x ε p))) with hG
  have hPball : ∀ p, R p < 1 → X.place x ε p ∈ Metric.ball y₀ r := by
    intro p hp
    have hp' : p.1 ^ 2 + (p.2 - 1/2) ^ 2 < 1 := hp
    have h1 : |p.1| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one]; nlinarith [sq_nonneg (p.2 - 1/2)]
    have h2 : |p.2 - 1/2| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one]; nlinarith [sq_nonneg p.1]
    have e : X.place x ε p - y₀ = ε • ((EuclideanSpace.single (0 : Fin 2) p.1 : E2) +
        EuclideanSpace.single (1 : Fin 2) (p.2 - 1/2)) := by
      simp only [NodalSurface.place]; exact add_sub_cancel_left _ _
    have hn : ∀ (i : Fin 2) (a : ℝ), ‖(EuclideanSpace.single i a : E2)‖ = |a| := fun i a => by
      simp
    rw [Metric.mem_ball, dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
    calc ε * ‖(EuclideanSpace.single (0 : Fin 2) p.1 : E2) +
          EuclideanSpace.single (1 : Fin 2) (p.2 - 1/2)‖
        ≤ ε * (|p.1| + |p.2 - 1/2|) := by
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [hn, hn]
      _ < ε * 2 := by gcongr; linarith
      _ = r := by rw [hε]; ring
  have hGs : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : R p < 1
    · have hst : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition (2 - 4 * R q) :=
        Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (by fun_prop)))
      exact hst.contDiffAt.mul (ℓ.contDiff.contDiffAt.comp p
        ((hball _ (hPball p hp)).comp p hP.contDiffAt))
    · push Not at hp
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have : ∀ᶠ q in 𝓝 p, 1 / 2 < R q :=
        hRc.continuousAt.eventually (lt_mem_nhds (by linarith))
      filter_upwards [this] with q hq
      simp only [hG]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  have h := nodeSec_memH_cutoff hGs k 0
  convert h using 1
  funext p
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, hG]
  by_cases hp : Real.smoothTransition (2 - 16 * (p.1 ^ 2 + (p.2 - 1/2) ^ 2)) = 0
  · rw [hp, zero_mul, zero_mul]
  · have hpos : 0 < 2 - 16 * (p.1 ^ 2 + (p.2 - 1/2) ^ 2) := by
      by_contra hc
      exact hp (Real.smoothTransition.zero_of_nonpos (not_lt.1 hc))
    rw [Real.smoothTransition.one_of_one_le (x := 2 - 4 * R p) (by simp only [hR]; linarith),
      one_mul]

end Hloc

/-! ## 3. The section -/

section Section

variable {d : ℝ}

/-- The section in the chart `σ₋₁`: `w ↦ A(-log|w| / 2π) e₀` (and `0` at `w = 0`). -/
def areaPH (d : ℝ) (w : ℂ) : E2 := areaPA d (-Real.log ‖w‖ / (2 * Real.pi)) • areaE 0

lemma areaPH_zero : areaPH d 0 = 0 := by
  simp [areaPH, areaPA_eq_zero (by norm_num : (0 : ℝ) ≤ 1)]

lemma areaPH_expPolar (p : ℝ × ℝ) : areaPH d (expPolar p) = areaPA d p.1 • areaE 0 := by
  rw [areaPH, norm_expPolar, Real.log_exp]
  congr 2
  field_simp

lemma areaPH_contDiffAt {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ (areaPH d) w := by
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) w := contDiffAt_norm ℝ hw
  have hl : ContDiffAt ℝ ∞ (fun w : ℂ => Real.log ‖w‖) w :=
    (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hw)).comp w hn
  exact ((areaPA_contDiff d).contDiffAt.comp w (hl.neg.div_const _)).smul contDiffAt_const

lemma areaPH_eq_zero {w : ℂ} (hw : Real.exp (-2 * Real.pi) ≤ ‖w‖) : areaPH d w = 0 := by
  have hw0 : 0 < ‖w‖ := (Real.exp_pos _).trans_le hw
  have hl : -2 * Real.pi ≤ Real.log ‖w‖ := by
    rw [← Real.log_exp (-2 * Real.pi)]; exact Real.log_le_log (Real.exp_pos _) hw
  rw [areaPH, areaPA_eq_zero, zero_smul]
  rw [div_le_one (by positivity)]
  linarith

lemma areaP_exp_log_eq {w : ℂ} (hw : w ≠ 0) :
    Real.exp (-(d * (-Real.log ‖w‖ / (2 * Real.pi)))) = ‖w‖ ^ (d / (2 * Real.pi)) := by
  rw [Real.rpow_def_of_pos (norm_pos_iff.2 hw)]
  congr 1
  field_simp

lemma norm_areaPH_le (w : ℂ) (hd : 0 < d) : ‖areaPH d w‖ ≤ ‖w‖ ^ (d / (2 * Real.pi)) := by
  by_cases hw : w = 0
  · subst hw; rw [areaPH_zero, norm_zero]; exact Real.rpow_nonneg (norm_nonneg _) _
  have hn : ‖areaE 0‖ = 1 := by simp
  rw [areaPH, norm_smul, hn, mul_one, Real.norm_eq_abs, ← areaP_exp_log_eq hw]
  exact abs_areaPA_le _ _

lemma areaPH_continuous (hd : 0 < d) : Continuous (areaPH d) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [ContinuousAt, areaPH_zero]
    have hα : 0 < d / (2 * Real.pi) := by positivity
    have ht : Tendsto (fun w : ℂ => ‖w‖ ^ (d / (2 * Real.pi))) (𝓝 0) (𝓝 0) := by
      have := ((continuous_norm.rpow_const fun _ => Or.inr hα.le).tendsto (0 : ℂ))
      rwa [norm_zero, Real.zero_rpow hα.ne'] at this
    exact squeeze_zero_norm (fun w => norm_areaPH_le w hd) ht
  · exact (areaPH_contDiffAt hw).continuousAt

/-- **`|w|^{d/2π}` with `d < 2π` is not differentiable at `0`**. -/
theorem areaPH_not_differentiableAt (hd : 0 < d) (hd' : d < 2 * Real.pi) :
    ¬ DifferentiableAt ℝ (areaPH d) 0 := by
  intro hdiff
  set α := d / (2 * Real.pi) with hα
  have hα1 : α < 1 := (div_lt_one (by positivity)).2 hd'
  obtain ⟨C, hC⟩ := hdiff.hasFDerivAt.isBigO_sub.bound
  have hT : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := Complex.continuous_ofReal.tendsto 0
    rw [Complex.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 := hT.eventually hC
  have h2 : ∀ᶠ x : ℝ in 𝓝[>] 0, x < Real.exp (-4 * Real.pi) :=
    nhdsWithin_le_nhds (gt_mem_nhds (Real.exp_pos _))
  have h4 := (tendsto_rpow_neg_nhdsGT_zero (y := α - 1) (by linarith)).eventually_gt_atTop C
  obtain ⟨x, h1x, h2x, h4x, hx0⟩ := (h1.and (h2.and (h4.and self_mem_nhdsWithin))).exists
  have hx0' : (0 : ℝ) < x := hx0
  have hxn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0']
  have hHx : ‖areaPH d (x : ℂ)‖ = x ^ α := by
    have hx0c : (x : ℂ) ≠ 0 := by exact_mod_cast hx0'.ne'
    have hs : 2 ≤ -Real.log ‖(x : ℂ)‖ / (2 * Real.pi) := by
      rw [hxn, le_div_iff₀ (by positivity)]
      have : Real.log x < -4 * Real.pi := by
        rw [← Real.log_exp (-4 * Real.pi)]; exact Real.log_lt_log hx0' h2x
      linarith
    have hn : ‖areaE 0‖ = 1 := by simp
    rw [areaPH, areaPA_eq_exp hs, norm_smul, hn, mul_one, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), areaP_exp_log_eq hx0c, hxn]
  rw [areaPH_zero, sub_zero, sub_zero, hHx, hxn] at h1x
  have : x ^ (α - 1) ≤ C := by
    rw [Real.rpow_sub_one hx0'.ne', div_le_iff₀ hx0']; exact h1x
  linarith

open Classical in
/-- The section on the first sphere: `A(-log|χ(y)| / 2π) e₀`, and `0` at `-e₂`. -/
def areaPW (d : ℝ) (y : S2) : E2 := if y = -pt 2 then 0 else areaPH d (nodeU_chart y)

lemma areaPW_chi (w : ℂ) : areaPW d (nodeU_chart.symm w) = areaPH d w := by
  rw [areaPW, if_neg (nodeSa_chi_symm_ne w), nodeSa_chi_chi_symm]

lemma areaPW_pt2 : areaPW d (pt 2) = 0 := by
  rw [← nodeSa_chi_symm_zero, areaPW_chi, areaPH_zero]

lemma areaPW_comp_chi : areaPW d ∘ nodeU_chart.symm = areaPH d := funext areaPW_chi

lemma areaPW_sig_contDiff : ContDiff ℝ ∞ (areaPW d ∘ sig.symm) := by
  rw [contDiff_iff_contDiffAt]
  intro ζ
  by_cases hζ : ζ = 0
  · subst hζ
    refine (contDiffAt_const (c := (0 : E2))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with ζ hζ
    rw [mem_ball_zero_iff] at hζ
    simp only [Function.comp_apply]
    by_cases h0 : ζ = 0
    · subst h0; rw [nodeSa_sig_symm_zero, areaPW, if_pos rfl]
    · rw [← nodeSa_chi_symm_inv h0, areaPW_chi, areaPH_eq_zero]
      have hp : 0 < ‖ζ‖ := norm_pos_iff.2 h0
      have h2 : (2 : ℝ) < ‖ζ⁻¹‖ := by
        rw [norm_inv, lt_inv_comm₀ (by norm_num) hp]; linarith
      have h3 : Real.exp (-2 * Real.pi) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
      linarith
  · have hs : ContDiffAt ℝ ∞ (fun ζ : ℂ => areaPH d ζ⁻¹) ζ :=
      (areaPH_contDiffAt (inv_ne_zero hζ)).comp ζ (contDiffAt_inv ℝ hζ)
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hζ] with ζ' hζ'
    simp only [Function.comp_apply, ← nodeSa_chi_symm_inv hζ', areaPW_chi]

lemma areaPW_contMDiffAt {y : S2} (hy : y ≠ pt 2) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (areaPW d) y := by
  refine nodeSec_contMDiffAt_sig hy (areaPW_sig_contDiff (d := d)).contDiffAt ?_
  filter_upwards [sig.open_source.mem_nhds ((mem_sig_source_iff _).2 hy)] with y' hy'
  simp only [Function.comp_apply, sig.left_inv hy']

lemma areaPW_continuous (hd : 0 < d) : Continuous (areaPW d) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y = pt 2
  · subst hy
    have hc : ContinuousAt (areaPH d ∘ nodeU_chart) (pt 2) :=
      (areaPH_continuous hd).continuousAt.comp
        (contMDiffAt_holChart (-1) (by norm_num) nodeSec_pt2_mem_chi_source).continuousAt
    refine hc.congr ?_
    filter_upwards [nodeU_chart.open_source.mem_nhds nodeSec_pt2_mem_chi_source] with y' hy'
    rw [Function.comp_apply, areaPW, if_neg ((nodeSa_mem_chi_source_iff y').1 hy')]
  · exact (areaPW_contMDiffAt hy).continuousAt

/-- **The section `η`**: `areaPW d` on the first sphere, `0` on the second. -/
def areaPEta (d : ℝ) : twoSpheres.S → E2 := Sum.elim (areaPW d) fun _ => 0

lemma areaPEta_continuous (hd : 0 < d) : Continuous (areaPEta d) :=
  (areaPW_continuous hd).sumElim continuous_const

lemma areaPEta_match : areaPEta d nodeU_x = areaPEta d nodeU_y := by
  change areaPW d (pt 2) = 0
  exact areaPW_pt2

lemma areaPEta_contMDiffAt {z : twoSpheres.S} (hz : z ≠ Sum.inl (pt 2)) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (areaPEta d) z := by
  rcases z with y | y
  · have hy : y ≠ pt 2 := fun h => hz (by rw [h])
    exact contMDiffAt_inl_iff.2 (areaPW_contMDiffAt hy)
  · exact contMDiffAt_inr_iff.2 contMDiffAt_const

/-- **The class `(3, δ)` at the nodal points in the standard charts**, `δ < d`: the polar reading
at `inl e₂` is `A(s) ℓ(e₀)`, and `0` at `inr e₂`. -/
theorem areaPEta_classStd (hd : 0 < d) {δ : ℝ} (hδd : δ < d) (k : ℕ) :
    AreaPClassStd k δ (areaPEta d) := by
  constructor
  · refine ⟨0, fun ℓ => ?_⟩
    have h := MemH.areaP_const_mul ((areaP_smoothW_fun_s (areaPA_contDiff d) hδd
      (areaPA_deriv_bound hd.le)).memH k) (ℓ (areaE 0))
    convert h using 1
    funext p
    have hp : twoSpheres.polar holChartInl p =
        (Sum.inl (nodeU_chart.symm (expPolar p)) : S22) :=
      (twoSpheres.polar_eq _ p).trans (nodeSec_holChartInl_symm _)
    rw [hp]
    change Real.smoothTransition (p.1 - 0) * ℓ (areaPW d (nodeU_chart.symm (expPolar p)) -
      areaPW d (pt 2)) = _
    rw [areaPW_chi, areaPW_pt2, areaPH_expPolar, sub_zero, sub_zero, map_smul, smul_eq_mul,
      ← mul_assoc, areaPTr_mul_areaPA, mul_comm]
  · refine ⟨0, fun ℓ => ?_⟩
    convert areaP_memH_zero k δ using 1
    funext p
    have hp : twoSpheres.polar holChartInr p =
        (Sum.inr (nodeU_chart.symm (expPolar p)) : S22) :=
      (twoSpheres.polar_eq _ p).trans (nodeSec_holChartInr_symm _)
    rw [hp]
    change Real.smoothTransition (p.1 - 0) * ℓ ((0 : E2) - 0) = 0
    simp

/-- **`η` is of class `H^{3,δ}`** (`SobInvSec`) for `δ < d`. -/
theorem areaPEta_sobInvSec (hd : 0 < d) {δ : ℝ} (hδd : δ < d) (k : ℕ) :
    SobInvSec k δ (areaPEta d) := by
  refine ⟨areaPEta_continuous hd, (areaPEta_classStd hd hδd k).isClassNear, fun x hx => ?_⟩
  have hx' : x ≠ Sum.inl (pt 2) := by
    rintro rfl
    exact hx _ (show s(Sum.inl (pt 2), Sum.inr (pt 2)) ∈ twoSpheres.nodes from rfl)
      (Sym2.mem_mk_left _ _)
  refine areaP_isHlocNear_of_eventually twoSpheres twoSpheres_target ?_ k
  filter_upwards [isOpen_ne.mem_nhds hx'] with z hz using areaPEta_contMDiffAt hz

/-- **`η` is not `C¹` at the nodal point `inl e₂`**, for `d < 2π`. -/
theorem areaPEta_not_contMDiffAt (hd : 0 < d) (hd' : d < 2 * Real.pi) :
    ¬ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (areaPEta d) (Sum.inl (pt 2)) := by
  intro h
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (areaPW d) (nodeU_chart.symm 0) := by
    rw [nodeSa_chi_symm_zero]; exact contMDiffAt_inl_iff.1 h
  have h2 := h1.comp 0 ((contMDiff_holChart_symm (-1) (by norm_num)).contMDiffAt.of_le
    (by simp))
  rw [areaPW_comp_chi] at h2
  exact areaPH_not_differentiableAt hd hd'
    ((contMDiffAt_iff_contDiffAt.1 h2).differentiableAt one_ne_zero)

end Section

/-! ## 4. The witness -/

/-- **A section of class `(3, δ₀)` at the nodal points which is not `C¹` there**: for
`0 < δ₀ < 2π` there is `η : twoSpheres → ℝ²` of class `H^{3,δ₀}` (`SobInvSec`), of class
`(3, δ₀)` in the standard charts at the nodal points, matching at the node, and not `C¹` at
`inl e₂`. -/
theorem areaP_witness {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 2 * Real.pi) :
    ∃ η : twoSpheres.S → E2, SobInvSec 3 δ η ∧ AreaPClassStd 3 δ η ∧ η nodeU_x = η nodeU_y ∧
      ¬ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 η (Sum.inl (pt 2)) := by
  set d := (δ + 2 * Real.pi) / 2
  have hd : 0 < d := by positivity
  have hδd : δ < d := by simp only [d]; linarith
  have hd' : d < 2 * Real.pi := by simp only [d]; linarith
  exact ⟨areaPEta d, areaPEta_sobInvSec hd hδd 3, areaPEta_classStd hd hδd 3, areaPEta_match,
    areaPEta_not_contMDiffAt hd hd'⟩

/-- **The glued map over `a = 0` of a section that is not `C¹` at the nodal points**: for every
cut-off `β` and `0 < δ₀ < 2π` there is `η`, not `C¹` at `inl e₂`, with `(0, η)` in the splicing
core and a stable map of class `(3, δ₀)` into `(ℝ², ω₀)` representing `α_{(0,η)}` whose area
vanishes on every component. -/
theorem areaP_glued_witness {β : ℝ → ℝ} (hβ : IsCutoff β) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 2 * Real.pi) :
    ∃ η : twoSpheres.S → E2, ¬ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 η (Sum.inl (pt 2)) ∧
      ∃ hK : ((0 : ℂ), η) ∈ nodeU_K nodeU_stdDisks β, ∃ α : StableMap omE2 4 3 δ,
        nodeSa_IsFam (Equiv.refl E2) 0 β α 0 hK.1 η ∧ ∀ x, α.dom.area omE2 α.u x = 0 := by
  obtain ⟨η, hη, hcl, hm, hn⟩ := areaP_witness hδ hδ'
  have hK : ((0 : ℂ), η) ∈ nodeU_K nodeU_stdDisks β :=
    ⟨by simp, nodeU_mem_sec_of_continuous nodeU_stdDisks hη.1 hm, fun h => absurd rfl h⟩
  exact ⟨η, hn, hK, areaP_glued_stableMap_node_sob 3 omE2 hβ le_rfl 0 hK hη hδ hδ'.le
    fun _ => hcl⟩

end GWMemoir
