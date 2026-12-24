import SFT.Orbit.CircleDegree
import SFT.Orbit.ParamCompositionTest
import GWMemoir.ParamIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The phase of a perturbed periodic orbit

Fish–Hofer, *Notes on Polyfold Constructions II*, Sections 3.3 and 3.4: the parts of Lemma 3.41, Proposition 3.46,
Proposition 3.48 and Lemma 3.51 which concern only the circle and the space `V = ℝᴺ`.

Let `Φ` be an averaging coordinate for the embedded loop `γ₀ : S¹ → V`, and `d` the average of loops.  For a small loop `e` the
phase of `t ↦ γ₀(k t + m) + e(t)` is `m + Δ` with

  `Δ = ∮ L(k t + m, e(t)) e(t) dt`,   `L(u, z) = ∫₀¹ DΦ(γ₀(u) + τ z) dτ`,

and the two standard loops differ by

  `γ₀(k t + m + Δ) - γ₀(k t + m) = Δ · B(k t + m, Δ)`,   `B(u, Δ) = ∫₀¹ γ₀'(u + τ Δ) dτ`.

## Main results

* `AveragingCoordinate.GoodRadius ε`: for `|z| ≤ ε`, `γ₀(u) + z ∈ U` and `Φ(γ₀(u) + z)` has distance `< 1/2` from `u`;
  `exists_goodRadius`.
* `avgL A u z = L(u, z)`: **`contDiffOn_avgL`** (smooth in `(u, z)` for `|z| < ε`), **`coe_avgL_apply_self`**:
  `Φ(γ₀(u) + z) = u + L(u, z) z`; `avgL_zero`.
* `avgLCut A hε u z = L_χ(u, z) = χ(z) L(u, z)`, `χ = 1` for `|z| ≤ ε/2`, with support in `|z| < ε`:
  **`contDiff_avgLCut`** (on `ℝ × V`), **`contMDiff_avgLCut`** (on `S¹ × V`).
* `velAverage γ₀ u Δ = B(u, Δ)`: **`contDiff_velAverage`**, **`loop_shift_sub`**.
* **`nem_avgLCut`**, **`nem_velAverage`**: the functions `(m, t, z) ↦ L_χ(k t + m, z) z` and
  `((m, Δ), t, ξ) ↦ ξ B(k t + m, Δ)` satisfy the hypothesis `Nem` of the theorems on composition with parameters.
* `phaseShift A hε k m e = Δ`: **`loopAverage_eq_add_phaseShift`**, `exists_phaseShift_bound`,
  **`contDiffOn_phaseShift`** (smooth in `(m, e) ∈ ℝ × C⁰(S¹, V)`); `contDiff_coveredLoop`: `m ↦ γ₀(k · + m)` is smooth into
  `C⁰(S¹, V)`.
* `windowLoop`, `exists_windowLoop_add_mem`: the maps `(s, t) ↦ γ₀(k t + m)` and their `C⁰`-small perturbations have values in
  `U` and degree `k` (for Lemma 3.41).

On the second half-cylinder the same functions are used with `m + k ϑ` in place of `m`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric MeasureTheory
open scoped Manifold ContDiff
open GWMemoir (paramInt_contDiff)

noncomputable section

namespace SFT

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => UnitAddCircle

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace AveragingCoordinate

variable {γ : C(S¹, V)} (A : AveragingCoordinate γ)

/-! ## 1. The derivative of `Φ` -/

/-- The derivative `DΦ(y) : V → ℝ`. -/
def dPhi (y : V) : V →L[ℝ] ℝ := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) A.toFun y

/-- The derivative of a real lift of `Φ` is `DΦ`. -/
theorem hasFDerivAt_of_lift {f : V → ℝ} {y : V} (hf : DifferentiableAt ℝ f y)
    (h : ∀ᶠ y' in 𝓝 y, A.toFun y' = (f y' : S¹)) : HasFDerivAt f (A.dPhi y) y := by
  have h1 := ((hasMFDerivAt_coeCircle (f y)).comp y hf.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq h
  have h2 : A.dPhi y = fderiv ℝ f y := h1.mfderiv
  rw [h2]; exact hf.hasFDerivAt

theorem contDiffOn_dPhi : ContDiffOn ℝ ∞ A.dPhi A.domain := fun y hy => by
  obtain ⟨f, hf, h⟩ := contMDiffAt_circle_iff.1 (A.contMDiffOn.contMDiffAt (A.isOpen_domain.mem_nhds hy))
  have hf' : ContDiffAt ℝ ∞ f y := hf.contDiffAt
  have h1 : ∀ᶠ y' in 𝓝 y, DifferentiableAt ℝ f y' :=
    ((hf'.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)).mono fun _ h => h.differentiableAt one_ne_zero
  refine ((hf'.fderiv_right (m := ∞) (by simp)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [h1, eventually_eventually_nhds.2 h] with y' h2 h3
  exact (A.hasFDerivAt_of_lift h2 h3).fderiv.symm

/-- `DΦ(γ₀(u)) γ₀'(u) = 1`. -/
theorem dPhi_deriv {u : ℝ} (hγ : DifferentiableAt ℝ (fun t : ℝ => γ t) u) :
    A.dPhi (γ (u : S¹)) (deriv (fun t : ℝ => γ t) u) = 1 := by
  obtain ⟨f, hf, h⟩ := contMDiffAt_circle_iff.1
    (A.contMDiffOn.contMDiffAt (A.isOpen_domain.mem_nhds (A.mem_domain (u : S¹))))
  have h1 := A.hasFDerivAt_of_lift (hf.contDiffAt.differentiableAt (by simp)) h
  have h2 : HasDerivAt (fun t : ℝ => f (γ t)) _ u := h1.comp_hasDerivAt u hγ.hasDerivAt
  obtain ⟨n, hn⟩ := eventually_eq_add_int h2.continuousAt continuousAt_id
    ((hγ.continuousAt.eventually h).mono fun t ht => by
      have h3 : A.toFun (γ (t : S¹)) = (f (γ (t : S¹)) : S¹) := ht
      rw [← h3, A.apply_loop]; rfl)
  exact h2.unique (((hasDerivAt_id u).add_const (n : ℝ)).congr_of_eventuallyEq hn)

/-! ## 2. The function `L(u, z)` -/

/-- `ε` is a good radius: for `|z| ≤ ε` the point `γ₀(u) + z` lies in `U`, and `Φ(γ₀(u) + z)` has distance `< 1/2` from `u`. -/
def GoodRadius (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ (u : S¹) (z : V), ‖z‖ ≤ ε → (γ u, γ u + z) ∈ closePairs A.toFun A.domain

theorem exists_goodRadius : ∃ ε, A.GoodRadius ε := by
  have hO := isOpen_closePairs A.isOpen_domain A.continuousOn
  let Δ : S¹ → V × V := fun t => (γ t, γ t)
  have hK : IsCompact (range Δ) := isCompact_range (by fun_prop)
  obtain ⟨ε, hε, h⟩ := hK.exists_thickening_subset_open hO (by
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨A.mem_domain t, A.mem_domain t⟩, by simp [Δ]⟩)
  refine ⟨ε / 2, half_pos hε, fun u z hz => h (mem_thickening_iff.2 ⟨Δ u, mem_range_self _, ?_⟩)⟩
  rw [Prod.dist_eq]
  simpa [Δ, dist_eq_norm, hε] using hz.trans_lt (half_lt_self hε)

/-- Smaller radii are good. -/
theorem GoodRadius.mono {A : AveragingCoordinate γ} {ε ε' : ℝ} (h : A.GoodRadius ε) (h0 : 0 < ε') (h1 : ε' ≤ ε) :
    A.GoodRadius ε' := ⟨h0, fun u z hz => h.2 u z (hz.trans h1)⟩

/-- **The function** `L(u, z) = ∫₀¹ DΦ(γ₀(u) + τ z) dτ` (Notes II, proof of Lemma 3.51, before
(3.38)). -/
def avgL (u : S¹) (z : V) : V →L[ℝ] ℝ := ∫ τ in (0 : ℝ)..1, A.dPhi (γ u + τ • z)

theorem avgL_zero (u : S¹) : A.avgL u 0 = A.dPhi (γ u) := by simp [avgL]

variable {A} {ε : ℝ}

theorem norm_smul_le_of_mem {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (z : V) : ‖τ • z‖ ≤ ‖z‖ := by
  rw [norm_smul, Real.norm_of_nonneg hτ.1]
  exact mul_le_of_le_one_left (norm_nonneg z) hτ.2

/-- **`L(u, z) z` is the real difference `Φ(γ₀(u) + z) - u`.** -/
theorem avgL_apply_self (hε : A.GoodRadius ε) (u : S¹) {z : V} (hz : ‖z‖ ≤ ε) :
    A.avgL u z z = centeredLift (A.toFun (γ u + z) - u) := by
  have hmem : ∀ τ ∈ uIcc (0 : ℝ) 1, (γ u, γ u + τ • z) ∈ closePairs A.toFun A.domain := fun τ hτ => by
    rw [uIcc_of_le zero_le_one] at hτ
    exact hε.2 u _ ((norm_smul_le_of_mem hτ z).trans hz)
  have hline : Continuous fun τ : ℝ => γ u + τ • z := by fun_prop
  have hc : ContinuousOn (fun τ : ℝ => A.dPhi (γ u + τ • z)) (uIcc 0 1) :=
    A.contDiffOn_dPhi.continuousOn.comp hline.continuousOn fun τ hτ => (hmem τ hτ).1.2
  have hd : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ => centeredLift (A.toFun (γ u + τ • z) - u))
      (A.dPhi (γ u + τ • z) z) τ := fun τ hτ => by
    have h1 := hmem τ hτ
    obtain ⟨c, hc⟩ := surjective_coeCircle u
    let f : V → ℝ := fun y => centeredLift (A.toFun y - u) + c
    have hU := (A.contMDiffOn.contMDiffAt (A.isOpen_domain.mem_nhds h1.1.2))
    have h2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (fun y => centeredLift (A.toFun y - u)) (γ u + τ • z) :=
      ContMDiffAt.comp _ (g := centeredLift) (contMDiffAt_centeredLift (by simpa only [A.apply_loop] using h1.2))
        (contMDiffAt_circle_sub hU contMDiffAt_const)
    have h3 : HasFDerivAt f (A.dPhi (γ u + τ • z)) (γ u + τ • z) := A.hasFDerivAt_of_lift
      ((h2.contDiffAt.differentiableAt (by simp)).add_const c) (Eventually.of_forall fun y => by
        rw [AddCircle.coe_add, coe_centeredLift, hc, sub_add_cancel])
    have h4 : HasDerivAt (fun τ : ℝ => γ u + τ • z) z τ := by
      simpa using ((hasDerivAt_id τ).smul_const z).const_add (γ u)
    have h5 := (h3.comp_hasDerivAt τ h4).sub_const c
    simpa [f, comp_def] using h5
  have hi : IntervalIntegrable (fun τ : ℝ => A.dPhi (γ u + τ • z)) volume 0 1 := hc.intervalIntegrable
  rw [avgL, ContinuousLinearMap.intervalIntegral_apply hi, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.clm_apply continuousOn_const).intervalIntegrable]
  simp [A.apply_loop]

/-- **`Φ(γ₀(u) + z) = u + L(u, z) z`** in `S¹`. -/
theorem coe_avgL_apply_self (hε : A.GoodRadius ε) (u : S¹) {z : V} (hz : ‖z‖ ≤ ε) :
    A.toFun (γ u + z) = u + ((A.avgL u z z : ℝ) : S¹) := by
  rw [avgL_apply_self hε u hz, coe_centeredLift, add_sub_cancel]

variable [FiniteDimensional ℝ V]

/-- **`L` is smooth in `(u, z)`** for `|z| < ε`; `u` is a real lift of the point of `S¹`. -/
theorem contDiffOn_avgL (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) :
    ContDiffOn ℝ ∞ (fun w : ℝ × V => A.avgL (w.1 : S¹) w.2) {w | ‖w.2‖ < ε} := by
  let C : Set V := (fun p : S¹ × V => γ p.1 + p.2) '' (univ ×ˢ closedBall 0 ε)
  have hC : IsCompact C := (isCompact_univ.prod (isCompact_closedBall (0 : V) ε)).image (by fun_prop)
  have hCU : C ⊆ A.domain := by
    rintro _ ⟨⟨u, z⟩, ⟨-, hz⟩, rfl⟩
    exact (hε.2 u z (by simpa using hz)).1.2
  obtain ⟨χ, O₁, h1, -, h3, -, h5, h6, -⟩ := exists_contDiff_cutoff hC.isClosed A.isOpen_domain hCU
  have hG : ContDiff ℝ ∞ fun y => χ y • A.dPhi y := contDiff_cutoff_smul h1 A.isOpen_domain h6 A.contDiffOn_dPhi
  have hF : ContDiff ℝ ∞ fun w : ℝ × V => ∫ τ in (0 : ℝ)..1,
      (fun q : (ℝ × V) × ℝ => χ (γ (q.1.1 : S¹) + q.2 • q.1.2) • A.dPhi (γ (q.1.1 : S¹) + q.2 • q.1.2)) (w, τ) := by
    refine paramInt_contDiff (hG.comp (?_ : ContDiff ℝ ∞ fun q : (ℝ × V) × ℝ => γ (q.1.1 : S¹) + q.2 • q.1.2))
    exact (hγ.comp (contDiff_fst.comp contDiff_fst)).add (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))
  refine hF.contDiffOn.congr fun w hw => ?_
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le zero_le_one] at hτ
  have h7 : γ (w.1 : S¹) + τ • w.2 ∈ C := ⟨((w.1 : S¹), τ • w.2), ⟨mem_univ _, by
    simpa using (norm_smul_le_of_mem hτ w.2).trans hw.le⟩, rfl⟩
  simp only
  rw [h5 _ (h3 h7), one_smul]

/-! ## 3. The globally defined function `L_χ` -/

/-- The cut-off function `χ`: `χ = 1` for `|z| ≤ ε/2`, with support in `|z| ≤ 3ε/4`. -/
def orbitCut (hε : 0 < ε) : ContDiffBump (0 : V) := ⟨ε / 2, 3 * ε / 4, half_pos hε, by linarith⟩

theorem orbitCut_eq_one (hε : 0 < ε) {z : V} (hz : ‖z‖ ≤ ε / 2) : orbitCut (V := V) hε z = 1 :=
  (orbitCut (V := V) hε).one_of_mem_closedBall (by simpa [orbitCut] using hz)

theorem tsupport_orbitCut (hε : 0 < ε) : tsupport (orbitCut (V := V) hε) = closedBall 0 (3 * ε / 4) :=
  (orbitCut (V := V) hε).tsupport_eq

variable (A) in
/-- **The function `L_χ(u, z) = χ(z) L(u, z)`**, defined for all `(u, z) ∈ S¹ × V`. -/
def avgLCut (hε : 0 < ε) (u : S¹) (z : V) : V →L[ℝ] ℝ := orbitCut (V := V) hε z • A.avgL u z

theorem avgLCut_eq (hε : 0 < ε) (u : S¹) {z : V} (hz : ‖z‖ ≤ ε / 2) : A.avgLCut hε u z = A.avgL u z := by
  rw [avgLCut, orbitCut_eq_one hε hz, one_smul]

theorem avgLCut_eq_zero (hε : 0 < ε) (u : S¹) {z : V} (hz : 3 * ε / 4 ≤ ‖z‖) : A.avgLCut hε u z = 0 := by
  have h : orbitCut (V := V) hε z = 0 := (orbitCut (V := V) hε).zero_of_le_dist (by simpa [orbitCut] using hz)
  rw [avgLCut, h, zero_smul]

/-- **`L_χ` is smooth on `ℝ × V`.** -/
theorem contDiff_avgLCut (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) :
    ContDiff ℝ ∞ fun w : ℝ × V => A.avgLCut hε.1 (w.1 : S¹) w.2 := by
  have hO : IsOpen {w : ℝ × V | ‖w.2‖ < ε} := isOpen_lt (by fun_prop) continuous_const
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  by_cases hw : ‖w.2‖ < ε
  · exact ((orbitCut (V := V) hε.1).contDiff.contDiffAt.comp w contDiffAt_snd).smul
      ((contDiffOn_avgL hγ hε).contDiffAt (hO.mem_nhds hw))
  · refine (contDiffAt_const (c := (0 : V →L[ℝ] ℝ))).congr_of_eventuallyEq ?_
    have h1 : 3 * ε / 4 < ‖w.2‖ := by linarith [hε.1, not_lt.1 hw]
    have h2 : IsOpen {w : ℝ × V | 3 * ε / 4 < ‖w.2‖} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [h2.mem_nhds h1] with w' hw'
    exact avgLCut_eq_zero hε.1 _ (le_of_lt hw')

/-- A function on `S¹ × V` is smooth if its pull-back to `ℝ × V` is. -/
theorem _root_.SFT.contMDiff_prod_of_lift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : S¹ × V → F}
    (h : ContDiff ℝ ∞ fun w : ℝ × V => f ((w.1 : S¹), w.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, F) ∞ f := fun x => by
  have hs := mem_chart_source ℝ x.1
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ × V) ∞ (fun y : S¹ × V => (chartAt ℝ x.1 y.1, y.2)) x :=
    ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x.1) hs).comp x
      contMDiffAt_fst).prodMk_space contMDiffAt_snd
  refine (h.contMDiff.contMDiffAt.comp x h1).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually_mem ((chartAt ℝ x.1).open_source.mem_nhds hs)] with y hy
  exact congrArg f (Prod.ext (coe_chart_apply (chart_mem_atlas ℝ _) hy).symm rfl)

/-- **`L_χ` is smooth on `S¹ × V`.** -/
theorem contMDiff_avgLCut (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V →L[ℝ] ℝ) ∞ fun x : S¹ × V => A.avgLCut hε.1 x.1 x.2 :=
  contMDiff_prod_of_lift (contDiff_avgLCut hγ hε)

/-- `L_χ` is bounded. -/
theorem exists_avgLCut_bound (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) :
    ∃ C, 0 ≤ C ∧ ∀ u z, ‖A.avgLCut hε.1 u z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : V) ε)).exists_bound_of_continuousOn
    (contMDiff_avgLCut hγ hε).continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun u z => ?_⟩
  by_cases hz : ‖z‖ ≤ ε
  · exact (hC (u, z) ⟨mem_univ _, by simpa using hz⟩).trans (le_max_left _ _)
  · rw [avgLCut_eq_zero hε.1 u (by linarith [hε.1, not_le.1 hz]), norm_zero]
    exact le_max_right _ _

end AveragingCoordinate

/-! ## 4. The function `B(u, Δ)` -/

section Velocity

variable (γ : S¹ → V)

/-- The velocity `γ₀'(u)`. -/
def loopVel (u : ℝ) : V := deriv (fun t : ℝ => γ t) u

theorem loopVel_add_one (u : ℝ) : loopVel γ (u + 1) = loopVel γ u := by
  have h : (fun t : ℝ => γ ((t + 1 : ℝ) : S¹)) = fun t : ℝ => γ t := by funext t; rw [coeCircle_add_one]
  rw [loopVel, ← deriv_comp_add_const (f := fun t : ℝ => γ t) (a := 1), h]; rfl

/-- **The function** `B(u, Δ) = ∫₀¹ γ₀'(u + τ Δ) dτ`. -/
def velAverage (u Δ : ℝ) : V := ∫ τ in (0 : ℝ)..1, loopVel γ (u + τ * Δ)

theorem velAverage_zero [CompleteSpace V] (u : ℝ) : velAverage γ u 0 = loopVel γ u := by simp [velAverage]

theorem velAverage_add_one (u Δ : ℝ) : velAverage γ (u + 1) Δ = velAverage γ u Δ := by
  unfold velAverage
  refine intervalIntegral.integral_congr fun τ _ => ?_
  rw [show u + 1 + τ * Δ = u + τ * Δ + 1 by ring, loopVel_add_one]

variable {γ}

theorem contDiff_loopVel (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) : ContDiff ℝ ∞ (loopVel γ) :=
  (contDiff_infty_iff_deriv.1 hγ).2

/-- **`B` is smooth.** -/
theorem contDiff_velAverage [CompleteSpace V] (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) :
    ContDiff ℝ ∞ fun w : ℝ × ℝ => velAverage γ w.1 w.2 :=
  paramInt_contDiff (F := fun q : (ℝ × ℝ) × ℝ => loopVel γ (q.1.1 + q.2 * q.1.2))
    ((contDiff_loopVel hγ).comp (by fun_prop))

/-- **`γ₀(u + Δ) - γ₀(u) = Δ · B(u, Δ)`.** -/
theorem loop_add_sub [CompleteSpace V] (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (u Δ : ℝ) :
    γ ((u + Δ : ℝ) : S¹) - γ (u : S¹) = Δ • velAverage γ u Δ := by
  have hd : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ => γ ((u + τ * Δ : ℝ) : S¹)) (Δ • loopVel γ (u + τ * Δ)) τ :=
    fun τ _ => by
    have h1 : HasDerivAt (fun τ : ℝ => u + τ * Δ) Δ τ := by
      simpa using ((hasDerivAt_id τ).mul_const Δ).const_add u
    exact HasDerivAt.scomp τ (g₁ := fun t : ℝ => γ t) ((hγ.differentiable (by simp)) _).hasDerivAt h1
  have hc : Continuous fun τ : ℝ => Δ • loopVel γ (u + τ * Δ) :=
    continuous_const.smul ((contDiff_loopVel hγ).continuous.comp (by fun_prop))
  rw [velAverage, ← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp

/-- The circle point `k t + m` in terms of real lifts. -/
theorem coe_mul_add (k : ℤ) (t m : ℝ) : ((k * t + m : ℝ) : S¹) = k • (t : S¹) + (m : S¹) := by
  rw [AddCircle.coe_add, ← AddCircle.coe_zsmul, zsmul_eq_mul]

/-- **The difference of two standard loops**: `γ₀(k t + m + Δ) - γ₀(k t + m) = Δ · B(k t + m, Δ)` (Notes II, proof of
Proposition 3.48). -/
theorem loop_shift_sub [CompleteSpace V] (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (k : ℤ) (t m Δ : ℝ) :
    γ (k • (t : S¹) + ((m + Δ : ℝ) : S¹)) - γ (k • (t : S¹) + (m : S¹)) = Δ • velAverage γ (k * t + m) Δ := by
  rw [← loop_add_sub hγ, add_assoc, coe_mul_add, coe_mul_add]

end Velocity

/-! ## 5. The form used for composition with parameters -/

section Nem

variable {ι : Type} [Fintype ι]

/-- **`Ψ((m, Δ), t, ξ) = ξ · l(B(k t + m, Δ))`**, `l` a linear form on `V` (for instance a coordinate), satisfies the hypothesis
for composition with parameters: it is smooth, `1`-periodic in `t`, and vanishes for `ξ = 0`.  With `ξ = β(s - R/2 - 2) Δ` it gives
the `V`-component of the map `𝒟`, up to the sign (Notes II, (3.34), (3.35)). -/
theorem nem_velAverage [CompleteSpace V] {γ : S¹ → V} (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (k : ℤ) (l : V →L[ℝ] ℝ) :
    Orbit.Nem (P := ℝ × ℝ) (ι := Unit) fun w => w.2.2 () * l (velAverage γ (k * w.2.1 + w.1.1) w.1.2) where
  smooth := by
    refine (by fun_prop : ContDiff ℝ ∞ fun w : (ℝ × ℝ) × ℝ × (Unit → ℝ) => w.2.2 ()).mul (l.contDiff.comp ?_)
    exact (contDiff_velAverage hγ).comp
      (by fun_prop : ContDiff ℝ ∞ fun w : (ℝ × ℝ) × ℝ × (Unit → ℝ) => (k * w.2.1 + w.1.1, w.1.2))
  periodic p t z := by
    have h : ∀ (n : ℤ) (u : ℝ), velAverage γ (u + n) p.2 = velAverage γ u p.2 := fun n u => by
      have hp : Periodic (fun u => velAverage γ u p.2) 1 := fun u => velAverage_add_one γ u p.2
      simpa using hp.int_mul n u
    simp only
    rw [show (k : ℝ) * (t + 1) + p.1 = k * t + p.1 + k by ring, h]
  zero p t := by simp

variable [FiniteDimensional ℝ V]

/-- **`Ψ(m, t, z) = L_χ(k t + m, z) z`** satisfies the hypothesis for composition with parameters.  The variable `z ∈ V` is
written in coordinates, `z = T y`, `y ∈ ℝ^ι` (Notes II, (3.41)). -/
theorem nem_avgLCut {γ : C(S¹, V)} {A : AveragingCoordinate γ} {ε : ℝ} (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t)
    (hε : A.GoodRadius ε) (k : ℤ) (T : (ι → ℝ) →L[ℝ] V) :
    Orbit.Nem (P := ℝ) (ι := ι) fun w =>
      A.avgLCut hε.1 (k • (w.2.1 : S¹) + (w.1 : S¹)) (T w.2.2) (T w.2.2) where
  smooth := by
    have h1 : ContDiff ℝ ∞ fun w : ℝ × ℝ × (ι → ℝ) => T w.2.2 := T.contDiff.comp (by fun_prop)
    have h2 := ((AveragingCoordinate.contDiff_avgLCut hγ hε).comp
      ((by fun_prop : ContDiff ℝ ∞ fun w : ℝ × ℝ × (ι → ℝ) => k * w.2.1 + w.1).prodMk h1)).clm_apply h1
    simpa only [comp_def, coe_mul_add] using h2
  periodic p t z := by simp only [coeCircle_add_one]
  zero p t := by simp

end Nem

/-! ## 6. The phase shift `Δ` -/

section Phase

variable [FiniteDimensional ℝ V] {γ : C(S¹, V)} {A : AveragingCoordinate γ} {ε : ℝ}

/-- **The phase shift** `Δ = ∮ L_χ(k t + m, e(t)) e(t) dt`. -/
def phaseShift (A : AveragingCoordinate γ) (hε : 0 < ε) (k : ℤ) (m : S¹) (e : C(S¹, V)) : ℝ :=
  ∫ t : ℝ in (0 : ℝ)..1, A.avgLCut hε (k • (t : S¹) + m) (e t) (e t)

theorem phaseShift_zero (hε : 0 < ε) (k : ℤ) (m : S¹) : phaseShift A hε k m 0 = 0 := by simp [phaseShift]

/-- For `|e| ≤ ε/2` the cut-off is not seen: `Δ` is the integral of the real differences `Φ(γ₀(k t + m) + e(t)) - (k t + m)`. -/
theorem phaseShift_eq (hε : A.GoodRadius ε) (k : ℤ) (m : S¹) {e : C(S¹, V)} (he : ∀ t, ‖e t‖ ≤ ε / 2) :
    phaseShift A hε.1 k m e =
      ∫ t : ℝ in (0 : ℝ)..1, centeredLift (A.toFun (γ (k • (t : S¹) + m) + e t) - (k • (t : S¹) + m)) := by
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [AveragingCoordinate.avgLCut_eq hε.1 _ (he t), AveragingCoordinate.avgL_apply_self hε _
    ((he t).trans (half_le_self hε.1.le))]

theorem coveredLoop_add_close (hε : A.GoodRadius ε) (k : ℤ) (m : S¹) {e : C(S¹, V)} (he : ∀ t, ‖e t‖ ≤ ε) (t : S¹) :
    (coveredLoop γ k m t, (coveredLoop γ k m + e) t) ∈ closePairs A.toFun A.domain := hε.2 _ _ (he t)

theorem coveredLoop_add_mem (hε : A.GoodRadius ε) (k : ℤ) (m : S¹) {e : C(S¹, V)} (he : ∀ t, ‖e t‖ ≤ ε) :
    coveredLoop γ k m + e ∈ degreeLoops A.toFun A.domain k :=
  mem_degreeLoops_of_close A.isOpen_domain A.continuousOn (A.coveredLoop_mem k m) (coveredLoop_add_close hε k m he)

/-- **The phase of a perturbed orbit** (Notes II, (3.38)): `d(γ₀(k · + m) + e) = m + Δ` for `|e| ≤ ε/2`. -/
theorem loopAverage_eq_add_phaseShift (hε : A.GoodRadius ε) (k : ℤ) (m : S¹) {e : C(S¹, V)} (he : ∀ t, ‖e t‖ ≤ ε / 2) :
    loopAverage A.toFun k (coveredLoop γ k m + e) = m + ((phaseShift A hε.1 k m e : ℝ) : S¹) := by
  rw [phaseShift_eq hε k m he]
  exact A.loopAverage_coveredLoop_add (coveredLoop_add_close hε k m fun t => (he t).trans (half_le_self hε.1.le))

/-- `|Δ| ≤ C |e|`, with `C` independent of `k`, `m` and `e`. -/
theorem exists_phaseShift_bound (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) :
    ∃ C, 0 ≤ C ∧ ∀ (k : ℤ) (m : S¹) (e : C(S¹, V)), |phaseShift A hε.1 k m e| ≤ C * ‖e‖ := by
  obtain ⟨C, h0, hC⟩ := AveragingCoordinate.exists_avgLCut_bound hγ hε
  refine ⟨C, h0, fun k m e => ?_⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := C * ‖e‖)
    (f := fun t : ℝ => A.avgLCut hε.1 (k • (t : S¹) + m) (e t) (e t)) fun t _ =>
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hC _ _) (e.norm_coe_le_norm t) (norm_nonneg _) h0))
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h
  exact h

/-- `|Δ| < 1/2` for `|e| ≤ ε/2`; so `Δ` is the representative of the difference of the phases in `(-1/2, 1/2)`. -/
theorem abs_phaseShift_lt (hε : A.GoodRadius ε) (k : ℤ) (m : S¹) {e : C(S¹, V)} (he : ∀ t, ‖e t‖ ≤ ε / 2) :
    |phaseShift A hε.1 k m e| < 1 / 2 := by
  have h1 := coveredLoop_add_close hε k m fun t => (he t).trans (half_le_self hε.1.le)
  let f : C(S¹, ℝ) := superpose (fun p : V × V => centeredLift (A.toFun p.2 - A.toFun p.1))
    ((coveredLoop γ k m).prodMk (coveredLoop γ k m + e))
  have hf : ∀ t, f t = centeredLift (A.toFun (γ (k • t + m) + e t) - (k • t + m)) := fun t => by
    have h2 := superpose_apply (isOpen_closePairs A.isOpen_domain A.continuousOn)
      (contDiffOn_centeredLift_sub A.isOpen_domain A.contMDiffOn).continuousOn
      (w := (coveredLoop γ k m).prodMk (coveredLoop γ k m + e)) h1 t
    simpa [f, A.apply_loop] using h2
  have hlt : ‖f‖ < 1 / 2 := (ContinuousMap.norm_lt_iff f one_half_pos).2 fun t => by
    rw [hf, Real.norm_eq_abs, abs_centeredLift]
    simpa [A.apply_loop] using (h1 t).2
  rw [phaseShift_eq hε k m he]
  have h3 := (meanCLM.le_opNorm f).trans (mul_le_mul_of_nonneg_right
    (LinearMap.mkContinuous_norm_le _ zero_le_one _ : ‖meanCLM‖ ≤ 1) (norm_nonneg f))
  rw [one_mul, meanCLM_apply, Real.norm_eq_abs] at h3
  simp only [hf] at h3
  exact h3.trans_lt hlt

/-! ### Smooth dependence on the phase -/

private theorem hasDerivAt_coveredLoop {f f' : C(S¹, V)} (h : ∀ u : ℝ, HasDerivAt (fun t : ℝ => f t) (f' u) u) (k : ℤ)
    (m : ℝ) : HasDerivAt (fun m : ℝ => coveredLoop f k (m : S¹)) (coveredLoop f' k (m : S¹)) m := by
  have hc : Continuous fun m : ℝ => coveredLoop f' k (m : S¹) := (continuous_coveredLoop f' k).comp continuous_coeCircle
  have h1 : (fun m : ℝ => coveredLoop f k (m : S¹)) = fun m : ℝ =>
      (∫ s in (0 : ℝ)..m, coveredLoop f' k (s : S¹)) + coveredLoop f k ((0 : ℝ) : S¹) := by
    funext m
    ext x
    obtain ⟨t, rfl⟩ := surjective_coeCircle x
    have h2 := (ContinuousMap.evalCLM ℝ (t : S¹)).intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 m)
    have h3 : ∀ s ∈ uIcc (0 : ℝ) m, HasDerivAt (fun s : ℝ => f (k • (t : S¹) + (s : S¹)))
        (f' (k • (t : S¹) + (s : S¹))) s := fun s _ => by
      have h4 := (h (k * t + s)).comp_const_add (k * t) s
      simpa only [coe_mul_add] using h4
    have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt h3
      ((f'.continuous.comp (continuous_const.add continuous_coeCircle)).intervalIntegrable (μ := volume) _ _)
    rw [ContinuousMap.add_apply]
    change _ = ContinuousMap.evalCLM ℝ (t : S¹) (∫ s in (0 : ℝ)..m, coveredLoop f' k (s : S¹)) + _
    rw [← h2]
    simp only [ContinuousMap.evalCLM_apply, coveredLoop_apply]
    rw [h5, sub_add_cancel]
  rw [h1]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const _

/-- **The covered orbit depends smoothly on its phase**: `m ↦ γ₀(k · + m)` is smooth as a map from `ℝ` into `C⁰(S¹, V)`
(Notes II, Fact 3.47 (1)). -/
theorem contDiff_coveredLoop (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (k : ℤ) :
    ContDiff ℝ ∞ fun m : ℝ => coveredLoop γ k (m : S¹) := by
  have key : ∀ (n : ℕ) (f : C(S¹, V)), ContDiff ℝ ∞ (fun t : ℝ => f t) →
      ContDiff ℝ n fun m : ℝ => coveredLoop f k (m : S¹) := by
    intro n
    induction n with
    | zero => exact fun f _ => contDiff_zero.2 ((continuous_coveredLoop f k).comp continuous_coeCircle)
    | succ n ih =>
      intro f hf
      have hp : Periodic (loopVel f) 1 := loopVel_add_one f
      let f' : C(S¹, V) := ⟨hp.lift, continuous_of_comp_coeCircle (by
        simpa only [hp.lift_coe] using (contDiff_loopVel hf).continuous)⟩
      have h1 : ∀ u : ℝ, f' u = loopVel f u := fun u => hp.lift_coe u
      have h2 := hasDerivAt_coveredLoop (f := f) (f' := f')
        (fun u => by rw [h1]; exact ((hf.differentiable (by simp)) u).hasDerivAt) k
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun m => (h2 m).differentiableAt, by simp, ?_⟩
      rw [show deriv (fun m : ℝ => coveredLoop f k (m : S¹)) = fun m : ℝ => coveredLoop f' k (m : S¹) from
        funext fun m => (h2 m).deriv]
      exact ih f' (by simpa only [h1] using contDiff_loopVel hf)
  exact contDiff_infty.2 fun n => key n γ hγ

/-- **`Δ` is smooth in `(m, e)`** for the `C⁰`-norm of `e`, on `|e| < ε/2`. -/
theorem contDiffOn_phaseShift (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ) :
    ContDiffOn ℝ ∞ (fun w : ℝ × C(S¹, V) => phaseShift A hε.1 k (w.1 : S¹) w.2) {w | ‖w.2‖ < ε / 2} := by
  have hO := isOpen_closePairs A.isOpen_domain A.continuousOn
  have hs := contDiffOn_centeredLift_sub A.isOpen_domain A.contMDiffOn
  have he : ∀ w : ℝ × C(S¹, V), ‖w.2‖ < ε / 2 → ∀ t, ‖w.2 t‖ ≤ ε / 2 := fun w hw t =>
    (w.2.norm_coe_le_norm t).trans hw.le
  let i₁ : C(S¹, V →L[ℝ] V × V) := ContinuousMap.const S¹ (ContinuousLinearMap.inl ℝ V V)
  let i₂ : C(S¹, V →L[ℝ] V × V) := ContinuousMap.const S¹ (ContinuousLinearMap.inr ℝ V V)
  have hγm : ContDiff ℝ ∞ fun w : ℝ × C(S¹, V) => coveredLoop γ k (w.1 : S¹) :=
    (contDiff_coveredLoop hγ k).comp contDiff_fst
  have hpair : ContDiff ℝ ∞ fun w : ℝ × C(S¹, V) =>
      applyMap i₁ (coveredLoop γ k (w.1 : S¹)) + applyMap i₂ (coveredLoop γ k (w.1 : S¹) + w.2) :=
    ((applyMap i₁).contDiff.comp hγm).add ((applyMap i₂).contDiff.comp (hγm.add contDiff_snd))
  have hval : ∀ (w : ℝ × C(S¹, V)) (t : S¹), (applyMap i₁ (coveredLoop γ k (w.1 : S¹)) +
      applyMap i₂ (coveredLoop γ k (w.1 : S¹) + w.2)) t =
        (γ (k • t + (w.1 : S¹)), γ (k • t + (w.1 : S¹)) + w.2 t) := fun w t => by simp [i₁, i₂]
  have hmaps : MapsTo (fun w : ℝ × C(S¹, V) => applyMap i₁ (coveredLoop γ k (w.1 : S¹)) +
      applyMap i₂ (coveredLoop γ k (w.1 : S¹) + w.2)) {w | ‖w.2‖ < ε / 2}
        (valuedIn S¹ (closePairs A.toFun A.domain)) := fun w hw t => by
    simp only [hval]
    exact hε.2 _ _ ((he w hw t).trans (half_le_self hε.1.le))
  have h1 := meanCLM.contDiff.comp_contDiffOn (((contDiffOn_superpose (K := S¹) hO (n := ⊤) hs)).comp
    hpair.contDiffOn hmaps)
  refine h1.congr fun w hw => ?_
  rw [phaseShift_eq hε k _ (he w hw), comp_apply, comp_apply, meanCLM_apply]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [superpose_apply hO hs.continuousOn (hmaps hw), hval]
  simp only [A.apply_loop]

end Phase

/-! ## 7. The middle annulus -/

section Window

variable [FiniteDimensional ℝ V] (K : Type) [TopologicalSpace K] {γ : C(S¹, V)}

/-- The map `(s, t) ↦ γ₀(k t + m)` on `K × S¹`, for instance `K = [-3, 3]`: the middle part of the glued map at `r = 0`. -/
def windowLoop (γ : C(S¹, V)) (k : ℤ) (m : S¹) : C(K × S¹, V) := ⟨fun p => γ (k • p.2 + m), by fun_prop⟩

@[simp] theorem windowLoop_apply (γ : C(S¹, V)) (k : ℤ) (m : S¹) (p : K × S¹) :
    windowLoop K γ k m p = γ (k • p.2 + m) := rfl

theorem continuous_windowLoop (γ : C(S¹, V)) (k : ℤ) : Continuous (windowLoop K γ k) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous fun p : S¹ × K × S¹ => γ (k • p.2.2 + p.1)
    fun_prop)

/-- **The middle part of the orbit and its `C⁰`-small perturbations** have values in `U` and degree `k` on each circle (Notes II,
Lemma 3.41), with a bound which does not depend on `k`, `m`. -/
theorem windowLoop_add_mem {A : AveragingCoordinate γ} {ε : ℝ} (hε : A.GoodRadius ε) (k : ℤ) (m : S¹) {e : C(K × S¹, V)}
    (he : ∀ p, ‖e p‖ ≤ ε) : windowLoop K γ k m + e ∈ windowLoops K A.toFun A.domain k :=
  ⟨fun p => (hε.2 _ _ (he p)).1.2, fun s =>
    (coveredLoop_add_mem hε k m (e := e.comp ⟨fun t => (s, t), by fun_prop⟩) fun t => he (s, t)).2⟩

theorem exists_windowLoop_add_mem (A : AveragingCoordinate γ) : ∃ ε > 0, ∀ (k : ℤ) (m : S¹) (e : C(K × S¹, V)),
    (∀ p, ‖e p‖ ≤ ε) → windowLoop K γ k m + e ∈ windowLoops K A.toFun A.domain k := by
  obtain ⟨ε, hε⟩ := A.exists_goodRadius
  exact ⟨ε, hε.1, fun k m e he => windowLoop_add_mem K hε k m he⟩

end Window

end SFT
