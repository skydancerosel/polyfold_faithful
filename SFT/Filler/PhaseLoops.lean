import SFT.Filler.OrbitNeck
import SFT.Orbit.CoretractionFormula

/-!
# The loops for the splicing near a periodic orbit, with a shift of the phase

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Definition 3.43 and Theorem 3.53, with a linear condition for the phase.  `γ₀` is an embedded
loop in `ℝᴺ`, `B(u, d) = ∫₀¹ γ₀'(u + τd) dτ` (`velAverage`), so `γ₀(u + d) - γ₀(u) = d B(u, d)`.

* `velG γ d = ∮ ⟨B(u, d), γ₀'(u + d)⟩ du`, with `velG γ 0 = ‖γ₀'‖² > 0` (`velG_zero_pos`); `PhaseNorm γ`: a number `η > 0` and a smooth `ρ` with
  `ρ(d) velG(d) = 1` for `|d| < η`; `nonempty_phaseNorm`.
* **`shiftNeck`**: the data of the splicing with one more parameter `d`: `X₁ = (1, 0)`, `X₂ = (0, B(kt + m, d))`, `Y₁ = (1, 0)`,
  `Y₂ = (0, ρ(d) γ₀'(kt + m + d))`.  They are dual to each other for all `|d| < η`.  For `d = 0` this is the splicing `π_v` of
  `SFT.Filler.OrbitNeck` with `X = (1, 0), (0, γ₀')`.

The coefficients `λ` of this splicing for `r > 0` are computed in `SFT.Filler.LinearAverage` (`linLam_zero`, `linLam_one`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT.Filler

variable {N : ℕ}

/-! ## 1. The constants -/

section Const

variable (γ : C(S1, RN N))

/-- `∮ ⟨B(u, d), γ₀'(u + d)⟩ du`. -/
def velG (d : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, ⟪velAverage γ u d, loopVel γ (u + d)⟫

variable {γ}

lemma contDiff_velG (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) : ContDiff ℝ ∞ (velG γ) :=
  paramInt_contDiff (F := fun q : ℝ × ℝ => ⟪velAverage γ q.2 q.1, loopVel γ (q.2 + q.1)⟫)
    (((contDiff_velAverage hγ).comp (contDiff_snd.prodMk contDiff_fst)).inner ℝ
      ((contDiff_loopVel hγ).comp (contDiff_snd.add contDiff_fst)))

/-- `‖γ₀'‖²_{L²} > 0`. -/
theorem velG_zero_pos (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hi : Function.Injective γ) : 0 < velG γ 0 := by
  have hc := (contDiff_loopVel hγ).continuous
  have e : velG γ 0 = ∫ u in (0 : ℝ)..1, ‖loopVel γ u‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [velAverage_zero, add_zero, real_inner_self_eq_norm_sq]
  rw [e]
  by_contra h
  have h1 : ∃ u ∈ Icc (0 : ℝ) 1, 0 < ‖loopVel γ u‖ ^ 2 := by
    by_contra h2
    push Not at h2
    have h3 : ∀ u ∈ Icc (0 : ℝ) 1, loopVel γ u = 0 := fun u hu => by
      have := h2 u hu
      have h4 : ‖loopVel γ u‖ ^ 2 = 0 := le_antisymm this (sq_nonneg _)
      simpa using h4
    have h5 : ∀ u ∈ Ico (0 : ℝ) (1 / 2), derivWithin (fun t : ℝ => γ t) (Icc 0 (1 / 2)) u = 0 := fun u hu => by
      rw [(((hγ.differentiable (by simp)) u).hasDerivAt.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc (by norm_num) u ⟨hu.1, hu.2.le⟩)]
      exact h3 u ⟨hu.1, by linarith [hu.2]⟩
    have h6 := constant_of_derivWithin_zero (hγ.differentiable (by simp)).differentiableOn h5 (1 / 2) ⟨by norm_num, le_rfl⟩
    have h7 := hi h6
    rw [← sub_eq_zero, ← AddCircle.coe_sub, sub_zero] at h7
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 h7
    rw [zsmul_eq_mul, mul_one] at hn
    have h8 : (2 * n : ℝ) = 1 := by linarith
    have h9 : (2 * n : ℤ) = 1 := by exact_mod_cast h8
    omega
  exact h (intervalIntegral.integral_pos one_pos (hc.norm.pow 2).continuousOn (fun _ _ => sq_nonneg _) h1)

variable (γ) in
/-- A number `η` and a smooth function `ρ` with `ρ(d) = 1 / velG(d)` for `|d| < η`. -/
structure PhaseNorm where
  /-- The bound for the shift. -/
  η : ℝ
  η_pos : 0 < η
  /-- The normalization. -/
  ρ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ ρ
  eq : ∀ d, |d| < η → ρ d * velG γ d = 1

theorem nonempty_phaseNorm (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hi : Function.Injective γ) : Nonempty (PhaseNorm γ) := by
  have h0 := velG_zero_pos hγ hi
  have hc := (contDiff_velG hγ).continuous
  obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hc : IsOpen {d | 0 < velG γ d}) 0 h0
  let χ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by linarith, by linarith⟩
  have h2 : ∀ d, 0 < χ d * velG γ d + (1 - χ d) := fun d => by
    by_cases hd : d ∈ Metric.ball (0 : ℝ) r
    · have h3 : 0 < velG γ d := h1 hd
      have h4 : 0 < χ d := χ.pos_of_mem_ball hd
      have h5 : χ d ≤ 1 := χ.le_one
      nlinarith [mul_pos h4 h3]
    · rw [χ.zero_of_le_dist (by simpa using hd)]; norm_num
  refine ⟨⟨r / 2, by linarith, fun d => (χ d * velG γ d + (1 - χ d))⁻¹, ?_, fun d hd => ?_⟩⟩
  · exact ((χ.contDiff.mul (contDiff_velG hγ)).add (contDiff_const.sub χ.contDiff)).inv fun d => (h2 d).ne'
  · have h3 : χ d = 1 := χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hd.le)
    have h4 := h2 d
    simp only [h3, one_mul, sub_self, add_zero] at h4 ⊢
    exact inv_mul_cancel₀ h4.ne'

end Const

/-! ## 2. The data with a shift -/

lemma velAverage_add_int (γ : S1 → RN N) (n : ℤ) (u d : ℝ) : velAverage γ (u + n) d = velAverage γ u d := by
  have h := (show Function.Periodic (fun u => velAverage γ u d) 1 from fun u => velAverage_add_one γ u d).int_mul n u
  rwa [mul_one] at h

lemma loopVel_add_int (γ : S1 → RN N) (n : ℤ) (u : ℝ) : loopVel γ (u + n) = loopVel γ u := by
  have h := (show Function.Periodic (loopVel γ) 1 from loopVel_add_one γ).int_mul n u
  rwa [mul_one] at h

section Data

variable {γ : C(S1, RN N)} (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (B : PhaseNorm γ) (k : ℤ)

/-- The parameters `(r, (c^x, c^y, m, ϑ)), d`. -/
abbrev PPar : Type := (ℝ × Par4) × ℝ

/-- The asymptotic constants `(1, 0)` and `(0, B(kt + μ, d))`. -/
def shX {μ : PPar → ℝ} (hμ : ContDiff ℝ ∞ μ) : LoopMat PPar (Option (Fin N)) (Fin 2) where
  B i j x := if j = 0 then (if i = none then 1 else 0) else tgtForm N i (velAverage γ (k * x.2 + μ x.1) x.1.2)
  smooth i j := by
    by_cases hj : j = 0
    · simp only [hj, if_true]; exact contDiff_const
    · simp only [hj, if_false]
      exact (tgtForm N i).contDiff.comp ((contDiff_velAverage hγ).comp
        (((contDiff_const.mul contDiff_snd).add (hμ.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_fst)))
  periodic i j p t := by
    have e : (k : ℝ) * (t + 1) + μ p = k * t + μ p + k := by ring
    simp only [e, velAverage_add_int]

/-- The dual loops `(1, 0)` and `(0, ρ(d) γ₀'(kt + μ + d))`. -/
def shY {μ : PPar → ℝ} (hμ : ContDiff ℝ ∞ μ) : LoopMat PPar (Fin 2) (Option (Fin N)) where
  B j i x := if j = 0 then (if i = none then 1 else 0) else B.ρ x.1.2 * tgtForm N i (loopVel γ (k * x.2 + μ x.1 + x.1.2))
  smooth j i := by
    by_cases hj : j = 0
    · simp only [hj, if_true]; exact contDiff_const
    · simp only [hj, if_false]
      exact (B.smooth.comp (contDiff_snd.comp contDiff_fst)).mul ((tgtForm N i).contDiff.comp ((contDiff_loopVel hγ).comp
        (((contDiff_const.mul contDiff_snd).add (hμ.comp contDiff_fst)).add (contDiff_snd.comp contDiff_fst))))
  periodic j i p t := by
    have e : (k : ℝ) * (t + 1) + μ p + p.2 = k * t + μ p + p.2 + k := by ring
    simp only [e, loopVel_add_int]

/-- The family `0`. -/
def zeroMat : LoopMat PPar (Option (Fin N)) (Option (Fin N)) := ⟨fun _ _ _ => 0, fun _ _ => contDiff_const, fun _ _ _ _ => rfl⟩

/-- `m`, the phase in the coordinate `t`. -/
def muX (q : PPar) : ℝ := q.1.2.2.2.1

/-- `m + kϑ`, the phase in the coordinate `t'`. -/
def muY (k : ℤ) (q : PPar) : ℝ := q.1.2.2.2.1 + k * q.1.2.2.2.2

lemma contDiff_muX : ContDiff ℝ ∞ muX := by unfold muX; fun_prop
lemma contDiff_muY (k : ℤ) : ContDiff ℝ ∞ (muY k) := by unfold muY; fun_prop

/-- `kt + m` and `k(t - ϑ(a)) + m + kϑ` differ by an integer, for `r > 0`. -/
lemma phase_match' {T : ℝ} (k : ℤ) {q : PPar} (hq : q.1 ∈ corePar T) (hr : 0 < q.1.1) :
    ∃ n : ℤ, ∀ t : ℝ, k * t + muX q = (k * (t - glTwist (coreGl T q.1)) + muY k q) + n := by
  obtain ⟨n, hn⟩ := glTwist_orbitGluing (T := T) (r := q.1.1) (c := q.1.2.2.1 - q.1.2.1) hr hq.1 q.1.2.2.2.2
  refine ⟨k * n, fun t => ?_⟩
  have e : glTwist (coreGl T q.1) = q.1.2.2.2.2 + n := hn
  rw [e, muX, muY]; push_cast; ring

lemma pos_of_ne' {T : ℝ} {v : ℝ × Par4} (h1 : 0 ≤ v.1) (h2 : coreGl T v ≠ 0) : 0 < v.1 :=
  h1.lt_of_ne fun h => h2 (by
    have e : v = (0, v.2) := Prod.ext h.symm rfl
    rw [e, coreGl_zero])

lemma sum_tgtForm (v w : RN N) : ∑ i, tgtForm N i v * tgtForm N i w = ⟪v, w⟫ := by
  rw [Fintype.sum_option]
  rw [PiLp.inner_apply]
  refine (congrArg (· + _) (mul_zero (0 : ℝ))).trans ((zero_add _).trans ?_)
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **The data of the splicing with a shift `d` of the phase.** -/
def shiftNeck (T : ℝ) {k : ℤ} (hk : k ≠ 0) : NeckData PPar (Option (Fin N)) (Fin 2) where
  a q := coreGl T q.1
  D := {q | q.1 ∈ corePar T ∧ |q.2| < B.η}
  isOpen_D := ((isOpen_corePar T).preimage continuous_fst).inter (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  smooth_a := (contDiffOn_coreGl' T).comp contDiff_fst.contDiffOn fun _ h => h.1.1
  small _ h := h.1.2
  C := {q | 0 ≤ q.1.1}
  Jx := zeroMat
  Jy := zeroMat
  Sx := zeroMat
  Sy := zeroMat
  Xx := shX hγ k contDiff_muX
  Xy := shX hγ k (contDiff_muY k)
  Yx := shY hγ B k contDiff_muX
  Yy := shY hγ B k (contDiff_muY k)
  match_J _ _ _ _ _ _ := rfl
  match_S _ _ _ _ _ _ := rfl
  match_X q hq ha i j t := by
    obtain ⟨n, hn⟩ := phase_match' k hq.1.1 (pos_of_ne' hq.2 ha)
    simp only [shX, hn, velAverage_add_int]
  match_Y q hq ha j i t := by
    obtain ⟨n, hn⟩ := phase_match' k hq.1.1 (pos_of_ne' hq.2 ha)
    simp only [shY, hn, add_right_comm _ (n : ℝ) q.2, loopVel_add_int]
  dual q hq _ i j := by
    have h1 : ∫ t in Ioc (0 : ℝ) 1, ⟪velAverage γ (k * t + muX q) q.2, loopVel γ (k * t + muX q + q.2)⟫ = velG γ q.2 := by
      rw [velG, intervalIntegral.integral_of_le zero_le_one]
      exact integral_covered (f := fun u => ⟪velAverage γ u q.2, loopVel γ (u + q.2)⟫)
        ((((contDiff_velAverage hγ).continuous.comp (Continuous.prodMk_left q.2))).inner
          ((contDiff_loopVel hγ).continuous.comp (continuous_id.add continuous_const)))
        (fun u => by simp only [velAverage_add_one, add_right_comm u 1 q.2, loopVel_add_one]) hk _
    fin_cases i <;> fin_cases j
    · simp [shX, shY]
    · simp [shX, shY, tgtForm]
    · simp [shX, shY, tgtForm]
    · have h2 : ∀ t : ℝ, ∑ l, (shY hγ B k contDiff_muX).B 1 l (q, t) * (shX hγ k contDiff_muX).B l 1 (q, t) =
          B.ρ q.2 * ⟪velAverage γ (k * t + muX q) q.2, loopVel γ (k * t + muX q + q.2)⟫ := fun t => by
        rw [← sum_tgtForm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [shX, shY, one_ne_zero, if_false]; ring
      simp only [Fin.mk_one, Fin.isValue, h2]
      rw [integral_const_mul, h1, B.eq _ hq.1.2]; simp

end Data

end SFT.Filler
