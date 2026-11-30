import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Injective holomorphic maps have non-vanishing derivative

* **`areaQ_deriv_ne_zero`**: a map `ψ : ℂ → ℂ` analytic at `z₀` and injective on a neighbourhood
  of `z₀` has `ψ'(z₀) ≠ 0`.  If `ψ'(z₀) = 0`, then `ψ(z) - ψ(z₀) = K(z)^n` near `z₀` with
  `n ≥ 2` and `K` a local homeomorphism at `z₀`; the two points `K⁻¹(t)` and `K⁻¹(ζ t)`,
  `ζ = e^{2πi/n}`, have the same image.
-/

open Set Filter Function
open scoped Topology

noncomputable section

namespace GWMemoir

/-- The `n`-th root `c · exp(log(g z / g z₀) / n)` of an analytic `g` with `g z₀ = c ^ n ≠ 0`. -/
lemma areaQ_exists_root {g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀) (hg0 : g z₀ ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r z₀ ∧ r z₀ ≠ 0 ∧ ∀ᶠ z in 𝓝 z₀, r z ^ n = g z := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (g z₀) hn
  have hc0 : c ≠ 0 := by rintro rfl; exact hg0 (by rw [← hc, zero_pow hn.ne'])
  set q : ℂ → ℂ := fun z => g z / g z₀ with hq
  have hqa : AnalyticAt ℂ q z₀ := hg.div analyticAt_const hg0
  have hq1 : q z₀ = 1 := div_self hg0
  have hqs : q z₀ ∈ Complex.slitPlane := by rw [hq1]; exact Complex.one_mem_slitPlane
  refine ⟨fun z => c * Complex.exp (Complex.log (q z) / n), ?_, ?_, ?_⟩
  · exact analyticAt_const.mul ((hqa.clog hqs).div analyticAt_const
      (by exact_mod_cast hn.ne')).cexp
  · simp only [hq1, Complex.log_one, zero_div, Complex.exp_zero, mul_one]; exact hc0
  · have hgc : ∀ᶠ z in 𝓝 z₀, g z ≠ 0 := hg.continuousAt.eventually_ne hg0
    filter_upwards [hgc] with z hz
    have hq0 : q z ≠ 0 := div_ne_zero hz hg0
    rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hn.ne'),
      Complex.exp_log hq0, hc, hq, mul_div_cancel₀ _ hg0]

/-- **An analytic map injective near `z₀` has non-vanishing derivative at `z₀`.** -/
theorem areaQ_deriv_ne_zero {ψ : ℂ → ℂ} {z₀ : ℂ} (hψ : AnalyticAt ℂ ψ z₀) {S : Set ℂ}
    (hS : S ∈ 𝓝 z₀) (hinj : InjOn ψ S) : deriv ψ z₀ ≠ 0 := by
  intro hd
  set f : ℂ → ℂ := fun z => ψ z - ψ z₀ with hfdef
  have hf : AnalyticAt ℂ f z₀ := hψ.sub analyticAt_const
  have hnz : ¬ ∀ᶠ z in 𝓝 z₀, f z = 0 := by
    intro h
    have h' : ∀ᶠ z in 𝓝[≠] z₀, (f z = 0 ∧ z ∈ S) ∧ z ≠ z₀ :=
      ((h.and hS).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨z, ⟨hz1, hzS⟩, hz0⟩ := h'.exists
    exact hz0 (hinj hzS (mem_of_mem_nhds hS) (sub_eq_zero.1 hz1))
  obtain ⟨n, g, hg, hg0, hfg⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.2 hnz
  have hn : 2 ≤ n := by
    rcases n with _ | _ | n
    · have h := hfg.self_of_nhds
      simp only [hfdef, sub_self, pow_zero, one_smul] at h
      exact absurd h.symm hg0
    · have h1 : HasDerivAt (fun z => (z - z₀) * g z) (1 * g z₀ + (z₀ - z₀) * deriv g z₀) z₀ :=
        ((hasDerivAt_id z₀).sub_const z₀).mul hg.differentiableAt.hasDerivAt
      have h2 : HasDerivAt f (g z₀) z₀ := by
        refine (by simpa using h1 : HasDerivAt (fun z => (z - z₀) * g z) (g z₀) z₀)
          |>.congr_of_eventuallyEq ?_
        filter_upwards [hfg] with z hz
        rw [hz, pow_one, smul_eq_mul]
      have h3 : deriv f z₀ = deriv ψ z₀ := deriv_sub_const (ψ z₀)
      exact (hg0 (by rw [← h2.deriv, h3, hd])).elim
    · omega
  have hn0 : 0 < n := by omega
  obtain ⟨r, hr, hr0, hrg⟩ := areaQ_exists_root hg hg0 hn0
  set K : ℂ → ℂ := fun z => (z - z₀) * r z with hKdef
  have hK : HasStrictDerivAt K (r z₀) z₀ := by
    have h0 : HasStrictDerivAt (fun z => z - z₀) 1 z₀ := (hasStrictDerivAt_id z₀).sub_const z₀
    have h := h0.mul hr.hasStrictDerivAt
    simp only [one_mul, sub_self, zero_mul, add_zero] at h
    exact h
  have hmap := hK.map_nhds_eq hr0
  have hK0 : K z₀ = 0 := by simp [hKdef]
  rw [hK0] at hmap
  set T : Set ℂ := {z | z ∈ S ∧ f z = (z - z₀) ^ n • g z ∧ r z ^ n = g z} with hTdef
  have hT : T ∈ 𝓝 z₀ := by
    filter_upwards [hS, hfg, hrg] with z h1 h2 h3 using ⟨h1, h2, h3⟩
  have hKT : K '' T ∈ 𝓝 (0 : ℂ) := by rw [← hmap]; exact image_mem_map hT
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hKT
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) with hζ
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0.ne'
  have hζ1 : ζ ≠ 1 := hprim.ne_one (by omega)
  have hζn : ‖ζ‖ = 1 := hprim.norm'_eq_one hn0.ne'
  set t : ℂ := ((ε / 2 : ℝ) : ℂ) with htdef
  have ht0 : t ≠ 0 := by
    rw [htdef]; exact_mod_cast (by positivity : ε / 2 ≠ 0)
  have htn : ‖t‖ < ε := by
    rw [htdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
  have hmem1 : t ∈ Metric.ball (0 : ℂ) ε := by rwa [mem_ball_zero_iff]
  have hmem2 : ζ * t ∈ Metric.ball (0 : ℂ) ε := by rwa [mem_ball_zero_iff, norm_mul, hζn, one_mul]
  obtain ⟨a, ha, hKa⟩ := hball hmem1
  obtain ⟨b, hb, hKb⟩ := hball hmem2
  have hfK : ∀ z ∈ T, f z = K z ^ n := by
    intro z hz
    rw [hz.2.1, smul_eq_mul, hKdef]
    simp only
    rw [mul_pow, hz.2.2]
  have hab : ψ a = ψ b := by
    have h1 := hfK a ha
    have h2 := hfK b hb
    rw [hKa] at h1
    rw [hKb, mul_pow, hprim.pow_eq_one, one_mul] at h2
    have : f a = f b := h1.trans h2.symm
    simpa [hfdef] using this
  have hne : a ≠ b := by
    rintro rfl
    rw [hKa] at hKb
    have : (ζ - 1) * t = 0 := by rw [sub_mul, one_mul, ← hKb, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact hζ1 (sub_eq_zero.1 h)
    · exact ht0 h
  exact hne (hinj ha.1 hb.1 hab)

end GWMemoir
