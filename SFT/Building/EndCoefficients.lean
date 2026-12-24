import SFT.Building.EndLocalization
import SFT.Building.MapSpaceTransition
import SFT.Fredholm.EndCalculus
import GWMemoir.General.CylinderClasses
import GWMemoir.General.LocalClasses

/-!
# Coefficients on a surface with ends

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 to 8.3, 11.1; HWZ, *Applications of
Polyfold Theory I*, §2.4. Linear operators along a map which is asymptotic to periodic orbits have coefficients (projections to a
bundle, complex structures along the map) which are smooth off the punctures. At a puncture they do not extend: in polar
coordinates they tend to functions of `t`. What holds is that all their derivatives with respect to `s`, `t` are bounded.

* `BddEnd f`: for large `s` the function `f(s, t)` is smooth, periodic in `t`, and all its derivatives are bounded. Sums, products,
  smooth functions of `e^{-2π(s+it)}`; **`BddEnd.mul_end`**: matrices of this kind act on the class `(k, δ)`.
* `EndSystem.IsCoeff C`: `C` is smooth off the points of `W` and `BddEnd` in the polar coordinates at the points of `W`.
  `IsCoeff.const`, `IsCoeff.of_smooth`: smooth maps; `IsCoeff.add`, `IsCoeff.clm`, `IsCoeff.bilin`, `IsCoeff.comp`; `isCoeff_iff_exists`:
  one coordinate at each point is enough.
* `EndSystem.free W`: the same points and weights without conditions of matching, all values `0`.
* `mem_free`: the maps of this system; **`IsCoeff.mul_mem`**: coefficients act on them.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (DomBy strip)

local notation "β" => Real.smoothTransition

noncomputable section

namespace SFT

/-! ## 1. Bounded coefficients at an end -/

section Bdd

variable {V V' V'' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup V''] [NormedSpace ℝ V'']

theorem domBy_half {s₀ s₁ : ℝ} {f : ℝ × ℝ → V} (h : DomBy {p | s₀ ≤ p.1} (fun _ => 1) f) (hs : s₀ ≤ s₁) :
    DomBy {p | s₁ ≤ p.1} (fun _ => 1) f := h.subset fun _ hp => hs.trans hp

/-- **Bounded coefficients at an end**: for large `s` the function is smooth, periodic in `t`, and all its derivatives with
respect to `(s, t)` are bounded. -/
def BddEnd (f : ℝ × ℝ → V) : Prop :=
  ∃ (g : ℝ × ℝ → V) (s₀ : ℝ), DomBy {p | s₀ ≤ p.1} (fun _ => 1) g ∧ (∀ s t, g (s, t + 1) = g (s, t)) ∧
    ∀ p : ℝ × ℝ, s₀ ≤ p.1 → f p = g p

namespace BddEnd

variable {f f' : ℝ × ℝ → V}

theorem congr (h : BddEnd f) {s₁ : ℝ} (hf : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → f p = f' p) : BddEnd f' := by
  obtain ⟨g, s₀, h1, h2, h3⟩ := h
  exact ⟨g, max s₀ s₁, domBy_half h1 (le_max_left _ _), h2, fun p hp => by
    rw [← hf p ((le_max_right _ _).trans hp), h3 p ((le_max_left _ _).trans hp)]⟩

theorem const (c : V) : BddEnd fun _ => c := ⟨fun _ => c, 0, .const c, fun _ _ => rfl, fun _ _ => rfl⟩

theorem add (h : BddEnd f) (h' : BddEnd f') : BddEnd fun p => f p + f' p := by
  obtain ⟨g, s₀, h1, h2, h3⟩ := h
  obtain ⟨g', s₀', h1', h2', h3'⟩ := h'
  exact ⟨fun p => g p + g' p, max s₀ s₀', (domBy_half h1 (le_max_left _ _)).add
    (domBy_half h1' (le_max_right _ _)), fun s t => by simp only [h2, h2'], fun p hp => by
    beta_reduce; rw [h3 p ((le_max_left _ _).trans hp), h3' p ((le_max_right _ _).trans hp)]⟩

theorem clm (h : BddEnd f) (L : V →L[ℝ] V') : BddEnd fun p => L (f p) := by
  obtain ⟨g, s₀, h1, h2, h3⟩ := h
  exact ⟨fun p => L (g p), s₀, h1.clm L, fun s t => by simp only [h2], fun p hp => by beta_reduce; rw [h3 p hp]⟩

/-- **Products.** -/
theorem bilin (B : V →L[ℝ] V' →L[ℝ] V'') {q : ℝ × ℝ → V'} (h : BddEnd f) (h' : BddEnd q) : BddEnd fun p => B (f p) (q p) := by
  obtain ⟨g, s₀, h1, h2, h3⟩ := h
  obtain ⟨g', s₀', h1', h2', h3'⟩ := h'
  have h4 := DomBy.bilin B (domBy_half h1 (le_max_left s₀ s₀'))
    (domBy_half h1' (le_max_right s₀ s₀')) fun _ _ => zero_le_one
  simp only [mul_one] at h4
  exact ⟨fun p => B (g p) (g' p), max s₀ s₀', h4, fun s t => by simp only [h2, h2'], fun p hp => by
    beta_reduce; rw [h3 p ((le_max_left _ _).trans hp), h3' p ((le_max_right _ _).trans hp)]⟩

/-- The coefficient is bounded for large `s`. -/
theorem exists_bound (h : BddEnd f) : ∃ C s₀ : ℝ, 0 ≤ C ∧ ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ‖f p‖ ≤ C := by
  obtain ⟨g, s₀, h1, h2, h3⟩ := h
  obtain ⟨C, h0, hC⟩ := h1.norm_le
  exact ⟨C, s₀, h0, fun p hp => by rw [h3 p hp]; simpa using hC p hp⟩

end BddEnd

/-- The coordinate `e^{-2π(s+it)}` and its derivatives are bounded for `s ≥ 0`. -/
theorem domBy_expPolar : DomBy {p | 0 ≤ p.1} (fun _ => 1) expPolar := by
  have hs : ContDiff ℝ ∞ expPolar := by
    have h : expPolar = fun p => Complex.exp (areaPLin p) := funext fun p => by rw [expPolar_eq_exp_lin]
    rw [h]; exact Complex.contDiff_exp.comp areaPLin.contDiff
  refine ⟨hs, fun k => ?_⟩
  let Λ : ℂ →L[ℝ] (ℝ × ℝ →L[ℝ] ℂ) := (ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℂ ℂ).flip areaPLin ∘L ContinuousLinearMap.mul ℝ ℂ
  have hΛ : fderiv ℝ expPolar = fun p => Λ (expPolar p) := funext fun p => by
    rw [(areaP_hasFDerivAt_expPolar p).fderiv]; ext <;> rfl
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun p hp => ?_⟩
    rw [norm_iteratedFDeriv_zero, GWMemoir.norm_expPolar, one_mul]
    exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, mem_ofPred_eq ▸ hp])
  | succ k ih =>
    obtain ⟨C, h0, hC⟩ := ih
    refine ⟨‖Λ‖ * C, by positivity, fun p hp => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, hΛ, mul_assoc]
    exact (Λ.norm_iteratedFDeriv_comp_left hs.contDiffAt (by exact_mod_cast le_top)).trans
      (mul_le_mul_of_nonneg_left (hC p hp) (norm_nonneg _))

/-- **Smooth functions of `e^{-2π(s+it)}`** are bounded coefficients. -/
theorem bddEnd_polar {a : ℂ → V} (ha : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ a z) : BddEnd fun p => a (expPolar p) := by
  obtain ⟨b, r, hb, hr, he⟩ := exists_smooth_germ ha
  obtain ⟨s₁, hs₁⟩ := eventually_polar he
  have h : BddEnd fun p => b (expPolar p) :=
    ⟨fun p => b (expPolar p), 0, domBy_expPolar.comp_one hb, fun s t => by simp only [expPolar_add_one], fun _ _ => rfl⟩
  exact h.congr (s₁ := s₁) fun p hp => hs₁ p hp

/-- The coefficient, cut off, is bounded on the whole cylinder. -/
theorem BddEnd.exists_global {f : ℝ × ℝ → V} (h : BddEnd f) : ∃ (g : ℝ × ℝ → V) (s₀ : ℝ), DomBy (strip univ) (fun _ => 1) g ∧
    (∀ s t, g (s, t + 1) = g (s, t)) ∧ ∀ p : ℝ × ℝ, s₀ ≤ p.1 → f p = g p := by
  obtain ⟨g, s₀, h1, h2, h3⟩ := h
  set b : ℝ × ℝ → V := fun p => β (p.1 - s₀) • g p with hb
  have hbs : ContDiff ℝ ∞ b := (Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)).smul h1.smooth
  have h4 : DomBy (strip (Iio s₀ ∪ Ioi (s₀ + 1))) (fun _ => 1) b := ⟨hbs, fun k => by
    obtain ⟨C, h0, hC⟩ := h1.bound k
    refine ⟨C, h0, fun p hp => ?_⟩
    rcases hp.1 with hp | hp
    · have e : b =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds (show p.1 < s₀ from hp))] with q hq
        simp only [hb, Real.smoothTransition.zero_of_nonpos (show q.1 - s₀ ≤ 0 by linarith), zero_smul]
      rw [Filter.EventuallyEq.eq_of_nhds (Filter.EventuallyEq.iteratedFDeriv ℝ e k), show iteratedFDeriv ℝ k (fun _ : ℝ × ℝ => (0 : V)) = 0 from iteratedFDeriv_fun_zero]
      simpa using h0
    · have hp' : s₀ + 1 < p.1 := hp
      have e : b =ᶠ[𝓝 p] g := by
        filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hp')] with q hq
        simp only [hb, Real.smoothTransition.one_of_one_le (show 1 ≤ q.1 - s₀ by linarith), one_smul]
      rw [Filter.EventuallyEq.eq_of_nhds (Filter.EventuallyEq.iteratedFDeriv ℝ e k)]
      exact hC p (show s₀ ≤ p.1 by linarith)⟩
  refine ⟨b, s₀ + 1, h4.extend continuous_const (fun _ => one_pos) (R := |s₀| + 1) fun s _ => ?_,
    fun s t => by simp only [hb, h2], fun p hp => ?_⟩
  · by_cases h5 : s < s₀
    · exact Or.inl (Or.inl h5)
    by_cases h6 : s₀ + 1 < s
    · exact Or.inl (Or.inr h6)
    · exact Or.inr ⟨by linarith [neg_abs_le s₀, not_lt.1 h5], by linarith [le_abs_self s₀, not_lt.1 h6]⟩
  · rw [h3 p (by linarith)]
    simp only [hb, Real.smoothTransition.one_of_one_le (show 1 ≤ p.1 - s₀ by linarith), one_smul]

/-- Composition with a map of the cylinder whose derivatives are bounded. -/
theorem domBy_comp_map {D D' : Set (ℝ × ℝ)} {f : ℝ × ℝ → V} (hf : DomBy D (fun _ => 1) f) {Ψ : ℝ × ℝ → ℝ × ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hd : DomBy D' (fun _ => 1) (fderiv ℝ Ψ)) (hm : ∀ p ∈ D', Ψ p ∈ D) :
    DomBy D' (fun _ => 1) fun p => f (Ψ p) := by
  refine ⟨hf.smooth.comp hΨ, fun k => ?_⟩
  choose C h0 hC using hf.bound
  choose B b0 hB using hd.bound
  set M : ℝ := ∑ i ∈ Finset.range (k + 1), C i
  set N : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), B i
  have hM : ∀ i ≤ k, C i ≤ M := fun i hi =>
    Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  have hN1 : 1 ≤ N := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => b0 j)
  have hN : ∀ i ≤ k, B i ≤ N := fun i hi =>
    (Finset.single_le_sum (fun j _ => b0 j) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨(k.factorial : ℝ) * M * N ^ k, mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => h0 j))
    (pow_nonneg (zero_le_one.trans hN1) _), fun p hp => ?_⟩
  rw [mul_one]
  refine norm_iteratedFDeriv_comp_le (n := k) (N := ∞) hf.smooth hΨ (by exact_mod_cast le_top) p (fun i hi => ?_) fun i hi1 hik => ?_
  · exact ((hC i _ (hm p hp)).trans (mul_one _).le).trans (hM i hi)
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [← norm_iteratedFDeriv_fderiv]
    exact (((hB j p hp).trans (mul_one _).le).trans (hN j (by omega))).trans (le_self_pow₀ hN1 (Nat.succ_ne_zero j))

variable {k : ℕ} {δ : ℝ}

/-- **Matrices with bounded coefficients act on the class `(k, δ)` at the end.** -/
theorem BddEnd.mul_end [FiniteDimensional ℝ V] {A : ℝ × ℝ → V →L[ℝ] V'} (hA : BddEnd A) {F : ℝ × ℝ → V} (hF : P1WiEnd k δ F) :
    P1WiEnd k δ fun p => A p (F p) := by
  obtain ⟨b, s₁, h1, h2, h3⟩ := hA.exists_global
  have hm : ∀ (ℓ : V' →L[ℝ] ℝ) (v : V), IsMultiplier 0 fun p => ℓ (b p v) := fun ℓ v => by
    have h4 : DomBy (strip univ) (fun _ => 1) fun p => ℓ (b p v) :=
      h1.clm (ℓ.comp (ContinuousLinearMap.apply ℝ V' v))
    have h5 := h4.isCoef fun s t => by simp only [h2]
    refine ⟨h5.smPer, fun a c => ?_⟩
    obtain ⟨C, hC⟩ := h5.bdd a c
    exact ⟨C, fun x => by simpa [wt] using hC x⟩
  have hδ := hF.nonneg
  obtain ⟨s₀, c1, c2, c3⟩ := hF
  have h : P1WiEnd k (δ + 0) fun p => b p (F p) := by
    refine ⟨s₀, fun p hp => h1.smooth.continuous.continuousAt.clm_apply (c1 p hp),
      fun s t hs => by simp only [h2, c2 s t hs], fun s hs ℓ => ?_⟩
    have h4 := P1WiH.sum (k := k) Finset.univ (add_nonneg hδ le_rfl) fun i _ =>
      (hm ℓ (Module.finBasis ℝ V i)).mul le_rfl (c3 s hs (p1wiCo V i))
    refine h4.congr' fun p => ?_
    change _ = β (p.1 - s) * ℓ (b p (F p))
    conv_rhs => rw [← p1wiCo_sum (F p)]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [add_zero] at h
  exact h.congr (s₁ := s₁) fun p hp => by simp only [h3 p hp]

end Bdd

/-- **Functions of the class `(k, δ)`, `k ≥ 2`, `δ > 0`, tend to `0`** for `s → ∞`, uniformly in `t`. -/
theorem tendsto_of_end {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {δ : ℝ} (hk : 2 ≤ k)
    (hδ : 0 < δ) {F : ℝ × ℝ → V} (hF : P1WiEnd k δ F) : Tendsto F (comap Prod.fst atTop) (𝓝 0) := by
  have key : ∀ ℓ : V →L[ℝ] ℝ, Tendsto (fun p => ℓ (F p)) (comap Prod.fst atTop) (𝓝 0) := fun ℓ => by
    obtain ⟨s₀, h1, h2, h3⟩ := hF
    obtain ⟨hd, a, ha⟩ := h3 s₀ le_rfl ℓ
    have e : evC hk a = fun p => β (p.1 - s₀) * ℓ (F p) := by
      refine evC_eq hk a (p1wi_rd_cont (f := fun p => ℓ (F p)) (fun p hp => ℓ.continuous.continuousAt.comp (h1 p hp)) le_rfl)
        (fun s t => ?_) ha
      by_cases hs : s₀ ≤ s
      · simp only [h2 s t hs]
      · simp only [Real.smoothTransition.zero_of_nonpos (show s - s₀ ≤ 0 by linarith [not_le.1 hs]), zero_mul]
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨S, hS⟩ := evC_eventually hk hδ a hε
    refine mem_comap.2 ⟨Ici (max S (s₀ + 1)), Ici_mem_atTop _, fun p hp => ?_⟩
    have hp' := max_le_iff.1 (show max S (s₀ + 1) ≤ p.1 from hp)
    have h4 := hS p hp'.1
    rw [e] at h4
    simp only [Real.smoothTransition.one_of_one_le (show 1 ≤ p.1 - s₀ by linarith [hp'.2]), one_mul] at h4
    simpa using h4
  have h1 : F = fun p => ∑ i, p1wiCo V i (F p) • Module.finBasis ℝ V i := funext fun p => (p1wiCo_sum (F p)).symm
  rw [h1]
  have h2 := tendsto_finsetSum (Finset.univ) fun i (_ : i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ V)))) =>
    (key (p1wiCo V i)).smul_const (Module.finBasis ℝ V i)
  simpa using h2

namespace NodedSurface

variable {X : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S}

/-- The points `σ(s, t)` with large `s` form a punctured neighbourhood. -/
theorem IsHolChart.eventually_of_polar_ge (hφ : X.IsHolChart φ x) {P : X.S → Prop} {s : ℝ}
    (h : ∀ p : ℝ × ℝ, s ≤ p.1 → P (X.polar φ p)) : ∀ᶠ y in 𝓝[≠] x, P y := by
  rw [eventually_nhdsWithin_iff]
  have hball : φ ⁻¹' ball 0 (Real.exp (-2 * Real.pi * s)) ∈ 𝓝 x :=
    (φ.continuousAt hφ.1).preimage_mem_nhds (by rw [hφ.2.1]; exact ball_mem_nhds _ (Real.exp_pos _))
  filter_upwards [hball, φ.open_source.mem_nhds hφ.1] with z hz hzs hzx
  have h0 : φ z ≠ 0 := fun h0 => hzx (φ.injOn hzs hφ.1 (h0.trans hφ.2.1.symm))
  obtain ⟨p, hp, -⟩ := exists_expPolar_eq h0
  have h1 : s < p.1 := HolAtlas.lt_of_norm_expPolar_lt (by rw [hp]; exact mem_ball_zero_iff.1 hz)
  have h2 := h p h1.le
  rwa [polar, hp, φ.left_inv hzs] at h2

/-- **Bounded coefficients do not depend on the holomorphic coordinate.** -/
theorem bddEnd_change {φ' : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X.S → V} (h : BddEnd fun p => f (X.polar φ p)) :
    BddEnd fun p => f (X.polar φ' p) := by
  obtain ⟨g, hg, -, s₁, hs₁⟩ := hφ.exists_change hφ'
  obtain ⟨q, s₀, h1, h2, h3⟩ := h
  let r : ℂ → ℝ × ℝ := fun z => ((g z).re, (g z).im)
  have hr : ContDiff ℝ ∞ r := (Complex.reCLM.contDiff.comp hg).prodMk (Complex.imCLM.contDiff.comp hg)
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun p => p + r (expPolar p)
  have hd : DomBy {p : ℝ × ℝ | 0 ≤ p.1} (fun _ => 1) fun p => r (expPolar p) := domBy_expPolar.comp_one hr
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_id.add hd.smooth
  have hdΨ : fderiv ℝ Ψ = fun p => ContinuousLinearMap.id ℝ (ℝ × ℝ) + fderiv ℝ (fun p => r (expPolar p)) p := funext fun p => by
    change fderiv ℝ (fun p => id p + r (expPolar p)) p = _
    rw [fderiv_fun_add differentiableAt_id (hd.smooth.differentiable (by simp) p), fderiv_id]
  obtain ⟨R, hR⟩ := hd.exists_ball
  set s := max (max 0 s₁) (s₀ + R)
  have hs0 : ∀ p : ℝ × ℝ, s ≤ p.1 → 0 ≤ p.1 ∧ s₁ ≤ p.1 ∧ s₀ + R ≤ p.1 := fun p hp =>
    ⟨(max_le_iff.1 (max_le_iff.1 hp).1).1, (max_le_iff.1 (max_le_iff.1 hp).1).2, (max_le_iff.1 hp).2⟩
  have hm : ∀ p : ℝ × ℝ, s ≤ p.1 → s₀ ≤ (Ψ p).1 := fun p hp => by
    have h4 := mem_closedBall_zero_iff.1 (hR p (hs0 p hp).1)
    have h5 : |(r (expPolar p)).1| ≤ R := (norm_fst_le (r (expPolar p))).trans h4
    change s₀ ≤ p.1 + (r (expPolar p)).1
    linarith [neg_abs_le (r (expPolar p)).1, (hs0 p hp).2.2]
  refine ⟨fun p => q (Ψ p), s, domBy_comp_map h1 hΨ (by
    rw [hdΨ]; exact (DomBy.const _).add ((domBy_half hd (((le_max_left _ _).trans (le_max_left _ _)))).fderiv)) hm, fun a t => ?_, fun p hp => ?_⟩
  · change q (a + (r (expPolar (a, t + 1))).1, t + 1 + (r (expPolar (a, t + 1))).2) = q (a + (r (expPolar (a, t))).1, t + (r (expPolar (a, t))).2)
    rw [expPolar_add_one, add_right_comm, h2]
  · beta_reduce
    rw [(hs₁ p (hs0 p hp).2.1).2.2]
    exact h3 (Ψ p) (hm p hp)

/-- A function with the limit `0` at the end is continuous at the point if its value is `0`. -/
theorem IsHolChart.continuousAt_of_tendsto (hφ : X.IsHolChart φ x) {V : Type*} [NormedAddCommGroup V] {f : X.S → V} (h0 : f x = 0)
    (h : Tendsto (fun p => f (X.polar φ p)) (comap Prod.fst atTop) (𝓝 0)) : ContinuousAt f x := by
  rw [ContinuousAt, h0]
  intro U hU
  obtain ⟨I, hI, hIU⟩ := mem_comap.1 (h hU)
  obtain ⟨s, hs⟩ := mem_atTop_sets.1 hI
  have h1 := hφ.eventually_of_polar_ge (P := fun y => f y ∈ U) (s := s) fun p hp => hIU (hs p.1 hp)
  refine mem_map.2 ?_
  rw [eventually_nhdsWithin_iff] at h1
  filter_upwards [h1] with y hy
  by_cases hyx : y = x
  · rw [mem_preimage, hyx, h0]; exact mem_of_mem_nhds hU
  · exact hy hyx

end NodedSurface

/-! ## 2. Points with weights where all maps vanish -/

namespace EndSystem

variable {X : NodedSurface} (W : EndSystem X)

/-- **The same points and weights, without pairs**: the maps of this system are `0` at all points of `W`. -/
def free : EndSystem X where
  Γ := W.pts
  D := ∅
  finite := W.finite_pts
  sub := empty_subset _
  disj := fun _ h => absurd h (notMem_empty _)
  w := W.w
  pos := W.pos
  mono := W.mono
  lt := W.lt

@[simp] theorem free_pts : W.free.pts = W.pts := by
  ext x
  constructor
  · rintro (h | ⟨p, hp, -⟩)
    · exact h
    · exact absurd hp (notMem_empty p)
  · exact fun h => Or.inl h

@[simp] theorem free_w (m : ℕ) (x : X.S) : W.free.w m x = W.w m x := rfl

variable {W} {F G V V' V'' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup V''] [NormedSpace ℝ V''] {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}

/-- **The maps which vanish at the points of `W`**: continuity follows from the conditions of class. -/
theorem mem_free {h : X.S → F} : h ∈ W.free.maps F ℓ hℓ m ↔ (∀ x ∈ W.pts, h x = 0) ∧
    (∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧ P1WiEnd (ℓ + m) (W.w m x) fun p => h (X.polar φ p)) ∧
      ∀ x ∉ W.pts, SobInvHloc (ℓ + m) h x := by
  rw [mem_maps, free_pts]
  have key : ∀ {φ x}, h x = 0 → (EndClass (ℓ + m) (W.w m x) (fun p => h (X.polar φ p)) (h x) ↔
      P1WiEnd (ℓ + m) (W.w m x) fun p => h (X.polar φ p)) := fun {φ x} h0 => by
    rw [EndClass, h0]; simp only [sub_zero]
  constructor
  · rintro ⟨-, h1, -, h2, h3⟩
    refine ⟨h1, fun x hx => ?_, h3⟩
    obtain ⟨φ, h4, h5⟩ := h2 x hx
    exact ⟨φ, h4, (key (h1 x hx)).1 h5⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨continuous_iff_continuousAt.2 fun x => ?_, h1, fun x y h => absurd h (notMem_empty _), fun x hx => ?_, h3⟩
    · by_cases hx : x ∈ W.pts
      · obtain ⟨φ, h4, h5⟩ := h2 x hx
        exact h4.continuousAt_of_tendsto (h1 x hx) (tendsto_of_end (hℓ.trans (Nat.le_add_right ℓ m)) (W.w_pos m x) h5)
      · exact (h3 x hx).continuousAt
    · obtain ⟨φ, h4, h5⟩ := h2 x hx
      exact ⟨φ, h4, (key (h1 x hx)).2 h5⟩

theorem free_end {h : X.S → F} (hh : h ∈ W.free.maps F ℓ hℓ m) {x : X.S} (hx : x ∈ W.pts) {φ : OpenPartialHomeomorph X.S ℂ}
    (hφ : X.IsHolChart φ x) : P1WiEnd (ℓ + m) (W.w m x) fun p => h (X.polar φ p) := by
  have h1 := end_of_mem hh (by rwa [free_pts]) hφ
  rw [EndClass, (mem_free.1 hh).1 x hx] at h1
  simpa only [sub_zero] using! h1

/-! ## 3. Coefficients on the surface -/

/-- **Coefficients**: maps which are smooth off the points of `W`, and at the points of `W` smooth with bounded derivatives in
polar coordinates `(s, t)` for large `s`. They need not have a limit. -/
structure IsCoeff (W : EndSystem X) (C : X.S → V) : Prop where
  smooth : ∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ C y
  bdd : ∀ x ∈ W.pts, ∀ φ, X.IsHolChart φ x → BddEnd fun p => C (X.polar φ p)

/-- One coordinate at each point is enough. -/
theorem isCoeff_iff_exists {C : X.S → V} : W.IsCoeff C ↔ (∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ C y) ∧
    ∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧ BddEnd fun p => C (X.polar φ p) :=
  ⟨fun h => ⟨h.smooth, fun x hx => by
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    exact ⟨φ, hφ, h.bdd x hx φ hφ⟩⟩, fun h => ⟨h.1, fun x hx φ hφ => by
    obtain ⟨φ', h1, h2⟩ := h.2 x hx
    exact NodedSurface.bddEnd_change h1 hφ h2⟩⟩

lemma eventually_notMem {y : X.S} (hy : y ∉ W.pts) : ∀ᶠ z in 𝓝 y, z ∉ W.pts :=
  W.finite_pts.isClosed.isOpen_compl.mem_nhds hy

namespace IsCoeff

variable {C C' : X.S → V}

theorem const (c : V) : W.IsCoeff fun _ => c := ⟨fun _ _ => contMDiffAt_const, fun _ _ _ _ => .const c⟩

theorem clm (h : W.IsCoeff C) (L : V →L[ℝ] V') : W.IsCoeff fun y => L (C y) :=
  ⟨fun y hy => L.contDiff.contMDiff.contMDiffAt.comp y (h.smooth y hy), fun x hx φ hφ => (h.bdd x hx φ hφ).clm L⟩

theorem add (h : W.IsCoeff C) (h' : W.IsCoeff C') : W.IsCoeff fun y => C y + C' y :=
  ⟨fun y hy => (h.smooth y hy).add (h'.smooth y hy), fun x hx φ hφ => (h.bdd x hx φ hφ).add (h'.bdd x hx φ hφ)⟩

/-- Products. -/
theorem bilin (B : V →L[ℝ] V' →L[ℝ] V'') {D : X.S → V'} (h : W.IsCoeff C) (h' : W.IsCoeff D) :
    W.IsCoeff fun y => B (C y) (D y) :=
  ⟨fun y hy => (B.isBoundedBilinearMap.contDiff.contMDiff.contMDiffAt (x := (C y, D y))).comp y
    ((h.smooth y hy).prodMk_space (h'.smooth y hy)), fun x hx φ hφ => (h.bdd x hx φ hφ).bilin B (h'.bdd x hx φ hφ)⟩

theorem comp {A : X.S → V' →L[ℝ] V''} {B : X.S → V →L[ℝ] V'} (hA : W.IsCoeff A) (hB : W.IsCoeff B) :
    W.IsCoeff fun y => (A y).comp (B y) := hA.bilin (ContinuousLinearMap.compL ℝ V V' V'') hB

/-- Smooth maps on the whole surface are coefficients. -/
theorem of_smooth (h : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ C) : W.IsCoeff C :=
  ⟨fun y _ => h y, fun x _ φ hφ => bddEnd_polar (a := fun z => C (φ.symm z)) (by
    have h0 : φ.target ∈ 𝓝 (0 : ℂ) := φ.open_target.mem_nhds (hφ.2.1 ▸ φ.map_source hφ.1)
    filter_upwards [h0] with z hz
    exact contMDiffAt_iff_contDiffAt.1 ((h _).comp z (hφ.smooth_symm z hz)))⟩

/-- **Coefficients act on the maps which vanish at the points of `W`.** -/
theorem mul_mem {A : X.S → F →L[ℝ] G} (hA : W.IsCoeff A) {h : X.S → F} (hh : h ∈ W.free.maps F ℓ hℓ m) :
    (fun y => A y (h y)) ∈ W.free.maps G ℓ hℓ m := by
  obtain ⟨h1, h2, h3⟩ := mem_free.1 hh
  refine mem_free.2 ⟨fun x hx => by rw [h1 x hx, map_zero], fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨φ, h4, h5⟩ := h2 x hx
    exact ⟨φ, h4, (hA.bdd x hx φ h4).mul_end h5⟩
  · have : Nonempty X.S := ⟨x⟩
    exact sobInvHloc_mul (X := X.conn) ((eventually_notMem hx).mono fun z hz => hA.smooth z hz) (h3 x hx)

/-- **The operator of multiplication by a coefficient.** -/
theorem exists_op (hℓ : 2 ≤ ℓ) {A : X.S → F →L[ℝ] G} (hA : W.IsCoeff A) :
    ∃ T : ScOperator (W.free.sp F ℓ hℓ) (W.free.sp G ℓ hℓ), ∀ m v y, W.free.ev G hℓ m y (T m v) = A y (W.free.ev F hℓ m y v) := by
  obtain ⟨T, hT⟩ := exists_opTo (E := W.free.sp F ℓ hℓ) (W := W.free) (hℓ := hℓ) (fun y => (A y).comp (W.free.ev F hℓ 0 y)) fun m v => by
    simp only [ContinuousLinearMap.comp_apply, ev_toBase]; exact hA.mul_mem (ev_mem v)
  exact ⟨T, fun m v y => by rw [hT, ContinuousLinearMap.comp_apply, ev_toBase]⟩

end IsCoeff

end EndSystem

end SFT
