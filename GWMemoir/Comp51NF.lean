import GWMemoir.Comp51Deriv

/-!
# Theorem 5.1, part 6: maps of the form `x + d(p) + r(p, x)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.1, Theorem 5.1:
`φ_{a,v}(s, t) = (s, t) + d(a, v) + r(a, v)(s, t)`, and the proof, (5.14) and (5.16).

`c51_MapHyp B Ψ` collects the hypotheses on a family of maps `ψ_p = Ψ(p, ·)` used by the proof of
Theorem 5.1: periodicity, injectivity modulo `ℤ (0, 1)`, bounded derivatives of `DΨ` (5.14), the
Jacobian bound (5.16b) and the displacement bound (5.16a), locally uniformly in `p`.  It gives
`c51_Hyp B 1 Ψ` (`c51_MapHyp.hyp`).

For the normal form `Ψ(p, x) = x + d(p) + r(p, x)` (`c51_nf`), `c51_NormalForm B d r` asks:
`d` and `r` smooth, `r` `1`-periodic in `t`, all derivatives of `r` bounded locally uniformly in
`p` (the memoir's (5.14), which it obtains from `r ∈ H^{m,ε}` for all `m` by the Sobolev
embedding), `D_x r(p, x) → 0` as `|s| → ∞` locally uniformly in `p` (the decay of `r`, used in the
memoir for (5.16b)), and, for `p ∈ B`, `ψ_p` injective modulo `ℤ (0, 1)` with invertible
derivative (`φ_{a,v}` a diffeomorphism).  **`c51_NormalForm.mapHyp`**: these give `c51_MapHyp`;
the Jacobian bound comes from the decay at infinity and from compactness of
`[-R, R] × [0, 1]` (`c51_NormalForm.det`), the displacement bound from the bound of `r` and the
continuity of `d`.

The file also adds the remaining closure lemmas of the class `c51_Bdd`: constants, sums,
functions of the parameter alone, and globally bounded functions composed with linear maps.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Reparam255 (rp255_contDiff_slice)

noncomputable section

namespace GWMemoir.Comp51

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-! ## 1. More closure lemmas -/

lemma c51_Bdd.const (B : Set P) (e : E) : c51_Bdd B fun _ : P × (ℝ × ℝ) => e := by
  intro n p₀ _
  refine ⟨‖e‖, Eventually.of_forall fun p x => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [iteratedFDeriv_const_of_ne hn.ne']; simp

lemma c51_Bdd.add {B : Set P} {G H : P × (ℝ × ℝ) → E} (hGs : ContDiff ℝ ∞ G)
    (hHs : ContDiff ℝ ∞ H) (hG : c51_Bdd B G) (hH : c51_Bdd B H) :
    c51_Bdd B fun z => G z + H z := by
  intro n p₀ hp₀
  obtain ⟨C₁, h₁⟩ := hG n p₀ hp₀
  obtain ⟨C₂, h₂⟩ := hH n p₀ hp₀
  refine ⟨C₁ + C₂, (h₁.and h₂).mono fun p hp x => ?_⟩
  rw [show (fun z => G z + H z) = G + H from rfl,
    iteratedFDeriv_add_apply (hGs.contDiffAt.of_le (le_inf_nat n))
      (hHs.contDiffAt.of_le (le_inf_nat n))]
  exact (norm_add_le _ _).trans (add_le_add (hp.1 x) (hp.2 x))

/-- Functions of the parameter alone. -/
lemma c51_Bdd.ofParam {B : Set P} {g : P → E} (hg : ContDiff ℝ ∞ g) :
    c51_Bdd B fun z : P × (ℝ × ℝ) => g z.1 := by
  intro n p₀ _
  have hc : Continuous fun p => ‖iteratedFDeriv ℝ n g p‖ :=
    (hg.continuous_iteratedFDeriv (le_inf_nat n)).norm
  refine ⟨(‖iteratedFDeriv ℝ n g p₀‖ + 1) *
    ‖ContinuousLinearMap.fst ℝ P (ℝ × ℝ)‖ ^ n, ?_⟩
  filter_upwards [hc.continuousAt.eventually (eventually_le_nhds (lt_add_one _))] with p hp x
  rw [show (fun z : P × (ℝ × ℝ) => g z.1) = g ∘ ContinuousLinearMap.fst ℝ P (ℝ × ℝ) from rfl,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ hg _ (le_inf_nat n)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right hp (by positivity)

/-- A function with globally bounded derivatives composed with a linear map. -/
lemma c51_Bdd.ofGlobal {B : Set P} {g : F → E} (hg : ContDiff ℝ ∞ g)
    (hb : ∀ n : ℕ, ∃ C, ∀ y, ‖iteratedFDeriv ℝ n g y‖ ≤ C) (L : P × (ℝ × ℝ) →L[ℝ] F) :
    c51_Bdd B fun z => g (L z) := by
  intro n p₀ _
  obtain ⟨C, hC⟩ := hb n
  refine ⟨C * ‖L‖ ^ n, Eventually.of_forall fun p x => ?_⟩
  rw [show (fun z => g (L z)) = g ∘ L from rfl, L.iteratedFDeriv_comp_right hg _ (le_inf_nat n)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hC _) (by positivity)

/-- Smooth functions with compact support have globally bounded derivatives. -/
lemma c51_global_of_compact {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : X → E}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∀ n : ℕ, ∃ C, ∀ y, ‖iteratedFDeriv ℝ n g y‖ ≤ C := fun n => by
  obtain ⟨C, hC⟩ := (hg.continuous_iteratedFDeriv (le_inf_nat n)).norm.bddAbove_range_of_hasCompactSupport
    (hc.iteratedFDeriv n).norm
  exact ⟨C, fun y => hC ⟨y, rfl⟩⟩

lemma contDiff_fderiv_inf' {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : X → E}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (_root_.fderiv ℝ g) :=
  hg.fderiv_right (m := ∞) le_rfl

lemma abs_fst_le_norm' (a : ℝ × ℝ) : |a.1| ≤ ‖a‖ := by
  rw [← Real.norm_eq_abs]; exact norm_fst_le a

/-! ## 2. Hypotheses on a family of maps -/

/-- **The hypotheses on a family of maps** `ψ_p = Ψ(p, ·)` used in the proof of Theorem 5.1. -/
structure c51_MapHyp (B : Set P) (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) : Prop where
  isOpen : IsOpen B
  smooth : ContDiff ℝ ∞ Ψ
  per : ∀ p s t, Ψ (p, (s, t + 1)) = Ψ (p, (s, t)) + (0, 1)
  inj : ∀ p ∈ B, c51_InjMod fun x => Ψ (p, x)
  bdd : c51_Bdd B fun z => _root_.fderiv ℝ Ψ z
  det : ∀ p₀ ∈ B, ∃ c > 0, ∀ᶠ p in 𝓝 p₀, ∀ x, c ≤ |(_root_.fderiv ℝ (fun y => Ψ (p, y)) x).det|
  disp : ∀ p₀ ∈ B, ∃ M, ∀ᶠ p in 𝓝 p₀, ∀ x, |(Ψ (p, x)).1 - x.1| ≤ M

lemma c51_MapHyp.hyp {B : Set P} {Ψ : P × (ℝ × ℝ) → ℝ × ℝ} (h : c51_MapHyp B Ψ) :
    c51_Hyp B (fun _ => 1) Ψ where
  isOpen := h.isOpen
  smooth_b := contDiff_const
  smooth_Ψ := h.smooth
  per_b _ _ _ := rfl
  per_Ψ := h.per
  inj := h.inj
  bdd_b := c51_Bdd.const B 1
  bdd_Ψ := h.bdd
  det := h.det
  disp := h.disp

/-! ## 3. The normal form -/

/-- `Ψ(p, x) = x + d(p) + r(p, x)`. -/
def c51_nf (d : P → ℝ × ℝ) (r : P × (ℝ × ℝ) → ℝ × ℝ) (z : P × (ℝ × ℝ)) : ℝ × ℝ :=
  z.2 + d z.1 + r z

/-- **The hypotheses on `d` and `r`** (see the module docstring). -/
structure c51_NormalForm (B : Set P) (d : P → ℝ × ℝ) (r : P × (ℝ × ℝ) → ℝ × ℝ) : Prop where
  isOpen : IsOpen B
  smooth_d : ContDiff ℝ ∞ d
  smooth_r : ContDiff ℝ ∞ r
  per_r : ∀ p s t, r (p, (s, t + 1)) = r (p, (s, t))
  bdd_r : c51_Bdd B r
  decay : ∀ p₀ ∈ B, ∀ ε > 0, ∃ R, ∀ᶠ p in 𝓝 p₀, ∀ x : ℝ × ℝ, R < |x.1| →
    ‖_root_.fderiv ℝ (fun y => r (p, y)) x‖ ≤ ε
  inj : ∀ p ∈ B, c51_InjMod fun x => c51_nf d r (p, x)
  det_ne : ∀ p ∈ B, ∀ x, (_root_.fderiv ℝ (fun y => c51_nf d r (p, y)) x).det ≠ 0

variable {B : Set P} {d : P → ℝ × ℝ} {r : P × (ℝ × ℝ) → ℝ × ℝ}

lemma c51_contDiff_nf (hd : ContDiff ℝ ∞ d) (hr : ContDiff ℝ ∞ r) : ContDiff ℝ ∞ (c51_nf d r) :=
  (contDiff_snd.add (hd.comp contDiff_fst)).add hr

lemma c51_fderiv_nf_slice (hr : ContDiff ℝ ∞ r) (p : P) (x : ℝ × ℝ) :
    _root_.fderiv ℝ (fun y => c51_nf d r (p, y)) x =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) + _root_.fderiv ℝ (fun y => r (p, y)) x := by
  have hr' : HasFDerivAt (fun y => r (p, y)) (_root_.fderiv ℝ (fun y => r (p, y)) x) x :=
    (((rp255_contDiff_slice hr p).differentiable (by simp)) x).hasFDerivAt
  exact (((hasFDerivAt_id x).add_const (d p)).add hr').fderiv

lemma c51_fderiv_nf (hd : ContDiff ℝ ∞ d) (hr : ContDiff ℝ ∞ r) (z : P × (ℝ × ℝ)) :
    _root_.fderiv ℝ (c51_nf d r) z =
      (ContinuousLinearMap.snd ℝ P (ℝ × ℝ) +
        (_root_.fderiv ℝ d z.1).comp (ContinuousLinearMap.fst ℝ P (ℝ × ℝ))) +
      _root_.fderiv ℝ r z := by
  have hd' : HasFDerivAt d (_root_.fderiv ℝ d z.1) z.1 :=
    ((hd.differentiable (by simp)) z.1).hasFDerivAt
  have hr' : HasFDerivAt r (_root_.fderiv ℝ r z) z :=
    ((hr.differentiable (by simp)) z).hasFDerivAt
  exact ((hasFDerivAt_snd.add (hd'.comp z hasFDerivAt_fst)).add hr').fderiv

lemma c51_NormalForm.bdd (h : c51_NormalForm B d r) :
    c51_Bdd B fun z => _root_.fderiv ℝ (c51_nf d r) z := by
  have e : (fun z => _root_.fderiv ℝ (c51_nf d r) z) = fun z : P × (ℝ × ℝ) =>
      (ContinuousLinearMap.snd ℝ P (ℝ × ℝ) +
        (_root_.fderiv ℝ d z.1).comp (ContinuousLinearMap.fst ℝ P (ℝ × ℝ))) +
      _root_.fderiv ℝ r z := funext (c51_fderiv_nf h.smooth_d h.smooth_r)
  rw [e]
  have hg : ContDiff ℝ ∞ fun p : P => (ContinuousLinearMap.snd ℝ P (ℝ × ℝ) +
      (_root_.fderiv ℝ d p).comp (ContinuousLinearMap.fst ℝ P (ℝ × ℝ))) :=
    contDiff_const.add ((contDiff_fderiv_inf' h.smooth_d).clm_comp contDiff_const)
  set g : P → ((P × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ)) := fun p => ContinuousLinearMap.snd ℝ P (ℝ × ℝ) +
      (_root_.fderiv ℝ d p).comp (ContinuousLinearMap.fst ℝ P (ℝ × ℝ)) with hg_def
  have h1 : ContDiff ℝ ∞ fun z : P × (ℝ × ℝ) => g z.1 := hg.comp contDiff_fst
  have h2 : c51_Bdd B fun z : P × (ℝ × ℝ) => g z.1 := c51_Bdd.ofParam hg
  exact c51_Bdd.add (G := fun z : P × (ℝ × ℝ) => g z.1) (H := fun z => _root_.fderiv ℝ r z) h1
    (contDiff_fderiv_inf h.smooth_r) h2 h.bdd_r.fderiv

lemma c51_NormalForm.per (h : c51_NormalForm B d r) (p : P) (s t : ℝ) :
    c51_nf d r (p, (s, t + 1)) = c51_nf d r (p, (s, t)) + (0, 1) := by
  simp only [c51_nf, h.per_r p s t]
  ext <;> simp; ring

lemma c51_NormalForm.disp (h : c51_NormalForm B d r) :
    ∀ p₀ ∈ B, ∃ M, ∀ᶠ p in 𝓝 p₀, ∀ x, |(c51_nf d r (p, x)).1 - x.1| ≤ M := by
  intro p₀ hp₀
  obtain ⟨C, hC⟩ := h.bdd_r.bound0 hp₀
  have hc : Continuous fun p => ‖d p‖ := h.smooth_d.continuous.norm
  refine ⟨‖d p₀‖ + 1 + C, ?_⟩
  filter_upwards [hC, hc.continuousAt.eventually (eventually_le_nhds (lt_add_one _))] with p hp hpd x
  have e : (c51_nf d r (p, x)).1 - x.1 = (d p).1 + (r (p, x)).1 := by
    simp only [c51_nf, Prod.fst_add]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_fst_le_norm' (d p)).trans hpd
  · exact (abs_fst_le_norm' (r (p, x))).trans (hp x)

/-! ## 4. The Jacobian bound from the decay at infinity -/

/-- Near the identity the determinant is at least `1/2`. -/
lemma c51_det_near_id : ∃ ε > 0, ∀ A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), ‖A‖ ≤ ε →
    1 / 2 ≤ |(ContinuousLinearMap.id ℝ (ℝ × ℝ) + A).det| := by
  have hc : ContinuousAt (fun A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) =>
      (ContinuousLinearMap.id ℝ (ℝ × ℝ) + A).det) 0 :=
    (ContinuousLinearMap.continuous_det.comp (continuous_const.add continuous_id)).continuousAt
  have h1 : (ContinuousLinearMap.id ℝ (ℝ × ℝ) + 0).det = 1 := by
    rw [add_zero, ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
  rw [ContinuousAt, h1] at hc
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (hc (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨ε / 2, by positivity, fun A hA => ?_⟩
  have hA' : A ∈ Metric.ball (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ε := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have h2 := hball hA'
  rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at h2
  have h3 := abs_sub_abs_le_abs_sub 1 (ContinuousLinearMap.id ℝ (ℝ × ℝ) + A).det
  rw [abs_sub_comm] at h2
  rw [abs_one] at h3
  linarith

/-- The derivative of a `1`-periodic function is `1`-periodic. -/
lemma c51_fderiv_per {G : ℝ × ℝ → E} (hG : ∀ s t, G (s, t + 1) = G (s, t)) (x : ℝ × ℝ)
    (k : ℤ) : _root_.fderiv ℝ G (x + (0, (k : ℝ))) = _root_.fderiv ℝ G x := by
  have hp : Function.Periodic G ((0 : ℝ), (1 : ℝ)) := fun y => by
    obtain ⟨s, t⟩ := y
    simpa using hG s t
  have hk : (fun y => G (y + (0, (k : ℝ)))) = G := by
    funext y
    have := (hp.zsmul k) y
    rwa [Prod.smul_mk, smul_zero, zsmul_eq_mul, mul_one] at this
  rw [← fderiv_comp_add_right, hk]

lemma c51_continuous_fderiv_slice {G : P × (ℝ × ℝ) → E} (hG : ContDiff ℝ ∞ G) :
    Continuous fun z : P × (ℝ × ℝ) => _root_.fderiv ℝ (fun y => G (z.1, y)) z.2 := by
  have h1 : ContDiff ℝ ∞ (Function.uncurry fun (z : P × (ℝ × ℝ)) (y : ℝ × ℝ) => G (z.1, y)) :=
    hG.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact (h1.fderiv (n := 0) contDiff_snd (by exact_mod_cast le_top)).continuous

/-- **The Jacobian bound** (5.16b): `|det Dψ_p| ≥ c > 0` on the whole cylinder, for `p` near
`p₀`. -/
theorem c51_NormalForm.det (h : c51_NormalForm B d r) :
    ∀ p₀ ∈ B, ∃ c > 0, ∀ᶠ p in 𝓝 p₀, ∀ x,
      c ≤ |(_root_.fderiv ℝ (fun y => c51_nf d r (p, y)) x).det| := by
  intro p₀ hp₀
  set A : P × (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    fun z => _root_.fderiv ℝ (fun y => r (z.1, y)) z.2 with hA_def
  have hA : Continuous A := c51_continuous_fderiv_slice h.smooth_r
  set D : P × (ℝ × ℝ) → ℝ := fun z => |(ContinuousLinearMap.id ℝ (ℝ × ℝ) + A z).det| with hD_def
  have hDc : Continuous D :=
    (ContinuousLinearMap.continuous_det.comp (continuous_const.add hA)).abs
  have hDe : ∀ p x, |(_root_.fderiv ℝ (fun y => c51_nf d r (p, y)) x).det| = D (p, x) := by
    intro p x; rw [c51_fderiv_nf_slice h.smooth_r]
  have hAper : ∀ p (x : ℝ × ℝ) (k : ℤ), A (p, x + (0, (k : ℝ))) = A (p, x) := fun p x k =>
    c51_fderiv_per (G := fun y => r (p, y)) (fun s t => h.per_r p s t) x k
  obtain ⟨ε, hε, hnear⟩ := c51_det_near_id
  obtain ⟨R₀, hR₀⟩ := h.decay p₀ hp₀ ε hε
  set R := max R₀ 0
  set K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty := ⟨(0, 0), ⟨⟨by simp [R], le_max_right _ _⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  have hD0 : ∀ x, 0 < D (p₀, x) := fun x => by
    rw [← hDe]; exact abs_pos.2 (h.det_ne p₀ hp₀ x)
  obtain ⟨x₀, hx₀K, hx₀⟩ := hK.exists_isMinOn hKne
    (hDc.comp ((continuous_const (y := p₀)).prodMk continuous_id)).continuousOn
  set c₀ := D (p₀, x₀)
  have hc₀ : 0 < c₀ := hD0 x₀
  have hloc : ∀ x ∈ K, ∀ᶠ z : P × (ℝ × ℝ) in 𝓝 (p₀, x), c₀ / 2 < D (z.1, z.2) := by
    intro x hx
    have : c₀ / 2 < D (p₀, x) := by
      have h1 : D (p₀, x₀) ≤ D (p₀, x) := hx₀ hx
      linarith
    exact (hDc.continuousAt (x := (p₀, x))).eventually (lt_mem_nhds this)
  refine ⟨min (1 / 2) (c₀ / 2), by positivity, ?_⟩
  filter_upwards [hR₀, hK.eventually_forall_of_forall_eventually
    (P := fun p y => c₀ / 2 < D (p, y)) hloc] with p hp1 hp2 x
  rw [hDe]
  by_cases hx : R < |x.1|
  · exact (min_le_left _ _).trans (hnear _ (hp1 x (lt_of_le_of_lt (le_max_left _ _) hx)))
  · set x' : ℝ × ℝ := (x.1, Int.fract x.2)
    have hx' : x' ∈ K := by
      refine ⟨?_, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
      rw [mem_Icc, ← abs_le]; exact not_lt.1 hx
    have e : x = x' + (0, ((⌊x.2⌋ : ℤ) : ℝ)) := by
      ext
      · simp [x']
      · simp only [x', Prod.snd_add]; rw [Int.fract]; ring
    have : D (p, x) = D (p, x') := by
      simp only [hD_def]
      rw [e, hAper]
    rw [this]
    exact (min_le_right _ _).trans (hp2 x' hx').le

/-- **The normal form gives the hypotheses of Theorem 5.1.** -/
theorem c51_NormalForm.mapHyp (h : c51_NormalForm B d r) : c51_MapHyp B (c51_nf d r) where
  isOpen := h.isOpen
  smooth := c51_contDiff_nf h.smooth_d h.smooth_r
  per := h.per
  inj := h.inj
  bdd := h.bdd
  det := h.det
  disp := h.disp

end GWMemoir.Comp51
