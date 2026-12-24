import GWMemoir.General.TransitionLocal
import GWMemoir.NcAnyCompC1
import Mathlib.Analysis.Complex.BranchLogRoot

/-!
# The Laurent splitting of the lifts of an isomorphism in a neck

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 and Appendix 5.1.
In a neck an isomorphism between glued surfaces is a holomorphic map `H(z) = z q(z)` of an annulus
`{|c'|/ρ < |z| < ρ}` without zeros and of degree one.  Near the two boundary circles it is given by the lifts to
the two discs at the nodal pair, which depend smoothly on the parameters.  The Laurent splitting

`q(z) = exp(C₊(z) - C₋(c'/z) + C₋(0))`

has terms `C₊`, `C₋` which are Cauchy integrals over the two boundary circles; they are holomorphic functions on discs
and depend smoothly on the parameters, also where `c' = 0`.

## Main results

* `cauchyC ρ L z`: the Cauchy integral `(2πi)⁻¹ ∮ L(ξ) / (ξ - z) dξ` over `|ξ| = ρ`;
  **`contDiffAt_cauchyC`**: its smooth dependence on parameters.
* `cauchy_annulus`: the Cauchy formula on an annulus; `circleIntegral_inversion`.
* `exists_log_annulus`: a logarithm on an annulus which continues a given one.
* **`laurent_split`**: the splitting; `laurent_split_zero`: the case `c' = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric
open scoped ContDiff Real

noncomputable section

namespace GWMemoir.General

/-! ## 1. Annuli and logarithms -/

/-- The annulus `{a < |z| < b}`. -/
def ann (a b : ℝ) : Set ℂ := {z | a < ‖z‖ ∧ ‖z‖ < b}

lemma isOpen_ann (a b : ℝ) : IsOpen (ann a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The strip `{a < Re u < b}`. -/
private def strip (a b : ℝ) : Set ℂ := {u | a < u.re ∧ u.re < b}

private lemma isOpen_strip (a b : ℝ) : IsOpen (strip a b) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)

private lemma convex_strip (a b : ℝ) : Convex ℝ (strip a b) :=
  (convex_halfSpace_re_gt a).inter (convex_halfSpace_re_lt b)

private lemma exp_mem_ann {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u : ℂ} :
    Complex.exp u ∈ ann a b ↔ u ∈ strip (Real.log a) (Real.log b) := by
  simp only [ann, strip, mem_ofPred_eq, Complex.norm_exp]
  rw [Real.log_lt_iff_lt_exp ha, Real.lt_log_iff_exp_lt hb]

lemma isPreconnected_ann {a b : ℝ} (ha : 0 < a) (hab : a < b) : IsPreconnected (ann a b) := by
  have h : ann a b = Complex.exp '' strip (Real.log a) (Real.log b) := by
    ext z
    constructor
    · intro hz
      have h1 := Complex.exp_log (norm_pos_iff.1 (ha.trans hz.1))
      exact ⟨Complex.log z, (exp_mem_ann ha (ha.trans hab)).1 (h1.symm ▸ hz), h1⟩
    · rintro ⟨u, hu, rfl⟩; exact (exp_mem_ann ha (ha.trans hab)).2 hu
  rw [h]
  exact (convex_strip _ _).isPreconnected.image _ Complex.continuous_exp.continuousOn

/-- A continuous logarithm of `1` on a connected set is constant. -/
lemma eq_of_exp_eq_one {T : Type*} [TopologicalSpace T] {S : Set T} (hS : IsPreconnected S) {f : T → ℂ}
    (hf : ContinuousOn f S) (h : ∀ x ∈ S, Complex.exp (f x) = 1) {x y : T} (hx : x ∈ S) (hy : y ∈ S) :
    f x = f y := by
  have hd : DiscreteTopology (Complex.exp ⁻¹' {1}) :=
    (Complex.isCoveringMapOn_exp 1 (by simp)).discreteTopology_fiber
  exact hS.constant_of_mapsTo ⟨hd⟩ hf (fun z hz => h z hz) hx hy

/-- A continuous logarithm of a holomorphic function is holomorphic. -/
lemma differentiableAt_of_exp {f q : ℂ → ℂ} {z : ℂ} (hf : ContinuousAt f z) (hq : DifferentiableAt ℂ q z)
    (h : ∀ᶠ y in 𝓝 z, Complex.exp (f y) = q y) : DifferentiableAt ℂ f z := by
  have hz : q z ≠ 0 := by rw [← h.self_of_nhds]; exact Complex.exp_ne_zero _
  have h1 : ∀ᶠ y in 𝓝 z, ‖f y - f z‖ < π := by
    have h0 : ContinuousAt (fun y => ‖f y - f z‖) z := (hf.sub continuousAt_const).norm
    exact h0.eventually_lt continuousAt_const (by simpa using Real.pi_pos)
  have h2 : f =ᶠ[𝓝 z] fun y => f z + Complex.log (q y / q z) := by
    filter_upwards [h, h1] with y h3 h4
    have h5 : q y / q z = Complex.exp (f y - f z) := by
      rw [Complex.exp_sub, h3, h.self_of_nhds]
    have h6 := (abs_lt.1 ((Complex.abs_im_le_norm (f y - f z)).trans_lt h4))
    rw [h5, Complex.log_exp h6.1 h6.2.le]; ring
  refine DifferentiableAt.congr_of_eventuallyEq ?_ h2
  refine (differentiableAt_const _).add (DifferentiableAt.clog (hq.div_const _) ?_)
  rw [div_self hz]; exact Complex.one_mem_slitPlane

/-- A logarithm on a disc. -/
theorem exists_log_ball {b : ℝ} (hb : 0 < b) {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (ball 0 b))
    (hq0 : ∀ z ∈ ball (0 : ℂ) b, q z ≠ 0) :
    ∃ l : ℂ → ℂ, DifferentiableOn ℂ l (ball 0 b) ∧ ∀ z ∈ ball (0 : ℂ) b, Complex.exp (l z) = q z := by
  have hsc : IsSimplyConnected (ball (0 : ℂ) b) := by
    have : ContractibleSpace (ball (0 : ℂ) b) := (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self hb⟩
    exact (inferInstance : SimplyConnectedSpace (ball (0 : ℂ) b))
  obtain ⟨g, hg, hgq⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball hq.continuousOn
    (by rintro ⟨u, hu, h0⟩; exact hq0 _ hu h0)
  exact ⟨g, fun y hy => (differentiableAt_of_exp (hg.continuousAt (isOpen_ball.mem_nhds hy))
      ((hq y hy).differentiableAt (isOpen_ball.mem_nhds hy)) (by
        filter_upwards [isOpen_ball.mem_nhds hy] with w hw using hgq hw)).differentiableWithinAt,
    fun z hz => hgq hz⟩

/-- **A logarithm on an annulus** which continues a given logarithm near the outer boundary. -/
theorem exists_log_annulus {a a₀ b : ℝ} (ha : 0 < a) (haa : a ≤ a₀) (hab : a₀ < b) {q L : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q (ann a b)) (hq0 : ∀ z ∈ ann a b, q z ≠ 0) (hL : ContinuousOn L (ann a₀ b))
    (h : ∀ z ∈ ann a₀ b, Complex.exp (L z) = q z) :
    ∃ l : ℂ → ℂ, DifferentiableOn ℂ l (ann a b) ∧ (∀ z ∈ ann a b, Complex.exp (l z) = q z) ∧
      EqOn l L (ann a₀ b) := by
  have hb : 0 < b := ha.trans_le (haa.trans hab.le)
  have ha0 : 0 < a₀ := ha.trans_le haa
  have hsub : ann a₀ b ⊆ ann a b := fun z hz => ⟨haa.trans_lt hz.1, hz.2⟩
  set S := strip (Real.log a) (Real.log b) with hS
  set S₀ := strip (Real.log a₀) (Real.log b) with hS₀
  have hSS : S₀ ⊆ S := fun u hu => ⟨(Real.log_le_log ha haa).trans_lt hu.1, hu.2⟩
  have hpre : IsPreconnected S := (convex_strip _ _).isPreconnected
  have hpre₀ : IsPreconnected S₀ := (convex_strip _ _).isPreconnected
  have hlog : Real.log a₀ < Real.log b := Real.log_lt_log ha0 hab
  obtain ⟨u₁, hu₁⟩ : S₀.Nonempty := ⟨((Real.log a₀ + Real.log b) / 2 : ℝ), by
    constructor <;> simp only [Complex.ofReal_re] <;> linarith⟩
  have hsc : IsSimplyConnected S := by
    have : ContractibleSpace S := (convex_strip _ _).contractibleSpace ⟨u₁, hSS hu₁⟩
    exact (inferInstance : SimplyConnectedSpace S)
  have hm : MapsTo Complex.exp S (ann a b) := fun u hu => (exp_mem_ann ha hb).2 hu
  have hm₀ : MapsTo Complex.exp S₀ (ann a₀ b) := fun u hu => (exp_mem_ann ha0 hb).2 hu
  obtain ⟨g, hg, hgq⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc (isOpen_strip _ _)
    (g := fun u => q (Complex.exp u)) (hq.continuousOn.comp Complex.continuous_exp.continuousOn hm)
    (by rintro ⟨u, hu, h0⟩; exact hq0 _ (hm hu) h0)
  -- the constant
  have hκc : ContinuousOn (fun u => g u - L (Complex.exp u)) S₀ :=
    (hg.mono hSS).sub (hL.comp Complex.continuous_exp.continuousOn hm₀)
  have hκ1 : ∀ u ∈ S₀, Complex.exp (g u - L (Complex.exp u)) = 1 := fun u hu => by
    have h1 : Complex.exp (g u) = q (Complex.exp u) := hgq (hSS hu)
    rw [Complex.exp_sub, h1, h _ (hm₀ hu), div_self (hq0 _ (hm (hSS hu)))]
  set κ := g u₁ - L (Complex.exp u₁) with hκ
  have hκ0 : Complex.exp κ = 1 := hκ1 u₁ hu₁
  set g' : ℂ → ℂ := fun u => g u - κ with hg'
  have hg'c : ContinuousOn g' S := hg.sub continuousOn_const
  have hg'q : ∀ u ∈ S, Complex.exp (g' u) = q (Complex.exp u) := fun u hu => by
    have h1 : Complex.exp (g u) = q (Complex.exp u) := hgq hu
    rw [hg', Complex.exp_sub, hκ0, div_one, h1]
  have hg'L : ∀ u ∈ S₀, g' u = L (Complex.exp u) := fun u hu => by
    have h1 : g u - L (Complex.exp u) = κ := eq_of_exp_eq_one hpre₀ hκc hκ1 hu hu₁
    simp only [hg', ← h1]; ring
  -- the period
  set τ : ℂ := 2 * π * Complex.I with hτ
  have hτre : τ.re = 0 := by simp [hτ]
  have hT : ∀ u ∈ S, u + τ ∈ S := fun u hu => by
    simpa only [hS, strip, mem_ofPred_eq, Complex.add_re, hτre, add_zero] using hu
  have hT₀ : ∀ u ∈ S₀, u + τ ∈ S₀ := fun u hu => by
    simpa only [hS₀, strip, mem_ofPred_eq, Complex.add_re, hτre, add_zero] using hu
  have hexpT : ∀ u, Complex.exp (u + τ) = Complex.exp u := Complex.exp_periodic
  have hper : ∀ u ∈ S, g' (u + τ) = g' u := fun u hu => by
    have h1 : ContinuousOn (fun u => g' (u + τ) - g' u) S :=
      (hg'c.comp (continuous_id.add continuous_const).continuousOn hT).sub hg'c
    have h2 : ∀ u ∈ S, Complex.exp (g' (u + τ) - g' u) = 1 := fun u hu => by
      rw [Complex.exp_sub, hg'q _ (hT u hu), hg'q u hu, hexpT, div_self (hq0 _ (hm hu))]
    have h3 : g' (u + τ) - g' u = g' (u₁ + τ) - g' u₁ := eq_of_exp_eq_one hpre h1 h2 hu (hSS hu₁)
    rw [hg'L _ (hT₀ _ hu₁), hg'L _ hu₁, hexpT, sub_self] at h3
    exact sub_eq_zero.1 h3
  have hTn : ∀ (n : ℕ), ∀ u ∈ S, u + n * τ ∈ S ∧ g' (u + n * τ) = g' u := fun n => by
    induction n with
    | zero => intro u hu; simpa using hu
    | succ n ih =>
      intro u hu
      obtain ⟨h1, h2⟩ := ih u hu
      have e : u + ((n + 1 : ℕ) : ℂ) * τ = u + n * τ + τ := by push_cast; ring
      rw [e]; exact ⟨hT _ h1, (hper _ h1).trans h2⟩
  have hinv : ∀ u ∈ S, ∀ v ∈ S, Complex.exp u = Complex.exp v → g' u = g' v := fun u hu v hv he => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [hn]; simpa using (hTn k v hv).2
    · have : v = u + k * τ := by rw [hn]; push_cast; ring
      rw [this]; exact (hTn k u hu).2.symm
  have hlogm : ∀ z ∈ ann a b, Complex.log z ∈ S ∧ Complex.exp (Complex.log z) = z := fun z hz => by
    have h0 : z ≠ 0 := norm_pos_iff.1 (ha.trans hz.1)
    have h1 := Complex.exp_log h0
    exact ⟨(exp_mem_ann ha hb).1 (h1.symm ▸ hz), h1⟩
  refine ⟨fun z => g' (Complex.log z), fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · refine (differentiableAt_of_exp ?_ ((hq z hz).differentiableAt ((isOpen_ann a b).mem_nhds hz)) ?_).differentiableWithinAt
    · obtain ⟨h1, h2⟩ := hlogm z hz
      have h0 : z ≠ 0 := norm_pos_iff.1 (ha.trans hz.1)
      -- a branch near `z`
      have h3 : ContinuousAt (fun y => Complex.log z + Complex.log (y / z)) z := by
        refine continuousAt_const.add (ContinuousAt.clog (continuousAt_id.div_const z) ?_)
        simp only [div_self h0]; exact Complex.one_mem_slitPlane
      have h4 : Complex.log z + Complex.log (z / z) = Complex.log z := by simp [div_self h0]
      have h5 : ContinuousAt g' (Complex.log z + Complex.log (z / z)) := by
        rw [h4]; exact hg'c.continuousAt ((isOpen_strip _ _).mem_nhds h1)
      have h6 : ∀ᶠ y in 𝓝 z, Complex.log z + Complex.log (y / z) ∈ S :=
        h3.eventually_mem (by rw [h4]; exact (isOpen_strip _ _).mem_nhds h1)
      refine (ContinuousAt.comp (g := g') (f := fun y => Complex.log z + Complex.log (y / z)) h5 h3).congr ?_
      filter_upwards [h6, (isOpen_ann a b).mem_nhds hz] with y h7 h8
      refine hinv _ h7 _ (hlogm y h8).1 ?_
      have hy0 : y ≠ 0 := norm_pos_iff.1 (ha.trans h8.1)
      rw [(hlogm y h8).2, Complex.exp_add, h2, Complex.exp_log (div_ne_zero hy0 h0)]
      field_simp
    · filter_upwards [(isOpen_ann a b).mem_nhds hz] with y hy
      rw [hg'q _ (hlogm y hy).1, (hlogm y hy).2]
  · change Complex.exp (g' _) = _
    rw [hg'q _ (hlogm z hz).1, (hlogm z hz).2]
  · have h1 := (hlogm z (hsub hz)).2
    have h2 : Complex.log z ∈ S₀ := (exp_mem_ann ha0 hb).1 (h1.symm ▸ hz)
    change g' _ = _
    rw [hg'L _ h2, h1]

/-! ## 2. Integrals over circles -/

/-- `e(θ) = e^{2πiθ}`. -/
private def ee (θ : ℝ) : ℂ := Complex.exp (2 * π * θ * Complex.I)

private lemma ee_periodic : Function.Periodic ee 1 := fun θ => by
  unfold ee
  rw [show (2 * π * ((θ + 1 : ℝ) : ℂ) * Complex.I) = 2 * π * θ * Complex.I + 2 * π * Complex.I by
    push_cast; ring]
  exact Complex.exp_periodic _

private lemma norm_ee (θ : ℝ) : ‖ee θ‖ = 1 := by
  unfold ee
  rw [show (2 * π * (θ : ℂ) * Complex.I) = ((2 * π * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma ee_ne (θ : ℝ) : ee θ ≠ 0 := Complex.exp_ne_zero _

private lemma contDiff_ee : ContDiff ℝ ∞ ee :=
  Complex.contDiff_exp.comp ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const)

private lemma circle01 (ρ : ℝ) (f : ℂ → ℂ) : (∮ ξ in C(0, ρ), f ξ) =
    2 * π * Complex.I * ∫ θ in (0 : ℝ)..1, (ρ * ee θ) * f (ρ * ee θ) := by
  have h1 : ∀ θ : ℝ, circleMap 0 ρ (2 * π * θ) = ρ * ee θ := fun θ => by
    simp only [circleMap, ee, zero_add]; push_cast; rfl
  have h2 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun θ => deriv (circleMap 0 ρ) θ • f (circleMap 0 ρ θ)) (c := 2 * π) (by positivity)
  rw [mul_zero, mul_one] at h2
  rw [circleIntegral]
  have h3 : (∫ θ in (0 : ℝ)..2 * π, deriv (circleMap 0 ρ) θ • f (circleMap 0 ρ θ)) =
      (2 * π : ℝ) • ∫ θ in (0 : ℝ)..1, deriv (circleMap 0 ρ) (2 * π * θ) • f (circleMap 0 ρ (2 * π * θ)) := by
    rw [h2, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  rw [h3, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [deriv_circleMap, h1, smul_eq_mul, Complex.real_smul]
  push_cast; ring

/-- **The inversion `ξ ↦ c'/ξ`** of circles: `∮_{|ξ| = r} g(c'/ξ) dξ/ξ = ∮_{|η| = ρ} g(η) dη/η` for `rρ = |c'|`. -/
theorem circleIntegral_inversion {c' : ℂ} {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hc : ‖c'‖ = r * ρ) (g : ℂ → ℂ) :
    (∮ ξ in C(0, r), ξ⁻¹ * g (c' / ξ)) = ∮ η in C(0, ρ), η⁻¹ * g η := by
  rw [circle01, circle01]
  congr 1
  have h1 : ∀ s : ℝ, 0 < s → ∀ θ (w : ℂ), (s * ee θ) * ((s * ee θ)⁻¹ * w) = w := fun s hs θ w => by
    rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (by exact_mod_cast hs.ne') (ee_ne θ)), one_mul]
  simp only [h1 r hr, h1 ρ hρ]
  set φ : ℝ := Complex.arg c' / (2 * π) with hφ
  have h2 : ∀ θ : ℝ, c' / (r * ee θ) = ρ * ee (φ - θ) := fun θ => by
    have h3 : c' = (r * ρ : ℝ) * ee φ := by
      rw [← hc]
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I c']
      congr 2
      rw [hφ]; push_cast
      field_simp
    have h4 : ee φ = ee (φ - θ) * ee θ := by
      simp only [ee, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [div_eq_iff (mul_ne_zero (by exact_mod_cast hr.ne') (ee_ne θ))]
    calc c' = (r * ρ : ℝ) * ee φ := h3
      _ = _ := by rw [h4]; push_cast; ring
  simp only [h2]
  have hp : Function.Periodic (fun θ : ℝ => g (ρ * ee θ)) 1 := fun θ => by
    simp only [ee_periodic θ]
  rw [intervalIntegral.integral_comp_sub_left (fun θ => g (ρ * ee θ)) φ]
  have := hp.intervalIntegral_add_eq (φ - 1) 0
  simpa using this

lemma circleIntegral_sub_inv_out {r : ℝ} (hr : 0 ≤ r) {w : ℂ} (h1 : r < ‖w‖) :
    (∮ z in C(0, r), (z - w)⁻¹) = 0 := by
  have hz : ∀ z ∈ closedBall (0 : ℂ) r, z - w ≠ 0 := fun z hz h0 => by
    rw [mem_closedBall_zero_iff] at hz; rw [sub_eq_zero.1 h0] at hz; linarith
  refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr countable_empty
    ((continuousOn_id.sub continuousOn_const).inv₀ hz) ?_
  rintro z ⟨h1, -⟩
  exact (differentiableAt_id.sub_const w).inv (hz z (ball_subset_closedBall h1))

/-- **The Cauchy formula on an annulus.** -/
theorem cauchy_annulus {H : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hH : ∀ z, r ≤ ‖z‖ → ‖z‖ ≤ R → DifferentiableAt ℂ H z) {w : ℂ} (h1 : r < ‖w‖) (h2 : ‖w‖ < R) :
    2 * π * Complex.I * H w = (∮ z in C(0, R), (z - w)⁻¹ * H z) - ∮ z in C(0, r), (z - w)⁻¹ * H z := by
  have hR : 0 < R := hr.trans hrR
  have hmem : ∀ z ∈ closedBall (0 : ℂ) R \ ball 0 r, DifferentiableAt ℂ H z := fun z hz =>
    hH z (not_lt.1 fun h => hz.2 (mem_ball_zero_iff.2 h)) (mem_closedBall_zero_iff.1 hz.1)
  have hs : ∀ s : ℝ, r ≤ s → s ≤ R → sphere (0 : ℂ) s ⊆ closedBall 0 R \ ball 0 r := fun s a b z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨mem_closedBall_zero_iff.2 (hz.trans_le b), fun h => by
      have := mem_ball_zero_iff.1 h; linarith⟩
  have hw : ∀ s : ℝ, s ≠ ‖w‖ → ∀ z ∈ sphere (0 : ℂ) s, z ≠ w := fun s a z hz h0 => by
    rw [mem_sphere_zero_iff_norm, h0] at hz; exact a hz.symm
  have hI : (∮ z in C(0, R), dslope H w z) = ∮ z in C(0, r), dslope H w z := by
    refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hrR.le
      (countable_singleton w) ?_ ?_
    · have hopen : IsOpen (ball (0 : ℂ) R \ closedBall 0 r) := isOpen_ball.sdiff isClosed_closedBall
      refine (continuousOn_dslope ?_).2 ⟨fun z hz => (hmem z hz).continuousAt.continuousWithinAt, hH w h1.le h2.le⟩
      refine mem_of_superset (hopen.mem_nhds ⟨mem_ball_zero_iff.2 h2, fun h => ?_⟩)
        (sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall)
      have := mem_closedBall_zero_iff.1 h; linarith
    · rintro z ⟨hz, hzw⟩
      exact (differentiableAt_dslope_of_ne hzw).2
        (hmem z ⟨ball_subset_closedBall hz.1, fun h => hz.2 (ball_subset_closedBall h)⟩)
  have hc : ∀ s : ℝ, r ≤ s → s ≤ R → s ≠ ‖w‖ → 0 ≤ s → (∮ z in C(0, s), dslope H w z) =
      (∮ z in C(0, s), (z - w)⁻¹ * H z) - (∮ z in C(0, s), (z - w)⁻¹) * H w := fun s a b hsw hs0 => by
    have c1 : ContinuousOn (fun z : ℂ => (z - w)⁻¹) (sphere 0 s) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => sub_ne_zero.2 (hw s hsw z hz)
    have c2 : ContinuousOn H (sphere 0 s) := fun z hz =>
      (hmem z (hs s a b hz)).continuousAt.continuousWithinAt
    have e : ∀ z ∈ sphere (0 : ℂ) s, dslope H w z = (z - w)⁻¹ * H z - H w * (z - w)⁻¹ := fun z hz => by
      rw [dslope_of_ne H (hw s hsw z hz), slope_def_field, div_eq_inv_mul]; ring
    have i1 : CircleIntegrable (fun z => (z - w)⁻¹ * H z) 0 s := (c1.mul c2).circleIntegrable hs0
    have i2 : CircleIntegrable (fun z => H w * (z - w)⁻¹) 0 s :=
      (continuousOn_const.mul c1).circleIntegrable hs0
    rw [circleIntegral.integral_congr hs0 e, circleIntegral.integral_sub i1 i2,
      circleIntegral.integral_const_mul, mul_comm (H w)]
  have v1 : (∮ z in C(0, R), (z - w)⁻¹) = 2 * π * Complex.I :=
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.2 h2)
  have v3 : (∮ z in C(0, r), (z - w)⁻¹) = 0 := circleIntegral_sub_inv_out hr.le h1
  rw [hc R hrR.le le_rfl h2.ne' hR.le, hc r le_rfl hrR.le h1.ne hr.le, v1, v3, zero_mul, sub_zero] at hI
  linear_combination -hI

/-! ## 3. The splitting -/

/-- **The Cauchy integral** `(2πi)⁻¹ ∮_{|ξ| = ρ} L(ξ) / (ξ - z) dξ`. -/
def cauchyC (ρ : ℝ) (L : ℂ → ℂ) (z : ℂ) : ℂ := (2 * π * Complex.I)⁻¹ * ∮ ξ in C(0, ρ), (ξ - z)⁻¹ * L ξ

lemma circleIntegral_eq_cauchyC (ρ : ℝ) (L : ℂ → ℂ) (z : ℂ) :
    (∮ ξ in C(0, ρ), (ξ - z)⁻¹ * L ξ) = 2 * π * Complex.I * cauchyC ρ L z := by
  rw [cauchyC, ← mul_assoc, mul_inv_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

/-- The case `c' = 0`: a function without zeros on the disc is the exponential of the Cauchy integral. -/
theorem laurent_split_zero {ρ₀ ρ ρ₁ : ℝ} (h0 : 0 < ρ₀) (h1 : ρ₀ < ρ) (h2 : ρ < ρ₁) {q L : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q (ball 0 ρ₁)) (hq0 : ∀ z ∈ ball (0 : ℂ) ρ₁, q z ≠ 0)
    (hL : ContinuousOn L (ann ρ₀ ρ₁)) (h : ∀ z ∈ ann ρ₀ ρ₁, Complex.exp (L z) = q z) {z : ℂ} (hz : ‖z‖ < ρ) :
    q z = Complex.exp (cauchyC ρ L z) := by
  have hρ : 0 < ρ := h0.trans h1
  obtain ⟨g, hd, hgq⟩ := exists_log_ball (hρ.trans h2) hq hq0
  have hg : ContinuousOn g (ball 0 ρ₁) := hd.continuousOn
  obtain ⟨l, hl, hle, hlL⟩ := exists_log_annulus h0 le_rfl (h1.trans h2)
    (hq.mono fun y hy => mem_ball_zero_iff.2 hy.2) (fun y hy => hq0 y (mem_ball_zero_iff.2 hy.2)) hL h
  have hmem : ((ρ : ℝ) : ℂ) ∈ ann ρ₀ ρ₁ := by
    simp only [ann, mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]; exact ⟨h1, h2⟩
  have hpre : IsPreconnected (ann ρ₀ ρ₁) := isPreconnected_ann h0 (h1.trans h2)
  have hsub : ann ρ₀ ρ₁ ⊆ ball 0 ρ₁ := fun y hy => mem_ball_zero_iff.2 hy.2
  set κ := g ρ - L ρ with hκ
  have hκe : ∀ y ∈ ann ρ₀ ρ₁, Complex.exp (g y - L y) = 1 := fun y hy => by
    have h3 : Complex.exp (g y) = q y := hgq _ (hsub hy)
    rw [Complex.exp_sub, h3, h y hy, div_self (hq0 y (hsub hy))]
  have hκ1 : ∀ y ∈ ann ρ₀ ρ₁, L y = g y - κ := fun y hy => by
    have : g y - L y = κ := eq_of_exp_eq_one hpre ((hg.mono hsub).sub hL) hκe hy hmem
    linear_combination -this
  have hd' : DiffContOnCl ℂ (fun y => g y - κ) (ball 0 ρ) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hρ.ne']
    exact (hd.mono (closedBall_subset_ball h2)).sub_const κ
  have key := hd'.circleIntegral_sub_inv_smul (mem_ball_zero_iff.2 hz)
  have e : cauchyC ρ L z = g z - κ := by
    have e1 : (∮ ξ in C(0, ρ), (ξ - z)⁻¹ * L ξ) = ∮ ξ in C(0, ρ), (ξ - z)⁻¹ • (g ξ - κ) :=
      circleIntegral.integral_congr hρ.le fun ξ hξ => by
        rw [mem_sphere_zero_iff_norm] at hξ
        simp only [smul_eq_mul]
        rw [hκ1 ξ ⟨by rw [hξ]; exact h1, by rw [hξ]; exact h2⟩]
    rw [cauchyC, e1, key, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]
  have h3 : Complex.exp (g z) = q z := hgq _ (mem_ball_zero_iff.2 (hz.trans h2))
  rw [e, Complex.exp_sub, h3, show Complex.exp κ = 1 from hκe _ hmem, div_one]

/-- **The Laurent splitting.**  Let `q` be holomorphic without zeros on the annulus
`{|c'|/ρ₁ < |z| < ρ₁}`, `exp L₊ = q` near `|z| = ρ`, and `q(c'/ζ) exp(L₋(ζ)) = K` near `|ζ| = ρ`.  Then
`q(z) = exp(C₊(z) - C₋(c'/z) + C₋(0))` for `|c'|/ρ < |z| < ρ`, and `K = exp(C₊(0) + C₋(0))`. -/
theorem laurent_split {ρ₀ ρ ρ₁ : ℝ} (h0 : 0 < ρ₀) (h1 : ρ₀ < ρ) (h2 : ρ < ρ₁) {c' : ℂ} (hc : c' ≠ 0)
    (hcρ : ‖c'‖ < ρ₀ * ρ₀) {q Lp Lm : ℂ → ℂ} {K : ℂ} (hq : DifferentiableOn ℂ q (ann (‖c'‖ / ρ₁) ρ₁))
    (hq0 : ∀ z ∈ ann (‖c'‖ / ρ₁) ρ₁, q z ≠ 0) (hLp : ContinuousOn Lp (ann ρ₀ ρ₁))
    (hLm : ContinuousOn Lm (ann ρ₀ ρ₁)) (hp : ∀ z ∈ ann ρ₀ ρ₁, Complex.exp (Lp z) = q z)
    (hm : ∀ ζ ∈ ann ρ₀ ρ₁, q (c' / ζ) * Complex.exp (Lm ζ) = K) :
    K = Complex.exp (cauchyC ρ Lp 0 + cauchyC ρ Lm 0) ∧ ∀ z ∈ ann (‖c'‖ / ρ) ρ,
      q z = Complex.exp (cauchyC ρ Lp z - cauchyC ρ Lm (c' / z) + cauchyC ρ Lm 0) := by
  have hcn : 0 < ‖c'‖ := norm_pos_iff.2 hc
  have hρ : 0 < ρ := h0.trans h1
  have hρ₁ : 0 < ρ₁ := hρ.trans h2
  set r := ‖c'‖ / ρ with hr
  have hr0 : 0 < r := div_pos hcn hρ
  have hrρ : r < ρ₀ := by rw [hr, div_lt_iff₀ hρ]; nlinarith
  have hrc : ‖c'‖ = r * ρ := by rw [hr, div_mul_cancel₀ _ hρ.ne']
  have ha : 0 < ‖c'‖ / ρ₁ := div_pos hcn hρ₁
  have har : ‖c'‖ / ρ₁ < r := div_lt_div_of_pos_left hcn hρ h2
  obtain ⟨l, hl, hle, hlL⟩ := exists_log_annulus ha (har.trans hrρ).le (h1.trans h2) hq hq0 hLp hp
  have hpre : IsPreconnected (ann ρ₀ ρ₁) := isPreconnected_ann h0 (h1.trans h2)
  have hmem : ((ρ : ℝ) : ℂ) ∈ ann ρ₀ ρ₁ := by
    simp only [ann, mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]; exact ⟨h1, h2⟩
  have hinv : ∀ ζ ∈ ann ρ₀ ρ₁, c' / ζ ∈ ann (‖c'‖ / ρ₁) ρ₁ := fun ζ hζ => by
    have hζ0 : 0 < ‖ζ‖ := h0.trans hζ.1
    simp only [ann, mem_ofPred_eq, norm_div]
    refine ⟨div_lt_div_of_pos_left hcn hζ0 hζ.2, ?_⟩
    rw [div_lt_iff₀ hζ0]
    have := hζ.1
    nlinarith
  -- the logarithm near the inner circle
  have hinvc : ContinuousOn (fun ζ => l (c' / ζ)) (ann ρ₀ ρ₁) := hl.continuousOn.comp
    (continuousOn_const.div continuousOn_id fun ζ hζ => norm_pos_iff.1 (h0.trans hζ.1)) hinv
  set κ := l (c' / ρ) + Lm ρ with hκ
  have hK0 : ∀ ζ ∈ ann ρ₀ ρ₁, Complex.exp (l (c' / ζ) + Lm ζ) = K := fun ζ hζ => by
    rw [Complex.exp_add, hle _ (hinv ζ hζ), hm ζ hζ]
  have hKκ : K = Complex.exp κ := (hK0 _ hmem).symm
  have hκ1 : ∀ ζ ∈ ann ρ₀ ρ₁, l (c' / ζ) = κ - Lm ζ := fun ζ hζ => by
    have h3 : l (c' / ζ) + Lm ζ - κ = l (c' / ρ) + Lm ρ - κ :=
      eq_of_exp_eq_one (f := fun ζ => l (c' / ζ) + Lm ζ - κ) hpre
        ((hinvc.add hLm).sub continuousOn_const) (fun ζ hζ => by
        rw [Complex.exp_sub, hK0 ζ hζ, hKκ, div_self (Complex.exp_ne_zero _)]) hζ hmem
    rw [← hκ, sub_self] at h3
    linear_combination h3
  have hdiff : ∀ z, r ≤ ‖z‖ → ‖z‖ ≤ ρ → DifferentiableAt ℂ l z := fun z a b =>
    (hl z ⟨har.trans_le a, b.trans_lt h2⟩).differentiableAt
      ((isOpen_ann _ _).mem_nhds ⟨har.trans_le a, b.trans_lt h2⟩)
  have hsρ : ∀ ξ ∈ sphere (0 : ℂ) ρ, ξ ∈ ann ρ₀ ρ₁ := fun ξ hξ => by
    rw [mem_sphere_zero_iff_norm] at hξ
    exact ⟨by rw [hξ]; exact h1, by rw [hξ]; exact h2⟩
  have hsr : ∀ ξ ∈ sphere (0 : ℂ) r, ξ ≠ 0 ∧ c' / ξ ∈ ann ρ₀ ρ₁ ∧ l ξ = κ - Lm (c' / ξ) := fun ξ hξ => by
    rw [mem_sphere_zero_iff_norm] at hξ
    have hξ0 : ξ ≠ 0 := norm_pos_iff.1 (by rw [hξ]; exact hr0)
    have h3 : c' / ξ ∈ ann ρ₀ ρ₁ := by
      have : ‖c' / ξ‖ = ρ := by rw [norm_div, hξ, hrc, mul_div_cancel_left₀ _ hr0.ne']
      exact ⟨by rw [this]; exact h1, by rw [this]; exact h2⟩
    refine ⟨hξ0, h3, ?_⟩
    rw [← hκ1 _ h3, div_div_cancel₀ hc]
  have hI := Complex.two_pi_I_ne_zero
  have cLm : ContinuousOn Lm (sphere 0 ρ) := hLm.mono hsρ
  have ci : ContinuousOn (fun ξ : ℂ => ξ⁻¹) (sphere 0 ρ) := continuousOn_inv₀.mono fun ξ hξ =>
    norm_pos_iff.1 (h0.trans (hsρ ξ hξ).1)
  -- the zeroth coefficients
  have hz0 : ∀ L : ℂ → ℂ, (∮ ξ in C(0, ρ), ξ⁻¹ * L ξ) = 2 * π * Complex.I * cauchyC ρ L 0 := fun L => by
    simp only [cauchyC, sub_zero, ← mul_assoc, mul_inv_cancel₀ hI, one_mul]
  have hκ2 : κ = cauchyC ρ Lp 0 + cauchyC ρ Lm 0 := by
    have e1 : (∮ ξ in C(0, ρ), ξ⁻¹ * l ξ) = ∮ ξ in C(0, r), ξ⁻¹ * l ξ := by
      refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr0 (hrρ.le.trans h1.le)
        countable_empty ?_ ?_
      · intro z hz
        have a1 : r ≤ ‖z‖ := not_lt.1 fun h => hz.2 (mem_ball_zero_iff.2 h)
        have a2 := mem_closedBall_zero_iff.1 hz.1
        exact ((differentiableAt_inv (norm_pos_iff.1 (hr0.trans_le a1))).mul
          (hdiff z a1 a2)).continuousAt.continuousWithinAt
      · rintro z ⟨hz, -⟩
        have a1 : r < ‖z‖ := not_le.1 fun h => hz.2 (mem_closedBall_zero_iff.2 h)
        have a2 := mem_ball_zero_iff.1 hz.1
        exact (differentiableAt_inv (norm_pos_iff.1 (hr0.trans a1))).mul (hdiff z a1.le a2.le)
    have e2 : (∮ ξ in C(0, ρ), ξ⁻¹ * l ξ) = 2 * π * Complex.I * cauchyC ρ Lp 0 := by
      rw [← hz0]
      exact circleIntegral.integral_congr hρ.le fun ξ hξ => by simp only [hlL (hsρ ξ hξ)]
    have e3 : (∮ ξ in C(0, r), ξ⁻¹ * l ξ) = 2 * π * Complex.I * (κ - cauchyC ρ Lm 0) := by
      have e4 : (∮ ξ in C(0, r), ξ⁻¹ * l ξ) = ∮ ξ in C(0, r), ξ⁻¹ * (fun η => κ - Lm η) (c' / ξ) :=
        circleIntegral.integral_congr hr0.le fun ξ hξ => by simp only [(hsr ξ hξ).2.2]
      rw [e4]
      refine (circleIntegral_inversion hr0 hρ hrc fun η => κ - Lm η).trans ?_
      have i1 : CircleIntegrable (fun η : ℂ => κ * η⁻¹) 0 ρ := (continuousOn_const.mul ci).circleIntegrable hρ.le
      have i2 : CircleIntegrable (fun η : ℂ => η⁻¹ * Lm η) 0 ρ := (ci.mul cLm).circleIntegrable hρ.le
      have e5 : (∮ η in C(0, ρ), η⁻¹ * (κ - Lm η)) = ∮ η in C(0, ρ), (κ * η⁻¹ - η⁻¹ * Lm η) :=
        circleIntegral.integral_congr hρ.le fun ξ hξ => by ring
      have e6 : (∮ η in C(0, ρ), (η : ℂ)⁻¹) = 2 * π * Complex.I := by
        simpa using circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hρ : (0 : ℂ) ∈ ball 0 ρ)
      rw [e5, circleIntegral.integral_sub i1 i2, circleIntegral.integral_const_mul, e6, hz0]; ring
    have e7 := e2.symm.trans (e1.trans e3)
    have := mul_left_cancel₀ hI e7
    linear_combination -this
  refine ⟨by rw [hKκ, hκ2], fun z hz => ?_⟩
  have hz' : z ∈ ann (‖c'‖ / ρ₁) ρ₁ := ⟨har.trans hz.1, hz.2.trans h2⟩
  have hz1 : z ≠ 0 := norm_pos_iff.1 (hr0.trans hz.1)
  rw [← hle z hz']
  congr 1
  have key := cauchy_annulus hr0 (hrρ.trans h1) hdiff hz.1 hz.2
  have e1 : (∮ ξ in C(0, ρ), (ξ - z)⁻¹ * l ξ) = 2 * π * Complex.I * cauchyC ρ Lp z := by
    rw [cauchyC, ← mul_assoc, mul_inv_cancel₀ hI, one_mul]
    exact circleIntegral.integral_congr hρ.le fun ξ hξ => by simp only [hlL (hsρ ξ hξ)]
  set ζ := c' / z with hζ
  have hζρ : ‖ζ‖ < ρ := by
    rw [hζ, norm_div, div_lt_iff₀ (hr0.trans hz.1)]
    have h3 := hz.1; rw [hrc]; nlinarith
  have hne : ∀ η ∈ sphere (0 : ℂ) ρ, η - ζ ≠ 0 := fun η hη h3 => by
    rw [mem_sphere_zero_iff_norm] at hη; rw [sub_eq_zero.1 h3] at hη; linarith
  have e2 : (∮ ξ in C(0, r), (ξ - z)⁻¹ * l ξ) = 2 * π * Complex.I * (cauchyC ρ Lm ζ - cauchyC ρ Lm 0) := by
    have e3 : (∮ ξ in C(0, r), (ξ - z)⁻¹ * l ξ) =
        ∮ ξ in C(0, r), (κ * (ξ - z)⁻¹ - ξ⁻¹ * (fun η => ζ / (ζ - η) * Lm η) (c' / ξ)) := by
      refine circleIntegral.integral_congr hr0.le fun ξ hξ => ?_
      obtain ⟨a1, a2, a3⟩ := hsr ξ hξ
      have a4 : ξ - z ≠ 0 := fun h3 => by
        rw [mem_sphere_zero_iff_norm] at hξ
        have := hz.1; rw [← sub_eq_zero.1 h3, hξ] at this; exact lt_irrefl _ this
      have a5 : ζ / (ζ - c' / ξ) = ξ / (ξ - z) := by
        rw [hζ]
        have : c' / z - c' / ξ = c' * (ξ - z) / (z * ξ) := by field_simp
        rw [this]; field_simp
      simp only [a3, a5]; field_simp
    have a4 : ∀ ξ ∈ sphere (0 : ℂ) r, ξ - z ≠ 0 := fun ξ hξ h3 => by
      rw [mem_sphere_zero_iff_norm] at hξ
      have := hz.1; rw [← sub_eq_zero.1 h3, hξ] at this; exact lt_irrefl _ this
    have i1 : CircleIntegrable (fun ξ : ℂ => κ * (ξ - z)⁻¹) 0 r :=
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ a4)).circleIntegrable hr0.le
    have i2 : CircleIntegrable (fun ξ : ℂ => ξ⁻¹ * (fun η => ζ / (ζ - η) * Lm η) (c' / ξ)) 0 r := by
      have b1 : ContinuousOn (fun ξ : ℂ => c' / ξ) (sphere 0 r) :=
        continuousOn_const.div continuousOn_id fun ξ hξ => (hsr ξ hξ).1
      have b2 : MapsTo (fun ξ : ℂ => c' / ξ) (sphere 0 r) (sphere 0 ρ) := fun ξ hξ => by
        rw [mem_sphere_zero_iff_norm] at hξ ⊢
        rw [norm_div, hξ, hrc, mul_div_cancel_left₀ _ hr0.ne']
      have b3 : ContinuousOn (fun η => ζ / (ζ - η) * Lm η) (sphere 0 ρ) :=
        (continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun η hη h3 =>
          hne η hη (by rw [← neg_sub, show ζ - η = 0 from h3, neg_zero])).mul cLm
      exact ((continuousOn_inv₀.mono fun ξ hξ => (hsr ξ hξ).1).mul (b3.comp b1 b2)).circleIntegrable hr0.le
    have e5 := circleIntegral_inversion hr0 hρ hrc fun η => ζ / (ζ - η) * Lm η
    rw [e3, circleIntegral.integral_sub i1 i2, circleIntegral.integral_const_mul,
      circleIntegral_sub_inv_out hr0.le hz.1]
    refine (congrArg (κ * 0 - ·) e5).trans ?_
    have e4 : (∮ η in C(0, ρ), η⁻¹ * (ζ / (ζ - η) * Lm η)) =
        ∮ η in C(0, ρ), (η⁻¹ * Lm η - (η - ζ)⁻¹ * Lm η) := by
      refine circleIntegral.integral_congr hρ.le fun η hη => ?_
      have b1 := hne η hη
      have b2 : ζ - η ≠ 0 := fun h3 => b1 (by rw [← neg_sub, h3, neg_zero])
      have b3 : η ≠ 0 := norm_pos_iff.1 (h0.trans (hsρ η hη).1)
      have : ζ / (ζ - η) = - (ζ / (η - ζ)) := by rw [← neg_sub η ζ, div_neg]
      simp only [this]
      field_simp; ring
    have i3 : CircleIntegrable (fun η : ℂ => η⁻¹ * Lm η) 0 ρ := (ci.mul cLm).circleIntegrable hρ.le
    have i4 : CircleIntegrable (fun η : ℂ => (η - ζ)⁻¹ * Lm η) 0 ρ :=
      (((continuousOn_id.sub continuousOn_const).inv₀ hne).mul cLm).circleIntegrable hρ.le
    simp only [e4]
    rw [circleIntegral.integral_sub i3 i4, hz0, circleIntegral_eq_cauchyC]; ring
  rw [e1, e2, ← mul_sub] at key
  have := mul_left_cancel₀ hI key
  rw [this]; ring

/-! ## 4. The dependence on parameters -/

section Parameters

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

lemma cauchyC_eq_integral (ρ : ℝ) (L : ℂ → ℂ) (z : ℂ) :
    cauchyC ρ L z = ∫ θ in (0 : ℝ)..1, (ρ * ee θ) * ((ρ * ee θ - z)⁻¹ * L (ρ * ee θ)) := by
  rw [cauchyC, circle01, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

/-- **The Cauchy integral depends smoothly on the parameters and on `z`**, `|z| < ρ`, if `L` is a smooth function
near the circle `{w₀} × {|ξ| = ρ}`. -/
theorem contDiffAt_cauchyC {ρ : ℝ} {L : P × ℂ → ℂ} {Ω : Set (P × ℂ)} (hΩ : IsOpen Ω)
    (hL : ContDiffOn ℝ ∞ L Ω) {w₀ : P} (hw : ∀ ξ ∈ sphere (0 : ℂ) ρ, (w₀, ξ) ∈ Ω) {z₀ : ℂ} (hz : ‖z₀‖ < ρ) :
    ContDiffAt ℝ ∞ (fun p : P × ℂ => cauchyC ρ (fun ξ => L (p.1, ξ)) p.2) (w₀, z₀) := by
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt hz
  set I : (P × ℂ) → ℝ → ℂ := fun p θ => (ρ * ee θ) * ((ρ * ee θ - p.2)⁻¹ * L (p.1, ρ * ee θ)) with hI
  have hnorm : ∀ θ, ‖(ρ : ℂ) * ee θ‖ = ρ := fun θ => by
    rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  -- the set where the integrand is smooth
  let O : Set ((P × ℂ) × ℝ) := {x | (x.1.1, (ρ : ℂ) * ee x.2) ∈ Ω ∧ (ρ : ℂ) * ee x.2 - x.1.2 ≠ 0}
  have ce : Continuous fun x : (P × ℂ) × ℝ => (ρ : ℂ) * ee x.2 :=
    continuous_const.mul (contDiff_ee.continuous.comp continuous_snd)
  have hO : IsOpen O := (hΩ.preimage ((continuous_fst.comp continuous_fst).prodMk ce)).inter
    (isOpen_ne.preimage (ce.sub (continuous_snd.comp continuous_fst)))
  have hOs : ∀ x ∈ O, ContDiffAt ℝ ∞ (Function.uncurry I) x := fun x hx => by
    have c1 : ContDiffAt ℝ ∞ (fun x : (P × ℂ) × ℝ => (ρ : ℂ) * ee x.2) x :=
      contDiffAt_const.mul (contDiff_ee.contDiffAt.comp x contDiffAt_snd)
    have c2 : ContDiffAt ℝ ∞ (fun x : (P × ℂ) × ℝ => L (x.1.1, (ρ : ℂ) * ee x.2)) x :=
      ContDiffAt.comp x (g := L) (f := fun x : (P × ℂ) × ℝ => (x.1.1, (ρ : ℂ) * ee x.2))
        (hL.contDiffAt (hΩ.mem_nhds hx.1)) ((contDiffAt_fst.comp x contDiffAt_fst).prodMk c1)
    exact c1.mul (((c1.sub (contDiffAt_snd.comp x contDiffAt_fst)).inv hx.2).mul c2)
  have h1 : ∀ᶠ p in 𝓝 (w₀, z₀), ∀ θ ∈ Icc (0 : ℝ) 1, (p, θ) ∈ O := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ => hO.mem_nhds ⟨hw _ ?_, fun h => ?_⟩
    · rw [mem_sphere_zero_iff_norm]; exact hnorm θ
    · have := hnorm θ; rw [sub_eq_zero.1 h] at this; exact hz.ne this
  have h2 : ∀ᶠ p in 𝓝 (w₀, z₀), ∀ θ, (p, θ) ∈ O := by
    filter_upwards [h1] with p hp θ
    have h3 := hp (Int.fract θ) ⟨Int.fract_nonneg θ, (Int.fract_lt_one θ).le⟩
    have h4 : ee (Int.fract θ) = ee θ := by
      rw [Int.fract, ← mul_one (⌊θ⌋ : ℝ)]; exact ee_periodic.sub_int_mul_eq _
    simpa only [O, mem_ofPred_eq, h4] using h3
  obtain ⟨R, hR, hB⟩ := Metric.eventually_nhds_iff_ball.1 h2
  let φ : ContDiffBump (w₀, z₀) := ⟨R / 4, R / 2, by positivity, by linarith⟩
  have h3 : ContDiff ℝ ∞ (Function.uncurry fun p θ => φ p • I p θ) := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨p, θ⟩
    by_cases hp : p ∈ ball (w₀, z₀) R
    · exact (φ.contDiff.contDiffAt.comp (p, θ) contDiffAt_fst).smul (hOs _ (hB p hp θ))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have hx' : p ∉ closedBall (w₀, z₀) (R / 2) := fun h' => hp (closedBall_subset_ball (by linarith) h')
      filter_upwards [continuousAt_fst.eventually (isClosed_closedBall.isOpen_compl.mem_nhds hx')] with y hy
      have : φ y.1 = 0 := φ.zero_of_le_dist (not_le.1 fun h' => hy h').le
      simp only [Function.uncurry, this, zero_smul]
  refine (NcAny.contDiff_integral01_infty h3).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [φ.eventuallyEq_one] with p hp
  rw [cauchyC_eq_integral]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [show φ p = 1 from hp, one_smul, hI]

end Parameters

end GWMemoir.General
