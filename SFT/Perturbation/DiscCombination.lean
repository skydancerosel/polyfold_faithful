import SFT.Building.EndClass

/-!
# Affine combinations of germs of holomorphic coordinates

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 12.3 and §18.1 (small disk structures at the punctures).

Let `z` be a point of a surface and `𝒟(z)` the set of the germs at `z` of holomorphic coordinates `h`, `h(z) = 0`, modulo multiplication by constants. For weights `w_i ∈ ℝ`, `Σ w_i = 1`, the affine combination `∏ h_i^{w_i}` is defined as follows: if `h_i = c_i h₀ e^{g_i}` with one coordinate `h₀`, constants `c_i`
and holomorphic `g_i`, it is the class of `h₀ e^{Σ w_i g_i}`.

* In `ℂ`: `IsCoord`, `SameDisc`, `comb`; **`comb_eq`**: the formula above, for every `h₀` and all `g_i`; `comb_comp`: the change of the coordinate; `comb_comb`: associativity; `comb_const`, `comb_congr`, `comb_single`.
* On a surface: `CoordAt`, `DiscAt X x = 𝒟(x)`, **`DiscAt.comb`**, `DiscAt.comb_mk` (the formula), **`DiscAt.pull_comb`** (naturality under isomorphisms), **`DiscAt.comb_comb`** (associativity), `DiscAt.comb_const`, `DiscAt.comb_single`.
* **`injOn_comb`**: if `|z g_i'(z)| ≤ K` for `|z| < ρ` and `Σ |w_i| ≤ W`, then `z e^{Σ w_i g_i(z)}` is injective on `|z| < ρ'` for `ρ' ≤ ρ`, `2 K W ρ' ≤ ρ`. So the radius does not depend on the weights in `[0, 1]`. **`exists_isHolChart_comb`**: the same on a surface; the combination is a holomorphic
  coordinate on `{|h₀| < ρ'}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Perturbation

/-! ## 1. Coordinates at `0 ∈ ℂ` -/

/-- A germ of a holomorphic coordinate at `0`. -/
def IsCoord (h : ℂ → ℂ) : Prop := AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧ deriv h 0 ≠ 0

/-- Two germs differ by a constant factor. -/
def SameDisc (h h' : ℂ → ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ h =ᶠ[𝓝 0] fun z => c * h' z

/-- The logarithm of `h(z) / (h'(0) z)`, with the value `0` at `0`. -/
def logU (h : ℂ → ℂ) (z : ℂ) : ℂ := Complex.log (dslope h 0 z / deriv h 0)

lemma isCoord_id : IsCoord fun z => z := ⟨analyticAt_id, rfl, by simp⟩

/-- `h = a z e^{L}` near `0` determines `L` up to a constant. -/
theorem logU_eq {h L : ℂ → ℂ} {a : ℂ} (ha : a ≠ 0) (hL : AnalyticAt ℂ L 0) (h1 : h =ᶠ[𝓝 0] fun z => a * (z * Complex.exp (L z))) :
    deriv h 0 = a * Complex.exp (L 0) ∧ logU h =ᶠ[𝓝 0] fun z => L z - L 0 := by
  have h2 : HasDerivAt (fun z => a * (z * Complex.exp (L z))) (a * Complex.exp (L 0)) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).mul hL.differentiableAt.hasDerivAt.cexp).const_mul a
    simpa using this
  have hd : deriv h 0 = a * Complex.exp (L 0) := h1.deriv_eq.trans h2.deriv
  refine ⟨hd, ?_⟩
  have hs : ∀ᶠ z in 𝓝 (0 : ℂ), ‖L z - L 0‖ < 1 := by
    have : Tendsto (fun z => ‖L z - L 0‖) (𝓝 0) (𝓝 0) := by
      simpa using ((hL.continuousAt.sub (continuousAt_const (y := L 0))).norm).tendsto
    exact this.eventually (gt_mem_nhds one_pos)
  filter_upwards [h1, hs] with z hz hzs
  have h3 : dslope h 0 z = a * Complex.exp (L z) := by
    by_cases h0 : z = 0
    · subst h0; rw [dslope_same, hd]
    · rw [dslope_of_ne _ h0, slope_def_field, hz, h1.self_of_nhds]
      field_simp
      ring
  unfold logU
  rw [h3, hd, mul_div_mul_left _ _ ha, ← Complex.exp_sub]
  have h4 : |(L z - L 0).im| < 1 := (Complex.abs_im_le_norm _).trans_lt hzs
  have h5 := abs_lt.1 h4
  exact Complex.log_exp (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])

/-- **The normal form** `h = h'(0) z e^{L(z)}`, `L(0) = 0`. -/
theorem IsCoord.normal {h : ℂ → ℂ} (hh : IsCoord h) : AnalyticAt ℂ (logU h) 0 ∧ logU h 0 = 0 ∧ h =ᶠ[𝓝 0] fun z => deriv h 0 * (z * Complex.exp (logU h z)) := by
  obtain ⟨h1, h2, h3⟩ := hh
  obtain ⟨p, hp⟩ := h1
  have h4 : AnalyticAt ℂ (fun z => dslope h 0 z / deriv h 0) 0 := (hp.has_fpower_series_dslope_fslope.analyticAt).div_const
  have h5 : dslope h 0 0 / deriv h 0 = 1 := by rw [dslope_same, div_self h3]
  refine ⟨h4.clog (by rw [h5]; exact Complex.one_mem_slitPlane), by unfold logU; rw [h5, Complex.log_one], ?_⟩
  have h6 : ∀ᶠ z in 𝓝 (0 : ℂ), dslope h 0 z / deriv h 0 ≠ 0 := h4.continuousAt.eventually_ne (by rw [h5]; exact one_ne_zero)
  filter_upwards [h6] with z hz
  unfold logU
  rw [Complex.exp_log hz]
  have h7 := sub_smul_dslope h 0 z
  rw [h2, sub_zero, sub_zero, smul_eq_mul] at h7
  rw [← h7]
  field_simp

/-- A map `a z e^{L}` is a coordinate. -/
theorem isCoord_mul_exp {h L : ℂ → ℂ} {a : ℂ} (ha : a ≠ 0) (hL : AnalyticAt ℂ L 0) (h1 : h =ᶠ[𝓝 0] fun z => a * (z * Complex.exp (L z))) : IsCoord h :=
  ⟨(analyticAt_const.mul (analyticAt_id.mul hL.cexp)).congr h1.symm, by rw [h1.self_of_nhds]; simp, by rw [(logU_eq ha hL h1).1]; exact mul_ne_zero ha (Complex.exp_ne_zero _)⟩

lemma SameDisc.refl (h : ℂ → ℂ) : SameDisc h h := ⟨1, one_ne_zero, Eventually.of_forall fun _ => (one_mul _).symm⟩

lemma SameDisc.symm {h h' : ℂ → ℂ} (H : SameDisc h h') : SameDisc h' h := by
  obtain ⟨c, hc, h1⟩ := H
  exact ⟨c⁻¹, inv_ne_zero hc, h1.mono fun z hz => by beta_reduce at hz ⊢; rw [hz, inv_mul_cancel_left₀ hc]⟩

lemma SameDisc.trans {h h' h'' : ℂ → ℂ} (H : SameDisc h h') (H' : SameDisc h' h'') : SameDisc h h'' := by
  obtain ⟨c, hc, h1⟩ := H
  obtain ⟨c', hc', h2⟩ := H'
  refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
  filter_upwards [h1, h2] with z a b
  rw [a, b, mul_assoc]

/-- **Two coordinates differ by a factor `c e^g`** with `g` holomorphic, `g(0) = 0`. -/
theorem IsCoord.exists_ratio {h h₀ : ℂ → ℂ} (hh : IsCoord h) (hh₀ : IsCoord h₀) : ∃ (c : ℂ) (g : ℂ → ℂ), c ≠ 0 ∧ AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ h =ᶠ[𝓝 0] fun z => c * (h₀ z * Complex.exp (g z)) := by
  obtain ⟨a1, a2, a3⟩ := hh.normal
  obtain ⟨b1, b2, b3⟩ := hh₀.normal
  refine ⟨deriv h 0 / deriv h₀ 0, fun z => logU h z - logU h₀ z, div_ne_zero hh.2.2 hh₀.2.2, a1.sub b1, by simp only [a2, b2, sub_zero], ?_⟩
  filter_upwards [a3, b3] with z h1 h2
  have h3 := hh₀.2.2
  rw [h1, h2, Complex.exp_sub]
  field_simp

section Comb

variable {ι : Type*} [Fintype ι]

/-- **The affine combination** `∏ h_i^{w_i}`, as the germ `z exp(Σ w_i log(h_i(z)/(h_i'(0) z)))`. -/
def comb (w : ι → ℝ) (h : ι → ℂ → ℂ) (z : ℂ) : ℂ := z * Complex.exp (∑ i, (w i : ℂ) * logU (h i) z)

lemma analyticAt_sum {g : ι → ℂ → ℂ} (w : ι → ℝ) (hg : ∀ i, AnalyticAt ℂ (g i) 0) : AnalyticAt ℂ (fun z => ∑ i, (w i : ℂ) * g i z) 0 :=
  Finset.univ.analyticAt_fun_sum fun i _ => analyticAt_const.mul (hg i)

theorem isCoord_comb (w : ι → ℝ) {h : ι → ℂ → ℂ} (hh : ∀ i, IsCoord (h i)) : IsCoord (comb w h) :=
  isCoord_mul_exp one_ne_zero (analyticAt_sum w fun i => (hh i).normal.1) (Eventually.of_forall fun _ => (one_mul _).symm)

/-- The logarithm of an affine combination. -/
theorem logU_comb (w : ι → ℝ) {h : ι → ℂ → ℂ} (hh : ∀ i, IsCoord (h i)) : logU (comb w h) =ᶠ[𝓝 0] fun z => ∑ i, (w i : ℂ) * logU (h i) z := by
  have h1 := (logU_eq one_ne_zero (analyticAt_sum w fun i => (hh i).normal.1) (h := comb w h) (Eventually.of_forall fun _ => (one_mul _).symm)).2
  filter_upwards [h1] with z hz
  rw [hz]
  simp only [(hh _).normal.2.1, mul_zero, Finset.sum_const_zero, sub_zero]

/-- **The formula for the combination.** Let `Σ w_i = 1` and `h_i = c_i h₀ e^{g_i}` with one coordinate `h₀`, constants `c_i ≠ 0` and holomorphic `g_i`. Then `∏ h_i^{w_i}` is `h₀ e^{Σ w_i g_i}` up to a constant. In particular the right side does not depend on `h₀` and the `g_i`. -/
theorem comb_eq {w : ι → ℝ} (hw : ∑ i, w i = 1) {h : ι → ℂ → ℂ} {h₀ : ℂ → ℂ} (hh₀ : IsCoord h₀) {c : ι → ℂ} (hc : ∀ i, c i ≠ 0) {g : ι → ℂ → ℂ} (hg : ∀ i, AnalyticAt ℂ (g i) 0) (he : ∀ i, h i =ᶠ[𝓝 0] fun z => c i * (h₀ z * Complex.exp (g i z))) :
    SameDisc (comb w h) fun z => h₀ z * Complex.exp (∑ i, (w i : ℂ) * g i z) := by
  obtain ⟨a1, a2, a3⟩ := hh₀.normal
  have h0 := hh₀.2.2
  have h1 : ∀ i, logU (h i) =ᶠ[𝓝 0] fun z => (logU h₀ z + g i z) - g i 0 := fun i => by
    have h2 := (logU_eq (h := h i) (a := c i * deriv h₀ 0) (mul_ne_zero (hc i) h0) (a1.add (hg i)) (by
      filter_upwards [he i, a3] with z h3 h4
      rw [h3, h4, Pi.add_apply, Complex.exp_add]; ring)).2
    filter_upwards [h2] with z hz
    rw [hz, Pi.add_apply, Pi.add_apply, a2, zero_add]
  have hw' : ∑ i, (w i : ℂ) = 1 := by exact_mod_cast hw
  refine ⟨Complex.exp (-∑ i, (w i : ℂ) * g i 0) / deriv h₀ 0, div_ne_zero (Complex.exp_ne_zero _) h0, ?_⟩
  filter_upwards [eventually_all.2 h1, a3] with z hz h3
  unfold comb
  have e : ∑ i, (w i : ℂ) * logU (h i) z = logU h₀ z + ∑ i, (w i : ℂ) * g i z + -∑ i, (w i : ℂ) * g i 0 := by
    simp only [hz, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hw', one_mul, sub_eq_add_neg]
  rw [e, h3, Complex.exp_add, Complex.exp_add]
  field_simp

/-- The combination depends only on the classes of the `h_i`. -/
theorem comb_congr {w : ι → ℝ} (hw : ∑ i, w i = 1) {h h' : ι → ℂ → ℂ} (hh' : ∀ i, IsCoord (h' i)) (H : ∀ i, SameDisc (h i) (h' i)) : SameDisc (comb w h) (comb w h') := by
  choose c hc he using H
  have h1 := fun i => (hh' i).normal
  have h2 := comb_eq hw isCoord_id (h := h) (c := fun i => c i * deriv (h' i) 0) (fun i => mul_ne_zero (hc i) (hh' i).2.2) (fun i => (h1 i).1) fun i => by
    filter_upwards [he i, (h1 i).2.2] with z a b
    rw [a, b]
    simp only [mul_assoc]
  exact h2

/-- **The combination is natural under a change of the coordinate.** -/
theorem comb_comp {w : ι → ℝ} (hw : ∑ i, w i = 1) {h : ι → ℂ → ℂ} (hh : ∀ i, IsCoord (h i)) {ψ : ℂ → ℂ} (hψ : IsCoord ψ) : SameDisc (comb w fun i z => h i (ψ z)) fun z => comb w h (ψ z) := by
  have hψ0 : Tendsto ψ (𝓝 0) (𝓝 0) := by simpa only [hψ.2.1] using hψ.1.continuousAt.tendsto
  exact comb_eq hw hψ (fun i => (hh i).2.2) (g := fun i z => logU (h i) (ψ z)) (fun i => AnalyticAt.comp (g := logU (h i)) (by rw [hψ.2.1]; exact (hh i).normal.1) hψ.1) fun i => hψ0.eventually (hh i).normal.2.2

/-- **Associativity.** -/
theorem comb_comb {κ : Type*} [Fintype κ] (w' : κ → ℝ) (w : κ → ι → ℝ) {h : ι → ℂ → ℂ} (hh : ∀ i, IsCoord (h i)) : comb w' (fun j => comb (w j) h) =ᶠ[𝓝 0] comb (fun i => ∑ j, w' j * w j i) h := by
  filter_upwards [eventually_all.2 fun j => logU_comb (w j) hh] with z hz
  unfold comb at hz ⊢
  simp only [hz, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 3
  funext i
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem comb_const {w : ι → ℝ} (hw : ∑ i, w i = 1) {h : ℂ → ℂ} (hh : IsCoord h) : SameDisc (comb w fun _ => h) h := by
  have h1 := comb_eq hw hh (h := fun _ => h) (c := fun _ => 1) (fun _ => one_ne_zero) (g := fun _ _ => 0) (fun _ => analyticAt_const) fun _ => Eventually.of_forall fun z => by simp
  simpa using h1

theorem comb_single [DecidableEq ι] (i : ι) {h : ι → ℂ → ℂ} (hh : ∀ i, IsCoord (h i)) : SameDisc (comb (Pi.single i 1) h) (h i) := by
  obtain ⟨a1, a2, a3⟩ := (hh i).normal
  refine SameDisc.symm ⟨deriv (h i) 0, (hh i).2.2, ?_⟩
  filter_upwards [a3] with z hz
  rw [hz]
  unfold comb
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same]
  simp only [Complex.ofReal_one, one_mul]

/-! ## 2. The uniform radius of injectivity -/

/-- **`z e^{G(z)}` is injective** on `|z| < ρ'` if `|z G'(z)| ≤ K` on `|z| < ρ`, `ρ' ≤ ρ` and `2 K ρ' ≤ ρ`. -/
theorem injOn_mul_exp {G : ℂ → ℂ} {ρ ρ' K : ℝ} (hρ : 0 < ρ) (hG : DifferentiableOn ℂ G (ball 0 ρ)) (hb : ∀ z ∈ ball (0 : ℂ) ρ, ‖z * deriv G z‖ ≤ K) (h1 : ρ' ≤ ρ) (h2 : 2 * K * ρ' ≤ ρ) : InjOn (fun z => z * Complex.exp (G z)) (ball 0 ρ') := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have hK : 0 ≤ K := (norm_nonneg _).trans (hb 0 h00)
  have hd' : DifferentiableOn ℂ (deriv G) (ball 0 ρ) := hG.deriv isOpen_ball
  -- the Schwarz lemma for `z G'(z)`
  have h3 : ∀ z ∈ ball (0 : ℂ) ρ, ‖deriv G z‖ ≤ K / ρ := by
    have h4 : ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → ‖deriv G z‖ ≤ K / ρ := fun z hz h0 => by
      have h5 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := fun z => z * deriv G z) (c := 0) (R₁ := ρ) (R₂ := K) (differentiableOn_id.mul hd') (fun w hw => by simpa using hb w hw) hz
      simp only [zero_mul, dist_zero_right, norm_mul] at h5
      rw [mul_comm] at h5
      exact le_of_mul_le_mul_right h5 (norm_pos_iff.2 h0)
    intro z hz
    by_cases h0 : z = 0
    · subst h0
      have h6 : Tendsto (fun z => ‖deriv G z‖) (𝓝[≠] 0) (𝓝 ‖deriv G 0‖) := ((hd'.continuousOn.continuousAt (isOpen_ball.mem_nhds h00)).norm.tendsto).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto h6 ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds h00)] with w a b using h4 w b a
    · exact h4 z hz h0
  intro z hz w hw he
  have hzρ := ball_subset_ball h1 hz
  have hwρ := ball_subset_ball h1 hw
  have h7 : ‖G w - G z‖ ≤ K / ρ * ‖w - z‖ := (convex_ball (0 : ℂ) ρ).norm_image_sub_le_of_norm_deriv_le (fun y hy => (hG y hy).differentiableAt (isOpen_ball.mem_nhds hy)) h3 hzρ hwρ
  have hz' := mem_ball_zero_iff.1 hz
  have hw' := mem_ball_zero_iff.1 hw
  have hK' : 2 * (K / ρ) * ρ' ≤ 1 := by rw [show 2 * (K / ρ) * ρ' = 2 * K * ρ' / ρ by ring]; exact (div_le_one hρ).2 h2
  have hKρ : 0 ≤ K / ρ := div_nonneg hK hρ.le
  have h8 : ‖w - z‖ ≤ 2 * ρ' := (norm_sub_le _ _).trans (by linarith)
  have h9 : ‖G w - G z‖ ≤ 1 := h7.trans (by nlinarith)
  have h10 : z - w = w * (Complex.exp (G w - G z) - 1) := by
    have h11 := Complex.exp_ne_zero (G z)
    dsimp only at he
    rw [Complex.exp_sub]
    field_simp
    linear_combination he
  have h12 : ‖z - w‖ ≤ ‖w‖ * (2 * (K / ρ * ‖z - w‖)) := by
    conv_lhs => rw [h10]
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((Complex.norm_exp_sub_one_le h9).trans ?_) (norm_nonneg _)
    rw [norm_sub_rev z w]; linarith
  by_contra hne
  have h13 : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h14 : 1 ≤ ‖w‖ * (2 * (K / ρ)) := by
    have : 1 * ‖z - w‖ ≤ (‖w‖ * (2 * (K / ρ))) * ‖z - w‖ := by linarith
    exact le_of_mul_le_mul_right this h13
  have hpos : 0 < 2 * (K / ρ) := by
    by_contra h15
    have h16 : 2 * (K / ρ) = 0 := le_antisymm (not_lt.1 h15) (by positivity)
    rw [h16, mul_zero] at h14; linarith
  nlinarith

/-- **The uniform radius.** Let `|z g_i'(z)| ≤ K` for `|z| < ρ`. For all weights with `Σ |w_i| ≤ W` the map `z e^{Σ w_i g_i(z)}` is injective on `|z| < ρ'`, for `ρ' ≤ ρ` with `2 K W ρ' ≤ ρ`. -/
theorem injOn_comb {g : ι → ℂ → ℂ} {ρ ρ' K W : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K) (hg : ∀ i, DifferentiableOn ℂ (g i) (ball 0 ρ)) (hb : ∀ i, ∀ z ∈ ball (0 : ℂ) ρ, ‖z * deriv (g i) z‖ ≤ K) (h1 : ρ' ≤ ρ) (h2 : 2 * (K * W) * ρ' ≤ ρ) {w : ι → ℝ} (hw : ∑ i, |w i| ≤ W) :
    InjOn (fun z => z * Complex.exp (∑ i, (w i : ℂ) * g i z)) (ball 0 ρ') := by
  refine injOn_mul_exp hρ (K := K * W) (DifferentiableOn.fun_sum fun i _ => (hg i).const_mul _) (fun z hz => ?_) h1 h2
  have h3 : HasDerivAt (fun z => ∑ i, (w i : ℂ) * g i z) (∑ i, (w i : ℂ) * deriv (g i) z) z := HasDerivAt.fun_sum fun i _ => ((hg i z hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.const_mul _
  rw [h3.deriv, Finset.mul_sum]
  calc ‖∑ i, z * ((w i : ℂ) * deriv (g i) z)‖ ≤ ∑ i, |w i| * K := norm_sum_le_of_le _ fun i _ => by
        rw [mul_left_comm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hb i z hz) (abs_nonneg _)
    _ ≤ K * W := by rw [← Finset.sum_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hw hK

/-- The hypotheses of `injOn_comb` hold for all finite families of germs, with suitable `ρ`, `K`, `ρ'`. -/
theorem exists_radius {g : ι → ℂ → ℂ} (hg : ∀ i, AnalyticAt ℂ (g i) 0) {W : ℝ} (hW : 0 ≤ W) : ∃ ρ > 0, ∃ K ≥ 0, ∃ ρ' > 0, ρ' ≤ ρ ∧ 2 * (K * W) * ρ' ≤ ρ ∧ (∀ i, DifferentiableOn ℂ (g i) (ball 0 ρ)) ∧ ∀ i, ∀ z ∈ ball (0 : ℂ) ρ, ‖z * deriv (g i) z‖ ≤ K := by
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i, AnalyticAt ℂ (g i) z ∧ ‖z * deriv (g i) z‖ < 1 := eventually_all.2 fun i => (hg i).eventually_analyticAt.and (by
    have h2 : ContinuousAt (fun z => ‖z * deriv (g i) z‖) 0 := (continuousAt_id.mul (hg i).deriv.continuousAt).norm
    exact h2.eventually (gt_mem_nhds (by simp)))
  obtain ⟨ρ, hρ, h⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨ρ, hρ, 1, zero_le_one, ρ / (2 * W + 1), by positivity, div_le_self hρ.le (by linarith), ?_, fun i z hz => (h hz i).1.differentiableAt.differentiableWithinAt, fun i z hz => (h hz i).2.le⟩
  rw [one_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- Weights in `[0, 1]` with sum `1`. -/
lemma sum_abs_eq_one {w : ι → ℝ} (h0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) : ∑ i, |w i| = 1 := by
  rw [← hw]; exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (h0 i)

end Comb

/-! ## 3. Coordinates at a point of a surface -/

open SFT NodedSurface

variable {X Y : NodedSurface} {x : X.S}

/-- **A holomorphic map of the coordinate which is injective on a disc gives a coordinate.** -/
theorem exists_isHolChart_comp {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) {k : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hk : DifferentiableOn ℂ k (ball 0 r)) (hk0 : k 0 = 0) (hinj : InjOn k (ball 0 r)) :
    ∃ ψ : OpenPartialHomeomorph X.S ℂ, X.IsHolChart ψ x ∧ ψ.source = φ.source ∩ φ ⁻¹' ball 0 r ∧ ∀ y, ψ y = k (φ y) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hopen : ∀ s ⊆ ball (0 : ℂ) r, IsOpen s → IsOpen (k '' s) := by
    refine ((hk.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball _ _).isPreconnected).resolve_left ?_
    rintro ⟨w, hw⟩
    have h1 : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
    have h2 := hinj h0 h1 ((hw _ h0).trans (hw _ h1).symm)
    have h3 : (r / 2 : ℝ) = 0 := by exact_mod_cast h2.symm
    linarith
  let κ : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv k (ball 0 r)) hk.continuousOn (fun s hs => by
    have e : (ball (0 : ℂ) r).domRestrict k '' s = k '' (Subtype.val '' s) := by rw [image_image]; rfl
    change IsOpen ((ball (0 : ℂ) r).domRestrict k '' s)
    rw [e]
    exact hopen _ (by rintro _ ⟨y, -, rfl⟩; exact y.2) (isOpen_ball.isOpenMap_subtype_val s hs)) isOpen_ball
  have hψ : ∀ y, (φ.trans κ) y = k (φ y) := fun _ => rfl
  have hsrc : (φ.trans κ).source = φ.source ∩ φ ⁻¹' ball 0 r := φ.trans_source κ
  refine ⟨φ.trans κ, ⟨by rw [hsrc]; exact ⟨hφ.1, by rw [mem_preimage, hφ.2.1]; exact h0⟩, by rw [hψ, hφ.2.1, hk0], fun y hy => ?_⟩, hsrc, hψ⟩
  rw [hsrc] at hy
  obtain ⟨h1, h2⟩ := hφ.2.2 y hy.1
  have h3 : HasFDerivAt k ((ContinuousLinearMap.toSpanSingleton ℂ (deriv k (φ y))).restrictScalars ℝ) (φ y) :=
    ((hk.differentiableAt (isOpen_ball.mem_nhds hy.2)).hasDerivAt.hasFDerivAt).restrictScalars ℝ
  have h4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (φ.trans κ) y (((ContinuousLinearMap.toSpanSingleton ℂ (deriv k (φ y))).restrictScalars ℝ).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ y)) :=
    HasMFDerivAt.comp (g := k) (f := φ) y h3.hasMFDerivAt h1.hasMFDerivAt
  refine ⟨h4.mdifferentiableAt, fun v => ?_⟩
  rw [h4.mfderiv]
  change (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ y (X.j.J y v)) • deriv k (φ y) = Complex.I * ((show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ y v) • deriv k (φ y))
  rw [h2 v, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- `ψ ∘ φ` is the germ of a coordinate if `ψ` is one at `0`. -/
theorem exists_isHolChart_isCoord {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) {k : ℂ → ℂ} (hk : IsCoord k) : ∃ ψ : OpenPartialHomeomorph X.S ℂ, X.IsHolChart ψ x ∧ ∀ y, ψ y = k (φ y) := by
  obtain ⟨h1, h2, h3⟩ := hk
  have hs := h1.hasStrictDerivAt.hasStrictFDerivAt_equiv h3
  let e := hs.toOpenPartialHomeomorph k
  have he : e.source ∈ 𝓝 (0 : ℂ) := e.open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem he h1.eventually_analyticAt)
  obtain ⟨ψ, a, -, b⟩ := exists_isHolChart_comp hφ hr (fun z hz => (hr' hz).2.differentiableAt.differentiableWithinAt) h2 (e.injOn.mono fun z hz => (hr' hz).1)
  exact ⟨ψ, a, b⟩

variable (X x) in
/-- The germs of holomorphic coordinates at `x`, given by functions on the surface. -/
def CoordAt : Type := {h : X.S → ℂ // ∃ φ, X.IsHolChart φ x ∧ h =ᶠ[𝓝 x] φ}

/-- Two coordinates differ by a constant factor near `x`. -/
def SameAt (x : X.S) (h h' : X.S → ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ h =ᶠ[𝓝 x] fun y => c * h' y

variable (X x) in
/-- Equality up to constants. -/
instance coordSetoid : Setoid (CoordAt X x) where
  r h h' := SameAt x h.1 h'.1
  iseqv := ⟨fun h => ⟨1, one_ne_zero, Eventually.of_forall fun _ => (one_mul _).symm⟩, fun {h h'} ⟨c, hc, h1⟩ => ⟨c⁻¹, inv_ne_zero hc, h1.mono fun z hz => by beta_reduce at hz ⊢; rw [hz, inv_mul_cancel_left₀ hc]⟩,
    fun {h h' h''} ⟨c, hc, h1⟩ ⟨c', hc', h2⟩ => ⟨c * c', mul_ne_zero hc hc', by filter_upwards [h1, h2] with z a b; rw [a, b, mul_assoc]⟩⟩

variable (X x) in
/-- **`𝒟(x)`**: the germs of holomorphic coordinates at `x` modulo constants. -/
def DiscAt : Type := Quotient (coordSetoid X x)

/-- The class of a coordinate. -/
def DiscAt.mk (h : CoordAt X x) : DiscAt X x := Quotient.mk _ h

lemma DiscAt.mk_eq {h h' : CoordAt X x} : DiscAt.mk h = DiscAt.mk h' ↔ SameAt x h.1 h'.1 := Quotient.eq

/-- The coordinate of a chart. -/
def CoordAt.ofChart {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) : CoordAt X x := ⟨φ, φ, hφ, Eventually.of_forall fun _ => rfl⟩

instance : Nonempty (CoordAt X x) := let ⟨_, hφ⟩ := exists_isHolChart X x; ⟨CoordAt.ofChart hφ⟩

instance : Nonempty (DiscAt X x) := ⟨DiscAt.mk (Classical.arbitrary _)⟩

lemma tendsto_chart {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) : Tendsto φ (𝓝 x) (𝓝 0) := by
  have := (φ.continuousAt hφ.1).tendsto
  rwa [hφ.2.1] at this

lemma tendsto_chart_symm {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) : Tendsto φ.symm (𝓝 0) (𝓝 x) := by
  have h1 := (φ.symm.continuousAt (x := φ x) (φ.map_source hφ.1)).tendsto
  rwa [φ.left_inv hφ.1, hφ.2.1] at h1

lemma eventually_left_inv {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) : ∀ᶠ y in 𝓝 x, φ.symm (φ y) = y := by
  filter_upwards [φ.open_source.mem_nhds hφ.1] with y hy using φ.left_inv hy

/-- A coordinate read in a chart. -/
theorem CoordAt.isCoord (h : CoordAt X x) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) : IsCoord fun z => h.1 (φ.symm z) := by
  obtain ⟨ψ, hψ, he⟩ := h.2
  obtain ⟨h1, h2, h3⟩ := hψ.analytic_change hφ
  have h4 : (fun z => h.1 (φ.symm z)) =ᶠ[𝓝 0] fun z => ψ (φ.symm z) := (tendsto_chart_symm hφ).eventually he
  exact ⟨h1.congr h4.symm, h4.self_of_nhds.trans h2, by rw [h4.deriv_eq]; exact h3⟩

/-- A coordinate given by its reading in a chart. -/
def CoordAt.ofIsCoord {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) {k : ℂ → ℂ} (hk : IsCoord k) : CoordAt X x :=
  ⟨fun y => k (φ y), let ⟨ψ, h1, h2⟩ := exists_isHolChart_isCoord hφ hk; ⟨ψ, h1, Eventually.of_forall fun y => (h2 y).symm⟩⟩

lemma sameAt_of_sameDisc {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) {k k' : ℂ → ℂ} (H : SameDisc k k') : SameAt x (fun y => k (φ y)) fun y => k' (φ y) := by
  obtain ⟨c, hc, h⟩ := H
  exact ⟨c, hc, (tendsto_chart hφ).eventually h⟩

lemma sameDisc_of_sameAt {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) {h h' : X.S → ℂ} (H : SameAt x h h') : SameDisc (fun z => h (φ.symm z)) fun z => h' (φ.symm z) := by
  obtain ⟨c, hc, h⟩ := H
  exact ⟨c, hc, (tendsto_chart_symm hφ).eventually h⟩

section Comb

variable {ι : Type*} [Fintype ι]

/-- The combination of coordinates, read in a chart. -/
def CoordAt.comb {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) (w : ι → ℝ) (h : ι → CoordAt X x) : CoordAt X x := CoordAt.ofIsCoord hφ (isCoord_comb w fun i => (h i).isCoord hφ)

/-- **The combination depends neither on the chart nor on the representatives.** -/
theorem CoordAt.comb_sameAt {φ φ' : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x) {w : ι → ℝ} (hw : ∑ i, w i = 1) {h h' : ι → CoordAt X x} (H : ∀ i, SameAt x (h i).1 (h' i).1) :
    SameAt x (CoordAt.comb hφ w h).1 (CoordAt.comb hφ' w h').1 := by
  have h1 : SameDisc (Perturbation.comb w fun i z => (h i).1 (φ.symm z)) (Perturbation.comb w fun i z => (h' i).1 (φ.symm z)) := comb_congr hw (fun i => (h' i).isCoord hφ) fun i => sameDisc_of_sameAt hφ (H i)
  -- the change of the chart
  have hψ : IsCoord fun z => φ' (φ.symm z) := hφ'.analytic_change hφ
  have h2 := comb_comp hw (fun i => (h' i).isCoord hφ') hψ
  have h3 : SameDisc (Perturbation.comb w fun i z => (h' i).1 (φ.symm z)) (Perturbation.comb w fun i z => (h' i).1 (φ'.symm (φ' (φ.symm z)))) := by
    refine comb_congr hw (fun i => ?_) fun i => ⟨1, one_ne_zero, ?_⟩
    · have e : (fun z => (h' i).1 (φ'.symm (φ' (φ.symm z)))) =ᶠ[𝓝 0] fun z => (h' i).1 (φ.symm z) := (tendsto_chart_symm hφ).eventually ((eventually_left_inv hφ').mono fun y hy => congrArg (h' i).1 hy)
      obtain ⟨a, b, c⟩ := (h' i).isCoord hφ
      exact ⟨a.congr e.symm, e.self_of_nhds.trans b, by rw [e.deriv_eq]; exact c⟩
    · filter_upwards [(tendsto_chart_symm hφ).eventually (eventually_left_inv hφ')] with z hz
      rw [hz, one_mul]
  obtain ⟨c, hc, h4⟩ := (h1.trans h3).trans h2
  refine ⟨c, hc, ?_⟩
  filter_upwards [(tendsto_chart hφ).eventually h4, eventually_left_inv hφ] with y a b
  rw [b] at a
  exact a

/-- **The affine combination of classes of coordinates at a point of a surface.** -/
def DiscAt.comb (w : ι → ℝ) (d : ι → DiscAt X x) : DiscAt X x := DiscAt.mk (CoordAt.comb (exists_isHolChart X x).choose_spec w fun i => (d i).out)

/-- It can be computed with any representatives in any chart. -/
theorem DiscAt.comb_mk {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) {w : ι → ℝ} (hw : ∑ i, w i = 1) (h : ι → CoordAt X x) : DiscAt.comb w (fun i => DiscAt.mk (h i)) = DiscAt.mk (CoordAt.comb hφ w h) :=
  DiscAt.mk_eq.2 (CoordAt.comb_sameAt _ hφ hw fun i => Quotient.mk_out (s := coordSetoid X x) (h i))

/-- **The formula**: if `h_i = c_i h₀ e^{g_i(φ)}` near `x`, then `∏ [h_i]^{w_i}` is the class of `h₀ e^{Σ w_i g_i(φ)}`. -/
theorem DiscAt.comb_eq {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) {w : ι → ℝ} (hw : ∑ i, w i = 1) (h₀ : CoordAt X x) (h : ι → CoordAt X x) {c : ι → ℂ} (hc : ∀ i, c i ≠ 0) {g : ι → ℂ → ℂ} (hg : ∀ i, AnalyticAt ℂ (g i) 0)
    (he : ∀ i, (h i).1 =ᶠ[𝓝 x] fun y => c i * (h₀.1 y * Complex.exp (g i (φ y)))) (k : CoordAt X x) (hk : k.1 =ᶠ[𝓝 x] fun y => h₀.1 y * Complex.exp (∑ i, (w i : ℂ) * g i (φ y))) : DiscAt.comb w (fun i => DiscAt.mk (h i)) = DiscAt.mk k := by
  rw [DiscAt.comb_mk hφ hw, DiscAt.mk_eq]
  have ht : ∀ᶠ z in 𝓝 (0 : ℂ), φ (φ.symm z) = z := by
    filter_upwards [φ.open_target.mem_nhds (by rw [← hφ.2.1]; exact φ.map_source hφ.1)] with z hz using φ.right_inv hz
  obtain ⟨C, hC, h1⟩ := Perturbation.comb_eq hw (h₀.isCoord hφ) hc hg (h := fun i z => (h i).1 (φ.symm z)) fun i => by
    filter_upwards [(tendsto_chart_symm hφ).eventually (he i), ht] with z a b
    rw [a, b]
  refine ⟨C, hC, ?_⟩
  filter_upwards [(tendsto_chart hφ).eventually h1, eventually_left_inv hφ, hk] with y a b c
  rw [c]
  refine a.trans ?_
  rw [b]

/-- **Associativity.** -/
theorem DiscAt.comb_comb {κ : Type*} [Fintype κ] {w' : κ → ℝ} (hw' : ∑ j, w' j = 1) {w : κ → ι → ℝ} (hw : ∀ j, ∑ i, w j i = 1) (d : ι → DiscAt X x) : DiscAt.comb w' (fun j => DiscAt.comb (w j) d) = DiscAt.comb (fun i => ∑ j, w' j * w j i) d := by
  obtain ⟨φ, hφ⟩ := exists_isHolChart X x
  have e : ∃ h : ι → CoordAt X x, d = fun i => DiscAt.mk (h i) := ⟨fun i => (d i).out, funext fun i => (Quotient.out_eq _).symm⟩
  obtain ⟨h, rfl⟩ := e
  have hs : ∑ i, ∑ j, w' j * w j i = 1 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hw, mul_one, hw']
  simp only [DiscAt.comb_mk hφ (hw _)]
  rw [DiscAt.comb_mk hφ hw', DiscAt.comb_mk hφ hs, DiscAt.mk_eq]
  have hr : ∀ᶠ z in 𝓝 (0 : ℂ), φ (φ.symm z) = z := by
    filter_upwards [φ.open_target.mem_nhds (by rw [← hφ.2.1]; exact φ.map_source hφ.1)] with z hz using φ.right_inv hz
  have h2 : SameDisc (Perturbation.comb w' fun j z => (CoordAt.comb hφ (w j) h).1 (φ.symm z)) (Perturbation.comb w' fun j => Perturbation.comb (w j) fun i z => (h i).1 (φ.symm z)) :=
    comb_congr hw' (fun j => isCoord_comb (w j) fun i => (h i).isCoord hφ) fun j => ⟨1, one_ne_zero, hr.mono fun z hz => by
      change Perturbation.comb (w j) _ (φ (φ.symm z)) = _
      rw [hz]; exact (one_mul _).symm⟩
  exact sameAt_of_sameDisc hφ (h2.trans ⟨1, one_ne_zero, (Perturbation.comb_comb w' w fun i => (h i).isCoord hφ).mono fun z hz => hz.trans (one_mul _).symm⟩)

theorem DiscAt.comb_const {w : ι → ℝ} (hw : ∑ i, w i = 1) (d : DiscAt X x) : DiscAt.comb w (fun _ => d) = d := by
  obtain ⟨φ, hφ⟩ := exists_isHolChart X x
  obtain ⟨h, rfl⟩ : ∃ h, d = DiscAt.mk h := ⟨d.out, (Quotient.out_eq _).symm⟩
  exact DiscAt.comb_eq hφ hw h (fun _ => h) (c := fun _ => 1) (fun _ => one_ne_zero) (g := fun _ _ => 0) (fun _ => analyticAt_const) (fun _ => Eventually.of_forall fun y => by simp) h (Eventually.of_forall fun y => by simp)

/-- The weights `(0, …, 1, …, 0)`. -/
theorem DiscAt.comb_single [DecidableEq ι] (i : ι) (d : ι → DiscAt X x) : DiscAt.comb (Pi.single i 1) d = d i := by
  obtain ⟨φ, hφ⟩ := exists_isHolChart X x
  have e : ∃ h : ι → CoordAt X x, d = fun i => DiscAt.mk (h i) := ⟨fun i => (d i).out, funext fun i => (Quotient.out_eq _).symm⟩
  obtain ⟨h, rfl⟩ := e
  rw [DiscAt.comb_mk hφ (by simp), DiscAt.mk_eq]
  obtain ⟨c, hc, h1⟩ := Perturbation.comb_single i fun i => (h i).isCoord hφ
  refine ⟨c, hc, ?_⟩
  filter_upwards [(tendsto_chart hφ).eventually h1, eventually_left_inv hφ] with y a b
  rw [b] at a
  exact a

/-! ### Isomorphisms -/

/-- The coordinate `h ∘ e`. -/
def CoordAt.pull (e : X.Iso Y) (h : CoordAt Y (e.φ x)) : CoordAt X x :=
  ⟨fun y => h.1 (e.φ y), let ⟨φ, hφ, he⟩ := h.2; ⟨e.chart φ, NodedSurface.IsHolChart.comp_iso e hφ, (e.φ.continuous.tendsto x).eventually he⟩⟩

/-- The map `𝒟(e(x)) → 𝒟(x)` of an isomorphism. -/
def DiscAt.pull (e : X.Iso Y) : DiscAt Y (e.φ x) → DiscAt X x :=
  Quotient.map (CoordAt.pull e) fun _ _ ⟨c, hc, h⟩ => ⟨c, hc, (e.φ.continuous.tendsto x).eventually h⟩

lemma DiscAt.pull_mk (e : X.Iso Y) (h : CoordAt Y (e.φ x)) : DiscAt.pull e (DiscAt.mk h) = DiscAt.mk (CoordAt.pull e h) := rfl

/-- **Affine combinations are natural under isomorphisms.** -/
theorem DiscAt.pull_comb (e : X.Iso Y) {w : ι → ℝ} (hw : ∑ i, w i = 1) (d : ι → DiscAt Y (e.φ x)) : DiscAt.pull e (DiscAt.comb w d) = DiscAt.comb w fun i => DiscAt.pull e (d i) := by
  obtain ⟨φ, hφ⟩ := exists_isHolChart Y (e.φ x)
  have e1 : ∃ h : ι → CoordAt Y (e.φ x), d = fun i => DiscAt.mk (h i) := ⟨fun i => (d i).out, funext fun i => (Quotient.out_eq _).symm⟩
  obtain ⟨h, rfl⟩ := e1
  have hφ' := NodedSurface.IsHolChart.comp_iso e hφ
  simp only [DiscAt.pull_mk]
  rw [DiscAt.comb_mk hφ hw, DiscAt.comb_mk hφ' hw, DiscAt.pull_mk]
  congr 1
  refine Subtype.ext (funext fun y => ?_)
  change Perturbation.comb w (fun i z => (h i).1 (φ.symm z)) (φ (e.φ y)) = Perturbation.comb w (fun i z => (h i).1 (e.φ ((e.chart φ).symm z))) (φ (e.φ y))
  have e2 : ∀ z, e.φ ((e.chart φ).symm z) = φ.symm z := fun z => e.φ.apply_symm_apply _
  simp only [e2]

/-- **The uniform radius on a surface.** Let `φ` be a holomorphic coordinate at `x` and `|z g_i'(z)| ≤ K` for `|z| < ρ`. For `ρ' ≤ ρ`, `2 K W ρ' ≤ ρ` and all weights with `Σ |w_i| ≤ W` the map `φ e^{Σ w_i g_i(φ)}` is a holomorphic coordinate at `x` with the domain `{|φ| < ρ'}`. -/
theorem exists_isHolChart_comb {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) {g : ι → ℂ → ℂ} {ρ ρ' K W : ℝ} (hρ' : 0 < ρ') (hK : 0 ≤ K) (hg : ∀ i, DifferentiableOn ℂ (g i) (ball 0 ρ))
    (hb : ∀ i, ∀ z ∈ ball (0 : ℂ) ρ, ‖z * deriv (g i) z‖ ≤ K) (h1 : ρ' ≤ ρ) (h2 : 2 * (K * W) * ρ' ≤ ρ) {w : ι → ℝ} (hw : ∑ i, |w i| ≤ W) :
    ∃ ψ : OpenPartialHomeomorph X.S ℂ, X.IsHolChart ψ x ∧ ψ.source = φ.source ∩ φ ⁻¹' ball 0 ρ' ∧ ∀ y, ψ y = φ y * Complex.exp (∑ i, (w i : ℂ) * g i (φ y)) :=
  exists_isHolChart_comp hφ (k := fun z => z * Complex.exp (∑ i, (w i : ℂ) * g i z)) hρ'
    (differentiableOn_id.mul (DifferentiableOn.fun_sum fun i _ => ((hg i).mono (ball_subset_ball h1)).const_mul _).cexp) (zero_mul _) (injOn_comb (hρ'.trans_le h1) hK hg hb h1 h2 hw)

end Comb

end SFT.Perturbation
