import GWMemoir.Reparam255Param

/-!
# Theorem 2.55, part 4: two lemmas on derivatives in the parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.55, p. 56.

* `rp255_hasFDerivAt_L2`: for `G : P × ℝ² → ℝ` smooth and vanishing for `x ∉ K` (`K` compact),
  the map `p ↦ G(p, ·) ∈ L²(ℝ × S¹)` is differentiable, with derivative
  `q ↦ ∂_p G(p, ·) q` (mean value inequality and uniform continuity of `∂_p G` on `K`).
* **`rp255_lift`**: let `F(p) : X → Y` be a family of operators into a
  Banach space `Y`, `j : Y → Z` injective, and `G(p, q) : X → Y` strongly continuous and linear
  in `q`.  If for `w` in a dense set the map `p ↦ j(F(p) w)` has derivative `q ↦ j(G(p, q) w)`,
  then `p ↦ F(p) w` has derivative `q ↦ G(p, q) w` for every `w`.  The proof writes
  `F(p + q) w - F(p) w = ∫₀¹ G(p + t q, q) w dt` (in `Y`, from `Z` by the injectivity of `j`),
  extends it from the dense set by continuity, and estimates the integrand.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Asymptotics
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.Reparam255

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-! ## 1. Uniform continuity for vector-valued functions -/

/-- For `G` continuous on `P × ℝ²` with values in a normed group and vanishing for `x ∉ K`,
`sup_x ‖G(p, x) - G(p₀, x)‖ → 0` as `p → p₀`. -/
theorem rp255_eventually_unif_norm {F : Type*} [NormedAddCommGroup F] {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) {G : P × (ℝ × ℝ) → F} (hG : Continuous G)
    (hGK : ∀ z : P × (ℝ × ℝ), z.2 ∉ K → G z = 0) (p₀ : P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 p₀, ∀ x, ‖G (p, x) - G (p₀, x)‖ ≤ ε := by
  have h : ∀ x ∈ K, ∀ᶠ z : P × (ℝ × ℝ) in 𝓝 (p₀, x), ‖G (z.1, z.2) - G (p₀, z.2)‖ < ε := by
    intro x _
    have hc : Continuous fun z : P × (ℝ × ℝ) => G (z.1, z.2) - G (p₀, z.2) :=
      hG.sub (hG.comp (continuous_const.prodMk continuous_snd))
    have := hc.continuousAt (x := (p₀, x))
    have h0 : G ((p₀, x).1, (p₀, x).2) - G (p₀, (p₀, x).2) = 0 := by simp
    rw [ContinuousAt, h0] at this
    filter_upwards [this (Metric.ball_mem_nhds 0 hε)] with z hz
    rwa [mem_preimage, Metric.mem_ball, dist_zero_right] at hz
  filter_upwards [hK.eventually_forall_of_forall_eventually
    (P := fun p y => ‖G (p, y) - G (p₀, y)‖ < ε) h] with p hp x
  by_cases hx : x ∈ K
  · exact (hp x hx).le
  · rw [hGK (p, x) hx, hGK (p₀, x) hx, sub_zero, norm_zero]; exact hε.le

/-! ## 2. Differentiability into `L²` -/

/-- `∂_p G(z.1, z.2)` as a function of `z`. -/
def rp255_dP (G : P × (ℝ × ℝ) → ℝ) (z : P × (ℝ × ℝ)) : P →L[ℝ] ℝ :=
  fderiv ℝ (fun p' => G (p', z.2)) z.1

lemma rp255_continuous_dP {G : P × (ℝ × ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) :
    Continuous (rp255_dP G) := by
  have h1 : ContDiff ℝ ∞ (Function.uncurry fun (z : P × (ℝ × ℝ)) (p' : P) => G (p', z.2)) :=
    hG.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  exact (h1.fderiv (n := 0) contDiff_fst (by exact_mod_cast le_top)).continuous

lemma rp255_dP_eq_zero {K : Set (ℝ × ℝ)} {G : P × (ℝ × ℝ) → ℝ}
    (hGK : ∀ z : P × (ℝ × ℝ), z.2 ∉ K → G z = 0) {z : P × (ℝ × ℝ)} (hz : z.2 ∉ K) :
    rp255_dP G z = 0 := by
  have : (fun p' => G (p', z.2)) = fun _ => 0 := funext fun p' => hGK (p', z.2) hz
  rw [rp255_dP, this]; simp

/-- **Differentiability into `L²`**: for `G` smooth on `P × ℝ²` vanishing for `x ∉ K`, a family
`F(p) ∈ L²` represented by `G(p, ·)` near `p₀` has the derivative `q ↦ ∂_p G(p₀, ·) q`. -/
theorem rp255_hasFDerivAt_L2 {K : Set (ℝ × ℝ)} (hK : IsCompact K) {G : P × (ℝ × ℝ) → ℝ}
    (hG : ContDiff ℝ ∞ G) (hGK : ∀ z : P × (ℝ × ℝ), z.2 ∉ K → G z = 0) {p₀ : P}
    {F : P → Lp ℝ 2 cyl} (hF : ∀ᶠ p in 𝓝 p₀, F p =ᵐ[cyl] fun x => G (p, x))
    (L : P →L[ℝ] Lp ℝ 2 cyl) (hL : ∀ q, L q =ᵐ[cyl] fun x => rp255_dP G (p₀, x) q) :
    HasFDerivAt F L p₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine IsLittleO.of_bound fun ε hε => ?_
  set cK := rp255_cK K
  have hcK : 0 ≤ cK := rp255_cK_nonneg K
  set η := ε / (cK + 1) with hη_def
  have hη : 0 < η := by positivity
  have hD := rp255_eventually_unif_norm hK (rp255_continuous_dP hG)
    (fun z hz => rp255_dP_eq_zero hGK hz) p₀ hη
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hD.and hF)
  have hF0 := hF.self_of_nhds
  filter_upwards [Metric.ball_mem_nhds (0 : P) hr] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hph : p₀ + h ∈ Metric.ball p₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hh
  set g : ℝ × ℝ → ℝ := fun x => G (p₀ + h, x) - G (p₀, x) - rp255_dP G (p₀, x) h
  have hpt : ∀ x, |g x| ≤ η * ‖h‖ := by
    intro x
    have hdiff : ∀ p' ∈ Metric.ball p₀ r, HasFDerivWithinAt
        (fun p' => G (p', x) - rp255_dP G (p₀, x) p') (rp255_dP G (p', x) - rp255_dP G (p₀, x))
        (Metric.ball p₀ r) p' := by
      intro p' _
      have hd : DifferentiableAt ℝ (fun p'' => G (p'', x)) p' :=
        ((hG.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) p'
      exact (hd.hasFDerivAt.sub (rp255_dP G (p₀, x)).hasFDerivAt).hasFDerivWithinAt
    have hbd : ∀ p' ∈ Metric.ball p₀ r,
        ‖rp255_dP G (p', x) - rp255_dP G (p₀, x)‖ ≤ η := fun p' hp' => (hball hp').1 x
    have := (convex_ball p₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hbd
      (Metric.mem_ball_self hr) hph
    rw [add_sub_cancel_left, Real.norm_eq_abs] at this
    refine le_of_eq_of_le ?_ this
    simp only [g, map_add]
    congr 1; ring
  have hgK : ∀ x ∉ K, g x = 0 := fun x hx => by
    simp only [g]
    rw [hGK (p₀ + h, x) hx, hGK (p₀, x) hx, rp255_dP_eq_zero hGK (z := (p₀, x)) hx]
    simp
  have hrep : F (p₀ + h) - F p₀ - L h =ᵐ[cyl] g := by
    filter_upwards [Lp.coeFn_sub (F (p₀ + h) - F p₀) (L h), Lp.coeFn_sub (F (p₀ + h)) (F p₀),
      (hball hph).2, hF0, hL h] with x e1 e2 e3 e4 e5
    rw [e1, Pi.sub_apply, e2, Pi.sub_apply, e3, e4, e5]
  refine (rp255_norm_le_of_small hK (by positivity) hrep hpt hgK).trans ?_
  rw [hη_def]
  have : ε / (cK + 1) * ‖h‖ * cK ≤ ε / (cK + 1) * ‖h‖ * (cK + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine this.trans (le_of_eq ?_)
  field_simp

/-! ## 3. From a dense set to all vectors -/

variable {Xs Y Z : Type*} [NormedAddCommGroup Xs] [NormedSpace ℝ Xs] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- The clamped segment `t ↦ p + proj_{[0,1]}(t) q`. -/
def rp255_seg (p q : P) (t : ℝ) : P := p + ((projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) • q

lemma rp255_continuous_seg (p q : P) : Continuous (rp255_seg p q) :=
  continuous_const.add ((continuous_subtype_val.comp continuous_projIcc).smul continuous_const)

lemma rp255_seg_mem {p q : P} {r : ℝ} (hq : ‖q‖ < r) (t : ℝ) :
    rp255_seg p q t ∈ Metric.ball p r := by
  rw [Metric.mem_ball, dist_eq_norm, rp255_seg, add_sub_cancel_left, norm_smul]
  have h1 := (projIcc (0 : ℝ) 1 zero_le_one t).2
  rw [Real.norm_eq_abs, abs_of_nonneg h1.1]
  exact (mul_le_of_le_one_left (norm_nonneg q) h1.2).trans_lt hq

lemma rp255_seg_norm_le {p q : P} (t : ℝ) : ‖rp255_seg p q t - p‖ ≤ ‖q‖ := by
  rw [rp255_seg, add_sub_cancel_left, norm_smul]
  have h1 := (projIcc (0 : ℝ) 1 zero_le_one t).2
  rw [Real.norm_eq_abs, abs_of_nonneg h1.1]
  exact mul_le_of_le_one_left (norm_nonneg q) h1.2

lemma rp255_seg_of_mem {p q : P} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    rp255_seg p q t = p + t • q := by
  rw [rp255_seg, projIcc_of_mem _ ht]

/-- **From a dense set to all vectors** (see the module docstring). -/
theorem rp255_lift [FiniteDimensional ℝ P] (j : Y →L[ℝ] Z) (hj : Function.Injective j)
    {B : Set P} (hB : IsOpen B) (F : P → Xs →L[ℝ] Y)
    (G : P × P → Xs →L[ℝ] Y)
    (hGc : ContinuousOn (fun z : (P × P) × Xs => G z.1 z.2) ((B ×ˢ univ) ×ˢ univ))
    (hGadd : ∀ p ∈ B, ∀ q₁ q₂ w, G (p, q₁ + q₂) w = G (p, q₁) w + G (p, q₂) w)
    (hGsmul : ∀ p ∈ B, ∀ (c : ℝ) q w, G (p, c • q) w = c • G (p, q) w)
    {S : Set Xs} (hS : Dense S)
    (hD : ∀ w ∈ S, ∀ p ∈ B, ∃ L : P →L[ℝ] Z,
      HasFDerivAt (fun p' => j (F p' w)) L p ∧ ∀ q, L q = j (G (p, q) w)) :
    ∀ w, ∀ p ∈ B, ∃ L : P →L[ℝ] Y,
      HasFDerivAt (fun p' => F p' w) L p ∧ ∀ q, L q = G (p, q) w := by
  intro w p hp
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.1 hB p hp
  -- continuity of the integrand along clamped segments
  have hcont : ∀ q : P, ‖q‖ < r → Continuous fun z : Xs × ℝ => G (rp255_seg p q z.2, q) z.1 := by
    intro q hq
    refine continuous_iff_continuousAt.2 fun z => ?_
    have h1 : Continuous fun z : Xs × ℝ => (((rp255_seg p q z.2, q), z.1) : (P × P) × Xs) :=
      (((rp255_continuous_seg p q).comp continuous_snd).prodMk continuous_const).prodMk
        continuous_fst
    have h2 := hGc.continuousAt (x := ((rp255_seg p q z.2, q), z.1)) (IsOpen.mem_nhds
      ((hB.prod isOpen_univ).prod isOpen_univ) ⟨⟨hrB (rp255_seg_mem hq z.2), mem_univ _⟩,
        mem_univ _⟩)
    exact ContinuousAt.comp (g := fun z : (P × P) × Xs => G z.1 z.2)
      (f := fun z : Xs × ℝ => (((rp255_seg p q z.2, q), z.1) : (P × P) × Xs)) h2 h1.continuousAt
  -- the integral identity
  have hint : ∀ q : P, ‖q‖ < r → ∀ w : Xs,
      F (p + q) w - F p w = ∫ t in (0 : ℝ)..1, G (rp255_seg p q t, q) w := by
    intro q hq w
    refine hS.induction (P := fun w => F (p + q) w - F p w =
      ∫ t in (0 : ℝ)..1, G (rp255_seg p q t, q) w) ?_ ?_ w
    · intro w hw
      apply hj
      have hii : IntervalIntegrable (fun t => G (rp255_seg p q t, q) w) volume 0 1 :=
        ((hcont q hq).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm j hii, map_sub]
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => j (F (p + t • q) w))
          (j (G (rp255_seg p q t, q) w)) t := by
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        have hmem : p + t • q ∈ B := by
          rw [← rp255_seg_of_mem ht]; exact hrB (rp255_seg_mem hq t)
        obtain ⟨L, hL, hLq⟩ := hD w hw (p + t • q) hmem
        have hγ : HasDerivAt (fun t : ℝ => p + t • q) q t := by
          simpa using ((hasDerivAt_id t).smul_const q).const_add p
        have := hL.comp_hasDerivAt t hγ
        rwa [hLq, ← rp255_seg_of_mem ht] at this
      have hii' : IntervalIntegrable (fun t => j (G (rp255_seg p q t, q) w)) volume 0 1 :=
        (j.continuous.comp ((hcont q hq).comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hii']
      simp
    · refine isClosed_eq (by fun_prop) ?_
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (w : Xs) (t : ℝ) => G (rp255_seg p q t, q) w) (hcont q hq) 0 1
  -- the derivative
  let Lq : P →ₗ[ℝ] Y :=
    { toFun := fun q => G (p, q) w
      map_add' := fun q₁ q₂ => hGadd p hp q₁ q₂ w
      map_smul' := fun c q => hGsmul p hp c q w }
  refine ⟨LinearMap.toContinuousLinearMap Lq, ?_, fun q => rfl⟩
  have hG0 : ∀ p' ∈ B, ∀ w, G (p', 0) w = 0 := fun p' hp' w => by
    have := hGsmul p' hp' 0 0 w
    rwa [zero_smul, zero_smul] at this
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine IsLittleO.of_bound fun ε hε => ?_
  -- uniform estimate on the unit sphere
  have hsph : ∀ᶠ p' in 𝓝 p, ∀ q ∈ Metric.sphere (0 : P) 1, ‖G (p', q) w - G (p, q) w‖ < ε := by
    refine (isCompact_sphere (0 : P) 1).eventually_forall_of_forall_eventually
      (P := fun p' q => ‖G (p', q) w - G (p, q) w‖ < ε) fun q _ => ?_
    have hc : ContinuousAt (fun z : P × P => G (z.1, z.2) w - G (p, z.2) w) (p, q) := by
      have hc1 : ContinuousAt (fun z : P × P => G (z.1, z.2) w) (p, q) := by
        have h2 := hGc.continuousAt (x := ((p, q), w)) (IsOpen.mem_nhds
          ((hB.prod isOpen_univ).prod isOpen_univ) ⟨⟨hp, mem_univ _⟩, mem_univ _⟩)
        exact ContinuousAt.comp (g := fun z : (P × P) × Xs => G z.1 z.2)
          (f := fun z : P × P => (z, w)) h2 (continuous_id.prodMk continuous_const).continuousAt
      have hc2 : ContinuousAt (fun z : P × P => G (p, z.2) w) (p, q) := by
        have h2 := hGc.continuousAt (x := ((p, q), w)) (IsOpen.mem_nhds
          ((hB.prod isOpen_univ).prod isOpen_univ) ⟨⟨hp, mem_univ _⟩, mem_univ _⟩)
        exact ContinuousAt.comp (g := fun z : (P × P) × Xs => G z.1 z.2)
          (f := fun z : P × P => ((p, z.2), w)) h2 ((continuous_const.prodMk continuous_snd).prodMk
          continuous_const).continuousAt
      exact hc1.sub hc2
    have := hc (Metric.ball_mem_nhds _ hε)
    filter_upwards [this] with z hz
    simpa only [mem_preimage, Metric.mem_ball, dist_eq_norm, sub_self, sub_zero] using hz
  have hlin : ∀ᶠ p' in 𝓝 p, ∀ q : P, ‖G (p', q) w - G (p, q) w‖ ≤ ε * ‖q‖ := by
    filter_upwards [hsph, hB.mem_nhds hp] with p' hp' hp'B q
    by_cases hq0 : q = 0
    · rw [hq0, hG0 p' hp'B, hG0 p hp, sub_zero, norm_zero, norm_zero, mul_zero]
    · have hn : 0 < ‖q‖ := norm_pos_iff.2 hq0
      have hq1 : ‖q‖⁻¹ • q ∈ Metric.sphere (0 : P) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have e : q = ‖q‖ • (‖q‖⁻¹ • q) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      rw [e, hGsmul p' hp'B, hGsmul p hp, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos hn, ← e, mul_comm]
      exact mul_le_mul_of_nonneg_right (hp' _ hq1).le hn.le
  obtain ⟨r', hr', hball⟩ := Metric.mem_nhds_iff.1 hlin
  filter_upwards [Metric.ball_mem_nhds (0 : P) (lt_min hr hr')] with q hq
  rw [Metric.mem_ball, dist_zero_right] at hq
  have hqr : ‖q‖ < r := hq.trans_le (min_le_left _ _)
  have hqr' : ‖q‖ < r' := hq.trans_le (min_le_right _ _)
  change ‖F (p + q) w - F p w - G (p, q) w‖ ≤ ε * ‖q‖
  rw [hint q hqr w]
  have hconst : G (p, q) w = ∫ _t in (0 : ℝ)..1, G (p, q) w := by simp
  have hii : IntervalIntegrable (fun t => G (rp255_seg p q t, q) w) volume 0 1 :=
    ((hcont q hqr).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  rw [hconst, ← intervalIntegral.integral_sub hii intervalIntegrable_const]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε * ‖q‖) fun t _ => ?_).trans (by simp)
  exact hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (rp255_seg_norm_le t).trans_lt hqr') q

end GWMemoir.Reparam255
