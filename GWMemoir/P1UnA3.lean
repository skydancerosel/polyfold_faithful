import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The Poincaré inequality on a square, and Dirichlet's principle for a form

* **`p1ua_poincare`**: on a closed square `Q` of half side `r` in `ℂ` a function `f` which is `C¹`
  near `Q` differs from a constant `c` by at most `8 r² ∫_Q |∇f|²` in the square of the `L²` norm.
* **`p1ua_riesz`**: let `D` be a symmetric bilinear form on a real vector
  space and `ℓ` a linear functional with `2 ℓ(v) ≤ D(v, v) + K`.  Then there is a sequence `φ_n`,
  Cauchy for `D`, with `D(φ_n, v) → ℓ(v)` for all `v`: a minimizing sequence of `D(v, v) - 2 ℓ(v)`.
-/

set_option maxSynthPendingDepth 3

open scoped ContDiff Topology
open Set Function Filter MeasureTheory
open Complex (I)

noncomputable section

namespace GWMemoir

/-! ## 1. The inequality on an interval -/

/-- The square of an integral is at most the length times the integral of the square. -/
lemma p1ua_sq_integral_le {α β : ℝ} (hab : α ≤ β) {h : ℝ → ℝ} (hc : ContinuousOn h (Icc α β)) :
    (∫ t in α..β, h t) ^ 2 ≤ (β - α) * ∫ t in α..β, h t ^ 2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hu : uIcc α β = Icc α β := uIcc_of_le hab
  have i1 : IntervalIntegrable h volume α β := (hu ▸ hc).intervalIntegrable
  have i2 : IntervalIntegrable (fun t => h t ^ 2) volume α β :=
    (hu ▸ hc.pow 2 : ContinuousOn (fun t => h t ^ 2) (uIcc α β)).intervalIntegrable
  set A := ∫ t in α..β, h t with hA
  set B := ∫ t in α..β, h t ^ 2 with hB
  set L := β - α with hL
  have hLp : 0 < L := sub_pos.2 hlt
  have h0 : 0 ≤ ∫ t in α..β, (h t - A / L) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  have e : ∫ t in α..β, (h t - A / L) ^ 2 = B - A ^ 2 / L := by
    have e1 : (fun t => (h t - A / L) ^ 2) =
        fun t => h t ^ 2 - 2 * (A / L) * h t + (A / L) ^ 2 := by funext t; ring
    rw [e1, intervalIntegral.integral_add (i2.sub (i1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub i2 (i1.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, ← hA, ← hB, smul_eq_mul, ← hL]
    field_simp; ring
  rw [e, sub_nonneg, div_le_iff₀ hLp] at h0
  linarith

/-- The oscillation of a `C¹` function on an interval. -/
lemma p1ua_osc {α β : ℝ} {g g' : ℝ → ℝ} (hg : ∀ t ∈ Icc α β, HasDerivAt g (g' t) t)
    (hc : ContinuousOn g' (Icc α β)) {s t : ℝ} (hs : s ∈ Icc α β) (ht : t ∈ Icc α β) :
    (g s - g t) ^ 2 ≤ (β - α) * ∫ x in Icc α β, g' x ^ 2 := by
  wlog hst : t ≤ s generalizing s t
  · rw [← neg_sub, neg_sq]; exact this ht hs (not_le.1 hst).le
  have hsub : Icc t s ⊆ Icc α β := Icc_subset_Icc ht.1 hs.2
  have h1 : ∫ x in t..s, g' x = g s - g t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hg x (hsub (by rwa [uIcc_of_le hst] at hx)))
      ((hc.mono (by rw [uIcc_of_le hst]; exact hsub)).intervalIntegrable)
  have h2 := p1ua_sq_integral_le hst (hc.mono hsub)
  rw [h1, intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc] at h2
  have h3 : ∫ x in Icc t s, g' x ^ 2 ≤ ∫ x in Icc α β, g' x ^ 2 :=
    setIntegral_mono_set ((hc.pow 2).integrableOn_compact isCompact_Icc)
      (Eventually.of_forall fun x => sq_nonneg _) hsub.eventuallyLE
  have h4 : 0 ≤ ∫ x in Icc t s, g' x ^ 2 := integral_nonneg fun x => sq_nonneg _
  calc _ ≤ (s - t) * ∫ x in Icc t s, g' x ^ 2 := h2
    _ ≤ (β - α) * ∫ x in Icc α β, g' x ^ 2 :=
      mul_le_mul (by linarith [hs.2, ht.1]) h3 h4 (by linarith [hs.2, ht.1, hst])

/-! ## 2. The inequality on a square -/

/-- The Poincaré inequality on a product of two intervals of equal length `2 r`. -/
lemma p1ua_poincare_prod {α β α' β' r : ℝ} (hr : 0 < r) (h1 : β - α = 2 * r)
    (h2 : β' - α' = 2 * r) {G Gx Gy : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (Icc α β ×ˢ Icc α' β'))
    (hx : ∀ p ∈ Icc α β ×ˢ Icc α' β', HasDerivAt (fun t => G (t, p.2)) (Gx p) p.1)
    (hy : ∀ p ∈ Icc α β ×ˢ Icc α' β', HasDerivAt (fun t => G (p.1, t)) (Gy p) p.2)
    (hxc : ContinuousOn Gx (Icc α β ×ˢ Icc α' β')) (hyc : ContinuousOn Gy (Icc α β ×ˢ Icc α' β')) :
    ∃ c, ∫ p in Icc α β ×ˢ Icc α' β', (G p - c) ^ 2 ≤
      8 * r ^ 2 * ∫ p in Icc α β ×ˢ Icc α' β', (Gx p ^ 2 + Gy p ^ 2) := by
  set J := Icc α β with hJ
  set J' := Icc α' β' with hJ'
  have hK : IsCompact (J ×ˢ J') := isCompact_Icc.prod isCompact_Icc
  have ix : IntegrableOn (fun p => Gx p ^ 2) (J ×ˢ J') := (hxc.pow 2).integrableOn_compact hK
  have iy : IntegrableOn (fun p => Gy p ^ 2) (J ×ˢ J') := (hyc.pow 2).integrableOn_compact hK
  have vJ : volume.real J = 2 * r := by
    rw [hJ, Real.volume_real_Icc_of_le (by linarith), h1]
  have vJ' : volume.real J' = 2 * r := by
    rw [hJ', Real.volume_real_Icc_of_le (by linarith), h2]
  -- a good vertical line
  set B : ℝ → ℝ := fun x => ∫ y in J', Gy (x, y) ^ 2 with hB
  have ry : ((volume : Measure ℝ).prod volume).restrict (J ×ˢ J') =
      (volume.restrict J).prod (volume.restrict J') := (Measure.prod_restrict _ _).symm
  have iy' : Integrable (fun p : ℝ × ℝ => Gy p ^ 2)
      ((volume.restrict J).prod (volume.restrict J')) := by
    rw [← ry]; exact iy
  have ix' : Integrable (fun p : ℝ × ℝ => Gx p ^ 2)
      ((volume.restrict J).prod (volume.restrict J')) := by
    rw [← ry]; exact ix
  have eB : ∫ p in J ×ˢ J', Gy p ^ 2 = ∫ x in J, B x := by
    rw [Measure.volume_eq_prod, ry, integral_prod _ iy']
  obtain ⟨x₀, hx₀, hx₀B⟩ : ∃ x ∈ J, B x ≤ ⨍ x in J, B x := by
    refine exists_le_setAverage ?_ isCompact_Icc.measure_lt_top.ne iy'.integral_prod_left
    rw [hJ, Real.volume_Icc, h1]; simp [hr]
  have hx₀B' : 2 * r * B x₀ ≤ ∫ p in J ×ˢ J', Gy p ^ 2 := by
    rw [setAverage_eq, vJ, smul_eq_mul, ← eB, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hx₀B
    linarith
  have hy₀ : α' ∈ J' := left_mem_Icc.2 (by linarith)
  set A : ℝ → ℝ := fun y => ∫ x in J, Gx (x, y) ^ 2 with hA
  have eA : ∫ p in J ×ˢ J', A p.2 = 2 * r * ∫ p in J ×ˢ J', Gx p ^ 2 := by
    have e1 : ∫ p in J ×ˢ J', Gx p ^ 2 = ∫ y in J', A y := by
      rw [Measure.volume_eq_prod, ry, integral_prod_symm _ ix']
    rw [e1, Measure.volume_eq_prod, ry]
    have := integral_prod_mul (μ := (volume : Measure ℝ).restrict J)
      (ν := (volume : Measure ℝ).restrict J') (fun _ => (1 : ℝ)) A
    simp only [one_mul] at this
    rw [this]
    simp [vJ]
  have iA : IntegrableOn (fun p : ℝ × ℝ => A p.2) (J ×ˢ J') := by
    rw [IntegrableOn, Measure.volume_eq_prod, ry]
    have := (integrable_const (1 : ℝ) (μ := (volume : Measure ℝ).restrict J)).mul_prod
      ix'.integral_prod_right
    simpa using this
  refine ⟨G (x₀, α'), ?_⟩
  have key : ∀ p ∈ J ×ˢ J', (G p - G (x₀, α')) ^ 2 ≤ 4 * r * A p.2 + 4 * r * B x₀ := by
    rintro ⟨x, y⟩ ⟨hxJ, hyJ⟩
    simp only at hxJ hyJ
    have k1 := p1ua_osc (g := fun t => G (t, y)) (g' := fun t => Gx (t, y))
      (fun t ht => hx (t, y) ⟨ht, hyJ⟩)
      (hxc.comp (by fun_prop) fun t ht => ⟨ht, hyJ⟩) hxJ hx₀
    have k2 := p1ua_osc (g := fun t => G (x₀, t)) (g' := fun t => Gy (x₀, t))
      (fun t ht => hy (x₀, t) ⟨hx₀, ht⟩)
      (hyc.comp (by fun_prop) fun t ht => ⟨hx₀, ht⟩) hyJ hy₀
    rw [h1] at k1
    rw [h2] at k2
    change _ ≤ 2 * r * A y at k1
    change _ ≤ 2 * r * B x₀ at k2
    change (G (x, y) - G (x₀, α')) ^ 2 ≤ 4 * r * A y + 4 * r * B x₀
    nlinarith [sq_nonneg ((G (x, y) - G (x₀, y)) - (G (x₀, y) - G (x₀, α')))]
  have vol : volume.real (J ×ˢ J') = 2 * r * (2 * r) := by
    rw [Measure.volume_eq_prod, measureReal_prod_prod, vJ, vJ']
  calc ∫ p in J ×ˢ J', (G p - G (x₀, α')) ^ 2
      ≤ ∫ p in J ×ˢ J', (4 * r * A p.2 + 4 * r * B x₀) := by
        refine setIntegral_mono_on (((hG.sub continuousOn_const).pow 2).integrableOn_compact hK)
          ((iA.const_mul _).add (integrableOn_const hK.measure_lt_top.ne))
          (measurableSet_Icc.prod measurableSet_Icc) key
    _ = 4 * r * (2 * r * ∫ p in J ×ˢ J', Gx p ^ 2) + 2 * r * (2 * r) * (4 * r * B x₀) := by
        rw [integral_add (iA.const_mul _) (integrableOn_const hK.measure_lt_top.ne),
          integral_const_mul, eA, setIntegral_const, vol, smul_eq_mul]
    _ ≤ 8 * r ^ 2 * ∫ p in J ×ˢ J', (Gx p ^ 2 + Gy p ^ 2) := by
        rw [integral_add ix iy]
        nlinarith [mul_le_mul_of_nonneg_left hx₀B' (show 0 ≤ 8 * r ^ 2 by positivity)]

/-- The closed square of half side `r` at `a`. -/
def p1uaSq (a : ℂ) (r : ℝ) : Set ℂ :=
  Icc (a.re - r) (a.re + r) ×ℂ Icc (a.im - r) (a.im + r)

lemma p1ua_sq_compact (a : ℂ) (r : ℝ) : IsCompact (p1uaSq a r) :=
  isCompact_Icc.reProdIm isCompact_Icc

lemma p1ua_sq_measurable (a : ℂ) (r : ℝ) : MeasurableSet (p1uaSq a r) :=
  (p1ua_sq_compact a r).isClosed.measurableSet

lemma p1ua_mem_sq {a z : ℂ} {r : ℝ} : z ∈ p1uaSq a r ↔ |z.re - a.re| ≤ r ∧ |z.im - a.im| ≤ r := by
  simp only [p1uaSq, Complex.mem_reProdIm, mem_Icc, abs_le]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma p1ua_ball_sub_sq (a : ℂ) (r : ℝ) : Metric.closedBall a r ⊆ p1uaSq a r := fun z hz => by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  rw [p1ua_mem_sq, ← Complex.sub_re, ← Complex.sub_im]
  exact ⟨(Complex.abs_re_le_norm _).trans hz, (Complex.abs_im_le_norm _).trans hz⟩

lemma p1ua_sq_sub_ball {a : ℂ} {r : ℝ} : p1uaSq a r ⊆ Metric.closedBall a (2 * r) := fun z hz => by
  rw [Metric.mem_closedBall, dist_eq_norm]
  rw [p1ua_mem_sq, ← Complex.sub_re, ← Complex.sub_im] at hz
  linarith [Complex.norm_le_abs_re_add_abs_im (z - a), hz.1, hz.2]

/-- `|∇f|²` at `z`. -/
def p1uaE (f : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ f z 1 ^ 2 + fderiv ℝ f z I ^ 2

/-- **The Poincaré inequality on a square.** -/
theorem p1ua_poincare {f : ℂ → ℝ} {a : ℂ} {r : ℝ} (hr : 0 < r) {V : Set ℂ} (hV : IsOpen V)
    (hQ : p1uaSq a r ⊆ V) (hf : ContDiffOn ℝ 1 f V) :
    ∃ c, ∫ z in p1uaSq a r, (f z - c) ^ 2 ≤ 8 * r ^ 2 * ∫ z in p1uaSq a r, p1uaE f z := by
  set e := Complex.measurableEquivRealProd with he
  set R : Set (ℝ × ℝ) := Icc (a.re - r) (a.re + r) ×ˢ Icc (a.im - r) (a.im + r) with hR
  have hpre : e ⁻¹' R = p1uaSq a r := by ext z; rfl
  have hes : ∀ p : ℝ × ℝ, e.symm p = p.1 + p.2 * I := fun p => by
    apply Complex.ext <;> simp [he, Complex.measurableEquivRealProd]
  have cov : ∀ g : ℂ → ℝ, ∫ z in p1uaSq a r, g z = ∫ p in R, g (p.1 + p.2 * I) := fun g => by
    have := (Complex.volume_preserving_equiv_real_prod).setIntegral_preimage_emb
      e.measurableEmbedding (fun p => g (e.symm p)) R
    rw [hpre] at this
    simp only [MeasurableEquiv.symm_apply_apply, ← he] at this
    rw [this]
    simp only [hes]
  have hmem : ∀ p ∈ R, ((p.1 : ℂ) + p.2 * I) ∈ V := fun p hp => hQ (by
    rw [← hpre, mem_preimage, ← hes, MeasurableEquiv.apply_symm_apply]; exact hp)
  have hT : Continuous fun p : ℝ × ℝ => ((p.1 : ℂ) + p.2 * I) := by fun_prop
  have hd : ∀ p ∈ R, HasFDerivAt f (fderiv ℝ f (p.1 + p.2 * I)) (p.1 + p.2 * I) := fun p hp =>
    ((hf.contDiffAt (hV.mem_nhds (hmem p hp))).differentiableAt (by simp)).hasFDerivAt
  have hc : ∀ v : ℂ, ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ f (p.1 + p.2 * I) v) R := fun v =>
    (((hf.continuousOn_fderiv_of_isOpen hV (by simp)).clm_apply continuousOn_const).comp
      hT.continuousOn hmem)
  obtain ⟨c, h⟩ := p1ua_poincare_prod (G := fun p => f (p.1 + p.2 * I))
    (Gx := fun p => fderiv ℝ f (p.1 + p.2 * I) 1) (Gy := fun p => fderiv ℝ f (p.1 + p.2 * I) I) hr
    (by ring : a.re + r - (a.re - r) = 2 * r) (by ring : a.im + r - (a.im - r) = 2 * r)
    (hf.continuousOn.comp hT.continuousOn hmem)
    (fun p hp => by
      have h1 : HasDerivAt (fun t : ℝ => ((t : ℂ) + p.2 * I)) 1 p.1 :=
        (HasDerivAt.ofReal_comp (hasDerivAt_id p.1)).add_const _
      exact (hd p hp).comp_hasDerivAt p.1 h1)
    (fun p hp => by
      have h1 : HasDerivAt (fun t : ℝ => ((p.1 : ℂ) + t * I)) I p.2 := by
        have := ((HasDerivAt.ofReal_comp (hasDerivAt_id p.2)).mul_const I).const_add (p.1 : ℂ)
        simpa using this
      exact (hd p hp).comp_hasDerivAt p.2 h1) (hc 1) (hc I)
  exact ⟨c, by rw [cov, cov]; exact h⟩

/-! ## 3. Dirichlet's principle -/

/-- **Dirichlet's principle for a symmetric form**, bounded below in the sense of `hl`. -/
theorem p1ua_riesz {V : Type*} [AddCommGroup V] [Module ℝ V] (D : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hs : ∀ v w, D v w = D w v) (l : V →ₗ[ℝ] ℝ) {K : ℝ}
    (hl : ∀ v, 2 * l v ≤ D v v + K) :
    ∃ φ : ℕ → V, (∀ n m : ℕ, D (φ n - φ m) (φ n - φ m) ≤ 2 / (n + 1) + 2 / (m + 1)) ∧
      ∀ v, Tendsto (fun n => D (φ n) v) atTop (𝓝 (l v)) := by
  set J : V → ℝ := fun v => D v v - 2 * l v with hJ
  have hb : ∀ v, -K ≤ J v := fun v => by
    have h1 := hl v
    simp only [hJ]
    linarith
  have hbdd : BddBelow (range J) := ⟨-K, by rintro _ ⟨v, rfl⟩; exact hb v⟩
  set μ := ⨅ v, J v with hμ
  have hle : ∀ v, μ ≤ J v := fun v => ciInf_le hbdd v
  have hex : ∀ n : ℕ, ∃ v, J v < μ + 1 / (n + 1) := fun n =>
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (by positivity))
  choose φ hφ using hex
  refine ⟨φ, fun n m => ?_, fun v => ?_⟩
  · have h1 := hle ((1 / 2 : ℝ) • (φ n + φ m))
    have h2 := hφ n
    have h3 := hφ m
    simp only [hJ, map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, smul_eq_mul] at h1 h2 h3 ⊢
    rw [hs (φ m) (φ n)] at h1 ⊢
    have e1 : (2 : ℝ) / (n + 1) = 2 * (1 / (n + 1)) := by ring
    have e2 : (2 : ℝ) / (m + 1) = 2 * (1 / (m + 1)) := by ring
    rw [e1, e2]
    linarith
  · have key : ∀ n : ℕ, (D (φ n) v - l v) ^ 2 ≤ D v v * (1 / (n + 1)) := fun n => by
      have hq : ∀ t : ℝ, 0 ≤ D v v * (t * t) + 2 * (D (φ n) v - l v) * t + 1 / (n + 1) :=
          fun t => by
        have h1 := hle (φ n + t • v)
        have h2 := hφ n
        simp only [hJ, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
          smul_eq_mul] at h1 h2
        rw [hs v (φ n)] at h1
        nlinarith
      have := discrim_le_zero hq
      rw [discrim] at this
      nlinarith
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun n : ℕ => √(D v v * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (D v v)
      rw [mul_zero] at this
      simpa using this.sqrt
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h1
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (key n)

end GWMemoir
