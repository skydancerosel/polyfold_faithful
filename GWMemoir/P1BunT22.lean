import GWMemoir.P1BunT21
import GWMemoir.P1BunZ6

/-!
# Weak derivatives and `C¹` functions on a strip of the cylinder

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the spaces
`H^{m,δ}(ℝ × S¹)`, pp. 47–52) and (4.18) (p. 116), for the reading of the filled section in the
necks at a point of level `0`, where the sections are `C¹` off the nodal points and not smooth.

If `u ∈ L²(ℝ × S¹)` has the weak derivatives `g_s, g_t ∈ L²` and agrees almost everywhere on the
strip `(a, b) × S¹` with a function `F` which is `C¹` there and `1`-periodic in `t`, then
`g_s = ∂_s F`, `g_t = ∂_t F` almost everywhere on the strip (`GWMemoir.saQW_weak_local` is the
statement for a smooth `F`).

* `P1BvC1`: the `C¹` functions, periodic in `t`, vanishing for large `|s|`; they and their
  derivatives are in `L²` (`p1bv_memLp`), and the classical derivatives are the weak ones
  (`P1BvC1.weak_s`, `P1BvC1.weak_t`);
* **`p1bv_weak_local`**: the statement above;
* **`p1bv_val_glDbar`**: the weak `∂̄₀` of the glued reading of a chart on a tree of spheres is
  the pointwise one of a `C¹` function which represents the glued reading on a strip.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. `C¹` functions with bounded support in `s` -/

/-- `F` is `C¹`, `1`-periodic in `t` and vanishes for large `|s|`. -/
structure P1BvC1 (F : ℝ × ℝ → ℝ) : Prop where
  c1 : ContDiff ℝ 1 F
  per : ∀ s t, F (s, t + 1) = F (s, t)
  bdd : ∃ R, ∀ s t, R < |s| → F (s, t) = 0

/-- A continuous function, periodic in `t` and vanishing for large `|s|`, is in `Lᵖ`. -/
lemma p1bv_memLp {F : ℝ × ℝ → ℝ} (hc : Continuous F) (hp : ∀ s t, F (s, t + 1) = F (s, t))
    (hb : ∃ R, ∀ s t, R < |s| → F (s, t) = 0) (p : ENNReal) : MemLp F p cyl := by
  obtain ⟨R, hR⟩ := hb
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-R) R ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hc.continuousOn
  have hper : ∀ s t, F (s, Int.fract t) = F (s, t) := fun s t => by
    have h : Function.Periodic (fun t => F (s, t)) 1 := fun t => hp s t
    have := h.sub_int_mul_eq (x := t) (⌊t⌋)
    have e : Int.fract t = t - ⌊t⌋ * 1 := by rw [mul_one]; rfl
    rw [e]; exact this
  have hbd : ∀ x, ‖F x‖ ≤ max C 0 := by
    rintro ⟨s, t⟩
    by_cases hs : R < |s|
    · rw [hR s t hs]; simp
    · rw [← hper]
      have hm : ((s, Int.fract t) : ℝ × ℝ) ∈ Icc (-R) R ×ˢ Icc (0 : ℝ) 1 :=
        ⟨abs_le.1 (not_lt.1 hs), Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      exact (hC _ hm).trans (le_max_left _ _)
  have hS : MeasurableSet (Icc (-R) R ×ˢ (univ : Set ℝ)) :=
    measurableSet_Icc.prod MeasurableSet.univ
  rw [IsTest.eq_indicator hR, memLp_indicator_iff_restrict hS]
  exact MemLp.of_bound hc.aestronglyMeasurable _ (ae_of_all _ hbd)

namespace P1BvC1

variable {F : ℝ × ℝ → ℝ} (h : P1BvC1 F)
include h

lemma diff : Differentiable ℝ F := h.c1.differentiable (by simp)

lemma cont_ds : Continuous (Ds F) :=
  (h.c1.continuous_fderiv (by simp)).clm_apply continuous_const

lemma cont_dt : Continuous (Dt F) :=
  (h.c1.continuous_fderiv (by simp)).clm_apply continuous_const

lemma per_ds (s t : ℝ) : Ds F (s, t + 1) = Ds F (s, t) := by
  have := periodic_fderiv h.per (s, t)
  simp only [Prod.mk_add_mk, add_zero] at this
  simp only [Ds, this]

lemma per_dt (s t : ℝ) : Dt F (s, t + 1) = Dt F (s, t) := by
  have := periodic_fderiv h.per (s, t)
  simp only [Prod.mk_add_mk, add_zero] at this
  simp only [Dt, this]

lemma bdd_ds : ∃ R, ∀ s t, R < |s| → Ds F (s, t) = 0 := by
  obtain ⟨R, hR⟩ := h.bdd
  exact ⟨R, fun s t hs => by simp [Ds, fderiv_eq_zero_of_bdd hR (x := (s, t)) hs]⟩

lemma bdd_dt : ∃ R, ∀ s t, R < |s| → Dt F (s, t) = 0 := by
  obtain ⟨R, hR⟩ := h.bdd
  exact ⟨R, fun s t hs => by simp [Dt, fderiv_eq_zero_of_bdd hR (x := (s, t)) hs]⟩

lemma memLp (p : ENNReal) : MemLp F p cyl := p1bv_memLp h.c1.continuous h.per h.bdd p

lemma memLp_ds (p : ENNReal) : MemLp (Ds F) p cyl := p1bv_memLp h.cont_ds h.per_ds h.bdd_ds p

lemma memLp_dt (p : ENNReal) : MemLp (Dt F) p cyl := p1bv_memLp h.cont_dt h.per_dt h.bdd_dt p

/-- `∫ ∂_s F = 0`. -/
lemma integral_ds : ∫ x, Ds F x ∂cyl = 0 := by
  have hint : Integrable (Ds F) cyl := memLp_one_iff_integrable.1 (h.memLp_ds 1)
  rw [cyl, integral_prod_symm _ hint]
  have hcs : ∀ (f : ℝ × ℝ → ℝ), (∃ R, ∀ s t, R < |s| → f (s, t) = 0) → ∀ t,
      HasCompactSupport (fun s => f (s, t)) := by
    rintro f ⟨R', hR'⟩ t
    refine HasCompactSupport.intro (isCompact_Icc (a := -R') (b := R')) fun s hs => hR' s t ?_
    simp only [mem_Icc, not_and_or, not_le] at hs
    rw [lt_abs]
    rcases hs with hs | hs
    · right; linarith
    · left; exact hs
  have inner : ∀ t, ∫ s, Ds F (s, t) = 0 := fun t =>
    integral_eq_zero_of_hasDerivAt_of_integrable (fun s => hasDerivAt_s h.diff s t)
      ((h.cont_ds.comp (by fun_prop)).integrable_of_hasCompactSupport (hcs _ h.bdd_ds t))
      ((h.c1.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport (hcs _ h.bdd t))
  simp [inner]

/-- `∫ ∂_t F = 0`. -/
lemma integral_dt : ∫ x, Dt F x ∂cyl = 0 := by
  have hint : Integrable (Dt F) cyl := memLp_one_iff_integrable.1 (h.memLp_dt 1)
  rw [cyl, integral_prod _ hint]
  have inner : ∀ s, ∫ t in Ioc (0 : ℝ) 1, Dt F (s, t) = 0 := by
    intro s
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_t h.diff s t)
        ((h.cont_dt.comp (by fun_prop)).intervalIntegrable _ _)]
    have := h.per s 0
    rw [zero_add] at this
    rw [this, sub_self]
  simp [inner]

/-- The product with a test function. -/
lemma mul_test {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) : P1BvC1 fun x => F x * φ x where
  c1 := h.c1.mul (hφ.smooth.of_le (by simp))
  per s t := by simp only [h.per, hφ.periodic]
  bdd := by
    obtain ⟨R, hR⟩ := hφ.bddSupp
    exact ⟨R, fun s t hs => by simp [hR s t hs]⟩

/-- **`∂_s F` is the weak derivative.** -/
lemma weak_s : HasWeakDeriv 1 0 F (Ds F) := fun φ hφ => by
  simp only [CylinderSobolev.pD, Function.iterate_one, Function.iterate_zero, id]
  have hφd : Differentiable ℝ φ := hφ.smooth.differentiable (by simp)
  have h0 := (h.mul_test hφ).integral_ds
  have e : Ds (fun x => F x * φ x) = fun x => Ds F x * φ x + F x * Ds φ x :=
    funext (Ds_mul h.diff hφd)
  rw [e, integral_add (hφ.integrable_mul (h.memLp_ds 2)) (hφ.ds.integrable_mul (h.memLp 2))] at h0
  norm_num
  linarith

/-- **`∂_t F` is the weak derivative.** -/
lemma weak_t : HasWeakDeriv 0 1 F (Dt F) := fun φ hφ => by
  simp only [CylinderSobolev.pD, Function.iterate_one, Function.iterate_zero, id]
  have hφd : Differentiable ℝ φ := hφ.smooth.differentiable (by simp)
  have h0 := (h.mul_test hφ).integral_dt
  have e : Dt (fun x => F x * φ x) = fun x => Dt F x * φ x + F x * Dt φ x :=
    funext (Dt_mul h.diff hφd)
  rw [e, integral_add (hφ.integrable_mul (h.memLp_dt 2)) (hφ.dt.integrable_mul (h.memLp 2))] at h0
  norm_num
  linarith

end P1BvC1

/-! ## 2. The local statement -/

/-- `χ(s) F(s, t)` is `C¹` when `F` is `C¹` on `{s ∈ U}`, `U` open, and `tsupport χ ⊆ U`. -/
lemma p1bv_contDiff_mul {F : ℝ × ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F {x | x.1 ∈ U}) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hs : tsupport χ ⊆ U) : ContDiff ℝ 1 fun x : ℝ × ℝ => χ x.1 * F x := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x.1 ∈ U
  · exact ((hχ.comp contDiff_fst).contDiffAt).mul
      (hF.contDiffAt ((hU.preimage continuous_fst).mem_nhds hx))
  · have hx' : x.1 ∉ tsupport χ := fun h => hx (hs h)
    have hev : (fun y : ℝ × ℝ => χ y.1 * F y) =ᶠ[𝓝 x] fun _ => 0 := by
      have h1 : ∀ᶠ y in 𝓝 x, y.1 ∈ (tsupport χ)ᶜ :=
        continuous_fst.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport χ).isOpen_compl.mem_nhds hx')
      filter_upwards [h1] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- The local uniqueness on one strip `|s - c| < r`, `0 < r < ρ`, for a `C¹` function. -/
lemma p1bv_weak_local_ball {u gs gt F : ℝ × ℝ → ℝ} (hs : HasWeakDeriv 1 0 u gs)
    (ht : HasWeakDeriv 0 1 u gt) (hu : MemLp u 2 cyl) (hgs : MemLp gs 2 cyl)
    (hgt : MemLp gt 2 cyl) {c ρ r : ℝ} (hr : 0 < r) (hrρ : r < ρ)
    (hF : ContDiffOn ℝ 1 F {x | x.1 ∈ ball c ρ}) (hper : ∀ s t, F (s, t + 1) = F (s, t))
    (hae : ∀ᵐ x ∂cyl, x.1 ∈ ball c ρ → u x = F x) :
    ∀ᵐ x ∂cyl, x.1 ∈ ball c r → gs x = Ds F x ∧ gt x = Dt F x := by
  set r1 := r + (ρ - r) / 4
  set r2 := r + (ρ - r) / 2
  set r3 := r + 3 * (ρ - r) / 4
  have h1 : r < r1 := by simp only [r1]; linarith
  have h2 : r2 < r3 := by simp only [r2, r3]; linarith
  let χ : ContDiffBump c := ⟨r, r1, hr, h1⟩
  let χt : ContDiffBump c := ⟨r2, r3, by simp only [r2]; linarith, h2⟩
  have hχc : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contDiff
  have hχtc : ContDiff ℝ 1 (χt : ℝ → ℝ) := χt.contDiff
  have hχ'c : ContDiff ℝ ∞ (deriv (χ : ℝ → ℝ)) := hχc.iterate_deriv 1
  have hsupp : ∀ s, s ∈ tsupport (χ : ℝ → ℝ) → χt s = 1 ∧ s ∈ ball c ρ := by
    intro s hs'
    rw [χ.tsupport_eq] at hs'
    have hd : dist s c ≤ r1 := hs'
    refine ⟨χt.one_of_mem_closedBall ?_, ?_⟩
    · change dist s c ≤ r2
      simp only [r1, r2] at hd ⊢; linarith
    · change dist s c < ρ
      simp only [r1] at hd; linarith
  have hsuppχ : ∀ s, χ s ≠ 0 → χt s = 1 ∧ s ∈ ball c ρ := fun s h =>
    hsupp s (subset_tsupport _ h)
  have hsuppχ' : ∀ s, deriv (χ : ℝ → ℝ) s ≠ 0 → χt s = 1 ∧ s ∈ ball c ρ := fun s h =>
    hsupp s (support_deriv_subset h)
  set Ft : ℝ × ℝ → ℝ := fun x => χt x.1 * F x with hFt
  have hT : P1BvC1 Ft := by
    refine ⟨p1bv_contDiff_mul isOpen_ball hF hχtc ?_, fun s t => ?_, ⟨|c| + r3, fun s t hst => ?_⟩⟩
    · rw [χt.tsupport_eq]
      intro s hs'
      have hd : dist s c ≤ r3 := hs'
      change dist s c < ρ
      simp only [r3] at hd; linarith
    · simp only [hFt, hper]
    · have hn : s ∉ support (χt : ℝ → ℝ) := by
        rw [χt.support_eq]
        intro hb
        have hd : dist s c < r3 := hb
        rw [Real.dist_eq] at hd
        have := abs_sub_abs_le_abs_sub s c
        linarith
      simp only [hFt, notMem_support.1 hn, zero_mul]
  have hE : (fun x : ℝ × ℝ => χ x.1 * u x) =ᵐ[cyl] fun x => χ x.1 * Ft x := by
    filter_upwards [hae] with x hx
    by_cases h : χ x.1 = 0
    · rw [h, zero_mul, zero_mul]
    · obtain ⟨h1', h2'⟩ := hsuppχ _ h
      simp only [hFt, h1', one_mul, hx h2']
  have hk : HasCompactSupport (χ : ℝ → ℝ) := χ.hasCompactSupport
  have W1 := hs.mul_s hu hgs hχc
  have W2 := hT.weak_s.mul_s (hT.memLp 2) (hT.memLp_ds 2) hχc
  have W2' := W2.congr_ae hE.symm (ae_eq_refl _)
  have Us := W1.ae_eq W2'
    ((saQW_memLp_mul hu hχ'c.continuous hk.deriv).add (saQW_memLp_mul hgs hχc.continuous hk))
    ((saQW_memLp_mul (hT.memLp 2) hχ'c.continuous hk.deriv).add
      (saQW_memLp_mul (hT.memLp_ds 2) hχc.continuous hk))
  have V1 := ht.mul_s_t hχc
  have V2 := hT.weak_t.mul_s_t hχc
  have V2' := V2.congr_ae hE.symm (ae_eq_refl _)
  have Ut := V1.ae_eq V2' (saQW_memLp_mul hgt hχc.continuous hk)
    (saQW_memLp_mul (hT.memLp_dt 2) hχc.continuous hk)
  filter_upwards [Us, Ut] with x e1 e2 hx
  have hx1 : χ x.1 = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hx)
  have hev1 : (χ : ℝ → ℝ) =ᶠ[𝓝 x.1] fun _ => 1 := by
    filter_upwards [isOpen_ball.mem_nhds hx] with s hs'
    exact χ.one_of_mem_closedBall (ball_subset_closedBall hs')
  have hx2 : deriv (χ : ℝ → ℝ) x.1 = 0 := by rw [hev1.deriv_eq, deriv_const]
  have hev2 : Ft =ᶠ[𝓝 x] F := by
    have hb : ball c r ⊆ closedBall c r2 := by
      refine (ball_subset_closedBall).trans (closedBall_subset_closedBall ?_)
      simp only [r2]; linarith
    filter_upwards [(isOpen_ball.preimage continuous_fst).mem_nhds hx] with y hy
    simp only [hFt, χt.one_of_mem_closedBall (hb hy), one_mul]
  have hd : fderiv ℝ Ft x = fderiv ℝ F x := hev2.fderiv_eq
  simp only [hx1, hx2, zero_mul, one_mul, zero_add] at e1 e2
  refine ⟨e1.trans ?_, e2.trans ?_⟩
  · simp only [Ds, hd]
  · simp only [Dt, hd]

/-- **Local uniqueness of weak derivatives on a strip, for a `C¹` function.** -/
theorem p1bv_weak_local {u gs gt F : ℝ × ℝ → ℝ} (hs : HasWeakDeriv 1 0 u gs)
    (ht : HasWeakDeriv 0 1 u gt) (hu : MemLp u 2 cyl) (hgs : MemLp gs 2 cyl)
    (hgt : MemLp gt 2 cyl) {a b : ℝ} (hab : a < b) (hF : ContDiffOn ℝ 1 F {x | x.1 ∈ Ioo a b})
    (hper : ∀ s t, F (s, t + 1) = F (s, t)) (hae : ∀ᵐ x ∂cyl, x.1 ∈ Ioo a b → u x = F x) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo a b → gs x = Ds F x ∧ gt x = Dt F x := by
  set c := (a + b) / 2
  set ρ := (b - a) / 2
  have hρ : 0 < ρ := by simp only [ρ]; linarith
  have hball : ball c ρ = Ioo a b := by
    rw [Real.ball_eq_Ioo]
    congr 1 <;> simp only [c, ρ] <;> ring
  rw [← hball] at hF hae ⊢
  have key : ∀ n : ℕ, ∀ᵐ x ∂cyl, x.1 ∈ ball c (ρ - ρ / (n + 2)) →
      gs x = Ds F x ∧ gt x = Dt F x := by
    intro n
    have hn : (0 : ℝ) < n + 2 := by positivity
    have h1 : ρ / (n + 2) < ρ := div_lt_self hρ (by linarith)
    exact p1bv_weak_local_ball hs ht hu hgs hgt (by linarith) (by linarith [div_pos hρ hn]) hF
      hper hae
  filter_upwards [ae_all_iff.2 key] with x hx hxb
  have hd : dist x.1 c < ρ := hxb
  obtain ⟨n, hn⟩ := exists_nat_gt (ρ / (ρ - dist x.1 c))
  refine hx n ?_
  change dist x.1 c < ρ - ρ / (n + 2)
  have hpos : 0 < ρ - dist x.1 c := by linarith
  have hn2 : (0 : ℝ) < n + 2 := by positivity
  have : ρ / (n + 2) < ρ - dist x.1 c := by
    rw [div_lt_iff₀ hn2]
    rw [div_lt_iff₀ hpos] at hn
    nlinarith
  linarith

/-! ## 3. The weak `∂̄₀` of the glued reading -/

section Glue

open Neck (isCutoff_stdCutoff)

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

local notation "NN" => Fin (Module.finrank ℝ E2)

/-- **The weak `∂̄₀` of the glued reading is the pointwise one**, on a strip where the glued
reading of `v` agrees almost everywhere with `C¹` functions `F_l`, `1`-periodic in `t`. -/
theorem p1bv_val_glDbar (J₀ : E2 →L[ℝ] E2) {a b : ℝ} (hab : a < b) (R ϑ : ℝ)
    (jx jy : Fin C.A.nn) (v : (blocks C.A C.δ C.h0 C.hmono) 0) (F : NN → ℝ × ℝ → ℝ)
    (hF : ∀ l, ContDiffOn ℝ 1 (F l) {x | x.1 ∈ Ioo a b})
    (hper : ∀ l s t, F l (s, t + 1) = F l (s, t))
    (hae : ∀ l, ∀ᵐ x ∂cyl, x.1 ∈ Ioo a b →
      H.val (ntSmGlGlueW C.δ C.h0 C.hmono isCutoff_stdCutoff R ϑ jx jy 0 l v) x = F l x)
    (k : NN) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo a b →
      valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0) (ntSmGlDbar C.δ C.h0 C.hmono 0 J₀
        (ntSmGlGlueW C.δ C.h0 C.hmono isCutoff_stdCutoff R ϑ jx jy 0) k v) x =
        Ds (F k) x + ∑ l, Jm J₀ k l * Dt (F l) x := by
  set u := ntSmGlGlueW C.δ C.h0 C.hmono isCutoff_stdCutoff R ϑ jx jy 0
  have hloc : ∀ l, ∀ᵐ x ∂cyl, x.1 ∈ Ioo a b →
      valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0) (dHL C.δ C.h0 C.hmono 0 0 (u l v)) x =
        Ds (F l) x ∧
      valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0) (dHL C.δ C.h0 C.hmono 0 1 (u l v)) x =
        Dt (F l) x := fun l =>
    p1bv_weak_local (hasWeakDeriv_dHL_s C.δ C.h0 C.hmono 0 _)
      (hasWeakDeriv_dHL_t C.δ C.h0 C.hmono 0 _) (Lp.memLp _) (Lp.memLp _) (Lp.memLp _)
      hab (hF l) (hper l) (hae l)
  filter_upwards [ntc_val_glDbar C J₀ u k v, ae_all_iff.2 hloc] with x h1 h2 hx
  rw [h1, (h2 k hx).1]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [(h2 l hx).2]

end Glue

end GWMemoir
