import GWMemoir.GluingUniformEst
import GWMemoir.SobolevAlgebra
import GWMemoir.NeckModelsSolve
import GWMemoir.ScSmoothHatShift

/-!
# The intrinsic norm on `Z_a`, part 1: pieces of the higher-order reflection

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 and §4.3 (p. 107).

The extension operator of `GWMemoir.ZaNormExt` glues a test function `φ` on `[0, R] × S¹` to
the higher-order reflections `∑_j c_j φ(-λ_j s, t)` (Hestenes) across `s = 0` and `s = R`.  This
file collects the pieces.

* `zaN_hwd_hs`: for a test function `D` whose derivatives `∂_s^i ∂_t^b D`, `i < a`, vanish on
  `{c} × S¹`, the weak derivative `∂_s^a ∂_t^b` of `1_{s > c} D` is `1_{s > c} ∂_s^a ∂_t^b D`
  (integration by parts on the half-line, the boundary terms vanish).
* `zaN_pD_eqOn`: classical derivatives are local.
* `zaN_pD_comp_L`: `∂_s^a ∂_t^b (φ(A - λ s, t)) = (-λ)^a (∂_s^a ∂_t^b φ)(A - λ s, t)`.
* `zaN_coef_spec`: the Hestenes coefficients, `∑_j c_j (-λ_j)^i = 1` for `i < k`, `λ_j = j + 1`
  (an invertible Vandermonde system).
* `zaN_cut`: a cut-off independent of `R`, `1` on `|s| ≤ ε/2`, `0` on `|s| ≥ ε`, `ε = 1/(k+1)`.
-/

open Set Filter Topology MeasureTheory Finset
open scoped ENNReal NNReal ContDiff
open Polyfold Polyfold.CylinderSobolev

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. Weak derivatives of `1_{s > c} D` -/

/-- The half-strip `{s > c}`. -/
def zaN_hs (c : ℝ) : Set (ℝ × ℝ) := {x | c < x.1}

lemma zaN_measurableSet_hs (c : ℝ) : MeasurableSet (zaN_hs c) :=
  measurableSet_lt measurable_const measurable_fst

lemma zaN_hs_apply (c : ℝ) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    (zaN_hs c).indicator f x = if c < x.1 then f x else 0 := by
  unfold zaN_hs; simp [indicator]

lemma zaN_hasCompactSupport_slice {f : ℝ × ℝ → ℝ} (hf : IsTest f) (t : ℝ) :
    HasCompactSupport (fun s => f (s, t)) := by
  obtain ⟨R', hR'⟩ := hf.bddSupp
  refine HasCompactSupport.intro (isCompact_Icc (a := -R') (b := R')) fun s hs => hR' s t ?_
  simp only [Set.mem_Icc, not_and_or, not_le] at hs
  rw [lt_abs]
  rcases hs with hs | hs
  · right; linarith
  · left; exact hs

/-- `∫_{s > c} ∂_t Θ = 0` (periodicity in `t`). -/
lemma zaN_integral_hs_dt {Θ : ℝ × ℝ → ℝ} (h : IsTest Θ) (c : ℝ) :
    ∫ x, (zaN_hs c).indicator (Dt Θ) x ∂cyl = 0 := by
  have hint : Integrable ((zaN_hs c).indicator (Dt Θ)) cyl :=
    (memLp_one_iff_integrable.1 (h.dt.memLp 1)).indicator (zaN_measurableSet_hs c)
  rw [cyl, integral_prod _ hint]
  have hd : Differentiable ℝ Θ := h.smooth.differentiable (by simp)
  have inner : ∀ s, ∫ t in Ioc (0 : ℝ) 1, (zaN_hs c).indicator (Dt Θ) (s, t) = 0 := by
    intro s
    have e : (fun t => (zaN_hs c).indicator (Dt Θ) (s, t)) =
        fun t => if c < s then Dt Θ (s, t) else 0 := funext fun t => zaN_hs_apply c _ _
    rw [e]
    split_ifs with hs
    · rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_t hd s t)
          ((h.dt.smooth.continuous.comp (by fun_prop)).intervalIntegrable _ _)]
      have := h.periodic s 0
      rw [zero_add] at this
      rw [this, sub_self]
    · simp
  simp [inner]

/-- `∫_{s > c} ∂_s Θ = 0` when `Θ = 0` on `{c} × S¹`. -/
lemma zaN_integral_hs_ds {Θ : ℝ × ℝ → ℝ} (h : IsTest Θ) (c : ℝ) (h0 : ∀ t, Θ (c, t) = 0) :
    ∫ x, (zaN_hs c).indicator (Ds Θ) x ∂cyl = 0 := by
  have hint : Integrable ((zaN_hs c).indicator (Ds Θ)) cyl :=
    (memLp_one_iff_integrable.1 (h.ds.memLp 1)).indicator (zaN_measurableSet_hs c)
  rw [cyl, integral_prod_symm _ hint]
  have hd : Differentiable ℝ Θ := h.smooth.differentiable (by simp)
  have inner : ∀ t, ∫ s, (zaN_hs c).indicator (Ds Θ) (s, t) = 0 := by
    intro t
    have e : (fun s => (zaN_hs c).indicator (Ds Θ) (s, t)) =
        (Ioi c).indicator (fun s => Ds Θ (s, t)) := by
      funext s
      rw [zaN_hs_apply]
      simp only [indicator, Set.mem_Ioi]
    rw [e, integral_indicator measurableSet_Ioi]
    obtain ⟨R, hR⟩ := h.bddSupp
    have hlim : Tendsto (fun s => Θ (s, t)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (max R 0)] with s hs
      refine (hR s t ?_).symm
      rw [abs_of_pos (lt_of_le_of_lt (le_max_right _ _) hs)]
      exact lt_of_le_of_lt (le_max_left _ _) hs
    rw [integral_Ioi_of_hasDerivAt_of_tendsto (f := fun s => Θ (s, t)) (m := 0)
      (h.smooth.continuous.comp (by fun_prop)).continuousWithinAt
      (fun s _ => hasDerivAt_s hd s t)
      ((h.ds.smooth.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport
        (zaN_hasCompactSupport_slice h.ds t)).integrableOn hlim, h0 t, sub_zero]
  simp [inner]

lemma zaN_ind_mul (c : ℝ) (f g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    (zaN_hs c).indicator f x * g x = (zaN_hs c).indicator (fun y => f y * g y) x :=
  (indicator_mul_left _ _ _).symm

/-- `∂_t (1_{s > c} D) = 1_{s > c} ∂_t D`. -/
lemma zaN_hwd_hs_t {D : ℝ × ℝ → ℝ} (hD : IsTest D) (c : ℝ) :
    HasWeakDeriv 0 1 ((zaN_hs c).indicator D) ((zaN_hs c).indicator (Dt D)) := fun φ hφ => by
  simp only [pD, Function.iterate_one, Function.iterate_zero, id]
  have hDd : Differentiable ℝ D := hD.smooth.differentiable (by simp)
  have hφd : Differentiable ℝ φ := hφ.smooth.differentiable (by simp)
  have h0 := zaN_integral_hs_dt (hφ.mul_smPer hD.smPer) c
  rw [show Dt (fun y => D y * φ y) = fun y => Dt D y * φ y + D y * Dt φ y from
    funext (Dt_mul hDd hφd), indicator_add (zaN_hs c) (fun y => Dt D y * φ y)
    (fun y => D y * Dt φ y)] at h0
  have hi1 : Integrable (fun y => Dt D y * φ y) cyl := hφ.integrable_mul (hD.dt.memLp 2)
  have hi2 : Integrable (fun y => D y * Dt φ y) cyl := hφ.dt.integrable_mul (hD.memLp 2)
  rw [integral_add (hi1.indicator (zaN_measurableSet_hs c))
    (hi2.indicator (zaN_measurableSet_hs c))] at h0
  simp_rw [zaN_ind_mul]
  rw [show ((-1 : ℝ)) ^ (0 + 1) = -1 by norm_num]
  linarith

/-- `∂_s (1_{s > c} D) = 1_{s > c} ∂_s D` when `D = 0` on `{c} × S¹`. -/
lemma zaN_hwd_hs_s {D : ℝ × ℝ → ℝ} (hD : IsTest D) (c : ℝ) (hc : ∀ t, D (c, t) = 0) :
    HasWeakDeriv 1 0 ((zaN_hs c).indicator D) ((zaN_hs c).indicator (Ds D)) := fun φ hφ => by
  simp only [pD, Function.iterate_one, Function.iterate_zero, id]
  have hDd : Differentiable ℝ D := hD.smooth.differentiable (by simp)
  have hφd : Differentiable ℝ φ := hφ.smooth.differentiable (by simp)
  have h0 := zaN_integral_hs_ds (hφ.mul_smPer hD.smPer) c fun t => by simp [hc t]
  rw [show Ds (fun y => D y * φ y) = fun y => Ds D y * φ y + D y * Ds φ y from
    funext (Ds_mul hDd hφd), indicator_add (zaN_hs c) (fun y => Ds D y * φ y)
    (fun y => D y * Ds φ y)] at h0
  have hi1 : Integrable (fun y => Ds D y * φ y) cyl := hφ.integrable_mul (hD.ds.memLp 2)
  have hi2 : Integrable (fun y => D y * Ds φ y) cyl := hφ.ds.integrable_mul (hD.memLp 2)
  rw [integral_add (hi1.indicator (zaN_measurableSet_hs c))
    (hi2.indicator (zaN_measurableSet_hs c))] at h0
  simp_rw [zaN_ind_mul]
  rw [show ((-1 : ℝ)) ^ (1 + 0) = -1 by norm_num]
  linarith

lemma zaN_hwd_hs_t_iter {D : ℝ × ℝ → ℝ} (hD : IsTest D) (c : ℝ) :
    ∀ b, HasWeakDeriv 0 b ((zaN_hs c).indicator D) ((zaN_hs c).indicator (Dt^[b] D))
  | 0 => by simpa using hasWeakDeriv_zero ((zaN_hs c).indicator D)
  | b + 1 => by
    rw [Function.iterate_succ_apply']
    exact (zaN_hwd_hs_t_iter hD c b).succ_t (zaN_hwd_hs_t (hD.iterate_dt b) c)

/-- **The weak derivatives of `1_{s > c} D`**: if `∂_s^i ∂_t^b D = 0` on `{c} × S¹` for `i < a`,
then `∂_s^a ∂_t^b (1_{s > c} D) = 1_{s > c} ∂_s^a ∂_t^b D`. -/
theorem zaN_hwd_hs {D : ℝ × ℝ → ℝ} (hD : IsTest D) (c : ℝ) (b : ℕ) :
    ∀ a, (∀ i < a, ∀ t, pD i b D (c, t) = 0) →
      HasWeakDeriv a b ((zaN_hs c).indicator D) ((zaN_hs c).indicator (pD a b D))
  | 0, _ => zaN_hwd_hs_t_iter hD c b
  | a + 1, h => by
    have e : pD (a + 1) b D = Ds (pD a b D) := by
      simp only [pD]; rw [Function.iterate_succ_apply']
    rw [e]
    exact (zaN_hwd_hs hD c b a fun i hi => h i (by omega)).succ_s
      (zaN_hwd_hs_s (hD.pD a b) c (h a (by omega)))

/-! ## 2. Classical derivatives are local -/

lemma zaN_Ds_eqOn {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f g : ℝ × ℝ → ℝ} (h : EqOn f g U) :
    EqOn (Ds f) (Ds g) U := fun x hx => by
  simp only [Ds]
  rw [Filter.EventuallyEq.fderiv_eq (eventuallyEq_of_mem (hU.mem_nhds hx) h)]

lemma zaN_Dt_eqOn {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f g : ℝ × ℝ → ℝ} (h : EqOn f g U) :
    EqOn (Dt f) (Dt g) U := fun x hx => by
  simp only [Dt]
  rw [Filter.EventuallyEq.fderiv_eq (eventuallyEq_of_mem (hU.mem_nhds hx) h)]

lemma zaN_iter_eqOn {U : Set (ℝ × ℝ)} (T : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ))
    (hT : ∀ f g, EqOn f g U → EqOn (T f) (T g) U) :
    ∀ n (f g : ℝ × ℝ → ℝ), EqOn f g U → EqOn (T^[n] f) (T^[n] g) U
  | 0, _, _, h => h
  | n + 1, f, g, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hT _ _ (zaN_iter_eqOn T hT n f g h)

lemma zaN_pD_eqOn {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f g : ℝ × ℝ → ℝ} (h : EqOn f g U)
    (a b : ℕ) : EqOn (pD a b f) (pD a b g) U :=
  zaN_iter_eqOn Ds (fun _ _ => zaN_Ds_eqOn hU) a _ _
    (zaN_iter_eqOn Dt (fun _ _ => zaN_Dt_eqOn hU) b f g h)

/-! ## 3. The affine maps `(s, t) ↦ (A - λ s, t)` -/

/-- `(s, t) ↦ (A - λ s, t)`. -/
def zaN_L (lam A : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (A - lam * x.1, x.2)

/-- Its linear part. -/
def zaN_Llin (lam : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (-lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma zaN_L_eq (lam A : ℝ) : zaN_L lam A = fun x => (A, 0) + zaN_Llin lam x := by
  funext x
  simp only [zaN_L, zaN_Llin, ContinuousLinearMap.prod_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.mk_add_mk,
    zero_add]
  congr 1; ring

lemma zaN_hasFDerivAt_L (lam A : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (zaN_L lam A) (zaN_Llin lam) x := by
  rw [zaN_L_eq]; exact (zaN_Llin lam).hasFDerivAt.const_add _

lemma zaN_contDiff_L (lam A : ℝ) : ContDiff ℝ ∞ (zaN_L lam A) := by
  rw [zaN_L_eq]; exact contDiff_const.add (zaN_Llin lam).contDiff

lemma zaN_differentiable_L (lam A : ℝ) : Differentiable ℝ (zaN_L lam A) := fun x =>
  (zaN_hasFDerivAt_L lam A x).differentiableAt

lemma zaN_Ds_comp_L {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (lam A : ℝ) :
    Ds (f ∘ zaN_L lam A) = fun x => -lam * Ds f (zaN_L lam A x) := by
  funext x
  simp only [Ds]
  rw [((hf _).hasFDerivAt.comp x (zaN_hasFDerivAt_L lam A x)).fderiv,
    ContinuousLinearMap.comp_apply,
    show zaN_Llin lam (1, 0) = (-lam) • ((1 : ℝ), (0 : ℝ)) by simp [zaN_Llin], map_smul,
    smul_eq_mul]

lemma zaN_Dt_comp_L {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (lam A : ℝ) :
    Dt (f ∘ zaN_L lam A) = fun x => Dt f (zaN_L lam A x) := by
  funext x
  simp only [Dt]
  rw [((hf _).hasFDerivAt.comp x (zaN_hasFDerivAt_L lam A x)).fderiv,
    ContinuousLinearMap.comp_apply,
    show zaN_Llin lam (0, 1) = ((0 : ℝ), (1 : ℝ)) by simp [zaN_Llin]]

lemma zaN_pD_comp_L {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (lam A : ℝ) (a b : ℕ) :
    pD a b (f ∘ zaN_L lam A) = fun x => (-lam) ^ a * pD a b f (zaN_L lam A x) := by
  have ht : ∀ b, Dt^[b] (f ∘ zaN_L lam A) = (Dt^[b] f) ∘ zaN_L lam A := by
    intro b
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
        zaN_Dt_comp_L ((contDiff_iterate_Dt hf b).differentiable (by simp))]
      rfl
  induction a with
  | zero => simp only [pD, Function.iterate_zero, id, pow_zero, one_mul]; rw [ht]; rfl
  | succ a ih =>
    have hd : Differentiable ℝ (pD a b f) := (contDiff_pD hf a b).differentiable (by simp)
    rw [pD, Function.iterate_succ_apply', ← pD, ih,
      Ds_const_mul (h := fun x => pD a b f (zaN_L lam A x))
        (hd.comp (zaN_differentiable_L lam A)) ((-lam) ^ a)]
    have e := zaN_Ds_comp_L hd lam A
    change Ds (pD a b f ∘ zaN_L lam A) = _ at e
    funext x
    change (-lam) ^ a * Ds (pD a b f ∘ zaN_L lam A) x = _
    rw [e]
    simp only [pD, Function.iterate_succ_apply']
    ring

/-! ## 4. Finite linear combinations -/

lemma zaN_iterate_Dt_lin {n : ℕ} {F : Fin n → ℝ × ℝ → ℝ} (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (c : Fin n → ℝ) : ∀ b, Dt^[b] (fun x => ∑ i, c i * F i x) =
      fun x => ∑ i, c i * (Dt^[b] (F i)) x
  | 0 => rfl
  | b + 1 => by
    rw [Function.iterate_succ_apply', zaN_iterate_Dt_lin hF c b,
      Dt_lin (fun i => (contDiff_iterate_Dt (hF i) b).differentiable (by simp)) c]
    funext x; simp only [Function.iterate_succ_apply']

lemma zaN_iterate_Ds_lin {n : ℕ} {F : Fin n → ℝ × ℝ → ℝ} (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (c : Fin n → ℝ) : ∀ a, Ds^[a] (fun x => ∑ i, c i * F i x) =
      fun x => ∑ i, c i * (Ds^[a] (F i)) x
  | 0 => rfl
  | a + 1 => by
    rw [Function.iterate_succ_apply', zaN_iterate_Ds_lin hF c a,
      Ds_lin (fun i => (contDiff_iterate_Ds (hF i) a).differentiable (by simp)) c]
    funext x; simp only [Function.iterate_succ_apply']

lemma zaN_pD_lin {n : ℕ} {F : Fin n → ℝ × ℝ → ℝ} (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (c : Fin n → ℝ) (a b : ℕ) :
    pD a b (fun x => ∑ i, c i * F i x) = fun x => ∑ i, c i * pD a b (F i) x := by
  simp only [pD]
  rw [zaN_iterate_Dt_lin hF c b,
    zaN_iterate_Ds_lin (fun i => contDiff_iterate_Dt (hF i) b) c a]

/-- `∂_s^a ∂_t^b` of a function of `s` alone. -/
lemma zaN_pD_fst {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a b : ℕ) :
    pD a b (fun x => g x.1) = fun x => if b = 0 then iteratedDeriv a g x.1 else 0 := by
  have hs : ∀ a, Ds^[a] (fun x : ℝ × ℝ => g x.1) = fun x => iteratedDeriv a g x.1 := by
    intro a
    induction a with
    | zero => funext x; simp
    | succ a ih =>
      rw [Function.iterate_succ_apply', ih,
        Ds_fun_s ((contDiff_iteratedDeriv hg a).differentiable (by simp))]
      funext x; rw [iteratedDeriv_succ]
  rcases b with _ | b
  · simp only [pD, Function.iterate_zero, id, if_true]; exact hs a
  · have h1 : Dt^[b + 1] (fun x : ℝ × ℝ => g x.1) = 0 := by
      rw [Function.iterate_succ_apply, Dt_fun_s (hg.differentiable (by simp))]
      have h0 : ∀ b, Dt^[b] (0 : ℝ × ℝ → ℝ) = 0 := by
        intro b
        induction b with
        | zero => rfl
        | succ b ih =>
          rw [Function.iterate_succ_apply', ih]
          funext x; simp [Dt]
      exact h0 b
    have := SobAlg.pD_zero_fun a 0
    simp only [pD, Function.iterate_zero, id] at this
    simp only [pD, h1, this, Nat.succ_ne_zero, if_false]
    rfl

/-! ## 5. The Hestenes coefficients and the cut-off -/

/-- The reflection factors `λ_j = j + 1`. -/
def zaN_lam (j : ℕ) : ℝ := j + 1

lemma zaN_one_le_lam (j : ℕ) : 1 ≤ zaN_lam j := by
  unfold zaN_lam; have := (Nat.cast_nonneg (α := ℝ) j); linarith

lemma zaN_exists_coef (k : ℕ) : ∃ c : Fin k → ℝ, ∀ i < k,
    ∑ j : Fin k, c j * (-zaN_lam j) ^ i = 1 := by
  set v : Fin k → ℝ := fun j => -zaN_lam j
  have hinj : Function.Injective v := by
    intro i j h
    simp only [v, zaN_lam, neg_inj, add_left_inj, Nat.cast_inj] at h
    exact Fin.ext h
  set V := Matrix.vandermonde v
  have hV : IsUnit V.det := isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hinj)
  refine ⟨Matrix.vecMul (fun _ => (1 : ℝ)) V⁻¹, fun i hi => ?_⟩
  have h1 : Matrix.vecMul (Matrix.vecMul (fun _ => (1 : ℝ)) V⁻¹) V = fun _ => 1 := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hV, Matrix.vecMul_one]
  have h2 := congrFun h1 ⟨i, hi⟩
  rw [Matrix.vecMul, dotProduct] at h2
  simpa [V, Matrix.vandermonde_apply, v] using h2

/-- The Hestenes coefficients `c_j`, `j < k`. -/
def zaN_coef (k : ℕ) : Fin k → ℝ := (zaN_exists_coef k).choose

lemma zaN_coef_spec (k : ℕ) {i : ℕ} (hi : i < k) :
    ∑ j : Fin k, zaN_coef k j * (-zaN_lam j) ^ i = 1 :=
  (zaN_exists_coef k).choose_spec i hi

/-- The width `ε = 1/(k+1)` of the cut-off. -/
def zaN_eps (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

lemma zaN_eps_pos (k : ℕ) : 0 < zaN_eps k := by unfold zaN_eps; positivity

lemma zaN_eps_le_one (k : ℕ) : zaN_eps k ≤ 1 := by
  unfold zaN_eps
  rw [div_le_one (by positivity)]
  have := (Nat.cast_nonneg (α := ℝ) k); linarith

/-- `λ_j ε ≤ 1` for `j < k`. -/
lemma zaN_lam_mul_eps {k : ℕ} (j : Fin k) : zaN_lam j * zaN_eps k ≤ 1 := by
  unfold zaN_lam zaN_eps
  rw [mul_one_div, div_le_one (by positivity)]
  have : ((j : ℕ) : ℝ) + 1 ≤ k := by
    have := j.2; exact_mod_cast this
  linarith

lemma zaN_exists_cut (k : ℕ) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ s, zaN_eps k ≤ |s| → χ s = 0) ∧ (∀ s, |s| ≤ zaN_eps k / 2 → χ s = 1) := by
  have he := zaN_eps_pos k
  obtain ⟨χ, hχ, h0, h1, -⟩ := exists_cutoff (a := -zaN_eps k) (c := -(zaN_eps k / 2))
    (d := zaN_eps k / 2) (b := zaN_eps k) (by linarith) (by linarith) (by linarith)
  refine ⟨χ, hχ, fun s hs => h0 s ?_, fun s hs => (h1 s (abs_le.1 hs)).1⟩
  rcases le_abs'.1 hs with h | h
  · left; linarith
  · right; exact h

/-- The cut-off `χ`: `1` on `|s| ≤ ε/2`, `0` on `|s| ≥ ε`. -/
def zaN_cut (k : ℕ) : ℝ → ℝ := (zaN_exists_cut k).choose

lemma zaN_contDiff_cut (k : ℕ) : ContDiff ℝ ∞ (zaN_cut k) := (zaN_exists_cut k).choose_spec.1

lemma zaN_cut_zero (k : ℕ) {s : ℝ} (hs : zaN_eps k ≤ |s|) : zaN_cut k s = 0 :=
  (zaN_exists_cut k).choose_spec.2.1 s hs

lemma zaN_cut_one (k : ℕ) {s : ℝ} (hs : |s| ≤ zaN_eps k / 2) : zaN_cut k s = 1 :=
  (zaN_exists_cut k).choose_spec.2.2 s hs

lemma zaN_cut_bdd (k : ℕ) : ∃ K, 0 ≤ K ∧ ∀ i ≤ k, ∀ s, |iteratedDeriv i (zaN_cut k) s| ≤ K := by
  obtain ⟨K, hK⟩ := bdd_iteratedDeriv (zaN_contDiff_cut k)
    (win_hasCompactSupport fun s hs => zaN_cut_zero k hs) k
  exact ⟨K, (abs_nonneg _).trans (hK 0 (Nat.zero_le _) 0), hK⟩

lemma zaN_cut_deriv_zero (k i : ℕ) {s : ℝ} (hs : zaN_eps k < |s|) :
    iteratedDeriv i (zaN_cut k) s = 0 :=
  win_deriv_zero (fun _ hs => zaN_cut_zero k hs) i hs

end GWMemoir.Neck
