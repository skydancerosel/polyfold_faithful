import GWMemoir.General.SectionExtension

/-!
# The evaluation `(v, z) ↦ v(z)` on the Sobolev spaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, p. 56: "In view of the
Sobolev embedding theorem, there is a continuous linear embedding `E_m → C^{m+1}`", `E_m = H^{3+m}`.
Here this is proved for the spaces `H^{k,δ}(ℝ × S¹)` in the form in which it is used there: the
evaluation `(v, z) ↦ v(z)` is of class `C^k` on `H^{k+2} × ℝ²`.

* `evS k p`: the value at `p` of the continuous representative, a bounded functional on `H^{k+2,δ}`;
  `norm_evS_le`, `evS_eq_evH`.
* **`hasFDerivAt_evS`**: the representative of `a ∈ H^{k+3,δ}` is differentiable, its partial
  derivatives are the representatives of `∂_s a`, `∂_t a`.
* **`contDiff_evS_dual`**: `p ↦ evS (k + 1) p` is of class `C^k` in the norm of the dual space.
* **`contDiff_evS`**: `(a, p) ↦ a(p)` is of class `C^k` on `H^{k+2,δ} × ℝ²`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open scoped ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {d : ℝ} {hd : 0 ≤ d} {k : ℕ}

/-! ## 1. The functionals -/

/-- The value at `p` of the continuous periodic representative of `a ∈ H^{k+2,δ}(ℝ × S¹)`. -/
def evS (k : ℕ) (p : ℝ × ℝ) : H (k + 2) hd →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun a => gwIsoQ_repH (inclL hd hd (Nat.le_add_left 2 k) le_rfl a) p
      map_add' := fun a b => by rw [map_add, gwIsoQ_repH_add]; rfl
      map_smul' := fun c a => by rw [map_smul, gwIsoQ_repH_smul]; rfl } 3 fun a => by
    refine (gwIsoQ_repH_bound _ p).trans ?_
    gcongr
    exact norm_inclL_le hd hd _ le_rfl a

lemma abs_evS_le (p : ℝ × ℝ) (a : H (k + 2) hd) : |evS k p a| ≤ 3 * ‖a‖ :=
  (gwIsoQ_repH_bound _ p).trans (by gcongr; exact norm_inclL_le hd hd _ le_rfl a)

lemma continuous_evS (a : H (k + 2) hd) : Continuous fun p => evS k p a :=
  gwIsoQ_repH_continuous _

/-- The functional on `H^{k+3}` is the one on `H³`. -/
lemma evS_eq_evH {d' : ℝ} {hd' : 0 ≤ d'} (p : ℝ × ℝ) (a : H (k + 2) hd) (b : H 3 hd')
    (hab : H.val a = H.val b) : evS k p a = evH p b := by
  have h1 : (H.val (inclL hd hd (Nat.le_add_left 2 k) le_rfl a) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun q => evH q b := by
    change (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [hab]; exact evH_ae b
  exact congrFun (gwIsoQ_repH_eq (continuous_evH b) (evH_per b) h1) p

lemma evS_toH {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (p : ℝ × ℝ) : evS k p (toH (k + 2) hd hφ) = φ p := by
  exact (evS_eq_evH p (toH (k + 2) hd hφ) (toH 3 hd hφ) rfl).trans (evH_toH hφ p)

/-! ## 2. The derivative -/

/-- The derivative of the representative of `a ∈ H^{k+3,δ}`. -/
def dEvS (p : ℝ × ℝ) (a : H (k + 1 + 2) hd) : ℝ × ℝ →L[ℝ] ℝ :=
  evS k p (dsH (k + 2) hd a) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    evS k p (dtH (k + 2) hd a) • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma dEvS_sub (p : ℝ × ℝ) (a b : H (k + 1 + 2) hd) : dEvS p (a - b) = dEvS p a - dEvS p b := by
  simp only [dEvS, map_sub, sub_smul]; abel

lemma norm_dEvS_le (p : ℝ × ℝ) (a : H (k + 1 + 2) hd) : ‖dEvS p a‖ ≤ 6 * ‖a‖ := by
  have h1 : |evS k p (dsH (k + 2) hd a)| ≤ 3 * ‖a‖ :=
    (abs_evS_le p _).trans (by gcongr; exact norm_dsH_le a)
  have h2 : |evS k p (dtH (k + 2) hd a)| ≤ 3 * ‖a‖ :=
    (abs_evS_le p _).trans (by gcongr; exact norm_dtH_le a)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h3 := ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
  have h4 := ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  nlinarith [abs_nonneg (evS k p (dsH (k + 2) hd a)), abs_nonneg (evS k p (dtH (k + 2) hd a)),
    norm_nonneg (ContinuousLinearMap.fst ℝ ℝ ℝ), norm_nonneg (ContinuousLinearMap.snd ℝ ℝ ℝ)]

/-- **`H³ ⊂ C¹` with the weak derivatives as derivatives.** -/
theorem hasFDerivAt_evS (a : H (k + 1 + 2) hd) (p : ℝ × ℝ) :
    HasFDerivAt (fun q => evS (k + 1) q a) (dEvS p a) p := by
  obtain ⟨b, hb, hlim⟩ := mem_closure_iff_seq_limit.1 (dense_test (k + 1 + 2) hd a)
  choose φ hφ hbφ using hb
  have h0 : Tendsto (fun n => 6 * ‖b n - a‖) atTop (𝓝 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hlim).const_mul 6
    rwa [mul_zero] at this
  refine hasFDerivAt_of_tendstoUniformly (l := atTop) (f := fun n => φ n)
    (f' := fun n q => dEvS q (b n)) (g' := fun q => dEvS q a) ?_ (fun n q => ?_) (fun q => ?_) p
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [h0.eventually (gt_mem_nhds hε)] with n hn q
    rw [dist_comm, dist_eq_norm, ← dEvS_sub]
    exact (norm_dEvS_le q _).trans_lt hn
  · have h1 : dEvS q (b n) = fderiv ℝ (φ n) q := by
      rw [hbφ n, dEvS, dsH_toH, dtH_toH, evS_toH, evS_toH]
      refine ContinuousLinearMap.ext fun h => ?_
      have h2 : h = h.1 • ((1, 0) : ℝ × ℝ) + h.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
      conv_rhs => rw [h2, map_add, map_smul, map_smul]
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, Ds, Dt]
      ring
    rw [h1]
    exact ((hφ n).smooth.differentiable (by simp) q).hasFDerivAt
  · have h1 := ((evS (k + 1) q).continuous.tendsto a).comp hlim
    refine h1.congr fun n => ?_
    rw [comp_apply, hbφ n, evS_toH]

/-- The representatives of `H^{k+3,δ}` are Lipschitz continuous, uniformly on the unit ball. -/
lemma norm_evS_sub_le (p q : ℝ × ℝ) :
    ‖(evS (k + 1) p : H (k + 1 + 2) hd →L[ℝ] ℝ) - evS (k + 1) q‖ ≤ 6 * ‖p - q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  have h1 := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (fun x _ => (hasFDerivAt_evS a x).hasFDerivWithinAt) (fun x _ => norm_dEvS_le x a)
    (mem_univ q) (mem_univ p)
  rw [_root_.sub_apply]
  exact h1.trans_eq (by ring)

/-! ## 3. Smoothness -/

/-- A map into a dual space with a weak derivative which is norm continuous is differentiable. -/
lemma hasFDerivAt_dual {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : P → V →L[ℝ] ℝ} {G : P → P →L[ℝ] V →L[ℝ] ℝ}
    (hG : Continuous G) (h : ∀ a x, HasFDerivAt (fun y => f y a) ((G x).flip a) x) (p : P) :
    HasFDerivAt f (G p) p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr, hb⟩ := Metric.continuousAt_iff.1 hG.continuousAt ε hε
  filter_upwards [Metric.ball_mem_nhds p hr] with q hq
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  have h1 := (convex_ball p r).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (f := fun y => f y a - (G p).flip a y) (f' := fun x => (G x).flip a - (G p).flip a)
    (C := ε * ‖a‖) (fun x _ => ((h a x).sub ((G p).flip a).hasFDerivAt).hasFDerivWithinAt)
    (fun x hx => by
      have h2 : ‖G x - G p‖ ≤ ε := by rw [← dist_eq_norm]; exact (hb hx).le
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
      calc ‖((G x).flip a - (G p).flip a) y‖ = ‖(G x - G p) y a‖ := rfl
        _ ≤ ‖G x - G p‖ * ‖y‖ * ‖a‖ := (G x - G p).le_opNorm₂ y a
        _ ≤ ε * ‖y‖ * ‖a‖ := by gcongr
        _ = ε * ‖a‖ * ‖y‖ := by ring)
    (Metric.mem_ball_self hr) hq
  have h3 : (f q - f p - G p (q - p)) a =
      f q a - (G p).flip a q - (f p a - (G p).flip a p) := by
    simp only [_root_.sub_apply, map_sub, ContinuousLinearMap.flip_apply]; ring
  rw [h3]
  exact h1.trans_eq (by ring)

/-- The derivative of `p ↦ evS (k + 2) p`, with values in the dual space. -/
def dEvDual (k : ℕ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] H (k + 2 + 2) hd →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((evS (k + 1) p).comp (dsH (k + 3) hd)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((evS (k + 1) p).comp (dtH (k + 3) hd))

lemma contDiff_dEvDual {n : WithTop ℕ∞}
    (h : ContDiff ℝ n fun p => (evS (k + 1) p : H (k + 1 + 2) hd →L[ℝ] ℝ)) :
    ContDiff ℝ n fun p => (dEvDual k p : ℝ × ℝ →L[ℝ] H (k + 2 + 2) hd →L[ℝ] ℝ) := by
  have h1 : ∀ D : H (k + 2 + 2) hd →L[ℝ] H (k + 1 + 2) hd,
      ContDiff ℝ n fun p => (evS (k + 1) p).comp D := fun D => h.clm_comp contDiff_const
  exact ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (H (k + 2 + 2) hd →L[ℝ] ℝ)
    (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.comp (h1 (dsH (k + 3) hd))).add
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (H (k + 2 + 2) hd →L[ℝ] ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.comp (h1 (dtH (k + 3) hd)))

/-- **`p ↦ (a ↦ a(p))` is of class `C^k` into the dual space of `H^{k+3,δ}`.** -/
theorem contDiff_evS_dual : ∀ k : ℕ,
    ContDiff ℝ k fun p => (evS (k + 1) p : H (k + 1 + 2) hd →L[ℝ] ℝ)
  | 0 => by
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    intro p
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun q => norm_nonneg _) (fun q => norm_evS_sub_le q p) ?_
    have h1 : Continuous fun q : ℝ × ℝ => 6 * ‖q - p‖ := by fun_prop
    have h2 := h1.tendsto p
    rwa [sub_self, norm_zero, mul_zero] at h2
  | k + 1 => by
    have h1 := contDiff_dEvDual (contDiff_evS_dual k)
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    refine ⟨dEvDual k, h1, fun p => hasFDerivAt_dual h1.continuous (fun a x => ?_) p⟩
    refine (hasFDerivAt_evS a x).congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
    simp only [dEvS, dEvDual, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    ring

/-- The derivative of `(a, p) ↦ a(p)`. -/
def dEvJoint (k : ℕ) (x : H (k + 1 + 2) hd × (ℝ × ℝ)) :
    H (k + 1 + 2) hd × (ℝ × ℝ) →L[ℝ] ℝ :=
  (evS (k + 1) x.2).comp (ContinuousLinearMap.fst ℝ _ _) +
    (dEvS x.2 x.1).comp (ContinuousLinearMap.snd ℝ _ _)

theorem hasFDerivAt_evS_joint (x : H (k + 1 + 2) hd × (ℝ × ℝ)) :
    HasFDerivAt (fun y : H (k + 1 + 2) hd × (ℝ × ℝ) => evS (k + 1) y.2 y.1) (dEvJoint k x) x := by
  have h1 : HasFDerivAt (fun y : H (k + 1 + 2) hd × (ℝ × ℝ) => evS (k + 1) y.2 x.1)
      ((dEvS x.2 x.1).comp (ContinuousLinearMap.snd ℝ _ _)) x :=
    (hasFDerivAt_evS x.1 x.2).comp x hasFDerivAt_snd
  have h2 : HasFDerivAt (fun y : H (k + 1 + 2) hd × (ℝ × ℝ) => evS (k + 1) x.2 (y.1 - x.1))
      ((evS (k + 1) x.2).comp (ContinuousLinearMap.fst ℝ _ _)) x :=
    (evS (k + 1) x.2).hasFDerivAt.comp x (hasFDerivAt_fst.sub_const x.1)
  let D : ℝ × ℝ → H (k + 1 + 2) hd →L[ℝ] ℝ := fun q => evS (k + 1) q - evS (k + 1) x.2
  have h3 : HasFDerivAt (fun y : H (k + 1 + 2) hd × (ℝ × ℝ) => D y.2 (y.1 - x.1))
      (0 : H (k + 1 + 2) hd × (ℝ × ℝ) →L[ℝ] ℝ) x := by
    refine Asymptotics.IsBigO.hasFDerivAt (n := 2) (Asymptotics.IsBigO.of_bound 6
      (Eventually.of_forall fun y => ?_)) (by norm_num)
    refine ((D y.2).le_opNorm _).trans ?_
    have h4 : ‖y.1 - x.1‖ ≤ ‖y - x‖ := norm_fst_le (y - x)
    have h5 : ‖y.2 - x.2‖ ≤ ‖y - x‖ := norm_snd_le (y - x)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq, ← mul_assoc]
    gcongr
    exact (norm_evS_sub_le y.2 x.2).trans (by gcongr)
  refine (((h2.add h1).add h3).congr_of_eventuallyEq
    (Eventually.of_forall fun y => ?_)).congr_fderiv (by rw [add_zero]; rfl)
  change evS (k + 1) y.2 y.1 = evS (k + 1) x.2 (y.1 - x.1) + evS (k + 1) y.2 x.1 +
    (evS (k + 1) y.2 (y.1 - x.1) - evS (k + 1) x.2 (y.1 - x.1))
  simp only [map_sub]
  ring

lemma continuous_evS_joint : Continuous fun x : H (0 + 2) hd × (ℝ × ℝ) => evS 0 x.2 x.1 := by
  rw [continuous_iff_continuousAt]
  intro x
  have h1 : Tendsto (fun y : H (0 + 2) hd × (ℝ × ℝ) => evS 0 y.2 x.1 + evS 0 y.2 (y.1 - x.1))
      (𝓝 x) (𝓝 (evS 0 x.2 x.1 + 0)) := by
    refine (((continuous_evS x.1).comp continuous_snd).tendsto x).add ?_
    have h2 : Continuous fun y : H (0 + 2) hd × (ℝ × ℝ) => 3 * ‖y.1 - x.1‖ := by fun_prop
    have h3 : Tendsto (fun y : H (0 + 2) hd × (ℝ × ℝ) => 3 * ‖y.1 - x.1‖) (𝓝 x) (𝓝 0) := by
      have h4 := h2.tendsto x
      rwa [sub_self, norm_zero, mul_zero] at h4
    exact squeeze_zero_norm (fun y => abs_evS_le y.2 _) h3
  rw [add_zero] at h1
  refine h1.congr fun y => ?_
  rw [← map_add, add_sub_cancel]

/-- The formula for the derivative of `(a, p) ↦ a(p)` in general normed spaces. -/
lemma contDiff_joint_aux {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {n : WithTop ℕ∞} {N : ℝ × ℝ → V →L[ℝ] ℝ}
    {e : W × (ℝ × ℝ) → ℝ} (hN : ContDiff ℝ n N) (he : ContDiff ℝ n e) (D₁ D₂ : V →L[ℝ] W) :
    ContDiff ℝ n fun x : V × (ℝ × ℝ) => (N x.2).comp (ContinuousLinearMap.fst ℝ V (ℝ × ℝ)) +
      (e (D₁ x.1, x.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        e (D₂ x.1, x.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ V (ℝ × ℝ)) := by
  have h4 : ∀ D : V →L[ℝ] W, ContDiff ℝ n fun x : V × (ℝ × ℝ) => e (D x.1, x.2) := fun D =>
    he.comp ((D.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  exact ((hN.comp contDiff_snd).clm_comp contDiff_const).add
    ((((h4 D₁).smul contDiff_const).add ((h4 D₂).smul contDiff_const)).clm_comp contDiff_const)

lemma contDiff_dEvJoint {n : WithTop ℕ∞}
    (h1 : ContDiff ℝ n fun p => (evS (k + 1) p : H (k + 1 + 2) hd →L[ℝ] ℝ))
    (h2 : ContDiff ℝ n fun x : H (k + 2) hd × (ℝ × ℝ) => evS k x.2 x.1) :
    ContDiff ℝ n (dEvJoint (hd := hd) k) :=
  contDiff_joint_aux h1 h2 (dsH (k + 2) hd) (dtH (k + 2) hd)

/-- **The evaluation `(a, p) ↦ a(p)` is of class `C^k` on `H^{k+2,δ}(ℝ × S¹) × ℝ²`.** -/
theorem contDiff_evS : ∀ k : ℕ,
    ContDiff ℝ k fun x : H (k + 2) hd × (ℝ × ℝ) => evS k x.2 x.1
  | 0 => contDiff_zero.2 continuous_evS_joint
  | k + 1 => contDiff_succ_iff_hasFDerivAt.2
    ⟨dEvJoint k, contDiff_dEvJoint (contDiff_evS_dual k) (contDiff_evS k), hasFDerivAt_evS_joint⟩

end GWMemoir.General
