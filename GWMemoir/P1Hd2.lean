import GWMemoir.P1Jc1

/-!
# Unit normal fields along maps of the plane into `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9.  This file
contains the plane part of the lifting of a map `S² → S²` to a family of rotations.

For a smooth map `U : ℂ → S² ⊂ ℝ³`, a unit normal field is a smooth `a` with `|a| = 1`, `a ⊥ U`;
together with `U × a` and `U` it is a smooth family of rotations.

* `p1hd_expand`, `p1hd_cross_basis`: the frame `(a, U × a, U)`.
* `P1hdFr B U a`: `a` is a unit normal field along `U` on `B`; **`p1hd_frame`**: it exists on
  every ball, by minimal rotations along the rays.
* `p1hdAl U a`: the form `⟨da, U × a⟩`; **`p1hd_curv`**: its differential is `-⟨U × dU, dU⟩`;
  `p1hdRot`, `p1hd_al_rot`: turning `a` by an angle `φ` adds `dφ`.
* **`p1hd_plane`**: if two maps agree outside a ball and their areas agree, they have unit normal
  fields on a larger ball which agree near its boundary.
-/

set_option maxSynthPendingDepth 3

open scoped ContDiff Topology Manifold
open Set Function Filter Metric MeasureTheory

noncomputable section

namespace GWMemoir

/-! ## 1. Algebra of the cross product -/

section Alg

lemma p1hd_c0 (x y : E3) : crossL x y 0 = x 1 * y 2 - x 2 * y 1 := by
  simp [crossL_apply, cross_apply]
lemma p1hd_c1 (x y : E3) : crossL x y 1 = x 2 * y 0 - x 0 * y 2 := by
  simp [crossL_apply, cross_apply]
lemma p1hd_c2 (x y : E3) : crossL x y 2 = x 0 * y 1 - x 1 * y 0 := by
  simp [crossL_apply, cross_apply]

lemma p1hd_cross_skew (x y : E3) : crossL x y = -crossL y x := by
  ext i; fin_cases i <;> simp [p1hd_c0, p1hd_c1, p1hd_c2] <;> ring

lemma p1hd_cross_self (x : E3) : crossL x x = 0 := by
  ext i; fin_cases i <;> simp [p1hd_c0, p1hd_c1, p1hd_c2] <;> ring

/-- `x × (y × z) = ⟨x, z⟩ y - ⟨x, y⟩ z`. -/
lemma p1hd_cross_triple (x y z : E3) :
    crossL x (crossL y z) = inner ℝ x z • y - inner ℝ x y • z := by
  ext i; fin_cases i <;> simp [p1hd_c0, p1hd_c1, p1hd_c2, inner_E3] <;> ring

/-- `⟨x × y, z⟩ = ⟨y × z, x⟩`. -/
lemma p1hd_cross_cyc (x y z : E3) : inner ℝ (crossL x y) z = inner ℝ (crossL y z) x := by
  simp only [inner_E3, p1hd_c0, p1hd_c1, p1hd_c2]; ring

variable {U a : E3}

/-- The products of the frame `(a, U × a, U)`. -/
lemma p1hd_cross_basis (hU : inner ℝ U U = 1) (ha : inner ℝ a a = 1) (h : inner ℝ U a = 0) :
    crossL U (crossL U a) = -a ∧ crossL a (crossL U a) = U ∧
      inner ℝ (crossL U a) (crossL U a) = 1 ∧ inner ℝ U (crossL U a) = 0 ∧
      inner ℝ a (crossL U a) = 0 := by
  have h' : inner ℝ a U = 0 := by rw [real_inner_comm]; exact h
  have h1 : crossL U (crossL U a) = -a := by rw [p1hd_cross_triple, h, hU]; simp
  have h2 : crossL a (crossL U a) = U := by rw [p1hd_cross_triple, ha, h']; simp
  refine ⟨h1, h2, ?_, inner_crossL_self U a, ?_⟩
  · rw [p1hd_cross_cyc, h2, hU]
  · rw [real_inner_comm, p1hd_cross_cyc, p1hd_cross_self, inner_zero_left]

/-- The expansion of a vector in the frame `(a, U × a, U)`. -/
lemma p1hd_expand (hU : inner ℝ U U = 1) (ha : inner ℝ a a = 1) (h : inner ℝ U a = 0) (w : E3) :
    w = inner ℝ a w • a + inner ℝ (crossL U a) w • crossL U a + inner ℝ U w • U := by
  obtain ⟨h1, h2, h3, -, -⟩ := p1hd_cross_basis hU ha h
  have h4 := p1hd_cross_triple (crossL U a) w (crossL U a)
  rw [h3, p1hd_cross_triple w U a, map_sub, map_smul, map_smul, p1hd_cross_skew (crossL U a) U,
    p1hd_cross_skew (crossL U a) a, h1, h2, real_inner_comm a w, real_inner_comm U w] at h4
  have h5 : w = inner ℝ a w • -(-a) - inner ℝ U w • -U + inner ℝ (crossL U a) w • crossL U a := by
    rw [h4, one_smul]; abel
  conv_lhs => rw [h5]
  simp only [neg_neg, smul_neg, sub_neg_eq_add]
  abel

/-- The inner product in the frame. -/
lemma p1hd_inner_expand (hU : inner ℝ U U = 1) (ha : inner ℝ a a = 1) (h : inner ℝ U a = 0)
    (v w : E3) : inner ℝ v w = inner ℝ a v * inner ℝ a w +
      inner ℝ (crossL U a) v * inner ℝ (crossL U a) w + inner ℝ U v * inner ℝ U w := by
  conv_lhs => rw [p1hd_expand hU ha h w]
  simp only [inner_add_right, inner_smul_right]
  rw [real_inner_comm a v, real_inner_comm (crossL U a) v, real_inner_comm U v]
  ring

/-- `⟨U × v, w⟩` in the frame. -/
lemma p1hd_det_expand (hU : inner ℝ U U = 1) (ha : inner ℝ a a = 1) (h : inner ℝ U a = 0)
    (v w : E3) : inner ℝ (crossL U v) w = inner ℝ a v * inner ℝ (crossL U a) w -
      inner ℝ (crossL U a) v * inner ℝ a w := by
  obtain ⟨h1, -, -, -, -⟩ := p1hd_cross_basis hU ha h
  conv_lhs => rw [p1hd_expand hU ha h v]
  simp only [map_add, map_smul, h1, p1hd_cross_self, inner_add_left, inner_smul_left, smul_zero,
    inner_neg_left, add_zero]
  simp
  ring

/-- The minimal rotation carrying `U` to `W` carries a unit normal of `U` to one of `W`. -/
lemma p1hd_step {W : E3} (hU : inner ℝ U U = 1) (hW : inner ℝ W W = 1) (ha : inner ℝ a a = 1)
    (h : inner ℝ U a = 0) (hd : 1 + inner ℝ U W ≠ 0) :
    inner ℝ (a - (inner ℝ a W * (1 + inner ℝ U W)⁻¹) • (U + W))
        (a - (inner ℝ a W * (1 + inner ℝ U W)⁻¹) • (U + W)) = 1 ∧
      inner ℝ W (a - (inner ℝ a W * (1 + inner ℝ U W)⁻¹) • (U + W)) = 0 := by
  have he : (1 + inner ℝ U W) * (1 + inner ℝ U W)⁻¹ = 1 := mul_inv_cancel₀ hd
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, real_inner_comm U a, real_inner_comm U W, real_inner_comm a W, hU, hW, ha, h]
  simp only [conj_trivial]
  generalize (1 + inner ℝ U W)⁻¹ = e at he ⊢
  constructor
  · linear_combination (2 * inner ℝ a W ^ 2 * e) * he
  · linear_combination (-inner ℝ a W) * he

lemma p1hd_exists_normal (hU : inner ℝ U U = 1) :
    ∃ a : E3, inner ℝ a a = 1 ∧ inner ℝ U a = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, crossL U v ≠ 0 := by
    by_contra h
    push Not at h
    have h0 := congrArg (fun x : E3 => x 1) (h (EuclideanSpace.single 0 1))
    have h1 := congrArg (fun x : E3 => x 2) (h (EuclideanSpace.single 0 1))
    have h2 := congrArg (fun x : E3 => x 2) (h (EuclideanSpace.single 1 1))
    simp only [p1hd_c1, p1hd_c2] at h0 h1 h2
    simp at h0 h1 h2
    rw [inner_E3, h0, h1, h2] at hU
    norm_num at hU
  have hn : ‖crossL U v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  refine ⟨‖crossL U v‖⁻¹ • crossL U v, ?_, ?_⟩
  · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp
  · rw [inner_smul_right, inner_crossL_self, mul_zero]

end Alg

/-! ## 2. Unit normal fields -/

/-- **A unit normal field along `U` on `B`.** -/
structure P1hdFr (B : Set ℂ) (U a : ℂ → E3) : Prop where
  smooth : ContDiffOn ℝ ∞ a B
  one : ∀ z ∈ B, inner ℝ (a z) (a z) = 1
  perp : ∀ z ∈ B, inner ℝ (U z) (a z) = 0

section Frame

variable {B : Set ℂ} {U : ℂ → E3}

lemma P1hdFr.step {W a : ℂ → E3} (ha : P1hdFr B U a) (hU : ContDiffOn ℝ ∞ U B)
    (hW : ContDiffOn ℝ ∞ W B) (hU1 : ∀ z ∈ B, inner ℝ (U z) (U z) = 1)
    (hW1 : ∀ z ∈ B, inner ℝ (W z) (W z) = 1) (hd : ∀ z ∈ B, 1 + inner ℝ (U z) (W z) ≠ 0) :
    P1hdFr B W fun z => a z - (inner ℝ (a z) (W z) * (1 + inner ℝ (U z) (W z))⁻¹) • (U z + W z) :=
  ⟨ha.smooth.sub (((ha.smooth.inner ℝ hW).mul
      ((contDiffOn_const.add (hU.inner ℝ hW)).inv hd)).smul (hU.add hW)),
    fun z hz => (p1hd_step (hU1 z hz) (hW1 z hz) (ha.one z hz) (ha.perp z hz) (hd z hz)).1,
    fun z hz => (p1hd_step (hU1 z hz) (hW1 z hz) (ha.one z hz) (ha.perp z hz) (hd z hz)).2⟩

/-- **Unit normal fields exist on every ball**: the frame at the centre is moved along the rays by
finitely many minimal rotations. -/
theorem p1hd_frame (hU : ContDiff ℝ ∞ U) (hU1 : ∀ z, inner ℝ (U z) (U z) = 1) (R : ℝ) :
    ∃ a, P1hdFr (ball 0 R) U a := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hc : Continuous fun p : ℝ × ℂ => U (p.1 • p.2) :=
    hU.continuous.comp (continuous_fst.smul continuous_snd)
  obtain ⟨d, hd, hdU⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hc.continuousOn) 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hd
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  have hsm : ∀ t : ℝ, ContDiff ℝ ∞ fun z : ℂ => U (t • z) := fun t =>
    hU.comp (contDiff_id.const_smul t)
  have key : ∀ k : ℕ, k ≤ N + 1 →
      ∃ a, P1hdFr (ball 0 R) (fun z => U (((k : ℝ) / (N + 1)) • z)) a := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨a, h1, h2⟩ := p1hd_exists_normal (hU1 0)
      exact ⟨fun _ => a, contDiffOn_const, fun _ _ => h1, fun z _ => by simpa using h2⟩
    | succ k ih =>
      intro hk
      obtain ⟨a, ha⟩ := ih (by omega)
      refine ⟨_, ha.step (hsm _).contDiffOn (hsm _).contDiffOn (fun _ _ => hU1 _)
        (fun _ _ => hU1 _) fun z hz => ?_⟩
      have hk' : (k : ℝ) + 1 ≤ N + 1 := by exact_mod_cast hk
      have hz' : z ∈ closedBall (0 : ℂ) R := ball_subset_closedBall hz
      have m1 : (k : ℝ) / (N + 1) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN0).2 (by linarith)⟩
      have m2 : ((k + 1 : ℕ) : ℝ) / (N + 1) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN0).2 (by push_cast; linarith)⟩
      have h := hdU ((k : ℝ) / (N + 1), z) ⟨m1, hz'⟩ (((k + 1 : ℕ) : ℝ) / (N + 1), z) ⟨m2, hz'⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        have e : (k : ℝ) / (N + 1) - ((k + 1 : ℕ) : ℝ) / (N + 1) = -(1 / (N + 1)) := by
          push_cast; ring
        rw [e, abs_neg, abs_of_pos (by positivity)]
        exact hN)
      rw [dist_eq_norm] at h
      set p := U (((k : ℝ) / (N + 1)) • z)
      set q := U ((((k + 1 : ℕ) : ℝ) / (N + 1)) • z)
      have h2 : ‖p - q‖ ^ 2 < 1 := by
        have := norm_nonneg (p - q)
        nlinarith
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        hU1, hU1, real_inner_comm p q] at h2
      intro h3
      linarith
  obtain ⟨a, ha⟩ := key (N + 1) le_rfl
  refine ⟨a, ?_⟩
  have e : (fun z => U ((((N + 1 : ℕ) : ℝ) / (N + 1)) • z)) = U := by
    funext z
    have : (((N + 1 : ℕ) : ℝ) / (N + 1)) = 1 := by push_cast; exact div_self hN0.ne'
    rw [this, one_smul]
  rwa [e] at ha

end Frame
/-! ## 3. The connection form of a unit normal field -/

section Conn

variable {B : Set ℂ} {U a : ℂ → E3}

/-- **The connection form** `⟨da, U × a⟩`. -/
def p1hdAl (U a : ℂ → E3) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (innerSL ℝ (crossL (U z) (a z))).comp (fderiv ℝ a z)

lemma p1hdAl_apply (U a : ℂ → E3) (z v : ℂ) :
    p1hdAl U a z v = inner ℝ (crossL (U z) (a z)) (fderiv ℝ a z v) := rfl

lemma P1hdFr.diff (ha : P1hdFr B U a) (hB : IsOpen B) {z : ℂ} (hz : z ∈ B) :
    HasFDerivAt a (fderiv ℝ a z) z :=
  ((ha.smooth.contDiffAt (hB.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt

lemma p1hdAl_smooth (hU : ContDiff ℝ ∞ U) (ha : P1hdFr B U a) (hB : IsOpen B) :
    ContDiffOn ℝ ∞ (p1hdAl U a) B := by
  have h1 : ContDiffOn ℝ ∞ (fun z => crossL (U z) (a z)) B :=
    (crossL.contDiff.comp_contDiffOn hU.contDiffOn).clm_apply ha.smooth
  exact ((innerSL ℝ).contDiff.comp_contDiffOn h1).clm_comp
    (ha.smooth.fderiv_of_isOpen hB (by simp))

/-- A relation between two inner products, differentiated. -/
lemma p1hd_inner_deriv {f g : ℂ → E3} {f' g' : ℂ →L[ℝ] E3} {z : ℂ} {c : ℝ}
    (hf : HasFDerivAt f f' z) (hg : HasFDerivAt g g' z) (hc : ∀ᶠ w in 𝓝 z, inner ℝ (f w) (g w) = c)
    (v : ℂ) : inner ℝ (f z) (g' v) + inner ℝ (f' v) (g z) = 0 := by
  have h1 := hf.inner ℝ hg
  have h2 : HasFDerivAt (fun w => inner ℝ (f w) (g w)) (0 : ℂ →L[ℝ] ℝ) z :=
    (hasFDerivAt_const c z).congr_of_eventuallyEq hc
  have h3 := congrArg (fun T : ℂ →L[ℝ] ℝ => T v) (h1.unique h2)
  simpa using h3

/-- The derivatives of the frame. -/
lemma P1hdFr.rel (ha : P1hdFr B U a) (hB : IsOpen B) (hU : ContDiff ℝ ∞ U) {z : ℂ}
    (hz : z ∈ B) (v : ℂ) : inner ℝ (a z) (fderiv ℝ a z v) = 0 ∧
      inner ℝ (U z) (fderiv ℝ a z v) = -inner ℝ (a z) (fderiv ℝ U z v) := by
  have h1 := ha.diff hB hz
  have h2 : HasFDerivAt U (fderiv ℝ U z) z := (hU.differentiable (by simp) z).hasFDerivAt
  have e1 := p1hd_inner_deriv h1 h1 (c := 1) ((hB.eventually_mem hz).mono fun w hw => ha.one w hw) v
  have e2 := p1hd_inner_deriv h2 h1 (c := 0) ((hB.eventually_mem hz).mono fun w hw => ha.perp w hw) v
  rw [real_inner_comm (a z)] at e1
  rw [real_inner_comm (a z)] at e2
  constructor
  · linarith
  · linarith

/-- **The differential of the connection form** is `-⟨U × dU, dU⟩`. -/
theorem p1hd_curv (hU : ContDiff ℝ ∞ U) (hU1 : ∀ z, inner ℝ (U z) (U z) = 1)
    (ha : P1hdFr B U a) (hB : IsOpen B) {z : ℂ} (hz : z ∈ B) (v w : ℂ) :
    fderiv ℝ (p1hdAl U a) z v w - fderiv ℝ (p1hdAl U a) z w v =
      -inner ℝ (crossL (U z) (fderiv ℝ U z v)) (fderiv ℝ U z w) := by
  have hU' : ∀ z, HasFDerivAt U (fderiv ℝ U z) z := fun z =>
    (hU.differentiable (by simp) z).hasFDerivAt
  have h1 := ha.diff hB hz
  have hsm := ha.smooth.contDiffAt (hB.mem_nhds hz)
  have h2 : HasFDerivAt (fderiv ℝ a) (fderiv ℝ (fderiv ℝ a) z) z :=
    ((hsm.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hsym : fderiv ℝ (fderiv ℝ a) z v w = fderiv ℝ (fderiv ℝ a) z w v :=
    (hsm.isSymmSndFDerivAt (by
      simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)).eq v w
  have hα : DifferentiableAt ℝ (p1hdAl U a) z :=
    ((p1hdAl_smooth hU ha hB).contDiffAt (hB.mem_nhds hz)).differentiableAt (by simp)
  have key : ∀ v w : ℂ, fderiv ℝ (p1hdAl U a) z v w =
      inner ℝ (crossL (U z) (a z)) (fderiv ℝ (fderiv ℝ a) z v w) +
        inner ℝ (crossL (fderiv ℝ U z v) (a z) + crossL (U z) (fderiv ℝ a z v))
          (fderiv ℝ a z w) := fun v w => by
    have e1 : HasFDerivAt (fun z => p1hdAl U a z w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (p1hdAl U a) z)) z :=
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z hα.hasFDerivAt
    have e2 : HasFDerivAt (fun z => fderiv ℝ a z w)
        ((ContinuousLinearMap.apply ℝ E3 w).comp (fderiv ℝ (fderiv ℝ a) z)) z :=
      (ContinuousLinearMap.apply ℝ E3 w).hasFDerivAt.comp z h2
    have e3 := ((crossL.hasFDerivAt.comp z (hU' z)).clm_apply h1).inner ℝ e2
    have e4 := congrArg (fun T : ℂ →L[ℝ] ℝ => T v) (e1.unique e3)
    simp at e4
    rw [e4]
    simp only [inner_add_left]
    ring
  rw [key, key, hsym]
  obtain ⟨r1, r2⟩ := ha.rel hB hU hz v
  obtain ⟨r3, r4⟩ := ha.rel hB hU hz w
  have hUa := ha.perp z hz
  have haa := ha.one z hz
  have hUU := hU1 z
  have hd : ∀ v, inner ℝ (U z) (fderiv ℝ U z v) = 0 := fun v => by
    have := p1hd_inner_deriv (hU' z) (hU' z) (c := 1) (Eventually.of_forall hU1) v
    rw [real_inner_comm (U z) (fderiv ℝ U z v)] at this
    linarith
  obtain ⟨-, h7, -, -, -⟩ := p1hd_cross_basis hUU haa hUa
  -- `⟨x × a, y⟩` in the frame, for `x ⊥ U`
  have hx : ∀ x y : E3, inner ℝ (U z) x = 0 → inner ℝ (crossL x (a z)) y =
      -(inner ℝ (crossL (U z) (a z)) x * inner ℝ (U z) y) := fun x y hx => by
    rw [p1hd_cross_skew, inner_neg_left]
    conv_lhs => rw [p1hd_expand hUU haa hUa x]
    simp [p1hd_cross_self, h7, hx, inner_smul_left]
  simp only [inner_add_left]
  rw [hx _ _ (hd v), hx _ _ (hd w), 
    p1hd_det_expand hUU haa hUa (fderiv ℝ a z v) (fderiv ℝ a z w),
    p1hd_det_expand hUU haa hUa (fderiv ℝ a z w) (fderiv ℝ a z v),
    p1hd_det_expand hUU haa hUa (fderiv ℝ U z v) (fderiv ℝ U z w), r1, r2, r3, r4]
  ring

/-- The normal field turned by the angle `φ`. -/
def p1hdRot (U a : ℂ → E3) (φ : ℂ → ℝ) (z : ℂ) : E3 :=
  Real.cos (φ z) • a z + Real.sin (φ z) • crossL (U z) (a z)

lemma P1hdFr.rot (ha : P1hdFr B U a) (hU : ContDiff ℝ ∞ U) (hU1 : ∀ z, inner ℝ (U z) (U z) = 1)
    {φ : ℂ → ℝ} (hφ : ContDiffOn ℝ ∞ φ B) : P1hdFr B U (p1hdRot U a φ) := by
  refine ⟨((Real.contDiff_cos.comp_contDiffOn hφ).smul ha.smooth).add
    ((Real.contDiff_sin.comp_contDiffOn hφ).smul
      ((crossL.contDiff.comp_contDiffOn hU.contDiffOn).clm_apply ha.smooth)), fun z hz => ?_,
    fun z hz => ?_⟩
  · obtain ⟨-, -, h3, h4, h5⟩ := p1hd_cross_basis (hU1 z) (ha.one z hz) (ha.perp z hz)
    have h6 : inner ℝ (crossL (U z) (a z)) (a z) = 0 := by rw [real_inner_comm]; exact h5
    simp only [p1hdRot, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h3, h5,
      h6, ha.one z hz]
    simp only [conj_trivial]
    linear_combination Real.cos_sq_add_sin_sq (φ z)
  · obtain ⟨-, -, -, h4, -⟩ := p1hd_cross_basis (hU1 z) (ha.one z hz) (ha.perp z hz)
    simp only [p1hdRot, inner_add_right, inner_smul_right, h4, ha.perp z hz]
    ring

/-- `U × a_φ = cos φ (U × a) - sin φ a`. -/
lemma p1hd_cross_rot (ha : P1hdFr B U a) (hU1 : ∀ z, inner ℝ (U z) (U z) = 1) (φ : ℂ → ℝ) {z : ℂ}
    (hz : z ∈ B) : crossL (U z) (p1hdRot U a φ z) =
      Real.cos (φ z) • crossL (U z) (a z) - Real.sin (φ z) • a z := by
  obtain ⟨h1, -, -, -, -⟩ := p1hd_cross_basis (hU1 z) (ha.one z hz) (ha.perp z hz)
  rw [p1hdRot, map_add, map_smul, map_smul, h1, smul_neg, sub_eq_add_neg]

/-- **Turning the normal field by `φ` adds `dφ` to the connection form.** -/
theorem p1hd_al_rot (ha : P1hdFr B U a) (hB : IsOpen B) (hU : ContDiff ℝ ∞ U)
    (hU1 : ∀ z, inner ℝ (U z) (U z) = 1) {φ : ℂ → ℝ} {φ' : ℂ →L[ℝ] ℝ} {z : ℂ} (hz : z ∈ B)
    (hφ : HasFDerivAt φ φ' z) : p1hdAl U (p1hdRot U a φ) z = p1hdAl U a z + φ' := by
  ext1 v
  have h1 := ha.diff hB hz
  have hU' : HasFDerivAt U (fderiv ℝ U z) z := (hU.differentiable (by simp) z).hasFDerivAt
  have hb := (crossL.hasFDerivAt.comp z hU').clm_apply h1
  have h2 := (hφ.cos.smul h1).add (hφ.sin.smul hb)
  have h3 : fderiv ℝ (p1hdRot U a φ) z = _ := h2.fderiv
  rw [p1hdAl_apply, p1hd_cross_rot ha hU1 φ hz, h3]
  obtain ⟨-, -, b3, b4, b5⟩ := p1hd_cross_basis (hU1 z) (ha.one z hz) (ha.perp z hz)
  have b6 : inner ℝ (crossL (U z) (a z)) (a z) = 0 := by rw [real_inner_comm]; exact b5
  obtain ⟨r1, -⟩ := ha.rel hB hU hz v
  have hev : ∀ᶠ w in 𝓝 z, w ∈ B := hB.eventually_mem hz
  have s1 := p1hd_inner_deriv hb hb (c := 1) (hev.mono fun w hw =>
    (p1hd_cross_basis (hU1 w) (ha.one w hw) (ha.perp w hw)).2.2.1) v
  have s2 := p1hd_inner_deriv h1 hb (c := 0) (hev.mono fun w hw =>
    (p1hd_cross_basis (hU1 w) (ha.one w hw) (ha.perp w hw)).2.2.2.2) v
  simp at s1 s2 ⊢
  rw [p1hdAl_apply]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_smul_left, inner_smul_right,
    inner_neg_right, b3, b5, b6, r1, ha.one z hz, conj_trivial] at s1 s2 ⊢
  rw [real_inner_comm (crossL (U z) (a z)) (crossL (U z) (fderiv ℝ a z v)),
    real_inner_comm (crossL (U z) (a z)) (crossL (fderiv ℝ U z v) (a z))] at s1
  rw [real_inner_comm (crossL (U z) (a z)) (fderiv ℝ a z v)] at s2
  linear_combination (Real.cos (φ z) * Real.sin (φ z) / 2) * s1 - Real.sin (φ z) ^ 2 * s2 +
    (inner ℝ (crossL (U z) (a z)) (fderiv ℝ a z v) + φ' v) * Real.cos_sq_add_sin_sq (φ z)

/-- Two unit normal fields with the same connection form have a constant angle. -/
lemma p1hd_angle (ha : P1hdFr B U a) {c : ℂ → E3} (hc : P1hdFr B U c) (hB : IsOpen B)
    (hBc : IsPreconnected B) (hU : ContDiff ℝ ∞ U) (hU1 : ∀ z, inner ℝ (U z) (U z) = 1)
    (h : ∀ z ∈ B, p1hdAl U a z = p1hdAl U c z) {z w : ℂ} (hz : z ∈ B) (hw : w ∈ B) :
    inner ℝ (a z) (c z) = inner ℝ (a w) (c w) := by
  have hd : ∀ z ∈ B, HasFDerivAt (fun z => inner ℝ (a z) (c z)) (0 : ℂ →L[ℝ] ℝ) z := fun z hz => by
    refine ((ha.diff hB hz).inner ℝ (hc.diff hB hz)).congr_fderiv ?_
    ext1 v
    obtain ⟨r1, -⟩ := ha.rel hB hU hz v
    obtain ⟨r2, -⟩ := hc.rel hB hU hz v
    have h1 := congrArg (fun T : ℂ →L[ℝ] ℝ => T v) (h z hz)
    simp only [p1hdAl_apply] at h1
    have e1 := p1hd_inner_expand (hU1 z) (hc.one z hz) (hc.perp z hz) (a z) (fderiv ℝ c z v)
    have e2 := p1hd_inner_expand (hU1 z) (ha.one z hz) (ha.perp z hz) (c z) (fderiv ℝ a z v)
    rw [r2, ha.perp z hz] at e1
    rw [r1, hc.perp z hz] at e2
    have e3 : inner ℝ (crossL (U z) (c z)) (a z) = -inner ℝ (crossL (U z) (a z)) (c z) := by
      rw [p1hd_cross_cyc, p1hd_cross_skew, inner_neg_left, ← p1hd_cross_cyc]
    simp
    rw [e1, real_inner_comm (c z), e2, e3, h1]
    ring
  exact hB.is_const_of_fderiv_eq_zero hBc
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).fderiv) hz hw

/-- `U × a` is a unit normal field, with the same connection form as `a`. -/
lemma P1hdFr.cross (ha : P1hdFr B U a) (hB : IsOpen B) (hU : ContDiff ℝ ∞ U)
    (hU1 : ∀ z, inner ℝ (U z) (U z) = 1) : P1hdFr B U (fun z => crossL (U z) (a z)) ∧
      ∀ z ∈ B, p1hdAl U (fun z => crossL (U z) (a z)) z = p1hdAl U a z := by
  have e : p1hdRot U a (fun _ => Real.pi / 2) = fun z => crossL (U z) (a z) := by
    funext z; simp [p1hdRot]
  refine ⟨e ▸ ha.rot hU hU1 contDiffOn_const, fun z hz => ?_⟩
  rw [← e, p1hd_al_rot ha hB hU hU1 hz (hasFDerivAt_const _ z), add_zero]

lemma p1hd_annulus (r R : ℝ) (hr : 0 ≤ r) : IsPreconnected {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by
  have e : {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioo r R ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖, Complex.arg z), ⟨hz, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨p, ⟨hp, -⟩, rfl⟩
      have : ‖(p.1 : ℂ) * Complex.exp (p.2 * Complex.I)‖ = p.1 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hr.trans hp.1.le)]
      exact ⟨by rw [this]; exact hp.1, by rw [this]; exact hp.2⟩
  rw [e]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- The density of `U*ω` in the plane. -/
def p1hdDn (U : ℂ → E3) (z : ℂ) : ℝ :=
  inner ℝ (crossL (U z) (fderiv ℝ U z 1)) (fderiv ℝ U z Complex.I)

lemma p1hdDn_smooth (hU : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (p1hdDn U) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ U) := hU.fderiv_right (by simp)
  exact ((crossL.contDiff.comp hU).clm_apply (h1.clm_apply contDiff_const)).inner ℝ
    (h1.clm_apply contDiff_const)

lemma p1hdDn_apply (U : ℂ → E3) (z v w : ℂ) :
    inner ℝ (crossL (U z) (fderiv ℝ U z v)) (fderiv ℝ U z w) =
      p1hdDn U z * (v.re * w.im - v.im * w.re) := by
  have e : ∀ v : ℂ, fderiv ℝ U z v = v.re • fderiv ℝ U z 1 + v.im • fderiv ℝ U z Complex.I :=
    fun v => by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      apply Complex.ext <;> simp
  have h1 : inner ℝ (crossL (U z) (fderiv ℝ U z 1)) (fderiv ℝ U z 1) = 0 := by
    rw [p1hd_cross_cyc, p1hd_cross_self, inner_zero_left]
  have h2 : inner ℝ (crossL (U z) (fderiv ℝ U z Complex.I)) (fderiv ℝ U z Complex.I) = 0 := by
    rw [p1hd_cross_cyc, p1hd_cross_self, inner_zero_left]
  have h3 : inner ℝ (crossL (U z) (fderiv ℝ U z Complex.I)) (fderiv ℝ U z 1) = -p1hdDn U z := by
    rw [p1hdDn, p1hd_cross_cyc, p1hd_cross_skew, inner_neg_left, ← p1hd_cross_cyc]
  rw [e v, e w]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    h1, h2, h3, conj_trivial]
  rw [p1hdDn]
  ring

/-- **Two maps of the plane into `S²` which agree outside a ball, of the same area**, have unit
normal fields on a larger ball which agree near its boundary. -/
theorem p1hd_plane {V : ℂ → E3} (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (hU1 : ∀ z, inner ℝ (U z) (U z) = 1) (hV1 : ∀ z, inner ℝ (V z) (V z) = 1) {r : ℝ}
    (hr : ∀ z, r < ‖z‖ → U z = V z) (hi : ∫ z, (p1hdDn U z - p1hdDn V z) = 0) :
    ∃ r' R : ℝ, 0 < r' ∧ r ≤ r' ∧ r' < R ∧ ∃ a c, P1hdFr (ball 0 R) U a ∧ P1hdFr (ball 0 R) V c ∧
      ∀ z, r' < ‖z‖ → ‖z‖ < R → a z = c z := by
  have hd : ContDiff ℝ ∞ fun z => p1hdDn U z - p1hdDn V z :=
    (p1hdDn_smooth hU).sub (p1hdDn_smooth hV)
  have hev : ∀ z, r < ‖z‖ → U =ᶠ[𝓝 z] V := fun z hz => by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw using hr w hw
  have hc : HasCompactSupport fun z => p1hdDn U z - p1hdDn V z :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) r) fun z hz => by
      by_contra h
      rw [mem_closedBall_zero_iff, not_le] at h
      apply hz
      simp only [p1hdDn, (hev z h).fderiv_eq, (hev z h).self_of_nhds, sub_self]
  obtain ⟨β, hβ, hβc, hβd⟩ := p1jc_plane_form hd hc hi
  obtain ⟨r₁, hr₁⟩ := hβc.isCompact.isBounded.subset_closedBall 0
  set r' := max (max r r₁) 1 with hr'
  have hr'0 : 0 < r' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hrr' : r ≤ r' := (le_max_left _ _).trans (le_max_left _ _)
  have hr₁' : r₁ ≤ r' := (le_max_right _ _).trans (le_max_left _ _)
  have hβ0 : ∀ z, r' < ‖z‖ → β z = 0 := fun z hz => by
    by_contra h
    have := mem_closedBall_zero_iff.1 (hr₁ (subset_tsupport _ h))
    linarith
  set B := ball (0 : ℂ) (r' + 1) with hBd
  have hB : IsOpen B := isOpen_ball
  obtain ⟨a, ha⟩ := p1hd_frame hU hU1 (r' + 1)
  obtain ⟨c, hcc⟩ := p1hd_frame hV hV1 (r' + 1)
  -- the difference of the connection forms and `β` is exact
  have hs1 := p1hdAl_smooth hU ha hB
  have hs2 := p1hdAl_smooth hV hcc hB
  set γ : ℂ → ℂ →L[ℝ] ℝ := fun z => p1hdAl V c z - p1hdAl U a z - β z with hγ
  have hγs : ContDiffOn ℝ ∞ γ B := (hs2.sub hs1).sub hβ.contDiffOn
  obtain ⟨φ, hφ⟩ := (convex_ball (0 : ℂ) (r' + 1)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    hB (hγs.differentiableOn (by simp)) (fun z hz v w => by
      have d1 := ((hs1.contDiffAt (hB.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      have d2 := ((hs2.contDiffAt (hB.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      have d3 := (hβ.differentiable (by simp) z).hasFDerivAt
      have k1 := p1hd_curv hU hU1 ha hB hz v w
      have k2 := p1hd_curv hV hV1 hcc hB hz v w
      have k3 := hβd z v w
      rw [p1hdDn_apply] at k1 k2
      have h4 : fderiv ℝ γ z = _ := ((d2.sub d1).sub d3).fderiv
      rw [h4]
      simp only [sub_apply]
      linear_combination k2 - k1 - k3)
  have hφs : ContDiffOn ℝ ∞ φ B := by
    rw [contDiffOn_infty_iff_fderiv_of_isOpen hB]
    exact ⟨fun z hz => (hφ z hz).differentiableAt.differentiableWithinAt,
      hγs.congr fun z hz => (hφ z hz).fderiv⟩
  have ha' := ha.rot hU hU1 hφs
  set O : Set ℂ := {z | r' < ‖z‖ ∧ ‖z‖ < r' + 1} with hO
  have hOo : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hOB : O ⊆ B := fun z hz => mem_ball_zero_iff.2 hz.2
  have hOc : IsPreconnected O := p1hd_annulus r' (r' + 1) hr'0.le
  have hUV : ∀ z ∈ O, U z = V z := fun z hz => hr z (hrr'.trans_lt hz.1)
  -- on the annulus the turned field and `c` have the same connection form
  have hcO : P1hdFr O U c := ⟨hcc.smooth.mono hOB, fun z hz => hcc.one z (hOB hz),
    fun z hz => by rw [hUV z hz]; exact hcc.perp z (hOB hz)⟩
  have haO : P1hdFr O U (p1hdRot U a φ) := ⟨ha'.smooth.mono hOB, fun z hz => ha'.one z (hOB hz),
    fun z hz => ha'.perp z (hOB hz)⟩
  have hform : ∀ z ∈ O, p1hdAl U (p1hdRot U a φ) z = p1hdAl U c z := fun z hz => by
    rw [p1hd_al_rot ha hB hU hU1 (hOB hz) (hφ z (hOB hz))]
    simp only [hγ, hβ0 z hz.1, p1hdAl, hUV z hz]
    abel
  obtain ⟨haX, haXf⟩ := haO.cross hOo hU hU1
  obtain ⟨z₀, hz₀⟩ : ∃ z, z ∈ O := ⟨((r' + 1 / 2 : ℝ) : ℂ), by
    have : ‖((r' + 1 / 2 : ℝ) : ℂ)‖ = r' + 1 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    constructor <;> rw [this] <;> linarith⟩
  have c1 := fun z hz => p1hd_angle haO hcO hOo hOc hU hU1 hform (z := z) (w := z₀) hz hz₀
  have c2 := fun z hz => p1hd_angle haX hcO hOo hOc hU hU1
    (fun z hz => (haXf z hz).trans (hform z hz)) (z := z) (w := z₀) hz hz₀
  set x := inner ℝ (p1hdRot U a φ z₀) (c z₀) with hx
  set y := inner ℝ (crossL (U z₀) (p1hdRot U a φ z₀)) (c z₀) with hy
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    have h1 := p1hd_inner_expand (hU1 z₀) (haO.one z₀ hz₀) (haO.perp z₀ hz₀) (c z₀) (c z₀)
    rw [hcO.one z₀ hz₀, hcO.perp z₀ hz₀, ← hx, ← hy] at h1
    linarith
  obtain ⟨θ, hθ1, hθ2⟩ : ∃ θ : ℝ, Real.cos θ = x ∧ Real.sin θ = y := by
    have hn : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_mk]
      linarith
    have h0 : (⟨x, y⟩ : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
    exact ⟨Complex.arg ⟨x, y⟩, by rw [Complex.cos_arg h0, hn, div_one],
      by rw [Complex.sin_arg, hn, div_one]⟩
  refine ⟨r', r' + 1, hr'0, hrr', by linarith, p1hdRot U (p1hdRot U a φ) fun _ => θ, c,
    ha'.rot hU hU1 contDiffOn_const, hcc, fun z h1 h2 => ?_⟩
  have hz : z ∈ O := ⟨h1, h2⟩
  rw [p1hdRot, hθ1, hθ2]
  conv_rhs => rw [p1hd_expand (hU1 z) (haO.one z hz) (haO.perp z hz) (c z), hcO.perp z hz,
    c1 z hz, c2 z hz, zero_smul, add_zero]

end Conn
end GWMemoir
