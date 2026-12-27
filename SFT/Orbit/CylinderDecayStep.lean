import SFT.Building.EndRegularityLoop
import SFT.Orbit.CylinderDecayLinear
import SFT.Orbit.CylinderDecayCompare

/-!
# Holomorphic cylinders near a loop: definitions and first estimates

Hofer–Wysocki–Zehnder, *Finite energy cylinders of small area*, Ergodic Theory Dynam. Systems 22 (2002); Fish–Hofer, *Lectures on Polyfolds and Symplectic
Field Theory*, arXiv 1808.07147, §18.3 (the asymptotic operator and its spectral gap).  The argument below is ours.

* `OrbitLoop`: a loop `q` with a frame (`SFT.FrameLoop`) in a space with a direction `e` such that `J` does not depend on this direction, `T e + J(q) q' = 0`,
  and the kernel of the asymptotic operator consists of the variations of the constants in `Z_{a,m}(s, t) = (T s + a) e + q(t + m)`.
* `OrbitLoop.IsSol`: `w_s + J(w) w_t = 0` on a part of the cylinder.
* **`OrbitLoop.exists_compare`**: all derivatives of `w - Z_c` are bounded by its supremum on a disc.
* `OrbitLoop.G_lin`: the linearized operator on `w - Z_0`, in the frame, is of second order in `w - Z_0`.
* `OrbitLoop.cut`: the cut-off functions of a window of length `L`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module Metric
open scoped RealInnerProductSpace ContDiff
open GWMemoir GWMemoir.General SFT.Fredholm

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable (E F) in
/-- **A loop with a translation direction**: `J` is invariant in the direction `e`, the maps `(T s + a) e + q(t + m)` are solutions, and the kernel of the
asymptotic operator in the frame consists of the variations of the constants `a`, `m`. -/
structure OrbitLoop (J₀ : ComplexStr E) (S : C(S¹, E →L[ℝ] E)) extends FrameLoop E F J₀ S where
  /-- the direction of the translations -/
  e : F
  /-- the period -/
  T : ℝ
  inv : ∀ x (r : ℝ), J (x + r • e) = J x
  hol : ∀ t, T • e + J (q t) (deriv q t) = 0
  ker : ∀ κ ∈ kerLoops J₀ S, ∃ r ρ : ℝ, ∀ t : ℝ, G t (κ (t : S¹)) = r • e + ρ • deriv q t
  /-- the constant in the lower bound -/
  ind : ℝ
  ind_pos : 0 < ind
  le_ind : ∀ r ρ t : ℝ, ind * (|r| + |ρ|) ≤ ‖r • e + ρ • deriv q t‖

namespace OrbitLoop

variable {J₀ : ComplexStr E} {S : C(S¹, E →L[ℝ] E)} (Γ : OrbitLoop E F J₀ S)

/-- The solution `(T s + a) e + q(t + m)`, `c = (a, m)`. -/
def Z (c : ℝ × ℝ) (p : ℝ × ℝ) : F := (Γ.T * p.1 + c.1) • Γ.e + Γ.q (p.2 + c.2)

/-- **`w_s + J(w) w_t = 0`** for `s ∈ I`; `w` is smooth and `1`-periodic in `t`. -/
structure IsSol (I : Set ℝ) (w : ℝ × ℝ → F) : Prop where
  smooth : ContDiffOn ℝ ∞ w (I ×ˢ univ)
  per : ∀ s t, w (s, t + 1) = w (s, t)
  eq : ∀ p ∈ I ×ˢ (univ : Set ℝ), fderiv ℝ w p (1, 0) + Γ.J (w p) (fderiv ℝ w p (0, 1)) = 0

/-- On the window `|s - s₀| ≤ 1` the map differs from `Z_c` by at most `b`. -/
def Win (w : ℝ × ℝ → F) (s₀ : ℝ) (c : ℝ × ℝ) (b : ℝ) : Prop := ∀ s t, |s - s₀| ≤ 1 → ‖w (s, t) - Γ.Z c (s, t)‖ ≤ b

variable {Γ}

theorem IsSol.mono {I I' : Set ℝ} {w : ℝ × ℝ → F} (h : Γ.IsSol I w) (hI : I' ⊆ I) : Γ.IsSol I' w :=
  ⟨h.smooth.mono (prod_mono hI Subset.rfl), h.per, fun p hp => h.eq p ⟨hI hp.1, hp.2⟩⟩

theorem Win.mono {w : ℝ × ℝ → F} {s₀ : ℝ} {c : ℝ × ℝ} {b b' : ℝ} (h : Γ.Win w s₀ c b) (hb : b ≤ b') : Γ.Win w s₀ c b' := fun s t hs => (h s t hs).trans hb

variable (Γ)

theorem contDiff_Z (c : ℝ × ℝ) : ContDiff ℝ ∞ (Γ.Z c) :=
  (((contDiff_const.mul contDiff_fst).add contDiff_const).smul contDiff_const).add (Γ.smooth_q.comp (contDiff_snd.add contDiff_const))

theorem hasFDerivAt_Z (c p : ℝ × ℝ) : HasFDerivAt (Γ.Z c)
    ((Γ.T • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight Γ.e + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv Γ.q (p.2 + c.2))) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => (Γ.T * p.1 + c.1) • Γ.e) ((Γ.T • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight Γ.e) p :=
    ((hasFDerivAt_fst.const_mul Γ.T).add_const c.1).smul_const Γ.e
  have h2 : HasDerivAt (fun x => Γ.q (x + c.2)) (deriv Γ.q (p.2 + c.2)) p.2 :=
    (((Γ.smooth_q.differentiable (by simp)) (p.2 + c.2)).hasDerivAt).comp_add_const p.2 c.2
  refine h1.add ((HasFDerivAt.comp (g := fun x => Γ.q (x + c.2)) (f := Prod.snd) p h2.hasFDerivAt hasFDerivAt_snd).congr_fderiv ?_)
  ext <;> simp

theorem fderiv_Z (c p : ℝ × ℝ) (v : ℝ × ℝ) : fderiv ℝ (Γ.Z c) p v = (Γ.T * v.1) • Γ.e + v.2 • deriv Γ.q (p.2 + c.2) := by
  rw [(Γ.hasFDerivAt_Z c p).fderiv]; simp

theorem J_Z (c p : ℝ × ℝ) (z : F) : Γ.J (Γ.Z c p + z) = Γ.J (Γ.q (p.2 + c.2) + z) := by
  rw [Z, show (Γ.T * p.1 + c.1) • Γ.e + Γ.q (p.2 + c.2) + z = Γ.q (p.2 + c.2) + z + (Γ.T * p.1 + c.1) • Γ.e by abel, Γ.inv]

theorem per_dq (t : ℝ) : deriv Γ.q (t + 1) = deriv Γ.q t := FrameLoop.per_deriv Γ.per_q t

theorem isSol_Z (c : ℝ × ℝ) : Γ.IsSol univ (Γ.Z c) where
  smooth := (Γ.contDiff_Z c).contDiffOn
  per s t := by simp only [Z]; rw [show t + 1 + c.2 = t + c.2 + 1 by ring, Γ.per_q]
  eq p _ := by
    have h := Γ.J_Z c p 0
    rw [add_zero, add_zero] at h
    rw [fderiv_Z, fderiv_Z, h]
    simpa using Γ.hol (p.2 + c.2)

/-- `Z_c - Z_{c'}` does not depend on `s`. -/
theorem Z_sub (c c' : ℝ × ℝ) (s s' t : ℝ) : Γ.Z c (s, t) - Γ.Z c' (s, t) = Γ.Z c (s', t) - Γ.Z c' (s', t) := by
  simp only [Z]; module

/-! ## 1. Bounds along the loop -/

theorem exists_bound_q {X : Type} [NormedAddCommGroup X] {f : ℝ → X} (hf : Continuous f) (hp : ∀ t, f (t + 1) = f t) : ∃ C, 0 ≤ C ∧ ∀ t, ‖f t‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hf.continuousOn
  refine ⟨|C|, abs_nonneg _, fun t => ?_⟩
  have h : f t = f (Int.fract t) := by
    have := (show Function.Periodic f 1 from hp).sub_zsmul_eq ⌊t⌋ (x := t)
    rw [← this, zsmul_eq_mul, mul_one]; rfl
  rw [h]; exact (hC _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩).trans (le_abs_self _)

/-- The points at distance `≤ 1` from the loop. -/
def tub : Set F := cthickening 1 (Γ.q '' Icc 0 1)

theorem isCompact_tub : IsCompact Γ.tub := (isCompact_Icc.image Γ.smooth_q.continuous).cthickening

theorem q_mem (t : ℝ) : Γ.q t ∈ Γ.q '' Icc 0 1 := by
  refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
  have := (show Function.Periodic Γ.q 1 from Γ.per_q).sub_zsmul_eq ⌊t⌋ (x := t)
  rw [← this, zsmul_eq_mul, mul_one]; rfl

theorem mem_tub (t : ℝ) {z : F} (hz : ‖z‖ ≤ 1) : Γ.q t + z ∈ Γ.tub :=
  mem_cthickening_of_dist_le _ (Γ.q t) _ _ (Γ.q_mem t) (by simpa using hz)

/-- **Taylor's formula for `J` along the loop**, with uniform constants. -/
theorem exists_taylor : ∃ C, 0 ≤ C ∧ ∀ (t : ℝ) (z : F), ‖z‖ ≤ 1 → ‖Γ.J (Γ.q t + z)‖ ≤ C ∧ ‖Γ.J (Γ.q t + z) - Γ.J (Γ.q t)‖ ≤ C * ‖z‖ ∧
    ‖Γ.J (Γ.q t + z) - Γ.J (Γ.q t) - fderiv ℝ Γ.J (Γ.q t) z‖ ≤ C * ‖z‖ ^ 2 := by
  obtain ⟨D, hD, hD1⟩ := exists_hadamard Γ.smooth_J
  obtain ⟨D₂, hD₂, hD₂1⟩ := exists_hadamard hD
  obtain ⟨C₀, h0⟩ := Γ.isCompact_tub.exists_bound_of_continuousOn Γ.smooth_J.continuous.continuousOn
  have hK : IsCompact ((Γ.q '' Icc 0 1) ×ˢ closedBall (0 : F) 1) := (isCompact_Icc.image Γ.smooth_q.continuous).prod (isCompact_closedBall _ _)
  obtain ⟨C₁, h1⟩ := hK.exists_bound_of_continuousOn hD.continuous.continuousOn
  obtain ⟨C₂, h2⟩ := (hK.image (f := fun p : F × F => (((p.1, (0 : F)), ((0 : F), p.2)) : (F × F) × F × F)) (by fun_prop)).exists_bound_of_continuousOn hD₂.continuous.continuousOn
  have hd : ∀ t, fderiv ℝ Γ.J (Γ.q t) = D (Γ.q t, 0) := fun t => by
    have a1 : HasFDerivAt (fun z => Γ.J (Γ.q t + z)) (fderiv ℝ Γ.J (Γ.q t)) 0 := by
      have := (Γ.smooth_J.differentiable (by simp) (Γ.q t)).hasFDerivAt
      rw [← add_zero (Γ.q t)] at this
      exact (HasFDerivAt.comp (g := Γ.J) (f := fun z => Γ.q t + z) (0 : F) this ((hasFDerivAt_id (0 : F)).const_add (Γ.q t))).congr_fderiv (by ext v; simp)
    have a2 : HasFDerivAt (fun z => Γ.J (Γ.q t) + D (Γ.q t, z) z) (D (Γ.q t, 0)) 0 := by
      have b1 : HasFDerivAt (fun z => D (Γ.q t, z)) (fderiv ℝ (fun z => D (Γ.q t, z)) 0) 0 :=
        ((hD.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) 0).hasFDerivAt
      have := ((b1.clm_apply (hasFDerivAt_id (0 : F))).const_add (Γ.J (Γ.q t)))
      refine this.congr_fderiv ?_
      ext v; simp
    refine a1.unique (a2.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_))
    change Γ.J (Γ.q t + z) = Γ.J (Γ.q t) + D (Γ.q t, z) z
    rw [← hD1]; abel
  refine ⟨|C₀| + |C₁| + |C₂|, by positivity, fun t z hz => ⟨(h0 _ (Γ.mem_tub t hz)).trans ?_, ?_, ?_⟩⟩
  · linarith [le_abs_self C₀, abs_nonneg C₁, abs_nonneg C₂]
  · rw [hD1]
    refine ((D (Γ.q t, z)).le_opNorm z).trans (mul_le_mul_of_nonneg_right ((h1 (Γ.q t, z) ⟨Γ.q_mem t, by simpa using hz⟩).trans ?_) (norm_nonneg _))
    linarith [le_abs_self C₁, abs_nonneg C₀, abs_nonneg C₂]
  · have e1 : D (Γ.q t, z) - D (Γ.q t, 0) = D₂ ((Γ.q t, 0), (0, z)) (0, z) := by
      rw [← hD₂1]; simp
    rw [hD1, hd, ← sub_apply, e1]
    refine (ContinuousLinearMap.le_opNorm _ z).trans ?_
    have b1 : ‖D₂ ((Γ.q t, 0), (0, z)) (0, z)‖ ≤ |C₂| * ‖z‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((h2 _ ⟨(Γ.q t, z), ⟨Γ.q_mem t, by simpa using hz⟩, rfl⟩).trans (le_abs_self _)) ?_ (norm_nonneg _) (abs_nonneg _))
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    have : |C₂| ≤ |C₀| + |C₁| + |C₂| := by linarith [abs_nonneg C₀, abs_nonneg C₁]
    calc _ ≤ |C₂| * ‖z‖ * ‖z‖ := mul_le_mul_of_nonneg_right b1 (norm_nonneg _)
      _ = |C₂| * ‖z‖ ^ 2 := by ring
      _ ≤ _ := by gcongr

/-- `q(t + ρ) = q(t) + ρ q'(t) + O(ρ²)`, uniformly. -/
theorem exists_taylor_q : ∃ C, 0 ≤ C ∧ ∀ t ρ : ℝ, ‖Γ.q (t + ρ) - Γ.q t - ρ • deriv Γ.q t‖ ≤ C * ρ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_q (f := deriv (deriv Γ.q)) ((contDiff_infty_iff_deriv.1 Γ.smooth_dq).2.continuous) (FrameLoop.per_deriv Γ.per_dq)
  have hq := Γ.smooth_q.differentiable (by simp)
  have hq' := Γ.smooth_dq.differentiable (by simp)
  have h1 : ∀ t x : ℝ, ‖deriv Γ.q (t + x) - deriv Γ.q t‖ ≤ C * |x| := fun t x => by
    have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := deriv Γ.q) (fun y _ => hq' y) (fun y _ => hC y) (mem_univ t) (mem_univ (t + x))
    simpa using this
  refine ⟨C, hC0, fun t ρ => ?_⟩
  have h2 : ∀ x, HasDerivAt (fun x => Γ.q (t + x) - x • deriv Γ.q t) (deriv Γ.q (t + x) - deriv Γ.q t) x := fun x => by
    have := ((hq (t + x)).hasDerivAt.comp_const_add t x).sub ((hasDerivAt_id x).smul_const (deriv Γ.q t))
    exact this.congr_deriv (by simp)
  have h3 := (convex_uIcc (0 : ℝ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => Γ.q (t + x) - x • deriv Γ.q t) (C := C * |ρ|)
    (fun x _ => (h2 x).hasDerivWithinAt) (fun x hx => (h1 t x).trans (mul_le_mul_of_nonneg_left (by
      have := abs_sub_left_of_mem_uIcc hx; simpa using this) hC0)) left_mem_uIcc right_mem_uIcc
  have e : Γ.q (t + ρ) - Γ.q t - ρ • deriv Γ.q t = (Γ.q (t + ρ) - ρ • deriv Γ.q t) - (Γ.q (t + 0) - (0 : ℝ) • deriv Γ.q t) := by
    rw [add_zero, zero_smul]; abel
  rw [e]
  refine h3.trans (le_of_eq ?_)
  rw [sub_zero, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs]

/-! ## 2. The derivatives of the difference -/

/-- `J² = -1` at the values near the loop. -/
theorem J_sq (c p : ℝ × ℝ) {z : F} (hz : ‖z‖ < Γ.ε) (u : F) : Γ.J (Γ.Z c p + z) (Γ.J (Γ.Z c p + z) u) = -u := by
  rw [J_Z]; exact Γ.sq _ _ hz u

/-- **The derivatives of `w - Z_c`** are bounded by the supremum of `|w - Z_c|` over a slightly larger set. -/
theorem exists_compare (B : ℝ) : ∃ ρ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ < Γ.ε ∧ ∀ k : ℕ, ∃ C, 0 ≤ C ∧ ∀ (w : ℝ × ℝ → F) (c p : ℝ × ℝ) (ε : ℝ), 0 < ε → ε ≤ ρ → Γ.IsSol (ball p.1 (1 / 2)) w →
    (∀ x ∈ ball p.1 (1 / 2) ×ˢ (univ : Set ℝ), ‖fderiv ℝ w x‖ ≤ B) → (∀ s t, |s - p.1| < 1 / 2 → ‖w (s, t) - Γ.Z c (s, t)‖ ≤ ε) →
    ‖iteratedFDeriv ℝ k (fun x => w x - Γ.Z c x) p‖ ≤ C * ε := by
  let φ : ℂ →L[ℝ] ℝ × ℝ := Complex.reCLM.prod Complex.imCLM
  let ψ : ℝ × ℝ →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)
  have hφψ : ∀ x, φ (ψ x) = x := fun x => Complex.equivRealProdCLM.apply_symm_apply x
  obtain ⟨Bq, hBq0, hBq⟩ := exists_bound_q Γ.smooth_dq.continuous Γ.per_dq
  let B' := (|B| + (|Γ.T| * ‖Γ.e‖ + Bq)) * ‖φ‖
  let W : Set F := ⋃ t, ball (Γ.q t) Γ.ε
  have hW : IsOpen W := isOpen_iUnion fun _ => isOpen_ball
  have hsq : ∀ y ∈ W, ∀ v, Γ.J y (Γ.J y v) = -v := fun y hy v => by
    obtain ⟨t, ht⟩ := mem_iUnion.1 hy
    have := Γ.sq t (y - Γ.q t) (by rw [← dist_eq_norm]; exact ht) v
    rwa [add_sub_cancel] at this
  obtain ⟨ρ, hρ, h⟩ := CylDecay.exists_compare_bound Γ.smooth_J hW hsq (isCompact_Icc.image Γ.smooth_q.continuous (s := Icc (0 : ℝ) 1))
    (by rintro _ ⟨t, -, rfl⟩; exact mem_iUnion.2 ⟨t, mem_ball_self Γ.ε_pos⟩) B' (R := 1 / 2) (by norm_num)
  refine ⟨min ρ (min 1 (Γ.ε / 2)), lt_min hρ (lt_min one_pos (half_pos Γ.ε_pos)), (min_le_right _ _).trans (min_le_left _ _),
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self Γ.ε_pos), fun k => ?_⟩
  obtain ⟨C, hC0, hC⟩ := h k
  refine ⟨C * ‖ψ‖ ^ k, by positivity, fun w c p ε hε hερ hw hB hd => ?_⟩
  have hερ' : ε ≤ ρ := hερ.trans (min_le_left _ _)
  have hεε : ε < Γ.ε := (hερ.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (half_lt_self Γ.ε_pos)
  set τ : ℝ := Γ.T * p.1 + c.1
  have hball : ∀ z ∈ ball (ψ p) (1 / 2 : ℝ), φ z ∈ ball p.1 (1 / 2) ×ˢ (univ : Set ℝ) := fun z hz => by
    refine ⟨?_, mem_univ _⟩
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have h1 := (Complex.abs_re_le_norm (z - ψ p)).trans_lt hz
    rw [Complex.sub_re] at h1; exact h1
  -- the curves
  have hcurve : ∀ f : ℝ × ℝ → F, Γ.IsSol (ball p.1 (1 / 2)) f → (∀ s t, |s - p.1| < 1 / 2 → ‖f (s, t) - Γ.Z c (s, t)‖ < Γ.ε) →
      IsLocalCurve Γ.J (ball (ψ p) (1 / 2)) (fun z => f (φ z) - τ • Γ.e) ∧ ∀ z ∈ ball (ψ p) (1 / 2 : ℝ), fderiv ℝ (fun z => f (φ z) - τ • Γ.e) z = (fderiv ℝ f (φ z)).comp φ := fun f hf hfZ => by
    have hdf : ∀ z ∈ ball (ψ p) (1 / 2 : ℝ), HasFDerivAt (fun z => f (φ z) - τ • Γ.e) ((fderiv ℝ f (φ z)).comp φ) z := fun z hz =>
      (HasFDerivAt.comp (g := f) (f := φ) z ((hf.smooth.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds (hball z hz))).differentiableAt (by simp)).hasFDerivAt φ.hasFDerivAt).sub_const _
    refine ⟨⟨(hf.smooth.comp φ.contDiff.contDiffOn hball).sub contDiffOn_const, fun z hz => ?_⟩, fun z hz => (hdf z hz).fderiv⟩
    rw [(hdf z hz).fderiv]
    have e1 : φ 1 = (1, 0) := rfl
    have e2 : φ Complex.I = (0, 1) := rfl
    have h1 := hf.eq _ (hball z hz)
    have h2 : Γ.J (f (φ z) - τ • Γ.e) = Γ.J (f (φ z)) := by rw [sub_eq_add_neg, ← neg_smul, Γ.inv]
    have h3 := Γ.J_sq c (φ z) (z := f (φ z) - Γ.Z c (φ z)) (hfZ (φ z).1 (φ z).2 (hball z hz).1) (fderiv ℝ f (φ z) (0, 1))
    rw [add_sub_cancel] at h3
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e1, e2, h2, eq_neg_of_add_eq_zero_left h1, map_neg, h3, neg_neg]
  have hZ := hcurve (Γ.Z c) ((Γ.isSol_Z c).mono (subset_univ _)) fun s t _ => by rw [sub_self, norm_zero]; exact Γ.ε_pos
  have hw' := hcurve w hw fun s t hs => (hd s t hs).trans_lt hεε
  have key := hC _ _ (ψ p) ε hε hερ' hZ.1 hw'.1 (fun z hz => ?_) (fun z hz => ?_) ?_ fun z hz => ?_
  · have e : (fun x => w x - Γ.Z c x) = (fun z => (w (φ z) - τ • Γ.e) - (Γ.Z c (φ z) - τ • Γ.e)) ∘ ψ := funext fun x => by
      simp only [comp_apply, hφψ]; abel
    have hs : ContDiffAt ℝ k (fun z => (w (φ z) - τ • Γ.e) - (Γ.Z c (φ z) - τ • Γ.e)) (ψ p) :=
      ((hw'.1.smooth.sub hZ.1.smooth).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))).of_le (by exact_mod_cast le_top)
    have e2 := Complex.equivRealProdCLM.symm.iteratedFDerivWithin_comp_right (fun z => (w (φ z) - τ • Γ.e) - (Γ.Z c (φ z) - τ • Γ.e)) uniqueDiffOn_univ (mem_univ (ψ p)) k (x := p)
    rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at e2
    rw [e]
    refine (congrArg norm e2).trans_le ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc _ ≤ C * ε * ‖ψ‖ ^ k := mul_le_mul_of_nonneg_right key (by positivity)
      _ = _ := by ring
  · rw [hZ.2 z hz]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine le_trans (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_) (le_add_of_nonneg_left (abs_nonneg B))
    rw [fderiv_Z, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_mul, Real.norm_eq_abs]
      calc |Γ.T| * ‖v.1‖ * ‖Γ.e‖ ≤ |Γ.T| * ‖v‖ * ‖Γ.e‖ := by gcongr; exact norm_fst_le v
        _ = _ := by ring
    · rw [norm_smul, mul_comm]
      exact mul_le_mul (hBq _) (norm_snd_le v) (norm_nonneg _) hBq0
  · rw [hw'.2 z hz]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact ((hB _ (hball z hz)).trans (le_abs_self _)).trans (le_add_of_nonneg_right (by positivity))
  · rw [hφψ, Z, add_sub_cancel_left]; exact Γ.q_mem _
  · rw [sub_sub_sub_cancel_right]; exact hd _ _ (hball z hz).1

/-! ## 3. The improvement -/

/-- The difference to `Z_0` in the frame: the linear part of the equation is quadratic. -/
theorem G_lin {w : ℝ × ℝ → F} {p : ℝ × ℝ} (hd : DifferentiableAt ℝ w p) (he : fderiv ℝ w p (1, 0) + Γ.J (w p) (fderiv ℝ w p (0, 1)) = 0) :
    Γ.G p.2 (CylDecay.lin J₀ S (fun p => Γ.L p.2 (w p - Γ.Z 0 p)) p) =
      -((Γ.J (Γ.q p.2 + (w p - Γ.Z 0 p)) - Γ.J (Γ.q p.2)) (fderiv ℝ (fun p => w p - Γ.Z 0 p) p (0, 1))) -
        (Γ.J (Γ.q p.2 + (w p - Γ.Z 0 p)) - Γ.J (Γ.q p.2) - fderiv ℝ Γ.J (Γ.q p.2) (w p - Γ.Z 0 p)) (deriv Γ.q p.2) := by
  have hZ := Γ.hasFDerivAt_Z 0 p
  have hh : DifferentiableAt ℝ (fun p => w p - Γ.Z 0 p) p := hd.sub hZ.differentiableAt
  obtain ⟨h1, h2⟩ := Γ.toFrameLoop.fderiv_frame hh
  have e1 : ∀ v, fderiv ℝ (fun p => w p - Γ.Z 0 p) p v = fderiv ℝ w p v - ((Γ.T * v.1) • Γ.e + v.2 • deriv Γ.q p.2) := fun v => by
    have := Γ.fderiv_Z 0 p v
    rw [Prod.snd_zero, add_zero] at this
    rw [← this]; exact congrArg (fun T : ℝ × ℝ →L[ℝ] F => T v) (hd.hasFDerivAt.sub hZ.differentiableAt.hasFDerivAt).fderiv
  set h := w p - Γ.Z 0 p with hh0
  have hS := Γ.S_eq p.2 (Γ.L p.2 h)
  rw [Γ.G_L] at hS
  have hw : Γ.J (w p) = Γ.J (Γ.q p.2 + h) := by
    have := Γ.J_Z 0 p h
    rw [Prod.snd_zero, add_zero, hh0, add_sub_cancel] at this; exact this
  have hol := Γ.hol p.2
  rw [hw] at he
  rw [CylDecay.lin, map_add, map_add, h1, ← hS, ← Γ.J_eq, h2, e1, e1]
  have a1 : fderiv ℝ w p (1, 0) = -Γ.J (Γ.q p.2 + h) (fderiv ℝ w p (0, 1)) := eq_neg_of_add_eq_zero_left he
  have a2 : Γ.T • Γ.e = -Γ.J (Γ.q p.2) (deriv Γ.q p.2) := eq_neg_of_add_eq_zero_left hol
  rw [a1]
  simp only [mul_one, mul_zero, zero_smul, add_zero, zero_add, one_smul, a2, map_sub, sub_apply]
  abel

/-- The derivative of a cut-off function is bounded. -/
theorem exists_cut_bound : ∃ C, 0 < C ∧ ∀ x, |deriv Real.smoothTransition x| ≤ C := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hc : Continuous (deriv Real.smoothTransition) := (contDiff_infty_iff_deriv.1 hs).2.continuous
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hc.continuousOn
  refine ⟨|C| + 1, by positivity, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hC x hx).trans ((le_abs_self C).trans (by linarith))
  · have h0 : deriv Real.smoothTransition x = 0 := by
      rcases not_and_or.1 hx with h | h
      · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds (not_le.1 h)] with y hy using Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
        rw [this.deriv_eq, deriv_const]
      · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds (not_le.1 h)] with y hy using Real.smoothTransition.one_of_one_le (le_of_lt hy)
        rw [this.deriv_eq, deriv_const]
    rw [h0, abs_zero]; positivity

/-- The cut-off function: `1` for `|s - s₀| ≤ L - 1`, `0` for `|s - s₀| ≥ L`. -/
def cut (s₀ L s : ℝ) : ℝ := Real.smoothTransition (L - (s - s₀)) * Real.smoothTransition (L + (s - s₀))

theorem contDiff_cut (s₀ L : ℝ) : ContDiff ℝ ∞ (cut s₀ L) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_id.sub contDiff_const)))

theorem cut_eq_one {s₀ L s : ℝ} (h : |s - s₀| ≤ L - 1) : cut s₀ L s = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [cut, Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem cut_eq_zero {s₀ L s : ℝ} (h : L ≤ |s - s₀|) : cut s₀ L s = 0 := by
  rcases le_abs.1 h with h | h
  · rw [cut, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [cut, Real.smoothTransition.zero_of_nonpos (x := L + (s - s₀)) (by linarith), mul_zero]

theorem cut_mem (s₀ L s : ℝ) : 0 ≤ cut s₀ L s ∧ cut s₀ L s ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩

theorem deriv_cut {C : ℝ} (hC : ∀ x, |deriv Real.smoothTransition x| ≤ C) (s₀ L s : ℝ) :
    |deriv (cut s₀ L) s| ≤ 2 * C ∧ (|s - s₀| < L - 1 → deriv (cut s₀ L) s = 0) := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd := hs.differentiable (by simp)
  have h1 : HasDerivAt (fun s => Real.smoothTransition (L - (s - s₀))) (-deriv Real.smoothTransition (L - (s - s₀))) s := by
    exact (HasDerivAt.scomp (g₁ := Real.smoothTransition) (h := fun s => L - (s - s₀)) s (hd (L - (s - s₀))).hasDerivAt
      (((hasDerivAt_id s).sub_const s₀).const_sub L)).congr_deriv (by simp)
  have h2 : HasDerivAt (fun s => Real.smoothTransition (L + (s - s₀))) (deriv Real.smoothTransition (L + (s - s₀))) s := by
    exact (HasDerivAt.scomp (g₁ := Real.smoothTransition) (h := fun s => L + (s - s₀)) s (hd (L + (s - s₀))).hasDerivAt
      (((hasDerivAt_id s).sub_const s₀).const_add L)).congr_deriv (by simp)
  constructor
  · have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    have h3 : deriv (cut s₀ L) s = _ := (h1.mul h2).deriv
    rw [h3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.smoothTransition.nonneg _), abs_of_nonneg (Real.smoothTransition.nonneg _), two_mul]
    refine add_le_add ?_ ?_
    · exact (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (hC _)
    · exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (hC _)
  · intro h
    have : cut s₀ L =ᶠ[𝓝 s] fun _ => 1 := by
      have ho : IsOpen {s | |s - s₀| < L - 1} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [ho.mem_nhds h] with y hy using cut_eq_one (le_of_lt hy)
    rw [this.deriv_eq, deriv_const]

end OrbitLoop

end SFT
