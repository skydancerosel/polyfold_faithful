import GWMemoir.ScSmoothHatAllTermD

/-!
# Shift families with an exponential factor in the gluing length

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the class of
families of Theorem 2.50, pp. 51–52), for the transitions between two ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])` (Lemmas 3.14–3.17, Prop 3.12, Thm 3.13).

The target change in the neck (`GWMemoir.P1NN61`) is read on a window of fixed width around the
middle `s = R/2` of the neck.  The maps moving functions to and from that window are shifts by
`±R/2` (and the twist), and they come with the scalar factors `e^{κR}` and `e^{-2κR}`.  This file
gives the class of such families and shows that it lies in the class `IsScFam n` of
`GWMemoir.ScSmoothHatAllFam`.

A datum `t : P1ndtXT Y` consists of an sc-operator `L : Zs k → Y`, a linear map `α` of the gluing
parameters `c = (R, ϑ)` and an exponent `ν`, with the decay
`e^{νR} ‖L τ_{α c} z‖ ≤ K e^{-εR} ‖z‖` on every level (`R ≥ 2`, some `ε > 0`), and the
periodicity of `τ_{α c}` in `ϑ`.  The family is

  `p1ndtFam π g t p = g(p) e^{ν R(π p)} · L ∘ τ_{α c(π p)}`  for `0 < |π p| < 1/2`, `0` otherwise.

* `p1ndtFam_bound`: `‖p1ndtFam π g t p‖ ≤ C (1 + ‖p‖)^N |π p|²` on every level, for `g` of
  polynomial growth in `e^{1/|a|}` (`CoefB`).
* `p1ndtFam_famC`, `p1ndtFam_famD`: continuity, and the derivative
  `p1ndtDer` (three families of the same kind: the derivative of the coefficient, and the
  derivatives `∂_s`, `∂_t` placed before the shift).
* **`isScFam_p1ndt`**: for a coefficient in `Coef n` the family is in `IsScFam n`.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev Asymptotics MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The shift as an sc-operator, and the data -/

section Data

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "hdm" m => δ_nonneg δ h0 hmono m

/-- The shift `τ_c` on `Zs k`. -/
def p1ndtSh (k : ℕ) (c : ℝ × ℝ) : ScOperator (Zs δ h0 hmono k) (Zs δ h0 hmono k) :=
  ofValSc (fun m => (shH c.1 c.2 : H (k + m) (hdm m) →L[ℝ] H (k + m) (hdm m)))
    fun _ x y h => val_shH_eq c.1 c.2 x y h

lemma p1ndtSh_apply (k : ℕ) (c : ℝ × ℝ) (m : ℕ) (z : (Zs δ h0 hmono k) m) :
    p1ndtSh δ h0 hmono k c m z = (shH c.1 c.2 : H (k + m) (hdm m) →L[ℝ] H (k + m) (hdm m)) z :=
  rfl

/-- **The data of a shift family**: an sc-operator `L` after the shift `τ_{α c}`, an exponent `ν`,
the decay of `e^{νR} L τ_{α c}` on every level, and the periodicity in the twist. -/
structure P1ndtXT (Y : ScBanach) where
  k : ℕ
  L : ScOperator (Zs δ h0 hmono k) Y
  α : ℝ × ℝ →L[ℝ] ℝ × ℝ
  ν : ℝ
  dec : ∃ ε > 0, ∀ m, ∃ K, 0 ≤ K ∧ ∀ c : ℝ × ℝ, 2 ≤ c.1 → ∀ z : (Zs δ h0 hmono k) m,
    Real.exp (ν * c.1) * ‖L m (p1ndtSh δ h0 hmono k (α c) m z)‖ ≤
      K * Real.exp (-(ε * c.1)) * ‖z‖
  per : ∀ (c : ℝ × ℝ) (j : ℤ) (m : ℕ) (z : (Zs δ h0 hmono k) m),
    p1ndtSh δ h0 hmono k (α (c.1, c.2 + j)) m z = p1ndtSh δ h0 hmono k (α c) m z

variable {δ h0 hmono} {Y : ScBanach}

/-- The sc-operator `L ∘ τ_{α c}`. -/
def P1ndtXT.op (t : P1ndtXT δ h0 hmono Y) (c : ℝ × ℝ) : ScOperator (Zs δ h0 hmono t.k) Y :=
  t.L.comp (p1ndtSh δ h0 hmono t.k (t.α c))

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

open scoped Classical in
/-- **The shift family** `g(p) e^{ν R(π p)} L τ_{α c(π p)}` on `0 < |π p| < 1/2`, `0` otherwise. -/
def p1ndtFam (π : P →L[ℝ] ℂ) (g : P → ℝ) (t : P1ndtXT δ h0 hmono Y) (p : P) :
    ScOperator (Zs δ h0 hmono t.k) Y :=
  if p ∈ omg π then smulSc (g p * Real.exp (t.ν * glLength (π p))) (t.op (cc (π p)))
  else ScOperator.zeroOp _ Y

variable {π : P →L[ℝ] ℂ} {g : P → ℝ} (t : P1ndtXT δ h0 hmono Y)

lemma p1ndtFam_of_mem {p : P} (hp : p ∈ omg π) (m : ℕ) (x : (Zs δ h0 hmono t.k) m) :
    p1ndtFam π g t p m x = (g p * Real.exp (t.ν * glLength (π p))) •
      t.L m (p1ndtSh δ h0 hmono t.k (t.α (cc (π p))) m x) := by
  simp only [p1ndtFam, if_pos hp]; rfl

lemma p1ndtFam_of_not {p : P} (hp : p ∉ omg π) (m : ℕ) (x : (Zs δ h0 hmono t.k) m) :
    p1ndtFam π g t p m x = 0 := by
  simp only [p1ndtFam, if_neg hp]; rfl

end Data

/-! ## 2. The bound -/

/-- `e^{-ε R} ≤ decayB δ' 0 R` for the weights `δ'_m = 2εm`. -/
lemma p1ndt_exp_le_decayB {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    Real.exp (-(ε * R)) ≤ decayB (fun m : ℕ => 2 * ε * m) 0 R := by
  unfold decayB
  simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul, zero_add, Nat.cast_one, mul_one,
    sub_zero]
  exact Real.exp_le_exp.2 (by nlinarith)

/-- `(e^{1/|a|})^N e^{-εR} ≤ C |a|²` for the exponential gluing profile. -/
lemma p1ndt_exp_mul_le (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ a : ℂ, a ≠ 0 →
      Real.exp ‖a‖⁻¹ ^ N * Real.exp (-(ε * glLength a)) ≤ C * ‖a‖ ^ 2 := by
  have hm : StrictMono (fun m : ℕ => 2 * ε * m) := fun i j h => by
    have : (i : ℝ) < j := by exact_mod_cast h
    nlinarith
  obtain ⟨C, hC, h⟩ := decayB_exp_le (fun m : ℕ => 2 * ε * m) hm 0 N
  refine ⟨C, hC, fun a ha => (mul_le_mul_of_nonneg_left (p1ndt_exp_le_decayB hε _)
    (by positivity)).trans (h a ha)⟩

section Bound

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {Y : ScBanach}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {π : P →L[ℝ] ℂ} {g : P → ℝ}
  (t : P1ndtXT δ h0 hmono Y)

/-- **The decay of the shift beats the growth of the coefficient.** -/
theorem p1ndtFam_bound (hg : CoefB π g) (m : ℕ) : ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ p
    (x : (Zs δ h0 hmono t.k) m),
    ‖p1ndtFam π g t p m x‖ ≤ C * (1 + ‖p‖) ^ N * ‖π p‖ ^ 2 * ‖x‖ := by
  obtain ⟨-, Cg, N, hgb⟩ := hg
  obtain ⟨ε, hε, hdec⟩ := t.dec
  obtain ⟨K, hK, hd⟩ := hdec m
  obtain ⟨C₁, hC₁, hdB⟩ := p1ndt_exp_mul_le ε hε N
  refine ⟨|Cg| * K * C₁, N, by positivity, fun p x => ?_⟩
  by_cases hp : p ∈ omg π
  · rw [p1ndtFam_of_mem t hp, norm_smul, norm_mul, Real.norm_eq_abs (Real.exp _),
      abs_of_pos (Real.exp_pos _)]
    have ha := hp.1
    have hR : 2 ≤ (cc (π p)).1 := two_le_glLength hp.1 hp.2
    have h1 := hd (cc (π p)) hR x
    have h3 : ‖g p‖ ≤ |Cg| * (1 + ‖p‖) ^ N * Real.exp ‖π p‖⁻¹ ^ N := by
      rw [Real.norm_eq_abs]
      refine (hgb p hp).trans ?_
      unfold cwt
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
        (by positivity)) (by positivity)
    have h4 := hdB (π p) ha
    have hcc : (cc (π p)).1 = glLength (π p) := rfl
    rw [hcc] at h1
    calc ‖g p‖ * Real.exp (t.ν * glLength (π p)) *
          ‖t.L m (p1ndtSh δ h0 hmono t.k (t.α (cc (π p))) m x)‖
        = ‖g p‖ * (Real.exp (t.ν * glLength (π p)) *
          ‖t.L m (p1ndtSh δ h0 hmono t.k (t.α (cc (π p))) m x)‖) := by ring
      _ ≤ (|Cg| * (1 + ‖p‖) ^ N * Real.exp ‖π p‖⁻¹ ^ N) *
          (K * Real.exp (-(ε * glLength (π p))) * ‖x‖) :=
          mul_le_mul h3 h1 (by positivity) (by positivity)
      _ = |Cg| * K * (1 + ‖p‖) ^ N * ‖x‖ *
          (Real.exp ‖π p‖⁻¹ ^ N * Real.exp (-(ε * glLength (π p)))) := by ring
      _ ≤ |Cg| * K * (1 + ‖p‖) ^ N * ‖x‖ * (C₁ * ‖π p‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  · rw [p1ndtFam_of_not t hp, norm_zero]; positivity

end Bound

/-! ## 3. Continuity -/

section Cont

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {Y : ScBanach}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {π : P →L[ℝ] ℂ} {g : P → ℝ}
  (t : P1ndtXT δ h0 hmono Y)

local notation "hdm" m => δ_nonneg δ h0 hmono m

/-- Near `p ∈ Ω`, the twist can be replaced by a continuous local lift. -/
lemma p1ndtFam_eventually_lift {p : P} (hp : p ∈ omg π) {θ : ℂ → ℝ}
    (hθk : ∀ a : ℂ, a ≠ 0 → ∃ k : ℤ, glTwist a = θ a + k) (m : ℕ) :
    ∀ᶠ p' in 𝓝 p, ∀ x : (Zs δ h0 hmono t.k) m, p1ndtFam π g t p' m x =
      (g p' * Real.exp (t.ν * glLength (π p'))) •
        t.L m (p1ndtSh δ h0 hmono t.k (t.α (glLength (π p'), θ (π p'))) m x) := by
  filter_upwards [(isOpen_omg π).mem_nhds hp] with p' hp' x
  rw [p1ndtFam_of_mem t hp']
  obtain ⟨j, hj⟩ := hθk (π p') hp'.1
  have := t.per (glLength (π p'), θ (π p')) j m x
  simp only at this
  rw [cc, hj, this]

/-- **Continuity of the shift families** on every level. -/
theorem p1ndtFam_famC (hg : CoefB π g) : FamC (ballπ π) (p1ndtFam π g t) := by
  intro m
  rintro ⟨p, x⟩ ⟨hp, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hΩ : p ∈ omg π
  · obtain ⟨θ, hθk, hθ⟩ := exists_twist_lift_deriv hΩ.1
    have hθc : ContinuousAt θ (π p) := hθ.self_of_nhds.continuousAt
    have hev := p1ndtFam_eventually_lift t hΩ hθk (g := g) m
    have hev' : (fun q : P × (Zs δ h0 hmono t.k) m => p1ndtFam π g t q.1 m q.2) =ᶠ[𝓝 (p, x)]
        fun q => (g q.1 * Real.exp (t.ν * glLength (π q.1))) •
          t.L m (p1ndtSh δ h0 hmono t.k (t.α (glLength (π q.1), θ (π q.1))) m q.2) := by
      filter_upwards [continuousAt_fst.eventually hev] with q hq using hq q.2
    refine ContinuousAt.congr ?_ hev'.symm
    have hgc : ContinuousAt g p := hg.1.continuousAt ((isOpen_omg π).mem_nhds hΩ)
    have hRc : ContinuousAt (fun p' : P => glLength (π p')) p :=
      (continuousAt_glLength hΩ.1).comp π.continuous.continuousAt
    have hc : ContinuousAt (fun p' : P => t.α (glLength (π p'), θ (π p'))) p :=
      t.α.continuous.continuousAt.comp (hRc.prodMk (hθc.comp π.continuous.continuousAt))
    have hpair : ContinuousAt (fun q : P × (Zs δ h0 hmono t.k) m =>
        ((t.α (glLength (π q.1), θ (π q.1)), q.2) :
          (ℝ × ℝ) × H (t.k + m) (hdm m))) (p, x) :=
      (ContinuousAt.comp (g := fun p' : P => t.α (glLength (π p'), θ (π p'))) (x := (p, x))
        hc continuousAt_fst).prodMk continuousAt_snd
    have hS := (continuous_shH_joint (k := t.k + m) (hd := hdm m)).continuousAt.comp hpair
    have hL := (t.L m).continuous.continuousAt.comp hS
    have hsc : ContinuousAt (fun q : P × (Zs δ h0 hmono t.k) m =>
        g q.1 * Real.exp (t.ν * glLength (π q.1))) (p, x) :=
      (hgc.comp continuousAt_fst).mul (Real.continuous_exp.continuousAt.comp
        (ContinuousAt.comp (g := fun p' : P => t.ν * glLength (π p')) (x := (p, x))
          (continuousAt_const.mul hRc) continuousAt_fst))
    exact hsc.smul hL
  · have h0p : π p = 0 := eq_zero_of_not_omg hp hΩ
    obtain ⟨C, N, hC, hb⟩ := p1ndtFam_bound t hg m
    rw [ContinuousAt, p1ndtFam_of_not t hΩ]
    refine squeeze_zero_norm (fun q => hb q.1 q.2) ?_
    have hc : Continuous fun q : P × (Zs δ h0 hmono t.k) m =>
        C * (1 + ‖q.1‖) ^ N * ‖π q.1‖ ^ 2 * ‖q.2‖ := by
      fun_prop
    have := hc.tendsto (p, x)
    simp only [h0p, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_mul] at this
    exact this

end Cont

/-! ## 4. The derivative -/

section Deriv

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {Y : ScBanach}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "hdm" m => δ_nonneg δ h0 hmono m

/-- The coefficient of the derivative of `g(p) e^{ν R(π p)}`. -/
def p1ndtCf0 (π : P →L[ℝ] ℂ) (g : P → ℝ) (ν : ℝ) (q : P × P) : ℝ :=
  fderiv ℝ g q.1 q.2 + ν * (g q.1 * glLengthD (π q.1) (π q.2))

variable (δ h0 hmono) in
/-- `∂_s` before the shift: `X¹ → Zs k`, `ξ ↦ ∂_s ξ` (weight `δ_{m+1}` included in `δ_m`). -/
def p1ndtDs (k : ℕ) : ScOperator (Zs δ h0 hmono k).shift (Zs δ h0 hmono k) :=
  (jSc δ h0 hmono k).comp (dsW δ h0 hmono k)

variable (δ h0 hmono) in
/-- `∂_t` before the shift. -/
def p1ndtDt (k : ℕ) : ScOperator (Zs δ h0 hmono k).shift (Zs δ h0 hmono k) :=
  (jSc δ h0 hmono k).comp (dtW δ h0 hmono k)

/-- **The derivative family** of a shift family: three shift families one level down. -/
def p1ndtDer (π : P →L[ℝ] ℂ) (g : P → ℝ) (t : P1ndtXT δ h0 hmono Y) (q : P × P) :
    ScOperator (Zs δ h0 hmono t.k).shift Y :=
  let π' := π.comp (ContinuousLinearMap.fst ℝ P P)
  (ScOperator.id Y).comp ((p1ndtFam π' (p1ndtCf0 π g t.ν) t q).comp (inclSc _)) +
    (ScOperator.id Y).comp ((p1ndtFam π' (cfD π g ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp t.α))
      t q).comp (p1ndtDs δ h0 hmono t.k)) +
    (ScOperator.id Y).comp ((p1ndtFam π' (cfD π g ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp t.α))
      t q).comp (p1ndtDt δ h0 hmono t.k))

variable {π : P →L[ℝ] ℂ} {g : P → ℝ} (t : P1ndtXT δ h0 hmono Y)

lemma p1ndtDer_of_not {q : P × P} (hq : q.1 ∉ omg π) (m : ℕ) (x : (Zs δ h0 hmono t.k).shift m) :
    p1ndtDer π g t q m x = 0 := by
  have hq' : q ∉ omg (π.comp (ContinuousLinearMap.fst ℝ P P)) := hq
  simp only [p1ndtDer, ScOperator.add_apply, ScOperator.comp_apply, p1ndtFam_of_not _ hq',
    map_zero, add_zero]

/-- At `π p = 0` the derivative is `0`. -/
lemma p1ndtFam_hasFDerivAt_zero (hg : CoefB π g) {p : P} (hp0 : π p = 0) (m : ℕ)
    (x : (Zs δ h0 hmono t.k) m) :
    HasFDerivAt (fun p' => p1ndtFam π g t p' m x) (0 : P →L[ℝ] Y m) p := by
  obtain ⟨C, N, hC, hb⟩ := p1ndtFam_bound t hg m
  have hp : p ∉ omg π := fun h => h.1 hp0
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [p1ndtFam_of_not t hp, sub_zero, ContinuousLinearMap.zero_apply]
  refine IsBigO.trans_isLittleO (g := fun h : P => ‖h‖ ^ 2) ?_ (isLittleO_norm_pow_id one_lt_two)
  refine IsBigO.of_bound (C * (2 + ‖p‖) ^ N * ‖π‖ ^ 2 * ‖x‖) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : P) one_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have e : π (p + h) = π h := by rw [map_add, hp0, zero_add]
  refine (hb (p + h) x).trans ?_
  rw [e, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : (1 + ‖p + h‖) ^ N ≤ (2 + ‖p‖) ^ N :=
    pow_le_pow_left₀ (by positivity) (by linarith [norm_add_le p h]) N
  have h2 : ‖π h‖ ^ 2 ≤ ‖π‖ ^ 2 * ‖h‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (π.le_opNorm h) 2
  calc C * (1 + ‖p + h‖) ^ N * ‖π h‖ ^ 2 * ‖x‖ ≤ C * (2 + ‖p‖) ^ N * (‖π‖ ^ 2 * ‖h‖ ^ 2) * ‖x‖ := by
        gcongr
    _ = _ := by ring

lemma p1ndt_jSc_dsW (k m : ℕ) (Y' : H (k + (m + 1)) (hdm (m + 1)))
    (W : H (k + m + 1) (hdm m)) (h : valCLM _ _ Y' = valCLM _ _ W) :
    p1ndtDs δ h0 hmono k m Y' = dsH (k + m) (hdm m) W :=
  jSc_dsW k m Y' W h

lemma p1ndt_jSc_dtW (k m : ℕ) (Y' : H (k + (m + 1)) (hdm (m + 1)))
    (W : H (k + m + 1) (hdm m)) (h : valCLM _ _ Y' = valCLM _ _ W) :
    p1ndtDt δ h0 hmono k m Y' = dtH (k + m) (hdm m) W :=
  jSc_dtW k m Y' W h

/-- **The derivative of a shift family** is `p1ndtDer`. -/
theorem p1ndtFam_famD (hg : CoefB π g) (hgd : ∀ p ∈ omg π, DifferentiableAt ℝ g p) :
    FamD (ballπ π) (p1ndtFam π g t) (p1ndtDer π g t) := by
  intro m ξ p hp
  by_cases hΩ : p ∈ omg π
  swap
  · refine ⟨0, p1ndtFam_hasFDerivAt_zero t hg (eq_zero_of_not_omg hp hΩ) m _, fun b => ?_⟩
    rw [p1ndtDer_of_not t (q := (p, b)) hΩ]; rfl
  have ha : π p ≠ 0 := hΩ.1
  obtain ⟨θ₀, hθk₀, hθ₀⟩ := exists_twist_lift_deriv ha
  obtain ⟨j, hj⟩ := hθk₀ (π p) ha
  set θ : ℂ → ℝ := fun z => θ₀ z + j with hθdef
  have hθk : ∀ z : ℂ, z ≠ 0 → ∃ k : ℤ, glTwist z = θ z + k := fun z hz => by
    obtain ⟨k, hk⟩ := hθk₀ z hz
    exact ⟨k - j, by rw [hk, hθdef]; push_cast; ring⟩
  have hθ : ∀ᶠ z in 𝓝 (π p), HasFDerivAt θ (glTwistD z) z := by
    filter_upwards [hθ₀] with z hz using hz.add_const _
  set ĉ : ℝ × ℝ := (glLength (π p), θ (π p))
  set Wv : H (t.k + m + 1) (hdm m) := inclH (hdm m) (hdm (m + 1)) le_rfl
    (hmono.monotone (Nat.le_succ m)) ξ
  have hJ : (Zs δ h0 hmono t.k).incl m ξ =
      inclH (hdm m) (hdm m) (Nat.le_succ (t.k + m)) le_rfl Wv := by
    apply valCLM_injective; rfl
  have hev := p1ndtFam_eventually_lift t hΩ hθk (g := g) m
  have hev' : (fun p' => p1ndtFam π g t p' m ((Zs δ h0 hmono t.k).incl m ξ)) =ᶠ[𝓝 p]
      fun p' => (g p' * Real.exp (t.ν * glLength (π p'))) •
        t.L m ((shH (t.α (glLength (π p'), θ (π p'))).1 (t.α (glLength (π p'), θ (π p'))).2 :
          H (t.k + m) (hdm m) →L[ℝ] H (t.k + m) (hdm m))
          (inclH (hdm m) (hdm m) (Nat.le_succ (t.k + m)) le_rfl Wv)) := by
    filter_upwards [hev] with p' hp'
    rw [hp', hJ]; rfl
  have hcD : HasFDerivAt (fun p' => (glLength (π p'), θ (π p'))) ((glD (π p)).comp π) p :=
    ((hasFDerivAt_glLength ha).prodMk hθ.self_of_nhds).comp p π.hasFDerivAt
  have hαD := t.α.hasFDerivAt.comp p hcD
  have hV := (hasFDerivAt_shH (k := t.k + m) (hd := hdm m) Wv (t.α ĉ)).comp p hαD
  have hRD : HasFDerivAt (fun p' => glLength (π p')) ((glLengthD (π p)).comp π) p :=
    (hasFDerivAt_glLength ha).comp p π.hasFDerivAt
  have hE := ((hRD.const_mul t.ν).exp)
  have hsc := (hgd p hΩ).hasFDerivAt.mul hE
  have hG := hsc.smul ((t.L m).hasFDerivAt.comp p hV)
  refine ⟨_, hG.congr_of_eventuallyEq hev', fun b => ?_⟩
  have hq : ((p, b) : P × P) ∈ omg (π.comp (ContinuousLinearMap.fst ℝ P P)) := hΩ
  have hcc : cc (π p) = ĉ := Prod.ext rfl hj
  have hι : inclSc (Zs δ h0 hmono t.k) m ξ =
      inclH (hdm m) (hdm m) (Nat.le_succ (t.k + m)) le_rfl Wv := hJ
  simp only [p1ndtDer, ScOperator.add_apply, ScOperator.comp_apply, p1ndtFam_of_mem _ hq,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', hcc]
  change _ = (ScOperator.id Y) m _ + (ScOperator.id Y) m _ + (ScOperator.id Y) m _
  simp only [ScOperator.id, ContinuousLinearMap.id_apply]
  rw [p1ndtSh_apply, p1ndtSh_apply, p1ndtSh_apply,
    p1ndt_jSc_dsW t.k m ξ Wv rfl, p1ndt_jSc_dtW t.k m ξ Wv rfl, hι]
  set E := Real.exp (t.ν * glLength (π p))
  set e := glD (π p) (π b)
  refine Eq.trans (b := (g p * E) • t.L m (-((t.α e).1 •
      (shH (t.α ĉ).1 (t.α ĉ).2 : H (t.k + m) (hdm m) →L[ℝ] H (t.k + m) (hdm m))
        (dsH (t.k + m) (hdm m) Wv) +
      (t.α e).2 • (shH (t.α ĉ).1 (t.α ĉ).2 : H (t.k + m) (hdm m) →L[ℝ] H (t.k + m) (hdm m))
        (dtH (t.k + m) (hdm m) Wv))) +
    (g p * (E * (t.ν * glLengthD (π p) (π b))) + E * fderiv ℝ g p b) •
      t.L m ((shH (t.α ĉ).1 (t.α ĉ).2 : H (t.k + m) (hdm m) →L[ℝ] H (t.k + m) (hdm m))
        (inclH (hdm m) (hdm m) (Nat.le_succ (t.k + m)) le_rfl Wv))) rfl ?_
  erw [map_neg (t.L m), map_add (t.L m), map_smul (t.L m), map_smul (t.L m)]
  simp only [p1ndtCf0, cfD, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  module

end Deriv

/-! ## 5. The induction -/

section Ind

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {Y : ScBanach}

/-- **The shift families are in the class `IsScFam n`** when the coefficient is in `Coef n`. -/
theorem isScFam_p1ndt (n : ℕ) : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (π : P →L[ℝ] ℂ) (t : P1ndtXT δ h0 hmono Y) {g : P → ℝ},
    Coef n P π g → IsScFam n P (Zs δ h0 hmono t.k) Y (ballπ π) (p1ndtFam π g t) := by
  induction n with
  | zero => intro P _ _ π t g hg; exact p1ndtFam_famC t hg
  | succ n ih =>
    intro P _ _ π t g hg
    refine ⟨p1ndtFam_famC t hg.coefB, p1ndtDer π g t, p1ndtFam_famD t hg.coefB hg.2.1, ?_⟩
    rw [← ballπ_fst]
    have hg1 : Coef n (P × P) (π.comp (ContinuousLinearMap.fst ℝ P P)) (fun q => g q.1) :=
      hg.of_succ.comp_clm (ContinuousLinearMap.fst ℝ P P) rfl
    have hc : ∀ φ : ℝ × ℝ →L[ℝ] ℝ,
        Coef n (P × P) (π.comp (ContinuousLinearMap.fst ℝ P P)) (cfD π g φ) := fun φ =>
      (hg1.mul (coef_glD_lin n π φ)).neg
    have h0c : Coef n (P × P) (π.comp (ContinuousLinearMap.fst ℝ P P)) (p1ndtCf0 π g t.ν) :=
      hg.2.2.add ((hg1.mul (coef_glLengthD n π)).smul t.ν)
    exact (((ih _ t h0c).sandwich (ScOperator.id Y) (inclSc _)).add
      ((ih _ t (hc _)).sandwich (ScOperator.id Y) (p1ndtDs δ h0 hmono t.k))).add
      ((ih _ t (hc _)).sandwich (ScOperator.id Y) (p1ndtDt δ h0 hmono t.k))

end Ind

end GWMemoir
