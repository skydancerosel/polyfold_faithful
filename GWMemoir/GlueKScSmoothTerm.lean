import GWMemoir.ScSmoothHatAllTermD

/-!
# Terms `τ_{α c} ∘ P ∘ τ_{γ c}` with a general middle operator `P`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116) and
Proposition 4.11 (p. 106).

The commutator term `K_a` of the filled section (`GWMemoir.GlueFilledK`) is built from the same
ingredients as `π̂_a` (Theorem 2.50(2), `GWMemoir.ScSmoothHatAll`): shifts by `R/2` and `ϑ`,
multiplications by functions of `s - R/2`, and in addition the circle average `[·]_{R/2}`.  After
conjugation by shifts, each piece is `τ_{α c} ∘ P ∘ τ_{γ c}` with `c = (R, ϑ)`, linear `α, γ`, and a
fixed operator `P` (a multiplication by a function of `s`, or a rank-one map
`u ↦ (∫ k u) · χ`).  This file sets up the class of `GWMemoir.ScSmoothHatAllTerm` with `P` in place of
the multiplier `F(β(s))`:

* `MidK`: a family of operators `P` on every `H^{n,d}`, determined by the `L²` values;
* `stK M α γ n hd c = τ_{α c} ∘ P ∘ τ_{γ c}` on `H^{n,d}`, jointly continuous in `(c, u)`
  (`continuous_stK_joint`) and differentiable in `c` from `H^{n+1,d}` to `H^{n,d}` with derivative
  `-(∂_{α h} (S(c) w) + S(c) (∂_{γ h} w))` (`hasFDerivAt_stK`);
* `StK.Dec`, `StK.Unif`, `StK.Per`: the decay from the weight `δ_{m+1}` to `δ_m`, the uniform bound on
  the weight `δ_m`, and the periodicity in the twist;
* `TermK`, `termFamK`: the terms `g(p) · L ∘ S(c(π p)) ∘ J ∘ R`, with `termFamK_bound` and
  `termFamK_famC`, as `termFam_bound`, `termFam_famC`.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev Asymptotics MeasureTheory
open scoped ContDiff ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. The middle operators -/

/-- **A middle operator**: continuous linear maps `P` on every `H^{n,d}`, determined by the
`L²` values. -/
structure MidK where
  P : ∀ (n : ℕ) {d : ℝ} (hd : 0 ≤ d), H n hd →L[ℝ] H n hd
  hval : ∀ {n n' : ℕ} {d d' : ℝ} {hd : 0 ≤ d} {hd' : 0 ≤ d'} (u : H n hd) (u' : H n' hd'),
    valCLM n hd u = valCLM n' hd' u' → valCLM n hd (P n hd u) = valCLM n' hd' (P n' hd' u')

section Mid

variable (M : MidK) {d : ℝ}

/-- `τ_{α c} ∘ P ∘ τ_{γ c}` on `H^{n,d}`. -/
def stK (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (n : ℕ) (hd : 0 ≤ d) (c : ℝ × ℝ) : H n hd →L[ℝ] H n hd :=
  (shH (α c).1 (α c).2).comp ((M.P n hd).comp (shH (γ c).1 (γ c).2))

variable {M}

lemma val_stK_eq {n n' : ℕ} {d' : ℝ} {hd : 0 ≤ d} {hd' : 0 ≤ d'} (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (c : ℝ × ℝ) (u : H n hd) (u' : H n' hd') (h : valCLM n hd u = valCLM n' hd' u') :
    valCLM n hd (stK M α γ n hd c u) = valCLM n' hd' (stK M α γ n' hd' c u') := by
  simp only [stK, ContinuousLinearMap.comp_apply]
  have h1 := val_shH_eq (γ c).1 (γ c).2 u u' h
  have h2 := M.hval (shH (γ c).1 (γ c).2 u) (shH (γ c).1 (γ c).2 u') h1
  exact val_shH_eq (α c).1 (α c).2 _ _ h2

/-- The terms are jointly continuous in `(c, u)`. -/
lemma continuous_stK_joint {n : ℕ} {hd : 0 ≤ d} (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    Continuous fun q : (ℝ × ℝ) × H n hd => stK M α γ n hd q.1 q.2 := by
  have hc1 : Continuous fun q : (ℝ × ℝ) × H n hd => ((γ q.1, q.2) : (ℝ × ℝ) × H n hd) :=
    (γ.continuous.comp continuous_fst).prodMk continuous_snd
  have h1 : Continuous fun q : (ℝ × ℝ) × H n hd => shH (γ q.1).1 (γ q.1).2 q.2 := by
    have := (continuous_shH_joint (k := n) (hd := hd)).comp hc1
    exact this
  have h2 : Continuous fun q : (ℝ × ℝ) × H n hd => M.P n hd (shH (γ q.1).1 (γ q.1).2 q.2) :=
    (M.P n hd).continuous.comp h1
  have hc2 : Continuous fun q : (ℝ × ℝ) × H n hd =>
      ((α q.1, M.P n hd (shH (γ q.1).1 (γ q.1).2 q.2)) : (ℝ × ℝ) × H n hd) :=
    (α.continuous.comp continuous_fst).prodMk h2
  have := (continuous_shH_joint (k := n) (hd := hd)).comp hc2
  exact this

lemma inclH_midK {n : ℕ} {hd : 0 ≤ d} (Z : H (n + 1) hd) :
    M.P n hd (inclH hd hd (Nat.le_succ n) le_rfl Z) =
      inclH hd hd (Nat.le_succ n) le_rfl (M.P (n + 1) hd Z) := by
  apply valCLM_injective
  rw [valCLM_inclH, M.hval _ Z (valCLM_inclH hd hd (Nat.le_succ n) le_rfl Z)]

variable (M)

/-- The derivative `h ↦ -(∂_{α h} (S(c₀) w) + S(c₀) (∂_{γ h} w))` of a term. -/
def dStK (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) {n : ℕ} {hd : 0 ≤ d} (c₀ : ℝ × ℝ) (W : H (n + 1) hd) :
    ℝ × ℝ →L[ℝ] H n hd :=
  -((dirH (stK M α γ (n + 1) hd c₀ W)).comp α + (stK M α γ n hd c₀).comp ((dirH W).comp γ))

variable {M}

/-- **The derivative of a term**: for `w ∈ H^{n+1,δ}`, `c ↦ (τ_{α c} P τ_{γ c}) w` is
differentiable from `H^{n+1,δ}` to `H^{n,δ}`. -/
theorem hasFDerivAt_stK (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) {n : ℕ} {hd : 0 ≤ d} (W : H (n + 1) hd)
    (c₀ : ℝ × ℝ) :
    HasFDerivAt (fun c => stK M α γ n hd c (inclH hd hd (Nat.le_succ n) le_rfl W))
      (dStK M α γ c₀ W) c₀ := by
  set ι := inclH hd hd (Nat.le_succ n) le_rfl
  set P := M.P n hd
  set P' := M.P (n + 1) hd
  set T : ℝ × ℝ → H n hd →L[ℝ] H n hd := fun c => (shH (α c).1 (α c).2).comp P
  set v : ℝ × ℝ → H n hd := fun c => shH (γ c).1 (γ c).2 (ι W)
  have hf : (fun c => stK M α γ n hd c (ι W)) = fun c => T c (v c) := rfl
  have hC : ∀ᶠ c in 𝓝 c₀, ‖T c‖ ≤ Fintype.card (CylinderSobolev.idx n) *
      Real.exp (d * (‖α c₀‖ + 1)) * ‖P‖ := by
    filter_upwards [(α.continuous.tendsto c₀).eventually (norm_shH_le_near (k := n) (hd := hd)
      (α c₀))] with c hc
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  have hT : ∀ y, ContinuousAt (fun c => T c y) c₀ := fun y =>
    (continuousAt_shH_apply (α c₀) (P y)).comp α.continuous.continuousAt
  have hv : HasFDerivAt v ((-(dirCLM (shH (γ c₀).1 (γ c₀).2 (dsH n hd W))
      (shH (γ c₀).1 (γ c₀).2 (dtH n hd W)))).comp γ) c₀ :=
    (hasFDerivAt_shH W (γ c₀)).comp c₀ γ.hasFDerivAt
  have hvc : v c₀ = ι (shH (γ c₀).1 (γ c₀).2 W) := (inclH_shH _ _ _ _ W).symm
  have hPι : ∀ Z : H (n + 1) hd, P (ι Z) = ι (P' Z) := fun Z => inclH_midK Z
  have hL : HasFDerivAt (fun c => T c (v c₀))
      ((-(dirCLM (shH (α c₀).1 (α c₀).2 (dsH n hd (P' (shH (γ c₀).1 (γ c₀).2 W))))
        (shH (α c₀).1 (α c₀).2 (dtH n hd (P' (shH (γ c₀).1 (γ c₀).2 W)))))).comp α) c₀ := by
    have e : (fun c => T c (v c₀)) =
        fun c => shH (α c).1 (α c).2 (ι (P' (shH (γ c₀).1 (γ c₀).2 W))) := by
      funext c
      simp only [T, ContinuousLinearMap.comp_apply, hvc, hPι]
    rw [e]
    exact (hasFDerivAt_shH (P' (shH (γ c₀).1 (γ c₀).2 W)) (α c₀)).comp c₀ α.hasFDerivAt
  rw [hf]
  refine (hasFDerivAt_apply_of T hC hT hv hL).congr_fderiv ?_
  ext <;> simp [dStK, T, stK, P, P', dsH_shH, dtH_shH, map_add, map_smul] <;> abel

lemma dStK_apply (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) {n : ℕ} {hd : 0 ≤ d} (c : ℝ × ℝ) (W : H (n + 1) hd)
    (e : ℝ × ℝ) :
    dStK M α γ c W e =
      -((α e).1 • dsH n hd (stK M α γ (n + 1) hd c W) +
          (α e).2 • dtH n hd (stK M α γ (n + 1) hd c W) +
        ((γ e).1 • stK M α γ n hd c (dsH n hd W) +
          (γ e).2 • stK M α γ n hd c (dtH n hd W))) := by
  simp only [dStK, neg_apply, add_apply, ContinuousLinearMap.comp_apply, dirCLM_apply, map_add,
    map_smul]

end Mid

/-! ## 2. The data of a term; decay, uniform bound, periodicity -/

/-- The data of a term: a middle operator and the linear maps `α, γ`. -/
structure StK where
  M : MidK
  α : ℝ × ℝ →L[ℝ] ℝ × ℝ
  γ : ℝ × ℝ →L[ℝ] ℝ × ℝ

section Props

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "hdm" m => δ_nonneg δ h0 hmono m

/-- The decay of a term from the weight `δ_{m+1}` to `δ_m` (Sobolev order fixed). -/
def StK.Dec (s : StK) : Prop :=
  ∀ m k, ∃ K, 0 ≤ K ∧ ∀ c : ℝ × ℝ, 2 ≤ c.1 → ∀ (x : H k (hdm m)) (x' : H k (hdm (m + 1))),
    valCLM k _ x = valCLM k _ x' → ‖stK s.M s.α s.γ k (hdm m) c x‖ ≤ K * decayB δ m c.1 * ‖x'‖

/-- A bound on the weight `δ_m`, uniform in `R ≥ 2`. -/
def StK.Unif (s : StK) : Prop :=
  ∀ m k, ∃ K, 0 ≤ K ∧ ∀ c : ℝ × ℝ, 2 ≤ c.1 → ∀ x : H k (hdm m),
    ‖stK s.M s.α s.γ k (hdm m) c x‖ ≤ K * ‖x‖

/-- A term depends on the twist only modulo `1`. -/
def StK.Per (s : StK) : Prop :=
  ∀ (c : ℝ × ℝ) (j : ℤ) (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (x : H n hd),
    stK s.M s.α s.γ n hd (c.1, c.2 + j) x = stK s.M s.α s.γ n hd c x

/-- The term on `Zs k`. -/
def stScK (s : StK) (k : ℕ) (c : ℝ × ℝ) : ScOperator (Zs δ h0 hmono k) (Zs δ h0 hmono k) :=
  ofValSc (fun m => stK s.M s.α s.γ (k + m) (hdm m) c)
    fun _ x y h => val_stK_eq s.α s.γ c x y h

/-- **A term** `L ∘ S ∘ J ∘ R` with arbitrary sc-operators `L`, `R`. -/
structure TermK (X Y : ScBanach) where
  s : StK
  hdec : s.Dec δ h0 hmono
  hper : s.Per
  k : ℕ
  L : ScOperator (Zs δ h0 hmono k) Y
  R : ScOperator X (Ws δ h0 hmono k)

variable {δ h0 hmono}

/-- The sc-operator of a term at the gluing parameters `c`. -/
def TermK.op {X Y : ScBanach} (t : TermK δ h0 hmono X Y) (c : ℝ × ℝ) : ScOperator X Y :=
  t.L.comp ((stScK δ h0 hmono t.s t.k c).comp ((jSc δ h0 hmono t.k).comp t.R))

open scoped Classical in
/-- **The term family**: `g(p) · t(c(π p))` for `0 < |π p| < 1/2`, and `0` otherwise. -/
def termFamK {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (π : P →L[ℝ] ℂ) (g : P → ℝ)
    {X Y : ScBanach} (t : TermK δ h0 hmono X Y) (p : P) : ScOperator X Y :=
  if p ∈ omg π then smulSc (g p) (t.op (cc (π p))) else ScOperator.zeroOp X Y

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {π : P →L[ℝ] ℂ} {g : P → ℝ}
  {X Y : ScBanach} (t : TermK δ h0 hmono X Y)

lemma termFamK_of_mem {p : P} (hp : p ∈ omg π) (m : ℕ) (x : X m) :
    termFamK π g t p m x = g p • t.L m (stK t.s.M t.s.α t.s.γ (t.k + m) (hdm m)
      (cc (π p)) (jSc δ h0 hmono t.k m (t.R m x))) := by
  simp only [termFamK, if_pos hp]; rfl

lemma termFamK_of_not {p : P} (hp : p ∉ omg π) (m : ℕ) (x : X m) :
    termFamK π g t p m x = 0 := by
  simp only [termFamK, if_neg hp]; rfl

end Props

/-! ## 3. The decay against the coefficients -/

section Bound

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {π : P →L[ℝ] ℂ} {g : P → ℝ}
  {X Y : ScBanach} (t : TermK δ h0 hmono X Y)

/-- **The decay of a term beats the growth of its coefficient.** -/
theorem termFamK_bound (hg : CoefB π g) (m : ℕ) : ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ p (x : X m),
    ‖termFamK π g t p m x‖ ≤ C * (1 + ‖p‖) ^ N * ‖π p‖ ^ 2 * ‖x‖ := by
  obtain ⟨-, Cg, N, hgb⟩ := hg
  obtain ⟨K, hK, hdec⟩ := t.hdec m (t.k + m)
  obtain ⟨C₁, hC₁, hdB⟩ := decayB_exp_le δ hmono m N
  refine ⟨|Cg| * ‖t.L m‖ * K * ‖t.R m‖ * C₁, N, by positivity, fun p x => ?_⟩
  by_cases hp : p ∈ omg π
  · rw [termFamK_of_mem t hp, norm_smul]
    have ha := hp.1
    have hR : 2 ≤ (cc (π p)).1 := two_le_glLength hp.1 hp.2
    have h1 := hdec (cc (π p)) hR (jSc δ h0 hmono t.k m (t.R m x)) (t.R m x) rfl
    have h2 : ‖t.L m (stK t.s.M t.s.α t.s.γ (t.k + m) (δ_nonneg δ h0 hmono m)
        (cc (π p)) (jSc δ h0 hmono t.k m (t.R m x)))‖ ≤
        ‖t.L m‖ * (K * decayB δ m (glLength (π p)) * (‖t.R m‖ * ‖x‖)) :=
      (t.L m).le_opNorm_of_le (h1.trans (mul_le_mul_of_nonneg_left ((t.R m).le_opNorm x)
        (by have := decayB_pos δ m (glLength (π p)); positivity)))
    have h3 : ‖g p‖ ≤ |Cg| * (1 + ‖p‖) ^ N * Real.exp ‖π p‖⁻¹ ^ N := by
      rw [Real.norm_eq_abs]
      refine (hgb p hp).trans ?_
      unfold cwt
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
        (by positivity)) (by positivity)
    have h4 := hdB (π p) ha
    calc ‖g p‖ * ‖_‖ ≤ (|Cg| * (1 + ‖p‖) ^ N * Real.exp ‖π p‖⁻¹ ^ N) *
          (‖t.L m‖ * (K * decayB δ m (glLength (π p)) * (‖t.R m‖ * ‖x‖))) :=
          mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
      _ = |Cg| * ‖t.L m‖ * K * ‖t.R m‖ * (1 + ‖p‖) ^ N * ‖x‖ *
          (Real.exp ‖π p‖⁻¹ ^ N * decayB δ m (glLength (π p))) := by ring
      _ ≤ |Cg| * ‖t.L m‖ * K * ‖t.R m‖ * (1 + ‖p‖) ^ N * ‖x‖ * (C₁ * ‖π p‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  · rw [termFamK_of_not t hp, norm_zero]; positivity

end Bound

/-! ## 4. Continuity -/

section Cont

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {π : P →L[ℝ] ℂ} {g : P → ℝ}
  {X Y : ScBanach} (t : TermK δ h0 hmono X Y)

/-- Near `p ∈ Ω`, the twist can be replaced by a continuous local lift. -/
lemma termFamK_eventually_lift {p : P} (hp : p ∈ omg π) {θ : ℂ → ℝ}
    (hθk : ∀ a : ℂ, a ≠ 0 → ∃ k : ℤ, glTwist a = θ a + k) (m : ℕ) :
    ∀ᶠ p' in 𝓝 p, ∀ x : X m, termFamK π g t p' m x =
      g p' • t.L m (stK t.s.M t.s.α t.s.γ (t.k + m) (δ_nonneg δ h0 hmono m)
        (glLength (π p'), θ (π p')) (jSc δ h0 hmono t.k m (t.R m x))) := by
  filter_upwards [(isOpen_omg π).mem_nhds hp] with p' hp' x
  rw [termFamK_of_mem t hp']
  obtain ⟨j, hj⟩ := hθk (π p') hp'.1
  have := t.hper (glLength (π p'), θ (π p')) j (t.k + m) _ (δ_nonneg δ h0 hmono m)
    (jSc δ h0 hmono t.k m (t.R m x))
  simp only at this
  rw [cc, hj, this]

/-- **Continuity of the term families** on every level. -/
theorem termFamK_famC (hg : CoefB π g) : FamC (ballπ π) (termFamK π g t) := by
  intro m
  rintro ⟨p, x⟩ ⟨hp, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hΩ : p ∈ omg π
  · obtain ⟨θ, hθk, hθ⟩ := exists_twist_lift_deriv hΩ.1
    have hθc : ContinuousAt θ (π p) := hθ.self_of_nhds.continuousAt
    have hev := termFamK_eventually_lift t hΩ hθk (g := g) m
    have hev' : (fun q : P × X m => termFamK π g t q.1 m q.2) =ᶠ[𝓝 (p, x)]
        fun q => g q.1 • t.L m (stK t.s.M t.s.α t.s.γ (t.k + m) (δ_nonneg δ h0 hmono m)
          (glLength (π q.1), θ (π q.1)) (jSc δ h0 hmono t.k m (t.R m q.2))) := by
      filter_upwards [continuousAt_fst.eventually hev] with q hq using hq q.2
    refine ContinuousAt.congr ?_ hev'.symm
    have hgc : ContinuousAt g p := hg.1.continuousAt ((isOpen_omg π).mem_nhds hΩ)
    have hc : ContinuousAt (fun p' : P => (glLength (π p'), θ (π p'))) p :=
      ((continuousAt_glLength hΩ.1).comp π.continuous.continuousAt).prodMk
        (hθc.comp π.continuous.continuousAt)
    have hJR : Continuous fun q : P × X m =>
        (jSc δ h0 hmono t.k m (t.R m q.2) : H (t.k + m) (δ_nonneg δ h0 hmono m)) :=
      (jSc δ h0 hmono t.k m).continuous.comp ((t.R m).continuous.comp continuous_snd)
    have hpair : ContinuousAt (fun q : P × X m => (((glLength (π q.1), θ (π q.1)),
        jSc δ h0 hmono t.k m (t.R m q.2)) : (ℝ × ℝ) × H (t.k + m) (δ_nonneg δ h0 hmono m)))
        (p, x) :=
      (ContinuousAt.comp (x := (p, x)) (g := fun p' : P => (glLength (π p'), θ (π p'))) hc
        continuousAt_fst).prodMk hJR.continuousAt
    have hS := (continuous_stK_joint (M := t.s.M) (n := t.k + m) (hd := δ_nonneg δ h0 hmono m)
      t.s.α t.s.γ).continuousAt.comp hpair
    have hL := (t.L m).continuous.continuousAt.comp hS
    exact (hgc.comp continuousAt_fst).smul hL
  · have h0p : π p = 0 := eq_zero_of_not_omg hp hΩ
    obtain ⟨C, N, hC, hb⟩ := termFamK_bound t hg m
    rw [ContinuousAt, termFamK_of_not t hΩ]
    refine squeeze_zero_norm (fun q => hb q.1 q.2) ?_
    have hc : Continuous fun q : P × X m => C * (1 + ‖q.1‖) ^ N * ‖π q.1‖ ^ 2 * ‖q.2‖ := by
      fun_prop
    have := hc.tendsto (p, x)
    simp only [h0p, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_mul] at this
    exact this

end Cont

end GWMemoir.Neck
