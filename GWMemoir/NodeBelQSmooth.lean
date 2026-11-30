import GWMemoir.NodeBelFFam

/-!
# Second order in μ, and t ↦ ψ_{μ_t} to all orders

For s > 2, m > s + 2 and μ supported in a closed disc, h_μ solves h − K_μBh = μ in H^s and
ψ_μ = z + C h̃_μ (`GWMemoir.NodeBelDiff`).

* `nodeBelQ_hq s μ ν` = (1 − K_μB)⁻¹(K_ν B h'_μ(ν)) is half the second derivative of μ ↦ h_μ;
  `nodeBelQ_hq_remainder`: ‖h_{μ+ν} − h_μ − h'_μ(ν) − q_μ(ν)‖ ≤ 4A²L₀‖ν‖³_{C^m}, since the
  remainder r solves r − K_μBr = K_νB(h_{μ+ν} − h_μ − h'_μ(ν)).
* **`nodeBelQ_psi_C2_partial`** (item 1): with ½D²_μψ(ν, ν) = C(q̃_μ(ν)) (`nodeBelQ_psiQ`),
  |ψ_{μ+ν} − ψ_μ − D_μψ(ν) − ½D²_μψ(ν, ν)| ≤ C‖ν‖³_{C^m} and |½D²_μψ(ν, ν)| ≤ C‖ν‖²_{C^m} on ℂ;
  `nodeBelQ_psiQ_smul`: ½D²_μψ(cν, cν) = c²·½D²_μψ(ν, ν).
* `nodeBelQ_lin_smooth`: a linear map L with ‖Lρ‖ ≤ c‖ρ‖_{C^m} on the disc sends the slices of
  a smooth family F(t, ·) to a C^∞ curve on (−1, 1), with derivative L(∂_tF(t, ·)) (induction on
  the order, from `nodeBelP_Cm_deriv`).
* `nodeBelQ_lam`: x ↦ C(cut · x̃) as a bounded linear map from H^s to the bounded continuous
  functions on ℂ with the sup norm; it is x ↦ C x̃ on x with x̃ supported in the disc.
* `nodeBelQ_hsol_smooth`: t ↦ h_{μ_t} = (1 − K_{μ_t}B)⁻¹μ_t is C^∞ into H^s, since the
  resolvent is analytic in the multiplier (`nodeBel_RH_contDiffAt_partial`).
* **`nodeBelQ_psi_smooth_partial`** (item 2): t ↦ ψ_{μ_t} − z is C^∞ from (−1, 1) into the
  bounded continuous functions with the sup norm; `nodeBelQ_psi_t_C2_partial` is the C² case
  and `nodeBelQ_psi_pt_smooth_partial` the pointwise form.
* `nodeBelQ_kappa_smooth_partial`: κ(t) = Nψ_{μ_t}(κ₀) is C^∞.
* **`nodeBelQ_step7_smooth_partial`**: the same for a jointly smooth family K_t on S², each j
  outside χ⁻¹ of a disc.
* Witnesses `nodeBelQ_psi_C2_witness`, `nodeBelQ_witness_concl` (the family with chart forms
  k_{sin t · μ₀(z)}).
-/

set_option linter.unusedSectionVars false

open scoped Topology ContDiff Manifold NNReal SchwartzMap BoundedContinuousFunction
open Set Function Filter Metric Complex

noncomputable section

namespace GWMemoir

variable {s : ℝ≥0} {m : ℕ} {R : ℝ}

/-! ## 1. The second-order expansion of `μ ↦ ψ_μ` -/

/-- Half the second derivative of `μ ↦ h_μ` at `μ` in the direction `ν`:
`q = (1 - K_μB)⁻¹(K_ν B h'_μ(ν))`. -/
def nodeBelQ_hq (s : ℝ≥0) (μ ν : 𝓢(ℂ, ℂ)) : nodeBel_H s :=
  nodeBel_RH s (nodeBel_mulK s μ)
    (nodeBel_MulH s (nodeBel_mulK s ν) (nodeBel_Msym (nodeBel_hder s μ ν)))

lemma nodeBelQ_hq_spec {μ : 𝓢(ℂ, ℂ)} (hK : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ < 1)
    (ν : 𝓢(ℂ, ℂ)) :
    nodeBelQ_hq s μ ν - nodeBel_MulH s (nodeBel_mulK s μ) (nodeBel_Msym (nodeBelQ_hq s μ ν)) =
      nodeBel_MulH s (nodeBel_mulK s ν) (nodeBel_Msym (nodeBel_hder s μ ν)) :=
  nodeBel_RH_spec_partial hK _

/-- `‖q_μ(ν)‖ ≤ 2A L₀ ‖ν‖²_{C^m}`. -/
lemma nodeBelQ_hq_norm (hm : (s : ℝ) + 2 < m) {μ ν : 𝓢(ℂ, ℂ)}
    (hμR : tsupport μ ⊆ closedBall 0 R) (hνR : tsupport ν ⊆ closedBall 0 R)
    (hμ : nodeBel_Cm m μ ≤ nodeBel_d0 s m R) :
    ‖nodeBelQ_hq s μ ν‖ ≤ 2 * nodeBel_Aq s m R * nodeBel_L0 s m R * nodeBel_Cm m ν ^ 2 := by
  have h1 := nodeBel_norm_le_of_eq (nodeBel_q_half hm hμR hμ)
    (nodeBelQ_hq_spec (nodeBel_q_lt hm hμR hμ) ν)
  have h2 := nodeBel_norm_MulH_Msym_le hm hνR (s := s) (nodeBel_hder s μ ν)
  have h3 := nodeBel_hder_norm hm hμR hνR hμ (s := s)
  have hA := nodeBel_Aq_nonneg s m R
  have hC := nodeBel_Cm_nonneg m ν
  have h4 : nodeBel_Aq s m R * nodeBel_Cm m ν * ‖nodeBel_hder s μ ν‖ ≤
      nodeBel_Aq s m R * nodeBel_Cm m ν * (nodeBel_L0 s m R * nodeBel_Cm m ν) :=
    mul_le_mul_of_nonneg_left h3 (mul_nonneg hA hC)
  nlinarith

/-- **Cubic remainder for `μ ↦ h_μ`**:
`‖h_{μ+ν} - h_μ - h'_μ(ν) - q_μ(ν)‖ ≤ 4A²L₀ ‖ν‖³_{C^m}`. -/
theorem nodeBelQ_hq_remainder (hm : (s : ℝ) + 2 < m) {μ ν : 𝓢(ℂ, ℂ)}
    (hμR : tsupport μ ⊆ closedBall 0 R) (hνR : tsupport ν ⊆ closedBall 0 R)
    (hμ : nodeBel_Cm m μ ≤ nodeBel_d0 s m R) (hμν : nodeBel_Cm m (μ + ν) ≤ nodeBel_d0 s m R) :
    ‖nodeBel_hsol s (μ + ν) - nodeBel_hsol s μ - nodeBel_hder s μ ν - nodeBelQ_hq s μ ν‖ ≤
      4 * nodeBel_Aq s m R ^ 2 * nodeBel_L0 s m R * nodeBel_Cm m ν ^ 3 := by
  have hR2 := nodeBel_tsupport_add hμR hνR
  set a := nodeBel_hsol s (μ + ν)
  set b := nodeBel_hsol s μ
  set h' := nodeBel_hder s μ ν
  set q := nodeBelQ_hq s μ ν
  set T : nodeBel_H s → nodeBel_H s := fun x => nodeBel_MulH s (nodeBel_mulK s μ) (nodeBel_Msym x)
  set N : nodeBel_H s → nodeBel_H s := fun x => nodeBel_MulH s (nodeBel_mulK s ν) (nodeBel_Msym x)
  have ea : a - T a - N a = nodeBel_ofSchwartz s μ + nodeBel_ofSchwartz s ν := by
    have := nodeBel_hsol_spec (nodeBel_q_lt hm hR2 hμν)
    rw [nodeBel_mulK_add, map_add, add_apply, nodeBel_ofSchwartz_add] at this
    rw [← this]; simp only [T, N]; abel
  have eb : b - T b = nodeBel_ofSchwartz s μ := nodeBel_hsol_spec (nodeBel_q_lt hm hμR hμ)
  have eh : h' - T h' = nodeBel_ofSchwartz s ν + N b :=
    nodeBel_hder_spec (nodeBel_q_lt hm hμR hμ) ν
  have eq : q - T q = N h' := nodeBelQ_hq_spec (nodeBel_q_lt hm hμR hμ) ν
  have er : (a - b - h' - q) - T (a - b - h' - q) = N (a - b - h') := by
    have hT : T (a - b - h' - q) = T a - T b - T h' - T q := by simp only [T, map_sub]
    have hN : N (a - b - h') = N a - N b - N h' := by simp only [N, map_sub]
    rw [hT, hN]
    have : (a - b - h' - q) - (T a - T b - T h' - T q) =
        (a - T a - N a) - (b - T b) - (h' - T h') - (q - T q) + N a := by abel
    rw [this, ea, eb, eh, eq]; abel
  have h1 := nodeBel_norm_le_of_eq (nodeBel_q_half hm hμR hμ) er
  have h2 := nodeBel_norm_MulH_Msym_le hm hνR (s := s) (a - b - h')
  have h3 := nodeBel_hder_remainder hm hμR hνR hμ hμν (s := s)
  have hA := nodeBel_Aq_nonneg s m R
  have hC := nodeBel_Cm_nonneg m ν
  have h4 : nodeBel_Aq s m R * nodeBel_Cm m ν * ‖a - b - h'‖ ≤
      nodeBel_Aq s m R * nodeBel_Cm m ν *
        (2 * nodeBel_Aq s m R * nodeBel_L0 s m R * nodeBel_Cm m ν ^ 2) :=
    mul_le_mul_of_nonneg_left h3 (mul_nonneg hA hC)
  have e : 4 * nodeBel_Aq s m R ^ 2 * nodeBel_L0 s m R * nodeBel_Cm m ν ^ 3 =
      2 * (nodeBel_Aq s m R * nodeBel_Cm m ν *
        (2 * nodeBel_Aq s m R * nodeBel_L0 s m R * nodeBel_Cm m ν ^ 2)) := by ring
  rw [e]
  exact h1.trans (by simp only [N] at h2 ⊢; linarith)


/-- `½ D²_μψ(ν, ν)`: the Cauchy transform of the representative of `q_μ(ν)`. -/
def nodeBelQ_psiQ (s : ℝ≥0) (μ ν : 𝓢(ℂ, ℂ)) (z : ℂ) : ℂ :=
  cauchyT nodeBel_Jc (nodeBel_rep s (nodeBelQ_hq s μ ν)) z

/-- `q_μ` is quadratic: `q_μ(cν) = c² q_μ(ν)`. -/
lemma nodeBelQ_hq_smul (c : ℂ) (μ ν : 𝓢(ℂ, ℂ)) :
    nodeBelQ_hq s μ (c • ν) = (c * c) • nodeBelQ_hq s μ ν := by
  simp only [nodeBelQ_hq, nodeBel_hder_smul, nodeBel_mulK_smul, map_smul,
    smul_apply, smul_smul]

lemma nodeBelQ_psiQ_smul (c : ℂ) (μ ν : 𝓢(ℂ, ℂ)) (z : ℂ) :
    nodeBelQ_psiQ s μ (c • ν) z = c ^ 2 * nodeBelQ_psiQ s μ ν z := by
  rw [nodeBelQ_psiQ, nodeBelQ_psiQ, nodeBelQ_hq_smul, ← nodeBel_cauchyT_smul', sq]
  congr 1; funext x; rw [nodeBel_rep_smul]

lemma nodeBelQ_support_rep_hq (hs : 1 < (s : ℝ)) (hm : (s : ℝ) + 2 < m) {μ ν : 𝓢(ℂ, ℂ)}
    (hμR : tsupport μ ⊆ closedBall 0 R) (hνR : tsupport ν ⊆ closedBall 0 R)
    (hμ : nodeBel_Cm m μ ≤ nodeBel_d0 s m R) :
    support (nodeBel_rep s (nodeBelQ_hq s μ ν)) ⊆ closedBall 0 R := by
  have e := nodeBelQ_hq_spec (nodeBel_q_lt hm hμR hμ) ν
  have h0 : nodeBel_ofSchwartz s 0 = 0 := by
    have := nodeBel_ofSchwartz_sub (s := s) 0 0
    rwa [sub_self, sub_self] at this
  have e' : nodeBelQ_hq s μ ν - nodeBel_MulH s (nodeBel_mulK s μ)
      (nodeBel_Msym (nodeBelQ_hq s μ ν)) = nodeBel_ofSchwartz s 0 +
        nodeBel_MulH s (nodeBel_mulK s ν) (nodeBel_Msym (nodeBel_hder s μ ν)) := by
    rw [h0, zero_add, e]
  exact nodeBel_support_rep_sol hs e' isClosed_closedBall hμR (nodeBel_tsupport_zero R) hνR

/-- **Item 1: the second-order expansion of `μ ↦ ψ_μ`** (`s > 2`, `m > s + 2`, supports in a
given disc). There are `δ > 0` and `C` such that, for `μ`, `ν` supported in the disc with `C^m`
norms below `δ`, on `ℂ`:
* `|ψ_{μ+ν} - ψ_μ - D_μψ(ν) - ½D²_μψ(ν, ν)| ≤ C ‖ν‖³_{C^m}`;
* `|½D²_μψ(ν, ν)| ≤ C ‖ν‖²_{C^m}`,
with `½D²_μψ(ν, ν) = nodeBelQ_psiQ s μ ν`. -/
theorem nodeBelQ_psi_C2_partial (hs : 2 < (s : ℝ)) (hm : (s : ℝ) + 2 < m) (R : ℝ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ μ ν : 𝓢(ℂ, ℂ), tsupport μ ⊆ closedBall 0 R →
      tsupport ν ⊆ closedBall 0 R → nodeBel_Cm m μ < δ → nodeBel_Cm m ν < δ →
      (∀ z, ‖nodeBel_psi s (μ + ν) z - nodeBel_psi s μ z - nodeBel_psiD s μ ν z -
        nodeBelQ_psiQ s μ ν z‖ ≤ C * nodeBel_Cm m ν ^ 3) ∧
      (∀ z, ‖nodeBelQ_psiQ s μ ν z‖ ≤ C * nodeBel_Cm m ν ^ 2) := by
  have hs1 : 1 < (s : ℝ) := by linarith
  set A := nodeBel_Aq s m R
  set L0 := nodeBel_L0 s m R
  set S := nodeBel_sobC s 0 * nodeBel_KR R
  have hA := nodeBel_Aq_nonneg s m R
  have hL := nodeBel_L0_nonneg s m R
  have hS : 0 ≤ S := mul_nonneg (nodeBel_sobC_nonneg s 0) (nodeBel_KR_nonneg R)
  have hd := nodeBel_d0_pos s m R
  refine ⟨nodeBel_d0 s m R / 2, by positivity, S * L0 * (2 * A + 4 * A ^ 2), by positivity,
    fun μ ν hμR hνR hμ hν => ?_⟩
  have hμ1 : nodeBel_Cm m μ ≤ nodeBel_d0 s m R := by linarith
  have hμν : nodeBel_Cm m (μ + ν) ≤ nodeBel_d0 s m R := by
    have := nodeBel_Cm_add m μ ν; linarith
  have hR2 := nodeBel_tsupport_add hμR hνR
  have hCν := nodeBel_Cm_nonneg m ν
  have cont : ∀ G : nodeBel_H s, Continuous (nodeBel_rep s G) := nodeBel_continuous_rep hs1
  have sa := nodeBel_support_rep_hsol hs1 hm hR2 hμν
  have sb := nodeBel_support_rep_hsol hs1 hm hμR hμ1
  have sh := nodeBel_support_rep_hder hs1 hm hμR hνR hμ1
  have sq := nodeBelQ_support_rep_hq hs1 hm hμR hνR hμ1
  have hsupp2 : ∀ {f g : ℂ → ℂ}, support f ⊆ closedBall 0 R → support g ⊆ closedBall 0 R →
      support (fun x => f x - g x) ⊆ closedBall 0 R := by
    intro f g hf hg x hx
    by_contra h
    exact hx (by simp [notMem_support.1 fun h' => h (hf h'), notMem_support.1 fun h' => h (hg h')])
  have k := fun {f : ℂ → ℂ} (h : support f ⊆ closedBall 0 R) =>
    nodeBel_hasCompactSupport_of_support h
  set ra := nodeBel_rep s (nodeBel_hsol s (μ + ν))
  set rb := nodeBel_rep s (nodeBel_hsol s μ)
  set rh := nodeBel_rep s (nodeBel_hder s μ ν)
  set rq := nodeBel_rep s (nodeBelQ_hq s μ ν)
  have s2 : support (fun x => ra x - rb x) ⊆ closedBall 0 R := hsupp2 sa sb
  have s3 : support (fun x => ra x - rb x - rh x) ⊆ closedBall 0 R := hsupp2 s2 sh
  have s4 : support (fun x => ra x - rb x - rh x - rq x) ⊆ closedBall 0 R := hsupp2 s3 sq
  refine ⟨fun z => ?_, fun z => ?_⟩
  · have e : nodeBel_psi s (μ + ν) z - nodeBel_psi s μ z - nodeBel_psiD s μ ν z -
        nodeBelQ_psiQ s μ ν z =
        cauchyT nodeBel_Jc (fun x => ra x - rb x - rh x - rq x) z := by
      have e1 := nodeBel_cauchyT_sub' (cont _) (k sa) (cont _) (k sb) z
      have e2 := nodeBel_cauchyT_sub' (f := fun x => ra x - rb x) ((cont _).sub (cont _))
        (k s2) (cont _) (k sh) z
      have e3 := nodeBel_cauchyT_sub' (f := fun x => ra x - rb x - rh x)
        (((cont _).sub (cont _)).sub (cont _)) (k s3) (cont _) (k sq) z
      simp only [nodeBel_psi, nodeBel_psiD, nodeBelQ_psiQ]
      rw [← e3, ← e2, ← e1]; ring
    rw [e]
    refine (nodeBel_norm_cauchyT_le (M := nodeBel_sobC s 0 * ‖nodeBel_hsol s (μ + ν) -
      nodeBel_hsol s μ - nodeBel_hder s μ ν - nodeBelQ_hq s μ ν‖) s4 (fun x => ?_) z).trans ?_
    · simp only [ra, rb, rh, rq]
      rw [← nodeBel_rep_sub hs1, ← nodeBel_rep_sub hs1, ← nodeBel_rep_sub hs1]
      exact nodeBel_norm_rep_le hs1 _ x
    · have hr := nodeBelQ_hq_remainder hm hμR hνR hμ1 hμν (s := s)
      have h1 : nodeBel_sobC s 0 * ‖nodeBel_hsol s (μ + ν) - nodeBel_hsol s μ -
          nodeBel_hder s μ ν - nodeBelQ_hq s μ ν‖ * nodeBel_KR R ≤
            S * (4 * A ^ 2 * L0 * nodeBel_Cm m ν ^ 3) := by
        calc _ = S * ‖nodeBel_hsol s (μ + ν) - nodeBel_hsol s μ - nodeBel_hder s μ ν -
              nodeBelQ_hq s μ ν‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hr hS
      refine h1.trans ?_
      have : 0 ≤ S * L0 * A * nodeBel_Cm m ν ^ 3 := by positivity
      nlinarith
  · refine (nodeBel_norm_cauchyT_le sq (fun x => nodeBel_norm_rep_le hs1 _ x) z).trans ?_
    have hn := nodeBelQ_hq_norm hm hμR hνR hμ1 (s := s)
    calc nodeBel_sobC s 0 * ‖nodeBelQ_hq s μ ν‖ * nodeBel_KR R
        = S * ‖nodeBelQ_hq s μ ν‖ := by ring
      _ ≤ S * (2 * A * L0 * nodeBel_Cm m ν ^ 2) := mul_le_mul_of_nonneg_left hn hS
      _ ≤ S * L0 * (2 * A + 4 * A ^ 2) * nodeBel_Cm m ν ^ 2 := by
          have : 0 ≤ S * L0 * A ^ 2 * nodeBel_Cm m ν ^ 2 := by positivity
          nlinarith

/-! ## 2. Smooth families through bounded linear maps -/

/-- `μ ↦ K_μ` as an `ℝ`-linear map. -/
def nodeBelQ_mulKL (s : ℝ≥0) : 𝓢(ℂ, ℂ) →ₗ[ℝ] nodeBel_L1 where
  toFun := nodeBel_mulK s
  map_add' := nodeBel_mulK_add
  map_smul' r μ := by
    rw [← nodeBelP_ofReal_smul, nodeBel_mulK_smul, RingHom.id_apply]
    exact Complex.coe_smul r _

/-- `μ ↦ μ ∈ H^s` as an `ℝ`-linear map. -/
def nodeBelQ_ofSL (s : ℝ≥0) : 𝓢(ℂ, ℂ) →ₗ[ℝ] nodeBel_H s where
  toFun := nodeBel_ofSchwartz s
  map_add' := nodeBel_ofSchwartz_add
  map_smul' r μ := by
    rw [← nodeBelP_ofReal_smul, nodeBel_ofSchwartz_smul, RingHom.id_apply]
    exact Complex.coe_smul r _

/-- A quadratic remainder on a neighbourhood gives a derivative (values in a normed space). -/
lemma nodeBelQ_hasDerivAt_of_quad {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {f' : V} {t C : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 t)
    (h : ∀ t' ∈ U, ‖f t' - f t - (t' - t) • f'‖ ≤ C * |t' - t| ^ 2) :
    HasDerivAt f f' t := by
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun x => ‖x - t‖ ^ 2) ?_
    (Asymptotics.isLittleO_pow_sub_sub t one_lt_two)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hU] with x hx
  simp only [norm_pow, Real.norm_eq_abs, abs_abs]
  exact h x hx

/-- **A bounded linear image of a smooth family is `C^∞`**: if `L` is `ℝ`-linear with
`‖L ρ‖ ≤ c ‖ρ‖_{C^m}` for `ρ` supported in the disc of radius `R`, then for every `F` smooth on
`ℝ × ℂ` and zero for `‖z‖ > R`, `t ↦ L(F(t, ·))` is `C^n` on `(-1, 1)` for every `n`, with
derivative `t ↦ L(∂_tF(t, ·))`. -/
lemma nodeBelQ_lin_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : 𝓢(ℂ, ℂ) →ₗ[ℝ] V) {m : ℕ} {c R : ℝ} (hc : 0 ≤ c)
    (hL : ∀ ρ : 𝓢(ℂ, ℂ), tsupport ρ ⊆ closedBall 0 R → ‖L ρ‖ ≤ c * nodeBel_Cm m ρ)
    {F : ℝ × ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (hR : ∀ t z, R < ‖z‖ → F (t, z) = 0) :
    ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun t => L (nodeBelP_sl hF hR t))
      (L (nodeBelP_sl (nodeBelP_dt_smooth hF) (nodeBelP_dt_far hR) t)) t := by
  obtain ⟨C, hC, H⟩ := nodeBelP_Cm_deriv hF hR m
  intro t ht
  have ht' : t ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self ht
  refine nodeBelQ_hasDerivAt_of_quad (C := c * C) (Icc_mem_nhds ht.1 ht.2) fun t' ht'' => ?_
  set μ := nodeBelP_sl hF hR t
  set μ' := nodeBelP_sl hF hR t'
  set ν := nodeBelP_sl (nodeBelP_dt_smooth hF) (nodeBelP_dt_far hR) t
  have h1 := (H μ μ' ν (nodeBelP_sl (nodeBelP_dt_smooth hF) (nodeBelP_dt_far hR) t') t t'
    ht' ht'' rfl rfl rfl rfl).1
  have hs : tsupport ⇑(μ' - μ - (t' - t) • ν) ⊆ closedBall 0 R :=
    nodeBelK_tsupport_sub (nodeBelK_tsupport_sub (nodeBelP_tsupport hR rfl)
      (nodeBelP_tsupport hR rfl))
      (nodeBelP_tsupport_smul (nodeBelP_tsupport (nodeBelP_dt_far hR) rfl) _)
  have h2 := hL _ hs
  rw [map_sub, map_sub, map_smul] at h2
  calc _ ≤ c * nodeBel_Cm m (μ' - μ - (t' - t) • ν) := h2
    _ ≤ c * (C * |t' - t| ^ 2) := by gcongr
    _ = c * C * |t' - t| ^ 2 := by ring


/-- **A bounded linear image of a smooth family is `C^∞` on `(-1, 1)`** (induction on the
order, the derivative being the image of `∂_tF`). -/
theorem nodeBelQ_lin_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : 𝓢(ℂ, ℂ) →ₗ[ℝ] V) {m : ℕ} {c R : ℝ} (hc : 0 ≤ c)
    (hL : ∀ ρ : 𝓢(ℂ, ℂ), tsupport ρ ⊆ closedBall 0 R → ‖L ρ‖ ≤ c * nodeBel_Cm m ρ)
    {F : ℝ × ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (hR : ∀ t z, R < ‖z‖ → F (t, z) = 0) :
    ContDiffOn ℝ ∞ (fun t => L (nodeBelP_sl hF hR t)) (Ioo (-1 : ℝ) 1) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F with
  | zero =>
    refine contDiffOn_zero.2 fun t ht => ?_
    exact (nodeBelQ_lin_deriv L hc hL hF hR t ht).continuousAt.continuousWithinAt
  | succ n ih =>
    have hd := nodeBelQ_lin_deriv L hc hL hF hR
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih (nodeBelP_dt_smooth hF) (nodeBelP_dt_far hR)).congr fun t ht => (hd t ht).deriv


/-! ## 3. The Cauchy transform as a bounded map into the sup norm -/

/-- A continuous cutoff, `1` on the closed disc of radius `R` and `0` outside radius `R + 1`. -/
def nodeBelQ_cut (R : ℝ) (z : ℂ) : ℝ := max 0 (min 1 (R + 1 - ‖z‖))

lemma nodeBelQ_cut_cont (R : ℝ) : Continuous (nodeBelQ_cut R) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))

lemma nodeBelQ_cut_le (R : ℝ) (z : ℂ) : |nodeBelQ_cut R z| ≤ 1 := by
  unfold nodeBelQ_cut
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

lemma nodeBelQ_cut_one {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) : nodeBelQ_cut R z = 1 := by
  unfold nodeBelQ_cut
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

lemma nodeBelQ_cut_zero {R : ℝ} {z : ℂ} (hz : R + 1 < ‖z‖) : nodeBelQ_cut R z = 0 := by
  unfold nodeBelQ_cut
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

/-- The cut-off representative `w ↦ cut(w) · x(w)` of `x ∈ H^s`. -/
def nodeBelQ_cr (s : ℝ≥0) (R : ℝ) (x : nodeBel_H s) (w : ℂ) : ℂ :=
  (nodeBelQ_cut R w : ℂ) * nodeBel_rep s x w

lemma nodeBelQ_cr_cont (hs : 1 < (s : ℝ)) (R : ℝ) (x : nodeBel_H s) :
    Continuous (nodeBelQ_cr s R x) :=
  (Complex.continuous_ofReal.comp (nodeBelQ_cut_cont R)).mul (nodeBel_continuous_rep hs x)

lemma nodeBelQ_cr_supp (R : ℝ) (x : nodeBel_H s) :
    support (nodeBelQ_cr s R x) ⊆ closedBall 0 (R + 1) := fun w hw => by
  rw [mem_closedBall, dist_zero_right]
  by_contra h
  exact hw (by simp [nodeBelQ_cr, nodeBelQ_cut_zero (lt_of_not_ge h)])

lemma nodeBelQ_cr_cs (R : ℝ) (x : nodeBel_H s) : HasCompactSupport (nodeBelQ_cr s R x) :=
  nodeBel_hasCompactSupport_of_support (nodeBelQ_cr_supp R x)

lemma nodeBelQ_cr_le (hs : 1 < (s : ℝ)) (R : ℝ) (x : nodeBel_H s) (w : ℂ) :
    ‖nodeBelQ_cr s R x w‖ ≤ nodeBel_sobC s 0 * ‖x‖ := by
  rw [nodeBelQ_cr, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |nodeBelQ_cut R w| * ‖nodeBel_rep s x w‖ ≤ 1 * (nodeBel_sobC s 0 * ‖x‖) :=
        mul_le_mul (nodeBelQ_cut_le R w) (nodeBel_norm_rep_le hs x w) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- `C(cut · x)` as a bounded continuous function. -/
def nodeBelQ_lamF (hs : 1 < (s : ℝ)) (R : ℝ) (x : nodeBel_H s) : ℂ →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨cauchyT nodeBel_Jc (nodeBelQ_cr s R x),
      nodeBel_continuous_cauchyT (nodeBelQ_cr_cont hs R x) (nodeBelQ_cr_cs R x)⟩
    (2 * (nodeBel_sobC s 0 * ‖x‖ * nodeBel_KR (R + 1))) fun z w => by
      have h := fun z => nodeBel_norm_cauchyT_le (nodeBelQ_cr_supp R x)
        (nodeBelQ_cr_le hs R x) z
      change dist (cauchyT nodeBel_Jc (nodeBelQ_cr s R x) z)
        (cauchyT nodeBel_Jc (nodeBelQ_cr s R x) w) ≤ _
      rw [dist_eq_norm]
      linarith [norm_sub_le (cauchyT nodeBel_Jc (nodeBelQ_cr s R x) z)
        (cauchyT nodeBel_Jc (nodeBelQ_cr s R x) w), h z, h w]

lemma nodeBelQ_lamF_apply (hs : 1 < (s : ℝ)) (R : ℝ) (x : nodeBel_H s) (z : ℂ) :
    nodeBelQ_lamF hs R x z = cauchyT nodeBel_Jc (nodeBelQ_cr s R x) z := rfl

/-- **`x ↦ C(cut · x)` is a bounded linear map from `H^s` to the bounded continuous functions with
the sup norm.** -/
def nodeBelQ_lam (hs : 1 < (s : ℝ)) (R : ℝ) : nodeBel_H s →L[ℂ] (ℂ →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := nodeBelQ_lamF hs R
      map_add' := fun x y => by
        ext z
        rw [BoundedContinuousFunction.add_apply, nodeBelQ_lamF_apply, nodeBelQ_lamF_apply,
          nodeBelQ_lamF_apply, nodeBel_cauchyT_add' (nodeBelQ_cr_cont hs R x) (nodeBelQ_cr_cs R x)
            (nodeBelQ_cr_cont hs R y) (nodeBelQ_cr_cs R y)]
        congr 1; funext w
        simp only [nodeBelQ_cr, nodeBel_rep_add hs]; ring
      map_smul' := fun c x => by
        ext z
        rw [BoundedContinuousFunction.smul_apply, nodeBelQ_lamF_apply, nodeBelQ_lamF_apply,
          RingHom.id_apply, smul_eq_mul, ← nodeBel_cauchyT_smul']
        congr 1; funext w
        simp only [nodeBelQ_cr, nodeBel_rep_smul]; ring }
    (nodeBel_sobC s 0 * nodeBel_KR (R + 1)) fun x => by
      refine (BoundedContinuousFunction.norm_le (by
        have := nodeBel_sobC_nonneg s 0; have := nodeBel_KR_nonneg (R + 1); positivity)).2
        fun z => ?_
      refine (nodeBel_norm_cauchyT_le (nodeBelQ_cr_supp R x) (nodeBelQ_cr_le hs R x) z).trans ?_
      change nodeBel_sobC s 0 * ‖x‖ * nodeBel_KR (R + 1) ≤ _
      rw [mul_right_comm]

lemma nodeBelQ_lam_apply (hs : 1 < (s : ℝ)) (R : ℝ) (x : nodeBel_H s) (z : ℂ) :
    nodeBelQ_lam hs R x z = cauchyT nodeBel_Jc (nodeBelQ_cr s R x) z := rfl

/-- On `x` with representative supported in the disc, the cutoff is invisible. -/
lemma nodeBelQ_lam_eq (hs : 1 < (s : ℝ)) {R : ℝ} {x : nodeBel_H s}
    (hx : support (nodeBel_rep s x) ⊆ closedBall 0 R) (z : ℂ) :
    nodeBelQ_lam hs R x z = cauchyT nodeBel_Jc (nodeBel_rep s x) z := by
  rw [nodeBelQ_lam_apply]
  congr 1; funext w
  by_cases hw : w ∈ support (nodeBel_rep s x)
  · have := hx hw
    rw [mem_closedBall, dist_zero_right] at this
    rw [nodeBelQ_cr, nodeBelQ_cut_one this, Complex.ofReal_one, one_mul]
  · rw [nodeBelQ_cr, notMem_support.1 hw, mul_zero]


/-! ## 4. `t ↦ ψ_{μ_t}` is `C^∞` into the sup norm -/

/-- **`t ↦ h_{μ_t}` is `C^∞` into `H^s`**: for `F` smooth on `ℝ × ℂ`, zero for `‖z‖ > R`, with
`‖μ_t‖_{C^m} ≤ δ₀` on `(-1, 1)`, `t ↦ h_{μ_t} = (1 - K_{μ_t}B)⁻¹ μ_t` is `C^∞` on `(-1, 1)`. -/
theorem nodeBelQ_hsol_smooth {m : ℕ} (hm : (s : ℝ) + 2 < m) {R : ℝ} {F : ℝ × ℂ → ℂ}
    (hF : ContDiff ℝ ∞ F) (hR : ∀ t z, R < ‖z‖ → F (t, z) = 0)
    (hδ : ∀ t ∈ Ioo (-1 : ℝ) 1, nodeBel_Cm m (nodeBelP_sl hF hR t) ≤ nodeBel_d0 s m R) :
    ContDiffOn ℝ ∞ (fun t => nodeBel_hsol s (nodeBelP_sl hF hR t)) (Ioo (-1 : ℝ) 1) := by
  have hK := nodeBelQ_lin_smooth (nodeBelQ_mulKL s) (nodeBel_decC_nonneg s m R)
    (fun ρ hρ => nodeBel_mulK_le_partial hm ρ hρ) hF hR
  have hg := nodeBelQ_lin_smooth (nodeBelQ_ofSL s) (nodeBel_ofC_nonneg s m R)
    (fun ρ hρ => nodeBel_norm_ofSchwartz_le_Cm hm ρ hρ) hF hR
  have hRH : ContDiffOn ℝ ∞ (fun t => ((nodeBel_RH s (nodeBel_mulK s
      (nodeBelP_sl hF hR t))).restrictScalars ℝ : nodeBel_H s →L[ℝ] nodeBel_H s))
      (Ioo (-1 : ℝ) 1) := by
    intro t ht
    have hq := nodeBel_q_lt hm (nodeBelP_tsupport hR rfl) (hδ t ht) (s := s)
    have h1 : ContDiffAt ℝ ∞ (nodeBel_RH s) (nodeBel_mulK s (nodeBelP_sl hF hR t)) :=
      (nodeBel_RH_contDiffAt_partial hq).restrict_scalars ℝ
    have h2 := ((ContinuousLinearMap.restrictScalarsL ℂ (nodeBel_H s) (nodeBel_H s) ℝ
      ℝ).contDiff.contDiffAt).comp _ h1
    exact h2.comp_contDiffWithinAt t (hK t ht)
  exact hRH.clm_apply hg

/-- **Item 2: `t ↦ ψ_{μ_t}` is `C^∞` into the sup norm.** Let `s > 2`, `m > s + 2` and `R` be
given. There is `δ > 0` with the following property. Let `F` be smooth on `ℝ × ℂ` and zero for
`‖z‖ > R`, with Schwartz maps `μ_t = F(t, ·)` and `‖μ_t‖_{C^m} < δ` on `[-1, 1]`. Then there is
a `C^∞` map `Ψ` from `(-1, 1)` to the bounded continuous functions on `ℂ` with the sup norm, with
`Ψ(t)(z) = ψ_{μ_t}(z) - z`. -/
theorem nodeBelQ_psi_smooth_partial (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) :
    ∃ δ > 0, ∀ F : ℝ × ℂ → ℂ, ContDiff ℝ ∞ F → (∀ t z, R < ‖z‖ → F (t, z) = 0) →
      ∀ μ : ℝ → 𝓢(ℂ, ℂ), (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(μ t) = fun z => F (t, z)) →
        (∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm m (μ t) < δ) →
        ∃ Ψ : ℝ → ℂ →ᵇ ℂ, ContDiffOn ℝ ∞ Ψ (Ioo (-1 : ℝ) 1) ∧
          ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ z, Ψ t z = nodeBel_psi s (μ t) z - z := by
  have hs1 : 1 < (s : ℝ) := by linarith
  refine ⟨nodeBel_d0 s m R, nodeBel_d0_pos s m R, fun F hF hR μ hμ hμδ => ?_⟩
  have e : ∀ t ∈ Icc (-1 : ℝ) 1, μ t = nodeBelP_sl hF hR t := fun t ht =>
    SchwartzMap.ext fun z => by rw [hμ t ht]; rfl
  have hδ : ∀ t ∈ Ioo (-1 : ℝ) 1, nodeBel_Cm m (nodeBelP_sl hF hR t) ≤ nodeBel_d0 s m R :=
    fun t ht => by
      rw [← e t (Ioo_subset_Icc_self ht)]; exact (hμδ t (Ioo_subset_Icc_self ht)).le
  have hx := nodeBelQ_hsol_smooth hm hF hR hδ
  refine ⟨fun t => nodeBelQ_lam hs1 R (nodeBel_hsol s (nodeBelP_sl hF hR t)),
    ((nodeBelQ_lam hs1 R).restrictScalars ℝ).contDiff.comp_contDiffOn hx, fun t ht z => ?_⟩
  have ht' := Ioo_subset_Icc_self ht
  rw [e t ht', nodeBelQ_lam_eq hs1 (nodeBel_support_rep_hsol hs1 hm (nodeBelP_tsupport hR rfl)
    (hδ t ht)), nodeBel_psi, add_sub_cancel_left]

/-- **Pointwise form**: under the hypotheses of `nodeBelQ_psi_smooth_partial`, for every `z`,
`t ↦ ψ_{μ_t}(z)` is `C^∞` on `(-1, 1)`; in particular it is `C²`. -/
theorem nodeBelQ_psi_pt_smooth_partial (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) :
    ∃ δ > 0, ∀ F : ℝ × ℂ → ℂ, ContDiff ℝ ∞ F → (∀ t z, R < ‖z‖ → F (t, z) = 0) →
      ∀ μ : ℝ → 𝓢(ℂ, ℂ), (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(μ t) = fun z => F (t, z)) →
        (∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm m (μ t) < δ) → ∀ z,
          ContDiffOn ℝ ∞ (fun t => nodeBel_psi s (μ t) z) (Ioo (-1 : ℝ) 1) := by
  obtain ⟨δ, hδ, H⟩ := nodeBelQ_psi_smooth_partial hs hm R
  refine ⟨δ, hδ, fun F hF hR μ hμ hμδ z => ?_⟩
  obtain ⟨Ψ, hΨ, hΨe⟩ := H F hF hR μ hμ hμδ
  have h1 : ContDiffOn ℝ ∞ (fun t => Ψ t z + z) (Ioo (-1 : ℝ) 1) :=
    (((BoundedContinuousFunction.evalCLM ℂ z).restrictScalars ℝ).contDiff.comp_contDiffOn
      hΨ).add contDiffOn_const
  exact h1.congr fun t ht => by rw [hΨe t ht z, sub_add_cancel]


/-- **`C²` into the sup norm**: the case `n = 2` of `nodeBelQ_psi_smooth_partial`. -/
theorem nodeBelQ_psi_t_C2_partial (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) :
    ∃ δ > 0, ∀ F : ℝ × ℂ → ℂ, ContDiff ℝ ∞ F → (∀ t z, R < ‖z‖ → F (t, z) = 0) →
      ∀ μ : ℝ → 𝓢(ℂ, ℂ), (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(μ t) = fun z => F (t, z)) →
        (∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm m (μ t) < δ) →
        ∃ Ψ : ℝ → ℂ →ᵇ ℂ, ContDiffOn ℝ 2 Ψ (Ioo (-1 : ℝ) 1) ∧
          ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ z, Ψ t z = nodeBel_psi s (μ t) z - z := by
  obtain ⟨δ, hδ, H⟩ := nodeBelQ_psi_smooth_partial hs hm R
  refine ⟨δ, hδ, fun F hF hR μ hμ hμδ => ?_⟩
  obtain ⟨Ψ, hΨ, hΨe⟩ := H F hF hR μ hμ hμδ
  exact ⟨Ψ, hΨ.of_le (WithTop.coe_le_coe.2 le_top), hΨe⟩

/-- **`κ(t) = Nψ_{μ_t}(κ₀)` is `C^∞`** on `(-1, 1)`, under the hypotheses of
`nodeBelQ_psi_smooth_partial` with `δ` also small for `nodeBel_psi_data_partial`. -/
theorem nodeBelQ_kappa_smooth_partial (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) :
    ∃ δ > 0, ∀ F : ℝ × ℂ → ℂ, ContDiff ℝ ∞ F → (∀ t z, R < ‖z‖ → F (t, z) = 0) →
      ∀ μ : ℝ → 𝓢(ℂ, ℂ), (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(μ t) = fun z => F (t, z)) →
        (∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm m (μ t) < δ) → ∀ κ₀ : ℂ,
          ContDiffOn ℝ ∞ (fun t => nodeBel_N (nodeBel_psi s (μ t)) κ₀) (Ioo (-1 : ℝ) 1) := by
  obtain ⟨δ₁, hδ₁, H₁⟩ := nodeBelQ_psi_pt_smooth_partial hs hm R
  obtain ⟨δ₂, hδ₂, H₂⟩ := nodeBel_psi_data_partial hs hm R
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun F hF hR μ hμ hμδ κ₀ => ?_⟩
  have h := fun z => H₁ F hF hR μ hμ (fun t ht => lt_of_lt_of_le (hμδ t ht) (min_le_left _ _)) z
  have hne : ∀ t ∈ Ioo (-1 : ℝ) 1, nodeBel_psi s (μ t) 1 - nodeBel_psi s (μ t) 0 ≠ 0 := by
    intro t ht h'
    have ht' := Ioo_subset_Icc_self ht
    obtain ⟨-, ⟨e, he, -⟩, -⟩ := H₂ (μ t) (nodeBelP_tsupport hR (hμ t ht'))
      (lt_of_lt_of_le (hμδ t ht') (min_le_right _ _))
    rw [sub_eq_zero, ← he] at h'
    exact one_ne_zero (e.injective h')
  exact (((h 1).sub (h 0)).inv hne).mul ((h κ₀).sub (h 0))

/-- **Step 7 to all orders for a family on `S²`.** Let `s > 2`, `m > s + 2` and `R` be given.
There is `δ > 0` with the following property. Let `t ↦ K_t` be a jointly smooth family of almost
complex structures on `S²`, each `j` outside `χ⁻¹` of the disc of radius `R`, and let the Schwartz
maps `μ_t = μ_{k_t}` have `‖μ_t‖_{C^m} < δ` on `[-1, 1]`. Then `t ↦ ψ_{μ_t} - z` is `C^∞` from
`(-1, 1)` into the bounded continuous functions with the sup norm, and for every `κ₀`,
`κ(t) = Nψ_{μ_t}(κ₀)` is `C^∞` on `(-1, 1)`. -/
theorem nodeBelQ_step7_smooth_partial (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) :
    ∃ δ > 0, ∀ K : ℝ → AlmostComplexStructure E2 S2, nodeBelF_Smooth K →
      (∀ t, ∀ y : S2, y ≠ -pt 2 → R < ‖nodeU_chart y‖ → (K t).J y = jStdMap y) →
      ∀ μ : ℝ → 𝓢(ℂ, ℂ),
        (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(μ t) = fun z => nodeBel_muK (nodeBel_kChart (K t) z)) →
        (∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm m (μ t) < δ) →
        (∃ Ψ : ℝ → ℂ →ᵇ ℂ, ContDiffOn ℝ ∞ Ψ (Ioo (-1 : ℝ) 1) ∧
          ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ z, Ψ t z = nodeBel_psi s (μ t) z - z) ∧
        ∀ κ₀ : ℂ,
          ContDiffOn ℝ ∞ (fun t => nodeBel_N (nodeBel_psi s (μ t)) κ₀) (Ioo (-1 : ℝ) 1) := by
  obtain ⟨δ₁, hδ₁, H₁⟩ := nodeBelQ_psi_smooth_partial hs hm R
  obtain ⟨δ₂, hδ₂, H₂⟩ := nodeBelQ_kappa_smooth_partial hs hm R
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun K hK hKR μ hμ hμδ => ?_⟩
  have hfar := nodeBelF_far hKR
  have hF := nodeBelK_contDiff_muK (nodeBelF_kChart_smooth hK)
    (fun p => nodeBelK_orient (hfar p.1) p.2)
  have hFR : ∀ t z, R < ‖z‖ → nodeBel_muK (nodeBel_kChart (K (t, z).1) (t, z).2) = 0 :=
    fun t z hz => by
      change nodeBel_muK (nodeBel_kChart (K t) z) = 0
      rw [hfar t z hz, nodeBel_muK_Jc]
  exact ⟨H₁ _ hF hFR μ hμ (fun t ht => lt_of_lt_of_le (hμδ t ht) (min_le_left _ _)),
    H₂ _ hF hFR μ hμ (fun t ht => lt_of_lt_of_le (hμδ t ht) (min_le_right _ _))⟩

/-! ## 5. Witnesses -/

/-- **Witness** for `nodeBelQ_psi_C2_partial` (`s = 3`, `m = 6`, `R = 2`, see
`nodeBel_psi_C1_witness`): for every `δ > 0` there are `μ, ν ≠ 0` supported in the disc of
radius `2` with `C^6` norms below `δ`. -/
lemma nodeBelQ_psi_C2_witness {δ : ℝ} (hδ : 0 < δ) :
    ∃ μ ν : 𝓢(ℂ, ℂ), μ ≠ 0 ∧ ν ≠ 0 ∧ tsupport μ ⊆ closedBall 0 2 ∧
      tsupport ν ⊆ closedBall 0 2 ∧ nodeBel_Cm 6 μ < δ ∧ nodeBel_Cm 6 ν < δ := by
  obtain ⟨μ, h0, hR, hC⟩ := nodeBel_small_nbhd_witness_partial 6 le_rfl hδ
  exact ⟨μ, μ, h0, h0, hR, hR, hC, hC⟩

/-- **Witness for the conclusion** of `nodeBelQ_step7_smooth_partial` (`s = 3`, `m = 6`,
`R = 2`): there is a jointly smooth family `K_t` on `S²` (chart forms `k_{sin t · μ₀(z)}`,
`μ̇_0 ≠ 0`) for which `t ↦ ψ_{μ_t} - z` is `C^∞` into the sup norm and `κ(t) = Nψ_{μ_t}(2)` is
`C^∞` on `(-1, 1)`. -/
lemma nodeBelQ_witness_concl :
    ∃ K : ℝ → AlmostComplexStructure E2 S2, nodeBelF_Smooth K ∧
      ∃ μ ν : ℝ → 𝓢(ℂ, ℂ), (∀ t, ⇑(μ t) = fun z => nodeBel_muK (nodeBel_kChart (K t) z)) ∧
        (∀ t, ⇑(ν t) = fun z =>
          nodeBelP_dt (fun p => nodeBel_muK (nodeBel_kChart (K p.1) p.2)) (t, z)) ∧
        ν 0 ≠ 0 ∧
        (∃ Ψ : ℝ → ℂ →ᵇ ℂ, ContDiffOn ℝ ∞ Ψ (Ioo (-1 : ℝ) 1) ∧
          ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ z, Ψ t z = nodeBel_psi 3 (μ t) z - z) ∧
        ContDiffOn ℝ ∞ (fun t => nodeBel_N (nodeBel_psi 3 (μ t)) 2) (Ioo (-1 : ℝ) 1) := by
  obtain ⟨δ, hδ, H⟩ := nodeBelQ_step7_smooth_partial (s := 3) (m := 6) (by norm_num)
    (by norm_num) 2
  obtain ⟨K, hK, hKR, μ, ν, hμ, hν, hC, h0⟩ := nodeBelF_witness hδ
  obtain ⟨hΨ, hκ⟩ := H K hK hKR μ (fun t _ => hμ t) (fun t _ => hC t)
  exact ⟨K, hK, μ, ν, hμ, hν, h0, hΨ, hκ 2⟩

end GWMemoir
