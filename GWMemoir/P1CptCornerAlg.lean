import GWMemoir.P1CptFam

/-!
# Corner coordinates of three values near the small diagonal: rescaled formulas

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: the
solution set is compact) and Proposition 3.12 (p. 69), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.  The inversion on a
corner chart (`p1cpt_C_invert`) reads three values `(p_k, p_i, p_j)` through a Möbius main map
`G` pinned at `e₀, e₁` (`χ = 1, i`): `G(χ⁻¹ c₁) = p_k`, `G(χ⁻¹ w) = p_i`, `G(χ⁻¹(-iw)) = p_j`,
`w = c₁ c₂`.  When the three values are read in a frame keeping `e₀, e₁` as `χ⁻¹(z_k)`,
`χ⁻¹(z_i)`, `χ⁻¹(z_j)`, all of this is explicit:

* `K = M_{z_i}(z_j)` (the pair solver's cross-ratio, `nodeSa_M`), `w = κ⁻¹(K)` (`p1cfKInv`);
* `L = M_{z_i}(z_k)`, `c₁ = M_w⁻¹(L)` (`nodeSa_Minv`).

Here the three values are near each other: `z = t v` with `t` small.  Every quantity above is `t`
times a function of `(t, v)` that is continuous at `t = 0` (`p1ccnK`, `p1ccnL`, `p1ccnW`,
`p1ccnC`; `p1ccn_M_K`, `p1ccn_M_L`, `p1ccn_kInv`, `p1ccn_Minv`), so `c₂ = w/c₁` is the quotient
`p1ccnW / p1ccnC` of two such functions.  At `t = 0`, `v = (v_k, a, a)` with `v_k ≠ a`:
`p1ccnW = 0` and `p1ccnC = v_k - a ≠ 0` (`p1ccn_W_base`, `p1ccn_C_base`).

* **`p1ccn_eventually`**: near `(0, (v_k, a, a))`, `v_k ≠ a`, all the conditions `P1ccnOK η`
  used on the corner chart hold: `|t K̃| < 1/4`, `c̃₁ ≠ 0`, `|t c̃₁| < η`, `|w̃/c̃₁| < η` and the
  nondegeneracy conditions; **`p1ccn_exists_delta`**: the same with an explicit `δ`.
* `p1ccn_ok_witness`: `P1ccnOK η t v` holds for some `t ≠ 0`.

The two families used later are `v = (1, e, 0)` (a pair of values much closer to each other than to
the third, with the third at `z_j = 0`: the corners `τ₀`, `τ₂`) and `v = (0, 1, 1 - e)` (the
corner `τ₁`), both at `e → 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter Topology

noncomputable section

namespace GWMemoir

/-! ## 1. The rescaled quantities -/

/-- `K̃(t, v) = (1 - i)(v_j - v_i)/((1 - t v_i)(t v_j - i))`, with `M_{t v_i}(t v_j) = t K̃`. -/
def p1ccnK (t : ℂ) (v : ℂ × ℂ × ℂ) : ℂ :=
  (1 - Complex.I) * (v.2.2 - v.2.1) / ((1 - t * v.2.1) * (t * v.2.2 - Complex.I))

/-- `L̃(t, v) = (1 - i)(v_k - v_i)/((1 - t v_i)(t v_k - i))`, with `M_{t v_i}(t v_k) = t L̃`. -/
def p1ccnL (t : ℂ) (v : ℂ × ℂ × ℂ) : ℂ :=
  (1 - Complex.I) * (v.1 - v.2.1) / ((1 - t * v.2.1) * (t * v.1 - Complex.I))

/-- `w̃(t, v) = i K̃/(1 + √(1 - (t K̃)²))`, with `κ⁻¹(t K̃) = t w̃`. -/
def p1ccnW (t : ℂ) (v : ℂ × ℂ × ℂ) : ℂ :=
  Complex.I * p1ccnK t v / (1 + p1cfSq (1 - (t * p1ccnK t v) ^ 2))

/-- `c̃₁(t, v)`, with `M_{t w̃}⁻¹(t L̃) = t c̃₁`. -/
def p1ccnC (t : ℂ) (v : ℂ × ℂ × ℂ) : ℂ :=
  (Complex.I * p1ccnL t v * (1 - t * p1ccnW t v) - p1ccnW t v * (1 - Complex.I)) /
    (t * p1ccnL t v * (1 - t * p1ccnW t v) - (1 - Complex.I))

/-! ## 2. The identities -/

/-- `M_{t v_i}(t v_j) = t K̃`. -/
lemma p1ccn_M_K (t : ℂ) (v : ℂ × ℂ × ℂ) : nodeSa_M (t * v.2.1) (t * v.2.2) = t * p1ccnK t v := by
  unfold nodeSa_M p1ccnK
  rw [show (1 - Complex.I) * (t * v.2.2 - t * v.2.1) =
    t * ((1 - Complex.I) * (v.2.2 - v.2.1)) by ring, mul_div_assoc]

/-- `M_{t v_i}(t v_k) = t L̃`. -/
lemma p1ccn_M_L (t : ℂ) (v : ℂ × ℂ × ℂ) : nodeSa_M (t * v.2.1) (t * v.1) = t * p1ccnL t v := by
  unfold nodeSa_M p1ccnL
  rw [show (1 - Complex.I) * (t * v.1 - t * v.2.1) =
    t * ((1 - Complex.I) * (v.1 - v.2.1)) by ring, mul_div_assoc]

/-- `κ⁻¹(t K̃) = t w̃`. -/
lemma p1ccn_kInv (t : ℂ) (v : ℂ × ℂ × ℂ) : p1cfKInv (t * p1ccnK t v) = t * p1ccnW t v := by
  unfold p1cfKInv p1ccnW
  rw [mul_left_comm, mul_div_assoc]

/-- `M_{t w̃}⁻¹(t L̃) = t c̃₁`. -/
lemma p1ccn_Minv (t : ℂ) (v : ℂ × ℂ × ℂ) :
    nodeSa_Minv (t * p1ccnW t v) (t * p1ccnL t v) = t * p1ccnC t v := by
  unfold nodeSa_Minv p1ccnC
  rw [show Complex.I * (t * p1ccnL t v) * (1 - t * p1ccnW t v) -
      t * p1ccnW t v * (1 - Complex.I) =
      t * (Complex.I * p1ccnL t v * (1 - t * p1ccnW t v) - p1ccnW t v * (1 - Complex.I)) by ring,
    show t * p1ccnL t v * (1 - t * p1ccnW t v) - (1 - Complex.I) =
      t * p1ccnL t v * (1 - t * p1ccnW t v) - (1 - Complex.I) from rfl, mul_div_assoc]

/-! ## 3. Continuity at `t = 0` -/

section Cont

variable {vk a : ℂ}

/-- The base point `(0, (v_k, a, a))`. -/
abbrev p1ccnBase (vk a : ℂ) : ℂ × ℂ × ℂ × ℂ := ((0 : ℂ), (vk, a, a))

lemma p1ccn_den_base : (1 - (0 : ℂ) * a) * (0 * a - Complex.I) ≠ 0 := by
  simp [Complex.I_ne_zero]

lemma p1ccn_continuousAt_K :
    ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => p1ccnK q.1 q.2) (p1ccnBase vk a) := by
  have hn : Continuous fun q : ℂ × ℂ × ℂ × ℂ => (1 - Complex.I) * (q.2.2.2 - q.2.2.1) := by
    fun_prop
  have hd : Continuous fun q : ℂ × ℂ × ℂ × ℂ =>
      (1 - q.1 * q.2.2.1) * (q.1 * q.2.2.2 - Complex.I) := by fun_prop
  exact hn.continuousAt.div hd.continuousAt (by simp [Complex.I_ne_zero])

lemma p1ccn_continuousAt_L :
    ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => p1ccnL q.1 q.2) (p1ccnBase vk a) := by
  have hn : Continuous fun q : ℂ × ℂ × ℂ × ℂ => (1 - Complex.I) * (q.2.1 - q.2.2.1) := by
    fun_prop
  have hd : Continuous fun q : ℂ × ℂ × ℂ × ℂ =>
      (1 - q.1 * q.2.2.1) * (q.1 * q.2.1 - Complex.I) := by fun_prop
  exact hn.continuousAt.div hd.continuousAt (by simp [Complex.I_ne_zero])

lemma p1ccn_K_base : p1ccnK 0 (vk, a, a) = 0 := by simp [p1ccnK]

lemma p1ccn_sq_one : p1cfSq 1 = 1 := by simp [p1cfSq]

lemma p1ccn_continuousAt_W :
    ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => p1ccnW q.1 q.2) (p1ccnBase vk a) := by
  have hK := p1ccn_continuousAt_K (vk := vk) (a := a)
  have htK : ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => 1 - (q.1 * p1ccnK q.1 q.2) ^ 2)
      (p1ccnBase vk a) := continuousAt_const.sub ((continuousAt_fst.mul hK).pow 2)
  have hv : (fun q : ℂ × ℂ × ℂ × ℂ => 1 - (q.1 * p1ccnK q.1 q.2) ^ 2) (p1ccnBase vk a) = 1 := by
    simp
  have hslit : (1 : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
  have hS : ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => p1cfSq (1 - (q.1 * p1ccnK q.1 q.2) ^ 2))
      (p1ccnBase vk a) := by
    have hlog : ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ =>
        Complex.log (1 - (q.1 * p1ccnK q.1 q.2) ^ 2)) (p1ccnBase vk a) := by
      refine ContinuousAt.comp (g := Complex.log) ?_ htK
      have hv' : 1 - ((p1ccnBase vk a).1 * p1ccnK (p1ccnBase vk a).1 (p1ccnBase vk a).2) ^ 2 = 1 :=
        hv
      rw [hv']; exact continuousAt_clog hslit
    exact Complex.continuous_exp.continuousAt.comp (hlog.div_const 2)
  have hden : (1 + p1cfSq (1 - ((p1ccnBase vk a).1 * p1ccnK (p1ccnBase vk a).1
      (p1ccnBase vk a).2) ^ 2)) ≠ 0 := by
    rw [show (1 - ((p1ccnBase vk a).1 * p1ccnK (p1ccnBase vk a).1 (p1ccnBase vk a).2) ^ 2) = 1
      from hv, p1ccn_sq_one]
    norm_num
  exact (continuousAt_const.mul hK).div (continuousAt_const.add hS) hden

lemma p1ccn_W_base : p1ccnW 0 (vk, a, a) = 0 := by simp [p1ccnW, p1ccn_K_base]

lemma p1ccn_continuousAt_den :
    ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => q.1 * p1ccnL q.1 q.2 *
      (1 - q.1 * p1ccnW q.1 q.2) - (1 - Complex.I)) (p1ccnBase vk a) :=
  ((continuousAt_fst.mul p1ccn_continuousAt_L).mul
    (continuousAt_const.sub (continuousAt_fst.mul p1ccn_continuousAt_W))).sub continuousAt_const

lemma p1ccn_den_base_ne : (p1ccnBase vk a).1 * p1ccnL (p1ccnBase vk a).1 (p1ccnBase vk a).2 *
      (1 - (p1ccnBase vk a).1 * p1ccnW (p1ccnBase vk a).1 (p1ccnBase vk a).2) -
        (1 - Complex.I) ≠ 0 := by
  simp only [zero_mul, zero_sub]
  exact neg_ne_zero.2 nodeSa_one_sub_I_ne

lemma p1ccn_continuousAt_C :
    ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => p1ccnC q.1 q.2) (p1ccnBase vk a) := by
  have hL := p1ccn_continuousAt_L (vk := vk) (a := a)
  have hW := p1ccn_continuousAt_W (vk := vk) (a := a)
  have h1 : ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => 1 - q.1 * p1ccnW q.1 q.2) (p1ccnBase vk a) :=
    continuousAt_const.sub (continuousAt_fst.mul hW)
  have hn : ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => Complex.I * p1ccnL q.1 q.2 *
      (1 - q.1 * p1ccnW q.1 q.2) - p1ccnW q.1 q.2 * (1 - Complex.I)) (p1ccnBase vk a) :=
    ((continuousAt_const.mul hL).mul h1).sub (hW.mul continuousAt_const)
  exact hn.div p1ccn_continuousAt_den p1ccn_den_base_ne

/-- `c̃₁(0, (v_k, a, a)) = v_k - a`. -/
lemma p1ccn_C_base : p1ccnC 0 (vk, a, a) = vk - a := by
  have hW := p1ccn_W_base (vk := vk) (a := a)
  have h1 := nodeSa_one_sub_I_ne
  unfold p1ccnC
  rw [hW]
  simp only [p1ccnL, zero_mul, sub_zero, mul_one, zero_sub, one_mul, mul_zero]
  field_simp

/-- **The conditions used on the corner chart**, for the values `z = t v`, `K = t K̃`,
`w = t w̃`, `L = t L̃`, `c₁ = t c̃₁`, `c₂ = w̃/c̃₁`. -/
structure P1ccnOK (η : ℝ) (t : ℂ) (v : ℂ × ℂ × ℂ) : Prop where
  i1 : t * v.2.1 ≠ 1
  iI : t * v.2.1 ≠ Complex.I
  jI : t * v.2.2 ≠ Complex.I
  kI : t * v.1 ≠ Complex.I
  K : ‖t * p1ccnK t v‖ < 1 / 4
  den : t * p1ccnL t v * (1 - t * p1ccnW t v) - (1 - Complex.I) ≠ 0
  C0 : p1ccnC t v ≠ 0
  C : ‖t * p1ccnC t v‖ < η
  WC : ‖p1ccnW t v / p1ccnC t v‖ < η

/-- **`p1ccn_eventually`**: near `(0, (v_k, a, a))` with `v_k ≠ a`, `P1ccnOK η` holds. -/
theorem p1ccn_eventually (hka : vk ≠ a) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q in 𝓝 (p1ccnBase vk a), P1ccnOK η q.1 q.2 := by
  have hK := p1ccn_continuousAt_K (vk := vk) (a := a)
  have hL := p1ccn_continuousAt_L (vk := vk) (a := a)
  have hW := p1ccn_continuousAt_W (vk := vk) (a := a)
  have hC := p1ccn_continuousAt_C (vk := vk) (a := a)
  have hC0 : p1ccnC 0 (vk, a, a) ≠ 0 := by rw [p1ccn_C_base]; exact sub_ne_zero.2 hka
  have hti : ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => q.1 * q.2.2.1) (p1ccnBase vk a) := by
    fun_prop
  have htj : ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => q.1 * q.2.2.2) (p1ccnBase vk a) := by
    fun_prop
  have htk : ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ => q.1 * q.2.1) (p1ccnBase vk a) := by
    fun_prop
  have e1 : ∀ᶠ q in 𝓝 (p1ccnBase vk a), q.1 * q.2.2.1 ≠ 1 :=
    hti.eventually_ne (by simp)
  have e2 : ∀ᶠ q in 𝓝 (p1ccnBase vk a), q.1 * q.2.2.1 ≠ Complex.I :=
    hti.eventually_ne (by simp [Complex.I_ne_zero, eq_comm])
  have e3 : ∀ᶠ q in 𝓝 (p1ccnBase vk a), q.1 * q.2.2.2 ≠ Complex.I :=
    htj.eventually_ne (by simp [Complex.I_ne_zero, eq_comm])
  have e4 : ∀ᶠ q in 𝓝 (p1ccnBase vk a), q.1 * q.2.1 ≠ Complex.I :=
    htk.eventually_ne (by simp [Complex.I_ne_zero, eq_comm])
  have e5 : ∀ᶠ q in 𝓝 (p1ccnBase vk a), ‖q.1 * p1ccnK q.1 q.2‖ < 1 / 4 :=
    (continuousAt_fst.mul hK).norm.eventually (gt_mem_nhds (by simp))
  have e6 : ∀ᶠ q in 𝓝 (p1ccnBase vk a),
      q.1 * p1ccnL q.1 q.2 * (1 - q.1 * p1ccnW q.1 q.2) - (1 - Complex.I) ≠ 0 := by
    exact p1ccn_continuousAt_den.eventually_ne p1ccn_den_base_ne
  have e7 : ∀ᶠ q in 𝓝 (p1ccnBase vk a), p1ccnC q.1 q.2 ≠ 0 := hC.eventually_ne hC0
  have e8 : ∀ᶠ q in 𝓝 (p1ccnBase vk a), ‖q.1 * p1ccnC q.1 q.2‖ < η :=
    (continuousAt_fst.mul hC).norm.eventually (gt_mem_nhds (by simpa using hη))
  have e9 : ∀ᶠ q in 𝓝 (p1ccnBase vk a), ‖p1ccnW q.1 q.2 / p1ccnC q.1 q.2‖ < η :=
    (hW.div hC hC0).norm.eventually (gt_mem_nhds (by simpa [p1ccn_W_base] using hη))
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9] with q h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **`p1ccn_exists_delta`**: for `v_k ≠ a` and `η > 0` there is `δ > 0` with `P1ccnOK η t v`
whenever `|t| < δ` and `v` is within `δ` of `(v_k, a, a)` in each entry. -/
theorem p1ccn_exists_delta (hka : vk ≠ a) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (t : ℂ) (v : ℂ × ℂ × ℂ), ‖t‖ < δ → ‖v.1 - vk‖ < δ → ‖v.2.1 - a‖ < δ →
      ‖v.2.2 - a‖ < δ → P1ccnOK η t v := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (p1ccn_eventually hka hη)
  refine ⟨δ, hδ, fun t v ht h1 h2 h3 => h (y := (t, v)) ?_⟩
  simp only [p1ccnBase, Prod.dist_eq, max_lt_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [dist_eq_norm] <;> simpa using by assumption

/-- **Witness**: `P1ccnOK η t v` holds for some `t ≠ 0` (at `v = (1, 0, 0)`). -/
theorem p1ccn_ok_witness {η : ℝ} (hη : 0 < η) :
    ∃ (t : ℂ) (v : ℂ × ℂ × ℂ), t ≠ 0 ∧ P1ccnOK η t v := by
  obtain ⟨δ, hδ, h⟩ := p1ccn_exists_delta (vk := 1) (a := 0) one_ne_zero hη
  refine ⟨((δ / 2 : ℝ) : ℂ), (1, 0, 0), ?_, h _ _ ?_ (by simpa using hδ) (by simpa using hδ)
    (by simpa using hδ)⟩
  · exact Complex.ofReal_ne_zero.2 (by positivity)
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith

end Cont

end GWMemoir
