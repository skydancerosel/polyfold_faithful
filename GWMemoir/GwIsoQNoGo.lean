import GWMemoir.GwIsoMixAJoint

/-!
# The locally uniform bound does not follow from the soft information alone

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 (pp. 69–70),
for the mixed pair `(Ψ, Ψ')` at the self-node (`GWMemoir.GwIsoMixU`, `GwIsoMixU_PreBound`).

For `a ∈ W` the second component `w(a, ·)` of the transition map is a bounded linear operator of
the Banach space `X = H^{3,δ₀}_c` (level `0`), and the following facts are available without any
estimate on the splicing:

* `W` is an open subset of `ℂ`, so it is locally compact, and `X` is complete;
* every `w(a, ·)` is bounded (closed graph theorem at each `a`, `gwIsoMix_wCLM`);
* for every point `y` of the torus `S_{a₀}`, the value `(⊕_{a₀} η_{w(a, v)})(y)` is jointly
  continuous in `(a, v)` (`gwIsoMixA_glued_w_continuousOn`); these values are continuous linear
  functionals of `w(a, v)` and they separate the points of the core fibre;
* consequently the graph of `(a, v) ↦ w(a, v)` is closed in `W × X × X`.

This file shows that these facts do not imply a locally uniform bound `‖w(b, ·)‖ ≤ C`: there is a
family `T b` of bounded linear operators of the Banach space `ℕ →ᵇ ℝ`, parametrised by `b ∈ ℝ`,
with all of the properties above (every coordinate `(T b v)(k)` jointly continuous in `(b, v)`,
the coordinates separating points, closed graph), whose operator norms are unbounded near
`b = 0`, and for which `b ↦ T b v` is not continuous for some `v`.  So neither a closed-graph
argument for `(a, v) ↦ w(a, v)` nor a Baire or Banach–Steinhaus argument based on these facts
alone gives `GwIsoMixU_PreBound`; a proof has to use the form of the splicing.

The family is diagonal: `(T b v)(n) = n g(n b) v(n)` with the tent `g(x) = max(0, 1 - |x - 1|)`.
For each `b` only `n < 2 / b` contribute, and `n g(n b) ≤ 2 / |b|`; at `b = 1/n` the `n`-th
coefficient is `n`.

* `gwIsoQ_coef`, `gwIsoQ_coef_le`: the coefficients and their bound `2 / |b|`.
* `gwIsoQ_T`: the family.
* **`gwIsoQ_noGo`**: the bundle of the properties above.
-/

set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped BoundedContinuousFunction

noncomputable section

namespace GWMemoir

/-! ## 1. The coefficients -/

/-- The tent `g(x) = max(0, 1 - |x - 1|)`, supported in `[0, 2]`, with `g(1) = 1`. -/
def gwIsoQ_tent (x : ℝ) : ℝ := max 0 (1 - |x - 1|)

/-- The coefficients `c_n(b) = n g(n b)`. -/
def gwIsoQ_coef (n : ℕ) (b : ℝ) : ℝ := n * gwIsoQ_tent (n * b)

lemma gwIsoQ_tent_nonneg (x : ℝ) : 0 ≤ gwIsoQ_tent x := le_max_left _ _

lemma gwIsoQ_tent_le_one (x : ℝ) : gwIsoQ_tent x ≤ 1 :=
  max_le zero_le_one (by linarith [abs_nonneg (x - 1)])

lemma gwIsoQ_continuous_tent : Continuous gwIsoQ_tent := by
  unfold gwIsoQ_tent; fun_prop

lemma gwIsoQ_continuous_coef (n : ℕ) : Continuous (gwIsoQ_coef n) := by
  unfold gwIsoQ_coef
  exact continuous_const.mul (gwIsoQ_continuous_tent.comp (continuous_const.mul continuous_id))

lemma gwIsoQ_coef_nonneg (n : ℕ) (b : ℝ) : 0 ≤ gwIsoQ_coef n b :=
  mul_nonneg (Nat.cast_nonneg n) (gwIsoQ_tent_nonneg _)

/-- **`c_n(b) ≤ 2 / |b|`** for every `n` (with `2 / 0 = 0`). -/
lemma gwIsoQ_coef_le (n : ℕ) (b : ℝ) : gwIsoQ_coef n b ≤ 2 / |b| := by
  unfold gwIsoQ_coef
  by_cases h : gwIsoQ_tent (n * b) = 0
  · rw [h, mul_zero]; positivity
  have hpos : 0 < 1 - |(n : ℝ) * b - 1| := by
    by_contra hc
    exact h (max_eq_left (not_lt.1 hc))
  have h1 : |(n : ℝ) * b - 1| < 1 := by linarith
  obtain ⟨h2, h3⟩ := abs_lt.1 h1
  have hnb : 0 < (n : ℝ) * b := by linarith
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hb : 0 < b := by
    by_contra hb
    have : (n : ℝ) * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn (not_lt.1 hb)
    linarith
  rw [abs_of_pos hb, le_div_iff₀ hb]
  calc (n : ℝ) * gwIsoQ_tent (n * b) * b ≤ n * 1 * b := by
        gcongr; exact gwIsoQ_tent_le_one _
    _ ≤ 2 := by linarith

lemma gwIsoQ_coef_inv (n : ℕ) (hn : n ≠ 0) : gwIsoQ_coef n (1 / n) = n := by
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp [gwIsoQ_coef, gwIsoQ_tent, mul_inv_cancel₀ this]

/-! ## 2. The family -/

/-- The coefficient sequence `n ↦ c_n(b)` as a bounded function on `ℕ`. -/
def gwIsoQ_cb (b : ℝ) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n => gwIsoQ_coef n b) (2 / |b|)
    fun n => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gwIsoQ_coef_nonneg n b)]
      exact gwIsoQ_coef_le n b

lemma gwIsoQ_cb_apply (b : ℝ) (n : ℕ) : gwIsoQ_cb b n = gwIsoQ_coef n b := rfl

/-- **The family** `T b v = c(b) · v`, `(T b v)(n) = n g(n b) v(n)`. -/
def gwIsoQ_T (b : ℝ) : (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ) :=
  ContinuousLinearMap.mul ℝ (ℕ →ᵇ ℝ) (gwIsoQ_cb b)

lemma gwIsoQ_T_apply (b : ℝ) (v : ℕ →ᵇ ℝ) (n : ℕ) :
    gwIsoQ_T b v n = gwIsoQ_coef n b * v n := rfl

/-- The coordinates `(T b v)(n)` are jointly continuous in `(b, v)`. -/
theorem gwIsoQ_T_eval_continuous (n : ℕ) :
    Continuous fun p : ℝ × (ℕ →ᵇ ℝ) => gwIsoQ_T p.1 p.2 n := by
  simp only [gwIsoQ_T_apply]
  exact ((gwIsoQ_continuous_coef n).comp continuous_fst).mul
    ((BoundedContinuousFunction.evalCLM ℝ n).continuous.comp continuous_snd)

/-- The coordinates separate the points of `ℕ →ᵇ ℝ`. -/
lemma gwIsoQ_eval_sep {u v : ℕ →ᵇ ℝ}
    (h : ∀ n, BoundedContinuousFunction.evalCLM ℝ n u = BoundedContinuousFunction.evalCLM ℝ n v) :
    u = v :=
  BoundedContinuousFunction.ext h

/-- The graph of `(b, v) ↦ T b v` is closed in `ℝ × (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)`. -/
theorem gwIsoQ_T_isClosed_graph :
    IsClosed {q : (ℝ × (ℕ →ᵇ ℝ)) × (ℕ →ᵇ ℝ) | gwIsoQ_T q.1.1 q.1.2 = q.2} := by
  have e : {q : (ℝ × (ℕ →ᵇ ℝ)) × (ℕ →ᵇ ℝ) | gwIsoQ_T q.1.1 q.1.2 = q.2} =
      ⋂ n : ℕ, {q | gwIsoQ_T q.1.1 q.1.2 n = q.2 n} := by
    ext q
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h n => by rw [h], fun h => BoundedContinuousFunction.ext h⟩
  rw [e]
  refine isClosed_iInter fun n => isClosed_eq ((gwIsoQ_T_eval_continuous n).comp continuous_fst)
    ((BoundedContinuousFunction.evalCLM ℝ n).continuous.comp continuous_snd)

/-- `c_n(b) ≤ ‖T b‖`. -/
lemma gwIsoQ_coef_le_norm (n : ℕ) (b : ℝ) : gwIsoQ_coef n b ≤ ‖gwIsoQ_T b‖ := by
  set one : ℕ →ᵇ ℝ := BoundedContinuousFunction.const ℕ 1
  have h1 : ‖one‖ ≤ 1 := (BoundedContinuousFunction.norm_const_le _).trans (by simp)
  have h2 : ‖gwIsoQ_T b one‖ ≤ ‖gwIsoQ_T b‖ := by
    refine ((gwIsoQ_T b).le_opNorm one).trans ?_
    calc ‖gwIsoQ_T b‖ * ‖one‖ ≤ ‖gwIsoQ_T b‖ * 1 := by gcongr
      _ = _ := mul_one _
  have h3 : gwIsoQ_coef n b ≤ ‖gwIsoQ_T b one‖ := by
    have := BoundedContinuousFunction.norm_coe_le_norm (gwIsoQ_T b one) n
    rw [gwIsoQ_T_apply] at this
    simp only [one, BoundedContinuousFunction.const_apply, mul_one, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  exact h3.trans h2

/-- **The operator norms are unbounded near `b = 0`.** -/
theorem gwIsoQ_T_not_locBound : ¬ ∃ C : ℝ, ∀ᶠ b in 𝓝 (0 : ℝ), ‖gwIsoQ_T b‖ ≤ C := by
  rintro ⟨C, hC⟩
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually hC)
  obtain ⟨m, hm⟩ := exists_nat_gt C
  set n := max N m
  have h1 := hN n (le_max_left _ _)
  have h2 := gwIsoQ_coef_le_norm (n + 1) (1 / ((n : ℝ) + 1))
  have e : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
  rw [← e, gwIsoQ_coef_inv (n + 1) (Nat.succ_ne_zero n), e] at h2
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast le_max_right N m
  linarith

/-- **For some `v`, `b ↦ T b v` is not continuous** (Banach–Steinhaus,
`gwIsoMixA_bound_of_sep`, applied to the unbounded family). -/
theorem gwIsoQ_T_not_strong : ¬ ∀ v : ℕ →ᵇ ℝ, Continuous fun b => gwIsoQ_T b v := by
  intro h
  obtain ⟨C, hC⟩ := gwIsoMixA_bound_of_sep (f := fun b v => gwIsoQ_T b v) isOpen_univ
    (fun b _ => ⟨gwIsoQ_T b, fun _ => rfl⟩) (fun v => (h v).continuousOn) 0 (mem_univ _)
  refine gwIsoQ_T_not_locBound ⟨max C 0, ?_⟩
  filter_upwards [hC] with b hb
  refine (gwIsoQ_T b).opNorm_le_bound (le_max_right _ _) fun v => ?_
  exact (hb v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- **The soft information does not give a locally uniform bound.**  There is a family `T b`,
`b ∈ ℝ`, of bounded linear operators of the Banach space `ℕ →ᵇ ℝ` such that
* every coordinate `(T b v)(n)` is jointly continuous in `(b, v)`, and the coordinates are
  continuous linear functionals that separate points;
* the graph of `(b, v) ↦ T b v` is closed;
* the operator norms `‖T b‖` are not bounded on any neighbourhood of `0`;
* `b ↦ T b v` is not continuous for some `v`. -/
theorem gwIsoQ_noGo :
    ∃ T : ℝ → (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ),
      (∀ n : ℕ, Continuous fun p : ℝ × (ℕ →ᵇ ℝ) =>
        BoundedContinuousFunction.evalCLM ℝ n (T p.1 p.2)) ∧
      (∀ u v : ℕ →ᵇ ℝ, (∀ n : ℕ, BoundedContinuousFunction.evalCLM ℝ n u =
        BoundedContinuousFunction.evalCLM ℝ n v) → u = v) ∧
      IsClosed {q : (ℝ × (ℕ →ᵇ ℝ)) × (ℕ →ᵇ ℝ) | T q.1.1 q.1.2 = q.2} ∧
      (¬ ∃ C : ℝ, ∀ᶠ b in 𝓝 (0 : ℝ), ‖T b‖ ≤ C) ∧
      ¬ ∀ v : ℕ →ᵇ ℝ, Continuous fun b => T b v :=
  ⟨gwIsoQ_T, gwIsoQ_T_eval_continuous, fun _ _ h => gwIsoQ_eval_sep h,
    gwIsoQ_T_isClosed_graph, gwIsoQ_T_not_locBound, gwIsoQ_T_not_strong⟩

end GWMemoir
