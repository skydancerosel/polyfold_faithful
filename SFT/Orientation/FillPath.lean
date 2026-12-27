import SFT.Orientation.NeckFredholm
import SFT.Orientation.ValueChange

/-!
# The path to the linearization of a filled section

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11, Theorem 11.3, §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 and §4.3–4.5; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §3.1 and §6.5.

Near a surface with necks the linearization of the filled section is, up to a small operator, `(1 + ∑_n Q_n)(T + ∑_n N_n)`. `T` is the operator of the surface with the nodes and the interfaces; `N_n` is an operator of order zero with support in the neck `n`; `Q_n = (1 - ρ_n) + (κ^_n - ρ_n)` is the change of the values, `ρ_n` the
projection of the splicing and `κ^_n` the operator which reads the values in the fibres. `Q_n` is a projection, uniformly bounded, and `Q_n y → 0` for each `y`; it is not small and not compact.

* `tendsto_comp_compact_left`: bounded operators which tend to `0` at each point, after a compact operator, tend to `0` in the norm.
* `ModelChange.exists_of_near_change`: an operator near a change of the model, with the same support, is a change of the model.
* **`FillNecks`**: the data of the necks: the algebraic properties of `N_n`, `Q_n` and their limits.
* **`FillNecks.exists_path`**: there is a path of operators from `T + ∑_n e'_n N_n(R) r_n`, the operator with the necks of the model, to an operator near `(1 + ∑_n Q_n)(T + ∑_n N_n)`, through changes in the necks up to a small remainder.
* **`ends_fill_near`**: the transport of orientations from `T` to this operator.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

/-! ## 1. Two lemmas -/

/-- **Bounded operators which tend to `0` at each point tend to `0` in the norm after a compact operator.** -/
theorem tendsto_comp_compact_left {X Y Z ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {l : Filter ι} {c : ι → Y →L[ℝ] Z} {C : ℝ} (hb : ∀ᶠ i in l, ‖c i‖ ≤ C)
    (hc : ∀ y, Tendsto (fun i => c i y) l (𝓝 0)) {L : X →L[ℝ] Y} (hL : IsCompactOperator L) : Tendsto (fun i => ‖c i ∘L L‖) l (𝓝 0) := by
  obtain ⟨Q, hQ, hQ'⟩ := hL.image_closedBall_subset_compact 1
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < ε / (4 * (|C| + 1)) := by positivity
  obtain ⟨t, -, ht, hcov⟩ := hQ.finite_cover_balls hη
  have h1 : ∀ᶠ i in l, ∀ y ∈ t, ‖c i y‖ < ε / 4 := (ht.eventually_all).2 fun y _ => by
    have := (hc y).norm
    rw [norm_zero] at this
    exact this.eventually_lt_const (by positivity)
  filter_upwards [hb, h1] with i hi h2
  rw [dist_zero_right, norm_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity : 0 ≤ ε / 2) fun x hx => ?_) (half_lt_self hε)
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov (hQ' ⟨x, by simp [hx], rfl⟩))
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  have e : (c i ∘L L) x = c i (L x - y) + c i y := by rw [← map_add, sub_add_cancel]; rfl
  have h3 : ‖c i (L x - y)‖ ≤ ε / 4 := by
    refine ((c i).le_opNorm _).trans ((mul_le_mul (hi.trans ((le_abs_self C).trans (by linarith : |C| ≤ |C| + 1))) hxy.le (norm_nonneg _) (by positivity)).trans (le_of_eq ?_))
    field_simp
  rw [e]
  exact (norm_add_le _ _).trans (by linarith [(h2 y hy).le])

/-- **An operator near a change of the model, which sees only the neck, is a change of the model.** -/
theorem ModelChange.exists_of_near_change {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {D : (X × W) →L[ℝ] Y} {Q : Y →L[ℝ] (X × W)}
    (h1 : ∀ v, Q (D v) = v) (h2 : ∀ f, D (Q f) = f) (m M : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∃ M' : ℝ, 0 ≤ M' ∧ ∀ {ψ : X →L[ℝ] X} {ψ' : Y →L[ℝ] Y} {K K' : (X × W) →L[ℝ] Y}, ‖ψ'‖ ≤ m → ModelChange D ψ ψ' M K → (∀ v, K' (ψ v.1, 0) = K' v) → (∀ v, ψ' (K' v) = K' v) →
      ‖K' - K‖ ≤ ε → ModelChange D ψ ψ' M' K' := by
  set C := |‖Q‖ * (1 + ‖Q‖ * (m + M) * M)| + 1 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨1 / (2 * C), by positivity, max (|M| + 1 / (2 * C)) ((|M| + 1 / (2 * C)) * (2 * C) * |m|), le_max_of_le_left (by positivity), fun {ψ ψ' K K'} hm hK hr hl hd => ?_⟩
  obtain ⟨G, g1, g2, g3⟩ := hK.exists_inv_bound h1 h2 le_rfl hm
  obtain ⟨G', k1, k2, k3⟩ := exists_inv_add (A := D + K) (E := K' - K) (G := G) g1 g2 (C := C) (g3.trans ((le_abs_self _).trans (by linarith))) hd (by rw [mul_one_div, mul_div_assoc', div_le_one (by positivity)])
  have e : ∀ v, (D + K) v + (K' - K) v = D v + K' v := fun v => by
    change D v + K v + (K' v - K v) = _; abel
  have n1 : ‖K'‖ ≤ |M| + 1 / (2 * C) := by
    have := norm_add_le K (K' - K)
    rw [add_sub_cancel] at this
    exact this.trans (add_le_add (hK.norm_K.trans (le_abs_self _)) hd)
  refine ⟨hr, hl, n1.trans (le_max_left _ _), G', fun v => by rw [← e]; exact k1 v, fun f => by rw [← e]; exact k2 f, ?_⟩
  refine le_trans ?_ (le_max_right _ _)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul n1 k3 (norm_nonneg _) (by positivity))) (hm.trans (le_abs_self _)) (norm_nonneg _) (by positivity))

/-! ## 2. The data of the necks -/

variable {𝒩 : Type*} [Fintype 𝒩] [DecidableEq 𝒩] {X Y W : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, CompleteSpace (X n)] [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] [∀ n, CompleteSpace (Y n)]
  [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)] [∀ n, CompleteSpace (W n)] [∀ n, FiniteDimensional ℝ (W n)]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {D : ∀ n, (X n × W n) →L[ℝ] Y n} {N : ∀ n, ℝ → X n →L[ℝ] Y n} {ψ : ∀ n, ℝ → X n →L[ℝ] X n} {ψ' : ∀ n, ℝ → Y n →L[ℝ] Y n} {η : ∀ n, X n →L[ℝ] X n}
variable {e : ∀ n, X n →L[ℝ] E} {e' : ∀ n, Y n →L[ℝ] F} {r : ∀ n, E →L[ℝ] X n} {r' : ∀ n, F →L[ℝ] Y n}

/-- **The algebraic properties of the operators in the necks** at one point: `A n` is the operator `N_n` of order zero, `Q n` the change of the values. All of them see only the neck, where the restrictions `r`, `r'` and the extensions `e`, `e'` are inverse to each other; different necks are disjoint. -/
structure NeckAlg (D : ∀ n, (X n × W n) →L[ℝ] Y n) (e : ∀ n, X n →L[ℝ] E) (e' : ∀ n, Y n →L[ℝ] F) (r : ∀ n, E →L[ℝ] X n) (r' : ∀ n, F →L[ℝ] Y n) (φ : ∀ n, X n →L[ℝ] X n) (φ' : ∀ n, Y n →L[ℝ] Y n) (A : 𝒩 → E →L[ℝ] F) (Q : 𝒩 → F →L[ℝ] F) : Prop where
  idem : ∀ n y, Q n (Q n y) = Q n y
  range_Q : ∀ n y, e' n (r' n (Q n y)) = Q n y
  range_A : ∀ n v, e' n (r' n (A n v)) = A n v
  Q_A : ∀ n m, n ≠ m → ∀ v, Q n (A m v) = 0
  A_res : ∀ n v, A n (e n (r n v)) = A n v
  A_cut : ∀ n x, A n (e n (φ n x)) = A n (e n x)
  cut_A : ∀ n v, φ' n (r' n (A n v)) = r' n (A n v)
  Q_cut : ∀ n y, Q n (e' n (φ' n y)) = Q n (e' n y)
  cut_Q : ∀ n y, φ' n (r' n (Q n y)) = r' n (Q n y)
  Q_col : ∀ n w, Q n (e' n (D n (0, w))) = 0
  Q_model : ∀ n x, Q n (e' n (D n (φ n x, 0))) = Q n (e' n (D n (x, 0)))

/-- **The operators in the necks along a family of points**, for `i → l` with the lengths `R i n → ∞`: the algebraic properties hold finally; `Q_n` is uniformly bounded and tends to `0` at each point; `A_n`, read in the ends, is near the operator of the model; `Q_n T` sees only the neck up to a small term (it sees only the neck if `T` is a differential operator, and `T` may contain compact terms, for example columns of parameters). -/
structure FillNecks (T : E →L[ℝ] F) (D : ∀ n, (X n × W n) →L[ℝ] Y n) (N : ∀ n, ℝ → X n →L[ℝ] Y n) (ψ : ∀ n, ℝ → X n →L[ℝ] X n) (ψ' : ∀ n, ℝ → Y n →L[ℝ] Y n) (e : ∀ n, X n →L[ℝ] E) (e' : ∀ n, Y n →L[ℝ] F) (r : ∀ n, E →L[ℝ] X n) (r' : ∀ n, F →L[ℝ] Y n)
    {ι : Type*} (l : Filter ι) (R : ι → 𝒩 → ℝ) (A : ι → 𝒩 → E →L[ℝ] F) (Q : ι → 𝒩 → F →L[ℝ] F) : Prop where
  alg : ∀ᶠ i in l, NeckAlg D e e' r r' (fun n => ψ n (R i n)) (fun n => ψ' n (R i n)) (A i) (Q i)
  bound : ∃ C : ℝ, ∀ᶠ i in l, ∀ n, ‖Q i n‖ ≤ C
  lim : ∀ n y, Tendsto (fun i => Q i n y) l (𝓝 0)
  res : ∀ n, Tendsto (fun i => ‖(Q i n ∘L T) ∘L (ContinuousLinearMap.id ℝ E - e n ∘L r n)‖) l (𝓝 0)
  near : ∀ n, Tendsto (fun i => ‖(r' n ∘L A i n ∘L e n) - N n (R i n)‖) l (𝓝 0)

/-- `(1 + ∑_n Q_n)(T + ∑_n A_n)`. -/
def fillLim (T : E →L[ℝ] F) (A : 𝒩 → E →L[ℝ] F) (Q : 𝒩 → F →L[ℝ] F) : E →L[ℝ] F := (ContinuousLinearMap.id ℝ F + ∑ n, Q n) ∘L (T + ∑ n, A n)

theorem fillLim_apply (T : E →L[ℝ] F) (A : 𝒩 → E →L[ℝ] F) (Q : 𝒩 → F →L[ℝ] F) (v : E) : fillLim T A Q v = T v + ∑ n, A n v + ∑ n, Q n (T v + ∑ m, A m v) := by
  change (T + ∑ n, A n) v + (∑ n, Q n) ((T + ∑ n, A n) v) = _
  rw [_root_.sum_apply, _root_.add_apply, _root_.sum_apply]

/-- The changes along the path: `K_t = tQ^(D + κ_t) + κ_t`, `κ_t = (1 - t) N + t A^`, `Q^`, `A^` the operators read in the ends. -/
def pathK (D : (∀ n, (X n × W n) →L[ℝ] Y n)) (N : ∀ n, ℝ → X n →L[ℝ] Y n) (e : ∀ n, X n →L[ℝ] E) (e' : ∀ n, Y n →L[ℝ] F) (r' : ∀ n, F →L[ℝ] Y n) (R : 𝒩 → ℝ) (A : 𝒩 → E →L[ℝ] F) (Q : 𝒩 → F →L[ℝ] F) (t : ℝ) (n : 𝒩) : (X n × W n) →L[ℝ] Y n :=
  let κ : (X n × W n) →L[ℝ] Y n := ((1 - t) • N n (R n) + t • (r' n ∘L A n ∘L e n)) ∘L ContinuousLinearMap.fst ℝ (X n) (W n)
  (t • (r' n ∘L Q n ∘L e' n)) ∘L (D n + κ) + κ

theorem continuous_pathK (R : 𝒩 → ℝ) (A : 𝒩 → E →L[ℝ] F) (Q : 𝒩 → F →L[ℝ] F) : Continuous fun t : ℝ => surfC e' r (pathK D N e e' r' R A Q t) := by
  refine continuous_finset_sum _ fun n _ => continuous_const.clm_comp (Continuous.clm_comp ?_ continuous_const)
  have h1 : Continuous fun t : ℝ => ((1 - t) • N n (R n) + t • (r' n ∘L A n ∘L e n)) ∘L ContinuousLinearMap.fst ℝ (X n) (W n) := by fun_prop
  exact ((continuous_id.smul continuous_const).clm_comp (continuous_const.add h1)).add h1

theorem surfC_pathK_zero (R : 𝒩 → ℝ) (A : 𝒩 → E →L[ℝ] F) (Q : 𝒩 → F →L[ℝ] F) : surfC e' r (pathK D N e e' r' R A Q 0) = surfK e' N r R := ContinuousLinearMap.ext fun v => by
  rw [surfC_apply, surfK_apply]
  refine Finset.sum_congr rfl fun n _ => congrArg _ ?_
  simp [pathK]

/-- The operator at the end of the path differs from `(1 + ∑_n Q_n)(T + ∑_n A_n)` by `∑_n Q_n (T e_n - e'_n D_n) r_n + ∑_n Q_n T (1 - e_n r_n)`. -/
theorem NeckAlg.fillLim_sub {T : E →L[ℝ] F} {R : 𝒩 → ℝ} {φ : ∀ n, X n →L[ℝ] X n} {φ' : ∀ n, Y n →L[ℝ] Y n} {A : 𝒩 → E →L[ℝ] F} {Q : 𝒩 → F →L[ℝ] F} (h : NeckAlg D e e' r r' φ φ' A Q) :
    fillLim T A Q - (T + surfC e' r (pathK D N e e' r' R A Q 1)) = ∑ n, ((Q n ∘L (T ∘L e n - e' n ∘L D n ∘L ContinuousLinearMap.inl ℝ (X n) (W n))) ∘L r n + (Q n ∘L T) ∘L (ContinuousLinearMap.id ℝ E - e n ∘L r n)) := ContinuousLinearMap.ext fun v => by
  have e1 : ∀ n, pathK D N e e' r' R A Q 1 n (r n v, 0) = r' n (Q n (e' n (D n (r n v, 0) + r' n (A n v)))) + r' n (A n v) := fun n => by
    simp only [pathK, sub_self, zero_smul, zero_add, one_smul]
    change r' n (Q n (e' n (D n (r n v, 0) + r' n (A n (e n (r n v)))))) + r' n (A n (e n (r n v))) = _
    rw [h.A_res]
  rw [_root_.sub_apply, fillLim_apply, _root_.add_apply, surfC_apply, _root_.sum_apply]
  simp only [e1, map_add, h.range_Q, h.range_A]
  have e2 : ∀ n, Q n (T v) + Q n (∑ m, A m v) = Q n (T v) + Q n (A n v) := fun n => by
    rw [map_sum, Finset.sum_eq_single n (fun m _ hm => h.Q_A n m hm.symm v) fun h => absurd (Finset.mem_univ n) h]
  have e3 : ∀ n, ((Q n ∘L (T ∘L e n - e' n ∘L D n ∘L ContinuousLinearMap.inl ℝ (X n) (W n))) ∘L r n + (Q n ∘L T) ∘L (ContinuousLinearMap.id ℝ E - e n ∘L r n)) v = Q n (T v) - Q n (e' n (D n (r n v, 0))) := fun n => by
    change Q n (T (e n (r n v)) - e' n (D n (r n v, 0))) + Q n (T (v - e n (r n v))) = _
    simp only [map_sub]; abel
  simp only [e2, e3, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

/-! ## 3. The path -/

section Path

variable (hD : ∀ n, IsNeckModel (D n) (N n) (ψ n) (ψ' n) (η n))
variable {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} {A : ι → 𝒩 → E →L[ℝ] F} {Q : ι → 𝒩 → F →L[ℝ] F}

include hD in
/-- **The changes along the path are changes of the model**, with one bound. -/
theorem FillNecks.exists_modelChange {T : E →L[ℝ] F} (h : FillNecks T D N ψ ψ' e e' r r' l R A Q) (hR : ∀ n, Tendsto (fun i => R i n) l atTop) :
    ∃ M : ℝ, ∀ᶠ i in l, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ n, ModelChange (D n) (ψ n (R i n)) (ψ' n (R i n)) M (pathK D N e e' r' (R i) (A i) (Q i) t n) := by
  have key : ∀ n, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in l, ∀ t ∈ Set.Icc (0 : ℝ) 1, ModelChange (D n) (ψ n (R i n)) (ψ' n (R i n)) M (pathK D N e e' r' (R i) (A i) (Q i) t n) := fun n => by
    obtain ⟨M₀, -, hM₀⟩ := (hD n).modelChange
    obtain ⟨m, -, hm⟩ := (hD n).bound
    obtain ⟨C, hC⟩ := h.bound
    let D₀ : (X n × W n) ≃L[ℝ] Y n := ContinuousLinearEquiv.ofBijective (D n) (LinearMap.ker_eq_bot.2 (hD n).bijective.1) (LinearMap.range_eq_top.2 (hD n).bijective.2)
    obtain ⟨ε, hε, M₁, hM₁, H⟩ := ModelChange.exists_of_near_change (D := D n) (Q := (D₀.symm : Y n →L[ℝ] X n × W n)) (fun v => D₀.symm_apply_apply v) (fun f => D₀.apply_symm_apply f) m M₀
    set q := ‖r' n‖ * |C| * ‖e' n‖ with hq
    have q0 : 0 ≤ q := by positivity
    refine ⟨q * (‖D n‖ + M₁) + 2 * M₁ + M₁ * q + q, by positivity, ?_⟩
    filter_upwards [h.alg, hC, (hR n).eventually_ge_atTop 4, (h.near n).eventually_le_const hε] with i a b c d t ht
    have k1 : ModelChange (D n) (ψ n (R i n)) (ψ' n (R i n)) M₁ (((1 - t) • N n (R i n) + t • (r' n ∘L A i n ∘L e n)) ∘L ContinuousLinearMap.fst ℝ (X n) (W n)) := by
      refine H (hm _ c).2.2.1 (hM₀ _ c) (fun v => ?_) (fun v => ?_) ?_
      · change (1 - t) • N n (R i n) (ψ n (R i n) v.1) + t • r' n (A i n (e n (ψ n (R i n) v.1))) = (1 - t) • N n (R i n) v.1 + t • r' n (A i n (e n v.1))
        rw [(hD n).right, a.A_cut]
      · change ψ' n (R i n) ((1 - t) • N n (R i n) v.1 + t • r' n (A i n (e n v.1))) = (1 - t) • N n (R i n) v.1 + t • r' n (A i n (e n v.1))
        rw [map_add, map_smul, map_smul, (hD n).left, a.cut_A]
      · rw [← ContinuousLinearMap.sub_comp]
        have e1 : (1 - t) • N n (R i n) + t • (r' n ∘L A i n ∘L e n) - N n (R i n) = t • ((r' n ∘L A i n ∘L e n) - N n (R i n)) := by module
        rw [e1]
        refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ _ _))).trans ?_
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans d
    have nQ : ‖r' n ∘L Q i n ∘L e' n‖ ≤ q := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [hq, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ((b n).trans (le_abs_self C)) (norm_nonneg _))) (norm_nonneg _)
    have idem : ∀ y, r' n (Q i n (e' n (r' n (Q i n (e' n y))))) = r' n (Q i n (e' n y)) := fun y => by rw [a.range_Q, a.idem]
    have t0 : 0 < 1 + t := by linarith [ht.1]
    refine k1.values (A := t • (r' n ∘L Q i n ∘L e' n)) (A' := (-(t / (1 + t))) • (r' n ∘L Q i n ∘L e' n)) (fun y => ?_) (fun y => ?_) (fun w => ?_) (fun x => ?_) (fun y => ?_) (fun y => ?_) le_rfl ?_ ?_
    · change t • r' n (Q i n (e' n y)) + (-(t / (1 + t))) • r' n (Q i n (e' n y)) + t • r' n (Q i n (e' n ((-(t / (1 + t))) • r' n (Q i n (e' n y))))) = 0
      simp only [map_smul]
      rw [idem, smul_smul, ← add_smul, ← add_smul]
      convert zero_smul ℝ _ using 2
      field_simp; ring
    · change t • r' n (Q i n (e' n y)) + (-(t / (1 + t))) • r' n (Q i n (e' n y)) + (-(t / (1 + t))) • r' n (Q i n (e' n (t • r' n (Q i n (e' n y))))) = 0
      simp only [map_smul]
      rw [idem, smul_smul, ← add_smul, ← add_smul]
      convert zero_smul ℝ _ using 2
      field_simp; ring
    · change t • r' n (Q i n (e' n (D n (0, w)))) = 0
      rw [a.Q_col, map_zero, smul_zero]
    · change t • r' n (Q i n (e' n (D n (ψ n (R i n) x, 0)))) = t • r' n (Q i n (e' n (D n (x, 0))))
      rw [a.Q_model]
    · change ψ' n (R i n) (t • r' n (Q i n (e' n y))) = t • r' n (Q i n (e' n y))
      rw [map_smul, a.cut_Q]
    · change t • r' n (Q i n (e' n (ψ' n (R i n) y))) = t • r' n (Q i n (e' n y))
      rw [a.Q_cut]
    · rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans nQ
    · rw [norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg ht.1 t0.le)]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one t0).2 (by linarith))).trans nQ
  choose M hM0 hM using key
  exact ⟨∑ n, M n, (eventually_all.2 hM).mono fun i hi t ht n => (hi n t ht).mono (Finset.single_le_sum (fun i _ => hM0 i) (Finset.mem_univ n))⟩

/-- **The end of the path is near `(1 + ∑_n Q_n)(T + ∑_n A_n)`**, because `T e_n - e'_n D_n` is compact. -/
theorem FillNecks.tendsto_end {T : E →L[ℝ] F} (h : FillNecks T D N ψ ψ' e e' r r' l R A Q) (hE : SurfaceEnds T D ψ e e' r) :
    Tendsto (fun i => ‖fillLim T (A i) (Q i) - (T + surfC e' r (pathK D N e e' r' (R i) (A i) (Q i) 1))‖) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := h.bound
  have t : Tendsto (fun i => ∑ n, (‖Q i n ∘L (T ∘L e n - e' n ∘L D n ∘L ContinuousLinearMap.inl ℝ (X n) (W n))‖ * ‖r n‖ + ‖(Q i n ∘L T) ∘L (ContinuousLinearMap.id ℝ E - e n ∘L r n)‖)) l (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun n _ => ((tendsto_comp_compact_left (hC.mono fun i hi => hi n) (h.lim n) (hE.ext n)).mul_const ‖r n‖).add (h.res n)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t
  filter_upwards [h.alg] with i a
  rw [a.fillLim_sub]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => (norm_add_le _ _).trans (add_le_add_left (ContinuousLinearMap.opNorm_comp_le _ _) _))

include hD in
/-- **The path** from the operator with the necks of the model to an operator `S₁` near `(1 + ∑_n Q_n)(T + ∑_n A_n)`, through changes in the necks with one bound `M` and a remainder which is as small as one likes. -/
theorem FillNecks.exists_path {T : FredholmOp E F} (h : FillNecks T.1 D N ψ ψ' e e' r r' l R A Q) (hR : ∀ n, Tendsto (fun i => R i n) l atTop) (hE : SurfaceEnds T.1 D ψ e e' r) {S₁ : ι → E →L[ℝ] F} (hS : Tendsto (fun i => ‖S₁ i - fillLim T.1 (A i) (Q i)‖) l (𝓝 0)) :
    ∃ M : ℝ, ∀ ρ > 0, ∀ᶠ i in l, ∃ S : I → E →L[ℝ] F, Continuous S ∧ S 0 = (surfOp T (fun n => (hD n).isCompact) e' r (R i)).1 ∧ S 1 = S₁ i ∧
      ∀ t, ∃ K : ∀ n, (X n × W n) →L[ℝ] Y n, (∀ n, ModelChange (D n) (ψ n (R i n)) (ψ' n (R i n)) M (K n)) ∧ ‖S t - (T.1 + surfC e' r K)‖ < ρ := by
  obtain ⟨M, hM⟩ := h.exists_modelChange hD hR
  refine ⟨M, fun ρ hρ => ?_⟩
  have t1 := hS.add (h.tendsto_end hE)
  rw [add_zero] at t1
  filter_upwards [hM, t1.eventually_lt_const hρ] with i h1 h2
  set K := pathK D N e e' r' (R i) (A i) (Q i)
  set Z := S₁ i - (T.1 + surfC e' r (K 1)) with hZ
  have nZ : ‖Z‖ < ρ := by
    have e1 : Z = (S₁ i - fillLim T.1 (A i) (Q i)) + (fillLim T.1 (A i) (Q i) - (T.1 + surfC e' r (K 1))) := by rw [hZ]; abel
    rw [e1]; exact (norm_add_le _ _).trans_lt h2
  refine ⟨fun t => T.1 + surfC e' r (K t) + (t : ℝ) • Z, ?_, ?_, ?_, fun t => ⟨K t, h1 t t.2, ?_⟩⟩
  · exact (continuous_const.add ((continuous_pathK (R i) (A i) (Q i)).comp continuous_subtype_val)).add (continuous_subtype_val.smul continuous_const)
  · change T.1 + surfC e' r (K 0) + (0 : ℝ) • Z = T.1 + surfK e' N r (R i)
    rw [zero_smul, add_zero, surfC_pathK_zero]
  · change T.1 + surfC e' r (K 1) + (1 : ℝ) • Z = S₁ i
    rw [one_smul, hZ]; abel
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt nZ

include hD in
/-- **The transport of orientations to an operator near `(1 + ∑_n Q_n)(T + ∑_n A_n)`**, for example to the linearization of the filled section at a point near a building. For long necks the operator `S₁` is Fredholm; there is a path `S` of Fredholm operators to it from the operator with the necks of the model, and for all data `d`
of a filler for `S₁` the orientation `o` of `T`, continued along the path, is read by the total gluing maps as `o' ⊕ (1 ⊗ 1*)`. -/
theorem ends_fill_near (hψ : ∀ n (g : Y n →L[ℝ] ℝ), Tendsto (fun R => ‖g ∘L ψ' n R‖) atTop (𝓝 0)) {T : FredholmOp E F} (h : FillNecks T.1 D N ψ ψ' e e' r r' l R A Q) (hR : ∀ n, Tendsto (fun i => R i n) l atTop) (hE : SurfaceEnds T.1 D ψ e e' r)
    {S₁ : ι → E →L[ℝ] F} (hS : Tendsto (fun i => ‖S₁ i - fillLim T.1 (A i) (Q i)‖) l (𝓝 0)) {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
    (𝒮 : Stab E F A₀ B₀) (h𝒮 : 𝒮.Good T) :
    ∀ᶠ i in l, ∃ (S : I → E →L[ℝ] F) (_ : Continuous S) (_ : S 0 = (surfOp T (fun n => (hD n).isCompact) e' r (R i)).1) (_ : S 1 = S₁ i) (hF : ∀ t, (S t).IsFredholm), ∀ d : FillData (S 1), ∃ (κ : Cpt T ⟨S 0, hF 0⟩) (h' : 𝒮.Good ⟨S 1, hF 1⟩), ∀ o : Or T,
      ∃ ω : ∀ t, Or (⟨S t, hF t⟩ : FredholmOp E F), IsOrn (fun t => (⟨S t, hF t⟩ : FredholmOp E F)) ω ∧ ω 0 = tr κ o ∧ ω 1 = Stab.move h𝒮 h' o ∧
        conjOr d.totA d.totG (d.tot_intertwines (hF 1)) (Stab.move h𝒮 h' o) = sumRay (d.orn (hF 1) (ω 1)) (unitOr d.isIso_isoOp) := by
  obtain ⟨M, hM⟩ := h.exists_path hD hR hE hS
  obtain ⟨ρ, hρ, H⟩ := ends_fill_transport_clm hD hψ T hE hR 𝒮 h𝒮 M
  filter_upwards [hM ρ hρ, H] with i ⟨S, s1, s2, s3, s4⟩ h2
  obtain ⟨hF, h3⟩ := h2 S s1 s2 s4
  exact ⟨S, s1, s2, s3, hF, h3⟩

end Path

end SFT.Orientation
