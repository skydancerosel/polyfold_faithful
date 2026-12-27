import SFT.Orientation.BuildingPath

/-!
# The path to the linearization of a section minus an sc⁺-section

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.3 (the linearizations of `f` at a smooth point are those of `f - s` for local sc⁺-sections `s`); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

Along points `v_i → 0` the linearizations `K_i` of sc⁺-sections converge at each vector, and they map the unit ball into one compact set. In general they do not converge in the norm. The results on the operators near `(1 + ∑ Q_n)(T + ∑ A_n)` hold for `S_i - K_i` too.

* `CollCpt`: the operators `κ_i` map the unit ball finally into one compact set.
* `tendsto_comp_collCpt`: `‖c_i κ_i‖ → 0`, if the `c_i` are bounded and tend to `0` at each point.
* `Stab.exists_bound`: a bound for the inverse of the stabilized operators in a ball.
* **`Stab.eventually_bijective_sub`**: one stabilization is good for all `A_i - t C_i`, `0 ≤ t ≤ 1`, if the `C_i` are collectively compact and tend to `0` at each point.
* `GoodPath.append`: a path is continued by a path on which the stabilization is good.
* **`ends_fill_near_sub`**: the path to `S_i - K_i`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module

noncomputable section

namespace SFT.Orientation

open Polyfold SFT.Fredholm

/-! ## 1. Collectively compact operators -/

section Coll

variable {X Y Z ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {l : Filter ι}

/-- **Collectively compact**: finally all `κ_i` map the unit ball into one compact set. -/
def CollCpt (κ : ι → X →L[ℝ] Y) (l : Filter ι) : Prop := ∃ 𝒦 : Set Y, IsCompact 𝒦 ∧ ∀ᶠ i in l, ∀ x, ‖x‖ ≤ 1 → κ i x ∈ 𝒦

/-- A compact operator, as a constant family. -/
theorem collCpt_const {L : X →L[ℝ] Y} (hL : IsCompactOperator L) : CollCpt (fun _ : ι => L) l := by
  obtain ⟨Q, hQ, hQ'⟩ := hL.image_closedBall_subset_compact 1
  exact ⟨Q, hQ, Eventually.of_forall fun _ x hx => hQ' ⟨x, by simpa using hx, rfl⟩⟩

theorem CollCpt.sub {κ κ' : ι → X →L[ℝ] Y} (h : CollCpt κ l) (h' : CollCpt κ' l) : CollCpt (fun i => κ i - κ' i) l := by
  obtain ⟨Q, hQ, h1⟩ := h
  obtain ⟨Q', hQ', h2⟩ := h'
  refine ⟨(fun p : Y × Y => p.1 - p.2) '' (Q ×ˢ Q'), (hQ.prod hQ').image (continuous_fst.sub continuous_snd), ?_⟩
  filter_upwards [h1, h2] with i a b x hx using ⟨(κ i x, κ' i x), ⟨a x hx, b x hx⟩, rfl⟩

theorem CollCpt.bound {κ : ι → X →L[ℝ] Y} (h : CollCpt κ l) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in l, ‖κ i‖ ≤ M := by
  obtain ⟨Q, hQ, h1⟩ := h
  obtain ⟨M, hM⟩ := hQ.isBounded.exists_norm_le
  refine ⟨max M 0, le_max_right _ _, h1.mono fun i hi => ContinuousLinearMap.opNorm_le_of_unit_norm (le_max_right _ _) fun x hx => (hM _ (hi x hx.le)).trans (le_max_left _ _)⟩

theorem CollCpt.isCompact {κ : ι → X →L[ℝ] Y} (h : CollCpt κ l) : ∀ᶠ i in l, IsCompactOperator (κ i) := by
  obtain ⟨Q, hQ, h1⟩ := h
  exact h1.mono fun i hi => (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).2 ⟨closedBall 0 1, closedBall_mem_nhds _ one_pos, Q, hQ, by rintro _ ⟨x, hx, rfl⟩; exact hi x (by simpa using hx)⟩

/-- **Convergence at each point becomes convergence in the norm** after composition with collectively compact operators. -/
theorem tendsto_comp_collCpt {c : ι → Y →L[ℝ] Z} {C : ℝ} (hb : ∀ᶠ i in l, ‖c i‖ ≤ C) (hc : ∀ y, Tendsto (fun i => c i y) l (𝓝 0)) {κ : ι → X →L[ℝ] Y} (hκ : CollCpt κ l) : Tendsto (fun i => ‖c i ∘L κ i‖) l (𝓝 0) := by
  obtain ⟨Q, hQ, hQ'⟩ := hκ
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < ε / (4 * (|C| + 1)) := by positivity
  obtain ⟨t, -, ht, hcov⟩ := hQ.finite_cover_balls hη
  have h1 : ∀ᶠ i in l, ∀ y ∈ t, ‖c i y‖ < ε / 4 := (ht.eventually_all).2 fun y _ => by
    have := (hc y).norm
    rw [norm_zero] at this
    exact this.eventually_lt_const (by positivity)
  filter_upwards [hb, h1, hQ'] with i hi h2 h4
  rw [dist_zero_right, norm_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity : 0 ≤ ε / 2) fun x hx => ?_) (half_lt_self hε)
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov (h4 x hx.le))
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  have e : (c i ∘L κ i) x = c i (κ i x - y) + c i y := by rw [← map_add, sub_add_cancel]; rfl
  have h3 : ‖c i (κ i x - y)‖ ≤ ε / 4 := by
    refine ((c i).le_opNorm _).trans ((mul_le_mul (hi.trans ((le_abs_self C).trans (by linarith : |C| ≤ |C| + 1))) hxy.le (norm_nonneg _) (by positivity)).trans (le_of_eq ?_))
    field_simp
  rw [e]
  exact (norm_add_le _ _).trans (by linarith [(h2 y hy).le])

end Coll

/-! ## 2. One stabilization for collectively compact changes -/

section St

variable {E F C K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- **A bound for the inverse.** Let `𝒮` be good at one operator. If it stabilizes all operators at a distance less than `ρ` from `A`, and `‖A‖ ≤ M`, then `‖x‖ ≤ c ‖A^♯ x‖` with `c` depending on `𝒮`, `ρ`, `M` only. -/
theorem Stab.exists_bound {𝒮 : Stab E F C K} {T : FredholmOp E F} (h : 𝒮.Good T) {ρ : ℝ} (hρ : 0 < ρ) (M : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ A : E →L[ℝ] F, ‖A‖ ≤ M → (∀ S : E →L[ℝ] F, ‖S - A‖ < ρ → Function.Injective (𝒮.opL S)) → ∀ x, ‖x‖ ≤ c * ‖𝒮.opL A x‖ := by
  have hG : ∀ v, isoInv h (𝒮.opL T.1 v) = v := isoInv_left h
  have hG' : ∀ w, 𝒮.opL T.1 (isoInv h w) = w := isoInv_right h
  set G := isoInv h
  set g := ‖G‖
  have g0 : 0 ≤ g := norm_nonneg _
  set M' := max M 0
  have M0 : 0 ≤ M' := le_max_right _ _
  set b := 1 + (M' + ‖𝒮.c‖) * g with hb
  have b0 : 0 ≤ b := by positivity
  set c := g + b / ρ + g * (b + M' * (b / ρ)) with hc
  refine ⟨c, by positivity, fun A hA hS x => ?_⟩
  replace hA : ‖A‖ ≤ M' := hA.trans (le_max_left _ _)
  set y := 𝒮.opL A x with hy
  set z := G (0, y.2) with hz
  have nz : ‖z‖ ≤ g * ‖y‖ := (G.le_opNorm _).trans (mul_le_mul_of_nonneg_left (by rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]; exact norm_snd_le y) g0)
  have hz2 : 𝒮.π z.1 = y.2 := congrArg Prod.snd (hG' (0, y.2))
  have nz1 : ‖z.1‖ ≤ g * ‖y‖ := (norm_fst_le z).trans nz
  have nz2 : ‖z.2‖ ≤ g * ‖y‖ := (norm_snd_le z).trans nz
  set x' := x - z with hx'
  have p0 : 𝒮.π x'.1 = 0 := by
    change 𝒮.π (x.1 - z.1) = 0
    rw [map_sub, hz2]; exact sub_self _
  set u := A x'.1 + 𝒮.c x'.2 with hu
  have nu : ‖u‖ ≤ b * ‖y‖ := by
    have e1 : u = y.1 - (A z.1 + 𝒮.c z.2) := by
      change A (x.1 - z.1) + 𝒮.c (x.2 - z.2) = (A x.1 + 𝒮.c x.2) - _
      rw [map_sub, map_sub]; abel
    have e2 : ‖A z.1 + 𝒮.c z.2‖ ≤ (M' + ‖𝒮.c‖) * g * ‖y‖ := by
      refine (norm_add_le _ _).trans ?_
      have a1 := (A.le_opNorm z.1).trans (mul_le_mul hA nz1 (norm_nonneg _) M0)
      have a2 := (𝒮.c.le_opNorm z.2).trans (mul_le_mul_of_nonneg_left nz2 (norm_nonneg _))
      linarith
    rw [e1, hb]
    have := (norm_sub_le y.1 (A z.1 + 𝒮.c z.2)).trans (add_le_add (norm_fst_le y) e2)
    linarith
  have n1 : ‖x'.1‖ ≤ b / ρ * ‖y‖ := by
    by_contra hcon
    push Not at hcon
    have hpos : 0 < ‖x'.1‖ := lt_of_le_of_lt (by positivity) hcon
    have hne : x'.1 ≠ 0 := norm_pos_iff.1 hpos
    obtain ⟨φ, φ1, φ2⟩ := exists_dual_vector ℝ x'.1 hpos.ne'
    replace φ2 : φ x'.1 = ‖x'.1‖ := φ2
    have hlt : ‖u‖ < ρ * ‖x'.1‖ := by
      refine nu.trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ hρ] at hcon
      linarith
    set S : E →L[ℝ] F := A - (‖x'.1‖⁻¹ • φ).smulRight u with hSd
    have h1 : ‖S - A‖ < ρ := by
      rw [hSd, sub_sub_cancel_left, norm_neg, ContinuousLinearMap.norm_smulRight_apply, norm_smul, φ1, mul_one, norm_inv, norm_norm, inv_mul_lt_iff₀ hpos, mul_comm]
      exact hlt
    have h2 : 𝒮.opL S x' = 0 := by
      refine Prod.ext ?_ p0
      change (A x'.1 - (‖x'.1‖⁻¹ * φ x'.1) • u) + 𝒮.c x'.2 = 0
      rw [φ2, inv_mul_cancel₀ hpos.ne', one_smul, hu]; abel
    have h3 := hS S h1 (h2.trans (map_zero _).symm)
    exact hne (congrArg Prod.fst h3)
  have n2 : ‖x'.2‖ ≤ g * (b + M' * (b / ρ)) * ‖y‖ := by
    have e1 : G (𝒮.c x'.2, 0) = (0, x'.2) := by
      rw [← hG (0, x'.2), Stab.opL_apply, map_zero, map_zero, zero_add]
    have e2 : ‖x'.2‖ ≤ g * ‖𝒮.c x'.2‖ := by
      have := G.le_opNorm (𝒮.c x'.2, 0)
      rwa [e1, Prod.norm_mk, Prod.norm_mk, norm_zero, norm_zero, max_eq_right (norm_nonneg _), max_eq_left (norm_nonneg _)] at this
    have e3 : ‖𝒮.c x'.2‖ ≤ (b + M' * (b / ρ)) * ‖y‖ := by
      have a1 : 𝒮.c x'.2 = u - A x'.1 := by rw [hu]; abel
      have a2 := (A.le_opNorm x'.1).trans (mul_le_mul hA n1 (norm_nonneg _) M0)
      rw [a1]
      have := (norm_sub_le u (A x'.1)).trans (add_le_add nu a2)
      linarith
    have := e2.trans (mul_le_mul_of_nonneg_left e3 g0)
    linarith
  have n3 : ‖x'‖ ≤ (b / ρ + g * (b + M' * (b / ρ))) * ‖y‖ := by
    refine max_le (n1.trans ?_) (n2.trans ?_)
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (norm_nonneg _)
  have e : x = z + x' := by rw [hx']; abel
  calc ‖x‖ = ‖z + x'‖ := by rw [← e]
    _ ≤ g * ‖y‖ + (b / ρ + g * (b + M' * (b / ρ))) * ‖y‖ := (norm_add_le _ _).trans (add_le_add nz n3)
    _ = c * ‖y‖ := by rw [hc]; ring

/-- **One stabilization for collectively compact changes.** Let `A_i → T` at each vector, `𝒮` good at `T` and at all operators at a distance less than `ρ` from `A_i`. If the `C_i` are collectively compact and tend to `0` at each vector, then finally `𝒮` stabilizes `A_i - t C_i` for all `0 ≤ t ≤ 1`. -/
theorem Stab.eventually_bijective_sub {𝒮 : Stab E F C K} {T : FredholmOp E F} (h : 𝒮.Good T) {ρ M : ℝ} (hρ : 0 < ρ) {ι : Type*} {l : Filter ι} {A κ : ι → E →L[ℝ] F} (hM : ∀ᶠ i in l, ‖A i‖ ≤ M) (hS : ∀ᶠ i in l, ∀ S : E →L[ℝ] F, ‖S - A i‖ < ρ → Function.Bijective (𝒮.opL S))
    (hA : ∀ x, Tendsto (fun i => A i x) l (𝓝 (T.1 x))) (hκ : CollCpt κ l) (h0 : ∀ x, Tendsto (fun i => κ i x) l (𝓝 0)) : ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective (𝒮.opL (A i - t • κ i)) := by
  classical
  obtain ⟨c, c0, hc⟩ := Stab.exists_bound h hρ M
  -- the inverses
  have hinv : ∀ i, ∃ G : F × K →L[ℝ] E × C, Function.Bijective (𝒮.opL (A i)) → (∀ v, G (𝒮.opL (A i) v) = v) ∧ ∀ w, 𝒮.opL (A i) (G w) = w := fun i => by
    by_cases hb : Function.Bijective (𝒮.opL (A i))
    · let e := ContinuousLinearEquiv.ofBijective (𝒮.opL (A i)) (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2)
      exact ⟨(e.symm : F × K →L[ℝ] E × C), fun _ => ⟨fun v => e.symm_apply_apply v, fun w => e.apply_symm_apply w⟩⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose G hG using hinv
  have hgood : ∀ᶠ i in l, (∀ v, G i (𝒮.opL (A i) v) = v) ∧ (∀ w, 𝒮.opL (A i) (G i w) = w) ∧ ‖G i‖ ≤ c := by
    filter_upwards [hM, hS] with i a b
    obtain ⟨g1, g2⟩ := hG i (b _ (by rwa [sub_self, norm_zero]))
    refine ⟨g1, g2, ContinuousLinearMap.opNorm_le_bound _ c0 fun w => ?_⟩
    have := hc _ a (fun S hS => (b S hS).1) (G i w)
    rwa [g2] at this
  -- the inverses converge at each vector
  have hG0 : ∀ w, Tendsto (fun i => G i w) l (𝓝 (isoInv h w)) := fun w => by
    have t1 : Tendsto (fun i => 𝒮.opL (A i) (isoInv h w)) l (𝓝 w) := by
      have a1 : Tendsto (fun i => (A i (isoInv h w).1 + 𝒮.c (isoInv h w).2, 𝒮.π (isoInv h w).1)) l (𝓝 (T.1 (isoInv h w).1 + 𝒮.c (isoInv h w).2, 𝒮.π (isoInv h w).1)) := ((hA _).add tendsto_const_nhds).prodMk_nhds tendsto_const_nhds
      have a2 : (T.1 (isoInv h w).1 + 𝒮.c (isoInv h w).2, 𝒮.π (isoInv h w).1) = w := isoInv_right h w
      rwa [a2] at a1
    rw [tendsto_iff_norm_sub_tendsto_zero] at t1 ⊢
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by simpa using t1.const_mul c)
    filter_upwards [hgood] with i ⟨g1, g2, g3⟩
    have e : G i w - isoInv h w = G i (w - 𝒮.opL (A i) (isoInv h w)) := by rw [map_sub, g1]
    rw [e, norm_sub_rev _ w]
    exact ((G i).le_opNorm _).trans (mul_le_mul_of_nonneg_right g3 (norm_nonneg _))
  -- the operators `B_i = C_i G_i`
  obtain ⟨Mκ, m0, hMκ⟩ := hκ.bound
  let B : ι → F × K →L[ℝ] F × K := fun i => (ContinuousLinearMap.inl ℝ F K ∘L κ i ∘L ContinuousLinearMap.fst ℝ E C) ∘L G i
  have B1 : ∀ᶠ i in l, ‖B i‖ ≤ Mκ * c := by
    filter_upwards [hMκ, hgood] with i a ⟨_, _, g3⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    change ‖(κ i (G i w).1, (0 : K))‖ ≤ _
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), mul_assoc]
    exact ((κ i).le_opNorm _).trans (mul_le_mul a ((norm_fst_le _).trans (((G i).le_opNorm _).trans (mul_le_mul_of_nonneg_right g3 (norm_nonneg _)))) (norm_nonneg _) m0)
  have B2 : ∀ w, Tendsto (fun i => B i w) l (𝓝 0) := fun w => by
    have t1 : Tendsto (fun i => κ i (G i w).1) l (𝓝 0) := by
      have t2 : Tendsto (fun i => κ i ((G i w).1 - (isoInv h w).1)) l (𝓝 0) := by
        have a1 : Tendsto (fun i => ‖(G i w).1 - (isoInv h w).1‖) l (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 ((continuous_fst.tendsto _).comp (hG0 w))
        refine squeeze_zero_norm' ?_ (by simpa using a1.const_mul Mκ)
        filter_upwards [hMκ] with i a using ((κ i).le_opNorm _).trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))
      have t3 := t2.add (h0 (isoInv h w).1)
      rw [add_zero] at t3
      exact t3.congr fun i => by rw [← map_add, sub_add_cancel]
    exact t1.prodMk_nhds tendsto_const_nhds
  have B3 : CollCpt B l := by
    obtain ⟨Q, hQ, hQ'⟩ := hκ
    refine ⟨(fun p : ℝ × F => (p.1 • p.2, (0 : K))) '' (Icc 0 (c + 1) ×ˢ Q), (isCompact_Icc.prod hQ).image (by fun_prop), ?_⟩
    filter_upwards [hQ', hgood] with i a ⟨_, _, g3⟩ w hw
    have c1 : 0 < c + 1 := by linarith
    refine ⟨(c + 1, κ i ((c + 1)⁻¹ • (G i w).1)), ⟨⟨c1.le, le_rfl⟩, a _ ?_⟩, Prod.ext ?_ rfl⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg c1.le, inv_mul_le_iff₀ c1, mul_one]
      exact (norm_fst_le _).trans (((G i).le_opNorm w).trans ((mul_le_mul g3 hw (norm_nonneg _) c0).trans (by linarith)))
    · change (c + 1) • κ i ((c + 1)⁻¹ • (G i w).1) = κ i (G i w).1
      rw [map_smul, smul_inv_smul₀ c1.ne']
  have B4 := tendsto_comp_collCpt B1 B2 B3
  filter_upwards [hgood, B4.eventually_lt_const one_pos, hM, hS] with i ⟨g1, g2, _⟩ hlt a b t ht
  have hbi := b (A i) (by rwa [sub_self, norm_zero])
  -- `1 - (tB)²` is invertible
  have n1 : ‖(t • B i) * (t • B i)‖ < 1 := by
    have : (t • B i) * (t • B i) = (t * t) • (B i ∘L B i) := by rw [smul_mul_smul_comm]; rfl
    rw [this, norm_smul, Real.norm_of_nonneg (mul_nonneg ht.1 ht.1)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ ht.2 ht.1 ht.2)).trans_lt hlt
  have u2 : IsUnit (1 - t • B i) := by
    generalize t • B i = P at n1 ⊢
    have u1 : IsUnit (1 - P * P) := isUnit_one_sub_of_norm_lt_one n1
    have cm : Commute (1 - P) (1 + P) := by
      change (1 - P) * (1 + P) = (1 + P) * (1 - P); noncomm_ring
    refine (cm.isUnit_mul_iff.1 ?_).1
    have : (1 - P) * (1 + P) = 1 - P * P := by noncomm_ring
    rwa [this]
  have bj : Function.Bijective (1 - t • B i : F × K →L[ℝ] F × K) := by
    obtain ⟨u, hu⟩ := u2
    rw [← hu]
    exact (ContinuousLinearEquiv.unitsEquiv ℝ (F × K) u).bijective
  have e : ∀ v, 𝒮.opL (A i - t • κ i) v = (1 - t • B i : F × K →L[ℝ] F × K) (𝒮.opL (A i) v) := fun v => by
    change _ = 𝒮.opL (A i) v - t • (κ i (G i (𝒮.opL (A i) v)).1, (0 : K))
    rw [g1]
    refine Prod.ext ?_ ?_
    · change (A i v.1 - t • κ i v.1) + 𝒮.c v.2 = (A i v.1 + 𝒮.c v.2) - t • κ i v.1; abel
    · change 𝒮.π v.1 = 𝒮.π v.1 - t • (0 : K); rw [smul_zero, sub_zero]
  have : ⇑(𝒮.opL (A i - t • κ i)) = (1 - t • B i : F × K →L[ℝ] F × K) ∘ 𝒮.opL (A i) := funext e
  rw [this]; exact bj.comp hbi

/-- The data of a filler which fills nothing: `p = 1`, `q = 1`. -/
def FillData.triv (L : E →L[ℝ] F) : FillData L where
  p := ContinuousLinearMap.id ℝ E
  q := ContinuousLinearMap.id ℝ F
  idem_p _ := rfl
  idem_q _ := rfl
  maps _ := rfl
  Φ := ContinuousLinearEquiv.equivOfInverse 0 0 (fun v => Subtype.ext (show (0 : E) = v from (show (v : E) = 0 from v.2).symm)) (fun v => Subtype.ext (show (0 : F) = v from (show (v : F) = 0 from v.2).symm))
  Φ_eq v := (sub_self (L v)).symm

/-- **A path is continued** by a path on which the stabilization is good. -/
theorem GoodPath.append {T : FredholmOp E F} {T₀ T₁ : E →L[ℝ] F} {𝒮 : Stab E F C K} {h𝒮 : 𝒮.Good T} (h : GoodPath T T₀ T₁ 𝒮 h𝒮) (S' : unitInterval → E →L[ℝ] F) (hc : Continuous S') (h0 : S' 0 = T₁) (hb : ∀ t, Function.Bijective (𝒮.opL (S' t))) : GoodPath T T₀ (S' 1) 𝒮 h𝒮 := by
  obtain ⟨S, hS, rfl, rfl, hF, h1⟩ := h
  let P : Path (S 0) (S 1) := ⟨⟨S, hS⟩, rfl, rfl⟩
  let P' : Path (S 1) (S' 1) := ⟨⟨S', hc⟩, h0, rfl⟩
  have hF' : ∀ t, (S' t).IsFredholm := fun t => Stab.isFredholm_of_bijective (hb t)
  have hF2 : ∀ t, ((P.trans P') t).IsFredholm := fun t => by
    have : (P.trans P') t ∈ range (P.trans P') := ⟨t, rfl⟩
    rw [Path.trans_range] at this
    rcases this with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [← hs]; exact hF s
    · rw [← hs]; exact hF' s
  let R : C(unitInterval, FredholmOp E F) := ⟨fun t => ⟨(P.trans P') t, hF2 t⟩, (P.trans P').continuous.subtype_mk _⟩
  have r0 : R 0 = ⟨S 0, hF 0⟩ := Subtype.ext (P.trans P').source
  have r1 : R 1 = ⟨S' 1, hF' 1⟩ := Subtype.ext (P.trans P').target
  -- the two halves
  let a : unitInterval → unitInterval := fun t => ⟨t / 2, by have := t.2.1; have := t.2.2; constructor <;> linarith⟩
  let b : unitInterval → unitInterval := fun t => ⟨(1 + t) / 2, by have := t.2.1; have := t.2.2; constructor <;> linarith⟩
  have ca : Continuous a := by fun_prop
  have cb : Continuous b := by fun_prop
  have ea : ∀ t, R (a t) = ⟨S t, hF t⟩ := fun t => Subtype.ext (by
    change (P.trans P') (a t) = P t
    have h2 : (a t : ℝ) ≤ 1 / 2 := by change (t : ℝ) / 2 ≤ 1 / 2; linarith [t.2.2]
    rw [Path.trans_apply, dif_pos h2]
    exact congrArg P (Subtype.ext (by change 2 * ((t : ℝ) / 2) = t; ring)))
  have eb : ∀ t, R (b t) = ⟨S' t, hF' t⟩ := fun t => Subtype.ext (by
    change (P.trans P') (b t) = P' t
    by_cases h2 : (b t : ℝ) ≤ 1 / 2
    · have h3 : (t : ℝ) = 0 := le_antisymm (by have : (1 + (t : ℝ)) / 2 ≤ 1 / 2 := h2; linarith) t.2.1
      have h4 : t = 0 := Subtype.ext h3
      have h5 : P' t = S 1 := by rw [h4]; exact P'.source
      rw [h5, Path.trans_apply, dif_pos h2]
      refine (congrArg P (Subtype.ext ?_)).trans P.target
      change 2 * ((1 + (t : ℝ)) / 2) = 1
      rw [h3]; ring
    · rw [Path.trans_apply, dif_neg h2]
      exact congrArg P' (Subtype.ext (by change 2 * ((1 + (t : ℝ)) / 2) - 1 = t; ring)))
  have a0 : a 0 = 0 := Subtype.ext (by change ((0 : unitInterval) : ℝ) / 2 = 0; simp)
  have a1 : a 1 = b 0 := Subtype.ext (by change ((1 : unitInterval) : ℝ) / 2 = (1 + ((0 : unitInterval) : ℝ)) / 2; simp)
  have b1 : b 1 = 1 := Subtype.ext (by change (1 + ((1 : unitInterval) : ℝ)) / 2 = 1; rw [Set.Icc.coe_one]; norm_num)
  obtain ⟨κ, h', h2⟩ := h1 (FillData.triv _)
  have gR : ∀ t, 𝒮.Good (R (b t)) := fun t => by rw [eb]; exact hb t
  have gE : 𝒮.Good (R 1) := by rw [r1]; exact hb 1
  have κ' : Cpt T (R 0) := by rw [r0]; exact κ
  refine ⟨fun t => (P.trans P') t, (P.trans P').continuous, (P.trans P').source, (P.trans P').target, hF2, fun d => ⟨κ', gE, fun o => ?_⟩⟩
  obtain ⟨w, w1, w2, w3, -⟩ := h2 o
  obtain ⟨W, W1, W2⟩ := exists_isOrn R (0 : unitInterval) (tr κ' o)
  -- the first half
  have e1 : ∀ t, castOr (ea t) (W (a t)) = w t := by
    refine IsOrn.eq_of_eq (hS.subtype_mk _) (IsOrn.cast ea (W1.comp ca)) w1 0 ?_
    rw [w2]
    have : ∀ (s : unitInterval) (hs : s = 0) (e : R s = ⟨S 0, hF 0⟩), castOr e (W s) = tr κ o := by
      rintro s rfl e
      rw [W2, tr_castOr rfl e κ' κ o |>.symm]; rfl
    exact this _ a0 _
  -- its end
  have m1 : ∀ (S₂ : FredholmOp E F) (e : S₂ = ⟨S 1, hF 1⟩) (g : 𝒮.Good S₂) (q : Or S₂), castOr e q = Stab.move h𝒮 h' o → q = Stab.move h𝒮 g o := by
    rintro _ rfl g q hq; exact hq
  have e2 : W (b 0) = Stab.move h𝒮 (gR 0) o := by
    have : ∀ (s : unitInterval) (hs : a 1 = s) (g : 𝒮.Good (R s)), W s = Stab.move h𝒮 g o := by
      rintro _ rfl g
      exact m1 _ (ea 1) g _ ((e1 1).trans w3)
    exact this _ a1 _
  -- the second half
  have e3 := Stab.move_isOrn (fun t => R (b t)) (R.continuous.comp cb) gR (W1.comp cb)
  rw [e2, Stab.move_move] at e3
  have e4 : W 1 = Stab.move h𝒮 gE o := by
    have : ∀ (s : unitInterval) (hs : b 1 = s) (g : 𝒮.Good (R s)), W s = Stab.move h𝒮 g o := by
      rintro _ rfl g; exact e3.symm
    exact this _ b1 _
  exact ⟨W, W1, W2, e4, by rw [← e4]; exact (d.sumRay_orn _ (W 1)).symm⟩

end St

/-! ## 3. The path -/

section Path

variable {𝒩 : Type*} [Fintype 𝒩] [DecidableEq 𝒩] {X Y W : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, CompleteSpace (X n)] [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] [∀ n, CompleteSpace (Y n)]
  [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)] [∀ n, FiniteDimensional ℝ (W n)]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  {D : ∀ n, (X n × W n) →L[ℝ] Y n} {N : ∀ n, ℝ → X n →L[ℝ] Y n} {ψ : ∀ n, ℝ → X n →L[ℝ] X n} {ψ' : ∀ n, ℝ → Y n →L[ℝ] Y n} {η : ∀ n, X n →L[ℝ] X n}
  {e : ∀ n, X n →L[ℝ] E} {e' : ∀ n, Y n →L[ℝ] F} {r : ∀ n, E →L[ℝ] X n} {r' : ∀ n, F →L[ℝ] Y n} {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} {A : ι → 𝒩 → E →L[ℝ] F} {Q : ι → 𝒩 → F →L[ℝ] F}

/-- The ends of `T - K`, `K` compact. -/
theorem SurfaceEnds.sub_compact {T K : E →L[ℝ] F} (h : SurfaceEnds T D ψ e e' r) (hK : IsCompactOperator K) : SurfaceEnds (T - K) D ψ e e' r where
  ext n := by
    have e1 : (T - K) ∘L e n - e' n ∘L D n ∘L ContinuousLinearMap.inl ℝ (X n) (W n) = (T ∘L e n - e' n ∘L D n ∘L ContinuousLinearMap.inl ℝ (X n) (W n)) - K ∘L e n := ContinuousLinearMap.ext fun x => by
      change T (e n x) - K (e n x) - e' n (D n (x, 0)) = T (e n x) - e' n (D n (x, 0)) - K (e n x); abel
    rw [e1]; exact (h.ext n).sub (hK.comp_clm (e n))
  res_self := h.res_self
  res_ne := h.res_ne

/-- The operators in the necks for `T - K`, `K` compact. -/
theorem FillNecks.sub_compact {T K : E →L[ℝ] F} (h : FillNecks T D N ψ ψ' e e' r r' l R A Q) (hK : IsCompactOperator K) : FillNecks (T - K) D N ψ ψ' e e' r r' l R A Q where
  alg := h.alg
  bound := h.bound
  lim := h.lim
  res n := by
    obtain ⟨C, hC⟩ := h.bound
    have t1 := (h.res n).add ((tendsto_comp_compact_left (hC.mono fun i hi => hi n) (h.lim n) hK).mul_const ‖ContinuousLinearMap.id ℝ E - e n ∘L r n‖)
    rw [zero_mul, add_zero] at t1
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) t1
    have e1 : (Q i n ∘L (T - K)) ∘L (ContinuousLinearMap.id ℝ E - e n ∘L r n) = (Q i n ∘L T) ∘L (ContinuousLinearMap.id ℝ E - e n ∘L r n) - (Q i n ∘L K) ∘L (ContinuousLinearMap.id ℝ E - e n ∘L r n) := by
      rw [ContinuousLinearMap.comp_sub (Q i n) T K, ContinuousLinearMap.sub_comp]
    rw [e1]
    exact (norm_sub_le _ _).trans (add_le_add_right (ContinuousLinearMap.opNorm_comp_le _ _) _)
  near := h.near

/-- `S_i - K` is near `(1 + ∑ Q_n)(T - K + ∑ A_n)`, if `S_i` is near `(1 + ∑ Q_n)(T + ∑ A_n)`. -/
theorem FillNecks.tendsto_sub_compact {T K : E →L[ℝ] F} (h : FillNecks T D N ψ ψ' e e' r r' l R A Q) (hK : IsCompactOperator K) {S₁ : ι → E →L[ℝ] F} (hS : Tendsto (fun i => ‖S₁ i - fillLim T (A i) (Q i)‖) l (𝓝 0)) :
    Tendsto (fun i => ‖(S₁ i - K) - fillLim (T - K) (A i) (Q i)‖) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := h.bound
  have t1 := hS.add (tendsto_finsetSum Finset.univ fun n _ => tendsto_comp_compact_left (hC.mono fun i hi => hi n) (h.lim n) hK)
  rw [Finset.sum_const_zero, add_zero] at t1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) t1
  have e1 : (S₁ i - K) - fillLim (T - K) (A i) (Q i) = (S₁ i - fillLim T (A i) (Q i)) + ∑ n, Q i n ∘L K := ContinuousLinearMap.ext fun v => by
    change (S₁ i v - K v) - fillLim (T - K) (A i) (Q i) v = (S₁ i v - fillLim T (A i) (Q i) v) + (∑ n, Q i n ∘L K) v
    rw [fillLim_apply, fillLim_apply, _root_.sum_apply]
    have : ∀ n, Q i n ((T - K) v + ∑ m, A i m v) = Q i n (T v + ∑ m, A i m v) - (Q i n ∘L K) v := fun n => by
      change _ = _ - Q i n (K v)
      rw [← map_sub]; congr 1
      change T v - K v + _ = _; abel
    simp only [this, Finset.sum_sub_distrib]
    change _ - (T v - K v + _ + _) = _; abel
  rw [e1]
  exact (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)

/-- **The path to `S_i - K_i`** for collectively compact `K_i` which converge to `K` at each vector. Here `S_i` is near `(1 + ∑ Q_n)(T + ∑ A_n)` and converges to `T` at each vector, and `𝒮` is any stabilization which is good at `T - K`. -/
theorem ends_fill_near_sub (hD : ∀ n, IsNeckModel (D n) (N n) (ψ n) (ψ' n) (η n)) (hψ : ∀ n (g : Y n →L[ℝ] ℝ), Tendsto (fun R => ‖g ∘L ψ' n R‖) atTop (𝓝 0)) {T K : E →L[ℝ] F} (h : FillNecks T D N ψ ψ' e e' r r' l R A Q) (hR : ∀ n, Tendsto (fun i => R i n) l atTop)
    (hE : SurfaceEnds T D ψ e e' r) (hK : IsCompactOperator K) {T' : FredholmOp E F} (hT' : T'.1 = T - K) {S₁ κ : ι → E →L[ℝ] F} (hS : Tendsto (fun i => ‖S₁ i - fillLim T (A i) (Q i)‖) l (𝓝 0)) (hS0 : ∀ v, Tendsto (fun i => S₁ i v) l (𝓝 (T v)))
    (hκ : CollCpt κ l) (hκ0 : ∀ v, Tendsto (fun i => κ i v) l (𝓝 (K v))) (𝒮 : Stab E F A₀ B₀) (h𝒮 : 𝒮.Good T') :
    ∀ᶠ i in l, GoodPath T' (surfOp T' (fun n => (hD n).isCompact) e' r (R i)).1 (S₁ i - κ i) 𝒮 h𝒮 := by
  have h1 : FillNecks T'.1 D N ψ ψ' e e' r r' l R A Q := hT' ▸ h.sub_compact hK
  have h2 : SurfaceEnds T'.1 D ψ e e' r := hT' ▸ hE.sub_compact hK
  have h3 : Tendsto (fun i => ‖(S₁ i - K) - fillLim T'.1 (A i) (Q i)‖) l (𝓝 0) := hT' ▸ h.tendsto_sub_compact hK hS
  obtain ⟨M, hM⟩ := h1.exists_path hD hR h2 h3
  obtain ⟨ρ, hρ, H⟩ := ends_bijective hD hψ T' h2 hR 𝒮 h𝒮 M
  have h4 : ∀ᶠ i in l, ‖S₁ i - K‖ ≤ ‖T'.1‖ + ∑ n, ‖e' n‖ * (M * (‖ContinuousLinearMap.inl ℝ (X n) (W n)‖ * ‖r n‖)) + ρ / 2 := by
    filter_upwards [hM (ρ / 2) (half_pos hρ)] with i ⟨S, _, _, s3, s4⟩
    obtain ⟨L, k1, k2⟩ := s4 1
    rw [s3] at k2
    have a1 : ‖surfC e' r L‖ ≤ ∑ n, ‖e' n‖ * (M * (‖ContinuousLinearMap.inl ℝ (X n) (W n)‖ * ‖r n‖)) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (k1 n).norm_K (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) ((norm_nonneg _).trans (k1 n).norm_K))) (norm_nonneg _)))
    have a2 := norm_add_le (S₁ i - K - (T'.1 + surfC e' r L)) (T'.1 + surfC e' r L)
    rw [sub_add_cancel] at a2
    linarith [norm_add_le T'.1 (surfC e' r L)]
  have h5 : ∀ᶠ i in l, ∀ S : E →L[ℝ] F, ‖S - (S₁ i - K)‖ < ρ / 2 → Function.Bijective (𝒮.opL S) := by
    filter_upwards [hM (ρ / 2) (half_pos hρ), H] with i ⟨S, _, _, s3, s4⟩ h6 S' hS'
    obtain ⟨L, k1, k2⟩ := s4 1
    rw [s3] at k2
    refine h6 L k1 S' ?_
    have := norm_add_le (S' - (S₁ i - K)) (S₁ i - K - (T'.1 + surfC e' r L))
    rw [sub_add_sub_cancel] at this
    linarith
  have h6 : ∀ v, Tendsto (fun i => (S₁ i - K) v) l (𝓝 (T'.1 v)) := fun v => by
    rw [hT']; exact (hS0 v).sub tendsto_const_nhds
  have h7 : ∀ v, Tendsto (fun i => (κ i - K) v) l (𝓝 0) := fun v => by
    have := (hκ0 v).sub (tendsto_const_nhds (x := K v))
    rwa [sub_self] at this
  filter_upwards [Stab.eventually_bijective_sub h𝒮 (half_pos hρ) h4 h5 h6 (hκ.sub (collCpt_const hK)) h7, ends_fill_near' hD hψ h1 hR h2 h3 𝒮 h𝒮] with i b1 b2
  have := b2.append (fun t : unitInterval => S₁ i - K - (t : ℝ) • (κ i - K)) (by fun_prop) (by rw [Set.Icc.coe_zero, zero_smul, sub_zero]) fun t => b1 t t.2
  have e1 : S₁ i - K - ((1 : unitInterval) : ℝ) • (κ i - K) = S₁ i - κ i := by rw [Set.Icc.coe_one, one_smul]; abel
  rwa [e1] at this

end Path

end SFT.Orientation
