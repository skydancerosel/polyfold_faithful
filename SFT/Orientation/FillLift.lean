import SFT.Orientation.NeckFill

/-!
# Operators on a larger space near `(1 + ∑ Q_n)(T + ∑ A_n)`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lemma 18.13, §18.4. The filled section has, besides the sections `ξ`, finitely many more variables (the parameters and the asymptotic constants), and finitely many linear conditions. `J : E → E₁` maps
the sections to the space of all variables, `q : E₁ → E` is the restriction; `1 - J q` and `1 - q J` have finite rank.

* `tendsto_comp_finiteRank`: strong convergence and an operator of finite rank give convergence in norm.
* `tendsto_order_strong`: the terms `N_k` in `L_k ≈ (1 + q_k)(L₀ + N_k)` tend strongly to `0`, if `L_k → L₀` strongly.
* `isCompactOperator_sub_lift`, **`tendsto_fillLim_lift`**: if `S_k J` is near `i O_k`, `O_k` near `(1 + ∑ Q_n)(T + ∑ A_n)`, and `S_k → T₁` strongly, then `S_k` is near `(1 + ∑ i Q_n i⁻¹)(T₁ + ∑ i A_n q)` in norm.
-/

set_option autoImplicit false

open Set Function Filter Topology Module

noncomputable section

namespace SFT.Orientation

variable {E E₁ F F₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] {I : Type*} {l : Filter I}

/-- **Strong convergence is convergence in norm on the range of an operator of finite rank.** -/
theorem tendsto_comp_finiteRank {G : I → E →L[ℝ] F} (hG : ∀ w, Tendsto (fun k => G k w) l (𝓝 0)) (R : E₁ →L[ℝ] E) [FiniteDimensional ℝ (LinearMap.range (R : E₁ →ₗ[ℝ] E))] : Tendsto (fun k => ‖G k ∘L R‖) l (𝓝 0) := by
  let V := LinearMap.range (R : E₁ →ₗ[ℝ] E)
  let b := finBasis ℝ V
  obtain ⟨C, hC, hb⟩ := b.exists_opNorm_le (F := F)
  have h1 : Tendsto (fun k => ∑ i, ‖G k (b i)‖) l (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => (hG (b i)).norm
  have h2 := (h1.const_mul C).mul_const ‖R‖
  rw [mul_zero, zero_mul] at h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h2
  have h3 : ‖G k ∘L V.subtypeL‖ ≤ C * ∑ i, ‖G k (b i)‖ := hb (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun i => Finset.single_le_sum (f := fun i => ‖G k (b i)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h4 := (G k ∘L V.subtypeL).le_opNorm ⟨R x, x, rfl⟩
  have h5 : ‖(⟨R x, x, rfl⟩ : V)‖ = ‖R x‖ := rfl
  rw [h5] at h4
  exact h4.trans ((mul_le_mul h3 (R.le_opNorm x) (norm_nonneg _) (by positivity)).trans (le_of_eq (mul_assoc _ _ _).symm))

/-- **The terms of order one tend strongly to `0`.** -/
theorem tendsto_order_strong {L N : I → E →L[ℝ] F} {L₀ : E →L[ℝ] F} {p : I → F →L[ℝ] F} (hp : ∀ k y, p k (p k y) = p k y) (hb : ∃ C : ℝ, ∀ᶠ k in l, ‖p k‖ ≤ C) (h0 : ∀ y, Tendsto (fun k => p k y) l (𝓝 0))
    (hN : Tendsto (fun k => ‖L k - (ContinuousLinearMap.id ℝ F + p k) ∘L (L₀ + N k)‖) l (𝓝 0)) (x : E) (hL : Tendsto (fun k => L k x) l (𝓝 (L₀ x))) : Tendsto (fun k => N k x) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hb
  set y : I → F := fun k => (ContinuousLinearMap.id ℝ F + p k) ((L₀ + N k) x) with hy
  have h1 : Tendsto (fun k => L k x - y k) l (𝓝 0) := by
    have a1 := hN.mul_const ‖x‖
    rw [zero_mul] at a1
    refine squeeze_zero_norm (fun k => ?_) a1
    exact (L k - (ContinuousLinearMap.id ℝ F + p k) ∘L (L₀ + N k)).le_opNorm x
  have h2 : Tendsto y l (𝓝 (L₀ x)) := by
    have := hL.sub h1
    simpa using this
  have h3 : Tendsto (fun k => p k (y k)) l (𝓝 0) := by
    have a1 : Tendsto (fun k => |C| * ‖y k - L₀ x‖ + ‖p k (L₀ x)‖) l (𝓝 0) := by
      have := ((h2.sub_const (L₀ x)).norm.const_mul |C|).add (h0 (L₀ x)).norm
      simpa using this
    refine squeeze_zero_norm' ?_ a1
    filter_upwards [hC] with k hk
    have : p k (y k) = p k (y k - L₀ x) + p k (L₀ x) := by rw [← map_add, sub_add_cancel]
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add_left (((p k).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hk.trans (le_abs_self C)) (norm_nonneg _))) _)
  have h4 := (h2.sub (h3.const_smul (1 / 2 : ℝ))).sub_const (L₀ x)
  rw [smul_zero, sub_zero, sub_self] at h4
  refine h4.congr fun k => ?_
  have e1 : y k = (L₀ x + N k x) + p k (L₀ x + N k x) := rfl
  have e2 : p k (y k) = (2 : ℝ) • p k (L₀ x + N k x) := by rw [e1, map_add, hp, two_smul]
  rw [e2, smul_smul, e1]
  norm_num

variable {𝒩 : Type*} [Fintype 𝒩] {T : E →L[ℝ] F} {T₁ : E₁ →L[ℝ] F₁} {J : E →L[ℝ] E₁} {q : E₁ →L[ℝ] E} {i : F ≃L[ℝ] F₁} {S : I → E₁ →L[ℝ] F₁} {O : I → E →L[ℝ] F} {A : I → 𝒩 → E →L[ℝ] F} {Q : I → 𝒩 → F →L[ℝ] F}
  [hF : FiniteDimensional ℝ (LinearMap.range ((ContinuousLinearMap.id ℝ E₁ - J ∘L q : E₁ →L[ℝ] E₁) : E₁ →ₗ[ℝ] E₁))]

/-- An operator of finite rank is compact. -/
theorem isCompactOperator_of_finiteRank (R : E₁ →L[ℝ] E) [FiniteDimensional ℝ (LinearMap.range (R : E₁ →ₗ[ℝ] E))] : IsCompactOperator R := by
  let V := LinearMap.range (R : E₁ →ₗ[ℝ] E)
  let R' : E₁ →L[ℝ] V := R.codRestrict V fun x => ⟨x, rfl⟩
  have h1 : IsCompactOperator (V.subtypeL : V →L[ℝ] E) := by
    have : ProperSpace V := FiniteDimensional.proper ℝ V
    refine ⟨V.subtypeL '' Metric.closedBall 0 1, (isCompact_closedBall _ _).image V.subtypeL.continuous, ?_⟩
    exact mem_of_superset (Metric.closedBall_mem_nhds _ one_pos) (subset_preimage_image _ _)
  exact h1.comp_clm R'

include hF in
/-- **The operator on the larger space is `i T q` up to a compact operator.** -/
theorem isCompactOperator_sub_lift (hJ : ∀ x, T₁ (J x) = i (T x)) : IsCompactOperator (T₁ - (i : F →L[ℝ] F₁) ∘L T ∘L q) := by
  have e : T₁ - (i : F →L[ℝ] F₁) ∘L T ∘L q = T₁ ∘L (ContinuousLinearMap.id ℝ E₁ - J ∘L q) := ContinuousLinearMap.ext fun v => by
    change T₁ v - i (T (q v)) = T₁ (v - J (q v))
    rw [map_sub, hJ]
  rw [e]
  exact (isCompactOperator_of_finiteRank (ContinuousLinearMap.id ℝ E₁ - J ∘L q)).clm_comp T₁

include hF in
/-- **Operators near the filled operator, on the larger space.** -/
theorem tendsto_fillLim_lift [FiniteDimensional ℝ (LinearMap.range ((ContinuousLinearMap.id ℝ E - q ∘L J : E →L[ℝ] E) : E →ₗ[ℝ] E))] (hJ : ∀ x, T₁ (J x) = i (T x))
    (h1 : Tendsto (fun k => ‖S k ∘L J - (i : F →L[ℝ] F₁) ∘L O k‖) l (𝓝 0)) (h2 : Tendsto (fun k => ‖O k - fillLim T (A k) (Q k)‖) l (𝓝 0)) (hS : ∀ w, Tendsto (fun k => S k w) l (𝓝 (T₁ w)))
    (hA : ∀ n y, Tendsto (fun k => A k n y) l (𝓝 0)) (hb : ∃ C : ℝ, ∀ᶠ k in l, ∀ n, ‖Q k n‖ ≤ C) (hQ : ∀ n y, Tendsto (fun k => Q k n y) l (𝓝 0)) :
    Tendsto (fun k => ‖S k - fillLim T₁ (fun n => (i : F →L[ℝ] F₁) ∘L A k n ∘L q) fun n => (i : F →L[ℝ] F₁) ∘L Q k n ∘L (i.symm : F₁ →L[ℝ] F)‖) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hb
  set G : I → E₁ →L[ℝ] F₁ := fun k => fillLim T₁ (fun n => (i : F →L[ℝ] F₁) ∘L A k n ∘L q) fun n => (i : F →L[ℝ] F₁) ∘L Q k n ∘L (i.symm : F₁ →L[ℝ] F) with hG
  have Gap : ∀ k v, G k v = T₁ v + ∑ n, i (A k n (q v)) + ∑ n, i (Q k n (i.symm (T₁ v + ∑ m, i (A k m (q v))))) := fun k v => by
    change (T₁ + ∑ n, (i : F →L[ℝ] F₁) ∘L A k n ∘L q) v + (∑ n, (i : F →L[ℝ] F₁) ∘L Q k n ∘L (i.symm : F₁ →L[ℝ] F)) ((T₁ + ∑ n, (i : F →L[ℝ] F₁) ∘L A k n ∘L q) v) = _
    rw [_root_.sum_apply, _root_.add_apply, _root_.sum_apply]
    rfl
  -- a sequence which converges, and `Q`
  have Qs : ∀ n {y : I → F} {y₀ : F}, Tendsto y l (𝓝 y₀) → Tendsto (fun k => Q k n (y k)) l (𝓝 0) := fun n y y₀ hy => by
    have a1 : Tendsto (fun k => |C| * ‖y k - y₀‖ + ‖Q k n y₀‖) l (𝓝 0) := by
      have := ((hy.sub_const y₀).norm.const_mul |C|).add (hQ n y₀).norm
      simpa using this
    refine squeeze_zero_norm' ?_ a1
    filter_upwards [hC] with k hk
    have : Q k n (y k) = Q k n (y k - y₀) + Q k n y₀ := by rw [← map_add, sub_add_cancel]
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add_left (((Q k n).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((hk n).trans (le_abs_self C)) (norm_nonneg _))) _)
  have sA : ∀ v, Tendsto (fun k => ∑ n, i (A k n v)) l (𝓝 0) := fun v => by
    have := tendsto_finsetSum Finset.univ fun n (_ : n ∈ Finset.univ) => (i.continuous.tendsto 0).comp (hA n v)
    simpa using this
  have Gs : ∀ v, Tendsto (fun k => G k v) l (𝓝 (T₁ v)) := fun v => by
    have a1 : Tendsto (fun k => T₁ v + ∑ m, i (A k m (q v))) l (𝓝 (T₁ v)) := by simpa using (sA (q v)).const_add (T₁ v)
    have a2 := tendsto_finsetSum Finset.univ fun n (_ : n ∈ Finset.univ) => (i.continuous.tendsto 0).comp (Qs n ((i.symm.continuous.tendsto _).comp a1))
    have a3 := a1.add a2
    simp only [map_zero, Finset.sum_const_zero, add_zero] at a3
    exact a3.congr fun k => (Gap k v).symm
  -- the difference `G J - i fillLim`
  set R : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - q ∘L J with hR
  have hR' : ∀ x, q (J x) = x - R x := fun x => by change _ = x - (x - q (J x)); abel
  set B : I → E →L[ℝ] F := fun k => ∑ n, A k n with hB
  have Bs : ∀ v, Tendsto (fun k => B k v) l (𝓝 0) := fun v => by
    have := tendsto_finsetSum Finset.univ fun n (_ : n ∈ Finset.univ) => hA n v
    simp only [Finset.sum_const_zero] at this
    exact this.congr fun k => by rw [hB, _root_.sum_apply]
  have hBR := tendsto_comp_finiteRank Bs R
  have GJ : ∀ k, G k ∘L J - (i : F →L[ℝ] F₁) ∘L fillLim T (A k) (Q k) = -((i : F →L[ℝ] F₁) ∘L (ContinuousLinearMap.id ℝ F + ∑ n, Q k n) ∘L (B k ∘L R)) := fun k => ContinuousLinearMap.ext fun x => by
    have e1 : ∀ v, ∑ n, i (A k n v) = i (B k v) := fun v => by rw [← map_sum, hB, _root_.sum_apply]
    have e2 : ∀ y, ∑ n, i (Q k n y) = i ((∑ n, Q k n) y) := fun y => by rw [← map_sum, _root_.sum_apply]
    have e3 : fillLim T (A k) (Q k) x = (T x + B k x) + (∑ n, Q k n) (T x + B k x) := rfl
    change G k (J x) - i (fillLim T (A k) (Q k) x) = -(i (B k (R x) + (∑ n, Q k n) (B k (R x))))
    rw [Gap, e1, e2, e3, hJ, ← map_add i, i.symm_apply_apply, ← map_add i, ← map_sub i, ← map_neg i, hR' x, map_sub (B k)]
    refine congrArg i ?_
    simp only [map_add, map_sub]
    abel
  have hqb : ∃ C' : ℝ, ∀ᶠ k in l, ‖ContinuousLinearMap.id ℝ F + ∑ n, Q k n‖ ≤ C' := by
    refine ⟨‖ContinuousLinearMap.id ℝ F‖ + ∑ _n : 𝒩, C, hC.mono fun k hk => (norm_add_le _ _).trans (add_le_add_right ?_ _)⟩
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => hk n)
  obtain ⟨C', hC'⟩ := hqb
  have t1 : Tendsto (fun k => ‖G k ∘L J - (i : F →L[ℝ] F₁) ∘L fillLim T (A k) (Q k)‖) l (𝓝 0) := by
    have a1 : Tendsto (fun k => ‖(i : F →L[ℝ] F₁)‖ * (|C'| * ‖B k ∘L R‖)) l (𝓝 0) := by simpa using (hBR.const_mul |C'|).const_mul ‖(i : F →L[ℝ] F₁)‖
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ a1
    filter_upwards [hC'] with k hk
    rw [GJ, norm_neg]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hk.trans (le_abs_self C')) (norm_nonneg _))) (norm_nonneg _))
  have t2 := tendsto_comp_finiteRank (G := fun k => S k - G k) (fun w => by simpa using (hS w).sub (Gs w)) (ContinuousLinearMap.id ℝ E₁ - J ∘L q)
  have t3 := (((h1.add (h2.const_mul ‖(i : F →L[ℝ] F₁)‖)).add t1).mul_const ‖q‖).add t2
  simp only [mul_zero, add_zero, zero_mul] at t3
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) t3
  have e1 : S k - G k = ((S k ∘L J - (i : F →L[ℝ] F₁) ∘L O k) + (i : F →L[ℝ] F₁) ∘L (O k - fillLim T (A k) (Q k)) - (G k ∘L J - (i : F →L[ℝ] F₁) ∘L fillLim T (A k) (Q k))) ∘L q + (S k - G k) ∘L (ContinuousLinearMap.id ℝ E₁ - J ∘L q) := ContinuousLinearMap.ext fun v => by
    change S k v - G k v = ((S k (J (q v)) - i (O k (q v))) + i (O k (q v) - fillLim T (A k) (Q k) (q v)) - (G k (J (q v)) - i (fillLim T (A k) (Q k) (q v)))) + (S k (v - J (q v)) - G k (v - J (q v)))
    simp only [map_sub]
    abel
  change ‖S k - G k‖ ≤ _
  conv_lhs => rw [e1]
  refine (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) le_rfl)
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add_right (ContinuousLinearMap.opNorm_comp_le _ _) _)) le_rfl)

end SFT.Orientation
