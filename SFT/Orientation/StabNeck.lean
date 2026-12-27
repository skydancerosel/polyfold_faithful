import SFT.Orientation.Stab

/-!
# The transport of orientations and operators which are changed in a neck

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3–4.5, and *Polyfold and Fredholm Theory*, §6.4–6.6: the filled operators near a broken map converge only strongly. This file compares the transport through the stabilized
operators with the transport along compact perturbations.

`T : E → F` is a Fredholm operator, `T₀` an isomorphism, `Q = T₀⁻¹`, and `κ_i` are compact operators, supported in a neck which moves away as `i → ∞`: `κ_i = χ'_i κ_i = κ_i χ_i`, `χ_i → 0` strongly, and `(T₀ - T) Q χ'_i → 0` in the norm.

* `UnitTr.op_of_isUnit`: for one `κ`: if `1 + κ ((1 - τ) G + τ Q)` is invertible for all `τ ∈ [0, 1]`, `G` the first component of `(T^♯)⁻¹`, then the comparison at `T₀` gives the one at `T^♯`.
* `isUnit_of_small`: this holds if `κ (G - Q) χ'` is small.
* **`NeckPert`**: the hypotheses; **`NeckPert.eventually_move_eq_tr`**: if `T₀ + κ_i` are isomorphisms, `κ_i (T₀ + κ_i)⁻¹ χ'_i` is uniformly bounded, and the transport from `T₀` to `T₀ + κ_i` takes `1 ⊗ 1*` to `1 ⊗ 1*`, then for every stabilization of `T` the two
  transports from `T` to `T + κ_i` agree for large `i`.

Strong convergence with uniform inverses alone is not enough: on `ℓ²` the reflections in the hyperplanes orthogonal to `e_i` converge strongly to `1`, and the two transports differ by the sign `-1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

/-! ## 1. Invertible operators -/

theorem isIso_of_isUnit {X : FredholmOp F F} (h : IsUnit X.1) : IsIso X := by
  obtain ⟨u, hu⟩ := h
  refine Function.bijective_iff_has_inverse.2 ⟨(↑u⁻¹ : F →L[ℝ] F), fun x => ?_, fun x => ?_⟩
  · have : ((↑u⁻¹ : F →L[ℝ] F) * (u : F →L[ℝ] F)) x = x := by rw [u.inv_mul]; rfl
    rw [← hu]; exact this
  · have : ((u : F →L[ℝ] F) * (↑u⁻¹ : F →L[ℝ] F)) x = x := by rw [u.mul_inv]; rfl
    rw [← hu]; exact this

/-- `1 + b a` is invertible if `1 + a b` is, with the inverse `1 - b (1 + a b)⁻¹ a`. -/
theorem swap_inverse {R : Type*} [Ring R] {a b w : R} (h1 : (1 + a * b) * w = 1) (h2 : w * (1 + a * b) = 1) : (1 + b * a) * (1 - b * w * a) = 1 ∧ (1 - b * w * a) * (1 + b * a) = 1 := by
  constructor
  · have : (1 + b * a) * (1 - b * w * a) = 1 + b * a - b * ((1 + a * b) * w) * a := by noncomm_ring
    rw [this, h1, mul_one]; abel
  · have : (1 - b * w * a) * (1 + b * a) = 1 + b * a - b * (w * (1 + a * b)) * a := by noncomm_ring
    rw [this, h2, mul_one]; abel

theorem isUnit_swap {R : Type*} [Ring R] {a b : R} (h : IsUnit (1 + a * b)) : IsUnit (1 + b * a) := by
  obtain ⟨u, hu⟩ := h
  have := swap_inverse (a := a) (b := b) (w := (↑u⁻¹ : R)) (by rw [← hu, u.mul_inv]) (by rw [← hu, u.inv_mul])
  exact ⟨⟨_, _, this.1, this.2⟩, rfl⟩

theorem isUnit_of_small {κ : E →L[ℝ] F} {G Q : F →L[ℝ] E} {χ' : F →L[ℝ] F} (hχ : χ' ∘L κ = κ) {V : F →L[ℝ] F} (h1 : (1 + (κ ∘L Q) ∘L χ') * V = 1) (h2 : V * (1 + (κ ∘L Q) ∘L χ') = 1)
    (hs : ‖V‖ * ‖(κ ∘L (G - Q)) ∘L χ'‖ < 1) (τ : I) : IsUnit (1 + κ ∘L (G + (τ : ℝ) • (Q - G)) : F →L[ℝ] F) := by
  set D := (κ ∘L (G - Q)) ∘L χ'
  have e1 : (1 + (κ ∘L (G + (τ : ℝ) • (Q - G))) * χ' : F →L[ℝ] F) = (1 + (κ ∘L Q) ∘L χ') * (1 + V * ((1 - (τ : ℝ)) • D)) := by
    rw [mul_add, mul_one, ← mul_assoc, h1, one_mul]
    refine ContinuousLinearMap.ext fun x => ?_
    change x + κ (G (χ' x) + (τ : ℝ) • (Q (χ' x) - G (χ' x))) = x + κ (Q (χ' x)) + (1 - (τ : ℝ)) • κ (G (χ' x) - Q (χ' x))
    rw [map_add, map_smul, map_sub, map_sub]; module
  have hn : ‖V * ((1 - (τ : ℝ)) • D)‖ < 1 := by
    refine lt_of_le_of_lt ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg V))) hs
    rw [norm_smul, Real.norm_of_nonneg (by linarith [τ.2.2])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [τ.2.1])
  have u1 : IsUnit (1 + V * ((1 - (τ : ℝ)) • D)) := by
    have := (Units.oneSub (-(V * ((1 - (τ : ℝ)) • D))) (by rwa [norm_neg])).isUnit
    rwa [Units.val_oneSub, sub_neg_eq_add] at this
  have u2 : IsUnit (1 + (κ ∘L (G + (τ : ℝ) • (Q - G))) * χ' : F →L[ℝ] F) := by
    rw [e1]; exact IsUnit.mul ⟨⟨_, V, h1, h2⟩, rfl⟩ u1
  have u3 := isUnit_swap u2
  have e2 : χ' * (κ ∘L (G + (τ : ℝ) • (Q - G))) = κ ∘L (G + (τ : ℝ) • (Q - G)) := by
    change χ' ∘L (κ ∘L _) = _
    rw [← ContinuousLinearMap.comp_assoc, hχ]
  rwa [e2] at u3

/-! ## 2. One operator -/

/-- `1 + k`, `k` compact. -/
def oneAdd (k : F →L[ℝ] F) (hk : IsCompactOperator k) : FredholmOp F F := ⟨1 + k, by
  refine isFredholm_add_isCompactOperator (isFredholm_of_surjective_of_finite_ker Function.surjective_id ?_) hk
  rw [show LinearMap.ker ((1 : F →L[ℝ] F) : F →ₗ[ℝ] F) = ⊥ from LinearMap.ker_id]; infer_instance⟩

theorem oneAdd_apply (k : F →L[ℝ] F) (hk : IsCompactOperator k) (x : F) : (oneAdd k hk).1 x = x + k x := rfl

theorem cpt_oneAdd {k k' : F →L[ℝ] F} (hk : IsCompactOperator k) (hk' : IsCompactOperator k') : Cpt (oneAdd k hk) (oneAdd k' hk') := by
  have e : (oneAdd k' hk').1 - (oneAdd k hk).1 = k' - k := add_sub_add_left_eq_sub k' k 1
  change IsCompactOperator ((oneAdd k' hk').1 - (oneAdd k hk).1)
  rw [e]; exact hk'.sub hk

variable {C K : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- The inverse of the stabilized operator. -/
def Stab.inv {𝒮 : Stab E F C K} {T : FredholmOp E F} (h : 𝒮.Good T) : (E × C) ≃L[ℝ] (F × K) := ContinuousLinearEquiv.ofBijective (𝒮.op T).1 (LinearMap.ker_eq_bot.2 h.1) (LinearMap.range_eq_top.2 h.2)

/-- `G : F → E`, the first component of `(T^♯)⁻¹(f, 0)`. -/
def Stab.G {𝒮 : Stab E F C K} {T : FredholmOp E F} (h : 𝒮.Good T) : F →L[ℝ] E := (ContinuousLinearMap.fst ℝ E C).comp (((Stab.inv h).symm : F × K →L[ℝ] E × C).comp (ContinuousLinearMap.inl ℝ F K))

/-- `H : K → E`, the first component of `(T^♯)⁻¹(0, k)`. -/
def Stab.H {𝒮 : Stab E F C K} {T : FredholmOp E F} (h : 𝒮.Good T) : K →L[ℝ] E := (ContinuousLinearMap.fst ℝ E C).comp (((Stab.inv h).symm : F × K →L[ℝ] E × C).comp (ContinuousLinearMap.inr ℝ F K))

/-- `g : F → C`, the second component of `(T^♯)⁻¹(f, 0)`. -/
def Stab.g {𝒮 : Stab E F C K} {T : FredholmOp E F} (h : 𝒮.Good T) : F →L[ℝ] C := (ContinuousLinearMap.snd ℝ E C).comp (((Stab.inv h).symm : F × K →L[ℝ] E × C).comp (ContinuousLinearMap.inl ℝ F K))

theorem Stab.inv_fst {𝒮 : Stab E F C K} {T : FredholmOp E F} (h : 𝒮.Good T) (v : F × K) : ((Stab.inv h).symm v).1 = Stab.G h v.1 + Stab.H h v.2 := by
  have e : v = (v.1, 0) + (0, v.2) := Prod.ext (add_zero _).symm (zero_add _).symm
  conv_lhs => rw [e, map_add]
  rfl

theorem Stab.T_G {𝒮 : Stab E F C K} {T : FredholmOp E F} (h : 𝒮.Good T) (f : F) : T.1 (Stab.G h f) + 𝒮.c (Stab.g h f) = f := congrArg Prod.fst ((Stab.inv h).apply_symm_apply (f, 0))

theorem Stab.G_T {𝒮 : Stab E F C K} {T : FredholmOp E F} (h : 𝒮.Good T) (e : E) : Stab.G h (T.1 e) + Stab.H h (𝒮.π e) = e := by
  have h1 : Stab.inv h (e, 0) = (T.1 e, 𝒮.π e) := Prod.ext ((congrArg (T.1 e + ·) (map_zero 𝒮.c)).trans (add_zero _)) rfl
  have h2 := Stab.inv_fst h (T.1 e, 𝒮.π e)
  have h3 : (Stab.inv h).symm (T.1 e, 𝒮.π e) = (e, 0) := by rw [← h1, (Stab.inv h).symm_apply_apply]
  rw [h3] at h2
  exact h2.symm

/-- **The comparison for one operator `κ`.** -/
theorem UnitTr.op_of_isUnit {𝒮 : Stab E F C K} {T S T₀ S₀ : FredholmOp E F} (h : 𝒮.Good T) {κ : E →L[ℝ] F} (hκ : IsCompactOperator κ) (hS : ∀ e, S.1 e = T.1 e + κ e) (hS₀ : ∀ e, S₀.1 e = T₀.1 e + κ e) (u : UnitTr T₀ S₀)
    {Q : F →L[ℝ] E} (hQ : ∀ e, Q (T₀.1 e) = e) (hu : ∀ τ : I, IsUnit (1 + κ ∘L (Stab.G h + (τ : ℝ) • (Q - Stab.G h)) : F →L[ℝ] F)) : UnitTr (𝒮.op T) (𝒮.op S) := by
  have hc : ∀ N : F →L[ℝ] E, IsCompactOperator (κ ∘L N) := fun N => hκ.comp_clm N
  -- from `T₀` to `F`
  let e₀ : E ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective T₀.1 (LinearMap.ker_eq_bot.2 u.choose.1) (LinearMap.range_eq_top.2 u.choose.2)
  have he₀ : ∀ v, e₀ v = T₀.1 v := fun _ => rfl
  have u1 : UnitTr (oneAdd (0 : F →L[ℝ] F) isCompactOperator_zero) (oneAdd (κ ∘L Q) (hc Q)) :=
    u.conj (A := e₀) (Γ := ContinuousLinearEquiv.refl ℝ F) (fun v => add_zero _) (fun v => by
      change e₀ v + κ (Q (e₀ v)) = S₀.1 v; rw [he₀, hQ, hS₀])
  -- from `Q` to `G`
  have p2 : Continuous fun τ : I => oneAdd (κ ∘L (Stab.G h + (τ : ℝ) • (Q - Stab.G h))) (hc _) :=
    Continuous.subtype_mk (continuous_const.add (continuous_const.clm_comp (continuous_const.add (continuous_subtype_val.smul continuous_const)))) _
  have u2 := UnitTr.of_path _ p2 (fun τ => isIso_of_isUnit (hu τ)) (fun τ => cpt_oneAdd _ _)
  have a0 : oneAdd (κ ∘L (Stab.G h + (((0 : I) : ℝ)) • (Q - Stab.G h))) (hc _) = oneAdd (κ ∘L Stab.G h) (hc _) := Subtype.ext (by
    change (1 + κ ∘L (Stab.G h + (0 : ℝ) • (Q - Stab.G h)) : F →L[ℝ] F) = 1 + κ ∘L Stab.G h; rw [zero_smul, add_zero])
  have a1 : oneAdd (κ ∘L (Stab.G h + (((1 : I) : ℝ)) • (Q - Stab.G h))) (hc _) = oneAdd (κ ∘L Q) (hc _) := Subtype.ext (by
    change (1 + κ ∘L (Stab.G h + (1 : ℝ) • (Q - Stab.G h)) : F →L[ℝ] F) = 1 + κ ∘L Q; rw [one_smul, add_sub_cancel])
  rw [a0, a1] at u2
  have u3 := u1.trans u2.symm
  have i3 : IsIso (oneAdd (κ ∘L Stab.G h) (hc _)) := u3.choose_spec.choose
  have iK : IsIso (oneAdd (0 : K →L[ℝ] K) isCompactOperator_zero) := by
    have : ⇑(oneAdd (0 : K →L[ℝ] K) isCompactOperator_zero).1 = id := funext fun x => add_zero x
    change Function.Bijective _
    rw [this]; exact Function.bijective_id
  have u4 := u3.sum (UnitTr.refl iK)
  -- the triangular part
  let L : F × K →L[ℝ] F × K := (ContinuousLinearMap.inl ℝ F K).comp ((κ ∘L Stab.H h).comp (ContinuousLinearMap.snd ℝ F K))
  have hL : IsCompactOperator L := (((hκ.comp_clm (Stab.H h)).comp_clm (ContinuousLinearMap.snd ℝ F K)).clm_comp (ContinuousLinearMap.inl ℝ F K) :)
  let P := prodOp (oneAdd (κ ∘L Stab.G h) (hc _)) (oneAdd (0 : K →L[ℝ] K) isCompactOperator_zero)
  let Ψ : I → FredholmOp (F × K) (F × K) := fun τ => ⟨P.1 + (τ : ℝ) • L, isFredholm_add_isCompactOperator P.2 (hL.smul (τ : ℝ))⟩
  have hΨ : ∀ τ v, (Ψ τ).1 v = (v.1 + κ (Stab.G h v.1) + (τ : ℝ) • κ (Stab.H h v.2), v.2) := fun τ v => Prod.ext rfl (by
    change v.2 + 0 + (τ : ℝ) • (0 : K) = v.2; rw [smul_zero, add_zero, add_zero])
  have iΨ : ∀ τ, IsIso (Ψ τ) := fun τ => by
    constructor
    · intro v w e
      change (Ψ τ).1 v = (Ψ τ).1 w at e
      rw [hΨ, hΨ] at e
      have e2 : v.2 = w.2 := (Prod.ext_iff.1 e).2
      have e1 : v.1 + κ (Stab.G h v.1) + (τ : ℝ) • κ (Stab.H h v.2) = w.1 + κ (Stab.G h w.1) + (τ : ℝ) • κ (Stab.H h w.2) := (Prod.ext_iff.1 e).1
      rw [e2] at e1
      exact Prod.ext (i3.1 (add_right_cancel e1)) e2
    · rintro ⟨f, k⟩
      obtain ⟨x, hx⟩ := i3.2 (f - (τ : ℝ) • κ (Stab.H h k))
      refine ⟨(x, k), (hΨ τ _).trans (Prod.ext ?_ rfl)⟩
      have hx' : x + κ (Stab.G h x) = f - (τ : ℝ) • κ (Stab.H h k) := hx
      change x + κ (Stab.G h x) + (τ : ℝ) • κ (Stab.H h k) = f
      rw [hx', sub_add_cancel]
  have u5 := UnitTr.of_path Ψ (Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.smul continuous_const)) _) iΨ (fun τ => by
    change IsCompactOperator ((P.1 + (τ : ℝ) • L) - (P.1 + ((0 : I) : ℝ) • L))
    rw [add_sub_add_left_eq_sub]; exact (hL.smul (τ : ℝ)).sub (hL.smul ((0 : I) : ℝ)))
  have b0 : Ψ 0 = P := Subtype.ext (by change P.1 + (0 : ℝ) • L = P.1; rw [zero_smul, add_zero])
  rw [b0] at u5
  have u6 := u4.trans u5
  refine u6.conj (A := (Stab.inv h).symm) (Γ := ContinuousLinearEquiv.refl ℝ (F × K)) (fun v => ?_) (fun v => ?_)
  · refine ((Stab.inv h).apply_symm_apply v).trans (Prod.ext ?_ ?_)
    · change v.1 = v.1 + 0; rw [add_zero]
    · change v.2 = v.2 + 0; rw [add_zero]
  · have e1 : (𝒮.op T).1 ((Stab.inv h).symm v) = v := (Stab.inv h).apply_symm_apply v
    have e2 : (𝒮.op S).1 ((Stab.inv h).symm v) = (𝒮.op T).1 ((Stab.inv h).symm v) + (κ ((Stab.inv h).symm v).1, 0) := by
      rw [Stab.op_apply, Stab.op_apply, hS]
      refine Prod.ext ?_ (add_zero _).symm
      change _ + _ + _ = _ + _ + _; abel
    change (𝒮.op S).1 ((Stab.inv h).symm v) = (Ψ 1).1 v
    rw [e2, e1, hΨ, Stab.inv_fst, map_add]
    refine Prod.ext ?_ (add_zero _)
    change v.1 + (κ _ + κ _) = v.1 + κ _ + (1 : ℝ) • κ _
    rw [one_smul, add_assoc]

/-! ## 3. A family of operators in a neck -/

/-- Operators which converge strongly to `0` converge in the norm after an operator of finite rank. -/
theorem tendsto_comp_finite {ι : Type*} {l : Filter ι} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {A : ι → E →L[ℝ] E'} (hA : ∀ e, Tendsto (fun i => A i e) l (𝓝 0)) (L : K →L[ℝ] E) : Tendsto (fun i => ‖(A i).comp L‖) l (𝓝 0) := by
  obtain ⟨C₀, hC, h⟩ := (finBasis ℝ K).exists_opNorm_le (F := E')
  have h1 : Tendsto (fun i => C₀ * ∑ j, ‖A i (L (finBasis ℝ K j))‖) l (𝓝 0) := by
    have := (tendsto_finsetSum Finset.univ fun j _ => (hA (L (finBasis ℝ K j))).norm).const_mul C₀
    simpa using this
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => h (Finset.sum_nonneg fun j _ => norm_nonneg _) fun j => Finset.single_le_sum (f := fun j => ‖A i (L (finBasis ℝ K j))‖) (fun j _ => norm_nonneg _) (Finset.mem_univ j)) h1

/-- **An operator `κ` in a neck**, with the cut-off operators `χ`, `χ'` and the isomorphism `T₀ + κ`; all bounds are by `M`. -/
structure NeckPert (T T₀ : FredholmOp E F) (Q : F →L[ℝ] E) (M : ℝ) (κ : E →L[ℝ] F) (χ : E →L[ℝ] E) (χ' : F →L[ℝ] F) (S : FredholmOp E F) : Prop where
  isCompact : IsCompactOperator κ
  op : ∀ e, S.1 e = T.1 e + κ e
  right : κ ∘L χ = κ
  left : χ' ∘L κ = κ
  norm_κ : ‖κ‖ ≤ M
  norm_χ' : ‖χ'‖ ≤ M
  unit : ∃ S₀ : FredholmOp E F, (∀ e, S₀.1 e = T₀.1 e + κ e) ∧ UnitTr T₀ S₀ ∧ ∃ W : F →L[ℝ] E, (∀ f, S₀.1 (W f) = f) ∧ (∀ e, W (S₀.1 e) = e) ∧ ‖(κ ∘L W) ∘L χ'‖ ≤ M

theorem NeckPert.cpt {T T₀ : FredholmOp E F} {Q : F →L[ℝ] E} {M : ℝ} {κ : E →L[ℝ] F} {χ : E →L[ℝ] E} {χ' : F →L[ℝ] F} {S : FredholmOp E F} (h : NeckPert T T₀ Q M κ χ χ' S) : Cpt T S := by
  have : S.1 - T.1 = κ := ContinuousLinearMap.ext fun e => by rw [_root_.sub_apply, h.op, add_sub_cancel_left]
  change IsCompactOperator (S.1 - T.1); rw [this]; exact h.isCompact

/-- The estimate for `κ (G - Q) χ'`. -/
theorem NeckPert.norm_le {𝒮 : Stab E F C K} {T T₀ : FredholmOp E F} (h : 𝒮.Good T) {Q : F →L[ℝ] E} (hQ : ∀ e, Q (T₀.1 e) = e) (hQ' : ∀ f, T₀.1 (Q f) = f) {κ : E →L[ℝ] F} {χ : E →L[ℝ] E} {χ' : F →L[ℝ] F} (hr : κ ∘L χ = κ) :
    ‖(κ ∘L (Stab.G h - Q)) ∘L χ'‖ ≤ ‖κ‖ * ((‖Q‖ + ‖Q ∘L (T₀.1 - T.1) ∘L Stab.G h‖) * ‖(T₀.1 - T.1) ∘L Q ∘L χ'‖ + ‖χ ∘L (Q ∘L (T₀.1 - T.1) ∘L Stab.H h)‖ * ‖𝒮.π ∘L Q‖ * ‖χ'‖ + ‖χ ∘L (Q ∘L 𝒮.c)‖ * ‖Stab.g h‖ * ‖χ'‖) := by
  set m := T₀.1 - T.1 with hm
  have hκ : ∀ e, κ (χ e) = κ e := fun e => DFunLike.congr_fun hr e
  have e1 : ∀ f, Stab.G h f - Q f = Q (m (Stab.G h f)) - Q (𝒮.c (Stab.g h f)) := fun f => by
    have a := congrArg Q (Stab.T_G h f)
    rw [map_add] at a
    rw [hm, _root_.sub_apply, map_sub, hQ, ← a]; abel
  have e2 : ∀ f, Stab.G h f - Q f = Stab.G h (m (Q f)) - Stab.H h (𝒮.π (Q f)) := fun f => by
    have a := Stab.G_T h (Q f)
    rw [hm, _root_.sub_apply, map_sub, hQ', eq_sub_of_add_eq a]; abel
  have e3 : (κ ∘L (Stab.G h - Q)) ∘L χ' = κ ∘L ((Q + Q ∘L m ∘L Stab.G h) ∘L (m ∘L Q ∘L χ') - ((χ ∘L (Q ∘L m ∘L Stab.H h)) ∘L (𝒮.π ∘L Q)) ∘L χ' - ((χ ∘L (Q ∘L 𝒮.c)) ∘L Stab.g h) ∘L χ') := ContinuousLinearMap.ext fun x => by
    change κ (Stab.G h (χ' x) - Q (χ' x)) = κ (Q (m (Q (χ' x))) + Q (m (Stab.G h (m (Q (χ' x))))) - χ (Q (m (Stab.H h (𝒮.π (Q (χ' x)))))) - χ (Q (𝒮.c (Stab.g h (χ' x)))))
    have e4 : Stab.G h (χ' x) = Q (χ' x) + (Stab.G h (m (Q (χ' x))) - Stab.H h (𝒮.π (Q (χ' x)))) := by rw [← e2]; abel
    rw [e1 (χ' x), e4]
    simp only [map_sub, map_add, hκ]; abel
  rw [e3]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))

/-- **The two transports agree for operators which are changed far out in a neck.** -/
theorem NeckPert.eventually_move_eq_tr (𝒮 : Stab E F C K) {T T₀ : FredholmOp E F} (h : 𝒮.Good T) {Q : F →L[ℝ] E} (hQ : ∀ e, Q (T₀.1 e) = e) (hQ' : ∀ f, T₀.1 (Q f) = f) {ι : Type*} {l : Filter ι} {M : ℝ} {κ : ι → E →L[ℝ] F} {χ : ι → E →L[ℝ] E}
    {χ' : ι → F →L[ℝ] F} {S : ι → FredholmOp E F} (hN : ∀ᶠ i in l, NeckPert T T₀ Q M (κ i) (χ i) (χ' i) (S i)) (hχ : ∀ e, Tendsto (fun i => χ i e) l (𝓝 0)) (hm : Tendsto (fun i => ‖(T₀.1 - T.1) ∘L Q ∘L χ' i‖) l (𝓝 0)) :
    ∀ᶠ i in l, ∃ (h' : 𝒮.Good (S i)) (k : Cpt T (S i)), ∀ r, Stab.move h h' r = tr k r := by
  set B := 1 + |M|
  have hB : 0 < B := by positivity
  have t1 := tendsto_comp_finite hχ (Q ∘L (T₀.1 - T.1) ∘L Stab.H h)
  have t2 := tendsto_comp_finite hχ (Q ∘L 𝒮.c)
  have t3 : Tendsto (fun i => B * (|M| * ((‖Q‖ + ‖Q ∘L (T₀.1 - T.1) ∘L Stab.G h‖) * ‖(T₀.1 - T.1) ∘L Q ∘L χ' i‖ + ‖χ i ∘L (Q ∘L (T₀.1 - T.1) ∘L Stab.H h)‖ * ‖𝒮.π ∘L Q‖ * |M| + ‖χ i ∘L (Q ∘L 𝒮.c)‖ * ‖Stab.g h‖ * |M|))) l (𝓝 0) := by
    have := ((((hm.const_mul (‖Q‖ + ‖Q ∘L (T₀.1 - T.1) ∘L Stab.G h‖)).add ((t1.mul_const ‖𝒮.π ∘L Q‖).mul_const |M|)).add ((t2.mul_const ‖Stab.g h‖).mul_const |M|)).const_mul |M|).const_mul B
    simpa using this
  filter_upwards [hN, t3.eventually_lt_const one_pos] with i hi hlt
  obtain ⟨S₀, s1, s2, W, w1, w2, w3⟩ := hi.unit
  have a1 : ‖κ i‖ ≤ |M| := hi.norm_κ.trans (le_abs_self M)
  have a2 : ‖χ' i‖ ≤ |M| := hi.norm_χ'.trans (le_abs_self M)
  have hl : ∀ e, χ' i (κ i e) = κ i e := fun e => DFunLike.congr_fun hi.left e
  let V : F →L[ℝ] F := 1 - (κ i ∘L W) ∘L χ' i
  have hV : ‖V‖ ≤ B := by
    exact (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le (w3.trans (le_abs_self M)))
  have q1 : (1 + χ' i * (κ i ∘L Q)) * (T₀.1 ∘L W) = 1 := ContinuousLinearMap.ext fun x => by
    change T₀.1 (W x) + χ' i (κ i (Q (T₀.1 (W x)))) = x
    rw [hl, hQ, ← s1, w1]
  have q2 : (T₀.1 ∘L W) * (1 + χ' i * (κ i ∘L Q)) = 1 := ContinuousLinearMap.ext fun x => by
    change T₀.1 (W (x + χ' i (κ i (Q x)))) = x
    have : x + κ i (Q x) = S₀.1 (Q x) := by rw [s1, hQ']
    rw [hl, this, w2, hQ']
  have q3 := swap_inverse q1 q2
  have eV : (1 - (κ i ∘L Q) * (T₀.1 ∘L W) * χ' i : F →L[ℝ] F) = V := ContinuousLinearMap.ext fun x => by
    change x - κ i (Q (T₀.1 (W (χ' i x)))) = x - κ i (W (χ' i x)); rw [hQ]
  rw [eV] at q3
  have small : ‖V‖ * ‖(κ i ∘L (Stab.G h - Q)) ∘L χ' i‖ < 1 := by
    refine lt_of_le_of_lt (mul_le_mul hV ((NeckPert.norm_le h hQ hQ' hi.right).trans ?_) (norm_nonneg _) hB.le) hlt
    gcongr
  have u := UnitTr.op_of_isUnit h hi.isCompact hi.op s1 s2 hQ (fun τ => isUnit_of_small hi.left q3.1 q3.2 small τ)
  exact ⟨u.choose_spec.choose, hi.cpt, fun r => Stab.move_eq_tr hi.cpt u h _ r⟩

end SFT.Orientation
