import SFT.Orientation.SurfaceEnds

/-!
# The inverses of the changed models of a neck

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3–4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11 and §18.3.

A change `K` of the model `D` of a neck (`ModelChange`) sees only the neck, and the inverse of `D + K` is bounded there. Both the bound and the property do not depend on the length of the neck when they are given by constants. Here:

* **`ModelChange.exists_inv_bound`**: the inverse `G` of `D + K` is bounded on the whole space, by a constant which depends only on the bounds of `D⁻¹`, of `K`, of the cut-off operator and of `K G` in the neck. For `G = Q - (G ψ') K Q`, `Q = D⁻¹`.
* `exists_inv_add`: an operator near an isomorphism is one, with twice the bound for the inverse.
* **`ModelChange.exists_of_near`**: if `K` is a change of the model `D`, it is one of every model `D'` near `D`; how near, and the new constant, depend only on the bounds. So one model serves for a family of models which depends continuously on parameters, for all lengths of the neck.
-/

set_option autoImplicit false

open Set Function Filter Topology

noncomputable section

namespace SFT.Orientation

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **An operator near an isomorphism**: if `G` is the inverse of `A` and `‖G‖ ≤ C`, `‖E‖ ≤ ε` with `2 C ε ≤ 1`, then `A + E` has an inverse with the bound `2 C`. -/
theorem exists_inv_add {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] {A E : Z →L[ℝ] Y} {G : Y →L[ℝ] Z} (h1 : ∀ v, G (A v) = v) (h2 : ∀ f, A (G f) = f) {C ε : ℝ} (hC : ‖G‖ ≤ C) (hE : ‖E‖ ≤ ε) (hε : 2 * (C * ε) ≤ 1) :
    ∃ G' : Y →L[ℝ] Z, (∀ v, G' (A v + E v) = v) ∧ (∀ f, A (G' f) + E (G' f) = f) ∧ ‖G'‖ ≤ 2 * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  have hb : ‖G ∘L E‖ ≤ 1 / 2 := ((G.opNorm_comp_le E).trans (mul_le_mul hC hE (norm_nonneg _) hC0)).trans (by linarith)
  have hlt : ‖-(G ∘L E)‖ < 1 := by rw [norm_neg]; linarith
  let u : (Z →L[ℝ] Z)ˣ := Units.oneSub (-(G ∘L E)) hlt
  have hu : ∀ v, (u : Z →L[ℝ] Z) v = v + G (E v) := fun v => by
    change (1 - -(G ∘L E)) v = _
    rw [sub_neg_eq_add]; rfl
  have u1 : ∀ v, ((u⁻¹ : (Z →L[ℝ] Z)ˣ) : Z →L[ℝ] Z) ((u : Z →L[ℝ] Z) v) = v := fun v => congrArg (fun L : Z →L[ℝ] Z => L v) (Units.inv_mul u)
  have u2 : ∀ v, (u : Z →L[ℝ] Z) (((u⁻¹ : (Z →L[ℝ] Z)ˣ) : Z →L[ℝ] Z) v) = v := fun v => congrArg (fun L : Z →L[ℝ] Z => L v) (Units.mul_inv u)
  refine ⟨((u⁻¹ : (Z →L[ℝ] Z)ˣ) : Z →L[ℝ] Z) ∘L G, fun v => ?_, fun f => ?_, ?_⟩
  · change ((u⁻¹ : (Z →L[ℝ] Z)ˣ) : Z →L[ℝ] Z) (G (A v + E v)) = v
    rw [map_add, h1, ← hu, u1]
  · change A (((u⁻¹ : (Z →L[ℝ] Z)ˣ) : Z →L[ℝ] Z) (G f)) + E (((u⁻¹ : (Z →L[ℝ] Z)ˣ) : Z →L[ℝ] Z) (G f)) = f
    set w := ((u⁻¹ : (Z →L[ℝ] Z)ˣ) : Z →L[ℝ] Z) (G f)
    have h3 : w + G (E w) = G f := (hu w).symm.trans (u2 (G f))
    have h4 := congrArg A h3
    rwa [map_add, h2, h2] at h4
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
    change ‖((u⁻¹ : (Z →L[ℝ] Z)ˣ) : Z →L[ℝ] Z) (G f)‖ ≤ _
    set w := ((u⁻¹ : (Z →L[ℝ] Z)ˣ) : Z →L[ℝ] Z) (G f)
    have h3 : w + G (E w) = G f := (hu w).symm.trans (u2 (G f))
    have h4 : ‖w‖ ≤ ‖G f‖ + ‖G (E w)‖ := by rw [← h3]; simpa using norm_sub_le (w + G (E w)) (G (E w))
    have h5 : ‖G (E w)‖ ≤ 1 / 2 * ‖w‖ := ((G ∘L E).le_opNorm w).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    have h6 : ‖G f‖ ≤ C * ‖f‖ := (G.le_opNorm f).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
    linarith

variable {D : (X × W) →L[ℝ] Y} {ψ : X →L[ℝ] X} {ψ' : Y →L[ℝ] Y} {M : ℝ} {K : (X × W) →L[ℝ] Y}

/-- **The inverse of a changed model is bounded on the whole space.** With `Q = D⁻¹`, `‖Q‖ ≤ q`, `‖ψ'‖ ≤ m`: `‖(D + K)⁻¹‖ ≤ q (1 + q (m + M) M)`. -/
theorem ModelChange.exists_inv_bound (hK : ModelChange D ψ ψ' M K) {Q : Y →L[ℝ] (X × W)} (h1 : ∀ v, Q (D v) = v) (h2 : ∀ f, D (Q f) = f) {q m : ℝ} (hq : ‖Q‖ ≤ q) (hm : ‖ψ'‖ ≤ m) :
    ∃ G : Y →L[ℝ] (X × W), (∀ v, G (D v + K v) = v) ∧ (∀ f, D (G f) + K (G f) = f) ∧ ‖G‖ ≤ q * (1 + q * (m + M) * M) := by
  obtain ⟨G, g1, g2, g3⟩ := hK.inv
  have q0 : 0 ≤ q := (norm_nonneg _).trans hq
  have m0 : 0 ≤ m := (norm_nonneg _).trans hm
  have M0 : 0 ≤ M := (norm_nonneg _).trans hK.norm_K
  -- in the neck
  have e1 : G ∘L ψ' = Q ∘L (ψ' - (K ∘L G) ∘L ψ') := ContinuousLinearMap.ext fun f => by
    change G (ψ' f) = Q (ψ' f - K (G (ψ' f)))
    have h3 := congrArg Q (eq_sub_of_add_eq (g2 (ψ' f)))
    rwa [h1] at h3
  have b1 : ‖G ∘L ψ'‖ ≤ q * (m + M) := by
    rw [e1]
    exact (Q.opNorm_comp_le _).trans (mul_le_mul hq ((norm_sub_le _ _).trans (add_le_add hm g3)) (norm_nonneg _) q0)
  -- everywhere
  have e2 : G = Q - (G ∘L ψ') ∘L K ∘L Q := ContinuousLinearMap.ext fun f => by
    change G f = Q f - G (ψ' (K (Q f)))
    have h3 := g1 (Q f)
    rw [hK.left]
    rw [h2, map_add] at h3
    exact eq_sub_of_add_eq h3
  refine ⟨G, g1, g2, ?_⟩
  have b2 : ‖(G ∘L ψ') ∘L K ∘L Q‖ ≤ q * (m + M) * (M * q) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul b1 ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hK.norm_K hq (norm_nonneg _) M0)) (norm_nonneg _) (by positivity))
  calc ‖G‖ = ‖Q - (G ∘L ψ') ∘L K ∘L Q‖ := congrArg norm e2
    _ ≤ q + q * (m + M) * (M * q) := (norm_sub_le _ _).trans (add_le_add hq b2)
    _ = _ := by ring

/-- **A change of one model is a change of all models near it.** The constants `ε` and `M'` depend only on the bounds `q` for `D⁻¹`, `m` for the cut-off operator and `M`; they do not depend on the operators. -/
theorem ModelChange.exists_of_near (q m M : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∃ M' : ℝ, ∀ {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {D D' : (X × W) →L[ℝ] Y} {ψ : X →L[ℝ] X} {ψ' : Y →L[ℝ] Y} {K : (X × W) →L[ℝ] Y} {Q : Y →L[ℝ] (X × W)}, (∀ v, Q (D v) = v) → (∀ f, D (Q f) = f) → ‖Q‖ ≤ q → ‖ψ'‖ ≤ m → ModelChange D ψ ψ' M K → ‖D' - D‖ ≤ ε → ModelChange D' ψ ψ' M' K := by
  set C := |q * (1 + q * (m + M) * M)| + 1 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨1 / (2 * C), by positivity, max M (M * (2 * C) * m), fun {X Y W} _ _ _ _ _ _ _ _ D D' ψ ψ' K Q h1 h2 hq hm hK hD => ?_⟩
  have m0 : 0 ≤ m := (norm_nonneg _).trans hm
  have M0 : 0 ≤ M := (norm_nonneg _).trans hK.norm_K
  obtain ⟨G, g1, g2, g3⟩ := hK.exists_inv_bound h1 h2 hq hm
  obtain ⟨G', k1, k2, k3⟩ := exists_inv_add (A := D + K) (E := D' - D) (G := G) g1 g2 (C := C) (g3.trans ((le_abs_self _).trans (by linarith))) hD (by rw [mul_one_div, mul_div_assoc', div_le_one (by positivity)])
  have e : ∀ v, (D + K) v + (D' - D) v = D' v + K v := fun v => by
    change D v + K v + (D' v - D v) = _; abel
  refine ⟨hK.right, hK.left, hK.norm_K.trans (le_max_left _ _), G', fun v => by rw [← e]; exact k1 v, fun f => by rw [← e]; exact k2 f, ?_⟩
  refine le_trans ?_ (le_max_right _ _)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hK.norm_K k3 (norm_nonneg _) M0)) hm (norm_nonneg _) (by positivity))

/-- **No change**: for a neck which is not glued the change is `0`. -/
theorem ModelChange.zero {Q : Y →L[ℝ] (X × W)} (h1 : ∀ v, Q (D v) = v) (h2 : ∀ f, D (Q f) = f) (ψ : X →L[ℝ] X) (ψ' : Y →L[ℝ] Y) : ModelChange D ψ ψ' 0 0 where
  right := fun _ => rfl
  left := fun _ => map_zero _
  norm_K := norm_zero.le
  inv := ⟨Q, fun v => by rw [_root_.zero_apply, add_zero, h1], fun f => by rw [_root_.zero_apply, add_zero, h2], by rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.zero_comp, norm_zero]⟩

/-- The constant may be enlarged. -/
theorem ModelChange.mono (hK : ModelChange D ψ ψ' M K) {M' : ℝ} (h : M ≤ M') : ModelChange D ψ ψ' M' K := by
  obtain ⟨G, g1, g2, g3⟩ := hK.inv
  exact ⟨hK.right, hK.left, hK.norm_K.trans h, G, g1, g2, g3.trans h⟩

end SFT.Orientation
