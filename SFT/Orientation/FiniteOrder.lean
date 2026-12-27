import SFT.Orientation.GlueLaws

/-!
# Symmetries of finite order of a Fredholm operator

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, Lemma 1.8.8 and Remark 1.9.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Definition 15.3.

Let `T A = Γ T` for isomorphisms `A`, `Γ` with `A^k = 1`, `Γ^k = 1`, `k ≥ 1`. The pair acts on `ker T` and `coker T`. The eigenvalues other than `±1` come in pairs with the product `1`, so on a real space `V` of finite dimension a map of finite order has a determinant of the sign `(-1)^{dim V - dim V^A}`.

* `det_sign_of_finite_order`: this sign.
* `conjOr_finite_order`: `(A, Γ)` acts on the orientations of `T` by the parity of `dim ker T - dim (ker T)^A` and `dim coker T - dim (coker T)^Γ`.
* **`conjOr_cover`**: if `T W = W' T'`, where `W`, `W'` are injective with the fixed spaces of `A`, `Γ` as images, then `(A, Γ)` acts by `(-1)^{ind T + ind T'}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module Polyfold Function

noncomputable section

namespace SFT.Orientation

/-! ## 1. The determinant of a map of finite order -/

section Det

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A nonnegative eigenvalue of a map of finite order is `1`. -/
theorem eigen_one_of_finite_order {g : V →ₗ[ℝ] V} {k : ℕ} (hk : 0 < k) (hg : g ^ k = 1) {c : ℝ} (hc : 0 ≤ c) {v : V} (hv : v ≠ 0) (h : g v = c • v) : c = 1 := by
  have h1 : ∀ m : ℕ, (g ^ m) v = c ^ m • v := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ]
  have h2 := h1 k
  rw [hg, Module.End.one_apply] at h2
  have h3 : (c ^ k - 1) • v = 0 := by rw [sub_smul, one_smul, ← h2, sub_self]
  have h4 : c ^ k = 1 := by
    rcases smul_eq_zero.1 h3 with h | h
    · linarith
    · exact absurd h hv
  exact (pow_eq_one_iff_of_nonneg hc hk.ne').1 h4

/-- Without fixed vectors the sign of the determinant is `(-1)^{dim V}`. -/
theorem det_sign_of_no_fixed {g : V →ₗ[ℝ] V} {k : ℕ} (hk : 0 < k) (hg : g ^ k = 1) (h0 : ∀ v, g v = v → v = 0) : 0 < (-1 : ℝ) ^ finrank ℝ V * LinearMap.det g := by
  let f : ℝ → ℝ := fun s => (-1 : ℝ) ^ finrank ℝ V * LinearMap.det ((1 - s) • g - s • (1 : V →ₗ[ℝ] V))
  have hf : Continuous f := by
    let b := finBasis ℝ V
    have e : ∀ s : ℝ, LinearMap.det ((1 - s) • g - s • (1 : V →ₗ[ℝ] V)) = ((1 - s) • LinearMap.toMatrix b b g - s • (1 : Matrix _ _ ℝ)).det := fun s => by
      rw [← LinearMap.det_toMatrix b, map_sub, map_smul, map_smul, LinearMap.toMatrix_one]
    simp only [f, e]
    fun_prop
  have hne : ∀ s ∈ Set.Icc (0 : ℝ) 1, f s ≠ 0 := fun s hs h => by
    have h1 : LinearMap.det ((1 - s) • g - s • (1 : V →ₗ[ℝ] V)) = 0 := (mul_eq_zero.1 h).resolve_left (negOne_pow_ne _)
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h1).ne'
    have h2 : (1 - s) • g v = s • v := sub_eq_zero.1 hv
    rcases eq_or_lt_of_le hs.2 with h3 | h3
    · rw [h3, sub_self, zero_smul, one_smul] at h2; exact hv0 h2.symm
    · have h4 : 0 < 1 - s := by linarith
      have h5 : g v = (s / (1 - s)) • v := by rw [div_eq_inv_mul, mul_smul, ← h2, smul_smul, inv_mul_cancel₀ h4.ne', one_smul]
      have h6 := eigen_one_of_finite_order hk hg (div_nonneg hs.1 h4.le) hv0 h5
      rw [h6, one_smul] at h5
      exact hv0 (h0 v h5)
  have h1 : 0 < f 1 := by
    have e : (1 - (1 : ℝ)) • g - (1 : ℝ) • (1 : V →ₗ[ℝ] V) = (-1 : ℝ) • (1 : V →ₗ[ℝ] V) := by rw [sub_self, zero_smul, one_smul, zero_sub, neg_one_smul]
    simp only [f, e, LinearMap.det_smul]
    rw [show LinearMap.det (1 : V →ₗ[ℝ] V) = 1 from map_one _, mul_one, ← pow_add, (Even.add_self _).neg_one_pow]; exact one_pos
  have h2 : 0 < f 0 := by
    by_contra h
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc zero_le_one hf.continuousOn ⟨not_lt.1 h, h1.le⟩
    exact hne s hs hs0
  have e : (1 - (0 : ℝ)) • g - (0 : ℝ) • (1 : V →ₗ[ℝ] V) = g := by rw [sub_zero, one_smul, zero_smul, sub_zero]
  simpa only [f, e] using h2

/-- The fixed vectors. -/
abbrev fixedSpace (g : V →ₗ[ℝ] V) : Submodule ℝ V := LinearMap.ker (g - 1)

theorem mem_fixedSpace {g : V →ₗ[ℝ] V} {v : V} : v ∈ fixedSpace g ↔ g v = v := by rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]

/-- **The sign of the determinant of a map of finite order** is `(-1)^{dim V + dim V^g}`. -/
theorem det_sign_of_finite_order {g : V →ₗ[ℝ] V} {k : ℕ} (hk : 0 < k) (hg : g ^ k = 1) : 0 < (-1 : ℝ) ^ (finrank ℝ V + finrank ℝ (fixedSpace g)) * LinearMap.det g := by
  set p := fixedSpace g
  have hp : p ≤ p.comap g := fun v hv => by
    have h := mem_fixedSpace.1 hv
    change g v ∈ p; rw [h]; exact hv
  have e := LinearMap.det_eq_det_mul_det p g hp
  have e1 : (g.restrict (fun v hv => hp hv) : p →ₗ[ℝ] p) = 1 := by ext v; exact mem_fixedSpace.1 v.2
  rw [e1, map_one, one_mul] at e
  have h1 : p.mapQ p g hp ^ k = 1 := by
    have h : ∀ m : ℕ, ∀ v, (p.mapQ p g hp ^ m) (p.mkQ v) = p.mkQ ((g ^ m) v) := fun m => by
      induction m with
      | zero => exact fun v => rfl
      | succ m ih => intro v; rw [pow_succ', pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply]; rfl
    refine LinearMap.ext fun x => ?_
    obtain ⟨v, rfl⟩ := p.mkQ_surjective x
    rw [h, hg]; rfl
  have h2 : ∀ x, p.mapQ p g hp x = x → x = 0 := fun x hx => by
    obtain ⟨v, rfl⟩ := p.mkQ_surjective x
    have h3 : g v - v ∈ p := (Submodule.Quotient.eq p).1 hx
    have h4 := mem_fixedSpace.1 h3
    have h5 : ∀ m : ℕ, (g ^ m) v = v + (m : ℝ) • (g v - v) := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, map_add, map_smul, h4]; push_cast; module
    have h6 := h5 k
    rw [hg, Module.End.one_apply, left_eq_add, smul_eq_zero] at h6
    have h7 : g v = v := sub_eq_zero.1 (h6.resolve_left (Nat.cast_ne_zero.2 hk.ne'))
    exact (Submodule.Quotient.mk_eq_zero p).2 (mem_fixedSpace.2 h7)
  have key := det_sign_of_no_fixed hk h1 h2
  rw [e, ← Submodule.finrank_quotient_add_finrank p, add_assoc, pow_add, (Even.add_self _).neg_one_pow, mul_one]
  exact key

end Det

/-! ## 2. The action on orientations -/

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F']

/-- `(u) ⊗ (v)*` for `u = c u'`, `v = c' v'`. -/
theorem smul_tmul_dualVec {L L' : Type*} [AddCommGroup L] [Module ℝ L] [AddCommGroup L'] [Module ℝ L'] {u u' : L} {v v' : L'} {c c' : ℝ} (hc : c' ≠ 0) (hu : u = c • u') (hv : v = c' • v') :
    (u ⊗ₜ[ℝ] dualVec v : TensorProduct ℝ L _) = (c * c'⁻¹) • (u' ⊗ₜ[ℝ] dualVec v') := by
  rw [hu, hv, dualVec_smul_of_ne_zero v' hc, TensorProduct.smul_tmul_smul]

/-- The wedge of the images of a basis. -/
theorem wedge_comp_equiv {M : Type*} [AddCommGroup M] [Module ℝ M] {k : ℕ} (b : Basis (Fin k) ℝ M) (g : M →ₗ[ℝ] M) (h h' : k = finrank ℝ M) : wedge (g ∘ b) h = LinearMap.det g • wedge b h' := by
  rw [wedge_eq_det_smul' b (g ∘ b) h, ← LinearMap.det_toMatrix b g, Basis.det_apply]
  exact congrArg (fun N : Matrix (Fin k) (Fin k) ℝ => N.det • wedge b h') (Matrix.ext fun i j => by rw [Basis.toMatrix_apply, LinearMap.toMatrix_apply]; rfl)

variable {T : FredholmOp E F} {A : E ≃L[ℝ] E} {Γ : F ≃L[ℝ] F}

/-- The action on `det T` by the determinants on the kernel and on the cokernel. -/
theorem conjDet_self (e : ∀ v, T.1 (A v) = Γ (T.1 v)) (x : DetFiber T) :
    conjDetFiber A Γ e x = (LinearMap.det (conjKerEquiv A Γ e : Ker T →ₗ[ℝ] Ker T) * (LinearMap.det (conjCokerEquiv A Γ e : Coker T →ₗ[ℝ] Coker T))⁻¹) • x := by
  refine (exists_eq_smul_stdVec T x).elim fun c hx => ?_
  have key : conjDetFiber A Γ e (stdVec T) = (LinearMap.det (conjKerEquiv A Γ e : Ker T →ₗ[ℝ] Ker T) * (LinearMap.det (conjCokerEquiv A Γ e : Coker T →ₗ[ℝ] Coker T))⁻¹) • stdVec T :=
    (conj_vec _ _ e (finBasis ℝ (Ker T)) rfl (finBasis ℝ (Coker T)).linearIndependent rfl).trans
      (smul_tmul_dualVec (LinearEquiv.isUnit_det' (conjCokerEquiv A Γ e)).ne_zero (wedge_comp_equiv _ _ _ _) (wedge_comp_equiv _ _ _ _))
  rw [hx, map_smul, key, smul_comm]

/-- If the product of the two determinants has the sign `(-1)^m`, then `(A, Γ)` acts by `(-1)^m`. -/
theorem conjOr_self (e : ∀ v, T.1 (A v) = Γ (T.1 v)) {m : ℕ} (h : 0 < (-1 : ℝ) ^ m * (LinearMap.det (conjKerEquiv A Γ e : Ker T →ₗ[ℝ] Ker T) * LinearMap.det (conjCokerEquiv A Γ e : Coker T →ₗ[ℝ] Coker T))) (r : Or T) :
    conjOr A Γ e r = sgn m r := by
  induction r using Module.Ray.ind with
  | h x hx =>
    rw [← ray_sign_smul _ hx (smul_ne_zero (negOne_pow_ne _) hx)]
    set a := LinearMap.det (conjKerEquiv A Γ e : Ker T →ₗ[ℝ] Ker T)
    set b := LinearMap.det (conjCokerEquiv A Γ e : Coker T →ₗ[ℝ] Coker T)
    have hb : b ≠ 0 := fun h0 => by rw [h0, mul_zero, mul_zero] at h; exact lt_irrefl _ h
    have h1 : 0 < (-1 : ℝ) ^ m * (a * b⁻¹) := by
      have h2 : (-1 : ℝ) ^ m * (a * b⁻¹) = (-1 : ℝ) ^ m * (a * b) * (b⁻¹ * b⁻¹) := by field_simp
      rw [h2]; exact mul_pos h (mul_self_pos.2 (inv_ne_zero hb))
    have h2 : conjDetFiber A Γ e x = ((-1 : ℝ) ^ m * (a * b⁻¹)) • ((-1 : ℝ) ^ m • x) := by
      rw [conjDet_self e x, smul_smul, mul_right_comm, ← pow_add, (Even.add_self m).neg_one_pow, one_mul]
    have h3 := smul_ne_zero h1.ne' (smul_ne_zero (negOne_pow_ne m) hx)
    refine (ray_congr h2 ((LinearEquiv.map_ne_zero_iff _).2 hx) h3).trans ?_
    exact (ray_eq_iff h3 _).2 (SameRay.sameRay_pos_smul_left _ h1)

/-- The fixed vectors in the kernel. -/
abbrev kerFixed (e : ∀ v, T.1 (A v) = Γ (T.1 v)) : Submodule ℝ (Ker T) := fixedSpace (conjKerEquiv A Γ e : Ker T →ₗ[ℝ] Ker T)

/-- The fixed vectors in the cokernel. -/
abbrev cokerFixed (e : ∀ v, T.1 (A v) = Γ (T.1 v)) : Submodule ℝ (Coker T) := fixedSpace (conjCokerEquiv A Γ e : Coker T →ₗ[ℝ] Coker T)

/-- **A symmetry of finite order** acts on the orientations by the parity of the number of non-fixed directions. -/
theorem conjOr_finite_order (e : ∀ v, T.1 (A v) = Γ (T.1 v)) {k : ℕ} (hk : 0 < k) (hA : ∀ v, A^[k] v = v) (hΓ : ∀ v, Γ^[k] v = v) (r : Or T) :
    conjOr A Γ e r = sgn (par T + (finrank ℝ (kerFixed e) + finrank ℝ (cokerFixed e))) r := by
  have h1 : (conjKerEquiv A Γ e : Ker T →ₗ[ℝ] Ker T) ^ k = 1 := by
    have h : ∀ (m : ℕ) (v : Ker T), (((conjKerEquiv A Γ e : Ker T →ₗ[ℝ] Ker T) ^ m) v : E) = A^[m] v := fun m => by
      induction m with
      | zero => exact fun v => rfl
      | succ m ih => intro v; rw [pow_succ', Module.End.mul_apply, iterate_succ_apply', ← ih]; rfl
    exact LinearMap.ext fun v => Subtype.ext ((h k v).trans (hA v))
  have h2 : (conjCokerEquiv A Γ e : Coker T →ₗ[ℝ] Coker T) ^ k = 1 := by
    have h : ∀ (m : ℕ) (y : F), ((conjCokerEquiv A Γ e : Coker T →ₗ[ℝ] Coker T) ^ m) (Submodule.Quotient.mk y) = Submodule.Quotient.mk (Γ^[m] y) := fun m => by
      induction m with
      | zero => exact fun v => rfl
      | succ m ih => intro v; rw [pow_succ', Module.End.mul_apply, iterate_succ_apply', ih]; rfl
    refine LinearMap.ext fun x => ?_
    induction x using Submodule.Quotient.induction_on with
    | H y => rw [h, hΓ]; rfl
  refine conjOr_self e ?_ r
  have h3 := mul_pos (det_sign_of_finite_order hk h1) (det_sign_of_finite_order hk h2)
  rw [par, show finrank ℝ (Ker T) + finrank ℝ (Coker T) + (finrank ℝ (kerFixed e) + finrank ℝ (cokerFixed e)) = (finrank ℝ (Ker T) + finrank ℝ (kerFixed e)) + (finrank ℝ (Coker T) + finrank ℝ (cokerFixed e)) by ring, pow_add]
  linarith [h3]

/-! ## 3. The operator on the fixed vectors -/

/-- The mean over the powers of a map of finite order. -/
def meanL {X : Type*} [AddCommGroup X] [Module ℝ X] (k : ℕ) (A : X →ₗ[ℝ] X) : X →ₗ[ℝ] X := (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, A ^ j

section Mean

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {k : ℕ} {A : X →ₗ[ℝ] X}

theorem map_meanL (hA : A ^ k = 1) (v : X) : A (meanL k A v) = meanL k A v := by
  have h1 : A * ∑ j ∈ Finset.range k, A ^ j = ∑ j ∈ Finset.range k, A ^ j := by
    have e1 := Finset.sum_range_succ (fun j => A ^ j) k
    have e2 := Finset.sum_range_succ' (fun j => A ^ j) k
    rw [e1, hA, pow_zero] at e2
    rw [Finset.mul_sum, add_right_cancel e2]
    exact Finset.sum_congr rfl fun j _ => (pow_succ' A j).symm
  have h2 := congrArg (fun L : X →ₗ[ℝ] X => (k : ℝ)⁻¹ • L v) h1
  simp only [Module.End.mul_apply] at h2
  rw [meanL, LinearMap.smul_apply, map_smul]; exact h2

theorem meanL_of_fixed (hk : 0 < k) {v : X} (h : A v = v) : meanL k A v = v := by
  have h1 : ∀ j : ℕ, (A ^ j) v = v := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, h]
  rw [meanL, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hk.ne'), one_smul]

theorem comm_meanL {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {B : Y →ₗ[ℝ] Y} {L : X →ₗ[ℝ] Y} (h : ∀ v, L (A v) = B (L v)) (v : X) : L (meanL k A v) = meanL k B (L v) := by
  have h1 : ∀ j : ℕ, ∀ v, L ((A ^ j) v) = (B ^ j) (L v) := fun j => by
    induction j with
    | zero => exact fun v => rfl
    | succ j ih => intro v; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]
  rw [meanL, meanL, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => h1 j v)

end Mean

variable {T' : FredholmOp E' F'} {W : E' →ₗ[ℝ] E} {W' : F' →ₗ[ℝ] F}

theorem pow_of_iterate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : X ≃L[ℝ] X} {k : ℕ} (h : ∀ v, A^[k] v = v) : (A.toLinearEquiv : X →ₗ[ℝ] X) ^ k = 1 := by
  have h1 : ∀ (m : ℕ) (v : X), ((A.toLinearEquiv : X →ₗ[ℝ] X) ^ m) v = A^[m] v := fun m => by
    induction m with
    | zero => exact fun v => rfl
    | succ m ih => intro v; rw [pow_succ', Module.End.mul_apply, iterate_succ_apply', ih]; rfl
  exact LinearMap.ext fun v => (h1 k v).trans (h v)

/-- `ker T'` is the space of fixed vectors of `ker T`. -/
theorem finrank_kerFixed (e : ∀ v, T.1 (A v) = Γ (T.1 v)) (hW : Injective W) (hW' : Injective W') (rW : ∀ v, A v = v ↔ v ∈ LinearMap.range W) (h : ∀ v, T.1 (W v) = W' (T'.1 v)) : finrank ℝ (kerFixed e) = finrank ℝ (Ker T') := by
  let f : Ker T' →ₗ[ℝ] kerFixed e :=
    { toFun := fun v => ⟨⟨W v, by rw [LinearMap.mem_ker]; exact (h v).trans (by rw [show T'.1 v = 0 from v.2, map_zero])⟩, mem_fixedSpace.2 (Subtype.ext ((rW _).2 ⟨v, rfl⟩))⟩
      map_add' := fun u v => Subtype.ext (Subtype.ext (map_add W _ _))
      map_smul' := fun c v => Subtype.ext (Subtype.ext (map_smul W _ _)) }
  refine (LinearEquiv.ofBijective f ⟨fun u v huv => Subtype.ext (hW (congrArg (fun x : kerFixed e => (x.1.1 : E)) huv)), fun x => ?_⟩).finrank_eq.symm
  obtain ⟨v, hv⟩ := (rW x.1.1).1 (congrArg Subtype.val (mem_fixedSpace.1 x.2))
  exact ⟨⟨v, hW' (by rw [map_zero]; refine (h v).symm.trans ?_; rw [hv]; exact x.1.2)⟩, Subtype.ext (Subtype.ext hv)⟩

/-- `coker T'` is the space of fixed vectors of `coker T`. -/
theorem finrank_cokerFixed (e : ∀ v, T.1 (A v) = Γ (T.1 v)) {k : ℕ} (hk : 0 < k) (hA : ∀ v, A^[k] v = v) (hΓ : ∀ v, Γ^[k] v = v) (hW' : Injective W') (rW : ∀ v, A v = v ↔ v ∈ LinearMap.range W) (rW' : ∀ v, Γ v = v ↔ v ∈ LinearMap.range W')
    (h : ∀ v, T.1 (W v) = W' (T'.1 v)) : finrank ℝ (cokerFixed e) = finrank ℝ (Coker T') := by
  let R := LinearMap.range (T.1 : E →ₗ[ℝ] F)
  let R' := LinearMap.range (T'.1 : E' →ₗ[ℝ] F')
  have hle : R' ≤ R.comap W' := by rintro _ ⟨v, rfl⟩; exact ⟨W v, h v⟩
  let f₀ : Coker T' →ₗ[ℝ] Coker T := R'.mapQ R W' hle
  have hf : ∀ y, f₀ y ∈ cokerFixed e := fun y => by
    induction y using Submodule.Quotient.induction_on with
    | H y => exact mem_fixedSpace.2 (congrArg Submodule.Quotient.mk ((rW' (W' y)).2 ⟨y, rfl⟩))
  have mA := pow_of_iterate hA
  have mΓ := pow_of_iterate hΓ
  have comm : ∀ v, T.1 (meanL k (A.toLinearEquiv : E →ₗ[ℝ] E) v) = meanL k (Γ.toLinearEquiv : F →ₗ[ℝ] F) (T.1 v) := fun v => comm_meanL (L := (T.1 : E →ₗ[ℝ] F)) e v
  refine (LinearEquiv.ofBijective (f₀.codRestrict _ hf) ⟨?_, fun x => ?_⟩).finrank_eq.symm
  · refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    have h1 : f₀ y = 0 := congrArg Subtype.val hy
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      obtain ⟨v, hv⟩ : W' y ∈ R := (Submodule.Quotient.mk_eq_zero R).1 h1
      have h2 := comm v
      rw [show T.1 v = W' y from hv, meanL_of_fixed hk (A := (Γ.toLinearEquiv : F →ₗ[ℝ] F)) ((rW' _).2 ⟨y, rfl⟩)] at h2
      obtain ⟨v', hv'⟩ := (rW _).1 (map_meanL mA v)
      rw [← hv', h] at h2
      exact (Submodule.Quotient.mk_eq_zero R').2 ⟨v', hW' h2⟩
  · obtain ⟨x, hx⟩ := x
    induction x using Submodule.Quotient.induction_on with
    | H y =>
      obtain ⟨y', hy'⟩ := (rW' _).1 (map_meanL mΓ y)
      refine ⟨Submodule.Quotient.mk y', Subtype.ext ?_⟩
      change (Submodule.Quotient.mk (W' y') : Coker T) = Submodule.Quotient.mk y
      have h1 := comm_meanL (k := k) (L := R.mkQ) (A := (Γ.toLinearEquiv : F →ₗ[ℝ] F)) (B := (conjCokerEquiv A Γ e : Coker T →ₗ[ℝ] Coker T)) (fun _ => rfl) y
      rw [hy']
      exact h1.trans (meanL_of_fixed hk (mem_fixedSpace.1 hx))

/-- **The operator on the fixed vectors.** Let `(A, Γ)` be a symmetry of finite order of `T`, and `T W = W' T'`, where `W` and `W'` are injective and their images are the fixed spaces of `A` and `Γ`. Then `(A, Γ)` acts on the orientations of `T` by `(-1)^{ind T + ind T'}`. -/
theorem conjOr_cover (e : ∀ v, T.1 (A v) = Γ (T.1 v)) {k : ℕ} (hk : 0 < k) (hA : ∀ v, A^[k] v = v) (hΓ : ∀ v, Γ^[k] v = v) (hW : Injective W) (hW' : Injective W') (rW : ∀ v, A v = v ↔ v ∈ LinearMap.range W) (rW' : ∀ v, Γ v = v ↔ v ∈ LinearMap.range W')
    (h : ∀ v, T.1 (W v) = W' (T'.1 v)) (r : Or T) : conjOr A Γ e r = sgn (par T + par T') r := by
  rw [conjOr_finite_order e hk hA hΓ r, finrank_kerFixed e hW hW' rW h, finrank_cokerFixed e hk hA hΓ hW' rW rW' h]; rfl

end SFT.Orientation
