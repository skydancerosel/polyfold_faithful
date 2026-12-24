import SFT.Index.ConleyZehnder

/-!
# The symplectic maps without eigenvalue `1`

For Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Theorem 18.23: the set of the symplectic maps `A`
with `det(1 - A) ≠ 0` has at most two path components.  The map `A ↦ S`, `J₀ S = (A + 1)(A - 1)⁻¹`, identifies it with
the set of the symmetric `S` for which `S + J₀` is invertible.

## Main definitions and results

* `symReg J`: the symmetric `S` with `S + J₀` invertible; `unS`: the inverse of the Cayley transform.
* `dg b a`: the map with eigenvalues `a` in the orthonormal basis `b`.
* **`joined_normalForm`**: in a basis `(e_i, J₀ e_i)` every `S ∈ symReg J` is joined in `symReg J` to `0` or to the map
  with eigenvalues `2, -2` on the `i₀`-th plane and `0` on the others.
* `JoinedIn.unS`: transfer of paths to `{A | Nondeg A}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped RealInnerProductSpace unitInterval

noncomputable section

namespace SFT

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J : ComplexStr F}

theorem ComplexStr.norm_J (J : ComplexStr F) (v : F) : ‖J.J v‖ = ‖v‖ := by
  have h : ‖J.J v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, J.isom]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-! ### Regular symmetric maps -/

variable (J) in
/-- The symmetric maps `S` for which `S + J₀` is invertible. -/
def symReg : Set (F →L[ℝ] F) := {S | (∀ u v, ⟪S u, v⟫ = ⟪u, S v⟫) ∧ ∀ v, S v + J.J v = 0 → v = 0}

/-- `S` symmetric with `‖S v‖ ≥ c ‖v‖`, `c > 1`, is regular. -/
theorem mem_symReg_of_norm {S : F →L[ℝ] F} (hS : ∀ u v, ⟪S u, v⟫ = ⟪u, S v⟫) {c : ℝ} (hc : 1 < c)
    (h : ∀ v, c * ‖v‖ ≤ ‖S v‖) : S ∈ symReg J := ⟨hS, fun v hv => by
  have h1 : ‖S v‖ = ‖v‖ := by rw [eq_neg_of_add_eq_zero_left hv, norm_neg, J.norm_J]
  have h2 := h v
  rw [h1] at h2
  have h3 := norm_nonneg v
  exact norm_eq_zero.1 (by nlinarith)⟩

/-- `v ↦ ⟨w, v⟩ w`. -/
def proj1 (w : F) : F →L[ℝ] F := (innerSL ℝ w).smulRight w

theorem proj1_apply (w v : F) : proj1 w v = ⟪w, v⟫ • w := rfl

theorem inner_proj1 (w u v : F) : ⟪proj1 w u, v⟫ = ⟪w, u⟫ * ⟪w, v⟫ := by rw [proj1_apply, real_inner_smul_left]

theorem symm_add_smul {S T : F →L[ℝ] F} (hS : ∀ u v, ⟪S u, v⟫ = ⟪u, S v⟫) (hT : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫) (r : ℝ)
    (u v : F) : ⟪(S + r • T) u, v⟫ = ⟪u, (S + r • T) v⟫ := by
  change ⟪S u + r • T u, v⟫ = ⟪u, S v + r • T v⟫
  rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hS, hT]

theorem symm_proj1 (w u v : F) : ⟪proj1 w u, v⟫ = ⟪u, proj1 w v⟫ := by
  rw [inner_proj1, real_inner_comm (proj1 w v) u, inner_proj1]; ring

/-- A segment in `symReg J`. -/
theorem joinedIn_segment {S T : F →L[ℝ] F} (h : ∀ t ∈ Icc (0 : ℝ) 1, S + t • T ∈ symReg J) :
    JoinedIn (symReg J) S (S + T) :=
  ⟨{ toFun := fun t => S + (t : ℝ) • T
     continuous_toFun := by fun_prop
     source' := by simp
     target' := by simp }, fun t => h t t.2⟩

/-- **A rank one move**: with one of the two signs, `S + s ⟨w, ·⟩ w` stays regular. -/
theorem exists_sign_joined {S : F →L[ℝ] F} (hS : S ∈ symReg J) (w : F) {r : ℝ} (hr : 0 ≤ r) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ JoinedIn (symReg J) S (S + (s * r) • proj1 w) := by
  have hu : IsUnit (S + J.J) := clm_isUnit_of_ker hS.2
  set M := Ring.inverse (S + J.J) with hM
  have h1 : ∀ v, M (S v + J.J v) = v := fun v => congrArg (fun L : F →L[ℝ] F => L v) (Ring.inverse_mul_cancel _ hu)
  -- the critical number
  have key : ∀ s : ℝ, 0 ≤ s * ⟪w, M w⟫ → JoinedIn (symReg J) S (S + (s * r) • proj1 w) := fun s hs => by
    refine joinedIn_segment fun t ht => ?_
    rw [smul_smul]
    refine ⟨symm_add_smul hS.1 (symm_proj1 w) _, fun v hv => ?_⟩
    have h2 : S v + J.J v = -((t * (s * r) * ⟪w, v⟫) • w) := by
      have : S v + (t * (s * r)) • (⟪w, v⟫ • w) + J.J v = 0 := hv
      rw [smul_smul] at this
      rw [eq_neg_iff_add_eq_zero, ← this]; abel
    have h3 : v = -((t * (s * r) * ⟪w, v⟫) • M w) := by
      conv_lhs => rw [← h1 v, h2, map_neg, map_smul]
    have h4 : ⟪w, v⟫ * (1 + t * r * (s * ⟪w, M w⟫)) = 0 := by
      have := congrArg (fun x => ⟪w, x⟫) h3
      simp only [inner_neg_right, real_inner_smul_right] at this
      linear_combination this
    have h5 : 1 + t * r * (s * ⟪w, M w⟫) ≠ 0 := by
      have := mul_nonneg (mul_nonneg ht.1 hr) hs
      positivity
    have h6 := (mul_eq_zero.1 h4).resolve_right h5
    rw [h3, h6, mul_zero, zero_smul, neg_zero]
  rcases le_total 0 ⟪w, M w⟫ with h | h
  · exact ⟨1, Or.inl rfl, key 1 (by linarith)⟩
  · exact ⟨-1, Or.inr rfl, key (-1) (by linarith)⟩

/-! ### Diagonal maps -/

section Diagonal

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ F)

/-- The map with `b p ↦ a p • b p`. -/
def dg (a : κ → ℝ) : F →L[ℝ] F := ∑ p, a p • proj1 (b p)

theorem dg_apply (a : κ → ℝ) (v : F) : dg b a v = ∑ p, (a p * ⟪b p, v⟫) • b p := by
  simp [dg, proj1_apply, smul_smul]

theorem inner_dg (a : κ → ℝ) (p : κ) (v : F) : ⟪b p, dg b a v⟫ = a p * ⟪b p, v⟫ := by
  rw [dg_apply, inner_sum, Finset.sum_eq_single p]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one]; ring
  · intro q _ hq
    rw [real_inner_smul_right, b.inner_eq_zero hq.symm, mul_zero]
  · simp

theorem ext_inner_basis {v w : F} (h : ∀ p, ⟪b p, v⟫ = ⟪b p, w⟫) : v = w := by
  rw [← b.sum_repr v, ← b.sum_repr w]
  exact Finset.sum_congr rfl fun p _ => by rw [b.repr_apply_apply, b.repr_apply_apply, h]

theorem symm_dg (a : κ → ℝ) (u v : F) : ⟪dg b a u, v⟫ = ⟪u, dg b a v⟫ := by
  rw [← b.sum_inner_mul_inner (dg b a u) v, ← b.sum_inner_mul_inner u (dg b a v)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [real_inner_comm, inner_dg, inner_dg, real_inner_comm (b p) u]; ring

theorem dg_add (a a' : κ → ℝ) : dg b (a + a') = dg b a + dg b a' := ContinuousLinearMap.ext fun v =>
  ext_inner_basis b fun p => by
    change _ = ⟪b p, dg b a v + dg b a' v⟫
    rw [inner_add_right, inner_dg, inner_dg, inner_dg, Pi.add_apply]; ring

theorem dg_smul (r : ℝ) (a : κ → ℝ) : dg b (r • a) = r • dg b a := ContinuousLinearMap.ext fun v =>
  ext_inner_basis b fun p => by
    change _ = ⟪b p, r • dg b a v⟫
    rw [real_inner_smul_right, inner_dg, inner_dg, Pi.smul_apply, smul_eq_mul]; ring

theorem dg_zero : dg b 0 = 0 := by simp [dg]

theorem dg_basis (a : κ → ℝ) (p : κ) : dg b a (b p) = a p • b p := ext_inner_basis b fun q => by
  rw [inner_dg, real_inner_smul_right]
  by_cases h : q = p
  · rw [h]
  · rw [b.inner_eq_zero h, mul_zero, mul_zero]

theorem norm_sq_eq (v : F) : ‖v‖ ^ 2 = ∑ p, ⟪b p, v⟫ ^ 2 := by
  rw [← b.sum_sq_norm_inner_right v]
  exact Finset.sum_congr rfl fun p _ => by rw [Real.norm_eq_abs, sq_abs]

/-- `ε : κ → {1, -1}`. -/
def IsSign (ε : κ → ℝ) : Prop := ∀ p, ε p = 1 ∨ ε p = -1

theorem IsSign.sq {ε : κ → ℝ} (h : IsSign ε) (p : κ) : ε p ^ 2 = 1 := by rcases h p with h | h <;> rw [h] <;> norm_num

theorem norm_dg_sign {ε : κ → ℝ} (h : IsSign ε) (v : F) : ‖dg b ε v‖ = ‖v‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_eq b, norm_sq_eq b]
  exact Finset.sum_congr rfl fun p _ => by rw [inner_dg, mul_pow, h.sq, one_mul]

/-- `S` is joined to `S + r dg ε` for some signs `ε`. -/
theorem exists_signs_joined {S : F →L[ℝ] F} (hS : S ∈ symReg J) {r : ℝ} (hr : 0 ≤ r) :
    ∃ ε : κ → ℝ, IsSign ε ∧ JoinedIn (symReg J) S (S + r • dg b ε) := by
  suffices h : ∀ s : Finset κ, ∃ ε : κ → ℝ, (∀ p ∈ s, ε p = 1 ∨ ε p = -1) ∧ (∀ p ∉ s, ε p = 0) ∧
      JoinedIn (symReg J) S (S + r • dg b ε) by
    obtain ⟨ε, h1, -, h3⟩ := h Finset.univ
    exact ⟨ε, fun p => h1 p (Finset.mem_univ p), h3⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, by simp, fun _ _ => rfl, ?_⟩
    rw [dg_zero, smul_zero, add_zero]; exact JoinedIn.refl hS
  | insert p s hp ih =>
    obtain ⟨ε, h1, h2, h3⟩ := ih
    obtain ⟨c, hc, h4⟩ := exists_sign_joined h3.target_mem (b p) hr
    refine ⟨update ε p c, fun q hq => ?_, fun q hq => ?_, ?_⟩
    · by_cases hqp : q = p
      · rw [hqp, update_self]; exact hc
      · rw [update_of_ne hqp]; exact h1 q ((Finset.mem_insert.1 hq).resolve_left hqp)
    · rw [Finset.mem_insert, not_or] at hq
      rw [update_of_ne hq.1]; exact h2 q hq.2
    · have e1 : S + r • dg b (update ε p c) = S + r • dg b ε + (c * r) • proj1 (b p) := by
        rw [add_assoc]; congr 1
        refine ContinuousLinearMap.ext fun v => ext_inner_basis b fun q => ?_
        change ⟪b q, r • dg b (update ε p c) v⟫ = ⟪b q, r • dg b ε v + (c * r) • proj1 (b p) v⟫
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, inner_dg, inner_dg,
          proj1_apply, real_inner_smul_right]
        by_cases hqp : q = p
        · rw [hqp, update_self, h2 p hp, real_inner_self_eq_norm_sq, b.norm_eq_one]; ring
        · rw [update_of_ne hqp, b.inner_eq_zero hqp]; ring
      rw [e1]; exact h3.trans h4

theorem norm_le_smul_sign {ε : κ → ℝ} (h : IsSign ε) {r : ℝ} (hr : 0 ≤ r) (v : F) : ‖(r • dg b ε) v‖ = r * ‖v‖ := by
  change ‖r • dg b ε v‖ = _
  rw [norm_smul, norm_dg_sign b h, Real.norm_of_nonneg hr]

/-- For `r > ‖S‖ + 1`: `S + r dg ε` is joined to `r dg ε`. -/
theorem joined_large {S : F →L[ℝ] F} (hS : ∀ u v, ⟪S u, v⟫ = ⟪u, S v⟫) {ε : κ → ℝ} (h : IsSign ε) {r : ℝ}
    (hr : ‖S‖ + 1 < r) : JoinedIn (symReg J) (S + r • dg b ε) (r • dg b ε) := by
  have h0 := norm_nonneg S
  have h1 : JoinedIn (symReg J) (r • dg b ε) (r • dg b ε + S) := by
    refine joinedIn_segment fun t ht => ?_
    refine mem_symReg_of_norm (c := r - ‖S‖) (symm_add_smul (fun u v => ?_) hS t) (by linarith) fun v => ?_
    · change ⟪r • dg b ε u, v⟫ = ⟪u, r • dg b ε v⟫
      rw [real_inner_smul_left, real_inner_smul_right, symm_dg]
    · have h2 : ‖t • S v‖ ≤ ‖S‖ * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        calc t * ‖S v‖ ≤ 1 * ‖S v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact S.le_opNorm v
      have h3 := norm_le_smul_sign b h (by linarith : 0 ≤ r) v
      have h4 : ‖(r • dg b ε) v‖ - ‖t • S v‖ ≤ ‖(r • dg b ε) v + t • S v‖ := by
        have := norm_sub_norm_le ((r • dg b ε) v) (-(t • S v))
        rwa [norm_neg, sub_neg_eq_add] at this
      change _ ≤ ‖(r • dg b ε) v + t • S v‖
      rw [h3] at h4
      linarith [sub_mul r ‖S‖ ‖v‖]
  rw [add_comm S]; exact h1.symm

/-- **The exchange** of two different signs, by a rotation. -/
theorem joined_exchange {ε : κ → ℝ} (h : IsSign ε) {p q : κ} (hpq : p ≠ q) (hp : ε p = -1) (hq : ε q = 1) {r : ℝ}
    (hr : 1 < r) : JoinedIn (symReg J) (r • dg b ε) (r • dg b (update (update ε p 1) q (-1))) := by
  let ε₀ : κ → ℝ := update (update ε p 0) q 0
  let X : F →L[ℝ] F := proj1 (b q) - proj1 (b p)
  let Y : F →L[ℝ] F := (innerSL ℝ (b p)).smulRight (b q) + (innerSL ℝ (b q)).smulRight (b p)
  let Q : ℝ → F →L[ℝ] F := fun θ => dg b ε₀ + Real.cos θ • X + Real.sin θ • Y
  have hX : ∀ k v, ⟪b k, X v⟫ = (if k = q then ⟪b q, v⟫ else 0) - (if k = p then ⟪b p, v⟫ else 0) := fun k v => by
    change ⟪b k, ⟪b q, v⟫ • b q - ⟪b p, v⟫ • b p⟫ = _
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, b.inner_eq_ite, b.inner_eq_ite]
    split_ifs <;> simp
  have hY : ∀ k v, ⟪b k, Y v⟫ = (if k = q then ⟪b p, v⟫ else 0) + (if k = p then ⟪b q, v⟫ else 0) := fun k v => by
    change ⟪b k, ⟪b p, v⟫ • b q + ⟪b q, v⟫ • b p⟫ = _
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, b.inner_eq_ite, b.inner_eq_ite]
    split_ifs <;> simp
  have hQ : ∀ θ k v, ⟪b k, Q θ v⟫ = ε₀ k * ⟪b k, v⟫ + Real.cos θ * ⟪b k, X v⟫ + Real.sin θ * ⟪b k, Y v⟫ :=
    fun θ k v => by
      change ⟪b k, dg b ε₀ v + Real.cos θ • X v + Real.sin θ • Y v⟫ = _
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_dg]
  have e0p : ε₀ p = 0 := by simp [ε₀, hpq]
  have e0q : ε₀ q = 0 := by simp [ε₀]
  have e0 : ∀ k, k ≠ p → k ≠ q → ε₀ k = ε k := fun k h1 h2 => by simp [ε₀, h1, h2]
  have hQp : ∀ θ v, ⟪b p, Q θ v⟫ = -Real.cos θ * ⟪b p, v⟫ + Real.sin θ * ⟪b q, v⟫ := fun θ v => by
    rw [hQ, hX, hY, e0p]; simp [hpq]
  have hQq : ∀ θ v, ⟪b q, Q θ v⟫ = Real.cos θ * ⟪b q, v⟫ + Real.sin θ * ⟪b p, v⟫ := fun θ v => by
    rw [hQ, hX, hY, e0q]; simp [hpq.symm]
  have hQk : ∀ θ k v, k ≠ p → k ≠ q → ⟪b k, Q θ v⟫ = ε k * ⟪b k, v⟫ := fun θ k v h1 h2 => by
    rw [hQ, hX, hY, e0 k h1 h2]; simp [h1, h2]
  have hsymm : ∀ θ u v, ⟪Q θ u, v⟫ = ⟪u, Q θ v⟫ := fun θ u v => by
    have hYs : ∀ u v, ⟪Y u, v⟫ = ⟪u, Y v⟫ := fun u v => by
      change ⟪⟪b p, u⟫ • b q + ⟪b q, u⟫ • b p, v⟫ = ⟪u, ⟪b p, v⟫ • b q + ⟪b q, v⟫ • b p⟫
      rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_comm (b q) u, real_inner_comm (b p) u]; ring
    have hXs : ∀ u v, ⟪X u, v⟫ = ⟪u, X v⟫ := fun u v => by
      change ⟪proj1 (b q) u - proj1 (b p) u, v⟫ = ⟪u, proj1 (b q) v - proj1 (b p) v⟫
      rw [inner_sub_left, inner_sub_right, symm_proj1, symm_proj1]
    exact symm_add_smul (symm_add_smul (symm_dg b ε₀) hXs _) hYs _ u v
  have hnorm : ∀ θ v, ‖Q θ v‖ = ‖v‖ := fun θ v => by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_eq b, norm_sq_eq b]
    have hsplit : ∀ f : κ → ℝ, ∑ k, f k = f p + (f q + ∑ k ∈ (Finset.univ.erase p).erase q, f k) := fun f => by
      rw [← Finset.add_sum_erase _ f (Finset.mem_univ p),
        ← Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨hpq.symm, Finset.mem_univ q⟩)]
    rw [hsplit, hsplit fun k => ⟪b k, v⟫ ^ 2, hQp, hQq]
    have h1 : ∑ k ∈ (Finset.univ.erase p).erase q, ⟪b k, Q θ v⟫ ^ 2 = ∑ k ∈ (Finset.univ.erase p).erase q, ⟪b k, v⟫ ^ 2 :=
      Finset.sum_congr rfl fun k hk => by
        have h2 := Finset.mem_erase.1 hk
        rw [hQk θ k v (Finset.mem_erase.1 h2.2).1 h2.1, mul_pow, h.sq, one_mul]
    rw [h1]
    linear_combination (⟪b p, v⟫ ^ 2 + ⟪b q, v⟫ ^ 2) * Real.sin_sq_add_cos_sq θ
  have hQ0 : Q 0 = dg b ε := ContinuousLinearMap.ext fun v => ext_inner_basis b fun k => by
    rw [inner_dg]
    by_cases h1 : k = p
    · rw [h1, hQp, hp]; simp
    by_cases h2 : k = q
    · rw [h2, hQq, hq]; simp
    · rw [hQk 0 k v h1 h2]
  have hQpi : Q Real.pi = dg b (update (update ε p 1) q (-1)) := ContinuousLinearMap.ext fun v =>
    ext_inner_basis b fun k => by
      rw [inner_dg]
      by_cases h2 : k = q
      · rw [h2, hQq, update_self]; simp
      by_cases h1 : k = p
      · rw [h1, hQp, update_of_ne hpq, update_self]; simp
      · rw [hQk _ k v h1 h2, update_of_ne h2, update_of_ne h1]
  refine ⟨{ toFun := fun t => r • Q (Real.pi * t), continuous_toFun := by fun_prop, source' := ?_, target' := ?_ },
    fun t => ?_⟩
  · simp [hQ0]
  · simp [hQpi]
  · refine mem_symReg_of_norm (c := r) (fun u v => ?_) hr fun v => ?_
    · change ⟪r • Q (Real.pi * t) u, v⟫ = ⟪u, r • Q (Real.pi * t) v⟫
      rw [real_inner_smul_left, real_inner_smul_right, hsymm]
    · change _ ≤ ‖r • Q (Real.pi * t) v‖
      rw [norm_smul, hnorm, Real.norm_of_nonneg (by linarith)]

end Diagonal

/-! ### Bases adapted to `J₀` -/

section Adapted

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis (ι × Fin 2) ℝ F)
  (hb : ∀ i, J.J (b (i, 0)) = b (i, 1))
include hb

theorem inner_J0 (i : ι) (v : F) : ⟪b (i, 0), J.J v⟫ = -⟪b (i, 1), v⟫ := by rw [← hb, J.skew, neg_neg]

theorem inner_J1 (i : ι) (v : F) : ⟪b (i, 1), J.J v⟫ = ⟪b (i, 0), v⟫ := by rw [← hb, J.isom]

/-- `dg a` is regular iff `a(i,0) a(i,1) ≠ -1` for all `i`. -/
theorem dg_mem_symReg {a : ι × Fin 2 → ℝ} (h : ∀ i, a (i, 0) * a (i, 1) ≠ -1) : dg b a ∈ symReg J := by
  refine ⟨symm_dg b a, fun v hv => ?_⟩
  have h0 : ∀ i, a (i, 0) * ⟪b (i, 0), v⟫ - ⟪b (i, 1), v⟫ = 0 := fun i => by
    have := congrArg (fun x => ⟪b (i, 0), x⟫) hv
    simp only [inner_add_right, inner_dg, inner_zero_right, inner_J0 b hb] at this
    linarith
  have h1 : ∀ i, a (i, 1) * ⟪b (i, 1), v⟫ + ⟪b (i, 0), v⟫ = 0 := fun i => by
    have := congrArg (fun x => ⟪b (i, 1), x⟫) hv
    simp only [inner_add_right, inner_dg, inner_zero_right, inner_J1 b hb] at this
    linarith
  have h2 : ∀ i, ⟪b (i, 0), v⟫ = 0 := fun i => by
    have h3 : ⟪b (i, 0), v⟫ * (a (i, 0) * a (i, 1) + 1) = 0 := by linear_combination h1 i + a (i, 1) * h0 i
    exact (mul_eq_zero.1 h3).resolve_right fun h4 => h i (by linarith)
  refine ext_inner_basis b fun p => ?_
  rw [inner_zero_right]
  obtain ⟨i, j⟩ := p
  fin_cases j
  · exact h2 i
  · have := h0 i
    rw [h2 i] at this
    change ⟪b (i, 1), v⟫ = 0
    linarith

theorem joined_dg {a a' : ι × Fin 2 → ℝ} (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
    (a (i, 0) + t * (a' (i, 0) - a (i, 0))) * (a (i, 1) + t * (a' (i, 1) - a (i, 1))) ≠ -1) :
    JoinedIn (symReg J) (dg b a) (dg b a') := by
  have h1 : dg b a' = dg b a + dg b (a' - a) := by rw [← dg_add, add_sub_cancel]
  rw [h1]
  refine joinedIn_segment fun t ht => ?_
  rw [← dg_smul, ← dg_add]
  exact dg_mem_symReg b hb fun i => h t ht i

/-- Flip of two equal signs in the same plane. -/
theorem joined_flip {ε ε' : ι × Fin 2 → ℝ} (h : IsSign ε) {i : ι} (h0 : ε (i, 0) = -1) (h1 : ε (i, 1) = -1)
    (h0' : ε' (i, 0) = 1) (h1' : ε' (i, 1) = 1) (hk : ∀ k j, k ≠ i → ε' (k, j) = ε (k, j)) {r : ℝ} (hr : 1 < r) :
    JoinedIn (symReg J) (r • dg b ε) (r • dg b ε') := by
  rw [← dg_smul, ← dg_smul]
  refine joined_dg b hb fun t _ k => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hki : k = i
  · rw [hki, h0, h1, h0', h1']
    have : 0 ≤ (r * -1 + t * (r * 1 - r * -1)) * (r * -1 + t * (r * 1 - r * -1)) := mul_self_nonneg _
    linarith
  · rw [hk k 0 hki, hk k 1 hki]
    have e1 := h.sq (k, 0)
    have e2 := h.sq (k, 1)
    intro h2
    have h3 : (r ^ 2) ^ 2 = 1 := by
      have : (r * ε (k, 0) * (r * ε (k, 1))) ^ 2 = 1 := by
        have h4 : r * ε (k, 0) * (r * ε (k, 1)) = -1 := by linear_combination h2
        rw [h4]; norm_num
      calc (r ^ 2) ^ 2 = (r * ε (k, 0) * (r * ε (k, 1))) ^ 2 := by
            linear_combination (-(r ^ 4) * ε (k, 1) ^ 2) * e1 - r ^ 4 * e2
        _ = 1 := this
    nlinarith [sq_nonneg (r ^ 2 - 1)]

omit [Fintype ι] hb [DecidableEq ι] in
theorem IsSign.update_sign {κ : Type*} [DecidableEq κ] {ε : κ → ℝ} (h : IsSign ε) (p : κ) {c : ℝ} (hc : c = 1 ∨ c = -1) :
    IsSign (update ε p c) := fun q => by
  by_cases hq : q = p
  · rw [hq, update_self]; exact hc
  · rw [update_of_ne hq]; exact h q

/-- One step: two signs are made positive or the negative sign is moved to `(i₀, 1)`. -/
theorem joined_step {ε : ι × Fin 2 → ℝ} (h : IsSign ε) {r : ℝ} (hr : 1 < r) (i₀ : ι) {p : ι × Fin 2} (hp0 : p ≠ (i₀, 1))
    (hp : ε p = -1) : ∃ ε', IsSign ε' ∧ ε' p = 1 ∧ (∀ q, q ≠ (i₀, 1) → q ≠ p → ε' q = ε q) ∧
      JoinedIn (symReg J) (r • dg b ε) (r • dg b ε') := by
  have h01 : ((i₀, 0) : ι × Fin 2) ≠ (i₀, 1) := fun h => by simp at h
  rcases h (i₀, 1) with h1 | h1
  · -- exchange
    refine ⟨update (update ε p 1) (i₀, 1) (-1), (h.update_sign p (Or.inl rfl)).update_sign _ (Or.inr rfl), ?_, ?_,
      joined_exchange b h hp0 hp h1 hr⟩
    · rw [update_of_ne hp0, update_self]
    · intro q hq hqp; rw [update_of_ne hq, update_of_ne hqp]
  by_cases hpp : p = (i₀, 0)
  · subst hpp
    refine ⟨update (update ε (i₀, 0) 1) (i₀, 1) 1, (h.update_sign _ (Or.inl rfl)).update_sign _ (Or.inl rfl), ?_, ?_,
      joined_flip b hb h (i := i₀) hp h1 (by rw [update_of_ne h01, update_self]) (by rw [update_self]) ?_ hr⟩
    · rw [update_of_ne h01, update_self]
    · intro q hq hqp; rw [update_of_ne hq, update_of_ne hqp]
    · intro k j hk
      rw [update_of_ne fun h => hk (congrArg Prod.fst h), update_of_ne fun h => hk (congrArg Prod.fst h)]
  have hpi : p.1 ≠ i₀ := fun h2 => by
    obtain ⟨i, j⟩ := p
    simp only at h2; subst h2
    fin_cases j
    · exact hpp rfl
    · exact hp0 rfl
  rcases h (i₀, 0) with h2 | h2
  · -- exchange `p` with `(i₀, 0)`, then flip
    let ε₁ := update (update ε p 1) (i₀, 0) (-1)
    have hε₁ : IsSign ε₁ := (h.update_sign p (Or.inl rfl)).update_sign _ (Or.inr rfl)
    have j1 : JoinedIn (symReg J) (r • dg b ε) (r • dg b ε₁) := joined_exchange b h hpp hp h2 hr
    let ε₂ := update (update ε₁ (i₀, 0) 1) (i₀, 1) 1
    have j2 : JoinedIn (symReg J) (r • dg b ε₁) (r • dg b ε₂) := by
      refine joined_flip b hb hε₁ (i := i₀) (update_self _ _ _) ?_ (by simp only [ε₂]; rw [update_of_ne h01, update_self])
        (by simp only [ε₂]; rw [update_self]) ?_ hr
      · simp only [ε₁]; rw [update_of_ne h01.symm, update_of_ne hp0.symm]; exact h1
      · intro k j hk
        simp only [ε₂]
        rw [update_of_ne fun h => hk (congrArg Prod.fst h), update_of_ne fun h => hk (congrArg Prod.fst h)]
    refine ⟨ε₂, (hε₁.update_sign _ (Or.inl rfl)).update_sign _ (Or.inl rfl), ?_, ?_, j1.trans j2⟩
    · simp only [ε₂, ε₁]; rw [update_of_ne hp0, update_of_ne hpp, update_of_ne hpp, update_self]
    · intro q hq hqp
      simp only [ε₂, ε₁]
      by_cases hq0 : q = (i₀, 0)
      · rw [hq0, update_of_ne h01, update_self, h2]
      · rw [update_of_ne hq, update_of_ne hq0, update_of_ne hq0, update_of_ne hqp]
  · -- flip the plane `i₀`, then exchange `p` with `(i₀, 0)`
    let ε₁ := update (update ε (i₀, 0) 1) (i₀, 1) 1
    have hε₁ : IsSign ε₁ := (h.update_sign _ (Or.inl rfl)).update_sign _ (Or.inl rfl)
    have j1 : JoinedIn (symReg J) (r • dg b ε) (r • dg b ε₁) := by
      refine joined_flip b hb h (i := i₀) h2 h1 (by simp only [ε₁]; rw [update_of_ne h01, update_self])
        (by simp only [ε₁]; rw [update_self]) ?_ hr
      intro k j hk
      simp only [ε₁]
      rw [update_of_ne fun h => hk (congrArg Prod.fst h), update_of_ne fun h => hk (congrArg Prod.fst h)]
    have hp1 : ε₁ p = -1 := by simp only [ε₁]; rw [update_of_ne hp0, update_of_ne hpp, hp]
    have h01' : ε₁ (i₀, 0) = 1 := by simp only [ε₁]; rw [update_of_ne h01, update_self]
    have j2 := joined_exchange (J := J) b hε₁ hpp hp1 h01' hr
    refine ⟨_, (hε₁.update_sign p (Or.inl rfl)).update_sign (i₀, 0) (Or.inr rfl), ?_, ?_, j1.trans j2⟩
    · rw [update_of_ne hpp, update_self]
    · intro q hq hqp
      by_cases hq0 : q = (i₀, 0)
      · rw [hq0, update_self, h2]
      · rw [update_of_ne hq0, update_of_ne hqp]
        simp only [ε₁]; rw [update_of_ne hq, update_of_ne hq0]

/-- The signs can be made positive outside `(i₀, 1)`. -/
theorem joined_signs {r : ℝ} (hr : 1 < r) (i₀ : ι) : ∀ (n : ℕ) (ε : ι × Fin 2 → ℝ), IsSign ε →
    (Finset.univ.filter fun p => p ≠ (i₀, 1) ∧ ε p = -1).card = n →
    ∃ ε', IsSign ε' ∧ (∀ q, q ≠ (i₀, 1) → ε' q = 1) ∧ JoinedIn (symReg J) (r • dg b ε) (r • dg b ε') := by
  intro n
  induction n with
  | zero =>
    intro ε h hn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hn
    refine ⟨ε, h, fun q hq => (h q).resolve_right fun h1 => hn (Finset.mem_univ q) ⟨hq, h1⟩, JoinedIn.refl ?_⟩
    refine mem_symReg_of_norm (c := r) (fun u v => ?_) hr fun v => (norm_le_smul_sign b h (by linarith) v).ge
    change ⟪r • dg b ε u, v⟫ = ⟪u, r • dg b ε v⟫
    rw [real_inner_smul_left, real_inner_smul_right, symm_dg]
  | succ n ih =>
    intro ε h hn
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < (Finset.univ.filter fun p => p ≠ (i₀, 1) ∧ ε p = -1).card)
    have hp' := (Finset.mem_filter.1 hp).2
    obtain ⟨ε₁, h1, h2, h3, h4⟩ := joined_step b hb h hr i₀ hp'.1 hp'.2
    have h5 : (Finset.univ.filter fun p => p ≠ (i₀, 1) ∧ ε₁ p = -1) =
        (Finset.univ.filter fun p => p ≠ (i₀, 1) ∧ ε p = -1).erase p := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hqp : q = p
      · subst hqp; simp [h2]; intro _; norm_num
      · constructor
        · rintro ⟨a1, a2⟩; rw [h3 q a1 hqp] at a2; exact ⟨hqp, a1, a2⟩
        · rintro ⟨-, a1, a2⟩; rw [← h3 q a1 hqp] at a2; exact ⟨a1, a2⟩
    obtain ⟨ε', g1, g2, g3⟩ := ih ε₁ h1 (by rw [h5, Finset.card_erase_of_mem hp, hn]; rfl)
    exact ⟨ε', g1, g2, h4.trans g3⟩

omit [Fintype ι] hb in
/-- The eigenvalues `2, -2` on the `i₀`-th plane, `0` on the others. -/
def hypVal (i₀ : ι) (p : ι × Fin 2) : ℝ := if p.1 = i₀ then (if p.2 = 0 then 2 else -2) else 0

/-- **Normal forms**: every regular `S` is joined to `0` or to the diagonal map with eigenvalues `2, -2` on one plane. -/
theorem joined_normalForm {S : F →L[ℝ] F} (hS : S ∈ symReg J) (i₀ : ι) :
    JoinedIn (symReg J) S 0 ∨ JoinedIn (symReg J) S (dg b (hypVal i₀)) := by
  let r := ‖S‖ + 2
  have h0 := norm_nonneg S
  have hr : ‖S‖ + 1 < r := by simp only [r]; linarith
  have hr1 : 1 < r := by linarith
  obtain ⟨ε, h1, h2⟩ := exists_signs_joined b hS (by linarith : 0 ≤ r)
  have h3 := h2.trans (joined_large b hS.1 h1 hr)
  obtain ⟨ε', h4, h5, h6⟩ := joined_signs b hb hr1 i₀ _ ε h1 rfl
  have h7 := h3.trans h6
  have h01 : ((i₀, 0) : ι × Fin 2) ≠ (i₀, 1) := fun h => by simp at h
  have hk : ∀ k j, k ≠ i₀ → ε' (k, j) = 1 := fun k j hk => h5 _ fun h => hk (congrArg Prod.fst h)
  rw [← dg_smul] at h7
  rcases h4 (i₀, 1) with h8 | h8
  · left
    refine h7.trans ?_
    rw [← dg_zero b]
    refine joined_dg b hb fun t ht i => ?_
    have e : ∀ p, ε' p = 1 := fun p => by
      by_cases hp : p = (i₀, 1)
      · rw [hp, h8]
      · exact h5 p hp
    simp only [Pi.smul_apply, smul_eq_mul, e, Pi.zero_apply]
    have := mul_self_nonneg (r * 1 + t * (0 - r * 1))
    linarith
  · right
    refine h7.trans (joined_dg b hb fun t ht i => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, hypVal]
    by_cases hi : i = i₀
    · subst hi
      rw [h5 _ h01, h8]
      simp only [if_true, one_ne_zero, if_false]
      have h9 : 1 < r + t * (2 - r) := by nlinarith [ht.1, ht.2]
      intro h10
      nlinarith
    · rw [hk i 0 hi, hk i 1 hi]
      simp only [hi, if_false]
      have := mul_self_nonneg (r * 1 + t * (0 - r * 1))
      linarith

end Adapted

/-! ### The inverse Cayley transform -/

theorem isUnit_JS {S : F →L[ℝ] F} (hS : S ∈ symReg J) : IsUnit (J.J * S - 1) := clm_isUnit_of_ker fun v hv => by
  have h1 : J.J (S v) - v = 0 := hv
  refine hS.2 v ?_
  have h2 := congrArg J.J h1
  rw [map_sub, J.sq, map_zero] at h2
  have h3 : S v + J.J v = -(-S v - J.J v) := by abel
  rw [h3, h2, neg_zero]

variable (J) in
/-- `A = 1 + 2 (J₀ S - 1)⁻¹ = (J₀ S + 1)(J₀ S - 1)⁻¹`. -/
def unSL (S : F →L[ℝ] F) : F →L[ℝ] F := 1 + (2 : ℝ) • Ring.inverse (J.J * S - 1)

theorem unSL_apply {S : F →L[ℝ] F} (hS : S ∈ symReg J) (x : F) : unSL J S (J.J (S x) - x) = J.J (S x) + x := by
  have h1 := congrArg (fun L : F →L[ℝ] F => L x) (Ring.inverse_mul_cancel _ (isUnit_JS hS))
  change Ring.inverse (J.J * S - 1) (J.J (S x) - x) = x at h1
  change (J.J (S x) - x) + (2 : ℝ) • Ring.inverse (J.J * S - 1) (J.J (S x) - x) = _
  rw [h1]; module

theorem exists_JS {S : F →L[ℝ] F} (hS : S ∈ symReg J) (u : F) : ∃ x, u = J.J (S x) - x :=
  ⟨Ring.inverse (J.J * S - 1) u, (congrArg (fun L : F →L[ℝ] F => L u) (Ring.mul_inverse_cancel _ (isUnit_JS hS))).symm⟩

theorem unSL_mem {S : F →L[ℝ] F} (hS : S ∈ symReg J) : unSL J S ∈ Sp J := mem_Sp_iff.2 fun u v => by
  obtain ⟨x, rfl⟩ := exists_JS hS u
  obtain ⟨y, rfl⟩ := exists_JS hS v
  rw [unSL_apply hS, unSL_apply hS]
  have h1 := hS.1 x y
  have h2 : ⟪J.J x, J.J (S y)⟫ = ⟪x, S y⟫ := J.isom _ _
  simp only [map_add, map_sub, J.sq, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_neg_left, h2]
  rw [h1]; ring

/-- **The inverse Cayley transform** `symReg J → Sp`. -/
def unS (S : symReg J) : Sp J := ⟨unSL J S.1, unSL_mem S.2⟩

theorem nondeg_unS (S : symReg J) : Nondeg (unS S) := fun u hu => by
  obtain ⟨x, rfl⟩ := exists_JS S.2 u
  have h1 : J.J ((S : F →L[ℝ] F) x) + x = J.J ((S : F →L[ℝ] F) x) - x := (unSL_apply S.2 x).symm.trans hu
  have h2 : (2 : ℝ) • x = 0 := by
    calc (2 : ℝ) • x = (J.J ((S : F →L[ℝ] F) x) + x) - (J.J ((S : F →L[ℝ] F) x) - x) := by module
      _ = 0 := by rw [h1, sub_self]
  rw [(smul_eq_zero.1 h2).resolve_left two_ne_zero]; simp

theorem continuous_unS : Continuous (unS : symReg J → Sp J) := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun S => ?_) _
  obtain ⟨u, hu⟩ := isUnit_JS S.2
  have h1 := NormedRing.inverse_continuousAt u
  rw [hu] at h1
  have h2 : ContinuousAt (fun T : symReg J => J.J * (T : F →L[ℝ] F) - 1) S := by fun_prop
  exact continuousAt_const.add ((ContinuousAt.comp (f := fun T : symReg J => J.J * (T : F →L[ℝ] F) - 1) h1 h2).const_smul
    (2 : ℝ))

theorem cayleyS_mem {A : Sp J} (hA : Nondeg A) : cayleyS J (A : F →L[ℝ] F) ∈ symReg J := by
  refine ⟨cayleyS_symm hA, fun w hw => ?_⟩
  obtain ⟨v, rfl⟩ : ∃ v, w = (A : F →L[ℝ] F) v - v := ⟨Ring.inverse ((A : F →L[ℝ] F) - 1) w,
    (congrArg (fun L : F →L[ℝ] F => L w) (Ring.mul_inverse_cancel _ hA.isUnit)).symm⟩
  rw [cayleyS_apply hA.isUnit] at hw
  have h1 : J.J v = 0 := by
    have : -J.J ((A : F →L[ℝ] F) v + v) + J.J ((A : F →L[ℝ] F) v - v) = (-2 : ℝ) • J.J v := by
      rw [map_add, map_sub]; module
    rw [this] at hw
    exact (smul_eq_zero.1 hw).resolve_left (by norm_num)
  have h2 : v = 0 := by rw [← norm_eq_zero, ← J.norm_J, h1, norm_zero]
  rw [h2, map_zero, sub_zero]

/-- The transforms are inverse to each other. -/
theorem unS_cayleyS {A : Sp J} (hA : Nondeg A) : unS ⟨_, cayleyS_mem hA⟩ = A :=
    Subtype.ext <| ContinuousLinearMap.ext fun u => by
  obtain ⟨x, rfl⟩ := exists_JS (cayleyS_mem hA) u
  refine (unSL_apply (cayleyS_mem hA) x).trans ?_
  obtain ⟨v, rfl⟩ : ∃ v, x = (A : F →L[ℝ] F) v - v := ⟨Ring.inverse ((A : F →L[ℝ] F) - 1) x,
    (congrArg (fun L : F →L[ℝ] F => L x) (Ring.mul_inverse_cancel _ hA.isUnit)).symm⟩
  rw [cayleyS_apply hA.isUnit, map_neg, J.sq, neg_neg]
  have e1 : (A : F →L[ℝ] F) v + v + ((A : F →L[ℝ] F) v - v) = (2 : ℝ) • (A : F →L[ℝ] F) v := by module
  have e2 : (A : F →L[ℝ] F) v + v - ((A : F →L[ℝ] F) v - v) = (2 : ℝ) • v := by module
  rw [e1, e2, map_smul]

theorem joinedIn_nondeg {S T : F →L[ℝ] F} (h : JoinedIn (symReg J) S T) :
    JoinedIn {A : Sp J | Nondeg A} (unS ⟨S, h.source_mem⟩) (unS ⟨T, h.target_mem⟩) := by
  obtain ⟨γ, hγ⟩ := h
  refine ⟨{ toFun := fun t => unS ⟨γ t, hγ t⟩
            continuous_toFun := continuous_unS.comp (Continuous.subtype_mk γ.continuous _)
            source' := by congr 2; exact γ.source
            target' := by congr 2; exact γ.target }, fun t => nondeg_unS _⟩

/-- **At most two components**: `A` is joined to `B` if the transforms are joined in `symReg J`. -/
theorem joinedIn_of_cayleyS {A B : Sp J} (hA : Nondeg A) (hB : Nondeg B)
    (h : JoinedIn (symReg J) (cayleyS J (A : F →L[ℝ] F)) (cayleyS J (B : F →L[ℝ] F))) :
    JoinedIn {A : Sp J | Nondeg A} A B := by
  have h1 := joinedIn_nondeg h
  rwa [unS_cayleyS hA, unS_cayleyS hB] at h1

end SFT
