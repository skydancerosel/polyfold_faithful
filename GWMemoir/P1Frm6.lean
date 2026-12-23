import GWMemoir.P1Frm2

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold

/-!
# `p1fmForm α` is the wedge product `pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Q = ℙ¹ = S²`: the integrand is the pull-back by `ev` of `pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃` on `(S²)³`.

* **`p1fm_altWedge_block`**: `(a ∧ b)(v) = a(v₁, …, v_k) b(v_{k+1}, …, v_{k+l})` for the wedge product
  `altWedge` of the library (`Polyfold.Chapter4.ScFormsWedge`, normalised by `(k! l!)⁻¹`) if `a`
  vanishes as soon as one of its arguments is among the last `l` vectors;
* `p1fmPr i α`: the pull-back `pr_i^*α` to `(S²)³`, for a form of any degree;
* **`p1fm_form_eq_wedge`**: `p1fmForm α = pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃` at every point;
* **`p1fm_degrees`**: for forms `αᵢ` of degrees `kᵢ` with `k₁ + k₂ + k₃ = 6` the product
  `pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃` vanishes unless `(k₁, k₂, k₃) = (2, 2, 2)`, since a form of degree
  `> 2` on `S²` is zero (`p1fm_deg_gt_two`).
-/

noncomputable section

namespace GWMemoir

section Alg

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {k l : ℕ}

lemma p1fm_altWedge_sum (a : V [⋀^Fin k]→ₗ[ℝ] ℝ) (b : V [⋀^Fin l]→ₗ[ℝ] ℝ) (v : Fin (k + l) → V) :
    altWedge a b v = wedgeCoeff k l * ∑ σ : Equiv.Perm (Fin k ⊕ Fin l),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (a (fun i => v (finSumFinEquiv (σ (Sum.inl i)))) *
          b (fun j => v (finSumFinEquiv (σ (Sum.inr j))))) := by
  rw [altWedge_apply]
  unfold wedgeFun wedgeFunAux
  congr 1
  refine (Fintype.sum_equiv (finSumFinEquiv (m := k) (n := l)).permCongr _ _ fun σ => ?_).symm
  rw [Equiv.Perm.sign_permCongr]
  simp [Equiv.permCongr_apply]

/-- **The wedge product on a block frame**: if `a` vanishes as soon as one argument is one of the
last `l` vectors of `v`, then `(a ∧ b)(v) = a(v₁, …, v_k) b(v_{k+1}, …, v_{k+l})`. -/
theorem p1fm_altWedge_block (a : V [⋀^Fin k]→ₗ[ℝ] ℝ) (b : V [⋀^Fin l]→ₗ[ℝ] ℝ)
    (v : Fin (k + l) → V)
    (ha : ∀ (u : Fin k → V) (i : Fin k) (j : Fin l), u i = v (Fin.natAdd k j) → a u = 0) :
    altWedge a b v = a (fun i => v (Fin.castAdd l i)) * b (fun j => v (Fin.natAdd k j)) := by
  rw [p1fm_altWedge_sum]
  set A := a (fun i => v (Fin.castAdd l i)) with hA
  set B := b (fun j => v (Fin.natAdd k j)) with hB
  have h := Fintype.sum_of_injective (M := ℝ) (Equiv.Perm.sumCongrHom (Fin k) (Fin l))
    Equiv.Perm.sumCongrHom_injective (fun _ => A * B)
    (fun σ : Equiv.Perm (Fin k ⊕ Fin l) => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (a (fun i => v (finSumFinEquiv (σ (Sum.inl i)))) *
          b (fun j => v (finSumFinEquiv (σ (Sum.inr j)))))) ?_ ?_
  · rw [← h, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
      Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, wedgeCoeff]
    have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h2 : (l.factorial : ℝ) ≠ 0 := by exact_mod_cast l.factorial_ne_zero
    push_cast
    field_simp
  · intro σ hσ
    have h1 : ¬ MapsTo σ (range (Sum.inl : Fin k → Fin k ⊕ Fin l)) (range Sum.inl) := fun hm =>
      hσ (Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hm)
    simp only [MapsTo, mem_range, forall_exists_index, forall_apply_eq_imp_iff, not_forall] at h1
    obtain ⟨i, hi⟩ := h1
    rcases hs : σ (Sum.inl i) with i' | j
    · exact absurd ⟨i', hs.symm⟩ hi
    · rw [ha _ i j (by simp [hs]), zero_mul, mul_zero]
  · rintro ⟨p, q⟩
    have h1 : a (fun i => v (finSumFinEquiv (Equiv.Perm.sumCongrHom (Fin k) (Fin l) (p, q)
        (Sum.inl i)))) = ((Equiv.Perm.sign p : ℤ) : ℝ) * A := by
      have := a.map_perm (fun i => v (Fin.castAdd l i)) p
      rw [← hA, Units.smul_def, zsmul_eq_mul] at this
      rw [← this]
      simp [Function.comp_def]
    have h2 : b (fun j => v (finSumFinEquiv (Equiv.Perm.sumCongrHom (Fin k) (Fin l) (p, q)
        (Sum.inr j)))) = ((Equiv.Perm.sign q : ℤ) : ℝ) * B := by
      have := b.map_perm (fun j => v (Fin.natAdd k j)) q
      rw [← hB, Units.smul_def, zsmul_eq_mul] at this
      rw [← this]
      simp [Function.comp_def]
    have h3 : ((Equiv.Perm.sign (Equiv.Perm.sumCongrHom (Fin k) (Fin l) (p, q)) : ℤ) : ℝ) =
        ((Equiv.Perm.sign p : ℤ) : ℝ) * ((Equiv.Perm.sign q : ℤ) : ℝ) := by
      rw [Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sign_sumCongr]
      push_cast; rfl
    have hs : ∀ {m : ℕ} (p : Equiv.Perm (Fin m)), ((Equiv.Perm.sign p : ℤ) : ℝ) *
        ((Equiv.Perm.sign p : ℤ) : ℝ) = 1 := fun p => by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    rw [h1, h2, h3]
    linear_combination (-(A * B) * ((Equiv.Perm.sign q : ℤ) : ℝ) * ((Equiv.Perm.sign q : ℤ) : ℝ)) *
      hs p - A * B * hs q

/-- If `a` and `b` vanish as soon as one argument is `x`, so does `a ∧ b`. -/
lemma p1fm_altWedge_zero (a : V [⋀^Fin k]→ₗ[ℝ] ℝ) (b : V [⋀^Fin l]→ₗ[ℝ] ℝ) {x : V}
    (ha : ∀ (u : Fin k → V) (i : Fin k), u i = x → a u = 0)
    (hb : ∀ (u : Fin l → V) (i : Fin l), u i = x → b u = 0) (v : Fin (k + l) → V)
    (i : Fin (k + l)) (hi : v i = x) : altWedge a b v = 0 := by
  rw [p1fm_altWedge_sum, Finset.sum_eq_zero, mul_zero]
  intro σ _
  rcases hs : σ.symm (finSumFinEquiv.symm i) with i' | j
  · have h1 : σ (Sum.inl i') = finSumFinEquiv.symm i := by rw [← hs, Equiv.apply_symm_apply]
    rw [ha _ i' (by simp only [h1, Equiv.apply_symm_apply, hi]), zero_mul, mul_zero]
  · have h1 : σ (Sum.inr j) = finSumFinEquiv.symm i := by rw [← hs, Equiv.apply_symm_apply]
    rw [hb _ j (by simp only [h1, Equiv.apply_symm_apply, hi]), mul_zero, mul_zero]

end Alg

/-- **`pr_i^*α` at `w ∈ (S²)³`**: `(u₀, u₁) ↦ α_{w_i}(u₀ᵢ, u₁ᵢ)`; the derivative of the projection
`pr_i` is the projection `(ℝ²)³ → ℝ²`. -/
def p1fmPr (i : Fin 3) {k : ℕ} (α : ManifoldForm 𝓘(ℝ, E2) S2 k) (w : Fin 3 → S2) :
    (Fin 3 → E2) [⋀^Fin k]→ₗ[ℝ] ℝ :=
  (show E2 [⋀^Fin k]→L[ℝ] ℝ from α (w i)).toAlternatingMap.compLinearMap (LinearMap.proj i)

lemma p1fmPr_apply (i : Fin 3) {k : ℕ} (α : ManifoldForm 𝓘(ℝ, E2) S2 k) (w : Fin 3 → S2)
    (u : Fin k → Fin 3 → E2) : p1fmPr i α w u = α (w i) (fun a => u a i) := rfl

lemma p1fmPr_zero (i j : Fin 3) (hij : j ≠ i) {k : ℕ} (α : ManifoldForm 𝓘(ℝ, E2) S2 k)
    (w : Fin 3 → S2) (e : E2) (u : Fin k → Fin 3 → E2) (a : Fin k)
    (h : u a = Pi.single j e) : p1fmPr i α w u = 0 :=
  (α (w i)).toAlternatingMap.map_coord_zero a
    (by have := congrFun h i; rwa [Pi.single_eq_of_ne hij.symm] at this)

/-- The vectors of `B` by blocks. -/
lemma p1fm_basis_block (j : Fin 6) (i : Fin 3) (a : Fin 2) (h : p1Idx ⟨i, a⟩ = j) :
    p1Basis j = Pi.single i (p1Basis2 a) := by
  rw [← h, p1Basis_eq_block, Equiv.symm_apply_apply]

/-- **`p1fmForm α = pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃`** at every point, for the wedge product of the
library (`altWedge`). -/
theorem p1fm_form_eq_wedge (α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2) (w : Fin 3 → S2) :
    (show (Fin 3 → E2) [⋀^Fin 6]→L[ℝ] ℝ from p1fmForm α w).toAlternatingMap =
      altWedge (altWedge (p1fmPr 0 (α 0) w) (p1fmPr 1 (α 1) w)) (p1fmPr 2 (α 2) w) := by
  set a₀ := p1fmPr 0 (α 0) w with h0
  set a₁ := p1fmPr 1 (α 1) w with h1
  set a₂ := p1fmPr 2 (α 2) w with h2
  have v0 : ∀ a : Fin 2, p1Basis (Fin.castAdd 2 (Fin.castAdd 2 a)) = Pi.single 0 (p1Basis2 a) :=
    fun a => p1fm_basis_block _ 0 a (by fin_cases a <;> rfl)
  have v1 : ∀ a : Fin 2, p1Basis (Fin.castAdd 2 (Fin.natAdd 2 a)) = Pi.single 1 (p1Basis2 a) :=
    fun a => p1fm_basis_block _ 1 a (by fin_cases a <;> rfl)
  have v2 : ∀ a : Fin 2, p1Basis (Fin.natAdd (2 + 2) a) = Pi.single 2 (p1Basis2 a) :=
    fun a => p1fm_basis_block _ 2 a (by fin_cases a <;> rfl)
  have hc : ∀ (i : Fin 3), p1fmPr i (α i) w (fun a => Pi.single i (p1Basis2 a)) =
      p1fmCo (α i) (w i) := fun i => by
    rw [p1fmPr_apply]
    simp only [Pi.single_eq_same]
    rfl
  have key : altWedge (altWedge a₀ a₁) a₂ p1Basis =
      p1fmCo (α 0) (w 0) * p1fmCo (α 1) (w 1) * p1fmCo (α 2) (w 2) := by
    refine (p1fm_altWedge_block (k := 2 + 2) (l := 2) (altWedge a₀ a₁) a₂ p1Basis
      (fun u i j hu => ?_)).trans ?_
    · rw [v2] at hu
      exact p1fm_altWedge_zero a₀ a₁ (fun u i hu => p1fmPr_zero 0 2 (by decide) _ w _ u i hu)
        (fun u i hu => p1fmPr_zero 1 2 (by decide) _ w _ u i hu) u i hu
    · rw [show (fun j => p1Basis (Fin.natAdd (2 + 2) j)) = fun a => Pi.single 2 (p1Basis2 a) from
        funext v2, h2, hc]
      congr 1
      refine (p1fm_altWedge_block (k := 2) (l := 2) a₀ a₁
        (fun i => p1Basis (Fin.castAdd 2 i)) (fun u i j hu => ?_)).trans ?_
      · rw [v1] at hu
        exact p1fmPr_zero 0 1 (by decide) _ w _ u i hu
      · simp only [v0, v1]
        rw [h0, h1, hc, hc]
  have e : ∀ f g : (Fin 3 → E2) [⋀^Fin 6]→ₗ[ℝ] ℝ, f p1Basis = g p1Basis → f = g := fun f g h => by
    rw [f.eq_smul_basis_det p1Basis, g.eq_smul_basis_det p1Basis, h]
  refine e _ _ ?_
  refine Eq.trans ?_ key.symm
  exact (p1fm_form_basis α w).trans (Fin.prod_univ_three _)

/-- **A form of degree `> 2` on `S²` vanishes.** -/
theorem p1fm_deg_gt_two {k : ℕ} (hk : 2 < k) (α : ManifoldForm 𝓘(ℝ, E2) S2 k) : α = 0 := by
  funext w
  have key : ∀ f : E2 [⋀^Fin k]→L[ℝ] ℝ, f = 0 := fun f => by
    ext v
    refine f.toAlternatingMap.map_linearDependent v fun hli => ?_
    have h := hli.fintype_card_le_finrank
    rw [finrank_euclideanSpace, Fintype.card_fin, Fintype.card_fin] at h
    omega
  exact key _

/-- **Only the degrees `(2, 2, 2)` occur**: if `k₁ + k₂ + k₃ = 6` and
`pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃` is not zero at some point, then `k₁ = k₂ = k₃ = 2`. -/
theorem p1fm_degrees {k₁ k₂ k₃ : ℕ} (hk : k₁ + k₂ + k₃ = 6) (α₁ : ManifoldForm 𝓘(ℝ, E2) S2 k₁)
    (α₂ : ManifoldForm 𝓘(ℝ, E2) S2 k₂) (α₃ : ManifoldForm 𝓘(ℝ, E2) S2 k₃) {w : Fin 3 → S2}
    (h : altWedge (altWedge (p1fmPr 0 α₁ w) (p1fmPr 1 α₂ w)) (p1fmPr 2 α₃ w) ≠ 0) :
    k₁ = 2 ∧ k₂ = 2 ∧ k₃ = 2 := by
  have hz : ∀ (i : Fin 3) {k : ℕ} (α : ManifoldForm 𝓘(ℝ, E2) S2 k), 2 < k → p1fmPr i α w = 0 :=
    fun i k α hk => by rw [p1fm_deg_gt_two hk α]; rfl
  have zl : ∀ {k l : ℕ} (b : (Fin 3 → E2) [⋀^Fin l]→ₗ[ℝ] ℝ),
      altWedge (0 : (Fin 3 → E2) [⋀^Fin k]→ₗ[ℝ] ℝ) b = 0 := fun {k l} b => by
    have := altWedge_smul_left (0 : ℝ) (0 : (Fin 3 → E2) [⋀^Fin k]→ₗ[ℝ] ℝ) b
    rwa [zero_smul, zero_smul] at this
  have zr : ∀ {k l : ℕ} (a : (Fin 3 → E2) [⋀^Fin k]→ₗ[ℝ] ℝ),
      altWedge a (0 : (Fin 3 → E2) [⋀^Fin l]→ₗ[ℝ] ℝ) = 0 := fun {k l} a => by
    have := altWedge_smul_right (0 : ℝ) a (0 : (Fin 3 → E2) [⋀^Fin l]→ₗ[ℝ] ℝ)
    rwa [zero_smul, zero_smul] at this
  have h1 : k₁ ≤ 2 := not_lt.1 fun hc => h (by rw [hz 0 α₁ hc, zl, zl])
  have h2 : k₂ ≤ 2 := not_lt.1 fun hc => h (by rw [hz 1 α₂ hc, zr, zl])
  have h3 : k₃ ≤ 2 := not_lt.1 fun hc => h (by rw [hz 2 α₃ hc, zr])
  omega

end GWMemoir
