import SFT.Orientation.NeckMatchStab

/-!
# Columns in other coordinates

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Section 6.6: the determinant of a Fredholm operator from a stabilization `(c, π)`.

* `Stab.mapC`: the columns `c ∘ U`, for an isomorphism `U`; **`Stab.read_mapC`**: the reading is carried over by `U`, so equal readings stay equal (`Stab.read_mapC_eq`).
* `appendE`: `ℝ^a × ℝ^b = ℝ^{a+b}`; `sum_appendE`: the columns from two families of vectors.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Module Polyfold

noncomputable section

namespace SFT.Orientation

variable {E F E' F' C C' K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [CompleteSpace C] [NormedAddCommGroup C'] [NormedSpace ℝ C'] [FiniteDimensional ℝ C'] [CompleteSpace C'] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]

namespace Stab

variable {𝒮 : Stab E F C K} {T : FredholmOp E F}

/-- The columns `c ∘ U`. -/
def mapC (𝒮 : Stab E F C K) (U : C' ≃L[ℝ] C) : Stab E F C' K := ⟨𝒮.c ∘L (U : C' →L[ℝ] C), 𝒮.π⟩

theorem op_mapC (U : C' ≃L[ℝ] C) (T : FredholmOp E F) (v : E × C') : ((𝒮.mapC U).op T).1 v = (𝒮.op T).1 ((ContinuousLinearEquiv.refl ℝ E).prodCongr U v) := rfl

theorem good_mapC (U : C' ≃L[ℝ] C) : (𝒮.mapC U).Good T ↔ 𝒮.Good T := by
  have h : ⇑((𝒮.mapC U).op T).1 = ⇑(𝒮.op T).1 ∘ (ContinuousLinearEquiv.refl ℝ E).prodCongr U := funext (op_mapC U T)
  change Function.Bijective ⇑((𝒮.mapC U).op T).1 ↔ Function.Bijective ⇑(𝒮.op T).1
  rw [h]; exact Function.Bijective.of_comp_iff _ ((ContinuousLinearEquiv.refl ℝ E).prodCongr U).bijective

/-- **The reading with the columns `c ∘ U`** is the one with `c`, carried over by `U`. -/
theorem read_mapC (U : C' ≃L[ℝ] C) (e : ∀ v, (zeroCK C' K).1 (U.symm v) = ContinuousLinearEquiv.refl ℝ K ((zeroCK C K).1 v)) (h : 𝒮.Good T) (h' : (𝒮.mapC U).Good T) (r : Or T) : read h' r = conjOr U.symm (ContinuousLinearEquiv.refl ℝ K) e (read h r) := by
  have i : ∀ v, T.1 (ContinuousLinearEquiv.refl ℝ E v) = ContinuousLinearEquiv.refl ℝ F (T.1 v) := fun _ => rfl
  have e1 : ∀ v, (prodOp T (zeroCK C' K)).1 ((ContinuousLinearEquiv.refl ℝ E).prodCongr U.symm v) = (ContinuousLinearEquiv.refl ℝ F).prodCongr (ContinuousLinearEquiv.refl ℝ K) ((prodOp T (zeroCK C K)).1 v) := fun v => Prod.ext rfl (e v.2)
  have e2 : ∀ v, ((𝒮.mapC U).op T).1 ((ContinuousLinearEquiv.refl ℝ E).prodCongr U.symm v) = (ContinuousLinearEquiv.refl ℝ F).prodCongr (ContinuousLinearEquiv.refl ℝ K) ((𝒮.op T).1 v) := fun v => (op_mapC U T _).trans (congrArg (𝒮.op T).1 (Prod.ext rfl (U.apply_symm_apply v.2)))
  refine read_eq_of h' ?_
  have h1 := conj_sumRay _ _ i _ _ e e1 r (read h r)
  rw [conjOr_refl] at h1
  rw [← h1, tr_conj _ _ e1 e2 (𝒮.cpt_op T), read_spec, conjOr_unitOr h h']

/-- **Equal readings stay equal.** -/
theorem read_mapC_eq (U : C' ≃L[ℝ] C) {𝒮' : Stab E' F' C K} {T' : FredholmOp E' F'} {h : 𝒮.Good T} {h₁ : 𝒮'.Good T'} (g : (𝒮.mapC U).Good T) (g₁ : (𝒮'.mapC U).Good T') {r : Or T} {r' : Or T'} (e : read h r = read h₁ r') : read g r = read g₁ r' := by
  rw [read_mapC U (fun _ => rfl) h g, read_mapC U (fun _ => rfl) h₁ g₁, e]

end Stab

/-- `ℝ^a × ℝ^b = ℝ^{a+b}`. -/
def appendE (a b : ℕ) : ((Fin a → ℝ) × (Fin b → ℝ)) ≃L[ℝ] (Fin (a + b) → ℝ) :=
  ((LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv).trans (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) ℝ ℝ)).symm.toContinuousLinearEquiv

theorem appendE_castAdd {a b : ℕ} (x : (Fin a → ℝ) × (Fin b → ℝ)) (i : Fin a) : appendE a b x (Fin.castAdd b i) = x.1 i := by
  change (Sum.elim x.1 x.2) (finSumFinEquiv.symm (Fin.castAdd b i)) = _
  rw [finSumFinEquiv_symm_apply_castAdd]; rfl

theorem appendE_natAdd {a b : ℕ} (x : (Fin a → ℝ) × (Fin b → ℝ)) (i : Fin b) : appendE a b x (Fin.natAdd a i) = x.2 i := by
  change (Sum.elim x.1 x.2) (finSumFinEquiv.symm (Fin.natAdd a i)) = _
  rw [finSumFinEquiv_symm_apply_natAdd]; rfl

/-- A sum over the columns, when each column is the image of a vector of `V₁` or `V₂`. -/
theorem sum_appendE {V₁ V₂ V W : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {a b : ℕ} (P : V →ₗ[ℝ] W) (i₁ : V₁ →ₗ[ℝ] V) (i₂ : V₂ →ₗ[ℝ] V) {c : Fin (a + b) → W} {e₁ : Fin a → V₁} {e₂ : Fin b → V₂}
    (h₁ : ∀ i, c (Fin.castAdd b i) = P (i₁ (e₁ i))) (h₂ : ∀ i, c (Fin.natAdd a i) = P (i₂ (e₂ i))) (y : (Fin a → ℝ) × (Fin b → ℝ)) : ∑ l, appendE a b y l • c l = P (i₁ (∑ i, y.1 i • e₁ i) + i₂ (∑ i, y.2 i • e₂ i)) := by
  rw [Fin.sum_univ_add, map_add, map_sum, map_sum, map_sum, map_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · rw [appendE_castAdd, map_smul, map_smul, h₁ i]
  · rw [appendE_natAdd, map_smul, map_smul, h₂ i]

/-- The same for one family of columns. -/
theorem sum_cols {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {a : ℕ} (P : V →ₗ[ℝ] W) {c : Fin a → W} {e : Fin a → V} (h : ∀ i, c i = P (e i)) (y : Fin a → ℝ) : ∑ i, y i • c i = P (∑ i, y i • e i) := by
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h i]

end SFT.Orientation
