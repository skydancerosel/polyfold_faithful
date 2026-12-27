import Polyfold.Chapter6.DirectSumDet
import Polyfold.Chapter6.StabilizationContinuity

/-!
# The determinant of a direct sum and good left-projections

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.1–1.8.2 (Axioms C1, C2); Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definition 6.4.16 and Proposition 6.4.10.

The map `det T ⊗ det S → det (T ⊕ S)`, `(a ⊗ d*) ⊗ (a' ⊗ d'*) ↦ (a ∧ a') ⊗ (d ∧ d')*` of Definition 6.4.16 is defined by the kernels and cokernels, whose dimensions jump. The topology of the determinant bundle is given by
the isomorphisms `γ^P_T : det T → det (P T)`. This file has the comparison of the two:

  `γ^{P ⊕ P'} (x ⊕ y) = (-1)^{j · dim} (γ^P x ⊕ γ^{P'} y)`,

`j = dim ker (P T) - dim ker T`, `dim = dim ker S + dim coker S`. With the sign `(-1)^{dim coker T · ind S}` the map commutes with the isomorphisms `γ`.

* `directSumDet_wedge`: Definition 6.4.16 for families of vectors.
* `isGoodLeftProj_prodMap`: `P ⊕ P'` is a good left-projection for `T ⊕ S`.
* **`gammaProj_directSumDet`**: the formula above.
* `sumSign`, **`detSum`**: the sign and the map `(x, y) ↦ (-1)^{dim coker T · ind S} x ⊕ y`; **`gammaProj_detSum`**: `γ^{P ⊕ P'} (detSum x y) = detSum (γ^P x) (γ^{P'} y)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold

noncomputable section

namespace SFT.Orientation

/-! ## 1. Wedges -/

section Wedge

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

theorem wedge_congr {k : ℕ} {v w : Fin k → M} (h : v = w) (hv : k = finrank ℝ M) (hw : k = finrank ℝ M) : wedge v hv = wedge w hw := by
  subst h; rfl

theorem comp_append' {M' : Type*} {p q : ℕ} (f : M → M') (u : Fin p → M) (v : Fin q → M) : f ∘ Fin.append u v = Fin.append (f ∘ u) (f ∘ v) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- Two independent families in the summands of a direct sum are independent. -/
theorem linearIndependent_append {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] {f : A →ₗ[ℝ] M} {g : B →ₗ[ℝ] M} (h : Function.Injective (LinearMap.coprod f g))
    {p q : ℕ} {u : Fin p → A} {v : Fin q → B} (hu : LinearIndependent ℝ u) (hv : LinearIndependent ℝ v) : LinearIndependent ℝ (Fin.append (f ∘ u) (g ∘ v)) := by
  have h1 := ((linearIndependent_inl_union_inr' hu hv).map' (LinearMap.coprod f g) (LinearMap.ker_eq_bot.2 h)).comp finSumFinEquiv.symm finSumFinEquiv.symm.injective
  have e : (LinearMap.coprod f g ∘ Sum.elim (LinearMap.inl ℝ A B ∘ u) (LinearMap.inr ℝ A B ∘ v)) ∘ finSumFinEquiv.symm = Fin.append (f ∘ u) (g ∘ v) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  exact e ▸ h1

open ExteriorAlgebra in
/-- `(u ∧ v) ∧ (w ∧ x) = (-1)^{qr} (u ∧ w) ∧ (v ∧ x)`, for `q` vectors `v` and `r` vectors `w`. -/
theorem wedge_middle {p q r s : ℕ} (u : Fin p → M) (v : Fin q → M) (w : Fin r → M) (x : Fin s → M) (h1 : p + q + (r + s) = finrank ℝ M) (h2 : p + r + (q + s) = finrank ℝ M) :
    wedge (Fin.append (Fin.append u v) (Fin.append w x)) h1 = (-1 : ℝ) ^ (q * r) • wedge (Fin.append (Fin.append u w) (Fin.append v x)) h2 := by
  apply Subtype.ext
  simp only [coe_wedge, SetLike.val_smul]
  rw [← ιMulti_mul_ιMulti, ← ιMulti_mul_ιMulti, ← ιMulti_mul_ιMulti, ← ιMulti_mul_ιMulti, ← ιMulti_mul_ιMulti, ← ιMulti_mul_ιMulti]
  calc ιMulti ℝ p u * ιMulti ℝ q v * (ιMulti ℝ r w * ιMulti ℝ s x) = ιMulti ℝ p u * (ιMulti ℝ q v * ιMulti ℝ r w) * ιMulti ℝ s x := by simp only [mul_assoc]
    _ = _ := by rw [ιMulti_mul_comm, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]

theorem negOne_pow_ne (n : ℕ) : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)

theorem negOne_pow_inv (n : ℕ) : ((-1 : ℝ) ^ n)⁻¹ = (-1) ^ n := by rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> norm_num

theorem negOne_pow_congr {a b : ℕ} (h : Even (a + b)) : (-1 : ℝ) ^ a = (-1) ^ b := by
  have h1 : (-1 : ℝ) ^ a * (-1) ^ b = 1 := by rw [← pow_add, h.neg_one_pow]
  have h2 : (-1 : ℝ) ^ b * (-1) ^ b = 1 := by rw [← pow_add, (Even.add_self b).neg_one_pow]
  exact mul_right_cancel₀ (negOne_pow_ne b) (h1.trans h2.symm)

/-- `(± v)* = ± v*`. -/
theorem dualVec_sign_smul {L : Type*} [AddCommGroup L] [Module ℝ L] (v : L) (n : ℕ) : dualVec ((-1 : ℝ) ^ n • v) = (-1 : ℝ) ^ n • dualVec v := by
  rw [dualVec_smul_of_ne_zero v (negOne_pow_ne n), negOne_pow_inv]

/-- Moving signs through an identity. -/
theorem sign_transfer {N N' N'' : Type*} [AddCommMonoid N] [Module ℝ N] [AddCommMonoid N'] [Module ℝ N'] [AddCommMonoid N''] [Module ℝ N''] {G : N ≃ₗ[ℝ] N'} {q : N'' ≃ₗ[ℝ] N'} {u : N} {v : N''} {a b c : ℕ}
    (h : G u = (-1 : ℝ) ^ b • q v) (he : Even (a + b + c)) : G ((-1 : ℝ) ^ a • u) = q ((-1 : ℝ) ^ c • v) := by
  rw [map_smul, map_smul, h, smul_smul, ← pow_add, negOne_pow_congr he]

/-- `(± u) ⊗ (± v)* = ± u ⊗ v*`. -/
theorem sign_tmul_dualVec {L L' : Type*} [AddCommGroup L] [Module ℝ L] [AddCommGroup L'] [Module ℝ L'] {u u' : L} {v v' : L'} {p q r : ℕ} (hu : u = (-1 : ℝ) ^ p • u') (hv : v = (-1 : ℝ) ^ q • v') (h : p + q = r) :
    u ⊗ₜ[ℝ] dualVec v = (-1 : ℝ) ^ r • (u' ⊗ₜ[ℝ] dualVec v') := by
  subst h
  rw [hu, hv, dualVec_sign_smul, TensorProduct.smul_tmul_smul, ← pow_add]

/-- An identity between bilinear expressions on two lines holds if it holds for one pair of nonzero vectors. -/
theorem bilinear_smul {L₁ L₂ M₁ M₂ N N' N'' : Type*} [AddCommGroup L₁] [Module ℝ L₁] [AddCommGroup L₂] [Module ℝ L₂] [AddCommGroup M₁] [Module ℝ M₁] [AddCommGroup M₂] [Module ℝ M₂]
    [AddCommGroup N] [Module ℝ N] [AddCommGroup N'] [Module ℝ N'] [AddCommGroup N''] [Module ℝ N''] {A : L₁ ⊗[ℝ] L₂ →ₗ[ℝ] N} {G : N ≃ₗ[ℝ] N'} {g₁ : L₁ ≃ₗ[ℝ] M₁} {g₂ : L₂ ≃ₗ[ℝ] M₂} {B : M₁ ⊗[ℝ] M₂ →ₗ[ℝ] N''}
    {q : N'' ≃ₗ[ℝ] N'} {s : ℝ} {u : L₁} {v : L₂} (h1 : finrank ℝ L₁ = 1) (h2 : finrank ℝ L₂ = 1) (hu : u ≠ 0) (hv : v ≠ 0) (h : G (A (u ⊗ₜ v)) = s • q (B (g₁ u ⊗ₜ g₂ v))) (x : L₁) (y : L₂) :
    G (A (x ⊗ₜ y)) = s • q (B (g₁ x ⊗ₜ g₂ y)) := by
  obtain ⟨c₁, rfl⟩ := _root_.exists_smul_eq_of_finrank_eq_one h1 hu x
  obtain ⟨c₂, rfl⟩ := _root_.exists_smul_eq_of_finrank_eq_one h2 hv y
  rw [map_smul g₁, map_smul g₂, TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul, map_smul A, map_smul B, map_smul G, map_smul q, h, smul_comm]

end Wedge

/-! ## 2. The direct sum for families -/

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F']
  {T : E →L[ℝ] F} {S : E' →L[ℝ] F'}

/-- A nonzero vector of the line `det T`. -/
theorem basisVec_ne_zero {k l : ℕ} (a : Basis (Fin k) ℝ (LinearMap.ker (T : E →ₗ[ℝ] F))) (hk : k = finrank ℝ (LinearMap.ker (T : E →ₗ[ℝ] F))) (d : Basis (Fin l) ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)))
    (hl : l = finrank ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F))) (hT : T.IsFredholm) : wedge a hk ⊗ₜ[ℝ] dualVec (wedge d hl) ≠ 0 := by
  have := hT.finite_ker
  have : FiniteDimensional ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) := hT.finite_coker
  exact tmul_ne_zero_of_ne_zero (wedge_basis_ne_zero' a hk) (dualVec_ne_zero finrank_maxPow (wedge_basis_ne_zero' d hl))

/-- **Definition 6.4.16 for families of vectors.** -/
theorem directSumDet_wedge (hT : T.IsFredholm) (hS : S.IsFredholm) {n l n' l' : ℕ} {a : Fin n → LinearMap.ker (T : E →ₗ[ℝ] F)} (ha : LinearIndependent ℝ a)
    (hn : n = finrank ℝ (LinearMap.ker (T : E →ₗ[ℝ] F))) {d : Fin l → F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)} (hd : LinearIndependent ℝ d) (hl : l = finrank ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)))
    {a' : Fin n' → LinearMap.ker (S : E' →ₗ[ℝ] F')} (ha' : LinearIndependent ℝ a') (hn' : n' = finrank ℝ (LinearMap.ker (S : E' →ₗ[ℝ] F')))
    {d' : Fin l' → F' ⧸ LinearMap.range (S : E' →ₗ[ℝ] F')} (hd' : LinearIndependent ℝ d') (hl' : l' = finrank ℝ (F' ⧸ LinearMap.range (S : E' →ₗ[ℝ] F')))
    (h1 : n + n' = finrank ℝ (LinearMap.ker ((T.prodMap S : E × E' →L[ℝ] F × F') : E × E' →ₗ[ℝ] F × F')))
    (h2 : l + l' = finrank ℝ ((F × F') ⧸ LinearMap.range ((T.prodMap S : E × E' →L[ℝ] F × F') : E × E' →ₗ[ℝ] F × F'))) :
    directSumDet hT hS ((wedge a hn ⊗ₜ dualVec (wedge d hl)) ⊗ₜ (wedge a' hn' ⊗ₜ dualVec (wedge d' hl'))) =
      wedge (Fin.append (kerInl T S ∘ a) (kerInr T S ∘ a')) h1 ⊗ₜ dualVec (wedge (Fin.append (cokerInl T S ∘ d) (cokerInr T S ∘ d')) h2) := by
  have := hT.finite_ker
  have := hS.finite_ker
  have : FiniteDimensional ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) := hT.finite_coker
  have : FiniteDimensional ℝ (F' ⧸ LinearMap.range (S : E' →ₗ[ℝ] F')) := hS.finite_coker
  subst hn hl hn' hl'
  have key := definition_6_4_16 hT hS (basisOfLinearIndependentOfCardEqFinrank' a ha (by simp)) (basisOfLinearIndependentOfCardEqFinrank' d hd (by simp))
    (basisOfLinearIndependentOfCardEqFinrank' a' ha' (by simp)) (basisOfLinearIndependentOfCardEqFinrank' d' hd' (by simp))
  rw [directSumVec] at key
  simpa only [coe_basisOfLinearIndependentOfCardEqFinrank'] using key

/-! ## 3. Good left-projections -/

variable {P : F →L[ℝ] F} {P' : F' →L[ℝ] F'}

/-- `(P ⊕ P') (T ⊕ S) = (P T) ⊕ (P' S)`. -/
theorem prodMap_comp_prodMap' (P : F →L[ℝ] F) (P' : F' →L[ℝ] F') (T : E →L[ℝ] F) (S : E' →L[ℝ] F') :
    ((P ∘L T).prodMap (P' ∘L S) : E × E' →ₗ[ℝ] F × F') = (((P.prodMap P') ∘L (T.prodMap S) : E × E' →L[ℝ] F × F') : E × E' →ₗ[ℝ] F × F') := rfl

theorem range_prodMap (T : E →L[ℝ] F) (S : E' →L[ℝ] F') :
    LinearMap.range ((T.prodMap S : E × E' →L[ℝ] F × F') : E × E' →ₗ[ℝ] F × F') = (LinearMap.range (T : E →ₗ[ℝ] F)).prod (LinearMap.range (S : E' →ₗ[ℝ] F')) := by
  ext ⟨f, f'⟩
  exact ⟨fun ⟨⟨e, e'⟩, h⟩ => ⟨⟨e, congrArg Prod.fst h⟩, ⟨e', congrArg Prod.snd h⟩⟩, fun ⟨⟨e, he⟩, ⟨e', he'⟩⟩ => ⟨(e, e'), Prod.ext he he'⟩⟩

/-- **`P ⊕ P' ∈ Π_{T ⊕ S}`** for `P ∈ Π_T`, `P' ∈ Π_S`. -/
theorem isGoodLeftProj_prodMap (g : IsGoodLeftProj T P) (g' : IsGoodLeftProj S P') : IsGoodLeftProj (T.prodMap S) (P.prodMap P') where
  isProj := ContinuousLinearMap.ext fun x => Prod.ext (DFunLike.congr_fun g.isProj x.1) (DFunLike.congr_fun g'.isProj x.2)
  finite_coker := by
    have := g.finite_coker
    have := g'.finite_coker
    exact (cokerProdEquiv P P').finiteDimensional
  range_comp := by rw [← prodMap_comp_prodMap', range_prodMap, range_prodMap, g.range_comp, g'.range_comp]

/-! ## 4. The comparison -/

/-- The data of formula (91) for `E(T, P)` and bases of `ker T`, `coker T`. -/
theorem exists_projSeq_data (hT : T.IsFredholm) (g : IsGoodLeftProj T P) {n l : ℕ} {a : Fin n → LinearMap.ker (T : E →ₗ[ℝ] F)} (ha : LinearIndependent ℝ a) (hn : n = finrank ℝ (LinearMap.ker (T : E →ₗ[ℝ] F)))
    (d : Fin l → F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) (hl : l = finrank ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F))) :
    ∃ (j : ℕ) (b : Fin j → LinearMap.ker ((P ∘L T : E →L[ℝ] F) : E →ₗ[ℝ] F)) (c : Fin l → F ⧸ LinearMap.range (P : F →ₗ[ℝ] F)), LinearIndependent ℝ (Fin.append (projSeqJ T P ∘ a) b) ∧
      n + j = finrank ℝ (LinearMap.ker ((P ∘L T : E →L[ℝ] F) : E →ₗ[ℝ] F)) ∧ (∀ i, projSeqPi (T := T) g.isProj (c i) = d i) ∧ l + j = finrank ℝ (F ⧸ LinearMap.range ((P ∘L T : E →L[ℝ] F) : E →ₗ[ℝ] F)) := by
  have := hT.finite_ker
  have : FiniteDimensional ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) := hT.finite_coker
  have := g.finite_coker
  have := (g.isFredholm_comp hT).finite_ker
  have h1 := (proposition_6_4_10 g).1
  have h := exists_linearIndependent_append (projSeqJ T P) h1 ha hn
  refine h.elim fun j h => h.elim fun b h => ?_
  exact ⟨j, b, fun i => ((proposition_6_4_10 g).2.2.2 (d i)).choose, h.1, h.2, fun i => ((proposition_6_4_10 g).2.2.2 (d i)).choose_spec, ((projSeq g).finrank_eq_of_families hn hl h.2).trans (cokerCompEquiv g).symm.finrank_eq⟩

section Compare

variable {n l n' l' j j' : ℕ} {a : Fin n → LinearMap.ker (T : E →ₗ[ℝ] F)} {a' : Fin n' → LinearMap.ker (S : E' →ₗ[ℝ] F')} {b : Fin j → LinearMap.ker ((P ∘L T : E →L[ℝ] F) : E →ₗ[ℝ] F)}
  {b' : Fin j' → LinearMap.ker ((P' ∘L S : E' →L[ℝ] F') : E' →ₗ[ℝ] F')}

/-- `ker (P T) → ker ((P ⊕ P') (T ⊕ S))`. -/
def kInl (T : E →L[ℝ] F) (S : E' →L[ℝ] F') (P : F →L[ℝ] F) (P' : F' →L[ℝ] F') :
    LinearMap.ker ((P ∘L T : E →L[ℝ] F) : E →ₗ[ℝ] F) →ₗ[ℝ] LinearMap.ker (((P.prodMap P') ∘L (T.prodMap S) : E × E' →L[ℝ] F × F') : E × E' →ₗ[ℝ] F × F') :=
  kerInl (P ∘L T) (P' ∘L S)

/-- `ker (P' S) → ker ((P ⊕ P') (T ⊕ S))`. -/
def kInr (T : E →L[ℝ] F) (S : E' →L[ℝ] F') (P : F →L[ℝ] F) (P' : F' →L[ℝ] F') :
    LinearMap.ker ((P' ∘L S : E' →L[ℝ] F') : E' →ₗ[ℝ] F') →ₗ[ℝ] LinearMap.ker (((P.prodMap P') ∘L (T.prodMap S) : E × E' →L[ℝ] F × F') : E × E' →ₗ[ℝ] F × F') :=
  kerInr (P ∘L T) (P' ∘L S)

theorem injective_kIn : Function.Injective (LinearMap.coprod (kInl T S P P') (kInr T S P P')) := (bijective_coprod_kerInl_kerInr (P ∘L T) (P' ∘L S)).1

theorem linearIndependent_kIn {p q : ℕ} {u : Fin p → LinearMap.ker ((P ∘L T : E →L[ℝ] F) : E →ₗ[ℝ] F)} {v : Fin q → LinearMap.ker ((P' ∘L S : E' →L[ℝ] F') : E' →ₗ[ℝ] F')}
    (hu : LinearIndependent ℝ u) (hv : LinearIndependent ℝ v) : LinearIndependent ℝ (Fin.append (kInl T S P P' ∘ u) (kInr T S P P' ∘ v)) :=
  have h := injective_kIn (T := T) (S := S) (P := P) (P' := P')
  linearIndependent_append (f := kInl T S P P') (g := kInr T S P P') h hu hv

theorem linearIndependent_kerIn (T : E →L[ℝ] F) (S : E' →L[ℝ] F') {p q : ℕ} {u : Fin p → LinearMap.ker (T : E →ₗ[ℝ] F)} {v : Fin q → LinearMap.ker (S : E' →ₗ[ℝ] F')}
    (hu : LinearIndependent ℝ u) (hv : LinearIndependent ℝ v) : LinearIndependent ℝ (Fin.append (kerInl T S ∘ u) (kerInr T S ∘ v)) :=
  have h := (bijective_coprod_kerInl_kerInr T S).1
  linearIndependent_append (f := kerInl T S) (g := kerInr T S) h hu hv

theorem linearIndependent_cokerIn (T : E →L[ℝ] F) (S : E' →L[ℝ] F') {p q : ℕ} {u : Fin p → F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)} {v : Fin q → F' ⧸ LinearMap.range (S : E' →ₗ[ℝ] F')}
    (hu : LinearIndependent ℝ u) (hv : LinearIndependent ℝ v) : LinearIndependent ℝ (Fin.append (cokerInl T S ∘ u) (cokerInr T S ∘ v)) :=
  have h := (bijective_coprod_cokerInl_cokerInr T S).1
  linearIndependent_append (f := cokerInl T S) (g := cokerInr T S) h hu hv

theorem projSeqJ_append : projSeqJ (T.prodMap S) (P.prodMap P') ∘ Fin.append (kerInl T S ∘ a) (kerInr T S ∘ a') = Fin.append (kInl T S P P' ∘ projSeqJ T P ∘ a) (kInr T S P P' ∘ projSeqJ S P' ∘ a') := by
  rw [comp_append']; rfl

theorem projSeqPhi_kInl (w) : projSeqPhi (T.prodMap S) (P.prodMap P') (kInl T S P P' w) = cokerInl P P' (projSeqPhi T P w) := congrArg Submodule.Quotient.mk (Prod.ext rfl (map_zero S))

theorem projSeqPhi_kInr (w) : projSeqPhi (T.prodMap S) (P.prodMap P') (kInr T S P P' w) = cokerInr P P' (projSeqPhi S P' w) := congrArg Submodule.Quotient.mk (Prod.ext (map_zero T) rfl)

theorem projSeqPi_inl (h : P ∘L P = P) (hW : (P.prodMap P') ∘L (P.prodMap P') = P.prodMap P') (q) : projSeqPi (T := T.prodMap S) hW (cokerInl P P' q) = cokerInl T S (projSeqPi (T := T) h q) := by
  induction q using Submodule.Quotient.induction_on with
  | H f => exact congrArg Submodule.Quotient.mk (Prod.ext rfl ((congrArg (fun z => (0 : F') - z) (map_zero P')).trans (sub_zero _)))

theorem projSeqPi_inr (h : P' ∘L P' = P') (hW : (P.prodMap P') ∘L (P.prodMap P') = P.prodMap P') (q) : projSeqPi (T := T.prodMap S) hW (cokerInr P P' q) = cokerInr T S (projSeqPi (T := S) h q) := by
  induction q using Submodule.Quotient.induction_on with
  | H f => exact congrArg Submodule.Quotient.mk (Prod.ext ((congrArg (fun z => (0 : F) - z) (map_zero P)).trans (sub_zero _)) rfl)

theorem cokerComp_inl (g : IsGoodLeftProj T P) (gW : IsGoodLeftProj (T.prodMap S) (P.prodMap P')) (q) : (cokerCompEquiv gW).symm (cokerInl P P' q) =
    Submodule.quotEquivOfEq _ _ (by rw [prodMap_comp_prodMap']) (cokerInl (P ∘L T) (P' ∘L S) ((cokerCompEquiv g).symm q)) := by
  induction q using Submodule.Quotient.induction_on with
  | H f => rfl

theorem cokerComp_inr (g' : IsGoodLeftProj S P') (gW : IsGoodLeftProj (T.prodMap S) (P.prodMap P')) (q) : (cokerCompEquiv gW).symm (cokerInr P P' q) =
    Submodule.quotEquivOfEq _ _ (by rw [prodMap_comp_prodMap']) (cokerInr (P ∘L T) (P' ∘L S) ((cokerCompEquiv g').symm q)) := by
  induction q using Submodule.Quotient.induction_on with
  | H f => rfl

variable {d : Fin l → F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)} {d' : Fin l' → F' ⧸ LinearMap.range (S : E' →ₗ[ℝ] F')} {c : Fin l → F ⧸ LinearMap.range (P : F →ₗ[ℝ] F)} {c' : Fin l' → F' ⧸ LinearMap.range (P' : F' →ₗ[ℝ] F')}

set_option maxHeartbeats 400000 in
/-- The comparison for families of vectors. -/
theorem gammaProj_directSumDet_wedge (hT : T.IsFredholm) (hS : S.IsFredholm) (g : IsGoodLeftProj T P) (g' : IsGoodLeftProj S P') (hW : (T.prodMap S).IsFredholm) (gW : IsGoodLeftProj (T.prodMap S) (P.prodMap P'))
    (ha : LinearIndependent ℝ a) (hn : n = finrank ℝ (LinearMap.ker (T : E →ₗ[ℝ] F))) (hd : LinearIndependent ℝ d) (hl : l = finrank ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)))
    (hb : LinearIndependent ℝ (Fin.append (projSeqJ T P ∘ a) b)) (hj : n + j = finrank ℝ (LinearMap.ker ((P ∘L T : E →L[ℝ] F) : E →ₗ[ℝ] F)))
    (hc : ∀ i, projSeqPi (T := T) g.isProj (c i) = d i) (hC : l + j = finrank ℝ (F ⧸ LinearMap.range ((P ∘L T : E →L[ℝ] F) : E →ₗ[ℝ] F)))
    (ha' : LinearIndependent ℝ a') (hn' : n' = finrank ℝ (LinearMap.ker (S : E' →ₗ[ℝ] F'))) (hd' : LinearIndependent ℝ d') (hl' : l' = finrank ℝ (F' ⧸ LinearMap.range (S : E' →ₗ[ℝ] F')))
    (hb' : LinearIndependent ℝ (Fin.append (projSeqJ S P' ∘ a') b')) (hj' : n' + j' = finrank ℝ (LinearMap.ker ((P' ∘L S : E' →L[ℝ] F') : E' →ₗ[ℝ] F')))
    (hc' : ∀ i, projSeqPi (T := S) g'.isProj (c' i) = d' i) (hC' : l' + j' = finrank ℝ (F' ⧸ LinearMap.range ((P' ∘L S : E' →L[ℝ] F') : E' →ₗ[ℝ] F'))) :
    gammaProj hW gW (directSumDet hT hS ((wedge a hn ⊗ₜ dualVec (wedge d hl)) ⊗ₜ (wedge a' hn' ⊗ₜ dualVec (wedge d' hl')))) =
      (-1 : ℝ) ^ (j * (n' + l')) • linDetEquivOfEq (prodMap_comp_prodMap' P P' T S) (directSumDet (g.isFredholm_comp hT) (g'.isFredholm_comp hS)
        (gammaProj hT g (wedge a hn ⊗ₜ dualVec (wedge d hl)) ⊗ₜ gammaProj hS g' (wedge a' hn' ⊗ₜ dualVec (wedge d' hl')))) := by
  have := hT.finite_ker
  have := hS.finite_ker
  have : FiniteDimensional ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) := hT.finite_coker
  have : FiniteDimensional ℝ (F' ⧸ LinearMap.range (S : E' →ₗ[ℝ] F')) := hS.finite_coker
  have := g.finite_coker
  have := g'.finite_coker
  have fT := g.isFredholm_comp hT
  have fS := g'.isFredholm_comp hS
  have fW := gW.isFredholm_comp hW
  have := fT.finite_ker
  have := fS.finite_ker
  have : FiniteDimensional ℝ ((F × F') ⧸ LinearMap.range (((P.prodMap P') ∘L (T.prodMap S) : E × E' →L[ℝ] F × F') : E × E' →ₗ[ℝ] F × F')) := fW.finite_coker
  have li := ((projSeq g).linearIndependent_append_lift ha hn hd hl hb hj hc (hC.trans (cokerCompEquiv g).finrank_eq)).map' (cokerCompEquiv g).symm.toLinearMap (cokerCompEquiv g).symm.ker
  have li' := ((projSeq g').linearIndependent_append_lift ha' hn' hd' hl' hb' hj' hc' (hC'.trans (cokerCompEquiv g').finrank_eq)).map' (cokerCompEquiv g').symm.toLinearMap (cokerCompEquiv g').symm.ker
  have kT := (congrArg₂ _ hj hj').trans (finrank_ker_prodMap (P ∘L T) (P' ∘L S) fT fS)
  have cT := (congrArg₂ _ hC hC').trans (finrank_coker_prodMap (P ∘L T) (P' ∘L S) fT fS)
  have k0 := (congrArg₂ _ hn hn').trans (finrank_ker_prodMap T S hT hS)
  have c0 := (congrArg₂ _ hl hl').trans (finrank_coker_prodMap T S hT hS)
  have la := linearIndependent_kerIn T S ha ha'
  have ld := linearIndependent_cokerIn T S hd hd'
  have h4 : n + n' + (j + j') = finrank ℝ (LinearMap.ker (((P.prodMap P') ∘L (T.prodMap S) : E × E' →L[ℝ] F × F') : E × E' →ₗ[ℝ] F × F')) := (Nat.add_add_add_comm n n' j j').trans kT
  have h5 : l + l' + (j + j') = finrank ℝ ((F × F') ⧸ LinearMap.range (((P.prodMap P') ∘L (T.prodMap S) : E × E' →L[ℝ] F × F') : E × E' →ₗ[ℝ] F × F')) := (Nat.add_add_add_comm l l' j j').trans cT
  have lk : LinearIndependent ℝ (Fin.append (kInl T S P P' ∘ Fin.append (projSeqJ T P ∘ a) b) (kInr T S P P' ∘ Fin.append (projSeqJ S P' ∘ a') b')) := linearIndependent_kIn hb hb'
  have := fW.finite_ker
  have := (isFredholm_prodMap (P ∘L T) (P' ∘L S) fT fS).finite_ker
  have : FiniteDimensional ℝ ((F × F') ⧸ LinearMap.range ((P ∘L T).prodMap (P' ∘L S) : E × E' →ₗ[ℝ] F × F')) := (isFredholm_prodMap (P ∘L T) (P' ∘L S) fT fS).finite_coker
  -- the reordering in the kernel
  have r1 : wedge (Fin.append (projSeqJ (T.prodMap S) (P.prodMap P') ∘ Fin.append (kerInl T S ∘ a) (kerInr T S ∘ a')) (Fin.append (kInl T S P P' ∘ b) (kInr T S P P' ∘ b'))) h4 =
      (-1 : ℝ) ^ (n' * j) • wedge (Fin.append (kInl T S P P' ∘ Fin.append (projSeqJ T P ∘ a) b) (kInr T S P P' ∘ Fin.append (projSeqJ S P' ∘ a') b')) kT := by
    rw [comp_append' (kInl T S P P'), comp_append' (kInr T S P P'), projSeqJ_append]
    exact wedge_middle _ _ _ _ _ _
  have lb : LinearIndependent ℝ (Fin.append (projSeqJ (T.prodMap S) (P.prodMap P') ∘ Fin.append (kerInl T S ∘ a) (kerInr T S ∘ a')) (Fin.append (kInl T S P P' ∘ b) (kInr T S P P' ∘ b'))) := by
    rw [← wedge_ne_zero_iff h4, r1]
    exact smul_ne_zero (negOne_pow_ne _) ((wedge_ne_zero_iff kT).2 lk)
  -- the reordering in the cokernel
  let q := Submodule.quotEquivOfEq (LinearMap.range ((P ∘L T).prodMap (P' ∘L S) : E × E' →ₗ[ℝ] F × F')) (LinearMap.range (((P.prodMap P') ∘L (T.prodMap S) : E × E' →L[ℝ] F × F') : E × E' →ₗ[ℝ] F × F')) (by rw [prodMap_comp_prodMap' P P' T S])
  have r2 : wedge ((cokerCompEquiv gW).symm ∘ Fin.append (Fin.append (cokerInl P P' ∘ c) (cokerInr P P' ∘ c')) (projSeqPhi (T.prodMap S) (P.prodMap P') ∘ Fin.append (kInl T S P P' ∘ b) (kInr T S P P' ∘ b'))) h5 =
      (-1 : ℝ) ^ (l' * j) • wedge (q ∘ Fin.append (cokerInl (P ∘L T) (P' ∘L S) ∘ (cokerCompEquiv g).symm ∘ Fin.append c (projSeqPhi T P ∘ b)) (cokerInr (P ∘L T) (P' ∘L S) ∘ (cokerCompEquiv g').symm ∘ Fin.append c' (projSeqPhi S P' ∘ b'))) cT := by
    have w1 : (cokerCompEquiv gW).symm ∘ Fin.append (Fin.append (cokerInl P P' ∘ c) (cokerInr P P' ∘ c')) (projSeqPhi (T.prodMap S) (P.prodMap P') ∘ Fin.append (kInl T S P P' ∘ b) (kInr T S P P' ∘ b')) =
        Fin.append (Fin.append (fun i => q (cokerInl (P ∘L T) (P' ∘L S) ((cokerCompEquiv g).symm (c i)))) (fun i => q (cokerInr (P ∘L T) (P' ∘L S) ((cokerCompEquiv g').symm (c' i)))))
          (Fin.append (fun i => q (cokerInl (P ∘L T) (P' ∘L S) ((cokerCompEquiv g).symm (projSeqPhi T P (b i))))) (fun i => q (cokerInr (P ∘L T) (P' ∘L S) ((cokerCompEquiv g').symm (projSeqPhi S P' (b' i)))))) := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        simp only [Function.comp_apply, Fin.append_left, Fin.append_right, projSeqPhi_kInl, projSeqPhi_kInr, cokerComp_inl g gW, cokerComp_inr g' gW] <;> rfl
    have w2 : q ∘ Fin.append (cokerInl (P ∘L T) (P' ∘L S) ∘ (cokerCompEquiv g).symm ∘ Fin.append c (projSeqPhi T P ∘ b)) (cokerInr (P ∘L T) (P' ∘L S) ∘ (cokerCompEquiv g').symm ∘ Fin.append c' (projSeqPhi S P' ∘ b')) =
        Fin.append (Fin.append (fun i => q (cokerInl (P ∘L T) (P' ∘L S) ((cokerCompEquiv g).symm (c i)))) (fun i => q (cokerInl (P ∘L T) (P' ∘L S) ((cokerCompEquiv g).symm (projSeqPhi T P (b i))))))
          (Fin.append (fun i => q (cokerInr (P ∘L T) (P' ∘L S) ((cokerCompEquiv g').symm (c' i)))) (fun i => q (cokerInr (P ∘L T) (P' ∘L S) ((cokerCompEquiv g').symm (projSeqPhi S P' (b' i)))))) := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        simp only [Function.comp_apply, Fin.append_left, Fin.append_right]
    rw [w1, w2]
    exact wedge_middle _ _ _ _ _ _
  have hcW : ∀ i, projSeqPi (T := T.prodMap S) gW.isProj (Fin.append (cokerInl P P' ∘ c) (cokerInr P P' ∘ c') i) = Fin.append (cokerInl T S ∘ d) (cokerInr T S ∘ d') i := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Function.comp_apply, Fin.append_left, projSeqPi_inl g.isProj, hc]
    · simp only [Function.comp_apply, Fin.append_right, projSeqPi_inr g'.isProj, hc']
  have lr : LinearIndependent ℝ (Fin.append (cokerInl (P ∘L T) (P' ∘L S) ∘ (cokerCompEquiv g).symm ∘ Fin.append c (projSeqPhi T P ∘ b)) (cokerInr (P ∘L T) (P' ∘L S) ∘ (cokerCompEquiv g').symm ∘ Fin.append c' (projSeqPhi S P' ∘ b'))) :=
    linearIndependent_cokerIn (P ∘L T) (P' ∘L S) li li'
  have hL := gammaProj_wedge_tmul hW gW la k0 ld c0 lb h4 hcW h5
  have hS2 := sign_tmul_dualVec r1 r2 (show n' * j + l' * j = j * (n' + l') by ring)
  have hR := congrArg (linDetEquivOfEq (prodMap_comp_prodMap' P P' T S)) (directSumDet_wedge fT fS hb hj li hC hb' hj' li' hC' kT cT)
  have hR2 := linDetEquivOfEq_tmul (prodMap_comp_prodMap' P P' T S) (Fin.append (kerInl (P ∘L T) (P' ∘L S) ∘ Fin.append (projSeqJ T P ∘ a) b) (kerInr (P ∘L T) (P' ∘L S) ∘ Fin.append (projSeqJ S P' ∘ a') b')) kT _ lr cT
  have hA := congrArg (gammaProj hW gW) (directSumDet_wedge hT hS ha hn hd hl ha' hn' hd' hl' k0 c0)
  have hG := gammaProj_wedge_tmul hT g ha hn hd hl hb hj hc hC
  have hG' := gammaProj_wedge_tmul hS g' ha' hn' hd' hl' hb' hj' hc' hC'
  have hGG := congrArg₂ (fun u v => linDetEquivOfEq (prodMap_comp_prodMap' P P' T S) (directSumDet fT fS (u ⊗ₜ v))) hG hG'
  have hF := hA.trans (hL.trans hS2)
  have hB := hGG.trans (hR.trans hR2)
  exact hF.trans (congrArg (fun z => (-1 : ℝ) ^ (j * (n' + l')) • z) hB.symm)

end Compare

/-- The four dimensions for `P T`: `dim ker (P T) = dim ker T + j`, `dim coker (P T) = dim coker T + j`. -/
theorem exists_jump (hT : T.IsFredholm) (g : IsGoodLeftProj T P) : ∃ j, finrank ℝ (LinearMap.ker (T : E →ₗ[ℝ] F)) + j = finrank ℝ (LinearMap.ker ((P ∘L T : E →L[ℝ] F) : E →ₗ[ℝ] F)) ∧
    finrank ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) + j = finrank ℝ (F ⧸ LinearMap.range ((P ∘L T : E →L[ℝ] F) : E →ₗ[ℝ] F)) := by
  have := hT.finite_ker
  have : FiniteDimensional ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) := hT.finite_coker
  have := g.finite_coker
  have := (g.isFredholm_comp hT).finite_ker
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (LinearMap.finrank_le_finrank_of_injective (proposition_6_4_10 g).1)
  exact ⟨j, hj.symm, ((projSeq g).finrank_eq_of_families rfl rfl hj.symm).trans (cokerCompEquiv g).symm.finrank_eq⟩

/-- **The direct sum and `γ`**: `γ^{P ⊕ P'} (x ⊕ y) = (-1)^{j (dim ker S + dim coker S)} (γ^P x ⊕ γ^{P'} y)`, `j = dim ker (P T) - dim ker T`. -/
theorem gammaProj_directSumDet (hT : T.IsFredholm) (hS : S.IsFredholm) (g : IsGoodLeftProj T P) (g' : IsGoodLeftProj S P') (hW : (T.prodMap S).IsFredholm)
    (gW : IsGoodLeftProj (T.prodMap S) (P.prodMap P')) (x : fredholmDet T) (y : fredholmDet S) {j : ℕ}
    (hj : finrank ℝ (LinearMap.ker (T : E →ₗ[ℝ] F)) + j = finrank ℝ (LinearMap.ker ((P ∘L T : E →L[ℝ] F) : E →ₗ[ℝ] F))) :
    gammaProj hW gW (directSumDet hT hS (x ⊗ₜ y)) =
      (-1 : ℝ) ^ (j * (finrank ℝ (LinearMap.ker (S : E' →ₗ[ℝ] F')) + finrank ℝ (F' ⧸ LinearMap.range (S : E' →ₗ[ℝ] F')))) •
        linDetEquivOfEq (prodMap_comp_prodMap' P P' T S) (directSumDet (g.isFredholm_comp hT) (g'.isFredholm_comp hS) (gammaProj hT g x ⊗ₜ gammaProj hS g' y)) := by
  have := hT.finite_ker
  have := hS.finite_ker
  have : FiniteDimensional ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) := hT.finite_coker
  have : FiniteDimensional ℝ (F' ⧸ LinearMap.range (S : E' →ₗ[ℝ] F')) := hS.finite_coker
  have := g.finite_coker
  have := g'.finite_coker
  have := (g.isFredholm_comp hT).finite_ker
  have := (g'.isFredholm_comp hS).finite_ker
  let a := finBasis ℝ (LinearMap.ker (T : E →ₗ[ℝ] F))
  let a' := finBasis ℝ (LinearMap.ker (S : E' →ₗ[ℝ] F'))
  let d := finBasis ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F))
  let d' := finBasis ℝ (F' ⧸ LinearMap.range (S : E' →ₗ[ℝ] F'))
  refine (exists_projSeq_data hT g a.linearIndependent rfl d rfl).elim fun j₁ h => h.elim fun b h => h.elim fun c h => ?_
  refine (exists_projSeq_data hS g' a'.linearIndependent rfl d' rfl).elim fun j' h' => h'.elim fun b' h' => h'.elim fun c' h' => ?_
  have e : j₁ = j := Nat.add_left_cancel (h.2.1.trans hj.symm)
  have key := gammaProj_directSumDet_wedge hT hS g g' hW gW a.linearIndependent rfl d.linearIndependent rfl h.1 h.2.1 h.2.2.1 h.2.2.2 a'.linearIndependent rfl d'.linearIndependent rfl h'.1 h'.2.1 h'.2.2.1 h'.2.2.2
  rw [← e]
  exact bilinear_smul (finrank_fredholmDet hT) (finrank_fredholmDet hS) (basisVec_ne_zero a rfl d rfl hT) (basisVec_ne_zero a' rfl d' rfl hS) key x y

/-! ## 5. The signed direct sum -/

/-- The exponent `dim coker T · (dim ker S + dim coker S)`, of the parity of `dim coker T · ind S`. -/
def sumExp (T : E →L[ℝ] F) (S : E' →L[ℝ] F') : ℕ :=
  finrank ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) * (finrank ℝ (LinearMap.ker (S : E' →ₗ[ℝ] F')) + finrank ℝ (F' ⧸ LinearMap.range (S : E' →ₗ[ℝ] F')))

theorem sumExp_even {j j' : ℕ} (h1' : finrank ℝ (LinearMap.ker (S : E' →ₗ[ℝ] F')) + j' = finrank ℝ (LinearMap.ker ((P' ∘L S : E' →L[ℝ] F') : E' →ₗ[ℝ] F')))
    (h2 : finrank ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) + j = finrank ℝ (F ⧸ LinearMap.range ((P ∘L T : E →L[ℝ] F) : E →ₗ[ℝ] F)))
    (h2' : finrank ℝ (F' ⧸ LinearMap.range (S : E' →ₗ[ℝ] F')) + j' = finrank ℝ (F' ⧸ LinearMap.range ((P' ∘L S : E' →L[ℝ] F') : E' →ₗ[ℝ] F'))) :
    Even (sumExp T S + j * (finrank ℝ (LinearMap.ker (S : E' →ₗ[ℝ] F')) + finrank ℝ (F' ⧸ LinearMap.range (S : E' →ₗ[ℝ] F'))) + sumExp (P ∘L T) (P' ∘L S)) := by
  unfold sumExp
  rw [← h1', ← h2, ← h2', Nat.even_iff]
  generalize finrank ℝ (LinearMap.ker (S : E' →ₗ[ℝ] F')) = n'
  generalize finrank ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) = l
  generalize finrank ℝ (F' ⧸ LinearMap.range (S : E' →ₗ[ℝ] F')) = l'
  rw [show l * (n' + l') + j * (n' + l') + (l + j) * (n' + j' + (l' + j')) = 2 * ((l + j) * (n' + l' + j')) by ring]
  exact Nat.mul_mod_right 2 _

/-- **The signed direct sum** `det T × det S → det (T ⊕ S)`, `(x, y) ↦ (-1)^{dim coker T · ind S} x ⊕ y`. -/
def detSum (hT : T.IsFredholm) (hS : S.IsFredholm) : fredholmDet T ⊗[ℝ] fredholmDet S →ₗ[ℝ] fredholmDet (T.prodMap S) := (-1 : ℝ) ^ sumExp T S • directSumDet hT hS

theorem detSum_apply (hT : T.IsFredholm) (hS : S.IsFredholm) (z) : detSum hT hS z = (-1 : ℝ) ^ sumExp T S • directSumDet hT hS z := rfl

theorem detSum_bijective (hT : T.IsFredholm) (hS : S.IsFredholm) : Function.Bijective (detSum hT hS) :=
  (LinearEquiv.smulOfNeZero ℝ (fredholmDet (T.prodMap S)) _ (negOne_pow_ne (sumExp T S))).bijective.comp (directSumDet_bijective hT hS)

theorem detSum_ne_zero (hT : T.IsFredholm) (hS : S.IsFredholm) {x : fredholmDet T} {y : fredholmDet S} (hx : x ≠ 0) (hy : y ≠ 0) : detSum hT hS (x ⊗ₜ y) ≠ 0 :=
  fun h => tmul_ne_zero_of_ne_zero hx hy ((detSum_bijective hT hS).1 (h.trans (map_zero _).symm))

/-- **The signed direct sum commutes with the isomorphisms `γ`.** -/
theorem gammaProj_detSum (hT : T.IsFredholm) (hS : S.IsFredholm) (g : IsGoodLeftProj T P) (g' : IsGoodLeftProj S P') (hW : (T.prodMap S).IsFredholm)
    (gW : IsGoodLeftProj (T.prodMap S) (P.prodMap P')) (x : fredholmDet T) (y : fredholmDet S) :
    gammaProj hW gW (detSum hT hS (x ⊗ₜ y)) = linDetEquivOfEq (prodMap_comp_prodMap' P P' T S) (detSum (g.isFredholm_comp hT) (g'.isFredholm_comp hS) (gammaProj hT g x ⊗ₜ gammaProj hS g' y)) := by
  refine (exists_jump hT g).elim fun j h => (exists_jump hS g').elim fun j' h' => ?_
  exact sign_transfer (gammaProj_directSumDet hT hS g g' hW gW x y h.1) (sumExp_even h'.1 h.2 h'.2)

end SFT.Orientation
