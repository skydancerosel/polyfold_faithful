import SFT.Filler.SectionGauge
import SFT.Fredholm.FamilyBundle

/-!
# Strong bundle isomorphisms given by families of operators on the fibres

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 2.6.1 and 3.1.11.

* **`isStrongBundleIso_family`**: a family `T_u` of sc-operators with inverse operators, sc-smooth in `(u, y)` for both filtrations, gives a strong bundle isomorphism `(u, y) ↦ (u, T_u y)`.
* **`IsConjugateToBasicGerm.of_family`**: a section `u ↦ T_u k(u)` is conjugate to a basic germ if `k` is.
* `patchFam`: the operators `1 + ∑_j η_j D_j ρ_j`, and the inverse `1 - ∑_j η_j D_j ρ_j` if `ρ_j η_j D_j = D_j`, `ρ_j η_k D_k = 0` and `D_j² = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold

noncomputable section

namespace SFT.Filler

/-! ## 1. The bundle isomorphism -/

section Family

variable {E F : ScBanach} {Ct U : Set (E 0)} {T T' : E 0 → ScOperator F F}

/-- The family is sc-smooth in `(u, y)` over `U`, for both filtrations. -/
structure IsSmoothFam (U : Set (E 0)) (T : E 0 → ScOperator F F) : Prop where
  zero : IsScSmooth (E := E.prod F) (F := F) (U ×ˢ univ) fun q => T q.1 0 q.2
  one : IsScSmooth (E := E.prod F.shift) (F := F.shift) (U ×ˢ univ) fun q => T q.1 1 q.2

/-- **The map `(u, y) ↦ (u, T_u y)` is a strong bundle map.** -/
theorem isStrongBundleMap_family (hU : IsRelOpenInQuadrant E Ct U) (hT : IsSmoothFam U T) : IsStrongBundleMap (E := E) (F := F) (E' := E) (F' := F) U U fun q => (q.1, T q.1 0 q.2) where
  mapsTo p hp := ⟨hp.1, mem_univ _⟩
  fst_independent _ _ _ _ := rfl
  fiber_linear u _ := ⟨fun a b => map_add (T u 0) a b, fun c a => map_smul (T u 0) c a⟩
  preserves_filtration m k _ u _ hu h hh := by
    obtain ⟨k', rfl⟩ := hh
    exact ⟨hu, T u k k', (T u).toBase_comm k k'⟩
  isScSmooth_zero := by
    have hd := (hU.prod_univ F).isScDomain
    exact ((ScBanach.fstOp E F).isScSmooth hd).scPair hd hT.zero
  isScSmooth_one := by
    have hd := (hU.prod_univ F.shift).isScDomain
    refine (((ScBanach.fstOp E F.shift).isScSmooth hd).scPair hd hT.one).congr hd fun p _ => ?_
    refine Prod.ext rfl ?_
    symm
    change Function.invFun (F.toBase 1) (T p.1 0 (F.toBase 1 p.2)) = T p.1 1 p.2
    rw [← (T p.1).toBase_comm, Function.leftInverse_invFun (F.toBase_injective 1)]

/-- **A family of isomorphisms of the fibres is a strong bundle isomorphism.** -/
theorem isStrongBundleIso_family (hU : IsRelOpenInQuadrant E Ct U) (hT : IsSmoothFam U T) (hT' : IsSmoothFam U T') (h1 : ∀ u ∈ U, ∀ y, T' u 0 (T u 0 y) = y) (h2 : ∀ u ∈ U, ∀ y, T u 0 (T' u 0 y) = y) :
    IsStrongBundleIso (E := E) (F := F) (E' := E) (F' := F) U U (fun q => (q.1, T q.1 0 q.2)) fun q => (q.1, T' q.1 0 q.2) where
  toFun := isStrongBundleMap_family hU hT
  invFun := isStrongBundleMap_family hU hT'
  left_inv p hp := Prod.ext rfl (h1 p.1 hp.1 p.2)
  right_inv p hp := Prod.ext rfl (h2 p.1 hp.1 p.2)

/-- **Conjugation to a basic germ and a family of isomorphisms of the fibres**: if `k` is conjugate to a basic germ, then `u ↦ T_u k(u)` is. -/
theorem isConjugateToBasicGerm_family (hU : IsRelOpenInQuadrant E Ct U) (h0 : (0 : E 0) ∈ U) (hT : IsSmoothFam U T) (hT' : IsSmoothFam U T') (h1 : ∀ u ∈ U, ∀ y, T' u 0 (T u 0 y) = y)
    (h2 : ∀ u ∈ U, ∀ y, T u 0 (T' u 0 y) = y) {f k : E 0 → F 0} (hk : ∀ u ∈ U, T' u 0 (f u) = k u) (h : IsConjugateToBasicGerm U k) : IsConjugateToBasicGerm U f :=
  IsConjugateToBasicGerm.of_strongBundleIso hU hU h0 (isStrongBundleIso_family hU hT' hT h2 h1) rfl (Eventually.of_forall fun u hu => hk u hu) h

/-- The family over another domain. -/
theorem IsSmoothFam.comp {E' : ScBanach} {V : Set (E' 0)} (hT : IsSmoothFam U T) (hU : IsRelOpenInQuadrant E Ct U) {Ct' : Set (E' 0)} (hV : IsRelOpenInQuadrant E' Ct' V) {φ : E' 0 → E 0}
    (hφ : IsScSmooth (E := E') (F := E) V φ) (hm : MapsTo φ V U) : IsSmoothFam V fun v => T (φ v) where
  zero := by
    have hd := (hV.prod_univ F).isScDomain
    have h1 := (IsScSmooth.comp hd hV.isScDomain hφ ((ScBanach.fstOp E' F).isScSmooth hd) fun p hp => hp.1).scPair hd ((ScBanach.sndOp E' F).isScSmooth hd)
    exact IsScSmooth.comp hd (hU.prod_univ F).isScDomain hT.zero h1 fun p hp => ⟨hm hp.1, mem_univ _⟩
  one := by
    have hd := (hV.prod_univ F.shift).isScDomain
    have h1 := (IsScSmooth.comp hd hV.isScDomain hφ ((ScBanach.fstOp E' F.shift).isScSmooth hd) fun p hp => hp.1).scPair hd ((ScBanach.sndOp E' F.shift).isScSmooth hd)
    exact IsScSmooth.comp hd (hU.prod_univ F.shift).isScDomain hT.one h1 fun p hp => ⟨hm hp.1, mem_univ _⟩

/-- `T_u s(u)` is an sc⁺-section if `s` is. -/
theorem IsSmoothFam.section_one (hT : IsSmoothFam U T) (hU : IsRelOpenInQuadrant E Ct U) {s : E 0 → F.shift 0} (hs : IsScSmooth (E := E) (F := F.shift) U s) :
    IsScSmooth (E := E) (F := F.shift) U fun u => T u 1 (s u) :=
  IsScSmooth.comp hU.isScDomain (hU.prod_univ F.shift).isScDomain hT.one (((ScOperator.id E).isScSmooth hU.isScDomain).scPair hU.isScDomain hs) fun _ hu => ⟨hu, mem_univ _⟩

/-- `T_u s(u)` is sc-smooth if `s` is. -/
theorem IsSmoothFam.section_zero (hT : IsSmoothFam U T) (hU : IsRelOpenInQuadrant E Ct U) {s : E 0 → F 0} (hs : IsScSmooth (E := E) (F := F) U s) :
    IsScSmooth (E := E) (F := F) U fun u => T u 0 (s u) :=
  IsScSmooth.comp hU.isScDomain (hU.prod_univ F).isScDomain hT.zero (((ScOperator.id E).isScSmooth hU.isScDomain).scPair hU.isScDomain hs) fun _ hu => ⟨hu, mem_univ _⟩

end Family

/-! ## 2. Operators on disjoint pieces -/

section Patch

variable {E F : ScBanach} {𝒩 : Type} [Fintype 𝒩] {Y : 𝒩 → ScBanach} (ρ : ∀ j, ScOperator F (Y j)) (η : ∀ j, ScOperator (Y j) F)

/-- `∑_j η_j D_j ρ_j`. -/
def patchSum (D : ∀ j, ScOperator (Y j) (Y j)) : ScOperator F F := sumOp Finset.univ fun j => (η j).comp ((D j).comp (ρ j))

/-- `1 + ∑_j η_j D_j ρ_j`. -/
def patchFam (D : ∀ j, ScOperator (Y j) (Y j)) : ScOperator F F := ScOperator.id F + patchSum ρ η D

/-- `1 - ∑_j η_j D_j ρ_j`. -/
def patchInv (D : ∀ j, ScOperator (Y j) (Y j)) : ScOperator F F := ScOperator.id F + smulSc (-1) (patchSum ρ η D)

variable {ρ η}

lemma patchSum_apply (D : ∀ j, ScOperator (Y j) (Y j)) (m : ℕ) (y : F m) : patchSum ρ η D m y = ∑ j, η j m (D j m (ρ j m y)) := sumOp_apply _ _ _ _

lemma patchFam_apply (D : ∀ j, ScOperator (Y j) (Y j)) (m : ℕ) (y : F m) : patchFam ρ η D m y = y + patchSum ρ η D m y := by
  rw [patchFam, ScOperator.add_apply]; rfl

lemma patchInv_apply (D : ∀ j, ScOperator (Y j) (Y j)) (m : ℕ) (y : F m) : patchInv ρ η D m y = y - patchSum ρ η D m y := by
  rw [patchInv, ScOperator.add_apply, sub_eq_add_neg]
  exact congrArg (y + ·) (neg_one_smul ℝ (patchSum ρ η D m y))

variable {D : ∀ j, ScOperator (Y j) (Y j)} {m : ℕ} (h1 : ∀ j x, ρ j m (η j m (D j m x)) = D j m x) (h2 : ∀ j k, j ≠ k → ∀ x, ρ j m (η k m (D k m x)) = 0) (h3 : ∀ j x, D j m (D j m x) = 0)

include h1 h2 h3 in
lemma patchSum_sq (y : F m) : patchSum ρ η D m (patchSum ρ η D m y) = 0 := by
  classical
  rw [patchSum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [patchSum_apply, map_sum, Finset.sum_eq_single j (fun k _ hk => h2 j k hk.symm _) fun h => absurd (Finset.mem_univ _) h, h1, h3, map_zero]

include h1 h2 h3 in
theorem patchInv_patchFam (y : F m) : patchInv ρ η D m (patchFam ρ η D m y) = y := by
  rw [patchInv_apply, patchFam_apply, map_add, patchSum_sq h1 h2 h3]; abel

include h1 h2 h3 in
theorem patchFam_patchInv (y : F m) : patchFam ρ η D m (patchInv ρ η D m y) = y := by
  rw [patchFam_apply, patchInv_apply, map_sub, patchSum_sq h1 h2 h3]; abel

variable {W : 𝒩 → Type} [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℝ (W j)] [∀ j, FiniteDimensional ℝ (W j)] {B : ∀ j, Set (W j)} {Dw : ∀ j, W j → ScOperator (Y j) (Y j)} {a : ∀ j, E 0 → W j} {Ct U : Set (E 0)}

/-- **The operators `∑_j η_j D_j(a_j(u)) ρ_j` are sc-smooth in `(u, y)`**, if the `D_j` are sc-smooth families and the `a_j` are sc-smooth. -/
theorem isSmoothFam_patchSum (hU : IsRelOpenInQuadrant E Ct U) (hB : ∀ j, IsOpen (B j)) (hD : ∀ j n, IsScFam n (W j) (Y j) (Y j) (B j) (Dw j))
    (ha : ∀ j, IsScSmooth (E := E) (F := ScBanach.const (W j)) U (a j)) (hm : ∀ j, MapsTo (a j) U (B j)) : IsSmoothFam U fun u => patchSum ρ η fun j => Dw j (a j u) where
  zero := by
    have hd := (hU.prod_univ F).isScDomain
    have h1 := fun j => isScSmooth_family_comp hd (hB j) (fun n => (hD j n).sandwich (η j) (ρ j)) (IsScSmooth.comp hd hU.isScDomain (ha j) ((ScBanach.fstOp E F).isScSmooth hd) fun p hp => hp.1)
      ((ScBanach.sndOp E F).isScSmooth hd) fun p hp => hm j hp.1
    exact (IsScSmooth.finsetSum hd Finset.univ fun j _ => h1 j).congr hd fun p _ => (patchSum_apply _ _ _).symm
  one := by
    have hd := (hU.prod_univ F.shift).isScDomain
    have h1 := fun j => isScSmooth_family_comp hd (hB j) (fun n => ((hD j n).sandwich (η j) (ρ j)).shift) (IsScSmooth.comp hd hU.isScDomain (ha j) ((ScBanach.fstOp E F.shift).isScSmooth hd) fun p hp => hp.1)
      ((ScBanach.sndOp E F.shift).isScSmooth hd) fun p hp => hm j hp.1
    exact (IsScSmooth.finsetSum hd Finset.univ fun j _ => h1 j).congr hd fun p _ => (patchSum_apply _ 1 _).symm

variable {T : E 0 → ScOperator F F}

lemma IsSmoothFam.one_add (hT : IsSmoothFam U T) (hU : IsRelOpenInQuadrant E Ct U) : IsSmoothFam U fun u => ScOperator.id F + T u where
  zero := by
    have hd := (hU.prod_univ F).isScDomain
    exact ((ScBanach.sndOp E F).isScSmooth hd).add hd hT.zero
  one := by
    have hd := (hU.prod_univ F.shift).isScDomain
    exact ((ScBanach.sndOp E F.shift).isScSmooth hd).add hd hT.one

lemma IsSmoothFam.neg (hT : IsSmoothFam U T) (hU : IsRelOpenInQuadrant E Ct U) : IsSmoothFam U fun u => smulSc (-1) (T u) where
  zero := by
    have hd := (hU.prod_univ F).isScDomain
    exact IsScSmooth.comp hd (isScDomain_univ _) ((smulSc (-1) (ScOperator.id F)).isScSmooth (isScDomain_univ _)) hT.zero (mapsTo_univ _ _)
  one := by
    have hd := (hU.prod_univ F.shift).isScDomain
    exact IsScSmooth.comp hd (isScDomain_univ _) ((smulSc (-1) (ScOperator.id F.shift)).isScSmooth (isScDomain_univ _)) hT.one (mapsTo_univ _ _)

end Patch

end SFT.Filler
