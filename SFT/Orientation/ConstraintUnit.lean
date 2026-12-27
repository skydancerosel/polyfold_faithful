import SFT.Orientation.NeckConstants
import SFT.Orientation.ConstraintShift
import SFT.Orientation.ProductKernel
import SFT.Orientation.ConstraintPoints
import SFT.Orientation.CutChange

/-!
# Constraints which cut an operator down to an isomorphism

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

Let `D⁺ (v, x) = B v + D x`, and let `e : V × E → N` be a constraint. Suppose that `V × E ≅ K × Y` in such a way that `D⁺ (Ψ (w, y)) = A₀ y`, with an isomorphism `A₀`, so that the kernel of `D⁺` is `Ψ (K × 0)`, and suppose that `e` maps this kernel isomorphically to `N`. Then `D⁺ | ker e` is an isomorphism.

* `isIso_op_of_split`: this statement.
* `near_unitSplit`: `0 ⊕ A₀` and `0 ⊕ D` agree up to a compact operator.
* **`constrOr_eq_unitOr`**: if the orientations `κ` of `V` and `o` of `D` give the orientation `κ_K ⊕ 1` of `0 ⊕ A₀`, and `N` has the orientation of `K`, then the orientation `constrOr` of `D⁺ | ker e` is `1 ⊗ 1*`. No parity condition is needed.
* `TakesOr`: isomorphisms which take one orientation to another, up to compact operators.
* **`constrOr_constSplit`**: the same for an operator with columns, where the constants split.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module Polyfold Topology Filter SFT.Fredholm

noncomputable section

namespace SFT.Orientation

section Unit

variable {E F V N X K Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {e : (V × E) →L[ℝ] N} (c : ConstraintCut e X) {B : V →L[ℝ] F} {D : FredholmOp E F} {A₀ : FredholmOp Y F} (hA : IsIso A₀) (Ψ : (K × Y) ≃L[ℝ] (V × E)) (ℓ : K ≃L[ℝ] N)
  (hop : ∀ w, plusOp B D (Ψ w) = A₀.1 w.2) (he : ∀ w, e (Ψ (w, 0)) = ℓ w)

include hA hop he in
/-- **`D⁺ | ker e` is an isomorphism.** -/
theorem isIso_op_of_split : IsIso (c.op B D) := by
  constructor
  · refine (injective_iff_map_eq_zero (c.op B D).1).2 fun x hx => ?_
    obtain ⟨w, hw⟩ := Ψ.surjective (c.incl x)
    have h1 : A₀.1 w.2 = 0 := by rw [← hop, hw]; exact hx
    have h2 : w.2 = 0 := hA.1 (h1.trans (map_zero _).symm)
    have h3 : ℓ w.1 = 0 := by
      rw [← he, show (w.1, (0 : Y)) = w from Prod.ext rfl h2.symm, hw, c.e_incl]
    have h4 : w = 0 := Prod.ext ((map_eq_zero_iff ℓ ℓ.injective).1 h3) h2
    rw [h4, map_zero] at hw
    exact c.incl_injective (hw.symm.trans (map_zero _).symm)
  · intro f
    obtain ⟨y, rfl⟩ := hA.2 f
    let w : K × Y := (-ℓ.symm (e (Ψ (0, y))), y)
    have h1 : e (Ψ w) = 0 := by
      have h2 : w = (-ℓ.symm (e (Ψ (0, y))), 0) + (0, y) := by rw [Prod.mk_add_mk, add_zero, zero_add]
      rw [h2, map_add, map_add, he, map_neg, ℓ.apply_symm_apply, neg_add_cancel]
    exact ⟨(c.toE (Ψ w)).2, by rw [c.op_apply, c.incl_snd h1, hop]⟩

include hop in
/-- **`0 ⊕ A₀` and `0 ⊕ D`** agree up to a compact operator. -/
theorem near_unitSplit : Near Ψ (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × F)) (prodOp (zK K) A₀) (prodOp (zK V) D) := by
  refine near_of_isCompact ?_
  have h1 : (prodOp (zK V) D).1 ∘L (Ψ : (K × Y) →L[ℝ] (V × E)) - (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × F) : (PUnit.{1} × F) →L[ℝ] (PUnit.{1} × F)) ∘L (prodOp (zK K) A₀).1 = -((.inr ℝ PUnit.{1} F ∘L B) ∘L (.fst ℝ V E ∘L (Ψ : (K × Y) →L[ℝ] (V × E)))) :=
    ContinuousLinearMap.ext fun w => Prod.ext rfl (by
      change D.1 (Ψ w).2 - A₀.1 w.2 = -B (Ψ w).1
      rw [← hop, plusOp_apply]; abel)
  rw [h1]
  exact ((isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.id ℝ V)).comp_clm (.fst ℝ V E ∘L (Ψ : (K × Y) →L[ℝ] (V × E)))).clm_comp (.inr ℝ PUnit.{1} F ∘L B) |>.neg

/-- **The orientation of `D⁺ | ker e`** is `1 ⊗ 1*`. -/
theorem constrOr_eq_unitOr {κw : Or (zK K)} {κ : Or (zK V)} {o : Or D} (hκ : glue (near_unitSplit Ψ hop) (sumRay κw (unitOr hA)) = sumRay κ o) :
    constrOr c B κ (conjOr ℓ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv ℓ) κw) o = unitOr (isIso_op_of_split c hA Ψ ℓ hop he) := by
  have hI := isIso_op_of_split c hA Ψ ℓ hop he
  set ν := conjOr ℓ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv ℓ) κw
  refine constrOr_eq_of ?_
  let φ : Y ≃L[ℝ] X := hA.equiv.trans hI.equiv.symm
  have hφ : ∀ y, (c.op B D).1 (φ y) = ContinuousLinearEquiv.refl ℝ F (A₀.1 y) := fun y => hI.apply_symm _
  let α : X →L[ℝ] N := e ∘L (Ψ : (K × Y) →L[ℝ] (V × E)) ∘L .inr ℝ K Y ∘L (φ.symm : X →L[ℝ] Y)
  let ρ : N →L[ℝ] X := -((hI.equiv.symm : F →L[ℝ] X) ∘L plusOp B D ∘L (c.toE.symm : (N × X) →L[ℝ] (V × E)) ∘L .inl ℝ N X)
  have r0 : ∀ x, (c.op B D).1 (ContinuousLinearEquiv.refl ℝ X x) = ContinuousLinearEquiv.refl ℝ F ((c.op B D).1 x) := fun _ => rfl
  have p0 : ∀ v, (prodOp (zK N) (c.op B D)).1 (ℓ.prodCongr φ v) = (ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ F) ((prodOp (zK K) A₀).1 v) := fun v => Prod.ext rfl (hφ v.2)
  -- the three steps
  have s1 : glue (near_of_eq p0) (sumRay κw (unitOr hA)) = sumRay ν (unitOr hI) := by
    rw [glue_eq_conjOr (near_of_eq p0) p0, conj_sumRay _ _ (zK_equiv ℓ) _ _ hφ p0, conjOr_unitOr hA hI hφ]
  have s2 : glue (near_of_eq (shearLevel_spec (ContinuousLinearEquiv.refl ℝ X) α r0)) (sumRay ν (unitOr hI)) = sumRay ν (unitOr hI) := by
    rw [glue_eq_conjOr _ (shearLevel_spec (ContinuousLinearEquiv.refl ℝ X) α r0), conjOr_shearLevel _ _ r0, conjOr_refl]
  have s3 : glue (near_shearCut (ContinuousLinearEquiv.refl ℝ X) ρ r0) (sumRay ν (unitOr hI)) = sumRay ν (unitOr hI) := by
    rw [glue_shearCut _ _ r0, conjOr_refl]
  have n1 := (near_of_eq p0).trans (near_of_eq (shearLevel_spec (ContinuousLinearEquiv.refl ℝ X) α r0))
  have n2 := n1.trans (near_shearCut (ContinuousLinearEquiv.refl ℝ X) ρ r0)
  have s4 : glue n2 (sumRay κw (unitOr hA)) = sumRay ν (unitOr hI) := by
    rw [← glue_glue n1 (near_shearCut (ContinuousLinearEquiv.refl ℝ X) ρ r0) n2, ← glue_glue (near_of_eq p0) (near_of_eq (shearLevel_spec (ContinuousLinearEquiv.refl ℝ X) α r0)) n1, s1, s2, s3]
  rw [← hκ, glue_glue _ _ ((near_unitSplit Ψ hop).trans (c.near B D)), ← s4]
  refine glue_congr _ _ (fun w => ?_) (fun _ => rfl) _
  have a1 : ℓ w.1 + α (φ w.2) = e (Ψ w) := by
    change ℓ w.1 + e (Ψ (0, φ.symm (φ w.2))) = _
    rw [φ.symm_apply_apply, ← he, ← map_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  change (ℓ w.1 + α (φ w.2), φ w.2 + ρ (ℓ w.1 + α (φ w.2))) = c.toE (Ψ w)
  rw [a1]
  refine Prod.ext (c.fst_eq _).symm (hI.1 ?_)
  have a2 : (c.op B D).1 (ρ (e (Ψ w))) = -plusOp B D (c.toE.symm (e (Ψ w), 0)) := by
    change (c.op B D).1 (-hI.equiv.symm _) = _
    rw [map_neg, hI.apply_symm]; rfl
  have a3 : (c.op B D).1 (c.toE (Ψ w)).2 = plusOp B D (Ψ w) - plusOp B D (c.toE.symm (e (Ψ w), 0)) := by
    rw [c.op_apply, ← map_sub]
    refine congrArg _ (c.toE.injective ?_)
    rw [c.toE_incl, map_sub, c.toE.apply_symm_apply]
    exact Prod.ext (by change (0 : N) = (c.toE (Ψ w)).1 - e (Ψ w); rw [c.fst_eq, sub_self]) (sub_zero _).symm
  change (c.op B D).1 (φ w.2 + ρ (e (Ψ w))) = (c.op B D).1 (c.toE (Ψ w)).2
  rw [map_add, hφ, a2, a3, hop]
  exact (sub_eq_add_neg _ _).symm

end Unit

/-! ## 2. Orientations which correspond to each other -/

section TakesOr

variable {E₁ F₁ E₂ F₂ E₃ F₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [CompleteSpace E₃] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [CompleteSpace F₃]
  {T₁ : FredholmOp E₁ F₁} {T₂ : FredholmOp E₂ F₂} {T₃ : FredholmOp E₃ F₃} {r₁ : Or T₁} {r₂ r₂' : Or T₂} {r₃ : Or T₃} {f : E₁ → E₂} {g : F₁ → F₂} {f' : E₂ → E₃} {g' : F₂ → F₃}

/-- The isomorphisms `f`, `g` take the orientation `r₁` to `r₂`. -/
def TakesOr (f : E₁ → E₂) (g : F₁ → F₂) (r₁ : Or T₁) (r₂ : Or T₂) : Prop := ∃ (A : E₁ ≃L[ℝ] E₂) (Γ : F₁ ≃L[ℝ] F₂) (h : Near A Γ T₁ T₂), (∀ v, A v = f v) ∧ (∀ v, Γ v = g v) ∧ glue h r₁ = r₂

theorem TakesOr.of_near {A : E₁ ≃L[ℝ] E₂} {Γ : F₁ ≃L[ℝ] F₂} (h : Near A Γ T₁ T₂) (e : glue h r₁ = r₂) : TakesOr A Γ r₁ r₂ := ⟨A, Γ, h, fun _ => rfl, fun _ => rfl, e⟩

theorem TakesOr.of_eq {A : E₁ ≃L[ℝ] E₂} {Γ : F₁ ≃L[ℝ] F₂} (h : ∀ v, T₂.1 (A v) = Γ (T₁.1 v)) (e : conjOr A Γ h r₁ = r₂) : TakesOr A Γ r₁ r₂ := .of_near (near_of_eq h) ((glue_eq_conjOr _ h _).trans e)

theorem TakesOr.trans (h : TakesOr f g r₁ r₂) (h' : TakesOr f' g' r₂ r₃) : TakesOr (fun v => f' (f v)) (fun v => g' (g v)) r₁ r₃ := by
  obtain ⟨A, Γ, n, a, b, rfl⟩ := h
  obtain ⟨A', Γ', n', a', b', rfl⟩ := h'
  exact ⟨A.trans A', Γ.trans Γ', n.trans n', fun v => (a' _).trans (congrArg f' (a v)), fun v => (b' _).trans (congrArg g' (b v)), (glue_glue _ _ _ _).symm⟩

theorem TakesOr.sum_right {W Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] {S : FredholmOp W Z} (q : Or S) (h : TakesOr f g r₁ r₂) :
    TakesOr (fun v : W × E₁ => (v.1, f v.2)) (fun v : Z × F₁ => (v.1, g v.2)) (sumRay q r₁) (sumRay q r₂) := by
  obtain ⟨A, Γ, n, a, b, rfl⟩ := h
  have n0 : Near (ContinuousLinearEquiv.refl ℝ W) (ContinuousLinearEquiv.refl ℝ Z) S S := near_of_eq fun _ => rfl
  exact ⟨_, _, n0.sum n, fun v => Prod.ext rfl (a v.2), fun v => Prod.ext rfl (b v.2), by rw [glue_sum n0 n, glue_refl]⟩

/-- The orientation is determined by the isomorphisms. -/
theorem TakesOr.glue_eq (h : TakesOr f g r₁ r₂) {A : E₁ ≃L[ℝ] E₂} {Γ : F₁ ≃L[ℝ] F₂} (n : Near A Γ T₁ T₂) (a : ∀ v, A v = f v) (b : ∀ v, Γ v = g v) : glue n r₁ = r₂ := by
  obtain ⟨A', Γ', n', a', b', rfl⟩ := h
  exact glue_congr _ _ (fun v => (a v).trans (a' v).symm) (fun v => (b v).trans (b' v).symm) _

/-- Division: if `r₁` is carried to `r₂` and to `r₃`, then `r₂` is carried to `r₃`. -/
theorem TakesOr.quot {f₃ : E₁ → E₃} {g₃ : F₁ → F₃} (h : TakesOr f g r₁ r₂) (h' : TakesOr f₃ g₃ r₁ r₃) (hf : ∀ v, f' (f v) = f₃ v) (hg : ∀ v, g' (g v) = g₃ v) : TakesOr f' g' r₂ r₃ := by
  obtain ⟨A, Γ, n, a, b, rfl⟩ := h
  obtain ⟨A', Γ', n', a', b', rfl⟩ := h'
  refine ⟨A.symm.trans A', Γ.symm.trans Γ', n.symm.trans n', fun v => ?_, fun v => ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := A.surjective v
    change A' (A.symm (A w)) = _
    rw [A.symm_apply_apply, a', a, hf]
  · obtain ⟨w, rfl⟩ := Γ.surjective v
    change Γ' (Γ.symm (Γ w)) = _
    rw [Γ.symm_apply_apply, b', b, hg]
  · rw [← glue_glue n.symm n', glue_symm_glue]

end TakesOr

/-! ## 3. Columns, and constants which split -/

section Split

variable {F N X K S₀ F₀ S C V' Kc : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [NormedAddCommGroup S₀] [NormedSpace ℝ S₀] [CompleteSpace S₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [CompleteSpace C] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V'] [NormedAddCommGroup Kc] [NormedSpace ℝ Kc] [FiniteDimensional ℝ Kc] [CompleteSpace Kc]

/-- `(w, (s, k)) ↦ (v', (c, E₁ s + β (w, k)))`, `(v', c) = γ (w, k)`. -/
def constSplitE (γ : (K × Kc) ≃L[ℝ] (V' × C)) (E₁ : S₀ ≃L[ℝ] S) (β : (K × Kc) →L[ℝ] S) : (K × (S₀ × Kc)) ≃L[ℝ] (V' × (C × S)) :=
  (((ContinuousLinearEquiv.refl ℝ K).prodCongr (ContinuousLinearEquiv.prodComm ℝ S₀ Kc)).trans (ContinuousLinearEquiv.prodAssoc ℝ K Kc S₀).symm).trans ((triE γ E₁ β).trans (ContinuousLinearEquiv.prodAssoc ℝ V' C S))

theorem constSplitE_apply (γ : (K × Kc) ≃L[ℝ] (V' × C)) (E₁ : S₀ ≃L[ℝ] S) (β : (K × Kc) →L[ℝ] S) (w : K × (S₀ × Kc)) : constSplitE γ E₁ β w = ((γ (w.1, w.2.2)).1, ((γ (w.1, w.2.2)).2, E₁ w.2.1 + β (w.1, w.2.2))) := rfl

variable [CompleteSpace K] {D₀ : FredholmOp S₀ F₀} {DS : FredholmOp S F} {A : FredholmOp (S₀ × Kc) F₀} (hA : IsIso A) {E₁ : S₀ ≃L[ℝ] S} {E₂ : F₀ ≃L[ℝ] F} (N₁ : Near E₁ E₂ D₀ DS)
  (n0 : Near (ContinuousLinearEquiv.prodComm ℝ Kc S₀) (punitE F₀).symm (prodOp (zK Kc) D₀) A) (γ : (K × Kc) ≃L[ℝ] (V' × C)) (β : (K × Kc) →L[ℝ] S) (BC : C →L[ℝ] F) (BV : V' →L[ℝ] F) {U : FredholmOp (C × S) F} (hU : ∀ w, U.1 (ContinuousLinearEquiv.refl ℝ (C × S) w) = ContinuousLinearEquiv.refl ℝ F ((colsOp BC DS).1 w))
  (hop : ∀ w s k, BV (γ (w, k)).1 + (BC (γ (w, k)).2 + DS.1 (E₁ s + β (w, k))) = E₂ (A.1 (s, k))) {e : (V' × (C × S)) →L[ℝ] N} (c : ConstraintCut e X) (ℓ : K ≃L[ℝ] N) (he : ∀ w, e ((γ (w, 0)).1, ((γ (w, 0)).2, β (w, 0))) = ℓ w)

include hU hop in
theorem constSplitE_op (w : K × (S₀ × Kc)) : plusOp BV U (constSplitE γ E₁ β w) = (conjOp (ContinuousLinearEquiv.refl ℝ (S₀ × Kc)) E₂ A).1 w.2 := by
  rw [constSplitE_apply, plusOp_apply]
  exact (congrArg (BV _ + ·) (hU _)).trans (hop w.1 w.2.1 w.2.2)

include he in
theorem constSplitE_con (w : K) : e (constSplitE γ E₁ β (w, 0)) = ℓ w := by
  rw [← he, constSplitE_apply]
  change e ((γ (w, 0)).1, ((γ (w, 0)).2, E₁ 0 + β (w, 0))) = _
  rw [map_zero, zero_add]

include hA in
theorem isIso_conjOp_refl : IsIso (conjOp (ContinuousLinearEquiv.refl ℝ (S₀ × Kc)) E₂ A) := by
  have h : ∀ v, (conjOp (ContinuousLinearEquiv.refl ℝ (S₀ × Kc)) E₂ A).1 v = E₂ (A.1 v) := fun v => conjOp_spec (ContinuousLinearEquiv.refl ℝ (S₀ × Kc)) E₂ A v
  have e1 : ((conjOp (ContinuousLinearEquiv.refl ℝ (S₀ × Kc)) E₂ A).1 : (S₀ × Kc) → F) = E₂ ∘ A.1 := funext h
  exact ⟨by rw [e1]; exact E₂.injective.comp hA.1, by rw [e1]; exact E₂.surjective.comp hA.2⟩

set_option maxHeartbeats 1000000 in
include N₁ n0 in
/-- **The orientation of an operator with constants and constraints.** Let `U (c, s) = B_C c + D_S s`, and let the constants with the further parameters split, `γ : K × K_c ≅ V' × C`, in such a way that `K` gives the kernel and `K_c` together with `D₀ ≅ D_S` gives the isomorphism `A`. If the orientation `κ_c ∧ r` of `A` is `1 ⊗ 1*`, then the orientation on `{e = 0}` is `1 ⊗ 1*`. -/
theorem constrOr_constSplit {κK : Or (zK K)} {κc : Or (zK Kc)} {r : Or D₀} (hr : glue n0 (sumRay κc r) = unitOr hA) {κV : Or (zK V')} {κC : Or (zK C)} (hκ : conjOr γ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv γ) (sumK κK κc) = sumK κV κC) :
    constrOr c BV κV (conjOr ℓ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv ℓ) κK) (conjOr (ContinuousLinearEquiv.refl ℝ (C × S)) (ContinuousLinearEquiv.refl ℝ F) hU (colsOr BC κC (glue N₁ r))) =
      unitOr (isIso_op_of_split c (isIso_conjOp_refl (E₂ := E₂) hA) (constSplitE γ E₁ β) ℓ (constSplitE_op γ β BC BV hU hop) (constSplitE_con γ β ℓ he)) := by
  refine constrOr_eq_unitOr c (isIso_conjOp_refl (E₂ := E₂) hA) (constSplitE γ E₁ β) ℓ (constSplitE_op γ β BC BV hU hop) (constSplitE_con γ β ℓ he) ?_
  have a1 : TakesOr (ContinuousLinearEquiv.prodAssoc ℝ K Kc S₀) (tgtE F₀) (sumRay (sumK κK κc) r) (sumRay κK (sumRay κc r)) := .of_eq (assocK_spec D₀) (conjOr_assocK κK κc r)
  have a2 : TakesOr (ContinuousLinearEquiv.prodComm ℝ Kc S₀) (punitE F₀).symm (sumRay κc r) (unitOr hA) := .of_near n0 hr
  have a3 : TakesOr (ContinuousLinearEquiv.refl ℝ (S₀ × Kc)) E₂ (unitOr hA) (unitOr (isIso_conjOp_refl (E₂ := E₂) hA)) := .of_eq (conjOp_spec (ContinuousLinearEquiv.refl ℝ (S₀ × Kc)) E₂ A) (conjOr_unitOr hA _ _)
  have a4 := a1.trans ((a2.trans a3).sum_right κK)
  have b1 : TakesOr (triE γ E₁ β) (zeroProd F₀ F E₂) (sumRay (sumK κK κc) r) (sumRay (sumK κV κC) (glue N₁ r)) := .of_near (near_triE γ N₁ β) (by rw [glue_triangular, hκ])
  have b2 : TakesOr (ContinuousLinearEquiv.prodAssoc ℝ V' C S) (tgtE F) (sumRay (sumK κV κC) (glue N₁ r)) (sumRay κV (sumRay κC (glue N₁ r))) := .of_eq (assocK_spec DS) (conjOr_assocK κV κC _)
  have b3 : TakesOr (ContinuousLinearEquiv.refl ℝ (C × S)) (punitE F).symm (sumRay κC (glue N₁ r)) (colsOr BC κC (glue N₁ r)) := .of_near (near_cols BC DS) rfl
  have b4 : TakesOr (ContinuousLinearEquiv.refl ℝ (C × S)) (ContinuousLinearEquiv.refl ℝ F) (colsOr BC κC (glue N₁ r)) (conjOr (ContinuousLinearEquiv.refl ℝ (C × S)) (ContinuousLinearEquiv.refl ℝ F) hU (colsOr BC κC (glue N₁ r))) := .of_eq hU rfl
  have b5 := (b1.trans b2).trans ((b3.trans b4).sum_right κV)
  exact (a4.quot b5 (f' := constSplitE γ E₁ β) (g' := fun v => v) (fun _ => rfl) fun _ => rfl).glue_eq _ (fun _ => rfl) fun _ => rfl

end Split

end SFT.Orientation
