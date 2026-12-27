import SFT.Orientation.FloorCarry
import SFT.Orientation.CutChange

/-!
# Constraints relative to the levels, and the sum of two operators

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

The operator of a floor is restricted to `{e = 0, λ = 0}`, where `e` are the constraints and `λ` the levels. The constraints at the points on the trivial cylinders are relative to the level of the floor, which is a level of the other components. So for the two parts of the floor the constraints are
`(e₂, e₁ + β λ₂)`: they do not split, but on `{λ = 0}` they do. Here it is shown that the term `β λ₂` does not change the orientation.

* `levelShear β P`: the isomorphism `(n, w, l) ↦ (n + β w, w, l + P (n, w))` of `N × (W × L)`; **`glue_levelShear`**: it keeps every orientation `ν ⊕ (τ ⊕ q)`.
* `normE`: the isomorphism `V × E ≃ N × (W × L)` with the first two components `e`, `λ`; `glue_normE`: it takes `κ ⊕ o` to `ν ⊕ (τ ⊕ levelOr τ (constrOr κ ν o))`.
* **`levelOr_constrOr_carry`**: the orientation on `{e = 0, λ = 0}` is natural in all spaces, also if the constraints change by a term `β λ`. The space `W` of the levels is any space of finite dimension.
* `ShiftSplit.sumRight`, `levelOr_sumRight`: a second operator without levels.
* **`glue_levelOr_constrOr_pair`**: the operator of two parts, the levels on the first one, the constraints of the second one relative to these levels. The orientation is the sum of the orientations of the parts, if the parameters and the constraints of the second part have even dimension.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module Polyfold Topology Filter SFT.Fredholm

noncomputable section

namespace SFT.Orientation

/-! ## 1. Shears -/

section Shear

variable {F N W L : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [CompleteSpace W]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

/-- `(n, (w, l)) ↦ (n, (w, l + P (n, 0)))`. -/
def shearA (P : (N × W) →L[ℝ] L) : (N × (W × L)) ≃L[ℝ] (N × (W × L)) := shearCut (ContinuousLinearEquiv.refl ℝ (W × L)) (.inr ℝ W L ∘L P ∘L .inl ℝ N W)

/-- `(n, (w, l)) ↦ (n, (w, l + P (0, w)))`. -/
def shearB (P : (N × W) →L[ℝ] L) : (N × (W × L)) ≃L[ℝ] (N × (W × L)) := (ContinuousLinearEquiv.refl ℝ N).prodCongr (shearCut (ContinuousLinearEquiv.refl ℝ L) (P ∘L .inr ℝ N W))

/-- **`(n, (w, l)) ↦ (n + β w, (w, l + P (n, w)))`.** -/
def levelShear (β : W →L[ℝ] N) (P : (N × W) →L[ℝ] L) : (N × (W × L)) ≃L[ℝ] (N × (W × L)) :=
  ((shearA P).trans (shearB P)).trans (shearLevel (ContinuousLinearEquiv.refl ℝ (W × L)) (β ∘L .fst ℝ W L))

theorem levelShear_apply (β : W →L[ℝ] N) (P : (N × W) →L[ℝ] L) (v : N × (W × L)) : levelShear β P v = (v.1 + β v.2.1, (v.2.1, v.2.2 + P (v.1, v.2.1))) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change v.1 + β (v.2.1 + 0) = _; rw [add_zero]
  · exact add_zero _
  · change v.2.2 + P (v.1, 0) + P (0, v.2.1 + 0) = _
    rw [add_assoc, ← map_add, Prod.mk_add_mk, add_zero, add_zero, zero_add]

variable (S : FredholmOp L F) (β : W →L[ℝ] N) (P : (N × W) →L[ℝ] L)

theorem near_shearA : Near (shearA P) (ContinuousLinearEquiv.refl ℝ _) (prodOp (zK N) (prodOp (zK W) S)) (prodOp (zK N) (prodOp (zK W) S)) :=
  near_shearCut (ContinuousLinearEquiv.refl ℝ (W × L)) (.inr ℝ W L ∘L P ∘L .inl ℝ N W) (T := prodOp (zK W) S) (T' := prodOp (zK W) S) fun _ => rfl

theorem near_shearB : Near (shearB P) (ContinuousLinearEquiv.refl ℝ _) (prodOp (zK N) (prodOp (zK W) S)) (prodOp (zK N) (prodOp (zK W) S)) :=
  near_congr₂ ((near_id (zK N)).sum (near_shearCut (ContinuousLinearEquiv.refl ℝ L) (P ∘L .inr ℝ N W) (T := S) (T' := S) fun _ => rfl)) (fun _ => rfl) fun _ => rfl

theorem near_shearC : Near (shearLevel (ContinuousLinearEquiv.refl ℝ (W × L)) (β ∘L .fst ℝ W L)) (ContinuousLinearEquiv.refl ℝ _) (prodOp (zK N) (prodOp (zK W) S)) (prodOp (zK N) (prodOp (zK W) S)) :=
  near_of_eq (shearLevel_spec (ContinuousLinearEquiv.refl ℝ (W × L)) (β ∘L .fst ℝ W L) (S := prodOp (zK W) S) (S' := prodOp (zK W) S) fun _ => rfl)

theorem near_levelShear : Near (levelShear β P) (ContinuousLinearEquiv.refl ℝ _) (prodOp (zK N) (prodOp (zK W) S)) (prodOp (zK N) (prodOp (zK W) S)) :=
  near_congr₂ (((near_shearA S P).trans (near_shearB S P)).trans (near_shearC S β)) (fun _ => rfl) fun _ => rfl

variable {S}

/-- **The shears keep the orientations `ν ⊕ (τ ⊕ q)`.** -/
theorem glue_levelShear (ν : Or (zK N)) (τ : Or (zK W)) (q : Or S) : glue (near_levelShear S β P) (sumRay ν (sumRay τ q)) = sumRay ν (sumRay τ q) := by
  have h1 : glue (near_shearA S P) (sumRay ν (sumRay τ q)) = sumRay ν (sumRay τ q) := by
    have := glue_shearCut (ContinuousLinearEquiv.refl ℝ (W × L)) (.inr ℝ W L ∘L P ∘L .inl ℝ N W) (T := prodOp (zK W) S) (T' := prodOp (zK W) S) (fun _ => rfl) ν (sumRay τ q)
    exact this.trans (congrArg (sumRay ν) (conjOr_refl _ _))
  have h2 : glue (near_shearB S P) (sumRay ν (sumRay τ q)) = sumRay ν (sumRay τ q) := by
    have k := near_shearCut (ContinuousLinearEquiv.refl ℝ L) (P ∘L .inr ℝ N W) (T := S) (T' := S) fun _ => rfl
    have := glue_shearCut (ContinuousLinearEquiv.refl ℝ L) (P ∘L .inr ℝ N W) (T := S) (T' := S) (fun _ => rfl) τ q
    refine (glue_congr _ ((near_id (zK N)).sum k) (fun _ => rfl) (fun _ => rfl) _).trans ((glue_sum (near_id (zK N)) k ((near_id (zK N)).sum k) ν (sumRay τ q)).trans (congrArg₂ sumRay (glue_refl _ _) (this.trans (congrArg (sumRay τ) (conjOr_refl _ _)))))
  have h3 : glue (near_shearC S β) (sumRay ν (sumRay τ q)) = sumRay ν (sumRay τ q) := by
    have := conjOr_shearLevel (ContinuousLinearEquiv.refl ℝ (W × L)) (β ∘L .fst ℝ W L) (S := prodOp (zK W) S) (S' := prodOp (zK W) S) (fun _ => rfl) ν (sumRay τ q)
    exact (glue_eq_conjOr _ _ _).trans (this.trans (congrArg (sumRay ν) (conjOr_refl _ _)))
  have a := (near_shearA S P).trans (near_shearB S P)
  have b := a.trans (near_shearC S β)
  have k := glue_glue a (near_shearC S β) b (sumRay ν (sumRay τ q))
  rw [← glue_glue (near_shearA S P) (near_shearB S P) a, h1, h2, h3] at k
  exact (glue_congr _ b (fun _ => rfl) (fun _ => rfl) _).trans k.symm

end Shear

/-! ## 2. The isomorphism with the components `e` and `λ` -/

section Norm

variable {E F V N X W L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [CompleteSpace W]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] {e : (V × E) →L[ℝ] N} (c : ConstraintCut e X) {B : V →L[ℝ] F} {D : FredholmOp E F} (d : ShiftSplit (c.op B D) W L) (lev : (V × E) →L[ℝ] W)

/-- `w ↦ (e w, d x)`, `x` the component of `w` in `X`. -/
def cutLevE : (V × E) ≃L[ℝ] (N × (W × L)) := c.toE.trans ((ContinuousLinearEquiv.refl ℝ N).prodCongr d.toE)

theorem near_cutLevE : Near (cutLevE c d) ((ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (punitE F)) (prodOp (zK V) D) (prodOp (zK N) (prodOp (zK W) d.op)) :=
  near_congr₂ ((c.near B D).trans ((near_id (zK N)).sum (near_of_eq d.intertwines))) (fun _ => rfl) fun _ => rfl

theorem glue_cutLevE (κ : Or (zK V)) (ν : Or (zK N)) (τ : Or (zK W)) (o : Or D) : glue (near_cutLevE c d) (sumRay κ o) = sumRay ν (sumRay τ (levelOr d τ (constrOr c B κ ν o))) := by
  have hd : Near d.toE (punitE F) (c.op B D) (prodOp (zK W) d.op) := near_of_eq d.intertwines
  have k := (near_id (zK N)).sum hd
  rw [levelOr_spec, ← glue_eq_conjOr hd]
  have h1 := glue_sum (near_id (zK N)) hd k ν (constrOr c B κ ν o)
  rw [glue_refl, constrOr_spec, glue_glue (c.near B D) k ((c.near B D).trans k)] at h1
  rw [← h1]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

/-- The part of the levels which belongs to the constraints. -/
def levRest : N →L[ℝ] W := lev ∘L (c.toE.symm : (N × X) →L[ℝ] (V × E)) ∘L .inl ℝ N X

/-- `w ↦ (e w, (λ w, l))`. -/
def normE : (V × E) ≃L[ℝ] (N × (W × L)) := (cutLevE c d).trans (shearCut (ContinuousLinearEquiv.refl ℝ (W × L)) (.inl ℝ W L ∘L levRest c lev))

theorem normE_apply (hd : ∀ x, (d.toE x).1 = lev (c.incl x)) (w : V × E) : normE c d lev w = (e w, (lev w, (d.toE (c.toE w).2).2)) := by
  refine Prod.ext (c.fst_eq w) (Prod.ext ?_ (add_zero _))
  change (d.toE (c.toE w).2).1 + lev (c.toE.symm ((c.toE w).1, 0)) = lev w
  rw [hd]
  change lev (c.toE.symm (0, (c.toE w).2)) + _ = _
  rw [← map_add, ← map_add, Prod.mk_add_mk, zero_add, add_zero]
  exact congrArg lev (c.toE.symm_apply_apply w)

theorem near_normE : Near (normE c d lev) ((ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (punitE F)) (prodOp (zK V) D) (prodOp (zK N) (prodOp (zK W) d.op)) :=
  near_congr₂ ((near_cutLevE c d).trans (near_shearCut (ContinuousLinearEquiv.refl ℝ (W × L)) (.inl ℝ W L ∘L levRest c lev) (T := prodOp (zK W) d.op) (T' := prodOp (zK W) d.op) fun _ => rfl)) (fun _ => rfl) fun _ => rfl

/-- **`κ ⊕ o ↦ ν ⊕ (τ ⊕ levelOr τ (constrOr κ ν o))`.** -/
theorem glue_normE (κ : Or (zK V)) (ν : Or (zK N)) (τ : Or (zK W)) (o : Or D) : glue (near_normE c d lev) (sumRay κ o) = sumRay ν (sumRay τ (levelOr d τ (constrOr c B κ ν o))) := by
  have k := near_shearCut (ContinuousLinearEquiv.refl ℝ (W × L)) (.inl ℝ W L ∘L levRest c lev) (T := prodOp (zK W) d.op) (T' := prodOp (zK W) d.op) fun _ => rfl
  have h1 := glue_shearCut (ContinuousLinearEquiv.refl ℝ (W × L)) (.inl ℝ W L ∘L levRest c lev) (T := prodOp (zK W) d.op) (T' := prodOp (zK W) d.op) (fun _ => rfl) ν (sumRay τ (levelOr d τ (constrOr c B κ ν o)))
  have h2 := h1.trans (congrArg (sumRay ν) (conjOr_refl _ _))
  rw [← glue_cutLevE, glue_glue _ _ ((near_cutLevE c d).trans k)] at h2
  exact (glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _).trans (h2.trans (glue_cutLevE c d κ ν τ o))

/-- `{e = 0, λ = 0}` in these coordinates. -/
theorem normE_incl (hd : ∀ x, (d.toE x).1 = lev (c.incl x)) (l : L) : normE c d lev (c.incl (d.incl l)) = (0, (0, l)) := by
  rw [normE_apply c d lev hd, c.e_incl, ← hd, c.toE_incl, d.toE_incl]

end Norm

/-! ## 3. Constraints relative to the levels -/

section Carry

variable {E₀ E F₀ F V₀ V N₀ N X₀ X W L₀ L : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀] [CompleteSpace V₀] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] [FiniteDimensional ℝ N₀] [CompleteSpace N₀]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [CompleteSpace W]
  [NormedAddCommGroup L₀] [NormedSpace ℝ L₀] [CompleteSpace L₀] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  {e₀ : (V₀ × E₀) →L[ℝ] N₀} {e : (V × E) →L[ℝ] N} {c₀ : ConstraintCut e₀ X₀} {c : ConstraintCut e X} {B₀ : V₀ →L[ℝ] F₀} {B : V →L[ℝ] F} {D₀ : FredholmOp E₀ F₀} {D : FredholmOp E F}
  (d₀ : ShiftSplit (c₀.op B₀ D₀) W L₀) (d : ShiftSplit (c.op B D) W L) {lev₀ : (V₀ × E₀) →L[ℝ] W} {lev : (V × E) →L[ℝ] W} (hd₀ : ∀ x, (d₀.toE x).1 = lev₀ (c₀.incl x)) (hd : ∀ x, (d.toE x).1 = lev (c.incl x))
  {S : E₀ ≃L[ℝ] E} {Γ : F₀ ≃L[ℝ] F} (hS : Near S Γ D₀ D) (δ : V₀ ≃L[ℝ] V) (η : N₀ ≃L[ℝ] N) (β : W →L[ℝ] N) (he : ∀ w : V₀ × E₀, e (δ w.1, S w.2) = η (e₀ w) + β (lev₀ w)) (hl : ∀ w : V₀ × E₀, lev (δ w.1, S w.2) = lev₀ w)
  {Θ : L₀ ≃L[ℝ] L} (hΘ : ∀ y, c.incl (d.incl (Θ y)) = (δ (c₀.incl (d₀.incl y)).1, S (c₀.incl (d₀.incl y)).2)) (nΘ : Near Θ Γ d₀.op d.op)

include hd₀ hd he hl hΘ in
/-- The two isomorphisms `V₀ × E₀ ≃ N × (W × L)` differ by a shear. -/
theorem exists_levelShear : ∃ P : (N × W) →L[ℝ] L, ∀ w : V₀ × E₀, levelShear β P ((η.prodCongr ((ContinuousLinearEquiv.refl ℝ W).prodCongr Θ)) (normE c₀ d₀ lev₀ w)) = normE c d lev (δ.prodCongr S w) := by
  let J₀ := normE c₀ d₀ lev₀
  let R : (V₀ × E₀) →L[ℝ] L := .snd ℝ W L ∘L .snd ℝ N (W × L) ∘L (normE c d lev : (V × E) →L[ℝ] (N × (W × L))) ∘L (δ.prodCongr S : (V₀ × E₀) →L[ℝ] (V × E))
  let P : (N × W) →L[ℝ] L := R ∘L (J₀.symm : (N₀ × (W × L₀)) →L[ℝ] (V₀ × E₀)) ∘L ((η.symm : N →L[ℝ] N₀).prodMap (.inl ℝ W L₀))
  refine ⟨P, fun w => ?_⟩
  have e1 := normE_apply c₀ d₀ lev₀ hd₀ w
  have e2 := normE_apply c d lev hd (δ.prodCongr S w)
  have e3 : e (δ.prodCongr S w) = η (e₀ w) + β (lev₀ w) := he w
  have e4 : lev (δ.prodCongr S w) = lev₀ w := hl w
  set l₀ := (d₀.toE (c₀.toE w).2).2
  -- the part of `w` in `{e₀ = 0, λ₀ = 0}`
  have e7 : w = J₀.symm (e₀ w, (lev₀ w, 0)) + c₀.incl (d₀.incl l₀) := J₀.injective (by
    rw [map_add, J₀.apply_symm_apply, show J₀ (c₀.incl (d₀.incl l₀)) = _ from normE_incl c₀ d₀ lev₀ hd₀ l₀]
    exact e1.trans (Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (zero_add _).symm)))
  have e8 : R w = P (η (e₀ w), lev₀ w) + Θ l₀ := by
    have h1 : R (c₀.incl (d₀.incl l₀)) = Θ l₀ := by
      have h2 : δ.prodCongr S (c₀.incl (d₀.incl l₀)) = c.incl (d.incl (Θ l₀)) := (hΘ l₀).symm
      exact (congrArg (fun v => (normE c d lev v).2.2) h2).trans (congrArg (fun v : N × (W × L) => v.2.2) (normE_incl c d lev hd (Θ l₀)))
    have h3 : P (η (e₀ w), lev₀ w) = R (J₀.symm (e₀ w, (lev₀ w, 0))) := by
      change R (J₀.symm (η.symm (η (e₀ w)), (lev₀ w, 0))) = _
      rw [η.symm_apply_apply]
    rw [h3, ← h1, ← map_add, ← e7]
  rw [levelShear_apply, e1]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact e3.symm.trans (congrArg Prod.fst e2).symm
  · exact e4.symm.trans (congrArg (fun v : N × (W × L) => v.2.1) e2).symm
  · exact (add_comm _ _).trans e8.symm

include hd₀ hd he hl hΘ in
/-- **The orientation on `{e = 0, λ = 0}` is natural**, and it does not change if a term `β λ` is added to the constraints. -/
theorem levelOr_constrOr_carry (κ : Or (zK V₀)) (ν : Or (zK N₀)) (τ : Or (zK W)) (o : Or D₀) :
    glue nΘ (levelOr d₀ τ (constrOr c₀ B₀ κ ν o)) = levelOr d τ (constrOr c B (conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) κ) (conjOr η (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv η) ν) (glue hS o)) := by
  obtain ⟨P, hP⟩ := exists_levelShear d₀ d hd₀ hd δ η β he hl hΘ
  have kη : Near η (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK N₀) (zK N) := near_of_eq (zK_equiv η)
  have kδ : Near δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK V₀) (zK V) := near_of_eq (zK_equiv δ)
  have k1 := (near_id (zK W)).sum nΘ
  have k2 := kη.sum k1
  have k3 := kδ.sum hS
  rw [← glue_eq_conjOr kη (zK_equiv η), ← glue_eq_conjOr kδ (zK_equiv δ)]
  -- the two sides after the sum with `ν` and `τ`
  have a1 : ∀ q₀ : Or d₀.op, glue k2 (sumRay ν (sumRay τ q₀)) = sumRay (glue kη ν) (sumRay τ (glue nΘ q₀)) := fun q₀ => by
    rw [glue_sum kη k1 k2, glue_sum (near_id (zK W)) nΘ k1, glue_refl]
  have a2 : glue k3 (sumRay κ o) = sumRay (glue kδ κ) (glue hS o) := glue_sum kδ hS k3 κ o
  have a3 := glue_normE c d lev (glue kδ κ) (glue kη ν) τ (glue hS o)
  have a4 := glue_normE c₀ d₀ lev₀ κ ν τ o
  have n0 := (near_normE c₀ d₀ lev₀).trans k2
  have n1 := n0.trans (near_levelShear d.op β P)
  have n2 := k3.trans (near_normE c d lev)
  have a5 : glue n1 (sumRay κ o) = glue n2 (sumRay κ o) := glue_congr n1 n2 hP (fun _ => rfl) _
  rw [← glue_glue n0 (near_levelShear d.op β P), ← glue_glue (near_normE c₀ d₀ lev₀) k2, a4, a1, glue_levelShear, ← glue_glue k3 (near_normE c d lev), a2, a3] at a5
  exact (exists_unique_sumRay_right τ _).unique ((exists_unique_sumRay_right (glue kη ν) _).unique a5 rfl) rfl

end Carry

/-! ## 4. A second operator without levels -/

section Pair

variable {F₂ F₁ X₂ X₁ W L₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [CompleteSpace W] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂]
  {T₂ : FredholmOp X₂ F₂} {T₁ : FredholmOp X₁ F₁} {T : FredholmOp (X₂ × X₁) (F₂ × F₁)} (d₂ : ShiftSplit T₂ W L₂) (hT : ∀ x, T.1 x = (T₂.1 x.1, T₁.1 x.2))

/-- The splitting of the first operator for the sum of the two. -/
def ShiftSplit.sumRight : ShiftSplit T W (L₂ × X₁) where
  toE := (d₂.toE.prodCongr (ContinuousLinearEquiv.refl ℝ X₁)).trans (ContinuousLinearEquiv.prodAssoc ℝ W L₂ X₁)
  zero w := (hT _).trans (Prod.ext (d₂.zero w) (map_zero T₁.1))

theorem ShiftSplit.sumRight_op (y : L₂ × X₁) : (d₂.sumRight hT).op.1 (ContinuousLinearEquiv.refl ℝ _ y) = ContinuousLinearEquiv.refl ℝ (F₂ × F₁) ((prodOp d₂.op T₁).1 y) := hT _

/-- **The levels stand first**, so there is no sign. -/
theorem levelOr_sumRight (hs : ∀ x, T.1 (ContinuousLinearEquiv.refl ℝ _ x) = ContinuousLinearEquiv.refl ℝ (F₂ × F₁) ((prodOp T₂ T₁).1 x)) (τ : Or (zK W)) (r₂ : Or T₂) (r₁ : Or T₁) :
    glue (near_of_eq (d₂.sumRight_op hT)) (sumRay (levelOr d₂ τ r₂) r₁) = levelOr (d₂.sumRight hT) τ (conjOr _ _ hs (sumRay r₂ r₁)) := by
  refine (levelOr_eq_of ?_).symm
  have n1 := near_of_eq (d₂.sumRight_op hT)
  have k1 := (near_id (zK W)).sum n1
  have n2 : Near d₂.toE (punitE F₂) T₂ (prodOp (zK W) d₂.op) := near_of_eq d₂.intertwines
  have k2 := n2.sum (near_id T₁)
  have n3 := near_assoc (zK W) d₂.op T₁
  have n4 := near_of_eq hs
  have n5 := near_of_eq (d₂.sumRight hT).intertwines
  have h1 : sumRay τ (sumRay (levelOr d₂ τ r₂) r₁) = glue n3 (glue k2 (sumRay r₂ r₁)) := by
    rw [glue_sum n2 (near_id T₁) k2, glue_refl, glue_eq_conjOr n2 d₂.intertwines, ← levelOr_spec, glue_eq_conjOr n3 fun _ => rfl]
    exact (sumRay_assoc _ _ _ _).symm
  have h2 := glue_sum (near_id (zK W)) n1 k1 τ (sumRay (levelOr d₂ τ r₂) r₁)
  rw [glue_refl, h1, glue_glue k2 n3 (k2.trans n3), glue_glue _ k1 ((k2.trans n3).trans k1)] at h2
  rw [← h2, ← glue_eq_conjOr n4 hs, ← glue_eq_conjOr n5, glue_glue n4 n5 (n4.trans n5)]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

end Pair

/-! ## 5. Two parts -/

section Parts

variable {E₂ E₁ E F₂ F₁ F V₂ V₁ V N₂ N₁ N X₂ X₁ X W L₂ L : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [CompleteSpace V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
  [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [CompleteSpace N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [CompleteSpace N₁] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [CompleteSpace W]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  {e₂ : (V₂ × E₂) →L[ℝ] N₂} {e₁ : (V₁ × E₁) →L[ℝ] N₁} {e : (V × E) →L[ℝ] N} {c₂ : ConstraintCut e₂ X₂} {c₁ : ConstraintCut e₁ X₁} {c : ConstraintCut e X} {B₂ : V₂ →L[ℝ] F₂} {B₁ : V₁ →L[ℝ] F₁} {B : V →L[ℝ] F}
  {D₂ : FredholmOp E₂ F₂} {D₁ : FredholmOp E₁ F₁} {D : FredholmOp E F} (d₂ : ShiftSplit (c₂.op B₂ D₂) W L₂) (d : ShiftSplit (c.op B D) W L) {lev₂ : (V₂ × E₂) →L[ℝ] W} {lev : (V × E) →L[ℝ] W} (hd₂ : ∀ x, (d₂.toE x).1 = lev₂ (c₂.incl x)) (hd : ∀ x, (d.toE x).1 = lev (c.incl x))
  {S : (E₂ × E₁) ≃L[ℝ] E} {Γ : (F₂ × F₁) ≃L[ℝ] F} (hS : Near S Γ (prodOp D₂ D₁) D) (δ : (V₂ × V₁) ≃L[ℝ] V) (η : (N₂ × N₁) ≃L[ℝ] N) (β : W →L[ℝ] N)
  (he : ∀ w : (V₂ × V₁) × (E₂ × E₁), e (δ w.1, S w.2) = η (e₂ (w.1.1, w.2.1), e₁ (w.1.2, w.2.2)) + β (lev₂ (w.1.1, w.2.1))) (hl : ∀ w : (V₂ × V₁) × (E₂ × E₁), lev (δ w.1, S w.2) = lev₂ (w.1.1, w.2.1))
  {A : L ≃L[ℝ] (L₂ × X₁)} {G : F ≃L[ℝ] (F₂ × F₁)} (hA : ∀ y, c.incl (d.incl y) = (δ ((c₂.incl (d₂.incl (A y).1)).1, (c₁.incl (A y).2).1), S ((c₂.incl (d₂.incl (A y).1)).2, (c₁.incl (A y).2).2)))
  (hG : ∀ f, G f = Γ.symm f) (nA : Near A G d.op (prodOp d₂.op (c₁.op B₁ D₁)))

include hd₂ hd he hl hA hG in
/-- **The operator of two parts on `{e = 0, λ = 0}`.** The levels are on the part `2`, and the constraints of the part `1` are relative to them. The orientation is the sum of the one of the part `2` on `{e₂ = 0, λ₂ = 0}` and of the one of the part `1` on `{e₁ = 0}`. -/
theorem glue_levelOr_constrOr_pair (hV : Even (finrank ℝ V₁)) (hN : Even (finrank ℝ N₁)) (κ₂ : Or (zK V₂)) (κ₁ : Or (zK V₁)) (ν₂ : Or (zK N₂)) (ν₁ : Or (zK N₁)) (τ : Or (zK W)) (o₂ : Or D₂) (o₁ : Or D₁) :
    glue nA (levelOr d τ (constrOr c B (conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) (sumK κ₂ κ₁)) (conjOr η (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv η) (sumK ν₂ ν₁)) (glue hS (sumRay o₂ o₁)))) =
      sumRay (levelOr d₂ τ (constrOr c₂ B₂ κ₂ ν₂ o₂)) (constrOr c₁ B₁ κ₁ ν₁ o₁) := by
  have hT : ∀ x, ((c₂.sum c₁).op (B₂.prodMap B₁) (prodOp D₂ D₁)).1 x = ((c₂.op B₂ D₂).1 x.1, (c₁.op B₁ D₁).1 x.2) := c₂.sum_op c₁ B₂ B₁
  let d₀ := d₂.sumRight hT
  let lev₀ : ((V₂ × V₁) × (E₂ × E₁)) →L[ℝ] W := lev₂ ∘L .fst ℝ _ _ ∘L (fourE V₂ V₁ E₂ E₁ : ((V₂ × V₁) × (E₂ × E₁)) →L[ℝ] ((V₂ × E₂) × (V₁ × E₁)))
  have hd₀ : ∀ x, (d₀.toE x).1 = lev₀ ((c₂.sum c₁).incl x) := fun x => hd₂ x.1
  have n1 : Near (ContinuousLinearEquiv.refl ℝ (L₂ × X₁)) (ContinuousLinearEquiv.refl ℝ (F₂ × F₁)) (prodOp d₂.op (c₁.op B₁ D₁)) d₀.op := near_of_eq (d₂.sumRight_op hT)
  have n2 : Near A.symm Γ (prodOp d₂.op (c₁.op B₁ D₁)) d.op := near_congr₂ nA.symm (fun _ => rfl) fun f => by
    obtain ⟨g, rfl⟩ := G.surjective f
    rw [G.symm_apply_apply, hG, Γ.apply_symm_apply]
  have n3 : Near A.symm Γ d₀.op d.op := near_congr₂ (n1.symm.trans n2) (fun _ => rfl) fun _ => rfl
  have hΘ : ∀ y, c.incl (d.incl (A.symm y)) = (δ ((c₂.sum c₁).incl (d₀.incl y)).1, S ((c₂.sum c₁).incl (d₀.incl y)).2) := fun y => by
    rw [hA, A.apply_symm_apply]; rfl
  have h1 := levelOr_constrOr_carry d₀ d hd₀ hd hS δ η β he hl hΘ n3 (sumK κ₂ κ₁) (sumK ν₂ ν₁) τ (sumRay o₂ o₁)
  rw [constrOr_sum_of_even c₂ c₁ B₂ B₁ hV hN] at h1
  have h2 := levelOr_sumRight d₂ hT (c₂.sum_op c₁ B₂ B₁) τ (constrOr c₂ B₂ κ₂ ν₂ o₂) (constrOr c₁ B₁ κ₁ ν₁ o₁)
  rw [← h1, ← h2, glue_glue _ n3 (n1.trans n3), glue_glue _ nA ((n1.trans n3).trans nA)]
  refine (glue_congr _ (near_id _) (fun y => A.apply_symm_apply y) (fun f => ?_) _).trans (glue_refl _ _)
  change G (Γ f) = f
  rw [hG, Γ.symm_apply_apply]

end Parts

end SFT.Orientation
