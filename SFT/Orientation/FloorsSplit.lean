import SFT.Orientation.BuildingSplit

/-!
# The operator of a building with two floors is the sum of the operators of the floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

The surface of a building with two floors is the disjoint union of the surfaces of the floors. The sections, the constants at the punctures and the variations of the domain are pairs, and so are the constraints and the levels. This file has the part of linear algebra.

* `CutPair`: an isomorphism of the variables of the floors with the variables of the union, which respects the constraints, the levels and the operators.
* **`CutPair.iso`**, `CutPair.incl_iso`: then `{e = 0, ℓ = 0}` is the product of the same spaces of the floors.
* **`CutPair.near`**: the operator on `{e = 0, ℓ = 0}` is the direct sum of those of the floors.
* **`CutPair.near_param`**: an operator which is `0 ⊕` the operator of the union in the variables `K × {e = 0, ℓ = 0}`, up to a compact operator, is `0 ⊕` the sum of the operators of the floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Polyfold

noncomputable section

namespace SFT.Orientation

variable {E F V N X L E₂ F₂ V₂ N₂ X₂ L₂ E₁ F₁ V₁ N₁ X₁ L₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [FiniteDimensional ℝ L₂]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [FiniteDimensional ℝ L₁]

/-- **The variables of a union of two floors.** `Ψ` takes the variables of the upper floor `2` and of the lower floor `1` to those of the union, `sF` splits the values. The constraints and the levels of the union vanish if and only if those of both floors vanish, and the operator is the pair of the operators. -/
structure CutPair (e : (V × E) →L[ℝ] N) (l : E →L[ℝ] L) (R : (V × E) →L[ℝ] F) (e₂ : (V₂ × E₂) →L[ℝ] N₂) (l₂ : E₂ →L[ℝ] L₂) (R₂ : (V₂ × E₂) →L[ℝ] F₂) (e₁ : (V₁ × E₁) →L[ℝ] N₁) (l₁ : E₁ →L[ℝ] L₁) (R₁ : (V₁ × E₁) →L[ℝ] F₁)
    (Ψ : ((V₂ × E₂) × (V₁ × E₁)) ≃L[ℝ] (V × E)) (sF : F ≃L[ℝ] (F₂ × F₁)) : Prop where
  con : ∀ w, e (Ψ w) = 0 ↔ e₂ w.1 = 0 ∧ e₁ w.2 = 0
  lev : ∀ w, e (Ψ w) = 0 → (l (Ψ w).2 = 0 ↔ l₂ w.1.2 = 0 ∧ l₁ w.2.2 = 0)
  op : ∀ w, sF (R (Ψ w)) = (R₂ w.1, R₁ w.2)

namespace CutPair

variable {e : (V × E) →L[ℝ] N} {l : E →L[ℝ] L} {R : (V × E) →L[ℝ] F} {e₂ : (V₂ × E₂) →L[ℝ] N₂} {l₂ : E₂ →L[ℝ] L₂} {R₂ : (V₂ × E₂) →L[ℝ] F₂} {e₁ : (V₁ × E₁) →L[ℝ] N₁} {l₁ : E₁ →L[ℝ] L₁} {R₁ : (V₁ × E₁) →L[ℝ] F₁}
  {Ψ : ((V₂ × E₂) × (V₁ × E₁)) ≃L[ℝ] (V × E)} {sF : F ≃L[ℝ] (F₂ × F₁)}

/-- The kernel of the levels on `ker e`. -/
abbrev Ker {V E N X L : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : (V × E) →L[ℝ] N} (c : ConstraintCut e X) (l : E →L[ℝ] L) := LinearMap.ker (cutLevel c l : X →ₗ[ℝ] L)

theorem mem_ker_iff {c : ConstraintCut e X} (x : X) : x ∈ Ker c l ↔ l (c.incl x).2 = 0 := Iff.rfl

variable (h : CutPair e l R e₂ l₂ R₂ e₁ l₁ R₁ Ψ sF) (c : ConstraintCut e X) (c₂ : ConstraintCut e₂ X₂) (c₁ : ConstraintCut e₁ X₁)

include h in
theorem con_symm (x : X) : e₂ (Ψ.symm (c.incl x)).1 = 0 ∧ e₁ (Ψ.symm (c.incl x)).2 = 0 := (h.con _).1 (by rw [Ψ.apply_symm_apply, c.e_incl])

include h in
theorem lev_symm (x : Ker c l) : l₂ (Ψ.symm (c.incl (x : X))).1.2 = 0 ∧ l₁ (Ψ.symm (c.incl (x : X))).2.2 = 0 :=
  (h.lev _ (by rw [Ψ.apply_symm_apply, c.e_incl])).1 (by rw [Ψ.apply_symm_apply]; exact (mem_ker_iff (x : X)).1 x.2)

/-- The two parts of an element of `{e = 0, ℓ = 0}`. -/
def toPair : Ker c l →L[ℝ] (Ker c₂ l₂ × Ker c₁ l₁) :=
  ((ContinuousLinearMap.snd ℝ N₂ X₂ ∘L (c₂.toE : (V₂ × E₂) →L[ℝ] (N₂ × X₂)) ∘L ContinuousLinearMap.fst ℝ (V₂ × E₂) (V₁ × E₁) ∘L (Ψ.symm : (V × E) →L[ℝ] _) ∘L c.incl ∘L (Ker c l).subtypeL).codRestrict _ fun x => by
      refine (mem_ker_iff (c := c₂) _).2 ?_
      change l₂ (c₂.incl (c₂.toE (Ψ.symm (c.incl (x : X))).1).2).2 = 0
      rw [c₂.incl_snd (h.con_symm c x).1]; exact (h.lev_symm c x).1).prod
    ((ContinuousLinearMap.snd ℝ N₁ X₁ ∘L (c₁.toE : (V₁ × E₁) →L[ℝ] (N₁ × X₁)) ∘L ContinuousLinearMap.snd ℝ (V₂ × E₂) (V₁ × E₁) ∘L (Ψ.symm : (V × E) →L[ℝ] _) ∘L c.incl ∘L (Ker c l).subtypeL).codRestrict _ fun x => by
      refine (mem_ker_iff (c := c₁) _).2 ?_
      change l₁ (c₁.incl (c₁.toE (Ψ.symm (c.incl (x : X))).2).2).2 = 0
      rw [c₁.incl_snd (h.con_symm c x).2]; exact (h.lev_symm c x).2)

theorem incl_toPair (x : Ker c l) : Ψ (c₂.incl ((h.toPair c c₂ c₁ x).1 : X₂), c₁.incl ((h.toPair c c₂ c₁ x).2 : X₁)) = c.incl (x : X) := by
  have e2 : c₂.incl ((h.toPair c c₂ c₁ x).1 : X₂) = (Ψ.symm (c.incl (x : X))).1 := c₂.incl_snd (h.con_symm c x).1
  have e1 : c₁.incl ((h.toPair c c₂ c₁ x).2 : X₁) = (Ψ.symm (c.incl (x : X))).2 := c₁.incl_snd (h.con_symm c x).2
  rw [e2, e1]; exact Ψ.apply_symm_apply _

theorem toPair_bijective : Bijective (h.toPair c c₂ c₁) := by
  constructor
  · intro x y hxy
    refine Subtype.ext (c.incl_injective ?_)
    rw [← h.incl_toPair c c₂ c₁ x, ← h.incl_toPair c c₂ c₁ y, hxy]
  · rintro ⟨x₂, x₁⟩
    have h0 : e (Ψ (c₂.incl (x₂ : X₂), c₁.incl (x₁ : X₁))) = 0 := (h.con _).2 ⟨c₂.e_incl _, c₁.e_incl _⟩
    have h1 := c.incl_snd h0
    have h2 : (c.toE (Ψ (c₂.incl (x₂ : X₂), c₁.incl (x₁ : X₁)))).2 ∈ Ker c l := by
      refine (mem_ker_iff (c := c) _).2 ?_
      rw [h1]; exact (h.lev _ h0).2 ⟨(mem_ker_iff (c := c₂) _).1 x₂.2, (mem_ker_iff (c := c₁) _).1 x₁.2⟩
    refine ⟨⟨_, h2⟩, ?_⟩
    have h3 := Ψ.injective ((h.incl_toPair c c₂ c₁ ⟨_, h2⟩).trans h1)
    exact Prod.ext (Subtype.ext (c₂.incl_injective (congrArg (fun w : (V₂ × E₂) × (V₁ × E₁) => w.1) h3))) (Subtype.ext (c₁.incl_injective (congrArg (fun w : (V₂ × E₂) × (V₁ × E₁) => w.2) h3)))

/-- **`{e = 0, ℓ = 0}` for the union is the product of these spaces for the floors.** -/
def iso : Ker c l ≃L[ℝ] (Ker c₂ l₂ × Ker c₁ l₁) :=
  ContinuousLinearEquiv.ofBijective (h.toPair c c₂ c₁) (LinearMap.ker_eq_bot.2 (h.toPair_bijective c c₂ c₁).1) (LinearMap.range_eq_top.2 (h.toPair_bijective c c₂ c₁).2)

/-- **The values of `iso`.** -/
theorem incl_iso (x : Ker c l) : Ψ (c₂.incl ((h.iso c c₂ c₁ x).1 : X₂), c₁.incl ((h.iso c c₂ c₁ x).2 : X₁)) = c.incl (x : X) := h.incl_toPair c c₂ c₁ x

variable {T : FredholmOp (Ker c l) F} {T₂ : FredholmOp (Ker c₂ l₂) F₂} {T₁ : FredholmOp (Ker c₁ l₁) F₁}

/-- **The operator of the union is the direct sum of the operators of the floors.** -/
theorem op_iso (hT : ∀ x, T.1 x = R (c.incl (x : X))) (hT₂ : ∀ x, T₂.1 x = R₂ (c₂.incl (x : X₂))) (hT₁ : ∀ x, T₁.1 x = R₁ (c₁.incl (x : X₁))) (x : Ker c l) : (prodOp T₂ T₁).1 (h.iso c c₂ c₁ x) = sF (T.1 x) := by
  rw [hT, ← h.incl_iso c c₂ c₁ x, h.op]
  exact Prod.ext (hT₂ _) (hT₁ _)

theorem near (hT : ∀ x, T.1 x = R (c.incl (x : X))) (hT₂ : ∀ x, T₂.1 x = R₂ (c₂.incl (x : X₂))) (hT₁ : ∀ x, T₁.1 x = R₁ (c₁.incl (x : X₁))) : Near (h.iso c c₂ c₁) sF T (prodOp T₂ T₁) :=
  near_of_eq (h.op_iso c c₂ c₁ hT hT₂ hT₁)

/-- **With parameters**: an operator which is `0 ⊕ T` in the variables `K × {e = 0, ℓ = 0}` is `0 ⊕ (T₂ ⊕ T₁)`. -/
theorem near_param {K Y : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {S : FredholmOp Y F} {b : Y ≃L[ℝ] (K × Ker c l)} (hb : Near b (punitE F) S (prodOp (zK K) T))
    (hT : ∀ x, T.1 x = R (c.incl (x : X))) (hT₂ : ∀ x, T₂.1 x = R₂ (c₂.incl (x : X₂))) (hT₁ : ∀ x, T₁.1 x = R₁ (c₁.incl (x : X₁))) :
    Near (b.trans ((ContinuousLinearEquiv.refl ℝ K).prodCongr (h.iso c c₂ c₁))) ((punitE F).trans ((ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr sF)) S (prodOp (zK K) (prodOp T₂ T₁)) :=
  hb.trans ((near_id (zK K)).sum (h.near c c₂ c₁ hT hT₂ hT₁))

end CutPair

end SFT.Orientation
