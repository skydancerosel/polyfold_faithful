import SFT.Orientation.MatchLevels
import SFT.Orientation.GluedMatch
import SFT.Orientation.CentreConst
import SFT.Orientation.MatchGluing

/-!
# The value of the gluing map of two floors on orientations, from the readings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.4–6.6.

At a building with two floors `M` is the gluing map of the linearization `T` on all variables, and `Q` the one of the two floors without variations and constraints, with the relations `IsGluing`. Both contain the sections without variations, with equal constants at the interface, with the levels `0` and the constraints `0`.

* `twoSec`, `IsCommon`: the section of the two floors which belongs to levels and an element of the slices, if the variations vanish and the constants agree.
* **`SliceSplit`**: the splittings of both spaces of variables by this common subspace; **`exists_sliceSplit`**: they exist, if the levels and constraints are onto.
* **`IsGluing.map_stack`**: the value of `Q` on `stackMatchOr`. The hypotheses are: an operator `T'` agrees at the building with the one of the floors on the common subspace (`hT`); `P` is a path from `T'` which differs from the path of `M` by compact operators (`hM`), and the transport along `P` is the one through the stabilization `𝒮` (`hP`); at the end of the path the operators agree on the glued sections (`hs`);
  the forms and conditions of `𝒮'` are the glued ones (`hc`, `hπK`, `hπL`, `hπN`); and the orientation of the glued surface has by `𝒮'` the reading of the one of the floors by `𝒮` (`hr`).

The index, the number of pairs at the interface and the number of components are arbitrary.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm Function
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {E₂ E₁ K F₂ F₁ V₂ V₁ N₂ N₁ X₂ X₁ L₂ L₁ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
variable {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {e₂ : (V₂ × (E₂ × K)) →L[ℝ] N₂} {e₁ : (V₁ × (E₁ × K)) →L[ℝ] N₁} {c₂ : ConstraintCut e₂ X₂} {c₁ : ConstraintCut e₁ X₁} {B₂ : V₂ →L[ℝ] F₂} {B₁ : V₁ →L[ℝ] F₁}

/-! ## 1. The common subspace -/

section Cut

variable {V E' N X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup X] [NormedSpace ℝ X] {e : (V × E') →L[ℝ] N} (c : ConstraintCut e X)

/-- A vector which satisfies the constraints is in the image of `incl`. -/
theorem ConstraintCut.incl_snd_toE {w : V × E'} (h : e w = 0) : c.incl (c.toE w).2 = w := by
  change c.toE.symm (0, (c.toE w).2) = w
  rw [ContinuousLinearEquiv.symm_apply_eq]
  exact Prod.ext ((c.fst_eq w).trans h).symm rfl

theorem ConstraintCut.con_incl (x : X) : e (c.incl x) = 0 := by
  rw [← c.fst_eq]
  change (c.toE (c.toE.symm (0, x))).1 = 0
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem ConstraintCut.snd_toE_incl (x : X) : (c.toE (c.incl x)).2 = x := by
  change (c.toE (c.toE.symm (0, x))).2 = x
  rw [ContinuousLinearEquiv.apply_symm_apply]

end Cut

section Common

variable (s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂) (s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁)

/-- The section on the upper floor with the level `t₂` and the element `y.1` of the slice: variation, section and constants. -/
def upE (t₂ : ℝ) (y : L₂ × L₁) : V₂ × (E₂ × K) := c₂.incl (s₂.shift t₂ + s₂.incl y.1)

/-- The section on the lower floor. -/
def loE (t₁ : ℝ) (y : L₂ × L₁) : V₁ × (E₁ × K) := c₁.incl (s₁.shift t₁ + s₁.incl y.2)

/-- **The section of the two floors**, with the constants of the lower floor. -/
def twoSec (t₂ t₁ : ℝ) (y : L₂ × L₁) : (E₁ × E₂) × K := (((loE s₁ t₁ y).2.1, (upE s₂ t₂ y).2.1), (loE s₁ t₁ y).2.2)

/-- **No variations, and equal constants at the interface.** -/
structure IsCommon (t₂ t₁ : ℝ) (y : L₂ × L₁) : Prop where
  up : (upE s₂ t₂ y).1 = 0
  lo : (loE s₁ t₁ y).1 = 0
  cst : (upE s₂ t₂ y).2.2 = (loE s₁ t₁ y).2.2

theorem upE_zero (y : L₂ × L₁) : upE s₂ 0 y = c₂.incl (s₂.incl y.1) := by rw [upE, map_zero, zero_add]

theorem loE_zero (y : L₂ × L₁) : loE s₁ 0 y = c₁.incl (s₁.incl y.2) := by rw [loE, map_zero, zero_add]

/-- The constraints of the two floors on the sections without variations. -/
def conE (e₂ : (V₂ × (E₂ × K)) →L[ℝ] N₂) (e₁ : (V₁ × (E₁ × K)) →L[ℝ] N₁) : ((E₁ × E₂) × K) →L[ℝ] (N₂ × N₁) :=
  (e₂ ∘L (.inr ℝ V₂ (E₂ × K)) ∘L ((.snd ℝ E₁ E₂ ∘L .fst ℝ (E₁ × E₂) K).prod (.snd ℝ (E₁ × E₂) K))).prod (e₁ ∘L (.inr ℝ V₁ (E₁ × K)) ∘L ((.fst ℝ E₁ E₂ ∘L .fst ℝ (E₁ × E₂) K).prod (.snd ℝ (E₁ × E₂) K)))

theorem conE_apply (m : (E₁ × E₂) × K) : conE e₂ e₁ m = (e₂ (0, (m.1.2, m.2)), e₁ (0, (m.1.1, m.2))) := rfl

/-- The upper floor of a section, in the variables of the operator with constraints. -/
def upX (c₂ : ConstraintCut e₂ X₂) : ((E₁ × E₂) × K) →L[ℝ] X₂ := .snd ℝ N₂ X₂ ∘L (c₂.toE : (V₂ × (E₂ × K)) →L[ℝ] (N₂ × X₂)) ∘L (.inr ℝ V₂ (E₂ × K)) ∘L ((.snd ℝ E₁ E₂ ∘L .fst ℝ (E₁ × E₂) K).prod (.snd ℝ (E₁ × E₂) K))

/-- The lower floor of a section. -/
def loX (c₁ : ConstraintCut e₁ X₁) : ((E₁ × E₂) × K) →L[ℝ] X₁ := .snd ℝ N₁ X₁ ∘L (c₁.toE : (V₁ × (E₁ × K)) →L[ℝ] (N₁ × X₁)) ∘L (.inr ℝ V₁ (E₁ × K)) ∘L ((.fst ℝ E₁ E₂ ∘L .fst ℝ (E₁ × E₂) K).prod (.snd ℝ (E₁ × E₂) K))

/-- The element of the slices of a section. -/
def sliceE : ((E₁ × E₂) × K) →L[ℝ] (L₂ × L₁) := (.snd ℝ ℝ L₂ ∘L (s₂.toE : X₂ →L[ℝ] (ℝ × L₂)) ∘L upX c₂).prod (.snd ℝ ℝ L₁ ∘L (s₁.toE : X₁ →L[ℝ] (ℝ × L₁)) ∘L loX c₁)

/-- The levels of a section which satisfies the constraints. -/
def levE : ((E₁ × E₂) × K) →L[ℝ] (ℝ × ℝ) := (.fst ℝ ℝ L₂ ∘L (s₂.toE : X₂ →L[ℝ] (ℝ × L₂)) ∘L upX c₂).prod (.fst ℝ ℝ L₁ ∘L (s₁.toE : X₁ →L[ℝ] (ℝ × L₁)) ∘L loX c₁)

theorem upE_sliceE {m : (E₁ × E₂) × K} (h : conE e₂ e₁ m = 0) : upE s₂ (levE s₂ s₁ m).1 (sliceE s₂ s₁ m) = (0, (m.1.2, m.2)) :=
  (congrArg c₂.incl (s₂.shift_add_incl _)).trans (c₂.incl_snd_toE (w := (0, (m.1.2, m.2))) (congrArg Prod.fst h))

theorem loE_sliceE {m : (E₁ × E₂) × K} (h : conE e₂ e₁ m = 0) : loE s₁ (levE s₂ s₁ m).2 (sliceE s₂ s₁ m) = (0, (m.1.1, m.2)) :=
  (congrArg c₁.incl (s₁.shift_add_incl _)).trans (c₁.incl_snd_toE (w := (0, (m.1.1, m.2))) (congrArg Prod.snd h))

/-- **Every section which satisfies the constraints is `twoSec`** of its levels and its element of the slices. -/
theorem isCommon_sliceE {m : (E₁ × E₂) × K} (h : conE e₂ e₁ m = 0) : IsCommon s₂ s₁ (levE s₂ s₁ m).1 (levE s₂ s₁ m).2 (sliceE s₂ s₁ m) ∧ twoSec s₂ s₁ (levE s₂ s₁ m).1 (levE s₂ s₁ m).2 (sliceE s₂ s₁ m) = m := by
  have h2 := upE_sliceE s₂ s₁ h
  have h1 := loE_sliceE s₂ s₁ h
  refine ⟨⟨by rw [h2], by rw [h1], by rw [h2, h1]⟩, ?_⟩
  rw [twoSec, h2, h1]

variable {s₂ s₁} in
theorem IsCommon.eqs {t₂ t₁ : ℝ} {y : L₂ × L₁} (h : IsCommon s₂ s₁ t₂ t₁ y) : ((0 : V₂), ((twoSec s₂ s₁ t₂ t₁ y).1.2, (twoSec s₂ s₁ t₂ t₁ y).2)) = upE s₂ t₂ y ∧ ((0 : V₁), ((twoSec s₂ s₁ t₂ t₁ y).1.1, (twoSec s₂ s₁ t₂ t₁ y).2)) = loE s₁ t₁ y :=
  ⟨Prod.ext h.up.symm (Prod.ext rfl h.cst.symm), Prod.ext h.lo.symm rfl⟩

variable {s₂ s₁} in
/-- These sections satisfy the constraints. -/
theorem IsCommon.con {t₂ t₁ : ℝ} {y : L₂ × L₁} (h : IsCommon s₂ s₁ t₂ t₁ y) : conE e₂ e₁ (twoSec s₂ s₁ t₂ t₁ y) = 0 := by
  rw [conE_apply, h.eqs.1, h.eqs.2]
  exact Prod.ext (c₂.con_incl _) (c₁.con_incl _)

variable {s₂ s₁} in
theorem IsCommon.toE {t₂ t₁ : ℝ} {y : L₂ × L₁} (h : IsCommon s₂ s₁ t₂ t₁ y) : levE s₂ s₁ (twoSec s₂ s₁ t₂ t₁ y) = (t₂, t₁) ∧ sliceE s₂ s₁ (twoSec s₂ s₁ t₂ t₁ y) = y := by
  have h2 : upX c₂ (twoSec s₂ s₁ t₂ t₁ y) = s₂.shift t₂ + s₂.incl y.1 := (congrArg (fun w => (c₂.toE w).2) h.eqs.1).trans (c₂.snd_toE_incl _)
  have h1 : loX c₁ (twoSec s₂ s₁ t₂ t₁ y) = s₁.shift t₁ + s₁.incl y.2 := (congrArg (fun w => (c₁.toE w).2) h.eqs.2).trans (c₁.snd_toE_incl _)
  have k2 : s₂.toE (upX c₂ (twoSec s₂ s₁ t₂ t₁ y)) = (t₂, y.1) := by rw [h2, map_add, s₂.toE_shift, s₂.toE_incl, Prod.mk_add_mk, add_zero, zero_add]
  have k1 : s₁.toE (loX c₁ (twoSec s₂ s₁ t₂ t₁ y)) = (t₁, y.2) := by rw [h1, map_add, s₁.toE_shift, s₁.toE_incl, Prod.mk_add_mk, add_zero, zero_add]
  exact ⟨Prod.ext (congrArg Prod.fst k2 :) (congrArg Prod.fst k1 :), Prod.ext (congrArg Prod.snd k2 :) (congrArg Prod.snd k1 :)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The splittings by the common subspace `G`** of the variables `E` at the building and of the sections of the two floors. The complement in the sections of the floors is given by the levels and the constraints. -/
structure SliceSplit (s : E ≃L[ℝ] (ℝ × (L₂ × L₁))) (G N₀ : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] where
  /-- the splitting of the variables at the building -/
  e : E ≃L[ℝ] (G × N₀)
  /-- the splitting of the sections of the floors -/
  e' : ((E₁ × E₂) × K) ≃L[ℝ] (G × ((ℝ × ℝ) × (N₂ × N₁)))
  /-- the elements of the slices -/
  y : G →L[ℝ] L₂ × L₁
  common : ∀ x, IsCommon s₂ s₁ 0 0 (y x)
  e_eq : ∀ x, e.symm (x, 0) = s.symm (0, y x)
  e'_eq : ∀ x, e'.symm (x, 0) = twoSec s₂ s₁ 0 0 (y x)
  con : ∀ m, (e' m).2.2 = conE e₂ e₁ m
  lev : ∀ m, conE e₂ e₁ m = 0 → (e' m).2.1 = levE s₂ s₁ m

/-- **The splittings exist**, for every map `ℓ` which gives the levels on the sections with the constraints `0`, if `(ℓ, constraints)` is onto. -/
theorem exists_sliceSplit (s : E ≃L[ℝ] (ℝ × (L₂ × L₁))) (ℓ : ((E₁ × E₂) × K) →L[ℝ] (ℝ × ℝ)) (hℓ : ∀ m, conE e₂ e₁ m = 0 → ℓ m = levE s₂ s₁ m) (ho : Surjective (ℓ.prod (conE e₂ e₁))) :
    ∃ (d : ℕ) (𝔰 : SliceSplit s₂ s₁ s (LinearMap.ker (ℓ.prod (conE e₂ e₁)).toLinearMap) (Fin d → ℝ)), ∀ m, (𝔰.e' m).2 = (ℓ m, conE e₂ e₁ m) := by
  let φ := ℓ.prod (conE e₂ e₁)
  haveI : CompleteSpace (LinearMap.ker φ.toLinearMap) := φ.isClosed_ker.completeSpace_coe
  obtain ⟨e', e1, e2⟩ := exists_split_of_surjective φ ho
  have hx : ∀ x : LinearMap.ker φ.toLinearMap, conE e₂ e₁ x.1 = 0 ∧ levE s₂ s₁ x.1 = 0 := fun x => by
    have h1 : φ x.1 = 0 := x.2
    have h2 : conE e₂ e₁ x.1 = 0 := congrArg Prod.snd h1
    exact ⟨h2, (hℓ _ h2).symm.trans (congrArg Prod.fst h1)⟩
  have hc : ∀ x : LinearMap.ker φ.toLinearMap, IsCommon s₂ s₁ 0 0 (sliceE s₂ s₁ x.1) ∧ twoSec s₂ s₁ 0 0 (sliceE s₂ s₁ x.1) = x.1 := fun x => by
    have h1 := isCommon_sliceE s₂ s₁ (hx x).1
    rwa [(hx x).2] at h1
  let j : LinearMap.ker φ.toLinearMap →L[ℝ] E := (s.symm : (ℝ × (L₂ × L₁)) →L[ℝ] E) ∘L .inr ℝ ℝ (L₂ × L₁) ∘L sliceE s₂ s₁ ∘L (LinearMap.ker φ.toLinearMap).subtypeL
  have hj : ∀ x, j x = s.symm (0, sliceE s₂ s₁ x.1) := fun _ => rfl
  let u₂ : (ℝ × (L₂ × L₁)) →L[ℝ] (V₂ × (E₂ × K)) := c₂.incl ∘L s₂.incl ∘L .fst ℝ L₂ L₁ ∘L .snd ℝ ℝ (L₂ × L₁)
  let u₁ : (ℝ × (L₂ × L₁)) →L[ℝ] (V₁ × (E₁ × K)) := c₁.incl ∘L s₁.incl ∘L .snd ℝ L₂ L₁ ∘L .snd ℝ ℝ (L₂ × L₁)
  let ψ : E →L[ℝ] ℝ × (V₂ × (V₁ × K)) := ((ContinuousLinearMap.fst ℝ ℝ (L₂ × L₁)).prod ((.fst ℝ V₂ (E₂ × K) ∘L u₂).prod ((.fst ℝ V₁ (E₁ × K) ∘L u₁).prod (.snd ℝ E₂ K ∘L .snd ℝ V₂ (E₂ × K) ∘L u₂ - .snd ℝ E₁ K ∘L .snd ℝ V₁ (E₁ × K) ∘L u₁)))) ∘L (s : E →L[ℝ] (ℝ × (L₂ × L₁)))
  have hψ : ∀ t, ψ t = 0 ↔ (s t).1 = 0 ∧ IsCommon s₂ s₁ 0 0 (s t).2 := fun t => by
    have h1 : ψ t = ((s t).1, ((upE s₂ 0 (s t).2).1, ((loE s₁ 0 (s t).2).1, (upE s₂ 0 (s t).2).2.2 - (loE s₁ 0 (s t).2).2.2))) := by rw [upE_zero, loE_zero]; rfl
    rw [h1]
    refine ⟨fun h => ⟨congrArg Prod.fst h, ⟨congrArg (fun p => p.2.1) h, congrArg (fun p => p.2.2.1) h, sub_eq_zero.1 (congrArg (fun p => p.2.2.2) h)⟩⟩, fun ⟨h, h'⟩ => ?_⟩
    rw [h, h'.up, h'.lo, h'.cst, sub_self]; rfl
  obtain ⟨d, e, he⟩ := exists_split_fin j (fun x x' h => Subtype.ext (by
    have h1 : sliceE s₂ s₁ x.1 = sliceE s₂ s₁ x'.1 := congrArg Prod.snd (s.symm.injective h)
    rw [← (hc x).2, ← (hc x').2, h1])) ψ fun t => by
    rw [hψ]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : φ (twoSec s₂ s₁ 0 0 (s t).2) = 0 := Prod.ext ((hℓ _ h2.con).trans h2.toE.1) h2.con
      refine ⟨⟨_, h3⟩, ?_⟩
      rw [hj, h2.toE.2, s.symm_apply_eq]
      exact Prod.ext h1.symm rfl
    · rintro ⟨x, rfl⟩
      rw [hj, s.apply_symm_apply]
      exact ⟨rfl, (hc x).1⟩
  exact ⟨d, ⟨e, e', sliceE s₂ s₁ ∘L (LinearMap.ker φ.toLinearMap).subtypeL, fun x => (hc x).1, fun x => (he x).trans (hj x), fun x => (e1 x).trans (hc x).2.symm, fun m => congrArg Prod.snd (e2 m), fun m hm => (congrArg Prod.fst (e2 m)).trans (hℓ m hm)⟩, e2⟩

end Common

/-! ## 2. The value of `Q` -/

variable {E F G H G₀ H₀ V' N' X' X L R R' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N']
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R] [NormedAddCommGroup R'] [NormedSpace ℝ R'] [CompleteSpace R']
variable {T : FredholmOp E F} {s : E ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : F ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))} {S : FredholmOp G H} {Φ : FredholmOp G₀ H₀} {e' : (V' × G) →L[ℝ] N'} {c' : ConstraintCut e' X'} {B' : V' →L[ℝ] H} {D : FredholmOp X H} {Df : FredholmOp R R'}
  {A₀ : ((E₁ × E₂) × K) ≃L[ℝ] (G × G₀)} {Γ₀ : (F₁ × F₂) ≃L[ℝ] (H × H₀)} {A : E ≃L[ℝ] (R × G₀)} {Γ : F ≃L[ℝ] (R' × H₀)} {Θ : X' ≃L[ℝ] X} {a : R ≃L[ℝ] L} {g : R' ≃L[ℝ] H} {δ : ((V₂ × V₁) × K) ≃L[ℝ] V'} {δN : (N₂ × N₁) ≃L[ℝ] N'} {lev : X →L[ℝ] ℝ} {v : X × G₀}
  {s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂} {s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁} {d : ShiftSplit D ℝ L} {M : PathNear A Γ T (prodOp Df Φ)} {Q : PathNear A₀ Γ₀ (matchOp T₁ T₂) (prodOp S Φ)}

/-- The values on the two floors, the lower floor first. -/
def valE (sF : F ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))) : F ≃L[ℝ] (F₁ × F₂) := sF.trans (stackValE F₂ F₁).symm

theorem valE_apply (f : F) : valE sF f = ((sF f).2.2, (sF f).2.1) := rfl

/-- **The glued section** of an element of the slices: the section of `M`, in the variables of the operator `S` of the glued surface. -/
def gluedSec (d : ShiftSplit D ℝ L) (s : E ≃L[ℝ] (ℝ × (L₂ × L₁))) (c' : ConstraintCut e' X') (A : E ≃L[ℝ] (R × G₀)) (Θ : X' ≃L[ℝ] X) (a : R ≃L[ℝ] L) (y : L₂ × L₁) : G := (c'.incl (Θ.symm (sliceGlue d s A a y).1)).2

/-- **The variation of the glued sections vanishes.** -/
theorem IsGluing.var_common (h : IsGluing s₂ s₁ d s sF c' M Q Θ a g δ δN lev v) {t₂ t₁ : ℝ} {y : L₂ × L₁} (hy : IsCommon s₂ s₁ t₂ t₁ y) : (c'.incl (Θ.symm ((d.shift t₁, 0) + (t₂ - t₁) • v + sliceGlue d s A a y).1)).1 = 0 := by
  let W : X →L[ℝ] V' := .fst ℝ V' G ∘L c'.incl ∘L (Θ.symm : X →L[ℝ] X')
  have e0 : ((d.shift t₁, 0) + (t₂ - t₁) • v + sliceGlue d s A a y).1 = t₁ • d.shift 1 + (t₂ - t₁) • v.1 + (sliceGlue d s A a y).1 := by
    have : d.shift t₁ = t₁ • d.shift 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [← this]; rfl
  have k1 : W (d.shift 1) = _ := h.var_shift
  have k2 : W v.1 = _ := h.var_upper
  have k3 : W (sliceGlue d s A a y).1 = _ := h.var_slice y
  have z2 : upE s₂ t₂ y = t₂ • c₂.incl (s₂.shift 1) + c₂.incl (s₂.incl y.1) := by rw [upE, map_add, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
  have z1 : loE s₁ t₁ y = t₁ • c₁.incl (s₁.shift 1) + c₁.incl (s₁.incl y.2) := by rw [loE, map_add, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
  have q2 := hy.up
  have q1 := hy.lo
  have q3 := hy.cst
  rw [z2] at q2 q3
  rw [z1] at q1 q3
  have key : W ((d.shift t₁, 0) + (t₂ - t₁) • v + sliceGlue d s A a y).1 = 0 := by
    rw [e0, map_add, map_add, map_smul, map_smul, k1, k2, k3, ← map_smul, ← map_smul, ← map_add, ← map_add, ← map_zero δ]
    refine congrArg δ (Prod.ext (Prod.ext ?_ ?_) ?_)
    · refine Eq.trans ?_ q2
      change t₁ • (c₂.incl (s₂.shift 1)).1 + (t₂ - t₁) • (c₂.incl (s₂.shift 1)).1 + (c₂.incl (s₂.incl y.1)).1 = t₂ • (c₂.incl (s₂.shift 1)).1 + (c₂.incl (s₂.incl y.1)).1
      module
    · refine Eq.trans ?_ q1
      change t₁ • (c₁.incl (s₁.shift 1)).1 + (t₂ - t₁) • (0 : V₁) + (c₁.incl (s₁.incl y.2)).1 = t₁ • (c₁.incl (s₁.shift 1)).1 + (c₁.incl (s₁.incl y.2)).1
      module
    · refine Eq.trans ?_ (sub_eq_zero.2 q3)
      change t₁ • ((c₂.incl (s₂.shift 1)).2.2 - (c₁.incl (s₁.shift 1)).2.2) + (t₂ - t₁) • (c₂.incl (s₂.shift 1)).2.2 + ((c₂.incl (s₂.incl y.1)).2.2 - (c₁.incl (s₁.incl y.2)).2.2) =
        (t₂ • (c₂.incl (s₂.shift 1)).2.2 + (c₂.incl (s₂.incl y.1)).2.2) - (t₁ • (c₁.incl (s₁.shift 1)).2.2 + (c₁.incl (s₁.incl y.2)).2.2)
      module
  exact key

/-- `Q` on the common subspace is the gluing of `M`. -/
theorem IsGluing.agree_zero (h : IsGluing s₂ s₁ d s sF c' M Q Θ a g δ δN lev v) {y : L₂ × L₁} (hy : IsCommon s₂ s₁ 0 0 y) : A₀ (twoSec s₂ s₁ 0 0 y) = (gluedSec d s c' A Θ a y, (A (s.symm (0, y))).2) := by
  have h1 := h.agree 0 0 y hy.up hy.lo hy.cst
  have h2 : ((d.shift 0, 0) + ((0 : ℝ) - 0) • v + sliceGlue d s A a y : X × G₀) = sliceGlue d s A a y := by
    rw [sub_zero, zero_smul, add_zero, map_zero]; exact zero_add _
  rw [h2] at h1
  exact h1.symm

variable {𝒢 N₀ C W : Type*} [NormedAddCommGroup 𝒢] [NormedSpace ℝ 𝒢] [CompleteSpace 𝒢] [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] [FiniteDimensional ℝ N₀] [CompleteSpace N₀] [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [CompleteSpace C] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [CompleteSpace W]
  [CompleteSpace N₂] [CompleteSpace N₁]

set_option maxHeartbeats 1600000 in
/-- **The value of `Q` on orientations**, from the readings. The hypotheses concern `M`, the operators and the stabilizations only; of `Q` only the relations `IsGluing` are used. -/
theorem IsGluing.map_stack (h : IsGluing s₂ s₁ d s sF c' M Q Θ a g δ δN lev v) (h₀ : IsIso Φ) (𝔰 : SliceSplit s₂ s₁ s 𝒢 N₀)
    -- at the building the two operators agree on the common subspace
    {T' : FredholmOp E F} (hT : ∀ y, IsCommon s₂ s₁ 0 0 y → (matchOp T₁ T₂).1 (twoSec s₂ s₁ 0 0 y) = valE sF (T'.1 (s.symm (0, y))))
    -- a path from this operator, which differs from the path of `M` by compact operators
    {P : C(I, FredholmOp E F)} (hM : ∀ t, IsCompactOperator fun x : E => (P t).1 x - (M.path t).1 x)
    -- the stabilization of the floors, with the levels and constraints among its conditions, and the transport along the path
    {𝒮 : Stab ((E₁ × E₂) × K) (F₁ × F₂) C (W × ((ℝ × ℝ) × (N₂ × N₁)))} (h𝒮 : 𝒮.Good (matchOp T₁ T₂)) (hB : ∀ m, (𝒮.π m).2 = (𝔰.e' m).2) (hP : ∀ k, GoodAlong T' P ((𝒮.cutK 𝔰.e' (valE sF)).extK 𝔰.e) k)
    -- at the end of the path the operators agree on the glued sections
    (hs : ∀ y, IsCommon s₂ s₁ 0 0 y → S.1 (gluedSec d s c' A Θ a y) = g (Γ ((P 1).1 (s.symm (0, y)))).1 ∧ Φ.1 (A (s.symm (0, y))).2 = (Γ ((P 1).1 (s.symm (0, y)))).2)
    -- the glued forms, points, levels and constraints
    {𝒮' : Stab G H C (W × ((ℝ × ℝ) × (N₂ × N₁)))} (hc : ∀ x, g (Γ ((valE sF).symm (𝒮.c x))).1 = 𝒮'.c x ∧ (Γ ((valE sF).symm (𝒮.c x))).2 = 0)
    (hπK : ∀ y, IsCommon s₂ s₁ 0 0 y → (𝒮'.π (gluedSec d s c' A Θ a y)).1 = (𝒮.π (twoSec s₂ s₁ 0 0 y)).1)
    (hπL : ∀ x : X, (c'.incl (Θ.symm x)).1 = 0 → (𝒮'.π (c'.incl (Θ.symm x)).2).2.1 = ((d.toE x).1 + lev x, (d.toE x).1)) (hπN : ∀ z, δN (𝒮'.π z).2.2 = e' (0, z))
    -- the readings of the orientations
    {κK : Or (zK K)} {q₂ : Or T₂} {q₁ : Or T₁} {r : Or S} {m : ℕ} (hr : ∀ h' : 𝒮'.Good S, Stab.read h' (sgn m r) = Stab.read h𝒮 (stackMatchOr κK q₂ q₁)) :
    Q.map (stackMatchOr κK q₂ q₁) = sgn m (sumRay r (unitOr h₀)) := by
  have hΓ : ∀ f : F, Γ₀ (valE sF f) = (g (Γ f).1, (Γ f).2) := fun f => by
    have h1 := h.target (sF f).2
    have h2 : sF.symm (PUnit.unit, (sF f).2) = f := by rw [sF.symm_apply_eq]
    rw [h2] at h1
    exact h1.symm
  have hT' : ∀ x, (matchOp T₁ T₂).1 (𝔰.e'.symm (x, 0)) = valE sF (T'.1 (𝔰.e.symm (x, 0))) := fun x => by rw [𝔰.e'_eq, 𝔰.e_eq]; exact hT _ (𝔰.common x)
  obtain ⟨U, hU, hπ⟩ := exists_levelU (e' := 𝔰.e') (A := A₀) ((ContinuousLinearMap.fst ℝ W ((ℝ × ℝ) × (N₂ × N₁))) ∘L 𝒮.π ∘L inK 𝔰.e') 𝒮'.π (B := levB (lev v.1) (d.toE v.1).1 h.lev_upper) (by rw [det_levB]; exact h.lev_upper) (fun x => by
      rw [𝔰.e'_eq, h.agree_zero (𝔰.common x)]
      refine (hπK _ (𝔰.common x)).trans ?_
      rw [← 𝔰.e'_eq]; rfl) (fun w hw => by
      have h1 : conE e₂ e₁ w = 0 := (𝔰.con w).symm.trans hw
      obtain ⟨h2, h3⟩ := isCommon_sliceE s₂ s₁ h1
      have h4 := h.agree _ _ _ h2.up h2.lo h2.cst
      rw [𝔰.lev w h1]
      have h5 : A₀ w = A₀ (twoSec s₂ s₁ (levE s₂ s₁ w).1 (levE s₂ s₁ w).2 (sliceE s₂ s₁ w)) := by rw [h3]
      rw [h5]
      refine (congrArg (fun p => (𝒮'.π p.1).2.1) h4.symm).trans ?_
      exact (hπL _ (h.var_common h2)).trans (h.levels _ _ _)) (fun w => by
      rw [𝔰.con]
      exact δN.injective ((hπN _).trans (h.con w)))
  obtain ⟨h', key⟩ := PathNear.map_eq_of_glued (e := 𝔰.e) (e' := 𝔰.e') (θ := valE sF) hT' h𝒮 (B := ContinuousLinearEquiv.refl ℝ _) (by
      change 0 < LinearMap.det (LinearMap.id : _ →ₗ[ℝ] _)
      rw [LinearMap.det_id]; exact one_pos) hB (hP _) Q h₀ (fun t => by
      have k1 := ((h.path t).comp_clm 𝔰.y).clm_comp (ContinuousLinearEquiv.prodComm ℝ F₂ F₁ : (F₂ × F₁) →L[ℝ] (F₁ × F₂))
      have k2 := ((hM t).comp_clm ((s.symm : (ℝ × (L₂ × L₁)) →L[ℝ] E) ∘L .inr ℝ ℝ (L₂ × L₁) ∘L 𝔰.y)).clm_comp (valE sF : F →L[ℝ] (F₁ × F₂))
      refine (congrArg IsCompactOperator (funext fun x => ?_)).mp (k2.add k1)
      change valE sF ((P t).1 (s.symm (0, 𝔰.y x)) - (M.path t).1 (s.symm (0, 𝔰.y x))) + (valE sF ((M.path t).1 (s.symm (0, 𝔰.y x))) - (Q.path t).1 (((c₁.incl (s₁.incl (𝔰.y x).2)).2.1, (c₂.incl (s₂.incl (𝔰.y x).1)).2.1), (c₁.incl (s₁.incl (𝔰.y x).2)).2.2)) = _
      rw [𝔰.e_eq, 𝔰.e'_eq, twoSec, upE_zero, loE_zero, map_sub, sub_add_sub_cancel]) (fun x => by
      rw [𝔰.e'_eq, 𝔰.e_eq, h.agree_zero (𝔰.common x), hΓ]
      exact Prod.ext (hs _ (𝔰.common x)).1 (hs _ (𝔰.common x)).2) (𝒮' := 𝒮') (fun x => by
      have h1 := hΓ ((valE sF).symm (𝒮.c x))
      rw [(valE sF).apply_symm_apply] at h1
      exact h1.trans (Prod.ext (hc x).1 (hc x).2)) U hU hπ
  rw [key _ (sgn m r) (hr h'), sumRay_sgn_left]

end SFT.Orientation
