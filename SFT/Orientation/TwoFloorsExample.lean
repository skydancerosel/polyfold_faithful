import SFT.Orientation.TwoFloors
import SFT.Orientation.ProductKernel

/-!
# Two floors: the example of two lines

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4.

Each floor is a curve which moves only by the shift: the operators of the floors are `ℝ → 0`. The operator of the glued curve is `ℝ × ℝ → 0`, the first coordinate being the position of the upper part; its shift is `(1, 1)`, and the level of the upper part seen from the lower one is `a - b`.

* **`isColumn_lines`**: the relations between the two gluing maps hold in this example.
* **`orient_lines`**: the orientation at the building is `-h`. This is the sign of `stackOr_two_lines_eq`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm

noncomputable section

namespace SFT.Orientation.Lines

/-- The operator `0 → 0`. -/
abbrev pt : FredholmOp PUnit.{1} PUnit.{1} := zK PUnit.{1}

/-- `ℝ = ℝ × 0`: a floor with its shift. -/
def lineE : ℝ ≃L[ℝ] (ℝ × PUnit.{1}) := (ContinuousLinearEquiv.prodUnique ℝ ℝ PUnit.{1}).symm

/-- The shift of a floor. -/
def floor : ShiftSplit (zK ℝ) ℝ PUnit.{1} := ⟨lineE, fun _ => rfl⟩

instance : Unique (PUnit.{1} × PUnit.{1}) := ⟨⟨(⟨⟩, ⟨⟩)⟩, fun _ => rfl⟩

/-- `(a, b) ↦ (b, a - b)`. -/
def planeE : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.equivOfInverse ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))
  (fun v => Prod.ext (add_sub_cancel v.2 v.1) rfl) (fun v => Prod.ext rfl (add_sub_cancel_left v.1 v.2))

/-- The common shift of the glued curve. -/
def glued : ShiftSplit (zK (ℝ × ℝ)) ℝ ℝ := ⟨planeE, fun _ => rfl⟩

/-- The level of the upper part seen from the lower one. -/
def level : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The parameter of the gluing and the two slices, which are `0`. -/
def sE : ℝ ≃L[ℝ] (ℝ × (PUnit.{1} × PUnit.{1})) := (ContinuousLinearEquiv.prodUnique ℝ ℝ (PUnit.{1} × PUnit.{1})).symm

/-- `0 = 0 × (0 × 0)`. -/
def tE : PUnit.{1} ≃L[ℝ] (PUnit.{1} × (PUnit.{1} × PUnit.{1})) := (ContinuousLinearEquiv.prodUnique ℝ PUnit.{1} (PUnit.{1} × PUnit.{1})).symm

/-- `0 = 0 × 0`. -/
def dE : PUnit.{1} ≃L[ℝ] (PUnit.{1} × PUnit.{1}) := (ContinuousLinearEquiv.prodUnique ℝ PUnit.{1} PUnit.{1}).symm

/-- The gluing map for the operator at the building. -/
def mapM : PathNear lineE dE (zK ℝ) (prodOp glued.op pt) := .ofNear (near_of_eq fun _ => rfl)

/-- The gluing map for the two floors with their shifts. -/
def mapN : PathNear (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) PUnit.{1}).symm (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × PUnit.{1})) (prodOp (zK ℝ) (zK ℝ)) (prodOp (zK (ℝ × ℝ)) pt) := .ofNear (near_of_eq fun _ => rfl)

/-- **The relations of the two gluing maps** hold for two lines. -/
theorem isColumn_lines : IsColumn floor floor glued sE tE mapM mapN level where
  target _ := rfl
  shift t := Prod.ext (Prod.ext (add_zero t).symm rfl) rfl
  slice _ := Prod.ext (Prod.ext (zero_add (0 : ℝ)).symm rfl) rfl
  lev_slice _ := by
    change (0 + 0 : ℝ) - 0 = 0
    norm_num
  lev_shift := by
    change (1 + 0 : ℝ) - 1 = 0
    norm_num
  lev_upper := by
    change (0 : ℝ) < 1 - 0
    norm_num
  lev_param := by
    change (0 : ℝ) < (0 + 1) - 0
    norm_num
  path _ := isCompactOperator_of_locallyCompactSpace_dom (0 : (PUnit.{1} × PUnit.{1}) →L[ℝ] (PUnit.{1} × PUnit.{1}))

/-- The operator at the building is the parameter and the operators `0 → 0` of the slices. -/
theorem near_lines : Near sE tE (zK ℝ) (prodOp (zK ℝ) (prodOp floor.op floor.op)) := near_of_eq fun _ => rfl

theorem par_floor : par floor.op = 0 := by
  have : Subsingleton (Coker floor.op) := Submodule.Quotient.subsingleton_iff.2 (Subsingleton.elim _ _)
  rw [par, finrank_zero_of_subsingleton, finrank_zero_of_subsingleton]

/-- **The orientation at the building is `-h`.** Let `o` be the orientation of the glued curve for which `N` takes `e₂ ⊕ e₁` to `o`, with the upper floor first. Then the orientation at the building is minus the parameter `h`, followed by the orientations of the slices. Such `o` and `w` exist. -/
theorem orient_lines : ∃ (o : Or (zK (ℝ × ℝ))) (p : Or pt) (w : Or (zK ℝ)), mapN.map (sumRay lineK lineK) = sumRay o p ∧ mapM.map w = sumRay (levelOr glued lineK o) p ∧
    glue near_lines w = sgn 1 (sumRay lineK (sumRay (levelOr floor lineK lineK) (levelOr floor lineK lineK))) := by
  obtain ⟨o₀⟩ : Nonempty (Or (zK (ℝ × ℝ))) := ⟨sumK lineK lineK⟩
  obtain ⟨p⟩ : Nonempty (Or pt) := ⟨unitOr isIso_ptOp⟩
  obtain ⟨o, ho⟩ : ∃ o : Or (zK (ℝ × ℝ)), mapN.map (sumRay lineK lineK) = sumRay o p := by
    rcases eq_or_eq_sgn (sumRay o₀ p) (mapN.map (sumRay lineK lineK)) with h | h
    · exact ⟨o₀, h⟩
    · exact ⟨sgn 1 o₀, h.trans (sumRay_sgn_left _ _ _).symm⟩
  obtain ⟨w, hw⟩ : ∃ w : Or (zK ℝ), mapM.map w = sumRay (levelOr glued lineK o) p := by
    rcases eq_or_eq_sgn (mapM.map lineK) (sumRay (levelOr glued lineK o) p) with h | h
    · exact ⟨lineK, h.symm⟩
    · exact ⟨sgn 1 lineK, (mapM.map_sgn _ _).trans h.symm⟩
  refine ⟨o, p, w, ho, hw, ?_⟩
  have h := isColumn_lines.orient_two_floors near_lines lineK (K := 0) (ho.trans (sgn_of_even Even.zero _).symm) hw
  rwa [par_floor] at h

end SFT.Orientation.Lines
