import SFT.Orientation.ChainExample
import SFT.Orientation.FaceReference

/-!
# An example with all data at a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (math/0010059), §1.8.

The two chains of `ChainExample` with the spaces over further cylinders equal to `0`: all hypotheses of `IsFaceGluing` hold together, so `IsFaceGluing.glue_eq` applies.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm

noncomputable section

namespace SFT.Orientation.Chain

/-- `X ≅ X × 0`. -/
def addZero (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : X ≃L[ℝ] (X × PUnit.{1}) := ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.inl ℝ X PUnit.{1}) (ContinuousLinearMap.fst ℝ X PUnit.{1}) (fun _ => rfl) fun _ => rfl

theorem isIso_zero : IsIso (zK PUnit.{1}) := ⟨fun _ _ _ => rfl, fun y => ⟨y, rfl⟩⟩

theorem near_addZero {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (R : FredholmOp X Y) : Near (addZero X) (addZero Y) R (prodOp R (zK PUnit.{1})) := near_of_eq fun _ => rfl

/-- The coordinates of the building. -/
def coordE : (ℝ × (Slice × Slice)) ≃L[ℝ] (ℝ × ((Slice × Slice) × (PUnit.{1} × PUnit.{1}))) := faceE (ContinuousLinearEquiv.refl ℝ (ℝ × (Slice × Slice))) (addZero Slice) (addZero Slice)

/-- The coordinates of the values. -/
def coordF : (PUnit.{1} × ((ℂ × ℂ) × (ℂ × ℂ))) ≃L[ℝ] (((ℂ × ℂ) × (ℂ × ℂ)) × (PUnit.{1} × PUnit.{1})) := faceF (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × ((ℂ × ℂ) × (ℂ × ℂ)))) (addZero (ℂ × ℂ)) (addZero (ℂ × ℂ))

/-- **All data at a face hold together** in the model, with `j` even: there is an orientation `w` at the building which is related to orientations of the two floors, and `IsFaceGluing.glue_eq` gives `w = h ∧ (o_u ⊕ o_v)`. -/
theorem exists_isFaceGluing : ∃ (w : Or T) (ou : Or s₂.op) (ov : Or s₁.op), IsFaceGluing (E₀ := Slice) (F₀ := ℂ × ℂ) (E₀' := Slice) (F₀' := ℂ × ℂ) (C₁ := PUnit.{1} × PUnit.{1}) (D₁ := PUnit.{1} × PUnit.{1}) (Tc := prodOp (zK PUnit.{1}) (zK PUnit.{1})) coordE coordF w ou ov (1 + par s₂.op + 0 + (0 + 0)) := by
  have hV : Even (finrank ℝ ℂ) := by rw [Complex.finrank_real_complex]; decide
  obtain ⟨w, hw⟩ := exists_w lineK (glue near_Θ (constrOr cut' B' (conjOr (ContinuousLinearEquiv.refl ℝ (((ℂ × ℂ) × (ℂ × ℂ)) × ℂ)) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (sumK (sumK (vcx J₂_sq) (vcx J₂_sq)) (vcx J_sq)))
    (conjOr (ContinuousLinearEquiv.refl ℝ (ℂ × ℂ)) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (sumK (vcx J_sq) (vcx J_sq))) (cxOr J₂_sq (prodJ_sq' J_sq J₂_sq) S_J)))
  have key := isGluing_chain.exists_isFaceGluing near_n isIso_Φ finrank_C hV map_Q near_Θ rfl hw (near_id _) (glue_refl _ _) (near_addZero s₂.op) (near_addZero s₁.op) isIso_zero isIso_zero
  exact ⟨w, key⟩

/-- In the model the exponent is even. -/
theorem even_exponent : Even (1 + par s₂.op + 0 + (0 + 0)) := by rw [par_s₂]; decide

end SFT.Orientation.Chain
