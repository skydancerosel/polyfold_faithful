import SFT.Hamiltonian.FaceCoordinates
import SFT.Orientation.FaceProduct

/-!
# The coordinates of the floors at a face, from the relations on the floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4.

The coordinates `faceE`, `faceF` at a building with two floors are made from the splitting into the parameter of the gluing and the two floors, and from the coordinates of each floor as its curves and its trivial cylinders. The coordinates of a floor are known by relations: the first coordinate of `x` is related to `x`.

* `exists_pos_factor`: two functionals which are positive at one vector, one of them zero on the kernel of the other, agree up to a positive factor.
* **`BlockData.exists_isFloorCoord`**: `IsFloorCoord` follows, with a positive factor, if the parts of the variations and the restrictions of the forms satisfy these relations, the relations determine the first coordinate, and the values over the trivial cylinders are those of the operators of the floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Function Module Topology


noncomputable section

namespace SFT

open SFT.Orientation Polyfold

/-- **Functionals with one kernel.** -/
theorem exists_pos_factor {T : Type*} [AddCommGroup T] [Module ℝ T] {ρ l : T →ₗ[ℝ] ℝ} (h : ∀ t, ρ t = 0 → l t = 0) {t₀ : T} (h1 : 0 < ρ t₀) (h2 : 0 < l t₀) : ∃ r : ℝ, 0 < r ∧ ∀ t, ρ t = r * l t := by
  refine ⟨ρ t₀ / l t₀, div_pos h1 h2, fun t => ?_⟩
  have h3 := h (t - (ρ t / ρ t₀) • t₀) (by rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h1.ne', sub_self])
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h3
  rw [h3]
  field_simp

section Floors

variable {V T K Z : Type*} {B : Type} [Fintype B] {X W : B → Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
  [∀ b, NormedAddCommGroup (X b)] [∀ b, NormedSpace ℝ (X b)] [∀ b, CompleteSpace (X b)] [∀ b, NormedAddCommGroup (W b)] [∀ b, NormedSpace ℝ (W b)] [∀ b, CompleteSpace (W b)] [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [T1Space Z]
  {EE FF L₂ L₁ F₂ F₁ C D C' D' : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE] [NormedAddCommGroup FF] [NormedSpace ℝ FF] [CompleteSpace FF] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D] [NormedAddCommGroup C'] [NormedSpace ℝ C'] [CompleteSpace C'] [NormedAddCommGroup D'] [NormedSpace ℝ D'] [CompleteSpace D']

set_option maxHeartbeats 1600000 in
-- many spaces with their instances
/-- **The coordinates of the floors at a face.** `t`, `k` are the coordinates of the vectors and forms at the building, `s`, `sF` the splitting into the parameter and the floors, `Au`, `Gu`, `Av`, `Gv` the coordinates of the floors as curves and trivial cylinders. `R₂`, `R₁`, `Q₂`, `Q₁` are the relations which the first coordinates of the floors satisfy (`hAu`–`hGv`), and which determine them (`uAu`–`uGv`).
The conditions on the variations are: they do not change the parameter (`h0`), their parts (`pu`, `pv`) and the restrictions of the forms (`qu`, `qv`) satisfy the relations; for variations which are constant on the pieces the values of `S` over the cylinders are those of the operators of the floors (`hop`). The vector `t₀` fixes the sign. -/
theorem BlockData.exists_isFloorCoord (𝔅 : BlockData V T K (∀ b, X b) (∀ b, W b) Z) (u v : B) (t : T ≃L[ℝ] EE) (k : K ≃L[ℝ] FF) (s : EE ≃L[ℝ] (ℝ × (L₂ × L₁))) (sF : FF ≃L[ℝ] (PUnit.{1} × (F₂ × F₁)))
    (Au : L₂ ≃L[ℝ] (X u × C)) (Gu : F₂ ≃L[ℝ] (W u × D)) (Av : L₁ ≃L[ℝ] (X v × C')) (Gv : F₁ ≃L[ℝ] (W v × D')) (Cu : FredholmOp C D) (Cv : FredholmOp C' D') (S : T →L[ℝ] K)
    {R₂ : L₂ → X u → Prop} {R₁ : L₁ → X v → Prop} {Q₂ : F₂ → W u → Prop} {Q₁ : F₁ → W v → Prop}
    (hAu : ∀ x, R₂ x (Au x).1) (hAv : ∀ x, R₁ x (Av x).1) (hGu : ∀ f, Q₂ f (Gu f).1) (hGv : ∀ f, Q₁ f (Gv f).1)
    (uAu : ∀ x z z', R₂ x z → R₂ x z' → z = z') (uAv : ∀ x z z', R₁ x z → R₁ x z' → z = z') (uGu : ∀ f g g', Q₂ f g → Q₂ f g' → g = g') (uGv : ∀ f g g', Q₁ f g → Q₁ f g' → g = g')
    (h0 : ∀ w, (s (t (𝔅.D w))).1 = 0) (pu : ∀ w, R₂ (s (t (𝔅.D w))).2.1 (𝔅.Dp w u)) (pv : ∀ w, R₁ (s (t (𝔅.D w))).2.2 (𝔅.Dp w v)) (qu : ∀ f, Q₂ (sF (k f)).2.1 (𝔅.np f u)) (qv : ∀ f, Q₁ (sF (k f)).2.2 (𝔅.np f v))
    (hop : ∀ w, 𝔅.Dp w = 0 → (Gu (sF (k (S (𝔅.D w)))).2.1).2 = Cu.1 (Au (s (t (𝔅.D w))).2.1).2 ∧ (Gv (sF (k (S (𝔅.D w)))).2.2).2 = Cv.1 (Av (s (t (𝔅.D w))).2.2).2)
    {t₀ : T} (h1 : 0 < 𝔅.ρ t₀) (h2 : 0 < (s (t t₀)).1) :
    ∃ r : ℝ, 0 < r ∧ BlockData.IsFloorCoord (X := X) (W := W) (C := C × C') (D := D × D') 𝔅 u v (faceE (E₀ := X u) (E₀' := X v) (t.trans s) Au Av) (faceF (F₀ := W u) (F₀' := W v) (k.trans sF) Gu Gv) S (Orientation.prodOp Cu Cv).1 r := by
  obtain ⟨r, hr, h3⟩ := exists_pos_factor (ρ := (𝔅.ρ : T →ₗ[ℝ] ℝ)) (l := ((ContinuousLinearMap.fst ℝ ℝ (L₂ × L₁) ∘L (s : EE →L[ℝ] ℝ × (L₂ × L₁)) ∘L (t : T →L[ℝ] EE) : T →L[ℝ] ℝ) : T →ₗ[ℝ] ℝ)) (fun x hx => by
    obtain ⟨w, rfl⟩ := (𝔅.range_D x).1 hx
    exact h0 w) h1 h2
  exact ⟨r, hr, ⟨h3, fun w => Prod.ext (uAu _ _ _ (hAu _) (pu w)) (uAv _ _ _ (hAv _) (pv w)), fun f => Prod.ext (uGu _ _ _ (hGu _) (qu f)) (uGv _ _ _ (hGv _) (qv f)), fun w hw => Prod.ext (hop w hw).1 (hop w hw).2⟩⟩

end Floors

end SFT
