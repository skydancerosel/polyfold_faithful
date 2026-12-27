import SFT.Orientation.JoinedFloors
import SFT.Orientation.ComplexSum

/-!
# Gluing of complex orientations

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (math/0010059), §1.8.

If the operators of the two floors, the space of the constants at the interface and the gluing map are complex linear, the complex orientations are glued to the complex orientation, without a sign.

* `unitOr_eq_cxOr`: the orientation `1 ⊗ 1*` of a complex linear isomorphism is the complex one.
* **`stackMatchOr_cxOr`**: the matched operator, the upper floor first.
* **`glue_match_cxOr`**: the gluing of the matched operator; this is the hypothesis on `Q` in `orient_joined` with the sign `1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm

noncomputable section

namespace SFT.Orientation

section Unit

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {JE : E →L[ℝ] E} {JF : F →L[ℝ] F}

/-- **`1 ⊗ 1*` is the complex orientation** of a complex linear isomorphism. -/
theorem unitOr_eq_cxOr {T : FredholmOp E F} (h : IsIso T) (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (hT : ∀ v, T.1 (JE v) = JF (T.1 v)) : unitOr h = cxOr hJE hJF hT := by
  have : FiniteDimensional ℝ (LinearMap.ker (T.1 : E →ₗ[ℝ] F)) := T.2.finite_ker
  have : FiniteDimensional ℝ (F ⧸ LinearMap.range (T.1 : E →ₗ[ℝ] F)) := T.2.finite_coker
  have e1 : IsEmpty (Fin (0 * 2)) := inferInstanceAs (IsEmpty (Fin 0))
  have b1 : GWMemoir.P1orcBasis (GWMemoir.p1orcKerJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F)) (T.1 : E →ₗ[ℝ] F) hT) (Fin.elim0 : Fin 0 → LinearMap.ker (T.1 : E →ₗ[ℝ] F)) := ⟨linearIndependent_empty_type, h.ker⟩
  have b2 : GWMemoir.P1orcBasis (GWMemoir.p1orcCokJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F)) (T.1 : E →ₗ[ℝ] F) hT) (Fin.elim0 : Fin 0 → F ⧸ LinearMap.range (T.1 : E →ₗ[ℝ] F)) := ⟨linearIndependent_empty_type, h.coker⟩
  refine Eq.trans ?_ (show cxOr hJE hJF hT = _ from GWMemoir.p1ordDet_eq hJE hJF T.1 hT b1 b2).symm
  exact ray_congr (vec_congr (T := T) (funext fun i => i.elim0) (funext fun i => i.elim0) _ _ _ _) _ _

end Unit

variable {X₂ X₁ K Y₂ Y₁ G H G₀ H₀ : Type*} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
  [CompleteSpace Y₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀]
  [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]
variable {J₂ : X₂ →L[ℝ] X₂} {J₁ : X₁ →L[ℝ] X₁} {JK : K →L[ℝ] K} {I₂ : Y₂ →L[ℝ] Y₂} {I₁ : Y₁ →L[ℝ] Y₁} {JG : G →L[ℝ] G} {JH : H →L[ℝ] H} {JG₀ : G₀ →L[ℝ] G₀} {JH₀ : H₀ →L[ℝ] H₀} {T₂ : FredholmOp (X₂ × K) Y₂} {T₁ : FredholmOp (X₁ × K) Y₁} {S : FredholmOp G H} {Φ : FredholmOp G₀ H₀}

/-- The matched operator is complex linear. -/
theorem matchOp_J (hT₂ : ∀ v, T₂.1 (J₂.prodMap JK v) = I₂ (T₂.1 v)) (hT₁ : ∀ v, T₁.1 (J₁.prodMap JK v) = I₁ (T₁.1 v)) (v : (X₁ × X₂) × K) : (matchOp T₁ T₂).1 ((J₁.prodMap J₂).prodMap JK v) = I₁.prodMap I₂ ((matchOp T₁ T₂).1 v) :=
  Prod.ext (hT₁ (v.1.1, v.2)) (hT₂ (v.1.2, v.2))

/-- **The complex orientations of the two floors** give the complex orientation of the matched operator. -/
theorem stackMatchOr_cxOr (s₂ : ∀ v, J₂ (J₂ v) = -v) (s₁ : ∀ v, J₁ (J₁ v) = -v) (sK : ∀ v, JK (JK v) = -v) (t₂ : ∀ v, I₂ (I₂ v) = -v) (t₁ : ∀ v, I₁ (I₁ v) = -v) (hT₂ : ∀ v, T₂.1 (J₂.prodMap JK v) = I₂ (T₂.1 v)) (hT₁ : ∀ v, T₁.1 (J₁.prodMap JK v) = I₁ (T₁.1 v)) :
    stackMatchOr (vcx sK) (cxOr (prodJ_sq' s₂ sK) t₂ hT₂) (cxOr (prodJ_sq' s₁ sK) t₁ hT₁) = cxOr (prodJ_sq' (prodJ_sq' s₁ s₂) sK) (prodJ_sq' t₁ t₂) (matchOp_J hT₂ hT₁) := by
  refine sumRay_right_cancel (r := vcx sK) ?_
  rw [stackMatchOr_spec _ _ _ 0, sumRay_cxOr, vcx, sumRay_cxOr]
  refine glue_complex _ _ _ _ _ _ _ (fun v => ?_) fun v => rfl
  rw [stackDiffE_apply, stackDiffE_apply]
  refine Prod.ext (map_sub JK _ _).symm (Prod.ext rfl ?_)
  change JK v.2.2 + (0 : ℝ) • (JK v.1.2 - JK v.2.2) = JK (v.2.2 + (0 : ℝ) • (v.1.2 - v.2.2))
  rw [zero_smul, zero_smul, add_zero, add_zero]

/-- **Complex linear gluing of the matched operator.** -/
theorem glue_match_cxOr {A₀ : ((X₁ × X₂) × K) ≃L[ℝ] (G × G₀)} {Γ₀ : (Y₁ × Y₂) ≃L[ℝ] (H × H₀)} (n : Near A₀ Γ₀ (matchOp T₁ T₂) (prodOp S Φ)) (h₀ : IsIso Φ) (s₂ : ∀ v, J₂ (J₂ v) = -v) (s₁ : ∀ v, J₁ (J₁ v) = -v) (sK : ∀ v, JK (JK v) = -v) (t₂ : ∀ v, I₂ (I₂ v) = -v)
    (t₁ : ∀ v, I₁ (I₁ v) = -v) (sG : ∀ v, JG (JG v) = -v) (sH : ∀ v, JH (JH v) = -v) (sG₀ : ∀ v, JG₀ (JG₀ v) = -v) (sH₀ : ∀ v, JH₀ (JH₀ v) = -v) (hT₂ : ∀ v, T₂.1 (J₂.prodMap JK v) = I₂ (T₂.1 v)) (hT₁ : ∀ v, T₁.1 (J₁.prodMap JK v) = I₁ (T₁.1 v))
    (hS : ∀ v, S.1 (JG v) = JH (S.1 v)) (hΦ : ∀ v, Φ.1 (JG₀ v) = JH₀ (Φ.1 v)) (hA : ∀ v, A₀ ((J₁.prodMap J₂).prodMap JK v) = JG.prodMap JG₀ (A₀ v)) (hΓ : ∀ v, Γ₀ (I₁.prodMap I₂ v) = JH.prodMap JH₀ (Γ₀ v)) :
    glue n (stackMatchOr (vcx sK) (cxOr (prodJ_sq' s₂ sK) t₂ hT₂) (cxOr (prodJ_sq' s₁ sK) t₁ hT₁)) = sumRay (cxOr sG sH hS) (unitOr h₀) := by
  rw [stackMatchOr_cxOr s₂ s₁ sK t₂ t₁ hT₂ hT₁, unitOr_eq_cxOr h₀ sG₀ sH₀ hΦ, sumRay_cxOr]
  exact glue_complex n _ _ _ _ _ _ hA hΓ

end SFT.Orientation
