import SFT.Orientation.MatchGluing

/-!
# The relations of the gluing maps in other coordinates of the operator at the building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §6.5.

The gluing map at a building with two floors is constructed for the operator `T` in the coordinates of a chart. The orientation at a point of a polyfold belongs to an operator `T₀` on the reduced tangent space, and `(t, k)` takes `T₀` to `T` up to a compact operator. The relations of the gluing maps for `T` give those for `T₀`.

* `sliceGlue_trans`: the glued vectors of the slices do not change.
* **`IsFloorGluing.before`**: the relations for `(t s, t A)`. **`IsGluing.of_before`**: the relations for `(t s, k s_F, M ∘ (t, k))` give those for `(s, s_F, M)`; so a statement about all gluing maps `Q` of the floors which have the relations to `M` holds also in the other coordinates.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

section Before


variable {E₂ E₁ K F₂ F₁ V₂ V₁ N₂ N₁ X₂ X₁ L₂ L₁ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
variable {E F G H G₀ H₀ V' N' X' X L R R' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N']
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R] [NormedAddCommGroup R'] [NormedSpace ℝ R'] [CompleteSpace R']
variable {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {e₂ : (V₂ × (E₂ × K)) →L[ℝ] N₂} {e₁ : (V₁ × (E₁ × K)) →L[ℝ] N₁} {c₂ : ConstraintCut e₂ X₂} {c₁ : ConstraintCut e₁ X₁} {B₂ : V₂ →L[ℝ] F₂} {B₁ : V₁ →L[ℝ] F₁}
  {T : FredholmOp E F} {s : E ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : F ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))} {S : FredholmOp G H} {Φ : FredholmOp G₀ H₀} {e' : (V' × G) →L[ℝ] N'} {c' : ConstraintCut e' X'} {B' : V' →L[ℝ] H} {D : FredholmOp X H} {Df : FredholmOp R R'}
  {A₀ : ((E₁ × E₂) × K) ≃L[ℝ] (G × G₀)} {Γ₀ : (F₁ × F₂) ≃L[ℝ] (H × H₀)} {A : E ≃L[ℝ] (R × G₀)} {Γ : F ≃L[ℝ] (R' × H₀)} {Θ : X' ≃L[ℝ] X} {a : R ≃L[ℝ] L} {g : R' ≃L[ℝ] H} {δ : ((V₂ × V₁) × K) ≃L[ℝ] V'} {δN : (N₂ × N₁) ≃L[ℝ] N'} {lev : X →L[ℝ] ℝ} {v : X × G₀}

variable {s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂} {s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁} {d : ShiftSplit D ℝ L} {M : PathNear A Γ T (prodOp Df Φ)}
  {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] {T₀ : FredholmOp E' F'} {t : E' ≃L[ℝ] E} {k : F' ≃L[ℝ] F}

theorem apply_trans_symm (w : ℝ × (L₂ × L₁)) : (t.trans A) ((t.trans s).symm w) = A (s.symm w) := congrArg A (t.apply_symm_apply (s.symm w))

/-- The glued vectors of the slices do not depend on the coordinates of the operator at the building. -/
theorem sliceGlue_trans (y : L₂ × L₁) : sliceGlue d (t.trans s) (t.trans A) a y = sliceGlue d s A a y := by
  unfold sliceGlue
  rw [apply_trans_symm]

/-- **The relations of the gluing map in other coordinates.** -/
theorem IsFloorGluing.before (h : IsFloorGluing s₂ s₁ d s c' A Θ a δ lev v) (t : E' ≃L[ℝ] E) : IsFloorGluing s₂ s₁ d (t.trans s) c' (t.trans A) Θ a δ lev v where
  var_slice y := by rw [sliceGlue_trans]; exact h.var_slice y
  var_shift := h.var_shift
  var_upper := h.var_upper
  onto := h.onto
  lev_slice y := by rw [sliceGlue_trans]; exact h.lev_slice y
  lev_shift := h.lev_shift
  lev_upper := h.lev_upper
  lev_param := by rw [apply_trans_symm]; exact h.lev_param

/-- **The relations between `M` and `Q` in the first coordinates**, from those for `M` after `(t, k)`. -/
theorem IsGluing.of_before {m : Near t k T₀ T} {Q : PathNear A₀ Γ₀ (matchOp T₁ T₂) (prodOp S Φ)} (h : IsGluing s₂ s₁ d (t.trans s) (k.trans sF) c' (M.before m) Q Θ a g δ δN lev v) : IsGluing s₂ s₁ d s sF c' M Q Θ a g δ δN lev v where
  var_slice y := by rw [← sliceGlue_trans (t := t)]; exact h.var_slice y
  var_shift := h.var_shift
  var_upper := h.var_upper
  con := h.con
  onto := h.onto
  lev_slice y := by rw [← sliceGlue_trans (t := t)]; exact h.lev_slice y
  lev_shift := h.lev_shift
  lev_upper := h.lev_upper
  lev_param := by have := h.lev_param; rwa [apply_trans_symm] at this
  agree t₂ t₁ y h1 h2 h3 := by rw [← sliceGlue_trans (t := t)]; exact h.agree t₂ t₁ y h1 h2 h3
  target f := by
    have := h.target f
    have e : (k.trans Γ) ((k.trans sF).symm (PUnit.unit, f)) = Γ (sF.symm (PUnit.unit, f)) := congrArg Γ (k.apply_symm_apply _)
    rwa [e] at this
  path u := by
    refine (congrArg IsCompactOperator (funext fun y => ?_)).mp (h.path u)
    have e1 : ((M.before m).path u).1 ((t.trans s).symm (0, y)) = k.symm ((M.path u).1 (t (t.symm (s.symm (0, y))))) := rfl
    have e2 : (k.trans sF) (k.symm ((M.path u).1 (s.symm (0, y)))) = sF ((M.path u).1 (s.symm (0, y))) := congrArg sF (k.apply_symm_apply _)
    rw [e1, t.apply_symm_apply, e2]

end Before

end SFT.Orientation
