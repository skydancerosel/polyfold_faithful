import SFT.Orientation.VariationsRemove
import SFT.Orientation.VariationsSum
import SFT.Orientation.MatchGluing
import SFT.Orientation.FloorSurfForm

/-!
# The variations and the constants of two floors in the chart at the glued building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The variation at the glued building depends only on the variations of the floors and on the differences of the constants at the interface; the constants at the free ends are those of the floors, up to a linear function `τ` of the variation, which comes from the removal of points.

* `shearC`, `conjOr_shearC`: `(v, e) ↦ (v, e + τ v)` keeps the orientations.
* `glueDelta c σ τ`: the isomorphism `(((v₂, e₂), (v₁, e₁)), x) ↦ (c (v₂, v₁, D x), σ (e₂, e₁) + τ (c (v₂, v₁, D x)))` with `D x = (R_z / T_z, ϑ_z / k_z)`; **`conjOr_glueDelta`**: with complex linear `c` and `σ` it takes the complex orientations to the complex orientation.
* `floorGlueFam`: the glued elements of the slices, of the common shift and of the shift of the upper floor as one linear map on the elements of the two floors; **`isFloorGluing_of_floorGlueFam`**: one formula for `floorGlueFam` gives the relations of the variations in `IsFloorGluing`.
* **`IsRelated.exists_glueDelta`**: this formula for a family of glued elements which satisfies the constraints at all points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module Polyfold Topology Filter Set

noncomputable section

namespace SFT.Orientation

/-! ## 1. The isomorphism -/

section Linear

variable {V₁ V₂ V' C₁ C₂ C' : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [CompleteSpace V₂]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V'] [NormedAddCommGroup C₁] [NormedSpace ℝ C₁] [FiniteDimensional ℝ C₁] [CompleteSpace C₁]
  [NormedAddCommGroup C₂] [NormedSpace ℝ C₂] [FiniteDimensional ℝ C₂] [CompleteSpace C₂] [NormedAddCommGroup C'] [NormedSpace ℝ C'] [FiniteDimensional ℝ C'] [CompleteSpace C']
  {J₁ : V₁ →L[ℝ] V₁} {J₂ : V₂ →L[ℝ] V₂} {J' : V' →L[ℝ] V'} {I₁ : C₁ →L[ℝ] C₁} {I₂ : C₂ →L[ℝ] C₂} {I' : C' →L[ℝ] C'} {ι : Type} [Fintype ι]
  {T k : ι → ℝ} (hT : ∀ z, 0 < T z) (hk : ∀ z, 0 < k z)

/-- `(v, e) ↦ (v, e + τ v)`. -/
def shearC (τ : V' →L[ℝ] C') : (V' × C') ≃L[ℝ] (V' × C') :=
  ContinuousLinearEquiv.equivOfInverse ((ContinuousLinearMap.fst ℝ V' C').prod (.snd ℝ V' C' + τ ∘L .fst ℝ V' C')) ((ContinuousLinearMap.fst ℝ V' C').prod (.snd ℝ V' C' - τ ∘L .fst ℝ V' C'))
    (fun v => Prod.ext rfl (add_sub_cancel_right v.2 (τ v.1))) fun v => Prod.ext rfl (sub_add_cancel v.2 (τ v.1))

theorem shearC_apply (τ : V' →L[ℝ] C') (v : V' × C') : shearC τ v = (v.1, v.2 + τ v.1) := rfl

/-- **The shear keeps the orientations.** -/
theorem conjOr_shearC (τ : V' →L[ℝ] C') (κ : Or (zK (V' × C'))) : conjOr (shearC τ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) κ = κ := by
  have h := conjOr_of_path (fun t => shearC ((t : ℝ) • τ)) (continuous_clm_of_apply fun v => by
    change Continuous fun t : unitInterval => (v.1, v.2 + (t : ℝ) • τ v.1)
    fun_prop) (fun v => by
      rw [shearC_apply]; refine Prod.ext rfl ?_
      change v.2 + (0 : ℝ) • τ v.1 = v.2; rw [zero_smul, add_zero]) κ
  refine (conjOr_congr (fun v => ?_) (fun _ => rfl) _ _ _).trans h
  rw [shearC_apply, shearC_apply]; refine Prod.ext rfl ?_
  change v.2 + τ v.1 = v.2 + (1 : ℝ) • τ v.1; rw [one_smul]

/-- The isomorphism from the variations and constants of two floors and the differences at the interface to the variations and constants of the glued surface, without the correction `τ`. -/
def glueDelta₀ (c : ((V₁ × V₂) × (ι → ℝ × ℝ)) ≃L[ℝ] V') (σ : (C₁ × C₂) ≃L[ℝ] C') : (((V₁ × C₁) × (V₂ × C₂)) × (ι → ℝ × ℝ)) ≃L[ℝ] (V' × C') :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w => (c ((w.1.1.1, w.1.2.1), neckScale T k hT hk w.2), σ (w.1.1.2, w.1.2.2))
      invFun := fun w => ((((c.symm w.1).1.1, (σ.symm w.2).1), ((c.symm w.1).1.2, (σ.symm w.2).2)), (neckScale T k hT hk).symm (c.symm w.1).2)
      map_add' := fun v w => by
        have e1 : ((((v + w).1.1.1, (v + w).1.2.1), neckScale T k hT hk (v + w).2) : (V₁ × V₂) × (ι → ℝ × ℝ)) = ((v.1.1.1, v.1.2.1), neckScale T k hT hk v.2) + ((w.1.1.1, w.1.2.1), neckScale T k hT hk w.2) := Prod.ext rfl (map_add (neckScale T k hT hk) v.2 w.2)
        have e2 : (((v + w).1.1.2, (v + w).1.2.2) : C₁ × C₂) = (v.1.1.2, v.1.2.2) + (w.1.1.2, w.1.2.2) := rfl
        rw [e1, e2, map_add, map_add]; rfl
      map_smul' := fun r w => by
        have e1 : ((((r • w).1.1.1, (r • w).1.2.1), neckScale T k hT hk (r • w).2) : (V₁ × V₂) × (ι → ℝ × ℝ)) = r • ((w.1.1.1, w.1.2.1), neckScale T k hT hk w.2) := Prod.ext rfl (map_smul (neckScale T k hT hk) r w.2)
        have e2 : (((r • w).1.1.2, (r • w).1.2.2) : C₁ × C₂) = r • (w.1.1.2, w.1.2.2) := rfl
        rw [e1, e2, map_smul, map_smul]; rfl
      left_inv := fun w => by
        change ((((c.symm (c ((w.1.1.1, w.1.2.1), neckScale T k hT hk w.2))).1.1, (σ.symm (σ (w.1.1.2, w.1.2.2))).1), ((c.symm (c ((w.1.1.1, w.1.2.1), neckScale T k hT hk w.2))).1.2, (σ.symm (σ (w.1.1.2, w.1.2.2))).2)), (neckScale T k hT hk).symm (c.symm (c ((w.1.1.1, w.1.2.1), neckScale T k hT hk w.2))).2) = w
        rw [c.symm_apply_apply, σ.symm_apply_apply, (neckScale T k hT hk).symm_apply_apply]
      right_inv := fun w => by
        change (c ((c.symm w.1).1, neckScale T k hT hk ((neckScale T k hT hk).symm (c.symm w.1).2)), σ (σ.symm w.2)) = w
        rw [(neckScale T k hT hk).apply_symm_apply, σ.apply_symm_apply]
        exact Prod.ext (c.apply_symm_apply w.1) rfl }

/-- **The isomorphism `δ` of the gluing of two floors.** -/
def glueDelta (c : ((V₁ × V₂) × (ι → ℝ × ℝ)) ≃L[ℝ] V') (σ : (C₁ × C₂) ≃L[ℝ] C') (τ : V' →L[ℝ] C') : (((V₁ × C₁) × (V₂ × C₂)) × (ι → ℝ × ℝ)) ≃L[ℝ] (V' × C') := (glueDelta₀ hT hk c σ).trans (shearC τ)

theorem glueDelta_apply (c : ((V₁ × V₂) × (ι → ℝ × ℝ)) ≃L[ℝ] V') (σ : (C₁ × C₂) ≃L[ℝ] C') (τ : V' →L[ℝ] C') (w : ((V₁ × C₁) × (V₂ × C₂)) × (ι → ℝ × ℝ)) :
    glueDelta hT hk c σ τ w = (c ((w.1.1.1, w.1.2.1), neckScale T k hT hk w.2), σ (w.1.1.2, w.1.2.2) + τ (c ((w.1.1.1, w.1.2.1), neckScale T k hT hk w.2))) := rfl

/-- **`δ` takes the sum of the complex orientations to the complex orientation.** -/
theorem conjOr_glueDelta (h₁ : ∀ v, J₁ (J₁ v) = -v) (h₂ : ∀ v, J₂ (J₂ v) = -v) (h' : ∀ v, J' (J' v) = -v) (i₁ : ∀ v, I₁ (I₁ v) = -v) (i₂ : ∀ v, I₂ (I₂ v) = -v) (i' : ∀ v, I' (I' v) = -v)
    (c : ((V₁ × V₂) × (ι → ℝ × ℝ)) ≃L[ℝ] V') (hc : ∀ v w x, c ((J₁ v, J₂ w), rotK ι x) = J' (c ((v, w), x))) (σ : (C₁ × C₂) ≃L[ℝ] C') (hσ : ∀ v w, σ (I₁ v, I₂ w) = I' (σ (v, w))) (τ : V' →L[ℝ] C') :
    conjOr (glueDelta hT hk c σ τ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (sumK (sumK (sumK (vcx h₁) (vcx i₁)) (sumK (vcx h₂) (vcx i₂))) (vcx (rotK_sq ι))) = sumK (vcx h') (vcx i') := by
  have e1 := conjOr_floors hT hk h₁ h₂ h' i₁ i₂ i' c hc σ hσ (glueDelta₀ hT hk c σ) fun _ _ _ _ _ => rfl
  rw [← conjOr_conjOr_congr (zK_equiv (glueDelta₀ hT hk c σ)) (zK_equiv (shearC τ)) (zK_equiv (glueDelta hT hk c σ τ)) (fun _ => rfl) (fun _ => rfl), e1, conjOr_shearC]

end Linear

/-! ## 2. The glued elements as one linear family -/

section Family

variable {E₂ E₁ K F₂ F₁ V₂ V₁ N₂ N₁ X₂ X₁ L₂ L₁ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
variable {E G H G₀ V' N' X' X L R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N']
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]
variable {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {e₂ : (V₂ × (E₂ × K)) →L[ℝ] N₂} {e₁ : (V₁ × (E₁ × K)) →L[ℝ] N₁} {c₂ : ConstraintCut e₂ X₂} {c₁ : ConstraintCut e₁ X₁} {B₂ : V₂ →L[ℝ] F₂} {B₁ : V₁ →L[ℝ] F₁}
  {e' : (V' × G) →L[ℝ] N'} {c' : ConstraintCut e' X'} {D : FredholmOp X H} {δ : ((V₂ × V₁) × K) ≃L[ℝ] V'} {lev : X →L[ℝ] ℝ}

theorem sliceGlue_fst_add (d : ShiftSplit D ℝ L) (s : E ≃L[ℝ] (ℝ × (L₂ × L₁))) (A : E ≃L[ℝ] (R × G₀)) (a : R ≃L[ℝ] L) (y z : L₂ × L₁) : (sliceGlue d s A a (y + z)).1 = (sliceGlue d s A a y).1 + (sliceGlue d s A a z).1 := by
  have h1 : ((0 : ℝ), y + z) = (0, y) + (0, z) := Prod.ext (add_zero _).symm rfl
  change d.incl (a (A (s.symm (0, y + z))).1) = d.incl (a (A (s.symm (0, y))).1) + d.incl (a (A (s.symm (0, z))).1)
  rw [h1, map_add, map_add, Prod.fst_add, map_add, map_add]

theorem sliceGlue_fst_smul (d : ShiftSplit D ℝ L) (s : E ≃L[ℝ] (ℝ × (L₂ × L₁))) (A : E ≃L[ℝ] (R × G₀)) (a : R ≃L[ℝ] L) (r : ℝ) (y : L₂ × L₁) : (sliceGlue d s A a (r • y)).1 = r • (sliceGlue d s A a y).1 := by
  have h1 : ((0 : ℝ), r • y) = r • (0, y) := Prod.ext (smul_zero _).symm rfl
  change d.incl (a (A (s.symm (0, r • y))).1) = r • d.incl (a (A (s.symm (0, y))).1)
  rw [h1, map_smul, map_smul, Prod.smul_fst, map_smul, map_smul]

/-- **The glued elements**: `(t₂ + y₂, t₁ + y₁) ↦ glue (y₂, y₁) + t₁ · (common shift) + (t₂ - t₁) · v`, where `t_i` are the shifts of the floors, `y_i` the elements of the slices and `v` the glued shift of the upper floor. -/
def floorGlueFam (s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂) (s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁) (d : ShiftSplit D ℝ L) (s : E ≃L[ℝ] (ℝ × (L₂ × L₁))) (A : E ≃L[ℝ] (R × G₀)) (a : R ≃L[ℝ] L) (v : X) : (X₂ × X₁) →ₗ[ℝ] X where
  toFun := fun x => (sliceGlue d s A a ((s₂.toE x.1).2, (s₁.toE x.2).2)).1 + (s₁.toE x.2).1 • d.shift 1 + ((s₂.toE x.1).1 - (s₁.toE x.2).1) • v
  map_add' := fun x y => by
    have e2 : s₂.toE (x + y).1 = s₂.toE x.1 + s₂.toE y.1 := map_add _ _ _
    have e1 : s₁.toE (x + y).2 = s₁.toE x.2 + s₁.toE y.2 := map_add _ _ _
    have h1 := sliceGlue_fst_add d s A a ((s₂.toE x.1).2, (s₁.toE x.2).2) ((s₂.toE y.1).2, (s₁.toE y.2).2)
    rw [e2, e1, show (((s₂.toE x.1 + s₂.toE y.1).2, (s₁.toE x.2 + s₁.toE y.2).2) : L₂ × L₁) = ((s₂.toE x.1).2, (s₁.toE x.2).2) + ((s₂.toE y.1).2, (s₁.toE y.2).2) from rfl, h1, Prod.fst_add, Prod.fst_add]
    module
  map_smul' := fun r x => by
    have e2 : s₂.toE (r • x).1 = r • s₂.toE x.1 := map_smul _ _ _
    have e1 : s₁.toE (r • x).2 = r • s₁.toE x.2 := map_smul _ _ _
    have h1 := sliceGlue_fst_smul d s A a r ((s₂.toE x.1).2, (s₁.toE x.2).2)
    rw [e2, e1, show (((r • s₂.toE x.1).2, (r • s₁.toE x.2).2) : L₂ × L₁) = r • ((s₂.toE x.1).2, (s₁.toE x.2).2) from rfl, h1, Prod.smul_fst, Prod.smul_fst, RingHom.id_apply, smul_eq_mul, smul_eq_mul]
    module

variable {s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂} {s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁} {d : ShiftSplit D ℝ L} {s : E ≃L[ℝ] (ℝ × (L₂ × L₁))} {A : E ≃L[ℝ] (R × G₀)} {Θ : X' ≃L[ℝ] X} {a : R ≃L[ℝ] L} {v : X × G₀}

theorem floorGlueFam_apply (v : X) (x : X₂ × X₁) : floorGlueFam s₂ s₁ d s A a v x = (sliceGlue d s A a ((s₂.toE x.1).2, (s₁.toE x.2).2)).1 + (s₁.toE x.2).1 • d.shift 1 + ((s₂.toE x.1).1 - (s₁.toE x.2).1) • v := rfl

theorem sliceGlue_zero : (sliceGlue d s A a (0 : L₂ × L₁)).1 = 0 := by
  unfold sliceGlue
  rw [show ((0 : ℝ), (0 : L₂ × L₁)) = 0 from rfl, map_zero, map_zero, Prod.fst_zero, map_zero, map_zero]

theorem floorGlueFam_slice (v : X) (y : L₂ × L₁) : floorGlueFam s₂ s₁ d s A a v (s₂.incl y.1, s₁.incl y.2) = (sliceGlue d s A a y).1 := by
  have h2 : s₂.toE (s₂.incl y.1) = (0, y.1) := s₂.toE.apply_symm_apply _
  have h1 : s₁.toE (s₁.incl y.2) = (0, y.2) := s₁.toE.apply_symm_apply _
  rw [floorGlueFam_apply, h2, h1, zero_smul, sub_self, zero_smul, add_zero, add_zero]

theorem floorGlueFam_shift (v : X) : floorGlueFam s₂ s₁ d s A a v (s₂.shift 1, s₁.shift 1) = d.shift 1 := by
  have h2 : s₂.toE (s₂.shift 1) = (1, 0) := s₂.toE.apply_symm_apply _
  have h1 : s₁.toE (s₁.shift 1) = (1, 0) := s₁.toE.apply_symm_apply _
  rw [floorGlueFam_apply, h2, h1, one_smul, sub_self, zero_smul, add_zero]
  exact (congrArg (· + d.shift 1) sliceGlue_zero).trans (zero_add _)

theorem floorGlueFam_upper (v : X) : floorGlueFam s₂ s₁ d s A a v (s₂.shift 1, 0) = v := by
  have h2 : s₂.toE (s₂.shift 1) = (1, 0) := s₂.toE.apply_symm_apply _
  rw [floorGlueFam_apply, h2, map_zero, Prod.fst_zero, zero_smul, sub_zero, one_smul, add_zero]
  exact (congrArg (· + v) sliceGlue_zero).trans (zero_add _)

/-- **One formula for the glued elements gives all relations of the variations** in `IsFloorGluing`. -/
theorem isFloorGluing_of_floorGlueFam (h : ∀ x, (c'.incl (Θ.symm (floorGlueFam s₂ s₁ d s A a v.1 x))).1 = δ (((c₂.incl x.1).1, (c₁.incl x.2).1), (c₂.incl x.1).2.2 - (c₁.incl x.2).2.2))
    (onto : ∀ (n₂ : N₂) (n₁ : N₁), ∃ m : (E₁ × E₂) × K, e₂ (0, (m.1.2, m.2)) = n₂ ∧ e₁ (0, (m.1.1, m.2)) = n₁) (h1 : ∀ y : L₂ × L₁, lev (sliceGlue d s A a y).1 = 0) (h2 : lev (d.shift 1) = 0) (h3 : 0 < lev v.1) (h4 : 0 < lev (d.incl (a (A (s.symm (1, 0))).1))) :
    IsFloorGluing s₂ s₁ d s c' A Θ a δ lev v where
  var_slice := fun y => by rw [← floorGlueFam_slice (s₂ := s₂) (s₁ := s₁) v.1 y]; exact h _
  var_shift := by rw [← floorGlueFam_shift (s₂ := s₂) (s₁ := s₁) (d := d) (s := s) (A := A) (a := a) v.1]; exact h _
  var_upper := by
    have e := h (s₂.shift 1, 0)
    rw [floorGlueFam_upper] at e
    refine e.trans (congrArg δ ?_)
    change (((c₂.incl (s₂.shift 1)).1, (c₁.incl 0).1), (c₂.incl (s₂.shift 1)).2.2 - (c₁.incl 0).2.2) = _
    rw [map_zero]; exact Prod.ext rfl (sub_zero _)
  onto := onto
  lev_slice := h1
  lev_shift := h2
  lev_upper := h3
  lev_param := h4

end Family

end SFT.Orientation

/-! ## 3. The formula for the actual glued elements -/

namespace SFT

open GWMemoir GWMemoir.General Polyfold.CylinderSobolev EndSystem.EndBundle SFT.Orientation Metric
open scoped Manifold ContDiff
open SFT.Fredholm (Ambient)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  {𝒜 : Ambient J Φ} {a : X.S → ℝ} {u : X.S → Q} {h : W.IsSmoothCylMap J.Jtilde a u} [Fintype W.Γ] {D₀ : PunctChoice W J a u} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}
  {Z Z' Z₀ T : Set X.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
  {𝒱 : DomainVar X.j Z V} {𝒱' : DomainVar X.j Z' V'}
  {I : Type} [Fintype I] [DecidableEq I] {𝓁 : FloorLevels W I} {P P' : Type} [Fintype P] [Fintype P'] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)]
  {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)] [∀ p, CompleteSpace (N' p)] {𝒦 : PointCon 𝓁 ι P N} {𝒦' : FreeCon W ι P' N'}
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  {U₁ U₂ C₁ C₂ : Type} [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [FiniteDimensional ℝ U₁] [CompleteSpace U₁] [NormedAddCommGroup U₂] [NormedSpace ℝ U₂] [FiniteDimensional ℝ U₂] [CompleteSpace U₂]
  [NormedAddCommGroup C₁] [NormedSpace ℝ C₁] [FiniteDimensional ℝ C₁] [CompleteSpace C₁] [NormedAddCommGroup C₂] [NormedSpace ℝ C₂] [FiniteDimensional ℝ C₂] [CompleteSpace C₂]
  {κ : Type} [Fintype κ] {per cov : κ → ℝ} (hper : ∀ z, 0 < per z) (hcov : ∀ z, 0 < cov z)

/-- **The variations and the constants of the glued elements in the chart with fewer points.** Let `G y` be glued elements which satisfy the constraints at all points, related to the elements `ξ y` of the chart. Let the variation of `G y` be `c` of the variations `v_i` of the two floors and of the neck parameters
`(R_z / T_z, ϑ_z / k_z)`, and let its constants be `σ` of the constants `e_i` of the free ends. Then the variation and the constants of `Θ⁻¹ (ξ y)` are given by one isomorphism `glueDelta c σ τ`. -/
theorem IsRelated.exists_glueDelta (ho : HasOrbitEnds W J a u) {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (G : Y →ₗ[ℝ] V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) {c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁} {c' : ConstraintCut (conFree (V' := V') 𝒜 h D₀ hℓ m 𝒦 𝒦') X₂} (ξ : Y →ₗ[ℝ] X₁)
    (hr : ∀ y, IsRelated 𝒜 h D₀ D₀ hℓ m Z₀ 𝒱' 𝒱 𝓁 (G y) (c.incl (ξ y)) 1)
    (hZ : Z = Z₀ ∪ range 𝒦.pt) (hZ' : Z' = Z ∪ range 𝒦'.pt) (hol : holFields X.j Z = ⊥) (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ a u) (hT : FieldsVanish 𝒱 𝒱' T)
    (hl : ∀ y, 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (c.incl (ξ y)).2 = 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (G y).2)
    (h₁ : ∀ y, 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (G y).2 = 0) (h₁' : ∀ y, 𝒦'.con 𝒜 h D₀ hℓ m (G y).2 = 0)
    (hΥ' : ∀ p, (𝒦'.Υ p : Set X.S) ⊆ T) (hcyl : ∀ p, 𝒦'.pt p ∉ 𝓁.cyl) (hcyl' : ∀ p, ∀ x ∈ 𝒦'.Υ p, x ∉ 𝓁.cyl ∧ 𝓁.fl x = 𝓁.fl (𝒦'.pt p))
    {C : V' →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {Θ : X₂ ≃L[ℝ] X₁} (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 𝒱' (c'.incl x).1, (c'.incl x).2 + C (c'.incl x).1))
    (hC : ∀ v (Y : X.S → E2), SmoothVectorField Y → (∀ x ∈ Z, Y x = 0) → IsDbar X.j Y (𝒱'.A v - 𝒱.A (DomainVar.proj 𝒱 𝒱' v)).val → ∀ p, 𝒦'.con 𝒜 h D₀ hℓ m (C v) p = 𝒦'.tan Φ a u p ((1 / 2 : ℝ) • X.j.J (𝒦'.pt p) (Y (𝒦'.pt p))))
    (p : W.Γ → Prop) [DecidablePred p] (q : Y → ((U₁ × C₁) × (U₂ × C₂)) × (κ → ℝ × ℝ)) (γ : ((U₁ × U₂) × (κ → ℝ × ℝ)) ≃L[ℝ] V') (σ : (C₁ × C₂) ≃L[ℝ] ({x // ¬p x} → ℝ × ℝ))
    (hγ : ∀ y, (G y).1 = γ (((q y).1.1.1, (q y).1.2.1), neckScale per cov hper hcov (q y).2)) (hσ : ∀ y, (endSplit p (G y).2.1).1 = σ ((q y).1.1.2, (q y).1.2.2)) :
    ∃ τ : V' →L[ℝ] ({x // ¬p x} → ℝ × ℝ), ∀ y, (endSort 𝒜 h hℓ m p V' (c'.incl (Θ.symm (ξ y)))).1 = glueDelta hper hcov γ σ τ (q y) := by
  obtain ⟨τ₀, hτ⟩ := IsRelated.exists_varConst ho G ξ hr hZ hZ' hol ht ht' hT hl h₁ h₁' hΥ' hcyl hcyl' hΘ hC
  refine ⟨ContinuousLinearMap.fst ℝ _ _ ∘L ((endSplit p).toContinuousLinearMap) ∘L τ₀, fun y => ?_⟩
  obtain ⟨e1, e2⟩ := hτ y
  rw [glueDelta_apply, ← hγ, ← hσ]
  refine Prod.ext e1 ?_
  change (endSplit p (c'.incl (Θ.symm (ξ y))).2.1).1 = (endSplit p (G y).2.1).1 + (endSplit p (τ₀ (G y).1)).1
  rw [e2, map_add]; rfl

end SFT
