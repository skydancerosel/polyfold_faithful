import SFT.Orientation.ComplexGluing
import SFT.Orientation.GluingData

/-!
# Two floors with one puncture between them: an example with all data

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (math/0010059), §1.8.

The model of a trivial cylinder over a good orbit is a chain: the constants `c`, `k ∈ ℂ` at the free end and at the interface and the value `x ∈ ℂ` in the middle, and the operator takes the differences of neighbours. The real parts are the `ℝ`-components, the imaginary parts the components along the Reeb field.
On each floor there is a point with a constraint: `p ∈ ℂ` is the variation of the point, and the constraint is `p + x - c`, the value relative to the constant at the free end. The level of a floor is `Re x`. Two such chains are glued at the constants `k₂`, `k₁`: the difference `k₂ - k₁` becomes the parameter of the neck.

All data of `orient_joined` and `IsGluing.orient` are given, with one puncture at the interface, variations and constraints on both floors.

* `isGluing_chain`: the relations between the gluing maps hold together, as equalities.
* **`orient_chain`**: with the complex orientations of the operators the orientation at the building is `h ∧ o(L₂) ⊕ o(L₁)`. The sign is `(-1)^{ind L₂ + 1}` with `ind L₂ = 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm

noncomputable section

namespace SFT.Orientation.Chain

/-! ## 1. The floors -/

/-- A linear map between finite-dimensional spaces as a Fredholm operator. -/
def opOf {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (f : E →ₗ[ℝ] F) : FredholmOp E F := ⟨LinearMap.toContinuousLinearMap f, isFredholm_of_finiteDimensional _⟩

/-- Multiplication by `i`. -/
def J : ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap { toFun := fun z => Complex.I * z, map_add' := fun _ _ => mul_add _ _ _, map_smul' := fun r z => mul_smul_comm r _ z }

theorem J_apply (z : ℂ) : J z = Complex.I * z := rfl

theorem J_sq (z : ℂ) : J (J z) = -z := by rw [J_apply, J_apply, ← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-- The upper floor, the variables `(x, k)`; the free end is above. -/
def T₂ : FredholmOp (ℂ × ℂ) (ℂ × ℂ) := opOf { toFun := fun v => (-v.1, v.1 - v.2), map_add' := fun _ _ => Prod.ext (by simp; ring) (by simp; ring), map_smul' := fun _ _ => Prod.ext (by simp) (by simp [mul_sub]) }

/-- The lower floor, the variables `(x, k)`; the free end is below. -/
def T₁ : FredholmOp (ℂ × ℂ) (ℂ × ℂ) := opOf { toFun := fun v => (v.2 - v.1, v.1), map_add' := fun _ _ => Prod.ext (by simp; ring) (by simp), map_smul' := fun _ _ => Prod.ext (by simp [mul_sub]) (by simp) }

/-- The constant at the free end and the variation of the point, on the upper floor. -/
def B₂ : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := (ContinuousLinearMap.fst ℝ ℂ ℂ).prod 0

/-- The same on the lower floor. -/
def B₁ : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := (0 : (ℂ × ℂ) →L[ℝ] ℂ).prod (-ContinuousLinearMap.fst ℝ ℂ ℂ)

/-- The constraint `p + x - c`. -/
def con : ((ℂ × ℂ) × (ℂ × ℂ)) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap { toFun := fun w => w.1.2 + w.2.1 - w.1.1, map_add' := fun _ _ => by simp; ring, map_smul' := fun _ _ => by simp; ring }

/-- The kernel of the constraint has the variables `(c, (x, k))`. -/
def cut : ConstraintCut con (ℂ × (ℂ × ℂ)) where
  toE := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w => (w.1.2 + w.2.1 - w.1.1, (w.1.1, w.2))
      invFun := fun y => ((y.2.1, y.1 - y.2.2.1 + y.2.1), y.2.2)
      map_add' := fun _ _ => Prod.ext (by simp; ring) rfl
      map_smul' := fun _ _ => Prod.ext (by simp; ring) rfl
      left_inv := fun w => Prod.ext (Prod.ext rfl (by simp; ring)) rfl
      right_inv := fun y => Prod.ext (by simp; ring) rfl }
  fst_eq _ := rfl

/-- The slice of the shifts, `Re x = 0`: `(c, (Im x, k))`. -/
abbrev Slice := ℂ × (ℝ × ℂ)

/-- The shift `(t, (t, t))` and the slice `Re x = 0`. -/
def sliceE : (ℂ × (ℂ × ℂ)) ≃L[ℝ] (ℝ × Slice) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun w => (w.2.1.re, (w.1 - w.2.1.re, (w.2.1.im, w.2.2 - w.2.1.re)))
    invFun := fun y => (y.2.1 + y.1, (⟨y.1, y.2.2.1⟩, y.2.2.2 + y.1))
    map_add' := fun _ _ => by simp only [Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im, Complex.ofReal_add, Prod.mk_add_mk]; ring_nf
    map_smul' := fun r w => by simp [mul_sub]
    left_inv := fun w => by simp
    right_inv := fun y => by simp }

/-- The shift of the upper floor. -/
def s₂ : ShiftSplit (cut.op B₂ T₂) ℝ Slice := ⟨sliceE, fun t => by
  change ((0 + t : ℂ), (0 : ℂ)) + (-(⟨t, 0⟩ : ℂ), (⟨t, 0⟩ : ℂ) - (0 + t)) = 0
  refine Prod.ext ?_ ?_ <;> refine Complex.ext ?_ ?_ <;> simp⟩

/-- The shift of the lower floor. -/
def s₁ : ShiftSplit (cut.op B₁ T₁) ℝ Slice := ⟨sliceE, fun t => by
  change ((0 : ℂ), -(0 + t : ℂ)) + ((0 + t : ℂ) - ⟨t, 0⟩, (⟨t, 0⟩ : ℂ)) = 0
  refine Prod.ext ?_ ?_ <;> refine Complex.ext ?_ ?_ <;> simp⟩

/-! ## 2. The glued floor -/

/-- The variables of the glued floor: `((c₂, c₁), κ)`, `κ` the parameter of the neck, and `(x₂, x₁)`. -/
abbrev Glued := ((ℂ × ℂ) × ℂ) × (ℂ × ℂ)

/-- The glued operator without variations. -/
def S : FredholmOp (ℂ × ℂ) (ℂ × (ℂ × ℂ)) := opOf { toFun := fun v => (-v.1, (v.1 - v.2, v.2)), map_add' := fun _ _ => Prod.ext (by simp; ring) (Prod.ext (by simp; ring) rfl), map_smul' := fun _ _ => Prod.ext (by simp) (Prod.ext (by simp [mul_sub]) (by simp)) }

/-- The operator on the common constant at the neck. -/
def Φ : FredholmOp ℂ ℂ := opOf LinearMap.id

theorem isIso_Φ : IsIso Φ := ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

/-- The constants at the free ends and the parameter of the neck. -/
def Bg : ((ℂ × ℂ) × ℂ) →L[ℝ] (ℂ × (ℂ × ℂ)) := LinearMap.toContinuousLinearMap { toFun := fun v => (v.1.1, (-v.2, -v.1.2)), map_add' := fun _ _ => Prod.ext rfl (Prod.ext (by simp; ring) (by simp; ring)), map_smul' := fun _ _ => Prod.ext rfl (Prod.ext (by simp) (by simp)) }

/-- The same with the variations of the two points. -/
def B' : (((ℂ × ℂ) × (ℂ × ℂ)) × ℂ) →L[ℝ] (ℂ × (ℂ × ℂ)) :=
  LinearMap.toContinuousLinearMap { toFun := fun v => (v.1.1.1, (-v.2, -v.1.2.1)), map_add' := fun _ _ => Prod.ext rfl (Prod.ext (by simp; ring) (by simp; ring)), map_smul' := fun _ _ => Prod.ext rfl (Prod.ext (by simp) (by simp)) }

/-- The two constraints on the glued floor. -/
def con' : ((((ℂ × ℂ) × (ℂ × ℂ)) × ℂ) × (ℂ × ℂ)) →L[ℝ] (ℂ × ℂ) := LinearMap.toContinuousLinearMap
  { toFun := fun w => (w.1.1.1.2 + w.2.1 - w.1.1.1.1, w.1.1.2.2 + w.2.2 - w.1.1.2.1)
    map_add' := fun _ _ => Prod.ext (by simp; ring) (by simp; ring)
    map_smul' := fun _ _ => Prod.ext (by simp; ring) (by simp; ring) }

/-- Their kernel. -/
def cut' : ConstraintCut con' Glued where
  toE := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w => ((w.1.1.1.2 + w.2.1 - w.1.1.1.1, w.1.1.2.2 + w.2.2 - w.1.1.2.1), (((w.1.1.1.1, w.1.1.2.1), w.1.2), w.2))
      invFun := fun y => ((((y.2.1.1.1, y.1.1 - y.2.2.1 + y.2.1.1.1), (y.2.1.1.2, y.1.2 - y.2.2.2 + y.2.1.1.2)), y.2.1.2), y.2.2)
      map_add' := fun _ _ => Prod.ext (Prod.ext (by simp; ring) (by simp; ring)) rfl
      map_smul' := fun _ _ => Prod.ext (Prod.ext (by simp; ring) (by simp; ring)) rfl
      left_inv := fun w => Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (by simp; ring)) (Prod.ext rfl (by simp; ring))) rfl) rfl
      right_inv := fun y => Prod.ext (Prod.ext (by simp; ring) (by simp; ring)) rfl }
  fst_eq _ := rfl

/-- The operator of the glued floor without the two points. -/
def D : FredholmOp Glued (ℂ × (ℂ × ℂ)) := colsOp Bg S

/-- The slice `Re x₁ = 0` of the glued floor. -/
abbrev Slice' := ((ℂ × ℂ) × ℂ) × (ℂ × ℝ)

/-- The shift `(((t, t), 0), (t, t))` and the slice; the level is the one of the lower floor. -/
def gluedE : Glued ≃L[ℝ] (ℝ × Slice') := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun w => (w.2.2.re, (((w.1.1.1 - w.2.2.re, w.1.1.2 - w.2.2.re), w.1.2), (w.2.1 - w.2.2.re, w.2.2.im)))
    invFun := fun y => (((y.2.1.1.1 + y.1, y.2.1.1.2 + y.1), y.2.1.2), (y.2.2.1 + y.1, ⟨y.1, y.2.2.2⟩))
    map_add' := fun _ _ => by simp only [Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im, Complex.ofReal_add, Prod.mk_add_mk]; ring_nf
    map_smul' := fun r w => by simp [mul_sub]
    left_inv := fun w => by simp
    right_inv := fun y => by simp }

/-- The shift of the glued floor. -/
def d : ShiftSplit D ℝ Slice' := ⟨gluedE, fun t => by
  change ((0 + t : ℂ), (-(0 : ℂ), -(0 + t : ℂ))) + (-(0 + t : ℂ), ((0 + t : ℂ) - ⟨t, 0⟩, (⟨t, 0⟩ : ℂ))) = 0
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> refine Complex.ext ?_ ?_ <;> simp⟩

/-! ## 3. The gluing maps -/

/-- `((x₁, x₂), k) ↦ ((x₂, x₁), k - x₁)`. -/
def A₀ : ((ℂ × ℂ) × ℂ) ≃L[ℝ] ((ℂ × ℂ) × ℂ) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun w => ((w.1.2, w.1.1), w.2 - w.1.1)
    invFun := fun y => ((y.1.2, y.1.1), y.2 + y.1.2)
    map_add' := fun _ _ => Prod.ext rfl (by simp; ring)
    map_smul' := fun _ _ => Prod.ext rfl (by simp [mul_sub])
    left_inv := fun _ => Prod.ext rfl (sub_add_cancel _ _)
    right_inv := fun _ => Prod.ext rfl (add_sub_cancel_right _ _) }

/-- The differences at the neck are added; the lower one is left. -/
def Γ₀ : ((ℂ × ℂ) × (ℂ × ℂ)) ≃L[ℝ] ((ℂ × (ℂ × ℂ)) × ℂ) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun f => ((f.2.1, (f.2.2 + f.1.1, f.1.2)), f.1.1)
    invFun := fun y => ((y.2, y.1.2.2), (y.1.1, y.1.2.1 - y.2))
    map_add' := fun _ _ => Prod.ext (Prod.ext rfl (Prod.ext (by simp; ring) rfl)) rfl
    map_smul' := fun _ _ => Prod.ext (Prod.ext rfl (Prod.ext (by simp) rfl)) rfl
    left_inv := fun _ => Prod.ext rfl (Prod.ext rfl (add_sub_cancel_right _ _))
    right_inv := fun _ => Prod.ext (Prod.ext rfl (Prod.ext (sub_add_cancel _ _) rfl)) rfl }

/-- The gluing of the variables of the two floors: `κ = k₂ - k₁`. -/
def A' : ((ℂ × (ℂ × ℂ)) × (ℂ × (ℂ × ℂ))) ≃L[ℝ] (Glued × ℂ) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun w => ((((w.1.1, w.2.1), w.1.2.2 - w.2.2.2), (w.1.2.1, w.2.2.1)), w.2.2.2 - w.2.2.1)
    invFun := fun y => ((y.1.1.1.1, (y.1.2.1, y.1.1.2 + (y.2 + y.1.2.2))), (y.1.1.1.2, (y.1.2.2, y.2 + y.1.2.2)))
    map_add' := fun _ _ => Prod.ext (Prod.ext (Prod.ext rfl (by simp; ring)) rfl) (by simp; ring)
    map_smul' := fun _ _ => Prod.ext (Prod.ext (Prod.ext rfl (by simp [mul_sub])) rfl) (by simp [mul_sub])
    left_inv := fun _ => by simp
    right_inv := fun _ => by simp }

/-- The values, the upper floor first. -/
def Γ' : ((ℂ × ℂ) × (ℂ × ℂ)) ≃L[ℝ] ((ℂ × (ℂ × ℂ)) × ℂ) := (ContinuousLinearEquiv.prodComm ℝ (ℂ × ℂ) (ℂ × ℂ)).trans Γ₀

/-- The parameter `h` raises the upper floor: `c₂`, `x₂`, `k₂` increase by `h`. -/
def A : (ℝ × (Slice × Slice)) ≃L[ℝ] (Slice' × ℂ) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun w => ((((w.2.1.1 + w.1, w.2.2.1), w.2.1.2.2 + w.1 - w.2.2.2.2), (⟨w.1, w.2.1.2.1⟩, w.2.2.2.1)), w.2.2.2.2 - ⟨0, w.2.2.2.1⟩)
    invFun := fun y => (y.1.2.1.re, ((y.1.1.1.1 - y.1.2.1.re, (y.1.2.1.im, y.1.1.2 - y.1.2.1.re + (y.2 + ⟨0, y.1.2.2⟩))), (y.1.1.1.2, (y.1.2.2, y.2 + ⟨0, y.1.2.2⟩))))
    map_add' := fun _ _ => by
      refine Prod.ext (Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) (Prod.ext ?_ rfl)) ?_ <;> refine Complex.ext ?_ ?_ <;> simp <;> ring
    map_smul' := fun _ _ => by
      refine Prod.ext (Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) (Prod.ext ?_ rfl)) ?_ <;> refine Complex.ext ?_ ?_ <;> simp <;> ring
    left_inv := fun _ => by
      refine Prod.ext rfl (Prod.ext (Prod.ext ?_ (Prod.ext rfl ?_)) (Prod.ext rfl (Prod.ext rfl ?_))) <;> refine Complex.ext ?_ ?_ <;> simp <;> ring
    right_inv := fun _ => by
      refine Prod.ext (Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) (Prod.ext ?_ rfl)) ?_ <;> refine Complex.ext ?_ ?_ <;> simp <;> ring }

/-- The values at the building. -/
def Γ : (PUnit.{1} × ((ℂ × ℂ) × (ℂ × ℂ))) ≃L[ℝ] ((ℂ × (ℂ × ℂ)) × ℂ) := (punitE ((ℂ × ℂ) × (ℂ × ℂ))).symm.trans Γ'

/-- The linearization at the building: the parameter `h` and the two slices. -/
def T : FredholmOp (ℝ × (Slice × Slice)) (PUnit.{1} × ((ℂ × ℂ) × (ℂ × ℂ))) := prodOp (zK ℝ) (prodOp s₂.op s₁.op)

theorem near_Q : Near A₀ Γ₀ (matchOp T₁ T₂) (prodOp S Φ) := near_of_eq fun v => by
  obtain ⟨⟨x₁, x₂⟩, k⟩ := v
  change ((-x₂, (x₂ - x₁, x₁)), k - x₁) = ((-x₂, ((x₂ - k) + (k - x₁), x₁)), k - x₁)
  rw [sub_add_sub_cancel]

theorem near_P : Near A' Γ' ((cut.sum cut).op (B₂.prodMap B₁) (prodOp T₂ T₁)) (prodOp (cut'.op B' S) Φ) := near_of_eq fun v => by
  obtain ⟨⟨c₂, x₂, k₂⟩, c₁, x₁, k₁⟩ := v
  change ((c₂ + -x₂, (-(k₂ - k₁) + (x₂ - x₁), -c₁ + x₁)), k₁ - x₁) = ((c₂ + -x₂, ((0 + (x₂ - k₂)) + (0 + (k₁ - x₁)), -c₁ + x₁)), 0 + (k₁ - x₁))
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (zero_add _).symm
  change -(k₂ - k₁) + (x₂ - x₁) = (0 + (x₂ - k₂)) + (0 + (k₁ - x₁)); ring

theorem near_M : Near A Γ T (prodOp d.op Φ) := near_of_eq fun v => by
  obtain ⟨h, ⟨c₂, η₂, k₂⟩, c₁, η₁, k₁⟩ := v
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · change (c₂ + h + ((0 : ℝ) : ℂ)) + -(⟨h, η₂⟩ + ((0 : ℝ) : ℂ)) = (c₂ + ((0 : ℝ) : ℂ)) + -(⟨0, η₂⟩ : ℂ)
    refine Complex.ext ?_ ?_ <;> simp
  · change -(k₂ + h - k₁) + ((⟨h, η₂⟩ + ((0 : ℝ) : ℂ)) - (⟨0, η₁⟩ : ℂ)) = (0 + ((⟨0, η₂⟩ : ℂ) - (k₂ + ((0 : ℝ) : ℂ)))) + (0 + ((k₁ + ((0 : ℝ) : ℂ)) - (⟨0, η₁⟩ : ℂ)))
    refine Complex.ext ?_ ?_ <;> simp <;> ring
  · change -(c₁ + ((0 : ℝ) : ℂ)) + (⟨0, η₁⟩ : ℂ) = -(c₁ + ((0 : ℝ) : ℂ)) + (⟨0, η₁⟩ : ℂ)
    rfl
  · change k₁ - (⟨0, η₁⟩ : ℂ) = 0 + ((k₁ + ((0 : ℝ) : ℂ)) - (⟨0, η₁⟩ : ℂ))
    simp

/-! ## 4. The relations -/

/-- The operator `D` is the glued one without the variations of the points. -/
theorem near_Θ : Near (ContinuousLinearEquiv.refl ℝ Glued) (ContinuousLinearEquiv.refl ℝ (ℂ × (ℂ × ℂ))) (cut'.op B' S) D := near_of_eq fun _ => rfl

/-- The level of the upper floor seen from the lower one, `Re x₂ - Re x₁`. -/
def lev : Glued →L[ℝ] ℝ := LinearMap.toContinuousLinearMap { toFun := fun w => w.2.1.re - w.2.2.re, map_add' := fun _ _ => by simp; ring, map_smul' := fun _ _ => by simp [mul_sub] }

/-- The glued shift of the upper floor: `c₂ = 1`, `κ = 1`, `x₂ = 1`. -/
def up : Glued × ℂ := ((((1, 0), 1), (1, 0)), 0)

/-- **All relations hold together**, as equalities. -/
theorem isGluing_chain : IsGluing s₂ s₁ d (ContinuousLinearEquiv.refl ℝ (ℝ × (Slice × Slice))) (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × ((ℂ × ℂ) × (ℂ × ℂ)))) cut' (.ofNear near_M) (.ofNear near_Q) (ContinuousLinearEquiv.refl ℝ Glued) (ContinuousLinearEquiv.refl ℝ Slice') (ContinuousLinearEquiv.refl ℝ (ℂ × (ℂ × ℂ)))
    (ContinuousLinearEquiv.refl ℝ (((ℂ × ℂ) × (ℂ × ℂ)) × ℂ)) (ContinuousLinearEquiv.refl ℝ (ℂ × ℂ)) lev up where
  var_slice := fun ⟨⟨c₂, η₂, k₂⟩, c₁, η₁, k₁⟩ => by
    change (((c₂ + ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ), 0 - (⟨0, η₂⟩ + ((0 : ℝ) : ℂ)) + (c₂ + ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ))), (c₁ + ((0 : ℝ) : ℂ), 0 - (⟨0, η₁⟩ : ℂ) + (c₁ + ((0 : ℝ) : ℂ)))), k₂ + ((0 : ℝ) : ℂ) - k₁) =
      (((c₂ + ((0 : ℝ) : ℂ), 0 - (⟨0, η₂⟩ : ℂ) + (c₂ + ((0 : ℝ) : ℂ))), (c₁ + ((0 : ℝ) : ℂ), 0 - (⟨0, η₁⟩ : ℂ) + (c₁ + ((0 : ℝ) : ℂ)))), k₂ + ((0 : ℝ) : ℂ) - (k₁ + ((0 : ℝ) : ℂ)))
    simp
  var_shift := by
    change (((0 + ((1 : ℝ) : ℂ), 0 - (0 + ((1 : ℝ) : ℂ)) + (0 + ((1 : ℝ) : ℂ))), (0 + ((1 : ℝ) : ℂ), 0 - (⟨1, 0⟩ : ℂ) + (0 + ((1 : ℝ) : ℂ)))), (0 : ℂ)) =
      (((0 + ((1 : ℝ) : ℂ), 0 - (⟨1, 0⟩ : ℂ) + (0 + ((1 : ℝ) : ℂ))), (0 + ((1 : ℝ) : ℂ), 0 - (⟨1, 0⟩ : ℂ) + (0 + ((1 : ℝ) : ℂ)))), 0 + ((1 : ℝ) : ℂ) - (0 + ((1 : ℝ) : ℂ)))
    have h : (⟨1, 0⟩ : ℂ) = 1 := rfl
    simp [h]
  var_upper := by
    change ((((1 : ℂ), 0 - (1 : ℂ) + 1), ((0 : ℂ), 0 - (0 : ℂ) + 0)), (1 : ℂ)) = (((0 + ((1 : ℝ) : ℂ), 0 - (⟨1, 0⟩ : ℂ) + (0 + ((1 : ℝ) : ℂ))), (0 : ℂ × ℂ)), 0 + ((1 : ℝ) : ℂ))
    have h : (⟨1, 0⟩ : ℂ) = 1 := rfl
    simp [h]
  con := fun ⟨⟨x₁, x₂⟩, k⟩ => rfl
  onto := fun n₂ n₁ => ⟨((n₁, n₂), 0), by change 0 + n₂ - 0 = n₂; simp, by change 0 + n₁ - 0 = n₁; simp⟩
  lev_slice := fun y => by
    change (((⟨0, y.1.2.1⟩ : ℂ) + ((0 : ℝ) : ℂ)).re - (⟨0, y.2.2.1⟩ : ℂ).re) = 0
    simp
  lev_shift := by
    change ((0 : ℂ) + ((1 : ℝ) : ℂ)).re - (⟨1, 0⟩ : ℂ).re = 0
    simp
  lev_upper := by
    change (0 : ℝ) < (1 : ℂ).re - (0 : ℂ).re
    simp
  lev_param := by
    change (0 : ℝ) < ((⟨1, 0⟩ : ℂ) + ((0 : ℝ) : ℂ)).re - (⟨0, 0⟩ : ℂ).re
    simp
  agree := fun t₂ t₁ ⟨⟨c₂, η₂, k₂⟩, c₁, η₁, k₁⟩ _ _ _ => by
    change ((0 + (t₁ : ℂ) + (t₂ - t₁) • (1 : ℂ) + (⟨0, η₂⟩ + ((0 : ℝ) : ℂ)), (⟨t₁, 0⟩ : ℂ) + (t₂ - t₁) • (0 : ℂ) + ⟨0, η₁⟩), (0 : ℂ) + (t₂ - t₁) • (0 : ℂ) + (k₁ - ⟨0, η₁⟩)) =
      (((⟨t₂, 0⟩ : ℂ) + ⟨0, η₂⟩, (⟨t₁, 0⟩ : ℂ) + ⟨0, η₁⟩), (0 + (t₁ : ℂ)) + (k₁ + ((0 : ℝ) : ℂ)) - ((⟨t₁, 0⟩ : ℂ) + ⟨0, η₁⟩))
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> refine Complex.ext ?_ ?_ <;> simp
  target := fun _ => rfl
  path := fun t => by
    let j : (Slice × Slice) →L[ℝ] ((ℂ × ℂ) × ℂ) := ((ContinuousLinearMap.fst ℝ ℂ ℂ ∘L ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ) ∘L cut.incl ∘L s₁.incl ∘L ContinuousLinearMap.snd ℝ Slice Slice).prod (ContinuousLinearMap.fst ℝ ℂ ℂ ∘L ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ) ∘L cut.incl ∘L s₂.incl ∘L ContinuousLinearMap.fst ℝ Slice Slice)).prod
      (ContinuousLinearMap.snd ℝ ℂ ℂ ∘L ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ) ∘L cut.incl ∘L s₁.incl ∘L ContinuousLinearMap.snd ℝ Slice Slice)
    exact isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.snd ℝ PUnit.{1} ((ℂ × ℂ) × (ℂ × ℂ)) ∘L T.1 ∘L ContinuousLinearMap.inr ℝ ℝ (Slice × Slice) -
      ((stackValE (ℂ × ℂ) (ℂ × ℂ)).symm : (PUnit.{1} × ((ℂ × ℂ) × (ℂ × ℂ))) →L[ℝ] ((ℂ × ℂ) × (ℂ × ℂ))) ∘L ContinuousLinearMap.inr ℝ PUnit.{1} ((ℂ × ℂ) × (ℂ × ℂ)) ∘L (matchOp T₁ T₂).1 ∘L j)

/-! ## 5. The orientations -/

theorem finrank_C : Even (finrank ℝ (ℂ × ℂ)) := by rw [finrank_prod, Complex.finrank_real_complex]; decide

/-- The operator of the upper floor on the slice is onto with a kernel of dimension one. -/
theorem par_s₂ : par s₂.op = 1 := by
  have h1 : LinearMap.range (s₂.op.1 : Slice →ₗ[ℝ] (ℂ × ℂ)) = ⊤ := LinearMap.range_eq_top.2 fun y => ⟨(y.1, (0, -y.2)), by
    change (y.1 + ((0 : ℝ) : ℂ) + -((⟨0, 0⟩ : ℂ)), 0 + ((⟨0, 0⟩ : ℂ) - (-y.2 + ((0 : ℝ) : ℂ)))) = y
    have h : (⟨0, 0⟩ : ℂ) = 0 := rfl
    rw [h]; exact Prod.ext (by simp) (by simp)⟩
  have h2 : Subsingleton (Coker s₂.op) := Submodule.Quotient.subsingleton_iff.2 h1
  have h3 := LinearMap.finrank_range_add_finrank_ker (s₂.op.1 : Slice →ₗ[ℝ] (ℂ × ℂ))
  rw [h1, finrank_top, finrank_prod, finrank_prod, finrank_prod, Complex.finrank_real_complex, finrank_self] at h3
  have h4 : finrank ℝ (Ker s₂.op) = 1 := by change finrank ℝ (LinearMap.ker (s₂.op.1 : Slice →ₗ[ℝ] (ℂ × ℂ))) = 1; omega
  rw [par, h4, finrank_zero_of_subsingleton]

/-- The operator at the building is `0 ⊕ L₂ ⊕ L₁`. -/
theorem near_n : Near (ContinuousLinearEquiv.refl ℝ (ℝ × (Slice × Slice))) (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × ((ℂ × ℂ) × (ℂ × ℂ)))) T (prodOp (zK ℝ) (prodOp s₂.op s₁.op)) := near_id _

/-- `i` on both factors. -/
abbrev J₂ : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := J.prodMap J

theorem J₂_sq (v : ℂ × ℂ) : J₂ (J₂ v) = -v := prodJ_sq' J_sq J_sq v

theorem T₂_J (v : ℂ × ℂ) : T₂.1 (J.prodMap J v) = J₂ (T₂.1 v) := Prod.ext (map_neg J v.1).symm (map_sub J v.1 v.2).symm

theorem T₁_J (v : ℂ × ℂ) : T₁.1 (J.prodMap J v) = J₂ (T₁.1 v) := Prod.ext (map_sub J v.2 v.1).symm rfl

theorem S_J (v : ℂ × ℂ) : S.1 (J₂ v) = J.prodMap J₂ (S.1 v) := Prod.ext (map_neg J v.1).symm (Prod.ext (map_sub J v.1 v.2).symm rfl)

/-- The gluing of the complex orientations of the two floors is the complex orientation, without a sign. -/
theorem map_Q : (PathNear.ofNear near_Q).map (stackMatchOr (vcx J_sq) (cxOr (prodJ_sq' J_sq J_sq) J₂_sq T₂_J) (cxOr (prodJ_sq' J_sq J_sq) J₂_sq T₁_J)) = sgn 0 (sumRay (cxOr J₂_sq (prodJ_sq' J_sq J₂_sq) S_J) (unitOr isIso_Φ)) := by
  rw [PathNear.map_ofNear, sgn_of_even Even.zero]
  exact glue_match_cxOr near_Q isIso_Φ J_sq J_sq J_sq J₂_sq J₂_sq J₂_sq (prodJ_sq' J_sq J₂_sq) J_sq J_sq T₂_J T₁_J S_J (fun _ => rfl) (fun v => Prod.ext rfl (map_sub J v.2 v.1.1).symm)
    fun f => Prod.ext (Prod.ext rfl (Prod.ext (map_add J f.2.2 f.1.1).symm rfl)) rfl

/-- **The orientation at the building.** The operators on the floors and the difference of the constants have the complex orientations, the variations and the constraints any orientations; `o` is the orientation of the glued operator, and `w` is glued to the orientation of the slice of `o`. Then `w = h ∧ o(L₂) ⊕ o(L₁)`: the sign is `(-1)^{ind L₂ + 1}`, and `ind L₂ = 1`. -/
theorem orient_chain (ε : Or (zK ℝ)) {κ₂ κ₁ : Or (zK (ℂ × ℂ))} {ν₂ ν₁ : Or (zK ℂ)} {o : Or D}
    (ho : glue near_Θ (constrOr cut' B' (conjOr (ContinuousLinearEquiv.refl ℝ (((ℂ × ℂ) × (ℂ × ℂ)) × ℂ)) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (sumK (sumK κ₂ κ₁) (vcx J_sq))) (conjOr (ContinuousLinearEquiv.refl ℝ (ℂ × ℂ)) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (sumK ν₂ ν₁)) (cxOr J₂_sq (prodJ_sq' J_sq J₂_sq) S_J)) = o)
    {w : Or T} (hw : (PathNear.ofNear near_M).map w = sumRay (levelOr d ε o) (unitOr isIso_Φ)) :
    w = sumRay ε (sumRay (levelOr s₂ ε (constrOr cut B₂ κ₂ ν₂ (cxOr (prodJ_sq' J_sq J_sq) J₂_sq T₂_J))) (levelOr s₁ ε (constrOr cut B₁ κ₁ ν₁ (cxOr (prodJ_sq' J_sq J_sq) J₂_sq T₁_J)))) := by
  have h := isGluing_chain.orient near_n ε isIso_Φ finrank_C (by rw [Complex.finrank_real_complex]; decide) map_Q near_Θ ho hw (near_id _) (glue_refl _ _)
  rw [par_s₂, sgn_of_even (by decide)] at h
  exact (glue_refl _ _).symm.trans h

/-- There is such an orientation `w`. -/
theorem exists_w (ε : Or (zK ℝ)) (o : Or D) : ∃ w : Or T, (PathNear.ofNear near_M).map w = sumRay (levelOr d ε o) (unitOr isIso_Φ) := by
  have w₀ : Or T := rayOfNeZero ℝ _ (stdVec_ne_zero T)
  rcases eq_or_eq_sgn ((PathNear.ofNear near_M).map w₀) (sumRay (levelOr d ε o) (unitOr isIso_Φ)) with h | h
  · exact ⟨w₀, h.symm⟩
  · exact ⟨sgn 1 w₀, (PathNear.map_sgn _ _ _).trans h.symm⟩

end SFT.Orientation.Chain
