import SFT.Orientation.ChainExample

/-!
# Two floors without a common puncture: an example with all data

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (math/0010059), §1.8.

The space `K` of the constants at the interface is `0`, and so is the space of the common constants at the neck. Each floor has a free end with the constant `c ∈ ℂ` and a value `x ∈ ℂ`; the operator is `c - x`, the level is `Re x`. The glued operator is the sum of the two.

* `isGluing_disjoint`: the relations between the gluing maps.
* **`orient_disjoint`**: with the complex orientations of the operators the orientation at the building is `h ∧ o(L₂) ⊕ o(L₁)`; the sign is `(-1)^{ind L₂ + 1}` with `ind L₂ = 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm

noncomputable section

namespace SFT.Orientation.Disjoint

open Chain (opOf J J_apply J_sq)

/-- The space `0`. -/
abbrev O := PUnit.{1}

/-- The operator of a floor without the constant at the free end. -/
def T₀ : FredholmOp (ℂ × O) ℂ := opOf (-LinearMap.fst ℝ ℂ O)

/-- There are no constraints. -/
def cut : ConstraintCut (0 : (ℂ × (ℂ × O)) →L[ℝ] O) (ℂ × (ℂ × O)) := ⟨punitE _, fun _ => rfl⟩

/-- The slice of the shifts, `Re x = 0`. -/
abbrev Slice := ℂ × ℝ

/-- The shift `(t, t)` and the slice. -/
def sliceE : (ℂ × (ℂ × O)) ≃L[ℝ] (ℝ × Slice) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun w => (w.2.1.re, (w.1 - w.2.1.re, w.2.1.im))
    invFun := fun y => (y.2.1 + y.1, (⟨y.1, y.2.2⟩, PUnit.unit))
    map_add' := fun _ _ => by simp only [Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im, Complex.ofReal_add, Prod.mk_add_mk]; ring_nf
    map_smul' := fun r w => by simp [mul_sub]
    left_inv := fun w => by simp
    right_inv := fun y => by simp }

/-- The shift of a floor. -/
def s₀ : ShiftSplit (cut.op (ContinuousLinearMap.id ℝ ℂ) T₀) ℝ Slice := ⟨sliceE, fun t => by
  change (0 + (t : ℂ)) + -(⟨t, 0⟩ : ℂ) = 0
  refine Complex.ext ?_ ?_ <;> simp⟩

/-- The variables of the glued surface: `((c₂, c₁), 0)` and `(x₂, x₁)`. -/
abbrev Glued := ((ℂ × ℂ) × O) × (ℂ × ℂ)

/-- The glued operator without the constants. -/
def S : FredholmOp (ℂ × ℂ) (ℂ × ℂ) := opOf (-LinearMap.id)

/-- The operator `0 → 0`. -/
def Φ : FredholmOp O O := opOf LinearMap.id

theorem isIso_Φ : IsIso Φ := ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

/-- There are no constraints on the glued surface. -/
def cut' : ConstraintCut (0 : (((ℂ × ℂ) × O) × (ℂ × ℂ)) →L[ℝ] (O × O)) Glued where
  toE := LinearEquiv.toContinuousLinearEquiv { toFun := fun w => (0, w), invFun := fun y => y.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  fst_eq _ := rfl

/-- The operator of the glued surface. -/
def D : FredholmOp Glued (ℂ × ℂ) := cut'.op (ContinuousLinearMap.fst ℝ (ℂ × ℂ) O) S

/-- The slice `Re x₁ = 0`. -/
abbrev Slice' := (ℂ × ℂ) × (ℂ × ℝ)

/-- The common shift and the slice. -/
def gluedE : Glued ≃L[ℝ] (ℝ × Slice') := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun w => (w.2.2.re, ((w.1.1.1 - w.2.2.re, w.1.1.2 - w.2.2.re), (w.2.1 - w.2.2.re, w.2.2.im)))
    invFun := fun y => (((y.2.1.1 + y.1, y.2.1.2 + y.1), PUnit.unit), (y.2.2.1 + y.1, ⟨y.1, y.2.2.2⟩))
    map_add' := fun _ _ => by simp only [Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im, Complex.ofReal_add, Prod.mk_add_mk]; ring_nf
    map_smul' := fun r w => by simp [mul_sub]
    left_inv := fun w => by simp
    right_inv := fun y => by simp }

/-- The shift of the glued surface. -/
def d : ShiftSplit D ℝ Slice' := ⟨gluedE, fun t => by
  change ((0 + t : ℂ), (0 + t : ℂ)) + -((0 + t : ℂ), (⟨t, 0⟩ : ℂ)) = 0
  refine Prod.ext ?_ ?_ <;> refine Complex.ext ?_ ?_ <;> simp⟩

/-- `((x₁, x₂), 0) ↦ ((x₂, x₁), 0)`. -/
def A₀ : ((ℂ × ℂ) × O) ≃L[ℝ] ((ℂ × ℂ) × O) := (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).prodCongr (ContinuousLinearEquiv.refl ℝ O)

/-- `(f₁, f₂) ↦ ((f₂, f₁), 0)`. -/
def Γ₀ : (ℂ × ℂ) ≃L[ℝ] ((ℂ × ℂ) × O) := LinearEquiv.toContinuousLinearEquiv { toFun := fun f => ((f.2, f.1), 0), invFun := fun y => (y.1.2, y.1.1), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- The parameter `h` raises the upper floor: `c₂` and `x₂` increase by `h`. -/
def A : (ℝ × (Slice × Slice)) ≃L[ℝ] (Slice' × O) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun w => (((w.2.1.1 + w.1, w.2.2.1), (⟨w.1, w.2.1.2⟩, w.2.2.2)), PUnit.unit)
    invFun := fun y => (y.1.2.1.re, ((y.1.1.1 - y.1.2.1.re, y.1.2.1.im), (y.1.1.2, y.1.2.2)))
    map_add' := fun _ _ => by
      refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl <;> refine Complex.ext ?_ ?_ <;> simp; ring
    map_smul' := fun _ _ => by
      refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl <;> refine Complex.ext ?_ ?_ <;> simp
    left_inv := fun _ => by simp
    right_inv := fun _ => by simp }

/-- The values at the building. -/
def Γ : (O × (ℂ × ℂ)) ≃L[ℝ] ((ℂ × ℂ) × O) := ContinuousLinearEquiv.prodComm ℝ O (ℂ × ℂ)

/-- The linearization at the building. -/
def T : FredholmOp (ℝ × (Slice × Slice)) (O × (ℂ × ℂ)) := prodOp (zK ℝ) (prodOp s₀.op s₀.op)

theorem near_Q : Near A₀ Γ₀ (matchOp T₀ T₀) (prodOp S Φ) := near_of_eq fun _ => rfl

theorem near_M : Near A Γ T (prodOp d.op Φ) := near_of_eq fun v => by
  obtain ⟨h, ⟨c₂, η₂⟩, c₁, η₁⟩ := v
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · change (c₂ + h + ((0 : ℝ) : ℂ)) + -((⟨h, η₂⟩ : ℂ) + ((0 : ℝ) : ℂ)) = (c₂ + ((0 : ℝ) : ℂ)) + -(⟨0, η₂⟩ : ℂ)
    refine Complex.ext ?_ ?_ <;> simp
  · rfl

/-- The level of the upper floor seen from the lower one. -/
def lev : Glued →L[ℝ] ℝ := LinearMap.toContinuousLinearMap { toFun := fun w => w.2.1.re - w.2.2.re, map_add' := fun _ _ => by simp; ring, map_smul' := fun _ _ => by simp [mul_sub] }

/-- The glued shift of the upper floor: `c₂ = 1`, `x₂ = 1`. -/
def up : Glued × O := ((((1, 0), 0), (1, 0)), 0)

/-- **All relations hold together**, as equalities. -/
theorem isGluing_disjoint : IsGluing s₀ s₀ d (ContinuousLinearEquiv.refl ℝ (ℝ × (Slice × Slice))) (ContinuousLinearEquiv.refl ℝ (O × (ℂ × ℂ))) cut' (.ofNear near_M) (.ofNear near_Q) (ContinuousLinearEquiv.refl ℝ Glued) (ContinuousLinearEquiv.refl ℝ Slice') (ContinuousLinearEquiv.refl ℝ (ℂ × ℂ))
    (ContinuousLinearEquiv.refl ℝ ((ℂ × ℂ) × O)) (ContinuousLinearEquiv.refl ℝ (O × O)) lev up where
  var_slice := fun ⟨⟨c₂, η₂⟩, c₁, η₁⟩ => by
    change ((c₂ + ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ), c₁ + ((0 : ℝ) : ℂ)), _) = ((c₂ + ((0 : ℝ) : ℂ), c₁ + ((0 : ℝ) : ℂ)), _)
    exact Prod.ext (by simp) rfl
  var_shift := rfl
  var_upper := by
    change (((1 : ℂ), (0 : ℂ)), _) = ((0 + ((1 : ℝ) : ℂ), (0 : ℂ)), _)
    exact Prod.ext (by simp) rfl
  con := fun _ => rfl
  onto := fun _ _ => ⟨0, rfl, rfl⟩
  lev_slice := fun y => by
    change ((⟨0, y.1.2⟩ : ℂ) + ((0 : ℝ) : ℂ)).re - (⟨0, y.2.2⟩ : ℂ).re = 0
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
  agree := fun t₂ t₁ ⟨⟨c₂, η₂⟩, c₁, η₁⟩ _ _ _ => by
    change ((0 + (t₁ : ℂ) + (t₂ - t₁) • (1 : ℂ) + ((⟨0, η₂⟩ : ℂ) + ((0 : ℝ) : ℂ)), (⟨t₁, 0⟩ : ℂ) + (t₂ - t₁) • (0 : ℂ) + ⟨0, η₁⟩), _) = (((⟨t₂, 0⟩ : ℂ) + ⟨0, η₂⟩, (⟨t₁, 0⟩ : ℂ) + ⟨0, η₁⟩), _)
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> refine Complex.ext ?_ ?_ <;> simp
  target := fun _ => rfl
  path := fun t => by
    let j : (Slice × Slice) →L[ℝ] ((ℂ × ℂ) × O) := ((ContinuousLinearMap.fst ℝ ℂ O ∘L ContinuousLinearMap.snd ℝ ℂ (ℂ × O) ∘L cut.incl ∘L s₀.incl ∘L ContinuousLinearMap.snd ℝ Slice Slice).prod (ContinuousLinearMap.fst ℝ ℂ O ∘L ContinuousLinearMap.snd ℝ ℂ (ℂ × O) ∘L cut.incl ∘L s₀.incl ∘L ContinuousLinearMap.fst ℝ Slice Slice)).prod 0
    exact isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.snd ℝ O (ℂ × ℂ) ∘L T.1 ∘L ContinuousLinearMap.inr ℝ ℝ (Slice × Slice) - ((stackValE ℂ ℂ).symm : (O × (ℂ × ℂ)) →L[ℝ] (ℂ × ℂ)) ∘L ContinuousLinearMap.inr ℝ O (ℂ × ℂ) ∘L (matchOp T₀ T₀).1 ∘L j)

/-- The operator of a floor on the slice is onto with a kernel of dimension one. -/
theorem par_s₀ : par s₀.op = 1 := by
  have h1 : LinearMap.range (s₀.op.1 : Slice →ₗ[ℝ] ℂ) = ⊤ := LinearMap.range_eq_top.2 fun y => ⟨(y, 0), by
    change y + ((0 : ℝ) : ℂ) + -(⟨0, 0⟩ : ℂ) = y
    have h : (⟨0, 0⟩ : ℂ) = 0 := rfl
    rw [h]; simp⟩
  have h2 : Subsingleton (Coker s₀.op) := Submodule.Quotient.subsingleton_iff.2 h1
  have h3 := LinearMap.finrank_range_add_finrank_ker (s₀.op.1 : Slice →ₗ[ℝ] ℂ)
  rw [h1, finrank_top, finrank_prod, Complex.finrank_real_complex, finrank_self] at h3
  have h4 : finrank ℝ (Ker s₀.op) = 1 := by change finrank ℝ (LinearMap.ker (s₀.op.1 : Slice →ₗ[ℝ] ℂ)) = 1; omega
  rw [par, h4, finrank_zero_of_subsingleton]

theorem J₂_sq (v : ℂ × ℂ) : J.prodMap J (J.prodMap J v) = -v := prodJ_sq' J_sq J_sq v

theorem O_sq (v : O) : (0 : O →L[ℝ] O) ((0 : O →L[ℝ] O) v) = -v := rfl

theorem T₀_J (v : ℂ × O) : T₀.1 (J.prodMap 0 v) = J (T₀.1 v) := (map_neg J v.1).symm

theorem S_J (v : ℂ × ℂ) : S.1 (J.prodMap J v) = J.prodMap J (S.1 v) := (map_neg (J.prodMap J) v).symm

/-- The complex orientation of the operator of a floor. -/
def q₀ : Or T₀ := cxOr (prodJ_sq' J_sq O_sq) J_sq T₀_J

/-- The gluing of the complex orientations of the two floors is the complex orientation, without a sign. -/
theorem map_Q : (PathNear.ofNear near_Q).map (stackMatchOr (vcx O_sq) q₀ q₀) = sgn 0 (sumRay (cxOr J₂_sq J₂_sq S_J) (unitOr isIso_Φ)) := by
  rw [PathNear.map_ofNear, sgn_of_even Even.zero]
  exact glue_match_cxOr near_Q isIso_Φ J_sq J_sq O_sq J_sq J_sq J₂_sq J₂_sq O_sq O_sq T₀_J T₀_J S_J (fun _ => rfl) (fun _ => rfl) fun _ => rfl

/-- **The orientation at the building, no common puncture.** `o` is the orientation of the glued operator, and `w` is glued to the orientation of the slice of `o`. Then `w = h ∧ o(L₂) ⊕ o(L₁)`: the sign is `(-1)^{ind L₂ + 1}`, and `ind L₂ = 1`. -/
theorem orient_disjoint (ε : Or (zK ℝ)) {κ₂ κ₁ : Or (zK ℂ)} {ν₂ ν₁ : Or (zK O)} {o : Or D}
    (ho : glue (near_id D) (constrOr cut' (ContinuousLinearMap.fst ℝ (ℂ × ℂ) O) (conjOr (ContinuousLinearEquiv.refl ℝ ((ℂ × ℂ) × O)) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (sumK (sumK κ₂ κ₁) (vcx O_sq))) (conjOr (ContinuousLinearEquiv.refl ℝ (O × O)) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (sumK ν₂ ν₁)) (cxOr J₂_sq J₂_sq S_J)) = o)
    {w : Or T} (hw : (PathNear.ofNear near_M).map w = sumRay (levelOr d ε o) (unitOr isIso_Φ)) :
    w = sumRay ε (sumRay (levelOr s₀ ε (constrOr cut (ContinuousLinearMap.id ℝ ℂ) κ₂ ν₂ q₀)) (levelOr s₀ ε (constrOr cut (ContinuousLinearMap.id ℝ ℂ) κ₁ ν₁ q₀))) := by
  have h := isGluing_disjoint.orient (near_id T) ε isIso_Φ (by rw [Complex.finrank_real_complex]; decide) (by rw [finrank_zero_of_subsingleton]; exact Even.zero) map_Q (near_id D) ho hw (near_id _) (glue_refl _ _)
  rw [par_s₀, sgn_of_even (by decide)] at h
  exact (glue_refl _ _).symm.trans h

end SFT.Orientation.Disjoint
