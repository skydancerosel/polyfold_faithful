import SFT.Orientation.ConstraintShift
import SFT.Orientation.ColumnOr
import SFT.Orientation.CutChange

/-!
# Constants, variations and shifts of a floor in another order

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4.

The operator of a floor has the variations of the complex structure and the asymptotic constants as columns, and it is restricted to the kernel of the constraints and to the slice of the shifts. For the gluing of two floors the constants at the interface have to stay with the sections, and those at the free ends belong to the
other columns. All these changes of the order keep the orientations.

* `ConstraintCut.regroup`, **`constrOr_regroup`**: an isomorphism of `V × E` which respects the constraints and the operator with its columns.
* **`constrOr_split`**: the constants `C × K` as columns of `D` are the constants `C` as additional variations and the operator `(y, k) ↦ D y + B k`, if `K` is even-dimensional.
* `ShiftSplit.reshift`, `levelOr_reshift`: other coordinates on the space of the shifts, for example `ℝ^I = ℝ` if `I` has one element.
* **`levelOr_split`**: all changes together, for the orientation of a floor with the constants of all punctures as columns.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm

noncomputable section

namespace SFT.Orientation

variable {E E' F V V' N X C K Y W W' L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [CompleteSpace C]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W'] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

/-! ## 1. Another form of the columns -/

variable {e : (V × E) →L[ℝ] N} {e' : (V' × E') →L[ℝ] N} (c : ConstraintCut e X) {B : V →L[ℝ] F} {B' : V' →L[ℝ] F} {D : FredholmOp E F} {D' : FredholmOp E' F} (b : (V × E) ≃L[ℝ] (V' × E'))

/-- The same kernel of the constraints, in the coordinates `V' × E'`. -/
def ConstraintCut.regroup (he : ∀ w, e' (b w) = e w) : ConstraintCut e' X := ⟨b.symm.trans c.toE, fun w => by
  change (c.toE (b.symm w)).1 = e' w
  rw [c.fst_eq, ← he, b.apply_symm_apply]⟩

theorem ConstraintCut.incl_regroup (he : ∀ w, e' (b w) = e w) (x : X) : (c.regroup b he).incl x = b (c.incl x) := rfl

variable {b} in
/-- The operators without the columns correspond up to an operator of finite rank. -/
theorem near_regroup (hb : ∀ w, plusOp B' D' (b w) = plusOp B D w) : Near b (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × F)) (prodOp (zK V) D) (prodOp (zK V') D') := by
  refine near_of_isCompact ?_
  have h : (prodOp (zK V') D').1 ∘L (b : (V × E) →L[ℝ] (V' × E')) - (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × F) : (PUnit.{1} × F) →L[ℝ] (PUnit.{1} × F)) ∘L (prodOp (zK V) D).1 =
      (ContinuousLinearMap.inr ℝ PUnit.{1} F ∘L B) ∘L ContinuousLinearMap.fst ℝ V E - ((ContinuousLinearMap.inr ℝ PUnit.{1} F ∘L B') ∘L ContinuousLinearMap.fst ℝ V' E') ∘L (b : (V × E) →L[ℝ] (V' × E')) := ContinuousLinearMap.ext fun w => by
    refine Prod.ext rfl ?_
    change D'.1 (b w).2 - D.1 w.2 = B w.1 - B' (b w).1
    have := hb w
    rw [plusOp_apply, plusOp_apply] at this
    rw [sub_eq_sub_iff_add_eq_add, add_comm, this]
  rw [h]
  have h1 := (isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.fst ℝ V E)).clm_comp (ContinuousLinearMap.inr ℝ PUnit.{1} F ∘L B)
  have h2 := ((isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.fst ℝ V' E')).clm_comp (ContinuousLinearMap.inr ℝ PUnit.{1} F ∘L B')).comp_clm (b : (V × E) →L[ℝ] (V' × E'))
  exact h1.sub h2

theorem ConstraintCut.regroup_op (he : ∀ w, e' (b w) = e w) (hb : ∀ w, plusOp B' D' (b w) = plusOp B D w) (x : X) : ((c.regroup b he).op B' D').1 (ContinuousLinearEquiv.refl ℝ X x) = ContinuousLinearEquiv.refl ℝ F ((c.op B D).1 x) := hb (c.incl x)

/-- **The orientation with constraints in other coordinates.** -/
theorem constrOr_regroup (he : ∀ w, e' (b w) = e w) (hb : ∀ w, plusOp B' D' (b w) = plusOp B D w) {κ : Or (zK V)} {κ' : Or (zK V')} (ν : Or (zK N)) {o : Or D} {o' : Or D'} (h : glue (near_regroup hb) (sumRay κ o) = sumRay κ' o') :
    conjOr (ContinuousLinearEquiv.refl ℝ X) (ContinuousLinearEquiv.refl ℝ F) (c.regroup_op b he hb) (constrOr c B κ ν o) = constrOr (c.regroup b he) B' κ' ν o' := by
  symm
  refine constrOr_eq_of ?_
  have n1 : Near (ContinuousLinearEquiv.refl ℝ X) (ContinuousLinearEquiv.refl ℝ F) (c.op B D) ((c.regroup b he).op B' D') := near_of_eq (c.regroup_op b he hb)
  rw [← h, ← glue_eq_conjOr n1]
  have h1 := glue_sum (near_id (zK N)) n1 ((near_id (zK N)).sum n1) ν (constrOr c B κ ν o)
  rw [glue_refl] at h1
  rw [← h1, constrOr_spec, glue_glue _ _ ((c.near B D).trans ((near_id (zK N)).sum n1)), glue_glue _ _ ((near_regroup hb).trans ((c.regroup b he).near B' D'))]
  refine glue_congr _ _ (fun w => ?_) (fun _ => rfl) _
  change c.toE w = c.toE (b.symm (b w))
  rw [b.symm_apply_apply]

/-! ## 2. The constants at the interface and at the free ends -/

variable (V C K Y) in
/-- `(v, ((c, k), y)) ↦ ((v, c), (y, k))`. -/
def splitE : (V × ((C × K) × Y)) ≃L[ℝ] ((V × C) × (Y × K)) :=
  ((ContinuousLinearEquiv.refl ℝ V).prodCongr (ContinuousLinearEquiv.prodAssoc ℝ C K Y)).trans ((ContinuousLinearEquiv.prodAssoc ℝ V C (K × Y)).symm.trans ((ContinuousLinearEquiv.refl ℝ (V × C)).prodCongr (ContinuousLinearEquiv.prodComm ℝ K Y)))

theorem splitE_apply (w : V × ((C × K) × Y)) : splitE V C K Y w = ((w.1, w.2.1.1), (w.2.2, w.2.1.2)) := rfl

variable {D₀ : FredholmOp Y F} (A : (C × K) →L[ℝ] F) {T : FredholmOp (Y × K) F}

theorem split_plusOp (hT : ∀ y k, T.1 (y, k) = D₀.1 y + A (0, k)) (w : V × ((C × K) × Y)) :
    plusOp (ContinuousLinearMap.coprod B (A ∘L ContinuousLinearMap.inl ℝ C K)) T (splitE V C K Y w) = plusOp B (colsOp A D₀) w := by
  rw [plusOp_apply, plusOp_apply, splitE_apply, colsOp_apply, hT]
  change B w.1 + A (w.2.1.1, 0) + (D₀.1 w.2.2 + A (0, w.2.1.2)) = B w.1 + (A w.2.1 + D₀.1 w.2.2)
  have h : A w.2.1 = A (w.2.1.1, 0) + A (0, w.2.1.2) := by rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [h]; abel

theorem near_split (hT : ∀ y k, T.1 (y, k) = D₀.1 y + A (0, k)) : Near (splitE V C K Y) (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × F)) (prodOp (zK V) (colsOp A D₀)) (prodOp (zK (V × C)) T) := by
  have h := split_plusOp (V := V) (B := 0) A hT
  exact near_regroup h

/-- The constants of the interface may stand behind the sections, if their space has even dimension. -/
theorem glue_ext_swap (hK : Even (finrank ℝ K)) (hx : IsExt D₀ T) (κK : Or (zK K)) (o : Or D₀) (h : Near ((ContinuousLinearEquiv.prodComm ℝ K Y).trans (ContinuousLinearEquiv.refl ℝ (Y × K))) ((ContinuousLinearEquiv.prodComm ℝ PUnit.{1} F).trans (unitE F)) (prodOp (zK K) D₀) T) :
    glue h (sumRay κK o) = extOr hx o κK := by
  have s1 : ∀ v, (prodOp D₀ (zK K)).1 (ContinuousLinearEquiv.prodComm ℝ K Y v) = ContinuousLinearEquiv.prodComm ℝ PUnit.{1} F ((prodOp (zK K) D₀).1 v) := fun _ => rfl
  rw [← glue_glue (near_of_eq s1) (near_ext hx) h, glue_eq_conjOr _ s1, sumRay_swap s1, par_zK, sgn_of_even (hK.mul_right _), extOr]

/-- The orientation of `V × ((C × K) × Y)` in the coordinates `(V × C) × (Y × K)`. -/
theorem glue_split (hK : Even (finrank ℝ K)) (hT : ∀ y k, T.1 (y, k) = D₀.1 y + A (0, k)) (hx : IsExt D₀ T) (κ : Or (zK V)) (κC : Or (zK C)) (κK : Or (zK K)) (o : Or D₀) :
    glue (near_split A hT) (sumRay κ (colsOr A (sumK κC κK) o)) = sumRay (sumK κ κC) (extOr hx o κK) := by
  have a1 := (near_id (zK V)).sum (near_cols A D₀)
  have b1 := near_of_eq (assocK_spec (K := C) (V := K) D₀)
  have b2 : Near (ContinuousLinearEquiv.prodComm ℝ K Y) (ContinuousLinearEquiv.prodComm ℝ PUnit.{1} F) (prodOp (zK K) D₀) (prodOp D₀ (zK K)) := near_of_eq fun _ => rfl
  have b3 := b2.trans (near_ext hx)
  have b6 := (near_id (zK C)).sum b3
  have b7 := b1.trans b6
  have b4 := (near_id (zK V)).sum b7
  have b8 := near_of_eq (assocK_spec (K := V) (V := C) T)
  have e4 : glue b7 (sumRay (sumK κC κK) o) = sumRay κC (extOr hx o κK) := by
    rw [← glue_glue b1 b6 b7, glue_eq_conjOr b1 (assocK_spec D₀), conjOr_assocK, glue_sum (near_id (zK C)) b3 b6, glue_refl, glue_ext_swap hK hx κK o b3]
  have e5 : glue b8 (sumRay (sumK κ κC) (extOr hx o κK)) = sumRay κ (sumRay κC (extOr hx o κK)) := by rw [glue_eq_conjOr b8 (assocK_spec T), conjOr_assocK]
  have e3 : glue a1 (sumRay κ (sumRay (sumK κC κK) o)) = sumRay κ (colsOr A (sumK κC κK) o) := by rw [glue_sum (near_id (zK V)) (near_cols A D₀) a1, glue_refl, colsOr]
  refine glue_injective b8 ?_
  rw [e5, ← e4, ← e3, glue_glue a1 (near_split A hT) (a1.trans (near_split A hT)), glue_glue (a1.trans (near_split A hT)) b8 ((a1.trans (near_split A hT)).trans b8)]
  have e6 := glue_sum (near_id (zK V)) b7 b4 κ (sumRay (sumK κC κK) o)
  rw [glue_refl] at e6
  rw [← e6]
  refine glue_congr ((a1.trans (near_split A hT)).trans b8) b4 (fun w => ?_) (fun f => ?_) _
  · obtain ⟨v, ⟨c, k⟩, y⟩ := w
    rfl
  · obtain ⟨p, q, f⟩ := f
    rfl

/-- **The constants `C` of the free ends are moved to the variations**, the constants `K` at the interface stay with the operator. There is no sign, since `K` has even dimension. -/
theorem constrOr_split {e : (V × ((C × K) × Y)) →L[ℝ] N} (c : ConstraintCut e X) (hK : Even (finrank ℝ K)) (hT : ∀ y k, T.1 (y, k) = D₀.1 y + A (0, k)) (hx : IsExt D₀ T) (κ : Or (zK V)) (κC : Or (zK C)) (κK : Or (zK K)) (ν : Or (zK N)) (o : Or D₀)
    (he : ∀ w, (e ∘L ((splitE V C K Y).symm : ((V × C) × (Y × K)) →L[ℝ] (V × ((C × K) × Y)))) (splitE V C K Y w) = e w) :
    conjOr (ContinuousLinearEquiv.refl ℝ X) (ContinuousLinearEquiv.refl ℝ F) (c.regroup_op (splitE V C K Y) he (split_plusOp A hT)) (constrOr c B κ ν (colsOr A (sumK κC κK) o)) =
      constrOr (c.regroup (splitE V C K Y) he) (ContinuousLinearMap.coprod B (A ∘L ContinuousLinearMap.inl ℝ C K)) (sumK κ κC) ν (extOr hx o κK) :=
  constrOr_regroup c (splitE V C K Y) he (split_plusOp A hT) ν (glue_split A hK hT hx κ κC κK o)

/-! ## 3. The space of the shifts -/

variable {R : FredholmOp X F} (d : ShiftSplit R W L) (ρ : W ≃L[ℝ] W')

/-- Other coordinates on the space of the shifts. -/
def ShiftSplit.reshift : ShiftSplit R W' L := ⟨d.toE.trans (ρ.prodCongr (ContinuousLinearEquiv.refl ℝ L)), fun w => d.zero (ρ.symm w)⟩

theorem ShiftSplit.incl_reshift (y : L) : (d.reshift ρ).incl y = d.incl y := by
  change d.toE.symm (ρ.symm 0, y) = d.toE.symm (0, y); rw [map_zero]

theorem ShiftSplit.shift_reshift (w : W) : (d.reshift ρ).shift (ρ w) = d.shift w := by
  change d.toE.symm (ρ.symm (ρ w), 0) = d.toE.symm (w, 0); rw [ρ.symm_apply_apply]

theorem ShiftSplit.reshift_op (y : L) : (d.reshift ρ).op.1 (ContinuousLinearEquiv.refl ℝ L y) = ContinuousLinearEquiv.refl ℝ F (d.op.1 y) := congrArg R.1 (d.incl_reshift ρ y)

theorem levelOr_reshift (τ : Or (zK W)) (r : Or R) :
    conjOr (ContinuousLinearEquiv.refl ℝ L) (ContinuousLinearEquiv.refl ℝ F) (d.reshift_op ρ) (levelOr d τ r) = levelOr (d.reshift ρ) (conjOr ρ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv ρ) τ) r := by
  symm
  refine levelOr_eq_of ?_
  have n1 := near_of_eq (d.reshift_op ρ)
  have n2 := near_of_eq (zK_equiv ρ)
  rw [← glue_eq_conjOr n1, ← glue_eq_conjOr n2, ← glue_sum n2 n1 (n2.sum n1), levelOr_spec, ← glue_eq_conjOr (near_of_eq d.intertwines), ← glue_eq_conjOr (near_of_eq (d.reshift ρ).intertwines), glue_glue _ _ ((near_of_eq d.intertwines).trans (n2.sum n1))]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

/-! ## 4. A floor -/

/-- The same shifts for an operator with the same values. -/
def ShiftSplit.same {R' : FredholmOp X F} (h : ∀ x, R'.1 (ContinuousLinearEquiv.refl ℝ X x) = ContinuousLinearEquiv.refl ℝ F (R.1 x)) : ShiftSplit R' W L := ⟨d.toE, fun w => (h _).trans (d.zero w)⟩

theorem ShiftSplit.same_op {R' : FredholmOp X F} (h : ∀ x, R'.1 (ContinuousLinearEquiv.refl ℝ X x) = ContinuousLinearEquiv.refl ℝ F (R.1 x)) (y : L) : (d.same h).op.1 (ContinuousLinearEquiv.refl ℝ L y) = ContinuousLinearEquiv.refl ℝ F (d.op.1 y) := h (d.incl y)

theorem levelOr_same {R' : FredholmOp X F} (h : ∀ x, R'.1 (ContinuousLinearEquiv.refl ℝ X x) = ContinuousLinearEquiv.refl ℝ F (R.1 x)) (τ : Or (zK W)) (r : Or R) :
    conjOr (ContinuousLinearEquiv.refl ℝ L) (ContinuousLinearEquiv.refl ℝ F) (d.same_op h) (levelOr d τ r) = levelOr (d.same h) τ (conjOr (ContinuousLinearEquiv.refl ℝ X) (ContinuousLinearEquiv.refl ℝ F) h r) := by
  obtain rfl : R' = R := Subtype.ext (ContinuousLinearMap.ext h)
  rw [conjOr_refl h r]
  exact conjOr_refl (T := d.op) (d.same_op h) _

variable {C₀ : Type*} [NormedAddCommGroup C₀] [NormedSpace ℝ C₀] [FiniteDimensional ℝ C₀] [CompleteSpace C₀] (γ : C₀ ≃L[ℝ] (C × K)) (A₀ : C₀ →L[ℝ] F)

variable (V Y) in
/-- `(v, (c₀, y)) ↦ ((v, c), (y, k))`, `γ c₀ = (c, k)`. -/
def sortConst : (V × (C₀ × Y)) ≃L[ℝ] ((V × C) × (Y × K)) := ((ContinuousLinearEquiv.refl ℝ V).prodCongr (γ.prodCongr (ContinuousLinearEquiv.refl ℝ Y))).trans (splitE V C K Y)

variable {DM : FredholmOp (C₀ × Y) F}

theorem sortConst_plusOp (hM : ∀ w, DM.1 (ContinuousLinearEquiv.refl ℝ (C₀ × Y) w) = ContinuousLinearEquiv.refl ℝ F ((colsOp A₀ D₀).1 w)) (hT : ∀ y k, T.1 (y, k) = D₀.1 y + (A₀ ∘L (γ.symm : (C × K) →L[ℝ] C₀)) (0, k)) (w : V × (C₀ × Y)) :
    plusOp (ContinuousLinearMap.coprod B ((A₀ ∘L (γ.symm : (C × K) →L[ℝ] C₀)) ∘L ContinuousLinearMap.inl ℝ C K)) T (sortConst V Y γ w) = plusOp B DM w := by
  have h1 := split_plusOp (B := B) (A₀ ∘L (γ.symm : (C × K) →L[ℝ] C₀)) hT ((ContinuousLinearEquiv.refl ℝ V).prodCongr (γ.prodCongr (ContinuousLinearEquiv.refl ℝ Y)) w)
  refine h1.trans ?_
  rw [plusOp_apply, plusOp_apply]
  refine congrArg (B w.1 + ·) (Eq.trans ?_ (hM w.2).symm)
  change A₀ (γ.symm (γ w.2.1)) + D₀.1 w.2.2 = A₀ w.2.1 + D₀.1 w.2.2
  rw [γ.symm_apply_apply]

theorem near_sortConst (hM : ∀ w, DM.1 (ContinuousLinearEquiv.refl ℝ (C₀ × Y) w) = ContinuousLinearEquiv.refl ℝ F ((colsOp A₀ D₀).1 w)) (hT : ∀ y k, T.1 (y, k) = D₀.1 y + (A₀ ∘L (γ.symm : (C × K) →L[ℝ] C₀)) (0, k)) :
    Near (sortConst V Y γ) (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × F)) (prodOp (zK V) DM) (prodOp (zK (V × C)) T) := by
  have h := sortConst_plusOp (V := V) (B := 0) γ A₀ hM hT
  exact near_regroup h

theorem glue_sortConst (hK : Even (finrank ℝ K)) (hM : ∀ w, DM.1 (ContinuousLinearEquiv.refl ℝ (C₀ × Y) w) = ContinuousLinearEquiv.refl ℝ F ((colsOp A₀ D₀).1 w)) (hT : ∀ y k, T.1 (y, k) = D₀.1 y + (A₀ ∘L (γ.symm : (C × K) →L[ℝ] C₀)) (0, k)) (hx : IsExt D₀ T) (κ : Or (zK V))
    {κ₀ : Or (zK C₀)} {κC : Or (zK C)} {κK : Or (zK K)} (hκ : conjOr γ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv γ) κ₀ = sumK κC κK) (o : Or D₀) :
    glue (near_sortConst (V := V) γ A₀ hM hT) (sumRay κ (conjOr (ContinuousLinearEquiv.refl ℝ (C₀ × Y)) (ContinuousLinearEquiv.refl ℝ F) hM (colsOr A₀ κ₀ o))) = sumRay (sumK κ κC) (extOr hx o κK) := by
  have m1 := near_of_eq hM
  have m2 := near_cols_tri γ (near_refl (Cpt.refl D₀)) 0 A₀ (A₀ ∘L (γ.symm : (C × K) →L[ℝ] C₀))
  have m3 := m1.symm.trans m2
  have m4 := (near_id (zK V)).sum m3
  have m5 := near_split (V := V) (A₀ ∘L (γ.symm : (C × K) →L[ℝ] C₀)) hT
  have h2 := glue_cols_tri γ (near_refl (Cpt.refl D₀)) 0 A₀ (A₀ ∘L (γ.symm : (C × K) →L[ℝ] C₀)) κ₀ o
  rw [glue_refl, hκ] at h2
  have h3 : glue m3 (conjOr (ContinuousLinearEquiv.refl ℝ (C₀ × Y)) (ContinuousLinearEquiv.refl ℝ F) hM (colsOr A₀ κ₀ o)) = colsOr (A₀ ∘L (γ.symm : (C × K) →L[ℝ] C₀)) (sumK κC κK) o := by
    rw [← glue_eq_conjOr m1 hM, ← glue_glue m1.symm m2 m3, glue_symm_glue, h2]
  have h4 := glue_sum (near_id (zK V)) m3 m4 κ (conjOr (ContinuousLinearEquiv.refl ℝ (C₀ × Y)) (ContinuousLinearEquiv.refl ℝ F) hM (colsOr A₀ κ₀ o))
  rw [glue_refl, h3] at h4
  rw [← glue_split (A₀ ∘L (γ.symm : (C × K) →L[ℝ] C₀)) hK hT hx κ κC κK o, ← h4, glue_glue m4 m5 (m4.trans m5)]
  refine glue_congr _ _ (fun w => ?_) (fun _ => rfl) _
  refine congrArg (splitE V C K Y) (Prod.ext rfl ?_)
  exact Prod.ext rfl (add_zero w.2.2).symm

/-- **The orientation of a floor in the form for the gluing.** On the left the constants `C₀` of all punctures are columns next to the sections, `V` are the variations, `W` the shifts. On the right the constants `C` of the free ends stand with the variations, the constants `K` at the interface with the sections, and the shifts are read in `W'`.
The space `{e = 0, ℓ = 0}` and its orientation are the same, if `K` has even dimension. -/
theorem levelOr_split {e : (V × (C₀ × Y)) →L[ℝ] N} (c : ConstraintCut e X) (d : ShiftSplit (c.op B DM) W L) (ρ : W ≃L[ℝ] W') (hK : Even (finrank ℝ K)) (hM : ∀ w, DM.1 (ContinuousLinearEquiv.refl ℝ (C₀ × Y) w) = ContinuousLinearEquiv.refl ℝ F ((colsOp A₀ D₀).1 w))
    (hT : ∀ y k, T.1 (y, k) = D₀.1 y + (A₀ ∘L (γ.symm : (C × K) →L[ℝ] C₀)) (0, k)) (hx : IsExt D₀ T) {b : (V × (C₀ × Y)) ≃L[ℝ] ((V × C) × (Y × K))} (hs : b = sortConst V Y γ) {e' : ((V × C) × (Y × K)) →L[ℝ] N} (he : ∀ w, e' (b w) = e w) {B' : (V × C) →L[ℝ] F} (hB : B' = ContinuousLinearMap.coprod B ((A₀ ∘L (γ.symm : (C × K) →L[ℝ] C₀)) ∘L ContinuousLinearMap.inl ℝ C K))
    (τ : Or (zK W)) (κ : Or (zK V)) {κ₀ : Or (zK C₀)} {κC : Or (zK C)} {κK : Or (zK K)} (hκ : conjOr γ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv γ) κ₀ = sumK κC κK) (ν : Or (zK N)) (o : Or D₀) {q : Or DM}
    (hq : q = conjOr (ContinuousLinearEquiv.refl ℝ (C₀ × Y)) (ContinuousLinearEquiv.refl ℝ F) hM (colsOr A₀ κ₀ o)) :
    ∃ (d' : ShiftSplit ((c.regroup b he).op B' T) W' L) (h : ∀ y, d'.op.1 (ContinuousLinearEquiv.refl ℝ L y) = ContinuousLinearEquiv.refl ℝ F (d.op.1 y)), (∀ x, d'.toE x = (ρ (d.toE x).1, (d.toE x).2)) ∧
      conjOr (ContinuousLinearEquiv.refl ℝ L) (ContinuousLinearEquiv.refl ℝ F) h (levelOr d τ (constrOr c B κ ν q)) = levelOr d' (conjOr ρ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv ρ) τ) (constrOr (c.regroup b he) B' (sumK κ κC) ν (extOr hx o κK)) := by
  have hb : ∀ w, plusOp B' T (b w) = plusOp B DM w := fun w => by rw [hB, hs]; exact sortConst_plusOp γ A₀ hM hT w
  have ho : glue (near_regroup hb) (sumRay κ q) = sumRay (sumK κ κC) (extOr hx o κK) := by
    rw [← glue_sortConst (V := V) γ A₀ hK hM hT hx κ hκ o, hq]
    exact glue_congr _ _ (fun w => by rw [hs]) (fun _ => rfl) _
  have hr := c.regroup_op b he hb
  have h1 := constrOr_regroup c b he hb ν ho
  refine ⟨(d.same hr).reshift ρ, fun y => ((d.same hr).reshift_op ρ y).trans (d.same_op hr y), fun _ => rfl, ?_⟩
  rw [← h1, ← levelOr_reshift, ← levelOr_same]
  exact (conjOr_conjOr_congr _ _ _ (fun _ => rfl) (fun _ => rfl) _).symm

end SFT.Orientation
