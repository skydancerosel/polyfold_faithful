import SFT.Orientation.ConstraintPoints
import SFT.Orientation.SpliceLaws

/-!
# The shift, sums of components, and examples

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

The shifts in the `ℝ`-direction, one for each floor of a building, lie in the kernel of the linearized operator. In a chart the levels `ℓ` of the floors are fixed, so that the operator of the chart is the restriction to a complement `L` of the shifts. The orientation of the shifts is written first, `r = τ ⊕ levelOr τ r`.

* `ShiftSplit T W L`: a splitting `X ≃ W × L` of the domain of `T`, for which `T` is zero on `W`; `ShiftSplit.ofLevel`: the splitting given by the shifts `s : W → X` and the levels `ℓ : X → W`, `ℓ ∘ s = id`, `L = ker ℓ`.
* **`levelOr`**: the orientation of `T | L`; **`levelOr_natural`**: it is natural, and it depends only on the shifts, not on the choice of the levels; **`isOrn_levelOr`**: it is continuous along families.
* **`constrOr_sum`**: `constrOr` for a disjoint union of two domains, with the sign `(-1)^{dim N₂ · ind (D₁⁺ | ker e₁) + dim V₂ · ind D₁}`; **`constrOr_sum_of_even`**: there is no sign if `V₂` and `N₂` have even dimension.
* **`constrOr_cylinder`**: the model of a trivial cylinder. The kernel `K` of `D` consists of the constants, there are no parameters, and one point with a constraint `a : K ≃ N`. If `N` has the orientation of `K`, the isomorphism `D⁺ | ker e : 0 → 0` has the orientation `1`.
* `constrOr_points_line`: an example with `K = M = ℝ` and `a = -1`. There the orientation of `M` has to be the opposite one; in dimension two `-1` keeps the orientation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {F W X X' L L' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']

/-! ## 1. The shift -/

/-- **A splitting `X ≃ W × L` for which `T` is zero on `W`.** `W` are the shifts, one for each floor; the first component is the level. -/
structure ShiftSplit (T : FredholmOp X F) (W L : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup L] [NormedSpace ℝ L] where
  toE : X ≃L[ℝ] (W × L)
  zero : ∀ w, T.1 (toE.symm (w, 0)) = 0

namespace ShiftSplit

variable {T : FredholmOp X F} (d : ShiftSplit T W L)

/-- The inclusion `L → X`. -/
def incl : L →L[ℝ] X := (d.toE.symm : (W × L) →L[ℝ] X) ∘L .inr ℝ W L

/-- The shifts `W → X`. -/
def shift : W →L[ℝ] X := (d.toE.symm : (W × L) →L[ℝ] X) ∘L .inl ℝ W L

theorem shift_add_incl (x : X) : d.shift (d.toE x).1 + d.incl (d.toE x).2 = x := by
  change d.toE.symm ((d.toE x).1, 0) + d.toE.symm (0, (d.toE x).2) = x
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]; exact d.toE.symm_apply_apply x

theorem toE_incl (y : L) : d.toE (d.incl y) = (0, y) := d.toE.apply_symm_apply _

theorem toE_shift (w : W) : d.toE (d.shift w) = (w, 0) := d.toE.apply_symm_apply _

theorem apply_incl (x : X) : T.1 (d.incl (d.toE x).2) = T.1 x := by
  conv_rhs => rw [← d.shift_add_incl x, map_add]
  rw [show T.1 (d.shift (d.toE x).1) = 0 from d.zero _, zero_add]

theorem isFredholm : (T.1 ∘L d.incl).IsFredholm := by
  refine isFredholm_of_zero_prodMap (N := W) ?_
  refine (congrArg ContinuousLinearMap.IsFredholm (ContinuousLinearMap.ext fun w => ?_)).mp (conjOp d.toE (punitE F) T).2
  obtain ⟨x, rfl⟩ := d.toE.surjective w
  rw [conjOp_spec]
  exact Prod.ext rfl (d.apply_incl x).symm

/-- **The restriction of `T` to `L`.** -/
def op : FredholmOp L F := ⟨T.1 ∘L d.incl, d.isFredholm⟩

theorem intertwines (x : X) : (prodOp (zK W) d.op).1 (d.toE x) = punitE F (T.1 x) := Prod.ext rfl (d.apply_incl x)

/-- The splitting given by the shifts `s : W → X` and the levels `ℓ : X → W`, with `ℓ ∘ s = id`; `L = ker ℓ`. -/
def ofLevel (T : FredholmOp X F) (s : W →L[ℝ] X) (l : X →L[ℝ] W) (h : ∀ w, l (s w) = w) (hs : ∀ w, T.1 (s w) = 0) : ShiftSplit T W (LinearMap.ker (l : X →ₗ[ℝ] W)) where
  toE := ContinuousLinearEquiv.equivOfInverse (l.prod ((ContinuousLinearMap.id ℝ X - s ∘L l).codRestrict _ fun x => by change l (x - s (l x)) = 0; rw [map_sub, h, sub_self]))
    (s ∘L .fst ℝ W _ + (LinearMap.ker (l : X →ₗ[ℝ] W)).subtypeL ∘L .snd ℝ W _) (fun x => add_sub_cancel (s (l x)) x) fun q => by
      have h0 : l (q.2 : X) = 0 := q.2.2
      have h1 : l (s q.1 + q.2) = q.1 := by rw [map_add, h, h0, add_zero]
      refine Prod.ext h1 (Subtype.ext ?_)
      change s q.1 + (q.2 : X) - s (l (s q.1 + q.2)) = q.2
      rw [h1, add_sub_cancel_left]
  zero w := by change T.1 (s w + 0) = 0; rw [add_zero, hs]

theorem ofLevel_shift (T : FredholmOp X F) (s : W →L[ℝ] X) (l : X →L[ℝ] W) (h : ∀ w, l (s w) = w) (hs : ∀ w, T.1 (s w) = 0) (w : W) : (ofLevel T s l h hs).shift w = s w := add_zero _

theorem ofLevel_incl (T : FredholmOp X F) (s : W →L[ℝ] X) (l : X →L[ℝ] W) (h : ∀ w, l (s w) = w) (hs : ∀ w, T.1 (s w) = 0) (y : LinearMap.ker (l : X →ₗ[ℝ] W)) : (ofLevel T s l h hs).incl y = y := by
  change s 0 + (y : X) = y; rw [map_zero, zero_add]

variable {T' : FredholmOp X' F} (d' : ShiftSplit T' W L') (φ : X ≃L[ℝ] X')

/-- The isomorphism `L ≃ L'` induced by an isomorphism `φ : X ≃ X'` which commutes with the shifts: `X / W ≃ X' / W`. -/
def trans (hs : ∀ w, φ (d.shift w) = d'.shift w) : L ≃L[ℝ] L' :=
  ContinuousLinearEquiv.equivOfInverse (.snd ℝ W L' ∘L (d'.toE : X' →L[ℝ] (W × L')) ∘L (φ : X →L[ℝ] X') ∘L d.incl) (.snd ℝ W L ∘L (d.toE : X →L[ℝ] (W × L)) ∘L (φ.symm : X' →L[ℝ] X) ∘L d'.incl)
    (fun y => by
      change (d.toE (φ.symm (d'.incl (d'.toE (φ (d.incl y))).2))).2 = y
      have h1 : d'.incl (d'.toE (φ (d.incl y))).2 = φ (d.incl y - d.shift (d'.toE (φ (d.incl y))).1) := by rw [map_sub, hs, eq_sub_iff_add_eq', d'.shift_add_incl]
      rw [h1, φ.symm_apply_apply, map_sub, d.toE_incl, d.toE_shift]; exact sub_zero _)
    fun y => by
      change (d'.toE (φ (d.incl (d.toE (φ.symm (d'.incl y))).2))).2 = y
      have h1 : d.incl (d.toE (φ.symm (d'.incl y))).2 = φ.symm (d'.incl y) - d.shift (d.toE (φ.symm (d'.incl y))).1 := by rw [eq_sub_iff_add_eq', d.shift_add_incl]
      rw [h1, map_sub, hs, φ.apply_symm_apply, map_sub, d'.toE_incl, d'.toE_shift]; exact sub_zero _

theorem trans_apply (hs : ∀ w, φ (d.shift w) = d'.shift w) (y : L) : d.trans d' φ hs y = (d'.toE (φ (d.incl y))).2 := rfl

theorem trans_op (hs : ∀ w, φ (d.shift w) = d'.shift w) (h : ∀ x, T'.1 (φ x) = ContinuousLinearEquiv.refl ℝ F (T.1 x)) (y : L) : d'.op.1 (d.trans d' φ hs y) = ContinuousLinearEquiv.refl ℝ F (d.op.1 y) :=
  (d'.apply_incl (φ (d.incl y))).trans (h _)

end ShiftSplit

section Level

variable {T : FredholmOp X F} (d : ShiftSplit T W L)

/-- **The orientation of `T | L`**: `τ ⊕ levelOr τ r = r`, the shifts are written first. -/
def levelOr (τ : Or (zK W)) (r : Or T) : Or d.op := (exists_unique_sumRay_right τ (conjOr d.toE (punitE F) d.intertwines r)).choose

theorem levelOr_spec (τ : Or (zK W)) (r : Or T) : sumRay τ (levelOr d τ r) = conjOr d.toE (punitE F) d.intertwines r := (exists_unique_sumRay_right τ (conjOr d.toE (punitE F) d.intertwines r)).choose_spec.1

variable {d} in
theorem levelOr_eq_of {τ : Or (zK W)} {r : Or T} {q : Or d.op} (h : sumRay τ q = conjOr d.toE (punitE F) d.intertwines r) : levelOr d τ r = q :=
  ((exists_unique_sumRay_right τ (conjOr d.toE (punitE F) d.intertwines r)).choose_spec.2 q h).symm

theorem levelOr_sgn (τ : Or (zK W)) (r : Or T) (n : ℕ) : levelOr d τ (sgn n r) = sgn n (levelOr d τ r) := levelOr_eq_of (by rw [sumRay_sgn_right, conjOr_sgn, levelOr_spec])

/-- `(w, y) ↦ (w + α y, ψ y)`. -/
def shearLevel (ψ : L ≃L[ℝ] L') (α : L →L[ℝ] W) : (W × L) ≃L[ℝ] (W × L') :=
  ContinuousLinearEquiv.equivOfInverse ((ContinuousLinearMap.fst ℝ W L + α ∘L .snd ℝ W L).prod ((ψ : L →L[ℝ] L') ∘L .snd ℝ W L)) ((ContinuousLinearMap.fst ℝ W L' - (α ∘L (ψ.symm : L' →L[ℝ] L)) ∘L .snd ℝ W L').prod ((ψ.symm : L' →L[ℝ] L) ∘L .snd ℝ W L'))
    (fun v => Prod.ext (by change v.1 + α v.2 - α (ψ.symm (ψ v.2)) = v.1; rw [ψ.symm_apply_apply, add_sub_cancel_right]) (ψ.symm_apply_apply v.2))
    fun v => Prod.ext (by change v.1 - α (ψ.symm v.2) + α (ψ.symm v.2) = v.1; rw [sub_add_cancel]) (ψ.apply_symm_apply v.2)

theorem shearLevel_spec (ψ : L ≃L[ℝ] L') (α : L →L[ℝ] W) {S : FredholmOp L F} {S' : FredholmOp L' F} (h : ∀ y, S'.1 (ψ y) = ContinuousLinearEquiv.refl ℝ F (S.1 y)) (v : W × L) :
    (prodOp (zK W) S').1 (shearLevel ψ α v) = ContinuousLinearEquiv.refl ℝ (PUnit.{1} × F) ((prodOp (zK W) S).1 v) := Prod.ext rfl (h v.2)

theorem conjOr_shearLevel (ψ : L ≃L[ℝ] L') (α : L →L[ℝ] W) {S : FredholmOp L F} {S' : FredholmOp L' F} (h : ∀ y, S'.1 (ψ y) = ContinuousLinearEquiv.refl ℝ F (S.1 y)) (τ : Or (zK W)) (r : Or S) :
    conjOr (shearLevel ψ α) (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × F)) (shearLevel_spec ψ α h) (sumRay τ r) = sumRay τ (conjOr ψ (ContinuousLinearEquiv.refl ℝ F) h r) := by
  have cs : Continuous fun t : I => (t : ℝ) • α := continuous_subtype_val.smul continuous_const
  have c1 : Continuous fun t : I => (shearLevel ψ ((t : ℝ) • α) : (W × L) →L[ℝ] (W × L')) := continuous_prodL (continuous_const.add (cs.clm_comp continuous_const)) continuous_const
  have h1 := glue_eq_of_path (T := prodOp (zK W) S) (S := prodOp (zK W) S') (fun t : I => shearLevel ψ ((t : ℝ) • α)) (fun _ => ContinuousLinearEquiv.refl ℝ (PUnit.{1} × F)) c1 continuous_const
    (continuous_iff_continuousAt.2 fun t => continuousAt_symm c1.continuousAt) (fun t => near_of_eq (shearLevel_spec ψ _ h)) (sumRay τ r)
  have n0 : ∀ v, (zK W).1 (ContinuousLinearEquiv.refl ℝ W v) = ContinuousLinearEquiv.refl ℝ PUnit.{1} ((zK W).1 v) := fun _ => rfl
  have p0 : ∀ v, (prodOp (zK W) S').1 ((ContinuousLinearEquiv.refl ℝ W).prodCongr ψ v) = (ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ F) ((prodOp (zK W) S).1 v) := fun v => Prod.ext rfl (h v.2)
  have h2 := conj_sumRay _ _ n0 _ _ h p0 τ r
  rw [conjOr_refl, ← glue_eq_conjOr (near_of_eq p0)] at h2
  rw [← h2, ← glue_eq_conjOr (near_of_eq (shearLevel_spec ψ α h))]
  refine (glue_congr _ _ (fun v => ?_) (fun _ => rfl) _).trans (h1.symm.trans (glue_congr _ _ (fun v => ?_) (fun _ => rfl) _))
  · change (v.1 + α v.2, ψ v.2) = (v.1 + (1 : ℝ) • α v.2, ψ v.2); rw [one_smul]
  · change (v.1 + (0 : ℝ) • α v.2, ψ v.2) = (v.1, ψ v.2); rw [zero_smul, add_zero]

/-- **The orientation of `T | L` is natural, and it depends only on the shifts**: if `φ : X ≃ X'` takes `T` to `T'` and the shifts to the shifts, then the induced isomorphism `L ≃ L'` takes `levelOr` to `levelOr`. For `X = X'`, `φ = id` this is the independence of the levels `ℓ`, for example of the anchors. -/
theorem levelOr_natural {T' : FredholmOp X' F} (d' : ShiftSplit T' W L') (φ : X ≃L[ℝ] X') (hs : ∀ w, φ (d.shift w) = d'.shift w) (h : ∀ x, T'.1 (φ x) = ContinuousLinearEquiv.refl ℝ F (T.1 x)) (τ : Or (zK W)) (r : Or T) :
    conjOr (d.trans d' φ hs) (ContinuousLinearEquiv.refl ℝ F) (d.trans_op d' φ hs h) (levelOr d τ r) = levelOr d' τ (conjOr φ (ContinuousLinearEquiv.refl ℝ F) h r) := by
  refine (levelOr_eq_of ?_).symm
  let α : L →L[ℝ] W := .fst ℝ W L' ∘L (d'.toE : X' →L[ℝ] (W × L')) ∘L (φ : X →L[ℝ] X') ∘L d.incl
  have h3 : ∀ x, (prodOp (zK W) d'.op).1 ((φ.trans d'.toE) x) = punitE F (T.1 x) := fun x => (d'.intertwines (φ x)).trans (congrArg (punitE F) (h x))
  rw [← conjOr_shearLevel _ α (d.trans_op d' φ hs h), levelOr_spec, conjOr_conjOr_congr d.intertwines (shearLevel_spec _ α (d.trans_op d' φ hs h)) h3 (fun x => ?_) (fun _ => rfl), conjOr_conjOr_congr h d'.intertwines h3 (fun _ => rfl) (fun _ => rfl)]
  have h4 : d'.toE (φ x) = d'.toE (d'.shift (d.toE x).1) + d'.toE (φ (d.incl (d.toE x).2)) := by rw [← map_add, ← hs, ← map_add, d.shift_add_incl]
  refine Eq.trans ?_ h4.symm
  rw [d'.toE_shift]
  exact Prod.ext rfl (zero_add _).symm

/-- **The orientations `levelOr` are continuous along a family.** -/
theorem isOrn_levelOr {P : Type*} [TopologicalSpace P] {T : P → FredholmOp X F} (hT : Continuous T) (d : ∀ p, ShiftSplit (T p) W L) (hd : Continuous fun p => ((d p).toE : X →L[ℝ] (W × L))) (τ : Or (zK W)) {r : ∀ p, Or (T p)} (hr : IsOrn T r) :
    IsOrn (fun p => (d p).op) fun p => levelOr (d p) τ (r p) := by
  have h1 : Continuous fun p => ((d p).toE.symm : (W × L) →L[ℝ] X) := continuous_iff_continuousAt.2 fun p => continuousAt_symm hd.continuousAt
  have h2 : Continuous fun p => (d p).op := Continuous.subtype_mk ((continuous_subtype_val.comp hT).clm_comp (h1.clm_comp continuous_const)) _
  refine IsOrn.of_sum_left h2 τ ?_
  have h3 := IsOrn.glue hT (continuous_prodOp.comp (continuous_const (y := zK W) |>.prodMk h2)) hd (continuous_const (y := (punitE F : F →L[ℝ] (PUnit.{1} × F)))) (fun p => near_of_eq (d p).intertwines) hr
  refine (funext fun p => ?_ : (fun p => sumRay τ (levelOr (d p) τ (r p))) = _) ▸ h3
  rw [levelOr_spec, glue_eq_conjOr _ (d p).intertwines]

end Level

/-! ## 2. Two components -/

section Sum

variable {E₁ E₂ F₁ F₂ V₁ V₂ N₁ N₂ X₁ X₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]

/-- `((v₁, v₂), (x₁, x₂)) ↦ ((v₁, x₁), (v₂, x₂))`. -/
def fourE (P₁ P₂ Q₁ Q₂ : Type*) [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [NormedAddCommGroup P₂] [NormedSpace ℝ P₂] [NormedAddCommGroup Q₁] [NormedSpace ℝ Q₁] [NormedAddCommGroup Q₂] [NormedSpace ℝ Q₂] :
    ((P₁ × P₂) × (Q₁ × Q₂)) ≃L[ℝ] ((P₁ × Q₁) × (P₂ × Q₂)) := ContinuousLinearEquiv.prodProdProdComm ℝ P₁ P₂ Q₁ Q₂

variable (F₁ F₂) in
/-- `0 × (F₁ × F₂) ≃ (0 × F₁) × (0 × F₂)`. -/
def fourT : (PUnit.{1} × (F₁ × F₂)) ≃L[ℝ] ((PUnit.{1} × F₁) × (PUnit.{1} × F₂)) := (punitE (F₁ × F₂)).symm.trans ((punitE F₁).prodCongr (punitE F₂))

theorem four_spec (D₁ : FredholmOp E₁ F₁) (D₂ : FredholmOp E₂ F₂) (w : (V₁ × V₂) × (E₁ × E₂)) :
    (prodOp (prodOp (zK V₁) D₁) (prodOp (zK V₂) D₂)).1 (fourE V₁ V₂ E₁ E₂ w) = fourT F₁ F₂ ((prodOp (zK (V₁ × V₂)) (prodOp D₁ D₂)).1 w) := rfl

/-- **`(κ₁ ⊕ κ₂) ⊕ (o₁ ⊕ o₂) = (-1)^{dim V₂ · ind D₁} (κ₁ ⊕ o₁) ⊕ (κ₂ ⊕ o₂)`.** -/
theorem conjOr_four {D₁ : FredholmOp E₁ F₁} {D₂ : FredholmOp E₂ F₂} (κ₁ : Or (zK V₁)) (κ₂ : Or (zK V₂)) (o₁ : Or D₁) (o₂ : Or D₂) :
    conjOr (fourE V₁ V₂ E₁ E₂) (fourT F₁ F₂) (four_spec D₁ D₂) (sumRay (sumK κ₁ κ₂) (sumRay o₁ o₂)) = sgn (finrank ℝ V₂ * par D₁) (sumRay (sumRay κ₁ o₁) (sumRay κ₂ o₂)) := by
  have i : ∀ v, (prodOp D₁ D₂).1 (ContinuousLinearEquiv.refl ℝ (E₁ × E₂) v) = ContinuousLinearEquiv.refl ℝ (F₁ × F₂) ((prodOp D₁ D₂).1 v) := fun _ => rfl
  have b : ∀ v, (prodOp (zK (V₁ × V₂)) (prodOp D₁ D₂)).1 ((ContinuousLinearEquiv.refl ℝ (V₁ × V₂)).prodCongr (ContinuousLinearEquiv.refl ℝ (E₁ × E₂)) v) = zeroE.prodCongr (ContinuousLinearEquiv.refl ℝ (F₁ × F₂)) ((prodOp (prodOp (zK V₁) (zK V₂)) (prodOp D₁ D₂)).1 v) := fun _ => rfl
  have a1 : ∀ v, (prodOp (prodOp (zK V₁) (zK V₂)) (prodOp D₁ D₂)).1 (ContinuousLinearEquiv.prodAssoc ℝ (V₁ × V₂) E₁ E₂ v) = ContinuousLinearEquiv.prodAssoc ℝ (PUnit.{1} × PUnit.{1}) F₁ F₂ ((prodOp (prodOp (prodOp (zK V₁) (zK V₂)) D₁) D₂).1 v) := fun _ => rfl
  have a2 : ∀ v, (prodOp (prodOp (zK V₁) D₁) (prodOp (zK V₂) D₂)).1 (ContinuousLinearEquiv.prodAssoc ℝ (V₁ × E₁) V₂ E₂ v) = ContinuousLinearEquiv.prodAssoc ℝ (PUnit.{1} × F₁) PUnit.{1} F₂ ((prodOp (prodOp (prodOp (zK V₁) D₁) (zK V₂)) D₂).1 v) := fun _ => rfl
  have j : ∀ v, D₂.1 (ContinuousLinearEquiv.refl ℝ E₂ v) = ContinuousLinearEquiv.refl ℝ F₂ (D₂.1 v) := fun _ => rfl
  have p : ∀ v, (prodOp (prodOp (zK V₁) D₁) (zK V₂)).1 (permE V₁ V₂ E₁ v) = permE PUnit.{1} PUnit.{1} F₁ ((prodOp (prodOp (zK V₁) (zK V₂)) D₁).1 v) := fun _ => rfl
  have p2 : ∀ v, (prodOp (prodOp (prodOp (zK V₁) D₁) (zK V₂)) D₂).1 ((permE V₁ V₂ E₁).prodCongr (ContinuousLinearEquiv.refl ℝ E₂) v) = (permE PUnit.{1} PUnit.{1} F₁).prodCongr (ContinuousLinearEquiv.refl ℝ F₂) ((prodOp (prodOp (prodOp (zK V₁) (zK V₂)) D₁) D₂).1 v) := fun _ => rfl
  have h1 := conj_sumRay _ _ sumK_spec' _ _ i b (sumRay κ₁ κ₂) (sumRay o₁ o₂)
  rw [conjOr_refl] at h1
  have h2 := conj_sumRay _ _ p _ _ j p2 (sumRay (sumRay κ₁ κ₂) o₁) o₂
  rw [conjOr_perm, conjOr_refl, sumRay_sgn_left, par_zK] at h2
  have h3 := congrArg (conjOr _ _ a2) h2
  rw [conjOr_sgn, sumRay_assoc a2] at h3
  rw [← h3, sumK, ← h1, ← sumRay_assoc a1, ← glue_eq_conjOr (near_of_eq a1), ← glue_eq_conjOr (near_of_eq b), ← glue_eq_conjOr (near_of_eq (four_spec D₁ D₂)), ← glue_eq_conjOr (near_of_eq p2), ← glue_eq_conjOr (near_of_eq a2),
    glue_glue _ _ ((near_of_eq a1).trans (near_of_eq b)), glue_glue _ _ (((near_of_eq a1).trans (near_of_eq b)).trans (near_of_eq (four_spec D₁ D₂))), glue_glue _ _ ((near_of_eq p2).trans (near_of_eq a2))]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

variable {e₁ : (V₁ × E₁) →L[ℝ] N₁} {e₂ : (V₂ × E₂) →L[ℝ] N₂} (c₁ : ConstraintCut e₁ X₁) (c₂ : ConstraintCut e₂ X₂) (B₁ : V₁ →L[ℝ] F₁) (B₂ : V₂ →L[ℝ] F₂) {D₁ : FredholmOp E₁ F₁} {D₂ : FredholmOp E₂ F₂}

/-- The constraints on both components: `((v₁, v₂), (x₁, x₂)) ↦ (e₁ (v₁, x₁), e₂ (v₂, x₂))`. -/
def sumConstraint (e₁ : (V₁ × E₁) →L[ℝ] N₁) (e₂ : (V₂ × E₂) →L[ℝ] N₂) : ((V₁ × V₂) × (E₁ × E₂)) →L[ℝ] (N₁ × N₂) :=
  ContinuousLinearMap.comp (e₁.prodMap e₂) (fourE V₁ V₂ E₁ E₂ : ((V₁ × V₂) × (E₁ × E₂)) →L[ℝ] ((V₁ × E₁) × (V₂ × E₂)))

theorem sumConstraint_apply (e₁ : (V₁ × E₁) →L[ℝ] N₁) (e₂ : (V₂ × E₂) →L[ℝ] N₂) (w : (V₁ × V₂) × (E₁ × E₂)) : sumConstraint e₁ e₂ w = (e₁ (w.1.1, w.2.1), e₂ (w.1.2, w.2.2)) := rfl

/-- `((v₁, v₂), (x₁, x₂)) ↦ ((n₁, n₂), (y₁, y₂))`, `(n_i, y_i)` the image of `(v_i, x_i)`. -/
def sumCutE (A₁ : (V₁ × E₁) ≃L[ℝ] (N₁ × X₁)) (A₂ : (V₂ × E₂) ≃L[ℝ] (N₂ × X₂)) : ((V₁ × V₂) × (E₁ × E₂)) ≃L[ℝ] ((N₁ × N₂) × (X₁ × X₂)) :=
  ((fourE V₁ V₂ E₁ E₂).trans (A₁.prodCongr A₂)).trans (fourE N₁ N₂ X₁ X₂).symm

theorem sumCutE_apply (A₁ : (V₁ × E₁) ≃L[ℝ] (N₁ × X₁)) (A₂ : (V₂ × E₂) ≃L[ℝ] (N₂ × X₂)) (w : (V₁ × V₂) × (E₁ × E₂)) :
    sumCutE A₁ A₂ w = (((A₁ (w.1.1, w.2.1)).1, (A₂ (w.1.2, w.2.2)).1), ((A₁ (w.1.1, w.2.1)).2, (A₂ (w.1.2, w.2.2)).2)) := rfl

/-- The kernel of the constraints on both components. -/
def ConstraintCut.sum : ConstraintCut (V := V₁ × V₂) (E := E₁ × E₂) (N := N₁ × N₂) (sumConstraint e₁ e₂) (X₁ × X₂) :=
  ⟨sumCutE c₁.toE c₂.toE, fun w => Prod.ext (c₁.fst_eq (w.1.1, w.2.1)) (c₂.fst_eq (w.1.2, w.2.2))⟩

theorem ConstraintCut.sum_op (x : X₁ × X₂) : ((c₁.sum c₂).op (B₁.prodMap B₂) (prodOp D₁ D₂)).1 (ContinuousLinearEquiv.refl ℝ (X₁ × X₂) x) = ContinuousLinearEquiv.refl ℝ (F₁ × F₂) ((prodOp (c₁.op B₁ D₁) (c₂.op B₂ D₂)).1 x) := rfl

/-- **`constrOr` for a disjoint union of two domains**, for example two components of a floor or two floors. The sign is `(-1)^{dim N₂ · ind (D₁⁺ | ker e₁) + dim V₂ · ind D₁}`. -/
theorem constrOr_sum (κ₁ : Or (zK V₁)) (κ₂ : Or (zK V₂)) (ν₁ : Or (zK N₁)) (ν₂ : Or (zK N₂)) (o₁ : Or D₁) (o₂ : Or D₂) :
    constrOr (c₁.sum c₂) (B₁.prodMap B₂) (sumK κ₁ κ₂) (sumK ν₁ ν₂) (sumRay o₁ o₂) = sgn (finrank ℝ N₂ * par (c₁.op B₁ D₁) + finrank ℝ V₂ * par D₁)
      (conjOr (ContinuousLinearEquiv.refl ℝ (X₁ × X₂)) (ContinuousLinearEquiv.refl ℝ (F₁ × F₂)) (c₁.sum_op c₂ B₁ B₂) (sumRay (constrOr c₁ B₁ κ₁ ν₁ o₁) (constrOr c₂ B₂ κ₂ ν₂ o₂))) := by
  refine constrOr_eq_of ?_
  generalize hr₁ : constrOr c₁ B₁ κ₁ ν₁ o₁ = r₁
  generalize hr₂ : constrOr c₂ B₂ κ₂ ν₂ o₂ = r₂
  have s1 : sumRay ν₁ r₁ = _ := hr₁ ▸ constrOr_spec c₁ B₁ κ₁ ν₁ o₁
  have s2 : sumRay ν₂ r₂ = _ := hr₂ ▸ constrOr_spec c₂ B₂ κ₂ ν₂ o₂
  have i : ∀ v, (zK (N₁ × N₂)).1 (ContinuousLinearEquiv.refl ℝ (N₁ × N₂) v) = ContinuousLinearEquiv.refl ℝ PUnit.{1} ((zK (N₁ × N₂)).1 v) := fun _ => rfl
  have q : ∀ v, (prodOp (zK (N₁ × N₂)) ((c₁.sum c₂).op (B₁.prodMap B₂) (prodOp D₁ D₂))).1 ((ContinuousLinearEquiv.refl ℝ (N₁ × N₂)).prodCongr (ContinuousLinearEquiv.refl ℝ (X₁ × X₂)) v) =
    (ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ (F₁ × F₂)) ((prodOp (zK (N₁ × N₂)) (prodOp (c₁.op B₁ D₁) (c₂.op B₂ D₂))).1 v) := fun _ => rfl
  have q' : ∀ v, (prodOp (prodOp (zK N₁) (c₁.op B₁ D₁)) (prodOp (zK N₂) (c₂.op B₂ D₂))).1 (fourE N₁ N₂ X₁ X₂ v) = fourT F₁ F₂ ((prodOp (zK (N₁ × N₂)) ((c₁.sum c₂).op (B₁.prodMap B₂) (prodOp D₁ D₂))).1 v) := fun _ => rfl
  have t1 := conj_sumRay _ _ i _ _ (c₁.sum_op c₂ B₁ B₂ (D₁ := D₁) (D₂ := D₂)) q (sumK ν₁ ν₂) (sumRay r₁ r₂)
  rw [conjOr_refl] at t1
  refine conjOr_injective _ _ q' ?_
  have t2 := conjOr_conjOr_congr q q' (four_spec (V₁ := N₁) (V₂ := N₂) (c₁.op B₁ D₁) (c₂.op B₂ D₂)) (fun _ => rfl) (fun _ => rfl) (sumRay (sumK ν₁ ν₂) (sumRay r₁ r₂))
  rw [conjOr_four, t1] at t2
  rw [sumRay_sgn_right, conjOr_sgn, t2, sgn_sgn, s1, s2, ← glue_sum (c₁.near B₁ D₁) (c₂.near B₂ D₂) ((c₁.near B₁ D₁).sum (c₂.near B₂ D₂)), ← glue_eq_conjOr (near_of_eq q'), glue_glue _ _ (((c₁.sum c₂).near (B₁.prodMap B₂) (prodOp D₁ D₂)).trans (near_of_eq q'))]
  have t3 := congrArg (glue ((c₁.near B₁ D₁).sum (c₂.near B₂ D₂))) (conjOr_four κ₁ κ₂ o₁ o₂)
  rw [← glue_eq_conjOr (near_of_eq (four_spec D₁ D₂)), glue_sgn, glue_glue _ _ ((near_of_eq (four_spec D₁ D₂)).trans ((c₁.near B₁ D₁).sum (c₂.near B₂ D₂)))] at t3
  have t4 := congrArg (sgn (finrank ℝ V₂ * par D₁)) t3
  rw [sgn_sgn, sgn_of_even (Even.add_self _)] at t4
  rw [show finrank ℝ N₂ * par (c₁.op B₁ D₁) + finrank ℝ V₂ * par D₁ + finrank ℝ N₂ * par (c₁.op B₁ D₁) = (finrank ℝ N₂ * par (c₁.op B₁ D₁) + finrank ℝ N₂ * par (c₁.op B₁ D₁)) + finrank ℝ V₂ * par D₁ by ring,
    ← sgn_sgn, sgn_of_even (Even.add_self _), ← t4, sgn_sgn, sgn_of_even (Even.add_self _)]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

/-- **Without a sign** if `V₂` and `N₂` have even dimension: the additional points and the parameters of the domain do not change the rules for the order of the components and of the floors. -/
theorem constrOr_sum_of_even (hV : Even (finrank ℝ V₂)) (hN : Even (finrank ℝ N₂)) (κ₁ : Or (zK V₁)) (κ₂ : Or (zK V₂)) (ν₁ : Or (zK N₁)) (ν₂ : Or (zK N₂)) (o₁ : Or D₁) (o₂ : Or D₂) :
    constrOr (c₁.sum c₂) (B₁.prodMap B₂) (sumK κ₁ κ₂) (sumK ν₁ ν₂) (sumRay o₁ o₂) =
      conjOr (ContinuousLinearEquiv.refl ℝ (X₁ × X₂)) (ContinuousLinearEquiv.refl ℝ (F₁ × F₂)) (c₁.sum_op c₂ B₁ B₂) (sumRay (constrOr c₁ B₁ κ₁ ν₁ o₁) (constrOr c₂ B₂ κ₂ ν₂ o₂)) := by
  rw [constrOr_sum, sgn_of_even ((hN.mul_right _).add (hV.mul_right _))]

end Sum

/-! ## 3. Examples -/

section Examples

variable {K N : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]

/-- One point with the constraint `a : K ≃ N` on the constants `K`, no parameters of the domain. -/
def cylinderCut (a : K ≃L[ℝ] N) : ConstraintCut (V := PUnit.{1}) (E := K) ((a : K →L[ℝ] N) ∘L .snd ℝ PUnit.{1} K) PUnit.{1} where
  toE := (ContinuousLinearEquiv.prodComm ℝ PUnit.{1} K).trans (a.prodCongr (ContinuousLinearEquiv.refl ℝ PUnit.{1}))
  fst_eq _ := rfl

theorem isIso_punit (T : FredholmOp PUnit.{1} PUnit.{1}) : IsIso T := ⟨fun _ _ _ => rfl, fun _ => ⟨0, rfl⟩⟩

/-- **The model of a trivial cylinder.** `D : K → 0`, `K` the constants, with an orientation `o` of `K`; one additional point with the constraint `a : K ≃ N`, `N` with the orientation of `K`. The operator `0 → 0` of the chart has the orientation of an isomorphism.
For the trivial cylinder over a periodic orbit `K = ℝ ∂_a ⊕ ℝ R` is the image of the infinitesimal automorphisms, and `N` is oriented by the derivative of the map, so that both have the orientation of the cylinder. -/
theorem constrOr_cylinder (a : K ≃L[ℝ] N) (h : ∀ k, (zK N).1 (a k) = ContinuousLinearEquiv.refl ℝ PUnit.{1} ((zK K).1 k)) (o : Or (zK K)) :
    constrOr (cylinderCut a) (D := zK K) 0 (unitOr (isIso_punit (zK PUnit.{1}))) (conjOr a (ContinuousLinearEquiv.refl ℝ PUnit.{1}) h o) o = unitOr (isIso_punit _) := by
  refine constrOr_eq_of ?_
  have s : ∀ v, (prodOp (zK K) (zK PUnit.{1})).1 (ContinuousLinearEquiv.prodComm ℝ PUnit.{1} K v) = ContinuousLinearEquiv.prodComm ℝ PUnit.{1} PUnit.{1} ((prodOp (zK PUnit.{1}) (zK K)).1 v) := fun _ => rfl
  have i : ∀ v, ((cylinderCut a).op 0 (zK K)).1 (ContinuousLinearEquiv.refl ℝ PUnit.{1} v) = ContinuousLinearEquiv.refl ℝ PUnit.{1} ((zK PUnit.{1}).1 v) := fun _ => rfl
  have p : ∀ v, (prodOp (zK N) ((cylinderCut a).op 0 (zK K))).1 (a.prodCongr (ContinuousLinearEquiv.refl ℝ PUnit.{1}) v) = (ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ PUnit.{1}) ((prodOp (zK K) (zK PUnit.{1})).1 v) := fun _ => rfl
  have h1 := conj_sumRay _ _ h _ _ i p o (unitOr (isIso_punit (zK PUnit.{1})))
  rw [conjOr_unitOr _ (isIso_punit _)] at h1
  have h2 := sumRay_swap s (unitOr (isIso_punit (zK PUnit.{1}))) o
  rw [(isIso_punit (zK PUnit.{1})).par, zero_mul, sgn_of_even Even.zero] at h2
  rw [← h1, ← h2, ← glue_eq_conjOr (near_of_eq s), ← glue_eq_conjOr (near_of_eq p), glue_glue _ _ ((near_of_eq s).trans (near_of_eq p))]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

/-- **An example for `constrOr_points`** with one-dimensional spaces: `D = id` on `ℝ`, no parameters and no constraints for the smaller set, `K = M = ℝ`, `C (k, 0) = k`, `f ((k, 0), x) = x`. Here `a = -1`, and `M` has to have the opposite of the orientation of `K`. The additional points of a chart have `dim K = dim M = 2`, and there `-1` keeps the orientation. -/
theorem constrOr_points_line (D : FredholmOp ℝ ℝ) (κ₀ : Or (zK ℝ)) (o : Or D) (c : ConstraintCut (V := PUnit.{1}) (E := ℝ) (0 : _ →L[ℝ] PUnit.{1}) ℝ)
    (c' : ConstraintCut (V := ℝ × PUnit.{1}) (E := ℝ) ((ContinuousLinearMap.snd ℝ (ℝ × PUnit.{1}) ℝ).prod (0 : _ →L[ℝ] PUnit.{1})) ℝ) (κ ν : Or (zK PUnit.{1})) :
    ∃ (φ : ℝ ≃L[ℝ] ℝ) (h : ∀ x, (c.op 0 D).1 (φ x) = ContinuousLinearEquiv.refl ℝ ℝ ((c'.op (D.1 ∘L .fst ℝ ℝ PUnit.{1}) D).1 x)),
      conjOr φ (ContinuousLinearEquiv.refl ℝ ℝ) h (constrOr c' (D.1 ∘L .fst ℝ ℝ PUnit.{1}) (sumK κ₀ κ) (sumK (sgn 1 κ₀) ν) o) = constrOr c 0 κ ν o := by
  have h0 : ∀ k : ℝ, (zK ℝ).1 (ContinuousLinearEquiv.neg ℝ k) = ContinuousLinearEquiv.refl ℝ PUnit.{1} ((zK ℝ).1 k) := fun _ => rfl
  have h1 : ∀ k : ℝ, (zK ℝ).1 (ContinuousLinearEquiv.neg ℝ k) = ContinuousLinearEquiv.neg ℝ ((zK ℝ).1 k) := fun _ => rfl
  have e1 : conjOr (ContinuousLinearEquiv.neg ℝ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) h0 κ₀ = sgn 1 κ₀ := by
    rw [conjOr_congr (Γ₁ := ContinuousLinearEquiv.refl ℝ PUnit.{1}) (Γ₂ := ContinuousLinearEquiv.neg ℝ) (fun _ => rfl) (fun _ => rfl) h0 h1, conjOr_neg, par_zK, finrank_self]
  have ha : ∀ k : ℝ, ContinuousLinearEquiv.neg ℝ k = ContinuousLinearMap.snd ℝ (ℝ × PUnit.{1}) ℝ ((k, 0), -(ContinuousLinearMap.fst ℝ ℝ PUnit.{1}) (k, 0)) := fun _ => rfl
  have he : ∀ w, ((ContinuousLinearMap.snd ℝ (ℝ × PUnit.{1}) ℝ).prod (0 : _ →L[ℝ] PUnit.{1})) w = (ContinuousLinearMap.snd ℝ (ℝ × PUnit.{1}) ℝ w, (0 : (PUnit.{1} × ℝ) →L[ℝ] PUnit.{1}) (moveL (.fst ℝ ℝ PUnit.{1}) w)) := fun _ => rfl
  have hB : ∀ q : ℝ × PUnit.{1}, (D.1 ∘L .fst ℝ ℝ PUnit.{1}) q = (0 : PUnit.{1} →L[ℝ] ℝ) q.2 + D.1 ((ContinuousLinearMap.fst ℝ ℝ PUnit.{1}) q) := fun q => (zero_add _).symm
  exact ⟨pointsE c c' ha he, pointsE_op c c' ha he hB, e1 ▸ constrOr_points c c' ha he hB h0 κ₀ κ ν o⟩

end Examples

end SFT.Orientation
