import SFT.Orientation.CurveFactor

/-!
# Elements of a floor and elements of its curves

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8 and Proposition 1.7.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

* `IsRelatedOnPart`: an element of a floor and an element of a part of it describe the same variation on the part, up to a vector field and a shift.
* `isRelatedOnPart_of_pair`, `isRelatedOnPart_of_iso`: the relations in `exists_glue_curveFactor` and `exists_glue_curveFactor_of_empty` give this relation.
* **`HasCurveFactor`**: the operator of a floor is the operator of its curves plus an isomorphism over the trivial cylinders, with the orientations and with the conditions on the coordinates.
* **`hasCurveFactor`**: the statement for a floor, with or without trivial cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

/-! ## 0. An operator as another one plus an isomorphism -/

/-- **The operator `S₀` with the orientation `o` is, up to a compact operator, `T' ⊕ Cu` with the orientation `(-1)^κ o' ⊕ unitOr`**, for an isomorphism `Cu`. The coordinates `A`, `G` satisfy: the first coordinate of `x` is related to `x` by `R`, that of a value `f` to `f` by `RF`; and if `hol` holds, the second coordinate of the value of `x` is exactly `Cu` of the second coordinate of `x`. -/
inductive Orientation.HasFactor {E₀ F₀ E₂ F₂ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
    (S₀ : FredholmOp E₀ F₀) (T' : FredholmOp E₂ F₂) (o : Orientation.Or S₀) (o' : Orientation.Or T') (κ : ZMod 2) (R : E₀ → E₂ → Prop) (RF : F₀ → F₂ → Prop) (hol : Prop) : Prop
  | mk {C D : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D] (Cu : FredholmOp C D) (A : E₀ ≃L[ℝ] (E₂ × C)) (G : F₀ ≃L[ℝ] (F₂ × D)) (nu : Orientation.Near A G S₀ (Orientation.prodOp T' Cu)) (hI : Orientation.IsIso Cu) (ku : ℕ)
      (hku : (ku : ZMod 2) = κ) (hA : ∀ x, R x (A x).1) (hG : ∀ f, RF f (G f).1) (hop : hol → ∀ x, (G (S₀.1 x)).2 = Cu.1 (A x).2)
      (hor : Orientation.glue nu o = Orientation.sgn ku (Orientation.sumRay o' (Orientation.unitOr hI))) : Orientation.HasFactor S₀ T' o o' κ R RF hol

/-- The statement for an equal orientation. -/
theorem Orientation.HasFactor.congr_or {E₀ F₀ E₂ F₂ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
    {S₀ : FredholmOp E₀ F₀} {T' : FredholmOp E₂ F₂} {o o₀ : Orientation.Or S₀} {o' : Orientation.Or T'} {κ : ZMod 2} {R : E₀ → E₂ → Prop} {RF : F₀ → F₂ → Prop} {hol : Prop} (h : Orientation.HasFactor S₀ T' o o' κ R RF hol) (e : o = o₀) : Orientation.HasFactor S₀ T' o₀ o' κ R RF hol := e ▸ h

open NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {X : NodedSurface} {W : EndSystem X} [Fintype W.Γ]

attribute [local instance] Classical.propDecidable

/-! ## 1. The relation -/

/-- The multiples of two forms with the same value at a point of a part. -/
theorem smul_val_part (𝒰 : W.Partition Bool) (i : Bool) (A : Omega01 X.j) (B : Omega01 (𝒰.surf i).j) (c : ℂ) (y : (𝒰.surf i).S) (v : E2) (h : (A.val (𝒰.val i y) v : E2) = B.val y v) : ((c • A).val (𝒰.val i y) v : E2) = (c • B).val y v := by
  have e1 : ((c • A).val (𝒰.val i y) v : E2) = c.re • A.val (𝒰.val i y) v + c.im • (X.j.J (𝒰.val i y) (A.val (𝒰.val i y) v) : E2) := Omega01.smul_apply _ _ _ _
  have e2 : ((c • B).val y v : E2) = c.re • B.val y v + c.im • ((𝒰.surf i).j.J y (B.val y v) : E2) := Omega01.smul_apply _ _ _ _
  rw [e1, e2, h]; rfl

/-- **The restriction of a vector field to a part**, with its `∂̄`. -/
theorem isDbar_part (𝒰 : W.Partition Bool) (i : Bool) (y₀ : (𝒰.surf i).S) {Y : X.S → E2} (hY : SmoothVectorField Y) {A : Omega01 X.j} (hA : IsDbar X.j Y A.val) :
    SmoothVectorField (fun y => Y (𝒰.val i y)) ∧ IsDbar (𝒰.surf i).j (fun y => Y (𝒰.val i y)) fun y => A.val (𝒰.val i y) := by
  have : Nonempty (𝒰.surf i).S := ⟨y₀⟩
  have : Nonempty X.S := ⟨𝒰.val i y₀⟩
  let e : HolEmb (𝒰.surf i).j X.j := HolEmb.ofOpens X.j (𝒰.U i) y₀
  have k0 : ∀ y, ∀ v : E2, (tf e.f y : E2 →L[ℝ] E2) v = v := fun y v => congrArg (fun L : E2 →L[ℝ] E2 => L v) (mfderiv_opens_val (U := 𝒰.U i) y)
  have k1 : e.pullV Y = fun y => Y (𝒰.val i y) := funext fun y => (k0 y _).symm.trans (e.tf_tg y (Y (e.f y)))
  have k2 : (e.pullΩ A).val = fun y => A.val (𝒰.val i y) := funext fun y => ContinuousLinearMap.ext fun v =>
    (k0 y _).symm.trans ((e.tf_pullΩ A y v).trans (congrArg (fun z : E2 => (A.val (e.f y) z : E2)) (k0 y v)))
  exact ⟨k1 ▸ (e.pullV_mem (Z := ∅) (Z' := ∅) (mapsTo_empty _ _) ⟨hY, fun _ h => h.elim⟩).1, k1 ▸ k2 ▸ e.isDbar_pull (X := X.conn) (X' := (𝒰.surf i).conn) hY hA⟩

section Rel

variable (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) (𝒰 : W.Partition Bool) (i : Bool) [∀ i, Fintype (𝒰.sys i).Γ] (D₀ : PunctChoice W J a u) (D' : PunctChoice (𝒰.sys i) J (fun y => a (𝒰.val i y)) fun y => u (𝒰.val i y)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  {K : Type} [Fintype K] [DecidableEq K] (Z₀ : Set X.S) {Z : Set X.S} {Z' : Set (𝒰.surf i).S} {V₁ V' : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  (𝒱₁ : DomainVar X.j Z V₁) (𝒱' : DomainVar (𝒰.surf i).j Z' V') (𝓁 : FloorLevels W K)

/-- **The elements `x` of the floor and `w` of the part describe the same variation on the part**, up to a vector field `η` with zeros in `Z₀` and a shift `r` of the floors. -/
def IsRelatedOnPart (x : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) (w : V' × Dom ((𝒰.sys i).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) hℓ) : Prop :=
  ∃ (r : K → ℝ) (η : (𝒰.surf i).S → E2), SmoothVectorField η ∧ (∀ y, 𝒰.val i y ∈ Z₀ → η y = 0) ∧ (IsDbar (𝒰.surf i).j η fun y => ((Complex.I / 2) • 𝒱₁.A x.1).val (𝒰.val i y) - ((Complex.I / 2) • 𝒱'.A w.1).val y) ∧
    ∀ y ∉ (𝒰.sys i).pts, fullEv m (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) (D'.fields 𝒜 (𝒰.restr_map h i)) hℓ y w.2 =
      fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (𝒰.val i y) x.2 + (X.d (ambMap Φ a u) (𝒰.val i y) (η y) + (r (𝓁.fl (𝒰.val i y)), 0))

end Rel

section Two

variable (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) {𝒪 : OrbitData W J a u} (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) {K : Type} [Fintype K] [DecidableEq K] {𝓁 : FloorLevels W K} [∀ i, Fintype (𝓁.cylPart.sys i).Γ]
  {Z₀ Z Z₂ : Set X.S} {V₁ V : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱₁ : DomainVar X.j Z V₁) (𝒱 : DomainVar X.j Z₂ V)
  (D' : PunctChoice (𝓁.cylPart.sys true) J (fun y => a (𝓁.cylPart.val true y)) fun y => u (𝓁.cylPart.val true y)) {Z' : Set (𝓁.cylPart.surf true).S} {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V'] (𝒱' : DomainVar (𝓁.cylPart.surf true).j Z' V')

omit [Fintype W.Γ] [Fintype K] [DecidableEq K] [∀ i, Fintype (𝓁.cylPart.sys i).Γ] in
/-- The variation of the map by a vector field on the part. -/
theorem tanField_part (𝒰 : W.Partition Bool) (i : Bool) (hh : W.IsSmoothCylMap J.Jtilde a u) (𝒜 : Ambient J Φ) (Y : (𝒰.surf i).S → E2) {y : (𝒰.surf i).S} (hy : y ∉ (𝒰.sys i).pts) :
    tanField Φ (fun y => a (𝒰.val i y)) (fun y => u (𝒰.val i y)) Y y = X.d (ambMap Φ a u) (𝒰.val i y) (Y y) := by
  have h1 : 𝒰.val i y ∉ W.pts := fun h1 => hy ((pts_restr (𝒰.sat i)).2 h1)
  exact congrArg (fun L : E2 →L[ℝ] ℝ × (ι → ℝ) => L (Y y)) (d_part (hU := 𝒰.closed i) ((smooth_ambMap 𝒜 (hh.smooth _ h1).1 (hh.smooth _ h1).2).mdifferentiableAt (by simp)))

set_option maxHeartbeats 1000000 in
/-- The relation in a floor with trivial cylinders. -/
theorem isRelatedOnPart_of_pair (hd : 𝒱.IsDivided 𝓁.cylPart) (p : ∀ i, (𝓁.cylPart.surf i).S) {x : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w w' z} {t t' : ℝ}
    (h1 : IsRelated 𝒜 h D₀ D₀ hℓ m Z₀ 𝒱₁ 𝒱 𝓁 x (pairS 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝓁.cylPart (DomainVar.partE hd) (w, z)) t)
    (h2 : IsRelated 𝒜 (𝓁.cylPart.restr_map h true) (𝓁.cylPart.choice D₀ true) D' hℓ m (𝓁.cylPart.val true ⁻¹' Z₀) (DomainVar.restr 𝓁.cylPart p 𝒱 (DomainVar.partE hd) (DomainVar.partE_val hd) true) 𝒱' (𝓁.onPart 𝓁.anchor_cylPart) w w' t') :
    IsRelatedOnPart 𝒜 h 𝓁.cylPart true D₀ D' hℓ m Z₀ 𝒱₁ 𝒱' 𝓁 x w' := by
  obtain ⟨r, Y, a1, a2, a3, a4⟩ := h1
  obtain ⟨r', Y', b1, b2, b3, b4⟩ := h2
  obtain ⟨k1, k3⟩ := isDbar_part 𝓁.cylPart true (p true) a1 a3
  have hc : ∀ y, 𝓁.cylPart.val true y ∉ 𝓁.cyl := fun y => 𝓁.mem_cylPart_true.1 (pval_mem (hU := 𝓁.cylPart.closed true) y)
  have k5 : ∀ y v, (((Complex.I / 2) • (DomainVar.restr 𝓁.cylPart p 𝒱 (DomainVar.partE hd) (DomainVar.partE_val hd) true).A w.1).val y v : E2) = ((Complex.I / 2) • 𝒱.A (pairS 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝓁.cylPart (DomainVar.partE hd) (w, z)).1).val (𝓁.cylPart.val true y) v := fun y v => by
    have g2 := DomainVar.restr_val 𝓁.cylPart p 𝒱 (DomainVar.partE hd) (DomainVar.partE_val hd) (fun i => (pairAt (V' := fun i => 𝒱.partV 𝓁.cylPart i) 𝒜 h hℓ m 𝓁.cylPart (w, z) i).1) true y
    rw [pairS_fst]
    exact (smul_val_part 𝓁.cylPart true _ _ _ y v (congrArg (fun L : E2 →L[ℝ] E2 => L v) g2).symm).symm
  refine ⟨r + r', fun y => Y (𝓁.cylPart.val true y) + Y' y, k1.add b1, fun y hy => ?_, ?_, fun y hy => ?_⟩
  · change Y (𝓁.cylPart.val true y) + Y' y = 0
    rw [a2 _ hy, b2 y hy, add_zero]
  · refine (congrArg (IsDbar (𝓁.cylPart.surf true).j fun y => Y (𝓁.cylPart.val true y) + Y' y) (funext fun y => ContinuousLinearMap.ext fun v => ?_)).mp (k3.add k1 b1 b3)
    rw [smul_sub, smul_sub]
    refine Eq.trans (b := (((Complex.I / 2) • 𝒱₁.A x.1).val (𝓁.cylPart.val true y) v - ((Complex.I / 2) • 𝒱.A _).val (𝓁.cylPart.val true y) v : E2) + (((Complex.I / 2) • (DomainVar.restr 𝓁.cylPart p 𝒱 (DomainVar.partE hd) (DomainVar.partE_val hd) true).A w.1).val y v - ((Complex.I / 2) • 𝒱'.A w'.1).val y v)) rfl ?_
    rw [k5 y v]
    exact sub_add_sub_cancel (G := E2) _ _ _
  · have g1 : 𝓁.cylPart.val true y ∉ W.pts := fun h1 => hy ((pts_restr (𝓁.cylPart.sat true)).2 h1)
    have g2 := (pairS_apply 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝓁.cylPart (DomainVar.partE hd) (w, z) true hy).symm.trans (a4 _ g1)
    have g3 := b4 y hy
    rw [show fullEv m (isMatched_mapBundle 𝒜 (𝓁.cylPart.restr_map h true)) ((𝓁.cylPart.choice D₀ true).fields 𝒜 (𝓁.cylPart.restr_map h true)) hℓ y w.2 = _ from g2, tanField_part 𝓁.cylPart true h 𝒜 Y' hy] at g3
    refine g3.trans ?_
    have g4 : 𝓁.cylF ι r (𝓁.cylPart.val true y) = 0 := if_neg (hc y)
    have g5 : (𝓁.onPart 𝓁.anchor_cylPart).cylF ι r' y = 0 := if_neg (hc y)
    rw [g4, g5, smul_zero, smul_zero, sub_zero, sub_zero, add_assoc]
    refine congrArg (_ + ·) ?_
    change X.d (ambMap Φ a u) _ (Y _) + (r _, (0 : ι → ℝ)) + (X.d (ambMap Φ a u) _ (Y' y) + (r' _, (0 : ι → ℝ))) = _
    change _ = X.d (ambMap Φ a u) (𝓁.cylPart.val true y) (Y (𝓁.cylPart.val true y) + Y' y) + _
    rw [map_add, Pi.add_apply, ← add_zero (0 : ι → ℝ), ← Prod.mk_add_mk, add_zero]
    abel

/-- The change of the ambient coordinates along the inclusion is the identity on the tangent vectors. -/
theorem tanG_isoPart {𝒰 : W.Partition Bool} (hx : ∀ x, x ∈ 𝒰.U true) {y : X.S} (hy : y ∉ W.pts) {w : ℝ × (ι → ℝ)} (hw : 𝒜.aP (Φ (u y)) w = w) : tanG (isoPart (hU := 𝒰.closed true) hx) 𝒜 𝒜 (fun y => u (𝒰.val true y)) y w = w := by
  obtain ⟨v, hv⟩ := exists_aP 𝒜 (u y) w
  rw [hw] at hv
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  exact tanG_apply (W := W) (u := u) 𝒜 𝒜 (fun y _ => (congrArg u (pval_isoPart hx y)).symm) hy _ _

omit [CompleteSpace V₁] [CompleteSpace V'] in
/-- The relation in a floor without trivial cylinders. -/
theorem isRelatedOnPart_of_iso [Nonempty X.S] (h0 : 𝓁.cyl = ∅) (hx : ∀ x, x ∈ 𝓁.cylPart.U true) {x : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w'}
    (h1 : IsRelatedAlong 𝒜 𝒜 (isoPart (hU := 𝓁.cylPart.closed true) hx) h (𝓁.cylPart.restr_map h true) D₀ D' hℓ m Z₀ 𝒱₁ 𝒱' 𝓁 x w' 0) : IsRelatedOnPart 𝒜 h 𝓁.cylPart true D₀ D' hℓ m Z₀ 𝒱₁ 𝒱' 𝓁 x w' := by
  obtain ⟨r, Y, a1, a2, a3, a4⟩ := h1
  have p : ∀ i, i = true → (𝓁.cylPart.surf i).S := fun i hi => hi ▸ (isoPart (hU := 𝓁.cylPart.closed true) hx).φ (Classical.arbitrary X.S)
  have : Nonempty (𝓁.cylPart.surf true).S := ⟨p true rfl⟩
  obtain ⟨k1, k3⟩ := isDbar_part 𝓁.cylPart true (p true rfl) a1 a3
  have hφ : ∀ y, (isoPart (hU := 𝓁.cylPart.closed true) hx).φ (𝓁.cylPart.val true y) = y := fun y => pval_injective (hU := 𝓁.cylPart.closed true) (pval_isoPart hx _)
  refine ⟨r, _, k1, fun y hy => a2 _ hy, ?_, fun y hy => ?_⟩
  · refine (congrArg (IsDbar (𝓁.cylPart.surf true).j fun y => Y (𝓁.cylPart.val true y)) (funext fun y => ContinuousLinearMap.ext fun v => ?_)).mp k3
    rw [smul_sub]
    refine congrArg (((Complex.I / 2) • 𝒱₁.A x.1).val (𝓁.cylPart.val true y) v - ·) (smul_val_part 𝓁.cylPart true _ (𝒱'.A w'.1) _ y v ?_)
    have g2 := D_pullΩ (isoPart (hU := 𝓁.cylPart.closed true) hx) (𝒱'.A w'.1) (𝓁.cylPart.val true y) v
    have g3 : ∀ z, ∀ v : E2, (isoPart (hU := 𝓁.cylPart.closed true) hx).D z v = v := fun z v => congrArg (fun L : E2 →L[ℝ] E2 => L v) (mfderiv_toPart hx z)
    rw [g3, g3, hφ] at g2
    exact g2
  · have g1 : 𝓁.cylPart.val true y ∉ W.pts := fun h1 => hy ((pts_restr (𝓁.cylPart.sat true)).2 h1)
    have g2 := a4 _ g1
    rw [hφ, tanG_isoPart 𝒜 hx g1 (by
      have e1 : (𝓁.shiftF ι r (𝓁.cylPart.val true y) - (0 : ℝ) • 𝓁.cylF ι r (𝓁.cylPart.val true y)) = (r (𝓁.fl (𝓁.cylPart.val true y)), 0) := by rw [zero_smul, sub_zero]; rfl
      rw [map_add, map_add, e1, aP_fullEv 𝒜 h hℓ m D₀ x.2 g1, aP_tanField h g1, aP_one]), zero_smul, sub_zero] at g2
    exact g2

end Two

/-! ## 2. The curves of a floor -/

section Floor

variable (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) {𝒪 : OrbitData W J a u} (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hU : 𝒪.Uses 𝔉 m) [DecidableEq W.Γ]
  {K : Type} [Fintype K] [DecidableEq K] {𝓁 : FloorLevels W K} [∀ i, Fintype (𝓁.cylPart.sys i).Γ] [∀ i, DecidableEq (𝓁.cylPart.sys i).Γ] {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)]
  {𝒦 : PointCon 𝓁 ι P N} {Z₀ Z : Set X.S} {V₁ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] (𝒱₁ : DomainVar X.j Z V₁) (hW₁ : W.pts ⊆ Z) (ht : 𝒦.IsTransversal Φ a u)
  {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V₁) X₁) (τ : Or (zK (K → ℝ)))
  -- the data on the curves: levels with other anchors, points, coordinates at the punctures, variations, a description of the constraints
  {𝓁' : FloorLevels (𝓁.cylPart.sys true) K} (hfl : 𝓁'.fl = (𝓁.onPart 𝓁.anchor_cylPart).fl) (hcyl : 𝓁'.cyl = (𝓁.onPart 𝓁.anchor_cylPart).cyl) {P' : Type} [Fintype P'] {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)] [∀ p, CompleteSpace (N' p)]
  {𝒦' : PointCon 𝓁' ι P' N'} (D' : PunctChoice (𝓁.cylPart.sys true) J (fun y => a (𝓁.cylPart.val true y)) fun y => u (𝓁.cylPart.val true y)) {Z' : Set (𝓁.cylPart.surf true).S} {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V'] (𝒱' : DomainVar (𝓁.cylPart.surf true).j Z' V')
  (hW' : (𝓁.cylPart.sys true).pts ⊆ Z') (ht' : 𝒦'.IsTransversal Φ (fun y => a (𝓁.cylPart.val true y)) fun y => u (𝓁.cylPart.val true y)) {X₄ : Type} [NormedAddCommGroup X₄] [NormedSpace ℝ X₄] [CompleteSpace X₄] (c' : ConstraintCut (𝒦'.conV 𝒜 (𝓁.cylPart.restr_map h true) D' hℓ m V') X₄)
  -- the operator to which the one of the curves is isomorphic
  {E₂ F₂ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] {T' : FredholmOp E₂ F₂}
  {α : LinearMap.ker (cutLevel c' (𝓁'.lev m (isMatched_mapBundle 𝒜 (𝓁.cylPart.restr_map h true)) (D'.fields 𝒜 (𝓁.cylPart.restr_map h true)) hℓ) : X₄ →ₗ[ℝ] K → ℝ) ≃L[ℝ] E₂} {γ : (mapBundle 𝒜 (𝓁.cylPart.restr_map h true)).sp ℓ hℓ m ≃L[ℝ] F₂}
  (nc : Orientation.Near α γ (floorSplit 𝒜 (𝓁.cylPart.restr_map h true) (𝓁.cylPart.orbits 𝒪 true).hasOrbitEnds D' hℓ m 𝒱' 𝒦' hW' c').op T')
  {l₀ : List W.Γ} (hl : l₀.Nodup) (hl' : ∀ x, x ∈ l₀) {lA : List (𝓁.cylPart.sys true).Γ} (hA : lA.Nodup) (hA' : ∀ x, x ∈ lA)

section Cylinders

variable {s : P → Prop} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar X.j (Z₀ ∪ range (𝒦.sub s).pt) V) (hd : 𝒱.IsDivided 𝓁.cylPart) (p : ∀ i, (𝓁.cylPart.surf i).S) (hW : W.pts ⊆ Z₀)
  {X₃ : Type} [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [CompleteSpace X₃] (c₃ : ConstraintCut (cylConV 𝒜 h D₀ hℓ m 𝓁.cylPart (fun i => 𝒱.partV 𝓁.cylPart i) (𝒦.sub s)) X₃)
  {pp nn : {q // (𝒦.sub s).pt q ∈ 𝓁.cylPart.U false} → (𝓁.cylPart.sys false).Γ} {lC : List {q // (𝒦.sub s).pt q ∈ 𝓁.cylPart.U false}}

include hfl hcyl hd p hW in
set_option maxHeartbeats 4000000 in
/-- **A floor with trivial cylinders** is its curves plus an isomorphism. -/
theorem hasFactor_curves [Nonempty X.S] [Subsingleton (𝒱.partV 𝓁.cylPart false)] (hZ₀ : Z₀.Finite) (hZ : Z = Z₀ ∪ range 𝒦.pt) (hP : ∀ p, 𝒦.pt p ∉ Z₀) (hol : holFields X.j Z = ⊥)
    (hsc : ∀ y ∈ 𝓁.cyl, SimplyConnectedSpace (connectedComponent y) ∧ (Z₀ ∩ connectedComponent y).ncard = 2) (hs : ∀ p, 𝒦.pt p ∉ 𝓁.cyl → s p) (hs' : ∀ y ∈ 𝓁.cyl, ∃! p, s p ∧ 𝒦.pt p ∈ connectedComponent y)
    (hZ' : Z' = 𝓁.cylPart.val true ⁻¹' Z₀ ∪ range 𝒦'.pt) (hP' : ∀ p, 𝒦'.pt p ∉ 𝓁.cylPart.val true ⁻¹' Z₀) (hol' : holFields (𝓁.cylPart.surf true).j Z' = ⊥)
    {S₀ : FredholmOp (LinearMap.ker (cutLevel c (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] K → ℝ)) ((mapBundle 𝒜 h).sp ℓ hℓ m)} (k : ∀ y, S₀.1 (ContinuousLinearEquiv.refl ℝ _ y) = ContinuousLinearEquiv.refl ℝ _ ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱₁ 𝒦 hW₁ c).op.1 y))
    (hC : IsCylUnion (𝓁.cylPart.orbits 𝒪 false) pp nn ((𝒦.sub s).ptAt 𝓁.cylPart false)) (hn : lC.Nodup) (hm : ∀ q, q ∈ lC) (hp : (lA.map (Partition.IsSplit.pt 𝓁.cylPart true) ++ (pairList pp nn lC).map (Partition.IsSplit.pt 𝓁.cylPart false)).Perm l₀) :
    Orientation.HasFactor S₀ T' (conjOr (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) k (floorSurfOr 𝒜 h D₀ hℓ m 𝒱₁ 𝒦 hW₁ ht c τ hU hl hl')) (glue nc (floorSurfOr 𝒜 (𝓁.cylPart.restr_map h true) D' hℓ m 𝒱' 𝒦' hW' ht' c' τ (hU.part true) hA hA'))
      (Weyl.koszulExp (ptPr 𝒪 𝔉) l₀ (lA.map (Partition.IsSplit.pt 𝓁.cylPart true) ++ (pairList pp nn lC).map (Partition.IsSplit.pt 𝓁.cylPart false)))
      (fun x w => IsRelatedOnPart 𝒜 h 𝓁.cylPart true D₀ D' hℓ m Z₀ 𝒱₁ 𝒱' 𝓁 (c.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱₁ 𝒦 hW₁ c).incl x)) (c'.incl ((floorSplit 𝒜 (𝓁.cylPart.restr_map h true) (𝓁.cylPart.orbits 𝒪 true).hasOrbitEnds D' hℓ m 𝒱' 𝒦' hW' c').incl (α.symm w))))
      (fun f g => ∀ y ∉ (𝓁.cylPart.sys true).pts, ∀ v, (mapBundle 𝒜 (𝓁.cylPart.restr_map h true)).ev hℓ m y (γ.symm g) v = (mapBundle 𝒜 h).ev hℓ m (𝓁.cylPart.val true y) f v) (IsHolAmb W 𝒜 a u) := by
  obtain ⟨c₃, -⟩ := ConstraintCut.exists_ofKer (cylConV_surjective 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝓁.cylPart (DomainVar.partE hd) (𝒦.sub s) fun q => ht q.1)
  obtain ⟨A, G, nu, hI, ku, e1, e2, e3, e4, e5⟩ := exists_glue_curveFactor 𝒜 h D₀ hℓ m hU 𝒱₁ hW₁ ht c τ hfl hcyl D' 𝒱' hW' ht' c' nc hl hl' hA hA' 𝒱 hd p hW c₃ hZ₀ hZ hP hol hsc hs hs' hZ' hP' hol' k hC hn hm hp
  refine ⟨_, A, G, nu, hI, ku, e1, fun x => ?_, fun f y _ v => ?_, e4, e5⟩
  · obtain ⟨w, h1, h2⟩ := e2 x
    exact isRelatedOnPart_of_pair (𝒪 := 𝒪) 𝒜 h D₀ hℓ m 𝒱₁ 𝒱 D' 𝒱' hd p h1 h2
  · let g := ((isSplit_map 𝒜 h 𝓁.cylPart).formU hℓ m).symm f
    have h1 : γ.symm (G f).1 = g.1 := (congrArg (fun z => γ.symm (Prod.fst z)) (e3 f)).trans (γ.symm_apply_apply _)
    have h2 : (mapBundle 𝒜 h).ev hℓ m (𝓁.cylPart.val true y) ((isSplit_map 𝒜 h 𝓁.cylPart).formU hℓ m g) = (mapBundle 𝒜 (𝓁.cylPart.restr_map h true)).ev hℓ m y g.1 := (isSplit_map 𝒜 h 𝓁.cylPart).formS_apply hℓ _ true y
    rw [show (isSplit_map 𝒜 h 𝓁.cylPart).formU hℓ m g = f from ContinuousLinearEquiv.apply_symm_apply _ f] at h2
    rw [h1, h2]

end Cylinders

include hfl hcyl in
set_option maxHeartbeats 4000000 in
/-- **A floor without trivial cylinders**, in the same form. -/
theorem hasFactor_curves_of_empty [Nonempty X.S] (h0 : 𝓁.cyl = ∅) (hW : W.pts ⊆ Z₀) (hZ₀ : Z₀.Finite) (hZ : Z = Z₀ ∪ range 𝒦.pt) (hP : ∀ p, 𝒦.pt p ∉ Z₀) (hol : holFields X.j Z = ⊥)
    (hZ' : Z' = 𝓁.cylPart.val true ⁻¹' Z₀ ∪ range 𝒦'.pt) (hP' : ∀ p, 𝒦'.pt p ∉ 𝓁.cylPart.val true ⁻¹' Z₀) (hol' : holFields (𝓁.cylPart.surf true).j Z' = ⊥)
    {S₀ : FredholmOp (LinearMap.ker (cutLevel c (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] K → ℝ)) ((mapBundle 𝒜 h).sp ℓ hℓ m)} (k : ∀ y, S₀.1 (ContinuousLinearEquiv.refl ℝ _ y) = ContinuousLinearEquiv.refl ℝ _ ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱₁ 𝒦 hW₁ c).op.1 y))
    (hp : (lA.map (Partition.IsSplit.pt 𝓁.cylPart true)).Perm l₀) :
    Orientation.HasFactor S₀ T' (conjOr (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) k (floorSurfOr 𝒜 h D₀ hℓ m 𝒱₁ 𝒦 hW₁ ht c τ hU hl hl')) (glue nc (floorSurfOr 𝒜 (𝓁.cylPart.restr_map h true) D' hℓ m 𝒱' 𝒦' hW' ht' c' τ (hU.part true) hA hA'))
      (Weyl.koszulExp (ptPr 𝒪 𝔉) l₀ (lA.map (Partition.IsSplit.pt 𝓁.cylPart true)))
      (fun x w => IsRelatedOnPart 𝒜 h 𝓁.cylPart true D₀ D' hℓ m Z₀ 𝒱₁ 𝒱' 𝓁 (c.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱₁ 𝒦 hW₁ c).incl x)) (c'.incl ((floorSplit 𝒜 (𝓁.cylPart.restr_map h true) (𝓁.cylPart.orbits 𝒪 true).hasOrbitEnds D' hℓ m 𝒱' 𝒦' hW' c').incl (α.symm w))))
      (fun f g => ∀ y ∉ (𝓁.cylPart.sys true).pts, ∀ v, (mapBundle 𝒜 (𝓁.cylPart.restr_map h true)).ev hℓ m y (γ.symm g) v = (mapBundle 𝒜 h).ev hℓ m (𝓁.cylPart.val true y) f v) (IsHolAmb W 𝒜 a u) := by
  have hx : ∀ x, x ∈ 𝓁.cylPart.U true := fun x => 𝓁.mem_cylPart_true.2 (h0 ▸ notMem_empty x)
  obtain ⟨A, G, nu, hI, ku, e1, e2, e3, e5⟩ := exists_glue_curveFactor_of_empty 𝒜 h D₀ hℓ m hU 𝒱₁ hW₁ ht c τ hfl hcyl D' 𝒱' hW' ht' c' nc hl hl' hA hA' h0 hx hW hZ₀ hZ hP hol hZ' hP' hol' k hp
  refine ⟨_, A, G, nu, hI, ku, e1, fun x => isRelatedOnPart_of_iso 𝒜 h D₀ hℓ m 𝒱₁ D' 𝒱' h0 hx (e2 x), fun f y hy v => ?_, fun _ x => Subsingleton.elim _ _, e5⟩
  have g1 : 𝓁.cylPart.val true y ∉ W.pts := fun h1 => hy ((pts_restr (𝓁.cylPart.sat true)).2 h1)
  have hφ : (isoPart (hU := 𝓁.cylPart.closed true) hx).φ (𝓁.cylPart.val true y) = y := pval_injective (hU := 𝓁.cylPart.closed true) (pval_isoPart hx _)
  have g2 := e3 f _ g1 v
  have g3 : (isoPart (hU := 𝓁.cylPart.closed true) hx).D (𝓁.cylPart.val true y) v = v := congrArg (fun L : E2 →L[ℝ] E2 => L v) (mfderiv_toPart hx _)
  rw [g3, hφ, tanG_isoPart 𝒜 hx g1 (BunMap.ev_P (B := mapBundle 𝒜 h) f g1 v)] at g2
  exact g2

end Floor

end SFT
