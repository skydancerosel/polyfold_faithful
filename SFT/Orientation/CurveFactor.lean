import SFT.Orientation.ChartCylinders
import SFT.Orientation.InterfaceConstants
import SFT.Orientation.RelatedIso

/-!
# A floor as its curves and its trivial cylinders, for any data on the curves

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8 and Proposition 1.7.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

The operator of a floor is, up to a compact operator, the operator of its curves plus an isomorphism over the trivial cylinders. In `exists_glue_floorSurfOr_cylinders` the variations and the points on the curves come from the floor. Here they are arbitrary, so that the operator of the curves can be replaced by any operator `T'` which is isomorphic to it, for example the linearization in a chart centred at the curves.

* `exists_lineOr`: the orientation of the shift of one floor for which `ℝ^I ≅ ℝ` gives `lineK`.
* `exists_glue_first`: another name for the first summand.
* `holFields_part`: no holomorphic fields on a part. `isoPart`: a part which contains every point is the whole surface.
* `varForm_eq_cr_part`: the form of a variation on a part where the map is holomorphic.
* `ev_op_of_related`, `op_eq_of_related`: where the map is holomorphic related elements have the same image.
* **`exists_glue_curveFactor`**: a floor with trivial cylinders. **`exists_glue_curveFactor_of_empty`**: a floor without trivial cylinders.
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

open NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition SFT.Orientation

namespace Orientation

/-- The orientation of the shift of one floor for which `ℝ^I ≅ ℝ` gives `lineK`. -/
theorem exists_lineOr (I : Type) [Fintype I] [Unique I] : ∃ τ : Or (zK (I → ℝ)), conjOr (ContinuousLinearEquiv.funUnique I ℝ ℝ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) τ = lineK := by
  refine ⟨conjOr (ContinuousLinearEquiv.funUnique I ℝ ℝ).symm (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) lineK, ?_⟩
  have h : ∀ v, (zK ℝ).1 (ContinuousLinearEquiv.refl ℝ ℝ v) = ContinuousLinearEquiv.refl ℝ PUnit.{1} ((zK ℝ).1 v) := fun _ => rfl
  rw [conjOr_conjOr_congr _ _ h (fun v => (ContinuousLinearEquiv.funUnique I ℝ ℝ).apply_symm_apply v) fun _ => rfl]
  exact conjOr_refl h _

variable {E F E₁ F₁ E₂ F₂ C D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

/-- **Another name for the first summand.** -/
theorem exists_glue_first {S : FredholmOp E F} {T : FredholmOp E₁ F₁} {T' : FredholmOp E₂ F₂} {U : FredholmOp C D} {A : E ≃L[ℝ] (E₁ × C)} {G : F ≃L[ℝ] (F₁ × D)} {a : E₁ ≃L[ℝ] E₂} {g : F₁ ≃L[ℝ] F₂} (n : Near A G S (prodOp T U)) (n' : Near a g T T') (hU : IsIso U) :
    ∃ nu : Near (A.trans (a.prodCongr (ContinuousLinearEquiv.refl ℝ C))) (G.trans (g.prodCongr (ContinuousLinearEquiv.refl ℝ D))) S (prodOp T' U),
      ∀ {r : Or S} {k : ℕ} {o : Or T}, glue n r = sgn k (sumRay o (unitOr hU)) → glue nu r = sgn k (sumRay (glue n' o) (unitOr hU)) := by
  have h1 := n'.sum (near_id U)
  refine ⟨n.trans h1, fun {r k o} h => ?_⟩
  rw [← glue_glue n h1, h, glue_sgn, glue_sum n' (near_id U) h1, glue_id]

end Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {X : NodedSurface} {W : EndSystem X} [Fintype W.Γ]

attribute [local instance] Classical.propDecidable

/-! ## 1. Holomorphic fields on a part -/

/-- Without holomorphic fields on the surface there are none on a part. -/
theorem holFields_part (𝒰 : W.Partition Bool) (p : ∀ i, (𝒰.surf i).S) (i : Bool) {Z : Set X.S} (h : holFields X.j Z = ⊥) : holFields (𝒰.surf i).j (𝒰.val i ⁻¹' Z) = ⊥ :=
  have : ∀ i, Nonempty (𝒰.surf i).S := fun i => ⟨p i⟩
  have : Nonempty X.S := ⟨𝒰.val i (p i)⟩
  holFields_of_emb (X := X.conn) (X' := (𝒰.surf i).conn) (𝒰.emb p i) (by
    have h1 : range (𝒰.emb p i).f = (𝒰.U i : Set X.S) := ext fun x => ⟨fun ⟨y, hy⟩ => hy ▸ pval_mem (hU := 𝒰.closed i) y, fun hx => exists_pval (hU := 𝒰.closed i) hx⟩
    exact (congrArg IsClosed h1).mpr (𝒰.closed i)) (fun _ hy => hy) h

/-! ## 2. A part which contains every point -/

section Whole

variable {X : NodedSurface} {U : Opens X.S} {hU : IsClosed (U : Set X.S)}

theorem contMDiff_toPart (hx : ∀ x, x ∈ U) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun x => (exists_pval (hU := hU) (hx x)).choose := fun x => by
  obtain ⟨y, rfl⟩ := exists_pval (hU := hU) (hx x)
  obtain ⟨g, h1, h2⟩ := (isEmb_pval U hU).inv y
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  change (exists_pval (hU := hU) (hx z)).choose = g z
  conv_rhs => rw [← (exists_pval (hU := hU) (hx z)).choose_spec]
  exact (h1 _).symm

theorem mfderiv_toPart (hx : ∀ x, x ∈ U) (x : X.S) : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun x => (exists_pval (hU := hU) (hx x)).choose) x : E2 →L[ℝ] E2) = ContinuousLinearMap.id ℝ E2 := by
  have h1 := (hasMFDerivAt_pval (hU := hU) (exists_pval (hU := hU) (hx x)).choose).comp x ((contMDiff_toPart (hU := hU) hx x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : (pval hU ∘ fun x => (exists_pval (hU := hU) (hx x)).choose) = id := funext fun x => (exists_pval (hU := hU) (hx x)).choose_spec
  rw [h2] at h1
  have h3 := h1.mfderiv
  rw [mfderiv_id] at h3
  exact (ContinuousLinearMap.id_comp _).symm.trans h3.symm

/-- A part which contains every point is the whole surface. -/
def isoPart (hx : ∀ x, x ∈ U) : X.Iso (X.part U hU) where
  φ :=
    { toFun := fun x => (exists_pval (hU := hU) (hx x)).choose
      invFun := pval hU
      left_inv := fun x => (exists_pval (hU := hU) (hx x)).choose_spec
      right_inv := fun y => pval_injective (exists_pval (hU := hU) (hx (pval hU y))).choose_spec
      contMDiff_toFun := contMDiff_toPart hx
      contMDiff_invFun := contMDiff_pval }
  holo x := by
    have h1 := mfderiv_toPart (hU := hU) hx x
    have h2 : (X.part U hU).j.J (exists_pval (hU := hU) (hx x)).choose = X.j.J x := congrArg X.j.J (exists_pval (hU := hU) (hx x)).choose_spec
    refine ContinuousLinearMap.ext fun v => ?_
    have h3 := congrArg (fun L : E2 →L[ℝ] E2 => L (X.j.J x v)) h1
    have h4 := congrArg (fun L : E2 →L[ℝ] E2 => X.j.J x (L v)) h1
    exact h3.trans (h4.symm.trans (congrArg (fun L : E2 →L[ℝ] E2 => L _) h2.symm))
  nodes := by
    ext q
    constructor
    · rintro ⟨q, hq, rfl⟩
      change Sym2.map (pval hU) (Sym2.map _ q) ∈ X.nodes
      rw [Sym2.map_map]
      convert hq
      exact (Sym2.map_congr fun x _ => (exists_pval (hU := hU) (hx x)).choose_spec).trans (congrFun Sym2.map_id q)
    · intro hq
      refine ⟨q.map (pval hU), hq, ?_⟩
      rw [Sym2.map_map]
      exact (Sym2.map_congr fun y _ => pval_injective (exists_pval (hU := hU) (hx (pval hU y))).choose_spec).trans (congrFun Sym2.map_id q)

theorem pval_isoPart (hx : ∀ x, x ∈ U) (x : X.S) : pval hU ((isoPart (hU := hU) hx).φ x) = x := (exists_pval (hU := hU) (hx x)).choose_spec

end Whole

/-! ## 3. Vector fields and variations on a part -/

section Parts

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

omit [Fintype W.Γ] in
/-- The variation of the map by a vector field on the part. -/
theorem tanField_part {a : X.S → ℝ} {u : X.S → Q} (𝒰 : W.Partition Bool) (i : Bool) (hh : W.IsSmoothCylMap J.Jtilde a u) (𝒜 : Ambient J Φ) (Y : (𝒰.surf i).S → E2) {y : (𝒰.surf i).S} (hy : y ∉ (𝒰.sys i).pts) :
    tanField Φ (fun y => a (𝒰.val i y)) (fun y => u (𝒰.val i y)) Y y = X.d (ambMap Φ a u) (𝒰.val i y) (Y y) := by
  have h1 : 𝒰.val i y ∉ W.pts := fun h1 => hy ((pts_restr (𝒰.sat i)).2 h1)
  exact congrArg (fun L : E2 →L[ℝ] ℝ × (ι → ℝ) => L (Y y)) (d_part (hU := 𝒰.closed i) ((smooth_ambMap 𝒜 (hh.smooth _ h1).1 (hh.smooth _ h1).2).mdifferentiableAt (by simp)))

/-- **On a part where the map is holomorphic, the form of a variation is the linearized operator applied to `T(a,u) Y`.** -/
theorem varForm_eq_cr_part (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) (𝒰 : W.Partition Bool) [∀ i, Fintype (𝒰.sys i).Γ] (i : Bool) (hJ : IsHolAmb (𝒰.sys i) 𝒜 (fun y => a (𝒰.val i y)) fun y => u (𝒰.val i y))
    {Y : X.S → E2} (hY : SmoothVectorField Y) {B : Omega01 X.j} (hB : IsDbar X.j Y ((Complex.I / 2) • B).val) (hB0 : ∀ y ∈ W.pts, B.val y = 0) (y : (𝒰.surf i).S) :
    varForm 𝒜 a u B.val (𝒰.val i y) = (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (tanField Φ a u Y) (𝒰.val i y) := by
  by_cases hy : y ∈ (𝒰.sys i).pts
  · have hy' := (pts_restr (𝒰.sat i)).1 hy
    rw [cr_pt _ _ hy', varForm_zero 𝒜 a u (hB0 _ hy')]
  have : Nonempty (𝒰.surf i).S := ⟨y⟩
  have : Nonempty X.S := ⟨𝒰.val i y⟩
  obtain ⟨B', hB'⟩ : ∃ B' : Omega01 (𝒰.surf i).j, ∀ y, B'.val y = B.val (𝒰.val i y) := by
    let e : HolEmb (𝒰.surf i).j X.j := HolEmb.ofOpens X.j (𝒰.U i) y
    have k0 : ∀ y, ∀ v : E2, (tf e.f y : E2 →L[ℝ] E2) v = v := fun y v => congrArg (fun L : E2 →L[ℝ] E2 => L v) (mfderiv_opens_val (U := 𝒰.U i) y)
    exact ⟨e.pullΩ B, fun y => ContinuousLinearMap.ext fun v => (k0 y _).symm.trans ((e.tf_pullΩ B y v).trans (congrArg (fun z : E2 => (B.val (e.f y) z : E2)) (k0 y v)))⟩
  obtain ⟨k1, k2⟩ := isDbar_part 𝒰 i y hY hB
  have k3 : (fun y => ((Complex.I / 2) • B).val (𝒰.val i y)) = ((Complex.I / 2) • B').val := funext fun y => ContinuousLinearMap.ext fun v =>
    smul_val_part 𝒰 i B B' _ y v (congrArg (fun L : E2 →L[ℝ] E2 => L v) (hB' y)).symm
  have k4 : IsDbar (𝒰.surf i).j (fun y => Y (𝒰.val i y)) ((Complex.I / 2) • B').val := k3 ▸ k2
  have e1 := varForm_eq_cr (𝒰.restr_map h i) hJ k1 k4 (fun z hz => (hB' z).trans (hB0 _ ((pts_restr (𝒰.sat i)).1 hz))) y
  have sp := isSplit_map 𝒜 h 𝒰
  refine (varForm_part 𝒰 𝒜 h (hB' y).symm hy).trans (e1.trans ((congrFun (cr_congr_off fun z hz => tanField_part 𝒰 i h 𝒜 _ hz) y).trans (𝒰.cr_restr sp.P sp.K sp.A (h := tanField Φ a u Y) i y fun h1 => ?_)))
  exact (smooth_tanField (𝒜 := 𝒜) h hY h1).mdifferentiableAt (by simp)

end Parts

/-! ## 4. Related elements and the operators -/

section Op

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}

/-- The Cauchy–Riemann operator is additive on sections which are differentiable off the points with weights. -/
theorem cr_add_off {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {f g : X.S → F} (hf : ∀ y ∉ W.pts, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) f y) (hg : ∀ y ∉ W.pts, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) g y) (y : X.S) :
    B.cr A (fun z => f z + g z) y = B.cr A f y + B.cr A g y := by
  by_cases hy : y ∈ W.pts
  · rw [cr_pt _ _ hy, cr_pt _ _ hy, cr_pt _ _ hy, add_zero]
  · have h1 : X.d (fun z => f z + g z) y = X.d f y + X.d g y := ((hf y hy).hasMFDerivAt.add (hg y hy).hasMFDerivAt).mfderiv
    ext1 v
    rw [cr_off _ _ hy, _root_.add_apply, cr_off _ _ hy, cr_off _ _ hy, _root_.add_apply, _root_.add_apply, _root_.add_apply, dbar_apply _ _ hy, dbar_apply _ _ hy, dbar_apply _ _ hy, h1]
    simp only [_root_.add_apply, map_add, smul_add]
    abel

variable (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (ho : HasOrbitEnds W J a u) (D₀ D₁ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  {I : Type} [Fintype I] [DecidableEq I] {Z₀ Z₁ Z₂ : Set X.S} {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [CompleteSpace V₂]
  (𝒱₁ : DomainVar X.j Z₁ V₁) (𝒱₂ : DomainVar X.j Z₂ V₂) (𝓁 : FloorLevels W I) (hW₁ : W.pts ⊆ Z₁) (hW₂ : W.pts ⊆ Z₂)

/-- **At a point where the map is holomorphic related elements have the same image under the operators with variations.** The hypothesis `hv` is the equation of the variations at `y`; it holds if the map is holomorphic near `y`. -/
theorem ev_op_of_related {y : X.S} (hv : ∀ {Y : X.S → E2}, SmoothVectorField Y → ∀ {B : Omega01 X.j}, IsDbar X.j Y ((Complex.I / 2) • B).val → (∀ y ∈ W.pts, B.val y = 0) → varForm 𝒜 a u B.val y = (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (tanField Φ a u Y) y)
    {w₁ : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w₂ : V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {t : ℝ} (hw : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 w₁ w₂ t) :
    (mapBundle 𝒜 h).ev hℓ m y (plusOp (varCol 𝒜 h ho D₁ hℓ m 𝒱₂ hW₂) (floorMapOp 𝒜 h ho D₁ hℓ m) w₂) = (mapBundle 𝒜 h).ev hℓ m y (plusOp (varCol 𝒜 h ho D₀ hℓ m 𝒱₁ hW₁) (floorMapOp 𝒜 h ho D₀ hℓ m) w₁) := by
  obtain ⟨r, Y, a1, a2, a3, a4⟩ := hw
  obtain ⟨s, hs, hs0⟩ := 𝓁.exists_shift (𝒜 := 𝒜) h m D₀ hℓ
  obtain ⟨s', hs', hs0'⟩ := 𝓁.exists_cylShift (𝒜 := 𝒜) h m D₀ hℓ
  have hd : ∀ (D : PunctChoice W J a u) (q : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ), ∀ y ∉ W.pts, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) (fun z => fullEv m (isMatched_mapBundle 𝒜 h) (D.fields 𝒜 h) hℓ z q) y := fun D q y hy =>
    (mdiff_of_maps (by omega) (sev_mem (isMatched_mapBundle 𝒜 h) _).1 hy).add (((D.fields 𝒜 h).smooth _ _ hy).mdifferentiableAt (by simp))
  have ht : ∀ y ∉ W.pts, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) (tanField Φ a u Y) y := fun y hy => (smooth_tanField (𝒜 := 𝒜) h a1 hy).mdifferentiableAt (by simp)
  -- the element of the constants
  let q : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ := s r - t • s' r
  have hq : ∀ y ∉ W.pts, fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y q = 𝓁.shiftF ι r y - t • 𝓁.cylF ι r y := fun y hy => by
    rw [map_sub, map_smul]; exact congrArg₂ (fun p p' => p - t • p') (hs r y hy) (hs' r y hy)
  have hq0 : (D₀.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m q = 0 := by rw [map_sub, map_smul, hs0, hs0', smul_zero, sub_zero]
  have e2 : (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (fun z => fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ z w₂.2) =
      (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) fun z => fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ z w₁.2 + (tanField Φ a u Y z + fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ z q) :=
    cr_congr_off fun y hy => by rw [a4 y hy, hq y hy]
  refine (plusOp_varCol 𝒜 h ho D₁ hℓ m 𝒱₂ hW₂ w₂.1 w₂.2.1 w₂.2.2 y).trans (Eq.symm ((plusOp_varCol 𝒜 h ho D₀ hℓ m 𝒱₁ hW₁ w₁.1 w₁.2.1 w₁.2.2 y).trans ?_))
  have e3 : (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (fun z => fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ z q) y = 0 := by
    refine ((D₀.fields 𝒜 h).crFull_ev (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m q.1 q.2 y).symm.trans ?_
    rw [show ((q.1, q.2) : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) = q from rfl, hq0, map_zero]
  have e6 := hv a1 a3 (fun x hx => ContinuousLinearMap.ext fun v => by
    rw [omega_sub_apply, (𝒱₁.off _ _ (hW₁ hx)).self_of_nhds, (𝒱₂.off _ _ (hW₂ hx)).self_of_nhds, sub_self]; rfl)
  have e4 := (congrFun e2 y).trans ((cr_add_off (B := mapBundle 𝒜 h) (A := mapTerm 𝒜 a u) (hd D₀ w₁.2) (g := fun z => tanField Φ a u Y z + fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ z q) (fun z hz => (ht z hz).add (hd D₀ q z hz)) y).trans
    (congrArg (_ + ·) ((cr_add_off ht (hd D₀ q) y).trans ((congrArg₂ (· + ·) e6.symm e3).trans (add_zero _)))))
  have e5 : varForm 𝒜 a u (𝒱₁.A w₁.1).val y = varForm 𝒜 a u (𝒱₁.A w₁.1 - 𝒱₂.A w₂.1).val y + varForm 𝒜 a u (𝒱₂.A w₂.1).val y := by
    rw [← varForm_add]
    refine congrArg (fun A => varForm 𝒜 a u A y) (funext fun x => ContinuousLinearMap.ext fun w => ?_)
    change _ = (𝒱₁.A w₁.1 - 𝒱₂.A w₂.1).val x w + (𝒱₂.A w₂.1).val x w
    rw [omega_sub_apply, sub_add_cancel]
  rw [e5, ← add_assoc]
  exact congrArg (· + _) e4.symm

/-- **At a holomorphic map related elements have the same image under the operators with variations.** -/
theorem op_eq_of_related (hJ : IsHolAmb W 𝒜 a u) {w₁ : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w₂ : V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {t : ℝ} (hw : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 w₁ w₂ t) :
    plusOp (varCol 𝒜 h ho D₁ hℓ m 𝒱₂ hW₂) (floorMapOp 𝒜 h ho D₁ hℓ m) w₂ = plusOp (varCol 𝒜 h ho D₀ hℓ m 𝒱₁ hW₁) (floorMapOp 𝒜 h ho D₀ hℓ m) w₁ :=
  EndSystem.EndBundle.ev_inj (B := mapBundle 𝒜 h) fun y => ev_op_of_related 𝒜 h ho D₀ D₁ hℓ m 𝒱₁ 𝒱₂ 𝓁 hW₁ hW₂ (fun hY _ hB hB0 => varForm_eq_cr h hJ hY hB hB0 y) hw

end Op

/-! ## 5. A floor with trivial cylinders -/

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

/-- The operator over the trivial cylinders of the floor. -/
abbrev cylFactor : FredholmOp X₃ ((mapBundle 𝒜 (𝓁.cylPart.restr_map h false)).sp ℓ hℓ m) :=
  c₃.op (varCol 𝒜 (𝓁.cylPart.restr_map h false) (𝓁.cylPart.orbits 𝒪 false).hasOrbitEnds (𝓁.cylPart.choice D₀ false) hℓ m (DomainVar.restr 𝓁.cylPart p 𝒱 (DomainVar.partE hd) (DomainVar.partE_val hd) false) (pts_part 𝓁.cylPart (hW.trans subset_union_left) false))
    (floorMapOp 𝒜 (𝓁.cylPart.restr_map h false) (𝓁.cylPart.orbits 𝒪 false).hasOrbitEnds (𝓁.cylPart.choice D₀ false) hℓ m)

include hfl hcyl in
set_option maxHeartbeats 4000000 in
/-- **A floor as its curves and its trivial cylinders**, for any data on the curves, in the coordinates of any operator `T'` which is isomorphic to the operator of the curves. `S₀` is the operator of the floor, possibly with another splitting of the shifts. The coordinates satisfy: `x` is related to the pair of an element `w` of the curves and
of the second coordinate over the cylinders, and `w` is related to the element of the curves for the first coordinate. -/
theorem exists_glue_curveFactor [Nonempty X.S] [Subsingleton (𝒱.partV 𝓁.cylPart false)] (hZ₀ : Z₀.Finite) (hZ : Z = Z₀ ∪ range 𝒦.pt) (hP : ∀ p, 𝒦.pt p ∉ Z₀) (hol : holFields X.j Z = ⊥)
    (hsc : ∀ y ∈ 𝓁.cyl, SimplyConnectedSpace (connectedComponent y) ∧ (Z₀ ∩ connectedComponent y).ncard = 2) (hs : ∀ p, 𝒦.pt p ∉ 𝓁.cyl → s p) (hs' : ∀ y ∈ 𝓁.cyl, ∃! p, s p ∧ 𝒦.pt p ∈ connectedComponent y)
    (hZ' : Z' = 𝓁.cylPart.val true ⁻¹' Z₀ ∪ range 𝒦'.pt) (hP' : ∀ p, 𝒦'.pt p ∉ 𝓁.cylPart.val true ⁻¹' Z₀) (hol' : holFields (𝓁.cylPart.surf true).j Z' = ⊥)
    {S₀ : FredholmOp (LinearMap.ker (cutLevel c (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] K → ℝ)) ((mapBundle 𝒜 h).sp ℓ hℓ m)} (k : ∀ y, S₀.1 (ContinuousLinearEquiv.refl ℝ _ y) = ContinuousLinearEquiv.refl ℝ _ ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱₁ 𝒦 hW₁ c).op.1 y))
    (hC : IsCylUnion (𝓁.cylPart.orbits 𝒪 false) pp nn ((𝒦.sub s).ptAt 𝓁.cylPart false)) (hn : lC.Nodup) (hm : ∀ q, q ∈ lC) (hp : (lA.map (Partition.IsSplit.pt 𝓁.cylPart true) ++ (pairList pp nn lC).map (Partition.IsSplit.pt 𝓁.cylPart false)).Perm l₀) :
    ∃ (A : _ ≃L[ℝ] (E₂ × X₃)) (G : _ ≃L[ℝ] (F₂ × _)) (nu : Orientation.Near A G S₀ (Orientation.prodOp T' (cylFactor (𝒪 := 𝒪) 𝒜 h D₀ hℓ m 𝒱 hd p hW c₃))) (hI : IsIso (cylFactor (𝒪 := 𝒪) 𝒜 h D₀ hℓ m 𝒱 hd p hW c₃)) (ku : ℕ),
      (ku : ZMod 2) = Weyl.koszulExp (ptPr 𝒪 𝔉) l₀ (lA.map (Partition.IsSplit.pt 𝓁.cylPart true) ++ (pairList pp nn lC).map (Partition.IsSplit.pt 𝓁.cylPart false)) ∧
      (∀ x, ∃ w, IsRelated 𝒜 h D₀ D₀ hℓ m Z₀ 𝒱₁ 𝒱 𝓁 (c.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱₁ 𝒦 hW₁ c).incl x)) (pairS 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝓁.cylPart (DomainVar.partE hd) (w, c₃.incl (A x).2)) 1 ∧
        IsRelated 𝒜 (𝓁.cylPart.restr_map h true) (𝓁.cylPart.choice D₀ true) D' hℓ m (𝓁.cylPart.val true ⁻¹' Z₀) (DomainVar.restr 𝓁.cylPart p 𝒱 (DomainVar.partE hd) (DomainVar.partE_val hd) true) 𝒱' (𝓁.onPart 𝓁.anchor_cylPart) w
          (c'.incl ((floorSplit 𝒜 (𝓁.cylPart.restr_map h true) (𝓁.cylPart.orbits 𝒪 true).hasOrbitEnds D' hℓ m 𝒱' 𝒦' hW' c').incl (α.symm (A x).1))) 1) ∧
      (∀ f, G f = (γ (((isSplit_map 𝒜 h 𝓁.cylPart).formU hℓ m).symm f).1, (((isSplit_map 𝒜 h 𝓁.cylPart).formU hℓ m).symm f).2)) ∧
      (IsHolAmb (𝓁.cylPart.sys false) 𝒜 (fun y => a (𝓁.cylPart.val false y)) (fun y => u (𝓁.cylPart.val false y)) → ∀ x, (G (S₀.1 x)).2 = (cylFactor (𝒪 := 𝒪) 𝒜 h D₀ hℓ m 𝒱 hd p hW c₃).1 (A x).2) ∧
      glue nu (conjOr (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) k (floorSurfOr 𝒜 h D₀ hℓ m 𝒱₁ 𝒦 hW₁ ht c τ hU hl hl')) =
        sgn ku (sumRay (glue nc (floorSurfOr 𝒜 (𝓁.cylPart.restr_map h true) D' hℓ m 𝒱' 𝒦' hW' ht' c' τ (hU.part true) hA hA')) (unitOr hI)) := by
  have hWs : W.pts ⊆ Z₀ ∪ range (𝒦.sub s).pt := hW.trans subset_union_left
  have hts : ((𝒦.sub s).onPart 𝓁.anchor_cylPart).IsTransversal Φ (fun y => a (𝓁.cylPart.val true y)) fun y => u (𝓁.cylPart.val true y) := (𝒦.sub s).isTransversal_onPart 𝓁.cylPart 𝒜 h 𝓁.anchor_cylPart fun p => ht p.1
  obtain ⟨c₂, -⟩ := ConstraintCut.exists_ofKer (((𝒦.sub s).onPart 𝓁.anchor_cylPart).conV_surjective (V := 𝒱.partV 𝓁.cylPart true) 𝒜 (𝓁.cylPart.restr_map h true) (𝓁.cylPart.choice D₀ true) hℓ m hts)
  obtain ⟨A, G, nA, hI, ku, e1, e2, e3, e4⟩ := exists_glue_floorSurfOr_cylinders 𝒜 h D₀ hℓ m hU 𝒱₁ hW₁ ht c τ 𝒱 hd p hW c₂ c₃ hl hl' hA hA' hZ₀ hZ hP hol hsc hs hs' k hC hn hm hp
  -- the curves
  have : Nonempty (𝓁.cylPart.surf true).S := ⟨p true⟩
  have hols : holFields X.j (Z₀ ∪ range (𝒦.sub s).pt) = ⊥ := holFields_eq_bot_of_comp (isThreePt_sub hs' hP hsc) (fun x hx hx' => by
    rw [hZ] at hx
    rcases hx with hx | ⟨q, rfl⟩
    exacts [Or.inl hx, Or.inr ⟨⟨q, hs q hx'⟩, rfl⟩]) hol
  have hZs : 𝓁.cylPart.val true ⁻¹' (Z₀ ∪ range (𝒦.sub s).pt) = 𝓁.cylPart.val true ⁻¹' Z₀ ∪ range ((𝒦.sub s).onPart 𝓁.anchor_cylPart).pt := by
    ext y
    refine or_congr Iff.rfl ⟨fun ⟨q, hq⟩ => ⟨⟨q, hq ▸ pval_mem (hU := 𝓁.cylPart.closed true) y⟩, pval_injective (hU := 𝓁.cylPart.closed true) (((𝒦.sub s).val_ptAt true _).trans hq)⟩, fun ⟨q, hq⟩ => ⟨q.1, ((𝒦.sub s).val_ptAt true q).symm.trans (congrArg _ hq)⟩⟩
  obtain ⟨Θ, hΘ, r1, r2⟩ := floorSurfOr_indep 𝒜 (𝓁.cylPart.restr_map h true) hℓ m (D₀ := 𝓁.cylPart.choice D₀ true) (D₁ := D') hfl hcyl (DomainVar.restr 𝓁.cylPart p 𝒱 (DomainVar.partE hd) (DomainVar.partE_val hd) true) 𝒱' (pts_part 𝓁.cylPart hWs true) hW' hts ht' c₂ c' τ (hU.part true) hA hA'
    (hZ₀.preimage (pval_injective (hU := 𝓁.cylPart.closed true)).injOn) (pts_part 𝓁.cylPart hW true) hZs hZ' (fun q hq => hP q.1.1 (((𝒦.sub s).val_ptAt true q).subst (motive := (· ∈ Z₀)) hq)) hP' (holFields_part 𝓁.cylPart p true hols) hol'
  obtain ⟨nu, hnu⟩ := exists_glue_first nA (hΘ.trans nc) hI
  refine ⟨_, _, nu, hI, ku, e1, fun x => ⟨_, e2 x, ?_⟩, fun f => ?_, fun hJ x => ?_, (hnu e4).trans ?_⟩
  · have h1 := r1 (A x).1
    have h2 : α.symm ((A.trans ((Θ.trans α).prodCongr (ContinuousLinearEquiv.refl ℝ X₃))) x).1 = Θ (A x).1 := α.symm_apply_apply _
    rw [h2]; exact h1
  · exact Prod.ext (congrArg γ (congrArg Prod.fst (e3 f))) (congrArg Prod.snd (e3 f) :)
  · have h3 := op_pairS 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝓁.cylPart p 𝒱 (DomainVar.partE hd) (DomainVar.partE_val hd) hWs (c₂.incl ((floorSplit 𝒜 (𝓁.cylPart.restr_map h true) (𝓁.cylPart.orbits 𝒪 true).hasOrbitEnds (𝓁.cylPart.choice D₀ true) hℓ m (DomainVar.restr 𝓁.cylPart p 𝒱 (DomainVar.partE hd) (DomainVar.partE_val hd) true) ((𝒦.sub s).onPart 𝓁.anchor_cylPart) (pts_part 𝓁.cylPart hWs true) c₂).incl (A x).1), c₃.incl (A x).2)
    refine (congrArg Prod.snd (e3 (S₀.1 x)) :).trans (EndSystem.EndBundle.ev_inj (B := mapBundle 𝒜 (𝓁.cylPart.restr_map h false)) fun y => ?_)
    have h1 := ev_op_of_related 𝒜 h 𝒪.hasOrbitEnds D₀ D₀ hℓ m 𝒱₁ 𝒱 𝓁 hW₁ hWs (y := 𝓁.cylPart.val false y) (fun hY _ hB hB0 => varForm_eq_cr_part 𝒜 h 𝓁.cylPart false hJ hY hB hB0 y) (e2 x)
    have h4 : ∀ g, (mapBundle 𝒜 h).ev hℓ m (𝓁.cylPart.val false y) ((isSplit_map 𝒜 h 𝓁.cylPart).formU hℓ m g) = (mapBundle 𝒜 (𝓁.cylPart.restr_map h false)).ev hℓ m y g.2 := fun g => (isSplit_map 𝒜 h 𝓁.cylPart).formS_apply hℓ _ false y
    have h5 := (h4 (((isSplit_map 𝒜 h 𝓁.cylPart).formU hℓ m).symm (S₀.1 x))).symm.trans (congrArg ((mapBundle 𝒜 h).ev hℓ m (𝓁.cylPart.val false y)) ((((isSplit_map 𝒜 h 𝓁.cylPart).formU hℓ m).apply_symm_apply _).trans (k x)))
    exact h5.trans (h1.symm.trans ((congrArg ((mapBundle 𝒜 h).ev hℓ m (𝓁.cylPart.val false y)) h3).symm.trans (h4 _)))
  · rw [← glue_glue hΘ nc, r2]

end Cylinders

/-! ## 6. A floor without trivial cylinders -/

/-- The map to the part respects the points with weights. -/
theorem compatOn_isoPart {U : Opens X.S} {hU : IsClosed (U : Set X.S)} (hx : ∀ x, x ∈ U) : CompatOn (isoPart (hU := hU) hx) W (W.restr U hU) where
  Γ x := by
    change _ ↔ pval hU ((isoPart (hU := hU) hx).φ x) ∈ W.Γ
    rw [pval_isoPart]
  D x y := by
    change _ ↔ s(pval hU ((isoPart (hU := hU) hx).φ x), pval hU ((isoPart (hU := hU) hx).φ y)) ∈ W.D
    rw [pval_isoPart, pval_isoPart]
  w m x _ := by
    change _ = W.w m (pval hU ((isoPart (hU := hU) hx).φ x))
    rw [pval_isoPart]

include hfl hcyl in
set_option maxHeartbeats 4000000 in
/-- **A floor without trivial cylinders**, in the form of `exists_glue_curveFactor` with the zero operator `0 → 0` over the cylinders. -/
theorem exists_glue_curveFactor_of_empty [Nonempty X.S] (h0 : 𝓁.cyl = ∅) (hx : ∀ x, x ∈ 𝓁.cylPart.U true) (hW : W.pts ⊆ Z₀) (hZ₀ : Z₀.Finite) (hZ : Z = Z₀ ∪ range 𝒦.pt) (hP : ∀ p, 𝒦.pt p ∉ Z₀) (hol : holFields X.j Z = ⊥)
    (hZ' : Z' = 𝓁.cylPart.val true ⁻¹' Z₀ ∪ range 𝒦'.pt) (hP' : ∀ p, 𝒦'.pt p ∉ 𝓁.cylPart.val true ⁻¹' Z₀) (hol' : holFields (𝓁.cylPart.surf true).j Z' = ⊥)
    {S₀ : FredholmOp (LinearMap.ker (cutLevel c (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] K → ℝ)) ((mapBundle 𝒜 h).sp ℓ hℓ m)} (k : ∀ y, S₀.1 (ContinuousLinearEquiv.refl ℝ _ y) = ContinuousLinearEquiv.refl ℝ _ ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱₁ 𝒦 hW₁ c).op.1 y))
    (hp : (lA.map (Partition.IsSplit.pt 𝓁.cylPart true)).Perm l₀) :
    ∃ (A : _ ≃L[ℝ] (E₂ × PUnit.{1})) (G : _ ≃L[ℝ] (F₂ × PUnit.{1})) (nu : Orientation.Near A G S₀ (Orientation.prodOp T' (zK PUnit.{1}))) (hI : IsIso (zK PUnit.{1})) (ku : ℕ),
      (ku : ZMod 2) = Weyl.koszulExp (ptPr 𝒪 𝔉) l₀ (lA.map (Partition.IsSplit.pt 𝓁.cylPart true)) ∧
      (∀ x, IsRelatedAlong 𝒜 𝒜 (isoPart (hU := 𝓁.cylPart.closed true) hx) h (𝓁.cylPart.restr_map h true) D₀ D' hℓ m Z₀ 𝒱₁ 𝒱' 𝓁 (c.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱₁ 𝒦 hW₁ c).incl x))
          (c'.incl ((floorSplit 𝒜 (𝓁.cylPart.restr_map h true) (𝓁.cylPart.orbits 𝒪 true).hasOrbitEnds D' hℓ m 𝒱' 𝒦' hW' c').incl (α.symm (A x).1))) 0) ∧
      (∀ f, ∀ y ∉ W.pts, ∀ v, (mapBundle 𝒜 (𝓁.cylPart.restr_map h true)).ev hℓ m ((isoPart (hU := 𝓁.cylPart.closed true) hx).φ y) (γ.symm (G f).1) ((isoPart (hU := 𝓁.cylPart.closed true) hx).D y v) =
        tanG (isoPart (hU := 𝓁.cylPart.closed true) hx) 𝒜 𝒜 (fun y => u (𝓁.cylPart.val true y)) y ((mapBundle 𝒜 h).ev hℓ m y f v)) ∧
      glue nu (conjOr (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) k (floorSurfOr 𝒜 h D₀ hℓ m 𝒱₁ 𝒦 hW₁ ht c τ hU hl hl')) =
        sgn ku (sumRay (glue nc (floorSurfOr 𝒜 (𝓁.cylPart.restr_map h true) D' hℓ m 𝒱' 𝒦' hW' ht' c' τ (hU.part true) hA hA')) (unitOr hI)) := by
  let e := isoPart (hU := 𝓁.cylPart.closed true) hx
  have hv : ∀ y, 𝓁.cylPart.val true (e.φ y) = y := pval_isoPart hx
  have hc : CompatOn e W (𝓁.cylPart.sys true) := compatOn_isoPart hx
  have hlc : IsLocallyConstant fun _ : X.S => (0 : ℝ) := IsLocallyConstant.const 0
  have ha : ∀ y ∉ W.pts, a y = a (𝓁.cylPart.val true (e.φ y)) + 0 := fun y _ => by rw [hv, add_zero]
  have hu : ∀ y ∉ W.pts, u y = u (𝓁.cylPart.val true (e.φ y)) := fun y _ => by rw [hv]
  have : Nonempty (𝓁.cylPart.surf true).S := ⟨e.φ (Classical.arbitrary X.S)⟩
  have hfl' : ∀ y, 𝓁'.fl (e.φ y) = 𝓁.fl y := fun y => (congrFun hfl _).trans (congrArg 𝓁.fl (hv y))
  have h0' : 𝓁'.cyl = ∅ := hcyl.trans (by change 𝓁.cylPart.val true ⁻¹' 𝓁.cyl = ∅; rw [h0, preimage_empty])
  have hcyl' : ∀ y, e.φ y ∈ 𝓁'.cyl ↔ y ∈ 𝓁.cyl := fun y => by rw [h0, h0']; exact Iff.rfl
  have hs : 𝒱₁.SplitsOff 𝓁.cyl := h0 ▸ 𝒱₁.splitsOff_empty
  have hs' : 𝒱'.SplitsOff 𝓁'.cyl := h0' ▸ 𝒱'.splitsOff_empty
  have hZZ : e.φ ⁻¹' (𝓁.cylPart.val true ⁻¹' Z₀) = Z₀ := ext fun y => by change 𝓁.cylPart.val true (e.φ y) ∈ Z₀ ↔ _; rw [hv]
  -- the order of the punctures
  let l₁ := lA.map (Partition.IsSplit.pt 𝓁.cylPart true)
  have hpt : ∀ x, (along_map hc 𝒜 hlc ha hu h (𝓁.cylPart.restr_map h true)).pt (Partition.IsSplit.pt 𝓁.cylPart true x) = x := fun x => Subtype.ext (pval_injective (hU := 𝓁.cylPart.closed true) (hv _))
  have e₁ : lA = l₁.map (along_map hc 𝒜 hlc ha hu h (𝓁.cylPart.restr_map h true)).pt := by
    rw [List.map_map]; exact ((List.map_congr_left fun x _ => hpt x).trans (List.map_id lA)).symm
  have hϑ : ∀ x, Angle (𝒪.φ x) (e.chart ((𝓁.cylPart.orbits 𝒪 true).φ ((along_map hc 𝒜 hlc ha hu h (𝓁.cylPart.restr_map h true)).pt x))) 0 := fun x => by
    let x' := (along_map hc 𝒜 hlc ha hu h (𝓁.cylPart.restr_map h true)).pt x
    let ψ := e.chart ((𝓁.cylPart.orbits 𝒪 true).φ x')
    have hψ : X.IsHolChart ψ x.1 := (((𝓁.cylPart.orbits 𝒪 true).end_ x').pull hc hlc ha hu (Or.inl x.2)).end_.hol
    have h1 : ∀ z, ψ z = 𝒪.φ x z := fun z => by
      have h2 : (⟨𝓁.cylPart.val true x'.1, x'.2⟩ : W.Γ) = x := Subtype.ext (hv x.1)
      exact (congrArg (fun q : W.Γ => 𝒪.φ q (𝓁.cylPart.val true (e.φ z))) h2).trans (congrArg (𝒪.φ x) (hv z))
    have h0t : (0 : ℂ) ∈ ψ.target := hψ.2.1 ▸ ψ.map_source hψ.1
    refine ⟨1, one_pos, ?_⟩
    have h3 : (fun w => 𝒪.φ x (ψ.symm w)) =ᶠ[𝓝 0] id := (ψ.open_target.mem_nhds h0t) |> fun hh => Filter.mem_of_superset hh fun w hw => (h1 _).symm.trans (ψ.right_inv hw)
    rw [h3.deriv_eq, deriv_id]
    simp
  have hp' : l₀.Perm l₁ := hp.symm
  have hn₁ := hp'.nodup_iff.1 hl
  have hm₁ : ∀ x, x ∈ l₁ := fun x => hp'.mem_iff.1 (hl' x)
  obtain ⟨M, hM⟩ := exists_iso_relatedAlong (𝒪 := 𝒪) 𝒜 𝒜 e hc hlc ha hu h (𝓁.cylPart.restr_map h true) D₀ D' hℓ m 𝒱₁ 𝒱' 𝒦 𝒦' hW₁ hW' ht ht' c c' (hU.part true) τ hfl' hcyl' hs hs' hZ₀ hW hZZ hZ hZ' hP hP' hol hol' hn₁ hm₁ e₁ hA hA'
  obtain ⟨T, hN, t1, t2⟩ := floorSurfOr_transfer 𝒜 𝒜 e hc hlc ha hu h (𝓁.cylPart.restr_map h true) D₀ D' hℓ m 𝒱₁ 𝒱' 𝒦 𝒦' hW₁ hW' ht ht' c c' hU (hU.part true) τ hfl' hcyl' hs hs' hZ₀ hW hZZ hZ hZ' hP hP' hol hol' hn₁ hm₁ e₁ hA hA' hϑ M hM
  have hNc := hN.trans nc
  obtain ⟨n₀, hI, g0⟩ := exists_glue_noCylinder (glue hNc (floorSurfOr 𝒜 h D₀ hℓ m 𝒱₁ 𝒦 hW₁ ht c τ hU hn₁ hm₁))
  obtain ⟨nA, q⟩ := exists_glue_of_conj (hNc.trans n₀) k
  have hr := floorSurfOr_perm 𝒜 h D₀ hℓ m 𝒱₁ 𝒦 hW₁ ht c τ hU hl hl' hp'
  refine ⟨_, _, nA, hI, _, ZMod.natCast_zmod_val _, fun x => ?_, fun f y hy v => ?_, (q _).trans ?_⟩
  · have h1 : α.symm (α (M x)) = M x := α.symm_apply_apply _
    exact h1.symm ▸ hM x
  · have h1 : γ.symm (γ (T f)) = T f := γ.symm_apply_apply _
    refine Eq.trans ?_ (t1 f y hy v)
    exact congrArg (fun z => (mapBundle 𝒜 (𝓁.cylPart.restr_map h true)).ev hℓ m (e.φ y) z (e.D y v)) h1
  · let F₁ := floorSurfOr 𝒜 h D₀ hℓ m 𝒱₁ 𝒦 hW₁ ht c τ hU hn₁ hm₁
    have h1 : floorSurfOr 𝒜 h D₀ hℓ m 𝒱₁ 𝒦 hW₁ ht c τ hU hl hl' = sgZ (Weyl.koszulExp (ptPr 𝒪 𝔉) l₀ l₁) F₁ := by
      change _ = sgZ _ (floorSurfOr 𝒜 h D₀ hℓ m 𝒱₁ 𝒦 hW₁ ht c τ hU _ _)
      rw [hr, koszulExp_reverse _ hp' hl, sgZ_sgZ, CharTwo.add_self_eq_zero, sgZ_zero]
    have h2 : glue hNc F₁ = glue nc (floorSurfOr 𝒜 (𝓁.cylPart.restr_map h true) D' hℓ m 𝒱' 𝒦' hW' ht' c' τ (hU.part true) hA hA') := by
      rw [← glue_glue hN nc hNc]; exact congrArg _ t2
    rw [h1, sgZ, glue_sgn, ← glue_glue hNc n₀]
    refine congrArg _ (g0.trans ?_)
    rw [sgn_of_even Even.zero, h2]

end Floor

end SFT
