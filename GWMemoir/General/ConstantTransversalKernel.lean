import GWMemoir.General.ConstantTransversalDerivative
import GWMemoir.General.OrientationTangentSlices
import GWMemoir.General.FilledIndexCentre
import GWMemoir.General.EvaluationMaps

/-!
# The linearization at the constant maps on the sphere with three marked points

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), §4.4, Theorem 4.6; Appendix 5.11.

Let `D` be good data at a stable map of arithmetic genus `0` with three marked points and without nodes, and let `p` be a smooth
point of the family with `w_p = q` constant, at which the constraints are transversal. Then there are no stabilization points, and
the space of deformations is `0`. The derivative of the filled section `f̂` at `p` is complex linear for the complex structure `J_p` of the
tangent space. The evaluation `x ↦ T exp(x)(y)` at a point `y` maps its kernel injectively and complex linearly to `(T_qQ, J(q))`; if the
index is `dim Q`, the derivative is onto and the evaluation is an isomorphism.

## Main results

* `GoodData.isEmpty_constr`, `GoodData.stabSet_eq_empty`, `GoodData.subsingleton_deformations`;
* **`GoodData.valOf_eq_of_ker`**: the vectors of the kernel are constant along the surface;
* **`GoodData.scDeriv_tangentJ`**: `Df̂(p) ∘ J_p = J ∘ Df̂(p)`; `GoodData.valOf_tangentJ`: the evaluation is complex linear;
* **`surjective_and_bijective_of_index`**: a linear map of index `dim Q` with an injective map from its kernel to `T_qQ` is onto, and the
  kernel is mapped bijectively;
* `GoodData.fam_u_eq_mapOf`: the maps of the family are the maps `w_p`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ}

/-- **A surface without nodes is connected.** -/
theorem preconnectedSpace_of_isEmpty (X : NodalSurface m) [IsEmpty X.nodes] : PreconnectedSpace X.S := by
  have := X.connected
  let s : Quot (fun x y : X.S => s(x, y) ∈ X.nodes) → X.S :=
    Quot.lift id fun _ _ h => (IsEmpty.false (⟨_, h⟩ : X.nodes)).elim
  have h1 : Continuous s := continuous_quot_lift _ continuous_id
  have h2 : Surjective s := fun x => ⟨Quot.mk _ x, rfl⟩
  have := h2.connectedSpace h1
  infer_instance

namespace GoodData

variable {α : StableMap om m 3 (δ 0)} (D : GoodData α) {J : AlmostComplexStructure E Q} (hJ : IsTame om J)
  {p : D.ParSp 0} {q : Q}

/-! ## 1. The finite-dimensional part -/

include hJ in
/-- **There are no constraints** at a family containing a constant map with transversal constraints. -/
theorem isEmpty_constr (hp : p ∈ D.orientedSet hJ) (hq : ∀ y, D.mapOf p y = q) : IsEmpty (Fin D.constr.ns) :=
  ⟨fun i => by
    obtain ⟨N, hN, -⟩ := D.exists_constrIso hJ hp i
    have h1 : (dAt (expMap D.L α.u (D.secOf p)) (D.constr.pt i) : E2 →L[ℝ] E) = 0 := by
      have e : expMap D.L α.u (D.secOf p) = fun _ => q := funext hq
      rw [e]; exact mfderiv_const
    obtain ⟨x, hx⟩ := exists_ne (0 : E2)
    have h2 : N (0, x) = 0 := by rw [hN, h1]; simp
    exact hx (congrArg Prod.snd (N.map_eq_zero_iff.1 h2))⟩

include hJ in
theorem stabSet_eq_empty (hp : p ∈ D.orientedSet hJ) (hq : ∀ y, D.mapOf p y = q) : D.stabSet = ∅ := by
  have := D.isEmpty_constr hJ hp hq
  exact eq_empty_of_forall_notMem fun z hz => isEmptyElim (D.exists_constr_pt hz).choose

end GoodData

namespace GoodData

variable {α : StableMap om 3 3 (δ 0)} (D : GoodData α) {J : AlmostComplexStructure E Q} (hJ : IsTame om J)
  {p : D.ParSp 0} {q : Q}

include hJ in
/-- **The space of deformations is `0`**: `H¹ = 0` for the sphere with three marked points. -/
theorem subsingleton_deformations (hg : α.dom.arithGenus = 0) (hp : p ∈ D.orientedSet hJ) (hq : ∀ y, D.mapOf p y = q) :
    Subsingleton D.family.𝔡.E := by
  have hS := D.stabSet_eq_empty hJ hp hq
  have e3 := dimensionFormula Unit (stabSurface α D.stabSet) (admissible_stabSurface D.stab.toIsPartialStabilization)
    (isStable_stabSurface D.stab)
  have e4 : finrank ℂ D.family.𝔡.E = finrank ℂ (stabSurface α D.stabSet).H1 :=
    D.family.𝔡.natural.choose.finrank_eq
  have e5 : (stabSurface α D.stabSet).marks.ncard = 3 := by
    rw [marks_stabSurface, hS, union_empty]
    exact (Nat.card_coe_set_eq _).symm.trans ((Nat.card_range_of_injective α.dom.marked.injective).trans
      (Nat.card_eq_fintype_card.trans (Fintype.card_fin 3)))
  have e6 : (stabSurface α D.stabSet).X.arithGenus = 0 := hg
  rw [e5, e6, ← e4] at e3
  have h0 : finrank ℂ D.family.𝔡.E = 0 := by
    have h : (0 : ℤ) ≤ ((stabSurface α D.stabSet).X.nodes.ncard : ℤ) := Int.natCast_nonneg _
    omega
  exact finrank_zero_iff.1 h0

variable [IsEmpty α.dom.nodes]

include hJ in
/-- The finite-dimensional part vanishes: the tangent space consists of the sections. -/
theorem finitePart_eq_zero_of_const (hg : α.dom.arithGenus = 0) (hp : p ∈ D.orientedSet hJ) (hq : ∀ y, D.mapOf p y = q)
    (x : D.ParSp 0) : D.finitePart x = 0 := by
  have h1 := D.isEmpty_constr hJ hp hq
  have h2 := D.subsingleton_deformations hJ hg hp hq
  exact Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

/-! ## 2. The derivative of the filled section -/

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (hU : D.IsShort J) (hR : D.IsWithinExpRadius) {z : D.ParSp 1}

include hJ in
/-- The derivative of `f̂` is the derivative of the Cauchy–Riemann section. -/
theorem formOf_scDeriv_const (hg : α.dom.arithGenus = 0) (hz : D.ParSp.toBase 1 z ∈ D.orientedSet hJ)
    (hq : ∀ y, D.mapOf (D.ParSp.toBase 1 z) y = q) (x : D.ParSp 0) :
    D.formOf J (scDeriv D.fillDom (fill hβ hU) z x) =
      crDer α.u J D.L (D.strAt (D.ParSp.toBase 1 z)) (D.secOf (D.ParSp.toBase 1 z)) (D.secOf x) := by
  obtain ⟨B, -, hB⟩ := D.exists_etaFamily hβ hU (D.orientedSet_subset hJ hz)
  obtain ⟨e, -⟩ := D.finitePart_eq_zero.1 (D.finitePart_eq_zero_of_const hJ hg hz hq x)
  obtain ⟨h1, h2⟩ := hB.self_of_nhds x.2.2
  have h3 : scDeriv D.fillDom (fill hβ hU) z x = B z (D.incE x.2.2) :=
    (congrArg (scDeriv D.fillDom (fill hβ hU) z) e).trans h1
  rw [h3, h2]; rfl

/-- The sections of the tangent space are differentiable. -/
lemma diffSec_secOf (x : D.ParSp 0) (y : α.dom.S) : CROperator.DiffSec α.u (D.secOf x) y :=
  OperatorSystem.diffSec_of_secClass D.centre.smooth (D.centre.nonneg 0) (D.centre.lt 0)
    (D.centre.mem_sections_level (n := 0) (v := D.incE x.2.2) |>.1 ⟨_, D.centre.sections.toBase_zero _⟩)
    (notMem_nodalPts_of_isEmpty y)

section Point

variable (hg : α.dom.arithGenus = 0) (hz : D.ParSp.toBase 1 z ∈ D.orientedSet hJ) (hs : D.ParSp.toBase 1 z ∈ D.ParSp.smooth)
  (hq : ∀ y, D.mapOf (D.ParSp.toBase 1 z) y = q)

include hU hR hg hz hs hq

/-- **The vectors of the kernel are constant along the surface**: a holomorphic function on the sphere with values in `(T_qQ, J(q))`
is constant. -/
theorem valOf_eq_of_ker {x : D.ParSp 0} (hx : scDeriv D.fillDom (fill hβ hU) z x = 0) (y y' : α.dom.S) :
    D.valOf (D.ParSp.toBase 1 z) x y = D.valOf (D.ParSp.toBase 1 z) x y' := by
  have hd := D.orientedSet_subset hJ hz
  have hcore := D.isCoreSection_secOf hU hR hd hs
  have h0 := D.formOf_scDeriv_const hJ hβ hU hg hz hq x
  rw [hx, map_zero] at h0
  have := preconnectedSpace_of_isEmpty α.dom
  have h1 : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fibreDer α.u D.L (D.secOf (D.ParSp.toBase 1 z)) (D.secOf x)) y :=
    fun y => (crDer_of_expMap_eq (J := J) (j' := D.strAt (D.ParSp.toBase 1 z)) D.centre.smooth hcore hq
      (notMem_nodalPts_of_isEmpty y) (D.diffSec_secOf x y)).1
  exact eq_of_comm (J := J) (q := q) (j' := D.strAt (D.ParSp.toBase 1 z)) h1
    (fun y s => comm_of_crDer_eq_zero D.centre.smooth hcore hq (notMem_nodalPts_of_isEmpty y) (D.diffSec_secOf x y)
      (D.isUnit_deltaMap (D.v_mem_of_fillDom hd) y) (congrFun h0 y).symm s) y y'

/-- The evaluation at all points is injective. -/
theorem eq_zero_of_valOf {x : D.ParSp 0} (hx : ∀ y, D.valOf (D.ParSp.toBase 1 z) x y = 0) : x = 0 := by
  have hd := D.orientedSet_subset hJ hz
  have hcore := D.isCoreSection_secOf hU hR hd hs
  obtain ⟨e, -⟩ := D.finitePart_eq_zero.1 (D.finitePart_eq_zero_of_const hJ hg hz hq x)
  have h1 : x.2.2 = 0 := D.sec_injective (funext fun y => by
    have h2 : Ring.inverse (D.L.dex (α.u y) (D.secOf (D.ParSp.toBase 1 z) y))
        (D.L.dex (α.u y) (D.secOf (D.ParSp.toBase 1 z) y) (D.secOf x y)) = D.secOf x y :=
      congrArg (fun S : E →L[ℝ] E => S (D.secOf x y)) (Ring.inverse_mul_cancel _ (hcore.dex y))
    rw [← valOf_apply, hx y, map_zero] at h2
    have h3 : (D.centre.sec (D.incE 0) y : E) = 0 := by rw [map_zero, map_zero]; rfl
    exact h2.symm.trans h3.symm)
  rw [e, h1, map_zero]

/-- **The evaluation is complex linear**: `T exp(J_p x) = J(q) T exp(x)`. -/
theorem valOf_tangentJ (x : D.ParSp 0) (y : α.dom.S) :
    D.valOf (D.ParSp.toBase 1 z) (D.tangentJ hJ (D.ParSp.toBase 1 z) x) y =
      J.J q (D.valOf (D.ParSp.toBase 1 z) x y) := by
  have hd := D.orientedSet_subset hJ hz
  have hcore := D.isCoreSection_secOf hU hR hd hs
  have h0 := D.finitePart_eq_zero_of_const hJ hg hz hq x
  obtain ⟨w', h1, h2, -⟩ := D.kerOp_eq hU hR hd h0
  have h3 : (D.secOf (D.etaInc w') y : E) = gaugeJ J D.L (α.u y) (D.secOf (D.ParSp.toBase 1 z) y) (D.secOf x y) := by
    change (D.centre.sec (D.incE w') y : E) = _
    rw [h2]; exact D.isGaugeOp_gaugeOp hU hR hd _ y
  rw [tangentJ, D.tangentField_of_ker _ _ h0, h1, valOf_apply, valOf_apply, h3]
  refine (dex_gaugeJ (L := D.L) (J := J) (hcore.units y).2 (hcore.dex y) _).trans ?_
  exact congrArg (fun a => J.J a _) (hq y)

/-- **The derivative of `f̂` at a constant map is complex linear.** -/
theorem scDeriv_tangentJ (x : D.ParSp 0) :
    scDeriv D.fillDom (fill hβ hU) z (D.tangentJ hJ (D.ParSp.toBase 1 z) x) =
      D.centre.jForm (D.isMatched_JJ J) 0 (scDeriv D.fillDom (fill hβ hU) z x) := by
  have hd := D.orientedSet_subset hJ hz
  have hcore := D.isCoreSection_secOf hU hR hd hs
  refine D.centre.form_injective (JJ := D.JJ J) (funext fun y => ?_)
  rw [D.centre.form_jForm]
  have g1 := congrFun (D.formOf_scDeriv_const hJ hβ hU hg hz hq x) y
  have g2 := congrFun (D.formOf_scDeriv_const hJ hβ hU hg hz hq (D.tangentJ hJ (D.ParSp.toBase 1 z) x)) y
  refine g2.trans (Eq.trans ?_ (congrArg (ContinuousLinearMap.comp (J.J (α.u y))) g1).symm)
  ext1 t
  have k := fun x => crDer_of_expMap_eq (J := J) (j' := D.strAt (D.ParSp.toBase 1 z)) D.centre.smooth hcore hq
      (notMem_nodalPts_of_isEmpty y) (D.diffSec_secOf x y)
  have e : fibreDer α.u D.L (D.secOf (D.ParSp.toBase 1 z)) (D.secOf (D.tangentJ hJ (D.ParSp.toBase 1 z) x)) =
      fun y => J.J q (fibreDer α.u D.L (D.secOf (D.ParSp.toBase 1 z)) (D.secOf x) y) :=
    funext fun y => D.valOf_tangentJ hJ hU hR hg hz hs hq x y
  have e2 : ∀ s, (dAt (fibreDer α.u D.L (D.secOf (D.ParSp.toBase 1 z))
      (D.secOf (D.tangentJ hJ (D.ParSp.toBase 1 z) x))) y : E2 →L[ℝ] E) s =
      J.J q ((dAt (fibreDer α.u D.L (D.secOf (D.ParSp.toBase 1 z)) (D.secOf x)) y : E2 →L[ℝ] E) s) := fun s => by
    have h := dAt_comp (g := fun v : E => (J.J q : E →L[ℝ] E) v)
      (f := fibreDer α.u D.L (D.secOf (D.ParSp.toBase 1 z)) (D.secOf x)) (x := y)
      (J.J q : E →L[ℝ] E).differentiableAt.mdifferentiableAt (k x).1
    rw [e, h, dAt_eq_fderiv, (J.J q : E →L[ℝ] E).fderiv]; rfl
  have e3 : ∀ b, J.J (D.L.ex ⟨α.u y, D.secOf (D.ParSp.toBase 1 z) y⟩) b = J.J q b := fun b =>
    congrArg (fun a => J.J a b) (hq y)
  rw [(k _).2 t, ContinuousLinearMap.comp_apply, (k x).2 t, e2, e2, transport_inverse_comp, e3, map_smul (J.J q), map_add (J.J q)]

end Point

end GoodData

/-! ## 3. The index -/

/-- **A linear map `T` of index `dim E`, with a linear map `e` to `E` which is injective on its kernel**, is onto, and `e` maps the
kernel bijectively to `E`. -/
theorem surjective_and_bijective_of_index {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {T : V →ₗ[ℝ] W}
    (hT : HasFiniteIndex T) (hi : linIndex T = finrank ℝ E) (e : V →ₗ[ℝ] E) (he : ∀ v, T v = 0 → e v = 0 → v = 0) :
    Surjective T ∧ Bijective (e.domRestrict (LinearMap.ker T)) := by
  have := hT.finite_ker
  have := hT.finite_coker
  have h1 : Injective (e.domRestrict (LinearMap.ker T)) := (injective_iff_map_eq_zero _).2 fun v hv =>
    Subtype.ext (he v.1 v.2 hv)
  have h2 := LinearMap.finrank_le_finrank_of_injective h1
  rw [linIndex] at hi
  have h3 : finrank ℝ (W ⧸ LinearMap.range T) = 0 := by omega
  have h4 : finrank ℝ (LinearMap.ker T) = finrank ℝ E := by omega
  refine ⟨?_, h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h4).1 h1⟩
  have := finrank_zero_iff.1 h3
  exact LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 this)

/-! ## 4. The maps of the family -/

namespace GoodData

variable {m : ℕ} {α : StableMap om m 3 (δ 0)} {D : GoodData α} [IsEmpty α.dom.nodes] {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (hT : SmallDiskStructure.TorusConstituents α.dom)

/-- **The map of the member `q` of the family is `w_q = exp_u(η)`**, for a surface without nodes. -/
theorem fam_u_eq_mapOf (q : D.params o hβ) (y : α.dom.S) : (fam hT q).u (pr hT q y) = D.mapOf q.1 y :=
  SmallDiskStructure.gluedMap_expMap_core hβ (small_secOf q) fun x _ => isEmptyElim (nodeOf x)

/-- If the member `q` of the family is isomorphic to a constant map, then `w_q` is constant. -/
theorem mapOf_eq_of_forall {q : D.params o hβ} {b : Q} (h : ∀ x, (fam hT q).u x = b) (y : α.dom.S) : D.mapOf q.1 y = b :=
  (fam_u_eq_mapOf hT q y).symm.trans (h _)

end GoodData

end GWMemoir.General
