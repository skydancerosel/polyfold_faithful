import GWMemoir.General.LiftedCocycle
import GWMemoir.General.OrientationCentre

/-!
# The complex structures of the fibres of `W`

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), §3.6 and Appendix 5.11.

The `(0,1)`-forms along a map `u` are a complex space with `ξ ↦ J(u) ∘ ξ`, and the isomorphisms of stable maps act
on them complex linearly.

* `formsAlong_conj`: `J(w) ∘ ξ` has the class of `ξ`;
* **`GoodData.fibreJ`**: the complex structure `ξ ↦ ξ'` of the fibre of `K̂` over `q`, with
  `Ξ(q, ξ') = J ∘ Ξ(q, ξ)`; `GoodData.eq_fibreJ`: it is the only one;
* **`GoodData.fibreMap_fibreJ`**: the transitions are complex linear;
* `modelFib_mu`, `modelFibreOp_mor`: in the model of a cocycle the morphisms act on the fibres by the transitions;
* `liftedFibreJ`, `liftedJK`: the structures of the fibres over the objects of the lifted model;
* **`liftedJK_mor`**: the morphisms of the model act complex linearly on the fibres.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open Polyfold.GCT Polyfold.GCT.VectorBundle
open GCT.VectorBundle.StrongPolyfoldBundleConstruction
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

open GWMemoir HolAtlas

/-! ## 1. Forms along a map -/

section Along

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {X : NodalSurface n} {w : X.S → Q} {k r : ℕ} {δ : ℝ} {K : X.S → E →L[ℝ] E}

/-- `K` is a bundle map along `w`. -/
lemma isBundleMap_complexAlong (hK : IsComplexAlong r w K) : IsBundleMap r w w K := fun y => by
  have hs := mem_chart_source E (w y)
  have hψ : chartAt E (w y) ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := HolAtlas.chartAt_mem _
  exact ⟨_, hψ, _, hψ, hs, hs, hK.cls y _ hψ hs⟩

/-- **`ξ ↦ K ∘ ξ` preserves the `(0,1)`-forms of class `(k, δ)` along `w`.** -/
theorem formsAlong_conj (hK : IsComplexAlong r w K) (hk : 2 ≤ k) (hkr : k ≤ r) (hδ : 0 ≤ δ) {ξ : Form E X}
    (h : ξ ∈ formsAlong hK hk hkr hδ) : compForm K ξ ∈ formsAlong hK hk hkr hδ := by
  refine ⟨fun y hy v => ?_, fun y hy => ?_,
    formClass_bundleMap hK hk hkr (isBundleMap_complexAlong hK) h.1 h.2.2⟩
  · rw [compForm_apply, compForm_apply, h.1 y hy, map_neg]
  · change (K y).comp (ξ y) = 0
    rw [h.2.1 y hy, ContinuousLinearMap.comp_zero]

lemma compForm_sq (hK : IsComplexAlong r w K) (ξ : Form E X) : compForm K (compForm K ξ) = -ξ := by
  funext y; ext1 v
  exact hK.sq y _

lemma pullbackForm_compForm {X' : NodalSurface n} (g : X.Iso X') {K' : X'.S → E →L[ℝ] E}
    (h : ∀ y, K' (g.φ y) = K y) (ζ : Form E X') :
    g.pullbackForm (compForm K' ζ) = compForm K (g.pullbackForm ζ) := by
  funext y; ext1 v
  change K' (g.φ y) _ = K y _
  rw [h]; rfl

end Along

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}
  {α α' : StableMap om m 3 (δ 0)}

/-! ## 2. The fibres of `K̂` -/

namespace GoodData

variable {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (hT : SmallDiskStructure.TorusConstituents α.dom) (hU : D.IsShort J)
  {D' : GoodData α'} {o' : NodeOrder α'.dom} {β' : ℝ → ℝ} {hβ' : IsCutoff β'}
  (hT' : SmallDiskStructure.TorusConstituents α'.dom) (hU' : D'.IsShort J)

/-- The form `J(u_q) ∘ ζ` along the map of `α_q`. -/
def alongJ (J : AlmostComplexStructure E Q) (q : D.params o hβ) : Form E (fam hT q).dom →ₗ[ℝ] Form E (fam hT q).dom :=
  compForm fun z => J.J ((fam hT q).u z)

lemma alongJ_mem (q : D.params o hβ) {ζ : Form E (fam hT q).dom} (h : ζ ∈ (fam hT q).fibre J D.centre.pos.le) :
    alongJ hT J q ζ ∈ (fam hT q).fibre J D.centre.pos.le := 
  formsAlong_conj (.of J le_rfl (mapClass_zero D.centre.pos.le _)) le_rfl (by norm_num) D.centre.pos.le h

lemma alongJ_sq (q : D.params o hβ) (ζ : Form E (fam hT q).dom) : alongJ hT J q (alongJ hT J q ζ) = -ζ := by
  funext y; ext1 v
  have := congrArg (fun L : E →L[ℝ] E => L (ζ y v)) (J.sq ((fam hT q).u y))
  exact this

/-- The algebraic part of `fibreJ`. -/
def fibreJₗ (q : D.params o hβ) : hatFibre J q 0 →ₗ[ℝ] hatFibre J q 0 :=
  (liftFibre hT hU q).symm.toLinearMap ∘ₗ
    (((alongJ hT J q).restrict fun _ h => alongJ_mem hT q h) ∘ₗ (liftFibre hT hU q).toLinearMap)

lemma liftForm_fibreJₗ (q : D.params o hβ) (w : hatFibre J q 0) :
    liftForm hT q (fibreJₗ hT hU q w).1 = alongJ hT J q (liftForm hT q w.1) :=
  congrArg Subtype.val ((liftFibre hT hU q).apply_symm_apply _)

include hU in
lemma liftForm_injective (q : D.params o hβ) {w w' : D.Fu J 0} (hw : w ∈ hatFibre J q 0)
    (hw' : w' ∈ hatFibre J q 0) (h : liftForm hT q w = liftForm hT q w') : w = w' :=
  congrArg Subtype.val ((liftFibre hT hU q).injective (a₁ := ⟨w, hw⟩) (a₂ := ⟨w', hw'⟩) (Subtype.ext h))

lemma continuous_fibreJₗ (q : D.params o hβ) : Continuous (fibreJₗ hT hU q) := by
  refine LinearMap.continuous_of_isClosed_graph _ ?_
  have e : ((fibreJₗ hT hU q).graph : Set (hatFibre J q 0 × hatFibre J q 0)) =
      ⋂ z, {p | liftForm hT q p.2.1 z = alongJ hT J q (liftForm hT q p.1.1) z} := by
    ext p
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · intro h z
      rw [h]
      exact congrFun (liftForm_fibreJₗ hT hU q p.1) z
    · intro h
      refine Subtype.ext (liftForm_injective hT hU q p.2.2 (Subtype.mem _) ?_)
      exact (funext h).trans (liftForm_fibreJₗ hT hU q p.1).symm
  rw [e]
  refine isClosed_iInter fun z => isClosed_eq ?_ ?_
  · exact (continuous_liftForm hT q z).comp (continuous_subtype_val.comp continuous_snd)
  · have h1 : Continuous fun p : hatFibre J q 0 × hatFibre J q 0 =>
        (J.J ((fam hT q).u z)).comp (liftForm hT q p.1.1 z) :=
      continuous_const.clm_comp ((continuous_liftForm hT q z).comp (continuous_subtype_val.comp continuous_fst))
    exact h1

/-- **The complex structure of the fibre of `K̂` over `q`**: `Ξ(q, ξ') = J ∘ Ξ(q, ξ)`. -/
def fibreJ (q : D.params o hβ) : hatFibre J q 0 →L[ℝ] hatFibre J q 0 := ⟨fibreJₗ hT hU q, continuous_fibreJₗ hT hU q⟩

theorem liftForm_fibreJ (q : D.params o hβ) (w : hatFibre J q 0) :
    liftForm hT q (fibreJ hT hU q w).1 = alongJ hT J q (liftForm hT q w.1) := liftForm_fibreJₗ hT hU q w

/-- **`ξ'` is the only solution** with `ρ_a ξ' = ξ'`. -/
theorem eq_fibreJ (q : D.params o hβ) {w : hatFibre J q 0} {w' : D.Fu J 0} (h' : w' ∈ hatFibre J q 0)
    (h : liftForm hT q w' = alongJ hT J q (liftForm hT q w.1)) : w' = (fibreJ hT hU q w).1 :=
  liftForm_injective hT hU q h' (Subtype.mem _) (h.trans (liftForm_fibreJ hT hU q w).symm)

theorem fibreJ_sq (q : D.params o hβ) (w : hatFibre J q 0) : fibreJ hT hU q (fibreJ hT hU q w) = -w := by
  refine Subtype.ext (eq_fibreJ hT hU q (Submodule.neg_mem _ w.2) ?_).symm
  rw [liftForm_fibreJ, alongJ_sq]
  exact congrArg Subtype.val ((liftFibre hT hU q).map_neg w)

/-- **The transitions on the fibres are complex linear.** -/
theorem fibreMap_fibreJ {q : D.params o hβ} {q' : D'.params o' hβ'} (Φ : StableMap.Iso (fam hT q) (fam hT' q'))
    (w : hatFibre J q 0) : fibreMap hT hT' hU hU' Φ (fibreJ hT hU q w) =
      fibreJ hT' hU' q' (fibreMap hT hT' hU hU' Φ w) := by
  refine Subtype.ext (eq_fibreMap hT hT' hU hU' Φ (Subtype.mem _) ?_).symm
  rw [liftForm_fibreJ, liftForm_fibreJ, ← pullbackForm_fibreMap hT hT' hU hU' Φ w]
  exact pullbackForm_compForm Φ.φ (fun y => congrArg J.J (Φ.comm y)) _

section NoNodes

variable [hN : IsEmpty α.dom.nodes]

include hN in
lemma mem_hatFibre_of_isEmpty (q : D.params o hβ) (w : D.Fu J 0) : w ∈ hatFibre J q 0 := by
  have e : q.1.1 = 0 := Subsingleton.elim (α := α.dom.nodes → ℂ) _ _
  refine mem_hatFibre.2 ⟨(D.hatProj_eq_iff (o := o) (hβ := hβ) (par_lt q) w).1 ?_, D.centre.formClass_form w⟩
  rw [e]
  exact hatProj_zero δ D.centre.pos.le D.centre.mono o hβ w.1

include hN in
/-- **Without nodes the complex structure of the fibre is `ξ ↦ J(u) ∘ ξ` on `F`**: the maps `Γ` are complex linear. -/
theorem fibreJ_of_isEmpty (q : D.params o hβ) (w : hatFibre J q 0) :
    (fibreJ hT hU q w).1 = D.centre.jForm (D.isMatched_JJ J) 0 w.1 := by
  refine (eq_fibreJ hT hU q (mem_hatFibre_of_isEmpty q _) ?_).symm
  funext z
  obtain ⟨p, hp, rfl⟩ := (D.𝒟.plumb (gl q).toPlumbing).exists_rep z
  have hc : p ∈ D.A.glueCore (gl q).1 := fun x => (hN.false (nodeOf x)).elim
  have hw : D.𝒟.gluedMap (gl q).toPlumbing β D.A.neckQ α.u (D.𝒟.proj (gl q).toPlumbing p) = α.u p :=
    SmallDiskStructure.gluedMap_core hβ D.isGluingData.glueCharts fun x => (hN.false (nodeOf x)).elim
  ext1 v'
  obtain ⟨v, rfl⟩ := ((D.𝒟.plumb (gl q).toPlumbing).mfderiv_proj_bijective hp).2 v'
  have key : ∀ w' : D.Fu J 0, liftForm hT q w' (D.𝒟.proj (gl q).toPlumbing p)
      ((D.𝒟.plumb (gl q).toPlumbing).dproj p v) =
        D.L.transport J (D.𝒟.gluedMap (gl q).toPlumbing β D.A.neckQ α.u (D.𝒟.proj (gl q).toPlumbing p))
          (D.𝒟.glueSection (E := E) D.A β (gl q) (D.secOf q.1) (D.𝒟.proj (gl q).toPlumbing p))
          (D.formOf J w' p (shiftJ α.dom.j (str q) p v)) := fun w' =>
    congrArg (D.L.transport J _ _) (SmallDiskStructure.glueFormShift_core (agreesOn_str q) D.isGluingData hβ
      D.centre.smooth D.centre.sep (D.isForm_formOf J w') hc v)
  refine (key _).trans ?_
  change _ = J.J ((fam hT q).u (D.𝒟.proj (gl q).toPlumbing p)) (liftForm hT q w.1 (D.𝒟.proj (gl q).toPlumbing p)
    ((D.𝒟.plumb (gl q).toPlumbing).dproj p v))
  rw [key, fam_u_eq]
  refine Eq.trans ?_ (congrArg (fun T : E →L[ℝ] E => T (D.formOf J w.1 p (shiftJ α.dom.j (str q) p v)))
    (D.L.transport_comp_J J _ _))
  refine congrArg (D.L.transport J _ _) ?_
  refine (congrArg (fun T : E2 →L[ℝ] E => T (shiftJ α.dom.j (str q) p v)) (D.centre.form_jForm (D.isMatched_JJ J) w.1 p)).trans ?_
  exact congrArg (fun y => J.J y (D.formOf J w.1 p (shiftJ α.dom.j (str q) p v))) hw.symm

end NoNodes

end GoodData

/-! ## 3. The fibres of the model of a cocycle -/

section Coc

variable {C : GCT.{1}} {κ : Type} {Ψ : κ → C.LocalUniformizer}
  (hcov : G1ycCov fun i => (Ψ i).toUniformizer)
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)}
  (T : G2cCocycle (Φ := fun i => (Ψ i).toUniformizer) D)
  (S : C.PolyfoldConstruction) (hmemS : ∀ i, ∃ α, Ψ i ∈ S.F α) (hB : G2cTrans T S hmemS)

set_option quotPrecheck false in
local notation "MM" => (ofProposition_3_39 (g2cFb hcov T S hmemS hB)
  (g2c_proposition_3_39 hcov T S hmemS hB)).modelSEP (g2cCover hcov T S hmemS hB).Ψ

/-- The fibre of the model over `x = (i, q)` is `L_i(q)`. -/
def modelFib (x : (MM).Obj) : ((MM).P ⁻¹' {x}) ≃L[ℝ] (D x.1.down).rep.L x.2 := p1ohFLs D x

lemma modelFib_injective (x : (MM).Obj) : Injective (modelFib hcov T S hmemS hB x) :=
  (modelFib hcov T S hmemS hB x).injective

variable (I : ∀ i (q : (Ψ i).O), (D i).rep.L q →L[ℝ] (D i).rep.L q)

/-- **The operators `I_i(q)` on the fibres of the model.** -/
def modelFibreOp (x : (MM).Obj) : ((MM).P ⁻¹' {x}) →L[ℝ] ((MM).P ⁻¹' {x}) :=
  p1ohCj (modelFib hcov T S hmemS hB x).symm (I x.1.down x.2)

lemma modelFib_op (x : (MM).Obj) (v : (MM).P ⁻¹' {x}) :
    modelFib hcov T S hmemS hB x (modelFibreOp hcov T S hmemS hB I x v) =
      I x.1.down x.2 (modelFib hcov T S hmemS hB x v) :=
  (modelFib hcov T S hmemS hB x).apply_symm_apply _

lemma modelFibreOp_sq (h : ∀ i q v, I i q (I i q v) = -v) (x : (MM).Obj) (v : (MM).P ⁻¹' {x}) :
    modelFibreOp hcov T S hmemS hB I x (modelFibreOp hcov T S hmemS hB I x v) = -v := by
  refine (modelFib hcov T S hmemS hB x).injective ?_
  rw [modelFib_op, modelFib_op]
  exact (h _ _ _).trans (map_neg (modelFib hcov T S hmemS hB x) v).symm

/-- **`μ(σ, ·)` is the transition `T_a`** for the morphism `σ = (i, a, j)`. -/
theorem modelFib_mu {i j : ULift.{1} κ} (a : (Ψ i.down).toUniformizer.Trans (Ψ j.down).toUniformizer)
    (v : (MM).P ⁻¹' {(⟨i, a.src⟩ : (MM).Obj)}) (v' : (MM).P ⁻¹' {(⟨j, a.tgt⟩ : (MM).Obj)})
    (h : (MM).E.μ ⟨((⟨(i, j), a⟩ : (MM).Mor), v), v.2⟩ = v') :
    modelFib hcov T S hmemS hB ⟨j, a.tgt⟩ v' = T.T i.down j.down a (modelFib hcov T S hmemS hB ⟨i, a.src⟩ v) := by
  obtain ⟨⟨i', k⟩, hv⟩ := v
  obtain ⟨w', hw'⟩ := v'
  change (⟨i', (D i'.down).p k⟩ : Σ i : ULift.{1} κ, (Ψ i.down).O) = ⟨i, a.src⟩ at hv
  obtain ⟨rfl, hk⟩ := Sigma.mk.inj_iff.1 hv
  have hk' : (D i'.down).p k = a.src := eq_of_heq hk
  have ht := congrFun (g2c_transT_eq hcov T S hmemS hB i'.down j.down
    ((hmemS i'.down).elim fun α h => ⟨α, i'.down, rfl, h⟩)
    ((hmemS j.down).elim fun α h => ⟨α, j.down, rfl, h⟩)) ⟨(a, k), hk'⟩
  have h1 : (⟨j, (D j.down).lift a.tgt (T.T i'.down j.down a ((D i'.down).fiber _ ⟨k, hk'⟩))⟩ :
      Σ i : ULift.{1} κ, (D i.down).K) = w' :=
    (congrArg (Sigma.mk (β := fun i : ULift.{1} κ => (D i.down).K) j) ht).symm.trans h
  subst h1
  exact gwIsoBun_fiber_lift (D j.down) a.tgt _

/-- **`μ(σ, I v) = I μ(σ, v)`** when the transitions commute with the operators. -/
theorem modelFibreOp_mor (hI : ∀ i j (a : (Ψ i).toUniformizer.Trans (Ψ j).toUniformizer) v,
      T.T i j a (I i a.src v) = I j a.tgt (T.T i j a v)) (σ : (MM).Mor) {x x' : (MM).Obj}
    (hx : (MM).X.src σ = x) (hx' : (MM).X.tgt σ = x') (v : (MM).P ⁻¹' {x}) (v' : (MM).P ⁻¹' {x'})
    (h : (MM).E.μ ⟨(σ, v), (show (MM).P v = x from v.2).trans hx.symm⟩ = v') :
    (MM).E.μ ⟨(σ, modelFibreOp hcov T S hmemS hB I x v),
      (show (MM).P (modelFibreOp hcov T S hmemS hB I x v) = x from
        (modelFibreOp hcov T S hmemS hB I x v).2).trans hx.symm⟩ = modelFibreOp hcov T S hmemS hB I x' v' := by
  subst hx hx'
  obtain ⟨⟨i, j⟩, a⟩ := σ
  let v'' : (MM).P ⁻¹' {(⟨j, a.tgt⟩ : (MM).Obj)} :=
    ⟨(MM).E.μ ⟨((⟨(i, j), a⟩ : (MM).Mor), modelFibreOp hcov T S hmemS hB I ⟨i, a.src⟩ v),
      (modelFibreOp hcov T S hmemS hB I ⟨i, a.src⟩ v).2⟩, (MM).E.P_μ _⟩
  have h1 := modelFib_mu hcov T S hmemS hB a v v' h
  have h2 := modelFib_mu hcov T S hmemS hB a (modelFibreOp hcov T S hmemS hB I ⟨i, a.src⟩ v) v'' rfl
  have : v'' = modelFibreOp hcov T S hmemS hB I ⟨j, a.tgt⟩ v' := by
    refine modelFib_injective hcov T S hmemS hB ⟨j, a.tgt⟩ (h2.trans ?_)
    refine Eq.trans ?_ (modelFib_op hcov T S hmemS hB I ⟨j, a.tgt⟩ v').symm
    refine (congrArg (T.T i.down j.down a) (modelFib_op hcov T S hmemS hB I ⟨i, a.src⟩ v)).trans ?_
    exact (hI i.down j.down a _).trans (congrArg (I j.down a.tgt) h1.symm)
  exact congrArg Subtype.val this

end Coc

section Model

open GoodData GoodData.UniformizingDomain

variable [T2Space Q]

/-- The complex structure of the fibre `L(q)` of a lifted family. -/
def LiftedChart.fibreJ (A : LiftedChart om m δ J) (q : A.V.Space) : A.data.rep.L q →L[ℝ] A.data.rep.L q :=
  p1ohCj (A.fibreEquiv q).symm (GoodData.fibreJ A.hT A.short (par q))

lemma LiftedChart.fibreEquiv_fibreJ (A : LiftedChart om m δ J) (q : A.V.Space) (v : A.data.rep.L q) :
    A.fibreEquiv q (A.fibreJ q v) = GoodData.fibreJ A.hT A.short (par q) (A.fibreEquiv q v) :=
  (A.fibreEquiv q).apply_symm_apply _

lemma LiftedChart.fibreJ_sq (A : LiftedChart om m δ J) (q : A.V.Space) (v : A.data.rep.L q) :
    A.fibreJ q (A.fibreJ q v) = -v := by
  apply (A.fibreEquiv q).injective
  rw [A.fibreEquiv_fibreJ, A.fibreEquiv_fibreJ, GoodData.fibreJ_sq, map_neg]

/-- Without nodes the structure of the fibre is `ξ ↦ J ξ` on `F`. -/
lemma LiftedChart.fibreJ_of_isEmpty (A : LiftedChart om m δ J) [IsEmpty A.α.dom.nodes] (q : A.V.Space)
    (v : A.data.rep.L q) : (A.fibreJ q v).1.down = A.D.centre.jForm (A.D.isMatched_JJ J) 0 v.1.down :=
  (congrArg Subtype.val (A.fibreEquiv_fibreJ q v)).trans
    (GoodData.fibreJ_of_isEmpty A.hT A.short (par q) (A.fibreEquiv q v))

/-- The transitions on the fibres are complex linear. -/
lemma LiftedChart.trans_fibreJ {A A' : LiftedChart om m δ J} (h : A.unif.Trans A'.unif)
    (v : A.data.rep.L h.src) : LiftedChart.trans h (A.fibreJ h.src v) = A'.fibreJ h.tgt (LiftedChart.trans h v) := by
  apply (A'.fibreEquiv h.tgt).injective
  refine Eq.trans ?_ (A'.fibreEquiv_fibreJ h.tgt (LiftedChart.trans h v)).symm
  refine Eq.trans ?_ (GoodData.fibreMap_fibreJ A.hT A.short A'.hT A'.short (LiftedChart.transIso h) (A.fibreEquiv h.src v))
  exact congrArg (GoodData.fibreMap A.hT A'.hT A.short A'.short (LiftedChart.transIso h)) (A.fibreEquiv_fibreJ _ v)

variable {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A)

/-- **The complex structures of the fibres over the objects of the lifted model.** -/
def liftedFibreJ (x : (liftedModel hm A hcov hs).Obj) :
    ((liftedModel hm A hcov hs).P ⁻¹' {x}) →L[ℝ] ((liftedModel hm A hcov hs).P ⁻¹' {x}) :=
  modelFibreOp (lifted_cov hm A hcov) (liftedT hm A) (liftedConstruction hm) (liftedLU_mem hm A)
    (lifted_trans hm A hs) (fun i q => (A i).fibreJ q) x

/-- **The structure `J_K`** of the fibre over `x`, in the chosen chart point. -/
def liftedJK (x : (liftedModel hm A hcov hs).Obj) (hx : x ∈ (liftedModel hm A hcov hs).X.PObj.smoothSet) :
    ↥(orPt (liftedModel hm A hcov hs).B x hx).K →L[ℝ] ↥(orPt (liftedModel hm A hcov hs).B x hx).K :=
  p1ohCj (p1ohFK (orPt (liftedModel hm A hcov hs).B x hx)) (liftedFibreJ hm A hcov hs x)

lemma liftedJK_apply (x : (liftedModel hm A hcov hs).Obj) (hx : x ∈ (liftedModel hm A hcov hs).X.PObj.smoothSet)
    (v : (liftedModel hm A hcov hs).P ⁻¹' {x}) :
    liftedJK hm A hcov hs x hx (p1ohFK (orPt (liftedModel hm A hcov hs).B x hx) v) =
      p1ohFK (orPt (liftedModel hm A hcov hs).B x hx) (liftedFibreJ hm A hcov hs x v) := by
  rw [liftedJK]
  exact p1ohCj_apply _ _ v

lemma liftedFibreJ_sq (x : (liftedModel hm A hcov hs).Obj) (v : (liftedModel hm A hcov hs).P ⁻¹' {x}) :
    liftedFibreJ hm A hcov hs x (liftedFibreJ hm A hcov hs x v) = -v :=
  modelFibreOp_sq (lifted_cov hm A hcov) (liftedT hm A) (liftedConstruction hm) (liftedLU_mem hm A)
    (lifted_trans hm A hs) (fun i q => (A i).fibreJ q) (fun i q v => (A i).fibreJ_sq q v) x v

theorem liftedJK_sq (x : (liftedModel hm A hcov hs).Obj) (hx : x ∈ (liftedModel hm A hcov hs).X.PObj.smoothSet)
    (k : ↥(orPt (liftedModel hm A hcov hs).B x hx).K) :
    liftedJK hm A hcov hs x hx (liftedJK hm A hcov hs x hx k) = -k :=
by
  obtain ⟨v, rfl⟩ := (p1ohFK (orPt (liftedModel hm A hcov hs).B x hx)).surjective k
  rw [liftedJK_apply, liftedJK_apply, liftedFibreJ_sq]
  exact map_neg (p1ohFK (orPt (liftedModel hm A hcov hs).B x hx)) v

/-- **The morphisms of the model act complex linearly on the fibres.** -/
theorem liftedJK_mor (σ : (liftedModel hm A hcov hs).Mor) {x x' : (liftedModel hm A hcov hs).Obj}
    (hx : (liftedModel hm A hcov hs).X.src σ = x) (hx' : (liftedModel hm A hcov hs).X.tgt σ = x')
    (h1 : x ∈ (liftedModel hm A hcov hs).X.PObj.smoothSet) (h2 : x' ∈ (liftedModel hm A hcov hs).X.PObj.smoothSet)
    (k : ↥(orPt (liftedModel hm A hcov hs).B x h1).K) :
    (liftedModel hm A hcov hs).E.morKx σ hx hx' h1 h2 (liftedJK hm A hcov hs x h1 k) =
      liftedJK hm A hcov hs x' h2 ((liftedModel hm A hcov hs).E.morKx σ hx hx' h1 h2 k) :=
  p1ohJKg_mor (liftedModel hm A hcov hs).E _ σ hx hx' (fun v v' h => modelFibreOp_mor (lifted_cov hm A hcov)
    (liftedT hm A) (liftedConstruction hm) (liftedLU_mem hm A) (lifted_trans hm A hs)
      (fun i q => (A i).fibreJ q) (fun i j a v => LiftedChart.trans_fibreJ (A := A i) (A' := A j) a v)
        σ hx hx' v v' h) h1 h2 k

/-! ## 4. The charts of the families without nodes -/

variable (i : κ) (q : (A i).V.Space)

/-- The chart point at the object `(i, q)` in the chart of the family `i`. -/
def modelPoint (z : (A i).D.ParSp 1) (hz : (A i).D.ParSp.toBase 1 z = q.down.1) :
    ChartPoint (liftedModel hm A hcov hs).B (modelObj hm A hcov hs i q) where
  c := modelChart hm A hcov hs i
  isChart := isChart_modelChart hm A hcov hs i
  mem_source := mem_source_modelChart hm A hcov hs i q
  z := z
  toBase_z := hz.trans (modelChart_apply hm A hcov hs i q).symm

set_option maxHeartbeats 1600000 in -- the model is unfolded several times
/-- The chart reads the vectors `(q, ξ)` of the fibre as `ξ ∈ F`. -/
lemma fibre_modelPoint (z : (A i).D.ParSp 1) (hz : (A i).D.ParSp.toBase 1 z = q.down.1)
    (v : (liftedModel hm A hcov hs).P ⁻¹' {modelObj hm A hcov hs i q}) :
    (p1ohFK (modelPoint hm A hcov hs i q z hz) v).1 =
      (modelFib (lifted_cov hm A hcov) (liftedT hm A) (liftedConstruction hm) (liftedLU_mem hm A)
        (lifted_trans hm A hs) (modelObj hm A hcov hs i q) v).1.down := by
  obtain ⟨⟨j, k⟩, hv⟩ := v
  change (⟨j, ((liftedCover hm A hcov hs).Ψ j).1.p k⟩ :
    Σ j : ULift.{1} κ, ((liftedCover hm A hcov hs).Ψ j).1.base.O) = ⟨ULift.up i, q⟩ at hv
  obtain ⟨rfl, hk⟩ := Sigma.mk.inj_iff.1 hv
  obtain rfl := eq_of_heq hk
  exact congrArg Prod.snd (StrongBundleChart.sigmaPush_apply (i := ULift.up i)
    (X := fun j : ULift.{1} κ => ((liftedCover hm A hcov hs).Ψ j).1.base.O)
    (PX := fun j : ULift.{1} κ => ((liftedCover hm A hcov hs).Ψ j).1.base.P)
    (Y := fun j : ULift.{1} κ => ((liftedCover hm A hcov hs).Ψ j).1.K)
    (p := fun j : ULift.{1} κ => ((liftedCover hm A hcov hs).Ψ j).1.p)
    (unifChart hm A hcov hs i) (modelUnif hm A hcov hs i).B.continuous k)

variable [hN : IsEmpty (A i).α.dom.nodes]

set_option maxHeartbeats 1600000 in -- the model is unfolded several times
/-- **In the chart of a family without nodes the structure `J_K` is `ξ ↦ J ξ`** on `F`, at every object of the family. -/
theorem liftedJK_modelPoint (hq : modelObj hm A hcov hs i q ∈ (liftedModel hm A hcov hs).X.PObj.smoothSet)
    (z : (A i).D.ParSp 1) (hz : (A i).D.ParSp.toBase 1 z = q.down.1)
    (k : ↥(orPt (liftedModel hm A hcov hs).B (modelObj hm A hcov hs i q) hq).K) :
    liftedJK hm A hcov hs (modelObj hm A hcov hs i q) hq k =
      p1ohCj ((modelPoint hm A hcov hs i q z hz).transferK (orPt (liftedModel hm A hcov hs).B _ hq))
        (p1okRK (modelPoint hm A hcov hs i q z hz) (p1ol_full_pK _ (p1olFull_modelChart hm A hcov hs i))
          ((A i).D.centre.jForm ((A i).D.isMatched_JJ J) 0)) k := by
  obtain ⟨v, rfl⟩ := (p1ohFK (orPt (liftedModel hm A hcov hs).B (modelObj hm A hcov hs i q) hq)).surjective k
  rw [liftedJK_apply, ← p1ohFK_transfer (modelPoint hm A hcov hs i q z hz) (orPt _ _ hq) v,
    ← p1ohFK_transfer (modelPoint hm A hcov hs i q z hz) (orPt _ _ hq)]
  refine Eq.trans ?_ (p1ohCj_apply _ _ _).symm
  refine congrArg _ (Subtype.ext ?_)
  rw [fibre_modelPoint]
  refine Eq.trans ?_ (congrArg ((A i).D.centre.jForm ((A i).D.isMatched_JJ J) 0)
    (fibre_modelPoint hm A hcov hs i q z hz v)).symm
  refine (congrArg (fun w => w.1.down) (modelFib_op (lifted_cov hm A hcov) (liftedT hm A) (liftedConstruction hm)
    (liftedLU_mem hm A) (lifted_trans hm A hs) (fun i q => (A i).fibreJ q) (modelObj hm A hcov hs i q) v)).trans ?_
  exact (A i).fibreJ_of_isEmpty q _

end Model

end GWMemoir.General
