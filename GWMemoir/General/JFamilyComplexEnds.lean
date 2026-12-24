import GWMemoir.General.JFamilyComplexConstraints
import GWMemoir.General.JFamilyComplexLine
import GWMemoir.General.JFamilyComplexPoints
import GWMemoir.General.JFamilyModelPullback
import GWMemoir.General.JFamilyOrientationCylinder

/-!
# The complex orientations for the ends of a path of almost complex structures

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, the paragraph after Remark 1.13
(pp. 9–10) and Appendix 5.11; HWZ, *Polyfold and Fredholm Theory* (2021), Theorem 12.5.7 and Corollary 15.3.10.

Let `J_t` be a path of almost complex structures compatible with `ω`, constant near its ends, and `s(t, ·)` the Cauchy–Riemann sections
for the `J_t`, read in the bundle for `J_0`.  The complex structures along the lines `t ↦ (t, x)`, over the maps on surfaces without
nodes, define at the lower end the orientation of the Cauchy–Riemann section for `J_0`, and at the upper end the orientation of the
Cauchy–Riemann section for `J_1`, carried to the bundle for `J_0`.

## Main results

* **`pathEquivalenceInv`**: the strong bundle equivalence from the model for `J_0` to the model for `J_1`;
  `equivalences_pathEquivalenceInv`; `pathEquivalenceInv_pathSection`: it carries `s(1, ·)` to the Cauchy–Riemann section for `J_1`;
* **`isComplexAt_typeOrientation_zero`**: the lower end;
* `pathOrientationOne`: the orientation for `J_1`, carried to `s(1, ·)`; **`isComplexAt_pathOrientationOne`**: the upper end;
* **`hasComplexLine_pathArc`**: both ends together, at the smooth points of `pathGoodSet`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace CategoryTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.EPLocalization Polyfold.EPLocalization.EPLoc
open Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization Polyfold.StrongPolyfoldBundleStructure
open Polyfold.GCT Polyfold.GCT.VectorBundle
open GCT.VectorBundle.StrongPolyfoldBundleConstruction
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

open GWMemoir GoodData GoodData.UniformizingDomain LiftedChart HolAtlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The isomorphisms of the fibres are complex linear -/

/-- **Without nodes the operators `Θ(p)` are complex linear** for `J' ∘ ·` and `J ∘ ·`. -/
theorem GoodData.fillChange_jForm {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} {D : GoodData α}
    [IsEmpty α.dom.nodes] {β : ℝ → ℝ} (hβ : IsCutoff β) {J' J : AlmostComplexStructure E Q} (hU' : D.IsShort J') (hU : D.IsShort J)
    (B : ComplexIso J' J) {p : D.ParSp 0} (hp : p ∈ D.fillDom) (ξ : D.Fu J' 0) :
    fillChange hβ hU' hU B p (D.centre.jForm (D.isMatched_JJ J') 0 ξ) =
      D.centre.jForm (D.isMatched_JJ J) 0 (fillChange hβ hU' hU B p ξ) := by
  have key : ∀ ζ : D.Fu J' 0, ∀ y, D.formOf J (fillChange hβ hU' hU B p ζ) y =
      (B.conj D.L (vecAt α.u (D.secOf p) y)).comp (D.formOf J' ζ y) := fun ζ y => by
    rw [formOf_fillChange hβ hU' hU B hp]
    exact isoForm_core (hu := D.centre.smooth) _ (fun x _ => (notMem_nodalPts_of_isEmpty x.1 x.2).elim)
  refine D.centre.form_injective (JJ := D.JJ J) (funext fun y => ?_)
  change D.formOf J _ y = _
  rw [key]
  have g1 := D.centre.form_jForm (D.isMatched_JJ J') ξ y
  have g2 := D.centre.form_jForm (D.isMatched_JJ J) (fillChange hβ hU' hU B p ξ) y
  ext1 v
  refine (congrArg (B.conj D.L (vecAt α.u (D.secOf p) y)) (congrArg (fun T : E2 →L[ℝ] E => T v) g1)).trans
    (Eq.trans ?_ (congrArg (fun T : E2 →L[ℝ] E => T v) g2).symm)
  refine (B.conj_J D.L (vecAt α.u (D.secOf p) y) (D.formOf J' ξ y v)).trans ?_
  exact congrArg (J.J (α.u y)) (congrArg (fun T : E2 →L[ℝ] E => T v) (key ξ y)).symm

variable [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {P : CayleyPath om}
  (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ : Type} (B : κ → PathChart m δ P)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (B i).V.Space),
    Nonempty (StableMap.Iso γ (fam (B i).hT (par x))))
  (hs : ∀ t, LiftedTransitionsSmooth TD (pathCharts B t))

/-! ## 2. The equivalence from the model for `J_0` to the model for `J_1` -/

set_option maxHeartbeats 800000 in -- the two models are unfolded
/-- **The functor from the model for `J_0` to the model for `J_1`**, `(i, w) ↦ (i, Θ_i(w))`, given by the field `(1 + S)⁻¹`. -/
def pathEquivalenceInv : pathModel h0 h1 g c hm B hcov hs 0 ⟶ pathModel h0 h1 g c hm B hcov hs 1 :=
  coverChangeMap (type_cov hm (pathCharts B 1) hcov) (typeT hm (pathCharts B 1)) (typeT hm (pathCharts B 0))
    (typeConstruction hm h0 h1 g c) (typeLU_mem hm (pathCharts B 1)) (type_trans hm (pathCharts B 1) (hs 1))
    (type_trans hm (pathCharts B 0) (hs 0)) (fun i => (B i.1).change 0 1)
    (fun i => ⟨_, (B i.1).isStrongBundleIso_change 0 1⟩)
    fun _ _ a w => PathChart.trans_change 0 1 (SubGCT.trOf (isOpen_typeObj hm) a) w

/-- **It is a strong bundle equivalence.** -/
theorem equivalences_pathEquivalenceInv : SEP.equivalences (pathEquivalenceInv h0 h1 g c hm B hcov hs) :=
  equivalences_coverChangeMap _ _ _ _ _ _ _ _ _ _

/-- **It carries `s(1, ·)` to the Cauchy–Riemann section for `J_1`.** -/
theorem pathEquivalenceInv_pathSection (x : (pathModel h0 h1 g c hm B hcov hs 0).Obj) :
    (SEP.Hom.Φ (pathEquivalenceInv h0 h1 g c hm B hcov hs)).obj (pathSection h0 h1 g c hm B hcov hs 1 x) =
      typeDbar h0 h1 g c hm (pathCharts B 1) hcov (hs 1) ((SEP.Hom.ϕ (pathEquivalenceInv h0 h1 g c hm B hcov hs)).obj x) := by
  rw [typeDbar_eq_coverSection]
  refine (coverChangeMap_coverSection _ _ _ _ _ _ _ _ _ _ _ x).trans ?_
  refine congrArg (fun v => coverSection _ _ _ _ _ v _) (funext fun i => funext fun q => ?_)
  exact ((B i.1).change_change 1 0 1 q _).trans ((B i.1).change_self 1 q _)

/-- On the objects it is the identity of the parameters. -/
lemma pathEquivalenceInv_obj (i : TypeIndex h0 h1 g c hm (pathCharts B 0)) (q : (B i.1).V.Space) :
    (SEP.Hom.ϕ (pathEquivalenceInv h0 h1 g c hm B hcov hs)).obj
      (typeModelObj h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i q) =
        typeModelObj h0 h1 g c hm (pathCharts B 1) hcov (hs 1) i q := rfl

set_option maxHeartbeats 1600000 in -- the two models are unfolded
/-- **In the charts the map of the fibres over `p` is `Θ(p)`.** -/
theorem pathEquivalenceInv_fibre (i : TypeIndex h0 h1 g c hm (pathCharts B 0)) (q : (B i.1).V.Space)
    (w : (pathModel h0 h1 g c hm B hcov hs 0).P ⁻¹' {typeModelObj h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i q}) :
    ((typeModelChart h0 h1 g c hm (pathCharts B 1) hcov (hs 1) i).toPartialEquiv
        ((SEP.Hom.Φ (pathEquivalenceInv h0 h1 g c hm B hcov hs)).obj w)).2 =
      fillChange (B i.1).hβ ((B i.1).short 0) ((B i.1).short 1) (P.iso 0 1) q.down.1
        ((typeModelChart h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i).toPartialEquiv w).2 := by
  obtain ⟨⟨k, w⟩, hw⟩ := w
  obtain ⟨rfl, hw'⟩ := Sigma.mk.inj_iff.1 hw
  have hq : (B i.1).V.proj (P.J 0) w = q := eq_of_heq hw'
  have e0 := congrArg Prod.snd (typeModelChart_total h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i w)
  have e1 := congrArg Prod.snd (typeModelChart_total h0 h1 g c hm (pathCharts B 1) hcov (hs 1) i ((B i.1).changeMap 0 1 w))
  have e2 := congrArg Prod.snd ((B i.1).V.changeMap_down ((B i.1).short 0) ((B i.1).short 1) (P.iso 0 1) w)
  subst hq
  exact e1.trans (e2.trans (congrArg (fillChange (B i.1).hβ ((B i.1).short 0) ((B i.1).short 1) (P.iso 0 1) _) e0.symm))

/-! ## 3. The ends of the lines -/

variable (hJ₀ : IsTame om (P.J 0)) (hJ₁ : IsTame om (P.J 1))
  (hTD : ∀ (Ψ Ψ' : (goodUniformizers om m δ).Unif) (h : Ψ.1.Trans Ψ'.1),
    ∃ V, TransGerm (goodUniformizers om m δ) (goodCS om m δ) Ψ Ψ' h V (TD.map Ψ Ψ' h))
  (hA₀ : CoversSmoothPart hJ₀ (pathCharts B 0)) (hA₁ : CoversSmoothPart hJ₁ (pathCharts B 1))
  (hest₀ : ∀ i, (pathCharts B 0 i).V.CRSectionEstimates (pathCharts B 0 i).short)
  (hest₁ : ∀ i, (pathCharts B 1 i).V.CRSectionEstimates (pathCharts B 1 i).short) [Nontrivial E]

local notation "O₀" => typeOrientation h0 h1 g c hm (pathCharts B 0) hcov (hs 0) hJ₀ hTD hA₀ hest₀
local notation "O₁" => typeOrientation h0 h1 g c hm (pathCharts B 1) hcov (hs 1) hJ₁ hTD hA₁ hest₁
local notation "ΨΨ" => pathEquivalenceInv h0 h1 g c hm B hcov hs
local notation "hΨΨ" => equivalences_pathEquivalenceInv h0 h1 g c hm B hcov hs

variable (i : OrientedIndex h0 h1 g c hm (pathCharts B 0)) {x : (pathModel h0 h1 g c hm B hcov hs 0).Obj}
  (hx : x ∈ (pathModelChart h0 h1 g c hm B hcov hs i.1).φ.source)
  (hxs : x ∈ (pathModel h0 h1 g c hm B hcov hs 0).X.PObj.smoothSet)
  (hS₀ : (pathModelChart h0 h1 g c hm B hcov hs i.1).φ x ∈ (B i.1.1).D.orientedSet hJ₀)

instance : IsEmpty (B i.1.1).α.dom.nodes := i.2.1

set_option maxHeartbeats 1600000 in -- the model is unfolded several times
include hS₀ in
/-- **The lower end**: for `t ≤ 1/3` the orientation of the Cauchy–Riemann section for `J_0` is the complex one for the structures along the
line `t ↦ (t, x)`. -/
theorem isComplexAt_typeOrientation_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t ≤ 1 / 3) :
    (pathComplexLine h0 h1 g c hm B hcov hs i.1 hJ₀ hx hxs).IsComplexAt
      (isChart_typeModelChart h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i.1) (O₀).hF.2 (O₀).o ht := by
  have hS : (pathModelChart h0 h1 g c hm B hcov hs i.1).φ x ∈ typeOrientedSet h0 h1 g c hm (pathCharts B 0) i.1 hJ₀ := by
    refine ⟨?_, hS₀⟩
    obtain ⟨q, rfl⟩ := exists_of_mem_source_typeModelChart h0 h1 g c hm (pathCharts B 0) hcov (hs 0) hx
    exact (congrArg (· ∈ (B i.1.1).V.dom) (typeModelChart_apply h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i.1 q)).mpr q.down.2
  exact ComplexLine.isComplexAt_of_field _ _ _ _ _ hS
    (typeOrientation_isComplexAt h0 h1 g c hm (pathCharts B 0) hcov (hs 0) hJ₀ hTD hA₀ hest₀ i x hx hxs hS) ht
    (pathTangentJ_congr h0 h1 g c hm B i.1 hJ₀ (P.J_of_le ht') _) rfl

/-- The points at which the complex structures along the lines are used: **the objects of the families without nodes and with complex
deformations whose parameters lie in the oriented sets for `J_0` and for `J_1`**. -/
def pathGoodSet : Set (pathModel h0 h1 g c hm B hcov hs 0).Obj :=
  {x | ∃ i : OrientedIndex h0 h1 g c hm (pathCharts B 0), x ∈ (pathModelChart h0 h1 g c hm B hcov hs i.1).φ.source ∧
    (pathModelChart h0 h1 g c hm B hcov hs i.1).φ x ∈ (B i.1.1).D.orientedSet hJ₀ ∩ (B i.1.1).D.orientedSet hJ₁}

variable (hF : (pathModel h0 h1 g c hm B hcov hs 0).E.IsScFredholmSectionFunctor (pathSection h0 h1 g c hm B hcov hs 1))

/-- **The orientation for `J_1`, carried to the section `s(1, ·)` of the bundle for `J_0`.** -/
abbrev pathOrientationOne : ∀ y (hy : y ∈ (pathModel h0 h1 g c hm B hcov hs 0).X.PObj.smoothSet),
    Orx (pathSection h0 h1 g c hm B hcov hs 1) hF.2 y hy :=
  (sbe hΨΨ).pullOr hF (O₁).hF
    (eq_pullback_of_comm hΨΨ hF.1.1.1 (O₁).hF.1.1.1 (pathEquivalenceInv_pathSection h0 h1 g c hm B hcov hs))
    (admitsBump_typeModel h0 h1 g c hm (pathCharts B 0) hcov (hs 0)).hasScPlusSectionsThrough (O₁).hsec (O₁).o

set_option maxHeartbeats 3200000 in -- the two models are unfolded several times
include hS₀ in
/-- **The upper end**: for `t ≥ 2/3` the orientation of the Cauchy–Riemann section for `J_1`, carried to the bundle for `J_0`, is the complex
one for the structures along the line `t ↦ (t, x)`. -/
theorem isComplexAt_pathOrientationOne (hS₁ : (pathModelChart h0 h1 g c hm B hcov hs i.1).φ x ∈ (B i.1.1).D.orientedSet hJ₁)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : 2 / 3 ≤ t) :
    (pathComplexLine h0 h1 g c hm B hcov hs i.1 hJ₀ hx hxs).IsComplexAt
      (isChart_typeModelChart h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i.1) hF.2
      (pathOrientationOne h0 h1 g c hm B hcov hs hJ₁ hTD hA₁ hest₁ hF) ht := by
  have := (pathModel h0 h1 g c hm B hcov hs 0).B.paracompactSpace_pullback
    ((cubePolyfold 1).prod (pathModel h0 h1 g c hm B hcov hs 0).X.PObj)
    (Prod.snd : (Fin 1 → unitInterval) × (pathModel h0 h1 g c hm B hcov hs 0).Obj →
      (pathModel h0 h1 g c hm B hcov hs 0).Obj)
  obtain ⟨q, rfl⟩ := exists_of_mem_source_typeModelChart h0 h1 g c hm (pathCharts B 0) hcov (hs 0) hx
  let i' : OrientedIndex h0 h1 g c hm (pathCharts B 1) := ⟨i.1, i.2⟩
  have hsec : (pathModel h0 h1 g c hm B hcov hs 0).B.HasScPlusSectionsThrough :=
    (admitsBump_typeModel h0 h1 g c hm (pathCharts B 0) hcov (hs 0)).hasScPlusSectionsThrough
  have hc := isChart_typeModelChart h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i.1
  have hc' := isChart_typeModelChart h0 h1 g c hm (pathCharts B 1) hcov (hs 1) i.1
  have hx' := mem_source_typeModelChart h0 h1 g c hm (pathCharts B 1) hcov (hs 1) i.1 q
  have hxs' : typeModelObj h0 h1 g c hm (pathCharts B 1) hcov (hs 1) i.1 q ∈ _ := (sbe hΨΨ).smooth_obj hxs
  have e := typeModelChart_apply h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i.1 q
  have e' := typeModelChart_apply h0 h1 g c hm (pathCharts B 1) hcov (hs 1) i.1 q
  have hS' : (typeModelChart h0 h1 g c hm (pathCharts B 1) hcov (hs 1) i.1).φ
      (typeModelObj h0 h1 g c hm (pathCharts B 1) hcov (hs 1) i.1 q) ∈
        typeOrientedSet h0 h1 g c hm (pathCharts B 1) i.1 hJ₁ := by
    rw [e']; exact ⟨q.down.2, (congrArg (· ∈ (B i.1.1).D.orientedSet hJ₁) e).mp hS₁⟩
  have co := typeOrientation_isComplexAt h0 h1 g c hm (pathCharts B 1) hcov (hs 1) hJ₁ hTD hA₁ hest₁ i' _ hx' hxs' hS'
  -- the parameters
  set z := pathPt h0 h1 g c hm B hcov hs i.1 hx hxs with hz
  set z' : (B i.1.1).D.ParSp 1 := p1okZ (typeModelChart h0 h1 g c hm (pathCharts B 1) hcov (hs 1) i.1) hx' hxs' with hz'
  have ez : z' = z := (B i.1.1).D.ParSp.toBase_injective 1
    ((p1okZ_spec _ hx' hxs').trans ((e'.trans e.symm).trans (p1okZ_spec _ hx hxs).symm))
  have hzm := pathPt_mem h0 h1 g c hm B hcov hs i.1 hx hxs
  have hzs := pathPt_smooth h0 h1 g c hm B hcov hs i.1 hx hxs
  have hzq : (B i.1.1).D.ParSp.toBase 1 z = q.down.1 := (p1okZ_spec _ hx hxs).trans e
  let D' := typeComplexField h0 h1 g c hm (pathCharts B 1) hcov (hs 1) i.1 hJ₁ (O₁).hF.2.isScSmooth
  have eJ' : D'.J z' = (B i.1.1).D.tangentField (P.J 1) ((B i.1.1).D.partJ ((B i.1.1).D.constrJ hJ₁)) ((B i.1.1).D.ParSp.toBase 1 z) :=
    congrArg (fun w => (B i.1.1).D.tangentJ hJ₁ ((B i.1.1).D.ParSp.toBase 1 w)) ez
  have eJ : pathTangentJ h0 h1 g c hm B i.1 hJ₀ t ((B i.1.1).D.ParSp.toBase 1 z) =
      (B i.1.1).D.tangentField (P.J 1) ((B i.1.1).D.partJ ((B i.1.1).D.constrJ hJ₀)) ((B i.1.1).D.ParSp.toBase 1 z) :=
    pathTangentJ_congr h0 h1 g c hm B i.1 hJ₀ (P.J_of_ge ht') _
  -- the structures at `x`
  have hq : prodSlice (pathArc h0 h1 g c hm B hcov hs) (fun _ : Fin 1 => (⟨t, ht⟩ : unitInterval)) =
      pathSection h0 h1 g c hm B hcov hs 1 := pathSection_of_eq_one h0 h1 g c hm B hcov hs (P.J_of_ge ht')
  have pc := (pathComplexLine h0 h1 g c hm B hcov hs i.1 hJ₀ hx hxs).isPointComplex hc hF.2 hsec hq fun v hv =>
    mem_smooth_of_isScOperator ((B i.1.1).D.isScOperator_tangentField ((B i.1.1).short t) _ (B i.1.1).within hzm hzs) hv
  have hex := (pathComplexLine h0 h1 g c hm B hcov hs i.1 hJ₀ hx hxs).exists_complexLinear hc hF.2 hsec hq
  refine ⟨hex, ?_⟩
  have := (B i.1.1).α.dom.finite_nodes.to_subtype
  have := Fintype.ofFinite (B i.1.1).α.dom.nodes
  have : FiniteDimensional ℝ (B i.1.1).D.family.𝔡.E := FiniteDimensional.complexToReal _
  have hK := (B i.1.1).D.preservesRay_partJ hJ₀ hJ₁ (fun s : unitInterval => P.J s) (fun y => (P.continuous_J y).comp continuous_subtype_val)
    rfl rfl hS₀ hS₁
  obtain ⟨R, hR, hRs⟩ := exists_smooth_rightInverse (B i.1.1).D.finitePart
  refine orTransfer_pullOr_of_isPointComplex (sbe hΨΨ) hF (O₁).hF _ hsec (O₁).hsec hxs hxs'
    (chartPtOf _ hc hx hxs) (p1olFull_typeModelChart h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i.1)
    (chartPtOf _ hc' hx' hxs') (p1olFull_typeModelChart h0 h1 g c hm (pathCharts B 1) hcov (hs 1) i.1)
    pc (J' := D'.J z') (I' := D'.I z') (D'.J_sq z' (ComplexField.z_mem hx' hxs' hS')) (D'.I_sq z' (ComplexField.z_mem hx' hxs' hS'))
    ?_ (A := ContinuousLinearMap.id ℝ ((B i.1.1).D.ParSp 0)) ⟨_, isSc1With_id univ⟩ ?_ ?_
    (G := fillChange (B i.1.1).hβ ((B i.1.1).short 0) ((B i.1.1).short 1) (P.iso 0 1) q.down.1)
    (pathEquivalenceInv_fibre h0 h1 g c hm B hcov hs i.1 q) ?_
    (ρ := ((B i.1.1).D.finitePart : (B i.1.1).D.ParSp 0 →ₗ[ℝ] _)) (ρ' := ((B i.1.1).D.finitePart : (B i.1.1).D.ParSp 0 →ₗ[ℝ] _))
    ?_ ?_ (B i.1.1).D.surjective_finitePart ?_ hK (fun _ => rfl) ?_ co hex
  · intro v hv
    rw [eJ']
    exact mem_smooth_of_isScOperator ((B i.1.1).D.isScOperator_tangentField ((B i.1.1).short 1) _ (B i.1.1).within hzm hzs) hv
  · exact fun w v => congrArg (fun T : (B i.1.1).D.ParSp 0 →L[ℝ] (B i.1.1).D.ParSp 0 => T v)
      (scDeriv_scOperator (ScOperator.id (B i.1.1).D.ParSp) isOpen_univ (z := w) trivial)
  · intro y hy
    obtain ⟨q, rfl⟩ := exists_of_mem_source_typeModelChart h0 h1 g c hm (pathCharts B 0) hcov (hs 0) hy
    exact (typeModelChart_apply h0 h1 g c hm (pathCharts B 1) hcov (hs 1) i.1 q).trans
      (typeModelChart_apply h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i.1 q).symm
  · intro k
    exact GoodData.fillChange_jForm (B i.1.1).hβ ((B i.1.1).short 0) ((B i.1.1).short 1) (P.iso 0 1) (hzq ▸ hzm) k
  · intro v
    exact (B i.1.1).D.finitePart_tangentField ((B i.1.1).short t) _ (B i.1.1).within hzm v
  · intro v
    rw [eJ']
    exact (B i.1.1).D.finitePart_tangentField ((B i.1.1).short 1) _ (B i.1.1).within hzm v
  · exact fun w => ⟨R ⟨w, (B i.1.1).D.surjective_finitePart w⟩, hRs _, hR _⟩
  · intro v hv
    rw [eJ']
    refine (congrArg (fun T : (B i.1.1).D.ParSp 0 →L[ℝ] (B i.1.1).D.ParSp 0 => T v) eJ).trans ?_
    exact ((B i.1.1).D.tangentField_of_ker _ _ hv).trans ((B i.1.1).D.tangentField_of_ker _ _ hv).symm

/-- **The hypothesis on the lines for the path `J_t`**: at the smooth points of `pathGoodSet` the orientation of the Cauchy–Riemann section
for `J_0` and the one for `J_1`, carried to the bundle for `J_0`, are the complex ones at the ends of one line of complex structures. -/
theorem hasComplexLine_pathArc (hx : x ∈ pathGoodSet h0 h1 g c hm B hcov hs hJ₀ hJ₁) (hxs : x ∈ (pathModel h0 h1 g c hm B hcov hs 0).X.PObj.smoothSet) :
    HasComplexLine (pathModel h0 h1 g c hm B hcov hs 0).B (pathArc h0 h1 g c hm B hcov hs) (O₀).hF.2 hF.2 (O₀).o
      (pathOrientationOne h0 h1 g c hm B hcov hs hJ₁ hTD hA₁ hest₁ hF) x := by
  obtain ⟨i, hx, hS₀, hS₁⟩ := hx
  exact ⟨_, _, pathComplexLine h0 h1 g c hm B hcov hs i.1 hJ₀ hx hxs, 0, ⟨3 / 4, by norm_num, by norm_num⟩, by norm_num,
    by norm_num, by norm_num,
    isComplexAt_typeOrientation_zero h0 h1 g c hm B hcov hs hJ₀ hTD hA₀ hest₀ i hx hxs hS₀ _ (by norm_num),
    isComplexAt_pathOrientationOne h0 h1 g c hm B hcov hs hJ₀ hJ₁ hTD hA₁ hest₁ i hx hxs hS₀ hF hS₁ _ (by norm_num)⟩

end GWMemoir.General
