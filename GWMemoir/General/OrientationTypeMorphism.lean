import GWMemoir.General.OrientationTypeField
import GWMemoir.General.OrientationTransitionDerivative
import GWMemoir.General.LiftedGermTheorem
import GWMemoir.General.OrientationMorphismReading

/-!
# The morphisms over `Z_{g,m,A}` preserve the complex orientations of the tangent spaces

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), Theorem 3.13, §5.7 and Appendix 5.11.

* **`LiftedChart.exists_tangentTransition`**: the coordinate map `F` of a smooth germ of transitions between two families
  centred at maps on surfaces without nodes; its derivative consists of infinitesimal isomorphisms;
* **`exists_section_typeModel`**: every morphism of the model lies in a continuous family of morphisms, given by the maps of
  the transition data;
* **`preservesComplexOrientation_typeModel`**: the tangent map `Tφ` of a morphism `σ : z → z'` preserves the orientations
  given by the complex structures `J_p`, for any two charts centred at maps on surfaces without nodes with complex
  deformations.  The assumption on the transition data is the regularity of Theorem 3.13 for its maps; it holds for the
  transition data of `PolyfoldData` (`PolyfoldData.T_germ`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open Polyfold.GCT Polyfold.GCT.VectorBundle
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GWMemoir GoodData GoodData.UniformizingDomain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

/-! ## 1. The transitions of two families without nodes -/

/-- **The coordinate map of a germ of transitions and its derivative**, for two lifted families over surfaces without
nodes. -/
theorem LiftedChart.exists_tangentTransition {B B' : LiftedChart om m δ J} [IsEmpty B.α.dom.nodes]
    [IsEmpty B'.α.dom.nodes] {Φ : B.V.Space → B.unif.Trans B'.unif} {S : Set B.V.Space} (h : IsSmoothGerm B.V B'.V Φ S)
    (hS : IsOpen S) (hsrc : ∀ x ∈ S, (Φ x).src = x) {q : B.V.Space} (hq : q ∈ S) :
    ∃ (W : Set (B.D.ParSp 0)) (F : B.D.ParSp 0 → B'.D.ParSp 0), IsOpen W ∧ q.down.1 ∈ W ∧ IsScSmooth W F ∧
      (∀ x : B.V.Space, x.down.1 ∈ W → x ∈ S ∧ (show B'.V.Space from (Φ x).tgt).down.1 = F x.down.1) ∧
      ∀ (_ : q.down.1 ∈ B.D.ParSp.smooth) (z : B.D.ParSp 1) (_ : B.D.ParSp.toBase 1 z = q.down.1)
        (hp : q.down.1 ∈ B.D.fillDom) (hp' : F q.down.1 ∈ B'.D.fillDom),
        ∃ (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) B.α.dom.S B'.α.dom.S ∞)
          (hg : IsHolDiffeo g (B.D.strAt q.down.1) (B'.D.strAt (F q.down.1))),
          (∀ i, g (B.α.dom.marked i) = B'.α.dom.marked i) ∧
          (∀ y, B'.D.mapOf (F q.down.1) (g y) = B.D.mapOf q.down.1 y) ∧
          ∀ x ∈ B.D.ParSp.smooth, IsInfinitesimalIso hp hp' hg x (scDeriv W F z x) := by
  obtain ⟨f, φ, h1, h2⟩ := h.exists_isTransitionGerm hS hsrc
  obtain ⟨W, hW, hqW, F, hF, hfF⟩ := (h1 q hq).smooth
  have hval : Topology.IsInducing fun x : B.V.Space => x.down.1 :=
    Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
  obtain ⟨N, hN, hNS⟩ := hval.isOpen_iff.1 hS
  have hmS : ∀ x : B.V.Space, x.down.1 ∈ N → x ∈ S := fun x hx => by rw [← hNS]; exact hx
  have hWN : IsOpen (W ∩ N) := hW.inter hN
  have hqN : q.down.1 ∈ W ∩ N := ⟨hqW, by rw [← hNS] at hq; exact hq⟩
  have hF' : IsScSmooth (W ∩ N) F := IsScSmooth.of_subset (isScDomain_open hWN) inter_subset_left hF
  refine ⟨W ∩ N, F, hWN, hqN, hF', fun x hx => ⟨hmS x hx.2, ?_⟩, fun hs z hz hp hp' => ?_⟩
  · have e := (h2 x (hmS x hx.2)).1
    exact (congrArg Subtype.val e).symm.trans (hfF (UniformizingDomain.par x) hx.1)
  · exact (h1 q hq).exists_isInfinitesimalIso hs hWN hqN hF' (fun r hr => hfF r hr.1) hz hp hp'

/-! ## 2. The families of morphisms of the model -/

variable (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A)

/-- The maps of the transition data are continuous in the topology of `M(Ψ, Ψ')`. -/
private lemma continuousAt_map_src {C : GroupoidalCategory.{1}} (B : C.BasicConstruction) {F : B.U.TransitionData}
    (hF : (⟦F⟧ : B.U.TransitionConstruction) = B.𝓕) (Ψ Ψ' : B.U.Unif) (h : Ψ.1.Trans Ψ'.1) :
    ContinuousAt (Y := B.M Ψ Ψ') (fun q => F.map Ψ Ψ' h q) h.src :=
  (((B.proposition_19_3_4 hF Ψ Ψ').2.1 h).1).continuousAt ((F.isOpen_dom Ψ Ψ' h).mem_nhds (F.mem_dom Ψ Ψ' h))

/-- **A morphism of the model lies in a continuous family of morphisms**, given by the map of the transition data. -/
theorem exists_section_typeModel (i j : TypeIndex h0 h1 g c hm A)
    (a : (typeLU (h0 := h0) (h1 := h1) (g := g) (c := c) hm A i).toUniformizer.Trans (typeLU hm A j).toUniformizer) :
    ∃ s : (typeModel h0 h1 g c hm A hcov hs).Obj → (typeModel h0 h1 g c hm A hcov hs).Mor,
      ContinuousAt s (typeModelObj h0 h1 g c hm A hcov hs i a.src) ∧
      s (typeModelObj h0 h1 g c hm A hcov hs i a.src) = ⟨(ULift.up i, ULift.up j), a⟩ ∧
      ∀ y : (A i.1).V.Space, y ∈ TD.dom (liftedUnif A i.1) (liftedUnif A j.1) (SubGCT.trOf (isOpen_typeObj hm) a) →
        (typeModel h0 h1 g c hm A hcov hs).X.src (s (typeModelObj h0 h1 g c hm A hcov hs i y)) =
          typeModelObj h0 h1 g c hm A hcov hs i y ∧
        (typeModel h0 h1 g c hm A hcov hs).X.tgt (s (typeModelObj h0 h1 g c hm A hcov hs i y)) =
          typeModelObj h0 h1 g c hm A hcov hs j
            (TD.map (liftedUnif A i.1) (liftedUnif A j.1) (SubGCT.trOf (isOpen_typeObj hm) a) y).tgt := by
  classical
  let Ψ := liftedUnif A i.1
  let Ψ' := liftedUnif A j.1
  let a' : Ψ.1.Trans Ψ'.1 := SubGCT.trOf (isOpen_typeObj hm) a
  let e := SubGCT.trH (isOpen_typeObj hm) (liftedConstruction hm)
    (mbU (typeConstruction hm h0 h1 g c) (typeLU_mem hm A) i) (mbU (typeConstruction hm h0 h1 g c) (typeLU_mem hm A) j)
  let b : (A i.1).V.Space → (typeModel h0 h1 g c hm A hcov hs).Mor := fun y =>
    ⟨(ULift.up i, ULift.up j), e.symm (TD.map Ψ Ψ' a' y)⟩
  let s : (typeModel h0 h1 g c hm A hcov hs).Obj → (typeModel h0 h1 g c hm A hcov hs).Mor := fun x =>
    if h : ∃ y, typeModelObj h0 h1 g c hm A hcov hs i y = x then b h.choose else ⟨(ULift.up i, ULift.up j), a⟩
  have hsb : ∀ y, s (typeModelObj h0 h1 g c hm A hcov hs i y) = b y := fun y => by
    have h : ∃ y', typeModelObj h0 h1 g c hm A hcov hs i y' = typeModelObj h0 h1 g c hm A hcov hs i y := ⟨y, rfl⟩
    refine (dif_pos h).trans (congrArg b ?_)
    exact eq_of_heq (Sigma.mk.inj_iff.1 h.choose_spec).2
  have hba : b a.src = ⟨(ULift.up i, ULift.up j), a⟩ := by
    have h2 : TD.map Ψ Ψ' a' a.src = a' := TD.map_src Ψ Ψ' a'
    change (⟨(ULift.up i, ULift.up j), e.symm (TD.map Ψ Ψ' a' a.src)⟩ : (typeModel h0 h1 g c hm A hcov hs).Mor) = _
    rw [h2]
    exact congrArg (Sigma.mk (ULift.up i, ULift.up j)) (e.symm_apply_apply a)
  refine ⟨s, ?_, (hsb _).trans hba, fun y hy => ?_⟩
  · have h3 : ContinuousAt b a.src := by
      have h5 := continuousAt_map_src (basicOf (goodUniformizers om m δ) TD) (F := TD) rfl Ψ Ψ' a'
      have h6 : ContinuousAt (fun q => e.symm (TD.map Ψ Ψ' a' q)) a.src := e.symm.continuous.continuousAt.comp h5
      exact continuous_sigmaMk.continuousAt.comp h6
    refine (Topology.IsOpenEmbedding.sigmaMk (i := ULift.up i)
      (σ := fun j : ULift.{1} (TypeIndex h0 h1 g c hm A) => ((typeCover h0 h1 g c hm A hcov hs).Ψ j).1.base.O)).continuousAt_iff.1 ?_
    exact h3.congr (Eventually.of_forall fun y => (hsb y).symm)
  · rw [hsb]
    have h2 : (TD.map Ψ Ψ' a' y).src = y := TD.src_map Ψ Ψ' a' y hy
    exact ⟨congrArg (typeModelObj h0 h1 g c hm A hcov hs i) h2, rfl⟩

/-- The parameters of a family form an open part of the objects of the model. -/
lemma isOpenEmbedding_typeModelObj (i : TypeIndex h0 h1 g c hm A) :
    Topology.IsOpenEmbedding (typeModelObj h0 h1 g c hm A hcov hs i) :=
  Topology.IsOpenEmbedding.sigmaMk (i := ULift.up i)
    (σ := fun j : ULift.{1} (TypeIndex h0 h1 g c hm A) => ((typeCover h0 h1 g c hm A hcov hs).Ψ j).1.base.O)

/-! ## 3. The orientations -/

set_option maxHeartbeats 3200000 in -- the model is unfolded several times
/-- **The morphisms of the model preserve the orientations** of the tangent spaces given by the complex structures `J_p`
in any two charts centred at maps on surfaces without nodes, with complex deformations. -/
theorem preservesComplexOrientation_typeModel (hJ : IsTame om J)
    (hTD : ∀ (Ψ Ψ' : (goodUniformizers om m δ).Unif) (h : Ψ.1.Trans Ψ'.1),
      ∃ V, TransGerm (goodUniformizers om m δ) (goodCS om m δ) Ψ Ψ' h V (TD.map Ψ Ψ' h))
    (hF : (typeModel h0 h1 g c hm A hcov hs).B.IsScSmoothSection (typeDbar h0 h1 g c hm A hcov hs))
    (i j : TypeIndex h0 h1 g c hm A) [IsEmpty (A i.1).α.dom.nodes] [IsEmpty (A j.1).α.dom.nodes]
    (hci : (A i.1).D.family.𝔡.IsComplex) (hcj : (A j.1).D.family.𝔡.IsComplex)
    (σ : (typeModel h0 h1 g c hm A hcov hs).Mor) {z z' : (typeModel h0 h1 g c hm A hcov hs).Obj}
    (hz : (typeModel h0 h1 g c hm A hcov hs).X.src σ = z) (hz' : (typeModel h0 h1 g c hm A hcov hs).X.tgt σ = z')
    (h₁ : z ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet)
    (h₂ : z' ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet)
    (h : z ∈ (typeModelChart h0 h1 g c hm A hcov hs i).φ.source)
    (h' : z' ∈ (typeModelChart h0 h1 g c hm A hcov hs j).φ.source)
    (hS : (typeModelChart h0 h1 g c hm A hcov hs i).φ z ∈ typeOrientedSet h0 h1 g c hm A i hJ)
    (hS' : (typeModelChart h0 h1 g c hm A hcov hs j).φ z' ∈ typeOrientedSet h0 h1 g c hm A j hJ) :
    PreservesComplexOrientation (orPt (typeModel h0 h1 g c hm A hcov hs).B z h₁)
      (orPt (typeModel h0 h1 g c hm A hcov hs).B z' h₂)
      ((typeComplexField h0 h1 g c hm A hcov hs i hJ hF).JTx (isChart_typeModelChart h0 h1 g c hm A hcov hs i) h h₁)
      ((typeComplexField h0 h1 g c hm A hcov hs j hJ hF).JTx (isChart_typeModelChart h0 h1 g c hm A hcov hs j) h' h₂)
      ((typeModel h0 h1 g c hm A hcov hs).E.morTx σ hz hz' h₁ h₂) := by
  obtain ⟨q, rfl⟩ := exists_of_mem_source_typeModelChart h0 h1 g c hm A hcov hs h
  obtain ⟨q', rfl⟩ := exists_of_mem_source_typeModelChart h0 h1 g c hm A hcov hs h'
  obtain ⟨⟨I, K⟩, a⟩ := σ
  obtain ⟨rfl, e1⟩ := Sigma.mk.inj_iff.1 hz
  obtain ⟨rfl, e2⟩ := Sigma.mk.inj_iff.1 hz'
  obtain rfl := eq_of_heq e1
  obtain rfl := eq_of_heq e2
  clear e1 e2
  -- the family of morphisms and its coordinate map
  let Ψ := liftedUnif A i.1
  let Ψ' := liftedUnif A j.1
  let a' : Ψ.1.Trans Ψ'.1 := SubGCT.trOf (isOpen_typeObj hm) a
  obtain ⟨V, hV1, hV2, hV3, hV4, -, hV6⟩ := hTD Ψ Ψ' a'
  have hgerm : IsSmoothGerm (A i.1).V (A j.1).V (TD.map Ψ Ψ' a') V := (goodCS_iff (V := (A i.1).V) (V' := (A j.1).V) _ _).1 hV6
  obtain ⟨s, s1, s2, s3⟩ := exists_section_typeModel h0 h1 g c hm A hcov hs i j a
  obtain ⟨W, F, hW, hqW, hFs, hWF, hder⟩ := LiftedChart.exists_tangentTransition hgerm hV1 hV4 (q := a.src) hV2
  -- the chart points
  let qp := chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i) (isChart_typeModelChart h0 h1 g c hm A hcov hs i) h h₁
  let qp' := chartPtOf (typeModelChart h0 h1 g c hm A hcov hs j) (isChart_typeModelChart h0 h1 g c hm A hcov hs j) h' h₂
  have hfull : P1olFull qp.c := p1olFull_typeModelChart h0 h1 g c hm A hcov hs i
  have hfull' : P1olFull qp'.c := p1olFull_typeModelChart h0 h1 g c hm A hcov hs j
  obtain ⟨L, hL, hLs⟩ := exists_equiv_morTq (typeModel h0 h1 g c hm A hcov hs).E h₁ h₂ qp qp' hfull hfull' _ hz hz'
  have hφ : (typeModelChart h0 h1 g c hm A hcov hs i).φ (typeModelObj h0 h1 g c hm A hcov hs i a.src) =
    (show (A i.1).V.Space from a.src).down.1 := typeModelChart_apply h0 h1 g c hm A hcov hs i a.src
  have hφ' : (typeModelChart h0 h1 g c hm A hcov hs j).φ (typeModelObj h0 h1 g c hm A hcov hs j a.tgt) =
    (show (A j.1).V.Space from a.tgt).down.1 := typeModelChart_apply h0 h1 g c hm A hcov hs j a.tgt
  -- the base points
  have hp : (show (A i.1).V.Space from a.src).down.1 ∈ (A i.1).D.orientedSet hJ := by rw [← hφ]; exact hS.2
  have hps : (show (A i.1).V.Space from a.src).down.1 ∈ (A i.1).D.ParSp.smooth := by
    rw [← hφ]
    exact (MPolyfold.mem_smoothSet_iff (typeModelChart h0 h1 g c hm A hcov hs i).isChart h).1 h₁
  have hFp : F (show (A i.1).V.Space from a.src).down.1 = (show (A j.1).V.Space from a.tgt).down.1 := by
    refine (hWF a.src hqW).2.symm.trans ?_
    change (show (A j.1).V.Space from (TD.map Ψ Ψ' a' a'.src).tgt).down.1 = _
    rw [hV3]; rfl
  have hp' : F (show (A i.1).V.Space from a.src).down.1 ∈ (A j.1).D.orientedSet hJ := by
    rw [hFp, ← hφ']; exact hS'.2
  have hps' : F (show (A i.1).V.Space from a.src).down.1 ∈ (A j.1).D.ParSp.smooth := by
    rw [hFp, ← hφ']
    exact (MPolyfold.mem_smoothSet_iff (typeModelChart h0 h1 g c hm A hcov hs j).isChart h').1 h₂
  have hz₁ : (A i.1).D.ParSp.toBase 1 qp.z = (show (A i.1).V.Space from a.src).down.1 := qp.toBase_z.trans hφ
  have hz₂ : (A j.1).D.ParSp.toBase 1 qp'.z = F (show (A i.1).V.Space from a.src).down.1 :=
    (qp'.toBase_z.trans hφ').trans hFp.symm
  have hqW' : (typeModelChart h0 h1 g c hm A hcov hs i).φ (typeModelObj h0 h1 g c hm A hcov hs i a.src) ∈ W := by
    rw [hφ]; exact hqW
  -- the map is the derivative of the coordinate map
  have hLd : ∀ v : (A i.1).D.ParSp 0, L v = scDeriv W F qp.z v := fun v => by
    have h3 := morTq_apply_eq (typeModel h0 h1 g c hm A hcov hs).E _ hz hz' h₁ qp qp'
      (fun u hu => p1ol_full_r hfull hu) hW hqW' hFs.isSc1 s1 s2 (by
        have hval : Continuous fun x : (A i.1).V.Space => x.down.1 := continuous_subtype_val.comp continuous_uliftDown
        have hU := (isOpenEmbedding_typeModelObj h0 h1 g c hm A hcov hs i).isOpenMap.image_mem_nhds
          (inter_mem ((TD.isOpen_dom Ψ Ψ' a').mem_nhds (TD.mem_dom Ψ Ψ' a')) ((hW.preimage hval).mem_nhds hqW))
        refine mem_of_superset hU ?_
        rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
        refine ⟨(s3 y hy).1, ?_⟩
        rw [(s3 y hy).2]
        exact (typeModelChart_apply h0 h1 g c hm A hcov hs j _).trans ((hWF y hy').2.trans
          (congrArg F (typeModelChart_apply h0 h1 g c hm A hcov hs i y).symm))) ⟨v, p1ol_full_pT qp hfull v⟩
    exact (hL _).symm.trans h3
  obtain ⟨γ, hγ, hmk, hmap, hinf⟩ := hder hps qp.z hz₁ ((A i.1).D.orientedSet_subset hJ hp)
    ((A j.1).D.orientedSet_subset hJ hp')
  have hO : InDomain (A j.1).D.L (A j.1).α.u ((A j.1).D.secOf (F (show (A i.1).V.Space from a.src).down.1)) := by
    rw [hFp]; exact inDomain_secOf (par (show (A j.1).V.Space from a.tgt))
  have hwd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ((A j.1).D.mapOf (F (show (A i.1).V.Space from a.src).down.1)) y :=
    fun y => (contMDiff_expMap (A j.1).D.centre.smooth ((A j.1).D.isSmoothSection_secOf hps') hO).mdifferentiableAt
      (by simp)
  have hM : ∀ y, γ y ∈ range (A j.1).α.dom.marked ↔ y ∈ range (A i.1).α.dom.marked := fun y =>
    ⟨fun ⟨n, hn⟩ => ⟨n, γ.injective ((hmk n).trans hn)⟩, fun ⟨n, hn⟩ => ⟨n, by rw [← hn, hmk]⟩⟩
  obtain ⟨k1, K, hK, k2⟩ := exists_tangentChange hJ (A i.1).short (A j.1).short (A i.1).within (A j.1).within hci hcj
    hp hps hp' hps' hγ hM hmap hwd L fun x hx =>
      Eq.mp (congrArg (fun v : (A j.1).D.ParSp 0 => IsInfinitesimalIso _ _ hγ x v) (hLd x).symm) (hinf x hx)
  let t := (A i.1).D.tangentSp hJ (A i.1).short (A i.1).within hci hp hps
  let t' := (A j.1).D.tangentSp hJ (A j.1).short (A j.1).within hcj hp' hps'
  let JF := typeComplexField h0 h1 g c hm A hcov hs i hJ hF
  let JF' := typeComplexField h0 h1 g c hm A hcov hs j hJ hF
  have hJ₁ : ∀ v, JF.J qp.z v = t.JT v := fun v =>
    congrArg (fun p : (A i.1).D.ParSp 0 => (A i.1).D.tangentJ hJ p v) hz₁
  have hJ₂ : ∀ v, JF'.J qp'.z v = t'.JT v := fun v =>
    congrArg (fun p : (A j.1).D.ParSp 0 => (A j.1).D.tangentJ hJ p v) hz₂
  let σ₁ := (A i.1).D.sliceAt hJ hci hp
  let σ₂ := (A j.1).D.sliceAt hJ hcj hp'
  have inj : Injective (σ₁.addPt σ₂ γ) := fun x y h => Subtype.ext
    (σ₂.pt_inj (γ.symm.injective h))
  have inj' : Injective (σ₁.addPt' σ₂ γ) := fun x y h => Subtype.ext
    (σ₁.pt_inj (γ.injective h))
  exact preservesComplexOrientation_of_full (typeModel h0 h1 g c hm A hcov hs).E h₁ h₂ qp qp' hfull hfull' _ hz hz' hL
    (J := JF.J qp.z) (J' := JF'.J qp'.z)
    (fun v => (hJ₁ _).trans ((congrArg t.JT (hJ₁ v)).trans (t.JT_sq v)))
    (fun v => (hJ₂ _).trans ((congrArg t'.JT (hJ₂ v)).trans (t'.JT_sq v))) (ρ := t.cread _) (ρ' := t'.cread _)
    (fun v => (congrArg (t.cread _) (hJ₁ v)).trans (t.cread_JT _ v))
    (fun v => (congrArg (t'.cread _) (hJ₂ v)).trans (t'.cread_JT _ v))
    (fun w => let ⟨v, _, hv⟩ := t.exists_smooth_cread _ inj (fun x => x.2) w; ⟨v, hv⟩)
    (fun w => t'.exists_smooth_cread _ inj' (fun x => x.2) w) hK k2
    fun v hv => (congrArg L (hJ₁ v)).trans ((k1 v hv).trans (hJ₂ _).symm)

end GWMemoir.General
