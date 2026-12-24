import GWMemoir.General.ConstantTransversalChart
import GWMemoir.General.ConstantSolutionsSet

/-!
# The zeros of the Cauchy–Riemann section over the constant maps

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), Theorem 1.12 and
Section 5.11, for the class `0`, genus `0` and three marked points.

* `GoodData.isSmoothPar_of_isEmpty_nodes`: if the surface of `α_q` has no nodes, the gluing parameters are different from `0`;
* `hasKernelFrame_typeModel`: the kernel of the linearization and its orientation at a point which is isomorphic to a point in the chart of
  a family centred at a map on a sphere without nodes;
* `exists_iso_const_of_isZeroAt`, `mem_typeSmoothPart_of_isZeroAt`: the objects of the model at which `∂̄_J` vanishes are constant maps on
  surfaces without nodes;
* **`hasKernelFrame_of_isTypeComplex`**: at every zero `y` the linearization is onto, `d ev_l` maps its kernel isomorphically to `T_qQ`,
  `q = ev_l(y)`, and an orientation which is complex at the maps on surfaces without nodes is carried to the complex orientation of
  `(T_qQ, J(q))`, if the index is `dim Q`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization Polyfold.MPolyfold
open Polyfold.GCT Polyfold.GCT.VectorBundle
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GWMemoir GoodData GoodData.UniformizingDomain LiftedChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] [Nontrivial E]
  {om : SymplecticForm E Q} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

/-- A surface which is isomorphic to a surface without nodes has no nodes. -/
theorem isEmpty_nodes_of_iso {m : ℕ} {X Y : NodalSurface m} (f : X.Iso Y) (h : Y.nodes = ∅) : IsEmpty X.nodes := by
  refine ⟨fun e => ?_⟩
  have h2 : Sym2.map f.φ e.1 ∈ Sym2.map f.φ '' X.nodes := ⟨e.1, e.2, rfl⟩
  rw [f.nodes, h] at h2
  exact h2

/-- If the surface of `α_q` has no nodes, all gluing parameters are different from `0`. -/
theorem GoodData.isSmoothPar_of_isEmpty_nodes {m : ℕ} {α : StableMap om m 3 (δ 0)} {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ}
    {hβ : GWMemoir.Neck.IsCutoff β} {hT : SmallDiskStructure.TorusConstituents α.dom} (q : D.params o hβ) (h : IsEmpty (GoodData.fam hT q).dom.nodes) :
    D.IsSmoothPar q.1 := by
  intro z hz
  obtain ⟨y, rfl⟩ := exists_nodeOf z
  have h0 : gluingConst ((GoodData.gl q).at' y) = 0 := gluingConst_eq_zero_iff.2 hz
  exact h.false (nodeOf ⟨_, (SmallDiskStructure.mem_nodalPts_glueC (GoodData.agreesOn_str q)).2 ⟨y, h0, rfl⟩⟩)


/-! ## 1. The kernel at a constant map, in the model -/

section Frame

variable (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om 3 δ).TransitionData} {hB : (goodUniformizers om 3 δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om 3 δ).OrbitSpace ((basicOf (goodUniformizers om 3 δ) TD).natTop hB))
  {κ : Type} (A : κ → LiftedChart om 3 δ J)
  (hcov : ∀ γ : StableMap om 3 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)
  (i : TypeIndex h0 h1 g c hm A) [IsEmpty (A i.1).α.dom.nodes]

set_option maxHeartbeats 1600000 in -- the model is unfolded several times
/-- **The kernel of the linearization at a zero `y` is `(T_qQ, J(q))` with its complex orientation**, for an orientation of the section
which is preserved by the morphisms and is the complex one at a point `x` which is isomorphic to `y` and lies in the chart of a family
centred at a map on a sphere without nodes, if the map of `x` is constant with value `q` and the index is `dim Q`. -/
theorem hasKernelFrame_typeModel (hJ : IsTame om J)
    {o : ∀ x (hx : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet), Orx (typeDbar h0 h1 g c hm A hcov hs) (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 x hx}
    (hinv : (typeModel h0 h1 g c hm A hcov hs).E.IsOrInvariant (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest) (admitsBump_typeModel h0 h1 g c hm A hcov hs).hasScPlusSectionsThrough o)
    {x y : (typeModel h0 h1 g c hm A hcov hs).Obj} (σ : (typeModel h0 h1 g c hm A hcov hs).Mor) (hsx : (typeModel h0 h1 g c hm A hcov hs).X.src σ = x) (hty : (typeModel h0 h1 g c hm A hcov hs).X.tgt σ = y) (hx : x ∈ (typeModelChart h0 h1 g c hm A hcov hs i).φ.source)
    (hxs : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet) (hys : y ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet) (hx0 : IsZeroAt (typeModel h0 h1 g c hm A hcov hs).P (typeDbar h0 h1 g c hm A hcov hs) x)
    (hg : (A i.1).α.dom.arithGenus = 0) (hS : (typeModelChart h0 h1 g c hm A hcov hs i).φ x ∈ typeOrientedSet h0 h1 g c hm A i hJ) {q : Q}
    (hq : ∀ y, (A i.1).D.mapOf ((typeModelChart h0 h1 g c hm A hcov hs i).φ x) y = q) (hi : (typeModel h0 h1 g c hm A hcov hs).B.IsLinOfIndex (typeDbar h0 h1 g c hm A hcov hs) x (finrank ℝ E))
    (ho : (typeComplexField h0 h1 g c hm A hcov hs i hJ (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2.isScSmooth).IsComplexAt (isChart_typeModelChart h0 h1 g c hm A hcov hs i) hx hxs (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2
      (admitsBump_typeModel h0 h1 g c hm A hcov hs).hasScPlusSectionsThrough hS o) (l : Fin 3) :
    HasKernelFrame (A := (typeModel h0 h1 g c hm A hcov hs)) (f := (typeDbar h0 h1 g c hm A hcov hs)) (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest) o hys (imageVec Homeomorph.ulift.{1} (isScSmoothMap_typeModelEv h0 h1 g c hm A hcov hs l))
      (p1orcRay _ (almostComplex_sq J q)) := by
  obtain ⟨hL, e, he1, he2⟩ := exists_kernelEquiv h0 h1 g c hm A hcov hs hest i hx hxs hx0 hJ hg hS hq hi
  have h2 := tangentOr_typeModelChart h0 h1 g c hm A hcov hs hest i hx hxs hx0 hJ hg hS hq hL ho e he2
  refine HasKernelFrame.of_mor (admitsBump_typeModel h0 h1 g c hm A hcov hs).hasScPlusSectionsThrough hinv σ hsx hty hxs hx0 hL
    (chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i) (isChart_typeModelChart h0 h1 g c hm A hcov hs i) hx hxs) e ?_ h2
  intro α hα hk
  have h3 := imageVec_typeModelEv h0 h1 g c hm A hcov hs i σ hsx hty hx hxs l hα
  exact congrArg Subtype.val ((congrArg e h3).trans (he1 ⟨_, hk⟩ _))

end Frame

/-! ## 2. The zeros in the model, for genus `g = 0` and the class `c = 0` -/

section Zeros

variable (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om 3 δ).TransitionData} {hB : (goodUniformizers om 3 δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om 3 δ).OrbitSpace ((basicOf (goodUniformizers om 3 δ) TD).natTop hB))
  {κ : Type} (A : κ → LiftedChart om 3 δ J)
  (hcov : ∀ γ : StableMap om 3 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A)

/-- The section `∂̄_J` vanishes at the maps which belong to the zeros in the model. -/
theorem stableCR_of_isZeroAt (i : TypeIndex h0 h1 g c hm A) (q : (A i.1).V.Space) (hy : IsZeroAt (typeModel h0 h1 g c hm A hcov hs).P (typeDbar h0 h1 g c hm A hcov hs) (typeModelObj h0 h1 g c hm A hcov hs i q)) :
    stableCR J (fam (A i.1).hT (par q)) = 0 := by
  have key : ∀ x : (typeModel h0 h1 g c hm A hcov hs).Obj, IsZeroAt (typeModel h0 h1 g c hm A hcov hs).P (typeDbar h0 h1 g c hm A hcov hs) x → stableCR J ((typeLabel om 3 δ hm).obj
      ((typeConstruction hm h0 h1 g c).modelObjMap (typeCover h0 h1 g c hm A hcov hs).base.Ψ x)) = 0 := fun x hx => by
    refine (typeCR_eq_zero_iff h0 h1 g c hm A hcov _).1 ?_
    have h := (modelSection_eq_fiberZero_iff _ _ _ x).1 hx
    refine Eq.trans ?_ h
    exact (g2cFibRep_dbar (type_cov hm A hcov) (typeT hm A) (typeConstruction hm h0 h1 g c)
      (typeLU_mem hm A) (type_trans hm A hs) (typeSec hm A) 2 (δ 0) _).symm
  exact key _ hy

/-- **A zero of `∂̄_J` in the model is isomorphic to a constant map on `S²`.** -/
theorem exists_iso_const_of_isZeroAt (hg0 : g = 0) (hc0 : c = 0) (hJ : IsCompatible om J) (i : TypeIndex h0 h1 g c hm A) (q : (A i.1).V.Space)
    (hy : IsZeroAt (typeModel h0 h1 g c hm A hcov hs).P (typeDbar h0 h1 g c hm A hcov hs) (typeModelObj h0 h1 g c hm A hcov hs i q)) :
    ∃ b : Q, Nonempty (StableMap.Iso (fam (A i.1).hT (par q)) (constStableMap om b 3 (δ 0))) := by
  have hi : HasInvariants h0 h1 g c (fam (A i.1).hT (par q)) := i.2 q
  refine exists_iso_constStableMap le_rfl h0 h1.le hJ.isTame
    ((stableCR_eq_zero_iff_isJHolMap hJ le_rfl h0 h1).1 (stableCR_of_isZeroAt h0 h1 g c hm A hcov hs i q hy)) (hi.1.trans hg0) ?_
  rw [hi.2, hc0]; rfl

/-- The map which belongs to a zero is constant. -/
theorem fam_u_eq_typeModelEv_of_isZeroAt (hg0 : g = 0) (hc0 : c = 0) (hJ : IsCompatible om J) (i : TypeIndex h0 h1 g c hm A) (q : (A i.1).V.Space)
    (hy : IsZeroAt (typeModel h0 h1 g c hm A hcov hs).P (typeDbar h0 h1 g c hm A hcov hs) (typeModelObj h0 h1 g c hm A hcov hs i q)) (l : Fin 3) (x : (fam (A i.1).hT (par q)).dom.S) :
    (fam (A i.1).hT (par q)).u x = typeModelEv h0 h1 g c hm A hcov hs (typeModelObj h0 h1 g c hm A hcov hs i q) l := by
  obtain ⟨b, ⟨f⟩⟩ := exists_iso_const_of_isZeroAt h0 h1 g c hm A hcov hs hg0 hc0 hJ i q hy
  have h : ∀ x, (fam (A i.1).hT (par q)).u x = b := fun x => (f.comm x).symm
  exact (h x).trans (h _).symm

/-- The object given by the parameter `q` lies over a surface without nodes if the gluing parameters of `q` are different from `0`. -/
theorem typeModelObj_mem_typeSmoothPart (i : TypeIndex h0 h1 g c hm A) {q : (A i.1).V.Space} (h : q ∈ (A i.1).V.smoothPart) :
    typeModelObj h0 h1 g c hm A hcov hs i q ∈ typeSmoothPart h0 h1 g c hm A hcov hs := h

/-- The surface of a zero has no nodes. -/
theorem mem_smoothPart_of_isZeroAt (hg0 : g = 0) (hc0 : c = 0) (hJ : IsCompatible om J) (i : TypeIndex h0 h1 g c hm A) (q : (A i.1).V.Space)
    (hy : IsZeroAt (typeModel h0 h1 g c hm A hcov hs).P (typeDbar h0 h1 g c hm A hcov hs) (typeModelObj h0 h1 g c hm A hcov hs i q)) : q ∈ (A i.1).V.smoothPart := by
  obtain ⟨b, ⟨f⟩⟩ := exists_iso_const_of_isZeroAt h0 h1 g c hm A hcov hs hg0 hc0 hJ i q hy
  have h : IsEmpty (fam (A i.1).hT (par q)).dom.nodes := isEmpty_nodes_of_iso f.φ rfl
  exact GoodData.isSmoothPar_of_isEmpty_nodes (hT := (A i.1).hT) (par q) h

/-- **The zeros lie over surfaces without nodes.** -/
theorem mem_typeSmoothPart_of_isZeroAt (hg0 : g = 0) (hc0 : c = 0) (hJ : IsCompatible om J) {y : (typeModel h0 h1 g c hm A hcov hs).Obj} (hy : IsZeroAt (typeModel h0 h1 g c hm A hcov hs).P (typeDbar h0 h1 g c hm A hcov hs) y) :
    y ∈ typeSmoothPart h0 h1 g c hm A hcov hs := by
  obtain ⟨i, q, rfl⟩ : ∃ i q, y = typeModelObj h0 h1 g c hm A hcov hs i q := ⟨y.1.down, y.2, rfl⟩
  exact typeModelObj_mem_typeSmoothPart h0 h1 g c hm A hcov hs i (mem_smoothPart_of_isZeroAt h0 h1 g c hm A hcov hs hg0 hc0 hJ i q hy)

/-- **The kernel of the linearization at a zero `y` is `(T_qQ, J(q))`, `q = ev_l(y)`, with its complex orientation**, for an orientation `o`
of the section which is preserved by the morphisms and complex at the maps on surfaces without nodes, if the index is `dim Q`. -/
theorem hasKernelFrame_of_isTypeComplex (hg0 : g = 0) (hc0 : c = 0) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hJ : IsCompatible om J)
    (hA : CoversSmoothPart hJ.isTame A) (hidx : ∀ x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet, (typeModel h0 h1 g c hm A hcov hs).B.IsIndexAt (typeDbar h0 h1 g c hm A hcov hs) x (finrank ℝ E))
    {o : ∀ x (hx : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet), Orx (typeDbar h0 h1 g c hm A hcov hs) (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 x hx}
    (hinv : (typeModel h0 h1 g c hm A hcov hs).E.IsOrInvariant (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest) (admitsBump_typeModel h0 h1 g c hm A hcov hs).hasScPlusSectionsThrough o) (hc : IsTypeComplex h0 h1 g c hm A hcov hs hJ.isTame hest o)
    {y : (typeModel h0 h1 g c hm A hcov hs).Obj} (hys : y ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet) (hy : IsZeroAt (typeModel h0 h1 g c hm A hcov hs).P (typeDbar h0 h1 g c hm A hcov hs) y) (l : Fin 3) :
    HasKernelFrame (A := (typeModel h0 h1 g c hm A hcov hs)) (f := (typeDbar h0 h1 g c hm A hcov hs)) (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest) o hys (imageVec Homeomorph.ulift.{1} (isScSmoothMap_typeModelEv h0 h1 g c hm A hcov hs l))
      (p1orcRay _ (almostComplex_sq J (typeModelEv h0 h1 g c hm A hcov hs y l))) := by
  obtain ⟨i, hn, hcx, x, σ, hsx, hty, hx, hS⟩ := exists_mor_of_coversSmoothPart h0 h1 g c hm A hcov hs hJ.isTame hA
    (mem_typeSmoothPart_of_isZeroAt h0 h1 g c hm A hcov hs hg0 hc0 hJ hy) hys
  have hx0 : IsZeroAt (typeModel h0 h1 g c hm A hcov hs).P (typeDbar h0 h1 g c hm A hcov hs) x :=
    isZeroAt_of_mor (A := (typeModel h0 h1 g c hm A hcov hs)) (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest) ((typeModel h0 h1 g c hm A hcov hs).X.inv σ) (((typeModel h0 h1 g c hm A hcov hs).X.src_inv σ).trans hty) (((typeModel h0 h1 g c hm A hcov hs).X.tgt_inv σ).trans hsx) hy
  have hxs : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet := (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2.mem_smoothSet_of_isZeroAt hx0
  have hev : typeModelEv h0 h1 g c hm A hcov hs x l = typeModelEv h0 h1 g c hm A hcov hs y l :=
    (congrArg (fun z => typeModelEv h0 h1 g c hm A hcov hs z l) hsx.symm).trans
      ((congrFun (typeModelEv_mor h0 h1 g c hm A hcov hs σ) l).trans (congrArg (fun z => typeModelEv h0 h1 g c hm A hcov hs z l) hty))
  obtain ⟨p, hp⟩ := exists_of_mem_source_typeModelChart h0 h1 g c hm A hcov hs hx
  have hq : ∀ z, (A i.1).D.mapOf ((typeModelChart h0 h1 g c hm A hcov hs i).φ x) z = typeModelEv h0 h1 g c hm A hcov hs y l := fun z => by
    subst hp
    rw [typeModelChart_apply h0 h1 g c hm A hcov hs i p]
    exact GoodData.mapOf_eq_of_forall (A i.1).hT (q := par p)
      (fun w => (fam_u_eq_typeModelEv_of_isZeroAt h0 h1 g c hm A hcov hs hg0 hc0 hJ i p hx0 l w).trans hev) z
  have hg : (A i.1).α.dom.arithGenus = 0 := ((hasInvariants_of_family (A i.1).hT (par p)).1 (i.2 p)).1.trans hg0
  exact hasKernelFrame_typeModel h0 h1 g c hm A hcov hs hest i hJ.isTame hinv σ hsx hty hx hxs hys hx0 hg hS hq
    ((hidx x hxs).isLinOfIndex_of_isZeroAt (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 hx0) (hc ⟨i, hn, hcx⟩ x hx hxs hS) l

end Zeros

end GWMemoir.General
