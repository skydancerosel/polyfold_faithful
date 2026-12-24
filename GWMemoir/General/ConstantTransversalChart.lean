import GWMemoir.General.ConstantTransversalKernel
import GWMemoir.General.ConstantTransversalOrientation
import GWMemoir.General.JFamilyEvaluation
import GWMemoir.General.ConstantIntegralProduct
import GWMemoir.Torus4ZL4
import GWMemoir.General.RenumberingEvaluation

/-!
# The linearization at the constant maps, in the charts of the covering

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), Theorems 1.8, 1.11 and 1.12
and Section 5.11.  Let `x` be a zero of `∂̄_J` in the chart of a family centred at a map on a sphere with three marked points and without
nodes, such that the map of `x` is the constant map with value `q`, and suppose that the index at `x` is `dim Q`.

* `imageVec_of_ex`: the tangent map of a map which is `exp_u ∘ T` in a chart, `T` linear;
* `exists_mor_morPt`, `isOpen_morPt`: the chart at the target of a morphism;
* `mem_linKer_typeModelChart`: the kernel of the linearization, read in the chart;
* **`exists_kernelEquiv`**: the linearization is onto, and `ζ ↦ T exp(ζ(y))` maps its kernel isomorphically to `T_qQ`, for every point `y` of
  the surface; the isomorphism carries `J_x` to `J(q)`;
* **`tangentOr_typeModelChart`**: if the orientation of the section is the complex one at `x`, the orientation of the kernel is the complex
  orientation of `(T_qQ, J(q))`;
* `isScSmoothMap_typeModelEv`, `typeModelEv_mor`, **`imageVec_typeModelEv`**: the tangent map of `ev_l` in the charts at the targets of the
  morphisms which start in the chart of the family.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization Polyfold.MPolyfold
open Polyfold.GCT Polyfold.GCT.VectorBundle
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

universe u

open GWMemoir GoodData GoodData.UniformizingDomain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

/-! ## 1. The tangent map in a chart -/

/-- **The derivative of `exp_u ∘ T`**, `T` bounded and linear, read in the chart of `Q` at the value. -/
theorem hasFDerivAt_extChart_ex (L : LocalAddition E Q) {u : Q} {w : E} (hw : (⟨u, w⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ L.O) :
    HasFDerivAt (fun w' : E => extChartAt 𝓘(ℝ, E) (L.ex ⟨u, w⟩) (L.ex ⟨u, w'⟩)) (L.dex u w) w := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w' : E => L.ex ⟨u, w'⟩) w := by
    have h2 := (L.smooth.contMDiffAt (L.isOpen.mem_nhds hw)).comp w (contMDiff_fibreIncl u w)
    exact h2.mdifferentiableAt (by simp)
  have h3 := h1.hasMFDerivAt.2
  rw [ModelWithCorners.range_eq_univ] at h3
  have h4 : HasFDerivWithinAt (fun w' : E => extChartAt 𝓘(ℝ, E) (L.ex ⟨u, w⟩) (L.ex ⟨u, w'⟩)) (L.dex u w) univ w := h3
  exact hasFDerivWithinAt_univ.1 h4

section Tangent

variable [CompactSpace Q] {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {f : X → ULift.{1} Q}
  (hf : P.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, E) Q Homeomorph.ulift.{1}) f)

/-- **The tangent map of a map which is `exp_u ∘ T` in a chart**: `Tf(α) = T exp_u(T φ(y)) (T a)`, `a` the chart vector of `α`. -/
theorem imageVec_of_ex {φ : MChart X} (hφ : P.IsChart φ) (hO : IsOpen φ.model.O) (hrel : IsRelOpenInQuadrant φ.model.E φ.model.C φ.model.O)
    {α : P.TangentSpace} {y : X} (hα : P.levelVal 1 (P.tangentProj α) = y) (hy : y ∈ φ.source) (L : LocalAddition E Q) (u : Q)
    (T : φ.model.E 0 →L[ℝ] E) (hT : (⟨u, T (φ y)⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ L.O)
    (hloc : ∀ v ∈ φ.model.O, f (φ.symm v) = ULift.up (L.ex ⟨u, T v⟩)) :
    imageVec Homeomorph.ulift.{1} hf α = L.dex u (T (φ y)) (T (chartVec hφ α)) := by
  have hfy : f y = ULift.up (L.ex ⟨u, T (φ y)⟩) := by
    have h := hloc _ (φ.mapsTo_model _ hy)
    rwa [φ.symm_apply_apply hy] at h
  have hchart := isChart_manifoldChart (I := 𝓘(ℝ, E)) Homeomorph.ulift.{1}
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (Homeomorph.ulift.{1} (f y)))
  have hD : HasFDerivAt ((manifoldChart 𝓘(ℝ, E) Homeomorph.ulift.{1} (chartAt E (Homeomorph.ulift.{1} (f y)))) ∘ f ∘ φ.symm)
      ((L.dex u (T (φ y))).comp T) (φ y) := by
    have h1 := (hasFDerivAt_extChart_ex L hT).comp (φ y) T.hasFDerivAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds (φ.mapsTo_model _ hy)] with v hv
    change (chartAt E (f y).down).extend 𝓘(ℝ, E) (f (φ.symm v)).down = _
    rw [hloc v hv, hfy]; rfl
  exact (imageVec_eq Homeomorph.ulift.{1} hf hα).trans
    (t4zl_tangentChartMap_of_hasFDerivAt hf hφ hO hrel hchart hα hy (mem_chart_source E _) hD)

end Tangent

/-! ## 2. The chart at the target of a morphism -/

section Mor

variable {A : SEP.{u}} (σ : A.Mor) {z y : A.Obj} (hz : A.X.src σ = z) (hy : A.X.tgt σ = y) (p : ChartPoint A.B z)

/-- The model of the chart at the target is open if that of the chart at the source is. -/
theorem isOpen_morPt (hO : IsOpen p.c.φ.model.O) : IsOpen (morPt σ hz hy p).c.φ.model.O := by
  obtain ⟨W, hW, h⟩ := p.c.φ.exists_isOpen_image_eq (s := (A.X.sheetAt σ).srcSet ∩ (p.c.φ.source ∩ (A.X.sheetAt σ).srcSet))
    (fun _ h => h.2.1) ((EpStrongBundle.isOpen_srcSet σ).inter (p.c.φ.isOpen_source.inter (EpStrongBundle.isOpen_srcSet σ)))
  exact (h ▸ hO.inter hW : IsOpen (p.c.φ '' ((A.X.sheetAt σ).srcSet ∩ (p.c.φ.source ∩ (A.X.sheetAt σ).srcSet))))

lemma morPt_model_subset : (morPt σ hz hy p).c.φ.model.O ⊆ p.c.φ.model.O := by
  rintro _ ⟨w, hw, rfl⟩
  exact p.c.φ.mapsTo_model _ hw.2.1

/-- **The points of the chart at the target** are the targets of morphisms which start at the points with the same coordinates of the chart at the
source. -/
theorem exists_mor_morPt {v : p.c.φ.model.E 0} (hv : v ∈ (morPt σ hz hy p).c.φ.model.O) :
    ∃ τ : A.Mor, A.X.src τ ∈ p.c.φ.source ∧ p.c.φ (A.X.src τ) = v ∧ A.X.tgt τ = (morPt σ hz hy p).c.φ.symm v := by
  obtain ⟨w, hw, rfl⟩ := hv
  have h1 : A.X.src ((A.X.sheetAt σ).srcInv w) = w := (A.X.sheetAt σ).isScDiffeoOn_src.right_inv w hw.1
  refine ⟨(A.X.sheetAt σ).srcInv w, h1.symm ▸ hw.2.1, congrArg p.c.φ h1, ?_⟩
  exact congrArg (fun w => A.X.tgt ((A.X.sheetAt σ).srcInv w)) (p.c.φ.symm_apply_apply hw.2.1).symm

lemma morPt_apply : (morPt σ hz hy p).c.φ y = p.c.φ z := congrArg p.c.φ (A.E.morIso_ϕ_eq hz hy)

end Mor

section Chart

variable (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om 3 δ).TransitionData}
  {hB : (goodUniformizers om 3 δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om 3 δ).OrbitSpace
    ((basicOf (goodUniformizers om 3 δ) TD).natTop hB))
  {κ : Type} (A : κ → LiftedChart om 3 δ J)
  (hcov : ∀ γ : StableMap om 3 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A) [Nontrivial E] (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)
  (i : TypeIndex h0 h1 g c hm A) [hN : IsEmpty (A i.1).α.dom.nodes]


variable {x : (typeModel h0 h1 g c hm A hcov hs).Obj} (hx : x ∈ (typeModelChart h0 h1 g c hm A hcov hs i).φ.source)
  (hxs : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet) (hx0 : IsZeroAt (typeModel h0 h1 g c hm A hcov hs).P (typeDbar h0 h1 g c hm A hcov hs) x)

include hest hx0 in
/-- The kernel of the linearization, read in the chart, is the kernel of the derivative of the filled section. -/
theorem mem_linKer_typeModelChart (v : (A i.1).D.ParSp 0) : v ∈ (typeModelChart h0 h1 g c hm A hcov hs i).linKer (typeDbar h0 h1 g c hm A hcov hs) (p1okZ (typeModelChart h0 h1 g c hm A hcov hs i) hx hxs) ↔
    scDeriv (A i.1).D.fillDom (fill (A i.1).hβ (A i.1).short) (p1okZ (typeModelChart h0 h1 g c hm A hcov hs i) hx hxs) v = 0 := by
  have hc := isChart_typeModelChart h0 h1 g c hm A hcov hs i
  have hfull := p1olFull_typeModelChart h0 h1 g c hm A hcov hs i
  have hsc := scDeriv_typeModelChart h0 h1 g c hm A hcov hs i (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2.isScSmooth (chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i) hc hx hxs).mem_U
  refine Iff.trans ?_ (iff_of_eq (congrArg (fun T : (A i.1).D.ParSp 0 →L[ℝ] (A i.1).D.Fu J 0 => T v = 0) hsc))
  have h := (chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i) hc hx hxs).map_ker_linZero (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 hx0
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := h.ge hv
    exact congrArg Subtype.val hw
  · intro hv
    exact h.le ⟨⟨v, p1ol_full_pT (chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i) hc hx hxs) hfull v⟩, Subtype.ext hv, rfl⟩

variable (hJ : IsTame om J) (hg : (A i.1).α.dom.arithGenus = 0) (hS : (typeModelChart h0 h1 g c hm A hcov hs i).φ x ∈ typeOrientedSet h0 h1 g c hm A i hJ)
  {q : Q} (hq : ∀ y, (A i.1).D.mapOf ((typeModelChart h0 h1 g c hm A hcov hs i).φ x) y = q) (hi : (typeModel h0 h1 g c hm A hcov hs).B.IsLinOfIndex (typeDbar h0 h1 g c hm A hcov hs) x (finrank ℝ E))

include hest hx0 hJ hg hS hq hi in
set_option maxHeartbeats 1600000 in -- the model is unfolded several times
/-- **The linearization at a constant map is onto, and `T exp` maps its kernel isomorphically to `(T_qQ, J(q))`**, in the chart. -/
theorem exists_kernelEquiv : (typeModel h0 h1 g c hm A hcov hs).B.IsLinSurjAt (typeDbar h0 h1 g c hm A hcov hs) x ∧
    ∃ e : E ≃ₗ[ℝ] (typeModelChart h0 h1 g c hm A hcov hs i).linKer (typeDbar h0 h1 g c hm A hcov hs) (p1okZ (typeModelChart h0 h1 g c hm A hcov hs i) hx hxs),
      (∀ (v : (typeModelChart h0 h1 g c hm A hcov hs i).linKer (typeDbar h0 h1 g c hm A hcov hs) (p1okZ (typeModelChart h0 h1 g c hm A hcov hs i) hx hxs)) (y : (A i.1).α.dom.S), e ((A i.1).D.valOf ((typeModelChart h0 h1 g c hm A hcov hs i).φ x) v.1 y) = v) ∧
      ∀ w, (e (J.J q w)).1 = (A i.1).D.tangentJ hJ ((typeModelChart h0 h1 g c hm A hcov hs i).φ x) (e w).1 := by
  have hc := isChart_typeModelChart h0 h1 g c hm A hcov hs i
  have hfull := p1olFull_typeModelChart h0 h1 g c hm A hcov hs i
  have hzx : (A i.1).D.ParSp.toBase 1 (p1okZ (typeModelChart h0 h1 g c hm A hcov hs i) hx hxs) = (typeModelChart h0 h1 g c hm A hcov hs i).φ x := p1okZ_spec (typeModelChart h0 h1 g c hm A hcov hs i) hx hxs
  have hS' : (A i.1).D.ParSp.toBase 1 (p1okZ (typeModelChart h0 h1 g c hm A hcov hs i) hx hxs) ∈ (A i.1).D.orientedSet hJ := hzx ▸ hS.2
  have hsm : (A i.1).D.ParSp.toBase 1 (p1okZ (typeModelChart h0 h1 g c hm A hcov hs i) hx hxs) ∈ (A i.1).D.ParSp.smooth := by
    rw [hzx]; exact (MPolyfold.mem_smoothSet_iff (typeModelChart h0 h1 g c hm A hcov hs i).isChart hx).1 hxs
  have hq' : ∀ y, (A i.1).D.mapOf ((A i.1).D.ParSp.toBase 1 (p1okZ (typeModelChart h0 h1 g c hm A hcov hs i) hx hxs)) y = q := fun y => by rw [hzx]; exact hq y
  have hmem := mem_linKer_typeModelChart h0 h1 g c hm A hcov hs hest i hx hxs hx0
  -- the values of a vector of the kernel
  have hval : ∀ v ∈ (typeModelChart h0 h1 g c hm A hcov hs i).linKer (typeDbar h0 h1 g c hm A hcov hs) (p1okZ (typeModelChart h0 h1 g c hm A hcov hs i) hx hxs), ∀ y y', (A i.1).D.valOf ((typeModelChart h0 h1 g c hm A hcov hs i).φ x) v y = (A i.1).D.valOf ((typeModelChart h0 h1 g c hm A hcov hs i).φ x) v y' :=
    fun v hv y y' => by
      have h := (A i.1).D.valOf_eq_of_ker hJ (A i.1).hβ (A i.1).short (A i.1).within hg hS' hsm hq' ((hmem v).1 hv) y y'
      rwa [hzx] at h
  have hinj : ∀ v ∈ (typeModelChart h0 h1 g c hm A hcov hs i).linKer (typeDbar h0 h1 g c hm A hcov hs) (p1okZ (typeModelChart h0 h1 g c hm A hcov hs i) hx hxs), ∀ y, (A i.1).D.valOf ((typeModelChart h0 h1 g c hm A hcov hs i).φ x) v y = 0 → v = 0 := fun v hv y h => by
    refine (A i.1).D.eq_zero_of_valOf hJ (A i.1).short (A i.1).within hg hS' hsm hq' fun y' => ?_
    rw [hzx]; exact (hval v hv y' y).trans h
  let p := chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i) hc hx hxs
  let y₀ : (A i.1).α.dom.S := (A i.1).α.dom.marked 0
  let e₀ : ↥p.T →ₗ[ℝ] E := (LinearMap.proj y₀ ∘ₗ (A i.1).D.valOf ((typeModelChart h0 h1 g c hm A hcov hs i).φ x)) ∘ₗ p.T.subtype
  have hker : ∀ v : ↥p.T, p.linZero (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 hx0 v = 0 → v.1 ∈ (typeModelChart h0 h1 g c hm A hcov hs i).linKer (typeDbar h0 h1 g c hm A hcov hs) (p1okZ (typeModelChart h0 h1 g c hm A hcov hs i) hx hxs) := fun v hv =>
    (p.map_ker_linZero (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 hx0).le ⟨v, hv, rfl⟩
  obtain ⟨hFr, hind⟩ := hi (typeModelChart h0 h1 g c hm A hcov hs i) hc hx p.z p.toBase_z p.mem_U (p.linZero (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 hx0) fun v => rfl
  obtain ⟨h2, h3⟩ := surjective_and_bijective_of_index (E := E) (T := (p.linZero (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 hx0 : ↥p.T →ₗ[ℝ] ↥p.K))
    (Polyfold.IsFredholm.hasFiniteIndex hFr) hind e₀ fun v hv hv' => Subtype.ext (hinj v.1 (hker v hv) y₀ hv')
  refine ⟨isLinSurjAt_of_linZero p (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 hx0 h2, ?_⟩
  let k : LinearMap.ker (p.linZero (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 hx0 : ↥p.T →ₗ[ℝ] ↥p.K) ≃ₗ[ℝ] (typeModelChart h0 h1 g c hm A hcov hs i).linKer (typeDbar h0 h1 g c hm A hcov hs) (p1okZ (typeModelChart h0 h1 g c hm A hcov hs i) hx hxs) :=
    kerEquivOfMap (p.linZero (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 hx0) p.T.subtypeL Subtype.val_injective (p.map_ker_linZero (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 hx0)
  let e₁ := LinearEquiv.ofBijective (e₀.domRestrict (LinearMap.ker (p.linZero (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 hx0 : ↥p.T →ₗ[ℝ] ↥p.K))) h3
  let e : E ≃ₗ[ℝ] (typeModelChart h0 h1 g c hm A hcov hs i).linKer (typeDbar h0 h1 g c hm A hcov hs) (p1okZ (typeModelChart h0 h1 g c hm A hcov hs i) hx hxs) := e₁.symm.trans k
  have he : ∀ w, (A i.1).D.valOf ((typeModelChart h0 h1 g c hm A hcov hs i).φ x) (e w).1 y₀ = w := fun w => e₁.apply_symm_apply w
  have he' : ∀ (v : (typeModelChart h0 h1 g c hm A hcov hs i).linKer (typeDbar h0 h1 g c hm A hcov hs) (p1okZ (typeModelChart h0 h1 g c hm A hcov hs i) hx hxs)) (y : (A i.1).α.dom.S), e ((A i.1).D.valOf ((typeModelChart h0 h1 g c hm A hcov hs i).φ x) v.1 y) = v := fun v y => by
    have h4 : (A i.1).D.valOf ((typeModelChart h0 h1 g c hm A hcov hs i).φ x) v.1 y = e.symm v :=
      (hval v.1 v.2 y y₀).trans ((congrArg (fun v => (A i.1).D.valOf ((typeModelChart h0 h1 g c hm A hcov hs i).φ x) (Subtype.val v) y₀) (e.apply_symm_apply v)).symm.trans (he _))
    exact (congrArg e h4).trans (e.apply_symm_apply v)
  refine ⟨e, he', fun w => ?_⟩
  have h5 : (A i.1).D.tangentJ hJ ((typeModelChart h0 h1 g c hm A hcov hs i).φ x) (e w).1 ∈ (typeModelChart h0 h1 g c hm A hcov hs i).linKer (typeDbar h0 h1 g c hm A hcov hs) (p1okZ (typeModelChart h0 h1 g c hm A hcov hs i) hx hxs) := by
    refine (hmem _).2 ?_
    have h6 := (A i.1).D.scDeriv_tangentJ hJ (A i.1).hβ (A i.1).short (A i.1).within hg hS' hsm hq' (e w).1
    rw [(hmem _).1 (e w).2, map_zero, hzx] at h6
    exact h6
  have h7 := (A i.1).D.valOf_tangentJ hJ (A i.1).short (A i.1).within hg hS' hsm hq' (e w).1 y₀
  rw [hzx, he] at h7
  exact congrArg Subtype.val ((congrArg e h7.symm).trans (he' ⟨_, h5⟩ y₀))

include hx0 hJ hg hS hq in
set_option maxHeartbeats 1600000 in -- the model is unfolded several times
/-- **The orientation of the kernel at a constant map**, for an orientation of the section which is complex at `x`: it is the complex
orientation of `(T_qQ, J(q))`. -/
theorem tangentOr_typeModelChart (hL : (typeModel h0 h1 g c hm A hcov hs).B.IsLinSurjAt (typeDbar h0 h1 g c hm A hcov hs) x)
    {o : ∀ x (hx : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet), Orx (typeDbar h0 h1 g c hm A hcov hs) (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 x hx}
    (ho : (typeComplexField h0 h1 g c hm A hcov hs i hJ (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2.isScSmooth).IsComplexAt (isChart_typeModelChart h0 h1 g c hm A hcov hs i) hx hxs (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2
      (admitsBump_typeModel h0 h1 g c hm A hcov hs).hasScPlusSectionsThrough hS o)
    (e : E ≃ₗ[ℝ] (typeModelChart h0 h1 g c hm A hcov hs i).linKer (typeDbar h0 h1 g c hm A hcov hs) (p1okZ (typeModelChart h0 h1 g c hm A hcov hs i) hx hxs))
    (he : ∀ w, (e (J.J q w)).1 = (A i.1).D.tangentJ hJ ((typeModelChart h0 h1 g c hm A hcov hs i).φ x) (e w).1) :
    (chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i) (isChart_typeModelChart h0 h1 g c hm A hcov hs i) hx hxs).tangentOr (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 hx0 hL
        (toChartOr (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 hxs (typeModelChart h0 h1 g c hm A hcov hs i) (isChart_typeModelChart h0 h1 g c hm A hcov hs i) hx (o x hxs)) =
      Module.Ray.map (maxPowEquiv e) (p1orcRay _ (almostComplex_sq J q)) := by
  have hzx : (A i.1).D.ParSp.toBase 1 (p1okZ (typeModelChart h0 h1 g c hm A hcov hs i) hx hxs) = (typeModelChart h0 h1 g c hm A hcov hs i).φ x := p1okZ_spec (typeModelChart h0 h1 g c hm A hcov hs i) hx hxs
  have hS' : (A i.1).D.ParSp.toBase 1 (p1okZ (typeModelChart h0 h1 g c hm A hcov hs i) hx hxs) ∈ (A i.1).D.orientedSet hJ := hzx ▸ hS.2
  have hsm : (A i.1).D.ParSp.toBase 1 (p1okZ (typeModelChart h0 h1 g c hm A hcov hs i) hx hxs) ∈ (A i.1).D.ParSp.smooth := by
    rw [hzx]; exact (MPolyfold.mem_smoothSet_iff (typeModelChart h0 h1 g c hm A hcov hs i).isChart hx).1 hxs
  have hq' : ∀ y, (A i.1).D.mapOf ((A i.1).D.ParSp.toBase 1 (p1okZ (typeModelChart h0 h1 g c hm A hcov hs i) hx hxs)) y = q := fun y => by rw [hzx]; exact hq y
  have hsc := scDeriv_typeModelChart h0 h1 g c hm A hcov hs i (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2.isScSmooth (chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i) (isChart_typeModelChart h0 h1 g c hm A hcov hs i) hx hxs).mem_U
  refine ComplexField.tangentOr_eq (typeComplexField h0 h1 g c hm A hcov hs i hJ (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2.isScSmooth) (isChart_typeModelChart h0 h1 g c hm A hcov hs i) hx hxs hS (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2
    (admitsBump_typeModel h0 h1 g c hm A hcov hs).hasScPlusSectionsThrough ho hx0 hL (fun v => ?_) (almostComplex_sq J q) e fun w => ?_
  · refine (congrArg (fun T : (A i.1).D.ParSp 0 →L[ℝ] (A i.1).D.Fu J 0 =>
      T ((A i.1).D.tangentJ hJ ((A i.1).D.ParSp.toBase 1 (p1okZ (typeModelChart h0 h1 g c hm A hcov hs i) hx hxs)) v)) hsc).trans ?_
    refine ((A i.1).D.scDeriv_tangentJ hJ (A i.1).hβ (A i.1).short (A i.1).within hg hS' hsm hq' v).trans ?_
    exact (congrArg (fun T : (A i.1).D.ParSp 0 →L[ℝ] (A i.1).D.Fu J 0 =>
      (A i.1).D.centre.jForm ((A i.1).D.isMatched_JJ J) 0 (T v)) hsc).symm
  · exact (he w).trans (congrArg (fun a => (A i.1).D.tangentJ hJ a (e w).1) hzx.symm)

omit hN in
variable [CompactSpace Q] in
/-- **The evaluation `ev_l` on the objects of the model is sc-smooth.** -/
theorem isScSmoothMap_typeModelEv (l : Fin 3) : (typeModel h0 h1 g c hm A hcov hs).X.PObj.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, E) Q Homeomorph.ulift.{1})
    fun x => ULift.up (typeModelEv h0 h1 g c hm A hcov hs x l) :=
  have h : (typeModel h0 h1 g c hm A hcov hs).X.PObj.IsScSmoothMap (powMPolyfold E Q 3) fun x => ULift.up (typeModelEv h0 h1 g c hm A hcov hs x) :=
    (MPolyfold.isScSmoothMap_sigma_iff _).2 fun j => type_unif (h0 := h0) (h1 := h1) (g := g) (c := c) (TD := TD) (hB := hB) hm
      (p := fun Ψ => Ψ.P.IsScSmoothMap (powMPolyfold E Q 3) fun x => ULift.up (evObj (stableMapsLabel om 3 δ) (Ψ.obj x)))
      (fun V => GoodData.isScSmoothMap_ev V) ((typeCover h0 h1 g c hm A hcov hs).base.Ψ j)
  isScSmoothMap_componentObj (I := 𝓘(ℝ, E)) Homeomorph.ulift.{1} Homeomorph.ulift.{1} h l

/-- `ev` is constant along the morphisms. -/
theorem typeModelEv_mor [CompactSpace Q] (φ : (typeModel h0 h1 g c hm A hcov hs).Mor) : typeModelEv h0 h1 g c hm A hcov hs ((typeModel h0 h1 g c hm A hcov hs).X.src φ) = typeModelEv h0 h1 g c hm A hcov hs ((typeModel h0 h1 g c hm A hcov hs).X.tgt φ) :=
  ((congrArg (evObj (typeLabel om 3 δ hm)) (((typeConstruction hm h0 h1 g c).modelFunctor (typeCover h0 h1 g c hm A hcov hs).base.Ψ).src_mor φ).symm).trans
    (evObj_src_eq_tgt (typeLabel om 3 δ hm) _)).trans
      (congrArg (evObj (typeLabel om 3 δ hm)) (((typeConstruction hm h0 h1 g c).modelFunctor (typeCover h0 h1 g c hm A hcov hs).base.Ψ).tgt_mor φ))

set_option maxHeartbeats 1600000 in -- the model is unfolded several times
/-- **The tangent map of `ev_l`** in the chart at the target of a morphism, which starts at a point `x` of the chart of the covering:
`T ev_l(α) = T exp(ζ(z_l))` for the chart vector `(a, v, ζ)` of `α`. -/
theorem imageVec_typeModelEv [CompactSpace Q] (σ : (typeModel h0 h1 g c hm A hcov hs).Mor) {x y : (typeModel h0 h1 g c hm A hcov hs).Obj} (hsx : (typeModel h0 h1 g c hm A hcov hs).X.src σ = x) (hty : (typeModel h0 h1 g c hm A hcov hs).X.tgt σ = y)
    (hx : x ∈ (typeModelChart h0 h1 g c hm A hcov hs i).φ.source) (hxs : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet) (l : Fin 3) {α : (typeModel h0 h1 g c hm A hcov hs).X.PObj.TangentSpace}
    (hα : (typeModel h0 h1 g c hm A hcov hs).X.PObj.levelVal 1 ((typeModel h0 h1 g c hm A hcov hs).X.PObj.tangentProj α) = y) :
    imageVec Homeomorph.ulift.{1} (isScSmoothMap_typeModelEv h0 h1 g c hm A hcov hs l) α =
      (A i.1).D.valOf ((typeModelChart h0 h1 g c hm A hcov hs i).φ x) (chartVec (morPt σ hsx hty (chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i) (isChart_typeModelChart h0 h1 g c hm A hcov hs i) hx hxs)).c.isChart α)
        ((A i.1).α.dom.marked l) := by
  have hU : (typeModelChart h0 h1 g c hm A hcov hs i).φ.model.O = (typeModelChart h0 h1 g c hm A hcov hs i).U := p1ol_full_O (p1olFull_typeModelChart h0 h1 g c hm A hcov hs i)
  have hO : IsOpen (typeModelChart h0 h1 g c hm A hcov hs i).φ.model.O := by
    rw [hU, typeModelChart_U h0 h1 g c hm A hcov hs i]; exact (A i.1).V.isOpen_dom
  have hO' := isOpen_morPt σ hsx hty (chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i) (isChart_typeModelChart h0 h1 g c hm A hcov hs i) hx hxs) hO
  have hrel : IsRelOpenInQuadrant (typeModelChart h0 h1 g c hm A hcov hs i).φ.model.E (typeModelChart h0 h1 g c hm A hcov hs i).φ.model.C
      (morPt σ hsx hty (chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i) (isChart_typeModelChart h0 h1 g c hm A hcov hs i) hx hxs)).c.φ.model.O := by
    refine ⟨(typeModelChart h0 h1 g c hm A hcov hs i).relOpen.isPartialQuadrant, _, hO', (inter_eq_left.2 fun v hv => ?_).symm⟩
    obtain ⟨O, -, hOC⟩ := (typeModelChart h0 h1 g c hm A hcov hs i).relOpen.relOpen
    have h := hOC.le (hU.le (morPt_model_subset σ hsx hty _ hv))
    exact h.2
  let T : (A i.1).D.ParSp 0 →L[ℝ] E := (ContinuousLinearMap.proj l).comp (A i.1).D.markedCLM
  have hval : ∀ w ∈ (typeModelChart h0 h1 g c hm A hcov hs i).φ.source, typeModelEv h0 h1 g c hm A hcov hs w l = (A i.1).D.L.ex ⟨(A i.1).α.u ((A i.1).α.dom.marked l), T ((typeModelChart h0 h1 g c hm A hcov hs i).φ w)⟩ ∧
      (⟨(A i.1).α.u ((A i.1).α.dom.marked l), T ((typeModelChart h0 h1 g c hm A hcov hs i).φ w)⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ (A i.1).D.L.O := fun w hw => by
    obtain ⟨q, rfl⟩ := exists_of_mem_source_typeModelChart h0 h1 g c hm A hcov hs hw
    have h := typeModelChart_apply h0 h1 g c hm A hcov hs i q
    rw [h]
    exact ⟨(typeModelEv_typeModelObj h0 h1 g c A hcov i q l).trans ((A i.1).D.fam_u_marked (A i.1).hT (par q) l),
      markedCLM_mem (par q) l⟩
  have hφy : (morPt σ hsx hty (chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i) (isChart_typeModelChart h0 h1 g c hm A hcov hs i) hx hxs)).c.φ y = (typeModelChart h0 h1 g c hm A hcov hs i).φ x := morPt_apply σ hsx hty _
  have h := imageVec_of_ex (isScSmoothMap_typeModelEv h0 h1 g c hm A hcov hs l)
    (morPt σ hsx hty (chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i) (isChart_typeModelChart h0 h1 g c hm A hcov hs i) hx hxs)).c.isChart hO' hrel hα
    (morPt σ hsx hty (chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i) (isChart_typeModelChart h0 h1 g c hm A hcov hs i) hx hxs)).mem_source (A i.1).D.L ((A i.1).α.u ((A i.1).α.dom.marked l)) T
    (by rw [hφy]; exact (hval x hx).2) fun v hv => by
      obtain ⟨τ, h2, h3, h4⟩ := exists_mor_morPt σ hsx hty _ hv
      rw [← h4]
      refine congrArg ULift.up ((congrFun (typeModelEv_mor h0 h1 g c hm A hcov hs τ) l).symm.trans ((hval _ h2).1.trans ?_))
      exact congrArg (fun v => (A i.1).D.L.ex ⟨(A i.1).α.u ((A i.1).α.dom.marked l), T v⟩) h3
  rw [hφy] at h
  exact h

end Chart

end GWMemoir.General
