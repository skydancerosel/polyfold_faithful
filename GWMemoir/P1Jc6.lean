import GWMemoir.P1Jc5
import GWMemoir.P1Fin11

/-!
# The polyfold of `Z̄_{0,3}(ℙ¹, [ℙ¹])` for an almost complex structure `J` on `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.10, 1.11 (p. 8) and
1.12 (p. 9), for `Q = S²` with the area form `ω = omS2` and an almost complex structure `J` tamed
by `ω` (`P1jcTame`).

`ψ : (S², jStd) → (S², J)` is a biholomorphic map (`P1jcUnif`, which exists for every `J`).  For a
model `M : P1fbModel` of `W → Z` the objects `α` of `Z` are read as the maps `ψ ∘ α`:

* `P1fbModel.jcLabel`: the labelling `α ↦ ψ ∘ α` of the category of `Z` by stable maps to `(S², ω)`;
* `P1fbModel.jcFibRep`, `P1fbModel.jc_crProps`, **`P1fbModel.dbarJ`**: the section `∂̄_J` of `W → Z`
  made from the forms `∂̄_J (ψ ∘ α)` along `ψ ∘ α`, as `P1fbModel.dbar` from the forms `∂̄_{jStd} α`;
  `P1fbModel.jc_zero_iff`: its zeros are the `J`-holomorphic maps `ψ ∘ α`;
* **`P1fbModel.dbarJ_eq`**: since `∂̄_J (ψ ∘ α) = dψ ∘ ∂̄_{jStd} α`, it is the section `M.dbar`;
* **`P1fbModel.evJ`**, **`P1fbModel.evJ_toFun`**: the evaluation, `[α] ↦ (u(z₁), u(z₂), u(z₃))` for
  `u = ψ ∘ α`; it is `ψ³ ∘ ev`;
* **`P1fbModel.jc_solutions`**: every `J`-holomorphic stable map of genus `0` with three marked
  points and class `[ℙ¹]` is isomorphic to `ψ ∘ α` for an object `α` of `Z`.

Further: `p1jc_isContForm_of` (continuity of a form `ξ` along `u` from that of `dψ ∘ ξ`),
`p1jcScMap` (a smooth map between manifolds as an sc-smooth map of polyfolds), `p1jc_comp_toFun`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

/-! ## 1. Continuous forms along `u` and along `ψ ∘ u` -/

section Cont

variable {m : ℕ} {X : NodalSurface m}

/-- The derivative of a diffeomorphism read in the charts at `q₀` and `f(q₀)` is continuous at
`q₀`. -/
lemma p1jc_D_continuousAt (f : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (q₀ : S2) :
    ContinuousAt (fun q => (tangentCoordChange 𝓘(ℝ, E2) (f q) (f q₀) (f q)).comp
      ((p1jcD f q).comp (tangentCoordChange 𝓘(ℝ, E2) q₀ q q))) q₀ := by
  have h := ((f.contMDiff q₀).mfderiv_const (m := 0) (by simp)).continuousAt
  refine h.congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) q₀,
    f.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) (f q₀))] with q h1 h2
  exact inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id f
    (fun q => (p1jcD f q : E2 →L[ℝ] E2)) (by simpa using h1) (by simpa using h2)

/-- The change of centre in the chart reading of a form:
`formAt u z ξ = (Dg⁻¹ read at u(w), u(z)) ∘ formAt (g ∘ u) w (dg ∘ ξ) ∘ (chart change)`. -/
theorem p1jc_isContForm_of (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    (hinv : ∀ q v, p1jcD g.symm (g q) (p1jcD g q v) = v)
    {u : X.S → S2} (hu : Continuous u) {ξ : Form E2 X}
    (h : IsContForm (fun y => g (u y)) (fun y => (p1jcD g (u y)).comp (ξ y))) :
    IsContForm u ξ := by
  intro z w hw
  refine ContinuousAt.continuousWithinAt ?_
  set u' : X.S → S2 := fun y => g (u y) with hu'
  have hu'c : Continuous u' := g.contMDiff.continuous.comp hu
  set S : Set X.S := (extChartAt 𝓘(ℝ, E2) w).source ∩ u' ⁻¹' (extChartAt 𝓘(ℝ, E2) (u' w)).source
  have hS : S ∈ 𝓝 w := inter_mem (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) w)
    (hu'c.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) (u' w)))
  have h1 : ContinuousAt (formAt u' w fun y => (p1jcD g (u y)).comp (ξ y)) w :=
    (h w).continuousAt hS
  -- the coordinate change on the domain
  have h2 : ContinuousAt (fun y => (tangentCoordChange 𝓘(ℝ, E2) z w y : E2 →L[ℝ] E2)) w :=
    (continuousOn_tangentCoordChange (I := 𝓘(ℝ, E2)) z w).continuousAt
      (inter_mem ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) z).mem_nhds hw.1)
        (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) w))
  have h3 : ContinuousAt (fun y => (tangentCoordChange 𝓘(ℝ, E2) (u w) (u z) (u y) :
      E2 →L[ℝ] E2)) w := by
    refine ContinuousAt.comp (f := u) (g := fun q => tangentCoordChange 𝓘(ℝ, E2) (u w) (u z) q)
      ?_ hu.continuousAt
    exact (continuousOn_tangentCoordChange (I := 𝓘(ℝ, E2)) (u w) (u z)).continuousAt
      (inter_mem (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) (u w))
        ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (u z)).mem_nhds hw.2))
  -- the derivative of `g⁻¹`
  have h4 : ContinuousAt (fun y => (tangentCoordChange 𝓘(ℝ, E2) (g.symm (u' y)) (g.symm (u' w))
      (g.symm (u' y))).comp ((p1jcD g.symm (u' y)).comp
        (tangentCoordChange 𝓘(ℝ, E2) (u' w) (u' y) (u' y)))) w :=
    (p1jc_D_continuousAt g.symm (u' w)).comp_of_eq hu'c.continuousAt rfl
  have h5 := h3.clm_comp ((h4.clm_comp h1).clm_comp h2)
  refine h5.congr ?_
  have hN1 : (extChartAt 𝓘(ℝ, E2) z).source ∈ 𝓝 w :=
    (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) z).mem_nhds hw.1
  have hN2 : u ⁻¹' (extChartAt 𝓘(ℝ, E2) (u w)).source ∈ 𝓝 w :=
    hu.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) (u w))
  have hN3 : u ⁻¹' (extChartAt 𝓘(ℝ, E2) (u z)).source ∈ 𝓝 w :=
    hu.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (u z)).mem_nhds hw.2)
  filter_upwards [hS, hN1, hN2, hN3] with y hyS hy1 hy2 hy3
  have hgs : g.symm (u' y) = u y := g.symm_apply_apply _
  have hgw : g.symm (u' w) = u w := g.symm_apply_apply _
  rw [hgs, hgw]
  ext1 v
  simp only [ContinuousLinearMap.comp_apply, formAt]
  have a1 : tangentCoordChange 𝓘(ℝ, E2) w y y (tangentCoordChange 𝓘(ℝ, E2) z w y v) =
      tangentCoordChange 𝓘(ℝ, E2) z y y v :=
    tangentCoordChange_comp (w := z) (x := w) (y := y)
      ⟨⟨hy1, hyS.1⟩, mem_extChartAt_source _⟩
  rw [a1]
  set b := ξ y (tangentCoordChange 𝓘(ℝ, E2) z y y v)
  have a2 : tangentCoordChange 𝓘(ℝ, E2) (u' w) (u' y) (u' y)
      (tangentCoordChange 𝓘(ℝ, E2) (u' y) (u' w) (u' y) (p1jcD g (u y) b)) = p1jcD g (u y) b := by
    rw [tangentCoordChange_comp (w := u' y) (x := u' w) (y := u' y)
      ⟨⟨mem_extChartAt_source _, hyS.2⟩, mem_extChartAt_source _⟩,
      tangentCoordChange_self (mem_extChartAt_source _)]
  have a3 : p1jcD g.symm (u' y) (p1jcD g (u y) b) = b :=
    hinv (u y) b
  have a4 : tangentCoordChange 𝓘(ℝ, E2) (u w) (u z) (u y)
      (tangentCoordChange 𝓘(ℝ, E2) (u y) (u w) (u y) b) =
        tangentCoordChange 𝓘(ℝ, E2) (u y) (u z) (u y) b :=
    tangentCoordChange_comp (w := u y) (x := u w) (y := u z)
      ⟨⟨mem_extChartAt_source _, hy2⟩, hy3⟩
  rw [a2]
  exact (congrArg (fun x => tangentCoordChange 𝓘(ℝ, E2) (u w) (u z) (u y)
    (tangentCoordChange 𝓘(ℝ, E2) (u y) (u w) (u y) x)) a3).trans a4

end Cont

/-! ## 2. The section depends on the values `∂̄_J` in the fibres only -/

section Congr

open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {m k : ℕ} {δ : ℝ} {k' : ℕ} {δ' : ℝ}
variable {C : GroupoidalCategory.{1}} {U : C.UniformizerConstruction} {CS : CSPred U}
  {h310 : U.HasClassUniformizers} {H : Theorem_3_13 U CS} {hCS : CSClosed U CS}
  {hPF : PointFinite U}
  {h322 : Theorem_3_22 U (gwTransitionData H hCS hPF)}
  {h16 : Theorem_1_6_sc U (gwTransitionData H hCS hPF) h310}
  (hTF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y)
  (hLF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, IsLocallyFaithful Ψ)
  {V : (gwGCT h310 H hCS hPF h322 h16).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (gwPolyfoldConstruction h310 H hCS hPF h322 h16)}
  {h339 : Proposition_3_39 Fb}
  {c : (ofProposition_3_39 Fb h339).BundleCoveringFamily}
  {L L' : StableMapLabel omS2 m k δ C} {J J' : AlmostComplexStructure E2 S2}
  {ι : FibreRepresentation omS2 m k δ L V.toBanachFunctor J k' δ'} {hd : DbarInDom ι}
  {ι' : FibreRepresentation omS2 m k δ L' V.toBanachFunctor J' k' δ'} {hd' : DbarInDom ι'}

/-- Two labels and two almost complex structures for which `ι(∂̄_J L(a)) = ι'(∂̄_{J'} L'(a))` in
every fibre give the same section of `W → Z`. -/
theorem p1jc_dbarSection_congr (h : CRProps Fb h339 ι hd c) (h' : CRProps Fb h339 ι' hd' c)
    (e : ∀ a, ι.dbar hd a = ι'.dbar hd' a) :
    dbarSection hTF hLF Fb h339 ι hd c h = dbarSection hTF hLF Fb h339 ι' hd' c h' := by
  have e1 : dbarFunctor Fb h339 ι hd c = dbarFunctor Fb h339 ι' hd' c :=
    congrArg (modelSection (ofProposition_3_39 Fb h339) c.Ψ) (funext e)
  unfold dbarSection
  congr 1

end Congr

/-! ## 3. Smooth maps between manifolds as maps of polyfolds -/

section Maps

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Type 1} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ M)
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F' H'} [I'.Boundaryless]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {X' : Type 1} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] (h' : X' ≃ₜ M')

/-- **A `C^∞` map between manifolds as an sc-smooth map of polyfolds** (Definition 16.1.8). -/
def p1jcScMap {g : X → X'} (hg : ContMDiff I I' ∞ (h' ∘ g ∘ h.symm)) :
    ScMap (manifoldClass I M h) (manifoldClass I' M' h') :=
  toTrivialScMap (manifoldStructure I M h) (manifoldMPolyfold I' M' h')
    (f := g) (p1ev_isScSmoothMap_of_contMDiff h h' hg) (fun _ => rfl) (F := g) (fun _ => rfl) rfl

@[simp] theorem p1jc_scMap_toFun {g : X → X'} (hg : ContMDiff I I' ∞ (h' ∘ g ∘ h.symm)) :
    (p1jcScMap h h' hg).toFun = g := toFun_toTrivialScMap _ _ _ _ _ _

end Maps

/-- **The underlying map of a composition** (Definition 16.1.10). -/
theorem p1jc_comp_toFun {Z W V : Type 1} [TopologicalSpace Z] [TopologicalSpace W]
    [TopologicalSpace V] {c : PolyfoldClass Z} {d : PolyfoldClass W} {e : PolyfoldClass V}
    (hd : d.IsEffective) (F : ScMap c d) (G : ScMap d e) :
    (ScMap.comp hd F G).toFun = G.toFun ∘ F.toFun := by
  obtain ⟨p, hp⟩ := Quotient.exists_rep c
  obtain ⟨q, hq⟩ := Quotient.exists_rep d
  obtain ⟨r, hr⟩ := Quotient.exists_rep e
  obtain ⟨a, rfl⟩ := F.exists_rep p hp q hq
  obtain ⟨b, rfl⟩ := G.exists_rep q hq r hr
  rw [ScMap.comp_mk]
  rfl

/-- **The product map `g³ : (S²)³ → (S²)³`**, `(w₁, w₂, w₃) ↦ (g(w₁), g(w₂), g(w₃))`. -/
def p1jcCube (g : S2 → S2) (w : Fin 3 → S2) : Fin 3 → S2 := fun i => g (w i)

/-- The projections `(S²)³ → S²` are smooth. -/
theorem p1jc_contMDiff_proj (i : Fin 3) :
    ContMDiff (powModel E2 3) 𝓘(ℝ, E2) ∞ fun w : Fin 3 → S2 => w i := by
  intro w
  rw [contMDiffAt_iff]
  refine ⟨(continuous_apply i).continuousAt, ?_⟩
  have h1 : ContDiffWithinAt ℝ ∞ (fun y : Fin 3 → E2 => y i) (range (powModel E2 3))
      (extChartAt (powModel E2 3) w w) := (contDiff_apply ℝ E2 i).contDiffWithinAt
  have ht : (extChartAt (powModel E2 3) w).target ∈ 𝓝[range (powModel E2 3)]
      (extChartAt (powModel E2 3) w w) := extChartAt_target_mem_nhdsWithin w
  have h2 : ∀ y ∈ (extChartAt (powModel E2 3) w).target,
      (extChartAt 𝓘(ℝ, E2) (w i) ∘ (fun w : Fin 3 → S2 => w i) ∘
        (extChartAt (powModel E2 3) w).symm) y = y i := fun y hy =>
    congrFun ((extChartAt (powModel E2 3) w).right_inv hy) i
  exact h1.congr_of_eventuallyEq (Filter.mem_of_superset ht h2)
    (h2 _ (mem_extChartAt_target w))

theorem p1jc_cube_smooth {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) :
    ContMDiff (powModel E2 3) (powModel E2 3) ∞ (p1jcCube g) :=
  p1ev_contMDiff_pi fun i => hg.comp (p1jc_contMDiff_proj i)

/-- `g³` as an sc-smooth map of the polyfold `(S²)³`. -/
def p1jcCubeSc {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) :
    ScMap (powClass E2 S2 3) (powClass E2 S2 3) :=
  p1jcScMap Homeomorph.ulift Homeomorph.ulift
    (g := fun w => ULift.up (p1jcCube g w.down)) (p1jc_cube_smooth hg)

/-- **The composition `ψ³ ∘ f`** of an sc-smooth map `f : Z → (S²)³` with `ψ³`. -/
def p1jcEv {Z : Type 1} [TopologicalSpace Z] {c : PolyfoldClass Z}
    (f : ScMap c (powClass E2 S2 3)) {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) :
    ScMap c (powClass E2 S2 3) :=
  ScMap.comp (manifoldClass_isEffective _) f (p1jcCubeSc U.smooth)

theorem p1jc_ev_toFun {Z : Type 1} [TopologicalSpace Z] {c : PolyfoldClass Z}
    (f : ScMap c (powClass E2 S2 3)) {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) :
    (p1jcEv f U).toFun = fun z => ULift.up (p1jcCube U.ψ (f.toFun z).down) := by
  unfold p1jcEv
  rw [p1jc_comp_toFun]
  rfl

/-! ## 4. The bundle, the section and the evaluation for `J` on a model -/

namespace P1fbModel

open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable (M : P1fbModel) {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) (hJ : P1jcTame J)

/-- The weight of the model satisfies `0 < d ≤ 2π`. -/
lemma jc_d_pos : 0 < M.F.D.d := M.F.D.CT.hδ0

lemma jc_d_le : M.F.D.d ≤ 2 * Real.pi := (M.F.D.CT.hδ 0).le

/-- **The objects for `J`**: the stable map `ψ ∘ α` to `S²`, for an object `α` of `Z`
(`ψ : (S², jStd) → (S², J)` biholomorphic). -/
def jcObj (a : (p1g2Cat M.F.D).Obj) : StableMap omS2 3 3 M.F.D.d :=
  U.push hJ le_rfl M.jc_d_pos M.jc_d_le a.1

/-- **The labelling of `Z` by the maps `ψ ∘ α`**, with the isomorphisms of the `α`. -/
def jcLabel : StableMapLabel omS2 3 3 M.F.D.d (p1g2Cat M.F.D) where
  obj a := M.jcObj U hJ a
  iso φ := U.isoEquiv hJ le_rfl M.jc_d_pos M.jc_d_le _ _ ((p1gbLabel M.F.D).iso φ)

@[simp] lemma jcLabel_u (a : (p1g2Cat M.F.D).Obj) (y : a.1.dom.S) :
    ((M.jcLabel U hJ).obj a).u y = U.ψ (a.1.u y) := rfl

/-- `∂̄_J (ψ ∘ α) = dψ ∘ ∂̄_{jStd} α`. -/
lemma jc_dbar (α : StableMap omS2 3 3 M.F.D.d) :
    (U.push hJ le_rfl M.jc_d_pos M.jc_d_le α).dbar J =
      fun y => (p1jcD U.ψ (α.u y)).comp (α.dbar jStd y) :=
  funext fun y => U.dbar α.u y

lemma jc_dbar_eq_zero (α : StableMap omS2 3 3 M.F.D.d) :
    (U.push hJ le_rfl M.jc_d_pos M.jc_d_le α).dbar J = 0 ↔ α.dbar jStd = 0 := by
  rw [funext_iff, funext_iff]
  exact forall_congr' fun y => U.dbar_eq_zero_iff α.u y

lemma jc_isContForm (α : StableMap omS2 3 3 M.F.D.d)
    (h : IsContForm (U.push hJ le_rfl M.jc_d_pos M.jc_d_le α).u
      ((U.push hJ le_rfl M.jc_d_pos M.jc_d_le α).dbar J)) :
    IsContForm α.u (α.dbar jStd) := by
  rw [M.jc_dbar U hJ α] at h
  exact p1jc_isContForm_of U.ψ U.D_symm α.continuous h

/-- **The fibre representation for `J`**: `∂̄_J (ψ ∘ α)` as an element of the fibre `W_α`. -/
def jcFibRep : FibreRepresentation omS2 3 3 M.F.D.d (M.jcLabel U hJ)
    (mbV (p1gb_hcov M.F.D M.tr.trans M.tr.h322) M.T (p1gb_hG M.F.D M.tr.trans M.tr.h322)
      (p1g2SZ M.F.D M.tr.trans M.tr.h322) (p1gb_memS M.F.D M.tr.trans M.tr.h322)
      M.spec.1).toBanachFunctor J 2 M.F.D.d :=
  mbFibRep (p1gb_hcov M.F.D M.tr.trans M.tr.h322) M.T (p1gb_hG M.F.D M.tr.trans M.tr.h322)
    (p1gb_memS M.F.D M.tr.trans M.tr.h322) M.spec.1 (M.jcLabel U hJ) (p1gbAllG M.tr.nodal)
    M.spec.2
    (fun i x h => (p1gbAll_chartCR M.tr.nodal).hz0 i x ((M.jc_dbar_eq_zero U hJ _).1 h))
    (fun i x h hc => (M.jc_dbar_eq_zero U hJ _).2
      ((p1gbAll_chartCR M.tr.nodal).hz1 i x h (M.jc_isContForm U hJ _ hc))) 2 M.F.D.d

theorem jcFibRep_dbarInDom : DbarInDom (M.jcFibRep U hJ) :=
  mbFibRep_dbarInDom _ _ _ _ _ _ _ _ _ _ _ _

/-- **`∂̄_J` is given in the charts by sc-Fredholm sections** (memoir Propositions 4.7, 4.23,
4.25). -/
theorem jc_crProps : CRProps (p1ordT.p1gbFb M.F.D M.tr.trans M.tr.h322 M.T M.spec)
    (p1ordT.p1gb_proposition_3_39 M.F.D M.tr.trans M.tr.h322 M.T M.spec) (M.jcFibRep U hJ)
    (M.jcFibRep_dbarInDom U hJ)
    (p1ordT.p1gbCover M.F.D M.tr.trans M.tr.h322 M.T M.spec) :=
  mb_crProps _ _ _ _ _ _ _ _ _ _ _ _ (p1gbAll_chartCR M.tr.nodal).h47
    (p1gbAll_chartCR M.tr.nodal).hch

/-- **The Cauchy–Riemann section `∂̄_J` of `W → Z` for `J`** (memoir Theorem 1.11): on the object
`α` it is the vector of `W_α` of the form `∂̄_J (ψ ∘ α)` along `ψ ∘ α`. -/
def dbarJ : FredholmSection M.bundle :=
  dbarSection (p1g2TF M.F.D) (p1g2LF M.F.D) _ _ (M.jcFibRep U hJ) (M.jcFibRep_dbarInDom U hJ) _
    (M.jc_crProps U hJ)

lemma jcFibRep_val (a) : (M.jcFibRep U hJ).dbar (M.jcFibRep_dbarInDom U hJ) a =
    mbDbar (p1gb_hcov M.F.D M.tr.trans M.tr.h322) (p1gbAllG M.tr.nodal) a := by
  unfold jcFibRep mbFibRep
  exact lineFibreRepW_dbar _ _ _ _ _ _ _ _ _ _

/-- In the fibre over `α`, the vector of `∂̄_J (ψ ∘ α)` is the vector of `∂̄_{jStd} α`. -/
theorem jcFibRep_dbar (a) : M.fibRep.dbar (p1ordT.p1gbFibRep_dbarInDom M.F.D M.tr.trans M.tr.h322
      M.T M.spec (p1gbAll_chartCR M.tr.nodal) 2 M.F.D.d) a =
    (M.jcFibRep U hJ).dbar (M.jcFibRep_dbarInDom U hJ) a :=
  (lineFibreRepW_dbar _ _ _ _ _ _ _ _ _ _).trans (M.jcFibRep_val U hJ a).symm

/-- **`∂̄_J` for the maps `ψ ∘ α` and `∂̄_{jStd}` for the maps `α` are the same section of
`W → Z`.** -/
theorem dbarJ_eq : M.dbarJ U hJ = M.dbar :=
  (p1jc_dbarSection_congr (p1g2TF M.F.D) (p1g2LF M.F.D) M.crProps (M.jc_crProps U hJ)
    (M.jcFibRep_dbar U hJ)).symm

/-- **The evaluation for `J`**: `ev = (ev₁, ev₂, ev₃) : Z → (S²)³` at the marked points of the maps
`ψ ∘ α` (`evJ_toFun`), the composition of the evaluation of `Z` with `ψ³`. -/
def evJ : ScMap M.Z (powClass E2 S2 3) :=
  p1jcEv M.ev U

/-- **`ev` takes the class of `α` to `(u(z₁), u(z₂), u(z₃))`, `u = ψ ∘ α`.** -/
theorem evJ_toFun : (M.evJ U).toFun = evOrbit (M.jcLabel U hJ) := by
  unfold evJ
  rw [p1jc_ev_toFun, M.ev_toFun]
  funext z
  induction z using Quotient.inductionOn with | h a => rfl

/-- **`Z` contains every solution for `J`**: a `J`-holomorphic stable map of arithmetic genus `0`
with three marked points and class `[ℙ¹]` is isomorphic to `ψ ∘ α` for an object `α` of `Z`. -/
theorem jc_solutions (β : StableMap omS2 3 3 M.F.D.d) (hβ : P1jcSol J β) :
    ∃ a : (p1g2Cat M.F.D).Obj, Nonempty (β.Iso ((M.jcLabel U hJ).obj a)) := by
  have h3 : (3 : ℕ) ≤ 3 := le_rfl
  have h1 := U.push_pull hJ h3 M.jc_d_pos M.jc_d_le β
  have h2 : P1soSol (U.pull hJ h3 M.jc_d_pos M.jc_d_le β) :=
    (U.sol_iff hJ h3 M.jc_d_pos M.jc_d_le _).1 (by rw [h1]; exact hβ)
  obtain ⟨a, ⟨f⟩⟩ := p1fc_model_solutions M _ h2
  have g := U.isoEquiv hJ h3 M.jc_d_pos M.jc_d_le _ _ f
  rw [h1] at g
  exact ⟨a, ⟨g⟩⟩

/-- **The vector of `∂̄_J (ψ ∘ α)`** in the fibre `W_α`. -/
def jcVal (a : (p1g2Cat M.F.D).Obj) :
    mbFibre (p1gb_hcov M.F.D M.tr.trans M.tr.h322) (D := p1gbAllB M.tr.nodal) a :=
  (M.jcFibRep U hJ).dbar (M.jcFibRep_dbarInDom U hJ) a

/-- **The zeros of `∂̄_J`**: the vector of `∂̄_J (ψ ∘ α)` vanishes exactly when `ψ ∘ α` is
`J`-holomorphic (for the objects with continuous `∂̄_J`). -/
theorem jc_zero_iff (a : (p1g2Cat M.F.D).Obj)
    (hc : IsContForm ((M.jcLabel U hJ).obj a).u (((M.jcLabel U hJ).obj a).dbar J)) :
    M.jcVal U hJ a = 0 ↔ ((M.jcLabel U hJ).obj a).IsHolomorphic J := by
  unfold jcVal
  rw [M.jcFibRep_val U hJ a]
  constructor
  · intro h x
    have h0 := mbDbar_zero1 (p1gb_hcov M.F.D M.tr.trans M.tr.h322) (p1gbLabel M.F.D)
      (p1gbAllG M.tr.nodal) (p1gbAll_chartCR M.tr.nodal).hz1 a h (M.jc_isContForm U hJ _ hc)
    exact congrFun ((M.jc_dbar_eq_zero U hJ _).2 h0) x
  · intro h
    exact mbDbar_zero0 (p1gb_hcov M.F.D M.tr.trans M.tr.h322) (p1gbLabel M.F.D)
      (p1gbAllG M.tr.nodal) (p1gbAll_chartCR M.tr.nodal).hz0 a
      ((M.jc_dbar_eq_zero U hJ _).1 (funext h))

end P1fbModel

end GWMemoir
