import GWMemoir.Torus4ZB3
import GWMemoir.Index46FMain

/-!
# The Cauchy–Riemann section over an arbitrary polyfold construction

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.11, 1.12, 4.6
(pp. 8–9, 101), Propositions 4.7, 4.23, 4.25 (pp. 102–121), read through the 2021 book, Definitions
3.1.16, 3.6.4, 16.6.1, 16.6.2 and Theorem 16.6.6.

`GWMemoir.CauchyRiemannFredholm`, `GWMemoir.TorusModelCharts`, `GWMemoir.TorusCR`,
`GWMemoir.Index46FMain` and `GWMemoir.Invariants` state these results over the GCT of a basic
construction with the transition data `gwTransitionData`.  The proofs use only that the polyfold
construction is effective and satisfies (ZHOU).  Here they are stated in this generality: `C` a
GCT, `S` a polyfold construction with `hZ : S.IsZhou`, `hE : S.IsEffective`, `V` a vector bundle
GCT, `Fb` strong bundle uniformizers with Proposition 3.39.  This is the form needed for families
of uniformizers with isotropy, where the transition data have to be chosen (`GWMemoir.G2C4`).

* `g2cDbar`, `G2cCRProps`, `g2cStructure`, `g2cBundle`, `g2cSection`; **`g2cCR_theorem_1_11`**.
* `g2cPiece`, **`g2c_crProps_of_pieces`**, **`g2c_index_of_pieces`**.
* `G2cIndex` (the index of Theorem 4.6), **`g2c_index_of_filler`**; `G2cCompact`;
  **`g2cCR_theorem_1_12`**.
* **`g2c_isContForm_pullback`**: the pull-back of a continuous form under an isomorphism of noded
  surfaces is continuous; `g2c_dbar_zero_iff`, `g2c_isContForm_dbar`: the vanishing and the
  continuity of `∂̄_J` are invariant under isomorphisms of stable maps.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
  Polyfold.SBLocalization Polyfold.StrongBundle
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. The section, its Fredholm property and its solution set -/

section CR

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ} {J : AlmostComplexStructure E Q} {k' : ℕ} {δ' : ℝ}

variable {C : GCT.{1}} {S : C.PolyfoldConstruction} (hZ : S.IsZhou) (hE : S.IsEffective)
  {V : C.VectorBundle} (Fb : V.StrongBundleUniformizerConstruction S) (h339 : Proposition_3_39 Fb)
  {L : StableMapLabel om m k δ C.toGroupoidalCategory}
  (ιV : FibreRepresentation om m k δ L V.toBanachFunctor J k' δ') (hd : DbarInDom ιV)
  (c : (ofProposition_3_39 Fb h339).BundleCoveringFamily)

/-- **The strong polyfold bundle of Theorem 1.10** for a covering family. -/
abbrev g2cBundle : StrongPolyfoldBundle V.proj.orbitMap :=
  bundleOf hZ hE (ofProposition_3_39 Fb h339) c

/-- The structure `((P : W_Ψ̄ → X_Ψ, μ), Γ, γ)` of `g2cBundle` (Definition 16.3.1). -/
abbrev g2cStructure : StrongPolyfoldBundleStructure V.proj.orbitMap :=
  (ofProposition_3_39 Fb h339).bundleModelStructure hZ c
    (GCT.VectorBundle.StrongPolyfoldBundleConstruction.isLRLocal_of_isEffective hZ hE c)

/-- **The model functor `F(x) = (x, ∂̄_J(Γ_Ψ x))`** of the covering family `c` (memoir p. 101). -/
abbrev g2cDbar : ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).Obj →
    ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).W :=
  modelSection (ofProposition_3_39 Fb h339) c.Ψ (ιV.dbar hd)

/-- **Memoir Propositions 4.7, 4.23, 4.25 for the model functor** (pp. 102, 104–118). -/
def G2cCRProps : Prop :=
  Prop_4_7_section ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).B (g2cDbar Fb h339 ιV hd c) ∧
    ∀ x₀ ∈ ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj.smoothSet,
      ChartProps (B := ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).B)
        (g2cDbar Fb h339 ιV hd c) x₀

variable {Fb h339 ιV hd c}

theorem g2cDbar_mem_fredholm (h : G2cCRProps Fb h339 ιV hd c) :
    g2cDbar Fb h339 ιV hd c ∈
      ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).E.fredholmSectionFunctors :=
  ⟨modelSection_mem_sectionFunctors _ _ (ιV.dbar_natural hd) h.1.1,
    (isScFredholmSection_of_chartProps h.1 h.2).1⟩

variable (Fb h339 ιV hd c)

/-- The representative of `∂̄_J` built from the model functor (Definition 16.3.18). -/
abbrev g2cRep (h : G2cCRProps Fb h339 ιV hd c) : SectionRep (g2cBundle hZ hE Fb h339 c) :=
  sectionRepOfFunctor (g2cStructure hZ hE Fb h339 c) rfl _ (g2cDbar_mem_fredholm h).1

/-- **The Cauchy–Riemann section `∂̄_J`** (Definition 16.6.1 from the model functor). -/
def g2cSection (h : G2cCRProps Fb h339 ιV hd c) : FredholmSection (g2cBundle hZ hE Fb h339 c) :=
  fredholmSectionOfFunctor (g2cStructure hZ hE Fb h339 c) rfl _ (g2cDbar_mem_fredholm h)

/-- **Memoir Theorem 1.11 = Theorem 4.6, Fredholm part** (pp. 8, 101–104): with Propositions 4.7,
4.23, 4.25 for the model functor `F`, `∂̄_J` is an sc-Fredholm section represented by `F`, the germs
of `F` are tame, and the solution set is the set of classes of the objects whose label is
`J`-holomorphic. -/
theorem g2cCR_theorem_1_11 (h : G2cCRProps Fb h339 ιV hd c) :
    ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).B.IsScFredholmSectionTame
        (g2cDbar Fb h339 ιV hd c) ∧
      (DbarRegularC L J k' δ' →
        (g2cSection hZ hE Fb h339 ιV hd c h).1.solutionSet =
          (fun x => (g2cStructure hZ hE Fb h339 c).γ ((g2cStructure hZ hE Fb h339 c).A.X.π x)) ''
            {x | (L.obj ((S.modelFunctor
              ((ofProposition_3_39 Fb h339).modelBase c.Ψ)).obj x)).IsHolomorphic J}) := by
  refine ⟨(isScFredholmSection_of_chartProps h.1 h.2).2, fun hreg => ?_⟩
  refine (solutionSet_fredholmSectionOfFunctor (g2cStructure hZ hE Fb h339 c) rfl _
    (g2cDbar_mem_fredholm h)).trans ?_
  congr 1
  ext x
  exact (modelSection_eq_fiberZero_iff _ _ _ x).trans (ιV.dbar_eq_zero_iff hd hreg _)

/-! ## 2. The pieces -/

/-- The piece `F_λ : O_λ → K_λ` of the model functor on the uniformizer `Ψ̄_λ`. -/
abbrev g2cPiece :=
  sectionPiece (p := fun i => (c.Ψ i).1.p) (g2cDbar Fb h339 ιV hd c)
    (isSection_modelSection (ofProposition_3_39 Fb h339) c.Ψ (ιV.dbar hd))

variable {Fb h339 ιV hd c}

theorem g2cDbar_eq_pieces : g2cDbar Fb h339 ιV hd c = sigmaSection (g2cPiece Fb h339 ιV hd c) :=
  eq_sigmaSection_pieces (p := fun i => (c.Ψ i).1.p) (g2cDbar Fb h339 ιV hd c)
    (isSection_modelSection (ofProposition_3_39 Fb h339) c.Ψ (ιV.dbar hd))

/-- **`G2cCRProps` from the strong bundle uniformizers**: Proposition 4.7 and the chart data for
every piece. -/
theorem g2c_crProps_of_pieces
    (h47 : ∀ i, Prop_4_7_section (c.Ψ i).1.B (g2cPiece Fb h339 ιV hd c i))
    (hch : ∀ i, ∀ x ∈ (c.Ψ i).1.base.P.smoothSet,
      ChartProps (B := (c.Ψ i).1.B) (g2cPiece Fb h339 ιV hd c i) x) :
    G2cCRProps Fb h339 ιV hd c := by
  refine ⟨?_, ?_⟩
  · rw [g2cDbar_eq_pieces]
    exact prop_4_7_section_sigmaSection (B := fun i => (c.Ψ i).1.B) _ h47
  · rw [g2cDbar_eq_pieces]
    exact chartProps_sigmaSection_all (B := fun i => (c.Ψ i).1.B) _ hch

/-! ## 3. The index -/

variable {hZ hE}

/-- **The index formula of Memoir Theorem 4.6** (p. 101): the Fredholm index of the representative
of the orientation is `d` at every smooth point. -/
def G2cIndex {h : G2cCRProps Fb h339 ιV hd c}
    (o : OrientationRep (g2cSection hZ hE Fb h339 ιV hd c h)) (d : ℕ) : Prop :=
  ∀ x ∈ o.a.S.A.X.PObj.smoothSet, o.a.S.A.B.IsIndexAt o.a.F x (d : ℤ)

/-- **`G2cIndex` from one filling at each point.** -/
theorem g2c_index_of_filler {h : G2cCRProps Fb h339 ιV hd c}
    {o : OrientationRep (g2cSection hZ hE Fb h339 ιV hd c h)} {d : ℕ}
    (H : ∀ x ∈ o.a.S.A.X.PObj.smoothSet, Index46FFillerIndex o.a.S.A.B o.a.F x d) :
    G2cIndex o d :=
  fun x hx => (index46F_isIndexAt_iff o.hF.2 o.hsec hx (H x hx) d).2 rfl

/-- **Memoir Theorem 4.6 from the filling indices of the pieces** (p. 101), for the orientation on
the model functor. -/
theorem g2c_index_of_pieces {h : G2cCRProps Fb h339 ιV hd c} {d : ℕ}
    (hch : ∀ i, ∀ x ∈ (c.Ψ i).1.base.P.smoothSet,
      Index46FFillerIndex (c.Ψ i).1.B (g2cPiece Fb h339 ιV hd c i) x d)
    (o : OrientationRep (g2cSection hZ hE Fb h339 ιV hd c h))
    (ho : o.a = g2cRep hZ hE Fb h339 ιV hd c h) : G2cIndex o d := by
  refine g2c_index_of_filler ?_
  rw [ho]
  change ∀ x₀ ∈ ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj.smoothSet,
    Index46FFillerIndex ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).B (g2cDbar Fb h339 ιV hd c) x₀ d
  rw [g2cDbar_eq_pieces]
  rintro ⟨i, x⟩ hx
  exact fillerIndex_sigmaSection (B := fun i => (c.Ψ i).1.B) _
    (hch i x ((MPolyfold.mem_smoothSet_sigma_iff (fun i => (c.Ψ i).1.base.P) x).1 hx))

/-! ## 4. The invariants -/

variable (hZ hE Fb h339 ιV hd c) in
/-- **Gromov compactness** (memoir p. 9): the solution set of `∂̄_J` is compact. -/
def G2cCompact (h : G2cCRProps Fb h339 ιV hd c) : Prop :=
  (g2cSection hZ hE Fb h339 ιV hd c h).1.HasCompactSolutionSet

/-- **Memoir Theorem 1.12** (p. 9; 2021 Theorem 16.6.6): with compactness, the orientation on the
model functor with index `m' + 1`, sc-smooth bump functions, no boundary, and an sc-smooth map `ev`:
admissible perturbations of `∂̄_J` exist, and the integral of `ev^*τ` over the perturbed solution
set is the same for any two of them and depends only on the class of the closed form `τ`. -/
theorem g2cCR_theorem_1_12 (h : G2cCRProps Fb h339 ιV hd c)
    (hbump : (g2cBundle hZ hE Fb h339 c).polyfold.AdmitsBumpFunctions)
    (hbd : (g2cBundle hZ hE Fb h339 c).polyfold.boundary = ∅)
    (hcs : G2cCompact hZ hE Fb h339 ιV hd c h)
    {m' : ℕ} (o : OrientationRep (g2cSection hZ hE Fb h339 ιV hd c h))
    (ho : o.a = g2cRep hZ hE Fb h339 ιV hd c h) (hidx : G2cIndex o (m' + 1))
    {W' : Type 1} [TopologicalSpace W'] {d : PolyfoldClass W'}
    (ev : ScMap (g2cBundle hZ hE Fb h339 c).polyfold d) :
    ∃ (n : V.groupoid.OrbitSpace → ℝ) (U' : Set C.toGroupoidStr.OrbitSpace),
      (g2cSection hZ hE Fb h339 ιV hd c h).1.ControlsCompactness n U' ∧
      (∃ P : OrientedPerturbation (g2cSection hZ hE Fb h339 ιV hd c h).1 m',
        P.IsAdmissible n U' ∧
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P) ∧
      ∀ P₀ P₁ : OrientedPerturbation (g2cSection hZ hE Fb h339 ιV hd c h).1 m',
        P₀.IsAdmissible n U' →
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P₀ →
        P₁.IsAdmissible n U' →
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P₁ →
        ∀ τ : ScForm d (m' + 1), ScForm.d τ = 0 → ∀ η : ScForm d m',
          P₀.integral (ScMap.pullback ev (m' + 1) (τ + ScForm.d η)) =
            P₁.integral (ScMap.pullback ev (m' + 1) τ) := by
  have htame : o.a.S.A.B.IsScFredholmSectionTame o.a.F := by
    rw [ho]
    exact (g2cCR_theorem_1_11 hZ hE Fb h339 ιV hd c h).1
  exact invariant_wellDefined hbump hbd hcs ⟨htame, hidx⟩ ev

end CR

/-! ## 5. Isomorphisms and continuous forms -/

section Forms

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **The pull-back of a continuous form is continuous**: `ξ' ∘ Tφ` is continuous along `u' ∘ φ`
if `ξ'` is continuous along the continuous map `u'`. -/
theorem g2c_isContForm_pullback {m : ℕ} {X Y : NodalSurface m} (f : X.Iso Y) {u' : Y.S → Q}
    (hu' : Continuous u') {ξ' : Form E Y} (h : IsContForm u' ξ') :
    IsContForm (u' ∘ f.φ) (f.pullbackForm ξ') := by
  intro z y₀ hy₀
  have hφ : Continuous f.φ := f.φ.continuous
  -- the form in the charts at `φ y₀` and `u' (φ y₀)`
  have hA : ContinuousAt (fun y => formAt u' (f.φ y₀) ξ' (f.φ y)) y₀ := by
    have hn : (extChartAt 𝓘(ℝ, E2) (f.φ y₀)).source ∩
        u' ⁻¹' (extChartAt 𝓘(ℝ, E) (u' (f.φ y₀))).source ∈ 𝓝 (f.φ y₀) :=
      Filter.inter_mem (extChartAt_source_mem_nhds _)
        (hu'.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _))
    exact ((h (f.φ y₀)).continuousAt hn).comp hφ.continuousAt
  -- the coordinate change in `Q`
  have hB : ContinuousAt (fun y => tangentCoordChange 𝓘(ℝ, E) (u' (f.φ y₀)) (u' (f.φ z))
      (u' (f.φ y))) y₀ := by
    have hn : (extChartAt 𝓘(ℝ, E) (u' (f.φ y₀))).source ∩
        (extChartAt 𝓘(ℝ, E) (u' (f.φ z))).source ∈ 𝓝 (u' (f.φ y₀)) :=
      Filter.inter_mem (extChartAt_source_mem_nhds _)
        ((isOpen_extChartAt_source _).mem_nhds hy₀.2)
    exact ((continuousOn_tangentCoordChange (I := 𝓘(ℝ, E)) (u' (f.φ y₀))
      (u' (f.φ z))).continuousAt hn).comp (f := fun y => u' (f.φ y))
        (hu'.comp hφ).continuousAt
  -- the coordinate change in `S`
  have hD : ContinuousAt (fun y => tangentCoordChange 𝓘(ℝ, E2) z y₀ y) y₀ :=
    (continuousOn_tangentCoordChange (I := 𝓘(ℝ, E2)) z y₀).continuousAt
      (Filter.inter_mem ((isOpen_extChartAt_source _).mem_nhds hy₀.1)
        (extChartAt_source_mem_nhds _))
  -- `Tφ` in the charts at `y₀` and `φ y₀`
  have hC : ContinuousAt (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id f.φ
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ) y₀) y₀ :=
    ((f.φ.contMDiff y₀).mfderiv_const (m := 0) (by simp)).continuousAt
  refine ContinuousAt.continuousWithinAt ?_
  refine (hB.clm_comp (hA.clm_comp (hC.clm_comp hD))).congr ?_
  have e1 : ∀ᶠ y in 𝓝 y₀, y ∈ (extChartAt 𝓘(ℝ, E2) y₀).source := extChartAt_source_mem_nhds _
  have e2 : ∀ᶠ y in 𝓝 y₀, y ∈ (extChartAt 𝓘(ℝ, E2) z).source :=
    (isOpen_extChartAt_source _).mem_nhds hy₀.1
  have e3 : ∀ᶠ y in 𝓝 y₀, f.φ y ∈ (extChartAt 𝓘(ℝ, E2) (f.φ y₀)).source :=
    hφ.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _)
  have e4 : ∀ᶠ y in 𝓝 y₀, u' (f.φ y) ∈ (extChartAt 𝓘(ℝ, E) (u' (f.φ y₀))).source :=
    (hu'.comp hφ).continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _)
  have e5 : ∀ᶠ y in 𝓝 y₀, u' (f.φ y) ∈ (extChartAt 𝓘(ℝ, E) (u' (f.φ z))).source :=
    (hu'.comp hφ).continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source _).mem_nhds hy₀.2)
  filter_upwards [e1, e2, e3, e4, e5] with y h1 h2 h3 h4 h5
  have he := inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id f.φ
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ) (x₀ := y₀) (x := y)
    (by simpa only [extChartAt_source, id_eq] using h1) (by simpa only [extChartAt_source] using h3)
  refine (congrArg (fun A : E2 →L[ℝ] E2 =>
    (tangentCoordChange 𝓘(ℝ, E) (u' (f.φ y₀)) (u' (f.φ z)) (u' (f.φ y))).comp
      ((formAt u' (f.φ y₀) ξ' (f.φ y)).comp (A.comp (tangentCoordChange 𝓘(ℝ, E2) z y₀ y))))
    he).trans ?_
  ext v
  change tangentCoordChange 𝓘(ℝ, E) (u' (f.φ y₀)) (u' (f.φ z)) (u' (f.φ y))
    (tangentCoordChange 𝓘(ℝ, E) (u' (f.φ y)) (u' (f.φ y₀)) (u' (f.φ y))
      (ξ' (f.φ y) (tangentCoordChange 𝓘(ℝ, E2) (f.φ y₀) (f.φ y) (f.φ y)
        (tangentCoordChange 𝓘(ℝ, E2) (f.φ y) (f.φ y₀) (f.φ y)
          (f.T y (tangentCoordChange 𝓘(ℝ, E2) y₀ y y
            (tangentCoordChange 𝓘(ℝ, E2) z y₀ y v))))))) =
    tangentCoordChange 𝓘(ℝ, E) (u' (f.φ y)) (u' (f.φ z)) (u' (f.φ y))
      (ξ' (f.φ y) (f.T y (tangentCoordChange 𝓘(ℝ, E2) z y y v)))
  rw [tangentCoordChange_comp ⟨⟨h2, h1⟩, mem_extChartAt_source _⟩,
    tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, h3⟩, mem_extChartAt_source _⟩,
    tangentCoordChange_self (mem_extChartAt_source _),
    tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, h4⟩, h5⟩]

variable {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ} {C : GroupoidalCategory.{1}}
  (L : StableMapLabel om m k δ C) (J : AlmostComplexStructure E Q)

/-- The vanishing of `∂̄_J` is invariant under morphisms. -/
theorem g2c_dbar_zero_iff (φ : C.Mor) {a b : C.Obj} (hs : C.toGroupoidStr.src φ = a)
    (ht : C.toGroupoidStr.tgt φ = b) : (L.obj a).dbar J = 0 ↔ (L.obj b).dbar J = 0 := by
  subst hs ht
  have h := (L.iso φ).isHolomorphic_iff J
  exact ⟨fun h0 => funext (h.1 fun x => congrFun h0 x),
    fun h0 => funext (h.2 fun x => congrFun h0 x)⟩

/-- The continuity of `∂̄_J` is invariant under morphisms. -/
theorem g2c_isContForm_dbar (φ : C.Mor) {a b : C.Obj} (hs : C.toGroupoidStr.src φ = a)
    (ht : C.toGroupoidStr.tgt φ = b) (h : IsContForm (L.obj b).u ((L.obj b).dbar J)) :
    IsContForm (L.obj a).u ((L.obj a).dbar J) := by
  subst hs ht
  have h1 := g2c_isContForm_pullback (L.iso φ).φ (L.obj _).continuous h
  rw [(L.iso φ).pullbackForm_dbar J] at h1
  have e : (L.obj (C.toGroupoidStr.tgt φ)).u ∘ (L.iso φ).φ.φ = (L.obj (C.toGroupoidStr.src φ)).u :=
    funext (L.iso φ).comm
  rwa [e] at h1

end Forms

end GWMemoir
