import GWMemoir.Index46GChart
import GWMemoir.Index46FMain

/-!
# The fibres of the Gromov–Witten model over a finite-dimensional base

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, Theorem 4.6 (p. 101) and
Proposition 4.23 (1), read on the model strong bundle `W_Ψ̄ → X_Ψ` of a covering family of strong
bundle uniformizers (`GWMemoir.CRProps`, `GWMemoir.dbarSection`).  When the base `X_Ψ` is
finite-dimensional (`Index46GFinBase`), the Fredholm property of the fillings forces the fibres
`V(Γ_Ψ x)` of the vector bundle GCT to be finite-dimensional:

* at a zero of `∂̄_J`, from `CRProps` alone (`index46G_gw_fiber_finite_of_zero`);
* at every smooth point, from an orientation `o` on the representative built from the model
  functor, which carries sc⁺-sections through the points (`index46G_gw_fiber_finite`).

The base is finite-dimensional when every uniformizer of the construction has a
finite-dimensional base (`index46GFinBase_gw`).  In both cases the fibre of the model at `x`
is identified with `V(Γ_Ψ x)` by the fibre map of `Γ̄` (`bundleModelFiber`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace GWMemoir

open Polyfold StrongBundle StrongRetr

section GW

open Polyfold.StrongPolyfoldBundle GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ} {J : AlmostComplexStructure E Q} {k' : ℕ} {δ' : ℝ}

variable {C : GroupoidalCategory.{1}} {U : C.UniformizerConstruction} {CS : CSPred U}
  {h310 : U.HasClassUniformizers} {H : Theorem_3_13 U CS} {hCS : CSClosed U CS}
  {hPF : PointFinite U}
  {h322 : Theorem_3_22 U (gwTransitionData H hCS hPF)}
  {h16 : Theorem_1_6_sc U (gwTransitionData H hCS hPF) h310}
  {hTF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y}
  {hLF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, IsLocallyFaithful Ψ}
  {V : (gwGCT h310 H hCS hPF h322 h16).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (gwPolyfoldConstruction h310 H hCS hPF h322 h16)}
  {h339 : Proposition_3_39 Fb} {L : StableMapLabel om m k δ C}
  {ιV : FibreRepresentation om m k δ L V.toBanachFunctor J k' δ'} {hd : DbarInDom ιV}
  {c : (ofProposition_3_39 Fb h339).BundleCoveringFamily}

/-- **The base of the model is finite-dimensional when every uniformizer of `U` has a
finite-dimensional base** (`X_Ψ = ⊔_λ O_λ`, `index46GFinBase_sigma`). -/
theorem index46GFinBase_gw (hU : ∀ α, ∀ Ψ ∈ U.F α, Index46GFinBase Ψ.P) :
    Index46GFinBase ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj := by
  refine index46GFinBase_sigma fun i => ?_
  obtain ⟨α, hα⟩ := ((ofProposition_3_39 Fb h339).modelBase c.Ψ i).2
  exact hU α _ hα

/-- The fibre of the model at `x` is finite-dimensional iff `V(Γ_Ψ x)` is (`bundleModelFiber`). -/
theorem index46G_gw_fiber_iff (x : ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).Obj) :
    FiniteDimensional ℝ (((ofProposition_3_39 Fb h339).modelSEP c.Ψ).P ⁻¹' {x}) ↔
      FiniteDimensional ℝ (V.V (((gwPolyfoldConstruction h310 H hCS hPF h322 h16).modelFunctor
        ((ofProposition_3_39 Fb h339).modelBase c.Ψ)).obj x)) := by
  let x' : (gwPolyfoldConstruction h310 H hCS hPF h322 h16).ModelObj
      ((ofProposition_3_39 Fb h339).modelBase c.Ψ) := x
  exact Module.Finite.equiv_iff
    ((ofProposition_3_39 Fb h339).bundleModelFiber c.Ψ x').toLinearEquiv

/-- **At a zero of `∂̄_J` over a finite-dimensional base, `CRProps` forces `V(Γ_Ψ x)` to be
finite-dimensional** (Propositions 4.23 (1) and 3.1.5). -/
theorem index46G_gw_fiber_finite_of_zero
    (hB : Index46GFinBase ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj)
    (h : CRProps Fb h339 ιV hd c) (x : ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).Obj)
    (hx : x ∈ ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj.smoothSet)
    (hz : ιV.dbar hd (((gwPolyfoldConstruction h310 H hCS hPF h322 h16).modelFunctor
      ((ofProposition_3_39 Fb h339).modelBase c.Ψ)).obj x) = 0) :
    FiniteDimensional ℝ (V.V (((gwPolyfoldConstruction h310 H hCS hPF h322 h16).modelFunctor
      ((ofProposition_3_39 Fb h339).modelBase c.Ψ)).obj x)) := by
  have hfs : IsSection ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).P
      (dbarFunctor Fb h339 ιV hd c) := h.1.1.1
  have hzero : IsZeroAt ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).P
      (dbarFunctor Fb h339 ιV hd c) x := (modelSection_eq_fiberZero_iff _ _ _ x).2 hz
  obtain ⟨i, hi⟩ := index46F_fillerIndex_of_chartProps (h.2 x hx)
  exact (index46G_gw_fiber_iff x).1
    (index46G_finiteDimensional_fiber_of_fillerIndex hB hfs hx hzero hi)

/-- The model representative, an sc-Fredholm section with sc⁺-sections through the points,
has finite-dimensional fibres over a finite-dimensional base. -/
theorem index46G_sectionRep_fiber_finite (h : CRProps Fb h339 ιV hd c)
    (hB : Index46GFinBase ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj)
    (a : SectionRep (gwBundle hTF hLF Fb h339 c))
    (ha : a = sectionRepOfFunctor (gwStructure hTF hLF Fb h339 c) rfl _
      (dbarFunctor_mem_fredholm h).1)
    (hf : a.S.A.B.IsScFredholmSection a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough) :
    ∀ x ∈ ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj.smoothSet,
      FiniteDimensional ℝ (((ofProposition_3_39 Fb h339).modelSEP c.Ψ).P ⁻¹' {x}) := by
  subst ha
  exact fun x hx => index46G_finiteDimensional_fiber
    (B := ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).B) (f := dbarFunctor Fb h339 ιV hd c) hB hf
    hsec hx

variable {h : CRProps Fb h339 ιV hd c} {o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd c h)}

/-- **An orientation over a finite-dimensional base forces finite-dimensional fibres**: for the
orientation `o` on the representative built from the model functor (the setting of
`index_4_6_iff_fillerIndex`), `V(Γ_Ψ x)` is finite-dimensional at every smooth point. -/
theorem index46G_gw_fiber_finite
    (hB : Index46GFinBase ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj)
    (ho : o.a = sectionRepOfFunctor (gwStructure hTF hLF Fb h339 c) rfl _
      (dbarFunctor_mem_fredholm h).1) :
    ∀ x ∈ ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj.smoothSet,
      FiniteDimensional ℝ (V.V (((gwPolyfoldConstruction h310 H hCS hPF h322 h16).modelFunctor
        ((ofProposition_3_39 Fb h339).modelBase c.Ψ)).obj x)) :=
  fun x hx => (index46G_gw_fiber_iff x).1
    (index46G_sectionRep_fiber_finite h hB o.a ho o.hF.2 o.hsec x hx)

end GW

end GWMemoir
