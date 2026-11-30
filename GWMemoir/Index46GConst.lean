import GWMemoir.Index46GGW
import GWMemoir.ConstantInstance
import GWMemoir.NodeFibInstance

/-!
# The chart fillings of `CRProps` at the constant maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, Theorem 4.6 (p. 101) and
Proposition 4.23 (1), on the Gromov–Witten data of `GWMemoir.ConstantInstance` (the constant
maps `u ≡ q` from `sphere3`, base uniformizer `Ψ(q) = (sphere3, u ≡ q)` on `O = Q`, constant
scale) and of `GWMemoir.NodeFibInstance` (the constant maps on the glued surfaces `S_a` of two
spheres joined at a node, `twoSpheres` at `a = 0`, on `O = B_{1/2} × Q`).

In the memoir the base at a constant map contains all maps of class `(3, δ₀)` near it, and the
linearization of `∂̄_J` there is the Cauchy–Riemann operator `D_u`, Fredholm of index
`memoirIndex n 0 0 3` (the `const` family of `GWMemoir.Index46Models`).  On the library's base,
`O = Q`, the tangent spaces are those of `Q`: finite-dimensional.  At a constant map `∂̄_J = 0`,
so every point of the model is a zero, and a filling with `Dg(0)` Fredholm (Proposition 4.23 (1),
inside `CRProps`) restricts to a Fredholm operator `T₀O → K₀` (Proposition 3.1.5 of the book).
Its cokernel is finite-dimensional only if `K₀`, and with it the fibre `V(Ψ(q))`, is.

## What is formalized (namespace `GWMemoir`)

* `index46GFinBase_manifold`: a finite-dimensional manifold as an M-polyfold
  (`manifoldMPolyfold`) is a finite-dimensional base (`Index46GFinBase`).
* `index46GFinBase_const`: the base `X_Ψ = ⊔ O_λ` of the model strong bundle of every covering
  family of strong bundle uniformizers over the constant maps is one.
* `index46G_const_dbar_eq_zero`: `∂̄_J` vanishes at every constant map, so the model functor `F`
  vanishes at every point of the model.
* **`index46G_const_fiber_finite`**: given `CRProps` (Propositions 4.7, 4.23, 4.25 in the charts
  of the model), the fibre `V(Ψ(q))` of the vector bundle GCT over every point of the model is
  finite-dimensional.
* **`index46G_const_not_cRProps`**: if one of these fibres is infinite-dimensional, `CRProps`
  does not hold.
* The same at the nodal constant maps, the node `a = 0` included: `index46GFinBase_node`,
  `index46G_node_dbar_eq_zero`, **`index46G_node_fiber_finite`**, **`index46G_node_not_cRProps`**
  (the `glue` family of `GWMemoir.Index46Models` lives on the memoir's base as well).

## Reading

The fillings of `CRProps` at these points are therefore not the `const` and `glue` models of
`GWMemoir.Index46Models`: those models live on the memoir's base, which is not the base built
here.  As we read it, `CRProps` holds on these data only when the fibres `V(Ψ(q))` are
finite-dimensional; for `V.toBanachFunctor = fibreFunctor` (`memoir_theorem_1_11_const`, and
`nodeFibFunctor` in `memoir_theorem_1_11_node`) the fibre is the space of the forms of class
`(2, δ₀)` along `u ≡ q`, which is not finite-dimensional.
That last fact is not formalized here, so the conclusion is stated with the fibre.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.GroupoidalCategory.BasicConstruction
  Polyfold.GCT.VectorBundle.StrongPolyfoldBundleConstruction

universe u

/-! ## A manifold is a finite-dimensional base -/

section Manifold

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ M)

/-- **A finite-dimensional manifold is a finite-dimensional base**: its charts are modelled on
the constant sc-structure of `F`. -/
theorem index46GFinBase_manifold : Index46GFinBase (manifoldMPolyfold I M h) :=
  fun x => ⟨_, isChart_manifoldChart_chartAt h x, mem_manifoldChart_chartAt_source h x,
    (inferInstance : FiniteDimensional ℝ F)⟩

end Manifold

/-! ## The constant maps from `sphere3` -/

section Const

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  [T2Space Q] [ParacompactSpace Q] [SecondCountableTopology Q] [Nonempty Q]
  {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ}

/-- The uniformizer of the constant maps has a finite-dimensional base (`O = Q`). -/
theorem index46GFinBase_constU (α : (constCat om k δ).Obj) (Ψ : (constCat om k δ).Uniformizer)
    (hΨ : Ψ ∈ (constU om k δ).F α) : Index46GFinBase Ψ.P := by
  obtain rfl := mem_singleton_iff.1 hΨ
  exact index46GFinBase_manifold _

variable {V : (constGCT om k δ).VectorBundle}
  (Fb : V.StrongBundleUniformizerConstruction (constPC om k δ)) (h339 : Proposition_3_39 Fb)
  (c : (ofProposition_3_39 Fb h339).BundleCoveringFamily)

/-- **The base of the model strong bundle over the constant maps is finite-dimensional**: it is
`⊔_λ O_λ` with every `O_λ = Q` (constant scale). -/
theorem index46GFinBase_const :
    Index46GFinBase ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj :=
  index46GFinBase_gw index46GFinBase_constU

variable (J : AlmostComplexStructure E Q) {k' : ℕ} {δ' : ℝ}
  {ιV : FibreRepresentation om 3 k δ (subLabel (constOb om k δ) constOb_finite)
    V.toBanachFunctor J k' δ'} (hd : DbarInDom ιV)

/-- **`∂̄_J` vanishes at every constant map** (`dbar_const_eq_zero`, `ι` linear). -/
theorem index46G_const_dbar_eq_zero (a : (constGCT om k δ).Obj) : ιV.dbar hd a = 0 := by
  have h0 : (⟨_, hd a⟩ : ιV.dom a) = 0 := by
    apply Subtype.ext
    obtain ⟨q, hq⟩ := a.2
    change StableMap.dbar J a.1 = 0
    rw [← hq]
    exact dbar_const_eq_zero J q
  change ιV.ι a ⟨_, hd a⟩ = 0
  rw [h0, map_zero]

/-- **`CRProps` on the constant maps forces finite-dimensional fibres** (Propositions 4.23 (1)
and 3.1.5): at every smooth point `x` of the model, the fibre `V(Γ_Ψ x)` of the vector bundle
GCT is finite-dimensional. -/
theorem index46G_const_fiber_finite (h : CRProps Fb h339 ιV hd c)
    (x : ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).Obj)
    (hx : x ∈ ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj.smoothSet) :
    FiniteDimensional ℝ
      (V.V (((constPC om k δ).modelFunctor ((ofProposition_3_39 Fb h339).modelBase c.Ψ)).obj x)) :=
  index46G_gw_fiber_finite_of_zero (index46GFinBase_const Fb h339 c) h x hx
    (index46G_const_dbar_eq_zero J hd _)

/-- **`CRProps` does not hold on the constant maps when one fibre is infinite-dimensional.** -/
theorem index46G_const_not_cRProps (x : ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).Obj)
    (hx : x ∈ ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj.smoothSet)
    (hinf : ¬ FiniteDimensional ℝ
      (V.V (((constPC om k δ).modelFunctor ((ofProposition_3_39 Fb h339).modelBase c.Ψ)).obj x))) :
    ¬ CRProps Fb h339 ιV hd c :=
  fun h => hinf (index46G_const_fiber_finite Fb h339 c J hd h x hx)

end Const

/-! ## The constant maps on the glued surfaces `S_a` of the nodal sphere -/

section Node

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  [T2Space Q] [ParacompactSpace Q] [SecondCountableTopology Q] [Nonempty Q]
  {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ}

/-- The uniformizer of the nodal constant maps has a finite-dimensional base
(`O = B_{1/2} × Q`). -/
theorem index46GFinBase_nodeGoodU (α : (nodeGoodCat om k δ).Obj)
    (Ψ : (nodeGoodCat om k δ).Uniformizer) (hΨ : Ψ ∈ (nodeGoodU om k δ).F α) :
    Index46GFinBase Ψ.P := by
  obtain rfl := mem_singleton_iff.1 hΨ
  exact index46GFinBase_manifold _

variable {V : (nodeGoodGCT om k δ).VectorBundle}
  (Fb : V.StrongBundleUniformizerConstruction (nodeGoodPC om k δ)) (h339 : Proposition_3_39 Fb)
  (c : (ofProposition_3_39 Fb h339).BundleCoveringFamily)

/-- **The base of the model strong bundle over the nodal constant maps is finite-dimensional**:
every `O_λ = B_{1/2} × Q` (constant scale). -/
theorem index46GFinBase_node :
    Index46GFinBase ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj :=
  index46GFinBase_gw index46GFinBase_nodeGoodU

variable (J : AlmostComplexStructure E Q) {k' : ℕ} {δ' : ℝ}
  {ιV : FibreRepresentation om 4 k δ (subLabel (nodeGoodOb om k δ) nodeGoodOb_finite)
    V.toBanachFunctor J k' δ'} (hd : DbarInDom ιV)

/-- **`∂̄_J` vanishes at every nodal constant map** (`twoSpheres` at `a = 0`, `S_a` otherwise). -/
theorem index46G_node_dbar_eq_zero (a : (nodeGoodGCT om k δ).Obj) : ιV.dbar hd a = 0 := by
  have h0 : (⟨_, hd a⟩ : ιV.dom a) = 0 := by
    apply Subtype.ext
    obtain ⟨x, hx⟩ := a.2
    change StableMap.dbar J a.1 = 0
    rw [← hx]
    exact dbar_const_eq_zero J x.2
  change ιV.ι a ⟨_, hd a⟩ = 0
  rw [h0, map_zero]

/-- **`CRProps` on the nodal constant maps forces finite-dimensional fibres**, the nodal point
`a = 0` included. -/
theorem index46G_node_fiber_finite (h : CRProps Fb h339 ιV hd c)
    (x : ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).Obj)
    (hx : x ∈ ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj.smoothSet) :
    FiniteDimensional ℝ (V.V (((nodeGoodPC om k δ).modelFunctor
      ((ofProposition_3_39 Fb h339).modelBase c.Ψ)).obj x)) :=
  index46G_gw_fiber_finite_of_zero (index46GFinBase_node Fb h339 c) h x hx
    (index46G_node_dbar_eq_zero J hd _)

/-- **`CRProps` does not hold on the nodal constant maps when one fibre is infinite-dimensional.**
-/
theorem index46G_node_not_cRProps (x : ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).Obj)
    (hx : x ∈ ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj.smoothSet)
    (hinf : ¬ FiniteDimensional ℝ (V.V (((nodeGoodPC om k δ).modelFunctor
      ((ofProposition_3_39 Fb h339).modelBase c.Ψ)).obj x))) :
    ¬ CRProps Fb h339 ιV hd c :=
  fun h => hinf (index46G_node_fiber_finite Fb h339 c J hd h x hx)

end Node

end GWMemoir
