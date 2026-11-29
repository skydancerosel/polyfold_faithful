import GWMemoir.NodeFibFunctor
import GWMemoir.NodeGoodInstance

/-!
# Theorem 1.11 on the constant maps near the nodal constant map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(pp. 8, 101), on the category `nodeGoodCat` of the constant stable maps on the glued surfaces
`S_a`, `a ∈ B_{1/2}` (`GWMemoir.NodeGoodFamily`, `GWMemoir.NodeGoodInstance`), with the fibre
functor and the fibre representation of `GWMemoir.NodeFibFunctor`, read against the 2021 book,
Definitions 3.1.16, 16.6.1, 16.6.2.

## What is formalized

* **`memoir_theorem_1_11_node`**: Theorem 1.11 on this base for every vector bundle GCT whose
  Banach functor is `nodeFibFunctor`: the base hypotheses (Proposition 3.10, Theorems 3.13,
  3.22, 1.6, the faithfulness of the actions), the label, the fibre representation, `DbarInDom`
  and `DbarRegularC` are discharged; `Fb`, Proposition 3.39 and `CRProps` remain, as in
  `memoir_theorem_1_11_const`.
* `memoir_theorem_1_11_node_E2`: on `Q = ℝ²` with `ω₀`, the category contains the constant map
  from `twoSpheres`, and the fibre hypotheses hold with no named proposition.

## Readings

* As on the three-pointed sphere, `CRProps` (Propositions 4.7, 4.23, 4.25 for the model functor
  of a covering family) has no instance on this data as we read it: the model base is the
  finite-dimensional `B_{1/2} × Q`, while the fibre over a constant map contains the anti-linear
  forms supported in a disc chart, an infinite-dimensional space, and Proposition 4.23 (1) asks
  the linearization along the retract to be Fredholm.  In the memoir the base contains all maps
  of class `(3, δ₀)` near the constant map; the corresponding statements in the coordinates
  `(a, η)` near the nodal constant map are `GWMemoir.GlueNodalProps` (Propositions 4.23 and
  4.8), together with Propositions 4.7, 4.11 and 4.25 for the filled section `fGlue`.  Joining
  them to `CRProps` asks for the vector bundle GCT `V` over a base containing the non-constant
  sections (the class `(3, δ₀)` of `⊕_a exp_u(η)` on `S_a`), which is not built.
* The vector bundle GCT `V` with `V.toBanachFunctor = nodeFibFunctor` (Definition 17.7.1) and its
  strong bundle uniformizers are not built here, as for the constant maps from the three-pointed
  sphere.  Every morphism of `nodeGoodCat` is a unit, so the change of atlas between two objects
  never occurs inside the category; a topology on `|E_μ|` with `|P|` open asks the comparison of
  the fibres over nearby objects, at `a = 0` between the atlas of `twoSpheres` and those of the
  glued surfaces `S_a`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.GroupoidalCategory.BasicConstruction
  Polyfold.GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  [T2Space Q] [ParacompactSpace Q] [SecondCountableTopology Q] [Nonempty Q]

section Fredholm

variable {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ} (J : AlmostComplexStructure E Q)
  (δs : ℕ → ℝ) (h0 : 0 ≤ δs 0) (hmono : StrictMono δs) (k' : ℕ) (δ' : ℝ)

/-- **Memoir Theorem 1.11 = Theorem 4.6 on the constant maps on the glued surfaces `S_a` of the
nodal sphere** (pp. 8, 101; 2021 Definitions 3.1.16, 16.6.1, 16.6.2).  Discharged: every
hypothesis of the base (Proposition 3.10, Theorems 3.13, 3.22, 1.6, faithfulness), the label,
the fibre representation `ιV` (nodes included), `DbarInDom ιV` and `DbarRegularC`.  Kept: a
vector bundle GCT `V` whose Banach functor is `nodeFibFunctor`, its strong bundle uniformizers
`Fb` with Proposition 3.39, and `CRProps`.  Then, given `CRProps`, `∂̄_J` is an sc-Fredholm
section with tame germs and its solution set is the set of classes of `J`-holomorphic labels.

The base is the slice of constant sections: the statement tests the wiring with a node and a
Deligne–Mumford parameter, not the analysis.  `CRProps` has no instance here as we read it
(finite-dimensional base, infinite-dimensional fibre; see the module docstring), so the last part
checks only that the hypotheses fit. -/
theorem memoir_theorem_1_11_node (V : (nodeGoodGCT om k δ).VectorBundle)
    (hV : V.toBanachFunctor = nodeFibFunctor J δs h0 hmono)
    (Fb : V.StrongBundleUniformizerConstruction (nodeGoodPC om k δ)) (h339 : Proposition_3_39 Fb)
    (c : (ofProposition_3_39 Fb h339).BundleCoveringFamily) :
    ∃ (ιV : FibreRepresentation om 4 k δ (subLabel (nodeGoodOb om k δ) nodeGoodOb_finite)
        V.toBanachFunctor J k' δ') (hd : DbarInDom ιV),
      DbarRegularC (subLabel (nodeGoodOb om k δ) nodeGoodOb_finite) J k' δ' ∧
      ∀ h : CRProps Fb h339 ιV hd c,
        ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).B.IsScFredholmSectionTame
            (dbarFunctor Fb h339 ιV hd c) ∧
          (dbarSection nodeGoodU_tangentFaithful nodeGoodU_locallyFaithful Fb h339 ιV hd c
              h).1.solutionSet =
            (fun x => (gwStructure nodeGoodU_tangentFaithful nodeGoodU_locallyFaithful Fb h339
                c).γ ((gwStructure nodeGoodU_tangentFaithful nodeGoodU_locallyFaithful Fb h339
                  c).A.X.π x)) ''
              {x | ((subLabel (nodeGoodOb om k δ) nodeGoodOb_finite).obj
                (((nodeGoodPC om k δ).modelFunctor
                  ((ofProposition_3_39 Fb h339).modelBase c.Ψ)).obj x)).IsHolomorphic J} := by
  obtain ⟨ιV, hd, hreg⟩ := memoir_theorem_1_11_fibre_node (k' := k') (δ' := δ') V hV
  exact ⟨ιV, hd, hreg, fun h =>
    let H := memoir_theorem_1_11 nodeGoodU_tangentFaithful nodeGoodU_locallyFaithful Fb h339 ιV
      hd c h
    ⟨H.1, H.2 hreg⟩⟩

end Fredholm

/-- **Witness on `Q = ℝ²`** with `ω₀ = dx ∧ dy`: the category `nodeGoodCat` contains the
constant map from `twoSpheres` (with its node) and a constant map on a glued surface, and, over
the base `Z` of `memoir_polyfold_structure_node`, every vector bundle GCT whose Banach functor is
`nodeFibFunctor` carries a fibre representation with `DbarInDom` and `DbarRegularC`; at the
nodal object the atlas of the fibre has neck blocks.  No named proposition is assumed. -/
theorem memoir_theorem_1_11_node_E2 (k : ℕ) (δ : ℝ) (J : AlmostComplexStructure E2 E2)
    (k' : ℕ) (δ' : ℝ) :
    (nodeGoodObjC (om := omE2) (k := k) (δ := δ) nodeGoodBall0 0).1.dom = twoSpheres ∧
    (∃ a : nodeGoodBall, (a : ℂ) ≠ 0) ∧
    0 < (nodeFibAtlas J (fun n : ℕ => (n : ℝ)) (le_of_eq Nat.cast_zero.symm)
      Nat.strictMono_cast (nodeGoodObj omE2 k δ nodeGoodBall0 0)).nn ∧
    ∀ V : (nodeGoodGCT omE2 k δ).VectorBundle,
      V.toBanachFunctor = nodeFibFunctor J (fun n : ℕ => (n : ℝ))
        (le_of_eq Nat.cast_zero.symm) Nat.strictMono_cast →
      ∃ (ιV : FibreRepresentation omE2 4 k δ (subLabel (nodeGoodOb omE2 k δ) nodeGoodOb_finite)
        V.toBanachFunctor J k' δ') (_ : DbarInDom ιV),
        DbarRegularC (subLabel (nodeGoodOb omE2 k δ) nodeGoodOb_finite) J k' δ' :=
  ⟨nodeGoodDom_zero rfl, ⟨⟨1 / 4, by simp [nodeGoodBall]; norm_num⟩, by norm_num⟩,
    nodeFibAtlas_nn_pos J _ _ _ 0, fun V hV => memoir_theorem_1_11_fibre_node V hV⟩

end GWMemoir
