import GWMemoir.General.OrientationCover
import GWMemoir.General.OrientationThinLocus
import GWMemoir.General.FredholmCRSection
import GWMemoir.General.SolutionSetHolomorphic

/-!
# The smooth points of the good uniformizing families over surfaces without nodes

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), §3.1, Proposition 3.10, Appendix 5.11.

Let `α_q`, `q = (a, v, η)`, be a member of a good uniformizing family with `a_x ≠ 0` for all nodal pairs.  Its surface has no
nodes.  If `q` is a smooth point, then the map of `α_q` is of the classes `H^{3+n}` for all `n`, and therefore smooth.  So `α_q` is
itself the centre of a good uniformizing family.

* `GoodData.isEmpty_nodes_fam`: the surface of `α_q` has no nodes;
* **`GoodData.UniformizingDomain.contMDiff_fam`**: its map is smooth;
* **`exists_countable_family_smoothPart`**: the smooth points over surfaces without nodes of arbitrary lifted families are
  isomorphic to points of countably many families which are centred at maps on surfaces without nodes and have complex
  deformations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ}

section Member

variable {α : StableMap om m 3 (δ 0)} {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {hT : SmallDiskStructure.TorusConstituents α.dom}

/-- **The surface of `α_q` has no nodes** if `a_x ≠ 0` for all nodal pairs. -/
theorem GoodData.isEmpty_nodes_fam (q : D.params o hβ) (h : D.IsSmoothPar q.1) :
    IsEmpty (GoodData.fam hT q).dom.nodes := by
  refine ⟨fun e => ?_⟩
  obtain ⟨ζ, -⟩ := exists_nodeOf e
  obtain ⟨y, h0, -⟩ := (SmallDiskStructure.mem_nodalPts_glueC (GoodData.agreesOn_str q)).1 ζ.2
  have h1 : gluingConst ((GoodData.gl q).at' y) = 0 := h0
  exact h (nodeOf y) (gluingConst_eq_zero_iff.1 h1)

/-- **The map of `α_q` is smooth** if `q` is a smooth point and the surface of `α_q` has no nodes. -/
theorem GoodData.UniformizingDomain.contMDiff_fam (V : D.UniformizingDomain o hβ hT) {q : V.Space}
    (hq : q ∈ V.polyfold.smoothSet) (h : q ∈ V.smoothPart) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (GoodData.fam hT (GoodData.UniformizingDomain.par q)).u := by
  have he := GoodData.isEmpty_nodes_fam (hT := hT) (GoodData.UniformizingDomain.par q) h
  refine fun x => contMDiffAt_of_mapClass
    (fun n => ⟨δ n, GoodData.UniformizingDomain.mapClass_fam_of_smooth q hq n⟩) ?_
  rintro ⟨e, he', -⟩
  exact he.false ⟨e, he'⟩

end Member

open GoodData GoodData.UniformizingDomain LiftedChart

/-- **The covering for the orientations of Appendix 5.11.**  For given neighbourhoods `S(D)` of the centres of the good data
`D` on surfaces without nodes with complex deformations there are countably many lifted families `A_i`, with the estimates of Chapter 4,
which contain all stable maps, such that every smooth point `x` of every lifted family whose surface has no nodes is
isomorphic to a point of a family `A_i` centred at a map without nodes, with a complex deformation and with `O_i ⊆ S(D_i)`. -/
theorem exists_countable_family_smoothPart [CompactSpace Q] {J : AlmostComplexStructure E Q}
    {CS : CSPred (goodUniformizers om m δ)} (D : PolyfoldData (goodUniformizers om m δ) CS)
    (h213 : Theorem_2_13 Unit .exponential) (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    (S : ∀ {α : StableMap om m 3 (δ 0)} (D : GoodData α), Set (D.ParSp 0))
    (hS : ∀ {α : StableMap om m 3 (δ 0)} (D : GoodData α), IsEmpty α.dom.nodes → D.IsShort J → D.IsWithinExpRadius →
      D.family.𝔡.IsComplex → IsOpen (S D) ∧ 0 ∈ S D) :
    ∃ (κ : Type) (_ : Countable κ) (A : κ → LiftedChart om m δ J),
      (∀ i, (A i).V.CRSectionEstimates (A i).short) ∧
      (∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
        Nonempty (StableMap.Iso γ (fam (A i).hT (par x)))) ∧
      ∀ (B : LiftedChart om m δ J) (x : B.V.Space), x ∈ B.V.polyfold.smoothSet → x ∈ B.V.smoothPart →
        ∃ (i : κ) (y : (A i).V.Space), Nonempty (StableMap.Iso (fam B.hT (par x)) (fam (A i).hT (par y))) ∧
          IsEmpty (A i).α.dom.nodes ∧ (A i).D.family.𝔡.IsComplex ∧ (A i).V.W ⊆ S (A i).D := by
  obtain ⟨κ, h1, A, h2, h3, h4⟩ := exists_countable_family_isComplex D h213 h0 hmono hlt S hS
  exact ⟨κ, h1, A, h2, h3, fun B x hx hx' =>
    h4 _ (GoodData.isEmpty_nodes_fam (hT := B.hT) (par x) hx') (B.V.contMDiff_fam hx hx')⟩

end GWMemoir.General
