import GWMemoir.NTPartF
import GWMemoir.NTChartEx

/-!
# The partition of the identity on the charts of `sphTree2` and of the chain of three spheres

The partitions `GWMemoir.nt_partition` (sections) and `GWMemoir.nt_partitionF` (forms) hold on
every chart `C : NTChart T c` whose centre satisfies `NTNodeDiscs c`; the centres
`NTCentre.std` satisfy it (`GWMemoir.ntNodeDiscs_std`), so they hold on the charts of
`GWMemoir.nt_exists_chart`.

* `sphTree2` (`twoSpheres` as a tree, centre `ntCentre2 = p1NFold`): one node and two
  components.  The pieces are `S₁R₁` on the main sphere (multiplier `1 − χ₄` at `e₂`, as in
  `GWMemoir.p1ncr_partition`), `S₁R₁` on the ghost sphere (multiplier `1 − χ₄` at its nodal
  point), and `S₂R₂` at the node (multiplier `χ₄` at both ends); in step 7 the ghost sphere is
  covered by the node piece alone.
* `chain3` (centre `ntCentre3`): two nodes, three components.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

lemma ntNodeDiscs_centre2 : NTNodeDiscs ntCentre2 := ntNodeDiscs_std (T := sphTree2) {0} _

lemma ntNodeDiscs_centre3 : NTNodeDiscs ntCentre3 := ntNodeDiscs_std (T := chain3) {0} _

/-- **The partitions of the identity on a chart of `sphTree2`**: on the sections
`H^{3,δ₀}_c(c*TS²)` and on the fibre. -/
theorem nt_partition_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2,
      (∀ x ∈ ntFu C, (∑ v, ntPartS₁R₁ C ntNodeDiscs_centre2 v 0 x) +
        ∑ j, ntPartS₂R₂ C j 0 x = x) ∧
      ∀ w ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono,
        (∑ v, ntPartRFP C ntNodeDiscs_centre2 v 0 w) + ∑ j, ntPartUQ C j 0 w = w := by
  obtain ⟨C, -⟩ := nt_exists_chart_sphTree2
  exact ⟨C, fun _ hx => nt_partition C _ hx, fun _ hw => nt_partitionF C _ hw⟩

/-- **The partitions of the identity on a chart of the chain of three spheres.** -/
theorem nt_partition_chain3 :
    ∃ C : NTChart chain3 ntCentre3,
      (∀ x ∈ ntFu C, (∑ v, ntPartS₁R₁ C ntNodeDiscs_centre3 v 0 x) +
        ∑ j, ntPartS₂R₂ C j 0 x = x) ∧
      ∀ w ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono,
        (∑ v, ntPartRFP C ntNodeDiscs_centre3 v 0 w) + ∑ j, ntPartUQ C j 0 w = w := by
  obtain ⟨C, -⟩ := nt_exists_chart_chain3
  exact ⟨C, fun _ hx => nt_partition C _ hx, fun _ hw => nt_partitionF C _ hw⟩

/-- On `sphTree2` there are two components and one node. -/
lemma nt_sphTree2_card : sphTree2.k = 1 := rfl

/-- On `chain3` there are three components and two nodes. -/
lemma nt_chain3_card : chain3.k = 2 := rfl

end GWMemoir
