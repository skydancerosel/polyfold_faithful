import GWMemoir.AtlasIndForm
import GWMemoir.NcMSphere

/-!
# Density and atlas independence at the centre `u = id : S² → S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7), §2.4 (p. 51)
and §3.1 (p. 66), for the target `Q = S²` (Mathlib's unit sphere with its stereographic atlas)
and the centre `u = id` of `GWMemoir.NcMSphere`, whose image lies in no chart of `S²`.

* `ncM_discsInCharts_atlas`: an atlas of `sphere3` at `u = id` whose discs lie in the charts of
  `S²` (`exists_sectionAtlas_discsInCharts`).  `ncM_atlas_not_one_chart`: no chart of `S²`
  contains the images of all its discs, so the representatives in different discs are read in
  different charts of `S²`.
* **`ncM_sectionsDense`**, **`ncM_formsDense`**: for every such atlas, the smooth sections are
  dense in `H^{3,δ₀}(S², u*TS²)` and the smooth forms are dense in the fibre of `W` over `u`
  (for every almost complex structure of `S²`, e.g. `jStd`).
* **`ncM_secIso`**, **`ncM_fibreIso`**: for two such atlases, the section spaces and the fibres are
  sc-isomorphic, by isomorphisms that map the representatives of each section (form) in one
  atlas to those of the same section (form) in the other.
* `ncM_witness_atlasInd`: the data together, for `jStd`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

/-- **An atlas at `u = id` with discs in the charts of `S²`.** -/
theorem ncM_discsInCharts_atlas :
    ∃ A : SectionAtlas (E := E2) sphere3 ncMU, DiscsInCharts A :=
  exists_sectionAtlas_discsInCharts sphere3 ncMU contMDiff_ncMU.continuous rfl

/-- No chart of `S²` contains the images of all the discs of an atlas at `u = id`. -/
theorem ncM_atlas_not_one_chart (A : SectionAtlas (E := E2) sphere3 ncMU) (q : S2) :
    ∃ i, ∃ p ∈ discD, ncMU (sphere3.discPt (A.center i) (A.ε i) p) ∉ (chartAt E2 q).source := by
  have h := ncM_range_not_chart q
  rw [range_subset_iff] at h
  push Not at h
  obtain ⟨y, hy⟩ := h
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, -⟩
  · exact ⟨i, p, mem_discD_of_core hp, hy⟩
  · exact (isEmpty_neck_of_nodes_empty rfl A).elim j

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The smooth sections are dense in `H^{3,δ₀}(S², u*TS²)` at `u = id`**, for every atlas with
discs in the charts. -/
theorem ncM_sectionsDense (A : SectionAtlas (E := E2) sphere3 ncMU) (hA : DiscsInCharts A) :
    SectionsDense A δ h0 hmono :=
  sectionsDense_of_discsInCharts rfl sphere3_chartsOnto contMDiff_ncMU A hA δ h0 hmono

/-- **The smooth forms are dense in the fibre of `W` over `u = id`**, for every almost complex
structure of `S²` and every atlas with discs in the charts. -/
theorem ncM_formsDense (J : AlmostComplexStructure E2 S2) (A : SectionAtlas (E := E2) sphere3 ncMU)
    (hA : DiscsInCharts A) : FormsDense J A δ h0 hmono :=
  formsDense_of_discsInCharts rfl sphere3_chartsOnto contMDiff_ncMU J A hA δ h0 hmono

/-- **Atlas independence of the section spaces at `u = id`.** -/
theorem ncM_secIso (A B : SectionAtlas (E := E2) sphere3 ncMU) (hA : DiscsInCharts A)
    (hB : DiscsInCharts B) :
    ∃ I : ScIso (sectionSc A δ h0 hmono (ncM_sectionsDense δ h0 hmono A hA))
      (sectionSc B δ h0 hmono (ncM_sectionsDense δ h0 hmono B hB)),
      ∀ (η : Section E2 sphere3) (v : (sectionSc A δ h0 hmono
        (ncM_sectionsDense δ h0 hmono A hA)) 0),
        IsRep η v.1 → IsRep (A := B) η (I 0 v).1 :=
  exists_secIso rfl sphere3_chartsOnto contMDiff_ncMU A B hA hB δ h0 hmono

/-- **Atlas independence of the fibres at `u = id`.** -/
theorem ncM_fibreIso (J : AlmostComplexStructure E2 S2) (A B : SectionAtlas (E := E2) sphere3 ncMU)
    (hA : DiscsInCharts A) (hB : DiscsInCharts B) :
    ∃ I : ScIso (fibreSc J A δ h0 hmono (ncM_formsDense δ h0 hmono J A hA))
      (fibreSc J B δ h0 hmono (ncM_formsDense δ h0 hmono J B hB)),
      ∀ (ξ : Form E2 sphere3) (v : (fibreSc J A δ h0 hmono (ncM_formsDense δ h0 hmono J A hA)) 0),
        IsFormRep ξ v.1 → IsFormRep (A := B) ξ (I 0 v).1 :=
  exists_fibreIso rfl sphere3_chartsOnto contMDiff_ncMU J A B hA hB δ h0 hmono

/-- **Witness**: at the smooth centre `u = id : S² → S²`, whose image lies in no chart, there is
an atlas with discs in the charts, no chart contains all its discs, and the section space and the
fibre over `u` (for `jStd`) are sc-Banach spaces (`SectionsDense`, `FormsDense`). -/
theorem ncM_witness_atlasInd :
    (∀ v : S2, ¬ range ncMU ⊆ (chartAt E2 v).source) ∧
      ∃ A : SectionAtlas (E := E2) sphere3 ncMU, DiscsInCharts A ∧
        (∀ q : S2, ∃ i, ∃ p ∈ discD,
          ncMU (sphere3.discPt (A.center i) (A.ε i) p) ∉ (chartAt E2 q).source) ∧
        SectionsDense A δ h0 hmono ∧ FormsDense jStd A δ h0 hmono := by
  obtain ⟨A, hA⟩ := ncM_discsInCharts_atlas
  exact ⟨ncM_range_not_chart, A, hA, ncM_atlas_not_one_chart A, ncM_sectionsDense δ h0 hmono A hA,
    ncM_formsDense δ h0 hmono jStd A hA⟩

end GWMemoir
