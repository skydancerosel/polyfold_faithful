import GWMemoir.S2BlkSc
import GWMemoir.AtlasSecGW

/-!
# The section at `u = id` on `S²` in every atlas

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.25 (p. 121), on `sphere3`, `Q = S²`, at `u = id`.  The section spaces and the fibres
of two atlases with discs in the charts are sc-isomorphic by isomorphisms `I`, `K` which map the
representatives of each section and each form to those of the same section and form
(`GWMemoir.exists_secIso_symm`, `GWMemoir.exists_fibreIso`).  The conjugate `K ∘ s2F ∘ I⁻¹` of the
map of `GWMemoir.S2BlkSc` represents `f_u` in the second atlas on the open set `I(ball)`, which
contains `0`, and is sc-smooth with Proposition 4.25 there.

* **`s2_transfer`**: the statement for any second atlas `B` with discs in the charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

/-- **`f_u` at `u = id` in a second atlas**: for atlases `A`, `B` with discs in the charts and
glue data for `A`, there are sc-isomorphisms `I` of the section spaces and `K` of the fibres,
both mapping representatives to representatives of the same section or form, such that on the
open set `I(ball)` (which contains `0`) every point represents a continuous section `η` and
`K ∘ s2F ∘ I⁻¹` takes it to the representative of `f_u(η)` in `B`; this map is sc-smooth and
satisfies Proposition 4.25 there. -/
theorem s2_transfer (J : AlmostComplexStructure E2 S2) {A B : SectionAtlas (E := E2) sphere3 ncMU}
    (hA : DiscsInCharts A) (hB : DiscsInCharts B) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) :
    ∃ (I : ScIso (s2SecSc hA δ h0 hmono) (s2SecSc hB δ h0 hmono))
      (K : ScIso (s2FibSc J hA δ h0 hmono) (s2FibSc J hB δ h0 hmono)),
      (∀ (η : Section E2 sphere3) (v : (s2SecSc hA δ h0 hmono) 0),
        IsRep η v.1 → IsRep (A := B) η (I 0 v).1) ∧
      (∀ (ξ : Form E2 sphere3) (v : (s2FibSc J hA δ h0 hmono) 0),
        IsFormRep ξ v.1 → IsFormRep (A := B) ξ (K 0 v).1) ∧
      IsOpen ((I 0).symm ⁻¹' ball 0 (s2Rad J A)) ∧ (0 : (s2SecSc hB δ h0 hmono) 0) ∈
        (I 0).symm ⁻¹' ball 0 (s2Rad J A) ∧
      (∀ w ∈ (I 0).symm ⁻¹' ball 0 (s2Rad J A), ∃ η : Section E2 sphere3,
        IsContSection ncMU η ∧ IsRep (A := B) η w.1 ∧
        IsFormRep (A := B) (s2Fu J ncMU η) (scIsoConjMap I K (s2F J hA G δ h0 hmono) w).1) ∧
      IsScSmooth ((I 0).symm ⁻¹' ball 0 (s2Rad J A)) (scIsoConjMap I K (s2F J hA G δ h0 hmono)) ∧
      Prop_4_25 ((I 0).symm ⁻¹' ball 0 (s2Rad J A)) (scIsoConjMap I K (s2F J hA G δ h0 hmono))
        ⊥ ⊤ := by
  obtain ⟨I, hI, hI'⟩ :=
    exists_secIso_symm rfl sphere3_chartsOnto contMDiff_ncMU A B hA hB δ h0 hmono
  obtain ⟨K, hK⟩ := exists_fibreIso rfl sphere3_chartsOnto contMDiff_ncMU J A B hA hB δ h0 hmono
  have hU := isOpen_ball (x := (0 : (s2SecSc hA δ h0 hmono) 0)) (ε := s2Rad J A)
  have hf := isScSmooth_s2F_ball J hA G δ h0 hmono
  refine ⟨I, K, hI, hK, hU.preimage (I 0).symm.continuous, ?_, fun w hw => ?_,
    isScSmooth_conjMap I K (atlasSec_isScDomain hU)
      (atlasSec_isScDomain (hU.preimage (I 0).symm.continuous)) hf, ?_⟩
  · change (I 0).symm 0 ∈ ball 0 (s2Rad J A)
    rw [map_zero]
    exact mem_ball_self (s2Rad_pos J A)
  · obtain ⟨η, hc, hr⟩ := s2_exists_rep hB δ h0 hmono w
    exact ⟨η, hc, hr, hK _ _ (s2F_rep_ball J hA G δ h0 hmono hc hw (hI' η w hr))⟩
  · have h := prop_4_25_conj I K hU hf (prop_4_25_s2F_ball J hA G δ h0 hmono)
    rwa [cSub_bot, cSub_top] at h

end GWMemoir
