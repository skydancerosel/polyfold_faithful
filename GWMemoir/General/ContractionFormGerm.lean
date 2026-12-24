import GWMemoir.General.FredholmCRSectionSmoothPoints

/-!
# The contraction germ form of the filled section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.8, p. 104, and §4.5, p. 121.

* `prop_4_8_translate`: for a map with the statements of Propositions 4.7, 4.23 and 4.25 near a smooth point `e`, the translate
  `v ↦ f(v + e)` satisfies Proposition 4.8: `f(v + e) - f(e)` is conjugate to a basic germ near `0`.
* **`GoodData.UniformizingDomain.prop_4_8_fill`**: Proposition 4.8 for the filled section at every smooth point of the set of
  parameters; **`GoodData.UniformizingDomain.prop_4_8_fill_zero`**: at the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev Polyfold.StrongBundle
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

section Abstract

variable {E F : ScBanach} {N : Set (E 0)} {f : E 0 → F 0} {A H : Submodule ℝ (E 0)}

/-- **Proposition 4.8 at a smooth point `e`** from Propositions 4.7, 4.23 and 4.25 near `e`. -/
theorem prop_4_8_translate (hN : IsOpen N) {e : E 0} (he : e ∈ E.smooth) (heN : e ∈ N) (h47 : Prop_4_7 N f)
    (hAH : E.IsScSplitting A H) [FiniteDimensional ℝ A] (hest : FilledEstimates N f A H he h47.1)
    (hsp : ∀ (K : Submodule ℝ (E 0)) [FiniteDimensional ℝ K], K ≤ E.smooth →
      ∃ B X : Submodule ℝ (E 0), E.IsScSplitting B X ∧ FiniteDimensional ℝ B ∧ A ≤ B ∧ X ≤ H ∧ K ≤ B) :
    Prop_4_8 ((fun v => v + e) ⁻¹' N) fun v => f (v + e) := by
  have hT : IsOpen ((fun v => v + e) ⁻¹' N) := p1b4_isOpen_transl hN
  have h47' : Prop_4_7 ((fun v => v + e) ⁻¹' N) fun v => f (v + e) := p1b4_prop_4_7_transl hN he h47
  have hAs : A ≤ E.smooth := (E.proposition_1_1_7_iff A).1 hAH.1
  have h423 := hest.prop_4_23 hN hAH hAs h47'.1
  have h425 := hest.prop_4_25 hN h47'.1
  have h0 : (0 : E 0) ∈ (fun v => v + e) ⁻¹' N := by change (0 : E 0) + e ∈ N; rwa [zero_add]
  have hx : (0 : E 1) ∈ E.lvlSet ((fun v => v + e) ⁻¹' N) 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  obtain ⟨s⟩ := h423.1.1 0 hx E.zero_mem_smoothLvl_one
  have := s.finite_K
  obtain ⟨B, X, hBX, hB, hAB, hXH, hKB⟩ := hsp s.K ((E.proposition_1_1_7_iff s.K).1 s.splitE.1)
  refine memoir_proposition_4_8_of_4_23 hT h0 h47' h423 h425 hAH hBX hAB hXH fun p hp => hKB ?_
  have hp' : derivOpAt h47'.1 hx E.zero_mem_smoothLvl_one 0 p = 0 := by
    rw [derivOpAt_zero]; exact hp
  rw [s.ker_eq]; exact hp'

end Abstract

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}
  {J : AlmostComplexStructure E Q}

namespace GoodData.UniformizingDomain

variable {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {hT : SmallDiskStructure.TorusConstituents α.dom} {V : D.UniformizingDomain o hβ hT} {hU : D.IsShort J}

/-- **Proposition 4.8 for the filled section** at every smooth point `e` of the set of the parameters: near `0` the map
`v ↦ f̂(v + e) - f̂(e)` is conjugate to a basic germ. -/
theorem prop_4_8_fill (hE : V.CRSectionEstimates hU) {e : D.ParSp 0} (he : e ∈ D.ParSp.smooth) (heV : e ∈ V.dom) :
    ∃ N : Set (D.ParSp 0), IsOpen N ∧ e ∈ N ∧ N ⊆ D.fillOpen J o hβ ∩ V.W ∧
      Prop_4_8 ((fun v => v + e) ⁻¹' N) fun v => fill (J := J) hβ hU (v + e) := by
  obtain ⟨N, hN, heN, hNs, hf, hest⟩ := hE.estimates e he heV
  have h47 : Prop_4_7 N (fill (J := J) hβ hU) := hE.regularizing.of_subset (relOpen_of_isOpen hN).isScDomain hNs
  exact ⟨N, hN, heN, hNs, prop_4_8_translate hN he heN h47 (isScSplitting_par₂ _ _ _) hest
    fun K _ hK => exists_splitting_of_le_smooth K hK⟩

/-- **Proposition 4.8 for the filled section at the centre**, in the form of the memoir. -/
theorem prop_4_8_fill_zero (hE : V.CRSectionEstimates hU) :
    ∃ N : Set (D.ParSp 0), IsOpen N ∧ (0 : D.ParSp 0) ∈ N ∧ N ⊆ D.fillOpen J o hβ ∩ V.W ∧
      Prop_4_8 N (fill (J := J) hβ hU) := by
  obtain ⟨N, hN, h0, hNs, h⟩ := prop_4_8_fill hE D.ParSp.smooth.zero_mem V.zero_mem_dom
  refine ⟨N, hN, h0, hNs, ?_⟩
  simpa only [add_zero, preimage_id'] using h

end GoodData.UniformizingDomain

end GWMemoir.General
