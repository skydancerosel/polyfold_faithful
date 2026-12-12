import GWMemoir.P1NCUZ
import GWMemoir.P1NCF2
import GWMemoir.P1NCTFill
import GWMemoir.P1NCFCore
import GWMemoir.SaFibSection

/-!
# The filled section at a ghost bubble: Fredholm, and transversal at the centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.8,
4.23, 4.25 (pp. 102–121) and Theorem 1.12 (p. 9), for genus `0`, three marked points,
`Q = ℙ¹ = S²`, `J = jStd`, for the chart at a ghost bubble with centre `u₀ = p1NFold`.

For gluing data with `P1NCZDdNear` and a smooth point `e`, the filled section `f̃ = p1ncbFill e`
on `U = {|a| < a₀} × {‖x‖ < p1ncuRad}` satisfies `P1NCFCore U f̃ 6` (`GWMemoir.p1ncuz_core`).
The kernel statement `P1NCKerHol` is known for the linearization on the larger domain
`{|a| < a₀} × {‖x‖ < p1ncbRad}` (`GWMemoir.p1ncf2_kerHol`); since `p1ncuRad ≤ p1ncbRad` and the
linearization on the smaller domain is the restriction (`GWMemoir.derivOpAt_eq_of_subset`), it
holds on `U` (`p1nca_kerHol`).

## Main results

* `p1nca_main`: `f̃(0, 0) = 0`, `P1NCProps U f̃ (ℂ ⊕ 0) (0 ⊕ E_{u₀}) 6`, and at the centre the
  linearization is sc-Fredholm of index `6`, onto, with kernel of dimension `6`; the zeros of
  `f̃` on `a = 0` near the centre are transversal;
* **`p1nca_step7`**: there are an atlas, gluing charts and gluing data, with the weights
  `δ_m = π − 1/(m+2)`, for which these conclusions hold at every smooth point `e`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Step7

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (G : GlueDataN A) (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0)
  (hs0 : ∀ j, 1 ≤ A.s0 j)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "SE" => secScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "FU" => p1ncgFib hA δ h0 hmono hG hδ hδ0
local notation "FILL" => p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0

set_option quotPrecheck false in
/-- The domain `{|a| < a₀} × {‖x‖ < p1ncuRad}`. -/
local notation "UA" => p1ncgDom hA δ h0 hmono hD hG
  {x : EU 0 | ‖x‖ < p1ncuRad hA δ h0 hmono hD G hG hδ hδ0 hs0}

set_option quotPrecheck false in
local notation "UB" => p1ncgDom hA δ h0 hmono hD hG
  {x : EU 0 | ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0}

lemma p1nca_isOpen : IsOpen UA :=
  isOpen_linFamU.inter ((isOpen_lt continuous_norm continuous_const).preimage continuous_snd)

lemma p1nca_isScDomain : IsScDomain (linFamDom EU) UA :=
  isScDomain_p1ncgDom hA δ h0 hmono hD hG (isOpen_lt continuous_norm continuous_const)

lemma p1nca_sub : UA ⊆ UB := fun p hp =>
  ⟨hp.1, (show ‖p.2‖ < p1ncbRad hA δ h0 hmono hD hs0 from
    (hp.2 : ‖p.2‖ < _).trans_le ((p1ncuRad_le hA δ h0 hmono hD G hG hδ hδ0 hs0).trans
      (min_le_left _ _)))⟩

lemma p1nca_zero_mem : (0 : (linFamDom EU) 0) ∈ UA := by
  refine ⟨?_, ?_⟩
  · change ‖(0 : ℂ)‖ < glA0 hG
    rw [norm_zero]; exact glA0_pos hG
  · change ‖(0 : EU 0)‖ < _
    rw [norm_zero]; exact p1ncuRad_pos hA δ h0 hmono hD G hG hδ hδ0 hs0

lemma p1nca_zero_mem_lvl :
    (0 : (linFamDom EU) 1) ∈ (linFamDom EU).lvlSet UA 1 := by
  rw [ScBanach.mem_lvlSet, map_zero]
  exact p1nca_zero_mem hA δ h0 hmono hD G hG hδ hδ0 hs0

/-- **`P1NCKerHol` on the smaller domain**: the linearization of `f̃` at the centre on
`{|a| < a₀} × {‖x‖ < p1ncuRad}` is the one on `{|a| < a₀} × {‖x‖ < p1ncbRad}`. -/
theorem p1nca_kerHol {e : SE 0} (he : e ∈ (SE).smooth) (hgs : IsScSmooth UA (FILL e)) :
    P1NCKerHol hA δ h0 hmono hD
      (derivOpAt hgs (p1nca_zero_mem_lvl hA δ h0 hmono hD G hG hδ hδ0 hs0)
        (linFamDom EU).zero_mem_smoothLvl_one) := by
  have hB := isScSmooth_p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 he
  have e1 : hgs = hB.of_subset (p1nca_isScDomain hA δ h0 hmono hD G hG hδ hδ0 hs0)
      (p1nca_sub hA δ h0 hmono hD G hG hδ hδ0 hs0) := rfl
  subst e1
  rw [derivOpAt_eq_of_subset (p1nca_isScDomain hA δ h0 hmono hD G hG hδ hδ0 hs0)
    (p1nca_sub hA δ h0 hmono hD G hG hδ hδ0 hs0) hB]
  exact p1ncf2_kerHol he _

/-- **Step 7 at a ghost bubble**: for gluing data with `P1NCZDdNear` and a smooth point `e`,
the filled section `f̃ = p1ncbFill e` on `U = {|a| < a₀} × {‖x‖ < p1ncuRad}` vanishes at the
centre, satisfies Propositions 4.7, 4.8, 4.23, 4.25 with index `6` at every smooth point, and
at the centre its linearization is sc-Fredholm of index `6`, onto, with kernel of dimension
`6`, containing `0 ⊕ p1ncK` (`dim p1ncK = 4`) and projecting onto the gluing parameter; near
the centre, every zero of `f̃` on `a = 0` is a smooth point at which the linearization is onto
with kernel of dimension `6`. -/
theorem p1nca_main (hK : P1NCZDdNear G) {e : SE 0} (he : e ∈ (SE).smooth) :
    FILL e 0 = 0 ∧
    P1NCProps UA (FILL e) (linFamA EU) (linFamH EU) 6 ∧
    ∃ hgs : IsScSmooth UA (FILL e),
      IsScFredholm (derivOpAt hgs (p1nca_zero_mem_lvl hA δ h0 hmono hD G hG hδ hδ0 hs0)
        (linFamDom EU).zero_mem_smoothLvl_one) ∧
      scIndex (derivOpAt hgs (p1nca_zero_mem_lvl hA δ h0 hmono hD G hG hδ hδ0 hs0)
        (linFamDom EU).zero_mem_smoothLvl_one) = 6 ∧
      (Surjective (derivOpAt hgs (p1nca_zero_mem_lvl hA δ h0 hmono hD G hG hδ hδ0 hs0)
          (linFamDom EU).zero_mem_smoothLvl_one 0) ∧
        finrank ℝ (LinearMap.ker
          (derivOpAt hgs (p1nca_zero_mem_lvl hA δ h0 hmono hD G hG hδ hδ0 hs0)
            (linFamDom EU).zero_mem_smoothLvl_one 0 : (linFamDom EU) 0 →ₗ[ℝ] FU 0)) = 6 ∧
        finrank ℝ (p1ncK hA δ h0 hmono hD) = 4 ∧
        (∀ v ∈ p1ncK hA δ h0 hmono hD,
          derivOpAt hgs (p1nca_zero_mem_lvl hA δ h0 hmono hD G hG hδ hδ0 hs0)
            (linFamDom EU).zero_mem_smoothLvl_one 0 ((0 : ℂ), v) = 0) ∧
        ∀ a : ℂ, ∃ v : EU 0,
          derivOpAt hgs (p1nca_zero_mem_lvl hA δ h0 hmono hD G hG hδ hδ0 hs0)
            (linFamDom EU).zero_mem_smoothLvl_one 0 (a, v) = 0) ∧
      ∃ ρ > 0, ∀ z : (linFamDom EU) 0, z ∈ UA → z ∈ linFamH EU → ‖z‖ < ρ → FILL e z = 0 →
        ∃ (x : (linFamDom EU) 1) (hx : x ∈ (linFamDom EU).lvlSet UA 1)
          (hs : x ∈ (linFamDom EU).smoothLvl 1), (linFamDom EU).toBase 1 x = z ∧
          Surjective (derivOpAt hgs hx hs 0) ∧
          finrank ℝ (LinearMap.ker
            (derivOpAt hgs hx hs 0 : (linFamDom EU) 0 →ₗ[ℝ] FU 0)) = 6 := by
  have hc := p1ncuz_core hA δ h0 hmono hD G hG hδ hδ0 hs0 hK he
  have hP := hc.props (p1nca_isOpen hA δ h0 hmono hD G hG hδ hδ0 hs0)
    (p1nca_zero_mem hA δ h0 hmono hD G hG hδ hδ0 hs0)
  obtain ⟨hgs, h1, h2⟩ := p1ncf_transversal_of_core hA δ h0 hmono hD hc
    (p1nca_isOpen hA δ h0 hmono hD G hG hδ hδ0 hs0)
    (p1nca_zero_mem hA δ h0 hmono hD G hG hδ hδ0 hs0)
    (p1nca_zero_mem_lvl hA δ h0 hmono hD G hG hδ hδ0 hs0)
    (p1nca_kerHol hA δ h0 hmono hD G hG hδ hδ0 hs0 he)
  obtain ⟨hgs', -, -, -, -, hidx⟩ := id hP
  have hF := hidx 0 (p1nca_zero_mem_lvl hA δ h0 hmono hD G hG hδ hδ0 hs0)
    (linFamDom EU).zero_mem_smoothLvl_one
  exact ⟨p1nct_fill_centre hA δ h0 hmono hD G hG hδ hδ0 hs0 e, hP, hgs, hF.1, hF.2, h1, h2⟩

end Step7

local notation "δN" => nodeWeights
set_option quotPrecheck false in
local notation "h0N" => nodeWeights_spec.1.le
set_option quotPrecheck false in
local notation "hmN" => nodeWeights_spec.2.1
set_option quotPrecheck false in
local notation "hδN" => nodeWeights_spec.2.2
set_option quotPrecheck false in
local notation "hδ0N" => nodeWeights_spec.1

/-- **Step 7 at a ghost bubble, unconditionally**: with the weights `δ_m = π − 1/(m+2)`, there
are an atlas `A` of the nodal domain with standard neck charts starting at `s₀ = 1` and the
stabilization point in a disc, gluing charts, and gluing data `G` with `P1NCZDdNear`, such that
for every smooth point `e` (for instance `e = 0`) the conclusions of `p1nca_main` hold for the
filled section `p1ncbFill e` on `{|a| < a₀} × {‖x‖ < p1ncuRad}`. -/
theorem p1nca_step7 :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hG : GlueCharts A) (hD : P1NDense hA δN h0N hmN) (hs0 : ∀ j, 1 ≤ A.s0 j)
      (G : GlueDataN A), P1NSigDisc A ∧ (∀ j, A.s0 j = 1) ∧ P1NCZDdNear G ∧
      ∀ {e : (secScN jStd (neckSmooth_of_isStdNeck hA) G δN h0N hmN hA hδN hδ0N hG) 0},
        e ∈ (secScN jStd (neckSmooth_of_isStdNeck hA) G δN h0N hmN hA hδN hδ0N hG).smooth →
        p1ncbFill hA δN h0N hmN hD G hG hδN hδ0N hs0 e 0 = 0 ∧
        P1NCProps (p1ncgDom hA δN h0N hmN hD hG
            {x | ‖x‖ < p1ncuRad hA δN h0N hmN hD G hG hδN hδ0N hs0})
          (p1ncbFill hA δN h0N hmN hD G hG hδN hδ0N hs0 e)
          (linFamA (p1NEuSc hA δN h0N hmN hD)) (linFamH (p1NEuSc hA δN h0N hmN hD)) 6 ∧
        ∃ hgs : IsScSmooth (p1ncgDom hA δN h0N hmN hD hG
            {x | ‖x‖ < p1ncuRad hA δN h0N hmN hD G hG hδN hδ0N hs0})
            (p1ncbFill hA δN h0N hmN hD G hG hδN hδ0N hs0 e),
          IsScFredholm (derivOpAt hgs
            (p1nca_zero_mem_lvl hA δN h0N hmN hD G hG hδN hδ0N hs0)
            (linFamDom (p1NEuSc hA δN h0N hmN hD)).zero_mem_smoothLvl_one) ∧
          scIndex (derivOpAt hgs (p1nca_zero_mem_lvl hA δN h0N hmN hD G hG hδN hδ0N hs0)
            (linFamDom (p1NEuSc hA δN h0N hmN hD)).zero_mem_smoothLvl_one) = 6 ∧
          Surjective (derivOpAt hgs (p1nca_zero_mem_lvl hA δN h0N hmN hD G hG hδN hδ0N hs0)
            (linFamDom (p1NEuSc hA δN h0N hmN hD)).zero_mem_smoothLvl_one 0) ∧
          finrank ℝ (LinearMap.ker
            (derivOpAt hgs (p1nca_zero_mem_lvl hA δN h0N hmN hD G hG hδN hδ0N hs0)
              (linFamDom (p1NEuSc hA δN h0N hmN hD)).zero_mem_smoothLvl_one 0 :
              (linFamDom (p1NEuSc hA δN h0N hmN hD)) 0 →ₗ[ℝ]
                (p1ncgFib hA δN h0N hmN hG hδN hδ0N) 0)) = 6 ∧
          finrank ℝ (p1ncK hA δN h0N hmN hD) = 4 := by
  obtain ⟨A, hA, hG, hσ, hs1, -⟩ := p1ncb_exists_chart
  have hD : P1NDense hA δN h0N hmN := p1n_dense hA _ _ _ hG hδN hδ0N
  have hs0 : ∀ j, 1 ≤ A.s0 j := fun j => (hs1 j).ge
  obtain ⟨G, hK⟩ := p1ncz_exists_ddNear hG twoSpheres_chartsOnto
  refine ⟨A, hA, hG, hD, hs0, G, hσ, hs1, hK, fun {e} he => ?_⟩
  obtain ⟨h1, h2, hgs, h3, h4, ⟨h5, h6, h7, -, -⟩, -⟩ :=
    p1nca_main hA δN h0N hmN hD G hG hδN hδ0N hs0 hK he
  exact ⟨h1, h2, hgs, h3, h4, h5, h6, h7⟩

end GWMemoir
