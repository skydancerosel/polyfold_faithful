import GWMemoir.S2DegEtaIdx
import GWMemoir.IndexNegSum

/-!
# The split operators for `u = (id, c₀) : S² → S² × S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118), Theorem 4.6.  For `u = (id, c₀)` the bundle `u*T(S² × S²)` splits as `TS² ⊕ ℂ`, and the
expected index is `6 + 2 = 8`.  This file gives the two factors and their direct sum, on `S²`:

* `projK_zero_const`: `projK 0` is the constant `P₂(c₀)`, `c₀ = σ⁻¹(1)`;
* `s2_derivOpAt_id`: at `u = id` the linearization of `f_u` is sc-Fredholm of index `6` at every
  smooth point of the ball of radius `S2DegLin.s2EtaRad`;
* `s2_derivOpAt_const`: at the constant centre `c₀` it is sc-Fredholm of index `2`;
* **`s2_derivOpAt_split`**: the direct sum of the two is sc-Fredholm of index `8`.

The comparison of the linearization of `f_u` on `S² × S²` with this direct sum is not part of this
file.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Q

open S2DegLin

local notation "SecSc" => S2DegLin.s2SecSc
local notation "F_eta" => S2DegLin.isScSmooth_s2F_eta
local notation "EtaRad" => S2DegLin.s2EtaRad

/-- The point `c₀ = σ⁻¹(1)` of `S²`. -/
def c0 : S2 := sig.symm 1

/-- **`projK 0` is the constant `P₂(c₀)`.** -/
lemma projK_zero_const (y : S2) : projK 0 y = P2 c0 := by
  have h : P2 c0 = prj (eP 2 1) := projK_sig 2 1
  rw [h]
  by_cases hy : y = pt 2
  · rw [projK, if_pos hy]
    simp [eM, eP]
  · rw [projK, if_neg hy]
    simp [eP]

lemma projK_two_id (y : sphere3.S) : projK 2 y = P2 ((id : S2 → S2) y) := rfl

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : 0 < δ 0)

section Id

variable {A : SectionAtlas (E := E2) sphere3 (id : S2 → S2)} (hA : DiscsInCharts A)
  (G : GlueData A)

include hδ in
/-- **At `u = id`, index `6`.** -/
theorem s2_derivOpAt_id {x : (SecSc contMDiff_id hA δ h0 hmono) 1}
    (hx : x ∈ (SecSc contMDiff_id hA δ h0 hmono).lvlSet (ball 0 (EtaRad jStd contMDiff_id hA)) 1)
    (hsm : x ∈ (SecSc contMDiff_id hA δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (F_eta contMDiff_id hA G δ h0 hmono) hx hsm) ∧
      scIndex (derivOpAt (F_eta contMDiff_id hA G δ h0 hmono) hx hsm) = 6 := by
  obtain ⟨h1, h2⟩ := S2DegLin.s2_derivOpAt_eta contMDiff_id hA G δ h0 hmono projK_two_id hδ hx hsm
  exact ⟨h1, h2.trans (by norm_num)⟩

end Id

section Const

variable {A : SectionAtlas (E := E2) sphere3 (fun _ : S2 => c0)} (hA : DiscsInCharts A)
  (G : GlueData A)

include hδ in
/-- **At the constant centre `c₀`, index `2`.** -/
theorem s2_derivOpAt_const {x : (SecSc contMDiff_const hA δ h0 hmono) 1}
    (hx : x ∈ (SecSc contMDiff_const hA δ h0 hmono).lvlSet
      (ball 0 (EtaRad jStd contMDiff_const hA)) 1)
    (hsm : x ∈ (SecSc contMDiff_const hA δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (F_eta contMDiff_const hA G δ h0 hmono) hx hsm) ∧
      scIndex (derivOpAt (F_eta contMDiff_const hA G δ h0 hmono) hx hsm) = 2 := by
  obtain ⟨h1, h2⟩ := S2DegLin.s2_derivOpAt_eta contMDiff_const hA G δ h0 hmono
    (k := 0) (fun y => projK_zero_const y) hδ hx hsm
  exact ⟨h1, h2.trans (by norm_num)⟩

end Const

include hδ in
/-- **The split operator has index `8`**: the direct sum of the linearizations at `u = id` and at
the constant centre `c₀`, at smooth points of the balls of radius `EtaRad`, is sc-Fredholm of
index `6 + 2 = 8`. -/
theorem s2_derivOpAt_split
    {A₁ : SectionAtlas (E := E2) sphere3 (id : S2 → S2)} (hA₁ : DiscsInCharts A₁)
    (G₁ : GlueData A₁)
    {A₂ : SectionAtlas (E := E2) sphere3 (fun _ : S2 => c0)} (hA₂ : DiscsInCharts A₂)
    (G₂ : GlueData A₂)
    {x₁ : (SecSc contMDiff_id hA₁ δ h0 hmono) 1}
    (hx₁ : x₁ ∈ (SecSc contMDiff_id hA₁ δ h0 hmono).lvlSet
      (ball 0 (EtaRad jStd contMDiff_id hA₁)) 1)
    (hsm₁ : x₁ ∈ (SecSc contMDiff_id hA₁ δ h0 hmono).smoothLvl 1)
    {x₂ : (SecSc contMDiff_const hA₂ δ h0 hmono) 1}
    (hx₂ : x₂ ∈ (SecSc contMDiff_const hA₂ δ h0 hmono).lvlSet
      (ball 0 (EtaRad jStd contMDiff_const hA₂)) 1)
    (hsm₂ : x₂ ∈ (SecSc contMDiff_const hA₂ δ h0 hmono).smoothLvl 1) :
    IsScFredholm ((derivOpAt (F_eta contMDiff_id hA₁ G₁ δ h0 hmono) hx₁ hsm₁).prodMap
        (derivOpAt (F_eta contMDiff_const hA₂ G₂ δ h0 hmono) hx₂ hsm₂)) ∧
      scIndex ((derivOpAt (F_eta contMDiff_id hA₁ G₁ δ h0 hmono) hx₁ hsm₁).prodMap
        (derivOpAt (F_eta contMDiff_const hA₂ G₂ δ h0 hmono) hx₂ hsm₂)) = 8 := by
  obtain ⟨h1, h2⟩ := s2_derivOpAt_id δ h0 hmono hδ hA₁ G₁ hx₁ hsm₁
  obtain ⟨h3, h4⟩ := s2_derivOpAt_const δ h0 hmono hδ hA₂ G₂ hx₂ hsm₂
  obtain ⟨h5, h6⟩ := ineg_prodMap_isScFredholm h1 h3
  exact ⟨h5, by rw [h6, h2, h4]; norm_num⟩

end S2Q

end GWMemoir
