import GWMemoir.S2QPkSec
import GWMemoir.S2QIdxFu

/-!
# `f_u` on `S² × S²` at a pair of centres, factor by factor

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 93 and Proposition 4.23
(p. 118), for `Q = S² × S²` with the product structure `j ⊕ j`, the product of the radial local
additions, and a centre `u = (u₁, u₂)` with smooth `u₁, u₂ : S² → S²`.  The derivative of the
local addition, the transport `Γ` and `∂̄` of a pair of maps are block diagonal, so `f_u(η)` is the
pair `(f_{u₁}(l₁ η), f_{u₂}(l₂ η))` where `y ↦ ex(u(y), η(y))` is differentiable and `Γ` is
invertible; on the discs of a ball both hold.

* **`qFu_pk_split`**: `f_u(η) = (f_{u₁}(l₁ η), f_{u₂}(l₂ η))` pointwise, under the two
  conditions;
* **`pk_isFormRep_split`**: on the ball, `f_u` represents the joined form.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Q

/-! ## 1. The section, factor by factor -/

section Fu

variable {u₁ u₂ : sphere3.S → S2}

/-- **`f_u(η) = (f_{u₁}(l₁ η), f_{u₂}(l₂ η))`** at a point `y` where `x ↦ ex(u(x), η(x))` is
differentiable and `Γ(u(y), η(y))` is invertible. -/
theorem qFu_pk_split (η : Section E4 sphere3) (y : sphere3.S)
    (hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E4)
      (fun x => q4LocalAddition.ex ⟨uPair u₁ u₂ x, η x⟩) y)
    (hU : IsUnit (q4LocalAddition.transport q4J (uPair u₁ u₂ y) (η y))) :
    qFu q4J q4LocalAddition (uPair u₁ u₂) η y =
      fsecJ (s2Fu jStd u₁ (sec1 η)) (s2Fu jStd u₂ (sec2 η)) y := by
  set g₁ : sphere3.S → S2 := fun x => ncM_localAddition.ex ⟨u₁ x, sec1 η x⟩
  set g₂ : sphere3.S → S2 := fun x => ncM_localAddition.ex ⟨u₂ x, sec2 η x⟩
  have h₁ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g₁ y :=
    ((contMDiff_p1 _).mdifferentiableAt (by simp)).comp (I' := 𝓘(ℝ, E4)) y hd
  have h₂ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g₂ y :=
    ((contMDiff_p2 _).mdifferentiableAt (by simp)).comp (I' := 𝓘(ℝ, E4)) y hd
  rw [transport_q4] at hU
  have e : (fun x => q4LocalAddition.ex ⟨uPair u₁ u₂ x, η x⟩) = fun x => toQ4 (g₁ x, g₂ x) :=
    rfl
  unfold qFu
  rw [e, transport_q4, inverse_blk (isUnit_blk_fst hU) (isUnit_blk_snd hU),
    dbar_q4_split g₁ g₂ y h₁ h₂]
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearEquiv.coe_coe, blk_hE]
  rfl

end Fu

/-! ## 2. The representative on the ball -/

section Rep

variable {u₁ u₂ : sphere3.S → S2} (hu₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₁)
  (hu₂ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₂) {B : SectionAtlas (E := E4) sphere3 (uPair u₁ u₂)}
  (hB : DiscsInCharts B) (G : GlueData B) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **On the ball, `f_u` at `u = (u₁, u₂)` represents the joined form**
`(f_{u₁}(l₁ η), f_{u₂}(l₂ η))`. -/
theorem pk_isFormRep_split {η : Section E4 sphere3} (hc : IsContSection (uPair u₁ u₂) η)
    {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 0}
    (hx : x ∈ ball 0 (qRad (contMDiff_uPair hu₁ hu₂) hB q4J q4LocalAddition))
    (hr : IsRep η x.1) :
    IsFormRep (fsecJ (s2Fu jStd u₁ (sec1 η)) (s2Fu jStd u₂ (sec2 η)))
      (qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB G δ h0 hmono x).1 := by
  have hu := contMDiff_uPair hu₁ hu₂
  have h1 := qF_rep_ball q4J q4LocalAddition hu hB G δ h0 hmono hc hx hr
  have hx' := hx
  rw [mem_ball, dist_zero_right] at hx'
  have hsm := q_small_of_norm_lt hu hB q4J q4LocalAddition hc hr hx'
  have hε := qBlkEps_pos q4J q4LocalAddition hu hB
  have hnn : IsEmpty (Fin B.nn) := isEmpty_neck_of_nodes_empty rfl B
  refine ⟨fun i d k => ?_, fun j => isEmptyElim j⟩
  filter_upwards [h1.1 i d k, ae_disc_or_ext] with p hp1 hp2
  rw [hp1]
  rcases hp2 with ⟨-, hpD | hpE⟩
  · have D := fun l => (exists_discC1U sphere3_chartsOnto hu hB δ h0 hmono hc hr i l).some
    obtain ⟨hmd, hun⟩ := q_disc_good q4J q4LocalAddition hu hB η i hpD
      ((hsm i p (discD_sub_KP hpD)).trans (by linarith)) fun l => ((D l).cU_deriv hpD).1
    simp only [formDiscRep, formAt]
    rw [qFu_pk_split η _ hmd hun]
  · have hcl := not_mem_closedDisc_of_extD hpE
    simp only [formDiscRep, discCut_eq_zero hcl, zero_mul]

end Rep

end S2Q

end GWMemoir
