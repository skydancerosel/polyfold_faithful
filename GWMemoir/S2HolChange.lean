import GWMemoir.S2HolSec
import GWMemoir.S2HolProps

/-!
# The block change of coordinates and Propositions 4.7, 4.8, 4.23, 4.25 at every holomorphic
automorphism of `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102),
Propositions 4.7 (p. 102), 4.8 (p. 104), 4.23 (p. 118) and 4.25 (p. 121), on `sphere3`,
`Q = S²`, `J = jStd`, the radial local addition `ex`, `ex' = φ^*ex` for a holomorphic
automorphism `φ` of `S²` (`GWMemoir.HolAutS2`).  As in `GWMemoir.LocAddBlkChange`:

* `lbW`, `lbW'`, `lbPsi_lbPhi`, `lbPhi_lbPsi`; **`lbChange`**, **`lbChange_rep`**;
* **`hol_centre_props`**: for every holomorphic automorphism `φ` there are an atlas, glue data
  and a change of coordinates for which `MobCentreProps` holds at `φ` (with `δ_n = n + 1`): the
  four propositions with index `6` at the centre `φ`;
* `mob_l_centre_props`: at `φ_l`, `l ≠ 1`, which is not an isometry;
* `autTrans`, `rotMobRot`, `rot_mob_rot_centre_props`: at `ρ₁ ∘ φ_l ∘ ρ₂` for rotations `ρ₁`, `ρ₂`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Hol

section Change


variable (Φ : HolAutS2) {A : SectionAtlas (E := E2) sphere3 ncMU}
  (hD : DiscsInChartsAt Φ.φ A) (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `W' = {y | ‖y‖ < r, ‖Ψ y‖ < r}`. -/
def lbW' : Set ((s2SecSc hA δ h0 hmono) 0) :=
  {y | ‖y.1‖ < lbR Φ hD ∧ ‖(lbPsi Φ hD hA G δ h0 hmono y).1‖ < lbR Φ hD}

/-- `W = {x | ‖x‖ < r, ‖Φ x‖ < r, ‖Ψ (Φ x)‖ < r}`. -/
def lbW : Set ((s2SecSc hA δ h0 hmono) 0) :=
  {x | ‖x.1‖ < lbR Φ hD ∧ ‖(lbPhi Φ hD hA G δ h0 hmono x).1‖ < lbR Φ hD ∧
    ‖(lbPsi Φ hD hA G δ h0 hmono (lbPhi Φ hD hA G δ h0 hmono x)).1‖ < lbR Φ hD}

lemma continuous_lbPhi : Continuous (lbPhi Φ hD hA G δ h0 hmono) :=
  (lvl_lbSF hA G δ h0 hmono (lbcT Φ hD)).continuous

lemma continuous_lbPsi : Continuous (lbPsi Φ hD hA G δ h0 hmono) :=
  (lvl_lbSF hA G δ h0 hmono (lbcTI Φ hD)).continuous

lemma isOpen_lbW' : IsOpen (lbW' Φ hD hA G δ h0 hmono) :=
  (isOpen_lt (lb_continuous_norm hA δ h0 hmono) continuous_const).inter
    (isOpen_lt ((lb_continuous_norm hA δ h0 hmono).comp (continuous_lbPsi Φ hD hA G δ h0 hmono))
      continuous_const)

lemma isOpen_lbW : IsOpen (lbW Φ hD hA G δ h0 hmono) :=
  (isOpen_lt (lb_continuous_norm hA δ h0 hmono) continuous_const).inter
    ((isOpen_lt ((lb_continuous_norm hA δ h0 hmono).comp
      (continuous_lbPhi Φ hD hA G δ h0 hmono)) continuous_const).inter
    (isOpen_lt ((lb_continuous_norm hA δ h0 hmono).comp
      ((continuous_lbPsi Φ hD hA G δ h0 hmono).comp (continuous_lbPhi Φ hD hA G δ h0 hmono)))
      continuous_const))

lemma zero_mem_lbW : (0 : (s2SecSc hA δ h0 hmono) 0) ∈ lbW Φ hD hA G δ h0 hmono := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lb_norm_zero]; exact lbR_pos Φ hD
  · rw [lbPhi_zero, lb_norm_zero]; exact lbR_pos Φ hD
  · rw [lbPhi_zero, lbPsi_zero, lb_norm_zero]; exact lbR_pos Φ hD

/-- **`Ψ ∘ Φ = id` on `W`.** -/
theorem lbPsi_lbPhi {x : (s2SecSc hA δ h0 hmono) 0} (hx : x ∈ lbW Φ hD hA G δ h0 hmono) :
    lbPsi Φ hD hA G δ h0 hmono (lbPhi Φ hD hA G δ h0 hmono x) = x := by
  obtain ⟨η, hc, hr⟩ := s2_exists_rep hA δ h0 hmono x
  have hs := lbSmall_of_norm Φ hD hc hr hx.1
  have hτc := lb_isCont_tau Φ hc (lbSmall_hemi hs)
  have hτr := lbPhi_rep (G := G) hc hr hs
  have hs2 := lbSmall_of_norm Φ hD hτc hτr hx.2.1
  have hψ := lbPsi_rep (G := G) hτc hτr hs2
  have e : (fun y => Φ.lbTauI y (lacTau (mobL Φ) y (η y))) = η :=
    funext fun y => Φ.lbTauI_lacTau (lbSmall_hemi hs y)
  have hψ' : IsRep η (lbPsi Φ hD hA G δ h0 hmono (lbPhi Φ hD hA G δ h0 hmono x)).1 := e ▸ hψ
  exact Subtype.ext (secRep_unique hψ' hr)

/-- **`Φ ∘ Ψ = id` on `W'`.** -/
theorem lbPhi_lbPsi {y : (s2SecSc hA δ h0 hmono) 0} (hy : y ∈ lbW' Φ hD hA G δ h0 hmono) :
    lbPhi Φ hD hA G δ h0 hmono (lbPsi Φ hD hA G δ h0 hmono y) = y := by
  obtain ⟨η, hc, hr⟩ := s2_exists_rep hA δ h0 hmono y
  have hs := lbSmall_of_norm Φ hD hc hr hy.1
  have hζc := lb_isCont_tauI Φ hc (lbSmall_hw hs)
  have hζr := lbPsi_rep (G := G) hc hr hs
  have hs2 := lbSmall_of_norm Φ hD hζc hζr hy.2
  have hφ := lbPhi_rep (G := G) hζc hζr hs2
  have e : (fun y => lacTau (mobL Φ) y (Φ.lbTauI y (η y))) = η :=
    funext fun y => Φ.lacTau_lbTauI (lbSmall_hw hs y)
  have hφ' : IsRep η (lbPhi Φ hD hA G δ h0 hmono (lbPsi Φ hD hA G δ h0 hmono y)).1 := e ▸ hφ
  exact Subtype.ext (secRep_unique hφ' hr)

/-- **The block change of coordinates** at `u = id` for `ex' = φ^*ex`. -/
def lbChange : LacChange (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono) where
  Φ := lbPhi Φ hD hA G δ h0 hmono
  Ψ := lbPsi Φ hD hA G δ h0 hmono
  lvlΦ := lvl_lbSF hA G δ h0 hmono (lbcT Φ hD)
  lvlΨ := lvl_lbSF hA G δ h0 hmono (lbcTI Φ hD)
  W := lbW Φ hD hA G δ h0 hmono
  W' := lbW' Φ hD hA G δ h0 hmono
  isOpen_W := isOpen_lbW Φ hD hA G δ h0 hmono
  isOpen_W' := isOpen_lbW' Φ hD hA G δ h0 hmono
  zero_mem := zero_mem_lbW Φ hD hA G δ h0 hmono
  Φ_zero := lbPhi_zero Φ hD hA G δ h0 hmono
  mapsTo_Φ _ hx := ⟨hx.2.1, hx.2.2⟩
  mapsTo_Ψ y hy := by
    refine ⟨hy.2, ?_, ?_⟩
    · rw [lbPhi_lbPsi Φ hD hA G δ h0 hmono hy]; exact hy.1
    · rw [lbPhi_lbPsi Φ hD hA G δ h0 hmono hy]; exact hy.2
  left _ hx := lbPsi_lbPhi Φ hD hA G δ h0 hmono hx
  right _ hy := lbPhi_lbPsi Φ hD hA G δ h0 hmono hy
  M := lbMulN hA G δ h0 hmono Φ hD
  M' := lbMulN' hA G δ h0 hmono Φ hD
  inv := lbMulN_inv hA G δ h0 hmono Φ hD
  inv' := lbMulN_inv' hA G δ h0 hmono Φ hD

/-- **`lbChange` reads `τ` and `Γ` on the representatives.** -/
theorem lbChange_rep : LacRepMob Φ hA δ h0 hmono (lbChange Φ hD hA G δ h0 hmono) := by
  intro x hx η hc hr
  have hs := lbSmall_of_norm Φ hD hc hr hx.1
  refine ⟨lbSmall_hemi hs, lbSmall_unit hs, lb_isCont_tau Φ hc (lbSmall_hemi hs),
    lbPhi_rep (G := G) hc hr hs, fun ξ v hξ => ?_⟩
  have h := lb_isFormRep_N Φ hD (hA := hA) (G := G) hr hξ
  have e : (fun y => (lbGt Φ hD η y).comp (ξ y)) =
      fun y => (lacGam (mobL Φ) jStd (ncMU y) (η y)).comp (ξ y) :=
    funext fun y => by rw [lbGt_eq Φ hD (lbSmall_bump hs y)]; rfl
  exact e ▸ h

end Change

/-! ## The four propositions at every holomorphic automorphism -/

/-- **Memoir Propositions 4.7, 4.8, 4.23 and 4.25 at every holomorphic automorphism of `S²`**:
for every holomorphic automorphism `φ` (`GWMemoir.HolAutS2`) there are an atlas of `u = id` whose
discs lie in the charts for `id` and `φ`, glue data and the block change of coordinates
`lbChange`, for which `MobCentreProps` holds with `δ_n = n + 1`: the four propositions with
index `6` at the centre `φ`. -/
theorem hol_centre_props (Φ : HolAutS2) :
    ∃ (A : SectionAtlas (E := E2) sphere3 ncMU) (hA : DiscsInCharts A)
      (hD : DiscsInChartsAt Φ.φ A) (G : GlueData A),
      0 < s2RegRad A ∧
      MobCentreProps Φ hA hD G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono
        (lbChange Φ hD hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) := by
  obtain ⟨A, hA, hD⟩ := Φ.exists_atlas_aut
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  exact ⟨A, hA, hD, G, s2RegRad_pos A, mob_centre_props (by norm_num [s2EtaW8]) _
    (lbChange_rep Φ hD hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono)⟩

/-- **At every Möbius map `φ_l`, `l ≠ 1`**: `φ_l` is not an isometry, and the four propositions
hold with index `6` at the centre `φ_l`. -/
theorem mob_l_centre_props {l : ℝ} (hl : 0 < l) (h1 : l ≠ 1) :
    (∀ R : E3 ≃ₗᵢ[ℝ] E3, GWMemoir.mobS hl ≠ rotS R) ∧
    ∃ (A : SectionAtlas (E := E2) sphere3 ncMU) (hA : DiscsInCharts A)
      (hD : DiscsInChartsAt (GWMemoir.mobAut hl).φ A) (G : GlueData A),
      0 < s2RegRad A ∧
      MobCentreProps (GWMemoir.mobAut hl) hA hD G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono
        (lbChange (GWMemoir.mobAut hl) hD hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) :=
  ⟨fun R => mobS_ne_rotS hl h1 R, hol_centre_props (GWMemoir.mobAut hl)⟩

/-- **The composite `φ₂ ∘ φ₁` of two holomorphic automorphisms**, with inverse `ψ₁ ∘ ψ₂`. -/
def autTrans (Φ₁ Φ₂ : HolAutS2) : HolAutS2 where
  φ := Φ₂.φ ∘ Φ₁.φ
  ψ := Φ₁.ψ ∘ Φ₂.ψ
  smooth_φ := Φ₂.smooth_φ.comp Φ₁.smooth_φ
  smooth_ψ := Φ₁.smooth_ψ.comp Φ₂.smooth_ψ
  left y := by simp only [Function.comp_apply, Φ₂.left, Φ₁.left]
  right y := by simp only [Function.comp_apply, Φ₁.right, Φ₂.right]
  holo y v := by
    have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ₁.φ y :=
      (Φ₁.smooth_φ y).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ₂.φ (Φ₁.φ y) :=
      (Φ₂.smooth_φ _).mdifferentiableAt (by simp)
    rw [mfderiv_comp y h2 h1]
    simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
    rw [Φ₂.holo, Φ₁.holo]
    rfl

/-- The automorphism `ρ₁ ∘ φ_l ∘ ρ₂` for rotations `ρ₁`, `ρ₂` and `l > 0`. -/
abbrev rotMobRot {R₁ R₂ : E3 ≃ₗᵢ[ℝ] E3} (hR₁ : IsRot R₁) (hR₂ : IsRot R₂) {l : ℝ} (hl : 0 < l) :
    HolAutS2 :=
  autTrans (autTrans (rotAut hR₂) (GWMemoir.mobAut hl)) (rotAut hR₁)

lemma rotMobRot_φ {R₁ R₂ : E3 ≃ₗᵢ[ℝ] E3} (hR₁ : IsRot R₁) (hR₂ : IsRot R₂) {l : ℝ}
    (hl : 0 < l) : (rotMobRot hR₁ hR₂ hl).φ = rotS R₁ ∘ GWMemoir.mobS hl ∘ rotS R₂ :=
  rfl

/-- **At every `ρ₁ ∘ φ_l ∘ ρ₂`** (`ρ₁`, `ρ₂` rotations, `l > 0`), the four propositions hold with
index `6`. -/
theorem rot_mob_rot_centre_props {R₁ R₂ : E3 ≃ₗᵢ[ℝ] E3} (hR₁ : IsRot R₁) (hR₂ : IsRot R₂)
    {l : ℝ} (hl : 0 < l) :
    ∃ (A : SectionAtlas (E := E2) sphere3 ncMU) (hA : DiscsInCharts A)
      (hD : DiscsInChartsAt (rotMobRot hR₁ hR₂ hl).φ A) (G : GlueData A),
      0 < s2RegRad A ∧
      MobCentreProps (rotMobRot hR₁ hR₂ hl) hA hD G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono
        (lbChange (rotMobRot hR₁ hR₂ hl) hD hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) :=
  hol_centre_props _

end S2Hol

end GWMemoir
