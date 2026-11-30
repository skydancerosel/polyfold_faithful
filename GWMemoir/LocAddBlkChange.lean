import GWMemoir.LocAddBlkSecRep

/-!
# The block change of coordinates at `u = id` and Propositions 4.7, 4.8, 4.23, 4.25 at `φ_2`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102),
Propositions 4.7 (p. 102), 4.8 (p. 104), 4.23 (p. 118) and 4.25 (p. 121), on `sphere3`,
`Q = S²`, `J = jStd`, the radial local addition `ex`, `ex' = φ_l^*ex`.

With `Φ = lbSF lbcT`, `Ψ = lbSF lbcTI` (`GWMemoir.LocAddBlkSecRep`) and `r = lbR`, let
`W' = {y | ‖y‖ < r, ‖Ψ y‖ < r}` and `W = {x | ‖x‖ < r, ‖Φ x‖ < r, ‖Ψ (Φ x)‖ < r}`.

* `lbPsi_lbPhi`, `lbPhi_lbPsi`: `Ψ ∘ Φ = id` on `W` and `Φ ∘ Ψ = id` on `W'`, since `τ⁻¹ ∘ τ`
  and `τ ∘ τ⁻¹` are the identity on the hemispheres;
* **`lbChange`**: the change of coordinates (`GWMemoir.LacChange`) with the multipliers
  `N`, `N'` of `GWMemoir.LocAddBlkMul`;
* **`lbChange_rep`**: `lbChange` reads `τ` and `Γ` on the representatives (`LacRepMob`);
* **`mob_two_centre_props`**: `φ_2` is not an isometry, and there are an atlas, glue data and a
  change of coordinates for which `MobCentreProps` holds at `φ_2` (with `δ_n = n + 1`): the
  four propositions with index `6` at the centre `φ_2`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {l : ℝ} (hl : 0 < l) {A : SectionAtlas (E := E2) sphere3 ncMU}
  (hD : DiscsInChartsAt (mobAut hl).φ A) (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `W' = {y | ‖y‖ < r, ‖Ψ y‖ < r}`. -/
def lbW' : Set ((s2SecSc hA δ h0 hmono) 0) :=
  {y | ‖y.1‖ < lbR hl hD ∧ ‖(lbPsi hl hD hA G δ h0 hmono y).1‖ < lbR hl hD}

/-- `W = {x | ‖x‖ < r, ‖Φ x‖ < r, ‖Ψ (Φ x)‖ < r}`. -/
def lbW : Set ((s2SecSc hA δ h0 hmono) 0) :=
  {x | ‖x.1‖ < lbR hl hD ∧ ‖(lbPhi hl hD hA G δ h0 hmono x).1‖ < lbR hl hD ∧
    ‖(lbPsi hl hD hA G δ h0 hmono (lbPhi hl hD hA G δ h0 hmono x)).1‖ < lbR hl hD}

lemma continuous_lbPhi : Continuous (lbPhi hl hD hA G δ h0 hmono) :=
  (lvl_lbSF hA G δ h0 hmono (lbcT hl hD)).continuous

lemma continuous_lbPsi : Continuous (lbPsi hl hD hA G δ h0 hmono) :=
  (lvl_lbSF hA G δ h0 hmono (lbcTI hl hD)).continuous

lemma lb_continuous_norm : Continuous fun x : (s2SecSc hA δ h0 hmono) 0 => ‖x.1‖ :=
  continuous_subtype_val.norm

lemma isOpen_lbW' : IsOpen (lbW' hl hD hA G δ h0 hmono) :=
  (isOpen_lt (lb_continuous_norm hA δ h0 hmono) continuous_const).inter
    (isOpen_lt ((lb_continuous_norm hA δ h0 hmono).comp (continuous_lbPsi hl hD hA G δ h0 hmono))
      continuous_const)

lemma isOpen_lbW : IsOpen (lbW hl hD hA G δ h0 hmono) :=
  (isOpen_lt (lb_continuous_norm hA δ h0 hmono) continuous_const).inter
    ((isOpen_lt ((lb_continuous_norm hA δ h0 hmono).comp
      (continuous_lbPhi hl hD hA G δ h0 hmono)) continuous_const).inter
    (isOpen_lt ((lb_continuous_norm hA δ h0 hmono).comp
      ((continuous_lbPsi hl hD hA G δ h0 hmono).comp (continuous_lbPhi hl hD hA G δ h0 hmono)))
      continuous_const))

lemma lb_norm_zero : ‖((0 : (s2SecSc hA δ h0 hmono) 0)).1‖ = 0 := by
  have e : ((0 : (s2SecSc hA δ h0 hmono) 0)).1 = 0 := rfl
  rw [e, norm_zero]

lemma zero_mem_lbW : (0 : (s2SecSc hA δ h0 hmono) 0) ∈ lbW hl hD hA G δ h0 hmono := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lb_norm_zero]; exact lbR_pos hl hD
  · rw [lbPhi_zero, lb_norm_zero]; exact lbR_pos hl hD
  · rw [lbPhi_zero, lbPsi_zero, lb_norm_zero]; exact lbR_pos hl hD

/-- **`Ψ ∘ Φ = id` on `W`.** -/
theorem lbPsi_lbPhi {x : (s2SecSc hA δ h0 hmono) 0} (hx : x ∈ lbW hl hD hA G δ h0 hmono) :
    lbPsi hl hD hA G δ h0 hmono (lbPhi hl hD hA G δ h0 hmono x) = x := by
  obtain ⟨η, hc, hr⟩ := s2_exists_rep hA δ h0 hmono x
  have hs := lbSmall_of_norm hl hD hc hr hx.1
  have hτc := lb_isCont_tau hl hc (lbSmall_hemi hs)
  have hτr := lbPhi_rep (G := G) hc hr hs
  have hs2 := lbSmall_of_norm hl hD hτc hτr hx.2.1
  have hψ := lbPsi_rep (G := G) hτc hτr hs2
  have e : (fun y => (mobAut hl).lbTauI y (lacTau (mobL hl) y (η y))) = η :=
    funext fun y => (mobAut hl).lbTauI_lacTau (lbSmall_hemi hs y)
  have hψ' : IsRep η (lbPsi hl hD hA G δ h0 hmono (lbPhi hl hD hA G δ h0 hmono x)).1 := e ▸ hψ
  exact Subtype.ext (secRep_unique hψ' hr)

/-- **`Φ ∘ Ψ = id` on `W'`.** -/
theorem lbPhi_lbPsi {y : (s2SecSc hA δ h0 hmono) 0} (hy : y ∈ lbW' hl hD hA G δ h0 hmono) :
    lbPhi hl hD hA G δ h0 hmono (lbPsi hl hD hA G δ h0 hmono y) = y := by
  obtain ⟨η, hc, hr⟩ := s2_exists_rep hA δ h0 hmono y
  have hs := lbSmall_of_norm hl hD hc hr hy.1
  have hζc := lb_isCont_tauI hl hc (lbSmall_hw hs)
  have hζr := lbPsi_rep (G := G) hc hr hs
  have hs2 := lbSmall_of_norm hl hD hζc hζr hy.2
  have hφ := lbPhi_rep (G := G) hζc hζr hs2
  have e : (fun y => lacTau (mobL hl) y ((mobAut hl).lbTauI y (η y))) = η :=
    funext fun y => (mobAut hl).lacTau_lbTauI (lbSmall_hw hs y)
  have hφ' : IsRep η (lbPhi hl hD hA G δ h0 hmono (lbPsi hl hD hA G δ h0 hmono y)).1 := e ▸ hφ
  exact Subtype.ext (secRep_unique hφ' hr)

/-- **The block change of coordinates** at `u = id` for `ex' = φ_l^*ex`. -/
def lbChange : LacChange (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono) where
  Φ := lbPhi hl hD hA G δ h0 hmono
  Ψ := lbPsi hl hD hA G δ h0 hmono
  lvlΦ := lvl_lbSF hA G δ h0 hmono (lbcT hl hD)
  lvlΨ := lvl_lbSF hA G δ h0 hmono (lbcTI hl hD)
  W := lbW hl hD hA G δ h0 hmono
  W' := lbW' hl hD hA G δ h0 hmono
  isOpen_W := isOpen_lbW hl hD hA G δ h0 hmono
  isOpen_W' := isOpen_lbW' hl hD hA G δ h0 hmono
  zero_mem := zero_mem_lbW hl hD hA G δ h0 hmono
  Φ_zero := lbPhi_zero hl hD hA G δ h0 hmono
  mapsTo_Φ _ hx := ⟨hx.2.1, hx.2.2⟩
  mapsTo_Ψ y hy := by
    refine ⟨hy.2, ?_, ?_⟩
    · rw [lbPhi_lbPsi hl hD hA G δ h0 hmono hy]; exact hy.1
    · rw [lbPhi_lbPsi hl hD hA G δ h0 hmono hy]; exact hy.2
  left _ hx := lbPsi_lbPhi hl hD hA G δ h0 hmono hx
  right _ hy := lbPhi_lbPsi hl hD hA G δ h0 hmono hy
  M := lbMulN hA G δ h0 hmono hl hD
  M' := lbMulN' hA G δ h0 hmono hl hD
  inv := lbMulN_inv hA G δ h0 hmono hl hD
  inv' := lbMulN_inv' hA G δ h0 hmono hl hD

/-- **`lbChange` reads `τ` and `Γ` on the representatives.** -/
theorem lbChange_rep : LacRepMob hl hA δ h0 hmono (lbChange hl hD hA G δ h0 hmono) := by
  intro x hx η hc hr
  have hs := lbSmall_of_norm hl hD hc hr hx.1
  refine ⟨lbSmall_hemi hs, lbSmall_unit hs, lb_isCont_tau hl hc (lbSmall_hemi hs),
    lbPhi_rep (G := G) hc hr hs, fun ξ v hξ => ?_⟩
  have h := lb_isFormRep_N hl hD (hA := hA) (G := G) hr hξ
  have e : (fun y => (lbGt hl hD η y).comp (ξ y)) =
      fun y => (lacGam (mobL hl) jStd (ncMU y) (η y)).comp (ξ y) :=
    funext fun y => by rw [lbGt_eq hl hD (lbSmall_bump hs y)]; rfl
  exact e ▸ h

/-- **Memoir Propositions 4.7, 4.8, 4.23 and 4.25 at the centre `φ_2`**: `φ_2` is not an
isometry, and there are an atlas of `u = id` whose discs lie in the charts for `id` and `φ_2`,
glue data and the block change of coordinates `lbChange`, for which `MobCentreProps` holds with
`δ_n = n + 1`. -/
theorem mob_two_centre_props :
    (∀ R : E3 ≃ₗᵢ[ℝ] E3, mobS (two_pos : (0 : ℝ) < 2) ≠ rotS R) ∧
    ∃ (A : SectionAtlas (E := E2) sphere3 ncMU) (hA : DiscsInCharts A)
      (hD : DiscsInChartsAt (mobAut (two_pos : (0 : ℝ) < 2)).φ A) (G : GlueData A),
      0 < s2RegRad A ∧
      MobCentreProps two_pos hA hD G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono
        (lbChange two_pos hD hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) := by
  obtain ⟨A, hA, hD⟩ := (mobAut (two_pos : (0 : ℝ) < 2)).exists_atlas_aut
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  exact ⟨fun R => mobS_ne_rotS two_pos (by norm_num) R, A, hA, hD, G, s2RegRad_pos A,
    mob_centre_props (by norm_num [s2EtaW8]) _
      (lbChange_rep two_pos hD hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono)⟩

end GWMemoir
