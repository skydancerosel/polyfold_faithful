import GWMemoir.AtlasIndBase
import GWMemoir.NodeQBase
import GWMemoir.NcAnyBase

/-!
# An almost complex structure on `Q`, read in the chart at `q`, as data `NcAnyData`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.2 (p. 102) and p. 114
(the complex transport `Γ(w, u) = ½ (1 − J(w) J(u))`), for a target manifold `Q` and a smooth
almost complex structure `J` on `Q`.

Read in the chart `φ_q` at `q` and translated by `c = φ_q(q)`, `J` is the field
`J^q(v) = Γ_{y→q} J(y) Γ_{q→y}` at `y = exp_q(v) = φ_q⁻¹(c + v)` (`saQJq`, through `qJMat`),
defined for `‖v‖ < r_q`.  It is smooth there (`contDiffAt_saQJq`) with square `−1`
(`saQJq_sq`).

## The extension

Let `ρ > 0` be so small that `2ρ < r_q` and `‖J^q(v) − J^q(0)‖ < 1 / (‖J^q(0)‖ + 1)` for
`‖v‖ < 2ρ`.  With a smooth bump `θ` equal to `1` on `‖v‖ ≤ ρ` and to `0` on `‖v‖ ≥ 2ρ`, the field
`J̃(v) = J^q(θ(v) v)` is smooth on all of `E` with square `−1`, so it is an almost complex structure
on `E`; it agrees with `J^q` on the ball of radius `ρ`, and `Γ(w, u) = ½ (1 − J̃(w) J̃(u))` is
invertible for all `w, u`, since `‖1 − Γ(w, u)‖ < 1` (`saQ_exists_ext`).  No Cayley transform is
needed: the square `−1` is inherited from `J^q` through the reparametrization `v ↦ θ(v) v`.

## Main results

* **`saQExt`**, **`saQExtRad`**: the data `NcAnyData E` and the radius `ρ`, with
  `0 < ρ < r_q` (`saQExtRad_pos`, `saQExtRad_lt`) and `J̃ = J^q` on the ball of radius `ρ`
  (`saQExt_J`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  (J : AlmostComplexStructure E Q) (q : Q)

/-! ## 1. `J` read in the chart at `q` -/

/-- **`J` read in the chart at `q`, translated by `φ_q(q)`**: `J^q(v) = qJMat J q (exp_q v)`. -/
def saQJq (v : E) : E →L[ℝ] E := qJMat J q (nodeQ_exp q v)

variable {J q}

/-- `J^q(v)² = −1` for `‖v‖ < r_q`. -/
lemma saQJq_sq {v : E} (hv : ‖v‖ < nodeQ_r E q) :
    saQJq J q v ∘L saQJq J q v = -ContinuousLinearMap.id ℝ E := by
  set y := nodeQ_exp q v
  have hy : y ∈ (extChartAt 𝓘(ℝ, E) q).source := nodeQ_exp_mem_source hv
  have hyy : y ∈ (extChartAt 𝓘(ℝ, E) y).source := mem_extChartAt_source y
  ext w : 1
  have h1 : ∀ x : E, tangentCoordChange 𝓘(ℝ, E) q y y (tangentCoordChange 𝓘(ℝ, E) y q y x) = x :=
    fun x => by
      rw [tangentCoordChange_comp ⟨⟨hyy, hy⟩, hyy⟩, tangentCoordChange_self hyy]
  have h2 : ∀ x : E, tangentCoordChange 𝓘(ℝ, E) y q y (tangentCoordChange 𝓘(ℝ, E) q y y x) = x :=
    fun x => by
      rw [tangentCoordChange_comp ⟨⟨hy, hyy⟩, hy⟩, tangentCoordChange_self hy]
  have hJ : ∀ x : E, J.J y (J.J y x) = -x := fun x =>
    congrArg (fun T : E →L[ℝ] E => T x) (J.sq y)
  simp only [saQJq, qJMat, ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply]
  change tangentCoordChange 𝓘(ℝ, E) y q y (J.J y (tangentCoordChange 𝓘(ℝ, E) q y y
    (tangentCoordChange 𝓘(ℝ, E) y q y (J.J y (tangentCoordChange 𝓘(ℝ, E) q y y w))))) = -w
  rw [h1, hJ, map_neg, h2]

/-- `J^q` is smooth on `‖v‖ < r_q`. -/
lemma contDiffAt_saQJq {v : E} (hv : ‖v‖ < nodeQ_r E q) :
    ContDiffAt ℝ ∞ (saQJq J q) v := by
  have h := (contMDiffAt_qJMat J (nodeQ_exp_mem_source hv)).comp v (nodeQ_contMDiffAt_exp hv)
  exact contMDiffAt_iff_contDiffAt.1 h

/-! ## 2. The extension to `E` -/

/-- `Γ` is invertible when both structures are close to one with square `−1`. -/
lemma isUnit_gammaFlat_of_near (acs : AlmostComplexStructure E E) (J₀ : E →L[ℝ] E)
    (hJ0 : J₀ * J₀ = -1) {w u : E} (hw : ‖acs.J w - J₀‖ < 1 / (‖J₀‖ + 1))
    (hu : ‖acs.J u - J₀‖ < 1 / (‖J₀‖ + 1)) : IsUnit (gammaFlat acs w u) := by
  set A := acs.J w
  set B := acs.J u
  have hG : gammaFlat acs w u = (1 / 2 : ℝ) • (1 - A * B) := by
    simp only [gammaFlat, complexPart, ContinuousLinearMap.id_comp]
    rfl
  have hX : 1 + A * B = J₀ * (B - J₀) + (A - J₀) * J₀ + (A - J₀) * (B - J₀) := by
    have e : 1 + A * B = (J₀ * (B - J₀) + (A - J₀) * J₀ + (A - J₀) * (B - J₀)) +
        (1 + J₀ * J₀) := by noncomm_ring
    rw [e, hJ0, add_neg_cancel, add_zero]
  set n := ‖J₀‖
  set ε := 1 / (n + 1)
  have hn : 0 ≤ n := norm_nonneg _
  have hε1 : ε * (n + 1) = 1 := by
    simp only [ε]; field_simp
  have hε0 : 0 < ε := by positivity
  have hεle : ε ≤ 1 := by
    simp only [ε]; rw [div_le_one (by positivity)]; linarith
  have ha := norm_nonneg (A - J₀)
  have hb := norm_nonneg (B - J₀)
  have hbound : ‖J₀ * (B - J₀) + (A - J₀) * J₀ + (A - J₀) * (B - J₀)‖ < 2 := by
    calc ‖J₀ * (B - J₀) + (A - J₀) * J₀ + (A - J₀) * (B - J₀)‖
        ≤ n * ‖B - J₀‖ + ‖A - J₀‖ * n + ‖A - J₀‖ * ‖B - J₀‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (norm_mul_le _ _))
      _ ≤ n * ε + ε * n + ε * ε := by gcongr
      _ < 2 := by nlinarith
  have ht : ‖(1 : E →L[ℝ] E) - gammaFlat acs w u‖ < 1 := by
    have e : (1 : E →L[ℝ] E) - gammaFlat acs w u = (1 / 2 : ℝ) • (1 + A * B) := by
      rw [hG]; module
    rw [e, norm_smul, hX]
    have : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
    rw [this]; linarith
  have h := (Units.oneSub ((1 : E →L[ℝ] E) - gammaFlat acs w u) ht).isUnit
  rwa [Units.val_oneSub, sub_sub_cancel] at h

variable (J q) in
/-- **The extension**: there are `0 < ρ < r_q` and data `NcAnyData E` whose structure is `J^q` on
the ball of radius `ρ`. -/
theorem saQ_exists_ext :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < nodeQ_r E q ∧ ∃ D : NcAnyData E,
      ∀ v : E, ‖v‖ < ρ → D.acs.J v = saQJq J q v := by
  set r := nodeQ_r E q
  have hr : 0 < r := nodeQ_r_pos q
  set J₀ := saQJq J q 0
  have hJ0 : J₀ * J₀ = -1 := saQJq_sq (by rw [norm_zero]; exact hr)
  have hcont : ContinuousAt (saQJq J q) 0 :=
    (contDiffAt_saQJq (by rw [norm_zero]; exact hr)).continuousAt
  have hε : (0 : ℝ) < 1 / (‖J₀‖ + 1) := by positivity
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.continuousAt_iff.1 hcont _ hε
  set ρ := min ρ₁ r / 2
  have hρ : 0 < ρ := by positivity
  have hρ2 : 2 * ρ ≤ min ρ₁ r := by simp only [ρ]; linarith
  let θ : ContDiffBump (0 : E) := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  set ψ : E → E := fun v => θ v • v
  have hψ : ∀ v, ‖ψ v‖ < 2 * ρ := fun v => by
    by_cases h : 2 * ρ ≤ ‖v‖
    · have : θ v = 0 := θ.zero_of_le_dist (by rwa [dist_zero_right])
      simp only [ψ, this, zero_smul, norm_zero]; linarith
    · rw [not_le] at h
      calc ‖ψ v‖ = θ v * ‖v‖ := by
            simp only [ψ, norm_smul, Real.norm_of_nonneg θ.nonneg]
        _ ≤ 1 * ‖v‖ := by gcongr; exact θ.le_one
        _ < 2 * ρ := by rw [one_mul]; exact h
  have hψr : ∀ v, ‖ψ v‖ < r := fun v =>
    (hψ v).trans_le (hρ2.trans (min_le_right _ _))
  have hψ1 : ∀ v, ‖ψ v‖ < ρ₁ := fun v =>
    (hψ v).trans_le (hρ2.trans (min_le_left _ _))
  have hψc : ContDiff ℝ ∞ ψ := θ.contDiff.smul contDiff_id
  let acs : AlmostComplexStructure E E :=
    { J := fun v => saQJq J q (ψ v)
      sq := fun v => saQJq_sq (hψr v)
      smooth := fun v => by
        rw [inTangentCoordinates_model_space]
        exact contMDiffAt_iff_contDiffAt.2
          ((contDiffAt_saQJq (hψr v)).comp v hψc.contDiffAt) }
  have hnear : ∀ v, ‖acs.J v - J₀‖ < 1 / (‖J₀‖ + 1) := fun v => by
    have h := hball (x := ψ v) (by rw [dist_zero_right]; exact hψ1 v)
    rwa [dist_eq_norm] at h
  refine ⟨ρ, hρ, ?_, ⟨acs, fun w u => isUnit_gammaFlat_of_near acs J₀ hJ0 (hnear w)
    (hnear u)⟩, fun v hv => ?_⟩
  · have : min ρ₁ r ≤ r := min_le_right _ _
    simp only [ρ]; linarith
  · have h1 : θ v = 1 := θ.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right]; exact hv.le)
    change saQJq J q (θ v • v) = _
    rw [h1, one_smul]

variable (J q)

/-- The radius `ρ` of the extension. -/
def saQExtRad : ℝ := (saQ_exists_ext J q).choose

/-- **The extension `J̃` of `J^q` to `E`**, with `Γ` invertible. -/
def saQExt : NcAnyData E := (saQ_exists_ext J q).choose_spec.2.2.choose

lemma saQExtRad_pos : 0 < saQExtRad J q := (saQ_exists_ext J q).choose_spec.1

lemma saQExtRad_lt : saQExtRad J q < nodeQ_r E q := (saQ_exists_ext J q).choose_spec.2.1

/-- **`J̃ = J^q` on the ball of radius `ρ`.** -/
lemma saQExt_J {v : E} (hv : ‖v‖ < saQExtRad J q) : (saQExt J q).acs.J v = saQJq J q v :=
  (saQ_exists_ext J q).choose_spec.2.2.choose_spec v hv

end GWMemoir
