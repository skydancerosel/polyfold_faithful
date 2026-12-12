import GWMemoir.P1NCQReg
import GWMemoir.P1KerOnto

/-!
# Holomorphy and smoothness of a vector field of `S²` where `D f_id(0)` vanishes on a disc

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.23 (1) (p. 118) at `η = 0`, for `sphere3`, `u = id`, `J = jStd`.

Let `v` be an element of `H^{3,δ₀}_c(S², u*TS²)` representing the continuous section `ξ`, and
`i` a disc of the atlas.  If the disc blocks `(i, d, k)` of `D f_id(0) v` vanish, then, by
`GWMemoir.p1ncq_s2DF_disc` and the continuity of the derivative of the reading `c̃_i` of `ξ`
in the chart at the centre `z_i` (`GWMemoir.p1k_continuousOn`), `½ (L + J̃ L J̃) = 0` at every
point of `r² < 1/8`, `L = D c̃_i`, `J̃ = s2J jStd z_i`.  As `J̃ = b R` is constant
(`S2DegLin.s2J_rot_const`), `c̃_i` is holomorphic for the complex coordinate `ι_b` of the chart
there, hence smooth (`DifferentiableOn.contDiffOn`).

## Main results

* `p1ncw_contDiffOn_of_comm`: a function `ℝ² → ℝ²`, differentiable on an open set with a
  derivative commuting with `b R`, is smooth there;
* **`p1ncw_disc_dbar_zero`**: the vanishing of the blocks `(i, ·, ·)` of `D f_id(0) v` gives
  `½ (L + J̃ L J̃) = 0` on `r² < 1/8`;
* **`p1ncw_contDiffOn_disc`**: then `c̃_i` is smooth on the image of `r² < 1/8` in the chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Holomorphic functions of the plane are smooth -/

lemma p1ncw_iota_rho {b : ℝ} (hb : b ^ 2 = 1) (w : ℂ) : p1kIota b (p1nckRho b w) = w := by
  have h1 : b * (b * w.im) = w.im := by rw [← mul_assoc, ← sq, hb, one_mul]
  apply Complex.ext <;> simp [p1nckRho, p1kIota_apply, h1]

lemma p1ncw_rho_I {b : ℝ} (hb : b ^ 2 = 1) (w : ℂ) :
    p1nckRho b (Complex.I * w) = (b • s2Rot) (p1nckRho b w) := by
  apply p1kIota_injective hb
  rw [p1ncw_iota_rho hb, p1kIota_rot hb, p1ncw_iota_rho hb]

/-- **A function of the plane which is differentiable on an open set, with a derivative
commuting with `b R` (`b² = 1`), is smooth there.** -/
theorem p1ncw_contDiffOn_of_comm {c : E2 → E2} {U : Set E2} (hU : IsOpen U) {b : ℝ}
    (hb : b ^ 2 = 1) (hd : ∀ x ∈ U, DifferentiableAt ℝ c x)
    (hcomm : ∀ x ∈ U, fderiv ℝ c x ∘L (b • s2Rot) = (b • s2Rot) ∘L fderiv ℝ c x) :
    ContDiffOn ℝ ∞ c U := by
  set ι := p1kIota b
  set ρ := p1nckRho b
  set g : ℂ → ℂ := ι ∘ c ∘ ρ with hg
  set V : Set ℂ := ρ ⁻¹' U
  have hV : IsOpen V := hU.preimage ρ.continuous
  have hgd : DifferentiableOn ℂ g V := by
    intro w hw
    have hD : HasFDerivAt g (ι.comp ((fderiv ℝ c (ρ w)).comp ρ)) w :=
      ι.hasFDerivAt.comp w ((hd _ hw).hasFDerivAt.comp w ρ.hasFDerivAt)
    refine (p1k_cdiff_of_comm hD.differentiableAt fun v => ?_).1.differentiableWithinAt
    rw [hD.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    rw [p1ncw_rho_I hb]
    have e := congrArg (fun T : E2 →L[ℝ] E2 => T (ρ v)) (hcomm _ hw)
    simp only [ContinuousLinearMap.comp_apply] at e
    rw [e, p1kIota_rot hb]
  have hgc : ContDiffOn ℝ ∞ g V := (hgd.contDiffOn hV).restrict_scalars ℝ
  have hc : ContDiffOn ℝ ∞ (ρ ∘ g ∘ ι) U :=
    ρ.contDiff.comp_contDiffOn (hgc.comp ι.contDiff.contDiffOn fun x hx => by
      change ρ (ι x) ∈ U
      rw [p1nckRho_iota hb]; exact hx)
  refine hc.congr fun x _ => ?_
  change c x = ρ (ι (c (ρ (ι x))))
  rw [p1nckRho_iota hb, p1nckRho_iota hb]

/-! ## 2. The vanishing of `D f_id(0)` on a disc -/

section Disc

variable {B : SectionAtlas (E := E2) sphere3 ncMU} (hB : DiscsInCharts B) (G : GlueData B)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

lemma p1ncw_twS_eq (ξ : Section E2 sphere3) (i : Fin B.nd) (p : ℝ × ℝ) :
    (1 / 2 : ℝ) • p1ncoTwS ξ (B.center i) (sphere3.discPt (B.center i) (B.ε i) p) =
      p1kT (p1kR i p) (p1kL i ξ p) := by
  have e : extChartAt 𝓘(ℝ, E2) (B.center i) (sphere3.discPt (B.center i) (B.ε i) p) =
      sphere3.place (B.center i) (B.ε i) p := extChartAt_discPt sphere3_chartsOnto _ _ p
  unfold p1ncoTwS
  rw [p1kT_apply]
  erw [e]

include hB in
/-- **The vanishing of the disc blocks `(i, ·, ·)` of `D f_id(0) v`** gives `½ (L + J̃ L J̃) = 0`
at every point of `r² < 1/8`. -/
theorem p1ncw_disc_dbar_zero {ξ : Section E2 sphere3} (hc : IsContSection ncMU ξ)
    {v : (s2SecSc hB δ h0 hmono) 0} (hr : IsRep ξ v.1) (i : Fin B.nd)
    (hz : ∀ d k, (H.val ((s2DF jStd hB G δ h0 hmono v).1.1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] 0)
    {p : ℝ × ℝ} (hp : p ∈ discD) : p1kT (p1kR i p) (p1kL i ξ p) = 0 := by
  have hk : ∀ᵐ x ∂cyl, ∀ (k : Fin (Module.finrank ℝ E2)) (d : Fin 2), x ∈ discD →
      crd k (p1kT (p1kR i x) (p1kL i ξ x) (EuclideanSpace.single d 1)) = 0 := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun d => ?_
    filter_upwards [p1ncq_s2DF_disc hB G δ h0 hmono hc hr i d k, hz d k] with x h1 h2 hx
    rw [h2, p1ncw_twS_eq] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (discCut_pos hx).ne'
  have hae : ∀ᵐ x ∂cyl, x ∈ discD → p1kT (p1kR i x) (p1kL i ξ x) = 0 := by
    filter_upwards [hk] with x hx hxD
    exact p1k_eq_zero_of_crd fun k d => hx k d hxD
  rw [cyl_eq_vol_restrict, ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)] at hae
  have h : (fun p => p1kT (p1kR i p) (p1kL i ξ p)) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict discD]
      fun _ => 0 := by
    rw [EventuallyEq, ae_restrict_iff' isOpen_discD.measurableSet]
    filter_upwards [hae] with x hx hxD
    exact hx ((discD_sub.trans openStrip_sub) hxD) hxD
  exact Measure.eqOn_open_of_ae_eq h isOpen_discD (p1k_continuousOn hB δ h0 hmono hc hr i)
    continuousOn_const hp

include hB in
/-- **The reading of `ξ` in the chart at the centre is smooth on the image of `r² < 1/8`**
when the disc blocks `(i, ·, ·)` of `D f_id(0) v` vanish. -/
theorem p1ncw_contDiffOn_disc {ξ : Section E2 sphere3} (hc : IsContSection ncMU ξ)
    {v : (s2SecSc hB δ h0 hmono) 0} (hr : IsRep ξ v.1) (i : Fin B.nd)
    (hz : ∀ d k, (H.val ((s2DF jStd hB G δ h0 hmono v).1.1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] 0) :
    ContDiffOn ℝ ∞ (s2C (B.center i) ξ)
      (placeInv (X := sphere3) (B.center i) (B.ε i) ⁻¹' discD) := by
  have hε : B.ε i ≠ 0 := (B.ε_pos i).ne'
  obtain ⟨b, hb, hJ⟩ := S2DegLin.s2J_rot_const (B.center i)
  have hx : ∀ x ∈ placeInv (X := sphere3) (B.center i) (B.ε i) ⁻¹' discD,
      sphere3.place (B.center i) (B.ε i) (placeInv (X := sphere3) (B.center i) (B.ε i) x) = x :=
    fun x _ => place_placeInv _ hε x
  refine p1ncw_contDiffOn_of_comm
    (isOpen_discD.preimage (continuous_placeInv (X := sphere3) _ _)) hb (fun x hxD => ?_)
    (fun x hxD => ?_)
  · have h := (p1r_contDiffAt_s2C_place hB hc hr i hxD).differentiableAt one_ne_zero
    rwa [hx x hxD] at h
  · have h := p1k_comm_of_T (s2J_sq jStd _ _)
      (by rw [← p1kT_apply]; exact p1ncw_disc_dbar_zero hB G δ h0 hmono hc hr i hz hxD)
    simp only [p1kL, hx x hxD, hJ] at h
    exact h

end Disc

end GWMemoir
