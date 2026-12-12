import GWMemoir.P1NCQLev

/-!
# The linearization at the identity of `S²` in the charts of the discs

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.23 (1) (p. 118) at `η = 0`, on `sphere3`, `u = id`, `J = jStd`, with the radial
local addition, for an atlas whose discs lie in the charts of `S²`.

* **`p1ncq_s2DF_disc`**: for a continuous section `ξ` represented by `v`, the disc block
  `(i, d, k)` of `D f_u(0) v` is, almost everywhere, `β e_k*(½ p1ncoTwS ξ z_i (z_i(p)) e_d)`:
  the anti-linear part of the derivative of the reading of `ξ` in the chart at the centre.

The proof differentiates `t ↦ f_u(t ξ)` at `t = 0` (`GWMemoir.p1ncf2_hasDerivAt_qFu`) and
identifies the values of the derivative in `H^{2,δ₀}` with the pointwise derivatives
(`GWMemoir.p1ncf2_val_deriv`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {B : SectionAtlas (E := E2) sphere3 ncMU} (hB : DiscsInCharts B) (G : GlueData B)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The derivative at `t = 0` of `t ↦ β e_k*(f_u(t ξ)(z(p)) e_d)` read in the chart at `z`, where
the reading of `ξ` is differentiable. -/
lemma p1ncq_hasDerivAt_formAt (z : S2) (ε : ℝ) (ξ : Section E2 sphere3) (p : ℝ × ℝ)
    (hdiff : DifferentiableAt ℝ (s2C z ξ) (sphere3.place z ε p)) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) :
    HasDerivAt (fun t : ℝ => discCut p * crd k (formAt ncMU z (s2Fu jStd ncMU (t • ξ))
        (sphere3.discPt z ε p) (EuclideanSpace.single d 1)))
      (discCut p * crd k (((1 / 2 : ℝ) • p1ncoTwS ξ z (sphere3.discPt z ε p))
        (EuclideanSpace.single d 1))) 0 := by
  have key := p1ncf2_hasDerivAt_qFu ncM_localAddition z ξ
    (by rw [p1ncf2_qC_eq]; exact hdiff)
  have hpl : extChartAt 𝓘(ℝ, E2) z (sphere3.discPt z ε p) = sphere3.place z ε p :=
    extChartAt_discPt sphere3_chartsOnto _ _ p
  have eD : (1 / 2 : ℝ) • p1ncoTwS ξ z (sphere3.discPt z ε p) =
      (1 / 2 : ℝ) • (fderiv ℝ (S2Q.qC ncMU z ξ) (sphere3.place z ε p) +
        s2J jStd z (sphere3.place z ε p) ∘L
          fderiv ℝ (S2Q.qC ncMU z ξ) (sphere3.place z ε p) ∘L
            s2J jStd z (sphere3.place z ε p)) := by
    unfold p1ncoTwS
    rw [hpl, p1ncf2_qC_eq]
  rw [eD]
  exact ((discCut p) • ((crdL k).comp (ContinuousLinearMap.apply ℝ E2
    (EuclideanSpace.single d (1 : ℝ))))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) key

/-- **The disc rows of `D f_u(0)` at the identity of `S²`**: for a continuous section `ξ`
represented by `v`, the block `(i, d, k)` of `D f_u(0) v` is, almost everywhere,
`β(p) e_k*(½ p1ncoTwS ξ z_i (z_i(p)) e_d)`. -/
theorem p1ncq_s2DF_disc {ξ : Section E2 sphere3} (hc : IsContSection ncMU ξ)
    {v : (s2SecSc hB δ h0 hmono) 0} (hr : IsRep ξ v.1) (i : Fin B.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) :
    (H.val ((s2DF jStd hB G δ h0 hmono v).1.1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => discCut p * crd k (((1 / 2 : ℝ) • p1ncoTwS ξ (B.center i)
        (sphere3.discPt (B.center i) (B.ε i) p)) (EuclideanSpace.single d 1)) := by
  set π : (s2FibSc jStd hB δ h0 hmono) 0 →L[ℝ] H 2 (Neck.δ_nonneg δ h0 hmono 0) :=
    ((ContinuousLinearMap.proj (i, d, k)).comp (ContinuousLinearMap.fst ℝ _ _)).comp
      ((fibreBlocks B δ h0 hmono).levelSub (fibreSpace jStd B δ h0 hmono) 0).subtypeL with hπ
  have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h2 : HasFDerivAt (s2F jStd hB G δ h0 hmono) (s2DF jStd hB G δ h0 hmono)
      ((fun t : ℝ => t • v) 0) := by
    simp only [zero_smul]
    exact hasFDerivAt_s2F_zero jStd hB G δ h0 hmono
  have hd := (π.hasFDerivAt.comp _ h2).comp_hasDerivAt (0 : ℝ) h1
  have hball : ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ ball (0 : (s2SecSc hB δ h0 hmono) 0) (s2Rad jStd B) := by
    have hcont : Continuous fun t : ℝ => ‖t • v‖ := by fun_prop
    filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const
      (by simp only [zero_smul, norm_zero]; exact s2Rad_pos jStd B)] with t ht
    rwa [mem_ball, dist_zero_right]
  have hg : ∀ᶠ t in 𝓝 (0 : ℝ),
      (H.val (((π ∘ s2F jStd hB G δ h0 hmono) ∘ fun t : ℝ => t • v) t) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        formDiscRep B i d k (s2Fu jStd ncMU (t • ξ)) := by
    filter_upwards [hball] with t ht
    exact (s2F_rep_ball jStd hB G δ h0 hmono (hc.smul t) ht (hr.smul t)).1 i d k
  have hG : ∀ᵐ p ∂cyl, HasDerivAt
      (fun t : ℝ => formDiscRep B i d k (s2Fu jStd ncMU (t • ξ)) p)
      (discCut p * crd k (((1 / 2 : ℝ) • p1ncoTwS ξ (B.center i)
        (sphere3.discPt (B.center i) (B.ε i) p)) (EuclideanSpace.single d 1))) 0 := by
    filter_upwards [ae_disc_or_ext] with p hp
    rcases hp.2 with hpD | hpE
    · exact p1ncq_hasDerivAt_formAt (B.center i) (B.ε i) ξ p
        (s2C_hasFDerivAt B i ξ (B.ε_pos i).ne' fun l =>
          ((exists_discC1U sphere3_chartsOnto contMDiff_ncMU hB δ h0 hmono hc hr i
            l).some.cU_deriv hpD).1).1 d k
    · have h0' := discCut_eq_zero (not_mem_closedDisc_of_extD hpE)
      have hz : ∀ ζ : Form E2 sphere3, formDiscRep B i d k ζ p = 0 := fun ζ => by
        simp [formDiscRep, h0']
      simp only [hz, h0', zero_mul]
      exact hasDerivAt_const _ _
  exact p1ncf2_val_deriv hd hg hG
