import SFT.Building.PubBuilding
import SFT.Building.PubBuildingIff
import SFT.Building.NeckSides

/-!
# Holomorphic maps read in the coordinate of a neck

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.  A coordinate `W` with values in `{‖c‖ < ‖z‖ < 1}`, or in the disc if `c = 0`, gives
polar coordinates on a cylinder `(0, l) × S¹`, `l = -log ‖c‖ / 2π`, or on a half-cylinder.

* `holStrip_polar_of`: the polar coordinates are holomorphic, also if the coordinate has no centre.
* `BuildingData.IsPubBuilding.isJCyl_neck`: a building read in these coordinates is a holomorphic cylinder.
* `BuildingData.IsPubBuilding.area_neck_le`: its area over a circle's strip is at most the area of the building.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General NodalSurface SmallDiskStructure SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

/-- **Polar coordinates in a holomorphic coordinate** which need not have a centre are holomorphic. -/
theorem holStrip_polar_of {Z : NodalSurface 0} {W : OpenPartialHomeomorph Z.S ℂ} (hW : P1soHolChart Z W) {p : ℝ × ℝ} (hp : expPolar p ∈ W.target) : HolStrip Z.j (fun q => W.symm (expPolar q)) p := by
  set y := W.symm (expPolar p) with hy
  have hys : y ∈ W.source := W.map_target hp
  have hφ : (NodedSurface.ofNodal Z).IsHolChart (shiftChart W (-expPolar p)) y :=
    P1soHolChart.isHolChart (isHol_shiftChart hW _) (by rw [shiftChart_source]; exact hys) (by rw [shiftChart_apply, hy, W.right_inv hp, add_neg_cancel])
  have hys' : y ∈ (shiftChart W (-expPolar p)).source := hφ.1
  have e0 : (fun q => W.symm (expPolar q)) = fun q => (shiftChart W (-expPolar p)).symm (expPolar q - expPolar p) := funext fun q => by rw [shiftChart_symm, sub_neg_eq_add, sub_add_cancel]
  have hs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (fun q => W.symm (expPolar q)) p := (hW.smooth_symm _ hp).comp p GWMemoir.contDiff_expPolar.contMDiff.contMDiffAt
  have h1 := hφ.hasMFDerivAt_symm hys'
  rw [hφ.2.1, ← sub_self (expPolar p)] at h1
  have h2 : HasFDerivAt (fun q => expPolar q - expPolar p) (expPolar p • areaPLin) p := (areaP_hasFDerivAt_expPolar p).sub_const _
  have key : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (fun q => W.symm (expPolar q)) p = ((NodedSurface.ofNodal Z).vec (shiftChart W (-expPolar p)) y).comp (expPolar p • areaPLin) := by
    rw [e0]
    have h3 := HasMFDerivAt.comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, E2)) (g := (shiftChart W (-expPolar p)).symm) (f := fun q => expPolar q - expPolar p) p h1 h2.hasMFDerivAt
    exact h3.mfderiv
  have e : ∀ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (fun q => W.symm (expPolar q)) p : ℝ × ℝ →L[ℝ] E2) v = (NodedSurface.ofNodal Z).vec (shiftChart W (-expPolar p)) y (expPolar p * areaPLin v) := fun v => by rw [key]; rfl
  refine ⟨hs, (e _).trans (Eq.trans ?_ (congrArg _ (e _)).symm)⟩
  refine Eq.trans (congrArg _ ?_) (hφ.J_vec hys' _).symm
  rw [areaPLin_apply, areaPLin_apply]
  push_cast; ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {m : ℕ} {H : StableHamiltonian E Q m} {J : H.CompatibleJ} [T2Space Q]

theorem expPolar_ne_zero (p : ℝ × ℝ) : expPolar p ≠ 0 := norm_pos_iff.1 (by rw [GWMemoir.norm_expPolar]; exact Real.exp_pos _)

namespace BuildingData.IsPubBuilding

variable {Z : NodalSurface 0} {B : BuildingData H (NodedSurface.ofNodal Z)} (hB : B.IsPubBuilding J) {W : OpenPartialHomeomorph Z.S ℂ} (hW : P1soHolChart Z W) {I : Set ℝ}
  (hI : ∀ p : ℝ × ℝ, p.1 ∈ I → expPolar p ∈ W.target ∧ W.symm (expPolar p) ∉ B.punct)
include hB hW hI

/-- **A building read in the coordinate of a neck** is a holomorphic cylinder. -/
theorem isJCyl_neck : IsJCyl J I (fun p => B.a (W.symm (expPolar p))) (fun p => B.u (W.symm (expPolar p))) :=
  isJCyl_of_curveHol (fun p hp => (hB.cylHol (hI p hp).2).strip (holStrip_polar_of hW (hI p hp).1)) (fun s t => by rw [expPolar_add_one]) fun s t => by rw [expPolar_add_one]

/-- **The area of a part of a neck** is at most the area of the building. -/
theorem area_neck_le [CompactSpace Q] (hm : 2 ≤ m) (δ : WeightSequence J) (hn : ∀ p : ℝ × ℝ, p.1 ∈ I → W.symm (expPolar p) ∉ General.nodalPts Z) {s₁ s₂ : ℝ} (hs : Ioo s₁ s₂ ⊆ I) (τ : ℝ) :
    ∫ q in Icc s₁ s₂ ×ˢ Icc τ (τ + 1), cylOm H (fun p => B.u (W.symm (expPolar p))) q ≤ (NodedSurface.ofNodal Z).surfaceIntegral (pullOm H.om B.u) := by
  have e : (Icc s₁ s₂ ×ˢ Icc τ (τ + 1) : Set (ℝ × ℝ)) =ᵐ[volume] Ioo s₁ s₂ ×ˢ Ioo τ (τ + 1) := Measure.set_prod_ae_eq Ioo_ae_eq_Icc.symm Ioo_ae_eq_Icc.symm
  rw [setIntegral_congr_set e]
  have h0 : ∀ p ∈ Ioo s₁ s₂ ×ˢ Ioo τ (τ + 1), p.1 ∈ I := fun p hp => hs hp.1
  have hJ := hB.isJCyl_neck hW hI
  refine (hB.isBuilding hm δ).setIntegral_cylOm_le (fun o => (δ.δ 0).pos o) J (fun x hx _ => hB.hol x hx) (κ := fun p => W.symm (expPolar p)) (isOpen_Ioo.prod isOpen_Ioo)
    (fun p hp => (holStrip_polar_of hW (hI p (h0 p hp)).1).1.mdifferentiableAt (by simp)) (fun p hp q hq hpq => ?_) (fun p hp => ⟨(hI p (h0 p hp)).2, hn p (h0 p hp)⟩) fun p hp => ?_
  · obtain ⟨e1, k, e2⟩ := expPolar_injOn (W.symm.injOn (hI p (h0 p hp)).1 (hI q (h0 q hq)).1 hpq)
    have b1 := hp.2; have b2 := hq.2
    have b3 : (-1 : ℝ) < k := by have := b1.1; have := b2.2; linarith
    have b4 : (k : ℝ) < 1 := by have := b1.2; have := b2.1; linarith
    have b5 : k = 0 := by
      have c1 : (-1 : ℤ) < k := by exact_mod_cast b3
      have c2 : k < 1 := by exact_mod_cast b4
      omega
    exact Prod.ext e1 (by rw [e2, b5]; simp)
  · obtain ⟨D, hD, -, -, h4⟩ := hJ.jeq (p := p) (h0 p hp)
    have h5 := om_nonneg_J J (B.u (W.symm (expPolar p))) (D (0, 1)) (fderiv ℝ (fun p => B.a (W.symm (expPolar p))) p (0, 1))
    change 0 ≤ H.om (B.u (W.symm (expPolar p))) ![(dPl (fun p => B.u (W.symm (expPolar p))) p (1, 0) : E), (dPl (fun p => B.u (W.symm (expPolar p))) p (0, 1) : E)]
    rw [← hD, h4]
    have h6 : ∀ x y : E, H.om (B.u (W.symm (expPolar p))) ![x, y] = -H.om (B.u (W.symm (expPolar p))) ![y, x] := fun x y => two_swap _ _ _
    rw [h6, ← twoL_apply, ← map_neg, twoL_apply]
    refine h5.trans_eq (congrArg (fun x : E => H.om (B.u (W.symm (expPolar p))) ![D (0, 1), x]) ?_)
    rw [neg_sub, neg_smul, sub_neg_eq_add, add_comm]

end BuildingData.IsPubBuilding

end SFT
