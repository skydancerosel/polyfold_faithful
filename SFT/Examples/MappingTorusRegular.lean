import SFT.Examples.MappingTorusKernel
import SFT.Invariance.ThreePointChart

/-!
# Regularity of the spheres with three ends in the mapping torus

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 9 and 12; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.7.

Let `Q` be the mapping torus of a hyperbolic matrix `A ∈ SL(2, ℤ)` with the stable Hamiltonian structure `(dt, dx ∧ dy)` and the almost complex structure `J e_U = e^{-2μt} e_S`.

* **`EigenBasis.isInGeneralPositionAt`**: a holomorphic sphere in `ℝ × Q` with one floor, without nodes, with three special points of which at least one is a puncture, with area different from `0` and with the index number `1`, is in general position for the section `∂̄_J̃` without a perturbation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff MatrixGroups
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.GroupoidalCategory Polyfold.GCT ChartData Building SFT.Perturbation SFT.Perturbation.Change StrongPolyfoldBundle EndSystem.EndBundle SFT.Filler
open SFT.Fredholm (Ambient tanMap)

variable {A : SL(2, ℤ)} (e : EigenBasis A)

namespace EigenBasis

variable {δ : WeightSequence e.mappingTorusJ}

/-- A holomorphic map with area different from `0` has a point where `ω` does not vanish. -/
theorem exists_pullOm_ne {S : NodedSurface} [ConnectedSpace S.S] {B : BuildingData (mappingTorusSH A) S} {x : S.S} (hx : B.area x ≠ 0) {P : Set S.S} (hP : P.Finite) : ∃ y ∉ P, ∃ v, pullOm (mappingTorusSH A).om B.u y v (S.j.J y v) ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : B.area x = S.surfaceIntegral (pullOm (mappingTorusSH A).om B.u) := by
    rw [BuildingData.area, PreconnectedSpace.connectedComponent_eq_univ, indicator_univ]
  have halt : ∀ x a, pullOm (mappingTorusSH A).om B.u x a a = 0 := fun x a => pullOm_self a
  have h2 : 0 ≤ S.surfaceIntegral (pullOm (mappingTorusSH A).om B.u) := surfaceIntegral_nonneg (X := S.conn) halt hP fun z hz v => (h z hz v).ge
  have h3 : 0 ≤ S.conn.surfaceIntegral fun z => (-1 : ℝ) • pullOm (mappingTorusSH A).om B.u z := surfaceIntegral_nonneg (X := S.conn) (fun x a => (congrArg ((-1 : ℝ) * ·) (halt x a)).trans (mul_zero _)) hP fun z hz v => by
    have h4 := h z hz v
    change 0 ≤ (-1 : ℝ) * pullOm (mappingTorusSH A).om B.u z v (S.j.J z v)
    rw [h4, mul_zero]
  have h5 : S.conn.surfaceIntegral (fun z => (-1 : ℝ) • pullOm (mappingTorusSH A).om B.u z) = -1 * S.surfaceIntegral (pullOm (mappingTorusSH A).om B.u) := surfaceIntegral_smul _ _
  rw [h5] at h3
  exact hx (h1.trans (le_antisymm (by linarith) h2))

set_option maxHeartbeats 1000000 in
/-- **The kernel at the centre of a chart.** -/
theorem fldV_eq_zero {X : ChartData δ} (hc : X.IsCurveCentre) [ConnectedSpace X.Srf.S] (hp : X.B.punct.Nonempty) {x₀ : X.Srf.S} (ha : X.B.area x₀ ≠ 0) (𝒜 : Ambient e.mappingTorusJ (emC X.L)) (u : X.Var 0) (hu : X.IsKerVec 𝒜 (X.dVar u)) (h2 : (X.dVar u).2 = 0) :
    ∀ y ∉ X.B.punct, X.fldV u y = 0 := fun y hy => by
  have hpts : ∀ y, y ∉ X.B.punct → y ∉ (endSystem δ X.hB).pts := fun y hy h => ((mem_pts_iff X.hB).1 h).elim hy fun h => by
    obtain ⟨p, hp, -⟩ := h
    rw [hc.nodes] at hp; exact hp.elim
  have hs := center_smooth_of_isLevel hc.level
  have hker := hu.linV_eq_zero h2
  exact e.fldA_eq_zero 𝒜 hc.nodes hc.level hp (exists_pullOm_ne ha (endSystem δ X.hB).finite_pts) (fun y hy => e.exists_isLift 𝒜 hc.level hc.holo (fun y hy => aP_fld_free hc.nodes 𝒜 hs hy u) hker hy)
    (X.A.nonempty 0) (fun z hz => hpts z (X.A.off 0 z hz)) (sum_fld_anchor hs 0 u) y (hpts y hy)

variable [HasProperEmbedding E3 (MappingTorus A)] {R : CRRep δ}

set_option maxHeartbeats 1000000 in
/-- **Spheres with three ends in the mapping torus are regular.** -/
theorem isInGeneralPositionAt (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {α : Building (mappingTorusSH A) 3 (δ.δ 0).δ} (h3 : α.IsThreePointSphere) (htop : α.data.top = 0) (hl : ∀ m, α.IsLevel δ m) (hh : α.IsHolomorphic)
    (hd : α.HasIndexNumber hl 1) (hp : α.data.punct.Nonempty) {x₀ : α.dom.S} (harea : α.data.area x₀ ≠ 0) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) :
    IsInGeneralPositionAt R.F (zeroMultisection R.S.A) (R.S.A.X.PObj.levelVal 1 x) := by
  refine h3.isInGeneralPositionAt hR le_rfl htop hl hh hd hx fun X f hc 𝒜 u hu h2 => ?_
  have := h3.conn
  have hconn : ConnectedSpace X.Srf.S := f.φ.φ.surjective.connectedSpace f.φ.φ.continuous
  have hpX : X.B.punct.Nonempty := hp.imp' f.φ.φ fun p hp => (Set.ext_iff.1 (f.rel.punct.symm.trans (BuildingData.punct_pull (B := (bld X.hB).data) (e := f.φ))) p).1 hp
  have ha : X.B.area (f.φ.φ x₀) ≠ 0 := fun h => harea ((f.area le_rfl (fun o => (δ.δ 0).pos o) x₀).symm.trans h)
  exact e.fldV_eq_zero hc hpX ha 𝒜 u hu h2

end EigenBasis

end SFT
