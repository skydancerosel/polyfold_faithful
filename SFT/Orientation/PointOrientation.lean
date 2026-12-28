import SFT.Orientation.PointBall

/-!
# The orientations of the linearizations are continuous at the centre of a chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §6.4.

For the smooth points `p` near the centre of a chart the operator of the floor at `p` has an orientation, and `Λ_p`, `Γ_p` carry it to an orientation of the linearization `Df(p)` of the filled section.

* **`CentreSetup.hasPointOr`**: near the centre these orientations of `Df(p)` are continuous in `p`.
* **`centreContinuous_all`**: the orientations of the linearized operators are continuous near each smooth object whose building has one floor and no nodes.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open Fredholm EndSystem EndSystem.EndBundle Orientation SFT.Glue BuildingDisks NodedSurface ChartData Filler SecCoord Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype Shifted.dec Shifted.fin

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} {S : CentreSetup a 𝔉 bp hx}

/-! ## 1. The orientations near the centre -/

variable (S) in
/-- The orientations along the segments near the centre, for operators which are near to the operators of the floors. -/
theorem exists_segOr_radius (B : S.JBall) : ∃ r' > 0, ∀ {ν : S.ConOr} {z₀ z₁ : (KSrc S.T.i.X S.𝒜 S.h) 0}, z₀ ∈ (KSrc S.T.i.X S.𝒜 S.h).smooth → z₁ ∈ (KSrc S.T.i.X S.𝒜 S.h).smooth → ∀ hz : ∀ t, S.IsNearPt B.r r' (S.seg z₀ z₁ t), (∀ t, S.IsFloorPt ν (S.seg z₀ z₁ t)) →
    ∀ {L : ℝ → FredholmOp ((KSrc S.T.i.X S.𝒜 S.h) 0) S.Frm₀}, Continuous L → (∀ t, HasPt (hz t).mem (L t)) → SegOr z₀ z₁ (fun t => (hz t).mem) L := S.exists_isOrn_seg B

/-- The statement `HasPointOr` from a ball in which the conditions hold. -/
theorem hasPointOr_of_exists {B : S.JBall} {r' : ℝ} (hseg : ∀ {ν : S.ConOr} {z₀ z₁ : (KSrc S.T.i.X S.𝒜 S.h) 0}, z₀ ∈ (KSrc S.T.i.X S.𝒜 S.h).smooth → z₁ ∈ (KSrc S.T.i.X S.𝒜 S.h).smooth → ∀ hz : ∀ t, S.IsNearPt B.r r' (S.seg z₀ z₁ t), (∀ t, S.IsFloorPt ν (S.seg z₀ z₁ t)) →
      ∀ {L : ℝ → FredholmOp ((KSrc S.T.i.X S.𝒜 S.h) 0) S.Frm₀}, Continuous L → (∀ t, HasPt (hz t).mem (L t)) → SegOr z₀ z₁ (fun t => (hz t).mem) L)
    {ν : S.ConOr} {ρ : ℝ} (hρ : 0 < ρ) (h : ∀ p ∈ ball (kcen S.T.i.X S.𝒜 S.h) ρ, S.IsNearPt B.r r' p ∧ S.IsFloorPt ν p) {D : S.SmPts (ball (kcen S.T.i.X S.𝒜 S.h) ρ) → FredholmOp ((KSrc S.T.i.X S.𝒜 S.h) 0) S.Frm₀} (hD : Continuous D)
    (hDe : ∀ z, (D z).1 = fderiv ℝ S.f z.base) (hP : ∀ z, HasPt (h _ z.2.1).1.mem (D z)) : S.HasPointOr := by
  have hs : ∀ z : S.SmPts (ball (kcen S.T.i.X S.𝒜 S.h) ρ), _ := fun z => exists_segOr_ball (D := D) (cenPt hρ) z hseg h hD hP
  have k := exists_isOrn_ball (hO := fun p hp => (h p hp).1.mem) (D := D) (cenPt hρ) hD hP hs
  exact hasPointOr_of_ball (hO := fun p hp => (h p hp).1.mem) (D := D) hρ hD hDe hP k

variable (S) in
/-- **The orientations of the linearizations which correspond to the orientations of the floors are continuous near the centre.** -/
theorem hasPointOr (hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough) (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hA : S.T.i.X.AreaNear) : S.HasPointOr := by
  obtain ⟨B⟩ := S.nonempty_jBall
  obtain ⟨r', hr', hseg⟩ := S.exists_segOr_radius B
  obtain ⟨ν, ρ, hρ, hc, h, hP⟩ := S.exists_ball B hr' hd hF hsec hn hb hA
  have k := exists_family_ball (hO := fun p hp => (h p hp).1.mem) hc hP
  exact hasPointOr_of_exists hseg hρ h k.choose_spec.1 k.choose_spec.2.1 k.choose_spec.2.2

end CentreSetup

/-! ## 2. The continuity -/

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hX : a.S.A.X.PObj.IsTame) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hft : a.S.A.B.IsScFredholmSectionTame a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough)
  (hn : 2 ≤ n) (hb : 𝔉.IsBased bp)

/-- **The orientations of the linearized operators are continuous** near each smooth object whose building has one floor and no nodes. -/
theorem centreContinuous_all : CentreContinuous hd hX hF hft hsec hn hb :=
  centreContinuous hd hX hF hft hsec hn hb fun _ _ S hA => S.hasPointOr hd hF hsec hn hb hA

end SFT
