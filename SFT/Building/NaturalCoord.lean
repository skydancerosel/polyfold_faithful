import SFT.Building.NaturalFamily
import SFT.Building.PiecesNearCoord

/-!
# The natural discs on a sphere with two punctures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 (trivial cylinders) and 8 (small disc structures).

* **`BuildingFamily.IsNat.exists_isCoordDiscs`**: in a natural family the discs at the two special points of a sphere with exactly two special points are the coordinate discs `{|w| ≤ r₁}`, `{|w| ≥ r₂}` of one
  coordinate `w` with values in `ℂ`. Additional points on the sphere play no role.
* **`BuildingFamily.IsNat.exists_isCoordDiscs_of_cyl`**: in particular on every trivial cylinder.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0}

/-- Coordinates on a component of the piece `Y c` are coordinates on the disjoint union. -/
theorem isCylCoord_sigma {c : I} {a b : (Y c).S} {φ φ' : OpenPartialHomeomorph (Y c).S ℂ} (h : (NodedSurface.ofNodal (Y c)).IsCylCoord a b φ φ') :
    (NodedSurface.sigma Y).IsCylCoord ⟨c, a⟩ ⟨c, b⟩ (sigmaChart c φ) (sigmaChart c φ') := by
  refine ⟨sigmaChart_isHolChart c φ h.pos, sigmaChart_isHolChart c φ' h.neg, (sigmaChart_target c φ).trans h.target, (sigmaChart_target c φ').trans h.target', ?_, fun w hw => ?_⟩
  · have hi : Injective (Sigma.mk (β := fun c => (Y c).S) c) := sigma_mk_injective
    have h1 : φ.source = connectedComponent a \ {b} := h.source
    rw [sigmaChart_source, h1, image_sdiff hi, image_singleton]
    exact congrArg (· \ _) (connectedComponent_sigma (M := fun c => (Y c).S) c a).symm
  · rw [sigmaChart_symm, sigmaChart_symm]; exact congrArg _ (h.inv w hw)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {B : BuildingData H (NodedSurface.sigma Y)} {P F : Set (NodedSurface.sigma Y).S}

/-- **The discs on a sphere with exactly two special points** `x`, `z₁` are coordinate discs, in every natural family. -/
theorem BuildingFamily.IsNat.exists_isCoordDiscs {𝓕 : BuildingFamily B P F} {ρ : ℝ} (h : 𝓕.IsNat ρ) {x z₁ : (NodedSurface.sigma Y).S} (hx : x ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts)
    (hz : z₁ ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) (hne : x ≠ z₁) (hs : SimplyConnectedSpace (connectedComponent x)) (hS : B.special ∩ connectedComponent x = {x, z₁}) :
    ∃ (φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (d₁ d₂ : ℝ × ℝ), (NodedSurface.sigma Y).IsCylCoord x z₁ φ φ' ∧ IsCoordDiscs 𝓕.𝔅 x z₁ φ φ' d₁ d₂ := by
  obtain ⟨c, a⟩ := x
  have hzc : z₁ ∈ connectedComponent (⟨c, a⟩ : (NodedSurface.sigma Y).S) := (hS.symm ▸ Or.inr rfl : z₁ ∈ B.special ∩ connectedComponent (⟨c, a⟩ : (NodedSurface.sigma Y).S)).2
  have hcc : connectedComponent (⟨c, a⟩ : (NodedSurface.sigma Y).S) = Sigma.mk c '' connectedComponent a := connectedComponent_sigma (M := fun c => (Y c).S) c a
  obtain ⟨b, hb, rfl⟩ := hcc.subset hzc
  have hi : Injective (Sigma.mk (β := fun c => (Y c).S) c) := sigma_mk_injective
  have hS' : piecePts B.special c ∩ connectedComponent a = {a, b} := by
    refine hi.image_injective ?_
    rw [image_pair]
    refine Eq.trans ?_ ((congrArg (B.special ∩ ·) hcc).symm.trans hS)
    ext w
    constructor
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, y, h2, rfl⟩
    · rintro ⟨h1, y, h2, rfl⟩; exact ⟨y, ⟨h1, h2⟩, rfl⟩
  obtain ⟨φ', μ, hμ, h1, -, h3⟩ := exists_cyl_discChart (β := markedPieces B P c) (S := piecePts B.special c) (z := a) (z₁ := b) (simplyConnected_piece.2 hs) (fun h => hne (congrArg _ h)) hS'
  have hρ : (ρ : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  obtain ⟨d₁, hd₁⟩ := exists_expPolar hρ
  obtain ⟨d₂, hd₂⟩ := exists_expPolar (mul_ne_zero (inv_ne_zero hμ) hρ)
  refine ⟨_, _, d₁, d₂, isCylCoord_sigma h1, fun p _ => ?_, fun p _ => ?_⟩
  · refine (congrArg (fun χ : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ => χ.symm (expPolar p)) (h.chart _ hx)).trans ?_
    refine (sigmaChart_symm c _ _).trans (Eq.trans ?_ (sigmaChart_symm c _ _).symm)
    refine congrArg (Sigma.mk c) ((scaleChart_symm h.pos _ _).trans (congrArg (natCoord B P ⟨c, a⟩).symm ?_))
    rw [GWMemoir.General.expPolar_add, hd₁, mul_comm]
  · refine (congrArg (fun χ : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ => χ.symm (expPolar p)) (h.chart _ hz)).trans ?_
    refine (sigmaChart_symm c _ _).trans (Eq.trans ?_ (sigmaChart_symm c _ _).symm)
    refine congrArg (Sigma.mk c) ((scaleChart_symm h.pos _ _).trans ((h3 _).trans (congrArg φ'.symm ?_)))
    rw [GWMemoir.General.expPolar_add, hd₂, mul_comm (expPolar p), mul_assoc]

/-- **On every trivial cylinder** the discs at the two punctures are coordinate discs, in every natural family. -/
theorem BuildingFamily.IsNat.exists_isCoordDiscs_of_cyl {𝓕 : BuildingFamily B P F} {ρ : ℝ} (h : 𝓕.IsNat ρ) {y : (NodedSurface.sigma Y).S} (hy : B.IsTrivialCyl y) :
    ∃ x ∈ B.posAll, ∃ z₁ ∈ B.negAll, B.special ∩ connectedComponent y = {x, z₁} ∧ ∃ (φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (d₁ d₂ : ℝ × ℝ),
      (NodedSurface.sigma Y).IsCylCoord x z₁ φ φ' ∧ IsCoordDiscs 𝓕.𝔅 x z₁ φ φ' d₁ d₂ := by
  obtain ⟨hs, x, hx, z₁, hz, hne, hS, -⟩ := hy
  have e : connectedComponent x = connectedComponent y := (connectedComponent_eq (hS.symm ▸ Or.inl rfl : x ∈ B.special ∩ connectedComponent y).2).symm
  exact ⟨x, hx, z₁, hz, hS, h.exists_isCoordDiscs (Or.inl (Or.inl hx)) (Or.inl (Or.inr hz)) hne (e ▸ hs) (e ▸ hS)⟩

end SFT
