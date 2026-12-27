import SFT.Building.PiecesNearWalkExists
import SFT.Building.NaturalCoord

/-!
# Chains of trivial cylinders in natural families

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, Lectures 3.1 (trivial cylinders) and 8 (small disc structures).  The argument is ours.

In a natural family the discs at the two punctures of a trivial cylinder are coordinate discs (`BuildingFamily.IsNat.exists_isCoordDiscs`).  So no condition on the discs is left:

* `IsCylCoord.exists_smul`, `IsCoordDiscs.change`: two global coordinates of a sphere with the same two punctures differ by a factor; coordinate discs of one are coordinate discs of the other.
* **`BuildingFamily.IsNat.isOrbitCylDiscs`**: an orbit cylinder has coordinate discs.
* **`BuildingFamily.IsNat.exists_walk`**, **`exists_walk_of_chain`**: the chains behind the interface pairs, if the trivial cylinders are orbit cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

/-- **Two coordinates of a sphere with the punctures `z`, `z'` differ by a factor.** -/
theorem IsCylCoord.exists_smul {X : NodedSurface} {z z' : X.S} {φ φ' ψ ψ' : OpenPartialHomeomorph X.S ℂ} (h : X.IsCylCoord z z' φ φ') (h' : X.IsCylCoord z z' ψ ψ') : ∃ μ : ℂ, μ ≠ 0 ∧ ∀ w, ψ.symm w = φ.symm (μ * w) := by
  have : Nonempty X.S := ⟨z⟩
  have hs : φ.source = ψ.source := h.source.trans h'.source.symm
  have ht : ∀ w, w ∈ ψ.target := fun w => h'.target ▸ mem_univ w
  have ht' : ∀ w, w ∈ φ'.target := fun w => h.target' ▸ mem_univ w
  have hT : Differentiable ℂ fun w => φ (ψ.symm w) := fun w => (p1ua_trans_analyticAt h'.pos.holChart h.pos.holChart (ht w) (by exact hs ▸ ψ.map_target (ht w))).differentiableAt
  obtain ⟨-, hT0, -⟩ := h.pos.analytic_change h'.pos
  obtain ⟨hT'a, hT'0, hd⟩ := h.neg.analytic_change h'.neg
  have hTn : ∀ w, w ≠ 0 → φ (ψ.symm w) ≠ 0 := fun w hw h0 => by
    have h1 : ψ.symm w = z := by
      rw [← h.symm_zero, ← h0]
      exact (φ.left_inv (hs ▸ ψ.map_target (ht w))).symm
    exact hw (by rw [← ψ.right_inv (ht w), h1, h'.pos.2.1])
  obtain ⟨μ, hμ, e⟩ := linear_of_inv hT hT0 hT'a.differentiableAt hT'0 hd fun w hw => by
    have h1 : ψ'.symm w⁻¹ = φ'.symm (φ (ψ.symm w))⁻¹ := by
      rw [h'.inv _ (inv_ne_zero hw), inv_inv, h.inv _ (inv_ne_zero (hTn w hw)), inv_inv]
      exact (φ.left_inv (hs ▸ ψ.map_target (ht w))).symm
    change φ' (ψ'.symm w⁻¹) = _
    rw [h1, φ'.right_inv (ht' _)]
  exact ⟨μ, hμ, fun w => by rw [← e w]; exact (φ.left_inv (hs ▸ ψ.map_target (ht w))).symm⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P₀ F₀ : Set (NodedSurface.sigma Y).S} {N : ℕ}

/-- **Coordinate discs do not depend on the coordinate.** -/
theorem IsCoordDiscs.change {𝔅 : BuildingDisks B} {x z₁ : (NodedSurface.sigma Y).S} {φ φ' ψ ψ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ} {d₁ d₂ : ℝ × ℝ} (h : IsCoordDiscs 𝔅 x z₁ ψ ψ' d₁ d₂)
    (hφ : (NodedSurface.sigma Y).IsCylCoord x z₁ φ φ') (hψ : (NodedSurface.sigma Y).IsCylCoord x z₁ ψ ψ') : ∃ d₁' d₂', IsCoordDiscs 𝔅 x z₁ φ φ' d₁' d₂' := by
  obtain ⟨μ, hμ, e⟩ := IsCylCoord.exists_smul hφ hψ
  obtain ⟨d, hd, -⟩ := exists_expPolar_eq hμ
  have e1 : ∀ p, (NodedSurface.sigma Y).polar ψ p = (NodedSurface.sigma Y).polar φ (p + d) := fun p =>
    (e _).trans (congrArg φ.symm (by rw [GWMemoir.General.expPolar_add, hd, mul_comm]))
  refine ⟨d₁ + d, d₂ - d, fun p hp => ?_, fun p hp => ?_⟩
  · rw [h.low p hp, e1, add_assoc]
  · rw [h.up p hp, hψ.polar_neg, e1, hφ.polar_neg]
    congr 1; abel

/-- **In a natural family an orbit cylinder has coordinate discs.** -/
theorem BuildingFamily.IsNat.isOrbitCylDiscs {𝓕 : BuildingFamily B P₀ F₀} {ρ : ℝ} (h : 𝓕.IsNat ρ) (hB : B.IsBuilding 3 (δ.δ 0).δ) {q p : (NodedSurface.sigma Y).S} (hp : B.IsCylPair q p) (ho : B.IsOrbitCyl p q) :
    IsOrbitCylDiscs 𝓕.𝔅 p q := by
  obtain ⟨φ, φ', hc, hf⟩ := ho
  obtain ⟨hs, z, hz, z', hz', -, hS, -⟩ := id hp.2.2.2
  have hcc : connectedComponent q = connectedComponent p := connectedComponent_eq hp.2.2.1
  have hsp : ∀ x ∈ B.punct, x ∈ connectedComponent q → x = z ∨ x = z' := fun x hx hx' => by
    have h1 : x ∈ B.special ∩ connectedComponent q := ⟨BuildingData.punct_subset_special hx, hx'⟩
    rw [hS] at h1; exact h1
  have e1 : p = z := (hsp p (.inl hp.2.1) hp.2.2.1).resolve_right fun e => disjoint_left.1 hB.disjoint_punct hp.2.1 (e ▸ hz')
  have e2 : q = z' := (hsp q (.inr hp.1) mem_connectedComponent).resolve_left fun e => disjoint_left.1 hB.disjoint_punct (e ▸ hz) hp.1
  obtain ⟨ψ, ψ', d₁, d₂, hψ, hd⟩ := h.exists_isCoordDiscs (x := p) (z₁ := q) (.inl (.inl hp.2.1)) (.inl (.inr hp.1)) (fun e => disjoint_left.1 hB.disjoint_punct hp.2.1 (e ▸ hp.1)) (hcc ▸ hs) (by rw [← hcc, hS, e1, e2])
  exact ⟨φ, φ', hc, hf, hd.change hc hψ⟩

/-- **The chain behind an interface pair, in a natural family.**  If the trivial cylinders are orbit cylinders, then from every interface pair a chain leads, in both directions, to a free puncture or to an interface pair behind which there
is a component which is not a trivial cylinder. -/
theorem BuildingFamily.IsNat.exists_walk {𝓕 : BuildingFamily B P₀ F₀} {ρ : ℝ} (h : 𝓕.IsNat ρ) {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} (hv : IsCenter 𝓕.𝔅 L v₀) (hO : ∀ q p, B.IsCylPair q p → B.IsOrbitCyl p q) (d : Bool) {P : orbits H}
    {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) (z : IfacePair B) (hP : B.orbit z.1.1 = some P) : ∃ (w : List (Step B)) (y : (NodedSurface.sigma Y).S), IsWalk 𝓕.𝔅 L v₀ d P γ (src d z) w y ∧
      ((y ∈ B.neg ∪ B.pos ∧ (y ∈ B.pos ↔ d = true)) ∨ ∃ z' : IfacePair B, y = src d z' ∧ ¬ B.IsTrivialCyl (dst d z')) :=
  SFT.exists_walk hv (fun q p hp => h.isOrbitCylDiscs hB hp (hO q p hp)) d hγ _ z le_rfl hP

/-- **The chains of dropped floors, in a natural family.** -/
theorem BuildingFamily.IsNat.exists_walk_of_chain {𝓕 : BuildingFamily B P₀ F₀} {ρ : ℝ} (h : 𝓕.IsNat ρ) {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} (hv : IsCenter 𝓕.𝔅 L v₀) {W : Set (NodedSurface.sigma Y).S}
    (hO : ∀ q p, q ∈ W → ¬ B.Kept W (B.floor q) → B.IsCylPair q p → B.IsOrbitCyl p q) {P : orbits H} {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) {x q : (NodedSurface.sigma Y).S} (hP : B.orbit x = some P) {R : Set (E2 × E2)}
    (hc : BuildingData.Chain B W x q R) : ∃ (z : IfacePair B) (w : List (Step B)), z.1.2 = q ∧ IsWalk 𝓕.𝔅 L v₀ true P γ x w z.1.1 :=
  SFT.exists_walk_of_chain hv (fun q p h1 h2 hp => h.isOrbitCylDiscs hB hp (hO q p h1 h2 hp)) hγ hP hc

end SFT
