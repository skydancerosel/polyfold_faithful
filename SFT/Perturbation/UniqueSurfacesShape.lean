import SFT.Perturbation.SameShapeData

/-!
# The shape of two decompositions with different discs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

For the uniqueness of the discs `d_b(β_b)` a decomposition with the discs of a field is compared with decompositions whose discs have prescribed parameters and do not belong to this field. The comparison of the shapes uses only that the coordinates are up to a bounded factor
`e^σ` times the coordinates of the chart.

* `RatioDiscs`: this property for a set of coordinates.
* **`ShapeOfRatio`**: near the centre and near the identity two exact decompositions with such coordinates have the same shape, a statement.
* **`sameShapeNearId_of_ratio`**: so `SameShapeNearId` follows.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- The normalized coordinates are closed under equality of germs. -/
theorem ofChart_mem_normDiscs (X : ChartData δ) (d : DiscFam δ) (σ : ℝ) (q : X.Sp 0) (hq : q ∈ X.O) (z : (NodedSurface.sigma X.Y).S) {φ : OpenPartialHomeomorph (X.glued q hq).dom.S ℂ} (hφ : (X.glued q hq).dom.IsHolChart φ (X.pr q z))
    {h : CoordAt (X.glued q hq).dom (X.pr q z)} (hN : h ∈ normDiscs X d σ q hq (X.pr q z)) (h1 : ∀ᶠ y in 𝓝 (X.pr q z), φ y = h.1 y) : CoordAt.ofChart hφ ∈ normDiscs X d σ q hq (X.pr q z) := by
  obtain ⟨b1, b2⟩ := hN
  refine ⟨b1.trans (DiscAt.mk_eq.2 ⟨1, one_ne_zero, h1.mono fun y hy => ?_⟩), fun z' hz' h5 => (b2 z' hz' h5).congr' ?_⟩
  · change h.1 y = 1 * φ y
    rw [one_mul, hy]
  · have t : Tendsto (X.pr q) (𝓝 z') (𝓝 (X.pr q z)) := by
      rw [← h5]; exact MultiDisks.continuousAt_proj _ (MultiDisks.core_subset_dom (free_mem_core hz' _))
    filter_upwards [nhdsWithin_le_nhds (t.eventually h1)] with y hy
    change ‖h.1 _‖ / _ = ‖φ _‖ / _
    rw [hy]

/-- **The germs of the coordinates of the set `N`** at the free punctures `[z]` of the member `q` of the chart `X`, for charts which are onto the unit disc, have absolute values between `½ e^σ` and `2 e^σ` times those of the coordinates `h_z` of the chart. -/
def Perturbation.RatioDiscs (X : ChartData δ) (σ : ℝ) (q : X.Sp 0) (hq : q ∈ X.O) (N : ∀ x : (X.glued q hq).dom.S, Set (CoordAt (X.glued q hq).dom x)) : Prop :=
  ∀ z (hz : z ∈ X.B.neg ∪ X.B.pos) (φ : OpenPartialHomeomorph (X.glued q hq).dom.S ℂ), (X.glued q hq).dom.IsHolChart φ (X.pr q z) → (∃ h ∈ N (X.pr q z), ∀ᶠ y in 𝓝 (X.pr q z), φ y = h.1 y) → ball 0 1 ⊆ φ.target →
    ∀ w ∈ ball (0 : ℂ) 1, ∃ ζ : ℂ, ‖ζ‖ < 1 ∧ φ.symm w = X.pr q ((X.𝓕.𝔅.free z hz).symm ζ) ∧ Real.exp σ * ‖ζ‖ ≤ 2 * ‖w‖ ∧ ‖w‖ ≤ 2 * Real.exp σ * ‖ζ‖

variable [HasProperEmbedding E Q] [CompactSpace Q]

/-- **Two exact decompositions near the centre and near the identity have the same shape**, a statement. The fields `d`, `d'` and the sets `N`, `N'` of coordinates are arbitrary, up to `RatioDiscs`. The depths `L`, `L'` may be different too. The order of the choices is `σ`; `U`, `𝒩`; `L`, `L'`; the neighbourhood of the centre of `X`. -/
def ShapeOfRatio (p : Building H 3 (δ.δ 0).δ) [p.Partition] : Prop :=
  ∀ (X : ChartData δ) (Xb : p.floorPieces → ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)), X.IsFull → (∀ b, (Xb b).IsFull) →
    ∀ᶠ σ : ℝ in atTop, ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∃ 𝒩 : PieceTest Φ Φb, ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ L' ≥ L₀, ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O,
      ∀ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b)))
        (N : ∀ b, ∀ y : ((Xb b).glued (q b) (hq b)).dom.S, Set (CoordAt ((Xb b).glued (q b) (hq b)).dom y)) (d : p.floorPieces → DiscFam δ) (D : Decomposition stdRho L d β α)
        (α' : Building H 3 (δ.δ 0).δ) (Ψ₀' : Building.Iso α' (X.glued x hx)) (q' : ∀ b, (Xb b).Sp 0) (hq' : ∀ b, q' b ∈ (Xb b).O) (β' : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b)))
        (N' : ∀ b, ∀ y : ((Xb b).glued (q' b) (hq' b)).dom.S, Set (CoordAt ((Xb b).glued (q' b) (hq' b)).dom y)) (d' : p.floorPieces → DiscFam δ) (D' : Decomposition stdRho L' d' β' α'),
        (∀ b, q b ∈ U b) → (∀ b, q' b ∈ U b) → (∀ b, RatioDiscs (Xb b) σ (q b) (hq b) (N b)) → (∀ b, RatioDiscs (Xb b) σ (q' b) (hq' b) (N' b)) →
        D.IsExact (fun b => pullDiscs (Ψ b) (N b)) → D'.IsExact (fun b => pullDiscs (Ψ' b) (N' b)) →
        D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ → D'.IsNearId Φ Φb 𝒩 Ψ₀' Ψ' → D.IsAdapted Φb Ψ ∧ D'.IsAdapted Φb Ψ' ∧ D.SameShape D' (Ψ₀.trans Ψ₀'.symm) Ψ Ψ'

/-- **`SameShapeNearId` follows**, since the coordinates of a field of discs have bounded ratio near the centre. -/
theorem sameShapeNearId_of_ratio {p : Building H 3 (δ.δ 0).δ} [p.Partition] {db : p.floorPieces → DiscFam δ} (h : ShapeOfRatio p) : SameShapeNearId p db := by
  intro V hd hV X Xb Φ Φb hX hXb
  have h1 : ∀ b, ∀ᶠ σ : ℝ in atTop, ∀ᶠ q in 𝓝 (Xb b).center, ∀ z (hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos), IsRatio (Xb b) (db b) σ hz q := fun b =>
    eventually_isRatio (Xb b) (hd b) ((hd b).invariant _ _ ⟨Φb b⟩ (hV b))
  filter_upwards [h X Xb Φ Φb hX hXb, eventually_all.2 h1] with σ ⟨U, hU, 𝒩, L₀, h2⟩ h3
  refine ⟨fun b => U b ∩ {q | ∀ z (hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos), IsRatio (Xb b) (db b) σ hz q}, fun b => inter_mem (hU b) (h3 b), 𝒩, ?_⟩
  filter_upwards [eventually_ge_atTop L₀] with L h4
  filter_upwards [h2 L h4 L h4] with x h5 hx α Ψ₀ q hq β Ψ D α' Ψ₀' q' hq' β' Ψ' D' a1 a2 a3 a4 a5 a6
  exact h5 hx α Ψ₀ q hq β Ψ _ db D α' Ψ₀' q' hq' β' Ψ' _ db D' (fun b => (a1 b).1) (fun b => (a2 b).1) (fun b z hz φ hφ ⟨_, h6, h7⟩ => (a1 b).2 z hz (hq b) φ hφ (ofChart_mem_normDiscs _ _ _ _ _ _ hφ h6 h7))
    (fun b z hz φ hφ ⟨_, h6, h7⟩ => (a2 b).2 z hz (hq' b) φ hφ (ofChart_mem_normDiscs _ _ _ _ _ _ hφ h6 h7)) a3 a4 a5 a6

end SFT
