import SFT.Perturbation.InductionDiscEnds
import SFT.Perturbation.DecompositionContinuous
import SFT.Perturbation.OneFloorNear

/-!
# Decompositions near a building with all properties at once

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, D1.7.

The collar formula, the coherence of the fields of discs and the continuity of the gluing maps are statements about decompositions near the identity, but each about its own decompositions. By the uniqueness they hold for one and the same decomposition.

* `UniqueEndsNearId p db`: the uniqueness of the surfaces of the pieces (`UniqueSurfacesNearId`), with isomorphisms which respect the names of the free punctures, and the same pairs as in `p`; a statement.
* `NearGood p db Λb Λ d`: near `p` there are decompositions near the identity which depend continuously on the point, carry `d_b` to `d` and satisfy the collar formula for `Λ`.
* **`nearGood_of`**: this follows from the uniqueness and the three statements.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q]

/-- **Uniqueness of the surfaces of the pieces, with the names of the ends**, a statement; the quantifiers are those of `UniqueSurfacesNearId`. The isomorphisms map the puncture `[z]` to `[z]`, and the ends of both decompositions are paired as in `p`. -/
def UniqueEndsNearId (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) : Prop :=
  ∀ V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) →
  ∀ (X : ChartData δ) (Xb : p.floorPieces → ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)), X.IsFull → (∀ b, (Xb b).IsFull) →
    ∀ᶠ σ in atTop, ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∃ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop, ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O,
      ∀ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (D : Decomposition stdRho L db β α)
        (α' : Building H 3 (δ.δ 0).δ) (Ψ₀' : Building.Iso α' (X.glued x hx)) (q' : ∀ b, (Xb b).Sp 0) (hq' : ∀ b, q' b ∈ (Xb b).O) (β' : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))) (D' : Decomposition stdRho L db β' α'),
        (∀ b, q b ∈ U b) → (∀ b, q' b ∈ U b) → D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) → D'.IsExact (fun b => pullDiscs (Ψ' b) (normDiscs (Xb b) (db b) σ (q' b) (hq' b))) →
        D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ → D'.IsNearId Φ Φb 𝒩 Ψ₀' Ψ' → ∃ F : ∀ b, (β b).dom.Iso (β' b).dom, D.SurfaceIso D' (Ψ₀.trans Ψ₀'.symm) F ∧ (∀ e ∈ chartEnds Xb, (F e.1).φ (pieceAt Ψ e.1 e.2).2 = (pieceAt Ψ' e.1 e.2).2) ∧ D.IsAdapted Φb Ψ ∧ D'.IsAdapted Φb Ψ'

theorem UniqueEndsNearId.uniqueNearId {p : Building H 3 (δ.δ 0).δ} [p.Partition] {db : p.floorPieces → DiscFam δ} (h : UniqueEndsNearId p db) : UniqueNearId p db := by
  refine uniqueNearId_of_surfaces fun V hd hV X Xb Φ Φb hX hXb => ?_
  filter_upwards [h V hd hV X Xb Φ Φb hX hXb] with σ ⟨U, hU, 𝒩, h1⟩
  refine ⟨U, hU, 𝒩, ?_⟩
  filter_upwards [h1] with L h2
  filter_upwards [h2] with x h3 hx α Ψ₀ q hq β Ψ D α' Ψ₀' q' hq' β' Ψ' D' a1 a2 a3 a4 a5 a6
  obtain ⟨F, T, -⟩ := h3 hx α Ψ₀ q hq β Ψ D α' Ψ₀' q' hq' β' Ψ' D' a1 a2 a3 a4 a5 a6
  exact ⟨F, T⟩

/-- **Decompositions near `p` with all properties**: as in `NearDecompositionCont`, and in addition `Θ` carries the coordinates `d_b` to `d` and the collar formula holds for `Λ`. -/
def NearGood (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) (Λb : p.floorPieces → FormSpace δ → ℚ≥0) (Λ : FormSpace δ → ℚ≥0) (d : DiscFam δ) : Prop :=
  ∀ (X : ChartData δ) (Xb : p.floorPieces → ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)), X.IsFull → (∀ b, (Xb b).IsFull) →
    ∀ᶠ σ in atTop, ∀ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) → ∀ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop,
      ∃ (𝒜 : Set (Σ b, (NodedSurface.sigma (Xb b).Y).S)) (T : ∀ (x : X.Sp 0) (b), (NodedSurface.sigma (Xb b).Y).S → (surf X x).S),
        (∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O,
          ∃ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))), (∀ b, q b ∈ U b) ∧
            ∃ D : Decomposition stdRho L db β α, D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) ∧ D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ ∧
              (∀ b z (hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos), ((⟨b, (Ψ b).φ.symm.φ ((Xb b).pr (q b) z)⟩ : Σ b, (β b).dom.S) ∈ D.𝔓.A ↔ (⟨b, z⟩ : Σ b, (NodedSurface.sigma (Xb b).Y).S) ∈ 𝒜) ∧
                ((⟨b, z⟩ : Σ b, (NodedSurface.sigma (Xb b).Y).S) ∉ 𝒜 → ∀ y ∈ ((Xb b).𝓕.𝔅.free z hz).source, ‖(Xb b).𝓕.𝔅.free z hz y‖ < 1 → Ψ₀.φ.φ (D.Θ ⟨b, (Ψ b).φ.symm.φ ((Xb b).pr (q b) y)⟩) = T x b y)) ∧
              D.CarriesDiscs d ∧ ∀ e : α.Forms, D.IsCollarValue Λb e (Λ (formClass α e))) ∧
        ∀ᶠ x₀ in 𝓝 X.center, x₀ ∈ X.O → ∀ b z (hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos), (⟨b, z⟩ : Σ b, (NodedSurface.sigma (Xb b).Y).S) ∉ 𝒜 →
          ∀ y ∈ ((Xb b).𝓕.𝔅.free z hz).source, ‖(Xb b).𝓕.𝔅.free z hz y‖ < 1 → y ≠ z → SurfCont X id (fun x => T x b) x₀ y

/-- **The three statements for one decomposition.** -/
theorem nearGood_of {p : Building H 3 (δ.δ 0).δ} [p.Partition] {db : p.floorPieces → DiscFam δ} {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} (hdb : ∀ b, IsDiscField (V b) (db b)) (hVb : ∀ b, p.piece b ∈ V b) {W : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ} (hd : IsDiscField W d) (hW : p ∈ W)
    {Λb : p.floorPieces → FormSpace δ → ℚ≥0} {Λ : FormSpace δ → ℚ≥0} (hU : UniqueEndsNearId p db) (hC : NearDecompositionCont stdRho p db) (h1 : IsCollarAt stdRho p db Λb Λ) (h2 : IsCoherentAt stdRho p db d) : NearGood p db Λb Λ d := by
  intro X Xb Φ Φb hX hXb
  have hWX : ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, X.glued x hx ∈ W := hd.near X (hd.invariant _ _ ⟨Φ⟩ hW)
  filter_upwards [hU V hdb hVb X Xb Φ Φb hX hXb, hU.uniqueNearId V hdb hVb X Xb Φ Φb hX hXb, hC X Xb Φ Φb hX hXb, h1 X Xb Φ Φb hX hXb, h2 X Xb Φ Φb hX hXb] with σ ⟨U₁, hU₁, 𝒩₁, a1⟩ ⟨U₂, hU₂, 𝒩₂, a2⟩ a3 a4 a5 U hUn 𝒩
  let U' : ∀ b, Set ((Xb b).Sp 0) := fun b => U b ∩ (U₁ b ∩ U₂ b)
  have hU' : ∀ b, U' b ∈ 𝓝 (Xb b).center := fun b => inter_mem (hUn b) (inter_mem (hU₁ b) (hU₂ b))
  let 𝒩' : PieceTest Φ Φb := 𝒩.union (𝒩₁.union 𝒩₂)
  filter_upwards [a1, a2, a3 U' hU' 𝒩', a4 U' hU' 𝒩', a5 U' hU' 𝒩', eventually_gt_atTop 0] with L b1 b2 ⟨𝒜, T, b3, b3'⟩ b4 b5 hL
  refine ⟨𝒜, T, ?_, b3'⟩
  filter_upwards [b1, b2, b3, b4, b5, hWX] with x c1 c2 c3 c4 c5 c6 hx
  obtain ⟨α, Ψ₀, q, hq, β, Ψ, d1, D, d2, d3, d4⟩ := c3 hx
  obtain ⟨α', Ψ₀', q', hq', β', Ψ', e1, D', e2, e3, e4⟩ := c4 hx
  obtain ⟨α'', Ψ₀'', q'', hq'', β'', Ψ'', f1, D'', f2, f3, f4, -⟩ := c5 hx
  refine ⟨α, Ψ₀, q, hq, β, Ψ, fun b => (d1 b).1, D, d2, d3.left, d4, ?_, fun e => ?_⟩
  · obtain ⟨F, T, g1, g2, g3⟩ := c1 hx α'' Ψ₀'' q'' hq'' β'' Ψ'' D'' α Ψ₀ q hq β Ψ D (fun b => (f1 b).2.1) (fun b => (d1 b).2.1) f2 d2 f3.right.left d3.right.left
    refine T.carriesDiscs hL (fun e he h => ?_) hd.natural (hd.invariant _ _ ⟨Ψ₀.symm⟩ (c6 hx)) f4
    obtain ⟨⟨⟨b, z⟩, hz⟩, rfl⟩ := exists_endAt Ψ'' he
    intro h'
    have h3 := g1 ⟨b, z⟩ hz
    refine h ?_
    change (⟨b, (F b).φ (pieceAt Ψ'' b z).2⟩ : Σ b, (β b).dom.S) ∈ D.𝔓.A
    rw [show (F b).φ (pieceAt Ψ'' b z).2 = (pieceAt Ψ b z).2 from h3]
    exact (g3.mem ⟨b, z⟩ hz).2 ((g2.mem ⟨b, z⟩ hz).1 h')
  · obtain ⟨S⟩ := c2 hx α' Ψ₀' q' hq' β' Ψ' D' α Ψ₀ q hq β Ψ D (fun b => (e1 b).2.2) (fun b => (d1 b).2.2) e2 d2 e3.right.right d3.right.right
    have g1 := S.isCollarValue (e2.mdifferentiableAt hL.le) (d2.mdifferentiableAt hL.le) (e4 ((Ψ₀'.trans Ψ₀.symm).symm.actCLE e))
    have g2 : (Ψ₀'.trans Ψ₀.symm).actCLE ((Ψ₀'.trans Ψ₀.symm).symm.actCLE e) = e := by
      rw [← Building.Iso.actCLE_trans, show (Ψ₀'.trans Ψ₀.symm).symm.trans (Ψ₀'.trans Ψ₀.symm) = Building.Iso.refl _ from Building.Iso.ext (by ext x; exact (Ψ₀'.trans Ψ₀.symm).φ.φ_symm_apply x), Building.Iso.actCLE_refl]
    rwa [g2, formClass_iso] at g1

end SFT
