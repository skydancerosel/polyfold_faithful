import SFT.Perturbation.InductionNearGood
import SFT.Perturbation.CollarExistsTest

/-!
# One chart at `p` is sufficient for the uniqueness

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

* `UniqueEndsAt p d σ X X_b Φ Φ_b`: the statement `UniqueEndsNearId` for one scale `σ`, one chart `X` at `p`, charts `X_b` at the pieces and isomorphisms `Φ`, `Φ_b`.
* **`UniqueEndsAt.of_chart`**: it does not depend on the chart `X` and the isomorphism `Φ`. A decomposition of `α ≅ Ψ(x)` is one of `α ≅ Ψ₁(f(x))`, with the transition `f` from `X` to `X₁`, and only the test is changed.
* `uniqueEndsNearId_of_chart`, **`uniqueEndsNearId_of_area`**: so `UniqueEndsNearId` follows from the statement for one chart at `p`, and it follows from the statement for the full charts `X` in which the parts of the buildings near the centre have the areas of the parts of the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q]

/-- **Uniqueness of the surfaces of the pieces, with the names of the ends**, for one scale `σ` and given charts: the part of `UniqueEndsNearId` after the choice of `σ`. A statement. -/
def UniqueEndsAt (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) (σ : ℝ) (X : ChartData δ) (Xb : p.floorPieces → ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem))
    (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) : Prop :=
  ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∃ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop, ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O,
    ∀ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (D : Decomposition stdRho L db β α)
      (α' : Building H 3 (δ.δ 0).δ) (Ψ₀' : Building.Iso α' (X.glued x hx)) (q' : ∀ b, (Xb b).Sp 0) (hq' : ∀ b, q' b ∈ (Xb b).O) (β' : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))) (D' : Decomposition stdRho L db β' α'),
      (∀ b, q b ∈ U b) → (∀ b, q' b ∈ U b) → D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) → D'.IsExact (fun b => pullDiscs (Ψ' b) (normDiscs (Xb b) (db b) σ (q' b) (hq' b))) →
      D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ → D'.IsNearId Φ Φb 𝒩 Ψ₀' Ψ' → ∃ F : ∀ b, (β b).dom.Iso (β' b).dom, D.SurfaceIso D' (Ψ₀.trans Ψ₀'.symm) F ∧ (∀ e ∈ chartEnds Xb, (F e.1).φ (pieceAt Ψ e.1 e.2).2 = (pieceAt Ψ' e.1 e.2).2) ∧ D.IsAdapted Φb Ψ ∧ D'.IsAdapted Φb Ψ'

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {db : p.floorPieces → DiscFam δ}

/-- `UniqueEndsNearId` in terms of `UniqueEndsAt`. -/
theorem uniqueEndsNearId_iff : UniqueEndsNearId p db ↔ ∀ V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) →
    ∀ (X : ChartData δ) (Xb : p.floorPieces → ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)), X.IsFull → (∀ b, (Xb b).IsFull) →
      ∀ᶠ σ : ℝ in atTop, UniqueEndsAt p db σ X Xb Φ Φb := Iff.rfl

/-- The isomorphism `α ≅ α'` over a common building does not change if this building is replaced by an isomorphic one. -/
theorem Building.Iso.trans_trans_symm {α α' γ γ₁ : Building H 3 (δ.δ 0).δ} (Ψ : Building.Iso α γ) (Ψ' : Building.Iso α' γ) (F : Building.Iso γ γ₁) (x : α.dom.S) :
    ((Ψ.trans F).trans (Ψ'.trans F).symm).φ.φ x = (Ψ.trans Ψ'.symm).φ.φ x := by
  refine (Ψ'.trans F).φ.φ.injective (((Ψ'.trans F).φ.φ_symm_apply _).trans ?_)
  exact (congrArg F.φ.φ (Ψ'.φ.φ_symm_apply _)).symm

/-- **Another chart at `p`.** The uniqueness for one chart `X₁` at `p` and one isomorphism `Φ₁` gives the uniqueness for every chart `X` at `p` and every `Φ`, with the same scale, the same charts at the pieces and the same neighbourhoods of their centres. -/
theorem UniqueEndsAt.of_chart {σ : ℝ} {X X₁ : ChartData δ} {Xb : p.floorPieces → ChartData δ} {Φ₁ : Building.Iso p (X₁.glued X₁.center X₁.center_mem)} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}
    (h : UniqueEndsAt p db σ X₁ Xb Φ₁ Φb) (Φ : Building.Iso p (X.glued X.center X.center_mem)) : UniqueEndsAt p db σ X Xb Φ Φb := by
  obtain ⟨U, hU, 𝒩, h1⟩ := h
  obtain ⟨C⟩ := FamChange.nonempty (A := X.toFam) X₁.center_mem (Φ.symm.trans Φ₁)
  obtain ⟨𝒩', h2⟩ := exists_movedTest (db := db) Φ₁ Φ Φb C 𝒩
  refine ⟨U, hU, 𝒩', ?_⟩
  filter_upwards [h1] with L h3
  filter_upwards [h2, C.eventually_iso, eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually h3)] with x k1 k2 k3 hx α Ψ₀ q hq β Ψ D α' Ψ₀' q' hq' β' Ψ' D' a1 a2 a3 a4 a5 a6
  obtain ⟨hx', -⟩ := mem_toFam hx
  obtain ⟨-, -, hx₁, F, hF⟩ := k2 hx'
  obtain ⟨G, T, g1, g2, g3⟩ := k3 hx' hx₁ α (Ψ₀.trans F) q hq β Ψ D α' (Ψ₀'.trans F) q' hq' β' Ψ' D' a1 a2 a3 a4 (k1 hx hx' hx₁ F hF D Ψ₀ Ψ a5) (k1 hx hx' hx₁ F hF D' Ψ₀' Ψ' a6)
  exact ⟨G, { T with comp := fun b y hy => (T.comp b y hy).trans (Building.Iso.trans_trans_symm Ψ₀ Ψ₀' F _) }, g1, g2, g3⟩

/-- **One chart at `p` is sufficient for `UniqueEndsNearId`**: a chart `X₁` and an isomorphism `Φ₁`, for all charts at the pieces. -/
theorem uniqueEndsNearId_of_chart {X₁ : ChartData δ} (Φ₁ : Building.Iso p (X₁.glued X₁.center X₁.center_mem))
    (h : ∀ V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) →
      ∀ (Xb : p.floorPieces → ChartData δ) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)), (∀ b, (Xb b).IsFull) → ∀ᶠ σ : ℝ in atTop, UniqueEndsAt p db σ X₁ Xb Φ₁ Φb) :
    UniqueEndsNearId p db := fun V hd hV _ Xb Φ Φb _ hXb => (h V hd hV Xb Φb hXb).mono fun _ hσ => hσ.of_chart Φ

/-- **It is sufficient to consider the full charts with the condition on the areas**, since such charts exist at every building. -/
theorem uniqueEndsNearId_of_area
    (h : ∀ V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) →
      ∀ (X : ChartData δ) (Xb : p.floorPieces → ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)), X.IsFull → X.AreaNear → (∀ b, (Xb b).IsFull) →
        ∀ᶠ σ : ℝ in atTop, UniqueEndsAt p db σ X Xb Φ Φb) : UniqueEndsNearId p db := by
  obtain ⟨X₁, h1, ⟨g⟩, -, h2⟩ := p.exists_full_chartData_area δ
  obtain ⟨Φc, -⟩ := X₁.exists_isoCenter
  exact uniqueEndsNearId_of_chart (g.symm.trans Φc) fun V hd hV Xb Φb hXb => h V hd hV X₁ Xb _ Φb h1 h2 hXb

end SFT
