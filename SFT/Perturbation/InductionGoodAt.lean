import SFT.Perturbation.InductionInnerRatio

/-!
# Decompositions with all properties at one point of a chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, D1.7.

* `GoodAt`: the building at the point `x` of the chart has a decomposition near the identity with all properties of `NearGood`, and the compact sets of the test are not hidden by the discs of depth `L + 4`.
* **`NearGood.eventually_goodAt`**: near `p` all points are of this kind; the test is arbitrary, and `L` is large.
* `ValueAt`: all decompositions near the identity of the building at `x` have the value of `Λ`.
* **`eventually_valueAt`**: this holds near `p` by the uniqueness, if `Λ` is given by the collar formula near `p`.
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

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem))
  (db : p.floorPieces → DiscFam δ) (Λb : p.floorPieces → FormSpace δ → ℚ≥0) (Λ : FormSpace δ → ℚ≥0)

/-- **The building at `x` has a decomposition near the identity with all properties.** -/
def GoodAt (d : DiscFam δ) (σ : ℝ) (U : ∀ b, Set ((Xb b).Sp 0)) (𝒩 : PieceTest Φ Φb) (L : ℝ) (𝒜 : Set (Σ b, (NodedSurface.sigma (Xb b).Y).S)) (T : ∀ (x : X.Sp 0) (b), (NodedSurface.sigma (Xb b).Y).S → (surf X x).S) (x : X.Sp 0) : Prop :=
  ∀ hx : x ∈ X.O, ∃ G : DecAt X Xb db σ L 𝒜 T x hx, (∀ b, G.q b ∈ U b) ∧ G.D.IsNearId Φ Φb 𝒩 G.Ψ₀ G.Ψ ∧ G.D.CarriesDiscs d ∧ (∀ e, G.D.IsCollarValue Λb e (Λ (formClass G.α e))) ∧ ∀ b i, ∀ y ∈ 𝒩.C b i, pieceAt G.Ψ b y ∈ G.D.shallow (L + 4)

/-- **Near `p` all points are good.** -/
theorem NearGood.eventually_goodAt {db : p.floorPieces → DiscFam δ} {Λb : p.floorPieces → FormSpace δ → ℚ≥0} {Λ : FormSpace δ → ℚ≥0} {d : DiscFam δ} (h : NearGood p db Λb Λ d) {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} (hdb : ∀ b, IsDiscField (V b) (db b)) (hVb : ∀ b, p.piece b ∈ V b)
    (hX : X.IsFull) (hXb : ∀ b, (Xb b).IsFull) :
    ∀ᶠ σ in atTop, ∀ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) → ∀ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop, ∃ (𝒜 : Set (Σ b, (NodedSurface.sigma (Xb b).Y).S)) (T : ∀ (x : X.Sp 0) (b), (NodedSurface.sigma (Xb b).Y).S → (surf X x).S),
      ∀ᶠ x₀ in 𝓝 X.center, (∀ᶠ x in 𝓝 x₀, GoodAt Φ Φb db Λb Λ d σ U 𝒩 L 𝒜 T x) ∧
        (x₀ ∈ X.O → ∀ e : chartEnds Xb, e.1 ∉ 𝒜 → ∀ ζ : ℂ, ‖ζ‖ < 1 → ζ ≠ 0 → SurfCont X id (fun x => T x e.1.1) x₀ (((Xb e.1.1).𝓕.𝔅.free e.1.2 (chartEnds_mem e)).symm ζ)) := by
  filter_upwards [h X Xb Φ Φb hX hXb, eventually_all.2 fun b => eventually_isRatio (Xb b) (hdb b) ((hdb b).invariant _ _ ⟨Φb b⟩ (hVb b)), eventually_ge_atTop 0] with σ h1 h2 hσ U hU 𝒩
  choose M hM using fun b i => exists_core_shallow_of_ratio (d := db b) (X := Xb b) (C := 𝒩.C b i) ⟨𝒩.compact b i, 𝒩.off b i⟩
  let U' : ∀ b, Set ((Xb b).Sp 0) := fun b => {q | q ∈ U b ∧ (∀ z (hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos), IsRatio (Xb b) (db b) σ hz q) ∧ ∀ i, ∀ (hq : q ∈ (Xb b).O) {K : Type} {ρ : EndStraightening H} {L : ℝ} {db' : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} (D : Decomposition ρ L db' β α) (N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)),
      D.IsExact N → ∀ (k : K) (Ψ : Building.Iso (β k) ((Xb b).glued q hq)), (∀ x, N k x ⊆ pullDiscs Ψ (normDiscs (Xb b) (db b) σ q hq) x) → ∀ y ∈ 𝒩.C b i, (⟨k, Ψ.φ.symm.φ ((Xb b).pr q y)⟩ : Σ b, (β b).dom.S) ∈ D.shallow (M b i)}
  have hU' : ∀ b, U' b ∈ 𝓝 (Xb b).center := fun b => Filter.Eventually.and (hU b) (Filter.Eventually.and (h2 b) (eventually_all.2 fun i => hM b i σ hσ (h2 b)))
  filter_upwards [h1 U' hU' 𝒩, eventually_all.2 fun b => eventually_all.2 fun i => eventually_ge_atTop (M b i)] with L ⟨𝒜, T, h3, h4⟩ h5
  refine ⟨𝒜, T, ?_⟩
  filter_upwards [eventually_eventually_nhds.2 h3, h4] with x₀ h3 h4
  refine ⟨h3.mono fun x h3 hx => ?_, fun hx e he ζ hζ h0 => ?_⟩
  · obtain ⟨α, Ψ₀, q, hq, β, Ψ, a1, D, a2, a3, a4, a5, a6⟩ := h3 hx
    refine ⟨⟨α, Ψ₀, q, hq, β, Ψ, D, a2, fun b => (a1 b).2.1, fun e => (a4 e.1.1 e.1.2 (chartEnds_mem e)).1, fun e he ζ hζ => ?_⟩, fun b => (a1 b).1, a3, a5, a6, fun b i y hy => ?_⟩
    · obtain ⟨c1, c2⟩ := free_symm_mem (chartEnds_mem e) hζ.le
      exact (a4 e.1.1 e.1.2 (chartEnds_mem e)).2 he _ c1 (by rw [c2]; exact hζ)
    · exact Decomposition.shallow_mono (by linarith [h5 b i]) ((a1 b).2.2 i (hq b) D _ a2 b (Ψ b) (fun _ => Subset.rfl) y hy)
  · obtain ⟨c1, c2⟩ := free_symm_mem (chartEnds_mem e) hζ.le
    refine h4 hx e.1.1 e.1.2 (chartEnds_mem e) he _ c1 (by rw [c2]; exact hζ) fun h => h0 ?_
    rw [← c2, h]
    exact ((Xb e.1.1).𝓕.𝔅.free_hol _ _).2.1

/-- **All decompositions near the identity of the building at `x` have the value of `Λ`.** -/
def ValueAt (σ : ℝ) (U : ∀ b, Set ((Xb b).Sp 0)) (𝒩 : PieceTest Φ Φb) (L : ℝ) (x : X.Sp 0) : Prop :=
  ∀ hx : x ∈ X.O, ∀ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (D : Decomposition stdRho L db β α),
    (∀ b, q b ∈ U b) → D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) → D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ → ∀ e : α.Forms, D.IsCollarValue Λb e (Λ (formClass α e))

/-- **The values near `p`.** -/
theorem eventually_valueAt {db : p.floorPieces → DiscFam δ} {Λb : p.floorPieces → FormSpace δ → ℚ≥0} {Λ : FormSpace δ → ℚ≥0} {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} (hdb : ∀ b, IsDiscField (V b) (db b)) (hVb : ∀ b, p.piece b ∈ V b) (hU : UniqueNearId p db)
    (h1 : IsCollarAt stdRho p db Λb Λ) (hX : X.IsFull) (hXb : ∀ b, (Xb b).IsFull) :
    ∀ᶠ σ in atTop, ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∃ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop, ∀ᶠ x in 𝓝 X.center, ValueAt Φ Φb db Λb Λ σ U 𝒩 L x := by
  filter_upwards [hU V hdb hVb X Xb Φ Φb hX hXb, h1 X Xb Φ Φb hX hXb] with σ ⟨U, hU, 𝒩, a2⟩ a4
  refine ⟨U, hU, 𝒩, ?_⟩
  filter_upwards [a2, a4 U hU 𝒩, eventually_gt_atTop 0] with L b2 b4 hL
  filter_upwards [b2, b4] with x c2 c4 hx α Ψ₀ q hq β Ψ D d1 d2 d3 e
  obtain ⟨α', Ψ₀', q', hq', β', Ψ', e1, D', e2, e3, e4⟩ := c4 hx
  obtain ⟨S⟩ := c2 hx α' Ψ₀' q' hq' β' Ψ' D' α Ψ₀ q hq β Ψ D e1 d1 e2 d2 e3 d3
  have g1 := S.isCollarValue (e2.mdifferentiableAt hL.le) (d2.mdifferentiableAt hL.le) (e4 ((Ψ₀'.trans Ψ₀.symm).symm.actCLE e))
  have g2 : (Ψ₀'.trans Ψ₀.symm).actCLE ((Ψ₀'.trans Ψ₀.symm).symm.actCLE e) = e := by
    rw [← Building.Iso.actCLE_trans, show (Ψ₀'.trans Ψ₀.symm).symm.trans (Ψ₀'.trans Ψ₀.symm) = Building.Iso.refl _ from Building.Iso.ext (by ext x; exact (Ψ₀'.trans Ψ₀.symm).φ.φ_symm_apply x), Building.Iso.actCLE_refl]
  rwa [g2, formClass_iso] at g1

end SFT
