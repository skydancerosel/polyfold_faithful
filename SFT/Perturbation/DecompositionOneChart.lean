import SFT.Perturbation.CoherentDiscsEnds
import SFT.Perturbation.CollarExistsTest

/-!
# One chart at `p` is sufficient

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4 and D1.C5.

The statements on decompositions near a building `p` are asked for all full charts `X` at `p` and all isomorphisms `Φ` of `p` with the centre. A decomposition of `α` is near the identity in `X` by means of an isomorphism `Ψ₀ : α ≅ Ψ(x)`; for another chart `X₁` at `p`, with transition `f`, the isomorphism is `Ψ_x ∘ Ψ₀ : α ≅ Ψ₁(f(x))`.
So the decomposition is the same in all charts, and only the tests are changed.

* `exists_movedTest_symm`: for a test for `X` there is one for `X₁`, such that near the identity in `X₁`, at `f(x)`, implies near the identity in `X`, at `x`. The other direction is `exists_movedTest`.
* `HasDiscsNearAt`, **`hasDiscsNear_of_chart`**: `HasDiscsNear` follows from the statement for one chart `X₁` and one isomorphism `Φ₁`.
* `HasLocalDiscsAt`, `hasDiscsNearAt_of_local`, `hasLocalDiscsAt_of_hasPieceEnds`: the local forms, for one chart.
* **`coherentDiscsNear_of_onePieceEnds`**, **`coherentDiscsExist_of_onePieceEnds`**: the coherent fields of discs, from `HasPieceEnds` for one chart at each building.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData Decomposition

section Tests

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q]
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {db : p.floorPieces → DiscFam δ} {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} {X X₁ : ChartData δ} {Xb : p.floorPieces → ChartData δ}
  (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φ₁ : Building.Iso p (X₁.glued X₁.center X₁.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem))

/-! ## 1. The tests -/

/-- **Near the identity in another chart at `p`**, the direction opposite to `exists_movedTest`. Let `C` be the transition `f` from `X` to `X₁`, over the given isomorphisms `Φ`, `Φ₁` of `p` to the centres. For a test for `X` there is one for `X₁`, such that a decomposition of a building `α ≅ Ψ₁(f(x))`, `x` near the centre, which is near the identity in `X₁` is near the identity in `X`. -/
theorem exists_movedTest_symm (C : FamChange X.toFam X₁ X₁.center_mem (Φ.symm.trans Φ₁)) (𝒩 : PieceTest Φ Φb) :
    ∃ 𝒩' : PieceTest Φ₁ Φb, ∀ᶠ x in 𝓝 X.center, ∀ (hxO : x ∈ X.O) (hx : x ∈ X.toFam.O) (hx₁ : C.f x ∈ X₁.O) (F : Building.Iso (X.toFam.glued x hx) (X₁.glued (C.f x) hx₁)), C.Over hx hx₁ F →
      ∀ {ρ : EndStraightening H} {L : ℝ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} (D : Decomposition ρ L db β α) (Ψ₀ : Building.Iso α (X₁.glued (C.f x) hx₁)) {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))),
        D.IsNearId Φ₁ Φb 𝒩' Ψ₀ Ψ → D.IsNearId (x := x) (hx := hxO) Φ Φb 𝒩 (Ψ₀.trans F.symm) Ψ := by
  classical
  obtain ⟨Φc, hc⟩ := X₁.exists_isoCenter
  obtain ⟨Φd, hdd⟩ := X.exists_isoCenter
  have pc : ∀ (Y : ChartData δ) y, y ∈ MultiDisks.dom Y.𝓕.𝔅.𝒟 (gluePar Y.center.1) := fun Y y => CenterFam.mem_dom_center (A := Y.toFam) y
  -- the points `s` of `X₁` at the place of `y`
  let θ : ∀ b, (NodedSurface.sigma (Xb b).Y).S → (NodedSurface.sigma X₁.Y).S := fun b y => Φc.φ.symm.φ (Φ₁.φ.φ (ptAt Φb b y))
  have θ1 : ∀ b y, X₁.pr X₁.center (θ b y) = Φ₁.φ.φ (ptAt Φb b y) := fun b y => (hc _).symm.trans (Φc.φ.φ_symm_apply _)
  have θ2 : ∀ b, Continuous (θ b) := fun b => by
    have h2 : Continuous ((Xb b).pr (Xb b).center) := continuous_iff_continuousAt.2 fun y => MultiDisks.continuousAt_proj _ (pc _ y)
    exact Φc.φ.symm.φ.continuous.comp (Φ₁.φ.φ.continuous.comp (continuous_subtype_val.comp ((Φb b).φ.symm.φ.continuous.comp h2)))
  let ν : (NodedSurface.sigma X₁.Y).S → (NodedSurface.sigma X.Y).S := fun s => Φd.φ.symm.φ (Φ.φ.φ (Φ₁.φ.symm.φ (X₁.pr X₁.center s)))
  -- the good open sets
  let G : ∀ b, Fin (𝒩.m b) → Set (NodedSurface.sigma X₁.Y).S := fun b i => {s | s ∉ X₁.B.punct ∪ (NodedSurface.sigma X₁.Y).nodalPts} ∩ {s | ν s ∈ 𝒩.V b i}
  have hG : ∀ b i, IsOpen (G b i) := fun b i => by
    refine IsOpen.inter (X₁.hB.finite_punct.isClosed.union (NodedSurface.sigma X₁.Y).finite_nodalPts.isClosed).isOpen_compl ((𝒩.isOpen b i).preimage ?_)
    exact Φd.φ.symm.φ.continuous.comp (Φ.φ.φ.continuous.comp (Φ₁.φ.symm.φ.continuous.comp (continuous_iff_continuousAt.2 fun y => MultiDisks.continuousAt_proj _ (pc _ y))))
  have hsub : ∀ b i, θ b '' 𝒩.C b i ⊆ G b i := by
    rintro b i _ ⟨y, hy, rfl⟩
    refine ⟨fun h => ptAt_notMem Φb (𝒩.off b i y hy) ?_, ?_⟩
    · have h1 : X₁.pr X₁.center (θ b y) ∈ (X₁.glued X₁.center X₁.center_mem).data.punct ∨ X₁.pr X₁.center (θ b y) ∈ (X₁.glued X₁.center X₁.center_mem).dom.nodalPts :=
        h.imp (glueBuilding_mem_punct (mem_glueDom X₁.center_mem) (pc _ _)).2 fun h => (MultiDisks.mem_nodalPts_glued _).2 ⟨_, h, (MultiDisks.nodal_mem_dom_iff h).1 (pc _ _), rfl⟩
      rw [θ1] at h1
      exact h1.imp (Φ₁.mem_punct _).1 (Φ₁.nodal_iff _).1
    · have h1 : ν (θ b y) = Φd.φ.symm.φ (Φ.φ.φ (ptAt Φb b y)) := by
        change Φd.φ.symm.φ (Φ.φ.φ (Φ₁.φ.symm.φ (X₁.pr X₁.center (θ b y)))) = _
        rw [θ1, show Φ₁.φ.symm.φ (Φ₁.φ.φ (ptAt Φb b y)) = _ from Φ₁.φ.symm_φ_apply _]
      refine 𝒩.mem b i y hy _ ?_
      change X.pr X.center (ν (θ b y)) = _
      rw [h1]; exact (hdd _).symm.trans (Φd.φ.φ_symm_apply _)
  choose T t1 t2 t3 using fun b i => exists_compact_between ((𝒩.compact b i).image (θ2 b)) (hG b i) (hsub b i)
  refine ⟨⟨𝒩.m, 𝒩.C, fun b i => interior (T b i), 𝒩.compact, 𝒩.off, fun b i => isOpen_interior, fun b i y hy s hs => ?_⟩, ?_⟩
  · have h1 : s = θ b y := CenterFam.pr_center_injective (A := X₁.toFam) ((show X₁.pr X₁.center s = _ from hs).trans (θ1 b y).symm)
    rw [h1]; exact t2 b i (mem_image_of_mem _ hy)
  have h2 : ∀ b i, ∃ C₁ : Set (NodedSurface.sigma X.Y).S, X.toFam.Core C₁ ∧ C₁ ⊆ 𝒩.V b i ∧ ∀ᶠ x in 𝓝 X.center, ∀ (hx : x ∈ X.toFam.O) (hx₁ : C.f x ∈ X₁.O) (F : Building.Iso (X.toFam.glued x hx) (X₁.glued (C.f x) hx₁)), C.Over hx hx₁ F →
      ∀ s ∈ T b i, ∃ y₁ ∈ C₁, F.φ.symm.φ (X₁.pr (C.f x) s) = X.toFam.pr x y₁ := fun b i =>
    C.exists_near (C' := T b i) ⟨t1 b i, fun s hs => (t3 b i hs).1⟩ (fun _ _ => pc _ _) (𝒩.isOpen b i) fun s hs y₀ h => by
      have h3 : y₀ = ν s := by
        change y₀ = Φd.φ.symm.φ (Φ.φ.φ (Φ₁.φ.symm.φ (X₁.pr X₁.center s)))
        rw [← h]
        change y₀ = Φd.φ.symm.φ (Φ.φ.φ (Φ₁.φ.symm.φ (Φ₁.φ.φ (Φ.φ.symm.φ (X.pr X.center y₀)))))
        rw [show Φ₁.φ.symm.φ (Φ₁.φ.φ (Φ.φ.symm.φ (X.pr X.center y₀))) = _ from Φ₁.φ.symm_φ_apply _, show Φ.φ.φ (Φ.φ.symm.φ (X.pr X.center y₀)) = _ from Φ.φ.φ_symm_apply _]
        exact ((congrArg Φd.φ.symm.φ (hdd y₀).symm).trans (Φd.φ.symm_φ_apply _)).symm
      rw [h3]; exact (t3 b i hs).2
  choose C₁ _ c2 c3 using h2
  filter_upwards [eventually_all.2 fun b => eventually_all.2 fun i => c3 b i] with x h2 hxO hx hx₁ F hF ρ L β α D Ψ₀ q hq Ψ hD b i y hy
  obtain ⟨s, s1, s2⟩ := hD b i y hy
  obtain ⟨t, t4, t5⟩ := h2 b i hx hx₁ F hF s (interior_subset s1)
  exact ⟨t, c2 b i t4, (congrArg F.φ.symm.φ s2).trans t5⟩

end Tests

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q]
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {db : p.floorPieces → DiscFam δ} {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} {X X₁ : ChartData δ} {Xb : p.floorPieces → ChartData δ}
  (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φ₁ : Building.Iso p (X₁.glued X₁.center X₁.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem))

/-! ## 2. Fields of discs near `p` -/

/-- **The statement `HasDiscsNear` for one chart `X` at `p`** and one isomorphism `Φ`. -/
def HasDiscsNearAt (db : p.floorPieces → DiscFam δ) : Prop :=
  ∀ (Xb : p.floorPieces → ChartData δ) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)), (∀ b, (Xb b).IsFull) →
    ∀ᶠ σ in atTop, ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∃ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop, ∃ (W : Set (Building H 3 (δ.δ 0).δ)) (d : DiscFam δ), IsDiscField W d ∧ p ∈ W ∧ ∀ᶠ x in 𝓝 X.center, DiscsAt Φ Φb db d σ U 𝒩 L x

/-- **One chart at `p` is sufficient** for the fields of discs near `p`. -/
theorem hasDiscsNear_of_chart (h : HasDiscsNearAt Φ₁ db) : HasDiscsNear p db := by
  intro X Xb Φ Φb _ hXb
  obtain ⟨C⟩ := FamChange.nonempty (A := X.toFam) X₁.center_mem (Φ.symm.trans Φ₁)
  filter_upwards [h Xb Φb hXb] with σ ⟨U, hU, 𝒩, h1⟩
  obtain ⟨𝒩', h2⟩ := exists_movedTest (db := db) Φ₁ Φ Φb C 𝒩
  refine ⟨U, hU, 𝒩', ?_⟩
  filter_upwards [h1] with L ⟨W, d, hd, hp, h3⟩
  refine ⟨W, d, hd, hp, ?_⟩
  filter_upwards [h2, C.eventually_iso, eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually h3)] with x k1 k2 k3 hx α Ψ₀ q hq β Ψ D a1 a2 a3
  obtain ⟨hx', -⟩ := mem_toFam hx
  obtain ⟨-, -, hq₁, F, hF⟩ := k2 hx'
  exact k3 hx' hq₁ α (Ψ₀.trans F) q hq β Ψ D a1 a2 (k1 hx hx' hq₁ F hF D Ψ₀ Ψ a3)

/-- **The local forms of the coordinates near `p`** (`HasLocalDiscs`), for one chart `X` at `p` and one isomorphism `Φ`. -/
def HasLocalDiscsAt (db : p.floorPieces → DiscFam δ) : Prop :=
  ∀ (Xb : p.floorPieces → ChartData δ) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)), (∀ b, (Xb b).IsFull) →
    ∀ᶠ σ in atTop, ∀ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) → ∀ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop, ∃ e : MemDiscs X, (∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), HasMemForm X X.center hz e) ∧
      ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, (∃ G : NearDec Φ Φb db σ U 𝒩 L x hx, G.D.CarriesDiscs (moved G.Ψ₀ (e x hx))) ∧ HasCylDiscAt (X.glued x hx) (e x hx)

/-- **Fields of discs near `p` from the local forms**, for one chart. The hypotheses: the decompositions near the identity exist and are unique, with the names of the ends, the pieces have good decompositions into themselves, and the automorphisms of `p` keep the fields `d_b`. -/
theorem hasDiscsNearAt_of_local [p.InvariantParts] [∀ c, (p.piece c).Partition] (hw : ∀ c, (p.piece c).IsWhole) (hX : X.IsFull) (hdb : ∀ b, IsDiscField (V b) (db b)) (hVb : ∀ b, p.piece b ∈ V b) (hU : UniqueEndsNearId p db) (hE : NearDecompositionId stdRho p db fun _ => True)
    {Λb : p.floorPieces → FormSpace δ → ℚ≥0} (hN : ∀ c, NearGood (p.piece c) (fun _ => db c) (fun _ => Λb c) (Λb c) (db c)) (hs : ∀ (h : Building.Iso p p) (b b' : p.floorPieces) (g : Building.Iso (p.piece b) (p.piece b')), (∀ y, p.pieceIncl b' (g.φ.φ y) = h.φ.φ (p.pieceIncl b y)) → db b = db b') (hD : HasLocalDiscsAt Φ db) : HasDiscsNearAt Φ db := by
  intro Xb Φb hXb
  filter_upwards [hU V hdb hVb X Xb Φ Φb hX hXb, eventually_refineAt (Φ := Φ) (Φb := Φb) hw hdb hVb hXb hN, hD Xb Φb hXb] with σ ⟨U, hUn, 𝒩, a1⟩ a2 a3
  refine ⟨U, hUn, 𝒩, ?_⟩
  filter_upwards [a1, a2 U hUn 𝒩, a3 U hUn 𝒩, eventually_gt_atTop 0] with L b1 b2 ⟨e, b3, c2⟩ hL
  have c1 : ∀ᶠ x in 𝓝 X.center, UniqueAt Φ Φb db σ U 𝒩 L x := b1.mono fun x h hx G G' => h hx G.α G.Ψ₀ G.q G.hq G.β G.Ψ G.D G'.α G'.Ψ₀ G'.q G'.hq G'.β G'.Ψ G'.D G.mem G'.mem G.exact G'.exact G.near G'.near
  obtain ⟨W₀, hW₀, hinv⟩ := exists_invariantOn hE hs hX hXb hL c1 b2 c2
  obtain ⟨W, d, hd, hW⟩ := exists_discField_of_invariantOn hW₀ hinv b3
  refine ⟨W, d, hd, hd.invariant _ _ ⟨Φ.symm⟩ (hW.self_of_nhds X.center_mem).1, ?_⟩
  filter_upwards [c1, c2, hW] with x f1 f2 f3 hx α Ψ₀ q hq β Ψ D m1 m2 m3
  obtain ⟨⟨A, hA⟩, cA⟩ := f2 hx
  have hα : α ∈ W := hd.invariant _ _ ⟨Ψ₀.symm⟩ (f3 hx).1
  have h1 : ∀ ζ ∈ α.data.neg ∪ α.data.pos, d α ζ = moved Ψ₀ (e x hx) α ζ := fun ζ hζ => by
    rw [moved_self, ← (f3 hx).2 _ ((Ψ₀.mem_free ζ).2 hζ)]
    exact (hd.natural _ _ Ψ₀ hα ζ hζ).symm
  refine ⟨(NearDec.carries hL f1 A ⟨α, Ψ₀, q, hq, β, Ψ, D, m1, m2, m3⟩ hA).congr_free h1, fun y hy hc => ?_⟩
  rw [h1 y hy]
  exact cA.pullback Ψ₀ y hy hc

/-- **The local forms near `p`**, for one chart and fields of discs `d_b` near the pieces of `p`. -/
theorem hasLocalDiscsAt_of_hasPieceEnds {d : p.floorPieces → DiscFam δ} (hd : ∀ b, IsDiscField (V b) (d b)) (hV : ∀ b, p.piece b ∈ V b)
    (hM : ∃ (A : p.floorPieces → CenterFam δ) (ΦA : ∀ b, Building.Iso (p.piece b) ((A b).glued (A b).center (A b).center_mem)), HasPieceEnds stdRho X A (famRel Φ ΦA)) :
    HasLocalDiscsAt Φ d := by
  intro Xb Φb hXb
  obtain ⟨A, ΦA, hM⟩ := hM
  have h0 : ∀ b y₀ y s, ((ΦA b).symm.trans (Φb b)).φ.φ ((A b).pr (A b).center y₀) = (Xb b).pr (Xb b).center y → famRel Φ ΦA b y₀ s → pieceRel Φ Φb b y s := fun b y₀ y s h hs => by
    have h1 : (Φb b).φ.symm.φ ((Xb b).pr (Xb b).center y) = (ΦA b).φ.symm.φ ((A b).pr (A b).center y₀) := by rw [← h]; exact (Φb b).φ.symm_φ_apply _
    change X.pr X.center s = Φ.φ.φ (p.pieceIncl b _)
    rw [h1]; exact hs
  filter_upwards [exists_localDiscs stdRho X A Xb (fun b => (ΦA b).symm.trans (Φb b)) hd (fun b => (hd b).invariant _ _ ⟨Φb b⟩ (hV b)) (isOpen_famRel Φ ΦA) (R' := pieceRel Φ Φb) h0 hM] with σ hσ U hU 𝒩
  filter_upwards [hσ U hU 𝒩] with L ⟨e, h1, h2⟩
  refine ⟨e, h1, ?_⟩
  filter_upwards [h2] with x h3 hx
  obtain ⟨κ, hq, β, Ψ, a1, D, a2, a3, a4, a5⟩ := h3 hx
  exact ⟨⟨⟨X.glued x hx, Building.Iso.refl _, κ, hq, β, Ψ, D, a1, a2, a3⟩, a4⟩, a5⟩

/-! ## 3. The conclusion -/

section Conclusion

variable {R : CRRep δ}
  (hU : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) (V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) → UniqueEndsNearId p db)
  (hC : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) (V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) → NearDecompositionCont stdRho p db)
  (hM : ∀ X : ChartData δ, X.IsFull → ∀ d : DiscFam δ, HasStraightMembers X d)
  (hP : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition], ∃ (X : ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (A : p.floorPieces → CenterFam δ) (ΦA : ∀ b, Building.Iso (p.piece b) ((A b).glued (A b).center (A b).center_mem)), X.IsFull ∧ HasPieceEnds stdRho X A (famRel Φ ΦA))
include hU hC hM hP

/-- **Coherent fields of discs near every product of solutions**, from the coordinates at the ends of the glued members (`HasPieceEnds`) for one full chart at each building, with the hypotheses of `coherentDiscsNear_of_hasPieceEnds`. -/
theorem coherentDiscsNear_of_onePieceEnds {K : Type} [PartKeys δ K] : CoherentDiscsNear δ K R := by
  refine coherentDiscsNear_of_hasDiscsNear hU hC hM fun hc 𝒟 a h𝒟 _ p t hp => ?_
  letI Ip : p.Partition := DataKeys.part a p
  obtain ⟨hpa, -, -, hsol⟩ := mem_prodSols.1 hp
  have hgood : ∀ b : p.floorPieces, IsGood R stdRho 𝒟 (DataKeys.key a p b) := fun b => (h𝒟.isGood_piece hc hp b).2.2
  obtain ⟨Vb, hdb, hVb⟩ := exists_pieceFields hpa hsol hgood
  haveI : p.InvariantParts := ⟨fun f => DataKeys.carries a p p hpa f⟩
  letI Ic : ∀ c : p.floorPieces, (p.piece c).Partition := fun c => DataKeys.part (DataKeys.key a p c) (p.piece c)
  have hng := fun c : p.floorPieces => nearGood_piece hpa c (hsol c) (hgood c) hU hC hM
  obtain ⟨X, Φ, A, ΦA, hX, hE⟩ := hP p
  exact hasDiscsNear_of_chart Φ (hasDiscsNearAt_of_local Φ (fun c => (hng c).1) hX hdb hVb (hU p _ Vb hdb hVb) (hC p _ Vb hdb hVb).toId (Λb := fun b => (𝒟 (DataKeys.key a p b)).Λ) (fun c => (hng c).2) (fun h b b' g hg => by rw [DataKeys.key_iso a p p hpa h b b' g hg])
    (hasLocalDiscsAt_of_hasPieceEnds Φ hdb hVb ⟨A, ΦA, hE⟩))

/-- **Coherent fields of discs exist** (D1.C5), from the same statements. -/
theorem coherentDiscsExist_of_onePieceEnds {K : Type} [PartKeys δ K] : CoherentDiscsExist K R := coherentDiscsExist_of_near hU (coherentDiscsNear_of_onePieceEnds hU hC hM hP)

end Conclusion

end SFT.Perturbation
