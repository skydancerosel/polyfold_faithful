import SFT.Perturbation.CollarExistsCompare
import SFT.Perturbation.UniqueSurfacesCentre

/-!
# The collar formula does not depend on the choices

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4.

* `exists_movedTest`: another chart `X'` at `p`: near the identity in `X'` implies near the identity in `X`.
* `CompareAt`, **`exists_compare_at`**, **`CompareAt.change`**: two decompositions of the same building near `p` with different charts, scales and depths have the same values of the collar formula. The input is the uniqueness `UniqueNearId`, for one of the two choices.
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q]
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {db : p.floorPieces → DiscFam δ} {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} {X X' : ChartData δ} {Xb : p.floorPieces → ChartData δ}
  (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φ' : Building.Iso p (X'.glued X'.center X'.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem))

/-! ## 1. Another chart at `p` -/

/-- The places of points of the core of a piece are neither punctures nor nodal points of `p`. -/
theorem ptAt_notMem {b : p.floorPieces} {z : (NodedSurface.sigma (Xb b).Y).S} (hz : z ∉ (Xb b).B.punct ∪ (NodedSurface.sigma (Xb b).Y).nodalPts) : ptAt Φb b z ∉ p.data.punct ∪ p.dom.nodalPts := by
  have h1 : ptAt Φb b z ∉ p.data.punct := by
    rintro (h | h)
    · exact hz (Or.inl (Or.inl (Or.inl ((mem_posAll_ptAt Φb b z).1 h))))
    · exact hz (Or.inl (Or.inr (Or.inl ((mem_negAll_ptAt Φb b z).1 h))))
  rintro (h | ⟨e, he, hx⟩)
  · exact h1 h
  · obtain ⟨x', rfl⟩ := Sym2.mem_iff_exists.1 hx
    have ha := p.agree_piece b
    rcases p.isBuilding.floor_node _ _ he with h | h | h
    · obtain ⟨y', hy'⟩ := ha.node_mem _ x' ⟨he, h⟩
      rw [← hy'] at he
      have h2 := (ha.nodes _ y').1 he
      have h3 : (Φb b).φ.symm.φ ((Xb b).pr (Xb b).center z) ∈ (p.piece b).dom.nodalPts := ⟨_, h2, Sym2.mem_mk_left _ _⟩
      have h4 : (Xb b).pr (Xb b).center z ∈ ((Xb b).glued (Xb b).center (Xb b).center_mem).dom.nodalPts := ((Φb b).symm.nodal_iff _).1 h3
      obtain ⟨z', z1, -, z2⟩ := (MultiDisks.mem_nodalPts_glued _).1 h4
      exact hz (Or.inr (CenterFam.pr_center_injective (A := (Xb b).toFam) z2 ▸ z1))
    · exact h1 (Or.inl (Or.inr ⟨_, h⟩))
    · exact h1 (Or.inr (Or.inr ⟨_, h⟩))

/-- **Near the identity in another chart at `p`.** Let `C` be the transition from `X'` to `X`, over the given isomorphisms `Φ'`, `Φ` of `p` to the centres. For a test for `X` there is one for `X'`, such that a decomposition of a building `α ≅ Ψ'(x')`, `x'` near the centre, which is near the identity in `X'` is near the identity in `X`. -/
theorem exists_movedTest (C : FamChange X'.toFam X X.center_mem (Φ'.symm.trans Φ)) (𝒩 : PieceTest Φ Φb) :
    ∃ 𝒩' : PieceTest Φ' Φb, ∀ᶠ x' in 𝓝 X'.center, ∀ (hx'O : x' ∈ X'.O) (hx' : x' ∈ X'.toFam.O) (hx : C.f x' ∈ X.O) (F : Building.Iso (X'.toFam.glued x' hx') (X.glued (C.f x') hx)), C.Over hx' hx F →
      ∀ {L : ℝ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} (D : Decomposition stdRho L db β α) (Ψ₀ : Building.Iso α (X'.glued x' hx'O)) {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))),
        D.IsNearId Φ' Φb 𝒩' Ψ₀ Ψ → D.IsNearId Φ Φb 𝒩 (Ψ₀.trans F) Ψ := by
  classical
  obtain ⟨Φc, hc⟩ := X'.exists_isoCenter
  obtain ⟨Φd, hdd⟩ := X.exists_isoCenter
  have pc : ∀ (Y : ChartData δ) y, y ∈ MultiDisks.dom Y.𝓕.𝔅.𝒟 (gluePar Y.center.1) := fun Y y => CenterFam.mem_dom_center (A := Y.toFam) y
  -- the points `s` of `X'` at the place of `y`
  let θ : ∀ b, (NodedSurface.sigma (Xb b).Y).S → (NodedSurface.sigma X'.Y).S := fun b y => Φc.φ.symm.φ (Φ'.φ.φ (ptAt Φb b y))
  have θ1 : ∀ b y, X'.pr X'.center (θ b y) = Φ'.φ.φ (ptAt Φb b y) := fun b y => (hc _).symm.trans (Φc.φ.φ_symm_apply _)
  have θ2 : ∀ b, Continuous (θ b) := fun b => by
    have h2 : Continuous ((Xb b).pr (Xb b).center) := continuous_iff_continuousAt.2 fun y => MultiDisks.continuousAt_proj _ (pc _ y)
    exact Φc.φ.symm.φ.continuous.comp (Φ'.φ.φ.continuous.comp (continuous_subtype_val.comp ((Φb b).φ.symm.φ.continuous.comp h2)))
  let ν : (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma X.Y).S := fun s => Φd.φ.symm.φ (Φ.φ.φ (Φ'.φ.symm.φ (X'.pr X'.center s)))
  -- the good open sets
  let G : ∀ b, Fin (𝒩.m b) → Set (NodedSurface.sigma X'.Y).S := fun b i => {s | s ∉ X'.B.punct ∪ (NodedSurface.sigma X'.Y).nodalPts} ∩ {s | ν s ∈ 𝒩.V b i}
  have hG : ∀ b i, IsOpen (G b i) := fun b i => by
    refine IsOpen.inter (X'.hB.finite_punct.isClosed.union (NodedSurface.sigma X'.Y).finite_nodalPts.isClosed).isOpen_compl ((𝒩.isOpen b i).preimage ?_)
    exact Φd.φ.symm.φ.continuous.comp (Φ.φ.φ.continuous.comp (Φ'.φ.symm.φ.continuous.comp (continuous_iff_continuousAt.2 fun y => MultiDisks.continuousAt_proj _ (pc _ y))))
  have hsub : ∀ b i, θ b '' 𝒩.C b i ⊆ G b i := by
    rintro b i _ ⟨y, hy, rfl⟩
    refine ⟨fun h => ptAt_notMem Φb (𝒩.off b i y hy) ?_, ?_⟩
    · have h1 : X'.pr X'.center (θ b y) ∈ (X'.glued X'.center X'.center_mem).data.punct ∨ X'.pr X'.center (θ b y) ∈ (X'.glued X'.center X'.center_mem).dom.nodalPts :=
        h.imp (glueBuilding_mem_punct (mem_glueDom X'.center_mem) (pc _ _)).2 fun h => (MultiDisks.mem_nodalPts_glued _).2 ⟨_, h, (MultiDisks.nodal_mem_dom_iff h).1 (pc _ _), rfl⟩
      rw [θ1] at h1
      exact h1.imp (Φ'.mem_punct _).1 (Φ'.nodal_iff _).1
    · have h1 : ν (θ b y) = Φd.φ.symm.φ (Φ.φ.φ (ptAt Φb b y)) := by
        change Φd.φ.symm.φ (Φ.φ.φ (Φ'.φ.symm.φ (X'.pr X'.center (θ b y)))) = _
        rw [θ1, show Φ'.φ.symm.φ (Φ'.φ.φ (ptAt Φb b y)) = _ from Φ'.φ.symm_φ_apply _]
      refine 𝒩.mem b i y hy _ ?_
      change X.pr X.center (ν (θ b y)) = _
      rw [h1]; exact (hdd _).symm.trans (Φd.φ.φ_symm_apply _)
  choose T t1 t2 t3 using fun b i => exists_compact_between ((𝒩.compact b i).image (θ2 b)) (hG b i) (hsub b i)
  refine ⟨⟨𝒩.m, 𝒩.C, fun b i => interior (T b i), 𝒩.compact, 𝒩.off, fun b i => isOpen_interior, fun b i y hy s hs => ?_⟩, ?_⟩
  · have h1 : s = θ b y := CenterFam.pr_center_injective (A := X'.toFam) ((show X'.pr X'.center s = _ from hs).trans (θ1 b y).symm)
    rw [h1]; exact t2 b i (mem_image_of_mem _ hy)
  have h2 : ∀ᶠ x' in 𝓝 X'.center, ∀ b i, ∀ (hx' : x' ∈ X'.toFam.O) (hx : C.f x' ∈ X.O) (F : Building.Iso (X'.toFam.glued x' hx') (X.glued (C.f x') hx)), C.Over hx' hx F →
      ∀ s ∈ T b i, ∃ t ∈ 𝒩.V b i, t ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (C.f x').1) ∧ F.φ.φ (X'.toFam.pr x' s) = X.pr (C.f x') t :=
    eventually_all.2 fun b => eventually_all.2 fun i => C.exists_forward (T := T b i) ⟨t1 b i, fun s hs => (t3 b i hs).1⟩ (𝒩.isOpen b i) fun s hs => ⟨_, (t3 b i hs).2, pc _ _, ((hdd _).symm.trans (Φd.φ.φ_symm_apply _)).symm⟩
  filter_upwards [h2] with x' h2 hx'O hx' hx F hF L β α D Ψ₀ q hq Ψ hD b i y hy
  obtain ⟨s, s1, s2⟩ := hD b i y hy
  obtain ⟨t, t4, -, t5⟩ := h2 b i hx' hx F hF s (interior_subset s1)
  exact ⟨t, t4, (congrArg F.φ.φ s2).trans t5⟩

/-! ## 2. The values of the collar formula -/

variable {Λb : p.floorPieces → FormSpace δ → ℚ≥0}

/-- **The statement of the comparison**, for the same chart `X` at `p` and first choices `X_b`, `σ`, `U_b`, `𝒩`, `L` and a set `W` of parameters: let `X'_b` be any charts at the pieces, and let `σ'`, then `L'` be large. If a building `≅ Ψ(x)`, `x ∈ W`, has an exact decomposition near the identity for the first choices and one for the second, then the collar formula has the same values. -/
def CompareAt (Λb : p.floorPieces → FormSpace δ → ℚ≥0) (σ : ℝ) (U : ∀ b, Set ((Xb b).Sp 0)) (𝒩 : PieceTest Φ Φb) (L : ℝ) (W : Set (X.Sp 0)) : Prop :=
  ∀ (Xb' : p.floorPieces → ChartData δ) (Φb' : ∀ b, Building.Iso (p.piece b) ((Xb' b).glued (Xb' b).center (Xb' b).center_mem)), ∀ᶠ σ' in atTop,
    ∃ U' : ∀ b, Set ((Xb' b).Sp 0), (∀ b, U' b ∈ 𝓝 (Xb' b).center) ∧ ∃ 𝒩' : PieceTest Φ Φb', ∀ᶠ L' in atTop, ∀ x ∈ W, ∀ hx : x ∈ X.O,
      ∀ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (D : Decomposition stdRho L db β α)
        (α' : Building H 3 (δ.δ 0).δ) (Ψ₀' : Building.Iso α' (X.glued x hx)) (q' : ∀ b, (Xb' b).Sp 0) (hq' : ∀ b, q' b ∈ (Xb' b).O) (β' : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb' b).glued (q' b) (hq' b))) (D' : Decomposition stdRho L' db β' α'),
        (∀ b, q b ∈ U b) → D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) → D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ →
        (∀ b, q' b ∈ U' b) → D'.IsExact (fun b => pullDiscs (Ψ' b) (normDiscs (Xb' b) (db b) σ' (q' b) (hq' b))) → D'.IsNearId Φ Φb' 𝒩' Ψ₀' Ψ' →
          ∀ (e : α'.Forms) (v : ℚ≥0), D'.IsCollarValue Λb e v → D.IsCollarValue Λb ((Ψ₀'.trans Ψ₀.symm).actCLE e) v

/-- **Two decompositions of the same building near `p`**, for the same chart `X` at `p`: for large `σ`, small `U_b`, a fine test `𝒩` and large `L` the comparison `CompareAt` holds near the centre.
The first decomposition is unique by hypothesis (`UniqueNearId`), and the second one can be refined to one of the first kind (`exists_refined`). -/
theorem exists_compare_at (hU : UniqueNearId p db) (hd : ∀ b, IsDiscField (V b) (db b)) (hV : ∀ b, p.piece b ∈ V b) (hX : X.IsFull) (hXb : ∀ b, (Xb b).IsFull) (hS : ∀ b, HasStraightCollar (Xb b) (db b) (Λb b)) :
    ∀ᶠ σ in atTop, ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∃ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop, ∃ W ∈ 𝓝 X.center, CompareAt (db := db) Φ Φb Λb σ U 𝒩 L W := by
  filter_upwards [hU V hd hV X Xb Φ Φb hX hXb, exists_refined Φ Φb hXb hd hV hS] with σ ⟨U, h1, 𝒩, h2⟩ h3
  refine ⟨U, h1, 𝒩, ?_⟩
  filter_upwards [h2, h3 U h1 𝒩, eventually_ge_atTop 0] with L h4 h5 hL
  refine ⟨_, h4, fun Xb' Φb' => ?_⟩
  filter_upwards [h5 Xb' Φb'] with σ' ⟨U', g1, 𝒩', g2⟩
  refine ⟨U', g1, 𝒩', ?_⟩
  filter_upwards [g2] with L' g2 x hx1 hx α Ψ₀ q hq β Ψ D α' Ψ₀' q' hq' β' Ψ' D' a1 a2 a3 b1 b2 b3 e v hv
  obtain ⟨q₂, hq₂, c1, D₂, c2, c3, c4⟩ := g2 x hx α' Ψ₀' q' hq' β' Ψ' D' b1 b2 b3
  have c5 : D₂.IsExact (fun b => pullDiscs (Building.Iso.refl ((Xb b).glued (q₂ b) (hq₂ b))) (normDiscs (Xb b) (db b) σ (q₂ b) (hq₂ b))) := c2.mono fun b x _ h hh => ⟨h, hh, Eventually.of_forall fun _ => rfl⟩
  obtain ⟨T⟩ := hx1 hx α' Ψ₀' q₂ hq₂ _ (fun _ => Building.Iso.refl _) D₂ α Ψ₀ q hq β Ψ D c1 a1 c5 a2 c3 a3
  exact T.isCollarValue (c2.mdifferentiableAt hL) (a2.mdifferentiableAt hL) (c4 e v hv)

variable {Φ Φb}

/-- **Two decompositions of the same building near `p`**, for different charts `X`, `X'` at `p` and at the pieces. `x'` is a point of `X'` near the centre, `x ∈ W` its image under the transition; the first decomposition, of `Ψ(x)`, and the second one, of `Ψ'(x')`, have the same values of the collar formula. -/
theorem CompareAt.change {σ : ℝ} {U : ∀ b, Set ((Xb b).Sp 0)} {𝒩 : PieceTest Φ Φb} {L : ℝ} {W : Set (X.Sp 0)} (h : CompareAt (db := db) Φ Φb Λb σ U 𝒩 L W) (hW : W ∈ 𝓝 X.center)
    (Φ' : Building.Iso p (X'.glued X'.center X'.center_mem)) (Xb' : p.floorPieces → ChartData δ) (Φb' : ∀ b, Building.Iso (p.piece b) ((Xb' b).glued (Xb' b).center (Xb' b).center_mem)) : ∀ᶠ σ' in atTop,
        ∃ U' : ∀ b, Set ((Xb' b).Sp 0), (∀ b, U' b ∈ 𝓝 (Xb' b).center) ∧ ∃ 𝒩' : PieceTest Φ' Φb', ∀ᶠ L' in atTop, ∀ᶠ x' in 𝓝 X'.center, ∀ hx' : x' ∈ X'.O, ∃ x ∈ W, ∃ (hx : x ∈ X.O) (F : Building.Iso (X'.glued x' hx') (X.glued x hx)),
          ∀ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (D : Decomposition stdRho L db β α)
            (α' : Building H 3 (δ.δ 0).δ) (Ψ₀' : Building.Iso α' (X'.glued x' hx')) (q' : ∀ b, (Xb' b).Sp 0) (hq' : ∀ b, q' b ∈ (Xb' b).O) (β' : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb' b).glued (q' b) (hq' b))) (D' : Decomposition stdRho L' db β' α'),
            (∀ b, q b ∈ U b) → D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) → D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ →
            (∀ b, q' b ∈ U' b) → D'.IsExact (fun b => pullDiscs (Ψ' b) (normDiscs (Xb' b) (db b) σ' (q' b) (hq' b))) → D'.IsNearId Φ' Φb' 𝒩' Ψ₀' Ψ' →
              ∀ (e : α'.Forms) (v : ℚ≥0), D'.IsCollarValue Λb e v → D.IsCollarValue Λb (((Ψ₀'.trans F).trans Ψ₀.symm).actCLE e) v := by
  filter_upwards [h Xb' Φb'] with σ' ⟨U', g1, 𝒩₁, g2⟩
  obtain ⟨C⟩ := FamChange.nonempty (A := X'.toFam) X.center_mem (Φ'.symm.trans Φ)
  obtain ⟨𝒩', g3⟩ := exists_movedTest (db := db) Φ Φ' Φb' C 𝒩₁
  refine ⟨U', g1, 𝒩', ?_⟩
  filter_upwards [g2] with L' g4
  filter_upwards [g3, C.eventually_iso, eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually hW)] with x' k1 k2 k3 hx'
  have hx'F := (mem_toFam hx').choose
  obtain ⟨-, -, hx, F, hF⟩ := k2 hx'F
  refine ⟨C.f x', k3 hx'F, hx, F, fun α Ψ₀ q hq β Ψ D α' Ψ₀' q' hq' β' Ψ' D' a1 a2 a3 b1 b2 b3 => ?_⟩
  exact g4 _ (k3 hx'F) hx α Ψ₀ q hq β Ψ D α' (Ψ₀'.trans F) q' hq' β' Ψ' D' a1 a2 a3 b1 b2 (k1 hx' hx'F hx F hF D' Ψ₀' Ψ' b3)

end SFT.Perturbation
