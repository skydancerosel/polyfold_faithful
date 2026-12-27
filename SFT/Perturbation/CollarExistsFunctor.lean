import SFT.Perturbation.PartitionIso
import SFT.Perturbation.CollarExistsTest
import SFT.Perturbation.PieceLimitsAssembly
import SFT.Perturbation.VisibleLimitsFinal

/-!
# The collar formula defines a functor near `p`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4 (i) and (iii).

* `exists_iso_of_formClass`: pairs with the same class are isomorphic.
* `exists_autTest`: an automorphism of the centre of the chart, in the place of a transition.
* `exists_renamed`: an isomorphism of `p` renames the pieces of a decomposition.
* `exists_compare_aut`: the values at two isomorphic members of the chart agree.
* **`exists_isCollarAt`**: there is a function `Λ` on the pairs (building, form) with the property `IsCollarAt`.

The floors of `p` may be divided into parts which are not connected; then it is assumed that the automorphisms of `p` carry the parts to parts (`Building.InvariantParts`), which holds for the connected pieces.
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
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- **Two pairs with the same class are isomorphic.** -/
theorem exists_iso_of_formClass [HasProperEmbedding E Q] {α β : Building H 3 (δ.δ 0).δ} {e : α.Forms} {e' : β.Forms} (h : formClass α e = formClass β e') : ∃ f : Building.Iso α β, f.actCLE e = e' := by
  obtain ⟨⟨⟨⟨⟨α', β', f⟩, m, m'⟩, w⟩, hw⟩, hg1, hg2⟩ := (GroupoidStr.π_eq_π_iff _).1 h
  change w = (formsFunctor δ).objMk (α, none) e at hg1
  subst hg1
  have h1 : ((α, none) : (buildings δ).Obj) = (α', m) := hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  have h2 : (formsFunctor δ).objMk (β', m') (f.actCLE e) = (formsFunctor δ).objMk (β, none) e' := hg2
  have h3 : ((β', m') : (buildings δ).Obj) = (β, none) := congrArg Sigma.fst h2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
  exact ⟨f, BanachFunctor.objMk_eq_iff.1 h2⟩

/-- Every automorphism of the building at the centre gives an isomorphism of the members. -/
theorem exists_actIso {X : ChartData δ} (g : X.Aut) {x : X.Sp 0} (hx : x ∈ X.O) :
    ∃ F : Building.Iso (X.glued x hx) (X.glued (act g x) (act_mem g hx)), ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1), F.φ.φ (X.pr x y) = X.pr (act g x) (g.φ.φ y) :=
  BuildingFamily.exists_canonIso X.h₀ X.hP X.hL g (mem_glueDom hx) (goodAt hx).param X.hβ (mem_range hx) (isBuilding hx) (isBuilding (act_mem g hx))

theorem exists_centerAut {X : ChartData δ} (g : X.Aut) :
    ∃ F : Building.Iso (X.glued X.center X.center_mem) (X.glued X.center X.center_mem), ∀ y, F.φ.φ (X.pr X.center y) = X.pr X.center (g.φ.φ y) := by
  obtain ⟨Φc, hc⟩ := X.exists_isoCenter
  refine ⟨(Φc.symm.trans g).trans Φc, fun y => ?_⟩
  change Φc.φ.φ (g.φ.φ (Φc.φ.symm.φ (X.pr X.center y))) = _
  rw [← hc y, Φc.φ.symm_φ_apply, hc]

variable [CompactSpace Q] [HasProperEmbedding E Q] {p : Building H 3 (δ.δ 0).δ} [p.Partition] {db : p.floorPieces → DiscFam δ} {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} {X X' : ChartData δ} {Xb : p.floorPieces → ChartData δ}
  (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem))

/-- **The test at the other member.** Let `ĝ` be the automorphism of the member at the centre which belongs to `g`. Near the identity at `x`, for `Φ`, implies near the identity at `x₂ = g ∗ x`, for `ĝ ∘ Φ`. -/
theorem exists_autTest (g : X.Aut) {F₀ : Building.Iso (X.glued X.center X.center_mem) (X.glued X.center X.center_mem)} (hF₀ : ∀ y, F₀.φ.φ (X.pr X.center y) = X.pr X.center (g.φ.φ y)) (𝒩 : PieceTest (Φ.trans F₀) Φb) :
    ∃ 𝒩' : PieceTest Φ Φb, ∀ᶠ x in 𝓝 X.center, ∀ (hx : x ∈ X.O) (x₂ : X.Sp 0) (hx₂ : x₂ ∈ X.O) (F : Building.Iso (X.glued x hx) (X.glued x₂ hx₂)), (∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1), F.φ.φ (X.pr x y) = X.pr x₂ (g.φ.φ y)) →
      ∀ {L : ℝ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} (D : Decomposition stdRho L db β α) (Ψ₀ : Building.Iso α (X.glued x hx)) {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))),
        D.IsNearId Φ Φb 𝒩' Ψ₀ Ψ → D.IsNearId (Φ.trans F₀) Φb 𝒩 (Ψ₀.trans F) Ψ := by
  classical
  obtain ⟨Φc, hc⟩ := X.exists_isoCenter
  have pc : ∀ (Y : ChartData δ) y, y ∈ MultiDisks.dom Y.𝓕.𝔅.𝒟 (gluePar Y.center.1) := fun Y y => CenterFam.mem_dom_center (A := Y.toFam) y
  let θ : ∀ b, (NodedSurface.sigma (Xb b).Y).S → (NodedSurface.sigma X.Y).S := fun b y => Φc.φ.symm.φ (Φ.φ.φ (ptAt Φb b y))
  have θ1 : ∀ b y, X.pr X.center (θ b y) = Φ.φ.φ (ptAt Φb b y) := fun b y => (hc _).symm.trans (Φc.φ.φ_symm_apply _)
  have θ2 : ∀ b, Continuous (θ b) := fun b => by
    have h2 : Continuous ((Xb b).pr (Xb b).center) := continuous_iff_continuousAt.2 fun y => MultiDisks.continuousAt_proj _ (pc _ y)
    exact Φc.φ.symm.φ.continuous.comp (Φ.φ.φ.continuous.comp (continuous_subtype_val.comp ((Φb b).φ.symm.φ.continuous.comp h2)))
  let G : ∀ b, Fin (𝒩.m b) → Set (NodedSurface.sigma X.Y).S := fun b i => {s | s ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts} ∩ {s | g.φ.φ s ∈ 𝒩.V b i}
  have hG : ∀ b i, IsOpen (G b i) := fun b i =>
    IsOpen.inter (X.hB.finite_punct.isClosed.union (NodedSurface.sigma X.Y).finite_nodalPts.isClosed).isOpen_compl ((𝒩.isOpen b i).preimage g.φ.φ.continuous)
  have hsub : ∀ b i, θ b '' 𝒩.C b i ⊆ G b i := by
    rintro b i _ ⟨y, hy, rfl⟩
    refine ⟨fun h => ptAt_notMem Φb (𝒩.off b i y hy) ?_, 𝒩.mem b i y hy _ ?_⟩
    · have h1 : X.pr X.center (θ b y) ∈ (X.glued X.center X.center_mem).data.punct ∨ X.pr X.center (θ b y) ∈ (X.glued X.center X.center_mem).dom.nodalPts :=
        h.imp (glueBuilding_mem_punct (mem_glueDom X.center_mem) (pc _ _)).2 fun h => (MultiDisks.mem_nodalPts_glued _).2 ⟨_, h, (MultiDisks.nodal_mem_dom_iff h).1 (pc _ _), rfl⟩
      rw [θ1] at h1
      exact h1.imp (Φ.mem_punct _).1 (Φ.nodal_iff _).1
    · change X.pr X.center (g.φ.φ (θ b y)) = F₀.φ.φ (Φ.φ.φ (ptAt Φb b y))
      rw [← hF₀, θ1]
  choose T t1 t2 t3 using fun b i => exists_compact_between ((𝒩.compact b i).image (θ2 b)) (hG b i) (hsub b i)
  refine ⟨⟨𝒩.m, 𝒩.C, fun b i => interior (T b i), 𝒩.compact, 𝒩.off, fun b i => isOpen_interior, fun b i y hy s hs => ?_⟩, ?_⟩
  · have h1 : s = θ b y := CenterFam.pr_center_injective (A := X.toFam) ((show X.pr X.center s = _ from hs).trans (θ1 b y).symm)
    rw [h1]; exact t2 b i (mem_image_of_mem _ hy)
  have h2 : ∀ᶠ x in 𝓝 X.center, ∀ b i, ∀ s ∈ T b i, s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) :=
    eventually_all.2 fun b => eventually_all.2 fun i => (CenterFam.visible_center (A := X.toFam) (K := T b i) ⟨t1 b i, fun s hs => (t3 b i hs).1⟩).mono fun x hx s hs => (hx s hs).1
  filter_upwards [h2] with x h2 hx x₂ hx₂ F hF L β α D Ψ₀ q hq Ψ hD b i y hy
  obtain ⟨s, s1, s2⟩ := hD b i y hy
  exact ⟨g.φ.φ s, (t3 b i (interior_subset s1)).2, (congrArg F.φ.φ s2).trans (hF s (h2 b i s (interior_subset s1)))⟩

/-- **The automorphisms of `p` keep the data of the parts.** This holds if isomorphic parts have the same data; for the parts of a building with a marked sphere, isomorphic parts on different sides of the sphere may have different data. -/
def SameData (db : p.floorPieces → DiscFam δ) (Λb : p.floorPieces → FormSpace δ → ℚ≥0) : Prop :=
  ∀ (h : Building.Iso p p) (b b' : p.floorPieces) (g : Building.Iso (p.piece b) (p.piece b')), (∀ y, p.pieceIncl b' (g.φ.φ y) = h.φ.φ (p.pieceIncl b y)) → db b = db b' ∧ Λb b = Λb b'

variable {Λb : p.floorPieces → FormSpace δ → ℚ≥0}

/-- **An automorphism `h` of `p` renames the pieces.** There are charts `X'_b` at the pieces, the `X_b` with other names, such that the exact decompositions near the identity for `h ∘ Φ`, `X_b` are, with other names of the pieces, those for `Φ` and `X'_b`, with the same values of the collar formula. -/
theorem exists_renamed [p.InvariantParts] (hs : SameData db Λb) (h : Building.Iso p p) :
    ∃ (Xb' : p.floorPieces → ChartData δ) (Φb' : ∀ b, Building.Iso (p.piece b) ((Xb' b).glued (Xb' b).center (Xb' b).center_mem)), ∀ (σ : ℝ) (U' : ∀ b, Set ((Xb' b).Sp 0)), (∀ b, U' b ∈ 𝓝 (Xb' b).center) → ∀ 𝒩' : PieceTest Φ Φb',
      ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∃ 𝒩 : PieceTest (h.trans Φ) Φb, ∀ {L : ℝ} {x : X.Sp 0} {hx : x ∈ X.O} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} (D : Decomposition stdRho L db β α) (Ψ₀ : Building.Iso α (X.glued x hx))
        (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))), (∀ b, q b ∈ U b) → D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) → D.IsNearId (h.trans Φ) Φb 𝒩 Ψ₀ Ψ →
          ∃ (q' : ∀ b, (Xb' b).Sp 0) (hq' : ∀ b, q' b ∈ (Xb' b).O) (β' : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb' b).glued (q' b) (hq' b))) (D' : Decomposition stdRho L db β' α), (∀ b, q' b ∈ U' b) ∧
            D'.IsExact (fun b => pullDiscs (Ψ' b) (normDiscs (Xb' b) (db b) σ (q' b) (hq' b))) ∧ D'.IsNearId Φ Φb' 𝒩' Ψ₀ Ψ' ∧ ∀ (e : α.Forms) (v : ℚ≥0), D.IsCollarValue Λb e v → D'.IsCollarValue Λb e v := by
  classical
  obtain ⟨κ, hκ, hg⟩ := Building.exists_partsEquiv h (Building.InvariantParts.carries h)
  choose g hg using hg
  let ε : p.floorPieces ≃ p.floorPieces := (Equiv.ofBijective κ hκ).symm
  have hε : ∀ b, κ (ε b) = b := fun b => (Equiv.ofBijective κ hκ).apply_symm_apply b
  -- the isomorphisms `ε(b) ≅ b`
  have hg' : ∀ b, ∃ f : Building.Iso (p.piece (ε b)) (p.piece b), ∀ y, p.pieceIncl b (f.φ.φ y) = h.φ.φ (p.pieceIncl (ε b) y) := fun b => by
    have h1 := hg (ε b)
    generalize g (ε b) = f at h1
    revert f
    rw [hε b]
    exact fun f h1 => ⟨f, h1⟩
  choose f hf using hg'
  have hd : (fun b => db (ε b)) = db := funext fun b => (hs h _ _ (f b) (hf b)).1
  have hΛ : (fun b => Λb (ε b)) = Λb := funext fun b => (hs h _ _ (f b) (hf b)).2
  refine ⟨fun b => Xb (ε b), fun b => (f b).symm.trans (Φb (ε b)), fun σ U' hU' 𝒩' => ?_⟩
  -- the names
  have key : ∀ b y, h.φ.φ (ptAt Φb (ε b) y) = ptAt (Xb := fun b => Xb (ε b)) (fun b => (f b).symm.trans (Φb (ε b))) b y := fun b y => (hf b _).symm
  have h0 : ∀ {P : p.floorPieces → Type} (u : ∀ b, P (ε b)), ∃ u' : ∀ c, P c, ∀ b, u' (ε b) = u b := fun {P} u => ⟨(Equiv.piCongrLeft P ε) u, fun b => Equiv.piCongrLeft_apply_apply P ε u b⟩
  obtain ⟨U, hU⟩ := h0 (P := fun c => Set ((Xb c).Sp 0)) U'
  let P : p.floorPieces → Type := fun c => {t : Σ m : ℕ, (Fin m → Set (NodedSurface.sigma (Xb c).Y).S) × (Fin m → Set (NodedSurface.sigma X.Y).S) //
    (∀ i, IsCompact (t.2.1 i)) ∧ (∀ i, ∀ y ∈ t.2.1 i, y ∉ (Xb c).B.punct ∪ (NodedSurface.sigma (Xb c).Y).nodalPts) ∧ (∀ i, IsOpen (t.2.2 i)) ∧ ∀ i, ∀ y ∈ t.2.1 i, ∀ s, pieceRel (h.trans Φ) Φb c y s → s ∈ t.2.2 i}
  obtain ⟨t, ht⟩ := h0 (P := P) fun b => ⟨⟨𝒩'.m b, 𝒩'.C b, 𝒩'.V b⟩, 𝒩'.compact b, 𝒩'.off b, 𝒩'.isOpen b, fun i y hy s hs => 𝒩'.mem b i y hy s (hs.trans (congrArg Φ.φ.φ (key b y)))⟩
  refine ⟨U, fun c => ?_, ⟨fun c => (t c).1.1, fun c => (t c).1.2.1, fun c => (t c).1.2.2, fun c => (t c).2.1, fun c => (t c).2.2.1, fun c => (t c).2.2.2.1, fun c => (t c).2.2.2.2⟩, ?_⟩
  · obtain ⟨b, rfl⟩ := ε.surjective c
    rw [hU b]; exact hU' b
  intro L x hx β α D Ψ₀ q hq Ψ hq1 hD hN
  have hN' : ∀ b (i : Fin (𝒩'.m b)), ∀ y ∈ 𝒩'.C b i, ∃ s ∈ 𝒩'.V b i, Ψ₀.φ.φ (D.Θ ⟨ε b, (Ψ (ε b)).φ.symm.φ ((Xb (ε b)).pr (q (ε b)) y)⟩) = X.pr x s := fun b => by
    have h1 : ∀ i : Fin (t (ε b)).1.1, ∀ y ∈ (t (ε b)).1.2.1 i, ∃ s ∈ (t (ε b)).1.2.2 i, Ψ₀.φ.φ (D.Θ ⟨ε b, (Ψ (ε b)).φ.symm.φ ((Xb (ε b)).pr (q (ε b)) y)⟩) = X.pr x s := hN (ε b)
    rw [ht b] at h1
    exact h1
  have aux : ∀ d' : p.floorPieces → DiscFam δ, (fun b => db (ε b)) = d' → ∀ Λ' : p.floorPieces → FormSpace δ → ℚ≥0, (fun b => Λb (ε b)) = Λ' → ∃ D' : Decomposition stdRho L d' (fun b => β (ε b)) α,
      D'.IsExact (fun b => pullDiscs (Ψ (ε b)) (normDiscs (Xb (ε b)) (d' b) σ (q (ε b)) (hq (ε b)))) ∧ (∀ b (i : Fin (𝒩'.m b)), ∀ y ∈ 𝒩'.C b i, ∃ s ∈ 𝒩'.V b i, Ψ₀.φ.φ (D'.Θ ⟨b, (Ψ (ε b)).φ.symm.φ ((Xb (ε b)).pr (q (ε b)) y)⟩) = X.pr x s) ∧
      ∀ (e : α.Forms) (v : ℚ≥0), D.IsCollarValue Λb e v → D'.IsCollarValue Λ' e v := by
    rintro _ rfl _ rfl
    exact ⟨D.reindex ε, D.reindex_isExact ε hD, hN', fun e v hv => (reindex_isCollarValue ε).2 hv⟩
  obtain ⟨D', a1, a2, a3⟩ := aux _ hd _ hΛ
  exact ⟨fun b => q (ε b), fun b => hq (ε b), fun b => β (ε b), fun b => Ψ (ε b), D', fun b => hU b ▸ hq1 (ε b), a1, a2, a3⟩

variable {Φ Φb} in
/-- **The values at two isomorphic members.** The first decomposition, of `Ψ(x₂)`, `x₂ ∈ W`, belongs to the first choices; the second one belongs to the same charts, but a large scale and a large depth, and is a decomposition of `Ψ(x)`, where `x₂ = g ∗ x`. The collar formula has the same values. -/
theorem CompareAt.aut [p.InvariantParts] {σ : ℝ} {U : ∀ b, Set ((Xb b).Sp 0)} {𝒩 : PieceTest Φ Φb} {L : ℝ} {W : Set (X.Sp 0)} (hC : CompareAt (db := db) Φ Φb Λb σ U 𝒩 L W) (hs : SameData db Λb) (g : X.Aut) : ∀ᶠ σ' in atTop,
    ∃ U' : ∀ b, Set ((Xb b).Sp 0), (∀ b, U' b ∈ 𝓝 (Xb b).center) ∧ ∃ 𝒩' : PieceTest Φ Φb, ∀ᶠ L' in atTop, ∀ᶠ x in 𝓝 X.center, ∀ (hx : x ∈ X.O), ∀ x₂ ∈ W, ∀ (hx₂ : x₂ ∈ X.O) (F : Building.Iso (X.glued x hx) (X.glued x₂ hx₂)), (∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1), F.φ.φ (X.pr x y) = X.pr x₂ (g.φ.φ y)) →
          ∀ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x₂ hx₂)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (D : Decomposition stdRho L db β α)
            (α' : Building H 3 (δ.δ 0).δ) (Ψ₀' : Building.Iso α' (X.glued x hx)) (q' : ∀ b, (Xb b).Sp 0) (hq' : ∀ b, q' b ∈ (Xb b).O) (β' : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))) (D' : Decomposition stdRho L' db β' α'),
            (∀ b, q b ∈ U b) → D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) → D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ →
            (∀ b, q' b ∈ U' b) → D'.IsExact (fun b => pullDiscs (Ψ' b) (normDiscs (Xb b) (db b) σ' (q' b) (hq' b))) → D'.IsNearId Φ Φb 𝒩' Ψ₀' Ψ' →
              ∀ (e : α'.Forms) (v : ℚ≥0), D'.IsCollarValue Λb e v → D.IsCollarValue Λb (((Ψ₀'.trans F).trans Ψ₀.symm).actCLE e) v := by
  obtain ⟨F₀, hF₀⟩ := exists_centerAut g
  obtain ⟨Xb', Φb', hR⟩ := exists_renamed Φ Φb hs ((Φ.trans F₀).trans Φ.symm)
  have hh : ((Φ.trans F₀).trans Φ.symm).trans Φ = Φ.trans F₀ := Building.Iso.ext (by ext x; exact Φ.φ.φ_symm_apply _)
  rw [hh] at hR
  filter_upwards [hC Xb' Φb'] with σ' ⟨U₁, u1, 𝒩₁, h1⟩
  obtain ⟨U', u2, 𝒩₂, h2⟩ := hR σ' U₁ u1 𝒩₁
  obtain ⟨𝒩', h3⟩ := exists_autTest (db := db) Φ Φb g hF₀ 𝒩₂
  refine ⟨U', u2, 𝒩', ?_⟩
  filter_upwards [h1] with L' h1
  filter_upwards [h3] with x h3 hx x₂ hx₂W hx₂ F hF α Ψ₀ q hq β Ψ D α' Ψ₀' q' hq' β' Ψ' D' a1 a2 a3 b1 b2 b3 e v hv
  obtain ⟨q₁, hq₁, β₁, Ψ₁, D₁, c1, c2, c3, c4⟩ := h2 D' (Ψ₀'.trans F) q' hq' Ψ' b1 b2 (h3 hx x₂ hx₂ F hF D' Ψ₀' Ψ' b3)
  exact h1 x₂ hx₂W hx₂ α Ψ₀ q hq β Ψ D α' (Ψ₀'.trans F) q₁ hq₁ β₁ Ψ₁ D₁ a1 a2 a3 c1 c2 c3 e v (c4 e v hv)

/-- **The first choices**, with the values of the collar formula: `Λ` has at the buildings `α ≅ Ψ(x)`, `x ∈ W`, the values of the formula for all exact decompositions near the identity for `σ`, `U_b`, `𝒩`, `L`. -/
def IsValueOn (db : p.floorPieces → DiscFam δ) (Λb : p.floorPieces → FormSpace δ → ℚ≥0) (σ : ℝ) (U : ∀ b, Set ((Xb b).Sp 0)) (𝒩 : PieceTest Φ Φb) (L : ℝ) (W : Set (X.Sp 0)) (Λ : FormSpace δ → ℚ≥0) : Prop :=
  ∀ x ∈ W, ∀ (hx : x ∈ X.O) (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (D : Decomposition stdRho L db β α),
    (∀ b, q b ∈ U b) → D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) → D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ → ∀ e : α.Forms, D.IsCollarValue Λb e (Λ (formClass α e))

/-- **The collar formula defines a function on the pairs** (building, form) near `p`. -/
theorem exists_isValueOn [p.InvariantParts] (hN : NearDecompositionId stdRho p db fun _ => True) (hs : SameData db Λb) (hX : X.IsFull) (hXb : ∀ b, (Xb b).IsFull) {σ : ℝ} {U : ∀ b, Set ((Xb b).Sp 0)} {𝒩 : PieceTest Φ Φb} {L : ℝ} {W : Set (X.Sp 0)}
    (hC : CompareAt (db := db) Φ Φb Λb σ U 𝒩 L W) (hW : W ∈ 𝓝 X.center) : ∃ W' ∈ 𝓝 X.center, W' ⊆ W ∧ ∃ Λ : FormSpace δ → ℚ≥0, IsValueOn Φ Φb db Λb σ U 𝒩 L W' Λ := by
  classical
  have := Fintype.ofFinite X.Aut
  obtain ⟨σ', h1, h2⟩ := ((eventually_all.2 fun g : X.Aut => hC.aut hs g).and (hN X Xb Φ Φb hX hXb)).exists
  choose U' u1 𝒩' h1 using h1
  -- one test for all automorphisms
  have hT : ∀ s : Finset X.Aut, ∃ 𝒩₀ : PieceTest Φ Φb, ∀ g ∈ s, ∀ {L : ℝ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} (D : Decomposition stdRho L db β α) {x : X.Sp 0} {hx : x ∈ X.O} (Ψ₀ : Building.Iso α (X.glued x hx)) {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O}
      (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))), D.IsNearId Φ Φb 𝒩₀ Ψ₀ Ψ → D.IsNearId Φ Φb (𝒩' g) Ψ₀ Ψ := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨NearTest.empty _ _ _ _, fun g hg => absurd hg (Finset.notMem_empty g)⟩
    | insert g s _ ih =>
      obtain ⟨𝒩₀, h⟩ := ih
      refine ⟨(𝒩' g).union 𝒩₀, fun g' hg' L β α D x hx Ψ₀ q hq Ψ hD => ?_⟩
      rcases Finset.mem_insert.1 hg' with rfl | h'
      · exact hD.left
      · exact h g' h' D Ψ₀ Ψ hD.right
  obtain ⟨𝒩₀, h𝒩₀⟩ := hT Finset.univ
  obtain ⟨L', h3, h4⟩ := ((eventually_all.2 h1).and (h2 (fun b => ⋂ g, U' g b) (fun b => (iInter_mem).2 fun g => u1 g b) 𝒩₀)).exists
  refine ⟨_, inter_mem hW ((eventually_all.2 h3).and h4), inter_subset_left, ?_⟩
  -- the values of a class
  let Val : FormSpace δ → ℚ≥0 → Prop := fun w v => ∃ (x : X.Sp 0) (_ : x ∈ W) (hx : x ∈ X.O) (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ)
    (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (D : Decomposition stdRho L db β α) (e : α.Forms), (∀ b, q b ∈ U b) ∧ D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) ∧ D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ ∧ formClass α e = w ∧ D.IsCollarValue Λb e v ∧
      ∀ v', (∃ (x' : X.Sp 0) (_ : x' ∈ W) (hx' : x' ∈ X.O) (α' : Building H 3 (δ.δ 0).δ) (Ψ₀' : Building.Iso α' (X.glued x' hx')) (q' : ∀ b, (Xb b).Sp 0) (hq' : ∀ b, q' b ∈ (Xb b).O) (β' : p.floorPieces → Building H 3 (δ.δ 0).δ)
        (Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))) (D' : Decomposition stdRho L db β' α') (e' : α'.Forms), (∀ b, q' b ∈ U b) ∧ D'.IsExact (fun b => pullDiscs (Ψ' b) (normDiscs (Xb b) (db b) σ (q' b) (hq' b))) ∧ D'.IsNearId Φ Φb 𝒩 Ψ₀' Ψ' ∧ formClass α' e' = w ∧ D'.IsCollarValue Λb e' v') → v' = v
  refine ⟨fun w => if h : ∃ v, Val w v then h.choose else 0, fun x₁ hx₁ hx α₁ Ψ₁ q₁ hq₁ β₁ Ψb₁ D₁ a1 a2 a3 e₁ => ?_⟩
  obtain ⟨hxW, k1, k2⟩ := hx₁
  obtain ⟨α', Ψ₀', q', hq', β', Ψ', b1, D', b2, b3, -⟩ := k2 hx
  have b1' : ∀ g b, q' b ∈ U' g b := fun g b => mem_iInter.1 (b1 b) g
  have hN' : ∀ g : X.Aut, D'.IsNearId Φ Φb (𝒩' g) Ψ₀' Ψ' := fun g => h𝒩₀ g (Finset.mem_univ g) D' Ψ₀' Ψ' b3
  let e' : α'.Forms := (Ψ₁.trans Ψ₀'.symm).actCLE e₁
  obtain ⟨v, hv, -⟩ := D'.existsUnique_collarValue Λb e'
  -- the value for all decompositions of isomorphic pairs
  have key : ∀ (x₂ : X.Sp 0) (_ : x₂ ∈ W) (hx₂ : x₂ ∈ X.O) (α₂ : Building H 3 (δ.δ 0).δ) (Ψ₂ : Building.Iso α₂ (X.glued x₂ hx₂)) (q₂ : ∀ b, (Xb b).Sp 0) (hq₂ : ∀ b, q₂ b ∈ (Xb b).O) (β₂ : p.floorPieces → Building H 3 (δ.δ 0).δ)
      (Ψb₂ : ∀ b, Building.Iso (β₂ b) ((Xb b).glued (q₂ b) (hq₂ b))) (D₂ : Decomposition stdRho L db β₂ α₂) (e₂ : α₂.Forms), (∀ b, q₂ b ∈ U b) → D₂.IsExact (fun b => pullDiscs (Ψb₂ b) (normDiscs (Xb b) (db b) σ (q₂ b) (hq₂ b))) → D₂.IsNearId Φ Φb 𝒩 Ψ₂ Ψb₂ →
        formClass α₂ e₂ = formClass α₁ e₁ → D₂.IsCollarValue Λb e₂ v := by
    intro x₂ hx₂W hx₂ α₂ Ψ₂ q₂ hq₂ β₂ Ψb₂ D₂ e₂ c1 c2 c3 hf
    obtain ⟨f, rfl⟩ := exists_iso_of_formClass hf.symm
    obtain ⟨g, -, hg⟩ := hX x₁ x₂ hx hx₂ ((Ψ₁.symm.trans f).trans Ψ₂)
    have h5 := k1 g hx x₂ hx₂W hx₂ _ hg α₂ Ψ₂ q₂ hq₂ β₂ Ψb₂ D₂ α' Ψ₀' q' hq' β' Ψ' D' c1 c2 c3 (b1' g) b2 (hN' g) e' v hv
    have h6 : (((Ψ₀'.trans ((Ψ₁.symm.trans f).trans Ψ₂)).trans Ψ₂.symm).actCLE e') = f.actCLE e₁ := by
      rw [← Building.Iso.actCLE_trans]
      refine congrArg (fun F : Building.Iso α₁ α₂ => F.actCLE e₁) (Building.Iso.ext (NodedSurface.Iso.ext fun x => ?_))
      change Ψ₂.φ.symm.φ (Ψ₂.φ.φ (f.φ.φ (Ψ₁.φ.symm.φ (Ψ₀'.φ.φ (Ψ₀'.φ.symm.φ (Ψ₁.φ.φ x)))))) = f.φ.φ x
      rw [Ψ₀'.φ.φ_symm_apply, Ψ₁.φ.symm_φ_apply, Ψ₂.φ.symm_φ_apply]
    rwa [h6] at h5
  have h7 := key x₁ hxW hx α₁ Ψ₁ q₁ hq₁ β₁ Ψb₁ D₁ e₁ a1 a2 a3 rfl
  have h8 : ∃ v, Val (formClass α₁ e₁) v := ⟨v, x₁, hxW, hx, α₁, Ψ₁, q₁, hq₁, β₁, Ψb₁, D₁, e₁, a1, a2, a3, rfl, h7, fun v' ⟨x₂, z1, z2, α₂, Ψ₂, q₂, z3, β₂, Ψb₂, D₂, e₂, c1, c2, c3, c4, c5⟩ =>
    (D₂.existsUnique_collarValue Λb e₂).unique c5 (key x₂ z1 z2 α₂ Ψ₂ q₂ z3 β₂ Ψb₂ D₂ e₂ c1 c2 c3 c4)⟩
  have h9 : (if h : ∃ v, Val (formClass α₁ e₁) v then h.choose else 0) = v := by
    rw [dif_pos h8]
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h10⟩ := h8.choose_spec
    exact (h10 v ⟨x₁, hxW, hx, α₁, Ψ₁, q₁, hq₁, β₁, Ψb₁, D₁, e₁, a1, a2, a3, rfl, h7⟩).symm
  change D₁.IsCollarValue Λb e₁ (if h : ∃ v, Val (formClass α₁ e₁) v then h.choose else 0)
  rw [h9]; exact h7

variable {Φ Φb} in
/-- **This function has the property `IsCollarAt`**, for all charts at `p` and at the pieces, all scales and all depths. -/
theorem IsValueOn.isCollarAt (hN : NearDecompositionId stdRho p db fun _ => True) {σ : ℝ} {U : ∀ b, Set ((Xb b).Sp 0)} {𝒩 : PieceTest Φ Φb} {L : ℝ} {W : Set (X.Sp 0)} {Λ : FormSpace δ → ℚ≥0} (hΛ : IsValueOn Φ Φb db Λb σ U 𝒩 L W Λ)
    (hC : CompareAt (db := db) Φ Φb Λb σ U 𝒩 L W) (hW : W ∈ 𝓝 X.center)
    (hE : ∀ x ∈ W, ∀ hx : x ∈ X.O, ∃ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))),
      (∀ b, q b ∈ U b) ∧ ∃ D : Decomposition stdRho L db β α, D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) ∧ D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ) : IsCollarAt stdRho p db Λb Λ := by
  intro X' Xb' Φ' Φb' hX' hXb'
  filter_upwards [hC.change hW Φ' Xb' Φb', hN X' Xb' Φ' Φb' hX' hXb'] with σ' ⟨U₁, u1, 𝒩₁, h1⟩ h2 U' hU' 𝒩'
  filter_upwards [h1, h2 (fun b => U₁ b ∩ U' b) (fun b => inter_mem (u1 b) (hU' b)) (𝒩₁.union 𝒩')] with L' h1 h2
  filter_upwards [h1, h2] with x' h1 h2 hx'
  obtain ⟨α', Ψ₀', q', hq', β', Ψ', b1, D', b2, b3, -⟩ := h2 hx'
  refine ⟨α', Ψ₀', q', hq', β', Ψ', fun b => (b1 b).2, D', b2, b3.right, fun e => ?_⟩
  obtain ⟨x, hxW, hx, F, h3⟩ := h1 hx'
  obtain ⟨α, Ψ₀, q, hq, β, Ψ, a1, D, a2, a3⟩ := hE x hxW hx
  obtain ⟨v, hv, -⟩ := D'.existsUnique_collarValue Λb e
  have h4 := h3 α Ψ₀ q hq β Ψ D α' Ψ₀' q' hq' β' Ψ' D' a1 a2 a3 (fun b => (b1 b).1) b2 b3.left e v hv
  have h5 := (D.existsUnique_collarValue Λb _).unique h4 (hΛ x hxW hx α Ψ₀ q hq β Ψ D a1 a2 a3 _)
  rw [formClass_iso] at h5
  rwa [← h5]

/-- **D1.4 (i), (iii): there is one function `Λ` on the pairs (building, form) which is given near `p` by the collar formula**, for all charts at `p` and at the pieces. The hypotheses: exact decompositions near the identity exist and are unique (`NearDecompositionId`, `UniqueNearId`), the `d_b` are fields of discs, the `Λ_b` satisfy the formula for one piece, and isomorphic pieces have the same data. -/
theorem exists_isCollarAt [p.InvariantParts] (hU : UniqueNearId p db) (hN : NearDecompositionId stdRho p db fun _ => True) (hd : ∀ b, IsDiscField (V b) (db b)) (hV : ∀ b, p.piece b ∈ V b) (hs : SameData db Λb)
    (hS : ∀ b (Y : ChartData δ), Y.IsFull → Nonempty (Building.Iso (p.piece b) (Y.glued Y.center Y.center_mem)) → HasStraightCollar Y (db b) (Λb b)) : ∃ Λ : FormSpace δ → ℚ≥0, IsCollarAt stdRho p db Λb Λ := by
  obtain ⟨X, hX, ⟨Φ⟩⟩ := SFT.Perturbation.exists_center p
  choose Xb hf hi using fun b => SFT.Perturbation.exists_center (p.piece b)
  have Φb := fun b => (hi b).some
  obtain ⟨σ, ⟨U, u1, 𝒩, h1⟩, h2⟩ := ((exists_compare_at Φ Φb hU hd hV hX hf fun b => hS b (Xb b) (hf b) (hi b)).and (hN X Xb Φ Φb hX hf)).exists
  obtain ⟨L, ⟨W, hW, h1⟩, h2⟩ := (h1.and (h2 U u1 𝒩)).exists
  obtain ⟨W', hW', hWW, Λ, hΛ⟩ := exists_isValueOn Φ Φb hN hs hX hf h1 hW
  refine ⟨Λ, IsValueOn.isCollarAt (W := W' ∩ _) hN (fun x hx => hΛ x hx.1) (fun Xb' Φb' => ?_) (inter_mem hW' h2) fun x hx hx' => ?_⟩
  · filter_upwards [h1 Xb' Φb'] with σ' ⟨U', h3, 𝒩', h4⟩
    exact ⟨U', h3, 𝒩', h4.mono fun L' h x hx => h x (hWW hx.1)⟩
  · obtain ⟨α, Ψ₀, q, hq, β, Ψ, a1, D, a2, a3, -⟩ := hx.2 hx'
    exact ⟨α, Ψ₀, q, hq, β, Ψ, a1, D, a2, a3⟩

end SFT.Perturbation
