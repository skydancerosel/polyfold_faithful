import SFT.Invariance.PieceCharts
import SFT.Invariance.PieceOver
import SFT.Invariance.HiddenAlong
import SFT.Invariance.OverTest
import SFT.Invariance.VisibleT

/-!
# The restricted decomposition of a part is near the identity

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18.

Let `P` be a part of `p`, `X` a chart at `p`, `Y` a chart at `P.y`, and let the pieces of `p` have charts with compatible charts at the unions of their components (`CompCharts`). The chart at the piece `k` of `P.y` is the one which belongs to the components of the piece `f(k)` of `p` in `P`.

* `PartData.PieceOver.exists_pieceIso`: the pieces of `P.y` are the buildings at the centres of these charts.
* `partIncl_place`: the places of the points in `P.y` and in `p`.
* **`exists_partNear`**: a decomposition of `Ψ(x)` near the identity gives points of `Ψ_Y(r)` near the identity, for every test at `Y`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface BuildingDisks SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q]
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {P : PartData p} [P.y.Partition] {f : P.y.floorPieces → p.floorPieces} (hf : P.PieceOver f) (U : ∀ b, CompCharts (p.piece b))

/-- The points over punctures and nodal points are punctures and nodal points. -/
theorem CompCharts.of_incl_special {γ : Building H 3 (δ.δ 0).δ} (U : CompCharts γ) {T : Set U.I} (hT : T.Nonempty) {z : (NodedSurface.sigma (U.XT T hT).Y).S} (h : U.incl T hT z ∈ U.X.B.punct ∪ (NodedSurface.sigma U.X.Y).nodalPts) :
    z ∈ (U.XT T hT).B.punct ∪ (NodedSurface.sigma (U.XT T hT).Y).nodalPts := by
  have hA := (U.F.part T hT).agree
  rcases h with h | ⟨q, hq, hz⟩
  · exact Or.inl ((hA.punct z).1 h)
  · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hz
    have h1 : w.1 ∈ T := NodedSurface.fst_eq_of_mem_nodes hq ▸ (U.mem_range_incl _).1 ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := (U.mem_range_incl (hT := hT) w).2 h1
    exact Or.inr ⟨_, (hA.nodes z w).1 hq, Sym2.mem_mk_left _ _⟩

/-- Finitely many tests for the identification of a part are implied by one. -/
theorem IsVisibleAlong.exists_union {p : Building H 3 (δ.δ 0).δ} {X Y : ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)} {P : PartData p} {Ψ : Building.Iso P.y (Y.glued Y.center Y.center_mem)} {ι : Type} [Finite ι] (𝒩₁ : ι → PartTest Φ P Ψ) :
    ∃ 𝒩₁' : PartTest Φ P Ψ, ∀ {x : X.Sp 0} {hx : x ∈ X.O} {S : Set (X.glued x hx).dom.S} {m : ℕ} {hS : (X.glued x hx).data.IsPart S m m} {r : Y.Sp 0} {hr : r ∈ Y.O}
      {e : (Y.glued r hr).dom.Iso ((X.glued x hx).restrict le_rfl (δ.δ 0).pos hS).dom} {ℓ' : ℝ}, IsVisibleAlong Φ P Ψ 𝒩₁' ℓ' hx hS hr e → ∀ i, IsVisibleAlong Φ P Ψ (𝒩₁ i) ℓ' hx hS hr e := by
  obtain ⟨𝒩, h⟩ := exists_partTest (Φ := Φ) (P := P) (Ψ := Ψ) (ι := Σ i, Fin ((𝒩₁ i).m ())) (C := fun i => (𝒩₁ i.1).C () i.2) (V := fun i => (𝒩₁ i.1).V () i.2)
    (fun i => ⟨(𝒩₁ i.1).compact () i.2, (𝒩₁ i.1).off () i.2⟩) (fun i => (𝒩₁ i.1).isOpen () i.2) fun i z hz => (𝒩₁ i.1).mem () i.2 z hz _ ((partRel_iff Φ P Ψ _ _).2 rfl)
  exact ⟨𝒩, fun hv i => ⟨hv.mem_iff, hv.agrees, fun j z hz => h _ hv.near ⟨i, j⟩ z hz⟩⟩

/-- The components of the piece `f(k)` in `P`. -/
abbrev PartData.PieceOver.T (_ : P.PieceOver f) (k : P.y.floorPieces) : Set (U (f k)).I := (U (f k)).idx (P.over (f k))

theorem PartData.PieceOver.T_nonempty (k : P.y.floorPieces) : (hf.T U k).Nonempty := (U (f k)).idx_nonempty (hf.isPart k)

/-- The chart at the piece `k` of `P.y`. -/
abbrev PartData.PieceOver.Y (k : P.y.floorPieces) : ChartData δ := (U (f k)).XT _ (hf.T_nonempty U k)

/-- **The pieces of `P.y` are the buildings at the centres of these charts.** -/
theorem PartData.PieceOver.exists_pieceIso : ∃ Ψc : ∀ k, Building.Iso (P.y.piece k) ((hf.Y U k).glued (hf.Y U k).center (hf.Y U k).center_mem),
    ∀ k z, P.ε (P.y.pieceIncl k ((Ψc k).φ.symm.φ ((hf.Y U k).pr (hf.Y U k).center z))) = ptAt (fun b => (U b).Φ) (f k) ((U (f k)).incl _ (hf.T_nonempty U k) z) := by
  have h0 : ∀ k, ∃ Ψc : Building.Iso (P.y.piece k) ((hf.Y U k).glued (hf.Y U k).center (hf.Y U k).center_mem),
      ∀ z, P.ε (P.y.pieceIncl k (Ψc.φ.symm.φ ((hf.Y U k).pr (hf.Y U k).center z))) = ptAt (fun b => (U b).Φ) (f k) ((U (f k)).incl _ (hf.T_nonempty U k) z) := fun k => by
    obtain ⟨g, hg⟩ := hf.exists_iso k
    obtain ⟨Θ, hΘ⟩ := (U (f k)).exists_centerIso (hf.isPart k) (Building.isPlain_piece (f k)).top (hf.T_nonempty U k)
    refine ⟨g.trans Θ, fun z => ?_⟩
    have h1 := hg (g.φ.symm.φ (Θ.φ.symm.φ ((hf.Y U k).pr (hf.Y U k).center z)))
    rw [show g.φ.φ (g.φ.symm.φ _) = _ from g.φ.φ_symm_apply _, hΘ] at h1
    exact h1.symm.trans (congrArg (p.pieceIncl (f k)) (ptAt_symm_eq (U (f k)).Φ _).symm)
  choose Ψc h using h0
  exact ⟨Ψc, h⟩

section Near

variable {X Y : ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Ψ : Building.Iso P.y (Y.glued Y.center Y.center_mem))
  {Ψc : ∀ k, Building.Iso (P.y.piece k) ((hf.Y U k).glued (hf.Y U k).center (hf.Y U k).center_mem)}
  (hΨ : ∀ k z, P.ε (P.y.pieceIncl k ((Ψc k).φ.symm.φ ((hf.Y U k).pr (hf.Y U k).center z))) = ptAt (fun b => (U b).Φ) (f k) ((U (f k)).incl _ (hf.T_nonempty U k) z))

include hΨ in
theorem partIncl_place (k : P.y.floorPieces) (z : (NodedSurface.sigma (hf.Y U k).Y).S) :
    SFT.partIncl Φ P Ψ (placeOf Ψ Ψc ⟨k, z⟩) = placeOf (Xb := fun b => (U b).X) Φ (fun b => (U b).Φ) ⟨f k, (U (f k)).incl _ (hf.T_nonempty U k) z⟩ := by
  refine congrArg (readIso Φ).φ.φ.symm ?_
  rw [readIso_placeOf]
  exact hΨ k z

/-- Points of the pieces do not lie on trivial cylinders. -/
theorem placeOf_not_cyl {Xb : p.floorPieces → ChartData δ} (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) (e : Σ b, (NodedSurface.sigma (Xb b).Y).S) : ¬ X.B.IsTrivialCyl (placeOf Φ Φb e) := fun h => by
  have h1 := (Building.isTrivialCyl_iso (readIso Φ) (placeOf Φ Φb e)).2 h
  rw [readIso_placeOf] at h1
  exact not_cyl_piece e.1 _ ((isTrivialCyl_part (Building.isPart_pieceSet e.1) _).2 h1)

include hΨ in
/-- **Near the identity for the part.** For every test `𝒩'` at the chart `Y` there is a test `𝒩₂` at `X`, a neighbourhood `U₁` and a test `𝒩₁` for the identification `e` of the part, such that `Θ([z]) = e([s])` with `s` in the sets of `𝒩'`. -/
theorem exists_partNear (𝒩' : PieceTest Ψ Ψc) : ∃ (𝒩₂ : PieceTest (Xb := fun b => (U b).X) Φ fun b => (U b).Φ), ∃ U₁ ∈ 𝓝 Y.center, ∃ 𝒩₁ : PartTest Φ P Ψ, ∀ᶠ x in 𝓝 X.center, ∀ (hx : x ∈ X.O) (S : Set (X.glued x hx).dom.S) (m : ℕ) (hS : (X.glued x hx).data.IsPart S m m) (r : Y.Sp 0) (hr : r ∈ Y.O)
    (e : (Y.glued r hr).dom.Iso ((X.glued x hx).restrict le_rfl (δ.δ 0).pos hS).dom) (ℓ' : ℝ), r ∈ U₁ → IsVisibleAlong Φ P Ψ 𝒩₁ ℓ' hx hS hr e →
      ∀ (pt : ∀ b, (NodedSurface.sigma (U b).X.Y).S → (X.glued x hx).dom.S), (∀ b i, ∀ y ∈ 𝒩₂.C b i, ∃ s ∈ 𝒩₂.V b i, pt b y = X.pr x s) →
        ∀ k i, ∀ z ∈ 𝒩'.C k i, ∀ ζ : (Y.glued r hr).dom.S, (X.glued x hx).dom.incl hS.clopen (e.φ ζ) = pt (f k) ((U (f k)).incl _ (hf.T_nonempty U k) z) → ∃ s ∈ 𝒩'.V k i, ζ = Y.pr r s := by
  classical
  have hci : ∀ k, Continuous ((U (f k)).incl _ (hf.T_nonempty U k)) := fun k => ((U (f k)).F.part _ (hf.T_nonempty U k)).agree.emb.emb.continuous
  have : LocallyCompactSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyCompactSpace E2 _
  let Φb : ∀ b, Building.Iso (p.piece b) ((U b).X.glued (U b).X.center (U b).X.center_mem) := fun b => (U b).Φ
  let ι : Type := Σ k, Fin (𝒩'.m k)
  -- the points of the sets `C`, on the surface of `X`
  let C₀ : ι → Set (Σ b, (NodedSurface.sigma (U b).X.Y).S) := fun i => (fun z => (⟨f i.1, (U (f i.1)).incl _ (hf.T_nonempty U i.1) z⟩ : Σ b, (NodedSurface.sigma (U b).X.Y).S)) '' 𝒩'.C i.1 i.2
  have hC₀ : ∀ i, IsCompact (C₀ i) := fun i => (𝒩'.compact i.1 i.2).image (continuous_sigmaMk.comp (hci i.1))
  have hsp : ∀ i : ι, ∀ z ∈ 𝒩'.C i.1 i.2, placeOf Φ Φb ⟨f i.1, (U (f i.1)).incl _ (hf.T_nonempty U i.1) z⟩ ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts := fun i z hz => by
    rw [← partIncl_place hf U Φ Ψ hΨ, SFT.partIncl_special_iff]
    exact placeOf_notMem Ψ Ψc (𝒩'.off i.1 i.2 z hz)
  have hO : ∀ i : ι, IsOpen ((SFT.partIncl Φ P Ψ '' (𝒩'.V i.1 i.2)ᶜ)ᶜ ∩ ((X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts)ᶜ ∩ {s | X.B.IsTrivialCyl s}ᶜ)) := fun i =>
    ((𝒩'.isOpen i.1 i.2).isClosed_compl.isCompact.image SFT.continuous_partIncl).isClosed.isOpen_compl.inter ((X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts).isClosed.isOpen_compl.inter (isClosed_trivialCyl X).isOpen_compl)
  have hK : ∀ i : ι, ∃ K, IsCompact K ∧ placeOf Φ Φb '' C₀ i ⊆ interior K ∧ K ⊆ (SFT.partIncl Φ P Ψ '' (𝒩'.V i.1 i.2)ᶜ)ᶜ ∩ ((X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts)ᶜ ∩ {s | X.B.IsTrivialCyl s}ᶜ) := fun i => exists_compact_between ((hC₀ i).image (isOpenEmbedding_placeOf Φ Φb).continuous) (hO i) (by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨?_, hsp i z hz, placeOf_not_cyl Φ Φb _⟩
    rintro ⟨z', hz', h⟩
    rw [← partIncl_place hf U Φ Ψ hΨ] at h
    rw [SFT.partIncl_injective h] at hz'
    exact hz' (𝒩'.mem i.1 i.2 z hz _ ((pieceRel_iff Ψ Ψc _ _ _).2 rfl)))
  choose K hKc hKi hKs using hK
  obtain ⟨𝒩₂, h𝒩⟩ := exists_nearTest (Z := fun b => NodedSurface.sigma (U b).X.Y) (S := NodedSurface.sigma X.Y) (N := fun b => (U b).X.B.punct ∪ (NodedSurface.sigma (U b).X.Y).nodalPts) (r := pieceRel Φ Φb) C₀ (fun i => interior (K i)) hC₀
    (by
      rintro i _ ⟨z, hz, rfl⟩ h
      exact 𝒩'.off i.1 i.2 z hz ((U (f i.1)).of_incl_special (hf.T_nonempty U i.1) h))
    (fun i => isOpen_interior) (fun i y hy s hs => by
      rw [(pieceRel_iff Φ Φb _ _ _).1 hs]
      exact hKi i ⟨y, hy, rfl⟩)
  have hR := fun i : ι => exists_reversed_test Φ P Ψ (hKc i) (fun s hs => (hKs i hs).2) (𝒩'.isOpen i.1 i.2) fun s hs z hz => by
    by_contra h
    exact (hKs i hs).1 ⟨z, h, hz⟩
  choose U₁ hU₁ 𝒩₁ h1 using hR
  obtain ⟨𝒩₁', h2⟩ : ∃ 𝒩₁' : PartTest Φ P Ψ, ∀ {x : X.Sp 0} {hx : x ∈ X.O} {S : Set (X.glued x hx).dom.S} {m : ℕ} {hS : (X.glued x hx).data.IsPart S m m} {r : Y.Sp 0} {hr : r ∈ Y.O}
      {e : (Y.glued r hr).dom.Iso ((X.glued x hx).restrict le_rfl (δ.δ 0).pos hS).dom} {ℓ' : ℝ}, IsVisibleAlong Φ P Ψ 𝒩₁' ℓ' hx hS hr e → ∀ i, IsVisibleAlong Φ P Ψ (𝒩₁ i) ℓ' hx hS hr e := IsVisibleAlong.exists_union 𝒩₁
  refine ⟨𝒩₂, ⋂ i, U₁ i, iInter_mem.2 hU₁, 𝒩₁', ?_⟩
  filter_upwards [eventually_all.2 h1] with x h hx S m hS r hr e ℓ' hrU hv pt hpt k i z hz ζ hζ
  obtain ⟨s, s1, s2⟩ := h𝒩 (fun y V => ∃ s ∈ V, pt y.1 y.2 = X.pr x s) (fun b i y hy => hpt b i y hy) ⟨k, i⟩ _ ⟨z, hz, rfl⟩
  obtain ⟨z', a1, -, a2⟩ := h ⟨k, i⟩ hx S m hS r hr e ℓ' (mem_iInter.1 hrU _) (h2 hv _) s (interior_subset s1) (e.φ ζ) (hζ.trans s2)
  exact ⟨z', a1, e.φ.injective a2⟩

end Near

end SFT
