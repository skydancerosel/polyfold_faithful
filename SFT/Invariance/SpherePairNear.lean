import SFT.Invariance.SpherePairAt
import SFT.Invariance.ReplChartExists

/-!
# The replacement of the marked sphere in the decompositions near a building

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 15.

* `ReplChart.test`: a test for the pieces of `repl q p` gives a test for the pieces of `p`.
* **`eventually_pairAt`**: if there are decompositions near `p` with the property `G` and decompositions near `repl q p` with the property `G'`, then for all buildings `γ` near `p` there is a decomposition with the property `G`, whose replacement is equivalent to a decomposition of `repl q γ` with the property `G'`. The uniqueness of the decompositions near the identity is used at `repl q p`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

section Near

variable {p : Building H 3 (δ.δ 0).δ} [P : p.Partition] {q : Q}

/-- The isomorphism of a piece of `repl q p` with the piece of `p`, with a constant marked sphere; it is the identity on the points. -/
theorem exists_iso_piece_repl (h : ∀ b : p.floorPieces, (letI := P.repl q; (repl q p).piece b) = repl q (p.piece b)) (b : p.floorPieces) : ∃ g : Building.Iso (letI := P.repl q; (repl q p).piece b) (repl q (p.piece b)), ∀ y : (p.piece b).dom.S, g.φ.φ y = y :=
  Building.exists_iso_of_data_eq (let _ := P.repl q; (repl q p).piece b).isBuilding (repl q (p.piece b)).isBuilding (eq_of_heq (Building.mk.inj (h b)).2)

/-- **A test for the pieces of `repl q p`** gives a test for the pieces of `p`. -/
def ReplChart.test (Y : ReplChart q p) (Yb : ∀ b : p.floorPieces, ReplChart q (p.piece b)) (g : ∀ b : p.floorPieces, Building.Iso (letI := P.repl q; (repl q p).piece b) (repl q (p.piece b))) (hg : ∀ b, ∀ y : (p.piece b).dom.S, (g b).φ.φ y = y)
    (𝒩 : letI := P.repl q; PieceTest (p := repl q p) (Xb := fun b => (Yb b).X') Y.Φ' fun b => (g b).trans (Yb b).Φ') : PieceTest (Xb := fun b => (Yb b).X) Y.Φ fun b => (Yb b).Φ where
  m := 𝒩.m
  C b i := (Yb b).θ ⁻¹' 𝒩.C b i
  V b i := Y.θ ⁻¹' 𝒩.V b i
  compact b i := (Yb b).θ.isCompact_preimage.2 (𝒩.compact b i)
  off b i y hy h := 𝒩.off b i _ hy (h.imp ((Yb b).punct y).2 ((Yb b).nodal y).2)
  isOpen b i := (𝒩.isOpen b i).preimage Y.θ.continuous
  mem b i y hy s hs := by
    let _ := P.repl q
    refine 𝒩.mem b i _ hy _ ?_
    set z : (p.piece b).dom.S := (Yb b).Φ.φ.symm.φ ((Yb b).X.pr (Yb b).X.center y) with hz
    have h1 : (Yb b).X.pr (Yb b).X.center y = (Yb b).Φ.φ.φ z := ((Yb b).Φ.φ.φ_symm_apply _).symm
    have h2 := ((Yb b).center z y).2 h1
    have h3 : (((g b).trans (Yb b).Φ').φ).symm.φ ((Yb b).X'.pr (Yb b).X'.center ((Yb b).θ y)) = z := by
      rw [h2, show (Yb b).Φ'.φ.φ z = ((g b).trans (Yb b).Φ').φ.φ z from congrArg (Yb b).Φ'.φ.φ (hg b z).symm]
      exact ((g b).trans (Yb b).Φ').φ.symm_φ_apply z
    have h4 : Y.X'.pr Y.X'.center (Y.θ s) = Y.Φ'.φ.φ (p.pieceIncl b z) := (Y.center _ s).2 hs
    exact h4.trans (congrArg (fun z : (p.piece b).dom.S => Y.Φ'.φ.φ (p.pieceIncl b z)) h3.symm)

variable {db : p.floorPieces → DiscFam δ} {V V' : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)}
  {G G' : ∀ {L : ℝ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}, Decomposition stdRho L db β α → Prop}

set_option maxHeartbeats 1000000 in
/-- **Decompositions near `p` and near `repl q p` correspond to each other.** Let `d_b` be fields of discs on `V_b ∋ p_b` and on `V'_b ∋ repl q p_b`, with `repl q β ∈ V'_b` and equal discs at `β` and at `repl q β` for `β ∈ V_b`. -/
theorem eventually_pairAt (hp : p.IsMarked) (hpq : ∀ b : p.floorPieces, (letI := P.repl q; (repl q p).piece b) = repl q (p.piece b)) (hV : ∀ b, IsDiscField (V b) (db b)) (hVp : ∀ b, p.piece b ∈ V b) (hV' : ∀ b, IsDiscField (V' b) (db b)) (hVp' : ∀ b, repl q (p.piece b) ∈ V' b)
    (hm : ∀ b, ∀ β ∈ V b, β.IsMarked ∨ β.data.mark = ∅) (hVV : ∀ b, ∀ β ∈ V b, repl q β ∈ V' b) (hd : ∀ b, ∀ β ∈ V b, ∀ ζ ∈ β.data.neg ∪ β.data.pos, db b (repl q β) ζ = db b β ζ)
    (h : NearDecompositionId stdRho p db G) (h' : letI := P.repl q; NearDecompositionId stdRho (repl q p) db G') (Y : ReplChart q p) : ∀ᶠ x in 𝓝 Y.X.center, ∀ hx : x ∈ Y.X.O, PairAt q db V G G' (Y.X.glued x hx) := by
  have Yb : ∀ b : p.floorPieces, ReplChart q (p.piece b) := fun b => (exists_replChart q (p.piece b)).some
  choose g hg using exists_iso_piece_repl (q := q) hpq
  obtain ⟨R, -⟩ := Quotient.exists_rep (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
  have hM : IsLevelOpen {α : Building H 3 (δ.δ 0).δ | buildingClass δ α ∈ markedSet δ} := isLevelOpen_buildingClass R isClopen_markedSet.isOpen
  let P' : (repl q p).Partition := P.repl q
  have hVp'' : ∀ b, (repl q p).piece b ∈ V' b := fun b => by rw [hpq b]; exact hVp' b
  let Φb' : ∀ b : (repl q p).floorPieces, Building.Iso ((repl q p).piece b) ((Yb b).X'.glued (Yb b).X'.center (Yb b).X'.center_mem) := fun b => (g b).trans (Yb b).Φ'
  have hE := uniqueEndsNearId (repl q p) db
  obtain ⟨σ, ⟨U₁, hU₁, 𝒩₁, a1⟩, ⟨U₂, hU₂, 𝒩₂, a2⟩, a3, a4⟩ := ((hE V' hV' hVp'' Y.X' (fun b => (Yb b).X') Y.Φ' Φb' Y.full' fun b => (Yb b).full').and ((hE.uniqueNearId V' hV' hVp'' Y.X' (fun b => (Yb b).X') Y.Φ' Φb' Y.full' fun b => (Yb b).full').and
    ((h Y.X (fun b => (Yb b).X) Y.Φ (fun b => (Yb b).Φ) Y.full fun b => (Yb b).full).and (h' Y.X' (fun b => (Yb b).X') Y.Φ' Φb' Y.full' fun b => (Yb b).full')))).exists
  let 𝒩 : PieceTest (p := repl q p) (Xb := fun b => (Yb b).X') Y.Φ' Φb' := 𝒩₁.union 𝒩₂
  let U' : ∀ b, Set ((Yb b).X'.Sp 0) := fun b => U₁ b ∩ U₂ b
  have hU' : ∀ b, U' b ∈ 𝓝 (Yb b).X'.center := fun b => inter_mem (hU₁ b) (hU₂ b)
  let U : ∀ b, Set ((Yb b).X.Sp 0) := fun b => (Yb b).ρ ⁻¹' U' b ∩ ({x | ∀ hx : x ∈ (Yb b).X.O, (Yb b).X.glued x hx ∈ V b} ∩ {x | ∀ hx : x ∈ (Yb b).X.O, ∃ (hx' : (Yb b).ρ x ∈ (Yb b).X'.O) (f : Building.Iso (repl q ((Yb b).X.glued x hx)) ((Yb b).X'.glued ((Yb b).ρ x) hx')), (∀ s, f.φ.φ ((Yb b).X.pr x s) = (Yb b).X'.pr ((Yb b).ρ x) ((Yb b).θ s)) ∧
    ∀ (d d' : DiscFam δ) (V : Set (Building H 3 (δ.δ 0).δ)) (σ : ℝ) (β : Building H 3 (δ.δ 0).δ) (Ψ : Building.Iso β ((Yb b).X.glued x hx)), Natural V d' → repl q β ∈ V → ∀ ζ ∈ β.data.neg ∪ β.data.pos, d' (repl q β) ζ = d β ζ → d β ζ = DiscAt.pull Ψ.φ (d ((Yb b).X.glued x hx) (Ψ.φ.φ ζ)) →
      pullDiscs Ψ (normDiscs (Yb b).X d σ x hx) ζ ⊆ pullDiscs ((Ψ.repl q).trans f) (normDiscs (Yb b).X' d' σ ((Yb b).ρ x) hx') ζ})
  have hU : ∀ b, U b ∈ 𝓝 (Yb b).X.center := fun b => inter_mem ((Yb b).tendsto (hU' b)) (inter_mem ((hV b).near (Yb b).X ((hV b).invariant _ _ ⟨(Yb b).Φ⟩ (hVp b))) (Yb b).near)
  obtain ⟨L, hL, b1, b2, b3, b4⟩ := ((eventually_gt_atTop (0 : ℝ)).and (a1.and (a2.and ((a3 U hU (Y.test Yb g hg 𝒩)).and (a4 U' hU' 𝒩))))).exists
  filter_upwards [Y.tendsto.eventually b1, Y.tendsto.eventually b2, b3, Y.tendsto.eventually b4, Y.near, hM.near Y.X (hM.invariant _ _ ⟨Y.Φ⟩ (mem_markedSet.2 hp))] with x c1 c2 c3 c4 c5 c6 hx
  obtain ⟨hx', f, hf, -⟩ := c5 hx
  obtain ⟨α, Ψ₀, r, hr, β, Ψ, hrU, D, hD, hDN, hDG⟩ := c3 hx
  obtain ⟨α', Ψ₀', r', hr', β', Ψ', hrU', D', hD', hDN', hDG'⟩ := c4 hx'
  have hα : α.IsMarked := mem_markedSet.1 (hM.invariant _ _ ⟨Ψ₀.symm⟩ (c6 hx))
  have hβ : ∀ b, β b ∈ V b := fun b => (hV b).invariant _ _ ⟨(Ψ b).symm⟩ ((hrU b).2.1 (hr b))
  obtain ⟨D₁, h1, h2, h3, h4⟩ := Decomposition.exists_replace hD hL isStraightening_stdRho hα (fun b => hm b _ (hβ b)) q (d' := db) fun b => hd b _ (hβ b)
  choose hr₁ fb hfb hsub using fun b => (hrU b).2.2 (hr b)
  let Ψ₁ : ∀ b, Building.Iso (repl q (β b)) ((Yb b).X'.glued ((Yb b).ρ (r b)) (hr₁ b)) := fun b => ((Ψ b).repl q).trans (fb b)
  let Ψ₀₁ : Building.Iso (repl q α) (Y.X'.glued (Y.ρ x) hx') := (Ψ₀.repl q).trans f
  have e1 : D₁.IsExact fun b => pullDiscs (Ψ₁ b) (normDiscs (Yb b).X' (db b) σ ((Yb b).ρ (r b)) (hr₁ b)) :=
    h1.mono fun b ζ hζ => hsub b (db b) (db b) (V' b) σ (β b) (Ψ b) (hV' b).natural (hVV b _ (hβ b)) ζ hζ (hd b _ (hβ b) ζ hζ) ((hV b).natural _ _ (Ψ b) (hβ b) ζ hζ).symm
  have e2 : D₁.IsNearId (p := repl q p) (Xb := fun b => (Yb b).X') Y.Φ' Φb' 𝒩 Ψ₀₁ Ψ₁ := fun b i y hy => by
    obtain ⟨z, rfl⟩ := (Yb b).θ.surjective y
    obtain ⟨s, hs, h5⟩ := hDN b i z hy
    refine ⟨Y.θ s, hs, ?_⟩
    have h6 : (Ψ₁ b).φ.symm.φ ((Yb b).X'.pr ((Yb b).ρ (r b)) ((Yb b).θ z)) = (Ψ b).φ.symm.φ ((Yb b).X.pr (r b) z) := by
      refine (Ψ₁ b).φ.φ.injective (((Ψ₁ b).φ.φ_symm_apply _).trans ((hfb b z).symm.trans ?_))
      exact congrArg (fb b).φ.φ ((Ψ b).φ.φ_symm_apply _).symm
    rw [h6, h2]
    exact (congrArg f.φ.φ h5).trans (hf s)
  obtain ⟨F, T, g1, g2, g3⟩ := c1 hx' α' Ψ₀' r' hr' β' Ψ' D' (repl q α) Ψ₀₁ (fun b => (Yb b).ρ (r b)) hr₁ (fun b => repl q (β b)) Ψ₁ D₁ (fun b => (hrU' b).1) (fun b => (hrU b).1.1) hD' e1 hDN'.left e2.left
  have g4 := c2 hx' α' Ψ₀' r' hr' β' Ψ' D' (repl q α) Ψ₀₁ (fun b => (Yb b).ρ (r b)) hr₁ (fun b => repl q (β b)) Ψ₁ D₁ (fun b => (hrU' b).2) (fun b => (hrU b).1.2) hD' e1 hDN'.right e2.right
  refine ⟨L, α, Ψ₀, β, _, D, D₁, α', β', _, D', Ψ₀'.trans Ψ₀₁.symm, F, hL, hα, hD, hDG, hβ, h1, h2, h3, h4, hD', hDG', T, fun e he h => ?_, g4⟩
  obtain ⟨⟨⟨b, z⟩, hz⟩, rfl⟩ := exists_endAt (p := repl q p) (Xb := fun b => (Yb b).X') Ψ' he
  intro h'
  have h5 := g1 ⟨b, z⟩ hz
  refine h ?_
  change (⟨b, (F b).φ (pieceAt (p := repl q p) (Xb := fun b => (Yb b).X') Ψ' b z).2⟩ : Σ b, (repl q (β b)).dom.S) ∈ D₁.𝔓.A
  rw [show (F b).φ (pieceAt (p := repl q p) (Xb := fun b => (Yb b).X') Ψ' b z).2 = (pieceAt (p := repl q p) (Xb := fun b => (Yb b).X') Ψ₁ b z).2 from h5]
  exact (g3.mem ⟨b, z⟩ hz).2 ((g2.mem ⟨b, z⟩ hz).1 h')

end Near

end SFT
