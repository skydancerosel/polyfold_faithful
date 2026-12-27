import SFT.Perturbation.CollarExistsFunctor
import SFT.Perturbation.CollarExistsRep
import SFT.Perturbation.InductionOneFloor
import SFT.Perturbation.DecompositionCoherent

/-!
# The collar formula gives a multisection

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4.

* **`collarExists_of`**: the statement `CollarExists R`, from four statements about decompositions which are not proved here: the existence of exact decompositions near the identity, their uniqueness (`UniqueNearId`), the transport of forms from the pieces (`HasPieceForms`), and the straightened members of the charts at buildings with one floor (`HasStraightMembers`).
* `collarExists_of_hasPieceMaps`: the same with the maps to the pieces (`HasPieceMaps`) in place of the existence of the decompositions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open BuildingDisks NodedSurface ChartData SFT.Perturbation StrongPolyfoldBundle Decomposition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

namespace Perturbation

/-- **The collar formula gives a multisection** (D1.4). The hypotheses are statements about decompositions of buildings near a building `p` and fields of discs near its pieces:

* `hN`: every building near `p` has an exact decomposition near the identity;
* `hU`: this decomposition is unique up to isomorphisms;
* `hF`: the parameters of the pieces are sc-smooth functions, and forms on the pieces are transported by strong bundle maps;
* `hM`: at a building with one floor and without trivial cylinders the straightened building is a member of the chart. -/
theorem collarExists_of {K : Type} [DataKeys δ K] (R : CRRep δ)
    (hN : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)) (d : p.floorPieces → DiscFam δ), (∀ b, IsDiscField (V b) (d b)) → (∀ b, p.piece b ∈ V b) → NearDecompositionId stdRho p d fun _ => True)
    (hU : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (d : p.floorPieces → DiscFam δ), UniqueNearId p d)
    (hF : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (d : p.floorPieces → DiscFam δ), HasPieceForms p d)
    (hM : ∀ (X : ChartData δ) (d : DiscFam δ), HasStraightMembers X d) : CollarExists K R := by
  intro hc 𝒟 a hE p t hp
  letI Ip : p.Partition := DataKeys.part a p
  obtain ⟨hpa, -, -, hsol⟩ := mem_prodSols.1 hp
  haveI : p.InvariantParts := ⟨fun f => DataKeys.carries a p p hpa f⟩
  have hgood := fun b => (hE.isGood_piece hc hp b).2.2
  have hconn : ∀ b : p.floorPieces, DataKeys.free (δ := δ) (DataKeys.key a p b) := fun b => DataKeys.free_key a p hpa b
  choose V hd hV using fun b => (hgood b).disc (hconn b)
  have hV' : ∀ b, p.piece b ∈ V b := fun b => hV b _ ⟨_, hsol b, rfl⟩
  have hUb : ∀ b, buildingClass δ (p.piece b) ∈ (𝒟 (DataKeys.key a p b)).U := fun b => (hsol b).1
  have hsame : SameData (fun b : p.floorPieces => (𝒟 (DataKeys.key a p b)).d) (fun b => (𝒟 (DataKeys.key a p b)).Λ) := fun h b b' g hg =>
    ⟨congrArg (fun c => (𝒟 c).d) (DataKeys.key_iso a p p hpa h b b' g hg).symm, congrArg (fun c => (𝒟 c).Λ) (DataKeys.key_iso a p p hpa h b b' g hg).symm⟩
  have hS : ∀ b (Y : ChartData δ), Y.IsFull → Nonempty (Building.Iso (p.piece b) (Y.glued Y.center Y.center_mem)) → HasStraightCollar Y (𝒟 (DataKeys.key a p b)).d (𝒟 (DataKeys.key a p b)).Λ := fun b Y hY ⟨f⟩ =>
    ((hgood b).blind (hconn b)).exists_oneFloor hY (by rw [← buildingClass_eq.2 ⟨f⟩]; exact hUb b) (mem_plainSet.1 (buildingClass_eq.2 ⟨f⟩ ▸ mem_plainSet.2 (Building.isPlain_piece b))) (hd b) ((hd b).invariant _ _ ⟨f⟩ (hV' b)) (hM Y _)
  obtain ⟨Λ, hΛ⟩ := exists_isCollarAt (hU p _) (hN p V _ hd hV') hd hV' hsame hS
  -- the charts
  obtain ⟨x, T, hx, hT, hA⟩ := exists_triv_area R p
  choose xb Tb hxb hTb hAb using fun b => exists_triv_area R (p.piece b)
  have hcen : ∀ {y : R.S.A.Obj} (T : ChartTriv R y), T.ψ y = T.i.X.centerPt → ∀ {α : Building H 3 (δ.δ 0).δ}, R.g y = buildingClass δ α → Nonempty (Building.Iso α (T.i.X.glued T.i.X.center T.i.X.center_mem)) := fun T hT α h => by
    obtain ⟨f⟩ := exists_iso_center T hT h
    obtain ⟨Φc, -⟩ := T.i.X.exists_isoCenter
    exact ⟨f.trans Φc⟩
  obtain ⟨Φ⟩ := hcen T hT hx
  have Φb := fun b => (hcen (Tb b) (hTb b) (hxb b)).some
  obtain ⟨L, O, k, s, σ, o1, o2, o3, o4, o5, o6⟩ := exists_collarSections T hT hA Φ Tb hTb Φb (fun b => (hgood b).multi.2 (xb b) (show R.g (xb b) ∈ _ by rw [hxb b]; exact (hgood b).sub (hUb b)))
    (hU p _) (hF p _) hd hV' (fun b => hS b _ (Tb b).i.full ⟨Φb b⟩) hΛ
  have hmem : ∀ y ∈ O, (ebClass R).mem (pullΛ R Λ) y := fun y hy => ebClass_mem_of_rep o1 hy o4 fun j => BlindNear.of_isBlind (T.recentre (o3 hy)) T.i.X.isDiscs_chart o1 hy (o6 y hy (o3 hy) j)
  refine ⟨R.g '' O, Λ, isOpen_image_g R o1, ⟨x, o2, hx⟩, ⟨isWFunctorOn_pullΛ R Λ _, fun z hz => ?_⟩, hΛ, x, T, _, L, O, hx, hT, fun z _ => isHolChart_discs T.i.X z, o1, o2, o3, k, s, σ, o4, o5⟩
  obtain ⟨y, hy, h⟩ := hz
  obtain ⟨φ, rfl, rfl⟩ := R.S.A.X.π_eq_π_iff.1 ((g_eq_iff R).1 h)
  exact ebClass_mem_of_mor (fun q => by rw [pullΛ, pullΛ, EpStrongBundle.π_μ]) φ (hmem _ hy)

/-- **The collar formula gives a multisection**, from the maps to the pieces, the uniqueness of the decompositions, the transport of forms and the straightened members. -/
theorem collarExists_of_hasPieceMaps {K : Type} [DataKeys δ K] (R : CRRep δ)
    (hP : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (X : ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)), X.IsFull → ∃ (A : p.floorPieces → CenterFam δ) (ΦA : ∀ b, Building.Iso (p.piece b) ((A b).glued (A b).center (A b).center_mem)), HasPieceMaps stdRho X A (famRel Φ ΦA))
    (hU : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (d : p.floorPieces → DiscFam δ), UniqueNearId p d)
    (hF : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (d : p.floorPieces → DiscFam δ), HasPieceForms p d)
    (hM : ∀ (X : ChartData δ) (d : DiscFam δ), HasStraightMembers X d) : CollarExists K R :=
  collarExists_of R (fun p _ _ _ hd hV => nearDecompositionId_of_hasPieceMaps stdRho hd hV (hP p)) hU hF hM

end Perturbation

end SFT
