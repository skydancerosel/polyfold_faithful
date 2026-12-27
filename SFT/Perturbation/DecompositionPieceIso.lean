import SFT.Perturbation.PartitionIso
import SFT.Perturbation.DecompositionInput
import SFT.Perturbation.DecompositionPieces
import SFT.Perturbation.PieceLimitsAssembly

/-!
# The pieces of a building and the families at the pieces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13; blueprint for the consistent perturbations, D1.4.

Let `X` be a chart with centre `B` and `𝔛 : PieceInput X K` the families of its pieces, on surfaces `⨆ Y'_b` with embeddings `e_b` into the surface of `B`.

* `CenterFam.exists_isoCenter_apply`: the building `B` is isomorphic to the member at the centre by `y ↦ [y]`, for families which need not belong to a chart.
* `PieceInput.reindex`: other names of the pieces.
* `PieceInput.IsPieces`: `K` is the set of the pieces of `B`, and `e_b` is the inclusion of the piece `b`, up to an isomorphism.
* **`PieceInput.IsPieces.exists_rel`**: let `p` be a building with an isomorphism `f` to `B`. With names from `p` the families are families at the pieces of `p`, with isomorphisms `Φ_A`, and the relation `famRel` is `s = e_b(y)`.
* `PieceInput.IsPieces.exists_rel_parts`, `exists_rel_of_parts`: the same for a partition of the floors, if `f` carries the parts to parts, and for the partition of `B` which corresponds to the given one of `p`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- **The member at the centre is the building**, by `y ↦ [y]`. -/
theorem CenterFam.exists_isoCenter_apply (A : CenterFam δ) : ∃ Φ : Building.Iso (bld A.hB) (A.glued A.center A.center_mem), ∀ y, Φ.φ.φ y = A.pr A.center y := by
  have h1 : withAngles δ A.B A.𝓕.𝔅 A.hB A.v₀ = A.B := by
    have h2 : angleOf δ A.𝓕.𝔅 A.hB A.v₀ = A.B.angle := funext fun z => funext fun z' => A.h₀.2 z z'
    unfold withAngles
    rw [h2]
  have hj : (fun c => (A.𝓕.S.G c).𝔡.j (A.𝓕.parO A.center c).1.2) = fun c => (A.Y c).j := funext fun c => by
    have h3 : (A.𝓕.parO A.center c).1 = 0 := (optO_val _ (A.center_param c)).trans (A.𝓕.famPar_zero A.v₀ c)
    rw [h3]; exact (A.𝓕.S.G c).𝔡.j_zero
  have key : ∀ D : BuildingData H (NodedSurface.sigma A.Y), ∀ e : D = A.B, ∀ r : Fin D.top → ℝ, r = 0 →
      ∀ hG : (D.glue A.𝓕.𝔅.𝒟 (gluePar A.center.1) r (A.𝓕.agrees_parO A.center) (fun ζ => (glueMap A.β A.𝓕.𝔅 A.L (A.𝓕.agrees_parO A.center) _ ζ).1) (glueQ A.β A.𝓕.𝔅 A.L (A.𝓕.agrees_parO A.center) _)).IsBuilding 3 (δ.δ 0).δ,
      ∃ Φ : Building.Iso (bld A.hB) ⟨_, _, hG⟩, ∀ p, Φ.φ.φ p = A.pr A.center p := by
    rintro D rfl r hr hG
    refine exists_centerIso A.hB A.𝓕.𝔅.𝒟 (gluePar_center A.v₀) hr hj (A.𝓕.agrees_parO A.center) (fun p hp => ?_) (fun p hp => ?_) hG
    · exact (congrArg Prod.fst (glueMap_zero (A.𝓕.agrees_parO A.center) A.hβ A.v₀ hp)).trans (congrArg Prod.fst (A.h₀.1 p hp))
    · exact glueQ_eq _ ((congrArg Prod.snd (glueMap_zero (A.𝓕.agrees_parO A.center) A.hβ A.v₀ hp)).trans (congrArg Prod.snd (A.h₀.1 p hp)))
  exact key (withAngles δ A.B A.𝓕.𝔅 A.hB A.v₀) h1 A.center.1.1 rfl A.center_mem.2.choose

variable {X : ChartData δ}

/-- **Other names of the pieces.** -/
def PieceInput.reindex {K K' : Type} (𝔛 : PieceInput X K) (ε : K' ≃ K) : PieceInput X K' where
  I' b := 𝔛.I' (ε b)
  fin b := 𝔛.fin (ε b)
  Y' b := 𝔛.Y' (ε b)
  C b := 𝔛.C (ε b)
  hC b := 𝔛.hC (ε b)
  e b := 𝔛.e (ε b)
  hR b := 𝔛.hR (ε b)
  hI b := 𝔛.hI (ε b)
  P' b := 𝔛.P' (ε b)
  F' b := 𝔛.F' (ε b)
  𝓕' b := 𝔛.𝓕' (ε b)
  hD b := 𝔛.hD (ε b)
  L' b := 𝔛.L' (ε b)
  hL b := 𝔛.hL (ε b)
  v₁ b := 𝔛.v₁ (ε b)
  h₁ b := 𝔛.h₁ (ε b)
  β' b := 𝔛.β' (ε b)
  hβ' b := 𝔛.hβ' (ε b)
  lam b := 𝔛.lam (ε b)
  hol := 𝔛.hol.mono fun _ h b => h (ε b)
  cover x hx := by
    obtain ⟨b, hb⟩ := mem_iUnion.1 (𝔛.cover x hx)
    obtain ⟨b, rfl⟩ := ε.surjective b
    exact mem_iUnion.2 ⟨b, hb⟩
  not_cyl b := 𝔛.not_cyl (ε b)
  inj := fun ⟨b, y⟩ ⟨b', y'⟩ h => by
    have h1 := 𝔛.inj (a₁ := ⟨ε b, y⟩) (a₂ := ⟨ε b', y'⟩) h
    obtain rfl := ε.injective (congrArg Sigma.fst h1)
    exact congrArg (Sigma.mk b) (eq_of_heq (Sigma.mk.inj h1).2)
  area := 𝔛.area
  floor b := 𝔛.floor (ε b)
  good b := 𝔛.good (ε b)

/-- **The families are those of the pieces of the building at the centre**: there are isomorphisms `g_c` of the piece `c` to the building on `⨆ Y'_c`, such that `e_c ∘ g_c` is the inclusion of the piece. -/
def PieceInput.IsPieces [(bld X.hB).Partition] (𝔛 : PieceInput X (bld X.hB).floorPieces) : Prop :=
  ∀ c, ∃ g : Building.Iso ((bld X.hB).piece c) (bld (𝔛.hC c)), ∀ y, (bld X.hB).pieceIncl c (g.φ.symm.φ y) = 𝔛.e c y

/-- **The families at the pieces of a building `p ≅ B`**, with names from `p`. For partitions other than the connected pieces it is assumed that the isomorphism carries the parts to parts. -/
theorem PieceInput.IsPieces.exists_rel_parts [(bld X.hB).Partition] {𝔛 : PieceInput X (bld X.hB).floorPieces} (h : 𝔛.IsPieces) {p : Building H 3 (δ.δ 0).δ} [p.Partition] (f : Building.Iso p (bld X.hB)) (hf : f.CarriesParts) :
    ∃ (Φ : Building.Iso p (X.glued X.center X.center_mem)) (ε : p.floorPieces ≃ (bld X.hB).floorPieces) (ΦA : ∀ b, Building.Iso (p.piece b) (((𝔛.reindex ε).fam b).glued ((𝔛.reindex ε).fam b).center ((𝔛.reindex ε).fam b).center_mem)),
      ∀ b y s, famRel (A := (𝔛.reindex ε).fam) Φ ΦA b y s ↔ s = (𝔛.reindex ε).e b y := by
  obtain ⟨Φc, hc⟩ := X.exists_isoCenter
  obtain ⟨κ, hκ, hg⟩ := Building.exists_partsEquiv f hf
  choose g hg using hg
  choose g' hg' using h
  choose Ψ hΨ using fun c => (𝔛.fam c).exists_isoCenter_apply
  refine ⟨f.trans Φc, Equiv.ofBijective κ hκ, fun b => ((g b).trans (g' (κ b))).trans (Ψ (κ b)), fun b y s => ?_⟩
  have h1 : Φc.φ.φ (f.φ.φ (p.pieceIncl b ((g b).φ.symm.φ ((g' (κ b)).φ.symm.φ ((Ψ (κ b)).φ.symm.φ ((𝔛.fam (κ b)).pr (𝔛.fam (κ b)).center y)))))) = X.pr X.center (𝔛.e (κ b) y) := by
    rw [← hΨ (κ b) y, show (Ψ (κ b)).φ.symm.φ ((Ψ (κ b)).φ.φ y) = y from (Ψ (κ b)).φ.symm_φ_apply _, ← hg b, show (g b).φ.φ ((g b).φ.symm.φ ((g' (κ b)).φ.symm.φ y)) = _ from (g b).φ.φ_symm_apply _]
    exact (congrArg Φc.φ.φ (hg' (κ b) y)).trans (hc _)
  constructor
  · intro hs
    exact CenterFam.pr_center_injective (A := X.toFam) ((show X.pr X.center s = _ from hs).trans h1)
  · rintro rfl
    exact h1.symm

/-- `exists_rel_parts` for the connected pieces. -/
theorem PieceInput.IsPieces.exists_rel {𝔛 : PieceInput X (bld X.hB).floorPieces} (h : 𝔛.IsPieces) {p : Building H 3 (δ.δ 0).δ} (f : Building.Iso p (bld X.hB)) :
    ∃ (Φ : Building.Iso p (X.glued X.center X.center_mem)) (ε : p.floorPieces ≃ (bld X.hB).floorPieces) (ΦA : ∀ b, Building.Iso (p.piece b) (((𝔛.reindex ε).fam b).glued ((𝔛.reindex ε).fam b).center ((𝔛.reindex ε).fam b).center_mem)),
      ∀ b y s, famRel (A := (𝔛.reindex ε).fam) Φ ΦA b y s ↔ s = (𝔛.reindex ε).e b y := h.exists_rel_parts f f.carriesParts

/-- **A full chart at `p` with families at the parts of `p`**, for a chart which has them for every partition of its floors. -/
theorem exists_rel_of_parts {p : Building H 3 (δ.δ 0).δ} [P : p.Partition] (f : Building.Iso (bld X.hB) p) (h : ∀ [(bld X.hB).Partition], ∃ 𝔛 : PieceInput X (bld X.hB).floorPieces, 𝔛.IsPieces) :
    ∃ (Φ : Building.Iso p (X.glued X.center X.center_mem)) (𝔛 : PieceInput X p.floorPieces) (ΦA : ∀ b, Building.Iso (p.piece b) ((𝔛.fam b).glued (𝔛.fam b).center (𝔛.fam b).center_mem)),
      ∀ b y s, famRel (A := 𝔛.fam) Φ ΦA b y s ↔ s = 𝔛.e b y := by
  letI := P.map f.symm
  obtain ⟨𝔛, h𝔛⟩ := h
  obtain ⟨Φ, ε, ΦA, h1⟩ := h𝔛.exists_rel_parts f.symm (P.map_carriesParts f.symm)
  exact ⟨Φ, 𝔛.reindex ε, ΦA, h1⟩

end SFT.Perturbation
