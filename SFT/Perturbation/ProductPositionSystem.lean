import SFT.Perturbation.ProductPositionAdapted
import SFT.Perturbation.InductionForms
import SFT.Building.PartTransitionNat

/-!
# The pieces of a building as a system

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 9.2, 9.3, §18.3.

* **`Building.exists_pieceSystem`**: the pieces of the floors of a building on `⨆ Y` which are not trivial cylinders form a `PieceSystem`, with an isomorphism from the building `C c` to the piece `c` over the inclusions.
* **`PieceSystem.exists_charts`**: there are data `D` for a chart at the building, with a natural family, and data `D' c` for charts at its pieces which are the restrictions of `D`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

namespace Building

variable [T2Space Q] {δ : WeightSequence J}

/-- **Isomorphisms map pieces to pieces**, with the isomorphism of the pieces over the inclusions. -/
theorem exists_iso_piece_apply {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) (p : α.floorPieces) : ∃ q : β.floorPieces, ∃ g : Iso (α.piece p) (β.piece q), ∀ y, β.pieceIncl q (g.φ.φ y) = f.φ.φ (α.pieceIncl p y) := by
  have hn : ∀ x y, s(f.φ.φ x, f.φ.φ y) ∈ β.data.inner.nodes ↔ s(x, y) ∈ α.data.inner.nodes := fun x y => by
    rw [BuildingData.mem_inner_nodes, BuildingData.mem_inner_nodes, BuildingData.IsNode, BuildingData.IsNode, f.φ.mem_nodes_iff, f.floor, f.floor]
  have key : ∀ {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) (_ : ∀ x y, s(f.φ.φ x, f.φ.φ y) ∈ β.data.inner.nodes ↔ s(x, y) ∈ α.data.inner.nodes) (x y : α.dom.S),
      α.data.inner.pieceOf x = α.data.inner.pieceOf y → β.data.inner.pieceOf (f.φ.φ x) = β.data.inner.pieceOf (f.φ.φ y) := fun {α β} f hn x y hxy => by
    have h1 : IsClopen (f.φ.φ ⁻¹' {z | β.data.inner.pieceOf z = β.data.inner.pieceOf (f.φ.φ x)}) := (β.data.inner.isClopen_piece _).preimage f.φ.φ.continuous
    exact (NodedSurface.mem_of_pieceOf_eq (X := α.data.inner) h1 (fun a b hab ha => (β.data.inner.pieceOf_eq ((hn a b).2 hab)).symm.trans ha) hxy rfl).symm
  have hq0 : ¬ β.data.IsTrivialCyl (f.φ.φ (pieceBase p)) := fun h => pieceBase_not p ((isTrivialCyl_iso f _).1 h)
  let q : β.floorPieces := ⟨β.data.inner.pieceOf (f.φ.φ (pieceBase p)), β.mem_floorPieces.2 ⟨_, rfl, hq0⟩⟩
  have hq : β.data.inner.pieceOf (pieceBase q) = β.data.inner.pieceOf (f.φ.φ (pieceBase p)) := pieceBase_mem q
  have e : ∀ z, f.symm.φ.φ (f.φ.φ z) = z := fun z => f.φ.symm_φ_apply z
  have hs : ∀ y, f.φ.φ y ∈ pieceSet q ↔ y ∈ pieceSet p := fun y => by
    change β.data.inner.pieceOf _ = β.data.inner.pieceOf (pieceBase q) ↔ α.data.inner.pieceOf y = α.data.inner.pieceOf (pieceBase p)
    rw [hq]
    refine ⟨fun h => ?_, key f hn y _⟩
    have h1 := key f.symm (fun a b => by
      obtain ⟨a, rfl⟩ := f.φ.surjective a
      obtain ⟨b, rfl⟩ := f.φ.surjective b
      rw [e, e, hn]) _ _ h
    rwa [e, e] at h1
  have hfl : pieceFloor q = pieceFloor p := by
    have h1 : f.φ.φ (pieceBase p) ∈ pieceSet q := (hs _).2 rfl
    exact (floor_of_mem_pieceSet h1).symm.trans (f.floor _)
  have h1 : range (β.pieceIncl q) = pieceSet q := β.dom.range_incl _
  have h2 : range (α.pieceIncl p) = pieceSet p := α.dom.range_incl _
  have hr : (fun y => f.φ.φ (α.pieceIncl p y)) '' univ = range (β.pieceIncl q) := by
    rw [h1, image_univ, range_comp' f.φ.φ, h2]
    ext y
    obtain ⟨y, rfl⟩ := f.φ.surjective y
    rw [hs, f.φ.injective.mem_set_image]
  exact ⟨q, isoOfAgree (α.agree_piece p) (hfl ▸ β.agree_piece q) f hr, isoOfAgree_apply _ _ f hr⟩

/-- A part has no trivial cylinder. -/
theorem not_cyl_piece {α : Building H 3 (δ.δ 0).δ} [α.Partition] (p : α.floorPieces) (y : (α.piece p).dom.S) : ¬ (α.piece p).data.IsTrivialCyl y := fun h =>
  not_isTrivialCyl_of_mem_pieceSet (α.dom.incl_mem (isPart_pieceSet p).clopen y) (((α.agree_piece p).isTrivialCyl_iff α.isBuilding.floor_node y).1 h)

/-- **The parts of a building form a system**, for a partition of the floors into parts which the automorphisms carry to parts. For the connected pieces this holds by `exists_iso_piece_apply`. -/
theorem exists_pieceSystem {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (hB : B.IsBuilding 3 (δ.δ 0).δ) [(bld hB).Partition]
    (haut : ∀ (f : Iso (bld hB) (bld hB)) (c : (bld hB).floorPieces), ∃ q, ∃ g : Iso ((bld hB).piece c) ((bld hB).piece q), ∀ y, (bld hB).pieceIncl q (g.φ.φ y) = f.φ.φ ((bld hB).pieceIncl c y)) :
    ∃ 𝔓 : PieceSystem hB (bld hB).floorPieces, ∀ c, ∃ g : Iso (bld (𝔓.hC c)) ((bld hB).piece c), ∀ y, (bld hB).pieceIncl c (g.φ.φ y) = 𝔓.e c y := by
  choose I₁ hI₁ Y₁ φ hC hR hq using fun c : (bld hB).floorPieces => exists_sigma_part hB (isPart_pieceSet c)
  let g : ∀ c, Iso (bld (hC c)) ((bld hB).piece c) := fun c => ((bld hB).piece c).transportIso le_rfl (δ.δ 0).pos _ (φ c)
  let e : ∀ c, (NodedSurface.sigma (Y₁ c)).S → (NodedSurface.sigma Y).S := fun c z => (NodedSurface.sigma Y).incl (isPart_pieceSet c).clopen ((φ c).φ z)
  have hr : ∀ c, range ((bld hB).pieceIncl c) = pieceSet c := fun c => (bld hB).dom.range_incl _
  have hm : ∀ c y, e c y ∈ pieceSet c := fun c y => (hr c).subset ⟨(φ c).φ y, rfl⟩
  have he : ∀ c, range (e c) = pieceSet c := fun c => ((φ c).φ.surjective.range_comp _).trans (hr c)
  exact ⟨{
    I' := I₁
    fin := hI₁
    Y' := Y₁
    C := _
    hC := hC
    e := e
    hR := hR
    i := fun c => ⟨pieceFloor c, Nat.lt_succ_of_le (hB.floor_le _)⟩
    agree := fun c => (isPart_pieceSet c).agree.pullIso (φ c)
    part := fun c => by rw [he c]; exact isPart_pieceSet c
    top := fun c => top_pieceBuilding le_rfl (δ.δ 0).pos c
    floor := fun c y => floor_of_mem_pieceSet (hm c y)
    not_cyl := fun c y => ⟨fun h => not_cyl_piece c ((g c).φ.φ y) ((isTrivialCyl_iso (g c) y).2 h), not_isTrivialCyl_of_mem_pieceSet (hm c y)⟩
    pair := hq
    disj := fun b b' y y' h => by
      by_contra h1
      exact disjoint_left.1 (pieceSet_disjoint h1) (hm b y) (h ▸ hm b' y')
    cover := fun x hx => by
      obtain ⟨c, hc⟩ := exists_pieceSet (α := bld hB) hx
      obtain ⟨y, hy⟩ := (hr c).superset hc
      obtain ⟨z, rfl⟩ := (φ c).φ.surjective y
      exact ⟨c, z, hy⟩
    aut := fun f b => by
      obtain ⟨q, k, hk⟩ := haut f b
      refine ⟨q, ((g b).trans k).trans (g q).symm, fun y => ?_⟩
      refine (hk ((φ b).φ y)).symm.trans ?_
      exact congrArg ((bld hB).pieceIncl q) ((φ q).φ.apply_symm_apply (k.φ.φ ((φ b).φ y))).symm }, fun c => ⟨g c, fun y => rfl⟩⟩

end Building

/-- **Compatible charts.** For a system of pieces there are data `D` for a chart at `B`, with a natural family, and data `D' b` for charts at the pieces which are their restrictions; all of them have neighbourhoods `U`, arbitrarily small ones and such that the charts are full (`PreChart.Dom.exists_full`). -/
theorem PieceSystem.exists_charts [T2Space Q] [CompactSpace Q] {δ : WeightSequence J} {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {𝒥 : Type} [Finite 𝒥] (𝔓 : PieceSystem hB 𝒥)
    {β : ℝ → ℝ} (hβ : IsCutoff β) : ∃ (N : ℕ) (L : BaseLoops B N) (R : TargetProj L) (D : PreChart δ B hB L R) (ρ : ℝ) (D' : ∀ b, PreChart δ (𝔓.C b) (𝔓.hC b) (L.restr D.hL (𝔓.hR b) (𝔓.hC b)) (R.restr D.hL (𝔓.hR b) (𝔓.hC b))),
      D.𝓕.IsNat ρ ∧ (∀ b, D.IsAdapted (𝔓.hC b) (𝔓.e b) (𝔓.i b)) ∧ Nonempty (D.Dom hβ) ∧ ∀ b, D.IsRestr (𝔓.hR b) D.hL (D' b) (𝔓.i b) ∧ Nonempty ((D' b).Dom hβ) := by
  obtain ⟨V, hV, h1⟩ := PreChart.exists_dom hB
  choose V' hV' h1' using fun b => PreChart.exists_dom (𝔓.hC b)
  let U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S := fun z => V z ∩ {x | ∀ b y, 𝔓.e b y = z → x ∈ 𝔓.e b '' V' b y}
  have hU : ∀ z, U z ∈ 𝓝 z := fun z => by
    refine inter_mem (hV z) (eventually_all.2 fun b => ?_)
    by_cases h : ∃ y, 𝔓.e b y = z
    · obtain ⟨y, rfl⟩ := h
      filter_upwards [(𝔓.hR b).emb.emb.isOpenMap.image_mem_nhds (hV' b y)] with x hx y' hy'
      rw [(𝔓.hR b).emb.injective hy']
      exact hx
    · exact Eventually.of_forall fun x y hy => absurd ⟨y, hy⟩ h
  obtain ⟨N, L, R, D, ρ, h2, h3, h4⟩ := 𝔓.exists_adapted hU
  choose D' hD' using fun b => D.exists_restr h2 (𝔓.hR b) (𝔓.agree b) (h4 b) D.hL
  refine ⟨N, L, R, D, ρ, D', h2, h4, h1 D (fun z hz => (h3 z hz).trans inter_subset_left) hβ, fun b => ⟨hD' b, h1' b (D' b) (fun y hy => ?_) hβ⟩⟩
  rintro _ ⟨w, hw, rfl⟩
  have h5 := (hD' b).disc y hy w hw
  obtain ⟨x, hx, h6⟩ := (h3 _ ((𝔓.hR b).mem_ends (𝔓.hC b) hy) ⟨w, hw, rfl⟩).2 b y rfl
  exact (𝔓.hR b).emb.injective (h6.trans h5.symm) ▸ hx

end SFT
