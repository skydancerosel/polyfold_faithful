import SFT.Building.FiltrationFinite

/-!
# The classes of the pieces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.4, 3.5 and 13. A class of buildings is given by the type (genera, number of marked points, periodic orbits at the free punctures) and the area.

* `NodedSurface.mem_of_pieceOf_eq`: an open and closed set which contains with one point of a nodal pair the other one is a union of pieces.
* **`Building.pieceOf_pieceBuilding`**: the domain of a piece `α_c` is connected, as a noded surface.
* `Invariants.class`, **`Building.class_eq`**: for a connected building the class is a function of the invariant `t = ((A, χ, m), N, P)`: `χ = 2 - 2g - #N - #P`.
* **`ModuliCompact.finite_piece_classes`**: for given `t`, only finitely many families of classes are the classes of the pieces of a building `α` with `t(α) = t`, if every piece has the invariant of a holomorphic building.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. Unions of pieces -/

/-- **An open and closed set which contains with one point of a nodal pair the other one is a union of pieces.** -/
theorem NodedSurface.mem_of_pieceOf_eq {X : NodedSurface} {U : Set X.S} (hU : IsClopen U) (h : ∀ x y, s(x, y) ∈ X.nodes → x ∈ U → y ∈ U) {x y : X.S} (hxy : X.pieceOf x = X.pieceOf y) (hx : x ∈ U) : y ∈ U := by
  let q : X.S → X.Quo := fun z => Quot.mk _ z
  have h' : ∀ a b, s(a, b) ∈ X.nodes → (a ∈ U) = (b ∈ U) := fun a b hab => propext ⟨h a b hab, h b a (by rwa [Sym2.eq_swap])⟩
  let V : Set X.Quo := {z | Quot.lift (fun a => a ∈ U) h' z}
  have hq : IsQuotientMap q := isQuotientMap_quot_mk
  have hV : IsClopen V := ⟨hq.isClosed_preimage.1 (show IsClosed U from hU.1), hq.isOpen_preimage.1 (show IsOpen U from hU.2)⟩
  have h1 : q y ∈ connectedComponent (q x) := ConnectedComponents.coe_eq_coe'.1 hxy.symm
  exact hV.connectedComponent_subset (show q x ∈ V from hx) h1

variable (H) in
/-- **The class of a connected building with the invariant `t`**: the type with the genus `(2 - χ - #N - #P)/2`, and the area. -/
def Invariants.class (t : Invariants H) : (Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H)) × ℝ :=
  (({(2 - t.1.2.1 - Multiset.card t.2.1 - Multiset.card t.2.2) / 2}, t.1.2.2, t.2.1, t.2.2), t.1.1)

namespace Building

variable {k : ℕ} {δ : OrbitsStar H → ℝ}

/-- **For a connected building the invariant determines the type and the area.** -/
theorem class_eq (α : Building H k δ) (x₀ : α.dom.S) (hc : ∀ x, α.dom.pieceOf x = α.dom.pieceOf x₀) : (α.type, α.inv.1.1) = Invariants.class H α.inv := by
  classical
  let _ := Fintype.ofFinite α.dom.PieceIdx
  have h1 : (Finset.univ : Finset α.dom.PieceIdx) = {α.dom.pieceOf x₀} := by
    ext c
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton.2 (hc x))
  have h2 : α.type.1 = {(α.dom.piece (α.dom.pieceOf x₀)).arithGenus} := by
    change (@Finset.univ _ (Fintype.ofFinite _)).val.map _ = _
    rw [h1]; rfl
  have h3 := α.euler_eq
  have hN : α.type.2.2.1 = α.inv.2.1 := rfl
  have hP : α.type.2.2.2 = α.inv.2.2 := rfl
  rw [h2, Multiset.map_singleton, Multiset.sum_singleton, hN, hP] at h3
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) rfl
  · rw [h2]
    change _ = ({_} : Multiset ℤ)
    congr 1
    omega
  · change α.data.mark.ncard = (α.data.mark ∩ univ).ncard
    rw [inter_univ]

variable [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {α : Building H k δ}

/-- **The domain of a piece is connected**, as a noded surface. -/
theorem pieceOf_pieceBuilding (c : α.floorPieces) (y y' : (pieceBuilding hk hδ c).dom.S) : (pieceBuilding hk hδ c).dom.pieceOf y' = (pieceBuilding hk hδ c).dom.pieceOf y := by
  let Y : NodedSurface := (pieceBuilding hk hδ c).dom
  have hp := isPart_pieceSet c
  have hA := hp.agree
  set ι := α.dom.incl hp.clopen with hι
  set U : Set Y.S := {z | Y.pieceOf z = Y.pieceOf y} with hU
  have hUc : IsClopen U := Y.isClopen_piece _
  have hV : IsClopen (ι '' U) := ⟨(hUc.1.isCompact.image hA.emb.continuous).isClosed, hA.emb.emb.isOpenMap _ hUc.2⟩
  have hsat : ∀ x x', s(x, x') ∈ α.data.inner.nodes → x ∈ ι '' U → x' ∈ ι '' U := by
    rintro _ x' h ⟨z, hz, rfl⟩
    have h1 := BuildingData.mem_inner_nodes.1 h
    obtain ⟨z', rfl⟩ := hA.node_mem z x' h1
    exact ⟨z', (Y.pieceOf_eq ((hA.nodes z z').1 h1.1)).symm.trans hz, rfl⟩
  have h2 : α.data.inner.pieceOf (ι y) = α.data.inner.pieceOf (ι y') := (α.dom.incl_mem hp.clopen y).trans (α.dom.incl_mem hp.clopen y').symm
  obtain ⟨z, hz, he⟩ := NodedSurface.mem_of_pieceOf_eq (X := α.data.inner) hV hsat h2 ⟨y, rfl, rfl⟩
  have he' : z = y' := hA.emb.injective he
  rw [← he']
  exact hz

end Building

section Compact

variable [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J}

/-- **Finitely many families of classes of the pieces**, for a given invariant `t`. -/
theorem ModuliCompact.finite_piece_classes (hc : ModuliCompact δ) (t : Invariants H) :
    {m : Multiset ((Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H)) × ℝ) | ∃ α : Building H 3 (δ.δ 0).δ, α.inv = t ∧
      (∀ p : α.floorPieces, SFT.maxHeight δ (Building.pieceBuilding le_rfl (δ.δ 0).pos p).inv ≠ 0) ∧
        m = (Finset.univ : Finset α.floorPieces).val.map fun p => ((Building.pieceBuilding le_rfl (δ.δ 0).pos p).type, (Building.pieceBuilding le_rfl (δ.δ 0).pos p).inv.1.1)}.Finite := by
  refine ((hc.finite_pieces t).image fun m => m.map (Invariants.class H)).subset ?_
  rintro _ ⟨α, h1, h2, rfl⟩
  refine ⟨_, ⟨α, h1, h2, rfl⟩, ?_⟩
  change Multiset.map _ (Multiset.map _ _) = _
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ => ?_
  obtain ⟨y, -, -⟩ := (Building.pieceBuilding le_rfl (δ.δ 0).pos p).isBuilding.nontrivial 0 (Nat.zero_le _)
  exact (Building.class_eq _ y fun y' => Building.pieceOf_pieceBuilding _ _ p y y').symm

end Compact

end SFT
