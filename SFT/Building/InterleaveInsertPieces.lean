import SFT.Building.InterleaveInsertDrop
import SFT.Perturbation.PieceLimitsPieces
import SFT.Perturbation.JoinedCylinders
import SFT.Perturbation.InductionData

/-!
# Insertion of trivial cylinders, 5: the pieces

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 7.2 and 10; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4.

* **`Building.raise α d`**: the floor `j` of `α` is moved by `d j` in the direction of `ℝ`. `Building.raiseIso`: this building is isomorphic to `α`.
* `Pattern.part`: the part of `y_c` in the new building `p`.
* **`Pattern.cylHolomorphic`**: if the trivial cylinders of the `y_c` are holomorphic, so are those of `p`.
* **`Pattern.exists_piece`**: every piece of `p` is a piece of some `y_c`.
* **`Pattern.exists_bld`**: for every distribution of the floors of the `y_c` there is such a building `p`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface CylEnd BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. Floors moved in the direction of `ℝ` -/

namespace Building

variable {k : ℕ} {δ : OrbitsStar H → ℝ} (α : Building H k δ) (hδ : ∀ o, 0 < δ o) (d : ℕ → ℝ)

/-- **The floor `j` is moved by `d j`.** -/
def raise : Building H k δ where
  dom := α.dom
  data := { α.data with a := fun x => α.data.a x + d (α.data.floor x) }
  isBuilding := α.isBuilding.congr (fun o => (hδ o).le) ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, d, fun _ _ => rfl⟩ rfl rfl

/-- The identity as an isomorphism. -/
def raiseIso : Iso α (α.raise hδ d) where
  φ := .refl α.dom
  neg := image_id _
  mark := image_id _
  pos := image_id _
  floor _ := rfl
  angle z z' := by
    have h : ∀ x : α.dom.S, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (NodedSurface.Iso.refl α.dom).φ x = ContinuousLinearMap.id ℝ E2 := fun x => mfderiv_id
    exact ((congrArg₂ (fun L L' : E2 →L[ℝ] E2 => Prod.map L L' '' α.data.angle z z') (h z) (h z')).trans (image_id _)).symm
  comm_u _ _ := rfl
  comm_a := ⟨d, fun _ _ => rfl⟩

end Building

/-! ## 2. The pieces of the new building -/

variable {J : H.CompatibleJ} {δ : WeightSequence J} {K S : Type} [Finite K] [Finite S]

namespace Pattern

variable {y : K → Building H 3 (δ.δ 0).δ} {T : Pattern y S} {ch : T.dom.S → OpenPartialHomeomorph T.dom.S ℂ} {κ : T.Str → ℕ → ℂ} (h : T.Consts ch κ)

/-- The new building. -/
abbrev limit : Building H 3 (δ.δ 0).δ := bld h le_rfl (δ.δ 0).pos

/-- **The part of `y_c`.** -/
def part (c : K) : PartData (limit h) := ⟨T.W c, 0, T.M, y c, T.pt c, isRange_W c, h.isDrop le_rfl (δ.δ 0).pos c⟩

/-- **The trivial cylinders of the new building are holomorphic.** -/
theorem cylHolomorphic [CompactSpace Q] (hy : ∀ c, (y c).CylHolomorphic) : (limit h).CylHolomorphic := (h.stdCyl le_rfl (δ.δ 0).pos fun c => (hy c).stdCyl).cylHolomorphic

/-- **Every piece of the new building is a piece of some `y_c`**, by an isomorphism which commutes with the inclusions. -/
theorem exists_piece (b : (limit h).floorPieces) : ∃ (c : K) (b' : (y c).floorPieces), ∃ Ψ : Building.Iso ((y c).piece b') ((limit h).piece b), ∀ z, (limit h).pieceIncl b (Ψ.φ.φ z) = T.pt c ((y c).pieceIncl b' z) := by
  have h0 := Building.pieceBase_not b
  rcases T.pt_cases (Building.pieceBase b) with ⟨c, w, e⟩ | ⟨p, w, e⟩
  · obtain ⟨f, -, hf, hΨ⟩ := (part h c).piecesOfPart
    have h1 : b ∈ {b | Building.pieceSet b ⊆ (part h c).W} := by
      have hW := isClopen_W (T := T) c
      intro x hx
      refine NodedSurface.mem_of_pieceOf_eq (X := (limit h).data.inner) hW (fun a a' haa ha => (isRange_W c).node a a' (Building.floor_inner haa) ha) (((Building.mem_pieceSet_iff _ b x).1 hx).trans (Building.pieceBase_mem b).symm).symm ?_
      rw [e]; exact pt_mem_W.2 rfl
    rw [← hf] at h1
    obtain ⟨b', rfl⟩ := h1
    obtain ⟨Ψ, hΨ⟩ := hΨ b'
    exact ⟨c, b', Ψ, hΨ⟩
  · exact (h0 (by rw [e]; exact isTrivialCyl_cp le_rfl (δ.δ 0).pos p w)).elim

/-- **The building for a given distribution of the floors.** Let the trivial cylinders of the `y_c` be holomorphic. There is a building `p` with the floors `0, …, M` and with holomorphic trivial cylinders, such that the `y_c` are disjoint parts of it, on the floors `f_c(j)`; the other components are trivial cylinders, and every piece
of `p` is a piece of some `y_c`. -/
theorem exists_bld [CompactSpace Q] (hy : ∀ c, (y c).CylHolomorphic) (T : Pattern y S) :
    ∃ p : Building H 3 (δ.δ 0).δ, p.data.top = T.M ∧ p.CylHolomorphic ∧ (∃ (W : K → Set p.dom.S) (ε : ∀ c, (y c).dom.S → p.dom.S), (∀ c c', c ≠ c' → Disjoint (W c) (W c')) ∧
        (∀ c, p.data.IsRange (W c) 0 T.M ∧ IsDrop p.data (W c) T.M (y c).data (ε c) ∧ ∀ x, p.data.floor (ε c x) = T.f c ((y c).data.floor x)) ∧ ∀ x, (∃ c, x ∈ range (ε c)) ∨ p.data.IsTrivialCyl x) ∧
      ∀ b : p.floorPieces, ∃ (c : K) (b' : (y c).floorPieces), buildingClass δ (p.piece b) = buildingClass δ ((y c).piece b') := by
  obtain ⟨ch, κ, h⟩ := T.exists_consts (δ.δ 0).pos le_rfl (δ.δ 0).lt
  refine ⟨limit h, rfl, cylHolomorphic h hy, ⟨T.W, T.pt, fun c c' => disjoint_W, fun c => ⟨isRange_W c, h.isDrop le_rfl (δ.δ 0).pos c, fun _ => rfl⟩, fun x => ?_⟩, fun b => ?_⟩
  · rcases T.pt_cases x with ⟨c, w, rfl⟩ | ⟨p, w, rfl⟩
    · exact Or.inl ⟨c, w, rfl⟩
    · exact Or.inr (isTrivialCyl_cp le_rfl (δ.δ 0).pos p w)
  · obtain ⟨c, b', Ψ, -⟩ := exists_piece h b
    exact ⟨c, b', (buildingClass_eq.2 ⟨Ψ⟩).symm⟩

end Pattern

end SFT
