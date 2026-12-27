import SFT.Building.InterleaveGlue
import SFT.Building.InterleaveColumns
import SFT.Perturbation.JoinedCylinders
import SFT.Perturbation.InductionClasses

/-!
# Interleaving: the trivial cylinders of a sequence

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.3 and 12.3. A trivial cylinder of a building with one floor has one negative puncture, and this is a negative puncture of the building. So the family of the orbits of the trivial cylinders is a part of the family of the negative orbits, which depends only on the class.

* `HasColumns.of_equiv`: the trivial cylinders of a building with one floor, indexed by their negative punctures, satisfy `HasColumns`.
* **`exists_hasColumns`**: in a sequence of buildings of one class with one floor and with orbit cylinders, the trivial cylinders are indexed by one finite set, with fixed orbits.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General SFT.Orbit

noncomputable section

namespace SFT

open NodedSurface BuildingData CylEnd Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- The negative punctures of a building which lie on trivial cylinders. -/
def negCyl (α : Building H 3 (δ.δ 0).δ) : Set α.dom.S := {z | z ∈ α.data.neg ∧ α.data.IsTrivialCyl z}

/-- A standard cylinder has only one negative puncture. -/
theorem Building.IsStd.eq_neg {α : Building H 3 (δ.δ 0).δ} {P : orbits H} {γ : EmbeddedLoop E Q} {c : ℝ} {κ : CylEnd.Sp.S → α.dom.S} (h : IsStd α P γ c κ) {x : α.dom.S} (hx : x ∈ α.data.negAll) (ht : α.data.IsTrivialCyl x) (hr : x ∈ range κ) : x = κ pI := by
  obtain ⟨y, rfl⟩ := hr
  have h1 : κ p0 ∈ connectedComponent (κ y) := h.range_eq y ▸ mem_range_self _
  have h2 : κ pI ∈ connectedComponent (κ y) := h.range_eq y ▸ mem_range_self _
  exact IsCylPair.unique_left α.isBuilding (p := κ p0) ⟨hx, h.pos, h1, ht⟩ ⟨h.neg, h.pos, connectedComponent_eq h2 ▸ h1, (BuildingData.isTrivialCyl_congr (connectedComponent_eq h2)).1 ht⟩

/-- **The trivial cylinders, indexed by their negative punctures.** -/
theorem HasColumns.of_equiv {S : Type} {α : Building H 3 (δ.δ 0).δ} (h0 : α.data.top = 0) (h : StdCyl α) {col : S → orbits H} (e : S ≃ negCyl α) (he : ∀ s, α.data.orbit (e s).1 = some (col s)) :
    ∃ κ : S → CylEnd.Sp.S → α.dom.S, HasColumns α col κ := by
  have hB := α.isBuilding
  have h1 : ∀ z ∈ α.data.negAll, z ∈ α.data.neg := fun z hz => hB.mem_neg_iff.2 ⟨hz, Nat.le_zero.1 ((hB.floor_le z).trans h0.le)⟩
  have h2 : ∀ s, ∃ γ ∈ (col s).1.reps, ∃ (c : ℝ) (κ : CylEnd.Sp.S → α.dom.S), IsStd α (col s) γ c κ ∧ (e s).1 ∈ range κ := fun s => by
    obtain ⟨P, γ, hγ, c, κ, hκ, hx⟩ := h (e s).1 (e s).2.2
    have h3 : α.data.orbit (e s).1 = some P := by
      rw [hκ.eq_neg (Or.inl (e s).2.1) (e s).2.2 hx]; exact hκ.orbit_neg
    obtain rfl : P = col s := Option.some.inj (h3.symm.trans (he s))
    exact ⟨γ, hγ, c, κ, hκ, hx⟩
  choose γ hγ c κ hκ hx using h2
  have h4 : ∀ s, range (κ s) = connectedComponent (e s).1 := fun s => by
    obtain ⟨y, hy⟩ := hx s
    rw [(hκ s).range_eq y, hy]
  refine ⟨κ, fun s => ⟨γ s, hγ s, c s, hκ s⟩, fun s s' y y' h5 => ?_, fun x => ⟨fun hx' => ?_, ?_⟩⟩
  · have h6 : κ s' y' ∈ range (κ s) := ⟨y, h5⟩
    have h7 : range (κ s') = range (κ s) := ((hκ s').range_eq y').trans (((hκ s).range_eq y).trans (congrArg connectedComponent h5)).symm
    have h8 : (e s').1 = (e s).1 := ((hκ s).eq_neg (Or.inl (e s').2.1) (e s').2.2 (h7 ▸ hx s')).trans ((hκ s).eq_neg (Or.inl (e s).2.1) (e s).2.2 (hx s)).symm
    exact (e.injective (Subtype.ext h8)).symm
  · obtain ⟨P, γ', hγ', c', κ', hκ', hx1⟩ := h x hx'
    obtain ⟨y, rfl⟩ := hx1
    have h6 : κ' pI ∈ connectedComponent (κ' y) := hκ'.range_eq y ▸ mem_range_self _
    have h7 : κ' pI ∈ negCyl α := ⟨h1 _ hκ'.neg, (BuildingData.isTrivialCyl_congr (connectedComponent_eq h6)).1 hx'⟩
    refine ⟨e.symm ⟨_, h7⟩, ?_⟩
    rw [h4, e.apply_symm_apply, ← connectedComponent_eq h6]
    exact mem_connectedComponent
  · rintro ⟨s, hs⟩
    rw [h4] at hs
    exact (BuildingData.isTrivialCyl_congr (connectedComponent_eq hs)).1 (e s).2.2

/-- **The trivial cylinders of a sequence of one class.** -/
theorem exists_hasColumns {𝒰 : Ultrafilter ℕ} {a : BClass H} {α : ℕ → Building H 3 (δ.δ 0).δ} (h1 : ∀ i, (α i).CylHolomorphic) (h2 : ∀ i, (α i).cls = a) (h0 : ∀ i, (α i).data.top = 0) :
    ∃ (S : Type) (_ : Finite S) (col : S → orbits H), ∀ᶠ i in (𝒰 : Filter ℕ), ∃ κ : S → CylEnd.Sp.S → (α i).dom.S, HasColumns (α i) col κ := by
  have h3 : ∀ i, negCyl (α i) ⊆ (α i).data.neg := fun i z hz => hz.1
  obtain ⟨S, hS, col, h4⟩ := exists_const_labels 𝒰 (fun i => (α i).isBuilding.finite_neg.subset (h3 i)) (f := fun i => (α i).data.orbit) (M := a.1.2.2.1) fun i =>
    (labels_le (α i).isBuilding.finite_neg (h3 i) _).trans (by rw [← h2 i]; exact le_rfl)
  obtain ⟨i₀, e₀, he₀⟩ := h4.exists
  have h5 : ∀ s, ∃ P, col s = some P := fun s => by
    rw [← he₀ s]
    obtain ⟨z, hz, hz'⟩ := e₀ s
    obtain ⟨P, γ', hγ', c', κ', hκ', hx1⟩ := (h1 i₀).stdCyl z hz'
    exact ⟨P, (congrArg (α i₀).data.orbit (hκ'.eq_neg (Or.inl hz) hz' hx1)).trans hκ'.orbit_neg⟩
  choose col' h6 using h5
  refine ⟨S, hS, col', ?_⟩
  filter_upwards [h4] with i h7
  obtain ⟨e, he⟩ := h7
  exact HasColumns.of_equiv (h0 i) (h1 i).stdCyl e fun s => (he s).trans (h6 s)

end SFT
