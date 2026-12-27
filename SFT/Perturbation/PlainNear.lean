import SFT.Building.Faces
import SFT.Perturbation.PieceLimitsTrivial
import SFT.Perturbation.DecompositionTransport
import SFT.Perturbation.InductionForms

/-!
# The buildings near a building with one floor and without trivial cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.3 and 13.

* `ChartData.isPlain_glued`: if the centre of a chart has one floor and no trivial cylinders, and the parts of a member have the areas of the parts of the centre, then the member has one floor and no trivial cylinders.
* `ChartData.IsFull.eventually_class_mem`: the classes of the members of a full chart near the centre lie in each open set which contains the class of the centre.
* `isOpen_plainSet`: the set of the classes of the buildings with one floor and without trivial cylinders is open.
* **`ChartData.IsFull.eventually_isPlain`**: so the members near the centre of a full chart have one floor and no trivial cylinders, if this holds for the centre. Nothing is assumed about the connectedness of the building; for a connected building this holds for all members (`ChartData.isPlain_of_iso`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open BuildingDisks NodedSurface ChartData Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- The parts of a building, as buildings, have one floor and no trivial cylinders. -/
theorem Building.isPlain_piece [HasProperEmbedding E Q] {p : Building H 3 (δ.δ 0).δ} [p.Partition] (b : p.floorPieces) : (p.piece b).IsPlain := ⟨Building.top_pieceBuilding _ _ b, not_isTrivialCyl_piece b⟩

variable [CompactSpace Q]

/-- **The members of a chart whose parts have the areas of the parts of the centre** have one floor and no trivial cylinders, if this holds for the centre. -/
theorem ChartData.isPlain_glued {X : ChartData δ} {p : X.Sp 0} (hp : p ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (glued p hp).data.u) (h : (bld X.hB).IsPlain) : (glued p hp).IsPlain := by
  have ht : X.B.top = 0 := h.top
  refine ⟨?_, fun ζ hζ => ?_⟩
  · rw [ChartData.glued_top hp]
    refine Nat.le_zero.1 ((Finset.card_le_univ _).trans ?_)
    rw [Fintype.card_fin, ht]
  · have : LocallyConnectedSpace (glued p hp).dom.S := ChartedSpace.locallyConnectedSpace E2 _
    have hW' : IsClopen (connectedComponent ζ) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    obtain ⟨W, hW, h1⟩ := exists_clopen_lift (X.𝓕.agrees_parO p) hW'
    obtain ⟨y, hy, h2⟩ := MultiDisks.exists_rep (X.𝓕.agrees_parO p) ζ
    have h3 := (ChartData.trivial_iff_glued hp ha hW hW' h1).1 (fun ζ' hζ' => hζ.of_mem hζ') y ((h1 y hy).1 (h2 ▸ mem_connectedComponent))
    exact h.not_cyl y h3

/-- The classes of the buildings of a full chart near its centre lie in each open set which contains the class of the centre. -/
theorem ChartData.IsFull.eventually_class_mem {X : ChartData δ} (hX : X.IsFull) {𝒰 : Set (BldSpace δ)} (h𝒰 : IsOpen 𝒰) (h : buildingClass δ (bld X.hB) ∈ 𝒰) :
    ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, buildingClass δ (glued p hp) ∈ 𝒰 := by
  let D := buildingsData δ
  let _ := orbitTop D.compatible D.cover
  have ho := isOrbitChart_orbitTop D.compatible D.cover ⟨X.uniformizer hX, _, uniformizer_isAt hX X.centerPt, X, hX, trivial, rfl⟩
  have hf : Continuous fun x : X.Space => (buildings δ).π (obj x) := ho.continuous
  obtain ⟨Φ, -⟩ := X.exists_isoCenter
  have h2 : IsInducing fun x : X.Space => x.down.1 := IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
  have h5 : buildingClass δ (bld X.hB) = (buildings δ).π (obj X.centerPt) := (buildingClass_eq_iff _).2 ⟨Φ⟩
  have h3 : (fun x : X.Space => (buildings δ).π (obj x)) ⁻¹' 𝒰 ∈ 𝓝 X.centerPt := (IsOpen.preimage hf h𝒰).mem_nhds (show (buildings δ).π (obj X.centerPt) ∈ 𝒰 from h5 ▸ h)
  rw [h2.nhds_eq_comap, mem_comap] at h3
  obtain ⟨V, hV, h4⟩ := h3
  filter_upwards [hV] with p hpV hp
  have h6 : (ULift.up ⟨p, hp⟩ : X.Space) ∈ (fun x : X.Space => (buildings δ).π (obj x)) ⁻¹' 𝒰 := h4 hpV
  have h7 : buildingClass δ (glued p hp) = (buildings δ).π (obj (ULift.up ⟨p, hp⟩ : X.Space)) := (buildingClass_eq_iff _).2 ⟨Iso.refl _⟩
  rw [h7]; exact h6

variable (δ) in
/-- The set of the classes of the buildings with one floor and without trivial cylinders. -/
def plainSet : Set (BldSpace δ) := {z | ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = z → α.IsPlain}

theorem mem_plainSet {α : Building H 3 (δ.δ 0).δ} : buildingClass δ α ∈ plainSet δ ↔ α.IsPlain :=
  ⟨fun h => h α rfl, fun h β hβ => h.iso (buildingClass_eq.1 hβ).some.symm⟩

/-- **The set of the classes of the buildings with one floor and without trivial cylinders is open.** -/
theorem isOpen_plainSet : IsOpen (plainSet δ) := by
  let D := buildingsData δ
  let _ := orbitTop D.compatible D.cover
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  obtain ⟨a, rfl⟩ := Quotient.exists_rep z
  obtain ⟨X, hX, hA, ha, Ψ, hΨ⟩ := exists_areaChart a
  obtain ⟨Ψ, hΨ'⟩ := Ψ
  obtain rfl : Ψ = X.uniformizer hX := hΨ
  have ho := isOrbitChart_orbitTop D.compatible D.cover ⟨X.uniformizer hX, hΨ'⟩
  have hiso : ∀ {b b' : (buildings δ).Obj}, (buildings δ).π b = (buildings δ).π b' → Nonempty (Building.Iso b.1 b'.1) := fun h => (namedBuildings_π_eq_iff _ _ _ _ _).1 h
  have hcl : ∀ a : (buildings δ).Obj, buildingClass δ a.1 = (buildings δ).π a := fun a => (buildingClass_eq_iff a.2).2 ⟨Iso.refl _⟩
  obtain ⟨f, -⟩ := X.exists_isoCenter
  obtain ⟨g⟩ := hiso ha
  have h0 : (bld X.hB).IsPlain := (hz a.1 (hcl a)).iso (f.trans g).symm
  change ∀ᶠ z in 𝓝 ((buildings δ).π a), z ∈ plainSet δ
  rw [← ha]
  refine (ho.isOpenMap.nhds_le X.centerPt) ?_
  change ∀ᶠ x in 𝓝 X.centerPt, (buildings δ).π (obj x) ∈ plainSet δ
  have hc : Tendsto (fun x : X.Space => x.down.1) (𝓝 X.centerPt) (𝓝 X.center) := (continuous_subtype_val.comp continuous_uliftDown).tendsto X.centerPt
  filter_upwards [hc.eventually hA] with x hx
  have h1 : buildingClass δ (glued x.down.1 x.down.2) = (buildings δ).π (obj x) := (buildingClass_eq_iff _).2 ⟨Iso.refl _⟩
  exact h1 ▸ mem_plainSet.2 (ChartData.isPlain_glued x.down.2 (hx x.down.2) h0)

/-- **The members near the centre of a full chart have one floor and no trivial cylinders**, if this holds for the centre; so do the buildings isomorphic to them. -/
theorem ChartData.IsFull.eventually_isPlain {X : ChartData δ} (hX : X.IsFull) (h : (X.glued X.center X.center_mem).IsPlain) :
    ∀ᶠ q in 𝓝 X.center, ∀ (hq : q ∈ X.O) {γ : Building H 3 (δ.δ 0).δ}, Building.Iso γ (X.glued q hq) → γ.IsPlain := by
  obtain ⟨f, -⟩ := X.exists_isoCenter
  filter_upwards [hX.eventually_class_mem isOpen_plainSet (mem_plainSet.2 (h.iso f.symm))] with q h1 hq γ Ψ
  exact (mem_plainSet.1 (h1 hq)).iso Ψ.symm

end SFT
