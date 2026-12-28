import SFT.Building.PrescribedAnchors
import SFT.Invariance.SphereCentres

/-!
# Charts whose anchor points on the floor of a marked sphere are the centres of the sphere

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.2, 9.2, 10 (Proposition 10.1) and 11.1.

The two centres of the marked sphere (`Building.sphereCentres`) are the fixed points of the rotations which permute the three marked points. The isomorphisms of buildings preserve them, and they are not special. So they are an anchor set on the floor of the sphere (`PrescribedAnchors.lean`). In such a chart the mean of the `ℝ`-component over the centres is constant.

* `Building.IsMarked.centres_spec`: the centres lie on one floor, are not special and lie off the trivial cylinders.
* `Building.IsMarked.notMem_sphereSet`: the sphere contains no point of an unstable component.
* **`Building.exists_full_chartData_sphere`**: every building with a marked sphere is the centre of a full chart with this anchor set, none of whose additional points lies on the sphere.
* **`exists_triv_sphere_at`**: the same for the charts at an object which represents such a building.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.StrongRetr StrongBundle MPolyfold

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- The centres of the marked sphere lie on the floor of each point `x` of the sphere, are not special and lie off the trivial cylinders. -/
theorem Building.IsMarked.centres_spec {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) {x : α.dom.S} (hx : x ∈ α.sphereSet) :
    ∀ y ∈ α.sphereCentres h, α.data.floor y = α.data.floor x ∧ ¬ α.data.IsTrivialCyl y ∧ y ∉ α.data.special := fun y hy =>
  ⟨h.floor_const (mem_sphereSet_of_centre h hy) hx, (sphereCentres_not_special h y hy).2, (sphereCentres_not_special h y hy).1⟩

/-- Points of unstable components do not lie on the marked sphere, which contains three special points. -/
theorem Building.IsMarked.notMem_sphereSet {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) {x : α.dom.S} (hx : α.data.IsUnstable x) : x ∉ α.sphereSet := fun h0 => by
  have h1 : α.data.special ∩ connectedComponent x = α.data.sphereMark := by rw [h.component_eq h0, h.special_inter]
  rcases hx with ⟨-, h2⟩ | ⟨-, h2⟩
  · rw [h1, h.marks] at h2; omega
  · rw [h1] at h2; exact h.nonempty_mark.ne_empty h2

/-- **A full chart at a building with a marked sphere whose anchor set on the floor of the sphere consists of the two centres of the sphere.** The anchor set is read at the building at the centre and at the building `Ψ(p₀)`, under every isomorphism with `α`. The family of domains is natural, the areas of the parts are constant near the centre, and no additional point of the chart lies on the sphere. -/
theorem Building.exists_full_chartData_sphere [CompactSpace Q] (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) :
    ∃ X : ChartData δ, X.IsFull ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top ∧ (∃ ρ, X.𝓕.IsNat ρ) ∧ X.AreaNear ∧ ∃ i : Fin (X.B.top + 1), (∀ x ∈ α.sphereSet, α.data.floor x = i) ∧
      (∀ Φ : Building.Iso (bld X.hB) α, Φ.φ.φ '' (X.A.Υ i : Set (NodedSurface.sigma X.Y).S) = α.sphereCentres h) ∧
        (∀ Φ : Building.Iso (X.glued X.center X.center_mem) α, Φ.φ.φ '' (ChartData.pr X.center '' (X.A.Υ i : Set (NodedSurface.sigma X.Y).S)) = α.sphereCentres h) ∧
        ∀ Φ : Building.Iso (bld X.hB) α, Disjoint (Φ.φ.φ '' X.P) α.sphereSet := by
  obtain ⟨x, hx⟩ := h.nonempty_mark
  have hx' := mark_subset_sphereSet hx
  obtain ⟨X, h1, h2, h3, h4, h5, i, h6, h7, h8, h9⟩ := α.exists_full_chartData_anchorsOn δ (sphereCentres_nonempty h) (h.centres_spec hx') fun f => sphereCentres_iso h h f
  exact ⟨X, h1, h2, h3, h4, h5, i, fun y hy => (h.floor_const hy hx').trans h6.symm, h7, h8, fun Φ => disjoint_left.2 (forall_mem_image.2 fun z hz => h.notMem_sphereSet (h9 Φ z hz))⟩

section Object

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  (a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃))

/-- **A chart centred at a given object** `y` which represents a building `α` with a marked sphere: the anchor set on the floor of the sphere consists of the centres of the sphere of the building which the chart assigns to `y`, and corresponds to the centres of the sphere of `α` under every isomorphism. The parametrizations `ℓ` of the orbits are prescribed, and no additional point of the chart lies on the sphere. -/
theorem exists_triv_sphere_at (ℓ : ∀ P : orbits H, P.1.reps) (y : a.S.A.Obj) {α : Building H 3 (δ.δ 0).δ} (hy : Rep a y α) (h : α.IsMarked) :
    ∃ T : ChartTriv a y, T.ψ y = T.i.X.centerPt ∧ (∃ ρ, T.i.X.𝓕.IsNat ρ) ∧ T.i.X.AreaNear ∧ (∀ z P, T.i.X.B.orbit z = some P → T.i.X.L.γ z = (ℓ P).1.1) ∧ ∃ i : Fin (T.i.X.B.top + 1),
      (∀ x ∈ α.sphereSet, α.data.floor x = i) ∧
      (∀ Φ : Building.Iso (bld T.i.X.hB) α, Φ.φ.φ '' (T.i.X.A.Υ i : Set (NodedSurface.sigma T.i.X.Y).S) = α.sphereCentres h) ∧
      (∀ Φ : Building.Iso (T.i.X.glued (T.ψ y).down.1 (T.ψ y).down.2) α, Φ.φ.φ '' (ChartData.pr (T.ψ y).down.1 '' (T.i.X.A.Υ i : Set (NodedSurface.sigma T.i.X.Y).S)) = α.sphereCentres h) ∧
      (∃ h' : (T.i.X.glued (T.ψ y).down.1 (T.ψ y).down.2).IsMarked,
        ((T.i.X.glued (T.ψ y).down.1 (T.ψ y).down.2).sphereCentres h' : Set (T.i.X.glued (T.ψ y).down.1 (T.ψ y).down.2).dom.S) = ChartData.pr (T.ψ y).down.1 '' (T.i.X.A.Υ i : Set (NodedSurface.sigma T.i.X.Y).S)) ∧
      ∀ Φ : Building.Iso (bld T.i.X.hB) α, Disjoint (Φ.φ.φ '' T.i.X.P) α.sphereSet := by
  obtain ⟨x, hx⟩ := h.nonempty_mark
  have hx' := mark_subset_sphereSet hx
  obtain ⟨T, h1, h2, h3, h4, h5, h6, h7, h9⟩ := exists_triv_anchors_at a ℓ y hy {α.data.floor x} (fun _ => α.sphereCentres h) (fun _ _ _ => sphereCentres_nonempty h)
    (fun i hi z hz => by rw [mem_singleton_iff.1 hi]; exact h.centres_spec hx' z hz) fun _ _ f => sphereCentres_iso h h f
  have hlt : α.data.floor x < T.i.X.B.top + 1 := by rw [h5]; exact Nat.lt_succ_of_le (α.isBuilding.floor_le x)
  obtain ⟨Φ⟩ : Nonempty (Building.Iso (T.i.X.glued (T.ψ y).down.1 (T.ψ y).down.2) α) := (Rep.π_eq_iff (T.rep T.mem) hy).1 rfl
  have h8 := fun Φ => h7 Φ ⟨_, hlt⟩ rfl
  have h' : (T.i.X.glued (T.ψ y).down.1 (T.ψ y).down.2).IsMarked := h.iso Φ.symm le_rfl (δ.δ 0).pos (δ.δ 0).lt
  exact ⟨T, h1, h2, h3, h4, ⟨_, hlt⟩, fun z hz => h.floor_const hz hx', fun Φ => h6 Φ ⟨_, hlt⟩ rfl, h8, ⟨h', Φ.φ.injective.image_injective ((sphereCentres_iso h' h Φ).trans (h8 Φ).symm)⟩,
    fun Φ => disjoint_left.2 (forall_mem_image.2 fun z hz => h.notMem_sphereSet (h9 Φ z hz))⟩

end Object

end SFT
