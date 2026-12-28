import SFT.Invariance.MarkedOpen
import SFT.Building.IndexGlueBuilding
import SFT.Building.FiltrationLocal

/-!
# The value at the marked points

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4: the marked sphere `c` is fixed by a condition on its value in `Q`.

* `Building.HasMarkValue α q`: the map of `α` has the value `q` at all marked points of the sphere; it is invariant under isomorphisms.
* `ChartData.eventually_mark`, `eventually_exists_mark`: the values at the marked points depend continuously on the building.
* **`isClosed_markValue`**: the set of the points of the space of stable buildings with the value `q` at all marked points of the sphere is closed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q] {J : H.CompatibleJ} {δ : WeightSequence J}

namespace Building

/-- **The value `q` at all marked points of the sphere.** -/
def HasMarkValue {k : ℕ} {δ : OrbitsStar H → ℝ} (α : Building H k δ) (q : Q) : Prop := ∀ x ∈ α.data.sphereMark, α.data.u x = q

theorem HasMarkValue.iso {δ : WeightSequence J} {α β : Building H 3 (δ.δ 0).δ} {q : Q} (h : α.HasMarkValue q) (f : Iso α β) : β.HasMarkValue q := by
  intro y hy
  rw [← f.sphereMark] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact (f.comm_u x (notMem_punct_of_mark hx.1)).trans (h x hx)

end Building

/-! ## 1. In a chart -/

namespace ChartData

variable {X : ChartData δ}

theorem mark_glued {p : X.Sp 0} (hp : p ∈ X.O) : (glued p hp).data.mark = pr p '' X.B.mark := rfl

/-- **The values at the marked points are continuous at the centre.** -/
theorem eventually_mark [CompactSpace Q] {O : Set Q} (hO : IsOpen O) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ X.B.mark) (hyO : X.B.u y ∈ O) : ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, (glued p hp).data.u (pr p y) ∈ O := by
  have hpu : y ∉ X.B.punct := Building.notMem_punct_of_mark (α := bld X.hB) hy
  obtain ⟨O', hO', rfl⟩ := X.L.embedding.isOpen_iff.1 hO
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hO' _ hyO
  filter_upwards [X.exists_close X.L.smooth.continuous (half_pos hε)] with p h2 hp
  have h3 := h2 hp y (mem_half_of_core (X.𝓕.𝔅.free_subset_core (gluePar p.1) (Or.inl (Or.inr hy)))) hpu
  refine h1 (mem_ball_iff_norm'.2 (h3.trans_lt (half_lt_self hε)))

end ChartData

/-! ## 2. Neighbourhoods -/

/-- **Near `[α]`**: if `α` has a marked point on the sphere with a value in the open set `O`, then so have the buildings near `α`. -/
theorem eventually_exists_mark [CompactSpace Q] (a : (buildings δ).Obj) {O : Set Q} (hO : IsOpen O) (h : ∃ x ∈ a.1.data.sphereMark, a.1.data.u x ∈ O) :
    ∀ᶠ z in (@nhds (buildingsData δ).gct.toGroupoidStr.OrbitSpace _ ((buildingsData δ).gct.toGroupoidStr.π a)), ∀ b : (buildings δ).Obj, (buildingsData δ).gct.toGroupoidStr.π b = z →
      ∃ x ∈ b.1.data.sphereMark, b.1.data.u x ∈ O := by
  let D := buildingsData δ
  let _ := orbitTop D.compatible D.cover
  obtain ⟨X, hX, hA, ha, Ψ, hΨ⟩ := exists_areaChart a
  obtain ⟨Ψ, hΨ'⟩ := Ψ
  obtain rfl : Ψ = X.uniformizer hX := hΨ
  have ho := isOrbitChart_orbitTop D.compatible D.cover ⟨X.uniformizer hX, hΨ'⟩
  change ∀ᶠ z in 𝓝 ((buildings δ).π a), _
  have hiso : ∀ {b b' : (buildings δ).Obj}, (buildings δ).π b = (buildings δ).π b' → Nonempty (Building.Iso b.1 b'.1) := fun h => (namedBuildings_π_eq_iff _ _ _ _ _).1 h
  obtain ⟨f, -⟩ := X.exists_isoCenter
  obtain ⟨g⟩ := hiso ha
  have key : ∀ {α β : Building H 3 (δ.δ 0).δ}, Building.Iso α β → (∃ x ∈ α.data.sphereMark, α.data.u x ∈ O) → ∃ x ∈ β.data.sphereMark, β.data.u x ∈ O := fun {α β} e ⟨x, hx, hxO⟩ =>
    ⟨e.φ.φ x, e.sphereMark ▸ mem_image_of_mem _ hx, by rw [e.comm_u x (Building.notMem_punct_of_mark hx.1)]; exact hxO⟩
  obtain ⟨y, hy, hyO⟩ := key (f.trans g).symm h
  rw [← ha]
  refine (ho.isOpenMap.nhds_le X.centerPt) ?_
  rw [mem_map]
  have hc : Tendsto (fun x : X.Space => x.down.1) (𝓝 X.centerPt) (𝓝 X.center) := (continuous_subtype_val.comp continuous_uliftDown).tendsto X.centerPt
  filter_upwards [hc.eventually (ChartData.eventually_mark hO hy.1 hyO), hc.eventually hA] with x hx hx' b hb
  obtain ⟨h⟩ := hiso hb
  change Building.Iso b.1 (ChartData.glued x.down.1 x.down.2) at h
  exact key h.symm ⟨_, ChartData.sphereMark_glued x.down.2 (hx' x.down.2) ▸ mem_image_of_mem _ hy, hx x.down.2⟩

/-- **The set of the points with the value `q` at all marked points of the sphere is closed.** -/
theorem isClosed_markValue [CompactSpace Q] [HasProperEmbedding E Q] (q : Q) : IsClosed {z : BldSpace δ | ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = z → α.HasMarkValue q} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
  rw [mem_compl_iff, mem_ofPred_eq] at hz
  push Not at hz
  obtain ⟨α, rfl, h⟩ := hz
  have h' : ∃ x ∈ α.data.sphereMark, α.data.u x ∈ ({q}ᶜ : Set Q) := by
    by_contra h1
    exact h fun x hx => by_contra fun h2 => h1 ⟨x, hx, h2⟩
  filter_upwards [eventually_exists_mark (δ := δ) (α, none) isOpen_compl_singleton h'] with z hz h1
  obtain ⟨⟨β, m⟩, rfl⟩ := Quotient.exists_rep z
  obtain ⟨x, hx, h2⟩ := hz (β, m) rfl
  exact h2 (h1 β ((buildingClass_eq_iff m).2 ⟨Building.Iso.refl β⟩) x hx)

end SFT
