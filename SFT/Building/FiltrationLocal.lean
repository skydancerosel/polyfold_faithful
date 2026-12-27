import SFT.Building.FiltrationPieces
import SFT.Building.Faces
import SFT.Building.CompactnessHypothesis

/-!
# The invariants near a stable building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.4 and 13.

* **`Building.profile α`**: the set of the invariants of the lower parts of `α`, one for each interface: area, Euler characteristic, number of marked points, negative orbits, and the orbits of the interface.
  It is finite and invariant under isomorphisms.
* **`eventually_profile`**: every stable building `α` over a closed manifold has a neighbourhood in the space of stable buildings in which all buildings `β` have the invariant and the type of `α`, at most as many floors, and
  `profile β ⊆ profile α`: the interfaces of `β` arise from interfaces of `α` which are not glued.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

variable [T2Space Q] {J : H.CompatibleJ} {δ : WeightSequence J}

namespace Building

/-! ## 1. The invariants of the lower parts -/

/-- **The invariants of the lower parts** of `α`, one for each interface. -/
def profile (α : Building H 3 (δ.δ 0).δ) : Set (Invariants H) := {t | ∃ (m : ℕ) (h : m < α.data.top), t = (lower le_rfl (δ.δ 0).pos ⟨α, h⟩).inv}

/-- The lower part as a part of the floors. -/
theorem inv_lower {k : ℕ} {δ : OrbitsStar H → ℝ} (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {m : ℕ} (α : WithIface H k δ m) : (lower hk hδ α).inv = α.1.data.slab {x | α.1.data.floor x ≤ m} 0 m :=
  BuildingData.inv_restrict ((lowerPart m).obj α).isPart hk hδ

theorem finite_profile (α : Building H 3 (δ.δ 0).δ) : (profile α).Finite := by
  refine (finite_range fun m : Fin α.data.top => (lower le_rfl (δ.δ 0).pos ⟨α, m.2⟩).inv).subset ?_
  rintro _ ⟨m, h, rfl⟩
  exact ⟨⟨m, h⟩, rfl⟩

theorem profile_subset_of_iso {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) : profile α ⊆ profile β := by
  rintro _ ⟨m, h, rfl⟩
  have h' : m < β.data.top := f.top ▸ h
  exact ⟨m, h', (inv_iso ((lowerFunctor le_rfl (δ.δ 0).pos m).map (X := ⟨α, h⟩) (Y := ⟨β, h'⟩) ⟨f⟩) le_rfl (δ.δ 0).pos (δ.δ 0).lt).symm⟩

theorem totalArea_eq (α : Building H 3 (δ.δ 0).δ) : α.totalArea = α.inv.1.1 := by
  change _ = α.dom.surfaceIntegral (univ.indicator _)
  rw [indicator_univ]; rfl

end Building

/-! ## 2. The glued buildings of a chart -/

namespace ChartData

variable {X : ChartData δ}

/-- An interface of the glued building belongs to an interface which is not glued. -/
theorem _root_.SFT.exists_floorIndex_iface {n : ℕ} {r : Fin n → ℝ} {i : ℕ} (hi : i < floorIndex r n) : ∃ m : Fin n, r m = 0 ∧ floorIndex r m = i := by
  classical
  have h1 : ∃ l, i + 1 ≤ floorIndex r l := ⟨n, hi⟩
  have h2 := Nat.find_spec h1
  have h3 : Nat.find h1 ≤ n := Nat.find_min' h1 hi
  obtain ⟨m, hm⟩ : ∃ m, Nat.find h1 = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    rw [h, floorIndex_zero] at h2; omega
  have h4 : ¬ i + 1 ≤ floorIndex r m := Nat.find_min h1 (by omega)
  rw [hm] at h2 h3
  by_cases h0 : r ⟨m, h3⟩ = 0
  · have h5 := floorIndex_succ_of_eq h0
    simp only at h5
    exact ⟨⟨m, h3⟩, h0, by simp only; omega⟩
  · have h5 := floorIndex_succ_of_ne h0
    simp only at h5
    omega

/-- **The orbits at an interface which is not glued.** -/
theorem iface_glued {p : X.Sp 0} (hp : p ∈ X.O) {m : Fin X.B.top} (hm : p.1.1 m = 0) :
    labels ((glued p hp).data.posAll ∩ {x | (glued p hp).data.floor x = floorIndex p.1.1 m}) (glued p hp).data.orbit = labels (X.B.posAll ∩ {x | X.B.floor x = m}) X.B.orbit := by
  have h0 := mem_glueDom hp
  have hS := isShape_withAngles X.𝓕.𝔅 (hB := X.hB) p.1.2.2
  have hA := admissible_withAngles (𝔅 := X.𝓕.𝔅) h0
  have hfree := X.𝓕.𝔅.free_subset_core (gluePar p.1)
  have hi := MultiDisks.injOn_core (𝒟 := X.𝓕.𝔅.𝒟) (a := gluePar p.1) (X.𝓕.agrees_parO p)
  have hfl : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), (glued p hp).data.floor (pr p y) = floorIndex p.1.1 (X.B.floor y) := fun y hy =>
    hS.glue_floor (X.𝓕.agrees_parO p) hA hy
  have hor : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), (glued p hp).data.orbit (pr p y) = X.B.orbit y := fun y hy => hS.glue_orbit (X.𝓕.agrees_parO p) hfree hy
  have hpos : (glued p hp).data.posAll = pr p '' (X.B.posAll ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) := hS.glue_posAll (X.𝓕.agrees_parO p) hA hfree
  -- the points at the interface `m`
  have hdom : ∀ y ∈ X.B.posAll ∩ {x | X.B.floor x = m}, y ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1) := by
    rintro y ⟨h1 | ⟨y', h1⟩, h2⟩
    · exact hfree (Or.inr h1)
    · exact MultiDisks.mem_core_of_at h1.mem_nodalPts.1 ((hA.iface y y' h1 m h2.symm).2 hm)
  have key : (glued p hp).data.posAll ∩ {x | (glued p hp).data.floor x = floorIndex p.1.1 m} = pr p '' (X.B.posAll ∩ {x | X.B.floor x = m}) := by
    rw [hpos]
    ext ζ
    constructor
    · rintro ⟨⟨y, ⟨h1, h2⟩, rfl⟩, h3⟩
      replace h3 : floorIndex p.1.1 (X.B.floor y) = floorIndex p.1.1 m := (hfl y h2).symm.trans h3
      refine ⟨y, ⟨h1, ?_⟩, rfl⟩
      rw [mem_ofPred_eq]
      have h4 : X.B.floor y ≤ m := by
        by_contra h4
        have h5 := floorIndex_mono p.1.1 (show (m : ℕ) + 1 ≤ X.B.floor y by omega)
        rw [floorIndex_succ_of_eq hm] at h5
        omega
      by_contra h5
      have h6 : X.B.floor y < m := lt_of_le_of_ne h4 h5
      have h7 := (floorIndex_eq_iff (r := p.1.1) h4).1 h3 ⟨X.B.floor y, h6.trans m.2⟩ le_rfl h6
      rcases h1 with h1 | ⟨y', h1⟩
      · have := X.hB.floor_pos y h1; have := m.2; omega
      · exact h7 ((hA.iface y y' h1 ⟨X.B.floor y, h6.trans m.2⟩ rfl).1 ((MultiDisks.nodal_mem_dom_iff h1.mem_nodalPts.1).1 h2))
    · rintro ⟨y, hy, rfl⟩
      have h1 := MultiDisks.core_subset_dom (hdom y hy)
      exact ⟨⟨y, ⟨hy.1, h1⟩, rfl⟩, (hfl y h1).trans (congrArg (floorIndex p.1.1) (show X.B.floor y = m from hy.2))⟩
  rw [key]
  exact labels_image (hi.mono hdom) fun y hy => hor y (MultiDisks.core_subset_dom (hdom y hy))

/-- **The invariant of `Ψ(p)`** is that of the building at the centre. -/
theorem inv_glued {p : X.Sp 0} (hp : p ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (glued p hp).data.u) : (glued p hp).inv = (bld X.hB).inv := by
  refine Prod.ext (partInv_glued hp ha isClopen_univ isClopen_univ (fun _ _ => iff_of_true trivial trivial) fun _ _ _ _ => iff_of_true trivial trivial) ?_
  exact congrArg (fun t => t.2.2) (type_glued hp)

/-- **The interfaces of `Ψ(p)`** arise from interfaces of the building at the centre and have the same invariants. -/
theorem profile_glued {p : X.Sp 0} (hp : p ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (glued p hp).data.u) : (glued p hp).profile ⊆ (bld X.hB).profile := by
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨m, hm, rfl⟩ := exists_floorIndex_iface (r := p.1.1) hi
  refine ⟨m, m.2, ?_⟩
  rw [Building.inv_lower, Building.inv_lower]
  have aux : ∀ (α : Building H 3 (δ.δ 0).δ) (i : ℕ), α.data.slab {x | α.data.floor x ≤ i} 0 i = ((α.data.cut i).1, α.inv.2.1, labels (α.data.posAll ∩ {x | α.data.floor x = i}) α.data.orbit) := by
    intro α i
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · refine congrArg (fun A => labels A α.data.orbit) (Set.ext fun x => ?_)
      rw [α.isBuilding.mem_neg_iff]
      simp only [mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
    · refine congrArg (fun A => labels A α.data.orbit) (Set.ext fun x => ?_)
      simp only [mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, h.2.le⟩⟩
  refine (aux (glued p hp) _).trans (Eq.trans ?_ (aux (bld X.hB) m).symm)
  have h1 := congrArg Prod.fst (cut_glued hp ha hm)
  refine Prod.ext h1 (Prod.ext ?_ (iface_glued hp hm))
  exact congrArg (fun t => t.2.1) (inv_glued hp ha)

end ChartData

/-! ## 3. Neighbourhoods -/

/-- **Near `[α]` the invariants are those of `α`**: a building `β` near `α` has the invariant and the type of `α`, at most as many floors, and the invariants of its lower parts occur among those of `α`. -/
theorem eventually_profile [CompactSpace Q] (a : (buildings δ).Obj) :
    ∀ᶠ z in (@nhds (buildingsData δ).gct.toGroupoidStr.OrbitSpace _ ((buildingsData δ).gct.toGroupoidStr.π a)), ∀ b : (buildings δ).Obj, (buildingsData δ).gct.toGroupoidStr.π b = z →
      b.1.data.top ≤ a.1.data.top ∧ b.1.inv = a.1.inv ∧ b.1.type = a.1.type ∧ b.1.profile ⊆ a.1.profile := by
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
  -- from the building at the centre to `α`
  let e : Building.Iso (bld X.hB) a.1 := f.trans g
  rw [← ha]
  refine (ho.isOpenMap.nhds_le X.centerPt) ?_
  rw [mem_map]
  have hc : Tendsto (fun x : X.Space => x.down.1) (𝓝 X.centerPt) (𝓝 X.center) := (continuous_subtype_val.comp continuous_uliftDown).tendsto X.centerPt
  filter_upwards [hc.eventually hA] with x hx b hb
  obtain ⟨h⟩ := hiso hb
  change Building.Iso b.1 (ChartData.glued x.down.1 x.down.2) at h
  have h1 := hx x.down.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h2 : (ChartData.glued x.down.1 x.down.2).data.top ≤ X.B.top := by
      rw [ChartData.glued_top]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    exact h.top.symm.le.trans (h2.trans e.top.symm.le)
  · rw [Building.inv_iso e le_rfl (δ.δ 0).pos (δ.δ 0).lt, ← ChartData.inv_glued x.down.2 h1, Building.inv_iso h le_rfl (δ.δ 0).pos (δ.δ 0).lt]
  · rw [Building.type_iso e le_rfl (δ.δ 0).pos (δ.δ 0).lt, ← ChartData.type_glued x.down.2, Building.type_iso h le_rfl (δ.δ 0).pos (δ.δ 0).lt]
  · exact (Building.profile_subset_of_iso h).trans ((ChartData.profile_glued x.down.2 h1).trans (Building.profile_subset_of_iso e))

end SFT
