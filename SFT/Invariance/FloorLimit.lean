import SFT.Building.InterleaveAssembly
import SFT.Invariance.BlockJoin

/-!
# Limits of floors with a given part

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4, 12.3 and 18.1; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Chapters 8 and 9.

A floor of a building consists of trivial cylinders and of a part without trivial cylinders, `Building.floorBlock`, which need not be connected.

* `Building.onePartition`: the partition of a building with one floor into one part.
* **`floorInterleaveOne`**: let `α_i` be buildings of one class with one floor whose trivial cylinders are holomorphic, and let their parts without trivial cylinders converge to a building `y` with holomorphic trivial cylinders. Then the `α_i` converge to a building `p` with as many floors as `y`,
  and each floor of `p` is, without the trivial cylinders, isomorphic to the floor of `y`. So `p` is `y` with trivial cylinders added.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace Building

variable {α y : Building H 3 (δ.δ 0).δ}

/-- **The partition of a building with one floor into one part**, everything except the trivial cylinders. It is always named and not an instance. -/
@[reducible] def onePartition (α : Building H 3 (δ.δ 0).δ) (h0 : α.data.top = 0) : α.Partition where
  idx := Unit
  base _ := (α.isBuilding.nontrivial 0 (Nat.zero_le _)).choose
  set _ := α.floorPart 0
  base_mem _ := (α.isBuilding.nontrivial 0 (Nat.zero_le _)).choose_spec
  isPart _ := by
    rw [(α.isBuilding.nontrivial 0 (Nat.zero_le _)).choose_spec.1]
    exact α.isPart_floorPart (Nat.zero_le _)
  disjoint h := (h rfl).elim
  not_cyl hx := hx.2
  exists_mem {x} hx := ⟨(), Nat.le_zero.1 ((α.isBuilding.floor_le x).trans h0.le), hx⟩

/-- The one part is the floor without the trivial cylinders. -/
theorem nonempty_iso_onePartition (h0 : α.data.top = 0) : letI := α.onePartition h0; Nonempty (Iso (α.piece (() : Unit)) (α.floorBlock (Nat.zero_le _))) := by
  let _ := α.onePartition h0
  obtain ⟨g, -⟩ := α.exists_iso_restrict (isPart_pieceSet (α := α) ()) (α.isPart_floorPart (Nat.zero_le _)) rfl (α.isBuilding.nontrivial 0 (Nat.zero_le _)).choose_spec.1 (α.isBuilding.nontrivial 0 (Nat.zero_le _)).choose_spec.1
  exact ⟨g⟩

section Drop

variable {W : Set α.dom.S} {ε : y.dom.S → α.dom.S} (hW : α.data.IsRange W 0 α.data.top) (hD : BuildingData.IsDrop α.data W α.data.top y.data ε) (hc : ∀ x ∉ W, α.data.IsTrivialCyl x)
include hc

theorem kept_of_cover {i : ℕ} (hi : i ≤ α.data.top) : α.data.Kept W i := by
  obtain ⟨x, h1, h2⟩ := α.isBuilding.nontrivial i hi
  exact ⟨x, by_contra fun h => h2 (hc x h), h1, h2⟩

theorem rank_of_cover {i : ℕ} (hi : i ≤ α.data.top + 1) : α.data.rank W i = i := by
  induction i with
  | zero => exact BuildingData.rank_eq_zero fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ i ih => rw [BuildingData.rank_succ_of_kept (kept_of_cover hc (Nat.le_of_succ_le_succ hi)), ih (Nat.le_of_succ_le hi)]

include hD

theorem top_of_cover : α.data.top = y.data.top := by
  have h1 := hD.top
  rw [rank_of_cover hc le_rfl] at h1
  omega

theorem floor_of_cover (z : y.dom.S) : y.data.floor z = α.data.floor (ε z) := (hD.floor z).trans (rank_of_cover hc (Nat.le_succ_of_le (α.isBuilding.floor_le _)))

include hW

/-- **If all components of `α` outside of the part `W` are trivial cylinders**, then the floors of `α` and of the building of the floors of `W` are isomorphic, without the trivial cylinders. -/
theorem nonempty_iso_floorBlock_of_cover {j : ℕ} (hj : j ≤ α.data.top) (hj' : j ≤ y.data.top) : Nonempty (Iso (α.floorBlock hj) (y.floorBlock hj')) := by
  have hA := agree_part (y.isPart_floorPart hj')
  set w := y.floorBlock hj'
  set i := partIncl (y.isPart_floorPart hj')
  have hm : ∀ z, i z ∈ y.floorPart j := fun z => (y.dom.range_incl (y.isPart_floorPart hj').clopen).subset ⟨z, rfl⟩
  have h0 : ∀ z, w.data.floor z = 0 := fun z => Nat.le_zero.1 ((w.isBuilding.floor_le z).trans (Nat.sub_self _).le)
  have hf' : ∀ z, y.data.floor (i z) = j := fun z => (hm z).1
  have hf : ∀ z, α.data.floor (ε (i z)) = j := fun z => (floor_of_cover hD hc _).symm.trans (hf' z)
  have h1 : BuildingData.Agree (fun z => ε (i z)) w.data α.data j := by
    refine ⟨hD.emb.comp hA.emb, fun z => by rw [hf, h0, zero_add], fun z z' => ?_, fun z x hx => ?_, fun z => (hD.mark _).trans (hA.mark z), fun z => (hD.posAll _).trans (hA.pos z), fun z => (hD.negAll _).trans (hA.neg z),
      fun z => (hA.orbit z).trans (hD.orbit _), fun z => (hA.a z).trans (hD.a _), fun z => (hA.u z).trans (hD.u _), fun z z' => ?_⟩
    · rw [← hA.nodes]
      have h1 := hD.node (i z) (i z')
      simp only [BuildingData.IsNode, hf, hf', and_true] at h1
      exact h1.symm
    · obtain ⟨v, hv⟩ := hD.node_mem hW _ x hx
      rw [← hv] at hx ⊢
      obtain ⟨z', hz'⟩ := hA.node_mem z v ((hD.node _ _).2 hx)
      exact ⟨z', congrArg ε hz'⟩
    · rw [w.isBuilding.angle_empty z z' fun h => by have := h.2; rw [h0, h0] at this; omega, α.isBuilding.angle_empty _ _ fun h => by have := h.2; rw [hf, hf] at this; omega, preimage_empty]
  refine nonempty_iso_floorBlock h1 hj (Subset.antisymm ?_ fun x hx => ?_)
  · rintro _ ⟨z, rfl⟩
    exact ⟨hf z, fun h => (hm z).2 ((hD.trivial _).2 h)⟩
  · have h2 : x ∈ W := by_contra fun h => hx.2 (hc x h)
    obtain ⟨v, rfl⟩ := hD.range.superset ⟨h2, α.isBuilding.floor_le x, x, h2, rfl, hx.2⟩
    obtain ⟨z, rfl⟩ := (y.dom.range_incl (y.isPart_floorPart hj').clopen).superset (show v ∈ y.floorPart j from ⟨(floor_of_cover hD hc v).trans hx.1, fun h => hx.2 ((hD.trivial v).1 h)⟩)
    exact ⟨z, rfl⟩

end Drop

end Building

/-- **Limits of buildings with one floor and a given part**: if the parts without trivial cylinders converge to `y`, then the buildings converge to `y` with trivial cylinders added. The part need not be connected and need not be holomorphic. -/
theorem floorInterleaveOne {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {a : BClass H} {α : ℕ → Building H 3 (δ.δ 0).δ} (h1 : ∀ i, (α i).CylHolomorphic) (h2 : ∀ i, (α i).cls = a) (h0 : ∀ i, (α i).data.top = 0)
    {y : Building H 3 (δ.δ 0).δ} (hy : y.CylHolomorphic) (hlim : Tendsto (fun i => bldClass ((α i).floorBlock (Nat.zero_le _))) 𝒰 (𝓝 (bldClass y))) :
    ∃ p : Building H 3 (δ.δ 0).δ, Tendsto (fun i => bldClass (α i)) 𝒰 (𝓝 (bldClass p)) ∧ p.CylHolomorphic ∧ p.cls = a ∧ p.data.top = y.data.top ∧
      ∀ (j : ℕ) (hj : j ≤ p.data.top) (hj' : j ≤ y.data.top), Nonempty (Building.Iso (p.floorBlock hj) (y.floorBlock hj')) := by
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → ℝ, IsCutoff β := ⟨_, isCutoff_stdCutoff⟩
  let P : ∀ i, (α i).Partition := fun i => (α i).onePartition (h0 i)
  let e : ∀ i, Unit ≃ (α i).floorPieces := fun i => Equiv.refl Unit
  have hz : ∀ i, bldClass ((α i).piece (e i ())) = bldClass ((α i).floorBlock (Nat.zero_le _)) := fun i => (buildingClass_eq_iff _).2 (Building.nonempty_iso_onePartition (h0 i))
  have hlim' : ∀ c : Unit, Tendsto (fun i => bldClass ((α i).piece (e i c))) 𝒰 (𝓝 (bldClass y)) := fun _ => hlim.congr fun i => (hz i).symm
  obtain ⟨S, hS, col, hκ⟩ := exists_hasColumns (𝒰 := 𝒰) h1 h2 h0
  obtain ⟨D, -⟩ := exists_interleaveData h𝒰 (z := fun c i => (α i).piece (e i c)) col hβ (fun c i => Building.top_pieceBuilding le_rfl (δ.δ 0).pos _) (y := fun _ : Unit => y) (fun _ => hy) hlim'
  obtain ⟨βs, C₀, hr, hC⟩ := D.exists_base
  obtain ⟨γ, τ, hγ, hread⟩ := D.exists_ifaces_free C₀
  obtain ⟨a₂, u₂, h, hiso⟩ := D.exists_isRead_iso C₀ h0 hr (fun c => (hC c).mono fun i hi => hi.1) (fun c => (hC c).mono fun i hi => hi.2) hκ hγ τ
  obtain ⟨k1, k2, k3⟩ := hread a₂ u₂ h
  obtain ⟨C⟩ := h.exists_famConv k1 k2 k3 hiso
  set p : Building H 3 (δ.δ 0).δ := ⟨_, D.B, D.hB⟩
  have ht : Tendsto (fun i => bldClass (α i)) 𝒰 (𝓝 (bldClass p)) := C.tendsto_orbitTop hβ D.center (buildingsData δ)
  -- the part of `B` is `y`
  let y' : Building H 3 (δ.δ 0).δ := ⟨_, D.C (), D.hC ()⟩
  have ht' : Tendsto (fun i => bldClass ((α i).piece (e i ()))) 𝒰 (𝓝 (bldClass y')) := (D.conv ()).tendsto_orbitTop hβ (D.target' ()).center (buildingsData δ)
  have hyy : Nonempty (Building.Iso y' y) := (buildingClass_eq_iff _).1 (tendsto_nhds_unique (X := BldSpace δ) ht' (hlim' ()))
  obtain ⟨g⟩ := hyy
  have hW : p.data.IsRange (D.W ()) 0 p.data.top := D.placed.range ()
  have hD : BuildingData.IsDrop p.data (D.W ()) p.data.top y'.data (D.ε ()) := D.placed.drop ()
  have hc : ∀ x ∉ D.W (), p.data.IsTrivialCyl x := fun x hx => by
    rcases D.placed.cover x with ⟨c, h⟩ | ⟨s, h⟩
    · exact absurd h hx
    · exact D.placed.col_trivial s x h
  have htop : p.data.top = y'.data.top := Building.top_of_cover hD hc
  have hgt : y'.data.top = y.data.top := g.top.symm
  obtain ⟨i, hi⟩ := (eventually_cls ht).exists
  refine ⟨p, ht, D.cyl, hi.symm.trans (h2 i), htop.trans hgt, fun j hj hj' => ?_⟩
  obtain ⟨g₁⟩ := Building.nonempty_iso_floorBlock_of_cover hW hD hc hj (hj.trans htop.le)
  obtain ⟨g₂⟩ := Building.nonempty_iso_floorBlock_of_iso g (hj.trans htop.le) hj'
  exact ⟨g₁.trans g₂⟩

end SFT
