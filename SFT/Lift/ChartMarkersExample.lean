import SFT.Lift.LocallyConstant
import SFT.Building.BuildingTower
import SFT.Building.Fullness
import SFT.EllipsoidOrbits

/-!
# An example: markers at a multiply covered orbit, next to an interface which is glued

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Sections 2.3 and 15.1.

* **`exists_transport_example`**: over every periodic orbit with covering number `κ` there is a full chart at a building with a free puncture on a trivial cylinder over the orbit, in which the interface next to this cylinder
  is glued for some parameters. The number of classes of decorations is a positive multiple of `κ`, and the transport is a bijection to the decorations of the glued building.
* `exists_transport_ellipsoid`: such a chart over a doubly covered orbit of the ellipsoid `S³`, with at least two classes.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingData NodedSurface BuildingDisks ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- **Charts with a free puncture on a trivial cylinder over a given orbit**, next to an interface which is glued for some parameters. -/
theorem exists_transport_example [CompactSpace Q] (P : orbits H) (q₀ : Q) {bp : orbits H → Q} (hbp : IsBase H bp) :
    ∃ (X : ChartData δ) (z : FreePunct X.B) (p : X.Sp 0) (hp : p ∈ X.O), X.IsFull ∧ X.B.orbit z.1 = some P ∧ X.B.IsTrivialCyl z.1 ∧ X.B.top = 1 ∧ (glued p hp).data.top = 0 ∧
      P.1.k ∣ Nat.card (Building.DecoClass bp (bld X.hB)) ∧ 0 < Nat.card (Building.DecoClass bp (bld X.hB)) ∧
      Nat.card (Building.DecoClass bp (glued p hp)) = Nat.card (Building.DecoClass bp (bld X.hB)) := by
  classical
  obtain ⟨γ, hγ⟩ := P.1.reps_nonempty
  let α : Building H 3 (δ.δ 0).δ := ⟨_, towerData q₀ 1 hγ, isBuilding_tower q₀ 1 hγ le_rfl _⟩
  obtain ⟨X, -, ⟨e⟩, htop, hfull⟩ := α.exists_full_chartData δ Neck.isCutoff_stdCutoff
  obtain ⟨p, hp, -, hr⟩ := X.exists_pos_mem univ_mem
  let x : α.dom.S := cp 0 inftyS
  have hx : x ∈ α.data.neg := rfl
  let y : (bld X.hB).dom.S := e.symm.φ.φ x
  have hy : y ∈ X.B.neg := (e.symm.mem_neg x).2 hx
  have ho : X.B.orbit y = some P := (e.symm.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt x).trans (tower_orbit P γ q₀ 1 ((tower_punct P γ q₀ 1 x).2 ⟨0, Or.inr rfl⟩))
  have hf := Building.DecoClass.finite (bp := bp) le_rfl (δ.δ 0).pos (δ.δ 0).lt (bld X.hB)
  have hn := Building.DecoClass.nonempty (bp := bp) le_rfl (δ.δ 0).pos (δ.δ 0).lt hbp (bld X.hB)
  refine ⟨X, ⟨y, Or.inl hy⟩, p, hp, hfull, ho, (e.symm.isTrivialCyl le_rfl (δ.δ 0).pos (δ.δ 0).lt x).2 (isTrivialCyl_tower q₀ 1 hγ 0 inftyS), htop, ?_, ?_, Nat.card_pos,
    (Nat.card_congr (transport bp hp)).symm⟩
  · refine (floorIndex_last (n := X.B.top) (r := p.1.1)).trans ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun m _ => (hr m).ne'
  · rw [Building.DecoClass.card_eq le_rfl (δ.δ 0).pos (δ.δ 0).lt hbp]
    refine Dvd.dvd.mul_left ?_ _
    have : Finite (Building.Free (bld X.hB)) := (Building.finite_isFree (bld X.hB)).to_subtype
    let _ := Fintype.ofFinite (Building.Free (bld X.hB))
    let y' : Building.Free (bld X.hB) := ⟨y, Or.inr hy⟩
    have h1 : Building.orbitAt y' = P := Option.some.inj ((Building.orbitAt_spec y').symm.trans ho)
    rw [finprod_eq_prod_of_fintype]
    have h2 := Finset.dvd_prod_of_mem (fun x : Building.Free (bld X.hB) => (Building.orbitAt x).1.k) (Finset.mem_univ y')
    rwa [h1] at h2

open Ellipsoid in
/-- **A doubly covered orbit of the ellipsoid**: there is a chart as in `exists_transport_example` with `κ = 2` at the free puncture; it has at least two classes of decorations. -/
theorem exists_transport_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) : ∃ (δ : WeightSequence (ellCJ hb)) (bp : orbits (ellSH hb) → S3) (X : ChartData δ) (z : FreePunct X.B) (P : orbits (ellSH hb)),
    IsBase (ellSH hb) bp ∧ X.IsFull ∧ X.B.orbit z.1 = some P ∧ P.1.k = 2 ∧ X.B.IsTrivialCyl z.1 ∧ 2 ≤ Nat.card (Building.DecoClass bp (bld X.hB)) := by
  obtain ⟨δ⟩ := exists_weightSequence (ellCJ hb) (isNondegenerate_ell hb hirr)
  obtain ⟨bp, hbp⟩ := exists_isBase (ellSH hb)
  let P : orbits (ellSH hb) := ⟨_, isReebOrbit_circle hb 2 one_le_two⟩
  obtain ⟨X, z, -, -, h1, h2, h3, -, -, h4, h5, -⟩ := exists_transport_example (δ := δ) P (bp P) hbp
  exact ⟨δ, bp, X, z, P, hbp, h1, h2, rfl, h3, Nat.le_of_dvd h5 h4⟩

end SFT
