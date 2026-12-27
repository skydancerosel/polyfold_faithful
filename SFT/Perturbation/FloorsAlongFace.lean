import SFT.Perturbation.InductionTheorem
import SFT.Building.FacesComponents

/-!
# The floors of the buildings near a building with the same interfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.3 and 18.

* **`ChartData.HasPartTransition.eventually_class_mem`**: let `W` be a part of the centre `α` of a chart, with the floors `l, …, h`, and let the class of `W` lie in the open set `𝒰`. Then for all buildings near `α` whose interfaces below `l` and above `h` are not glued,
  the class of the corresponding part lies in `𝒰`.
* **`ChartData.HasPartTransition.eventually_floors_mem`**: the same for the floors `≤ m` and the floors `> m`, on the face `r_m = 0`.
* `ChartData.HasPartTransition.eventually_pieceSet_mem`: the same for the pieces of the centre, on `r = 0`.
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
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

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

namespace ChartData.HasPartTransition

variable {X : ChartData δ} (hP : X.HasPartTransition)
include hP

/-- **The parts of the buildings near the centre are near the part of the centre.** -/
theorem eventually_class_mem {W : Set (NodedSurface.sigma X.Y).S} {l h : ℕ} (hW : (bld X.hB).data.IsPart W l h) {𝒰 : Set (BldSpace δ)} (h𝒰 : IsOpen 𝒰) (h0 : buildingClass δ ((bld X.hB).restrict le_rfl (δ.δ 0).pos hW) ∈ 𝒰) :
    ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, p ∈ X.uncut l h → ∃ hWp : (glued p hp).data.IsPart (X.partSet W p) (floorIndex p.1.1 l) (floorIndex p.1.1 h), buildingClass δ ((glued p hp).restrict le_rfl (δ.δ 0).pos hWp) ∈ 𝒰 := by
  obtain ⟨X', -, ⟨Φ⟩, -, hX', -⟩ := Building.exists_part_chartData δ ((bld X.hB).restrict le_rfl (δ.δ 0).pos hW) Neck.isCutoff_stdCutoff
  obtain ⟨f, h1, h2, h3⟩ := hP hW X' Φ.symm
  have h6 : buildingClass δ (bld X'.hB) = buildingClass δ ((bld X.hB).restrict le_rfl (δ.δ 0).pos hW) := (buildingClass_eq_iff none).2 ⟨Φ⟩
  have h4 := h2.eventually (h1 ▸ hX'.eventually_class_mem h𝒰 (h6 ▸ h0))
  filter_upwards [h3, eventually_nhdsWithin_iff.1 h4] with p a1 a2 hp hpu
  obtain ⟨hp', hWp, ⟨Ψ⟩⟩ := a1 hp hpu
  refine ⟨hWp, ?_⟩
  have h5 : buildingClass δ ((glued p hp).restrict le_rfl (δ.δ 0).pos hWp) = buildingClass δ (X'.glued (f p) hp') := (buildingClass_eq_iff none).2 ⟨Ψ⟩
  rw [h5]; exact a2 hpu hp'

/-- **The floors along a face**: if the class of the floors `≤ m` of the centre lies in the open set `𝒰`, and that of the floors `> m` in `𝒰'`, then this holds for all buildings `Ψ(p)` with `r_m = 0` near the centre. -/
theorem eventually_floors_mem (m : Fin X.B.top) {𝒰 𝒰' : Set (BldSpace δ)} (h𝒰 : IsOpen 𝒰) (h𝒰' : IsOpen 𝒰') (h0 : buildingClass δ (Building.lowerB δ (bld X.hB) m m.2) ∈ 𝒰) (h0' : buildingClass δ (Building.upperB δ (bld X.hB) m m.2) ∈ 𝒰') :
    ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, p.1.1 m = 0 → ∃ h : floorIndex p.1.1 m < (glued p hp).data.top,
      buildingClass δ (Building.lowerB δ (glued p hp) _ h) ∈ 𝒰 ∧ buildingClass δ (Building.upperB δ (glued p hp) _ h) ∈ 𝒰' := by
  filter_upwards [hP.eventually_class_mem ((bld X.hB).isBuilding.isPart_lower m.2.le) h𝒰 h0, hP.eventually_class_mem ((bld X.hB).isBuilding.isPart_upper m.2) h𝒰' h0'] with p b1 b2 hp hm
  obtain ⟨c1, d1⟩ := b1 hp ⟨ChartData.r_nonneg hp, fun q hq => by
    rcases hq with hq | hq
    · omega
    · rwa [Fin.ext hq]⟩
  obtain ⟨c2, d2⟩ := b2 hp ⟨ChartData.r_nonneg hp, fun q hq => by
    rcases hq with hq | hq
    · rwa [Fin.ext (Nat.succ_injective hq)]
    · exact absurd hq q.2.ne⟩
  have hs := floorIndex_succ_of_eq hm
  have htp : (glued p hp).data.top = floorIndex p.1.1 X.B.top := rfl
  have hlt : floorIndex p.1.1 m < (glued p hp).data.top := by
    have := floorIndex_mono p.1.1 (show (m : ℕ) + 1 ≤ X.B.top from m.2)
    omega
  have hfl : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), (glued p hp).data.floor (pr p y) = floorIndex p.1.1 (X.B.floor y) := fun y hy => glueBuilding_floor _ (mem_glueDom hp) hy
  have key : ∀ i : ℕ, floorIndex p.1.1 i ≤ floorIndex p.1.1 m ↔ i ≤ m := fun i => by
    refine ⟨fun h => ?_, fun h => floorIndex_mono _ h⟩
    by_contra h2
    have := floorIndex_mono p.1.1 (show (m : ℕ) + 1 ≤ i by omega)
    omega
  have e1 : X.partSet {x | X.B.floor x ≤ m} p = {ζ | (glued p hp).data.floor ζ ≤ floorIndex p.1.1 m} := by
    ext ζ
    constructor
    · rintro ⟨y, ⟨h2, h3⟩, rfl⟩
      exact (hfl y h3).trans_le ((key _).2 h2)
    · intro h2
      obtain ⟨y, hy, rfl⟩ := exists_pr p ζ
      exact ⟨y, ⟨(key _).1 ((hfl y hy).symm.trans_le h2), hy⟩, rfl⟩
  have e2 : X.partSet {x | (m : ℕ) < X.B.floor x} p = {ζ | floorIndex p.1.1 m < (glued p hp).data.floor ζ} := by
    ext ζ
    constructor
    · rintro ⟨y, ⟨h2, h3⟩, rfl⟩
      exact (lt_of_not_ge fun h => absurd ((key _).1 h) (not_le.2 h2)).trans_eq (hfl y h3).symm
    · intro h2
      obtain ⟨y, hy, rfl⟩ := exists_pr p ζ
      exact ⟨y, ⟨lt_of_not_ge fun h => absurd ((hfl y hy).trans_le ((key _).2 h)) (not_le.2 h2), hy⟩, rfl⟩
  refine ⟨hlt, ?_, ?_⟩
  · have h1 : Building.lowerB δ (glued p hp) _ hlt = (glued p hp).restrict le_rfl (δ.δ 0).pos c1 := restrict_congr _ _ c1 e1.symm (floorIndex_zero _).symm rfl
    rw [h1]; exact d1
  · have h1 : Building.upperB δ (glued p hp) _ hlt = (glued p hp).restrict le_rfl (δ.δ 0).pos c2 := restrict_congr _ _ c2 e2.symm hs.symm htp
    rw [h1]; exact d2

/-- **The pieces along `r = 0`**: if the class of the piece `c` of the centre lies in `𝒰`, then so does the class of the corresponding part of `Ψ(p)`, for `p` near the centre with `r = 0`. -/
theorem eventually_pieceSet_mem (c : (bld X.hB).floorPieces) {𝒰 : Set (BldSpace δ)} (h𝒰 : IsOpen 𝒰) (h0 : buildingClass δ ((bld X.hB).piece c) ∈ 𝒰) :
    ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, (∀ m, p.1.1 m = 0) → ∃ hWp : (glued p hp).data.IsPart (X.partSet (pieceSet c) p) (floorIndex p.1.1 (pieceFloor c)) (floorIndex p.1.1 (pieceFloor c)),
      buildingClass δ ((glued p hp).restrict le_rfl (δ.δ 0).pos hWp) ∈ 𝒰 := by
  filter_upwards [hP.eventually_class_mem (isPart_pieceSet c) h𝒰 h0] with p h1 hp hr
  exact h1 hp ⟨fun m => (hr m).ge, fun m _ => hr m⟩

end ChartData.HasPartTransition

end SFT
