import SFT.Orientation.LoopChart

/-!
# Charts with prescribed anchor sets

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.2, 9.2, 10 (Proposition 10.1) and 11.1.

A chart at a building contains on every floor an anchor set `Υ`; the mean of the `ℝ`-component over it fixes the shift of the floor. The construction of the chart leaves the anchor sets free. Here they are prescribed on the floors `i ∈ T`, for an arbitrary set `T` of floors: any finite non-empty sets of points of the floor which are invariant under the automorphisms of the building and contain no special points and no points of trivial cylinders. On the other floors they are chosen.

The charts contain also additional points `Ξ`, which make the domain stable. Here they lie only on those components which are unstable with their special points alone.

* `isUnstable_iso`, `BuildingData.not_isUnstableFor_filter`: additional points are needed only on the unstable components.
* `exists_anchors_pull`: such anchor sets on the family of nodal surfaces on which the building is written.
* `Building.exists_anchorSets`: every building has such sets on all floors.
* `Building.exists_nat_family_anchors`, `Building.exists_nat_chartData_anchors`, `Building.exists_nat_chartData_area_anchors`: the natural families and the data for a chart with these anchor sets.
* **`Building.exists_full_chartData_anchors`**: the data are full.
* **`Building.exists_full_chartData_anchorsOn`**: the case of one floor, for instance the floor of a marked sphere.
* `ChartData.image_anchors_center`: the anchor sets, read at the building `Ψ(p₀)`.
* **`exists_triv_anchors_at`**: every object is the centre of a chart with prescribed anchor sets.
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
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-! ## 1. Anchor sets -/

/-- An invariant set corresponds to the same set under all isomorphisms. -/
theorem image_eq_of_iso {k : ℕ} {δ₀ : OrbitsStar H → ℝ} {α β : Building H k δ₀} {S : Set α.dom.S} (hS : ∀ f : Building.Iso α α, f.φ.φ '' S = S) (e Φ : Building.Iso β α) {S' : Set β.dom.S} (h : e.φ.φ '' S' = S) :
    Φ.φ.φ '' S' = S := by
  rw [← hS (e.symm.trans Φ), ← h, image_image]
  exact image_congr fun x _ => (congrArg Φ.φ.φ (e.φ.φ.symm_apply_apply x)).symm

/-- Isomorphisms of buildings preserve the unstable components. -/
theorem isUnstable_iso {k : ℕ} {δ₀ : OrbitsStar H → ℝ} {α β : Building H k δ₀} (f : Building.Iso α β) (x : α.dom.S) : β.data.IsUnstable (f.φ.φ x) ↔ α.data.IsUnstable x :=
  (β.data.isUnstable_pull f.φ x).symm.trans (f.rel.isUnstable x)

/-- If the special points and the points of `P` make all components stable, then the special points and those points of `P` which lie on unstable components do so. -/
theorem BuildingData.not_isUnstableFor_filter {X : NodedSurface} {B : BuildingData H X} [DecidablePred fun z => B.IsUnstable z] (hs : B.special.Finite) {P : Finset X.S} (h : ∀ x, ¬ X.IsUnstableFor (B.special ∪ P) x) (x : X.S) :
    ¬ X.IsUnstableFor (B.special ∪ ((P.filter fun z => B.IsUnstable z : Finset X.S) : Set X.S)) x := fun hx => by
  have hux : B.IsUnstable x := hx.anti subset_union_left (hs.union (Finset.finite_toSet _))
  have h1 : (B.special ∪ ((P.filter fun z => B.IsUnstable z : Finset X.S) : Set X.S)) ∩ connectedComponent x = (B.special ∪ P) ∩ connectedComponent x := by
    ext y
    refine and_congr_left fun hy => or_congr_right ?_
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_coe]
    exact and_iff_left ((isUnstableFor_congr (P := B.special) (connectedComponent_eq hy)).1 hux)
  refine h x ?_
  unfold NodedSurface.IsUnstableFor at hx ⊢
  rwa [h1] at hx

/-- **Anchor sets which are prescribed on the floors `i ∈ T`**, on the family of nodal surfaces on which the building is written: invariant under the automorphisms, in components which are not trivial cylinders, without special points. -/
theorem exists_anchors_pull {δ : WeightSequence J} (α : Building H 3 (δ.δ 0).δ) {I : Type} [Finite I] {Y : I → NodalSurface 0} (e : (NodedSurface.sigma Y).Iso α.dom) (hB : (α.data.pull e).IsBuilding 3 (δ.δ 0).δ)
    (T : Set ℕ) (Υ : ℕ → Finset α.dom.S)
    (hne : ∀ i ∈ T, i ≤ α.data.top → (Υ i).Nonempty) (hΥ : ∀ i ∈ T, ∀ x ∈ Υ i, α.data.floor x = i ∧ ¬ α.data.IsTrivialCyl x ∧ x ∉ α.data.special)
    (hinv : ∀ i ∈ T, ∀ f : Building.Iso α α, f.φ.φ '' (Υ i : Set α.dom.S) = Υ i) :
    ∃ A : Anchors (α.data.pull e), (∀ (f : Building.Iso (bld hB) (bld hB)) i, f.φ.φ '' (A.Υ i : Set (NodedSurface.sigma Y).S) = A.Υ i) ∧
      (∀ i, ∀ x ∈ A.Υ i, ¬ (α.data.pull e).IsTrivialCyl x ∧ x ∉ (α.data.pull e).special) ∧
      ∀ i : Fin ((α.data.pull e).top + 1), (i : ℕ) ∈ T → e.φ '' (A.Υ i : Set (NodedSurface.sigma Y).S) = Υ i := by
  classical
  obtain ⟨A₀, h1, h2⟩ := exists_anchors hB
  let t : Building.Iso (bld hB) α := α.transportIso le_rfl (δ.δ 0).pos _ e
  let Υ' : ℕ → Finset (NodedSurface.sigma Y).S := fun i => (Υ i).preimage e.φ e.injective.injOn
  have hmem : ∀ i x, x ∈ Υ' i ↔ e.φ x ∈ Υ i := fun i x => Finset.mem_preimage
  have himg : ∀ i, e.φ '' (Υ' i : Set (NodedSurface.sigma Y).S) = Υ i := fun i => by
    rw [Finset.coe_preimage]; exact image_preimage_eq _ e.surjective
  have hspec : ∀ i ∈ T, ∀ x ∈ Υ' i, (α.data.pull e).floor x = i ∧ ¬ (α.data.pull e).IsTrivialCyl x ∧ x ∉ (α.data.pull e).special := fun i hi x hx => by
    obtain ⟨a1, a2, a3⟩ := hΥ i hi _ ((hmem i x).1 hx)
    refine ⟨a1, fun h => a2 ((α.data.isTrivialCyl_pull e x).1 h), fun h => a3 ?_⟩
    rw [BuildingData.special_pull] at h; exact h
  refine ⟨⟨fun i => if (i : ℕ) ∈ T then Υ' i else A₀.Υ i, fun i => ?_, fun i x hx => ?_, fun i x hx => ?_⟩, fun f i => ?_, fun i x hx => ?_, fun i hi => ?_⟩
  · by_cases hi : (i : ℕ) ∈ T
    · rw [if_pos hi]
      obtain ⟨y, hy⟩ := hne i hi (Nat.lt_succ_iff.1 i.2)
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨x, (hmem i x).2 hy⟩
    · rw [if_neg hi]; exact A₀.nonempty i
  · by_cases hi : (i : ℕ) ∈ T
    · rw [if_pos hi] at hx; exact (hspec i hi x hx).1
    · rw [if_neg hi] at hx; exact A₀.floor i x hx
  · by_cases hi : (i : ℕ) ∈ T
    · rw [if_pos hi] at hx; exact fun h => (hspec i hi x hx).2.2 (BuildingData.punct_subset_special h)
    · rw [if_neg hi] at hx; exact A₀.off i x hx
  · by_cases hi : (i : ℕ) ∈ T
    · simp only [if_pos hi]
      refine t.φ.injective.image_injective ?_
      exact ((image_image t.φ.φ f.φ.φ _).trans (image_eq_of_iso (hinv i hi) t (f.trans t) (himg i))).trans (himg i).symm
    · simp only [if_neg hi]; exact h1 f i
  · by_cases hi : (i : ℕ) ∈ T
    · simp only [if_pos hi] at hx; exact (hspec i hi x hx).2
    · simp only [if_neg hi] at hx; exact h2 i x hx
  · simp only [if_pos hi]; exact himg i

/-- **Every building has sets with the properties which are asked of prescribed anchor sets**, on all floors. -/
theorem Building.exists_anchorSets {δ : WeightSequence J} (α : Building H 3 (δ.δ 0).δ) : ∃ Υ : ℕ → Finset α.dom.S,
    (∀ i ≤ α.data.top, (Υ i).Nonempty) ∧ (∀ i, ∀ x ∈ Υ i, α.data.floor x = i ∧ ¬ α.data.IsTrivialCyl x ∧ x ∉ α.data.special) ∧
      ∀ i, ∀ f : Building.Iso α α, f.φ.φ '' (Υ i : Set α.dom.S) = Υ i := by
  classical
  obtain ⟨I, _, Y, ⟨e⟩⟩ := α.dom.exists_iso_sigma
  have hB := α.isBuilding.pull e le_rfl (δ.δ 0).pos
  obtain ⟨A, h1, h2⟩ := exists_anchors hB
  let t : Building.Iso (bld hB) α := α.transportIso le_rfl (δ.δ 0).pos _ e
  let Υ : ℕ → Finset α.dom.S := fun i => if h : i < (α.data.pull e).top + 1 then (A.Υ ⟨i, h⟩).image e.φ else ∅
  have hp : ∀ i (h : i < (α.data.pull e).top + 1), Υ i = (A.Υ ⟨i, h⟩).image e.φ := fun i h => dif_pos h
  have hn : ∀ i, ¬ i < (α.data.pull e).top + 1 → Υ i = ∅ := fun i h => dif_neg h
  refine ⟨Υ, fun i hi => ?_, fun i x hx => ?_, fun i f => ?_⟩
  · have h : i < (α.data.pull e).top + 1 := Nat.lt_succ_iff.2 hi
    rw [hp i h]; exact (A.nonempty _).image _
  · by_cases h : i < (α.data.pull e).top + 1
    · rw [hp i h] at hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      refine ⟨A.floor _ z hz, fun h' => (h2 _ z hz).1 ((α.data.isTrivialCyl_pull e z).2 h'), fun h' => (h2 _ z hz).2 ?_⟩
      rw [BuildingData.special_pull]; exact h'
    · rw [hn i h] at hx; exact absurd hx (Finset.notMem_empty x)
  · by_cases h : i < (α.data.pull e).top + 1
    · rw [hp i h, Finset.coe_image]
      refine Eq.trans ?_ (congrArg (t.φ.φ '' ·) (h1 (t.trans (f.trans t.symm)) ⟨i, h⟩))
      exact (image_image f.φ.φ e.φ _).trans ((image_congr fun x _ => (t.φ.φ.apply_symm_apply (f.φ.φ (e.φ x))).symm).trans
        (image_image t.φ.φ (t.trans (f.trans t.symm)).φ.φ _).symm)
    · rw [hn i h, Finset.coe_empty, image_empty]

/-! ## 2. Data for a chart -/

/-- **Natural families for every building over a closed manifold** with prescribed parametrizations `ℓ` of the orbits and with prescribed anchor sets on the floors `i ∈ T`, with base parametrizations, constraints and a centre; the discs lie in prescribed neighbourhoods `U z`. -/
theorem Building.exists_nat_family_anchors [CompactSpace Q] (ℓ : ∀ P : orbits H, P.1.reps) (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) (T : Set ℕ) (Υ : ℕ → Finset α.dom.S)
    (hne : ∀ i ∈ T, i ≤ α.data.top → (Υ i).Nonempty) (hΥ : ∀ i ∈ T, ∀ x ∈ Υ i, α.data.floor x = i ∧ ¬ α.data.IsTrivialCyl x ∧ x ∉ α.data.special)
    (hinv : ∀ i ∈ T, ∀ f : Building.Iso α α, f.φ.φ '' (Υ i : Set α.dom.S) = Υ i) :
    ∃ (I : Type) (_ : Finite I) (Y : I → NodalSurface 0) (e : (NodedSurface.sigma Y).Iso α.dom) (hB : (α.data.pull e).IsBuilding 3 (δ.δ 0).δ),
      ∀ U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S, (∀ z, U z ∈ 𝓝 z) → ∃ (N : ℕ)
      (L : BaseLoops (α.data.pull e) N) (ℛ : RN N → RN N) (O₁ : Set (RN N)) (A : Anchors (α.data.pull e)) (P : Finset (NodedSurface.sigma Y).S)
      (𝓕 : BuildingFamily (α.data.pull e) P (⋃ i, A.Υ i)) (K : Constraints (E := E) 𝓕.𝔅 A L.emb ℛ) (v₀ : (ZSp δ hB N) 0) (ρ : ℝ), 𝓕.IsNat ρ ∧
      (∀ z z', (α.data.pull e).orbit z = (α.data.pull e).orbit z' → ((α.data.pull e).orbit z).isSome → L.γ z = L.γ z') ∧ (∀ z P, (α.data.pull e).orbit z = some P → L.γ z = (ℓ P).1.1) ∧
      (∀ z ∈ (α.data.pull e).punct ∪ (NodedSurface.sigma Y).nodalPts, (𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ U z) ∧
      K.pts = P ∧ (ContDiff ℝ ∞ ℛ ∧ IsOpen O₁ ∧ range L.emb ⊆ O₁ ∧ (∀ q, ℛ (L.emb q) = L.emb q) ∧ ∀ y ∈ O₁, ℛ y ∈ range L.emb) ∧
      (∀ i : Fin ((α.data.pull e).top + 1), (i : ℕ) ∈ T → e.φ '' (A.Υ i : Set (NodedSurface.sigma Y).S) = Υ i) ∧
      (∀ i, ∀ x ∈ A.Υ i, ¬ (α.data.pull e).IsTrivialCyl x ∧ x ∉ (α.data.pull e).special) ∧
      IsCenter 𝓕.𝔅 L v₀ ∧ (∀ c, HasStableComponents (Y c) (piecePts ((α.data.pull e).special ∪ P) c)) ∧
      (∀ z ∈ P, z ∉ (α.data.pull e).special ∧ (∀ i, z ∉ A.Υ i) ∧ ConstraintAt A hB (K.type z) z ∧
        ((K.type z).lev = none → (α.data.pull e).u z ∉ (α.data.pull e).circles ∧ (α.data.pull e).u z ∉ (α.data.pull e).u '' (α.data.pull e).special)) ∧
      (∀ f : Building.Iso (bld hB) (bld hB), K.IsInv f.φ ∧ f.φ.φ '' (P : Set (NodedSurface.sigma Y).S) = P) ∧ v₀ ∈ K.dom L hB ∧ K.kap L hB v₀ = v₀ ∧
      ∀ z ∈ P, (α.data.pull e).IsUnstable z := by
  classical
  obtain ⟨I, hI, Y, ⟨e⟩⟩ := α.dom.exists_iso_sigma
  have hB := α.isBuilding.pull e le_rfl (δ.δ 0).pos
  refine ⟨I, hI, Y, e, hB, fun U hU => ?_⟩
  obtain ⟨N, L, hL, hℓ⟩ := exists_baseLoops_prescribed ℓ hB
  have hφ : IsProperEmbedding E L.emb := IsProperEmbedding.of_compactSpace L.smooth L.embedding.injective L.immersion
  obtain ⟨ℛ, O₁, r1, r2, r3, r4, r5⟩ := exists_contDiff_retraction hφ
  obtain ⟨A, h3, h2, hAT⟩ := exists_anchors_pull α e hB T Υ hne hΥ hinv
  obtain ⟨𝔅₀, K₀, v, -, k0, h6, -, h8, -, -⟩ := SFT.exists_stabilizing_constraints hB L hφ r1 r2 r3 r4 r5 A h3
  let pts : Finset (NodedSurface.sigma Y).S := K₀.pts.filter fun z => (α.data.pull e).IsUnstable z
  have hsub : ∀ z ∈ pts, z ∈ K₀.pts := fun z hz => (Finset.mem_filter.1 hz).1
  have hun : ∀ z ∈ pts, (α.data.pull e).IsUnstable z := fun z hz => (Finset.mem_filter.1 hz).2
  have hpt : ∀ (f : Building.Iso (bld hB) (bld hB)) z, z ∈ pts ↔ f.φ.φ z ∈ pts := fun f z => by
    rw [Finset.mem_filter, Finset.mem_filter]
    exact and_congr ((h8 f).pts z) (isUnstable_iso f z).symm
  have h6 : ∀ z ∈ pts, _ := fun z hz => h6 z (hsub z hz)
  have h5 := hasStableComponents_sigma (subset_union_right.trans subset_union_left) (BuildingData.not_isUnstableFor_filter hB.finite_special k0)
  have hPs : Disjoint (pts : Set (NodedSurface.sigma Y).S) (α.data.pull e).special := disjoint_left.2 fun z hz => (h6 z hz).1
  obtain ⟨𝓕, ρ, hsp, hsm⟩ := exists_nat_buildingFamily hB pts.finite_toSet hPs h5 (F := ⋃ i, (A.Υ i : Set (NodedSurface.sigma Y).S)) (finite_iUnion fun i => (A.Υ i).finite_toSet) hU
  obtain ⟨v₀, hv₀⟩ := exists_center 𝓕.𝔅 L hB
  obtain ⟨K, k1, k2, -, k4, k5, k6⟩ := exists_constraints hB 𝓕.𝔅 L A h3 pts (fun f z hz => (hpt f z).1 hz)
    (fun z hz x hx => 𝓕.notMem_disc hx (Or.inr hz) (h6 z hz).1) (fun z hz => (h6 z hz).2.1) K₀.type (fun f z hz => (h8 f).type z (hsub z hz))
    (fun z hz => (h6 z hz).2.2.1) (U := fun _ => univ) (fun _ _ => univ_mem) hv₀
  refine ⟨N, L, ℛ, O₁, A, pts, 𝓕, K, v₀, ρ, hsp, hL, hℓ, hsm, k1, ⟨r1, r2, r3, r4, r5⟩, hAT, h2, hv₀, h5, fun z hz => ?_, fun f => ⟨k4 f, ?_⟩, k5, k6, hun⟩
  · rw [k2]; exact h6 z hz
  · ext y
    obtain ⟨z, rfl⟩ := f.φ.surjective y
    exact f.φ.injective.mem_set_image.trans (hpt f z)

/-- **Charts with natural families, discs in given neighbourhoods prescribed parametrizations of the orbits and prescribed anchor sets on the floors `i ∈ T`**; the neighbourhoods may depend on the building on `⨆ Y`. -/
theorem Building.exists_nat_chartData_anchors [CompactSpace Q] (ℓ : ∀ P : orbits H, P.1.reps) (δ : WeightSequence J) (V' : ∀ {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (_ : B.IsBuilding 3 (δ.δ 0).δ), (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S)
    (hV' : ∀ {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (hB : B.IsBuilding 3 (δ.δ 0).δ) z, V' hB z ∈ 𝓝 z) (α : Building H 3 (δ.δ 0).δ) (T : Set ℕ) (Υ : ℕ → Finset α.dom.S)
    (hne : ∀ i ∈ T, i ≤ α.data.top → (Υ i).Nonempty) (hΥ : ∀ i ∈ T, ∀ x ∈ Υ i, α.data.floor x = i ∧ ¬ α.data.IsTrivialCyl x ∧ x ∉ α.data.special)
    (hinv : ∀ i ∈ T, ∀ f : Building.Iso α α, f.φ.φ '' (Υ i : Set α.dom.S) = Υ i) {β : ℝ → ℝ} (hβ : Neck.IsCutoff β) :
    ∃ X : ChartData δ, X.β = β ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top ∧ (∃ ρ, X.𝓕.IsNat ρ) ∧ (∀ z ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts, (X.𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ V' X.hB z) ∧ (∀ z P, X.B.orbit z = some P → X.L.γ z = (ℓ P).1.1) ∧
      (∀ Φ : Building.Iso (bld X.hB) α, ∀ i : Fin (X.B.top + 1), (i : ℕ) ∈ T → Φ.φ.φ '' (X.A.Υ i : Set (NodedSurface.sigma X.Y).S) = Υ i) ∧
      ∀ Φ : Building.Iso (bld X.hB) α, ∀ z ∈ X.P, α.data.IsUnstable (Φ.φ.φ z) := by
  obtain ⟨I, hI, Y, e, hB, hall⟩ := α.exists_nat_family_anchors ℓ δ T Υ hne hΥ hinv
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨V, hV, hbd⟩ := exists_isBuilding_model hB
  obtain ⟨N, L, ℛ, O₁, A, P, 𝓕, K, v₀, ρ, hsp, hL, hℓ, hsm, h1, ⟨r1, r2, r3, r4, r5⟩, hAT, h3, h₀, h4, h5, h7, hv, hv', hun⟩ := hall (fun z => V z ∩ V' hB z) fun z => inter_mem (hV z) (hV' hB z)
  have hP : ∀ f : Building.Iso (bld hB) (bld hB), f.φ.φ '' (P : Set (NodedSurface.sigma Y).S) = P := fun f => (h7 f).2
  let R : TargetProj L := ⟨ℛ, O₁, r1, r2, r3, r4, r5⟩
  let g : ∀ c, MovingGerm (𝓕.T.F c) := 𝓕.T.movingGerm
  have hfin : ∀ c, Finite (markedPieces (α.data.pull e) (P : Set (NodedSurface.sigma Y).S) c).marks := fun c =>
    (admissible_markedPieces hB P.finite_toSet (disjoint_left.2 fun z hz => (h5 z hz).1) c).finite
  let _ : ∀ c, Fintype (markedPieces (α.data.pull e) (P : Set (NodedSurface.sigma Y).S) c).marks := fun c => Fintype.ofFinite _
  obtain ⟨D⟩ := 𝓕.nonempty_goodData K β g h₀ hP (mem_univ _) (fun _ _ _ => mem_univ _) (𝓕.eventually_goodAt K g hβ (𝓕.anchor_notMem_union hB fun i x hx => (h3 i x hx).2) hsp.split
    (fun z hz => (h5 z (h1 ▸ hz)).2.2.1) (fun i υ hυ => (h3 i υ hυ).1) h₀)
  have hD : D.O ∈ 𝓝 (𝓕.pZero N hB v₀) := by
    obtain ⟨V', h6, h7⟩ := D.isOpen
    rw [univ_inter] at h7
    exact h7 ▸ h6.mem_nhds (h7 ▸ D.mem)
  obtain ⟨U, u1, u2, u3, u4, u5⟩ := 𝓕.exists_isNear hβ R (K := K) h₀ hP hv (inter_mem hD (hbd 𝓕 (fun z hz => (hsm z hz).trans inter_subset_left) L R hβ h₀))
  have key : ∀ (p : (𝓕.PSp N hB) 0) (o o' : 𝓕.T.Par), o = o' → (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_nodal o) p.1).IsBuilding 3 (δ.δ 0).δ → (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_nodal o') p.1).IsBuilding 3 (δ.δ 0).δ := by
    rintro p o _ rfl h; exact h
  refine ⟨{
      I := I, fintypeI := inferInstance, Y := Y, B := _, hB := hB, N := N, L := L, R := R, A := A, P := P, 𝓕 := 𝓕, K := K, v₀ := v₀, h₀ := h₀, pts_eq := (by rw [h1]), hP := hP, hL := hL, anchor_spec := h3,
      stable := h4, con := fun z hz => ?_, hK := fun f => (h7 f).1, center_dom := hv, center_kap := hv', β := β, hβ := hβ, g := g, U := U, isOpen_U := u2, center_mem_U := u3, invariant_U := u4, near := u5,
      good := fun p hp => D.good p (u1 hp).1, building := fun p hp hr ht => ?_ }, rfl, ⟨α.transportIso le_rfl (δ.δ 0).pos _ e⟩, rfl, ⟨ρ, hsp⟩, fun z hz => (hsm z hz).trans inter_subset_right, hℓ, fun Φ i hi => image_eq_of_iso (hinv i hi) (α.transportIso le_rfl (δ.δ 0).pos _ e) Φ (hAT i hi),
      fun Φ z hz => (isUnstable_iso Φ z).2 (hun z hz)⟩
  · exact h5 z (h1 ▸ hz)
  · obtain ⟨b1, b2⟩ := (u1 hp).2 hr
    exact key p _ _ (funext fun c => (optO_eq _ (b1 c)).symm) (b2 ht)

/-- **Data for a chart with a natural family of domains**, near whose centre the areas of the parts are constant, with prescribed parametrizations of the orbits and prescribed anchor sets on the floors `i ∈ T`. -/
theorem Building.exists_nat_chartData_area_anchors [CompactSpace Q] (ℓ : ∀ P : orbits H, P.1.reps) (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) (T : Set ℕ) (Υ : ℕ → Finset α.dom.S)
    (hne : ∀ i ∈ T, i ≤ α.data.top → (Υ i).Nonempty) (hΥ : ∀ i ∈ T, ∀ x ∈ Υ i, α.data.floor x = i ∧ ¬ α.data.IsTrivialCyl x ∧ x ∉ α.data.special)
    (hinv : ∀ i ∈ T, ∀ f : Building.Iso α α, f.φ.φ '' (Υ i : Set α.dom.S) = Υ i) {β : ℝ → ℝ} (hβ : Neck.IsCutoff β) :
    ∃ X : ChartData δ, X.β = β ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top ∧ (∃ ρ, X.𝓕.IsNat ρ) ∧ X.AreaNear ∧ (∀ z P, X.B.orbit z = some P → X.L.γ z = (ℓ P).1.1) ∧
      (∀ Φ : Building.Iso (bld X.hB) α, ∀ i : Fin (X.B.top + 1), (i : ℕ) ∈ T → Φ.φ.φ '' (X.A.Υ i : Set (NodedSurface.sigma X.Y).S) = Υ i) ∧
      ∀ Φ : Building.Iso (bld X.hB) α, ∀ z ∈ X.P, α.data.IsUnstable (Φ.φ.φ z) := by
  have area : ∀ {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (hB : B.IsBuilding 3 (δ.δ 0).δ), _ := fun {I} _ {Y B} hB => exists_integral_model (H := H) (I := I) (Y := Y) (B := B) hB
  obtain ⟨X, h1, h2, h3, h4, h5, h6, h7, h8⟩ := Building.exists_nat_chartData_anchors ℓ δ (fun hB z => (area hB).choose z) (fun hB z => (area hB).choose_spec.1 z) α T Υ hne hΥ hinv hβ
  refine ⟨X, h1, h2, h3, h4, ?_, h6, h7, h8⟩
  refine ((area X.hB).choose_spec.2 X.𝓕 h5 X.L X.R X.hβ X.h₀).mono fun p hp hpO => ?_
  exact hp (ChartData.r_nonneg hpO) (ChartData.mem_O_iff.1 hpO).1.2.2.2.1

/-- **A full chart with prescribed anchor sets** (compare `Building.exists_full_chartData`): let `Υ i`, for the floors `i ∈ T`, be non-empty finite sets of points of the floor `i` which are invariant under the automorphisms of `α`, without special points and off the trivial cylinders. There are full data `X` for a chart with centre `α` whose anchor sets on the floors `i ∈ T` are the sets `Υ i`, under every isomorphism of the building at the centre with `α`. The family of domains is natural, the areas of the parts are constant near the centre, the parametrizations `ℓ` of the orbits are prescribed, and the additional points of the chart lie only on unstable components of `α`. -/
theorem Building.exists_full_chartData_anchors [CompactSpace Q] (ℓ : ∀ P : orbits H, P.1.reps) (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) (T : Set ℕ) (Υ : ℕ → Finset α.dom.S)
    (hne : ∀ i ∈ T, i ≤ α.data.top → (Υ i).Nonempty) (hΥ : ∀ i ∈ T, ∀ x ∈ Υ i, α.data.floor x = i ∧ ¬ α.data.IsTrivialCyl x ∧ x ∉ α.data.special)
    (hinv : ∀ i ∈ T, ∀ f : Building.Iso α α, f.φ.φ '' (Υ i : Set α.dom.S) = Υ i) :
    ∃ X : ChartData δ, X.IsFull ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top ∧ (∃ ρ, X.𝓕.IsNat ρ) ∧ X.AreaNear ∧ (∀ z P, X.B.orbit z = some P → X.L.γ z = (ℓ P).1.1) ∧
      (∀ Φ : Building.Iso (bld X.hB) α, ∀ i : Fin (X.B.top + 1), (i : ℕ) ∈ T → Φ.φ.φ '' (X.A.Υ i : Set (NodedSurface.sigma X.Y).S) = Υ i) ∧
      ∀ Φ : Building.Iso (bld X.hB) α, ∀ z ∈ X.P, α.data.IsUnstable (Φ.φ.φ z) := by
  obtain ⟨X, -, h2, h3, h4, h5, h6, h7, h8⟩ := Building.exists_nat_chartData_area_anchors ℓ δ α T Υ hne hΥ hinv Neck.isCutoff_stdCutoff
  obtain ⟨U, a1, a2, a3, a4, -, -, hX⟩ := X.exists_isFull univ_mem
  exact ⟨X.withU U a1 a2 a3 a4, hX, h2, h3, h4, h5.withU a1 a2 a3 a4, h6, h7, h8⟩

/-- **The anchor sets, read at the building `Ψ(p₀)`**: if the anchor set of the floor `i` corresponds to `S` under all isomorphisms of the building at the centre with `α`, then every isomorphism `Φ : Ψ(p₀) → α` maps the classes of the anchors to `S`. -/
theorem ChartData.image_anchors_center {δ : WeightSequence J} (X : ChartData δ) {α : Building H 3 (δ.δ 0).δ} {S : Set α.dom.S} {i : Fin (X.B.top + 1)}
    (h : ∀ Φ : Building.Iso (bld X.hB) α, Φ.φ.φ '' (X.A.Υ i : Set (NodedSurface.sigma X.Y).S) = S) (Φ : Building.Iso (X.glued X.center X.center_mem) α) :
    Φ.φ.φ '' (pr X.center '' (X.A.Υ i : Set (NodedSurface.sigma X.Y).S)) = S := by
  obtain ⟨Φ₀, h0⟩ := X.exists_isoCenter
  exact (image_image _ _ _).trans ((image_congr fun x _ => (congrArg Φ.φ.φ (h0 x)).symm).trans (h (Φ₀.trans Φ)))

/-- **A full chart with a prescribed anchor set on one floor** `m`: the case `T = {m}`, with the anchor set read at the building at the centre and at the building `Ψ(p₀)`. For a building with a marked sphere, `S` is the set of the centres of the sphere. -/
theorem Building.exists_full_chartData_anchorsOn [CompactSpace Q] (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) {S : Finset α.dom.S} (hS : S.Nonempty) {m : ℕ}
    (hm : ∀ x ∈ S, α.data.floor x = m ∧ ¬ α.data.IsTrivialCyl x ∧ x ∉ α.data.special) (hinv : ∀ f : Building.Iso α α, f.φ.φ '' (S : Set α.dom.S) = S) :
    ∃ X : ChartData δ, X.IsFull ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top ∧ (∃ ρ, X.𝓕.IsNat ρ) ∧ X.AreaNear ∧ ∃ i : Fin (X.B.top + 1), (i : ℕ) = m ∧
      (∀ Φ : Building.Iso (bld X.hB) α, Φ.φ.φ '' (X.A.Υ i : Set (NodedSurface.sigma X.Y).S) = S) ∧
        (∀ Φ : Building.Iso (X.glued X.center X.center_mem) α, Φ.φ.φ '' (ChartData.pr X.center '' (X.A.Υ i : Set (NodedSurface.sigma X.Y).S)) = S) ∧
        ∀ Φ : Building.Iso (bld X.hB) α, ∀ z ∈ X.P, α.data.IsUnstable (Φ.φ.φ z) := by
  obtain ⟨X, h1, h2, h3, h4, h5, -, h6, h8⟩ := Building.exists_full_chartData_anchors (fun P => ⟨_, P.1.reps_nonempty.some_mem⟩) δ α {m} (fun _ => S) (fun _ _ _ => hS)
    (fun i hi x hx => by rw [mem_singleton_iff.1 hi]; exact hm x hx) fun _ _ => hinv
  obtain ⟨x, hx⟩ := hS
  have hlt : m < X.B.top + 1 := by rw [h3, ← (hm x hx).1]; exact Nat.lt_succ_of_le (α.isBuilding.floor_le x)
  have h7 : ∀ Φ : Building.Iso (bld X.hB) α, Φ.φ.φ '' (X.A.Υ ⟨m, hlt⟩ : Set (NodedSurface.sigma X.Y).S) = S := fun Φ => h6 Φ ⟨m, hlt⟩ rfl
  exact ⟨X, h1, h2, h3, h4, h5, ⟨m, hlt⟩, rfl, h7, X.image_anchors_center h7, h8⟩

/-! ## 3. The chart at an object -/

section Object

variable {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  (a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃))

/-- **A chart centred at a given object with prescribed anchor sets** (compare `exists_triv_loops_at`): the object `y` represents the building `α`, and `Υ i` are the prescribed anchor sets of `α` on the floors `i ∈ F`. The anchor sets are read at the building at the centre and at the building which the chart assigns to `y`. The additional points of the chart lie only on unstable components of `α`. -/
theorem exists_triv_anchors_at (ℓ : ∀ P : orbits H, P.1.reps) (y : a.S.A.Obj) {α : Building H 3 (δ.δ 0).δ} (hy : Rep a y α) (F : Set ℕ) (Υ : ℕ → Finset α.dom.S)
    (hne : ∀ i ∈ F, i ≤ α.data.top → (Υ i).Nonempty) (hΥ : ∀ i ∈ F, ∀ x ∈ Υ i, α.data.floor x = i ∧ ¬ α.data.IsTrivialCyl x ∧ x ∉ α.data.special)
    (hinv : ∀ i ∈ F, ∀ f : Building.Iso α α, f.φ.φ '' (Υ i : Set α.dom.S) = Υ i) :
    ∃ T : ChartTriv a y, T.ψ y = T.i.X.centerPt ∧ (∃ ρ, T.i.X.𝓕.IsNat ρ) ∧ T.i.X.AreaNear ∧ (∀ z P, T.i.X.B.orbit z = some P → T.i.X.L.γ z = (ℓ P).1.1) ∧ T.i.X.B.top = α.data.top ∧
      (∀ Φ : Building.Iso (bld T.i.X.hB) α, ∀ i : Fin (T.i.X.B.top + 1), (i : ℕ) ∈ F → Φ.φ.φ '' (T.i.X.A.Υ i : Set (NodedSurface.sigma T.i.X.Y).S) = Υ i) ∧
      (∀ Φ : Building.Iso (T.i.X.glued (T.ψ y).down.1 (T.ψ y).down.2) α, ∀ i : Fin (T.i.X.B.top + 1), (i : ℕ) ∈ F → Φ.φ.φ '' (ChartData.pr (T.ψ y).down.1 '' (T.i.X.A.Υ i : Set (NodedSurface.sigma T.i.X.Y).S)) = Υ i) ∧
      ∀ Φ : Building.Iso (bld T.i.X.hB) α, ∀ z ∈ T.i.X.P, α.data.IsUnstable (Φ.φ.φ z) := by
  obtain ⟨X₀, -, ⟨e⟩, ht, hN, hA, hL, hΦ, hU⟩ := Building.exists_nat_chartData_area_anchors ℓ δ α F Υ hne hΥ hinv Neck.isCutoff_stdCutoff
  obtain ⟨W, hW, h1⟩ := (h𝒞.and holdsForSmall_crData) X₀
  obtain ⟨U, a1, a2, a3, a4, h2, -, hX⟩ := X₀.exists_isFull hW
  obtain ⟨h3, ⟨D⟩⟩ := h1 U a1 a2 a3 a4 h2
  let i : CRChart δ 𝒞 := ⟨X₀.withU U a1 a2 a3 a4, hX, h3, D⟩
  have hi : (∃ ρ, i.X.𝓕.IsNat ρ) ∧ i.X.AreaNear ∧ (∀ z P, i.X.B.orbit z = some P → i.X.L.γ z = (ℓ P).1.1) ∧ i.X.B.top = α.data.top ∧
      (∀ Φ : Building.Iso (bld i.X.hB) α, ∀ j : Fin (i.X.B.top + 1), (j : ℕ) ∈ F → Φ.φ.φ '' (i.X.A.Υ j : Set (NodedSurface.sigma i.X.Y).S) = Υ j) ∧
      ∀ Φ : Building.Iso (bld i.X.hB) α, ∀ z ∈ i.X.P, α.data.IsUnstable (Φ.φ.φ z) :=
    ⟨hN, hA.withU a1 a2 a3 a4, hL, ht, hΦ, hU⟩
  obtain ⟨Φ, -⟩ := i.X.exists_isoCenter
  have h4 : zcls a y = clsAt 𝒬 i i.X.centerPt := by
    obtain ⟨j, q, h5, ⟨e'⟩⟩ := hy
    exact h5.trans (clsAt_eq_iff.2 ⟨(e'.symm.trans e.symm).trans Φ⟩)
  obtain ⟨T, hT⟩ := exists_triv_of_mem h4
  have hc : T.ψ y = T.i.X.centerPt := by
    have h5 := T.zcls_eq T.mem
    revert h5
    generalize T.ψ y = p
    revert p
    rw [hT]
    intro p h5
    obtain ⟨g, hg⟩ := clsAt_eq (h4.symm.trans h5)
    rw [← hg]; exact smul_centerPt _ g
  have hi' := hT ▸ hi
  refine ⟨T, hc, hi'.1, hi'.2.1, hi'.2.2.1, hi'.2.2.2.1, hi'.2.2.2.2.1, ?_, hi'.2.2.2.2.2⟩
  rw [hc]
  exact fun Φ j hj => T.i.X.image_anchors_center (fun Φ => hi'.2.2.2.2.1 Φ j hj) Φ

end Object

end SFT
