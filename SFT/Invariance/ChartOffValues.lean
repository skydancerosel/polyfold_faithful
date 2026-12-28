import SFT.Invariance.SphereChart

/-!
# Charts whose additional points avoid given values

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.2, 9.2, 10 (Proposition 10.1) and 11.1; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (arXiv 1107.2097), 3.1.

The additional points of a chart at a building `α` are chosen near points at which `u` is an immersion. By Sard's theorem the values of `u` at these points can be chosen off a given finite set `Z ⊂ Q`. This holds for the points of the first kind, which do not lie on trivial cylinders. The constructions are those of `StabilizingPoints.lean`, `PrescribedAnchors.lean` and `SphereChart.lean`.

* `BuildingData.IsBuilding.exists_stabilizing_off`: the additional points.
* **`exists_triv_sphere_at_off`**: a chart at an object which represents a building with a marked sphere, whose anchors on the floor of the sphere are the centres of the sphere, and the values of whose additional points of the first kind are not in `Z`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.StrongRetr StrongBundle MPolyfold

noncomputable section

namespace SFT

section Points

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. The points -/

namespace BuildingData

variable {X : NodedSurface} {B : BuildingData H X} {k : ℕ} {δ : OrbitsStar H → ℝ}

/-- Three points of the first kind on a component of positive area. -/
theorem IsBuilding.exists_three_visible_off [T2Space Q] (h : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 ≤ δ o) {Z : Set Q} (hZ : Z.Finite) {F : Set X.S} (hF : F.Finite) {x : X.S}
    (hx : ¬ B.IsTrivialCyl x) (hA : 0 < B.area x) : ∃ P : Finset X.S, P.card = 3 ∧ ∀ z ∈ P, z ∈ connectedComponent x ∧ z ∉ F ∧ B.IsVisible z ∧ B.u z ∉ Z := by
  obtain ⟨U₀, hU₀, ⟨y₀, hy₀⟩, h0⟩ := h.exists_visible hk hA
  have hc : ContinuousOn B.u U₀ := fun y hy => ((h.contMDiffAt_u hk (fun h' => (h0 y hy).2.1 (punct_subset_special h')) fun h' => (h0 y hy).2.1 (Or.inr h')).continuousAt).continuousWithinAt
  obtain ⟨y, hyU, -, hyZ, -⟩ := h.exists_finite_fibre hk hδ (h0 y₀ hy₀).2.1 (h0 y₀ hy₀).2.2.1.injective (hU₀.mem_nhds hy₀) hZ
  obtain ⟨U, hU, hy, h1, h1Z⟩ : ∃ U : Set X.S, IsOpen U ∧ y ∈ U ∧ (∀ z ∈ U, z ∈ connectedComponent x ∧ z ∉ B.special ∧ IsPosAt X.j H.om B.u z ∧ B.u z ∉ B.circles ∧ B.u z ∉ B.u '' B.special) ∧ ∀ z ∈ U, B.u z ∉ Z := ⟨U₀ ∩ B.u ⁻¹' Zᶜ, hc.isOpen_inter_preimage hU₀ hZ.isClosed.isOpen_compl, ⟨hyU, hyZ⟩, fun z hz => h0 z hz.1, fun z hz => hz.2⟩
  have := X.neBot_nhdsNE y
  have h2 : (U \ F).Infinite := (infinite_of_mem_nhds y (hU.mem_nhds hy)).sdiff hF
  obtain ⟨P, hP, hc⟩ := h2.exists_subset_card_eq 3
  refine ⟨P, hc, fun z hz => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1 z (hP hz).1
  refine ⟨a1, (hP hz).2, ⟨a2, fun h3 => hx ((isTrivialCyl_congr (connectedComponent_eq a1)).2 h3), a4, a5, ?_⟩, h1Z z (hP hz).1⟩
  exact exists_transversal_two ((h.contMDiffAt_u hk (fun h => a2 (punct_subset_special h)) fun h => a2 (Or.inr h)).mdifferentiableAt one_ne_zero)
    a3.injective

/-- **Every building can be made stable by finitely many points of the two kinds**, off a given finite set. -/
theorem IsBuilding.exists_stabilizing_off [T2Space Q] (h : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {Z : Set Q} (hZ : Z.Finite) {F : Set X.S} (hF : F.Finite) :
    ∃ P : Finset X.S, (∀ z ∈ P, z ∉ F ∧ ((B.IsVisible z ∧ B.u z ∉ Z) ∨ B.IsCylPoint z)) ∧ ∀ x, ¬ X.IsUnstableFor (B.special ∪ P) x := by
  classical
  have key : ∀ x : X.S, ∃ P : Finset X.S, (∀ z ∈ P, z ∉ F ∧ ((B.IsVisible z ∧ B.u z ∉ Z) ∨ B.IsCylPoint z)) ∧ ¬ X.IsUnstableFor (B.special ∪ P) x := fun x => by
    by_cases hx : B.IsTrivialCyl x
    · obtain ⟨z, a1, a2, a3⟩ := h.exists_cylPoint hk hδ hF hx
      refine ⟨{z}, fun y hy => by rw [Finset.mem_singleton.1 hy]; exact ⟨a2, Or.inr a3⟩, not_isUnstableFor ?_⟩
      obtain ⟨-, w, -, w', -, hne, hs, -⟩ := hx
      have h1 : (B.special ∪ ({z} : Finset X.S)) ∩ connectedComponent x = {z, w, w'} := by
        rw [union_inter_distrib_right, hs, Finset.coe_singleton, inter_eq_left.2 (singleton_subset_iff.2 a1), union_comm]; rfl
      have h2 : z ∉ ({w, w'} : Set X.S) := fun h2 => a3.not_special (hs.symm.subset h2).1
      rw [h1, ncard_insert_of_notMem h2, ncard_pair hne]
      norm_num
    · by_cases hu : B.IsUnstable x
      · obtain ⟨P, hc, hP⟩ := h.exists_three_visible_off hk (fun o => (hδ o).le) hZ hF hx (h.stable x hx hu)
        refine ⟨P, fun z hz => ⟨(hP z hz).2.1, Or.inl (hP z hz).2.2⟩, not_isUnstableFor ?_⟩
        have h1 : (P : Set X.S) ⊆ (B.special ∪ P) ∩ connectedComponent x := fun z hz => ⟨Or.inr hz, (hP z hz).1⟩
        have h2 := ncard_le_ncard h1 ((h.finite_special.union P.finite_toSet).subset inter_subset_left)
        rw [ncard_coe_finset, hc] at h2
        omega
      · refine ⟨∅, by simp, ?_⟩
        rw [Finset.coe_empty, union_empty]; exact hu
  choose P hP hP' using key
  have : Finite (ConnectedComponents X.S) := finite_of_compact_of_discrete
  let _ := Fintype.ofFinite (ConnectedComponents X.S)
  choose r hr using (ConnectedComponents.surjective_coe : Surjective ((↑) : X.S → ConnectedComponents X.S))
  refine ⟨Finset.univ.biUnion fun c => P (r c), fun z hz => ?_, fun x hx => hP' (r x) ?_⟩
  · obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.1 hz
    exact hP _ z hc
  · refine ((isUnstableFor_congr (ConnectedComponents.coe_eq_coe.1 (hr x))).2 hx).anti (union_subset_union_right _ ?_)
      (h.finite_special.union (Finset.finite_toSet _))
    exact Finset.coe_subset.2 (Finset.subset_biUnion_of_mem (fun c => P (r c)) (Finset.mem_univ (x : ConnectedComponents X.S)))

end BuildingData

/-! ## 2. The constraints -/

variable {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

/-- **Constraints of the two kinds which make the domain of a building stable**, for every proper embedding of `Q` and every invariant anchor set. -/
theorem exists_stabilizing_constraints_off [T2Space Q] (hB : B.IsBuilding 3 (δ.δ 0).δ) {Z : Set Q} (hZ : Z.Finite) (L : BaseLoops B N) (hφ : IsProperEmbedding E L.emb) {ℛ : RN N → RN N}
    {O₁ : Set (RN N)} (hℛ : ContDiff ℝ ∞ ℛ) (hO₁ : IsOpen O₁) (hφO : range L.emb ⊆ O₁) (hfix : ∀ x, ℛ (L.emb x) = L.emb x)
    (hret : ∀ y ∈ O₁, ℛ y ∈ range L.emb) (A : Anchors B)
    (hA : ∀ (f : Building.Iso (bld hB) (bld hB)) i, f.φ.φ '' (A.Υ i : Set (NodedSurface.sigma Y).S) = A.Υ i) :
    ∃ (𝔅 : BuildingDisks B) (K : Constraints (E := E) 𝔅 A L.emb ℛ) (v₀ : (ZSp δ hB N) 0), IsCenter 𝔅 L v₀ ∧
      (∀ x, ¬ (NodedSurface.sigma Y).IsUnstableFor (B.special ∪ K.pts) x) ∧
      (∀ z ∈ K.pts, z ∉ B.special ∧ (∀ i, z ∉ A.Υ i) ∧ ConstraintAt A hB (K.type z) z ∧
        ((K.type z).lev = none → (B.u z ∉ B.circles ∧ B.u z ∉ B.u '' B.special) ∧ B.u z ∉ Z)) ∧
      (∀ i, ∀ y ∈ A.Υ i, ∀ x ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, y ∈ (𝔅.chart x).symm '' closedBall 0 1 → y = x) ∧
      (∀ f : Building.Iso (bld hB) (bld hB), K.IsInv f.φ) ∧ v₀ ∈ K.dom L hB ∧ K.kap L hB v₀ = v₀ := by
  classical
  obtain ⟨P, hP, hst⟩ := hB.exists_stabilizing_off le_rfl (δ.δ 0).pos hZ (F := ⋃ i, (A.Υ i : Set (NodedSurface.sigma Y).S))
    (finite_iUnion fun i => (A.Υ i).finite_toSet)
  have hPA : ∀ z ∈ P, ∀ i, z ∉ A.Υ i := fun z hz i h => (hP z hz).1 (mem_iUnion.2 ⟨i, h⟩)
  have hPs : ∀ z ∈ P, z ∉ B.special := fun z hz => (hP z hz).2.elim (fun h => h.1.not_special) fun h => h.not_special
  obtain ⟨x₀, -⟩ := hB.nontrivial 0 (Nat.zero_le _)
  have hne : Nonempty (ConstraintType (E := E) L.emb ℛ) := nonempty_constraintType H (B.u x₀) hφ hℛ hO₁ hφO hfix hret
  obtain ⟨type, ht1, ht2⟩ := exists_invariant_types hB A (φ := L.emb) (ℛ := ℛ)
  have hD : ∀ z ∈ P, ∃ D : ConstraintType (E := E) L.emb ℛ, ConstraintAt A hB D z := fun z hz => by
    rcases (hP z hz).2 with h | h
    · obtain ⟨T, hT, hb⟩ := h.1.transversal
      obtain ⟨C⟩ := exists_sliceChart hφ hℛ hO₁ hφO hfix hret T
      exact ⟨.ofFirst T C, hT, fun _ => ⟨h.1.not_cyl, hb⟩, fun r hr => absurd hr (by simp [ConstraintType.ofFirst])⟩
    · obtain ⟨T, hT, hb⟩ := h.transversal
      obtain ⟨C⟩ := exists_sliceChart hφ hℛ hO₁ hφO hfix hret T
      exact ⟨.ofSecond T C (B.a z - anchorMean A (flo hB z) (flo hB z).2), hT, fun hl => absurd hl (by simp [ConstraintType.ofSecond]),
        fun r hr => ⟨h.cyl, Option.some.inj hr, hb⟩⟩
  obtain ⟨𝔅, K, v₀, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := exists_constraints_of_points hB L A hA P (fun z hz => ⟨hPs z hz, hPA z hz⟩) type ht1
    fun z hz => ht2 z (fun h => hPs z hz (BuildingData.punct_subset_special h)) (hD z hz)
  refine ⟨𝔅, K, v₀, k1, fun x hx => hst x (hx.anti (union_subset_union_right _ (Finset.coe_subset.2 k2))
    (hB.finite_special.union (Finset.finite_toSet _))), fun z hz => ?_, k9, k5, k6, k7⟩
  obtain ⟨f, w, hw, rfl⟩ := k8 z hz
  refine ⟨(k4 _ hz).1, fun i hi => ?_, (k4 _ hz).2, fun hl => ?_⟩
  · obtain ⟨w', hw', he⟩ := (hA f i).symm.subset hi
    exact hPA w hw i (f.φ.injective he ▸ hw')
  · have hnc : ¬ B.IsTrivialCyl w := fun h => ((k4 _ hz).2.first hl).1 ((f.isTrivialCyl le_rfl (δ.δ 0).pos (δ.δ 0).lt w).2 h)
    have hv := (hP w hw).2.resolve_right fun h => hnc h.cyl
    have hu : B.u (f.φ.φ w) = B.u w := f.comm_u w fun h => hPs w hw (BuildingData.punct_subset_special h)
    rw [hu]
    exact ⟨⟨hv.1.off_circles, hv.1.off_values⟩, hv.2⟩

end Points

/-! ## 3. The charts -/

section Charts

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q]

/-- **Natural families for every building over a closed manifold** with prescribed parametrizations `ℓ` of the orbits and with prescribed anchor sets on the floors `i ∈ T`, with base parametrizations, constraints and a centre; the discs lie in prescribed neighbourhoods `U z`. -/
theorem Building.exists_nat_family_anchors_off [CompactSpace Q] (ℓ : ∀ P : orbits H, P.1.reps) (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) {Z : Set Q} (hZ : Z.Finite) (T : Set ℕ) (Υ : ℕ → Finset α.dom.S)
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
        ((K.type z).lev = none → ((α.data.pull e).u z ∉ (α.data.pull e).circles ∧ (α.data.pull e).u z ∉ (α.data.pull e).u '' (α.data.pull e).special) ∧ (α.data.pull e).u z ∉ Z)) ∧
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
  obtain ⟨𝔅₀, K₀, v, -, k0, h6, -, h8, -, -⟩ := SFT.exists_stabilizing_constraints_off hB hZ L hφ r1 r2 r3 r4 r5 A h3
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
theorem Building.exists_nat_chartData_anchors_off [CompactSpace Q] (ℓ : ∀ P : orbits H, P.1.reps) (δ : WeightSequence J) (V' : ∀ {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (_ : B.IsBuilding 3 (δ.δ 0).δ), (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S)
    (hV' : ∀ {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (hB : B.IsBuilding 3 (δ.δ 0).δ) z, V' hB z ∈ 𝓝 z) (α : Building H 3 (δ.δ 0).δ) {Z : Set Q} (hZ : Z.Finite) (T : Set ℕ) (Υ : ℕ → Finset α.dom.S)
    (hne : ∀ i ∈ T, i ≤ α.data.top → (Υ i).Nonempty) (hΥ : ∀ i ∈ T, ∀ x ∈ Υ i, α.data.floor x = i ∧ ¬ α.data.IsTrivialCyl x ∧ x ∉ α.data.special)
    (hinv : ∀ i ∈ T, ∀ f : Building.Iso α α, f.φ.φ '' (Υ i : Set α.dom.S) = Υ i) {β : ℝ → ℝ} (hβ : Neck.IsCutoff β) :
    ∃ X : ChartData δ, X.β = β ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top ∧ (∃ ρ, X.𝓕.IsNat ρ) ∧ (∀ z ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts, (X.𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ V' X.hB z) ∧ (∀ z P, X.B.orbit z = some P → X.L.γ z = (ℓ P).1.1) ∧
      (∀ Φ : Building.Iso (bld X.hB) α, ∀ i : Fin (X.B.top + 1), (i : ℕ) ∈ T → Φ.φ.φ '' (X.A.Υ i : Set (NodedSurface.sigma X.Y).S) = Υ i) ∧
      (∀ Φ : Building.Iso (bld X.hB) α, ∀ z ∈ X.P, α.data.IsUnstable (Φ.φ.φ z)) ∧ ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ∉ Z := by
  obtain ⟨I, hI, Y, e, hB, hall⟩ := α.exists_nat_family_anchors_off ℓ δ hZ T Υ hne hΥ hinv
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
      fun Φ z hz => (isUnstable_iso Φ z).2 (hun z hz), fun z hz h => ((h5 z hz).2.2.2 h).2⟩
  · have h8 := h5 z (h1 ▸ hz)
    exact ⟨h8.1, h8.2.1, h8.2.2.1, fun h => (h8.2.2.2 h).1⟩
  · obtain ⟨b1, b2⟩ := (u1 hp).2 hr
    exact key p _ _ (funext fun c => (optO_eq _ (b1 c)).symm) (b2 ht)

/-- **Data for a chart with a natural family of domains**, near whose centre the areas of the parts are constant, with prescribed parametrizations of the orbits and prescribed anchor sets on the floors `i ∈ T`. -/
theorem Building.exists_nat_chartData_area_anchors_off [CompactSpace Q] (ℓ : ∀ P : orbits H, P.1.reps) (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) {Z : Set Q} (hZ : Z.Finite) (T : Set ℕ) (Υ : ℕ → Finset α.dom.S)
    (hne : ∀ i ∈ T, i ≤ α.data.top → (Υ i).Nonempty) (hΥ : ∀ i ∈ T, ∀ x ∈ Υ i, α.data.floor x = i ∧ ¬ α.data.IsTrivialCyl x ∧ x ∉ α.data.special)
    (hinv : ∀ i ∈ T, ∀ f : Building.Iso α α, f.φ.φ '' (Υ i : Set α.dom.S) = Υ i) {β : ℝ → ℝ} (hβ : Neck.IsCutoff β) :
    ∃ X : ChartData δ, X.β = β ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top ∧ (∃ ρ, X.𝓕.IsNat ρ) ∧ X.AreaNear ∧ (∀ z P, X.B.orbit z = some P → X.L.γ z = (ℓ P).1.1) ∧
      (∀ Φ : Building.Iso (bld X.hB) α, ∀ i : Fin (X.B.top + 1), (i : ℕ) ∈ T → Φ.φ.φ '' (X.A.Υ i : Set (NodedSurface.sigma X.Y).S) = Υ i) ∧
      (∀ Φ : Building.Iso (bld X.hB) α, ∀ z ∈ X.P, α.data.IsUnstable (Φ.φ.φ z)) ∧ ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ∉ Z := by
  have area : ∀ {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (hB : B.IsBuilding 3 (δ.δ 0).δ), _ := fun {I} _ {Y B} hB => exists_integral_model (H := H) (I := I) (Y := Y) (B := B) hB
  obtain ⟨X, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := Building.exists_nat_chartData_anchors_off ℓ δ (fun hB z => (area hB).choose z) (fun hB z => (area hB).choose_spec.1 z) α hZ T Υ hne hΥ hinv hβ
  refine ⟨X, h1, h2, h3, h4, ?_, h6, h7, h8, h9⟩
  refine ((area X.hB).choose_spec.2 X.𝓕 h5 X.L X.R X.hβ X.h₀).mono fun p hp hpO => ?_
  exact hp (ChartData.r_nonneg hpO) (ChartData.mem_O_iff.1 hpO).1.2.2.2.1

section Object

variable {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  (a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃))

/-- **A chart centred at a given object with prescribed anchor sets** (compare `exists_triv_loops_at`): the object `y` represents the building `α`, and `Υ i` are the prescribed anchor sets of `α` on the floors `i ∈ F`. The anchor sets are read at the building at the centre and at the building which the chart assigns to `y`. The additional points of the chart lie only on unstable components of `α`. -/
theorem exists_triv_anchors_at_off (ℓ : ∀ P : orbits H, P.1.reps) (y : a.S.A.Obj) {α : Building H 3 (δ.δ 0).δ} (hy : Rep a y α) {Z : Set Q} (hZ : Z.Finite) (F : Set ℕ) (Υ : ℕ → Finset α.dom.S)
    (hne : ∀ i ∈ F, i ≤ α.data.top → (Υ i).Nonempty) (hΥ : ∀ i ∈ F, ∀ x ∈ Υ i, α.data.floor x = i ∧ ¬ α.data.IsTrivialCyl x ∧ x ∉ α.data.special)
    (hinv : ∀ i ∈ F, ∀ f : Building.Iso α α, f.φ.φ '' (Υ i : Set α.dom.S) = Υ i) :
    ∃ T : ChartTriv a y, T.ψ y = T.i.X.centerPt ∧ (∃ ρ, T.i.X.𝓕.IsNat ρ) ∧ T.i.X.AreaNear ∧ (∀ z P, T.i.X.B.orbit z = some P → T.i.X.L.γ z = (ℓ P).1.1) ∧ T.i.X.B.top = α.data.top ∧
      (∀ Φ : Building.Iso (bld T.i.X.hB) α, ∀ i : Fin (T.i.X.B.top + 1), (i : ℕ) ∈ F → Φ.φ.φ '' (T.i.X.A.Υ i : Set (NodedSurface.sigma T.i.X.Y).S) = Υ i) ∧
      (∀ Φ : Building.Iso (T.i.X.glued (T.ψ y).down.1 (T.ψ y).down.2) α, ∀ i : Fin (T.i.X.B.top + 1), (i : ℕ) ∈ F → Φ.φ.φ '' (ChartData.pr (T.ψ y).down.1 '' (T.i.X.A.Υ i : Set (NodedSurface.sigma T.i.X.Y).S)) = Υ i) ∧
      (∀ Φ : Building.Iso (bld T.i.X.hB) α, ∀ z ∈ T.i.X.P, α.data.IsUnstable (Φ.φ.φ z)) ∧ ∀ z ∈ T.i.X.P, (T.i.X.K.type z).lev = none → T.i.X.B.u z ∉ Z := by
  obtain ⟨X₀, -, ⟨e⟩, ht, hN, hA, hL, hΦ, hU, hZv⟩ := Building.exists_nat_chartData_area_anchors_off ℓ δ α hZ F Υ hne hΥ hinv Neck.isCutoff_stdCutoff
  obtain ⟨W, hW, h1⟩ := (h𝒞.and holdsForSmall_crData) X₀
  obtain ⟨U, a1, a2, a3, a4, h2, -, hX⟩ := X₀.exists_isFull hW
  obtain ⟨h3, ⟨D⟩⟩ := h1 U a1 a2 a3 a4 h2
  let i : CRChart δ 𝒞 := ⟨X₀.withU U a1 a2 a3 a4, hX, h3, D⟩
  have hi : (∃ ρ, i.X.𝓕.IsNat ρ) ∧ i.X.AreaNear ∧ (∀ z P, i.X.B.orbit z = some P → i.X.L.γ z = (ℓ P).1.1) ∧ i.X.B.top = α.data.top ∧
      (∀ Φ : Building.Iso (bld i.X.hB) α, ∀ j : Fin (i.X.B.top + 1), (j : ℕ) ∈ F → Φ.φ.φ '' (i.X.A.Υ j : Set (NodedSurface.sigma i.X.Y).S) = Υ j) ∧
      (∀ Φ : Building.Iso (bld i.X.hB) α, ∀ z ∈ i.X.P, α.data.IsUnstable (Φ.φ.φ z)) ∧ ∀ z ∈ i.X.P, (i.X.K.type z).lev = none → i.X.B.u z ∉ Z :=
    ⟨hN, hA.withU a1 a2 a3 a4, hL, ht, hΦ, hU, hZv⟩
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

/-- **A chart centred at a given object** `y` which represents a building `α` with a marked sphere: the anchor set on the floor of the sphere consists of the centres of the sphere of the building which the chart assigns to `y`, and corresponds to the centres of the sphere of `α` under every isomorphism. The parametrizations `ℓ` of the orbits are prescribed, and no additional point of the chart lies on the sphere. -/
theorem exists_triv_sphere_at_off (ℓ : ∀ P : orbits H, P.1.reps) (y : a.S.A.Obj) {α : Building H 3 (δ.δ 0).δ} (hy : Rep a y α) (h : α.IsMarked) {Z : Set Q} (hZ : Z.Finite) :
    ∃ T : ChartTriv a y, T.ψ y = T.i.X.centerPt ∧ (∃ ρ, T.i.X.𝓕.IsNat ρ) ∧ T.i.X.AreaNear ∧ (∀ z P, T.i.X.B.orbit z = some P → T.i.X.L.γ z = (ℓ P).1.1) ∧ ∃ i : Fin (T.i.X.B.top + 1),
      (∀ x ∈ α.sphereSet, α.data.floor x = i) ∧
      (∀ Φ : Building.Iso (bld T.i.X.hB) α, Φ.φ.φ '' (T.i.X.A.Υ i : Set (NodedSurface.sigma T.i.X.Y).S) = α.sphereCentres h) ∧
      (∀ Φ : Building.Iso (T.i.X.glued (T.ψ y).down.1 (T.ψ y).down.2) α, Φ.φ.φ '' (ChartData.pr (T.ψ y).down.1 '' (T.i.X.A.Υ i : Set (NodedSurface.sigma T.i.X.Y).S)) = α.sphereCentres h) ∧
      (∃ h' : (T.i.X.glued (T.ψ y).down.1 (T.ψ y).down.2).IsMarked,
        ((T.i.X.glued (T.ψ y).down.1 (T.ψ y).down.2).sphereCentres h' : Set (T.i.X.glued (T.ψ y).down.1 (T.ψ y).down.2).dom.S) = ChartData.pr (T.ψ y).down.1 '' (T.i.X.A.Υ i : Set (NodedSurface.sigma T.i.X.Y).S)) ∧
      (∀ Φ : Building.Iso (bld T.i.X.hB) α, Disjoint (Φ.φ.φ '' T.i.X.P) α.sphereSet) ∧ ∀ z ∈ T.i.X.P, (T.i.X.K.type z).lev = none → T.i.X.B.u z ∉ Z := by
  obtain ⟨x, hx⟩ := h.nonempty_mark
  have hx' := mark_subset_sphereSet hx
  obtain ⟨T, h1, h2, h3, h4, h5, h6, h7, h9, h10⟩ := exists_triv_anchors_at_off a ℓ y hy hZ {α.data.floor x} (fun _ => α.sphereCentres h) (fun _ _ _ => sphereCentres_nonempty h)
    (fun i hi z hz => by rw [mem_singleton_iff.1 hi]; exact h.centres_spec hx' z hz) fun _ _ f => sphereCentres_iso h h f
  have hlt : α.data.floor x < T.i.X.B.top + 1 := by rw [h5]; exact Nat.lt_succ_of_le (α.isBuilding.floor_le x)
  obtain ⟨Φ⟩ : Nonempty (Building.Iso (T.i.X.glued (T.ψ y).down.1 (T.ψ y).down.2) α) := (Rep.π_eq_iff (T.rep T.mem) hy).1 rfl
  have h8 := fun Φ => h7 Φ ⟨_, hlt⟩ rfl
  have h' : (T.i.X.glued (T.ψ y).down.1 (T.ψ y).down.2).IsMarked := h.iso Φ.symm le_rfl (δ.δ 0).pos (δ.δ 0).lt
  exact ⟨T, h1, h2, h3, h4, ⟨_, hlt⟩, fun z hz => h.floor_const hz hx', fun Φ => h6 Φ ⟨_, hlt⟩ rfl, h8, ⟨h', Φ.φ.injective.image_injective ((sphereCentres_iso h' h Φ).trans (h8 Φ).symm)⟩,
    fun Φ => disjoint_left.2 (forall_mem_image.2 fun z hz => h.notMem_sphereSet (h9 Φ z hz)), h10⟩

end Object

end Charts

end SFT
