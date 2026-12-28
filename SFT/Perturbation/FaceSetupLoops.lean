import SFT.Perturbation.ProductPositionFaceExists
import SFT.Orientation.LoopChart

/-!
# Compatible charts at a building and at its pieces, with prescribed parametrizations of the orbits

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 9.2 and 14, §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The charts of `ProductPositionFaceExists` contain a parametrization of every periodic orbit which occurs, and the construction leaves it free. For the comparison with asymptotic markers it begins at a given point of the orbit. The constructions are those of `ProductPositionAdapted`, `ProductPositionTrivAt` and `ProductPositionFaceExists`, with these parametrizations.

* `PieceSystem.exists_adapted_loops`, `PieceSystem.exists_parts_area_loops`: the data at a building and at its pieces, with prescribed parametrizations;
* **`exists_faceSetup_loops`**: a `FaceSetup` whose parametrizations begin at given points exists at every smooth object, for partitions of the floors which are invariant under the automorphisms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

section Adapted

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

namespace PieceSystem

variable [T2Space Q] {δ : WeightSequence J} {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {𝒥 : Type} (𝔓 : PieceSystem hB 𝒥)

/-- **Adapted data exist** with a prescribed parametrization `ℓ P` of every periodic orbit `P`, with a natural family and small discs. -/
theorem exists_adapted_loops [CompactSpace Q] [Finite 𝒥] (ℓ : ∀ P : orbits H, P.1.reps) {U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S} (hU : ∀ z, U z ∈ 𝓝 z) :
    ∃ (N : ℕ) (L : BaseLoops B N) (R : TargetProj L) (D : PreChart δ B hB L R) (ρ : ℝ), (∀ z P, B.orbit z = some P → L.γ z = (ℓ P).1.1) ∧ D.𝓕.IsNat ρ ∧ (∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (D.𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ U z) ∧
      ∀ b, D.IsAdapted (𝔓.hC b) (𝔓.e b) (𝔓.i b) := by
  classical
  obtain ⟨N, L, hL, hℓ⟩ := exists_baseLoops_prescribed ℓ hB
  obtain ⟨R⟩ := nonempty_targetProj L
  have hφ : IsProperEmbedding E L.emb := IsProperEmbedding.of_compactSpace L.smooth L.embedding.injective L.immersion
  -- anchors
  have h1 : ∀ b, ∃ y, y ∉ (𝔓.C b).special := fun b => by
    obtain ⟨y₀, -⟩ := (𝔓.hC b).nontrivial 0 (Nat.zero_le _)
    have := (NodedSurface.sigma (𝔓.Y' b)).neBot_nhdsNE y₀
    exact ((infinite_of_mem_nhds y₀ univ_mem).sdiff (𝔓.hC b).finite_special).nonempty.imp fun y hy => hy.2
  choose y₀ hy₀ using h1
  have hf : ∀ i : Fin (B.top + 1), {x | B.floor x = i ∧ ∃ b, 𝔓.Rel (𝔓.e b (y₀ b)) x}.Finite := fun i =>
    (finite_iUnion fun b => 𝔓.finite_rel (𝔓.e b (y₀ b))).subset fun x hx => mem_iUnion.2 hx.2
  have hAs : ∀ {x b}, 𝔓.Rel (𝔓.e b (y₀ b)) x → ¬ B.IsTrivialCyl x ∧ x ∉ B.special := fun {x b} h =>
    ⟨fun h2 => (𝔓.not_cyl b (y₀ b)).2 ((𝔓.isTrivialCyl_iff h).1 h2), fun h2 => hy₀ b (((𝔓.hR b).special _).1 ((𝔓.special_iff h).1 h2))⟩
  let A : Anchors B :=
    { Υ := fun i => (hf i).toFinset
      nonempty := fun i => by
        obtain ⟨x, hx, hnt⟩ := hB.nontrivial i (Nat.lt_succ_iff.1 i.2)
        obtain ⟨b, y, rfl⟩ := 𝔓.cover x hnt
        exact ⟨𝔓.e b (y₀ b), (hf i).mem_toFinset.2 ⟨(𝔓.floor b _).trans ((𝔓.floor b y).symm.trans hx), b, 𝔓.rel_refl _⟩⟩
      floor := fun i x hx => ((hf i).mem_toFinset.1 hx).1
      off := fun i x hx h => (hAs ((hf i).mem_toFinset.1 hx).2.choose_spec).2 (BuildingData.punct_subset_special h) }
  have hAm : ∀ i x, x ∈ A.Υ i ↔ B.floor x = i ∧ ∃ b, 𝔓.Rel (𝔓.e b (y₀ b)) x := fun i x => (hf i).mem_toFinset
  have hA2 : ∀ i, ∀ x ∈ A.Υ i, ¬ B.IsTrivialCyl x ∧ x ∉ B.special := fun i x hx => hAs ((hAm i x).1 hx).2.choose_spec
  have hAr : ∀ {x y}, 𝔓.Rel x y → (∃ i, x ∈ A.Υ i) → ∃ i, y ∈ A.Υ i := fun {x y} h ⟨i, hi⟩ => by
    obtain ⟨-, b, hb⟩ := (hAm i x).1 hi
    exact ⟨⟨B.floor y, Nat.lt_succ_of_le (hB.floor_le y)⟩, (hAm _ _).2 ⟨rfl, b, 𝔓.rel_trans hb h⟩⟩
  -- points
  obtain ⟨P₀, hP₀, hst⟩ := hB.exists_stabilizing le_rfl (δ.δ 0).pos (F := ⋃ i, (A.Υ i : Set (NodedSurface.sigma Y).S)) (finite_iUnion fun i => (A.Υ i).finite_toSet)
  have hs₀ : ∀ z ∈ P₀, z ∉ B.special := fun z hz => (hP₀ z hz).2.elim (fun h => h.not_special) fun h => h.not_special
  have hPf : {x | ∃ z ∈ P₀, 𝔓.Rel z x}.Finite := (P₀.finite_toSet.biUnion fun z _ => 𝔓.finite_rel z).subset fun x ⟨z, hz, h⟩ => mem_iUnion₂.2 ⟨z, hz, h⟩
  let P : Finset (NodedSurface.sigma Y).S := hPf.toFinset
  have hPm : ∀ x, x ∈ P ↔ ∃ z ∈ P₀, 𝔓.Rel z x := fun x => hPf.mem_toFinset
  have hPr : ∀ {x y}, 𝔓.Rel x y → x ∈ P → y ∈ P := fun {x y} h hx => by
    obtain ⟨z, hz, h2⟩ := (hPm x).1 hx
    exact (hPm y).2 ⟨z, hz, 𝔓.rel_trans h2 h⟩
  have hsub : (P₀ : Set (NodedSurface.sigma Y).S) ⊆ P := fun z hz => (hPm z).2 ⟨z, hz, 𝔓.rel_refl z⟩
  have hPs : ∀ z ∈ P, z ∉ B.special := fun z hz h => by
    obtain ⟨w, hw, h2⟩ := (hPm z).1 hz
    exact hs₀ w hw ((𝔓.special_iff h2).1 h)
  have hPA : ∀ z ∈ P, ∀ i, z ∉ A.Υ i := fun z hz i h => by
    obtain ⟨w, hw, h2⟩ := (hPm z).1 hz
    exact (hP₀ w hw).1 (mem_iUnion.2 (hAr (𝔓.rel_symm h2) ⟨i, h⟩))
  -- types
  obtain ⟨x₀, -⟩ := hB.nontrivial 0 (Nat.zero_le _)
  have hne : Nonempty (ConstraintType (E := E) L.emb R.toFun) := nonempty_constraintType H (B.u x₀) hφ R.smooth R.isOpen_nhd R.range_subset R.apply_emb R.mem_range
  obtain ⟨type, ht1, ht2⟩ := 𝔓.exists_types A (φ := L.emb) (ℛ := R.toFun)
  have hD : ∀ z ∈ P₀, ∃ D : ConstraintType (E := E) L.emb R.toFun, ConstraintAt A hB D z := fun z hz => by
    rcases (hP₀ z hz).2 with h | h
    · obtain ⟨T, hT, hb⟩ := h.transversal
      obtain ⟨C⟩ := exists_sliceChart hφ R.smooth R.isOpen_nhd R.range_subset R.apply_emb R.mem_range T
      exact ⟨.ofFirst T C, hT, fun _ => ⟨h.not_cyl, hb⟩, fun r hr => absurd hr (by simp [ConstraintType.ofFirst])⟩
    · obtain ⟨T, hT, hb⟩ := h.transversal
      obtain ⟨C⟩ := exists_sliceChart hφ R.smooth R.isOpen_nhd R.range_subset R.apply_emb R.mem_range T
      exact ⟨.ofSecond T C (B.a z - anchorMean A (flo hB z) (flo hB z).2), hT, fun hl => absurd hl (by simp [ConstraintType.ofSecond]),
        fun r hr => ⟨h.cyl, Option.some.inj hr, hb⟩⟩
  have hat : ∀ z ∈ P, ConstraintAt A hB (type z) z := fun z hz => by
    obtain ⟨w, hw, h2⟩ := (hPm z).1 hz
    rw [ht1 w z h2]
    exact 𝔓.constraintAt h2 (fun h => hs₀ w hw (BuildingData.punct_subset_special h)) (ht2 w (hs₀ w hw) (hD w hw))
  -- the family
  have hst' : ∀ x, ¬ (NodedSurface.sigma Y).IsUnstableFor (B.special ∪ (P : Set (NodedSurface.sigma Y).S)) x := fun x hx =>
    hst x (hx.anti (union_subset_union_right _ hsub) (hB.finite_special.union P.finite_toSet))
  have h5 := hasStableComponents_sigma (subset_union_right.trans subset_union_left) hst'
  obtain ⟨𝓕, ρ, hsp, hsm⟩ := exists_nat_buildingFamily hB P.finite_toSet (disjoint_left.2 fun z hz => hPs z hz) h5 (F := ⋃ i, (A.Υ i : Set (NodedSurface.sigma Y).S)) (finite_iUnion fun i => (A.Υ i).finite_toSet) hU
  obtain ⟨v₀, hv₀⟩ := exists_center 𝓕.𝔅 L hB
  have hinv : ∀ (f : Building.Iso (bld hB) (bld hB)) (S : Set (NodedSurface.sigma Y).S), S.Finite → (∀ y ∈ S, f.φ.φ y ∈ S) → f.φ.φ '' S = S := fun f S hS h =>
    Set.eq_of_subset_of_ncard_le (image_subset_iff.2 h) (ncard_image_of_injective _ f.φ.φ.injective).ge hS
  have hAi : ∀ (f : Building.Iso (bld hB) (bld hB)) i, f.φ.φ '' (A.Υ i : Set (NodedSurface.sigma Y).S) = A.Υ i := fun f i => hinv f _ (A.Υ i).finite_toSet fun y hy => by
    obtain ⟨h2, b, h3⟩ := (hAm i y).1 hy
    exact (hAm i _).2 ⟨(f.floor y).trans h2, b, 𝔓.rel_trans h3 (.inl ⟨f, rfl⟩)⟩
  obtain ⟨K, k1, k2, -, k4, k5, k6⟩ := exists_constraints hB 𝓕.𝔅 L A hAi P (fun f z hz => hPr (.inl ⟨f, rfl⟩) hz)
    (fun z hz x hx => 𝓕.notMem_disc hx (Or.inr hz) (hPs z hz)) hPA type (fun f z _ => ht1 _ _ (.inl ⟨f, rfl⟩)) hat (U := fun _ => univ) (fun _ _ => univ_mem) hv₀
  have hPi : ∀ f : Building.Iso (bld hB) (bld hB), f.φ.φ '' (P : Set (NodedSurface.sigma Y).S) = P := fun f => hinv f _ P.finite_toSet fun y hy => hPr (.inl ⟨f, rfl⟩) hy
  have hKP : (K.pts : Set (NodedSurface.sigma Y).S) = P := by rw [k1]
  refine ⟨N, L, R, {
      A := A, P := P, 𝓕 := 𝓕, K := K, v₀ := v₀, h₀ := hv₀, split := hsp.split, pts_eq := hKP, hP := hPi, hL := hL, anchor_spec := hA2, stable := h5,
      con := fun z hz => ?_, hK := k4, center_dom := k5, center_kap := k6 }, ρ, hℓ, hsp, hsm, fun b => ⟨𝔓.top b, 𝔓.floor b, 𝔓.not_cyl b, 𝔓.pair b, ⟨y₀ b, ?_⟩, fun f y hy => ?_, fun f y hy => ?_, fun f y hy => ?_⟩⟩
  · rw [k1] at hz
    refine ⟨hPs z hz, hPA z hz, by rw [k2]; exact hat z hz, fun hl => ?_⟩
    rw [k2] at hl
    obtain ⟨w, hw, h2⟩ := (hPm z).1 hz
    have hnc : ¬ B.IsTrivialCyl w := fun h => ((hat z hz).first hl).1 ((𝔓.isTrivialCyl_iff h2).2 h)
    have hv := (hP₀ w hw).2.resolve_right fun h => hnc h.cyl
    exact 𝔓.isVisible h2 (hs₀ w hw) ⟨hv.off_circles, hv.off_values⟩
  · exact (hAm _ _).2 ⟨𝔓.floor b _, b, 𝔓.rel_refl _⟩
  · obtain ⟨-, b', h3⟩ := (hAm _ _).1 hy
    exact (hAm _ _).2 ⟨𝔓.floor b _, b', 𝔓.rel_trans h3 (.inr ⟨b, b, f, y, rfl, rfl⟩)⟩
  · exact hPr (.inr ⟨b, b, f, y, rfl, rfl⟩) hy
  · change K.type _ = K.type _
    rw [k2]; exact ht1 _ _ (.inr ⟨b, b, f, y, rfl, rfl⟩)

end PieceSystem

end Adapted

section Setup

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold
open GWMemoir.Neck

open Polyfold.SBLocalization ChartData EndSystem.EndBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- **Compatible charts at a building and at all its pieces**, with constant areas of the parts near the centre and a prescribed parametrization `ℓ P` of every periodic orbit `P`. -/
theorem PieceSystem.exists_parts_area_loops [CompactSpace Q] (ℓ : ∀ P : orbits H, P.1.reps) {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {𝒥 : Type} [Finite 𝒥] (𝔓 : PieceSystem hB 𝒥)
    {β : ℝ → ℝ} (hβ : IsCutoff β) : ∃ (N : ℕ) (L : BaseLoops B N) (R : TargetProj L) (D : PreChart δ B hB L R) (ρ : ℝ) (𝔮 : ∀ b, D.Part (𝔓.hC b) (𝔓.e b)),
      (∀ z P, B.orbit z = some P → L.γ z = (ℓ P).1.1) ∧ D.𝓕.IsNat ρ ∧ Nonempty (D.Dom hβ) ∧ (∀ S : D.Dom hβ, (D.chart S).AreaNear) ∧ ∀ b, Nonempty ((𝔮 b).D'.Dom hβ) := by
  obtain ⟨V₀, hV₀, h1⟩ := PreChart.exists_dom hB
  obtain ⟨V₁, hV₁, ha⟩ := exists_areas_near hB
  choose V' hV' h1' using fun b => PreChart.exists_dom (𝔓.hC b)
  let U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S := fun z => (V₀ z ∩ V₁ z) ∩ {x | ∀ b y, 𝔓.e b y = z → x ∈ 𝔓.e b '' V' b y}
  have hU : ∀ z, U z ∈ 𝓝 z := fun z => by
    refine inter_mem (inter_mem (hV₀ z) (hV₁ z)) (eventually_all.2 fun b => ?_)
    by_cases h : ∃ y, 𝔓.e b y = z
    · obtain ⟨y, rfl⟩ := h
      filter_upwards [(𝔓.hR b).emb.emb.isOpenMap.image_mem_nhds (hV' b y)] with x hx y' hy'
      rw [(𝔓.hR b).emb.injective hy']
      exact hx
    · exact Eventually.of_forall fun x y hy => absurd ⟨y, hy⟩ h
  obtain ⟨N, L, R, D, ρ, hℓ, h2, h3, h4⟩ := 𝔓.exists_adapted_loops ℓ hU
  choose D' hD' using fun b => D.exists_restr h2 (𝔓.hR b) (𝔓.agree b) (h4 b) D.hL
  refine ⟨N, L, R, D, ρ, fun b => ⟨𝔓.hR b, 𝔓.i b, 𝔓.agree b, 𝔓.part b, 𝔓.top b, fun y => (𝔓.not_cyl b y).2, D' b, hD' b, (hD' b).par.choose, (hD' b).par.choose_spec.choose, (hD' b).par.choose_spec.choose_spec.choose, (hD' b).par.choose_spec.choose_spec.choose_spec⟩, hℓ, h2,
    h1 D (fun z hz => (h3 z hz).trans fun x hx => hx.1.1) hβ, fun S => ?_, fun b => h1' b (D' b) (fun y hy => ?_) hβ⟩
  · refine (ha D.𝓕 (fun z hz => (h3 z hz).trans fun x hx => hx.1.2) L hβ D.h₀).mono fun p hp hpO => ?_
    exact hp (ChartData.isMember (X := D.chart S) hpO)
  · rintro _ ⟨w, hw, rfl⟩
    have h5 := (hD' b).disc y hy w hw
    obtain ⟨x, hx, h6⟩ := (h3 _ ((𝔓.hR b).mem_ends (𝔓.hC b) hy) ⟨w, hw, rfl⟩).2 b y rfl
    exact (𝔓.hR b).emb.injective (h6.trans h5.symm) ▸ hx

variable {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

/-- **There are compatible charts and trivializations at every smooth object** and at objects over the parts of its building, for partitions of the floors which the automorphisms of the building carry to itself. The parts of the system are the parts of the building at the centre, and the parametrization of each orbit `P` begins at the given point `bp P`. -/
theorem exists_faceSetup_loops {bp : orbits H → Q} (hb : IsBase H bp) [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] {x : a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet) (hinv : ∀ β : Building H 3 (δ.δ 0).δ, (∃ T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x), Nonempty (Building.Iso β (T.bld (a.S.A.X.PObj.levelVal 1 x)))) → β.InvariantParts) :
    ∃ (𝒥 : Type) (_ : Finite 𝒥) (F : FaceSetup a x 𝒥) (e : 𝒥 ≃ (bld F.hB).floorPieces), (∀ z P, F.T.i.X.B.orbit z = some P → F.T.i.X.L.γ z 0 = bp P) ∧
      ∀ b, ∃ g : Building.Iso (bld (F.𝔓.hC b)) ((bld F.hB).piece (e b)), ∀ y, (bld F.hB).pieceIncl (e b) (g.φ.φ y) = F.𝔓.e b y := by
  obtain ⟨ℓ, hℓ⟩ := exists_loops_at hb
  obtain ⟨T⟩ := ChartTriv.nonempty a (a.S.A.X.PObj.levelVal 1 x)
  have hα := T.rep T.mem
  have hl := T.isLevel_of_smooth T.mem hx
  obtain ⟨I, hI, Y, e, hB, -⟩ := Building.exists_goodData δ (T.bld (a.S.A.X.PObj.levelVal 1 x))
  let f : Building.Iso (bld hB) (T.bld (a.S.A.X.PObj.levelVal 1 x)) := (T.bld (a.S.A.X.PObj.levelVal 1 x)).transportIso le_rfl (δ.δ 0).pos _ e
  have hlB : ∀ m, (bld hB).IsLevel δ m := fun m => f.isLevel (hl m)
  have hInv := hinv (bld hB) ⟨T, ⟨f⟩⟩
  obtain ⟨𝔓, h𝔓⟩ := Building.exists_pieceSystem hB fun f c => by
    obtain ⟨κ, -, hκ⟩ := Building.exists_partsEquiv f (Building.InvariantParts.carries f)
    exact ⟨κ c, hκ c⟩
  choose g hg using h𝔓
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → ℝ, IsCutoff β := ⟨_, isCutoff_stdCutoff⟩
  obtain ⟨N, L, R, D, ρ, 𝔮, hL, hnat, ⟨S₀⟩, harea, hS'⟩ := 𝔓.exists_parts_area_loops ℓ hβ
  obtain ⟨S, h1, h2, ⟨K⟩⟩ := S₀.exists_good h𝒞
  choose S' h1' h2' h3' using fun b => (hS' b).some.exists_good h𝒞
  obtain ⟨t⟩ := exists_trivAt (i := (⟨D.chart S, h1, h2, K⟩ : CRChart δ 𝒞)) hα f.symm
  choose y hy using fun b => exists_obj a (bld (𝔓.hC b))
  have h4 : ∀ b, Nonempty (TrivAt a (⟨(𝔮 b).D'.chart (S' b), h1' b, h2' b, (h3' b).some⟩ : CRChart δ 𝒞) (y b)) := fun b => exists_trivAt (i := (⟨(𝔮 b).D'.chart (S' b), h1' b, h2' b, (h3' b).some⟩ : CRChart δ 𝒞)) (hy b) (Building.Iso.refl _)
  have h5 : ∀ b, y b ∈ a.S.A.X.PObj.levelSet 1 := fun b => mem_iInter.1 ((h4 b).some.mem_smoothSet fun m => (g b).isLevel (Building.isLevel_piece (hlB m) b)) 1
  let F : FaceSetup a x (bld hB).floorPieces := {
    I := I, finI := hI, Y := Y, B := _, hB := hB, level := hlB, 𝔓 := 𝔓, N := N, L := L, R := R, D := D, ρ := ρ, nat := hnat, 𝔮 := 𝔮, β := β, hβ := hβ, S := S, area := harea S, full := h1, cond := h2, K := K
    S' := S', full' := h1', cond' := h2', K' := fun b => (h3' b).some, t := t, xb := fun b => a.S.A.X.PObj.levelMk 1 (y b) (h5 b), tb := fun b => (h4 b).some }
  exact ⟨_, inferInstance, F, Equiv.refl _, fun z P h => (congrFun (hL z P h) 0).trans (hℓ P), fun b => ⟨g b, hg b⟩⟩

end Setup

end SFT
