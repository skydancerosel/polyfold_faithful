import SFT.Invariance.UnionSetup
import SFT.Invariance.SphereChartPair
import SFT.Invariance.SphereCompSet
import SFT.Invariance.SplitSolutions
import SFT.Building.PrescribedAnchors

/-!
# Compatible charts at unions of components, with prescribed anchors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 9.2, 9.3 and 11.2, §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3.

`SFT.Invariance.UnionCharts` constructs compatible charts at a building `B` and at unions of its pieces, with anchors on all pieces. Here `B` has one floor, and the anchor set `Υ` is prescribed. If `B` has a marked sphere, then `Υ` can be the set of the two centres of the sphere; then the `ℝ`-component of
the maps of a chart is fixed on the sphere, at the building and at all unions which contain the sphere.

* `Building.image_sphereCentres`, `Building.mem_sphereSet_emb`: the marked sphere and its centres, for a building and a part of it.
* `PreChart.IsRelClosed`: the anchors, the points and the types correspond to each other under the isomorphisms of the pieces.
* **`PieceSystem.exists_relClosed`**: such data exist for a prescribed anchor set; the additional points correspond to points on unstable components.
* **`PieceSystem.exists_unionParts_anchors`**: the restrictions of these data to unions which contain an anchor.
* **`PieceSystem.rel_sphereCentres`**, `PieceSystem.rel_sphereSet`: the centres and the points of the marked sphere correspond only to such points.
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

open SmallDiskStructure BuildingDisks NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. The marked sphere of a part -/

section Sphere

variable {α γ : Building H 3 (δ.δ 0).δ} {ι : γ.dom.S → α.dom.S} {s : ℕ}

theorem Building.image_mark (hA : BuildingData.Agree ι γ.data α.data s) (h : α.IsMarked) (h' : γ.IsMarked) : ι '' γ.data.sphereMark = α.data.sphereMark := by
  refine Set.eq_of_subset_of_ncard_le (image_subset_iff.2 fun y hy => (hA.sphereMark y).2 hy) ?_ (Set.finite_of_ncard_ne_zero (by rw [h.marks]; norm_num))
  rw [ncard_image_of_injective _ hA.emb.injective, h.marks, h'.marks]

/-- **The centres of the marked sphere of a part** are those of the building. -/
theorem Building.image_sphereCentres (hA : BuildingData.Agree ι γ.data α.data s) (h : α.IsMarked) (h' : γ.IsMarked) : ι '' (γ.sphereCentres h' : Set γ.dom.S) = α.sphereCentres h := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Finset.finite_toSet _)
  · rw [coe_sphereCentres, coe_sphereCentres, ← image_mark hA h h']
    exact NodedSurface.centres_emb hA.emb hA.emb.isClopen_range.1 _
  · rw [ncard_image_of_injective _ hA.emb.injective, ncard_coe_finset, ncard_coe_finset, card_sphereCentres, card_sphereCentres]

/-- **The marked sphere of a part** is that of the building. -/
theorem Building.mem_sphereSet_emb (hA : BuildingData.Agree ι γ.data α.data s) (h : α.IsMarked) (h' : γ.IsMarked) {y : γ.dom.S} : ι y ∈ α.sphereSet ↔ y ∈ γ.sphereSet := by
  obtain ⟨x, hx⟩ := h'.nonempty_mark
  rw [h'.sphereSet_eq hx, h.sphereSet_eq ((hA.sphereMark x).2 hx), ← hA.emb.image_connectedComponent hA.emb.isClopen_range.1, hA.emb.injective.mem_set_image]

end Sphere

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {𝒥 : Type}

/-! ## 2. Data with prescribed anchors -/

/-- **The anchors, the points and the types are invariant under `Rel`.** -/
structure PreChart.IsRelClosed {N : ℕ} {L : BaseLoops B N} {R : TargetProj L} (D : PreChart δ B hB L R) (𝔓 : PieceSystem hB 𝒥) : Prop where
  inv_anchor : ∀ x y, 𝔓.Rel x y → ∀ i j : Fin (B.top + 1), x ∈ D.A.Υ i → B.floor y = j → y ∈ D.A.Υ j
  inv_pts : ∀ x y, 𝔓.Rel x y → x ∈ D.P → y ∈ D.P
  inv_type : ∀ x y, 𝔓.Rel x y → D.K.type y = D.K.type x

namespace PieceSystem

variable (𝔓 : PieceSystem hB 𝒥)

/-- **Data with the prescribed anchor set `Υ`**, for a building with one floor. The set `Υ` is invariant under `Rel` and contains no special points and no points of trivial cylinders. The family is natural and has small discs, and all additional points correspond to points on unstable components. -/
theorem exists_relClosed [CompactSpace Q] [Finite 𝒥] (hT : B.top = 0) (Υ : Finset (NodedSurface.sigma Y).S) (hne : Υ.Nonempty) (hΥ : ∀ x ∈ Υ, ¬ B.IsTrivialCyl x ∧ x ∉ B.special) (hrel : ∀ x y, 𝔓.Rel x y → x ∈ Υ → y ∈ Υ)
    {U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S} (hU : ∀ z, U z ∈ 𝓝 z) :
    ∃ (N : ℕ) (L : BaseLoops B N) (R : TargetProj L) (D : PreChart δ B hB L R) (ρ : ℝ), D.𝓕.IsNat ρ ∧ (∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (D.𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ U z) ∧
      D.IsRelClosed 𝔓 ∧ (∀ i, D.A.Υ i = Υ) ∧ ∀ z ∈ D.P, ∃ w, B.IsUnstable w ∧ 𝔓.Rel w z := by
  classical
  obtain ⟨N, L, hL⟩ := exists_baseLoops_orbit hB
  obtain ⟨R⟩ := nonempty_targetProj L
  have hφ : IsProperEmbedding E L.emb := IsProperEmbedding.of_compactSpace L.smooth L.embedding.injective L.immersion
  have hfl : ∀ x, B.floor x = 0 := fun x => Nat.le_zero.1 ((hB.floor_le x).trans hT.le)
  let A : Anchors B :=
    { Υ := fun _ => Υ
      nonempty := fun _ => hne
      floor := fun i x _ => (hfl x).trans (by have := i.2; omega)
      off := fun i x hx h => (hΥ x hx).2 (BuildingData.punct_subset_special h) }
  have hA2 : ∀ i, ∀ x ∈ A.Υ i, ¬ B.IsTrivialCyl x ∧ x ∉ B.special := fun i x hx => hΥ x hx
  -- points
  obtain ⟨P₁, hP₁, hst₁⟩ := hB.exists_stabilizing le_rfl (δ.δ 0).pos (F := (Υ : Set (NodedSurface.sigma Y).S)) Υ.finite_toSet
  let P₀ : Finset (NodedSurface.sigma Y).S := P₁.filter fun z => B.IsUnstable z
  have hP₀ : ∀ z ∈ P₀, z ∉ Υ ∧ (B.IsVisible z ∨ B.IsCylPoint z) := fun z hz => hP₁ z (Finset.mem_filter.1 hz).1
  have hst : ∀ x, ¬ (NodedSurface.sigma Y).IsUnstableFor (B.special ∪ P₀) x := BuildingData.not_isUnstableFor_filter hB.finite_special hst₁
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
    exact (hP₀ w hw).1 (hrel _ _ (𝔓.rel_symm h2) h)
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
  have hAi : ∀ (f : Building.Iso (bld hB) (bld hB)) i, f.φ.φ '' (A.Υ i : Set (NodedSurface.sigma Y).S) = A.Υ i := fun f i => hinv f _ (A.Υ i).finite_toSet fun y hy => hrel _ _ (.inl ⟨f, rfl⟩) hy
  obtain ⟨K, k1, k2, -, k4, k5, k6⟩ := exists_constraints hB 𝓕.𝔅 L A hAi P (fun f z hz => hPr (.inl ⟨f, rfl⟩) hz)
    (fun z hz x hx => 𝓕.notMem_disc hx (Or.inr hz) (hPs z hz)) hPA type (fun f z _ => ht1 _ _ (.inl ⟨f, rfl⟩)) hat (U := fun _ => univ) (fun _ _ => univ_mem) hv₀
  have hPi : ∀ f : Building.Iso (bld hB) (bld hB), f.φ.φ '' (P : Set (NodedSurface.sigma Y).S) = P := fun f => hinv f _ P.finite_toSet fun y hy => hPr (.inl ⟨f, rfl⟩) hy
  have hKP : (K.pts : Set (NodedSurface.sigma Y).S) = P := by rw [k1]
  refine ⟨N, L, R, {
      A := A, P := P, 𝓕 := 𝓕, K := K, v₀ := v₀, h₀ := hv₀, split := hsp.split, pts_eq := hKP, hP := hPi, hL := hL, anchor_spec := hA2, stable := h5,
      con := fun z hz => ?_, hK := k4, center_dom := k5, center_kap := k6 }, ρ, hsp, hsm, ⟨fun x y h i j hx hy => hrel x y h hx, fun x y h hx => hPr h hx, fun x y h => ?_⟩, fun _ => rfl, fun z hz => ?_⟩
  · rw [k1] at hz
    refine ⟨hPs z hz, hPA z hz, by rw [k2]; exact hat z hz, fun hl => ?_⟩
    rw [k2] at hl
    obtain ⟨w, hw, h2⟩ := (hPm z).1 hz
    have hnc : ¬ B.IsTrivialCyl w := fun h => ((hat z hz).first hl).1 ((𝔓.isTrivialCyl_iff h2).2 h)
    have hv := (hP₀ w hw).2.resolve_right fun h => hnc h.cyl
    exact 𝔓.isVisible h2 (hs₀ w hw) ⟨hv.off_circles, hv.off_values⟩
  · change K.type _ = K.type _
    rw [k2]; exact ht1 _ _ h
  · obtain ⟨w, hw, h2⟩ := (hPm z).1 hz
    exact ⟨w, (Finset.mem_filter.1 hw).2, h2⟩

variable {𝔓}

/-- **An isomorphism of a union of pieces carries points to corresponding points**, if the pieces are connected. -/
theorem Union.rel_aut (hconn : ∀ b y y', (NodedSurface.sigma (𝔓.Y' b)).pieceOf y = (NodedSurface.sigma (𝔓.Y' b)).pieceOf y') (W : 𝔓.Union) (f : Building.Iso (bld W.hC) (bld W.hC)) (y : (NodedSurface.sigma W.Y₁).S) : 𝔓.Rel (W.e y) (W.e (f.φ.φ y)) := by
  have hf : ∀ y, W.C.floor y = 0 := fun y => Nat.le_zero.1 ((W.hC.floor_le y).trans W.top.le)
  obtain ⟨b, z, hz⟩ := 𝔓.cover _ (W.not_cyl y).2
  obtain ⟨b', z', hz'⟩ := 𝔓.cover _ (W.not_cyl (f.φ.φ y)).2
  obtain ⟨κ, h1, h2⟩ := W.exists_agree b hz
  obtain ⟨κ', h1', h2'⟩ := W.exists_agree b' hz'
  have e1 : κ z = y := W.agree.emb.injective ((h1 z).trans hz)
  have e2 : κ' z' = f.φ.φ y := W.agree.emb.injective ((h1' z').trans hz')
  have hr : (fun w => f.φ.φ (κ w)) '' univ = range κ' := by
    rw [image_univ, range_comp' f.φ.φ, range_eq_connected h2 hf (hconn b) z, range_eq_connected h2' hf (hconn b') z', e1, e2]
    ext w
    obtain ⟨w, rfl⟩ := f.φ.surjective w
    rw [f.φ.injective.mem_set_image]
    exact (Building.pieceOf_iso f.φ w y).symm
  refine .inr ⟨b, b', Building.isoOfAgree (α₁ := bld (𝔓.hC b)) (α₂ := bld (𝔓.hC b')) h2 h2' f hr, z, hz, ?_⟩
  rw [← h1', Building.isoOfAgree_apply (α₁ := bld (𝔓.hC b)) (α₂ := bld (𝔓.hC b')) h2 h2' f hr z, e1]

/-- **Data which are invariant under `Rel` are adapted to the unions which contain an anchor**, if the pieces are connected. -/
theorem Union.isAdapted_of_anchor (hconn : ∀ b y y', (NodedSurface.sigma (𝔓.Y' b)).pieceOf y = (NodedSurface.sigma (𝔓.Y' b)).pieceOf y') {N : ℕ} {L : BaseLoops B N} {R : TargetProj L} {D : PreChart δ B hB L R} (hD : D.IsRelClosed 𝔓) (W : 𝔓.Union) (h : ∃ y, W.e y ∈ D.A.Υ W.i) :
    D.IsAdapted W.hC W.e W.i :=
  ⟨W.top, W.floor, W.not_cyl, W.pair, h, fun f y hy => hD.inv_anchor _ _ (W.rel_aut hconn f y) _ _ hy (W.floor _), fun f y hy => hD.inv_pts _ _ (W.rel_aut hconn f y) hy, fun f y _ => hD.inv_type _ _ (W.rel_aut hconn f y)⟩

/-! ## 3. Compatible charts -/

/-- **Compatible charts at a building with one floor and at unions of its pieces, with the prescribed anchor set `Υ`**, for unions which contain a point of `Υ`. -/
theorem exists_unionParts_anchors [CompactSpace Q] [Finite 𝒥] (𝔓 : PieceSystem hB 𝒥) (hconn : ∀ b y y', (NodedSurface.sigma (𝔓.Y' b)).pieceOf y = (NodedSurface.sigma (𝔓.Y' b)).pieceOf y') (hT : B.top = 0) (Υ : Finset (NodedSurface.sigma Y).S) (hne : Υ.Nonempty)
    (hΥ : ∀ x ∈ Υ, ¬ B.IsTrivialCyl x ∧ x ∉ B.special) (hrel : ∀ x y, 𝔓.Rel x y → x ∈ Υ → y ∈ Υ) {𝒦 : Type} [Finite 𝒦] (W : 𝒦 → 𝔓.Union) (hW : ∀ k, ∃ y, (W k).e y ∈ Υ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (N : ℕ) (L : BaseLoops B N) (R : TargetProj L) (D : PreChart δ B hB L R) (ρ : ℝ) (𝔮 : ∀ k, D.Part (W k).hC (W k).e),
      D.𝓕.IsNat ρ ∧ Nonempty (D.Dom hβ) ∧ (∀ S : D.Dom hβ, (D.chart S).AreaNear) ∧ (∀ k, Nonempty ((𝔮 k).D'.Dom hβ) ∧ ∀ S' : (𝔮 k).D'.Dom hβ, ((𝔮 k).D'.chart S').AreaNear) ∧ (∀ i, D.A.Υ i = Υ) ∧ ∀ z ∈ D.P, ∃ w, B.IsUnstable w ∧ 𝔓.Rel w z := by
  obtain ⟨V₀, hV₀, h1⟩ := PreChart.exists_dom hB
  obtain ⟨V₁, hV₁, ha⟩ := exists_areas_near hB
  choose V' hV' h1' using fun k => PreChart.exists_dom (W k).hC
  choose V₂ hV₂ ha' using fun k => exists_areas_near (W k).hC
  let U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S := fun z => (V₀ z ∩ V₁ z) ∩ {x | ∀ k y, (W k).e y = z → x ∈ (W k).e '' (V' k y ∩ V₂ k y)}
  have hU : ∀ z, U z ∈ 𝓝 z := fun z => by
    refine inter_mem (inter_mem (hV₀ z) (hV₁ z)) (eventually_all.2 fun k => ?_)
    by_cases h : ∃ y, (W k).e y = z
    · obtain ⟨y, rfl⟩ := h
      filter_upwards [(W k).hR.emb.emb.isOpenMap.image_mem_nhds (inter_mem (hV' k y) (hV₂ k y))] with x hx y' hy'
      rw [(W k).hR.emb.injective hy']
      exact hx
    · exact Eventually.of_forall fun x y hy => absurd ⟨y, hy⟩ h
  obtain ⟨N, L, R, D, ρ, h2, h3, h4, h5, h6⟩ := 𝔓.exists_relClosed hT Υ hne hΥ hrel hU
  choose D' hD' using fun k => D.exists_restr h2 (W k).hR (W k).agree ((W k).isAdapted_of_anchor hconn h4 (by rw [h5]; exact hW k)) D.hL
  have hsm : ∀ k, ∀ y ∈ (W k).C.punct ∪ (NodedSurface.sigma (W k).Y₁).nodalPts, ((D' k).𝓕.𝔅.chart y).symm '' closedBall 0 1 ⊆ V' k y ∩ V₂ k y := by
    rintro k y hy _ ⟨w, hw, rfl⟩
    have h5 := (hD' k).disc y hy w hw
    obtain ⟨x, hx, h6⟩ := (h3 _ ((W k).hR.mem_ends (W k).hC hy) ⟨w, hw, rfl⟩).2 k y rfl
    exact (W k).hR.emb.injective (h6.trans h5.symm) ▸ hx
  exact ⟨N, L, R, D, ρ, fun k => ⟨(W k).hR, (W k).i, (W k).agree, (W k).part, (W k).top, fun y => ((W k).not_cyl y).2, D' k, hD' k, (hD' k).par.choose, (hD' k).par.choose_spec.choose, (hD' k).par.choose_spec.choose_spec.choose, (hD' k).par.choose_spec.choose_spec.choose_spec⟩, h2,
    h1 D (fun z hz => (h3 z hz).trans fun x hx => hx.1.1) hβ,
    fun S => (ha D.𝓕 (fun z hz => (h3 z hz).trans fun x hx => hx.1.2) L hβ D.h₀).mono fun p hp hpO => hp (ChartData.isMember (X := D.chart S) hpO), fun k => ⟨h1' k (D' k) (fun y hy x hx => (hsm k y hy hx).1) hβ,
    fun S' => (ha' k (D' k).𝓕 (fun y hy x hx => (hsm k y hy hx).2) _ hβ (D' k).h₀).mono fun p hp hpO => hp (ChartData.isMember (X := (D' k).chart S') hpO)⟩, h5, h6⟩

/-! ## 4. The centres of the marked sphere as anchors -/

variable [CompactSpace Q]

/-- **The marked sphere is one of the pieces**: there is a piece with a marked sphere which contains all marked points of the sphere. -/
theorem exists_spherePiece (hconn : ∀ b y y', (NodedSurface.sigma (𝔓.Y' b)).pieceOf y = (NodedSurface.sigma (𝔓.Y' b)).pieceOf y') (hT : B.top = 0) (hm : (bld hB).IsMarked) : ∃ c, (bld (𝔓.hC c)).IsMarked := by
  obtain ⟨x, hx⟩ := hm.nonempty_mark
  have hf : ∀ y, B.floor y = 0 := fun y => Nat.le_zero.1 ((hB.floor_le y).trans hT.le)
  obtain ⟨c, z, hz⟩ := 𝔓.cover x (hm.not_isTrivialCyl le_rfl (δ.δ 0).pos hT x)
  have hi : ((𝔓.i c : Fin (B.top + 1)) : ℕ) = 0 := by have := (𝔓.i c).2; omega
  have hA : BuildingData.Agree (𝔓.e c) (𝔓.C c) B 0 := hi ▸ 𝔓.agree c
  have hp : (bld hB).data.IsPart (range (𝔓.e c)) 0 0 := by have := 𝔓.part c; rw [hi] at this; exact this
  have hr := range_eq_connected hA hf (hconn c) z
  have h1 : (bld hB).data.sphereMark ⊆ range (𝔓.e c) := fun y hy => by
    rw [hr, hz]
    exact (hm.connSet_eq hx).superset ((hm.component hx).2.1.symm.subset hy).2
  have h2 := isMarked_part hm hT hp h1
  refine ⟨c, h2.iso (Building.isoOfAgree (Building.agree_part hp) (α₂ := bld (𝔓.hC c)) hA (Building.Iso.refl (bld hB)) ?_) le_rfl (δ.δ 0).pos (δ.δ 0).lt⟩
  rw [image_univ]
  exact (bld hB).dom.range_incl hp.clopen

/-- **The centres of the marked sphere correspond only to these centres.** -/
theorem rel_sphereCentres (hconn : ∀ b y y', (NodedSurface.sigma (𝔓.Y' b)).pieceOf y = (NodedSurface.sigma (𝔓.Y' b)).pieceOf y') (hT : B.top = 0) (hm : (bld hB).IsMarked) {x y : (NodedSurface.sigma Y).S} (h : 𝔓.Rel x y) (hx : x ∈ (bld hB).sphereCentres hm) : y ∈ (bld hB).sphereCentres hm := by
  rcases h with ⟨f, rfl⟩ | ⟨b, b', ψ, z, rfl, rfl⟩
  · exact (sphereCentres_iso hm hm f).subset ⟨x, hx, rfl⟩
  · obtain ⟨c, hc⟩ := exists_spherePiece hconn hT hm
    have h1 := image_sphereCentres (α := bld hB) (γ := bld (𝔓.hC c)) (𝔓.agree c) hm hc
    obtain ⟨z', hz', h2⟩ := h1.superset hx
    obtain rfl := 𝔓.disj _ _ _ _ h2
    obtain rfl := (𝔓.hR c).emb.injective h2
    have hb' : (bld (𝔓.hC b')).IsMarked := hc.iso ψ le_rfl (δ.δ 0).pos (δ.δ 0).lt
    exact (image_sphereCentres (α := bld hB) (γ := bld (𝔓.hC b')) (𝔓.agree b') hm hb').subset ⟨_, (sphereCentres_iso hc hb' ψ).subset ⟨_, hz', rfl⟩, rfl⟩

/-- **The points of the marked sphere correspond only to such points.** -/
theorem rel_sphereSet (hconn : ∀ b y y', (NodedSurface.sigma (𝔓.Y' b)).pieceOf y = (NodedSurface.sigma (𝔓.Y' b)).pieceOf y') (hT : B.top = 0) (hm : (bld hB).IsMarked) {x y : (NodedSurface.sigma Y).S} (h : 𝔓.Rel x y) (hx : x ∈ (bld hB).sphereSet) : y ∈ (bld hB).sphereSet := by
  rcases h with ⟨f, rfl⟩ | ⟨b, b', ψ, z, rfl, rfl⟩
  · exact (mem_sphereSet_iso f).2 hx
  · obtain ⟨c, hc⟩ := exists_spherePiece hconn hT hm
    obtain ⟨m, hmk⟩ := hc.nonempty_mark
    have hf : ∀ y, B.floor y = 0 := fun y => Nat.le_zero.1 ((hB.floor_le y).trans hT.le)
    have hi : ((𝔓.i c : Fin (B.top + 1)) : ℕ) = 0 := by have := (𝔓.i c).2; omega
    have hA : BuildingData.Agree (𝔓.e c) (𝔓.C c) B 0 := hi ▸ 𝔓.agree c
    have hmk' : 𝔓.e c m ∈ B.sphereMark := (BuildingData.Agree.sphereMark (α := bld hB) (β := bld (𝔓.hC c)) hA m).2 hmk
    have h1 : 𝔓.e b z ∈ range (𝔓.e c) := by
      rw [range_eq_connected hA hf (hconn c) m]
      rw [hm.sphereSet_eq hmk', ← hm.connSet_eq hmk'] at hx
      exact hx
    obtain ⟨z', h2⟩ := h1
    obtain rfl := 𝔓.disj _ _ _ _ h2
    have hb' : (bld (𝔓.hC b')).IsMarked := hc.iso ψ le_rfl (δ.δ 0).pos (δ.δ 0).lt
    exact (mem_sphereSet_emb (α := bld hB) (γ := bld (𝔓.hC b')) (𝔓.agree b') hm hb').2 ((mem_sphereSet_iso ψ).2 ((mem_sphereSet_emb (α := bld hB) (γ := bld (𝔓.hC c)) (𝔓.agree c) hm hc).1 hx))

end PieceSystem

end SFT
