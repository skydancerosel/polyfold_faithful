import SFT.Invariance.SphereUnionCharts

/-!
# Compatible charts and trivializations whose anchors are the centres of the marked sphere

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 9.3 and 11.2, §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3.

Let `α` be a building with one floor and a marked sphere `c₀`, and let `W_k` be parts of `α` which cover `α` and contain `c₀`. `SFT.Invariance.UnionSetup` gives compatible charts at `α` and at the parts, with anchors on all components.

* **`exists_sphereUnionSetup`**: there are compatible charts for which the anchors are the two centres of `c₀`, in the chart at `α` and in the charts at all parts; no additional point lies on `c₀`. So all these charts are adapted to the marked sphere (`ChartData.IsSphereChart`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem.EndBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [CompactSpace Q]

/-- The chart of data with one floor whose anchors are the centres of the marked sphere and which have no additional points on the sphere is adapted to the sphere. -/
theorem PreChart.isSphereChart {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L} {D : PreChart δ B hB L R} {β : ℝ → ℝ} {hβ : IsCutoff β} (S : D.Dom hβ)
    (hm : (bld hB).IsMarked) {i : Fin (B.top + 1)} (hA : (D.A.Υ i : Set (NodedSurface.sigma Y).S) = (bld hB).sphereCentres hm) (hP : ∀ z ∈ D.P, z ∉ (bld hB).sphereSet) : (D.chart S).IsSphereChart i := ⟨hm, hA, hP, D.split⟩

/-- The restriction to a part which contains the marked sphere is adapted to the sphere. -/
theorem PreChart.Part.isSphereChart {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hC : C.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N}
    {R : TargetProj L} {D : PreChart δ B hB L R} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC e) {β : ℝ → ℝ} {hβ : IsCutoff β} (S' : 𝔮.D'.Dom hβ) (hm : (bld hB).IsMarked) (hm' : (bld hC).IsMarked)
    (hA : (D.A.Υ 𝔮.i : Set (NodedSurface.sigma Y).S) = (bld hB).sphereCentres hm) (hP : ∀ z ∈ D.P, z ∉ (bld hB).sphereSet) (i : Fin (C.top + 1)) : (𝔮.D'.chart S').IsSphereChart i := by
  have h1 := image_sphereCentres (α := bld hB) (γ := bld hC) 𝔮.agree hm hm'
  refine PreChart.isSphereChart S' hm' ?_ fun z hz h => ?_
  · ext y
    refine (𝔮.restr.anchor i y).trans ?_
    rw [← Finset.mem_coe, hA, ← h1]
    exact 𝔮.hR.emb.injective.mem_set_image
  · exact hP _ (𝔮.restr.pts.subset hz) ((mem_sphereSet_emb (α := bld hB) (γ := bld hC) 𝔮.agree hm hm').2 h)

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}

/-- **There are compatible charts and trivializations at every smooth object over a building with one floor and a marked sphere, adapted to the sphere**, and at objects over the parts of a finite cover all of which contain the sphere. The isomorphism `g` of the building at the centre with `α` takes the inclusions of
the parts to those of the given parts `W_k`. -/
theorem exists_sphereUnionSetup {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet) {α : Building H 3 (δ.δ 0).δ} {x₀ : a.S.A.Obj} (T : ChartTriv a x₀) (hT : a.S.A.X.PObj.levelVal 1 x ∈ T.V) (f₀ : Building.Iso α (T.bld (a.S.A.X.PObj.levelVal 1 x)))
    (h0 : α.data.top = 0) (hm : α.IsMarked) {𝒦 : Type} [Finite 𝒦] {W : 𝒦 → Set α.dom.S} (hW : ∀ k, α.data.IsPart (W k) 0 0) (hcov : ∀ z, ∃ k, z ∈ W k) (hS : ∀ k, α.data.sphereMark ⊆ W k) :
    ∃ (F : UnionSetup a x 𝒦) (g : Building.Iso (bld F.hB) α), (∀ k, ∃ gk : Building.Iso (bld (F.hC k)) (Building.part (hW k)), ∀ y, Building.partIncl (hW k) (gk.φ.φ y) = g.φ.φ (F.e k y)) ∧
      F.X.AreaNear ∧ (∀ k, (F.Xb k).AreaNear) ∧ (∀ i, F.X.IsSphereChart i) ∧ ∀ k i, (F.Xb k).IsSphereChart i := by
  have hcyl : ∀ z, ¬ α.data.IsTrivialCyl z := hm.not_isTrivialCyl le_rfl (δ.δ 0).pos h0
  have hα := T.rep hT
  have hl := T.isLevel_of_smooth hT hx
  obtain ⟨I, hI, Y, e, hB, -⟩ := Building.exists_goodData δ α
  let f : Building.Iso (bld hB) α := α.transportIso le_rfl (δ.δ 0).pos _ e
  have hmB : (bld hB).IsMarked := hm.iso f.symm le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have hlB : ∀ m, (bld hB).IsLevel δ m := fun m => (f.trans f₀).isLevel (hl m)
  have hcB : ∀ z, ¬ (bld hB).data.IsTrivialCyl z := fun z h => hcyl _ ((isTrivialCyl_iso f z).2 h)
  have hWB : ∀ k, (bld hB).data.IsPart (f.symm.φ.φ '' W k) 0 0 := fun k => Building.isPart_image f.symm (hW k)
  obtain ⟨𝔓, h𝔓⟩ := Building.exists_pieceSystem hB fun f c => by
    obtain ⟨κ, -, hκ⟩ := Building.exists_partsEquiv f (Building.InvariantParts.carries f)
    exact ⟨κ c, hκ c⟩
  have hconn : ∀ b y y', (NodedSurface.sigma (𝔓.Y' b)).pieceOf y = (NodedSurface.sigma (𝔓.Y' b)).pieceOf y' := fun b => Building.isConn_iff.1 (Building.isConn_of_iso_piece (h𝔓 b).choose)
  choose 𝒲 g hg using fun k => 𝔓.exists_union_of_isPart hconn hcB (hWB k)
  -- all parts contain the marked sphere
  have hmk : ∀ k, (Building.part (hW k)).IsMarked := fun k => isMarked_part hm h0 (hW k) (hS k)
  have hmW : ∀ k, (bld (𝒲 k).hC).IsMarked := fun k => by
    have h1 : (bld hB).data.sphereMark ⊆ f.symm.φ.φ '' W k := by
      rw [← f.symm.sphereMark]; exact image_mono (hS k)
    exact (isMarked_part hmB h0 (hWB k) h1).iso (g k).symm le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have hcen : ∀ k, ∃ y, (𝒲 k).e y ∈ (bld hB).sphereCentres hmB := fun k => by
    obtain ⟨y, hy⟩ := sphereCentres_nonempty (hmW k)
    exact ⟨y, (image_sphereCentres (α := bld hB) (γ := bld (𝒲 k).hC) (𝒲 k).agree hmB (hmW k)).subset ⟨y, hy, rfl⟩⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → ℝ, IsCutoff β := ⟨_, isCutoff_stdCutoff⟩
  obtain ⟨N, L, R, D, ρ, 𝔮, hnat, ⟨S₀⟩, hA, hS', hΥ, hP⟩ := 𝔓.exists_unionParts_anchors hconn h0 ((bld hB).sphereCentres hmB) (sphereCentres_nonempty hmB) (fun x hx => (sphereCentres_not_special hmB x hx).symm)
    (fun x y h hx => PieceSystem.rel_sphereCentres hconn h0 hmB h hx) 𝒲 hcen hβ
  have hP' : ∀ z ∈ D.P, z ∉ (bld hB).sphereSet := fun z hz h => by
    obtain ⟨w, hw, h1⟩ := hP z hz
    exact hmB.notMem_sphereSet (x := w) hw (PieceSystem.rel_sphereSet hconn h0 hmB (𝔓.rel_symm h1) h)
  obtain ⟨S, h1, h2, ⟨K⟩⟩ := S₀.exists_good h𝒞
  choose S' h1' h2' h3' using fun k => (hS' k).1.some.exists_good h𝒞
  obtain ⟨t⟩ := exists_trivAt (i := (⟨D.chart S, h1, h2, K⟩ : CRChart δ 𝒞)) hα (f.trans f₀).symm
  choose y hy using fun k => exists_obj a (bld (𝒲 k).hC)
  have h4 : ∀ k, Nonempty (TrivAt a (⟨(𝔮 k).D'.chart (S' k), h1' k, h2' k, (h3' k).some⟩ : CRChart δ 𝒞) (y k)) := fun k => exists_trivAt (i := (⟨(𝔮 k).D'.chart (S' k), h1' k, h2' k, (h3' k).some⟩ : CRChart δ 𝒞)) (hy k) (Building.Iso.refl _)
  have h5 : ∀ k, y k ∈ a.S.A.X.PObj.levelSet 1 := fun k => mem_iInter.1 ((h4 k).some.mem_smoothSet fun m => (g k).isLevel ((hWB k).isBuilding (hlB m) (by omega) (δ.δ m).pos)) 1
  have hcov' : ∀ z, ∃ k y, (𝒲 k).e y = z := fun z => by
    obtain ⟨k, hk⟩ := hcov (f.φ.φ z)
    obtain ⟨w, hw⟩ := ((bld hB).dom.range_incl (hWB k).clopen).superset ⟨_, hk, f.φ.symm_φ_apply z⟩
    obtain ⟨y, rfl⟩ := (g k).φ.surjective w
    exact ⟨k, y, (hg k y).symm.trans hw⟩
  let F : UnionSetup a x 𝒦 := {
    I := I, finI := hI, Y := Y, B := _, hB := hB, top := h0, level := hlB, I₁ := fun k => (𝒲 k).I₁, fin₁ := fun k => (𝒲 k).fin, Y₁ := fun k => (𝒲 k).Y₁, C := fun k => (𝒲 k).C, hC := fun k => (𝒲 k).hC, e := fun k => (𝒲 k).e, cover := hcov'
    N := N, L := L, R := R, D := D, ρ := ρ, nat := hnat, 𝔮 := 𝔮, β := β, hβ := hβ, S := S, full := h1, cond := h2, K := K
    S' := S', full' := h1', cond' := h2', K' := fun k => (h3' k).some, t := t, xb := fun k => a.S.A.X.PObj.levelMk 1 (y k) (h5 k), tb := fun k => (h4 k).some }
  refine ⟨F, f, fun k => ?_, hA S, fun k => (hS' k).2 (S' k), fun i => PreChart.isSphereChart S hmB (congrArg _ (hΥ i)) hP', fun k i => (𝔮 k).isSphereChart (S' k) hmB (hmW k) (congrArg _ (hΥ _)) hP' i⟩
  have h6 : (fun y => f.φ.φ (Building.partIncl (hWB k) y)) '' univ = range (Building.partIncl (hW k)) := by
    rw [image_univ, range_comp' f.φ.φ]
    exact (congrArg (f.φ.φ '' ·) ((bld hB).dom.range_incl (hWB k).clopen)).trans ((Building.image_image_symm f (W k)).trans (α.dom.range_incl (hW k).clopen).symm)
  exact ⟨(g k).trans (Building.isoOfAgree (Building.agree_part (hWB k)) (Building.agree_part (hW k)) f h6), fun y => (Building.isoOfAgree_apply (Building.agree_part (hWB k)) (Building.agree_part (hW k)) f h6 _).trans (congrArg f.φ.φ (hg k y))⟩

end SFT
