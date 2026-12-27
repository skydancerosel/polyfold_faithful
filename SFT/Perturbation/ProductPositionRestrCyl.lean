import SFT.Perturbation.ProductPositionRestrFibre
import SFT.Perturbation.PieceLimitsTrivial
import SFT.Perturbation.PieceLimitsDomain
import SFT.Building.GluedCylinder

/-!
# The trivial cylinders of the buildings near a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 8.4 and 14, §18.3.

* `ChartData.hatPar_cyl`, `ChartData.cyl_notMem_disc`, `ChartData.cyl_mem_mid`: for `r = 0` nothing is glued at the trivial cylinders of the building `B` at the centre.
* **`ChartData.trivial_pr`**: for `r = 0` the trivial cylinders of `B` stay trivial cylinders in the buildings `Ψ(p)`, if the areas of the parts are constant.
* **`PieceSystem.exists_eq_pieceAt`**: hence the pieces of `Ψ(p)` are the ones over the pieces of `B`.
* **`ChartData.exists_eval`**: the value of a form along `Ψ(p)` at a point `[y]`, in coordinates `Φ`, as a bounded linear map on the forms before gluing.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable {X : ChartData δ}

/-! ## 1. Trivial cylinders stay trivial cylinders -/

/-- For `r = 0` nothing is glued at the trivial cylinders. -/
theorem hatPar_cyl {x : (GSp δ X.hB X.N) 0} (hx : x ∈ glueDom X.hB) (hr : ∀ m, x.1 m = 0) {i : (NodedSurface.sigma X.Y).nodes} {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ i.1) (ht : X.B.IsTrivialCyl z) : hatPar x i = 0 := by
  rcases nodes_cases X.hB i with ⟨w, rfl⟩ | ⟨a, rfl⟩
  · exact (hatPar_iface_eq_zero_iff hx w).2 (hr _)
  · obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hz
    have h1 : s(z, w) ∈ (NodedSurface.sigma X.Y).nodes := hw ▸ a.2.1
    have h2 : z ∉ X.B.punct := a.2.2 _ hz
    refine absurd ht (X.hB.not_isTrivialCyl_of_isNode (y := w) ⟨h1, ?_⟩)
    rcases X.hB.floor_node _ _ h1 with h | h | h
    · exact h
    · exact absurd (Or.inr ⟨w, h⟩) fun h' : z ∈ X.B.posAll => h2 (Or.inl h')
    · exact absurd (Or.inr ⟨w, h⟩) fun h' : z ∈ X.B.negAll => h2 (Or.inr h')

/-- For `r = 0` the trivial cylinders do not meet the discs of the glued pairs. -/
theorem cyl_notMem_disc {p : X.Sp 0} (hp : p ∈ X.O) (hr : ∀ m, p.1.1 m = 0) {y : (NodedSurface.sigma X.Y).S} (ht : X.B.IsTrivialCyl y) {i : (NodedSurface.sigma X.Y).nodes} (h0 : hatPar p.1 i ≠ 0) (b : Bool) : y ∉ (X.𝓕.𝔅.necks X.hB).disc (i, b) := by
  intro h1
  have h2 : IsPreconnected ((X.𝓕.𝔅.necks X.hB).disc (i, b)) :=
    (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ (((X.𝓕.𝔅.necks X.hB).φ (i, b)).continuousOn_symm.mono ((X.𝓕.𝔅.necks X.hB).disk (i, b)).target)
  have h3 : (X.𝓕.𝔅.necks X.hB).pt (i, b) ∈ (X.𝓕.𝔅.necks X.hB).disc (i, b) := ⟨0, mem_closedBall_self zero_le_one, by
    have h4 := ((X.𝓕.𝔅.necks X.hB).φ (i, b)).left_inv ((X.𝓕.𝔅.necks X.hB).disk (i, b)).hol.1
    rwa [((X.𝓕.𝔅.necks X.hB).disk (i, b)).hol.2.1] at h4⟩
  have h5 := h2.subset_isClopen (BuildingData.isClopen_trivialCyl (B := X.B)) ⟨y, h1, ht⟩ h3
  refine h0 (hatPar_cyl (mem_glueDom hp) hr ?_ h5)
  rw [necks_pair X.hB X.𝓕.𝔅 i]
  cases b
  exacts [Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _]

theorem cyl_mem_mid {p : X.Sp 0} (hp : p ∈ X.O) (hr : ∀ m, p.1.1 m = 0) {y : (NodedSurface.sigma X.Y).S} (ht : X.B.IsTrivialCyl y) : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1) := fun i h0 b hb =>
  cyl_notMem_disc hp hr ht h0 b (image_mono (closedBall_subset_closedBall (EndSystem.Necks.exp_le_one (EndSystem.Necks.NeckGluing.mid_pos (hatPar_mem (mem_hatDom hp)) i h0))) hb)

theorem cyl_mem_dom {p : X.Sp 0} (hp : p ∈ X.O) (hr : ∀ m, p.1.1 m = 0) {y : (NodedSurface.sigma X.Y).S} (ht : X.B.IsTrivialCyl y) : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) := mid_subset_dom hp (cyl_mem_mid hp hr ht)

/-- **For `r = 0` the trivial cylinders stay trivial cylinders.** -/
theorem trivial_pr [CompactSpace Q] {p : X.Sp 0} (hp : p ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (X.glued p hp).data.u) (hr : ∀ m, p.1.1 m = 0) {y : (NodedSurface.sigma X.Y).S} (ht : X.B.IsTrivialCyl y) :
    (X.glued p hp).data.IsTrivialCyl (X.pr p y) := by
  let T : Set (NodedSurface.sigma X.Y).S := {y | X.B.IsTrivialCyl y}
  have hT : IsClopen T := BuildingData.isClopen_trivialCyl
  have hz : ∀ z z', s(z, z') ∈ (NodedSurface.sigma X.Y).nodes → (gluePar p.1).at' z ≠ 0 → z ∈ T → False := fun z z' h h0 hz => by
    refine h0 ((gluePar_at_nodes (mem_glueDom hp) h).trans ?_)
    have h1 := hatPar_cyl (i := ⟨_, h⟩) (mem_glueDom hp) hr (Sym2.mem_mk_left _ _) hz
    change glPar p.1 _ = 0 at h1
    rw [h1, gluingConst_zero]
  have hW : GluePart (gluePar p.1) T := ⟨hT, fun z z' h h0 h1 => (hz z z' h h0 h1).elim⟩
  have key : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), X.pr p y ∈ X.pr p '' (T ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) ↔ y ∈ T := fun y hy => by
    refine ⟨?_, fun h => ⟨y, ⟨h, hy⟩, rfl⟩⟩
    rintro ⟨y', ⟨h1, h2⟩, h3⟩
    exact mem_of_proj_eq X.hB (X.𝓕.agrees_parO p) hW h2 hy h3 h1
  have ho : ∀ W : Set (NodedSurface.sigma X.Y).S, IsOpen W → IsOpen (X.pr p '' (W ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1))) := fun W hW => MultiDisks.isOpen_image _ (hW.inter MultiDisks.isOpen_dom) fun q hq => hq.2
  have hc : X.pr p '' (Tᶜ ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) = (X.pr p '' (T ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)))ᶜ := by
    ext ζ
    obtain ⟨y, hy, rfl⟩ := X.exists_pr p ζ
    rw [mem_compl_iff, key y hy]
    refine ⟨?_, fun h => ⟨y, ⟨h, hy⟩, rfl⟩⟩
    rintro ⟨y', ⟨h1, h2⟩, h3⟩ h4
    exact h1 (mem_of_proj_eq X.hB (X.𝓕.agrees_parO p) hW hy h2 h3.symm h4)
  have hW' : IsClopen (X.pr p '' (T ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1))) := ⟨isOpen_compl_iff.1 (hc ▸ ho _ hT.compl.isOpen), ho _ hT.isOpen⟩
  exact (trivial_iff_glued hp ha hT hW' key).2 (fun y hy => hy) _ ⟨y, ⟨ht, cyl_mem_dom hp hr ht⟩, rfl⟩

/-- **Only the points over trivial cylinders lie on trivial cylinders**, if the parts of `Ψ(p)` have the areas of the parts of `B`. Nothing is assumed about `r`. -/
theorem trivial_of_pr [CompactSpace Q] {p : X.Sp 0} (hp : p ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (X.glued p hp).data.u) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1))
    (h : (X.glued p hp).data.IsTrivialCyl (X.pr p y)) : X.B.IsTrivialCyl y := by
  have hT : IsClopen {ζ | (X.glued p hp).data.IsTrivialCyl ζ} := BuildingData.isClopen_trivialCyl
  obtain ⟨W, hW, h1⟩ := exists_clopen_lift (X.𝓕.agrees_parO p) hT
  exact (trivial_iff_glued hp ha hW hT fun y hy => h1 y hy).1 (fun _ h => h) y ((h1 y hy).1 h)

end ChartData

/-- **The pieces of `Ψ(p)` for `r = 0` are the ones over the pieces of `B`.** -/
theorem PieceSystem.exists_eq_pieceAt [CompactSpace Q] {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L} {D : PreChart δ B hB L R}
    {𝒥 : Type} (𝔓 : PieceSystem hB 𝒥) {β : ℝ → ℝ} {hβ : IsCutoff β} (S : D.Dom hβ) {p : (D.chart S).Sp 0} (hp : p ∈ (D.chart S).O) (ha : SameAreas (D.𝓕.agrees_parO p) H B.u ((D.chart S).glued p hp).data.u) (hr : ∀ m, p.1.1 m = 0)
    [((D.chart S).glued p hp).Partition] (c : ((D.chart S).glued p hp).floorPieces) :
    ∃ b, ∀ c' : ((D.chart S).glued p hp).floorPieces, pieceSet c' = ChartData.pr (X := D.chart S) p '' (range (𝔓.e b) ∩ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1)) → c' = c := by
  obtain ⟨y, hy, hyc⟩ := ChartData.exists_pr (X := D.chart S) p (pieceBase c)
  have h1 : ¬ B.IsTrivialCyl y := fun h => pieceBase_not c (hyc ▸ ChartData.trivial_pr (X := D.chart S) hp ha hr h)
  obtain ⟨b, z, rfl⟩ := 𝔓.cover y h1
  refine ⟨b, fun c' hc' => ?_⟩
  by_contra h2
  exact disjoint_left.1 (pieceSet_disjoint h2) (hc'.superset ⟨_, ⟨⟨z, rfl⟩, hy⟩, hyc⟩) (pieceBase_mem_pieceSet c)

/-! ## 2. Values of forms -/

/-- **The value of a form at a point `[y]`**, in the coordinates `Φ`: a bounded linear map `Λ` on the forms before gluing, with `Λ ξ = \hat Φ ∘ e` whenever `ξ` is given at `y` by `e`. -/
theorem ChartData.exists_eval {X : ChartData δ} (hX : IsProperEmbedding E X.L.emb) {ι : Type} [Fintype ι] (Φ : Q → ι → ℝ) (p : X.Sp 0) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) (q : Q) :
    ∃ Λ : X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ), ∀ (ξ : X.Fm 0) (e : E2 →L[ℝ] ℝ × E),
      (∀ w, evF 0 y ξ (shiftJ (NodedSurface.sigma X.Y).j (MultiDisks.withK (X.str p)).j y w) = embC X.L.emb J.Jtilde q (e (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y w))) → Λ ξ = hatV E Φ q ∘L e := by
  obtain ⟨D', hD'⟩ := (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y).toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (MultiDisks.D_bijective (X.𝓕.agrees_parO p) hy).2)
  obtain ⟨l, hl⟩ := (hatV E X.L.emb q).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (hX.hatV_injective q))
  let D₁ : E2 →L[ℝ] E2 := LinearMap.toContinuousLinearMap D'
  let l₁ : ℝ × RN X.N →L[ℝ] ℝ × E := LinearMap.toContinuousLinearMap l
  let A : Cx (RN X.N) →L[ℝ] ℝ × (ι → ℝ) := (hatV E Φ q).comp (l₁.comp (ContinuousLinearMap.fst ℝ _ _))
  let M : E2 →L[ℝ] E2 := (shiftJ (NodedSurface.sigma X.Y).j (MultiDisks.withK (X.str p)).j y).comp D₁
  refine ⟨(ContinuousLinearMap.precomp (ℝ × (ι → ℝ)) M).comp ((ContinuousLinearMap.postcomp E2 A).comp (evF 0 y)), fun ξ e h => ContinuousLinearMap.ext fun v => ?_⟩
  change hatV E Φ q (l (evF 0 y ξ (shiftJ (NodedSurface.sigma X.Y).j (MultiDisks.withK (X.str p)).j y (D' v))).1) = hatV E Φ q (e v)
  rw [h, embC_apply]
  have h1 : MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y (D' v) = v := DFunLike.congr_fun hD' v
  rw [h1]
  exact congrArg _ (DFunLike.congr_fun hl (e v))

end SFT
