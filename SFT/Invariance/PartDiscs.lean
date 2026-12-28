import SFT.Invariance.UnionForms
import SFT.Invariance.SphereParts
import SFT.Perturbation.SameShapeData
import SFT.Perturbation.DiscField

/-!
# The normalized coordinates of a building and of its parts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and §18.3.

Let `C` be a part of `B`, with compatible charts at `B` and `C`, and let `Φ : Ψ(p)|_W ≅ Ψ'(q)` be the isomorphism `[e(y)] ↦ [y]` of the part of a member with a member of the chart at the part.

* `PreChart.Part.PieceIso.incl_symm`: the inclusion of the part in the coordinates `[y]`.
* **`PreChart.Part.PieceIso.mem_pullDiscs`**: a coordinate of `normDiscs` at a free puncture of `Ψ(p)` which lies on the part gives a coordinate of `normDiscs` at the free puncture of `Ψ'(q)`, for the same scale `σ`, if the classes of discs of the two buildings correspond.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Building ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

namespace PreChart.Part

variable [T2Space Q] [HasProperEmbedding E Q] {δ : WeightSequence J} {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}
  {D : PreChart δ B hB L R} {hC : C.IsBuilding 3 (δ.δ 0).δ} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC e)
  {β : ℝ → ℝ} {hβ : GWMemoir.Neck.IsCutoff β} {S : D.Dom hβ} {S' : 𝔮.D'.Dom hβ}

/-- **Near a free puncture the discs of the family are those of `B`.** -/
theorem eventually_free {z : (NodedSurface.sigma Y').S} (hz : z ∈ C.neg ∪ C.pos) (hz' : e z ∈ B.neg ∪ B.pos) : ∀ᶠ y in 𝓝 z, D.𝓕.𝔅.free (e z) hz' (e y) = 𝔮.D'.𝓕.𝔅.free z hz y := by
  have h1 := 𝔮.D'.𝓕.𝔅.free_hol z hz
  have h2 : ∀ w ∈ closedBall (0 : ℂ) 1, e ((𝔮.D'.𝓕.𝔅.free z hz).symm w) = (D.𝓕.𝔅.free (e z) hz').symm w := fun w hw => by
    have h3 := 𝔮.restr.disc z (Or.inl (by rcases hz with h | h; exacts [Or.inr (Or.inl h), Or.inl (Or.inl h)])) w hw
    rwa [chart_free hz, chart_free hz'] at h3
  have h4 : ∀ᶠ y in 𝓝 z, 𝔮.D'.𝓕.𝔅.free z hz y ∈ closedBall (0 : ℂ) 1 := by
    have h5 := (𝔮.D'.𝓕.𝔅.free z hz).continuousAt h1.1
    refine h5.eventually (closedBall_mem_nhds_of_mem ?_)
    rw [h1.2.1]; exact mem_ball_self one_pos
  filter_upwards [h4, (𝔮.D'.𝓕.𝔅.free z hz).open_source.mem_nhds h1.1] with y h5 h6
  have h7 := h2 _ h5
  rw [(𝔮.D'.𝓕.𝔅.free z hz).left_inv h6] at h7
  rw [h7, (D.𝓕.𝔅.free (e z) hz').right_inv (D.𝓕.𝔅.free_target _ hz' h5)]

include 𝔮 hB in
/-- The free punctures of the part are free punctures of `B`, if `B` has one floor. -/
theorem mem_free (h0 : B.top = 0) {z : (NodedSurface.sigma Y').S} (hz : z ∈ C.neg ∪ C.pos) : e z ∈ B.neg ∪ B.pos := by
  have hi : ∀ a b, ¬ B.IsIface a b := (hB.isFlat h0).not_isIface
  rcases hz with h | h
  · exact Or.inl (((𝔮.hR.negAll z).2 (Or.inl h)).resolve_right fun ⟨w, hw⟩ => hi _ _ hw)
  · exact Or.inr (((𝔮.hR.posAll z).2 (Or.inl h)).resolve_right fun ⟨w, hw⟩ => hi _ _ hw)

namespace PieceIso

variable {𝔮} {p : (D.chart S).Sp 0} {q : (𝔮.D'.chart S').Sp 0} (P : 𝔮.PieceIso S S' p q)

theorem incl_symm {y : (NodedSurface.sigma Y').S} (hy : y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar q.1)) : (ChartData.glued p P.hp).dom.incl P.hW.clopen (P.Φ.φ.symm.φ (ChartData.pr (X := 𝔮.D'.chart S') q y)) = ChartData.pr (X := D.chart S) p (e y) := P.inc_pr hy

open Perturbation in
/-- **The normalized coordinates at the free punctures of a part are the restrictions of those of the building.** -/
theorem mem_pullDiscs (h0 : B.top = 0) {V : Set (Building H 3 (δ.δ 0).δ)} {d d' : DiscFam δ} (hd' : Natural V d') (hV : (ChartData.glued p P.hp).restrict le_rfl (δ.δ 0).pos P.hW ∈ V) {σ : ℝ}
    {x : ((ChartData.glued p P.hp).restrict le_rfl (δ.δ 0).pos P.hW).dom.S} (hx : x ∈ ((ChartData.glued p P.hp).restrict le_rfl (δ.δ 0).pos P.hW).data.neg ∪ ((ChartData.glued p P.hp).restrict le_rfl (δ.δ 0).pos P.hW).data.pos)
    (hdd : DiscAlong ((ChartData.glued p P.hp).dom.incl P.hW.clopen) x (d' _ x) (d _ ((ChartData.glued p P.hp).dom.incl P.hW.clopen x)))
    {h : CoordAt ((ChartData.glued p P.hp).restrict le_rfl (δ.δ 0).pos P.hW).dom x} {h' : CoordAt (ChartData.glued p P.hp).dom ((ChartData.glued p P.hp).dom.incl P.hW.clopen x)} (hh' : h' ∈ normDiscs (D.chart S) d σ p P.hp _)
    (hh : ∀ᶠ y in 𝓝 x, h.1 y = h'.1 ((ChartData.glued p P.hp).dom.incl P.hW.clopen y)) :
    h ∈ pullDiscs P.Φ (normDiscs (𝔮.D'.chart S') d' σ q P.hq) x := by
  have hi : Continuous ((ChartData.glued p P.hp).dom.incl P.hW.clopen) := (agree_part P.hW).emb.emb.continuous
  obtain ⟨φ, hφ, he⟩ := h.2
  obtain ⟨φ', a1, a2, -, -⟩ := hφ.push_iso P.Φ.φ
  have hφh : h.1 =ᶠ[𝓝 x] φ := he
  refine ⟨CoordAt.ofChart a1, ⟨?_, fun z hz hzx => ?_⟩, hφh.mono fun y hy => hy.trans (a2 y).symm⟩
  · -- the class of the coordinate
    obtain ⟨k, k', b1, b2, b3⟩ := hdd
    obtain ⟨c, hc, b4⟩ := Perturbation.DiscAt.mk_eq.1 (b2.symm.trans hh'.1)
    have b5 : d' _ x = Perturbation.DiscAt.mk h := b1.trans (Perturbation.DiscAt.mk_eq.2 ⟨c, hc, by
      filter_upwards [b3, hh, (hi.tendsto x).eventually b4] with y c1 c2 c3
      exact c1.symm.trans (c3.trans (congrArg (c * ·) c2.symm))⟩)
    have b6 := hd' _ _ P.Φ hV x hx
    obtain ⟨g, hg⟩ := Quotient.exists_rep (d' (ChartData.glued q P.hq) (P.Φ.φ.φ x))
    have hg : Perturbation.DiscAt.mk g = d' (ChartData.glued q P.hq) (P.Φ.φ.φ x) := hg
    rw [← hg, b5] at b6
    obtain ⟨c', hc', b7⟩ := Perturbation.DiscAt.mk_eq.1 (show Perturbation.DiscAt.mk (CoordAt.pull P.Φ.φ g) = Perturbation.DiscAt.mk h from b6)
    refine hg.symm.trans (Perturbation.DiscAt.mk_eq.2 ⟨c', hc', ?_⟩)
    have t : Tendsto P.Φ.φ.symm.φ (𝓝 (P.Φ.φ.φ x)) (𝓝 x) := by
      have h1 : P.Φ.φ.symm.φ (P.Φ.φ.φ x) = x := P.Φ.φ.symm_φ_apply x
      have h2 := P.Φ.φ.symm.φ.continuous.tendsto (P.Φ.φ.φ x)
      rwa [h1] at h2
    filter_upwards [t.eventually b7, t.eventually hφh] with y c1 c2
    have e1 : P.Φ.φ.φ (P.Φ.φ.symm.φ y) = y := P.Φ.φ.φ_symm_apply y
    have c3 : g.1 (P.Φ.φ.φ (P.Φ.φ.symm.φ y)) = c' * h.1 (P.Φ.φ.symm.φ y) := c1
    rw [e1, c2, ← a2, e1] at c3
    exact c3
  · -- the leading coefficient
    have hz' := 𝔮.mem_free h0 hz
    have hdom : ∀ᶠ y in 𝓝 z, y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar q.1) := MultiDisks.isOpen_dom.mem_nhds (MultiDisks.core_subset_dom (free_mem_core (X := 𝔮.D'.chart S') hz q))
    have hx' : ChartData.pr (X := D.chart S) p (e z) = (ChartData.glued p P.hp).dom.incl P.hW.clopen x := by
      rw [← P.incl_symm hdom.self_of_nhds, hzx]
      exact congrArg _ (P.Φ.φ.symm_φ_apply x)
    have h1 := hh'.2 (e z) hz' hx'
    have hem := 𝔮.hR.emb
    have h2 : Tendsto e (𝓝[≠] z) (𝓝[≠] (e z)) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hem.emb.continuous.continuousAt.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun y hy h => hy (hem.injective h))
    refine (h1.comp h2).congr' ?_
    have t : Tendsto (fun y => P.Φ.φ.symm.φ (ChartData.pr (X := 𝔮.D'.chart S') q y)) (𝓝 z) (𝓝 x) := by
      have h3 : P.Φ.φ.symm.φ (ChartData.pr (X := 𝔮.D'.chart S') q z) = x := by rw [hzx]; exact P.Φ.φ.symm_φ_apply x
      have h4 : ContinuousAt (ChartData.pr (X := 𝔮.D'.chart S') q) z := MultiDisks.continuousAt_proj _ hdom.self_of_nhds
      have h5 := P.Φ.φ.symm.φ.continuous.continuousAt.comp h4
      exact h3 ▸ h5.tendsto
    filter_upwards [nhdsWithin_le_nhds (𝔮.eventually_free hz hz'), nhdsWithin_le_nhds hdom, nhdsWithin_le_nhds (t.eventually hh), nhdsWithin_le_nhds (t.eventually hφh)] with y c1 c2 c3 c4
    have e1 : P.Φ.φ.φ (P.Φ.φ.symm.φ (ChartData.pr (X := 𝔮.D'.chart S') q y)) = ChartData.pr (X := 𝔮.D'.chart S') q y := P.Φ.φ.φ_symm_apply _
    have c5 : h.1 (P.Φ.φ.symm.φ (ChartData.pr (X := 𝔮.D'.chart S') q y)) = h'.1 (ChartData.pr (X := D.chart S) p (e y)) := c3.trans (congrArg h'.1 (P.incl_symm c2))
    rw [c4, ← a2, e1] at c5
    change ‖h'.1 (ChartData.pr (X := D.chart S) p (e y))‖ / ‖D.𝓕.𝔅.free (e z) hz' (e y)‖ = ‖φ' (ChartData.pr (X := 𝔮.D'.chart S') q y)‖ / ‖𝔮.D'.𝓕.𝔅.free z hz y‖
    rw [c1, c5]

end PieceIso

end PreChart.Part

end SFT
