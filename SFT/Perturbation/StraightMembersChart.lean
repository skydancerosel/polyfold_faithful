import SFT.Perturbation.StraightMembersDec
import SFT.Perturbation.DecompositionChart
import SFT.Perturbation.DecompositionDiscs
import SFT.Perturbation.UniqueSurfacesShape
import SFT.Building.PiecesNearWalkSupport

/-!
# Coordinates at the free punctures of a member of a chart

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 12.

Let `h_w` be the coordinates of the chart at the free punctures `w`, and `g_w` a change of the coordinate. `ScaledCharts`: the charts `g_w(h_w)/ρ` of the glued surface of a member.

* `exists_scaledCharts`: they exist. `ScaledCharts.isDiscs`: the discs `|φ| < 1` are disjoint discs. `ScaledCharts.clean`: they contain no special point besides the centre.
* `ScaledCharts.mem_normDiscs`: if `g_w` is the normalized coordinate of a field of discs, up to a constant factor, then the charts with `ρ = e^{-σ}` are normalized with the scale `σ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {X : ChartData δ}

/-- The points of the discs at the free punctures lie in the core. -/
theorem disc_mem_core (p : X.Sp 0) {w : (NodedSurface.sigma X.Y).S} (hw : w ∈ X.B.neg ∪ X.B.pos) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) : (X.𝓕.𝔅.free w hw).symm ζ ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1) :=
  MultiDisks.subset_core_of_disjoint (X.𝓕.𝔅.free_nodal w hw) ⟨ζ, mem_closedBall_zero_iff.2 hζ, rfl⟩

/-- The discs at the free punctures are disjoint in the glued surface. -/
theorem disc_disjoint (p : X.Sp 0) {w w' : (NodedSurface.sigma X.Y).S} (hw : w ∈ X.B.neg ∪ X.B.pos) (hw' : w' ∈ X.B.neg ∪ X.B.pos) {ζ ζ' : ℂ} (hζ : ‖ζ‖ ≤ 1) (hζ' : ‖ζ'‖ ≤ 1)
    (h : X.pr p ((X.𝓕.𝔅.free w hw).symm ζ) = X.pr p ((X.𝓕.𝔅.free w' hw').symm ζ')) : w = w' ∧ ζ = ζ' := by
  have h1 := MultiDisks.injOn_core _ (disc_mem_core p hw hζ) (disc_mem_core p hw' hζ') h
  obtain rfl : w = w' := by
    by_contra hne
    exact Set.disjoint_left.1 (X.𝓕.𝔅.free_disjoint w hw w' hw' hne) ⟨ζ, mem_closedBall_zero_iff.2 hζ, rfl⟩ ⟨ζ', mem_closedBall_zero_iff.2 hζ', h1.symm⟩
  refine ⟨rfl, ?_⟩
  have h2 := congrArg (X.𝓕.𝔅.free w hw) h1
  rwa [(X.𝓕.𝔅.free w hw).right_inv (X.𝓕.𝔅.free_target w hw (mem_closedBall_zero_iff.2 hζ)), (X.𝓕.𝔅.free w hw).right_inv (X.𝓕.𝔅.free_target w hw (mem_closedBall_zero_iff.2 hζ'))] at h2

/-- **The change of the coordinates** at the free punctures: homeomorphisms `g_w` of the plane with the inverses `g'_w`, holomorphic on `{|g_w| < ρ}`, which is contained in the unit disc. -/
structure CoordChange (X : ChartData δ) (g g' : (NodedSurface.sigma X.Y).S → ℂ → ℂ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  cont : ∀ w, Continuous (g w)
  cont' : ∀ w, Continuous (g' w)
  left : ∀ w ζ, g' w (g w ζ) = ζ
  right : ∀ w ζ, g w (g' w ζ) = ζ
  zero : ∀ w, g w 0 = 0
  diff : ∀ w ζ, ‖g w ζ‖ < ρ → ‖ζ‖ < 1 ∧ DifferentiableAt ℂ (g w) ζ

/-- The charts `g_w(h_w)/ρ` at the free punctures of the member `p`. -/
def ScaledCharts (p : X.Sp 0) (hp : p ∈ X.O) (g g' : (NodedSurface.sigma X.Y).S → ℂ → ℂ) (ρ : ℝ) (φ : (X.glued p hp).dom.S → OpenPartialHomeomorph (X.glued p hp).dom.S ℂ) : Prop :=
  ∀ w (hw : w ∈ X.B.neg ∪ X.B.pos), (X.glued p hp).dom.IsHolChart (φ (X.pr p w)) (X.pr p w) ∧ (φ (X.pr p w)).source = {x | ∃ ζ, ‖g w ζ‖ < ρ ∧ X.pr p ((X.𝓕.𝔅.free w hw).symm ζ) = x} ∧
    (∀ ζ, ‖g w ζ‖ < ρ → φ (X.pr p w) (X.pr p ((X.𝓕.𝔅.free w hw).symm ζ)) = g w ζ / ρ) ∧ ∀ z, (φ (X.pr p w)).symm z = X.pr p ((X.𝓕.𝔅.free w hw).symm (g' w (ρ * z)))

variable {p : X.Sp 0} (hp : p ∈ X.O) {g g' : (NodedSurface.sigma X.Y).S → ℂ → ℂ} {ρ : ℝ}

/-- The free punctures of a member are the images of those of the centre. -/
theorem mem_free_iff {y : (X.glued p hp).dom.S} : y ∈ (X.glued p hp).data.neg ∪ (X.glued p hp).data.pos ↔ ∃ w ∈ X.B.neg ∪ X.B.pos, X.pr p w = y := by
  constructor
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    exacts [⟨w, .inl hw, rfl⟩, ⟨w, .inr hw, rfl⟩]
  · rintro ⟨w, hw | hw, rfl⟩
    exacts [.inl ⟨w, hw, rfl⟩, .inr ⟨w, hw, rfl⟩]

theorem exists_scaledCharts (hg : CoordChange X g g' ρ) : ∃ φ, ScaledCharts p hp g g' ρ φ := by
  classical
  have ex : ∀ y : (X.glued p hp).dom.S, ∃ φ : OpenPartialHomeomorph (X.glued p hp).dom.S ℂ, ∀ w (hw : w ∈ X.B.neg ∪ X.B.pos), X.pr p w = y → (X.glued p hp).dom.IsHolChart φ (X.pr p w) ∧ φ.source = {x | ∃ ζ, ‖g w ζ‖ < ρ ∧ X.pr p ((X.𝓕.𝔅.free w hw).symm ζ) = x} ∧
      (∀ ζ, ‖g w ζ‖ < ρ → φ (X.pr p ((X.𝓕.𝔅.free w hw).symm ζ)) = g w ζ / ρ) ∧ ∀ z, φ.symm z = X.pr p ((X.𝓕.𝔅.free w hw).symm (g' w (ρ * z))) := fun y => by
    by_cases h : ∃ w, ∃ _ : w ∈ X.B.neg ∪ X.B.pos, X.pr p w = y
    · obtain ⟨w, hw, rfl⟩ := h
      obtain ⟨φ, hφ⟩ := CenterFam.exists_scaledChart (A := X.toFam) p hw hg.pos (hg.cont w) (hg.cont' w) (hg.left w) (hg.right w) (hg.zero w) (hg.diff w)
      refine ⟨φ, fun w' hw' he => ?_⟩
      obtain rfl : w' = w := MultiDisks.injOn_core _ (free_mem_core hw' p) (free_mem_core hw p) he
      exact hφ
    · exact ⟨((X.glued p hp).dom.exists_isHolChart y).choose, fun w hw he => absurd ⟨w, hw, he⟩ h⟩
  choose φ hφ using ex
  exact ⟨φ, fun w hw => hφ _ w hw rfl⟩

namespace ScaledCharts

variable {hp} {φ : (X.glued p hp).dom.S → OpenPartialHomeomorph (X.glued p hp).dom.S ℂ} (hg : CoordChange X g g' ρ) (h : ScaledCharts p hp g g' ρ φ)
include hg h

/-- The points of the disc `|φ| < 1`. -/
theorem mem_disc {w : (NodedSurface.sigma X.Y).S} (hw : w ∈ X.B.neg ∪ X.B.pos) {y : (X.glued p hp).dom.S} : (y ∈ (φ (X.pr p w)).source ∧ ‖φ (X.pr p w) y‖ < 1) ↔ ∃ ζ, ‖g w ζ‖ < ρ ∧ X.pr p ((X.𝓕.𝔅.free w hw).symm ζ) = y := by
  obtain ⟨-, h2, h3, -⟩ := h w hw
  constructor
  · rintro ⟨h4, -⟩
    rwa [h2] at h4
  · rintro ⟨ζ, h4, rfl⟩
    refine ⟨h2 ▸ ⟨ζ, h4, rfl⟩, ?_⟩
    rw [h3 ζ h4, norm_div, Complex.norm_real, Real.norm_of_nonneg hg.pos.le, div_lt_one hg.pos]
    exact h4

/-- **The discs at the free punctures.** -/
theorem isDiscs : (endDiscs (K := Unit) (Y := fun _ => (X.glued p hp).dom) fun e => φ e.2).IsDiscs univ {e | e.2 ∈ (X.glued p hp).data.neg ∪ (X.glued p hp).data.pos} where
  sub _ _ := subset_univ _
  lt := by
    rintro ⟨⟨⟩, y⟩ - _ ⟨x, hx, rfl⟩
    exact (congrArg norm (endDiscs_h (Y := fun _ : Unit => (X.glued p hp).dom) (fun e => φ e.2) ⟨(), y⟩ x)).trans_lt hx.2
  onto := by
    rintro ⟨⟨⟩, y⟩ hy z hz
    obtain ⟨w, hw, rfl⟩ := (mem_free_iff hp).1 hy
    have h1 : ‖g w (g' w (ρ * z))‖ < ρ := by
      rw [hg.right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hg.pos.le]
      nlinarith [hg.pos]
    refine ⟨⟨(), X.pr p ((X.𝓕.𝔅.free w hw).symm (g' w (ρ * z)))⟩, ⟨_, (h.mem_disc hg hw).2 ⟨_, h1, rfl⟩, rfl⟩, ?_⟩
    refine (endDiscs_h (Y := fun _ : Unit => (X.glued p hp).dom) (fun e => φ e.2) ⟨(), X.pr p w⟩ _).trans (((h w hw).2.2.1 _ h1).trans ?_)
    rw [hg.right, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hg.pos.ne')]
  inj := by
    rintro ⟨⟨⟩, y⟩ - _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ he
    exact congrArg _ ((φ y).injOn hx.1 hx'.1 ((endDiscs_h (Y := fun _ : Unit => (X.glued p hp).dom) (fun e => φ e.2) ⟨(), y⟩ x).symm.trans (he.trans (endDiscs_h (Y := fun _ : Unit => (X.glued p hp).dom) (fun e => φ e.2) ⟨(), y⟩ x'))))
  disj := by
    rintro ⟨⟨⟩, y⟩ hy ⟨⟨⟩, y'⟩ hy' _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
    obtain rfl : x' = x := eq_of_heq (Sigma.mk.inj he).2
    obtain ⟨w, hw, rfl⟩ := (mem_free_iff hp).1 hy
    obtain ⟨w', hw', rfl⟩ := (mem_free_iff hp).1 hy'
    obtain ⟨ζ, h1, h2⟩ := (h.mem_disc hg hw).1 hx
    obtain ⟨ζ', h3, h4⟩ := (h.mem_disc hg hw').1 hx'
    obtain ⟨rfl, -⟩ := disc_disjoint p hw hw' (hg.diff w ζ h1).1.le (hg.diff w' ζ' h3).1.le (h2.trans h4.symm)
    rfl

/-- **No other special points** lie in the discs. -/
theorem clean {y : (X.glued p hp).dom.S} (hy : y ∈ (X.glued p hp).data.neg ∪ (X.glued p hp).data.pos) {x : (X.glued p hp).dom.S} (hx : x ∈ (X.glued p hp).data.special) (h1 : x ∈ (φ y).source) (h2 : ‖φ y x‖ < 1) : x = y := by
  obtain ⟨w, hw, rfl⟩ := (mem_free_iff hp).1 hy
  obtain ⟨ζ, h3, rfl⟩ := (h.mem_disc hg hw).1 ⟨h1, h2⟩
  have hζ := (hg.diff w ζ h3).1.le
  have hd := MultiDisks.core_subset_dom (disc_mem_core p hw hζ)
  have key : ∀ w' ∈ X.B.neg ∪ X.B.pos, X.pr p w' = X.pr p ((X.𝓕.𝔅.free w hw).symm ζ) → X.pr p ((X.𝓕.𝔅.free w hw).symm ζ) = X.pr p w := fun w' hw' he => by
    have h4 : X.pr p ((X.𝓕.𝔅.free w' hw').symm 0) = X.pr p ((X.𝓕.𝔅.free w hw).symm ζ) := by rw [free_symm_zero]; exact he
    obtain ⟨rfl, -⟩ := disc_disjoint p hw' hw (norm_zero.trans_le zero_le_one) hζ h4
    exact he.symm
  rcases hx with ((hx | hx) | hx) | hx
  · obtain ⟨w', hw', he⟩ := (mem_free_iff hp).1 (Or.inl hx)
    exact key w' hw' he
  · obtain ⟨m, hm, he⟩ := hx
    have h5 : m ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1) := MultiDisks.subset_core_of_disjoint (A := X.B.mark) (fun c x => (X.𝓕.𝔅.node_mark c x).symm) hm
    have h6 := MultiDisks.injOn_core _ h5 (disc_mem_core p hw hζ) he
    exact absurd hm (Set.disjoint_left.1 (X.𝓕.𝔅.free_mark w hw) (h6 ▸ ⟨ζ, mem_closedBall_zero_iff.2 hζ, rfl⟩))
  · obtain ⟨w', hw', he⟩ := (mem_free_iff hp).1 (Or.inr hx)
    exact key w' hw' he
  · obtain ⟨z, hz, h0, he⟩ := (MultiDisks.mem_nodalPts_glued _).1 hx
    have h6 := MultiDisks.injOn_core _ (MultiDisks.mem_core_of_at hz h0) (disc_mem_core p hw hζ) he
    obtain ⟨c, z⟩ := z
    have h7 : (⟨c, z⟩ : (NodedSurface.sigma X.Y).S) ∈ (X.𝓕.𝔅.free w hw).symm '' closedBall 0 1 := by rw [h6]; exact ⟨ζ, mem_closedBall_zero_iff.2 hζ, rfl⟩
    exact (Set.disjoint_left.1 (X.𝓕.𝔅.free_nodal w hw c ⟨z, mem_nodalPts_sigma.1 hz⟩) h7 ⟨z, self_mem_cdisk _ zero_le_one, rfl⟩).elim

/-- **The charts are normalized coordinates of the field of discs**, if `g_w(ζ) = ζ exp(G(ζ) - G(0))` near `0` and `ζ exp G(ζ)` gives the class `d` at the puncture. -/
theorem mem_normDiscs {d : DiscFam δ} {σ : ℝ} (hσ : ρ = Real.exp (-σ)) {w : (NodedSurface.sigma X.Y).S} (hw : w ∈ X.B.neg ∪ X.B.pos) {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (hr : Reads X p hw (d (X.glued p hp)) fun ζ => ζ * Complex.exp (G ζ))
    (hgG : ∀ᶠ ζ in 𝓝 0, g w ζ = ζ * Complex.exp (G ζ - G 0)) : CoordAt.ofChart (h w hw).1 ∈ normDiscs X d σ p hp (X.pr p w) := by
  obtain ⟨c1, c2, c3, c4⟩ := h w hw
  obtain ⟨h', e1, e2⟩ := exists_mem_normDiscs hp hw hG hr σ
  have hh := X.𝓕.𝔅.free_hol w hw
  refine ofChart_mem_normDiscs X d σ p hp w c1 e1 ?_
  have hgρ : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖g w ζ‖ < ρ := ((hg.cont w).norm.tendsto 0).eventually (gt_mem_nhds (by rw [hg.zero, norm_zero]; exact hg.pos))
  -- the equation at the points `[y]`
  have e3 : ∀ᶠ y in 𝓝 w, φ (X.pr p w) (X.pr p y) = h'.1 (X.pr p y) := by
    filter_upwards [e2, eventually_left_inv hh, (tendsto_chart hh).eventually hgG, (tendsto_chart hh).eventually hgρ] with y a1 a2 a3 a4
    have a5 := c3 _ a4
    rw [a2] at a5
    rw [a5, a1, a3, Complex.exp_add, hσ, ← mul_assoc, div_eq_mul_inv, ← Complex.ofReal_inv, ← Real.exp_neg, neg_neg, Complex.ofReal_exp]
  -- every point near `[w]` is such a point
  have e4 : Tendsto (fun x : (X.glued p hp).dom.S => (X.𝓕.𝔅.free w hw).symm (g' w (ρ * φ (X.pr p w) x))) (𝓝 (X.pr p w)) (𝓝 w) := by
    have b1 : Tendsto (fun x => g' w (ρ * φ (X.pr p w) x)) (𝓝 (X.pr p w)) (𝓝 0) := by
      have b0 : Continuous fun z : ℂ => g' w (ρ * z) := (hg.cont' w).comp (continuous_const.mul continuous_id)
      have b2 := b0.tendsto 0
      have b3 : g' w 0 = 0 := by have := hg.left w 0; rwa [hg.zero] at this
      simp only [mul_zero, b3] at b2
      exact b2.comp (tendsto_chart c1)
    exact (tendsto_chart_symm hh).comp b1
  filter_upwards [e4.eventually e3, eventually_left_inv c1] with x a b
  have e := (c4 _).symm.trans b
  exact (congrArg (φ (X.pr p w)) e).symm.trans (a.trans (congrArg h'.1 e))

end ScaledCharts

end SFT.Perturbation
