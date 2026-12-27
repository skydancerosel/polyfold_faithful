import SFT.Perturbation.DecompositionRadii
import SFT.Perturbation.DecompositionDiscs

/-!
# The depth in the normalized discs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.7.

* `exists_bigDiscChart`: the discs `|h_z| < 1` of a chart at the free punctures, as holomorphic coordinates of the members.
* **`exists_normRadius`**: let the class of coordinates `d` have the local form near the centre of `X`. For members `q` near the centre, large `σ`, and every coordinate `φ` at `[z]` of the class `d`, normalized with the scale `σ`, with values in all of `{|w| < 1}`:
  the disc `{|φ| < 1}` is small, and `½ e^σ |h_z| ≤ |φ| ≤ 2 e^σ |h_z|` on it.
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

attribute [local instance] marksFintype

/-- **The discs `|h_z| < 1` of the chart** are holomorphic coordinates of all members. -/
theorem exists_bigDiscChart (p : X.Sp 0) {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) :
    ∃ φ : OpenPartialHomeomorph (surf X p).S ℂ, (surf X p).IsHolChart φ (X.pr p z) ∧ φ.target = ball 0 1 ∧ (∀ w, φ.symm w = X.pr p ((X.𝓕.𝔅.free z hz).symm w)) ∧
      ∀ y ∈ (X.𝓕.𝔅.free z hz).source, ‖X.𝓕.𝔅.free z hz y‖ < 1 → φ (X.pr p y) = X.𝓕.𝔅.free z hz y := by
  have : Nonempty (NodedSurface.sigma X.Y).S := ⟨z⟩
  have : Nonempty (NodedSurface.sigma fun c => (markedPieces X.B X.P c).X).S := ⟨z⟩
  have hh := X.𝓕.𝔅.free_hol z hz
  set U : Set (NodedSurface.sigma X.Y).S := (X.𝓕.𝔅.free z hz).source ∩ X.𝓕.𝔅.free z hz ⁻¹' ball 0 1 with hU
  have hUo : IsOpen U := (X.𝓕.𝔅.free z hz).isOpen_inter_preimage isOpen_ball
  have hsub : U ⊆ (X.𝓕.𝔅.free z hz).symm '' closedBall 0 1 := fun y hy => ⟨_, ball_subset_closedBall hy.2, (X.𝓕.𝔅.free z hz).left_inv hy.1⟩
  have hUJ : ∀ y ∈ U, ((X.𝓕.S.G y.1).𝔡.j (X.𝓕.parO p y.1).1.2).J y.2 = (X.Y y.1).j.J y.2 := fun y hy =>
    X.𝓕.free_agrees z hz y.1 y.2 (hsub hy) _ ((X.𝓕.T.F y.1).v_mem (X.𝓕.parO p y.1))
  have hUc : U ⊆ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1) := hsub.trans (MultiDisks.subset_core_of_disjoint (X.𝓕.𝔅.free_nodal z hz))
  have hzU : z ∈ U := ⟨hh.1, by rw [mem_preimage, hh.2.1]; exact mem_ball_self one_pos⟩
  set φ₁ := (X.𝓕.𝔅.free z hz).restrOpen U hUo with hφ₁
  have hs : φ₁.source = U := (OpenPartialHomeomorph.restrOpen_source _ _ _).trans (inter_eq_right.2 inter_subset_left)
  have h1 : (NodedSurface.sigma X.Y).IsHolChart φ₁ z := ⟨hs ▸ hzU, hh.2.1, fun y hy => hh.2.2 y (hs ▸ hy : y ∈ U).1⟩
  have h2 := MultiDisks.isHolChart_withK (k := fun c => (X.𝓕.S.G c).𝔡.j (X.𝓕.parO p c).1.2) h1 fun y hy => hUJ y (hs ▸ hy)
  refine ⟨_, MultiDisks.pushChart_isHolChart (X.𝓕.agrees_parO p) (hUc hzU) h2, ?_, fun w => rfl, fun y hy hy1 => ?_⟩
  · ext w
    constructor
    · rintro ⟨h3, -⟩
      have h4 : φ₁.symm w ∈ U := hs ▸ φ₁.map_target h3
      have h5 : φ₁ (φ₁.symm w) = w := φ₁.right_inv h3
      have h6 : φ₁ (φ₁.symm w) ∈ ball (0 : ℂ) 1 := h4.2
      rwa [h5] at h6
    · intro hw
      have h3 : w ∈ (X.𝓕.𝔅.free z hz).target := X.𝓕.𝔅.free_target z hz (ball_subset_closedBall hw)
      have h4 : (X.𝓕.𝔅.free z hz).symm w ∈ U := ⟨(X.𝓕.𝔅.free z hz).map_target h3, by rw [mem_preimage, (X.𝓕.𝔅.free z hz).right_inv h3]; exact hw⟩
      refine ⟨?_, hUc h4⟩
      have h5 : φ₁ ((X.𝓕.𝔅.free z hz).symm w) = w := (X.𝓕.𝔅.free z hz).right_inv h3
      rw [← h5]; exact φ₁.map_source (hs ▸ h4)
  · exact MultiDisks.pushChart_proj (X.𝓕.agrees_parO p) (hUc ⟨hy, mem_ball_zero_iff.2 hy1⟩)

/-- **The local form gives a uniform bound**: a radius on which the functions `G` are defined and almost constant, for members near the centre. -/
theorem exists_uniform_form {z : (NodedSurface.sigma X.Y).S} {hz : z ∈ X.B.neg ∪ X.B.pos} {d : DiscFam δ} (h : HasDiscForm X X.center hz d) :
    ∃ ρ₀ > 0, ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 ρ₀) ∧ (∀ ζ ∈ ball (0 : ℂ) ρ₀, ‖G ζ - G 0‖ ≤ Real.log 2) ∧ Reads X p hz (d (X.glued p hp)) fun ζ => ζ * Complex.exp (G ζ) := by
  obtain ⟨m, K, 𝒰, l, G, a1, a2, a3, a4, a5, a6⟩ := h
  have t : Tendsto (fun p : X.Sp 0 => l (X.𝓕.famPar p) (uOf p)) (𝓝 X.center) (𝓝 (l (X.𝓕.famPar X.center) (uOf X.center))) :=
    (a3.contDiffAt le_rfl (Change.isFam_uOf X a1 X.center_mem) a4).continuousAt
  have hl : 0 < Real.log 2 / 2 := half_pos (Real.log_pos one_lt_two)
  have h1 := a5.holo.and (a5.continuousAt.eventually (ball_mem_nhds _ hl))
  rw [nhds_prod_eq] at h1
  obtain ⟨P, hP, P', hP', h2⟩ := Filter.eventually_prod_iff.1 h1
  obtain ⟨ρ₀, h3, h4⟩ := Metric.eventually_nhds_iff_ball.1 hP'
  refine ⟨ρ₀, h3, ?_⟩
  filter_upwards [a6, t.eventually hP] with p e1 e2 hp
  refine ⟨fun ζ => G (l (X.𝓕.famPar p) (uOf p), ζ), fun ζ hζ => (h2 e2 (h4 ζ hζ)).1.differentiableWithinAt, fun ζ hζ => ?_, e1 hp⟩
  have h5 := mem_ball.1 (h2 e2 (h4 ζ hζ)).2
  have h6 := mem_ball.1 (h2 e2 (h4 0 (mem_ball_self h3))).2
  rw [← dist_eq_norm]
  exact ((dist_triangle_right _ _ _).trans_lt (add_lt_add h5 h6)).le.trans_eq (add_halves _)

/-- **The discs of the normalized coordinates.** For members `p` near the centre and large `σ`, a coordinate `φ` at the free puncture `[z]`, of the class `d` and normalized with the scale `σ`, with `{|w| < 1}` in its range: the point with `φ = w` is `[h_z⁻¹(ζ)]` with `½ e^σ |ζ| ≤ |w| ≤ 2 e^σ |ζ|`, `|ζ| < ρ₁`. -/
theorem exists_normRadius {z : (NodedSurface.sigma X.Y).S} {hz : z ∈ X.B.neg ∪ X.B.pos} {d : DiscFam δ} (h : HasDiscForm X X.center hz d) :
    ∃ ρ₀ > 0, ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, ∀ ρ₁ < ρ₀, ∀ σ : ℝ, 2 ≤ Real.exp σ * ρ₁ → ∀ (φ : OpenPartialHomeomorph (X.glued p hp).dom.S ℂ) (hφ : (X.glued p hp).dom.IsHolChart φ (X.pr p z)),
      CoordAt.ofChart hφ ∈ normDiscs X d σ p hp (X.pr p z) → ball 0 1 ⊆ φ.target →
        ∀ w ∈ ball (0 : ℂ) 1, ∃ ζ : ℂ, ‖ζ‖ < ρ₁ ∧ ‖ζ‖ < 1 ∧ φ.symm w = X.pr p ((X.𝓕.𝔅.free z hz).symm ζ) ∧ Real.exp σ * ‖ζ‖ ≤ 2 * ‖w‖ ∧ ‖w‖ ≤ 2 * Real.exp σ * ‖ζ‖ := by
  obtain ⟨ρ₀, h0, h1⟩ := exists_uniform_form h
  refine ⟨min ρ₀ 1, lt_min h0 one_pos, h1.mono fun p h2 hp ρ₁ hρ σ hσ φ hφ hN ht w hw => ?_⟩
  obtain ⟨G, g1, g2, k, hk, hk'⟩ := h2 hp
  obtain ⟨hd, hlim⟩ := hN
  obtain ⟨χ, c1, c2, c3, c4⟩ := exists_bigDiscChart p hz
  obtain ⟨c, hc, he⟩ := DiscAt.mk_eq.1 (hd.symm.trans hk)
  have hh := X.𝓕.𝔅.free_hol z hz
  have hpr : Tendsto (X.pr p) (𝓝 z) (𝓝 (X.pr p z)) := MultiDisks.continuousAt_proj _ (MultiDisks.core_subset_dom (free_mem_core hz p))
  have hsm : ∀ᶠ y in 𝓝 z, y ∈ (X.𝓕.𝔅.free z hz).source ∧ ‖X.𝓕.𝔅.free z hz y‖ < 1 := by
    filter_upwards [(X.𝓕.𝔅.free z hz).open_source.mem_nhds hh.1, (tendsto_chart hh).eventually (ball_mem_nhds (0 : ℂ) one_pos)] with y a b using ⟨a, mem_ball_zero_iff.1 b⟩
  -- the coordinate in the disc of the chart
  have e1 : ∀ᶠ y in 𝓝 z, φ (X.pr p y) = c * (X.𝓕.𝔅.free z hz y * Complex.exp (G (X.𝓕.𝔅.free z hz y))) := by
    filter_upwards [hpr.eventually he, hk'] with y a b
    exact a.trans (congrArg (c * ·) b)
  have e2 : ‖c‖ * Real.exp (G 0).re = Real.exp σ := by
    have := neBot_nhdsNE_surface z
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] z) (f := fun y => ‖c‖ * Real.exp (G (X.𝓕.𝔅.free z hz y)).re) ?_ (hlim z hz rfl) ?_
    · have a1 : ContinuousAt G 0 := (g1.differentiableAt (ball_mem_nhds _ h0)).continuousAt
      have a2 : Tendsto (fun y => G (X.𝓕.𝔅.free z hz y)) (𝓝 z) (𝓝 (G 0)) := a1.tendsto.comp (tendsto_chart hh)
      exact (((Real.continuous_exp.comp Complex.continuous_re).tendsto _).comp a2 |>.const_mul ‖c‖).mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds e1, free_ne_zero hz] with y a b
      change _ = ‖φ (X.pr p y)‖ / _
      rw [a, norm_mul, norm_mul, Complex.norm_exp]
      have := norm_pos_iff.2 b
      field_simp
  have hlow : ∀ ζ ∈ ball (0 : ℂ) ρ₀, Real.exp σ / 2 * ‖ζ‖ ≤ ‖c * (ζ * Complex.exp (G ζ))‖ ∧ ‖c * (ζ * Complex.exp (G ζ))‖ ≤ 2 * Real.exp σ * ‖ζ‖ := fun ζ hζ => by
    have a1 := (Complex.abs_re_le_norm _).trans (g2 ζ hζ)
    rw [Complex.sub_re, abs_le] at a1
    have a2 : ‖c * (ζ * Complex.exp (G ζ))‖ = Real.exp σ * Real.exp ((G ζ).re - (G 0).re) * ‖ζ‖ := by
      rw [norm_mul, norm_mul, Complex.norm_exp, ← e2, mul_assoc ‖c‖, ← Real.exp_add]; ring_nf
    have a3 : Real.exp ((G ζ).re - (G 0).re) ≤ 2 := (Real.exp_le_exp.2 a1.2).trans_eq (Real.exp_log two_pos)
    have a4 : 1 / 2 ≤ Real.exp ((G ζ).re - (G 0).re) := le_trans (by rw [Real.exp_neg, Real.exp_log two_pos, one_div]) (Real.exp_le_exp.2 a1.1)
    have a5 := Real.exp_pos σ
    rw [a2]
    constructor <;> refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _) <;> nlinarith
  have hgerm : ∀ᶠ x in 𝓝 (X.pr p z), φ x = c * (χ x * Complex.exp (G (χ x))) := by
    have a1 : ∀ᶠ y in 𝓝 z, φ (X.pr p y) = c * (χ (X.pr p y) * Complex.exp (G (χ (X.pr p y)))) := by
      filter_upwards [e1, hsm] with y a b
      rw [a, c4 y b.1 b.2]
    filter_upwards [(tendsto_chart c1).eventually ((tendsto_chart_symm hh).eventually a1), eventually_left_inv c1] with x a b
    have key : ∀ x' : (surf X p).S, x' = x → φ x' = c * (χ x' * Complex.exp (G (χ x'))) → φ x = c * (χ x * Complex.exp (G (χ x))) := by rintro _ rfl h; exact h
    exact key _ ((c3 _).symm.trans b) a
  have hρ1 : ρ₁ < 1 := hρ.trans_le (min_le_right _ _)
  have h3 := symm_mem_disc c1 hφ ht (ρ₀ := ρ₀) (ρ₁ := ρ₁) (c := Real.exp σ / 2) (half_pos (Real.exp_pos σ)) (hρ.trans_le (min_le_left _ _)) (by linarith) (by rw [c2]; exact closedBall_subset_ball hρ1)
    (g := fun ζ => c * (ζ * Complex.exp (G ζ))) ((differentiableOn_id.mul g1.cexp).const_mul c) (fun ζ hζ => (hlow ζ hζ).1) hgerm w hw
  obtain ⟨b1, b2, b3⟩ := h3
  have b4 := hlow _ (mem_ball_zero_iff.2 (b2.trans (hρ.trans_le (min_le_left _ _))))
  rw [b3] at b4
  have key : ∀ t : ℝ, Real.exp σ / 2 * t ≤ ‖w‖ → Real.exp σ * t ≤ 2 * ‖w‖ := fun t ht => by linarith
  exact ⟨χ (φ.symm w), b2, b2.trans hρ1, (χ.left_inv b1).symm.trans (c3 _), key _ b4.1, b4.2⟩

end SFT.Perturbation
