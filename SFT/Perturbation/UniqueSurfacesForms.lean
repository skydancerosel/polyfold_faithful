import SFT.Perturbation.UniqueSurfacesGiven
import SFT.Perturbation.DecompositionDiscs

/-!
# The coordinates of a decomposition with a given parameter of the discs

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, the parameter of a decomposition.

Near the centre of a chart a field of discs is `ζ exp G_z(λ, ζ)`, `λ = l((ã, v), ũ)`. The normalized coordinates are then `υ e^σ ζ exp(G_z(λ, ζ) - G_z(λ, 0))` with `|υ| = 1`.

* `formDiscs X G l σ q`: the coordinates `υ e^σ ζ exp G_z(l, ζ)`, `|υ| = 1`, at the free punctures of the member `q`.
* `eventually_ratioDiscs`: for large `σ` and `l` near `l₀` they have a bounded ratio to those of the chart.
* `Decomposition.exists_hasGerm`: the germs of the coordinates of an exact decomposition with such coordinates.
* **`exists_discForm`**: the normalized coordinates of a field of discs have this form, with one parameter for all free punctures.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

section Chart

variable (X : ChartData δ) {Λ : Type}

/-- **The coordinates `υ e^σ ζ exp G_z(l, ζ)`, `|υ| = 1`**, in the discs of the chart, at the free punctures `[z]` of the member `q`. -/
def formDiscs (G : (NodedSurface.sigma X.Y).S → Λ × ℂ → ℂ) (l : Λ) (σ : ℝ) (q : X.Sp 0) (hq : q ∈ X.O) (x : (X.glued q hq).dom.S) : Set (CoordAt (X.glued q hq).dom x) :=
  {h | ∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), X.pr q z = x → ∃ υ : ℂ, ‖υ‖ = 1 ∧ ∀ᶠ y in 𝓝 z, h.1 (X.pr q y) = υ * (Real.exp σ : ℝ) * (X.𝓕.𝔅.free z hz y * Complex.exp (G z (l, X.𝓕.𝔅.free z hz y)))}

variable {X} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {G : (NodedSurface.sigma X.Y).S → Λ × ℂ → ℂ} {l₀ : Λ}

/-- A radius on which `G` is defined and small, for parameters near `l₀`. -/
theorem exists_radius_of_form {g : Λ × ℂ → ℂ} (hg : IsHolFam g l₀) (h0 : g (l₀, 0) = 0) : ∃ ρ₀ > 0, ∀ᶠ l in 𝓝 l₀, DifferentiableOn ℂ (fun ζ => g (l, ζ)) (ball 0 ρ₀) ∧ ∀ ζ ∈ ball (0 : ℂ) ρ₀, ‖g (l, ζ)‖ ≤ Real.log 2 := by
  have h1 := hg.holo.and (hg.continuousAt.eventually (ball_mem_nhds _ (Real.log_pos one_lt_two)))
  rw [nhds_prod_eq] at h1
  obtain ⟨P, hP, P', hP', h2⟩ := Filter.eventually_prod_iff.1 h1
  obtain ⟨ρ₀, h3, h4⟩ := Metric.eventually_nhds_iff_ball.1 hP'
  refine ⟨ρ₀, h3, hP.mono fun l hl => ⟨fun ζ hζ => (h2 hl (h4 ζ hζ)).1.differentiableWithinAt, fun ζ hζ => ?_⟩⟩
  have h5 := mem_ball.1 (h2 hl (h4 ζ hζ)).2
  rw [h0, dist_zero_right] at h5; exact h5.le

/-- **The ratio at one free puncture.** -/
theorem ratio_of_form {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) {g : ℂ → ℂ} {ρ₀ : ℝ} (g1 : DifferentiableOn ℂ g (ball 0 ρ₀)) (g2 : ∀ ζ ∈ ball (0 : ℂ) ρ₀, ‖g ζ‖ ≤ Real.log 2) {ρ₁ σ : ℝ} (hρ : ρ₁ < ρ₀) (hρ1 : ρ₁ < 1) (hσ : 2 ≤ Real.exp σ * ρ₁)
    {q : X.Sp 0} (hq : q ∈ X.O) {φ : OpenPartialHomeomorph (X.glued q hq).dom.S ℂ} (hφ : (X.glued q hq).dom.IsHolChart φ (X.pr q z)) (ht : ball 0 1 ⊆ φ.target) {υ : ℂ} (hυ : ‖υ‖ = 1)
    (e1 : ∀ᶠ y in 𝓝 z, φ (X.pr q y) = υ * (Real.exp σ : ℝ) * (X.𝓕.𝔅.free z hz y * Complex.exp (g (X.𝓕.𝔅.free z hz y)))) :
    ∀ w ∈ ball (0 : ℂ) 1, ∃ ζ : ℂ, ‖ζ‖ < 1 ∧ φ.symm w = X.pr q ((X.𝓕.𝔅.free z hz).symm ζ) ∧ Real.exp σ * ‖ζ‖ ≤ 2 * ‖w‖ ∧ ‖w‖ ≤ 2 * Real.exp σ * ‖ζ‖ := by
  intro w hw
  obtain ⟨χ, c1, c2, c3, c4⟩ := exists_bigDiscChart q hz
  have hh := X.𝓕.𝔅.free_hol z hz
  have hσ0 := Real.exp_pos σ
  have hsm : ∀ᶠ y in 𝓝 z, y ∈ (X.𝓕.𝔅.free z hz).source ∧ ‖X.𝓕.𝔅.free z hz y‖ < 1 := by
    filter_upwards [(X.𝓕.𝔅.free z hz).open_source.mem_nhds hh.1, (tendsto_chart hh).eventually (ball_mem_nhds (0 : ℂ) one_pos)] with y a b using ⟨a, mem_ball_zero_iff.1 b⟩
  have hlow : ∀ ζ ∈ ball (0 : ℂ) ρ₀, Real.exp σ / 2 * ‖ζ‖ ≤ ‖υ * (Real.exp σ : ℝ) * (ζ * Complex.exp (g ζ))‖ ∧ ‖υ * (Real.exp σ : ℝ) * (ζ * Complex.exp (g ζ))‖ ≤ 2 * Real.exp σ * ‖ζ‖ := fun ζ hζ => by
    have a1 := (Complex.abs_re_le_norm _).trans (g2 ζ hζ)
    rw [abs_le] at a1
    have a2 : ‖υ * (Real.exp σ : ℝ) * (ζ * Complex.exp (g ζ))‖ = Real.exp σ * Real.exp (g ζ).re * ‖ζ‖ := by
      rw [norm_mul, norm_mul, norm_mul, hυ, one_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hσ0.le]; ring
    have a3 : Real.exp (g ζ).re ≤ 2 := (Real.exp_le_exp.2 a1.2).trans_eq (Real.exp_log two_pos)
    have a4 : 1 / 2 ≤ Real.exp (g ζ).re := le_trans (by rw [Real.exp_neg, Real.exp_log two_pos, one_div]) (Real.exp_le_exp.2 a1.1)
    rw [a2]
    constructor <;> refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _) <;> nlinarith
  have hgerm : ∀ᶠ x in 𝓝 (X.pr q z), φ x = υ * (Real.exp σ : ℝ) * (χ x * Complex.exp (g (χ x))) := by
    have a1 : ∀ᶠ y in 𝓝 z, φ (X.pr q y) = υ * (Real.exp σ : ℝ) * (χ (X.pr q y) * Complex.exp (g (χ (X.pr q y)))) := by
      filter_upwards [e1, hsm] with y a b
      rw [a, c4 y b.1 b.2]
    filter_upwards [(tendsto_chart c1).eventually ((tendsto_chart_symm hh).eventually a1), eventually_left_inv c1] with x a b
    have key : ∀ x' : (surf X q).S, x' = x → φ x' = υ * (Real.exp σ : ℝ) * (χ x' * Complex.exp (g (χ x'))) → φ x = υ * (Real.exp σ : ℝ) * (χ x * Complex.exp (g (χ x))) := by rintro _ rfl h; exact h
    exact key _ ((c3 _).symm.trans b) a
  have h3 := symm_mem_disc c1 hφ ht (ρ₀ := ρ₀) (ρ₁ := ρ₁) (c := Real.exp σ / 2) (half_pos hσ0) hρ (by linarith) (by rw [c2]; exact closedBall_subset_ball hρ1)
    (g := fun ζ => υ * (Real.exp σ : ℝ) * (ζ * Complex.exp (g ζ))) ((differentiableOn_id.mul g1.cexp).const_mul _) (fun ζ hζ => (hlow ζ hζ).1) hgerm w hw
  obtain ⟨b1, b2, b3⟩ := h3
  have b4 := hlow _ (mem_ball_zero_iff.2 (b2.trans hρ))
  rw [b3] at b4
  have key : ∀ t : ℝ, Real.exp σ / 2 * t ≤ ‖w‖ → Real.exp σ * t ≤ 2 * ‖w‖ := fun t ht => by linarith
  exact ⟨χ (φ.symm w), b2.trans hρ1, (χ.left_inv b1).symm.trans (c3 _), key _ b4.1, b4.2⟩

/-- **The ratio of the coordinates to those of the chart is bounded**, for large `σ` and parameters near `l₀`. -/
theorem eventually_ratioDiscs (hG : ∀ z ∈ X.B.neg ∪ X.B.pos, IsHolFam (G z) l₀) (h0 : ∀ z, G z (l₀, 0) = 0) : ∀ᶠ σ : ℝ in atTop, ∀ᶠ l in 𝓝 l₀, ∀ (q : X.Sp 0) (hq : q ∈ X.O), RatioDiscs X σ q hq (formDiscs X G l σ q hq) := by
  have hf : Finite ↥(X.B.neg ∪ X.B.pos) := (X.hB.finite_neg.union X.hB.finite_pos).to_subtype
  have h1 : ∀ z : ↥(X.B.neg ∪ X.B.pos), ∀ᶠ σ : ℝ in atTop, ∀ᶠ l in 𝓝 l₀, ∀ (q : X.Sp 0) (hq : q ∈ X.O) (φ : OpenPartialHomeomorph (X.glued q hq).dom.S ℂ), (X.glued q hq).dom.IsHolChart φ (X.pr q z.1) → (∃ h ∈ formDiscs X G l σ q hq (X.pr q z.1), ∀ᶠ y in 𝓝 (X.pr q z.1), φ y = h.1 y) → ball 0 1 ⊆ φ.target →
      ∀ w ∈ ball (0 : ℂ) 1, ∃ ζ : ℂ, ‖ζ‖ < 1 ∧ φ.symm w = X.pr q ((X.𝓕.𝔅.free z.1 z.2).symm ζ) ∧ Real.exp σ * ‖ζ‖ ≤ 2 * ‖w‖ ∧ ‖w‖ ≤ 2 * Real.exp σ * ‖ζ‖ := fun z => by
    obtain ⟨ρ₀, hρ, h2⟩ := exists_radius_of_form (hG z.1 z.2) (h0 z.1)
    have hm : 0 < min ρ₀ 1 := lt_min hρ one_pos
    filter_upwards [(Real.tendsto_exp_atTop.atTop_mul_const (half_pos hm)).eventually_ge_atTop 2] with σ hσ
    filter_upwards [h2] with l ⟨g1, g2⟩ q hq φ hφ hN ht
    obtain ⟨h, hh, he⟩ := hN
    obtain ⟨υ, hυ, h3⟩ := hh z.1 z.2 rfl
    have hpr : Tendsto (X.pr q) (𝓝 z.1) (𝓝 (X.pr q z.1)) := MultiDisks.continuousAt_proj _ (MultiDisks.core_subset_dom (free_mem_core z.2 q))
    refine ratio_of_form z.2 g1 g2 ((half_lt_self hm).trans_le (min_le_left _ _)) ((half_lt_self hm).trans_le (min_le_right _ _)) hσ hq hφ ht hυ ?_
    filter_upwards [hpr.eventually he, h3] with y a b using a.trans b
  filter_upwards [eventually_all.2 h1] with σ h2
  filter_upwards [eventually_all.2 h2] with l h3 q hq z hz using h3 ⟨z, hz⟩ q hq

/-- **Normalized coordinates of a class `ζ exp g(ζ)`** are `υ e^σ ζ exp(g(ζ) - g(0))` with `|υ| = 1`. -/
theorem exists_unit_of_normDiscs {d : DiscFam δ} {q : X.Sp 0} {hq : q ∈ X.O} {z : (NodedSurface.sigma X.Y).S} {hz : z ∈ X.B.neg ∪ X.B.pos} {g : ℂ → ℂ} (hg : ContinuousAt g 0) (hr : Reads X q hz (d (X.glued q hq)) fun ζ => ζ * Complex.exp (g ζ)) {σ : ℝ}
    {h : CoordAt (X.glued q hq).dom (X.pr q z)} (hh : h ∈ normDiscs X d σ q hq (X.pr q z)) :
    ∃ υ : ℂ, ‖υ‖ = 1 ∧ ∀ᶠ y in 𝓝 z, h.1 (X.pr q y) = υ * (Real.exp σ : ℝ) * (X.𝓕.𝔅.free z hz y * Complex.exp (g (X.𝓕.𝔅.free z hz y) - g 0)) := by
  obtain ⟨k, hk, hk'⟩ := hr
  obtain ⟨hd, hlim⟩ := hh
  obtain ⟨c, hc, he⟩ := DiscAt.mk_eq.1 (hd.symm.trans hk)
  have hf := X.𝓕.𝔅.free_hol z hz
  have hσ := Real.exp_pos σ
  have hpr : Tendsto (X.pr q) (𝓝 z) (𝓝 (X.pr q z)) := MultiDisks.continuousAt_proj _ (MultiDisks.core_subset_dom (free_mem_core hz q))
  have e1 : ∀ᶠ y in 𝓝 z, h.1 (X.pr q y) = c * (X.𝓕.𝔅.free z hz y * Complex.exp (g (X.𝓕.𝔅.free z hz y))) := by
    filter_upwards [hpr.eventually he, hk'] with y a b
    exact a.trans (congrArg (c * ·) b)
  have e2 : ‖c‖ * Real.exp (g 0).re = Real.exp σ := by
    have := neBot_nhdsNE_surface z
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] z) (f := fun y => ‖c‖ * Real.exp (g (X.𝓕.𝔅.free z hz y)).re) ?_ (hlim z hz rfl) ?_
    · have a2 : Tendsto (fun y => g (X.𝓕.𝔅.free z hz y)) (𝓝 z) (𝓝 (g 0)) := hg.tendsto.comp (tendsto_chart hf)
      exact (((Real.continuous_exp.comp Complex.continuous_re).tendsto _).comp a2 |>.const_mul ‖c‖).mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds e1, free_ne_zero hz] with y a b
      rw [a, norm_mul, norm_mul, Complex.norm_exp]
      have := norm_pos_iff.2 b
      field_simp
  have hσ' : ((Real.exp σ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ.ne'
  refine ⟨c * Complex.exp (g 0) / (Real.exp σ : ℝ), ?_, e1.mono fun y hy => ?_⟩
  · rw [norm_div, norm_mul, Complex.norm_exp, e2, Complex.norm_real, Real.norm_of_nonneg hσ.le, div_self hσ.ne']
  · rw [hy, div_mul_cancel₀ _ hσ', Complex.exp_sub]
    have := Complex.exp_ne_zero (g 0)
    field_simp

/-- **The normalized coordinates of a field of discs**, near the centre of a chart: one parameter `l((ã, v), ũ)` for all free punctures, and `G_z(l, 0) = 0`. -/
theorem exists_discForm {V : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ} (hd : IsDiscField V d) (hV : X.glued X.center X.center_mem ∈ V) :
    ∃ (m : ℕ) (K : Set (NodedSurface.sigma X.Y).S) (𝒰 : Set (ParOf X × CoreMap X)) (l : ParOf X → CoreMap X → Fin m → ℝ) (G : (NodedSurface.sigma X.Y).S → (Fin m → ℝ) × ℂ → ℂ),
      Core X K ∧ Visible X K X.center ∧ LevelSmoothOn K 𝒰 l ∧ (X.𝓕.famPar X.center, uOf X.center) ∈ 𝒰 ∧ (∀ z ∈ X.B.neg ∪ X.B.pos, IsHolFam (G z) (l (X.𝓕.famPar X.center) (uOf X.center))) ∧ (∀ z w, G z (w, 0) = 0) ∧
      ∀ᶠ q in 𝓝 X.center, ∀ (hq : q ∈ X.O) (σ : ℝ), ∀ z ∈ X.B.neg ∪ X.B.pos, normDiscs X d σ q hq (X.pr q z) ⊆ formDiscs X G (l (X.𝓕.famPar q) (uOf q)) σ q hq (X.pr q z) := by
  classical
  let _ : Fintype ↥(X.B.neg ∪ X.B.pos) := (X.hB.finite_neg.union X.hB.finite_pos).fintype
  obtain ⟨m, K, 𝒰, l, G, a1, a2, a3, a4, a5, a6⟩ := HasDiscForm.exists_common fun z hz => hd.form X hV z hz
  have ht : Tendsto (fun q : X.Sp 0 => l (X.𝓕.famPar q) (uOf q)) (𝓝 X.center) (𝓝 (l (X.𝓕.famPar X.center) (uOf X.center))) :=
    (a3.contDiffAt le_rfl (Change.isFam_uOf X a1 X.center_mem) a4).continuousAt
  let e : (∀ i, Fin (m i) → ℝ) ≃L[ℝ] (Fin (Module.finrank ℝ (∀ i, Fin (m i) → ℝ)) → ℝ) := (Module.finBasis ℝ (∀ i, Fin (m i) → ℝ)).equivFunL
  refine ⟨_, K, 𝒰, fun b u => e (l b u), fun z q => if hz : z ∈ X.B.neg ∪ X.B.pos then G ⟨z, hz⟩ (e.symm q.1, q.2) - G ⟨z, hz⟩ (e.symm q.1, 0) else 0, a1, a2, a3.clm_comp e.toContinuousLinearMap, a4, fun z hz => ?_, fun z w => ?_, ?_⟩
  · simp only [dif_pos hz]
    have h1 := ((a5 ⟨z, hz⟩).sub (.of_par (a5 ⟨z, hz⟩).at_zero))
    exact h1.comp_par (π := e.symm) (e.symm_apply_apply _) (Eventually.of_forall fun _ => e.symm.contDiff.contDiffAt)
  · by_cases hz : z ∈ X.B.neg ∪ X.B.pos
    · simp only [dif_pos hz, sub_self]
    · simp only [dif_neg hz]
  · filter_upwards [a6, ht.eventually (eventually_all.2 fun z => (a5 z).analyticAt)] with q b1 b2 hq σ z hz h hh z' hz' he
    obtain rfl : z' = z := MultiDisks.injOn_core _ (free_mem_core hz' q) (free_mem_core hz q) he
    obtain ⟨υ, h1, h2⟩ := exists_unit_of_normDiscs (hz := hz') (g := fun ζ => G ⟨z', hz'⟩ (l (X.𝓕.famPar q) (uOf q), ζ)) (b2 ⟨z', hz'⟩).continuousAt (b1 hq ⟨z', hz'⟩) hh
    exact ⟨υ, h1, h2.mono fun y hy => by simp only [dif_pos hz', e.symm_apply_apply]; exact hy⟩

end Chart

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {Xb : p.floorPieces → ChartData δ} {ρ : EndStraightening H} {L : ℝ} {d : p.floorPieces → DiscFam δ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}
  {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} {Λ₀ : Type}

/-- **The germs of the coordinates** of an exact decomposition with the coordinates `υ e^σ ζ exp G_z(l, ζ)`. -/
theorem Decomposition.exists_hasGerm {𝔡 : Decomposition ρ L d β α} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {G : ∀ b, (NodedSurface.sigma (Xb b).Y).S → Λ₀ × ℂ → ℂ} {l : Λ₀} {σ : ℝ}
    (h : 𝔡.IsExact fun b => pullDiscs (Ψ b) (formDiscs (Xb b) (G b) l σ (q b) (hq b))) : ∃ υ, 𝔡.HasGerm Ψ (Real.exp σ) (fun e => G e.1 e.2) l υ := by
  classical
  have key : ∀ e : chartEnds Xb, ∃ υ : ℂ, ‖υ‖ = 1 ∧ ∀ᶠ ζ in 𝓝 (0 : ℂ), 𝔡.φ (endAt Ψ e) (endPt Ψ e ζ).2 = υ * (Real.exp σ : ℝ) * (ζ * Complex.exp (G e.1.1 e.1.2 (l, ζ))) := fun e => by
    obtain ⟨h1, h', h2, h3⟩ := h.coord _ (endAt_mem Ψ e)
    have hz := chartEnds_mem e
    obtain ⟨υ, h4, h5⟩ := h2 e.1.2 hz (apply_pieceAt Ψ e.1.1 e.1.2).symm
    have hf := (Xb e.1.1).𝓕.𝔅.free_hol e.1.2 hz
    have hpr : Tendsto ((Xb e.1.1).pr (q e.1.1)) (𝓝 e.1.2) (𝓝 ((Xb e.1.1).pr (q e.1.1) e.1.2)) := MultiDisks.continuousAt_proj _ (MultiDisks.core_subset_dom (free_mem_core hz _))
    have t : Tendsto (fun y => (pieceAt Ψ e.1.1 y).2) (𝓝 e.1.2) (𝓝 (endAt Ψ e).2) := ((Ψ e.1.1).φ.symm.φ.continuous.tendsto _).comp hpr
    have h6 : ∀ᶠ y in 𝓝 e.1.2, 𝔡.φ (endAt Ψ e) (pieceAt Ψ e.1.1 y).2 = h'.1 ((Ψ e.1.1).φ.φ (pieceAt Ψ e.1.1 y).2) := t.eventually h3
    refine ⟨υ, h4, ?_⟩
    filter_upwards [(tendsto_chart_symm hf).eventually h6, (tendsto_chart_symm hf).eventually h5, eventually_right_inv hz] with ζ a1 a2 a3
    exact a1.trans ((congrArg h'.1 (apply_pieceAt Ψ e.1.1 _)).trans (a2.trans (congrArg (fun t => υ * (Real.exp σ : ℝ) * (t * Complex.exp (G e.1.1 e.1.2 (l, t)))) a3)))
  choose υ h1 h2 using key
  refine ⟨fun e => if he : e ∈ chartEnds Xb then υ ⟨e, he⟩ else 1, fun e => ?_, fun e => ?_⟩
  · by_cases he : e ∈ chartEnds Xb
    · simp only [dif_pos he]; exact h1 _
    · simp only [dif_neg he, norm_one]
  · simp only [dif_pos e.2]; exact h2 e

end SFT
