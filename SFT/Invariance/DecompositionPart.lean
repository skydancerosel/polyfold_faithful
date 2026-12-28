import SFT.Invariance.MarkedBlock
import SFT.Perturbation.DecompositionUnion
import SFT.Perturbation.DecompositionForms
import SFT.Perturbation.DecompositionTransport
import SFT.Perturbation.SameShapeThin

/-!
# A decomposition of a building restricts to its parts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and §18.3.

Let `D` be an exact decomposition of a building `α` with one floor and without trivial cylinders into buildings `β_b` of the same kind, and `S` a part of `α`. Let `W_k` be parts of the buildings `β_{f(k)}`, `f` injective, such that a point of small depth is mapped into `S` if and only if it lies in one of the `W_k`. Then the restrictions form an exact decomposition of `S` into the `W_k`, at the same depth.

* `Decomposition.PartOf`: the data `S`, `f`, `W`.
* `PartOf.mem_iff`: the condition holds for all points of the domain of `Θ`, not only for those of small depth.
* **`Decomposition.exists_part`**: the restricted decomposition.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. Parts of buildings with one floor and without trivial cylinders -/

section Plain

variable {α : Building H 3 (δ.δ 0).δ} {W : Set α.dom.S}

theorem Building.IsPlain.part (h : α.IsPlain) (hW : α.data.IsPart W 0 0) : (Building.part hW).IsPlain := ⟨rfl, fun y hy => h.not_cyl _ ((isTrivialCyl_part hW y).1 hy)⟩

theorem Building.IsPlain.neg_iff (h : α.IsPlain) (x : α.dom.S) : x ∈ α.data.negAll ↔ x ∈ α.data.neg := ⟨fun h1 => h1.elim id fun ⟨_, h2⟩ => absurd h2 (h.not_iface _ _), Or.inl⟩

theorem Building.IsPlain.pos_iff (h : α.IsPlain) (x : α.dom.S) : x ∈ α.data.posAll ↔ x ∈ α.data.pos := ⟨fun h1 => h1.elim id fun ⟨_, h2⟩ => absurd h2 (h.not_iface _ _), Or.inl⟩

theorem Building.IsPlain.neg_part (h : α.IsPlain) (hW : α.data.IsPart W 0 0) (y : (Building.part hW).dom.S) : partIncl hW y ∈ α.data.neg ↔ y ∈ (Building.part hW).data.neg := by
  rw [← h.neg_iff, ← (h.part hW).neg_iff]; exact (agree_part hW).neg y

theorem Building.IsPlain.pos_part (h : α.IsPlain) (hW : α.data.IsPart W 0 0) (y : (Building.part hW).dom.S) : partIncl hW y ∈ α.data.pos ↔ y ∈ (Building.part hW).data.pos := by
  rw [← h.pos_iff, ← (h.part hW).pos_iff]; exact (agree_part hW).pos y

theorem Building.IsPlain.free_part (h : α.IsPlain) (hW : α.data.IsPart W 0 0) (y : (Building.part hW).dom.S) : partIncl hW y ∈ α.data.neg ∪ α.data.pos ↔ y ∈ (Building.part hW).data.neg ∪ (Building.part hW).data.pos :=
  or_congr (h.neg_part hW y) (h.pos_part hW y)

end Plain

/-- A map which intertwines after an open holomorphic embedding does so before. -/
theorem NodedSurface.IsEmb.intertwines_lift {X Y Z : NodedSurface} {G : Y.S → X.S} (hG : NodedSurface.IsEmb (X := X) (Y := Y) G) {V : Z.S → Y.S} {F : Z.S → X.S} {z : Z.S} (hV : ∀ᶠ w in 𝓝 z, G (V w) = F w) (hF : Intertwines Z.j X.j F z) : Intertwines Z.j Y.j V z := by
  obtain ⟨D, h1, h2⟩ := hF
  have hz : G (V z) = F z := hV.self_of_nhds
  obtain ⟨g, g1, g2⟩ := hG.inv (V z)
  have h3 : V =ᶠ[𝓝 z] g ∘ F := hV.mono fun w hw => by rw [comp_apply, ← hw, g1]
  have h4 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) V z := by
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ h3
    refine MDifferentiableAt.comp z ?_ h1.mdifferentiableAt
    rw [← hz]; exact g2.mdifferentiableAt (by simp)
  have h5 : (tm Y X G (V z)) ∘L (tm Z Y V z) = D := by
    have h6 := ((hG.mdiff (V z)).hasMFDerivAt.comp z h4.hasMFDerivAt).congr_of_eventuallyEq (hV.mono fun w hw => hw.symm)
    exact hasMFDerivAt_unique h6 h1
  refine ⟨tm Z Y V z, h4.hasMFDerivAt, fun v => hG.tm_injective (V z) ?_⟩
  have h6 : ∀ v, tm Y X G (V z) (tm Z Y V z v) = D v := fun v => congrArg (fun L : E2 →L[ℝ] E2 => L v) h5
  exact (h6 _).trans ((h2 v).trans (by rw [hG.holo, hz]; exact congrArg _ (h6 v).symm))

namespace Decomposition

variable {K K' : Type} {ρ : EndStraightening H} {L : ℝ} {d : K → DiscFam δ} {d' : K' → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}
  {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)}

/-- **The part `S` of `α` and the parts `W_k` of the buildings `β_{f(k)}`**: a point of small depth is mapped into `S` if and only if it lies in a part `W_k`. -/
structure PartOf (D : Decomposition ρ L d β α) (S : Set α.dom.S) (f : K' → K) (W : ∀ k, Set (β (f k)).dom.S) : Prop where
  hS : α.data.IsPart S 0 0
  inj : Injective f
  hW : ∀ k, (β (f k)).data.IsPart (W k) 0 0
  shallow : ∀ p ∈ D.shallow (L + 4), (D.Θ p ∈ S ↔ ∃ k, ∃ y ∈ W k, (⟨f k, y⟩ : Σ b, (β b).dom.S) = p)

namespace PartOf

variable {D : Decomposition ρ L d β α} {S : Set α.dom.S} {f : K' → K} {W : ∀ k, Set (β (f k)).dom.S} (P : D.PartOf S f W)

/-- The buildings of the restricted decomposition. -/
abbrev bld (k : K') : Building H 3 (δ.δ 0).δ := Building.part (P.hW k)

/-- The inclusion. -/
def j (p : Σ k, (P.bld k).dom.S) : Σ b, (β b).dom.S := ⟨f p.1, Building.partIncl (P.hW p.1) p.2⟩

theorem j_injective : Injective P.j := by
  rintro ⟨k, y⟩ ⟨k', y'⟩ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj h
  obtain rfl := P.inj h1
  exact congrArg (Sigma.mk k) ((agree_part (P.hW k)).emb.injective (eq_of_heq h2))

theorem mem_range_j {p : Σ b, (β b).dom.S} : p ∈ range P.j ↔ ∃ k, ∃ y ∈ W k, (⟨f k, y⟩ : Σ b, (β b).dom.S) = p := by
  constructor
  · rintro ⟨⟨k, y⟩, rfl⟩
    exact ⟨k, _, (β (f k)).dom.incl_mem _ y, rfl⟩
  · rintro ⟨k, y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := ((β (f k)).dom.range_incl (P.hW k).clopen).superset hy
    exact ⟨⟨k, z⟩, rfl⟩

/-- **A disc lies over the parts, if one of its points does.** -/
theorem disc_sub {e p q : Σ b, (β b).dom.S} (he : e ∈ freeEnds β) (hp : p ∈ (endDiscs D.φ).D e) (hq : q ∈ (endDiscs D.φ).D e) (h : p ∈ range P.j) : q ∈ range P.j := by
  obtain ⟨b, ζ⟩ := e
  obtain ⟨x, rfl, x1, x2⟩ := exists_of_mem_endDiscs hp
  obtain ⟨y, rfl, y1, y2⟩ := exists_of_mem_endDiscs hq
  obtain ⟨k, x', hx', h1⟩ := P.mem_range_j.1 h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj h1
  obtain rfl := eq_of_heq h2
  have h3 : IsPreconnected ((D.φ ⟨f k, ζ⟩).symm '' ball 0 1) := (convex_ball (0 : ℂ) 1).isPreconnected.image _ fun z hz =>
    ((D.φ ⟨f k, ζ⟩).continuousAt_symm (mem_target_of_isDiscs D.discs he (mem_ball_zero_iff.1 hz))).continuousWithinAt
  refine P.mem_range_j.2 ⟨k, y, ?_, rfl⟩
  exact h3.subset_isClopen (P.hW k).clopen ⟨x', ⟨_, mem_ball_zero_iff.2 x2, (D.φ _).left_inv x1⟩, hx'⟩ ⟨_, mem_ball_zero_iff.2 y2, (D.φ _).left_inv y1⟩

theorem self_mem_disc {e : Σ b, (β b).dom.S} (he : e ∈ freeEnds β) : e ∈ (endDiscs D.φ).D e ∧ (endDiscs D.φ).h e e = 0 := by
  obtain ⟨h1, -⟩ := D.isDisc e he
  exact ⟨mem_endDiscs.2 ⟨h1.1, by rw [h1.2.1, norm_zero]; exact one_pos⟩, (Perturbation.endDiscs_h D.φ e e.2).trans h1.2.1⟩

variable (hD : D.IsExact N) (hL : 0 < L)
include hD hL

/-- **The condition holds on the whole domain of `Θ`**: the points of large depth in a disc are joined to points of small depth. -/
theorem mem_iff {p : Σ b, (β b).dom.S} (hp : p ∈ D.𝔓.dom (endDiscs D.φ) D.r univ) : D.Θ p ∈ S ↔ p ∈ range P.j := by
  by_cases hs : p ∈ D.shallow (L + 4)
  · exact (P.shallow p hs).trans P.mem_range_j.symm
  obtain ⟨e, he, hpe, -⟩ : ∃ e ∈ freeEnds β, p ∈ (endDiscs D.φ).D e ∧ ‖(endDiscs D.φ).h e p‖ ≤ Real.exp (-2 * Real.pi * (L + 4)) := by
    by_contra h
    push Not at h
    exact hs fun e he hpe => h e he hpe
  obtain ⟨x, rfl, x1, x2⟩ := exists_of_mem_endDiscs hpe
  -- the set of the coordinates of points of the domain
  let T : Set ℂ := {ζ | (e ∈ D.𝔓.A → D.𝔓.c e ≠ 0 → ‖D.𝔓.c e‖ < D.r * ‖ζ‖) ∧ ‖ζ‖ < 1}
  have hT : IsPreconnected T := by
    by_cases h : e ∈ D.𝔓.A ∧ D.𝔓.c e ≠ 0
    · have h1 : T = {ζ : ℂ | ‖D.𝔓.c e‖ / D.r < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
        ext ζ
        rw [mem_ofPred_eq, mem_ofPred_eq, div_lt_iff₀' D.r_pos]
        exact and_congr_left fun _ => ⟨fun h2 => h2 h.1 h.2, fun h2 _ _ => h2⟩
      rw [h1]; exact isPreconnected_annulus (by have := D.r_pos; positivity)
    · have h1 : T = ball 0 1 := by
        ext ζ
        rw [mem_ofPred_eq, mem_ball_zero_iff]
        exact and_iff_right fun h2 h3 => absurd ⟨h2, h3⟩ h
      rw [h1]; exact (convex_ball (0 : ℂ) 1).isPreconnected
  have hdom : ∀ ζ ∈ T, (⟨e.1, (D.φ e).symm ζ⟩ : Σ b, (β b).dom.S) ∈ D.𝔓.dom (endDiscs D.φ) D.r univ := fun ζ hζ => by
    obtain ⟨h1, h2⟩ := symm_mem_endDiscs D.discs he hζ.2
    refine ⟨mem_univ _, fun e' he' hc h3 => ?_⟩
    obtain rfl := D.discs.disj e he e' (D.ends he') _ h1 h3
    rw [h2]; exact hζ.1 he' hc
  have hc : ContinuousOn (fun ζ => D.Θ ⟨e.1, (D.φ e).symm ζ⟩) T := fun ζ hζ => by
    have h1 : ContinuousAt (fun y => D.Θ ⟨e.1, y⟩) ((D.φ e).symm ζ) := (D.hol e.1 _ (hdom ζ hζ)).choose_spec.1.continuousAt
    exact (ContinuousAt.comp (f := (D.φ e).symm) h1 ((D.φ e).continuousAt_symm (mem_target_of_isDiscs D.discs he hζ.2))).continuousWithinAt
  -- a point of small depth
  have hπ := Real.pi_pos
  let t : ℝ := Real.exp (-2 * Real.pi * L)
  have t0 : 0 < t := Real.exp_pos _
  have t1 : t < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have t2 : Real.exp (-2 * Real.pi * (L + 4)) < t := Real.exp_lt_exp.2 (by nlinarith)
  have t3 : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg t0.le]
  have htT : (t : ℂ) ∈ T := ⟨fun h1 _ => (hD.long_aux hL h1).1.trans (by rw [t3]; exact mul_lt_mul_of_pos_left t2 D.r_pos), by rw [t3]; exact t1⟩
  have hxT : D.φ e x ∈ T := ⟨fun h1 h2 => by have h3 := hp.2 e h1 h2 hpe; rwa [Perturbation.endDiscs_h] at h3, x2⟩
  obtain ⟨q1, q2⟩ := symm_mem_endDiscs D.discs he htT.2
  have hq : (⟨e.1, (D.φ e).symm t⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) := fun e' he' h3 => by
    obtain rfl := D.discs.disj e he e' he' _ q1 h3
    rw [q2, t3]; exact t2
  have h1 : (D.Θ ⟨e.1, x⟩ ∈ S ↔ D.Θ ⟨e.1, (D.φ e).symm t⟩ ∈ S) := by
    have h2 := hT.image _ hc
    have h3 : D.Θ ⟨e.1, x⟩ ∈ (fun ζ => D.Θ ⟨e.1, (D.φ e).symm ζ⟩) '' T := ⟨_, hxT, by beta_reduce; rw [(D.φ e).left_inv x1]⟩
    have h4 : D.Θ ⟨e.1, (D.φ e).symm t⟩ ∈ (fun ζ => D.Θ ⟨e.1, (D.φ e).symm ζ⟩) '' T := ⟨_, htT, rfl⟩
    exact ⟨fun h => h2.subset_isClopen P.hS.clopen ⟨_, h3, h⟩ h4, fun h => h2.subset_isClopen P.hS.clopen ⟨_, h4, h⟩ h3⟩
  rw [h1, P.shallow _ hq, ← P.mem_range_j]
  exact ⟨fun h => P.disc_sub he q1 hpe h, fun h => P.disc_sub he hpe q1 h⟩

/-- A free puncture lies in the domain of `Θ`, if its pair is not glued. -/
theorem no_zero (hα : α.IsPlain) {e : Σ b, (β b).dom.S} (he : e ∈ D.𝔓.A) : D.𝔓.c e ≠ 0 := by
  intro h0
  have hσ := D.gluing.pairs.mem _ he
  have hd : ∀ e' ∈ D.𝔓.A, D.𝔓.c e' = 0 → ∀ e₂ ∈ D.𝔓.A, D.𝔓.c e₂ ≠ 0 → e' ∉ (endDiscs D.φ).D e₂ := fun e' he' h1 e₂ he₂ hc hp => by
    obtain rfl := D.discs.disj _ (D.ends he') _ (D.ends he₂) _ (self_mem_disc (D := D) (D.ends he')).1 hp
    exact hc h1
  have hd' : ∀ e' ∈ D.𝔓.A, D.𝔓.c e' = 0 → e' ∈ D.𝔓.dom (endDiscs D.φ) D.r univ := fun e' he' h1 => ⟨mem_univ _, fun e₂ he₂ hc hp => absurd hp (hd e' he' h1 e₂ he₂ hc)⟩
  rcases (D.gluing.eq_iff _ (hd' _ he h0) _ (hd' _ hσ ((D.gluing.pairs.c_σ _ he).trans h0))).1 (hα.cylJoined_eq (hD.joined _ he h0)) with h2 | ⟨e₂, he₂, h2, h3, -⟩
  · exact D.gluing.pairs.ne _ he h2.symm
  · exact hd _ he h0 e₂ he₂ h2 h3.1

/-- **The partner of an end over the parts lies over the parts.** -/
theorem partner (hα : α.IsPlain) {e : Σ b, (β b).dom.S} (he : e ∈ D.𝔓.A) (h : e ∈ range P.j) : D.𝔓.σ e ∈ range P.j := by
  have hπ := Real.pi_pos
  have r0 := D.r_pos
  have r1 := D.r_lt
  set x : ℝ := Real.exp (-2 * Real.pi * (L + 4)) with hx
  have x0 : 0 < x := Real.exp_pos _
  have x1 : x < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hlong : ‖D.𝔓.c e‖ < (D.r * x) ^ 2 := hD.long e he
  have t3 : ‖((D.r * x : ℝ) : ℂ)‖ = D.r * x := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have t4 : D.r * x < D.r := mul_lt_of_lt_one_right r0 x1
  obtain ⟨q1, q2⟩ := symm_mem_endDiscs D.discs (D.ends he) (z := ((D.r * x : ℝ) : ℂ)) (by rw [t3]; exact t4.trans r1)
  set p : Σ b, (β b).dom.S := ⟨e.1, (D.φ e).symm ((D.r * x : ℝ) : ℂ)⟩
  have h1 : ‖D.𝔓.c e‖ < D.r * ‖(endDiscs D.φ).h e p‖ := by rw [q2, t3]; nlinarith
  obtain ⟨q, hq, h2, h3⟩ := D.gluing.exists_partner r1.le he h1
  have hσ := D.gluing.pairs.mem _ he
  have hc := no_zero hD hL hα he
  have hp : p ∈ D.𝔓.dom (endDiscs D.φ) D.r univ := ⟨mem_univ _, fun e' he' _ hp' => by
    obtain rfl := D.discs.disj _ (D.ends he) _ (D.ends he') _ q1 hp'
    exact h1⟩
  have hq' : q ∈ D.𝔓.dom (endDiscs D.φ) D.r univ := ⟨mem_univ _, fun e' he' _ hp' => by
    obtain rfl := D.discs.disj _ (D.ends hσ) _ (D.ends he') _ hq hp'
    rw [D.gluing.pairs.c_σ _ he]
    have h4 : ‖D.𝔓.c e‖ = D.r * x * ‖(endDiscs D.φ).h (D.𝔓.σ e) q‖ := by rw [← h2, norm_mul, q2, t3]
    have h5 : 0 < ‖D.𝔓.c e‖ := norm_pos_iff.2 hc
    have h6 : 0 < ‖(endDiscs D.φ).h (D.𝔓.σ e) q‖ := by
      by_contra h7
      rw [le_antisymm (not_lt.1 h7) (norm_nonneg _), mul_zero] at h4
      exact h5.ne' h4
    rw [h4]
    exact mul_lt_mul_of_pos_right t4 h6⟩
  have h4 : D.Θ p = D.Θ q := (D.gluing.eq_iff p hp q hq').2 (Or.inr ⟨e, he, hc, ⟨q1, by rw [q2, t3]; exact t4⟩, ⟨hq, h3⟩, h2⟩)
  have h5 : p ∈ range P.j := P.disc_sub (D.ends he) (self_mem_disc (D := D) (D.ends he)).1 q1 h
  have h6 : q ∈ range P.j := (P.mem_iff hD hL hq').1 (h4 ▸ (P.mem_iff hD hL hp).2 h5)
  exact P.disc_sub (D.ends hσ) hq (self_mem_disc (D := D) (D.ends hσ)).1 h6

omit hD hL

/-! ## 2. The restricted data -/

theorem free_iff (hβ : ∀ b, (β b).IsPlain) (e : Σ k, (P.bld k).dom.S) : P.j e ∈ freeEnds β ↔ e ∈ freeEnds P.bld := (hβ _).free_part (P.hW e.1) e.2

theorem exists_φ (hβ : ∀ b, (β b).IsPlain) (e : Σ k, (P.bld k).dom.S) : ∃ ψ : OpenPartialHomeomorph (P.bld e.1).dom.S ℂ, e ∈ freeEnds P.bld →
    (P.bld e.1).dom.IsHolChart ψ e.2 ∧ (∀ z, ψ z = D.φ (P.j e) (Building.partIncl (P.hW e.1) z)) ∧ (∀ z, z ∈ ψ.source ↔ Building.partIncl (P.hW e.1) z ∈ (D.φ (P.j e)).source) ∧
      ∀ w ∈ (D.φ (P.j e)).target, (D.φ (P.j e)).symm w ∈ range (Building.partIncl (P.hW e.1)) → w ∈ ψ.target ∧ Building.partIncl (P.hW e.1) (ψ.symm w) = (D.φ (P.j e)).symm w := by
  by_cases he : e ∈ freeEnds P.bld
  · obtain ⟨h1, -⟩ := D.isDisc (P.j e) ((P.free_iff hβ e).2 he)
    obtain ⟨ψ, h2⟩ := (agree_part (P.hW e.1)).emb.exists_pull h1
    exact ⟨ψ, fun _ => h2⟩
  · exact ⟨((P.bld e.1).dom.exists_isHolChart e.2).choose, fun h => absurd h he⟩

/-- The coordinates. -/
def φ (hβ : ∀ b, (β b).IsPlain) (e : Σ k, (P.bld k).dom.S) : OpenPartialHomeomorph (P.bld e.1).dom.S ℂ := (P.exists_φ hβ e).choose

variable (hβ : ∀ b, (β b).IsPlain)

theorem φ_spec {e : Σ k, (P.bld k).dom.S} (he : e ∈ freeEnds P.bld) : (P.bld e.1).dom.IsHolChart (P.φ hβ e) e.2 ∧ (∀ z, P.φ hβ e z = D.φ (P.j e) (Building.partIncl (P.hW e.1) z)) ∧
    (∀ z, z ∈ (P.φ hβ e).source ↔ Building.partIncl (P.hW e.1) z ∈ (D.φ (P.j e)).source) ∧
      ∀ w ∈ (D.φ (P.j e)).target, (D.φ (P.j e)).symm w ∈ range (Building.partIncl (P.hW e.1)) → w ∈ (P.φ hβ e).target ∧ Building.partIncl (P.hW e.1) ((P.φ hβ e).symm w) = (D.φ (P.j e)).symm w := (P.exists_φ hβ e).choose_spec he

theorem mem_disc_iff {e p : Σ k, (P.bld k).dom.S} (he : e ∈ freeEnds P.bld) : P.j p ∈ (endDiscs D.φ).D (P.j e) ↔ p ∈ (endDiscs (P.φ hβ)).D e := by
  obtain ⟨-, h2, h3, -⟩ := P.φ_spec hβ he
  constructor
  · intro h
    obtain ⟨x, h4, h5, h6⟩ := exists_of_mem_endDiscs h
    obtain ⟨k, ζ⟩ := e
    obtain ⟨k', y⟩ := p
    obtain ⟨h7, h8⟩ := Sigma.mk.inj h4
    obtain rfl := P.inj h7
    obtain rfl := eq_of_heq h8
    exact mem_endDiscs.2 ⟨(h3 y).2 h5, by rw [h2]; exact h6⟩
  · intro h
    obtain ⟨x, rfl, h5, h6⟩ := exists_of_mem_endDiscs h
    exact (mem_endDiscs (φ := D.φ) (e := P.j e) (y := Building.partIncl (P.hW e.1) x)).2 ⟨(h3 x).1 h5, (congrArg norm (h2 x)).symm.trans_lt h6⟩

theorem disc_h {e p : Σ k, (P.bld k).dom.S} (he : e ∈ freeEnds P.bld) (hp : p ∈ (endDiscs (P.φ hβ)).D e) : (endDiscs (P.φ hβ)).h e p = (endDiscs D.φ).h (P.j e) (P.j p) := by
  obtain ⟨x, rfl, h5, h6⟩ := exists_of_mem_endDiscs hp
  exact (Perturbation.endDiscs_h _ e x).trans (((P.φ_spec hβ he).2.1 x).trans (Perturbation.endDiscs_h D.φ (P.j e) (Building.partIncl (P.hW e.1) x)).symm)

/-- A disc over the parts comes from a disc of the restricted data. -/
theorem exists_of_disc {e : Σ k, (P.bld k).dom.S} (he : e ∈ freeEnds P.bld) {q : Σ b, (β b).dom.S} (hq : q ∈ (endDiscs D.φ).D (P.j e)) : ∃ p ∈ (endDiscs (P.φ hβ)).D e, P.j p = q := by
  have he' := (P.free_iff hβ e).2 he
  obtain ⟨p, rfl⟩ := P.disc_sub he' (self_mem_disc (D := D) he').1 hq ⟨e, rfl⟩
  exact ⟨p, (P.mem_disc_iff hβ he).1 hq, rfl⟩

theorem isDiscs : (endDiscs (P.φ hβ)).IsDiscs univ (freeEnds P.bld) := by
  refine ⟨fun _ _ => subset_univ _, fun e he p hp => ?_, fun e he z hz => ?_, fun e he p hp q hq h => ?_, fun e he e' he' p hp hp' => ?_⟩
  · rw [P.disc_h hβ he hp]; exact D.discs.lt _ ((P.free_iff hβ e).2 he) _ ((P.mem_disc_iff hβ he).2 hp)
  · obtain ⟨q, hq, h1⟩ := D.discs.onto _ ((P.free_iff hβ e).2 he) z hz
    obtain ⟨p, hp, rfl⟩ := P.exists_of_disc hβ he hq
    exact ⟨p, hp, (P.disc_h hβ he hp).trans h1⟩
  · rw [P.disc_h hβ he hp, P.disc_h hβ he hq] at h
    exact P.j_injective (D.discs.inj _ ((P.free_iff hβ e).2 he) ((P.mem_disc_iff hβ he).2 hp) ((P.mem_disc_iff hβ he).2 hq) h)
  · exact P.j_injective (D.discs.disj _ ((P.free_iff hβ e).2 he) _ ((P.free_iff hβ e').2 he') _ ((P.mem_disc_iff hβ he).2 hp) ((P.mem_disc_iff hβ he').2 hp'))

include hβ in
/-- A disc of `D` at an end over a point over the parts. -/
theorem exists_end {e : Σ b, (β b).dom.S} (he : e ∈ freeEnds β) {p : Σ k, (P.bld k).dom.S} (hp : P.j p ∈ (endDiscs D.φ).D e) : ∃ e', P.j e' = e ∧ e' ∈ freeEnds P.bld := by
  obtain ⟨e', rfl⟩ := P.disc_sub he hp (self_mem_disc (D := D) he).1 ⟨p, rfl⟩
  exact ⟨e', rfl, (P.free_iff hβ e').1 he⟩

open Classical in
/-- **The pairs over the parts.** -/
def pairs : EndPairs (Σ k, (P.bld k).dom.S) := ⟨{e | P.j e ∈ D.𝔓.A}, fun e => if h : ∃ e', P.j e' = D.𝔓.σ (P.j e) then h.choose else e, fun e => D.𝔓.c (P.j e)⟩

open Classical in
/-- **The restricted map.** -/
def Θ [Nonempty (Building.part P.hS).dom.S] (p : Σ k, (P.bld k).dom.S) : (Building.part P.hS).dom.S := if h : ∃ x, Building.partIncl P.hS x = D.Θ (P.j p) then h.choose else Classical.arbitrary _

theorem dom_iff (p : Σ k, (P.bld k).dom.S) : p ∈ P.pairs.dom (endDiscs (P.φ hβ)) D.r univ ↔ P.j p ∈ D.𝔓.dom (endDiscs D.φ) D.r univ := by
  constructor
  · refine fun h => ⟨mem_univ _, fun e he hc hp => ?_⟩
    obtain ⟨e', rfl, he'⟩ := P.exists_end hβ (D.ends he) hp
    have h1 := (P.mem_disc_iff hβ he').1 hp
    rw [← P.disc_h hβ he' h1]
    exact h.2 e' he hc h1
  · refine fun h => ⟨mem_univ _, fun e he hc hp => ?_⟩
    have he' : e ∈ freeEnds P.bld := (P.free_iff hβ e).1 (D.ends he)
    rw [P.disc_h hβ he' hp]
    exact h.2 _ he hc ((P.mem_disc_iff hβ he').2 hp)

include hD hL

open Classical in
theorem j_σ (hα : α.IsPlain) {e : Σ k, (P.bld k).dom.S} (he : e ∈ P.pairs.A) : P.j (P.pairs.σ e) = D.𝔓.σ (P.j e) := by
  have h : ∃ e', P.j e' = D.𝔓.σ (P.j e) := P.partner hD hL hα he ⟨e, rfl⟩
  change P.j (if h : ∃ e', P.j e' = D.𝔓.σ (P.j e) then h.choose else e) = _
  rw [dif_pos h]; exact h.choose_spec

open Classical in
theorem incl_Θ [Nonempty (Building.part P.hS).dom.S] {p : Σ k, (P.bld k).dom.S} (hp : P.j p ∈ D.𝔓.dom (endDiscs D.φ) D.r univ) : Building.partIncl P.hS (P.Θ p) = D.Θ (P.j p) := by
  have h : ∃ x, Building.partIncl P.hS x = D.Θ (P.j p) := (α.dom.range_incl P.hS.clopen).superset ((P.mem_iff hD hL hp).2 ⟨p, rfl⟩)
  change Building.partIncl P.hS (if h : ∃ x, Building.partIncl P.hS x = D.Θ (P.j p) then h.choose else Classical.arbitrary _) = _
  rw [dif_pos h]; exact h.choose_spec

theorem rel_iff (hα : α.IsPlain) {e p q : Σ k, (P.bld k).dom.S} (he : e ∈ P.pairs.A) : P.pairs.Rel (endDiscs (P.φ hβ)) D.r e p q ↔ D.𝔓.Rel (endDiscs D.φ) D.r (P.j e) (P.j p) (P.j q) := by
  have hσ : P.pairs.σ e ∈ freeEnds P.bld := (P.free_iff hβ _).1 (by rw [P.j_σ hD hL hα he]; exact D.ends (D.gluing.pairs.mem _ he))
  have he' : e ∈ freeEnds P.bld := (P.free_iff hβ e).1 (D.ends he)
  have key : ∀ {e₁ p₁}, e₁ ∈ freeEnds P.bld → (p₁ ∈ (endDiscs (P.φ hβ)).D e₁ ↔ P.j p₁ ∈ (endDiscs D.φ).D (P.j e₁)) := fun h => (P.mem_disc_iff hβ h).symm
  rw [EndPairs.Rel, EndPairs.Rel, ← P.j_σ hD hL hα he, key he', key hσ]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩
    rw [P.disc_h hβ he' ((key he').2 h2)] at h3 h6
    rw [P.disc_h hβ hσ ((key hσ).2 h4)] at h5 h6
    exact ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩
  · rintro ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩
    rw [← P.disc_h hβ he' ((key he').2 h2)] at h3 h6
    rw [← P.disc_h hβ hσ ((key hσ).2 h4)] at h5 h6
    exact ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩

/-- **The restricted map is the gluing at the pairs over the parts.** -/
theorem gluing (hα : α.IsPlain) [Nonempty (Building.part P.hS).dom.S] : IsEndGluing D.r univ (endDiscs (P.φ hβ)) P.pairs P.Θ univ where
  discs := (P.isDiscs hβ).mono fun e he => (P.free_iff hβ e).1 (D.ends he)
  pairs := by
    have hG := D.gluing.pairs
    have hm : ∀ e ∈ P.pairs.A, P.pairs.σ e ∈ P.pairs.A := fun e he => by
      change P.j _ ∈ D.𝔓.A
      rw [P.j_σ hD hL hα he]; exact hG.mem _ he
    refine ⟨hm, fun e he => P.j_injective ?_, fun e he h => hG.ne _ he ?_, fun e he => ?_, fun e he => hG.c_lt _ he⟩
    · rw [P.j_σ hD hL hα (hm e he), P.j_σ hD hL hα he]; exact hG.invol _ he
    · rw [← P.j_σ hD hL hα he, h]
    · change D.𝔓.c (P.j _) = _
      rw [P.j_σ hD hL hα he]; exact hG.c_σ _ he
  onto t := by
    refine iff_of_true (mem_univ _) ?_
    have h1 : Building.partIncl P.hS t ∈ D.R := by
      by_contra h
      exact hα.not_cyl _ (D.rest _ h)
    obtain ⟨q, hq, h2⟩ := (D.gluing.onto _).1 h1
    obtain ⟨p, rfl⟩ := (P.mem_iff hD hL hq).1 (h2 ▸ α.dom.incl_mem _ t)
    exact ⟨p, (P.dom_iff hβ p).2 hq, (agree_part P.hS).emb.injective ((P.incl_Θ hD hL hq).trans h2)⟩
  eq_iff p hp q hq := by
    have hp := (P.dom_iff hβ p).1 hp
    have hq := (P.dom_iff hβ q).1 hq
    rw [← (agree_part P.hS).emb.injective.eq_iff, P.incl_Θ hD hL hp, P.incl_Θ hD hL hq, D.gluing.eq_iff _ hp _ hq]
    refine or_congr P.j_injective.eq_iff ⟨?_, ?_⟩
    · rintro ⟨e, he, h⟩
      obtain ⟨e', rfl, -⟩ := P.exists_end hβ (D.ends he) h.2.1.1
      exact ⟨e', he, (P.rel_iff hD hL hβ hα he).2 h⟩
    · rintro ⟨e, he, h⟩
      exact ⟨P.j e, he, (P.rel_iff hD hL hβ hα he).1 h⟩

omit hD hL

/-! ## 3. The restricted decomposition -/

theorem nonempty_part (P : D.PartOf S f W) : Nonempty (Building.part P.hS).dom.S := by
  obtain ⟨x, hx, -⟩ := P.hS.nontrivial 0 le_rfl le_rfl
  obtain ⟨y, -⟩ := (α.dom.range_incl P.hS.clopen).superset hx
  exact ⟨y⟩

/-- The points of small depth of the restricted data. -/
theorem mem_disc_symm {e : Σ k, (P.bld k).dom.S} (he : e ∈ freeEnds P.bld) {z : ℂ} (hz : ‖z‖ < 1) : Building.partIncl (P.hW e.1) ((P.φ hβ e).symm z) = (D.φ (P.j e)).symm z := by
  have he' := (P.free_iff hβ e).2 he
  refine ((P.φ_spec hβ he).2.2.2 z (mem_target_of_isDiscs D.discs he' hz) ?_).2
  obtain ⟨q1, -⟩ := symm_mem_endDiscs D.discs he' hz
  obtain ⟨p, hp, h⟩ := P.exists_of_disc hβ he q1
  obtain ⟨x, rfl, -⟩ := exists_of_mem_endDiscs hp
  exact ⟨x, eq_of_heq (Sigma.mk.inj h).2⟩

variable [Finite K] (hρ : IsStraightening ρ) (hα : α.IsPlain)
  (hd : ∀ k, ∀ z ∈ (P.bld k).data.neg ∪ (P.bld k).data.pos, ∃ (h : CoordAt (P.bld k).dom z) (h' : CoordAt (β (f k)).dom (Building.partIncl (P.hW k) z)), d' k (P.bld k) z = Perturbation.DiscAt.mk h ∧ d (f k) (β (f k)) (Building.partIncl (P.hW k) z) = Perturbation.DiscAt.mk h' ∧ ∀ᶠ y in 𝓝 z, h'.1 (Building.partIncl (P.hW k) y) = h.1 y)

/-- The domain of `Θ` is open. -/
theorem eventually_dom {b : K} {y : (β b).dom.S} (hy : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.𝔓.dom (endDiscs D.φ) D.r univ) : ∀ᶠ z in 𝓝 y, (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ D.𝔓.dom (endDiscs D.φ) D.r univ := by
  have h1 : IsOpen (D.𝔓.dom (endDiscs D.φ) D.r univ) := isOpen_dom_endDiscs (D.discs.mono D.ends) ((finite_freeEnds β).subset D.ends) D.r_pos D.r_lt.le D.gluing.pairs.c_lt
  exact (h1.preimage continuous_sigmaMk).mem_nhds hy

/-- **The restriction of `D` to the part `S`.** -/
def restr (hD : D.IsExact N) (hL : 0 < L) : Decomposition ρ L d' P.bld (Building.part P.hS) :=
  letI := P.nonempty_part
  { r := D.r
    r_pos := D.r_pos
    r_lt := D.r_lt
    φ := P.φ hβ
    𝔓 := P.pairs
    Θ := P.Θ
    R := univ
    ends := fun e he => (P.free_iff hβ e).1 (D.ends he)
    discs := P.isDiscs hβ
    isDisc := fun e he => by
      obtain ⟨h1, h2, -⟩ := P.φ_spec hβ he
      refine ⟨h1, ?_⟩
      obtain ⟨h, h', a1, a2, a3⟩ := hd e.1 e.2 he
      obtain ⟨h3, h4⟩ := D.isDisc (P.j e) ((P.free_iff hβ e).2 he)
      obtain ⟨c, hc, h5⟩ := Perturbation.DiscAt.mk_eq.1 (a2.symm.trans h4)
      refine a1.trans (Perturbation.DiscAt.mk_eq.2 ⟨c, hc, ?_⟩)
      filter_upwards [a3, ((agree_part (P.hW e.1)).emb.emb.continuous.tendsto e.2).eventually h5] with y b1 b2
      rw [← b1, b2]
      exact congrArg (c * ·) (h2 y).symm
    gluing := P.gluing hD hL hβ hα
    rest := fun x h => absurd (mem_univ x) h
    hol := fun k y hy => by
      have hy' := (P.dom_iff hβ _).1 hy
      refine (agree_part P.hS).emb.intertwines_lift (F := fun y => D.Θ ⟨f k, Building.partIncl (P.hW k) y⟩) ?_ (Intertwines.comp (θ := Building.partIncl (P.hW k)) (D.hol _ _ hy') ((agree_part (P.hW k)).emb.intertwines y))
      filter_upwards [((agree_part (P.hW k)).emb.emb.continuous.tendsto y).eventually (eventually_dom hy')] with w hw
      exact P.incl_Θ hD hL (p := ⟨k, w⟩) hw
    free := fun k ζ hζ h => by
      have he' : P.j ⟨k, ζ⟩ ∈ freeEnds β := (P.free_iff hβ ⟨k, ζ⟩).2 hζ
      have h1 : P.j ⟨k, ζ⟩ ∈ D.𝔓.dom (endDiscs D.φ) D.r univ := ⟨mem_univ _, fun e he _ hp => h (show P.j ⟨k, ζ⟩ ∈ D.𝔓.A from (D.discs.disj _ he' _ (D.ends he) _ (self_mem_disc (D := D) he').1 hp).symm ▸ he) |>.elim⟩
      rw [← (agree_part P.hS).punct, P.incl_Θ hD hL h1]
      exact D.free _ _ he' h
    c := fun k => D.c (f k)
    map := fun k y hy h => by
      have hn : ∀ e ∈ freeEnds β, P.j ⟨k, y⟩ ∉ (endDiscs D.φ).D e := fun e he hp => by
        obtain ⟨e', rfl, he'⟩ := P.exists_end hβ he hp
        exact h e' he' ((P.mem_disc_iff hβ he').1 hp)
      have h1 : P.j ⟨k, y⟩ ∈ D.𝔓.dom (endDiscs D.φ) D.r univ := ⟨mem_univ _, fun e he _ hp => absurd hp (hn e (D.ends he))⟩
      obtain ⟨h2, h3⟩ := D.map (f k) (Building.partIncl (P.hW k) y) (fun h => hy (((agree_part (P.hW k)).punct y).1 h)) hn
      rw [(agree_part (P.hW k)).u, (agree_part (P.hW k)).a, (agree_part P.hS).u, (agree_part P.hS).a, P.incl_Θ hD hL h1]
      exact ⟨h2, h3⟩
    map_end := fun e he s t hs => by
      have he' := (P.free_iff hβ e).2 he
      have key : ∀ z : ℝ × ℝ, 0 < z.1 → Building.partIncl (P.hW e.1) ((P.bld e.1).dom.polar (P.φ hβ e) z) = (β (f e.1)).dom.polar (D.φ (P.j e)) z := fun z hz =>
        P.mem_disc_symm hβ he (by rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos]))
      have h1 := D.map_end (P.j e) he' s t hs
      have h2 : endSign (P.bld e.1).data e.2 = endSign (β (f e.1)).data (Building.partIncl (P.hW e.1) e.2) := by
        classical
        rw [endSign, endSign]
        have h3 := (hβ (f e.1)).neg_part (P.hW e.1) e.2
        by_cases h4 : e.2 ∈ (P.bld e.1).data.neg
        · rw [if_pos h4, if_pos (h3.2 h4)]
        · rw [if_neg h4, if_neg (mt h3.1 h4)]
      rw [(agree_part (P.hW e.1)).a, (agree_part (P.hW e.1)).u, (agree_part (P.hW e.1)).orbit, h2]
      refine Eq.trans ?_ (h1.trans (hρ.congr _ _ _ _ _ hL (fun z h0 hz => ?_) (s, t) hs))
      · exact congrArg (fun x => ((β (f e.1)).data.a x, (β (f e.1)).data.u x)) (key (s, t) hs)
      · have h3 : ‖expPolar z‖ < 1 := by rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
        obtain ⟨q1, q2⟩ := symm_mem_endDiscs D.discs he' h3
        have h4 : (⟨(P.j e).1, (β (f e.1)).dom.polar (D.φ (P.j e)) z⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) := fun e₁ he₁ hp => by
          obtain rfl := D.discs.disj _ he' _ he₁ _ q1 hp
          refine lt_of_lt_of_eq ?_ (congrArg norm q2).symm
          rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
        have h5 : P.j ⟨e.1, (P.bld e.1).dom.polar (P.φ hβ e) z⟩ = ⟨(P.j e).1, (β (f e.1)).dom.polar (D.φ (P.j e)) z⟩ := congrArg (Sigma.mk (f e.1)) (key z h0)
        have h6 := P.incl_Θ hD hL (p := ⟨e.1, (P.bld e.1).dom.polar (P.φ hβ e) z⟩) (h5 ▸ hD.shallow_dom hL h4)
        rw [h5] at h6
        rw [(agree_part P.hS).a, (agree_part P.hS).u, h6]; rfl }

/-! ## 4. Exactness -/

/-- The coordinates of the restriction: the pull-backs of the coordinates in `N`. -/
def coords (N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)) (k : K') (z : (P.bld k).dom.S) : Set (CoordAt (P.bld k).dom z) :=
  {h | ∃ h' ∈ N (f k) (Building.partIncl (P.hW k) z), ∀ᶠ y in 𝓝 z, h.1 y = h'.1 (Building.partIncl (P.hW k) y)}

variable (hD : D.IsExact N) (hL : 0 < L)

theorem incl_restr {p : Σ k, (P.bld k).dom.S} (hp : P.j p ∈ D.𝔓.dom (endDiscs D.φ) D.r univ) : Building.partIncl P.hS ((P.restr hβ hρ hα hd hD hL).Θ p) = D.Θ (P.j p) :=
  letI := P.nonempty_part
  P.incl_Θ hD hL hp

theorem mem_restr_A {p : Σ k, (P.bld k).dom.S} : p ∈ (P.restr hβ hρ hα hd hD hL).𝔓.A ↔ P.j p ∈ D.𝔓.A := Iff.rfl

/-- The points of depth `< M`. -/
theorem mem_restr_shallow {M : ℝ} {p : Σ k, (P.bld k).dom.S} : p ∈ (P.restr hβ hρ hα hd hD hL).shallow M ↔ P.j p ∈ D.shallow M := by
  constructor
  · intro h e he hp
    obtain ⟨e', rfl, he'⟩ := P.exists_end hβ he hp
    have h1 := (P.mem_disc_iff hβ he').1 hp
    exact (h e' he' h1).trans_eq (congrArg norm (P.disc_h hβ he' h1))
  · intro h e he hp
    exact (h _ ((P.free_iff hβ e).2 he) ((P.mem_disc_iff hβ he).2 hp)).trans_eq (congrArg norm (P.disc_h hβ he hp)).symm

/-- The cores. -/
theorem mem_restr_core {k : K'} {y : (P.bld k).dom.S} : y ∈ (P.restr hβ hρ hα hd hD hL).core k ↔ Building.partIncl (P.hW k) y ∈ D.core (f k) := by
  constructor
  · intro h e he hp
    obtain ⟨e', rfl, he'⟩ := P.exists_end hβ (p := ⟨k, y⟩) he hp
    have h1 := (P.mem_disc_iff hβ (p := ⟨k, y⟩) he').1 hp
    exact (h e' he' h1).trans_eq (congrArg norm (P.disc_h hβ he' h1))
  · intro h e he hp
    exact (h _ ((P.free_iff hβ e).2 he) ((P.mem_disc_iff hβ he).2 hp)).trans_eq (congrArg norm (P.disc_h hβ he hp)).symm

/-- A marked or nodal point lies in no disc, so in the domain of `Θ`. -/
theorem dom_of_special (hD : D.IsExact N) {b : K} {z : (β b).dom.S} (hz : z ∈ (β b).data.mark ∪ (β b).dom.nodalPts) : (⟨b, z⟩ : Σ b, (β b).dom.S) ∈ D.𝔓.dom (endDiscs D.φ) D.r univ := by
  refine ⟨mem_univ _, fun e he _ hp => ?_⟩
  exfalso
  have he := D.ends he
  obtain ⟨x, h1, -⟩ := exists_of_mem_endDiscs hp
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj h1
  obtain rfl := eq_of_heq h1
  have h2 : z = e.2 := hD.clean e he z (hz.elim (fun h => Or.inl (Or.inl (Or.inr h))) Or.inr) hp
  have hB := (β e.1).isBuilding
  rw [h2] at hz
  rcases hz with hz | hz
  · exact he.elim (fun he => disjoint_left.1 hB.neg_mark he hz) fun he => disjoint_left.1 hB.mark_pos hz he
  · exact disjoint_left.1 hB.free_nodal (he.elim (fun h => Or.inl (Or.inl h)) Or.inr) hz

/-- **The restriction is exact.** -/
theorem restr_isExact : (P.restr hβ hρ hα hd hD hL).IsExact (P.coords N) where
  coord e he := by
    obtain ⟨h1, h2, -⟩ := P.φ_spec hβ he
    obtain ⟨h3, h4⟩ := hD.coord (P.j e) ((P.free_iff hβ e).2 he)
    exact ⟨h1, _, h4, Eventually.of_forall h2⟩
  long e he := hD.long (P.j e) he
  clean e he y hy hp := by
    refine (agree_part (P.hW e.1)).emb.injective ?_
    exact hD.clean (P.j e) ((P.free_iff hβ e).2 he) _ (((agree_part (P.hW e.1)).special (β (f e.1)).isBuilding.floor_node y).2 hy) ((P.mem_disc_iff hβ (p := ⟨e.1, y⟩) he).2 hp)
  joined e he h := absurd h (no_zero hD hL hα he)
  free k ζ hζ h := by
    have he' : P.j ⟨k, ζ⟩ ∈ freeEnds β := (P.free_iff hβ ⟨k, ζ⟩).2 hζ
    have h1 : P.j ⟨k, ζ⟩ ∈ D.𝔓.dom (endDiscs D.φ) D.r univ := ⟨mem_univ _, fun e he _ hp => h (show P.j ⟨k, ζ⟩ ∈ D.𝔓.A from (D.discs.disj _ he' _ (D.ends he) _ (self_mem_disc (D := D) he').1 hp).symm ▸ he) |>.elim⟩
    obtain ⟨x, hx, h2⟩ := hD.free _ _ he' h
    refine ⟨_, ?_, .refl⟩
    rw [← hα.free_part P.hS, P.incl_restr hβ hρ hα hd hD hL h1]
    exact (hα.cylJoined_eq h2).symm ▸ hx
  exists_free x hx := by
    rcases hD.exists_free _ ((hα.free_part P.hS x).2 hx) with ⟨b, ζ, hζ, h1, h2⟩ | ⟨x', -, h1, h2⟩
    · have h3 := hα.cylJoined_eq h2
      have he' : (⟨b, ζ⟩ : Σ b, (β b).dom.S) ∈ freeEnds β := hζ
      have h4 : (⟨b, ζ⟩ : Σ b, (β b).dom.S) ∈ D.𝔓.dom (endDiscs D.φ) D.r univ := ⟨mem_univ _, fun e he _ hp => absurd ((D.discs.disj _ he' _ (D.ends he) _ (self_mem_disc (D := D) he').1 hp).symm ▸ he) h1⟩
      obtain ⟨⟨k, y⟩, h5⟩ := (P.mem_iff hD hL h4).1 (h3 ▸ α.dom.incl_mem _ x)
      obtain ⟨rfl, h6⟩ := Sigma.mk.inj h5
      obtain rfl := eq_of_heq h6
      refine Or.inl ⟨k, y, (P.free_iff hβ ⟨k, y⟩).1 he', h1, ?_⟩
      have h6 : (P.restr hβ hρ hα hd hD hL).Θ ⟨k, y⟩ = x := (agree_part P.hS).emb.injective ((P.incl_restr hβ hρ hα hd hD hL (p := ⟨k, y⟩) h4).trans h3)
      rw [h6]; exact .refl
    · exact absurd (hα.cylJoined_eq h2).symm h1
  mark x := by
    rw [← (agree_part P.hS).mark, hD.mark]
    constructor
    · rintro ⟨b, y, hy, h1⟩
      have h4 := dom_of_special hD (Or.inl hy)
      obtain ⟨⟨k, w⟩, h5⟩ := (P.mem_iff hD hL h4).1 (h1 ▸ α.dom.incl_mem _ x)
      obtain ⟨rfl, h6⟩ := Sigma.mk.inj h5
      obtain rfl := eq_of_heq h6
      exact ⟨k, w, ((agree_part (P.hW k)).mark w).1 hy, (agree_part P.hS).emb.injective ((P.incl_restr hβ hρ hα hd hD hL (p := ⟨k, w⟩) h4).trans h1)⟩
    · rintro ⟨k, w, hw, rfl⟩
      have h1 := ((agree_part (P.hW k)).mark w).2 hw
      exact ⟨f k, _, h1, (P.incl_restr hβ hρ hα hd hD hL (p := ⟨k, w⟩) (dom_of_special hD (Or.inl h1))).symm⟩
  node k y y' h := by
    have h1 := ((agree_part (P.hW k)).nodes y y').2 h
    rw [← (agree_part P.hS).nodes, P.incl_restr hβ hρ hα hd hD hL (p := ⟨k, y⟩) (dom_of_special hD (Or.inr ⟨_, h1, Sym2.mem_mk_left _ _⟩)), P.incl_restr hβ hρ hα hd hD hL (p := ⟨k, y'⟩) (dom_of_special hD (Or.inr ⟨_, h1, Sym2.mem_mk_right _ _⟩))]
    exact hD.node _ _ _ h1
  exists_node x x' h := by
    obtain ⟨b, y, y', h1, h2, h3⟩ := hD.exists_node _ _ (((agree_part P.hS).isNode_iff x x').2 h)
    have k1 := dom_of_special hD (b := b) (Or.inr ⟨_, h1, Sym2.mem_mk_left _ _⟩)
    have k2 := dom_of_special hD (b := b) (Or.inr ⟨_, h1, Sym2.mem_mk_right _ _⟩)
    obtain ⟨⟨k, w⟩, h5⟩ := (P.mem_iff hD hL k1).1 (h2 ▸ α.dom.incl_mem _ x)
    obtain ⟨⟨k', w'⟩, h7⟩ := (P.mem_iff hD hL k2).1 (h3 ▸ α.dom.incl_mem _ x')
    obtain ⟨rfl, h6⟩ := Sigma.mk.inj h5
    obtain rfl := eq_of_heq h6
    obtain ⟨h8, h9⟩ := Sigma.mk.inj h7
    obtain rfl := P.inj h8
    obtain rfl := eq_of_heq h9
    exact ⟨_, w, w', ((agree_part (P.hW _)).nodes w w').1 h1, (agree_part P.hS).emb.injective ((P.incl_restr hβ hρ hα hd hD hL (p := ⟨_, w⟩) k1).trans h2), (agree_part P.hS).emb.injective ((P.incl_restr hβ hρ hα hd hD hL (p := ⟨_, w'⟩) k2).trans h3)⟩

/-! ## 5. Forms -/

variable [HasProperEmbedding E Q]

/-- **The forms on the cores restrict.** -/
theorem restr_isCoreForm {e : α.Forms} {eb : ∀ b, (β b).Forms} (h : D.IsCoreForm e eb) : (P.restr hβ hρ hα hd hD hL).IsCoreForm (resPart P.hS e) fun k => resPart (P.hW k) (eb (f k)) := by
  have : Finite K' := Finite.of_injective f P.inj
  refine ⟨fun k y hy v => ?_, fun k y hy v => ?_, fun x hx v => ?_⟩
  · have h1 := (P.mem_restr_core hβ hρ hα hd hD hL).1 hy
    have h2 : (⟨f k, Building.partIncl (P.hW k) y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) := core_shallow (by linarith) h1
    have h2' := hD.shallow_dom hL h2
    have h3 := (P.restr_isExact hβ hρ hα hd hD hL).isLocalHolIso hL ((P.mem_restr_shallow hβ hρ hα hd hD hL (p := ⟨k, y⟩)).2 h2)
    have h4 := hD.isLocalHolIso hL h2
    have hi := agree_part P.hS
    have hj := agree_part (P.hW k)
    have h5 : (fun y => Building.partIncl P.hS ((P.restr hβ hρ hα hd hD hL).Θ ⟨k, y⟩)) =ᶠ[𝓝 y] fun y => D.Θ ⟨f k, Building.partIncl (P.hW k) y⟩ := by
      filter_upwards [(hj.emb.emb.continuous.tendsto y).eventually (eventually_dom h2')] with w hw
      exact P.incl_restr hβ hρ hα hd hD hL (p := ⟨k, w⟩) hw
    have h6 : tm (P.bld k).dom (Building.part P.hS).dom (fun y => (P.restr hβ hρ hα hd hD hL).Θ ⟨k, y⟩) y v = tm (β (f k)).dom α.dom (fun y => D.Θ ⟨f k, y⟩) (Building.partIncl (P.hW k) y) v := by
      have k1 := tm_comp (hi.emb.mdiff _) h3.mdifferentiableAt v
      have k2 := tm_comp (f := Building.partIncl (P.hW k)) h4.mdifferentiableAt (hj.emb.mdiff y) v
      have k4 : ∀ x w, tm (Building.part P.hS).dom α.dom (Building.partIncl P.hS) x w = w := fun x w => congrArg (fun T : E2 →L[ℝ] E2 => T w) (NodedSurface.tm_incl α.dom P.hS.clopen x)
      have k5 : ∀ x w, tm (P.bld k).dom (β (f k)).dom (Building.partIncl (P.hW k)) x w = w := fun x w => congrArg (fun T : E2 →L[ℝ] E2 => T w) (NodedSurface.tm_incl (β (f k)).dom (P.hW k).clopen x)
      rw [k4] at k1
      rw [k5] at k2
      have k3 : tm (P.bld k).dom α.dom (fun y => Building.partIncl P.hS ((P.restr hβ hρ hα hd hD hL).Θ ⟨k, y⟩)) y v = tm (P.bld k).dom α.dom (fun y => D.Θ ⟨f k, Building.partIncl (P.hW k) y⟩) y v := congrArg (fun T : E2 →L[ℝ] E2 => T v) h5.mfderiv_eq
      exact k1.symm.trans (k3.trans k2)
    rw [resPart_eval, h.core _ _ h1, resPart_eval, h6, P.incl_restr hβ hρ hα hd hD hL (p := ⟨k, y⟩) h2']; rfl
  · rw [resPart_eval]
    exact h.zero _ _ (mt (P.mem_restr_core hβ hρ hα hd hD hL).2 hy) v
  · rw [resPart_eval]
    refine h.off _ (fun b y hy h1 => ?_) v
    have h2 : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) := core_shallow (by linarith) hy
    obtain ⟨⟨k, w⟩, h5⟩ := (P.mem_iff hD hL (hD.shallow_dom hL h2)).1 (h1 ▸ α.dom.incl_mem _ x)
    obtain ⟨rfl, h6⟩ := Sigma.mk.inj h5
    obtain rfl := eq_of_heq h6
    exact hx k w ((P.mem_restr_core hβ hρ hα hd hD hL).2 hy) ((agree_part P.hS).emb.injective ((P.incl_restr hβ hρ hα hd hD hL (p := ⟨k, w⟩) (hD.shallow_dom hL h2)).trans h1))

end PartOf

/-- **An exact decomposition of `α` restricts to a part `S` of `α`**: it gives an exact decomposition of `S` into the parts `W_k`, at the same depth, with the same map, the same pairs and the same cores. The coordinates and the forms on the cores are the restrictions. The discs `d'` of the parts have to agree with the discs `d` along the inclusions. -/
theorem exists_part [Finite K] [HasProperEmbedding E Q] {D : Decomposition ρ L d β α} (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) (hα : α.IsPlain) (hβ : ∀ b, (β b).IsPlain) {S : Set α.dom.S} {f : K' → K} {W : ∀ k, Set (β (f k)).dom.S} (P : D.PartOf S f W)
    (hd : ∀ k, ∀ z ∈ (P.bld k).data.neg ∪ (P.bld k).data.pos, ∃ (h : CoordAt (P.bld k).dom z) (h' : CoordAt (β (f k)).dom (Building.partIncl (P.hW k) z)), d' k (P.bld k) z = Perturbation.DiscAt.mk h ∧ d (f k) (β (f k)) (Building.partIncl (P.hW k) z) = Perturbation.DiscAt.mk h' ∧ ∀ᶠ y in 𝓝 z, h'.1 (Building.partIncl (P.hW k) y) = h.1 y) :
    ∃ D' : Decomposition ρ L d' P.bld (Building.part P.hS), D'.IsExact (P.coords N) ∧ (∀ p, p ∈ D'.𝔓.A ↔ P.j p ∈ D.𝔓.A) ∧ (∀ p, P.j p ∈ D.𝔓.dom (endDiscs D.φ) D.r univ → Building.partIncl P.hS (D'.Θ p) = D.Θ (P.j p)) ∧
      (∀ M p, p ∈ D'.shallow M ↔ P.j p ∈ D.shallow M) ∧ (∀ k y, y ∈ D'.core k ↔ Building.partIncl (P.hW k) y ∈ D.core (f k)) ∧
      ∀ (e : α.Forms) (eb : ∀ b, (β b).Forms), D.IsCoreForm e eb → D'.IsCoreForm (resPart P.hS e) fun k => resPart (P.hW k) (eb (f k)) :=
  ⟨P.restr hβ hρ hα hd hD hL, P.restr_isExact hβ hρ hα hd hD hL, fun _ => Iff.rfl, fun _ hp => P.incl_restr hβ hρ hα hd hD hL hp, fun _ _ => P.mem_restr_shallow hβ hρ hα hd hD hL, fun _ _ => P.mem_restr_core hβ hρ hα hd hD hL, fun _ _ h => P.restr_isCoreForm hβ hρ hα hd hD hL h⟩

end Decomposition

end SFT
