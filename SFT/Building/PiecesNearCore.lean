import SFT.Building.PiecesNearIface
import SFT.Building.MapAssembly

/-!
# Convergence of maps on compact parts of the core

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, Lecture 8.1 (the spaces `H^{3,δ₀}` of maps on a noded surface with exponential weights).  `H³ ⊂ C¹` in dimension two is
Sobolev's theorem.

* **`EndSystem.eventually_C1`**: if `u_i → u₀` in the space of maps of level `0`, then `u_i ∘ K → u₀ ∘ K` in `C¹`, uniformly on compact sets of parameters, for every smooth map `K` from the plane to the surface
  which does not meet the points with a weight.
* **`exists_nearAt_core`**: if `u₀ ∘ K` is a trivial cylinder on `[s₁, s₂] × S¹`, then the loops of `u_i ∘ K` are eventually near those of trivial cylinders, with a bound for the gradient.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit

noncomputable section

namespace SFT

namespace EndSystem

variable {X : NodedSurface} (W : EndSystem X) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Near a point of the plane the maps `(u, x) ↦ u(K x)` and their gradients in `x` are continuous. -/
theorem eventually_C1_local (h3 : 2 ≤ 3) {K : ℝ × ℝ → X.S} {x₀ : ℝ × ℝ} (hK : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ K x₀) (hp : K x₀ ∉ W.pts) (u₀ : (W.sp F 3 h3) 0) :
    (∀ᶠ q : (W.sp F 3 h3) 0 × (ℝ × ℝ) in 𝓝 (u₀, x₀), DifferentiableAt ℝ (fun x => W.ev F h3 0 (K x) q.1) q.2) ∧
      ContinuousAt (fun q : (W.sp F 3 h3) 0 × (ℝ × ℝ) => W.ev F h3 0 (K q.2) q.1) (u₀, x₀) ∧
      ContinuousAt (fun q : (W.sp F 3 h3) 0 × (ℝ × ℝ) => fderiv ℝ (fun x => W.ev F h3 0 (K x) q.1) q.2) (u₀, x₀) := by
  have hmono : StrictMono fun n : ℕ => (n : ℝ) := Nat.strictMono_cast
  have h0 : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) := by simp
  obtain ⟨M, ρ, hx, h⟩ := surfScAt_vec.1 (W.surfScAt_ev (F := F) (w := fun n : ℕ => (n : ℝ)) (w0 := h0) (wmono := hmono) h3 (Z := W.sp F 3 h3) isOpen_univ (isScSmooth_id (isScDomain_univ _)) (mem_univ u₀) hp)
  obtain ⟨c1, c2, c3⟩ := h.continuousOn_joint
  set y₀ := K x₀ with hy₀
  let k : ℝ × ℝ → ℂ := fun x => toPlane (A := E2) y₀ (K x)
  have hk : ContDiffAt ℝ ∞ k x₀ := contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_toPlane (A := E2) y₀).self_of_nhds.comp x₀ hK)
  have hk0 : k x₀ = toPlane (A := E2) y₀ y₀ := rfl
  have hk1 : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 1 k x := (hk.of_le (by exact_mod_cast le_top)).eventually (by simp)
  have hs : ∀ᶠ x in 𝓝 x₀, K x ∈ (extChartAt 𝓘(ℝ, E2) y₀).source := hK.continuousAt.eventually (extChartAt_source_mem_nhds y₀)
  have hb : ∀ᶠ x in 𝓝 x₀, k x ∈ ball (toPlane (A := E2) y₀ y₀) ρ := hk.continuousAt.eventually (ball_mem_nhds _ h.pos)
  -- the family in the coordinate of the surface
  let G : (W.sp F 3 h3) 0 → ℂ → F := fun u z => W.ev F h3 0 (ofPlane (A := E2) y₀ z) u
  have e : ∀ᶠ x in 𝓝 x₀, ∀ u, (fun x => W.ev F h3 0 (K x) u) =ᶠ[𝓝 x] G u ∘ k := by
    filter_upwards [hs.eventually_nhds] with x hx' u
    filter_upwards [hx'] with x' hx'
    exact congrArg (fun y => W.ev F h3 0 y u) (ofPlane_toPlane hx').symm
  have hN : ∀ᶠ q : (W.sp F 3 h3) 0 × (ℝ × ℝ) in 𝓝 (u₀, x₀), q.1 ∈ M ∧ k q.2 ∈ ball (toPlane (A := E2) y₀ y₀) ρ ∧ ContDiffAt ℝ 1 k q.2 ∧ ∀ u, (fun x => W.ev F h3 0 (K x) u) =ᶠ[𝓝 q.2] G u ∘ k := by
    filter_upwards [continuousAt_fst.eventually (h.isOpen.mem_nhds hx), continuousAt_snd.eventually hb, continuousAt_snd.eventually hk1, continuousAt_snd.eventually e] with q a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩
  have hd : ∀ᶠ q : (W.sp F 3 h3) 0 × (ℝ × ℝ) in 𝓝 (u₀, x₀), HasFDerivAt (fun x => W.ev F h3 0 (K x) q.1) (fderiv ℝ (G q.1) (k q.2) ∘L fderiv ℝ k q.2) q.2 := by
    filter_upwards [hN] with q ⟨a1, a2, a3, a4⟩
    have a5 : DifferentiableAt ℝ (G q.1) (k q.2) := ((c2 q.1 a1).contDiffAt (isOpen_ball.mem_nhds a2)).differentiableAt one_ne_zero
    exact (a5.hasFDerivAt.comp q.2 (a3.differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq (a4 q.1)
  have hq : ContinuousAt (fun q : (W.sp F 3 h3) 0 × (ℝ × ℝ) => ((q.1, k q.2) : (W.sp F 3 h3) 0 × ℂ)) (u₀, x₀) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (g := k) (f := fun q : (W.sp F 3 h3) 0 × (ℝ × ℝ) => q.2) (x := (u₀, x₀)) hk.continuousAt continuousAt_snd)
  have hm : M ×ˢ ball (toPlane (A := E2) y₀ y₀) ρ ∈ 𝓝 (u₀, k x₀) := prod_mem_nhds (h.isOpen.mem_nhds hx) (ball_mem_nhds _ h.pos)
  refine ⟨hd.mono fun q hq => hq.differentiableAt, ?_, ?_⟩
  · refine (ContinuousAt.comp (g := fun y : (W.sp F 3 h3) 0 × ℂ => G y.1 y.2) (f := fun q : (W.sp F 3 h3) 0 × (ℝ × ℝ) => ((q.1, k q.2) : (W.sp F 3 h3) 0 × ℂ)) (x := (u₀, x₀)) (c1.continuousAt hm) hq).congr ?_
    filter_upwards [hN] with q ⟨a1, a2, a3, a4⟩
    exact ((a4 q.1).self_of_nhds).symm
  · have d1 : ContinuousAt (fun q : (W.sp F 3 h3) 0 × (ℝ × ℝ) => fderiv ℝ (G q.1) (k q.2)) (u₀, x₀) := ContinuousAt.comp (g := fun y : (W.sp F 3 h3) 0 × ℂ => fderiv ℝ (G y.1) y.2) (f := fun q : (W.sp F 3 h3) 0 × (ℝ × ℝ) => ((q.1, k q.2) : (W.sp F 3 h3) 0 × ℂ)) (x := (u₀, x₀)) (c3.continuousAt hm) hq
    have d2 : ContinuousAt (fun q : (W.sp F 3 h3) 0 × (ℝ × ℝ) => fderiv ℝ k q.2) (u₀, x₀) :=
      ContinuousAt.comp (g := fderiv ℝ k) (f := fun q : (W.sp F 3 h3) 0 × (ℝ × ℝ) => q.2) (x := (u₀, x₀)) ((hk.fderiv_right (m := 0) (by simp)).continuousAt) continuousAt_snd
    refine (d1.clm_comp d2).congr ?_
    filter_upwards [hd] with q hq
    exact hq.fderiv.symm

/-- **`C¹`-convergence on compact sets**: if `u_i → u₀` in the space of maps, then `u_i ∘ K → u₀ ∘ K` with the gradients, uniformly on the compact set `C`. -/
theorem eventually_C1 (h3 : 2 ≤ 3) {K : ℝ × ℝ → X.S} {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hK : ∀ x ∈ C, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ K x) (hp : ∀ x ∈ C, K x ∉ W.pts) (u₀ : (W.sp F 3 h3) 0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ u in 𝓝 u₀, ∀ x ∈ C, DifferentiableAt ℝ (fun x => W.ev F h3 0 (K x) u) x ∧ ‖W.ev F h3 0 (K x) u - W.ev F h3 0 (K x) u₀‖ ≤ ε ∧
      ‖fderiv ℝ (fun x => W.ev F h3 0 (K x) u) x - fderiv ℝ (fun x => W.ev F h3 0 (K x) u₀) x‖ ≤ ε := by
  refine hC.eventually_forall_of_forall_eventually fun x₀ hx₀ => ?_
  obtain ⟨a1, a2, a3⟩ := W.eventually_C1_local h3 (hK x₀ hx₀) (hp x₀ hx₀) u₀
  have hs : Tendsto (fun q : (W.sp F 3 h3) 0 × (ℝ × ℝ) => ((u₀, q.2) : (W.sp F 3 h3) 0 × (ℝ × ℝ))) (𝓝 (u₀, x₀)) (𝓝 (u₀, x₀)) := (continuousAt_const.prodMk continuousAt_snd : ContinuousAt _ (u₀, x₀))
  have b2 := Metric.tendsto_nhds.1 a2 (ε / 2) (half_pos hε)
  have b3 := Metric.tendsto_nhds.1 a3 (ε / 2) (half_pos hε)
  filter_upwards [a1, b2, b3, hs.eventually b2, hs.eventually b3] with q c1 c2 c3 c4 c5
  refine ⟨c1, ?_, ?_⟩
  · rw [← dist_eq_norm]; exact (dist_triangle_right _ _ _).trans (by linarith)
  · rw [← dist_eq_norm]; exact (dist_triangle_right _ _ _).trans (by linarith)

end EndSystem

/-- Periodic maps: it is enough to look at `0 ≤ t ≤ 1`. -/
lemma nearAt_of_periodic {N : ℕ} {γ : ℝ → RN N} (hper : ∀ t, γ (t + 1) = γ t) {τ : ℝ} {κ : ℤ} {B ρ c m : ℝ} {f : ℝ × ℝ → Tgt N} {s : ℝ} (hf : ∀ s t, f (s, t + 1) = f (s, t))
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖f (s, t) - stdEnd γ τ κ c m (s, t)‖ ≤ ρ) (h2 : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f (s, t) ∧ ‖fderiv ℝ f (s, t)‖ ≤ B) : NearAt γ τ κ B ρ f s := by
  have hF : ∀ (n : ℤ) s t, f (s, t + n) = f (s, t) := fun n s t => by simpa using (show Function.Periodic (fun t => f (s, t)) 1 from hf s).int_mul n t
  have hS : ∀ (n : ℤ) s t, stdEnd γ τ κ c m (s, t + n) = stdEnd γ τ κ c m (s, t) := fun n s t => by
    simpa using (show Function.Periodic (fun t => stdEnd γ τ κ c m (s, t)) 1 from stdEnd_per_one hper _ _ _ _ s).int_mul n t
  have hI : ∀ t : ℝ, t + ((-⌊t⌋ : ℤ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun t => by push_cast; exact ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
  refine ⟨⟨c, m, fun t => ?_⟩, fun t => ?_⟩
  · have := h1 _ (hI t)
    rwa [hF, hS] at this
  · have e : f = fun x => f (x + (0, ((-⌊t⌋ : ℤ) : ℝ))) := funext fun x => by
      conv_rhs => rw [show x + (0, ((-⌊t⌋ : ℤ) : ℝ)) = (x.1, x.2 + ((-⌊t⌋ : ℤ) : ℝ)) from Prod.ext (add_zero _) rfl, hF]
    obtain ⟨a1, a2⟩ := h2 _ (hI t)
    have e2 : ((s, t) : ℝ × ℝ) + (0, ((-⌊t⌋ : ℤ) : ℝ)) = (s, t + ((-⌊t⌋ : ℤ) : ℝ)) := Prod.ext (add_zero _) rfl
    constructor
    · rw [e]
      exact DifferentiableAt.comp (g := f) (s, t) (by rw [e2]; exact a1) (differentiableAt_id.add_const _)
    · rw [e, fderiv_comp_add_right, e2]; exact a2

/-- **Loops on the core**: if `u₀ ∘ K` is a trivial cylinder on `[s₁, s₂] × S¹`, then eventually the loops of `u ∘ K` are near those of a trivial cylinder. -/
theorem exists_nearAt_core {X : NodedSurface} (W : EndSystem X) {N : ℕ} (h3 : 2 ≤ 3) {γ : ℝ → RN N} (hγ : ContDiff ℝ ∞ γ) (hper : ∀ t, γ (t + 1) = γ t) (τ : ℝ) (κ : ℤ) : ∃ B, 0 ≤ B ∧
    ∀ {K : ℝ × ℝ → X.S} {s₁ s₂ η : ℝ}, 0 < η → ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ K → (∀ s t, K (s, t + 1) = K (s, t)) → (∀ p : ℝ × ℝ, p.1 ∈ Icc s₁ s₂ → K p ∉ W.pts) → ∀ {u₀ : (W.sp (Tgt N) 3 h3) 0} {c m : ℝ},
      (∀ p : ℝ × ℝ, p.1 ∈ Ioo (s₁ - η) (s₂ + η) → W.ev (Tgt N) h3 0 (K p) u₀ = stdEnd γ τ κ c m p) → ∀ ρ, 0 < ρ → ∀ᶠ u in 𝓝 u₀, ∀ s ∈ Icc s₁ s₂, NearAt γ τ κ B ρ (fun p => W.ev (Tgt N) h3 0 (K p) u) s := by
  obtain ⟨C, hC, h1⟩ := exists_fderiv_stdEnd hγ hper τ κ
  refine ⟨C + 1, by positivity, fun {K s₁ s₂ η} hη hK hKp hp {u₀ c m} h0 ρ hρ => ?_⟩
  filter_upwards [W.eventually_C1 h3 (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1)) (fun x _ => hK x) (fun x hx => hp x hx.1) u₀ (lt_min hρ one_pos)] with u hu s hs
  refine nearAt_of_periodic (c := c) (m := m) hper (fun s t => by rw [hKp]) (fun t ht => ?_) fun t ht => ?_
  · rw [← h0 (s, t) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    exact (hu (s, t) ⟨hs, ht⟩).2.1.trans (min_le_left _ _)
  · obtain ⟨a1, -, a3⟩ := hu (s, t) ⟨hs, ht⟩
    refine ⟨a1, ?_⟩
    have e : (fun p => W.ev (Tgt N) h3 0 (K p) u₀) =ᶠ[𝓝 (s, t)] stdEnd γ τ κ c m := by
      filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds (show s ∈ Ioo (s₁ - η) (s₂ + η) from ⟨by linarith [hs.1], by linarith [hs.2]⟩))] with p hp using h0 p hp
    rw [e.fderiv_eq] at a3
    have a4 := norm_add_le (fderiv ℝ (fun x => W.ev (Tgt N) h3 0 (K x) u) (s, t) - fderiv ℝ (stdEnd γ τ κ c m) (s, t)) (fderiv ℝ (stdEnd γ τ κ c m) (s, t))
    rw [sub_add_cancel] at a4
    linarith [h1 c m (s, t), a3.trans (min_le_right ρ 1)]

end SFT
