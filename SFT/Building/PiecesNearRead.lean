import SFT.Building.PiecesNearLoops

/-!
# Exponential decay of holomorphic cylinders, read by an embedding of the target

Hofer–Wysocki–Zehnder, *Finite energy cylinders of small area*, Ergodic Theory Dynam. Systems 22 (2002); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv
1808.07147, Lecture 8 and §18.3.  The argument is ours.

The spaces of maps use a smooth embedding `Φ : Q → V`, and not the coordinates of a tube.

* `exists_comp_bound`: if all derivatives of `h` up to order `j` are `O(η)`, then so are those of `G(y + h) - G(y)`, for a smooth `G` and a loop `y`.
* `exists_lower_bound`: a smooth map with injective differential along a compact set is bounded below near this set, uniformly.
* `stdCyl`: the trivial cylinder `(± T s + a₀, Φ(γ(± k(t + m))))`.
* **`exists_cylinder_decay_emb`**: a `J̃`-holomorphic cylinder of finite or infinite length whose gradient is bounded and whose loops are `C⁰`-near those of trivial cylinders over a non-degenerate
  periodic orbit, all read by `Φ`, differs from **one** trivial cylinder by at most `C_j √ε (e^{-μ(s - s₁)} + e^{-μ(s₂ - s)})`, with all derivatives, and `μ` is larger than the weight.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SFT.Fredholm SFT.Filler SFT.Orbit

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

/-! ## 1. Compositions -/

section Comp

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The derivatives of a periodic function of `t`, and of its translates, are bounded. -/
theorem exists_loop_bound {y : ℝ → V} (hy : ContDiff ℝ ∞ y) (hp : ∀ t, y (t + 1) = y t) (i : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (m : ℝ) (p : ℝ × ℝ), ‖iteratedFDeriv ℝ i (fun x : ℝ × ℝ => y (x.2 + m)) p‖ ≤ C := by
  have hY : ContDiff ℝ ∞ fun x : ℝ × ℝ => y x.2 := hy.comp contDiff_snd
  have hc : Continuous (iteratedFDeriv ℝ i fun x : ℝ × ℝ => y x.2) := hY.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (0, 1))).exists_bound_of_continuousOn hc.continuousOn
  have key : ∀ (q p : ℝ × ℝ), (∀ x : ℝ × ℝ, y (x + q).2 = y x.2) → iteratedFDeriv ℝ i (fun x : ℝ × ℝ => y x.2) (p + q) = iteratedFDeriv ℝ i (fun x : ℝ × ℝ => y x.2) p := fun q p h => by
    rw [← iteratedFDeriv_comp_add_right]
    congr 1; exact funext h
  have hz : ∀ (n : ℤ) (t : ℝ), y (t + n) = y t := fun n t => by
    have := (show Function.Periodic y 1 from hp).int_mul n t
    rwa [mul_one] at this
  refine ⟨|C|, abs_nonneg _, fun m p => ?_⟩
  have e0 : iteratedFDeriv ℝ i (fun x : ℝ × ℝ => y (x.2 + m)) p = iteratedFDeriv ℝ i (fun x : ℝ × ℝ => y x.2) (p + (0, m)) :=
    iteratedFDeriv_comp_add_right (f := fun x : ℝ × ℝ => y x.2) i (0, m) p
  rw [e0]
  have e1 : p + (0, m) = ((0 : ℝ), Int.fract (p.2 + m)) + (p.1, (⌊p.2 + m⌋ : ℝ)) := by
    refine Prod.ext (by change p.1 + 0 = 0 + p.1; ring) ?_
    change p.2 + m = Int.fract (p.2 + m) + ⌊p.2 + m⌋
    exact (Int.fract_add_floor _).symm
  rw [e1, key _ _ fun x => by simp only [Prod.snd_add]; exact hz _ _]
  exact (hC ((0 : ℝ), Int.fract (p.2 + m)) ⟨⟨le_rfl, Int.fract_nonneg _⟩, ⟨le_rfl, (Int.fract_lt_one (p.2 + m)).le⟩⟩).trans (le_abs_self _)

/-- **Compositions.** -/
theorem exists_comp_bound {G : V → W} (hG : ContDiff ℝ ∞ G) {y : ℝ → V} (hy : ContDiff ℝ ∞ y) (hp : ∀ t, y (t + 1) = y t) {C : ℕ → ℝ} (j : ℕ) :
    ∃ C', 0 ≤ C' ∧ ∀ (h : ℝ × ℝ → V) (U : Set (ℝ × ℝ)) (p : ℝ × ℝ) (m η : ℝ), IsOpen U → p ∈ U → ContDiffOn ℝ ∞ h U → 0 ≤ η → η ≤ 1 → (∀ i ≤ j, ‖iteratedFDeriv ℝ i h p‖ ≤ C i * η) →
      ‖iteratedFDeriv ℝ j (fun x => G (y (x.2 + m) + h x) - G (y (x.2 + m))) p‖ ≤ C' * η := by
  obtain ⟨D, hD, hGD⟩ := SFT.Fredholm.exists_hadamard hG
  choose Y hY0 hY using exists_loop_bound hy hp
  set M := 1 + ∑ i ∈ Finset.range (j + 1), (Y i + |C i|) with hM
  have hMi : ∀ i ≤ j, Y i + |C i| ≤ M := fun i hi => by
    have := Finset.single_le_sum (f := fun i => Y i + |C i|) (fun i _ => add_nonneg (hY0 i) (abs_nonneg _)) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    rw [hM]; linarith
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ i ∈ Finset.range (j + 1), (Y i + |C i|) := Finset.sum_nonneg fun i _ => add_nonneg (hY0 i) (abs_nonneg _)
    rw [hM]; linarith
  have hK : IsCompact (closedBall (0 : V) M ×ˢ closedBall (0 : V) M) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  choose N hN using fun i : ℕ => hK.exists_bound_of_continuousOn (hD.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousOn
  set N' := ∑ i ∈ Finset.range (j + 1), |N i| with hN'
  have hNi : ∀ i ≤ j, N i ≤ N' := fun i hi => (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |N i|) (fun i _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  have hN'0 : 0 ≤ N' := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (i.factorial * N' * M ^ i) * |C (j - i)|, Finset.sum_nonneg fun i _ => by positivity, fun h U p m η hU hpU hh hη0 hη1 hb => ?_⟩
  have hle : ∀ i : ℕ, (i : ℕ∞ω) ≤ ∞ := fun i => by exact_mod_cast le_top
  set g : ℝ × ℝ → V × V := fun x => (y (x.2 + m), h x) with hg
  have hgs : ContDiffOn ℝ ∞ g U := ((hy.comp (contDiff_snd.add contDiff_const)).contDiffOn).prodMk hh
  have hhp : ContDiffAt ℝ ∞ h p := hh.contDiffAt (hU.mem_nhds hpU)
  have hgi : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g p‖ ≤ M := fun i hi => by
    have hym : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => y (x.2 + m)) p := (hy.comp (contDiff_snd.add contDiff_const)).contDiffAt
    rw [hg, iteratedFDeriv_prodMk hym hhp (hle i), ContinuousMultilinearMap.opNorm_prod]
    refine max_le ((hY i m p).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hMi i hi))) ((hb i hi).trans ?_)
    calc C i * η ≤ |C i| * 1 := mul_le_mul (le_abs_self _) hη1 hη0 (abs_nonneg _)
      _ ≤ Y i + |C i| := by linarith [hY0 i]
      _ ≤ M := hMi i hi
  have hgp : g p ∈ closedBall (0 : V) M ×ˢ closedBall (0 : V) M := by
    have h0 := hgi 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at h0
    exact ⟨mem_closedBall_zero_iff.2 ((norm_fst_le (g p)).trans h0), mem_closedBall_zero_iff.2 ((norm_snd_le (g p)).trans h0)⟩
  have e : (fun x => G (y (x.2 + m) + h x) - G (y (x.2 + m))) = fun x => (D (g x)) (h x) := funext fun x => hGD _ _
  have hu := hU.uniqueDiffOn (𝕜 := ℝ)
  have hw : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : ℝ × ℝ → X) (i : ℕ), iteratedFDerivWithin ℝ i f U p = iteratedFDeriv ℝ i f p := fun f i => iteratedFDerivWithin_of_isOpen i hU hpU
  rw [e, ← hw]
  refine (norm_iteratedFDerivWithin_clm_apply (hD.comp_contDiffOn hgs) hh hu hpU (hle j)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have b1 : ‖iteratedFDerivWithin ℝ i (D ∘ g) U p‖ ≤ i.factorial * N' * M ^ i :=
    norm_iteratedFDerivWithin_comp_le (t := univ) hD.contDiffOn hgs (hle i) uniqueDiffOn_univ hu (mapsTo_univ _ _) hpU
      (fun l hl => by rw [iteratedFDerivWithin_univ]; exact (hN l _ hgp).trans (hNi l (hl.trans hij)))
      fun l hl1 hl => by rw [hw]; exact (hgi l (hl.trans hij)).trans (le_self_pow₀ hM1 (by omega))
  have b2 : ‖iteratedFDerivWithin ℝ (j - i) h U p‖ ≤ |C (j - i)| * η := by
    rw [hw]; exact (hb _ (Nat.sub_le _ _)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hη0)
  calc _ ≤ (j.choose i : ℝ) * (i.factorial * N' * M ^ i) * (|C (j - i)| * η) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left b1 (by positivity)) b2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-! ## 2. Lower bounds -/

/-- **A smooth map with injective differential along a compact set is bounded below near it.** -/
theorem exists_lower_bound {G : V → W} (hG : ContDiff ℝ ∞ G) {K : Set V} (hK : IsCompact K) (hi : ∀ x ∈ K, Injective (fderiv ℝ G x)) :
    ∃ η, 0 < η ∧ ∃ κ, 0 < κ ∧ ∀ x ∈ K, ∀ z, ‖z‖ ≤ η → κ * ‖z‖ ≤ ‖G (x + z) - G x‖ ∧ ∀ v, κ * ‖v‖ ≤ ‖fderiv ℝ G (x + z) v‖ := by
  obtain ⟨D, hD, hGD⟩ := SFT.Fredholm.exists_hadamard hG
  have hG' : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
  have hD0 : ∀ x, D (x, 0) = fderiv ℝ G x := fun x => by
    have a1 : HasFDerivAt (fun z => G (x + z)) (fderiv ℝ G x) 0 := by
      have a2 := (hG.differentiable (by simp) (x + 0)).hasFDerivAt.comp (0 : V) ((hasFDerivAt_id (0 : V)).const_add x)
      rw [add_zero, ContinuousLinearMap.comp_id] at a2; exact a2
    have a3 : HasFDerivAt (fun z => G (x + z)) (D (x, 0)) 0 := by
      have h1 : (fun z => G (x + z)) = fun z => (D (x, z)) z + G x := funext fun z => by rw [← hGD]; abel
      rw [h1]
      have h2 : HasFDerivAt (fun z => D (x, z)) (fderiv ℝ (fun z => D (x, z)) 0) 0 := ((hD.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) 0).hasFDerivAt
      refine ((h2.clm_apply (hasFDerivAt_id (0 : V))).add_const (G x)).congr_fderiv ?_
      ext v; simp
    exact a3.unique a1
  -- a uniform bound at every point
  have loc : ∀ x ∈ K, ∃ κ, 0 < κ ∧ ∀ᶠ q : V × V in 𝓝 (x, 0), (∀ v, κ * ‖v‖ ≤ ‖D q v‖) ∧ ∀ v, κ * ‖v‖ ≤ ‖fderiv ℝ G (q.1 + q.2) v‖ := fun x hx => by
    obtain ⟨k, hk, hk1⟩ := (fderiv ℝ G x).toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 (hi x hx))
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : ∀ v, (k : ℝ)⁻¹ * ‖v‖ ≤ ‖fderiv ℝ G x v‖ := fun v => by
      have := hk1.le_mul_dist v 0
      rw [map_zero, dist_zero_right, dist_zero_right] at this
      rw [inv_mul_le_iff₀ hk']; exact this
    have h2 : ∀ T : V →L[ℝ] W, ‖T - fderiv ℝ G x‖ ≤ (k : ℝ)⁻¹ / 2 → ∀ v, (k : ℝ)⁻¹ / 2 * ‖v‖ ≤ ‖T v‖ := fun T hT v => by
      have a1 := (ContinuousLinearMap.le_opNorm (T - fderiv ℝ G x) v).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg v))
      have a2 := norm_sub_norm_le (fderiv ℝ G x v) (T v)
      rw [sub_apply, norm_sub_rev] at a1
      linarith [h1 v]
    have hpos : 0 < (k : ℝ)⁻¹ / 2 := by positivity
    refine ⟨(k : ℝ)⁻¹ / 2, hpos, ?_⟩
    have c1 : Tendsto (fun q : V × V => ‖D q - fderiv ℝ G x‖) (𝓝 (x, 0)) (𝓝 0) := by
      have := ((hD.continuous.sub continuous_const).norm (f := fun q : V × V => D q - fderiv ℝ G x)).tendsto (x, 0)
      simpa [hD0] using this
    have c2 : Tendsto (fun q : V × V => ‖fderiv ℝ G (q.1 + q.2) - fderiv ℝ G x‖) (𝓝 (x, 0)) (𝓝 0) := by
      have := (((hG'.comp (continuous_fst.add continuous_snd)).sub continuous_const).norm (f := fun q : V × V => fderiv ℝ G (q.1 + q.2) - fderiv ℝ G x)).tendsto (x, 0)
      simpa using this
    filter_upwards [c1.eventually_le_const hpos, c2.eventually_le_const hpos] with q h3 h4 using ⟨h2 _ h3, h2 _ h4⟩
  choose! κ hκ hκ' using loc
  have loc2 : ∀ x ∈ K, ∃ r, 0 < r ∧ ∀ x' z : V, ‖x' - x‖ < r → ‖z‖ < r → (∀ v, κ x * ‖v‖ ≤ ‖D (x', z) v‖) ∧ ∀ v, κ x * ‖v‖ ≤ ‖fderiv ℝ G (x' + z) v‖ := fun x hx => by
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (hκ' x hx)
    refine ⟨r, hr, fun x' z h1 h2 => h (y := (x', z)) ?_⟩
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨h1, by simpa using h2⟩
  choose! r hr hr' using loc2
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun x => ball x (r x)) fun x hx => ball_mem_nhds x (hr x hx)
  rcases t.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, 1, one_pos, fun x hx => absurd (ht hx) (by simp)⟩
  refine ⟨t.inf' hne r / 2, half_pos ((Finset.lt_inf'_iff hne).2 fun x hx => hr x (htK x hx)), t.inf' hne κ, (Finset.lt_inf'_iff hne).2 fun x hx => hκ x (htK x hx), fun x hx z hz => ?_⟩
  obtain ⟨x₀, hx₀, hxx⟩ := mem_iUnion₂.1 (ht hx)
  have h1 : 0 < t.inf' hne r := (Finset.lt_inf'_iff hne).2 fun x hx => hr x (htK x hx)
  obtain ⟨h2, h3⟩ := hr' x₀ (htK x₀ hx₀) x z (by rw [← dist_eq_norm]; exact hxx) ((hz.trans_lt (half_lt_self h1)).trans_le (Finset.inf'_le _ hx₀))
  have h4 : ∀ a : ℝ, 0 ≤ a → t.inf' hne κ * a ≤ κ x₀ * a := fun a ha => mul_le_mul_of_nonneg_right (Finset.inf'_le _ hx₀) ha
  exact ⟨by rw [hGD]; exact (h4 _ (norm_nonneg _)).trans (h2 z), fun v => (h4 _ (norm_nonneg _)).trans (h3 v)⟩

end Comp

/-! ## 3. The theorem -/

section Main

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The trivial cylinder** `(± T s + a₀, Φ(γ(± k (t + m))))`, read by `Φ : Q → V`. -/
def stdCyl (b : Bool) (P : PeriodicOrbit E Q) (Φ : Q → V) (γ : S¹ → Q) (c : ℝ × ℝ) (p : ℝ × ℝ) : ℝ × V :=
  (sgn b * P.T * p.1 + c.1, Φ (γ ((sgn b * P.k * (p.2 + c.2) : ℝ) : S¹)))

/-- **Every loop of the cylinder is `C⁰`-near the loop of a trivial cylinder**, which may depend on the loop. -/
def EmbNear (b : Bool) (P : PeriodicOrbit E Q) (Φ : Q → V) (γ : S¹ → Q) (I : Set ℝ) (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (ε : ℝ) : Prop :=
  ∀ s ∈ I, ∃ c : ℝ × ℝ, ∀ t, ‖((a (s, t), Φ (u (s, t))) : ℝ × V) - stdCyl b P Φ γ c (s, t)‖ ≤ ε

theorem per_sgnk (b : Bool) (k : ℕ) (t : ℝ) : ((sgn b * k * (t + 1) : ℝ) : S¹) = ((sgn b * k * t : ℝ) : S¹) := by
  cases b
  · rw [sgn_false, show (-1 : ℝ) * k * (t + 1) = -1 * k * t - k • (1 : ℝ) by simp; ring, AddCircle.coe_sub, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero, sub_zero]
  · rw [sgn_true, show (1 : ℝ) * k * (t + 1) = 1 * k * t + k • (1 : ℝ) by simp; ring, AddCircle.coe_add, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero, add_zero]

/-- **Points near the loop, read by an embedding, lie in a given neighbourhood of the loop**, and other coordinates are near. -/
theorem exists_near_loop {X : Type} [NormedAddCommGroup X] {Φ : Q → V} (hΦ : IsEmbedding Φ) {γ : S¹ → Q} (hγ : Continuous γ) {O : Set Q} (hO : IsOpen O) (hγO : ∀ t, γ t ∈ O) {Ψ : Q → X} (hΨ : Continuous Ψ) {η : ℝ}
    (hη : 0 < η) : ∃ ρ, 0 < ρ ∧ ∀ (q : Q) (τ : S¹), ‖Φ q - Φ (γ τ)‖ ≤ ρ → q ∈ O ∧ ‖Ψ q - Ψ (γ τ)‖ ≤ η := by
  have loc : ∀ τ₀ : S¹, ∃ ρ, 0 < ρ ∧ ∀ q, ‖Φ q - Φ (γ τ₀)‖ < 2 * ρ → q ∈ O ∧ ‖Ψ q - Ψ (γ τ₀)‖ < η / 2 := fun τ₀ => by
    have h1 : {q | q ∈ O ∧ ‖Ψ q - Ψ (γ τ₀)‖ < η / 2} ∈ 𝓝 (γ τ₀) :=
      inter_mem (hO.mem_nhds (hγO τ₀)) (((hΨ.sub continuous_const).norm.isOpen_preimage _ isOpen_Iio).mem_nhds (by simpa using hη))
    rw [hΦ.nhds_eq_comap] at h1
    obtain ⟨U, hU, hUs⟩ := h1
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨r / 2, half_pos hr, fun q hq => hUs (hrU (by rw [mem_ball, dist_eq_norm]; linarith))⟩
  choose ρ hρ hρ' using loc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun τ₀ : S¹ => {τ | ‖Φ (γ τ) - Φ (γ τ₀)‖ < ρ τ₀}) fun τ₀ _ =>
    ((((hΦ.continuous.comp hγ).sub continuous_const).norm.isOpen_preimage _ isOpen_Iio).mem_nhds (by simpa using hρ τ₀))
  have hne : t.Nonempty := by
    obtain ⟨τ₀, h1, -⟩ := mem_iUnion₂.1 (ht.2 (mem_univ (0 : S¹))); exact ⟨τ₀, h1⟩
  refine ⟨t.inf' hne ρ, (Finset.lt_inf'_iff hne).2 fun τ _ => hρ τ, fun q τ hq => ?_⟩
  obtain ⟨τ₀, h1, h2⟩ := mem_iUnion₂.1 (ht.2 (mem_univ τ))
  have h2' : ‖Φ (γ τ) - Φ (γ τ₀)‖ < ρ τ₀ := h2
  have h3 := norm_add_le (Φ q - Φ (γ τ)) (Φ (γ τ) - Φ (γ τ₀))
  rw [sub_add_sub_cancel] at h3
  have h4 := hq.trans (Finset.inf'_le _ h1)
  obtain ⟨h5, h6⟩ := hρ' τ₀ q (by linarith)
  obtain ⟨-, h7⟩ := hρ' τ₀ (γ τ) (by linarith [hρ τ₀])
  refine ⟨h5, ?_⟩
  have h8 := norm_sub_le (Ψ q - Ψ (γ τ₀)) (Ψ (γ τ) - Ψ (γ τ₀))
  rw [sub_sub_sub_cancel_right] at h8
  linarith

variable {J : H.CompatibleJ} {P : PeriodicOrbit E Q}

/-- **Uniform exponential decay of holomorphic cylinders near a non-degenerate periodic orbit**, read by a smooth embedding `Φ` of the target.  The gradient is bounded by `B`, the loops are
`ε`-near those of trivial cylinders in `C⁰`; the constants do not depend on the length, which may be infinite, and `μ` is larger than the given admissible weight `d`. -/
theorem exists_cylinder_decay_emb [T2Space Q] [HasProperEmbedding E Q] (hn : 2 ≤ n) (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps)
    {Φ : Q → V} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ) (hemb : IsEmbedding Φ) (himm : ∀ q, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Φ q))
    {d : ℝ} (hd : IsAdmissibleWeight J P d) (h2 : d < 2 * Real.pi) (b : Bool) (B : ℝ) :
    ∃ μ, d < μ ∧ ∃ ρ, 0 < ρ ∧ ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (s₁ : WithBot ℝ) (s₂ : WithTop ℝ) (ε : ℝ), 0 < ε → ε ≤ ρ →
      IsJCyl J (cylI s₁ s₂) a u → (∀ p ∈ cylI s₁ s₂ ×ˢ (univ : Set ℝ), ‖fderiv ℝ (fun x => ((a x, Φ (u x)) : ℝ × V)) p‖ ≤ B) → EmbNear b P Φ γ.1 (cylI s₁ s₂) a u ε →
      ∃ c₀ : ℝ × ℝ, ∀ (j : ℕ) (p : ℝ × ℝ), p.1 ∈ inn 4 s₁ s₂ →
        ‖iteratedFDeriv ℝ j (fun x => ((a x, Φ (u x)) : ℝ × V) - stdCyl b P Φ γ.1 c₀ x) p‖ ≤ C j * √ε * (wL μ s₁ p.1 + wR μ s₂ p.1) := by
  obtain ⟨c, A, Ψ, O, hA, hE, hΨ, hO, hγO, hΨc, hAJ, hf⟩ := exists_tubeFun (J := J) hn hP hγ
  -- the map `Φ` as a function of the coordinates of the tube
  let e : V ≃L[ℝ] (Fin (finrank ℝ V) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hfi := fun i => hf (fun q => e (Φ q) i) (((contDiff_apply ℝ ℝ i).comp e.contDiff).contMDiff.comp hΦ)
  choose G₀ hG₀ O' hO' hγO' hGΦ using hfi
  let G : (Fin (finrank ℝ E) → ℝ) → V := fun x => e.symm fun i => G₀ i x
  have hG : ContDiff ℝ ∞ G := e.symm.contDiff.comp (contDiff_pi.2 hG₀)
  let O₁ : Set Q := O ∩ ⋂ i, O' i
  have hO₁ : IsOpen O₁ := hO.inter (isOpen_iInter_of_finite hO')
  have hγO₁ : ∀ t, γ.1 t ∈ O₁ := fun t => ⟨hγO t, mem_iInter.2 fun i => hγO' i t⟩
  have hGO : ∀ q ∈ O₁, G (Ψ q) = Φ q := fun q hq => by
    change e.symm _ = _
    rw [ContinuousLinearEquiv.symm_apply_eq]
    exact funext fun i => hGΦ i q (mem_iInter.1 hq.2 i)
  let G₁ : SFT.Orbit.Tgt (Fin (finrank ℝ E)) → ℝ × V := fun x => (x.1, G x.2)
  have hG₁ : ContDiff ℝ ∞ G₁ := contDiff_fst.prodMk (hG.comp contDiff_snd)
  -- the loop
  let y : ℝ → SFT.Orbit.Tgt (Fin (finrank ℝ E)) := fun t => (0, Ψ (γ.1 ((sgn b * P.k * t : ℝ) : S¹)))
  have hy : ContDiff ℝ ∞ y := contDiff_const.prodMk ((hΨ.comp γ.2.smooth).contDiff.comp (contDiff_const.mul contDiff_id))
  have hyp : ∀ t, y (t + 1) = y t := fun t => by simp only [y, per_sgnk]
  -- the differential of `G` along the loop
  have hK : IsCompact (range fun τ : S¹ => ((0 : ℝ), Ψ (γ.1 τ))) := isCompact_range (continuous_const.prodMk (hΨ.continuous.comp γ.2.continuous))
  have hinj : ∀ x ∈ range (fun τ : S¹ => ((0 : ℝ), Ψ (γ.1 τ))), Injective (fderiv ℝ G₁ x) := by
    rintro _ ⟨τ, rfl⟩
    have a0 : HasFDerivAt G₁ ((ContinuousLinearMap.fst ℝ ℝ _).prod ((fderiv ℝ G (Ψ (γ.1 τ))).comp (ContinuousLinearMap.snd ℝ ℝ _))) ((0 : ℝ), Ψ (γ.1 τ)) :=
      hasFDerivAt_fst.prodMk (HasFDerivAt.comp (g := G) (f := (Prod.snd : SFT.Orbit.Tgt (Fin (finrank ℝ E)) → _)) ((0 : ℝ), Ψ (γ.1 τ)) (hG.differentiable (by simp) _).hasFDerivAt hasFDerivAt_snd)
    obtain ⟨DΨ, hDΨ⟩ : ∃ D : E →L[ℝ] (Fin (finrank ℝ E) → ℝ), D = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) Ψ (γ.1 τ) := ⟨_, rfl⟩
    have a1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) Ψ (γ.1 τ) DΨ := hDΨ ▸ (hΨ.mdifferentiableAt (by simp)).hasMFDerivAt
    have a2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, V) (fun q => G (Ψ q)) (γ.1 τ) ((fderiv ℝ G (Ψ (γ.1 τ))).comp DΨ) := (hG.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt.comp _ a1
    have a3 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Φ (γ.1 τ) = (fderiv ℝ G (Ψ (γ.1 τ))).comp DΨ :=
      (Filter.EventuallyEq.mfderiv_eq (f₁ := Φ) (f := fun q => G (Ψ q)) (by filter_upwards [hO₁.mem_nhds (hγO₁ τ)] with q hq using (hGO q hq).symm)).trans a2.mfderiv
    have a4 : Injective ((fderiv ℝ G (Ψ (γ.1 τ))).comp DΨ) := by have := himm (γ.1 τ); rw [a3] at this; exact this
    have a5 : Injective DΨ := fun v w h => a4 (by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h])
    have a6 : Surjective DΨ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := DΨ.toLinearMap) (by simp)).1 a5
    rw [a0.fderiv]
    intro v w h
    replace h : ((v.1, fderiv ℝ G (Ψ (γ.1 τ)) v.2) : ℝ × V) = (w.1, fderiv ℝ G (Ψ (γ.1 τ)) w.2) := h
    obtain ⟨v', hv'⟩ := a6 v.2
    obtain ⟨w', hw'⟩ := a6 w.2
    have h3 : fderiv ℝ G (Ψ (γ.1 τ)) v.2 = fderiv ℝ G (Ψ (γ.1 τ)) w.2 := congrArg Prod.snd h
    refine Prod.ext (Prod.mk.inj h).1 ?_
    rw [← hv', ← hw'] at h3 ⊢
    exact congrArg DΨ (a4 h3)
  obtain ⟨η, hη, κ, hκ, hlow⟩ := exists_lower_bound hG₁ hK hinj
  obtain ⟨ρ₁, hρ₁, hnear⟩ := exists_near_loop hemb γ.2.continuous hO₁ hγO₁ hΨ.continuous hη
  obtain ⟨μ, hμ, ρ₂, hρ₂, C, hC, hdec⟩ := exists_cylinder_decay_C0 hP hγ c (Fintype.card_fin _) hA hE hΨ hγO hΨc hAJ hd h2 b (|B| / κ)
  set S₀ : ℕ → ℝ := C with hS₀
  -- the composition; the remainder is small of size `√ε (wL + wR)`, at most `2 √ε`
  choose C' hC'0 hC' using fun j => exists_comp_bound (C := C) hG₁ hy hyp j
  refine ⟨μ, hμ, min (min ρ₁ η) (min (κ * ρ₂) (κ * (1 / 4))), by positivity, fun j => C' j / √κ, fun j => div_nonneg (hC'0 j) (Real.sqrt_nonneg _), fun a u s₁ s₂ ε hε hερ hu hB hn' => ?_⟩
  have e1 : ε ≤ ρ₁ := hερ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : ε ≤ η := hερ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : ε / κ ≤ ρ₂ := by rw [div_le_iff₀ hκ, mul_comm]; exact hερ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : ε / κ ≤ 1 / 4 := by rw [div_le_iff₀ hκ, mul_comm]; exact hερ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hop : IsOpen (cylI s₁ s₂ ×ˢ (univ : Set ℝ)) := (isOpen_cylI s₁ s₂).prod isOpen_univ
  -- the loops in the tube
  have key : ∀ s ∈ cylI s₁ s₂, ∃ c₀ : ℝ × ℝ, ∀ t, u (s, t) ∈ O₁ ∧ ∃ (τ : S¹) (z : SFT.Orbit.Tgt (Fin (finrank ℝ E))), ‖z‖ ≤ η ∧ (a (s, t) - (sgn b * P.T * s + c₀.1), Ψ (u (s, t))) = ((0 : ℝ), Ψ (γ.1 τ)) + z ∧
      z = ((a (s, t), Ψ (u (s, t))) : SFT.Orbit.Tgt _) - trivCyl b P Ψ γ.1 c₀ (s, t) ∧ ‖z‖ ≤ ε / κ := fun s hs => by
    obtain ⟨c₀, hc₀⟩ := hn' s hs
    refine ⟨c₀, fun t => ?_⟩
    have h3 := hc₀ t
    set τ : S¹ := ((sgn b * P.k * (t + c₀.2) : ℝ) : S¹) with hτ
    have h4 : ‖Φ (u (s, t)) - Φ (γ.1 τ)‖ ≤ ε := (norm_snd_le (((a (s, t), Φ (u (s, t))) : ℝ × V) - stdCyl b P Φ γ.1 c₀ (s, t))).trans h3
    have h5 : ‖a (s, t) - (sgn b * P.T * s + c₀.1)‖ ≤ ε := (norm_fst_le (((a (s, t), Φ (u (s, t))) : ℝ × V) - stdCyl b P Φ γ.1 c₀ (s, t))).trans h3
    obtain ⟨h6, h7⟩ := hnear _ τ (h4.trans e1)
    set z : SFT.Orbit.Tgt (Fin (finrank ℝ E)) := (a (s, t) - (sgn b * P.T * s + c₀.1), Ψ (u (s, t)) - Ψ (γ.1 τ)) with hz
    have hzη : ‖z‖ ≤ η := max_le (h5.trans e2) h7
    have h8 : (a (s, t) - (sgn b * P.T * s + c₀.1), Ψ (u (s, t))) = ((0 : ℝ), Ψ (γ.1 τ)) + z := by rw [hz]; ext <;> simp
    refine ⟨h6, τ, z, hzη, h8, rfl, ?_⟩
    have h9 := (hlow _ ⟨τ, rfl⟩ z hzη).1
    rw [← h8] at h9
    have h10 : G₁ (a (s, t) - (sgn b * P.T * s + c₀.1), Ψ (u (s, t))) - G₁ ((0 : ℝ), Ψ (γ.1 τ)) = ((a (s, t), Φ (u (s, t))) : ℝ × V) - stdCyl b P Φ γ.1 c₀ (s, t) := by
      change ((a (s, t) - (sgn b * P.T * s + c₀.1), G (Ψ (u (s, t)))) : ℝ × V) - (0, G (Ψ (γ.1 τ))) = _
      rw [hGO _ h6, hGO _ (hγO₁ τ)]
      refine Prod.ext (sub_zero _) rfl
    rw [h10] at h9
    rw [le_div_iff₀ hκ]; linarith
  have huO : ∀ p ∈ cylI s₁ s₂ ×ˢ (univ : Set ℝ), u p ∈ O₁ := fun p hp => by obtain ⟨c₀, h⟩ := key p.1 hp.1; exact (h p.2).1
  -- the gradient in the tube
  have hgr : ∀ p ∈ cylI s₁ s₂ ×ˢ (univ : Set ℝ), ‖fderiv ℝ (fun x => ((a x, Ψ (u x)) : SFT.Orbit.Tgt (Fin (finrank ℝ E)))) p‖ ≤ |B| / κ := fun p hp => by
    obtain ⟨c₀, h⟩ := key p.1 hp.1
    obtain ⟨-, τ, z, hz, h8, -, -⟩ := h p.2
    obtain ⟨d1, -⟩ := hasFDerivAt_read hΨ ((hu.smooth_a.contDiffAt (hop.mem_nhds hp)).differentiableAt (by simp)) ((hu.smooth_u.contMDiffAt (hop.mem_nhds hp)).mdifferentiableAt (by simp))
    set k : ℝ := sgn b * P.T * p.1 + c₀.1 with hk
    set r : ℝ × ℝ → SFT.Orbit.Tgt (Fin (finrank ℝ E)) := fun x => (a x, Ψ (u x)) with hr
    have d2 : HasFDerivAt (fun x => r x - (k, 0)) (fderiv ℝ r p) p := d1.hasFDerivAt.sub_const _
    have d3 : HasFDerivAt (fun x => G₁ (r x - (k, 0))) ((fderiv ℝ G₁ (r p - (k, 0))).comp (fderiv ℝ r p)) p :=
      HasFDerivAt.comp (g := G₁) (f := fun x => r x - (k, 0)) p (hG₁.differentiable (by simp) _).hasFDerivAt d2
    have d4 : HasFDerivAt (fun x => ((a x, Φ (u x)) : ℝ × V)) ((fderiv ℝ G₁ (r p - (k, 0))).comp (fderiv ℝ r p)) p := by
      refine (d3.add_const ((k, 0) : ℝ × V)).congr_of_eventuallyEq ?_
      filter_upwards [hop.mem_nhds hp] with x hx
      change ((a x, Φ (u x)) : ℝ × V) = (a x - k, G (Ψ (u x) - 0)) + (k, 0)
      rw [sub_zero, hGO _ (huO x hx)]; ext <;> simp
    have h9 : r p - (k, 0) = ((0 : ℝ), Ψ (γ.1 τ)) + z := by rw [← h8]; exact Prod.ext rfl (sub_zero _)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h10 := (hlow _ ⟨τ, rfl⟩ z hz).2 (fderiv ℝ r p v)
    rw [← h9, ← ContinuousLinearMap.comp_apply, ← d4.fderiv] at h10
    have h11 := (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right ((hB p hp).trans (le_abs_self B)) (norm_nonneg v))
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ]; linarith
  obtain ⟨c₀, h3⟩ := hdec a u s₁ s₂ (ε / κ) (by positivity) e3 hu (fun p hp => (huO p hp).1) hgr fun s hs => by
    obtain ⟨c₀, h⟩ := key s hs
    refine ⟨c₀, fun t => ?_⟩
    obtain ⟨-, τ, z, -, -, h4, h5⟩ := h t
    rw [← h4]; exact h5
  refine ⟨c₀, fun j p hp => ?_⟩
  have hpI : p.1 ∈ cylI s₁ s₂ := mem_cylI hp (by rw [sub_self, abs_zero]; norm_num)
  set w := wL μ s₁ p.1 + wR μ s₂ p.1 with hw
  have hμ0 : 0 ≤ μ := (hd.1.trans hμ).le
  have hw0 : 0 ≤ w := add_nonneg (wL_nonneg _ _ _) (wR_nonneg _ _ _)
  have hw2 : w ≤ 2 := by linarith [wL_le_one hμ0 (by norm_num) hp, wR_le_one hμ0 (by norm_num) hp]
  have hsq : √(ε / κ) ≤ 1 / 2 := (Real.sqrt_le_sqrt e4).trans_eq (by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have h4 := hC' j (fun x => ((a x, Ψ (u x)) : SFT.Orbit.Tgt _) - trivCyl b P Ψ γ.1 c₀ x) (cylI s₁ s₂ ×ˢ univ) p c₀.2 (√(ε / κ) * w) hop ⟨hpI, mem_univ _⟩
    ((hu.smooth_a.prodMk (hΨ.comp_contMDiffOn hu.smooth_u).contDiffOn).sub (ContDiff.contDiffOn (((contDiff_const.mul contDiff_fst).add contDiff_const).prodMk
      ((hΨ.comp γ.2.smooth).contDiff.comp (contDiff_const.mul (contDiff_snd.add contDiff_const))))))
    (mul_nonneg (Real.sqrt_nonneg _) hw0) (by nlinarith [Real.sqrt_nonneg (ε / κ)]) fun i _ => (h3 i p hp).trans (le_of_eq (by ring))
  have h5 : iteratedFDeriv ℝ j (fun x => ((a x, Φ (u x)) : ℝ × V) - stdCyl b P Φ γ.1 c₀ x) p =
      iteratedFDeriv ℝ j (fun x => G₁ (y (x.2 + c₀.2) + (((a x, Ψ (u x)) : SFT.Orbit.Tgt _) - trivCyl b P Ψ γ.1 c₀ x)) - G₁ (y (x.2 + c₀.2))) p := by
    refine (Filter.EventuallyEq.iteratedFDeriv ℝ ?_ j).eq_of_nhds
    filter_upwards [hop.mem_nhds (show p ∈ _ from ⟨hpI, mem_univ _⟩)] with x hx
    have h6 : y (x.2 + c₀.2) + (((a x, Ψ (u x)) : SFT.Orbit.Tgt _) - trivCyl b P Ψ γ.1 c₀ x) = (a x - (sgn b * P.T * x.1 + c₀.1), Ψ (u x)) := by
      refine Prod.ext (zero_add _) ?_
      change Ψ _ + (Ψ (u x) - Ψ _) = Ψ (u x)
      abel
    rw [h6]
    change ((a x, Φ (u x)) : ℝ × V) - stdCyl b P Φ γ.1 c₀ x = (a x - (sgn b * P.T * x.1 + c₀.1), G (Ψ (u x))) - (0, G (Ψ (γ.1 _)))
    rw [hGO _ (huO x hx), hGO _ (hγO₁ _)]
    exact Prod.ext (sub_zero _).symm rfl
  rw [h5]
  refine h4.trans (le_of_eq ?_)
  rw [Real.sqrt_div hε.le]; ring

end Main

end SFT
