import SFT.Building.NodeDecay

/-!
# Holomorphic cylinders with small gradient

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.7 and 10.2.3: the parts of the long cylinders on which the loops are near constant loops.

The decay near a given point is `exists_jcyl_decay`.  Here the neighbourhood is uniform, since `Q` is compact and `J̃` does not depend on `a`; and a cylinder with small gradient never leaves it, for any length: the derivative decays from both ends, so its integral is small.

* `exists_uniform_decay`: `exists_jcyl_decay` with one radius for all points of `ℝ × Q`.
* **`exists_decay_of_small_gradient`**: there is `ρ > 0` such that a holomorphic cylinder over `(s₁, s₂)` with gradient at most `ρ` has derivatives at most `C e^{-μ d}`, where `d` is the distance from the ends; `C` does not depend on the cylinder and its length.
* **`exists_decaysOn_of_small_gradient`**: the difference from a point of `ℝ × Q` decays from both ends, for finite and for half infinite cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SFT.Orbit

noncomputable section

namespace SFT.Compactness

/-! ## 1. Integration of a derivative which decays from both ends -/

/-- A curve whose derivative is at most `ε (e^{-ν (s - α)} + e^{-ν (β - s)})` moves by at most `2 ε / ν`. -/
theorem norm_sub_le_of_two_exp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → W} {ν ε α β x y : ℝ} (hν : 0 < ν) (hε : 0 ≤ ε) (hx : α ≤ x) (hxy : x ≤ y) (hy : y ≤ β) (hf : ∀ s ∈ Icc x y, DifferentiableAt ℝ f s)
    (hb : ∀ s ∈ Icc x y, ‖deriv f s‖ ≤ ε * (Real.exp (-(ν * (s - α))) + Real.exp (-(ν * (β - s))))) : ‖f y - f x‖ ≤ 2 * ε / ν := by
  have h1 : ∀ s, HasDerivAt (fun s : ℝ => Real.exp (-(ν * (s - α)))) (Real.exp (-(ν * (s - α))) * (-(ν * 1))) s := fun s => ((((hasDerivAt_id s).sub_const α).const_mul ν).neg).exp
  have h2 : ∀ s, HasDerivAt (fun s : ℝ => Real.exp (-(ν * (β - s)))) (Real.exp (-(ν * (β - s))) * (-(ν * (-1)))) s := fun s => ((((hasDerivAt_id s).const_sub β).const_mul ν).neg).exp
  set B : ℝ → ℝ := fun s => ε / ν * ((Real.exp (-(ν * (β - s))) - Real.exp (-(ν * (s - α)))) - (Real.exp (-(ν * (β - x))) - Real.exp (-(ν * (x - α))))) with hB
  have hBd : ∀ s, HasDerivAt B (ε * (Real.exp (-(ν * (s - α))) + Real.exp (-(ν * (β - s))))) s := fun s => by
    refine ((((h2 s).sub (h1 s)).sub_const _).const_mul (ε / ν)).congr_deriv ?_
    field_simp; ring
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun s => f s - f x) (f' := deriv f) (a := x) (b := y)
    (fun s hs => ((hf s hs).continuousAt.sub continuousAt_const).continuousWithinAt) (fun s hs => ((hf s ⟨hs.1, hs.2.le⟩).hasDerivAt.sub_const _).hasDerivWithinAt)
    (B := B) (by simp [hB]) hBd (fun s hs => hb s ⟨hs.1, hs.2.le⟩) (right_mem_Icc.2 hxy)
  refine h.trans ?_
  have e1 : ∀ r : ℝ, 0 ≤ r → Real.exp (-(ν * r)) ≤ 1 := fun r hr => Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hν.le hr))
  have h3 := e1 (β - y) (by linarith)
  have h4 := e1 (x - α) (by linarith)
  have h5 := Real.exp_pos (-(ν * (y - α)))
  have h6 := Real.exp_pos (-(ν * (β - x)))
  rw [show 2 * ε / ν = ε / ν * 2 by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {N : ℕ} {Φ : Q → RN N}

/-- The equation is invariant under shifts of `ℝ`. -/
theorem _root_.SFT.IsJCyl.sub_const {I : Set ℝ} {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → Q} (h : IsJCyl J I a u) (c : ℝ) : IsJCyl J I (fun p => a p - c) u := by
  refine ⟨h.smooth_a.sub contDiffOn_const, h.smooth_u, fun s t => by rw [h.per_a], h.per_u, fun p hp => ?_⟩
  have e : ∀ v, cylT E (fun p => a p - c) u p v = cylT E a u p v := fun v => by
    simp only [cylT, fderiv_sub_const]
  rw [e, e]; exact h.eq p hp

/-! ## 2. A uniform neighbourhood -/

/-- **Decay near a point, with one radius for all points.** -/
theorem exists_uniform_decay [CompactSpace Q] (J : H.CompatibleJ) (hΦ : IsProperEmbedding E Φ) {μ : ℝ} (hμ : 0 < μ) (hμ' : μ < 2 * Real.pi) :
    ∃ r L C : ℝ, 0 < r ∧ 0 < L ∧ 0 ≤ C ∧ ∀ (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (s₁ s₂ c : ℝ) (q : Q), IsJCyl J (Ioo s₁ s₂) a u → (∀ p : ℝ × ℝ, p.1 ∈ Ioo s₁ s₂ → ‖((a p, Φ (u p)) : Tgt N) - (c, Φ q)‖ < r) →
      ∀ p : ℝ × ℝ, s₁ + L ≤ p.1 → p.1 + L ≤ s₂ → ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun p => ((a p, Φ (u p)) : Tgt N)) p‖ ≤ C * Real.exp (-(μ * min (p.1 - s₁) (s₂ - p.1))) := by
  have loc : ∀ q₀ : Q, ∃ r L C : ℝ, 0 < r ∧ 0 < L ∧ 0 ≤ C ∧ ∀ (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (s₁ s₂ : ℝ), IsJCyl J (Ioo s₁ s₂) a u → (∀ p : ℝ × ℝ, p.1 ∈ Ioo s₁ s₂ → |a p| < r ∧ ‖Φ (u p) - Φ q₀‖ < 2 * r) →
      ∀ p : ℝ × ℝ, s₁ + L ≤ p.1 → p.1 + L ≤ s₂ → ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun p => ((a p, Φ (u p)) : Tgt N)) p‖ ≤ C * Real.exp (-(μ * min (p.1 - s₁) (s₂ - p.1))) := fun q₀ => by
    obtain ⟨V, hV, L, C, hL, hC, h⟩ := exists_jcyl_decay J hΦ.contMDiff 0 q₀ hμ hμ'
    rw [nhds_prod_eq] at hV
    obtain ⟨V₁, hV₁, V₂, hV₂, hVV⟩ := Filter.mem_prod_iff.1 hV
    rw [hΦ.isClosedEmbedding.isEmbedding.nhds_eq_comap] at hV₂
    obtain ⟨V₃, hV₃, hV₃₂⟩ := hV₂
    obtain ⟨r₁, hr₁, h1⟩ := Metric.mem_nhds_iff.1 hV₁
    obtain ⟨r₂, hr₂, h2⟩ := Metric.mem_nhds_iff.1 hV₃
    refine ⟨min r₁ (r₂ / 2), L, C, lt_min hr₁ (by positivity), hL, hC, fun a u s₁ s₂ hu hin => h a u s₁ s₂ hu fun p hp => hVV (mk_mem_prod (h1 ?_) (hV₃₂ (h2 ?_)))⟩
    · rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact (hin p hp).1.trans_le (min_le_left _ _)
    · rw [mem_ball, dist_eq_norm]
      have := (hin p hp).2; have h3 := min_le_right r₁ (r₂ / 2)
      linarith
  choose r L C hr hL hC h using loc
  obtain ⟨F, -, hF⟩ := (isCompact_univ (X := Q)).elim_nhds_subcover (fun q₀ => {q | ‖Φ q - Φ q₀‖ < r q₀}) fun q₀ _ =>
    ((hΦ.contMDiff.continuous.sub continuous_const).norm.isOpen_preimage _ isOpen_Iio).mem_nhds (by simpa using hr q₀)
  rcases F.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, 1, 0, one_pos, one_pos, le_rfl, fun a u s₁ s₂ c q => ?_⟩
    simpa using hF (mem_univ q)
  have hC' : ∀ q ∈ F, C q ≤ ∑ q ∈ F, C q := fun q hq => Finset.single_le_sum (fun q _ => hC q) hq
  have hL' : ∀ q ∈ F, L q ≤ ∑ q ∈ F, L q := fun q hq => Finset.single_le_sum (fun q _ => (hL q).le) hq
  refine ⟨F.inf' hne r, ∑ q ∈ F, L q, ∑ q ∈ F, C q, (Finset.lt_inf'_iff _).2 fun q _ => hr q, Finset.sum_pos (fun q _ => hL q) hne, Finset.sum_nonneg fun q _ => hC q, fun a u s₁ s₂ c q hu hin p hp1 hp2 j hj1 hj3 => ?_⟩
  obtain ⟨q₀, hq₀, hq⟩ := mem_iUnion₂.1 (hF (mem_univ q))
  have hq : ‖Φ q - Φ q₀‖ < r q₀ := hq
  have h1 := h q₀ (fun p => a p - c) u s₁ s₂ (hu.sub_const c) (fun p hp => by
    have h2 := (hin p hp).trans_le (Finset.inf'_le r hq₀)
    rw [Prod.norm_def, max_lt_iff] at h2
    have h3 : ‖Φ (u p) - Φ q‖ < r q₀ := h2.2
    refine ⟨h2.1, ?_⟩
    have := norm_sub_le_norm_sub_add_norm_sub (Φ (u p)) (Φ q) (Φ q₀)
    linarith) p (by linarith [hL' q₀ hq₀]) (by linarith [hL' q₀ hq₀]) j hj1 hj3
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have e : ‖iteratedFDeriv ℝ (m + 1) (fun p => ((a p - c, Φ (u p)) : Tgt N)) p‖ = ‖iteratedFDeriv ℝ (m + 1) (fun p => ((a p, Φ (u p)) : Tgt N)) p‖ := by
    have e1 : (fun p => ((a p - c, Φ (u p)) : Tgt N)) = fun p => ((a p, Φ (u p)) : Tgt N) - (c, 0) := funext fun p => Prod.ext rfl (sub_zero _).symm
    rw [e1, ← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv]
    congr 2
    exact funext fun x => fderiv_sub_const _
  rw [← e]
  exact h1.trans (mul_le_mul_of_nonneg_right (hC' q₀ hq₀) (Real.exp_pos _).le)

/-! ## 3. Small gradient -/

/-- **A holomorphic cylinder with small gradient stays near a point, and its derivatives decay from both ends**, with every rate `μ < 2π`; the constants do not depend on the length. -/
theorem exists_decay_of_small_gradient [CompactSpace Q] (J : H.CompatibleJ) (hΦ : IsProperEmbedding E Φ) {μ : ℝ} (hμ : 0 < μ) (hμ' : μ < 2 * Real.pi) :
    ∃ ρ L C : ℝ, 0 < ρ ∧ 0 < L ∧ 0 ≤ C ∧ ∀ (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (s₁ s₂ : ℝ), IsJCyl J (Ioo s₁ s₂) a u → (∀ p : ℝ × ℝ, p.1 ∈ Ioo s₁ s₂ → ‖fderiv ℝ (fun p => ((a p, Φ (u p)) : Tgt N)) p‖ ≤ ρ) →
      ∀ p : ℝ × ℝ, s₁ + L ≤ p.1 → p.1 + L ≤ s₂ → ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun p => ((a p, Φ (u p)) : Tgt N)) p‖ ≤ C * Real.exp (-(μ * min (p.1 - s₁) (s₂ - p.1))) := by
  obtain ⟨r, L₀, C, hr, hL₀, hC, h⟩ := exists_uniform_decay J hΦ hμ hμ'
  set ν := μ / 2 with hν
  have hν0 : 0 < ν := by positivity
  set ε := ν * r / 8 with hε
  have hε0 : 0 < ε := by positivity
  -- the depth from which on the decay gives a small bound
  obtain ⟨L, hLL, hL⟩ : ∃ L, L₀ ≤ L ∧ C * Real.exp (-(ν * L)) ≤ ε := by
    have h1 : Tendsto (fun L : ℝ => C * Real.exp (-(ν * L))) atTop (𝓝 (C * 0)) := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hν0)).const_mul C
    rw [mul_zero] at h1
    obtain ⟨L, h2, h3⟩ := ((eventually_ge_atTop L₀).and (h1.eventually (gt_mem_nhds hε0))).exists
    exact ⟨L, h2, h3.le⟩
  have hL0 : 0 < L := hL₀.trans_le hLL
  set ρ := min (r / 8) (ε * Real.exp (-(ν * L))) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρr : ρ ≤ r / 8 := min_le_left _ _
  refine ⟨ρ, L₀, C, hρ0, hL₀, hC, fun a u s₁ s₂ hu hg p₀ hp1 hp2 => ?_⟩
  set F : ℝ × ℝ → Tgt N := fun p => (a p, Φ (u p)) with hF
  have hop : IsOpen (Ioo s₁ s₂ ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hFs : ContDiffOn ℝ ∞ F (Ioo s₁ s₂ ×ˢ univ) := hu.smooth_a.prodMk (hΦ.contMDiff.comp_contMDiffOn hu.smooth_u).contDiffOn
  have hFd : ∀ p : ℝ × ℝ, p.1 ∈ Ioo s₁ s₂ → DifferentiableAt ℝ F p := fun p hp => (hFs.contDiffAt (hop.mem_nhds ⟨hp, mem_univ _⟩)).differentiableAt (by simp)
  have hper : ∀ s, Function.Periodic (fun t => F (s, t)) 1 := fun s t => Prod.ext (hu.per_a s t) (congrArg Φ (hu.per_u s t))
  have hs₀ : p₀.1 ∈ Ioo s₁ s₂ := ⟨by linarith, by linarith⟩
  set s₀ := p₀.1
  have hder : ∀ x ∈ Ioo s₁ s₂, ∀ t, HasDerivAt (fun x : ℝ => F (x, t)) (fderiv ℝ F (x, t) (1, 0)) x := fun x hx t => (hFd (x, t) hx).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
  have hn1 : ∀ p, ‖fderiv ℝ F p (1, 0)‖ ≤ ‖fderiv ℝ F p‖ := fun p => by
    refine ((fderiv ℝ F p).le_opNorm _).trans (le_of_eq ?_)
    rw [Prod.norm_mk, norm_zero, norm_one, max_eq_left zero_le_one, mul_one]
  -- the loop at `s₀` is short
  have hloop : ∀ t, ‖F (s₀, t) - F (s₀, 0)‖ ≤ r / 8 := fun t => by
    obtain ⟨t', ht', he⟩ := (hper s₀).exists_mem_Ico₀ one_pos t
    have he : F (s₀, t) = F (s₀, t') := he
    rw [he]
    have h1 : ∀ x, HasDerivAt (fun t : ℝ => F (s₀, t)) (fderiv ℝ F (s₀, x) (0, 1)) x := fun x => (hFd (s₀, x) hs₀).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x s₀).prodMk (hasDerivAt_id x))
    have h2 := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => F (s₀, t)) (C := ρ) (fun x _ => (h1 x).hasDerivWithinAt) (fun x _ => by
      refine ((fderiv ℝ F (s₀, x)).le_opNorm _).trans ?_
      rw [Prod.norm_mk, norm_zero, norm_one, max_eq_right zero_le_one, mul_one]; exact hg _ hs₀) (mem_univ 0) (mem_univ t')
    refine h2.trans ?_
    rw [sub_zero, Real.norm_of_nonneg ht'.1]
    nlinarith [ht'.1, ht'.2.le]
  -- the loops near `s₀`
  have hnear : ∀ p : ℝ × ℝ, p.1 ∈ Ioo s₁ s₂ → |p.1 - s₀| ≤ 1 → ‖F p - F (s₀, 0)‖ < r := fun p hp hp' => by
    have h2 := (convex_Ioo s₁ s₂).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => F (x, p.2)) (C := ρ) (fun x hx => (hder x hx p.2).hasDerivWithinAt) (fun x hx => (hn1 _).trans (hg _ hx)) hs₀ hp
    have h3 : ‖F p - F (s₀, p.2)‖ ≤ ρ * |p.1 - s₀| := h2
    have h4 := norm_sub_le_norm_sub_add_norm_sub (F p) (F (s₀, p.2)) (F (s₀, 0))
    nlinarith [hloop p.2, abs_nonneg (p.1 - s₀)]
  -- one step: on an interval on which `F` is in the ball of radius `r` it is in the ball of radius `r / 2`
  have step : ∀ α β : ℝ, s₁ ≤ α → β ≤ s₂ → s₀ ∈ Ioo α β → (∀ p : ℝ × ℝ, p.1 ∈ Ioo α β → ‖F p - F (s₀, 0)‖ < r) → ∀ p : ℝ × ℝ, p.1 ∈ Ioo α β → ‖F p - F (s₀, 0)‖ ≤ r / 2 := fun α β hα hβ hs hin p hp => by
    have hsub : Ioo α β ⊆ Ioo s₁ s₂ := Ioo_subset_Ioo hα hβ
    have hdec := h a u α β (a (s₀, 0)) (u (s₀, 0)) (hu.mono hsub) hin
    have hbd : ∀ x ∈ Ioo α β, ∀ t, ‖fderiv ℝ F (x, t)‖ ≤ ε * (Real.exp (-(ν * (x - α))) + Real.exp (-(ν * (β - x)))) := fun x hx t => by
      have e1 := Real.exp_pos (-(ν * (x - α)))
      have e2 := Real.exp_pos (-(ν * (β - x)))
      by_cases h1 : α + L ≤ x ∧ x + L ≤ β
      · have h2 := hdec (x, t) (by change α + L₀ ≤ x; linarith) (by change x + L₀ ≤ β; linarith) 1 le_rfl (by norm_num)
        rw [norm_iteratedFDeriv_one] at h2
        refine h2.trans ?_
        change C * Real.exp (-(μ * min (x - α) (β - x))) ≤ _
        have h3 : L ≤ min (x - α) (β - x) := le_min (by linarith) (by linarith)
        have h4 : Real.exp (-(μ * min (x - α) (β - x))) ≤ Real.exp (-(ν * L)) * Real.exp (-(ν * min (x - α) (β - x))) := by
          rw [← Real.exp_add, Real.exp_le_exp, hν]; nlinarith
        have h5 : Real.exp (-(ν * min (x - α) (β - x))) ≤ Real.exp (-(ν * (x - α))) + Real.exp (-(ν * (β - x))) := by
          rcases min_choice (x - α) (β - x) with h6 | h6 <;> rw [h6] <;> linarith
        calc _ ≤ C * (Real.exp (-(ν * L)) * Real.exp (-(ν * min (x - α) (β - x)))) := mul_le_mul_of_nonneg_left h4 hC
          _ = C * Real.exp (-(ν * L)) * Real.exp (-(ν * min (x - α) (β - x))) := by ring
          _ ≤ ε * _ := mul_le_mul hL h5 (Real.exp_pos _).le hε0.le
      · refine (hg (x, t) (hsub hx)).trans ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left ?_ hε0.le))
        rcases not_and_or.1 h1 with h2 | h2
        · have : Real.exp (-(ν * L)) ≤ Real.exp (-(ν * (x - α))) := Real.exp_le_exp.2 (by nlinarith [not_le.1 h2])
          linarith
        · have : Real.exp (-(ν * L)) ≤ Real.exp (-(ν * (β - x))) := Real.exp_le_exp.2 (by nlinarith [not_le.1 h2])
          linarith
    have hmove : ∀ x y, α < x → x ≤ y → y < β → ∀ t, ‖F (y, t) - F (x, t)‖ ≤ r / 4 := fun x y hx hxy hy t => by
      have hm : ∀ s ∈ Icc x y, s ∈ Ioo α β := fun s hs => ⟨hx.trans_le hs.1, hs.2.trans_lt hy⟩
      refine (norm_sub_le_of_two_exp (f := fun s => F (s, t)) hν0 hε0.le hx.le hxy hy.le (fun s hs => (hder s (hsub (hm s hs)) t).differentiableAt) fun s hs => ?_).trans (le_of_eq ?_)
      · rw [(hder s (hsub (hm s hs)) t).deriv]
        exact (hn1 _).trans (hbd s (hm s hs) t)
      · rw [hε]; field_simp; norm_num
    have h1 : ‖F p - F (s₀, p.2)‖ ≤ r / 4 := by
      rcases le_total s₀ p.1 with h2 | h2
      · exact hmove s₀ p.1 hs.1 h2 hp.2 p.2
      · rw [norm_sub_rev]; exact hmove p.1 s₀ hp.1 h2 hs.2 p.2
    have h2 := norm_sub_le_norm_sub_add_norm_sub (F p) (F (s₀, p.2)) (F (s₀, 0))
    linarith [hloop p.2]
  -- `F` never leaves the ball
  have hall : ∀ p : ℝ × ℝ, p.1 ∈ Ioo s₁ s₂ → ‖F p - F (s₀, 0)‖ < r := by
    by_contra! hneg
    obtain ⟨p₁, hp₁, hp₁r⟩ := hneg
    have hm : ∀ x ∈ uIcc s₀ p₁.1, x ∈ Ioo s₁ s₂ := fun x hx => (ordConnected_Ioo.uIcc_subset hs₀ hp₁) hx
    -- the points between `s₀` and `p₁` where `F` is not in the ball
    set K : Set (ℝ × ℝ) := {p | p ∈ uIcc s₀ p₁.1 ×ˢ Icc (0 : ℝ) 1 ∧ r ≤ ‖F p - F (s₀, 0)‖} with hK
    have hKc : IsCompact K := by
      have h1 : ContinuousOn (fun p => ‖F p - F (s₀, 0)‖) (uIcc s₀ p₁.1 ×ˢ Icc (0 : ℝ) 1) := fun p hp => ((hFd p (hm _ hp.1)).continuousAt.sub continuousAt_const).norm.continuousWithinAt
      exact h1.preimage_isClosed_of_isClosed (isCompact_uIcc.prod isCompact_Icc).isClosed isClosed_Ici |> fun h2 => (isCompact_uIcc.prod isCompact_Icc).of_isClosed_subset h2 inter_subset_left
    have hred : ∀ p : ℝ × ℝ, p.1 ∈ uIcc s₀ p₁.1 → r ≤ ‖F p - F (s₀, 0)‖ → ∃ t, (p.1, t) ∈ K := fun p hp hpr => by
      obtain ⟨t, ht, he⟩ := (hper p.1).exists_mem_Ico₀ one_pos p.2
      have he : F p = F (p.1, t) := he
      exact ⟨t, ⟨hp, ht.1, ht.2.le⟩, by rw [← he]; exact hpr⟩
    obtain ⟨t₁, ht₁⟩ := hred p₁ right_mem_uIcc hp₁r
    obtain ⟨p₂, hp₂, hmin⟩ := hKc.exists_isMinOn ⟨_, ht₁⟩ (f := fun p => |p.1 - s₀|) (by fun_prop)
    have hp₂s := hm _ hp₂.1.1
    have hx1 : 1 < |p₂.1 - s₀| := not_le.1 fun h1 => absurd (hnear p₂ hp₂s h1) (not_lt.2 hp₂.2)
    have hside : ∀ p : ℝ × ℝ, p.1 ∈ uIcc s₀ p₂.1 → p.1 ≠ p₂.1 → ‖F p - F (s₀, 0)‖ < r := fun p hp hne => by
      by_contra hge
      obtain ⟨t, ht⟩ := hred p (uIcc_subset_uIcc_left hp₂.1.1 hp) (not_lt.1 hge)
      have h1 : |p₂.1 - s₀| ≤ |p.1 - s₀| := isMinOn_iff.1 hmin (p.1, t) ht
      rcases le_total s₀ p₂.1 with h2 | h2
      · rw [uIcc_of_le h2] at hp
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hp.1])] at h1
        exact hne (le_antisymm hp.2 (by linarith))
      · rw [uIcc_of_ge h2] at hp
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [hp.2])] at h1
        exact hne (le_antisymm (by linarith) hp.1)
    -- hence `F p₂` is in the ball of radius `r / 2`
    have hlim : Tendsto (fun x : ℝ => ‖F (x, p₂.2) - F (s₀, 0)‖) (𝓝 p₂.1) (𝓝 ‖F p₂ - F (s₀, 0)‖) :=
      (((hFd p₂ hp₂s).continuousAt.comp (f := fun x : ℝ => (x, p₂.2)) (x := p₂.1) (by fun_prop)).sub continuousAt_const).norm
    have hfin : ‖F p₂ - F (s₀, 0)‖ ≤ r / 2 := by
      rcases le_total s₀ p₂.1 with h2 | h2
      · rw [abs_of_nonneg (by linarith)] at hx1
        rw [uIcc_of_le h2] at hside
        have h3 := step (max s₁ (s₀ - 1)) p₂.1 (le_max_left _ _) hp₂s.2.le ⟨max_lt hs₀.1 (by linarith), by linarith⟩ fun p hp => by
          rcases le_total s₀ p.1 with h4 | h4
          · exact hside p ⟨h4, hp.2.le⟩ hp.2.ne
          · exact hnear p ⟨(le_max_left _ _).trans_lt hp.1, by linarith [hs₀.2]⟩ (by rw [abs_of_nonpos (by linarith)]; linarith [(le_max_right s₁ (s₀ - 1)).trans_lt hp.1])
        refine le_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s := Iio p₂.1))) ?_
        filter_upwards [Ioo_mem_nhdsLT (show max s₁ (s₀ - 1) < p₂.1 from max_lt hp₂s.1 (by linarith))] with x hx using h3 (x, p₂.2) hx
      · rw [abs_of_nonpos (by linarith)] at hx1
        rw [uIcc_of_ge h2] at hside
        have h3 := step p₂.1 (min s₂ (s₀ + 1)) hp₂s.1.le (min_le_left _ _) ⟨by linarith, lt_min hs₀.2 (by linarith)⟩ fun p hp => by
          rcases le_total p.1 s₀ with h4 | h4
          · exact hside p ⟨hp.1.le, h4⟩ hp.1.ne'
          · exact hnear p ⟨by linarith [hs₀.1], hp.2.trans_le (min_le_left _ _)⟩ (by rw [abs_of_nonneg (by linarith)]; linarith [hp.2.trans_le (min_le_right s₂ (s₀ + 1))])
        refine le_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s := Ioi p₂.1))) ?_
        filter_upwards [Ioo_mem_nhdsGT (show p₂.1 < min s₂ (s₀ + 1) from lt_min hp₂s.2 (by linarith))] with x hx using h3 (x, p₂.2) hx
    linarith [hp₂.2]
  exact h a u s₁ s₂ (a (s₀, 0)) (u (s₀, 0)) hu hall p₀ hp1 hp2

/-! ## 4. The remainders -/

/-- **The class of the points on a cylinder**: there are `ρ > 0` and `L` such that a holomorphic cylinder over `(S₀, R - S₀)` or `(S₀, ∞)` with gradient at most `ρ` has a point `(c, q)` of `ℝ × Q`, the value in the middle or the limit, such that the difference from it decays
from each end, with every rate `μ < 2π`; the constant `M` depends on `S₀` only, and not on the length `R`. -/
theorem exists_decaysOn_of_small_gradient [CompactSpace Q] (J : H.CompatibleJ) (hΦ : IsProperEmbedding E Φ) {μ : ℝ} (hμ : 0 < μ) (hμ' : μ < 2 * Real.pi) :
    ∃ ρ L : ℝ, 0 < ρ ∧ 0 < L ∧ ∀ S₀ : ℝ, ∃ M, 0 ≤ M ∧ ∀ (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (fin : Prop) (R : ℝ), (fin → 2 * S₀ + 2 * L + 4 ≤ R) → IsJCyl J (cylI S₀ (cylTop fin S₀ R)) a u →
      (∀ p : ℝ × ℝ, p.1 ∈ cylI S₀ (cylTop fin S₀ R) → ‖fderiv ℝ (fun p => ((a p, Φ (u p)) : Tgt N)) p‖ ≤ ρ) → ∃ (c : ℝ) (q : Q),
        DecaysOn (S₀ + L) M μ fin R (fun p => ((a p, Φ (u p)) : Tgt N) - (c, Φ q)) ∧
        (fin → ∀ ϑ : ℝ, DecaysOn (S₀ + L) M μ fin R fun z => ((a (R - z.1, ϑ - z.2), Φ (u (R - z.1, ϑ - z.2))) : Tgt N) - (c, Φ q)) := by
  obtain ⟨ρ, L, C, hρ, hL, hC, h⟩ := exists_decay_of_small_gradient J hΦ hμ hμ'
  refine ⟨ρ, L, hρ, hL, fun S₀ => ⟨C * Real.exp (μ * (S₀ + 4)) * (1 + Real.exp (2 * μ) / μ), by positivity, fun a u fin R hR hu hg => ?_⟩⟩
  set F : ℝ × ℝ → Tgt N := fun p => (a p, Φ (u p)) with hF
  have hmem : ∀ s, s ∈ cylI S₀ (cylTop fin S₀ R) ↔ S₀ < s ∧ (fin → s < R - S₀) := fun s => mem_cylI_top
  have hop : IsOpen (cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) ×ˢ (univ : Set ℝ)) := (isOpen_cylI _ _).prod isOpen_univ
  have hFs : ContDiffOn ℝ ∞ F (cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) ×ˢ univ) := hu.smooth_a.prodMk (hΦ.contMDiff.comp_contMDiffOn hu.smooth_u).contDiffOn
  have hper : ∀ s t, F (s, t + 1) = F (s, t) := fun s t => Prod.ext (hu.per_a s t) (congrArg Φ (hu.per_u s t))
  -- the bound at a point whose distance from the ends is at least `x - S₀ - 4`
  have hb : ∀ (j : ℕ), 1 ≤ j → j ≤ 3 → ∀ (p : ℝ × ℝ) (x : ℝ), S₀ + L ≤ p.1 → (fin → p.1 + L ≤ R - S₀) → x - 4 ≤ p.1 → (fin → x - 4 ≤ R - p.1) → ‖iteratedFDeriv ℝ j F p‖ ≤ C * Real.exp (μ * (S₀ + 4)) * Real.exp (-(μ * x)) := fun j hj1 hj3 p x hp1 hp2 hx1 hx2 => by
    obtain ⟨s₂, h1, h2, h3⟩ : ∃ s₂ : ℝ, Ioo S₀ s₂ ⊆ cylI S₀ (cylTop fin S₀ R) ∧ p.1 + L ≤ s₂ ∧ x - S₀ - 4 ≤ s₂ - p.1 := by
      by_cases hb : fin
      · exact ⟨R - S₀, fun s hs => (hmem s).2 ⟨hs.1, fun _ => hs.2⟩, hp2 hb, by linarith [hx2 hb]⟩
      · exact ⟨max (p.1 + L) (x + p.1 - S₀), fun s hs => (hmem s).2 ⟨hs.1, fun h => absurd h hb⟩, le_max_left _ _, by linarith [le_max_right (p.1 + L) (x + p.1 - S₀)]⟩
    refine (h a u S₀ s₂ (hu.mono h1) (fun p hp => hg p (h1 hp)) p hp1 h2 j hj1 hj3).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
    have h5 : x - S₀ - 4 ≤ min (p.1 - S₀) (s₂ - p.1) := le_min (by linarith) h3
    nlinarith
  have hb1 : ∀ j, 1 ≤ j → j ≤ 3 → ∀ p : ℝ × ℝ, S₀ + L < p.1 → (fin → p.1 < R / 2 + 2) → ‖iteratedFDeriv ℝ j F p‖ ≤ C * Real.exp (μ * (S₀ + 4)) * Real.exp (-(μ * p.1)) := fun j hj1 hj3 p h1 h2 =>
    hb j hj1 hj3 p p.1 h1.le (fun hf => by linarith [h2 hf, hR hf]) (by linarith) fun hf => by linarith [h2 hf]
  have hsub : {p : ℝ × ℝ | S₀ + L < p.1 ∧ (fin → p.1 < R / 2 + 2)} ⊆ cylI S₀ (cylTop fin S₀ R) ×ˢ (univ : Set ℝ) := fun p hp =>
    ⟨(hmem _).2 ⟨by linarith [hp.1], fun hb => by linarith [hp.2 hb, hR hb]⟩, mem_univ _⟩
  -- the point
  obtain ⟨c, q, hc, hc'⟩ : ∃ (c : ℝ) (q : Q), (fin → ((c, Φ q) : Tgt N) = F (R / 2, 0)) ∧ (¬fin → Tendsto (fun s : ℝ => F (s, 0)) atTop (𝓝 (c, Φ q))) := by
    by_cases hf : fin
    · exact ⟨a (R / 2, 0), u (R / 2, 0), fun _ => rfl, fun h => absurd hf h⟩
    set M' := C * Real.exp (μ * (S₀ + 4)) with hM'
    have hcau : CauchySeq fun s : ℝ => F (s, 0) := by
      rw [Metric.cauchySeq_iff']
      intro e he
      have h1 : Tendsto (fun s : ℝ => M' / μ * Real.exp (-(μ * s))) atTop (𝓝 (M' / μ * 0)) := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ)).const_mul _
      rw [mul_zero] at h1
      obtain ⟨s, h2, h3⟩ := ((eventually_gt_atTop (S₀ + L)).and (h1.eventually (gt_mem_nhds he))).exists
      refine ⟨s, fun s' hs' => ?_⟩
      have h4 : ∀ x ∈ Icc s s', HasDerivAt (fun x : ℝ => F (x, 0)) (fderiv ℝ F (x, 0) (1, 0)) x := fun x hx =>
        ((hFs.contDiffAt (hop.mem_nhds (hsub ⟨h2.trans_le hx.1, fun h => absurd h hf⟩))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ)))
      rw [dist_eq_norm]
      refine (norm_sub_le_of_exp hμ (by positivity) hs' (fun x hx => (h4 x hx).differentiableAt) fun x hx => ?_).trans_lt h3
      rw [(h4 x hx).deriv]
      refine ((fderiv ℝ F (x, 0)).le_opNorm _).trans ?_
      rw [Prod.norm_mk, norm_zero, norm_one, max_eq_left zero_le_one, mul_one, ← norm_iteratedFDeriv_one]
      exact hb1 1 le_rfl (by norm_num) (x, 0) (h2.trans_le hx.1) fun h => absurd h hf
    obtain ⟨⟨c, w⟩, hw⟩ := cauchySeq_tendsto_of_complete hcau
    obtain ⟨q, rfl⟩ : w ∈ range Φ := hΦ.isClosed_range.mem_of_tendsto ((continuous_snd.tendsto _).comp hw) (Eventually.of_forall fun s => ⟨_, rfl⟩)
    exact ⟨c, q, fun h => absurd h hf, fun _ => hw⟩
  refine ⟨c, q, decaysOn_of_derivs hμ (by positivity) (hFs.mono hsub) hper hb1 (fun hf => by linarith [hR hf]) hc hc', fun hf ϑ => ?_⟩
  set z₀ : ℝ × ℝ := (R, ϑ) with hz₀
  refine decaysOn_of_derivs (F := fun z => F (z₀ - z)) (t₀ := ϑ) hμ (by positivity) (hFs.comp (contDiff_const.sub contDiff_id).contDiffOn fun z hz => ⟨(hmem _).2 ⟨?_, fun _ => ?_⟩, mem_univ _⟩) (fun s t => ?_) (fun j hj1 hj3 z h1 h2 => ?_) (fun hf => by linarith [hR hf]) (fun _ => ?_) fun h => absurd hf h
  · change S₀ < R - z.1; linarith [hz.2 hf, hR hf]
  · change R - z.1 < R - S₀; linarith [hz.1]
  · rw [show z₀ - (s, t) = (R - s, ϑ - (t + 1) + 1) from Prod.ext rfl (by change ϑ - t = ϑ - (t + 1) + 1; ring)]
    exact (hper _ _).symm
  · rw [norm_iteratedFDeriv_reflect]
    have e1 : (z₀ - z).1 = R - z.1 := rfl
    exact hb j hj1 hj3 (z₀ - z) z.1 (by rw [e1]; linarith [h2 hf, hR hf]) (fun _ => by rw [e1]; linarith) (by rw [e1]; linarith [h2 hf]) fun _ => by rw [e1]; linarith
  · rw [hc hf]; congr 1; exact Prod.ext (by change R / 2 = R - R / 2; ring) (sub_self _).symm

end SFT.Compactness
