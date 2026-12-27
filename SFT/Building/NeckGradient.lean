import SFT.Building.NeckTube
import SFT.Building.ConvergesElliptic

/-!
# A bound for the gradient of holomorphic cylinders near a periodic orbit

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 5.1 and 10.2.1; Hofer, *Pseudoholomorphic curves in symplectizations with applications
to the Weinstein conjecture in dimension three*, Invent. Math. 114 (1993), §3. The argument is ours: no smallness of the area is used, since all maps are near one orbit.

If the gradients of cylinders which tend to the orbit are not bounded, then a rescaling converges to a holomorphic plane over the orbit with bounded gradient, which is not constant. Its first coordinate is affine,
so its energy `∫ |∇a|²/(1 + (a - c)²)` over large discs is large, and the energy of the cylinders is bounded by the area and the integrals over the boundary (`exists_energy_bound`).

* **`exists_gradient_bound_tube`**, in the coordinates of a tube.
* **`exists_gradient_bound`**, for an embedding `Φ` of the target.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler SFT.Fredholm

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

/-! ## 1. Uniform convergence on compact sets -/

/-- Local uniform convergence is uniform on compact sets. -/
theorem eventually_on_compact {F : Type*} [PseudoMetricSpace F] {f : ℕ → ℂ → F} {g : ℂ → F} (h : ∀ z, ∃ r, 0 < r ∧ TendstoUniformlyOn f g atTop (ball z r)) {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ K, dist (g z) (f n z) < ε := by
  choose r hr hu using h
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun z => ball z (r z)) fun z _ => ball_mem_nhds z (hr z)
  filter_upwards [(Finset.eventually_all t).2 fun z _ => Metric.tendstoUniformlyOn_iff.1 (hu z) ε hε] with n hn z hz
  obtain ⟨w, hw, hz'⟩ := mem_iUnion₂.1 (ht hz)
  exact hn w hw z hz'

theorem eq_re_im (v : ℂ) : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp

theorem grad_alg {K M X Y p q : ℝ} (hM : 0 < M) (h : K ^ 2 = p ^ 2 + q ^ 2) (b1 : |p - M⁻¹ * X| ≤ K / 4) (b2 : |q - M⁻¹ * Y| ≤ K / 4) : (K * M) ^ 2 / 4 ≤ X ^ 2 + Y ^ 2 := by
  have b3 : ∀ q r δ : ℝ, |q - r| ≤ δ → q ^ 2 / 2 - δ ^ 2 ≤ r ^ 2 := fun q r δ hq => by
    have : (q - r) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs (q - r)]; exact pow_le_pow_left₀ (abs_nonneg _) hq 2
    nlinarith [sq_nonneg (q - 2 * r)]
  have b4 := b3 _ _ _ b1
  have b5 := b3 _ _ _ b2
  have b6 : K ^ 2 / 4 ≤ (M⁻¹ * X) ^ 2 + (M⁻¹ * Y) ^ 2 := by nlinarith [sq_nonneg K]
  have b7 : X ^ 2 + Y ^ 2 = M ^ 2 * ((M⁻¹ * X) ^ 2 + (M⁻¹ * Y) ^ 2) := by field_simp
  rw [b7, show (K * M) ^ 2 / 4 = M ^ 2 * (K ^ 2 / 4) by ring]
  gcongr

/-! ## 2. The bound in a tube -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P : PeriodicOrbit E Q}

section Tube

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Γ : TubeLoop V} {γ : S¹ → Q} {Ψ : Q → V} {O : Set Q}

set_option maxHeartbeats 1600000 in
/-- **Large gradients are not possible near the orbit.** -/
theorem not_unbounded [T2Space Q] [CompactSpace Q] (hT : IsTube J Γ γ Ψ O) (L : ℝ) {I : ℕ → Set ℝ} {a : ℕ → ℝ × ℝ → ℝ} {u : ℕ → ℝ × ℝ → Q} {s₀ s₁ : ℕ → ℝ} {p : ℕ → ℂ}
    (hI : ∀ m, IsOpen (I m)) (hu : ∀ m, IsJCyl J (I m) (a m) (u m)) (hsI : ∀ m, Icc (s₀ m) (s₁ m) ⊆ I m)
    (hO : ∀ m, ∀ s ∈ Icc (s₀ m) (s₁ m), ∀ t, u m (s, t) ∈ O ∧ ∃ τ, ‖Ψ (u m (s, t)) - Γ.g τ‖ ≤ 1 / ((m : ℝ) + 1))
    (hA : ∀ m τ, ∫ q in Icc (s₀ m) (s₁ m) ×ˢ Icc τ (τ + 1), cylOm H (u m) q ≤ L)
    (h0 : ∀ m τ, ∫ t in τ..τ + 1, |fderiv ℝ (a m) (s₀ m, t) (1, 0)| ≤ L) (h1 : ∀ m τ, ∫ t in τ..τ + 1, |fderiv ℝ (a m) (s₁ m, t) (1, 0)| ≤ L)
    (hp : ∀ m, (p m).re ∈ Icc (s₀ m + 1) (s₁ m - 1)) (hg : ∀ m : ℕ, (m : ℝ) < ‖fderiv ℝ (fun z : ℂ => ((a m (z.re, z.im), Ψ (u m (z.re, z.im))) : ℝ × V)) (p m)‖) : False := by
  obtain ⟨C, hC, hen⟩ := exists_energy_bound J
  set h : ℕ → ℂ → ℝ × V := fun m z => (a m (z.re, z.im), Ψ (u m (z.re, z.im))) with hh
  -- the maps on the strips
  have hst : ∀ m, ∀ z ∈ ball (p m) 1, z.re ∈ Ioo (s₀ m) (s₁ m) := fun m z hz => by
    have h2 := (Complex.abs_re_le_norm (z - p m)).trans_lt (mem_ball_iff_norm.1 hz)
    rw [Complex.sub_re] at h2
    obtain ⟨h3, h4⟩ := abs_lt.1 h2
    exact ⟨by linarith [(hp m).1], by linarith [(hp m).2]⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt Γ.r_pos
  have hsmall : ∀ m : ℕ, m₀ ≤ m → 1 / ((m : ℝ) + 1) < Γ.r := fun m hm => (Nat.one_div_le_one_div hm).trans_lt hm₀
  have hcur : ∀ m, m₀ ≤ m → IsLocalCurve Γ.Jc (ball (p m) 1) (h m) := fun m hm => by
    have h2 := ((hu m).mono (Ioo_subset_Icc_self.trans (hsI m))).curve hT isOpen_Ioo fun q hq => by
      obtain ⟨h3, τ, h4⟩ := hO m q.1 (Ioo_subset_Icc_self hq.1) q.2
      exact ⟨h3, τ, h4.trans_lt (hsmall m hm)⟩
    exact h2.mono fun z hz => hst m z hz
  -- the points of concentration
  have hball : ∀ m, closedBall (p m) (1 / 2) ⊆ ball (p m) 1 := fun m => closedBall_subset_ball (by norm_num)
  have hconc : ∀ m, ∃ x d, m₀ ≤ m → closedBall x d ⊆ closedBall (p m) (1 / 2) ∧ 0 ≤ d ∧ d ≤ 1 / 2 ∧ 1 / 2 * ‖fderiv ℝ (h m) (p m)‖ ≤ 2 * d * ‖fderiv ℝ (h m) x‖ ∧
      ∀ z ∈ closedBall x d, ‖fderiv ℝ (h m) z‖ ≤ 2 * ‖fderiv ℝ (h m) x‖ := fun m => by
    by_cases hm : m₀ ≤ m
    · obtain ⟨x, d, -, h3, h4, h5, h6, h7⟩ := exists_concentration_point (c := p m) (s := 1 / 2) (by norm_num) (f := fun z => ‖fderiv ℝ (h m) z‖)
        (((hcur m hm).smooth.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono (hball m)).norm fun _ => norm_nonneg _
      exact ⟨x, d, fun _ => ⟨h5, h3, h4, h6, h7⟩⟩
    · exact ⟨0, 0, fun h => absurd h hm⟩
  choose x d hxd using hconc
  set M : ℕ → ℝ := fun m => ‖fderiv ℝ (h m) (x m)‖ with hM
  have hdM : ∀ m, m₀ ≤ m → (m : ℝ) / 4 < d m * M m := fun m hm => by
    have h2 := (hxd m hm).2.2.2.1
    have h3 := hg m
    have h4 : 2 * d m * ‖fderiv ℝ (h m) (x m)‖ = 2 * (d m * M m) := by rw [hM]; ring
    rw [h4] at h2; linarith
  have hM0 : ∀ m, m₀ ≤ m → 0 < M m := fun m hm => by
    refine lt_of_le_of_ne (norm_nonneg _) fun h2 => ?_
    have h3 := hdM m hm
    rw [← h2, mul_zero] at h3
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hx1 : ∀ m, m₀ ≤ m → ∀ z ∈ closedBall (x m) (d m), z ∈ ball (p m) 1 := fun m hm z hz => hball m ((hxd m hm).1 hz)
  -- the maps in the new coordinates
  set w : ℕ → ℂ → ℝ × V := fun m z => h m (x m + (M m)⁻¹ • z) - ((h m (x m)).1, 0) with hw
  have hin : ∀ (R : ℝ), ∀ᶠ m : ℕ in atTop, m₀ ≤ m ∧ ∀ z ∈ ball (0 : ℂ) R, x m + (M m)⁻¹ • z ∈ closedBall (x m) (d m) := fun R => by
    obtain ⟨m₁, hm₁⟩ := exists_nat_ge (4 * R)
    filter_upwards [eventually_ge_atTop m₀, eventually_ge_atTop m₁] with m a1 a2
    refine ⟨a1, fun z hz => ?_⟩
    rw [mem_ball_zero_iff] at hz
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg (hM0 m a1).le, inv_mul_le_iff₀ (hM0 m a1)]
    have a3 : (m₁ : ℝ) ≤ m := by exact_mod_cast a2
    linarith [hdM m a1]
  have hwd : ∀ m, m₀ ≤ m → ∀ z, x m + (M m)⁻¹ • z ∈ closedBall (x m) (d m) → HasFDerivAt (w m) ((M m)⁻¹ • fderiv ℝ (h m) (x m + (M m)⁻¹ • z)) z := fun m hm z hz =>
    (fderiv_rescale (((hcur m hm).smooth.contDiffAt (isOpen_ball.mem_nhds (hx1 m hm _ hz))).differentiableAt (by simp))).sub_const _
  have hwf : ∀ R : ℝ, ∀ᶠ m in atTop, IsLocalCurve Γ.Jc (ball 0 R) (w m) ∧ ∀ z ∈ ball (0 : ℂ) R, ‖fderiv ℝ (w m) z‖ ≤ 2 := fun R => by
    filter_upwards [hin R] with m ⟨hm, h2⟩
    refine ⟨?_, fun z hz => ?_⟩
    · have h3 := (hcur m hm).rescale isOpen_ball (O' := ball 0 R) (x := x m) (t := (M m)⁻¹) fun z hz => hx1 m hm _ (h2 z hz)
      refine ⟨h3.smooth.sub contDiffOn_const, fun z hz => ?_⟩
      have h4 := h3.holo z hz
      have h5 : fderiv ℝ (w m) z = fderiv ℝ (fun z => h m (x m + (M m)⁻¹ • z)) z := by rw [hw]; exact fderiv_sub_const _
      have h6 : Γ.Jc (w m z) = Γ.Jc (h m (x m + (M m)⁻¹ • z)) := by
        change Γ.J ((h m (x m + (M m)⁻¹ • z)).2 - 0) = _; rw [sub_zero]; rfl
      rw [h5, h6]; exact h4
    · rw [(hwd m hm z (h2 z hz)).fderiv, norm_smul, norm_inv, Real.norm_of_nonneg (hM0 m hm).le, inv_mul_le_iff₀ (hM0 m hm), mul_comm]
      exact (hxd m hm).2.2.2.2 _ (h2 z hz)
  obtain ⟨φ, hφ, F, hF, hFr, hFB, hFu⟩ := Γ.exists_limit (f := w) (B := 2) (M := 0) hwf (Eventually.of_forall fun m => by simp [hw]) fun z ε hε => by
    obtain ⟨m₁, hm₁⟩ := exists_nat_one_div_lt hε
    filter_upwards [hin (‖z‖ + 1), eventually_ge_atTop m₁] with m ⟨hm, h2⟩ h3
    have h4 := hst m _ (hx1 m hm _ (h2 z (by rw [mem_ball_zero_iff]; linarith)))
    obtain ⟨-, τ, h5⟩ := hO m _ (Ioo_subset_Icc_self h4) (x m + (M m)⁻¹ • z).im
    refine ⟨τ, ?_⟩
    change ‖Ψ (u m _) - 0 - _‖ ≤ ε
    rw [sub_zero]
    exact h5.trans ((Nat.one_div_le_one_div h3).trans hm₁.le)
  -- the limit
  have hFs : ContDiff ℝ ∞ F := contDiffOn_univ.1 hF.smooth
  have hconv : ∀ z, Tendsto (fun m => w (φ m) z) atTop (𝓝 (F z)) := fun z => by
    obtain ⟨r, hr, h4⟩ := hFu z
    have h5 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℂ) (ℝ × V) 0).continuous.tendsto _).comp ((h4 0).tendsto_at (mem_ball_self hr))
    simpa [Function.comp_def] using h5
  have hF0 : (F 0).1 = 0 := by
    refine tendsto_nhds_unique ((continuous_fst.tendsto _).comp (hconv 0)) (tendsto_const_nhds.congr fun m => ?_)
    simp [hw]
  have hD0 : ‖fderiv ℝ F 0‖ = 1 := by
    obtain ⟨r, hr, h4⟩ := hFu 0
    have h5 := ((h4 1).tendsto_at (mem_ball_self hr)).norm
    simp only [norm_iteratedFDeriv_one] at h5
    refine tendsto_nhds_unique h5 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hφ.tendsto_atTop.eventually (hin 1)] with m ⟨hm, h2⟩
    rw [(hwd _ hm 0 (h2 0 (mem_ball_self one_pos))).fderiv, smul_zero, add_zero, norm_smul, norm_inv, Real.norm_of_nonneg (hM0 _ hm).le]
    exact (inv_mul_cancel₀ (hM0 _ hm).ne').symm
  set ℓ : ℂ →L[ℝ] ℝ := fderiv ℝ (fun z => (F z).1) 0 with hℓ
  have hFd : ∀ z, HasFDerivAt (fun z => (F z).1) ℓ z := fun z => by
    rw [hℓ, ← TubeLoop.exists_affine hF hFr hFB z]
    exact ((contDiff_fst.comp hFs).differentiable (by simp) z).hasFDerivAt
  have hFa : ∀ z, (F z).1 = ℓ z := fun z => by
    have h2 : ∀ z, HasFDerivAt (fun z => (F z).1 - ℓ z) (0 : ℂ →L[ℝ] ℝ) z := fun z => by have := (hFd z).sub ℓ.hasFDerivAt; rwa [sub_self] at this
    have h3 := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun z => (h2 z).differentiableAt) (fun z => (h2 z).fderiv) z 0
    simp only [hF0, map_zero, sub_zero] at h3
    linarith
  set α : ℂ := ⟨ℓ 1, ℓ Complex.I⟩ with hα
  have hα0 : α ≠ 0 := fun h2 => by
    have a1 : ℓ 1 = 0 := congrArg Complex.re h2
    have a2 : ℓ Complex.I = 0 := congrArg Complex.im h2
    obtain ⟨b1, b2⟩ := TubeLoop.flow hF hFr 0
    rw [← hℓ, a2, neg_zero, zero_smul] at b1
    rw [← hℓ, a1, zero_smul] at b2
    have hd : HasFDerivAt F (fderiv ℝ F 0) 0 := (hFs.differentiable (by simp) 0).hasFDerivAt
    have c1 : fderiv ℝ (fun z => (F z).2) 0 = (ContinuousLinearMap.snd ℝ ℝ V).comp (fderiv ℝ F 0) := (hasFDerivAt_snd.comp 0 hd).fderiv
    have c2 : ℓ = (ContinuousLinearMap.fst ℝ ℝ V).comp (fderiv ℝ F 0) := (hasFDerivAt_fst.comp 0 hd).fderiv
    rw [c1] at b1 b2
    have c3 : fderiv ℝ F 0 = 0 := by
      ext1 v
      have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := eq_re_im v
      have e1 : fderiv ℝ F 0 1 = 0 := Prod.ext (by have := a1; rw [c2] at this; exact this) b1
      have e2 : fderiv ℝ F 0 Complex.I = 0 := Prod.ext (by have := a2; rw [c2] at this; exact this) b2
      rw [hv, map_add, map_smul, map_smul, e1, e2]; simp
    rw [c3, norm_zero] at hD0
    exact zero_ne_one hD0
  set K : ℝ := ‖α‖ with hK
  have hK0 : 0 < K := norm_pos_iff.2 hα0
  have hK2 : K ^ 2 = ℓ 1 ^ 2 + ℓ Complex.I ^ 2 := by rw [hK, Complex.sq_norm, Complex.normSq_apply]; simp only [hα]; ring
  have hℓv : ∀ v : ℂ, ℓ v = v.re * ℓ 1 + v.im * ℓ Complex.I := fun v => by
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := eq_re_im v
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
    rfl
  have hℓK : ∀ v : ℂ, |ℓ v| ≤ K * ‖v‖ := fun v => by
    rw [hℓv]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hK2, Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (v.re * ℓ Complex.I - v.im * ℓ 1)]
  -- the direction in which the limit is constant
  set e : ℂ := K⁻¹ • ⟨-ℓ Complex.I, ℓ 1⟩ with he
  have he1 : ‖e‖ = 1 := by
    have : ‖(⟨-ℓ Complex.I, ℓ 1⟩ : ℂ)‖ = K := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hK0.le, hK2, Complex.sq_norm, Complex.normSq_apply]; ring
    rw [he, norm_smul, norm_inv, Real.norm_of_nonneg hK0.le, this, inv_mul_cancel₀ hK0.ne']
  have hℓe : ℓ e = 0 := by rw [he, map_smul, hℓv]; simp only [smul_eq_mul]; ring
  -- a large number of balls
  obtain ⟨N, hN⟩ := exists_nat_gt (C * (L + L + L) / (Real.pi / 20))
  rw [div_lt_iff₀ (by positivity)] at hN
  set R : ℝ := 2 * N / K + 1 / K + 1 with hR
  have hwR : ∀ j < N, ∀ z ∈ ball ((2 * j / K : ℝ) • e) (1 / K), z ∈ closedBall (0 : ℂ) (R - 1) ∧ |ℓ z| ≤ 1 := fun j hj z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    have a1 : ‖(2 * j / K : ℝ) • e‖ ≤ 2 * N / K := by
      rw [norm_smul, he1, mul_one, Real.norm_of_nonneg (by positivity)]
      have : (j : ℝ) ≤ N := by exact_mod_cast hj.le
      gcongr
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      have := norm_add_le (z - (2 * j / K : ℝ) • e) ((2 * j / K : ℝ) • e)
      rw [sub_add_cancel] at this
      rw [hR]; linarith
    · have a2 : ℓ z = ℓ (z - (2 * j / K : ℝ) • e) := by rw [map_sub, map_smul, hℓe, smul_zero, sub_zero]
      rw [a2]
      refine (hℓK _).trans ?_
      calc K * ‖z - (2 * j / K : ℝ) • e‖ ≤ K * (1 / K) := by gcongr
        _ = 1 := by field_simp
  have hu0 : ∀ᶠ m in atTop, ∀ z ∈ closedBall (0 : ℂ) (R - 1), dist (iteratedFDeriv ℝ 0 F z) (iteratedFDeriv ℝ 0 (w (φ m)) z) < 1 :=
    eventually_on_compact (fun z => by obtain ⟨r, hr, h4⟩ := hFu z; exact ⟨r, hr, h4 0⟩) (isCompact_closedBall _ _) one_pos
  have hu1 : ∀ᶠ m in atTop, ∀ z ∈ closedBall (0 : ℂ) (R - 1), dist (iteratedFDeriv ℝ 1 F z) (iteratedFDeriv ℝ 1 (w (φ m)) z) < K / 4 :=
    eventually_on_compact (fun z => by obtain ⟨r, hr, h4⟩ := hFu z; exact ⟨r, hr, h4 1⟩) (isCompact_closedBall _ _) (by positivity)
  obtain ⟨m, ⟨hm, hmR⟩, hm0, hm1⟩ := ((hφ.tendsto_atTop.eventually (hin R)).and (hu0.and hu1)).exists
  set k := φ m with hk
  have hMk := hM0 k hm
  -- the values in the old coordinates
  set τ : ℝ := (x k).im - 1 / 2 with hτ
  have hκ : 0 < K * M k := mul_pos hK0 hMk
  have hsub' : Icc (s₀ k) (s₁ k) ×ˢ Icc τ (τ + 1) ⊆ (I k) ×ˢ (univ : Set ℝ) := prod_mono (hsI k) (subset_univ _)
  have hop : IsOpen (I k ×ˢ (univ : Set ℝ)) := (hI k).prod isOpen_univ
  have hcont : ContinuousOn (fun q => (1 + (a k q - a k ((x k).re, (x k).im)) ^ 2)⁻¹ * (fderiv ℝ (a k) q (1, 0) ^ 2 + fderiv ℝ (a k) q (0, 1) ^ 2)) (I k ×ˢ univ) := by
    have hda : ContinuousOn (fderiv ℝ (a k)) (I k ×ˢ univ) := (hu k).smooth_a.continuousOn_fderiv_of_isOpen hop (by simp)
    refine ContinuousOn.mul (ContinuousOn.inv₀ (continuousOn_const.add (((hu k).smooth_a.continuousOn.sub continuousOn_const).pow 2)) fun p _ => by positivity) ?_
    exact ((hda.clm_apply continuousOn_const).pow 2).add ((hda.clm_apply continuousOn_const).pow 2)
  have hlow := energy_lower (a := a k) (R := Icc (s₀ k) (s₁ k) ×ˢ Icc τ (τ + 1)) (c := a k ((x k).re, (x k).im)) hκ (x k) he1 N ((hcont.mono hsub').integrableOn_compact (isCompact_Icc.prod isCompact_Icc)) fun j hj z hz => by
    -- the point `z = x + v / M`
    set v : ℂ := M k • (z - x k) with hv
    have hzv : z = x k + (M k)⁻¹ • v := by rw [hv, smul_smul, inv_mul_cancel₀ hMk.ne', one_smul]; ring
    have hvb : v ∈ ball ((2 * j / K : ℝ) • e) (1 / K) := by
      rw [mem_ball, dist_eq_norm] at hz ⊢
      have a1 : v - (2 * j / K : ℝ) • e = M k • (z - (x k + (2 * j / (K * M k) : ℝ) • e)) := by
        rw [← sub_sub, smul_sub, ← hv, smul_smul (M k) (2 * j / (K * M k) : ℝ) e, show M k * (2 * j / (K * M k)) = 2 * j / K by field_simp]
      rw [a1, norm_smul, Real.norm_of_nonneg hMk.le]
      calc M k * ‖z - (x k + (2 * j / (K * M k) : ℝ) • e)‖ < M k * (1 / (K * M k)) := by gcongr
        _ = 1 / K := by field_simp
    obtain ⟨hvR, hvℓ⟩ := hwR j hj v hvb
    have hvin := hmR v (closedBall_subset_ball (by linarith) hvR)
    rw [← hzv] at hvin
    have hzs := hst k z (hx1 k hm z hvin)
    refine ⟨⟨Ioo_subset_Icc_self hzs, ?_⟩, ?_, ?_⟩
    · have a1 := (Complex.abs_im_le_norm (z - x k)).trans (mem_closedBall_iff_norm.1 hvin)
      rw [Complex.sub_im] at a1
      have a2 := (hxd k hm).2.2.1
      obtain ⟨a3, a4⟩ := abs_le.1 a1
      exact ⟨by rw [hτ]; linarith, by rw [hτ]; linarith⟩
    · have a1 := hm0 v hvR
      have a2 : dist (iteratedFDeriv ℝ 0 F v) (iteratedFDeriv ℝ 0 (w k) v) = ‖F v - w k v‖ := by
        rw [dist_eq_norm, ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fun v => F v - w k v) (x := v)]
        congr 1
      rw [a2] at a1
      have a3 : ‖(F v).1 - (w k v).1‖ < 1 := (norm_fst_le (F v - w k v)).trans_lt a1
      have a4 : (w k v).1 = a k (z.re, z.im) - a k ((x k).re, (x k).im) := by
        rw [hw]; simp only [← hzv]; rfl
      rw [a4, hFa, Real.norm_eq_abs] at a3
      have a5 := abs_sub_abs_le_abs_sub (a k (z.re, z.im) - a k ((x k).re, (x k).im)) (ℓ v)
      rw [abs_sub_comm (a k (z.re, z.im) - a k ((x k).re, (x k).im)) (ℓ v)] at a5
      linarith
    · have a1 := hm1 v hvR
      have hd1 : HasFDerivAt (w k) ((M k)⁻¹ • fderiv ℝ (h k) z) v := by have := hwd k hm v (by rwa [← hzv]); rwa [← hzv] at this
      have a2 : ∀ y : ℂ, ‖y‖ = 1 → |ℓ y - (M k)⁻¹ * (fderiv ℝ (h k) z y).1| ≤ K / 4 := fun y hy => by
        rw [dist_eq_norm] at a1
        have b1 := (iteratedFDeriv ℝ 1 F v - iteratedFDeriv ℝ 1 (w k) v).le_opNorm fun _ => y
        simp only [Finset.univ_unique, Finset.prod_singleton, hy, mul_one, _root_.sub_apply, iteratedFDeriv_one_apply] at b1
        have b2 := (norm_fst_le _).trans (b1.trans a1.le)
        have b3 : (fderiv ℝ F v y).1 = ℓ y := by
          have : HasFDerivAt (fun z => (F z).1) ((ContinuousLinearMap.fst ℝ ℝ V).comp (fderiv ℝ F v)) v := hasFDerivAt_fst.comp v (hFs.differentiable (by simp) v).hasFDerivAt
          exact congrArg (fun K : ℂ →L[ℝ] ℝ => K y) (this.unique (hFd v))
        rw [hd1.fderiv] at b2
        rw [← b3]; exact b2
      have a3 : ∀ y : ℂ, (fderiv ℝ (h k) z y).1 = fderiv ℝ (a k) (z.re, z.im) (y.re, y.im) := fun y => by
        let Λ : ℂ →L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM.toContinuousLinearMap
        have b1 : HasFDerivAt (h k) (fderiv ℝ (h k) z) z := (((hcur k hm).smooth.contDiffAt (isOpen_ball.mem_nhds (hx1 k hm z hvin))).differentiableAt (by simp)).hasFDerivAt
        have b2 : HasFDerivAt (a k) (fderiv ℝ (a k) (Λ z)) (Λ z) :=
          (((hu k).smooth_a.contDiffAt (hop.mem_nhds ⟨hsI k (Ioo_subset_Icc_self hzs), mem_univ _⟩)).differentiableAt (by simp)).hasFDerivAt
        have b3 : HasFDerivAt (fun z => (h k z).1) ((ContinuousLinearMap.fst ℝ ℝ V).comp (fderiv ℝ (h k) z)) z := hasFDerivAt_fst.comp z b1
        exact congrArg (fun K : ℂ →L[ℝ] ℝ => K y) (b3.unique (b2.comp z Λ.hasFDerivAt))
      have b1 := a2 1 norm_one
      have b2 := a2 Complex.I Complex.norm_I
      rw [a3] at b1 b2
      simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im] at b1 b2
      exact grad_alg hMk hK2 b1 b2
  have hs01 : s₀ k ≤ s₁ k := by linarith [(hp k).1, (hp k).2]
  have hup := hen (I k) (a k) (u k) (hI k) (hu k) _ _ hs01 (hsI k) τ (a k ((x k).re, (x k).im))
  have hup' : C * ((∫ p in Icc (s₀ k) (s₁ k) ×ˢ Icc τ (τ + 1), cylOm H (u k) p) + (∫ t in τ..τ + 1, |fderiv ℝ (a k) (s₀ k, t) (1, 0)|) + ∫ t in τ..τ + 1, |fderiv ℝ (a k) (s₁ k, t) (1, 0)|) ≤ C * (L + L + L) :=
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hA k τ) (h0 k τ)) (h1 k τ)) hC.le
  linarith

/-- **The bound for the gradient in the coordinates of a tube.** -/
theorem exists_gradient_bound_tube [T2Space Q] [CompactSpace Q] (hT : IsTube J Γ γ Ψ O) (L : ℝ) : ∃ ε, 0 < ε ∧ ∃ B, 0 ≤ B ∧ ∀ (I : Set ℝ) (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (s₀ s₁ : ℝ), IsOpen I → IsJCyl J I a u → Icc s₀ s₁ ⊆ I →
    (∀ s ∈ Icc s₀ s₁, ∀ t, u (s, t) ∈ O ∧ ∃ τ, ‖Ψ (u (s, t)) - Γ.g τ‖ ≤ ε) → (∀ τ, ∫ q in Icc s₀ s₁ ×ˢ Icc τ (τ + 1), cylOm H u q ≤ L) →
    (∀ τ, ∫ t in τ..τ + 1, |fderiv ℝ a (s₀, t) (1, 0)| ≤ L) → (∀ τ, ∫ t in τ..τ + 1, |fderiv ℝ a (s₁, t) (1, 0)| ≤ L) →
    ∀ s ∈ Icc (s₀ + 1) (s₁ - 1), ∀ t, ‖fderiv ℝ (fun x => ((a x, Ψ (u x)) : ℝ × V)) (s, t)‖ ≤ B := by
  let Λ : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  have hΛ0 : 0 ≤ ‖(Λ.symm : ℝ × ℝ →L[ℝ] ℂ)‖ := norm_nonneg _
  by_contra hcon
  push Not at hcon
  have key : ∀ m : ℕ, ∃ (I : Set ℝ) (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (s₀ s₁ : ℝ) (p : ℂ), IsOpen I ∧ IsJCyl J I a u ∧ Icc s₀ s₁ ⊆ I ∧ (∀ s ∈ Icc s₀ s₁, ∀ t, u (s, t) ∈ O ∧ ∃ τ, ‖Ψ (u (s, t)) - Γ.g τ‖ ≤ 1 / ((m : ℝ) + 1)) ∧
      (∀ τ, ∫ q in Icc s₀ s₁ ×ˢ Icc τ (τ + 1), cylOm H u q ≤ L) ∧ (∀ τ, ∫ t in τ..τ + 1, |fderiv ℝ a (s₀, t) (1, 0)| ≤ L) ∧ (∀ τ, ∫ t in τ..τ + 1, |fderiv ℝ a (s₁, t) (1, 0)| ≤ L) ∧
      p.re ∈ Icc (s₀ + 1) (s₁ - 1) ∧ (m : ℝ) < ‖fderiv ℝ (fun z : ℂ => ((a (z.re, z.im), Ψ (u (z.re, z.im))) : ℝ × V)) p‖ := fun m => by
    obtain ⟨I, a, u, s₀, s₁, h1, h2, h3, h4, h5, h6, h7, s, hs, t, h8⟩ := hcon (1 / ((m : ℝ) + 1)) (by positivity) (m * ‖(Λ.symm : ℝ × ℝ →L[ℝ] ℂ)‖) (by positivity)
    refine ⟨I, a, u, s₀, s₁, ⟨s, t⟩, h1, h2, h3, h4, h5, h6, h7, hs, ?_⟩
    have hp : (s, t) ∈ I ×ˢ (univ : Set ℝ) := ⟨h3 ⟨by linarith [hs.1], by linarith [hs.2]⟩, mem_univ _⟩
    have hop : IsOpen (I ×ˢ (univ : Set ℝ)) := h1.prod isOpen_univ
    obtain ⟨d1, -⟩ := fderiv_read hT.smooth ((h2.smooth_a.contDiffAt (hop.mem_nhds hp)).differentiableAt (by simp)) ((h2.smooth_u.contMDiffAt (hop.mem_nhds hp)).mdifferentiableAt (by simp))
    set f : ℝ × ℝ → ℝ × V := fun x => (a x, Ψ (u x)) with hf
    have d2 : fderiv ℝ (fun z : ℂ => f (Λ z)) ⟨s, t⟩ = (fderiv ℝ f (s, t)).comp (Λ : ℂ →L[ℝ] ℝ × ℝ) := (d1.differentiableAt.hasFDerivAt.comp (⟨s, t⟩ : ℂ) (Λ : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt).fderiv
    have d3 : fderiv ℝ f (s, t) = (fderiv ℝ (fun z : ℂ => f (Λ z)) ⟨s, t⟩).comp (Λ.symm : ℝ × ℝ →L[ℝ] ℂ) := by
      rw [d2]
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    rw [d3] at h8
    exact lt_of_mul_lt_mul_right (h8.trans_le (ContinuousLinearMap.opNorm_comp_le _ _)) hΛ0
  choose I a u s₀ s₁ p h1 h2 h3 h4 h5 h6 h7 h8 h9 using key
  exact not_unbounded hT L h1 h2 h3 h4 h5 h6 h7 h8 h9

end Tube

/-! ## 3. The bound for an embedding of the target -/

/-- **The gradient of holomorphic cylinders near a periodic orbit is bounded**: there are a neighbourhood `U` of the orbit and a constant `B`, which depend on the bound `L` for the `ω`-area and for the integrals of
`|a_s|` over the two boundary circles, such that the gradient is at most `B` at distance `1` from the ends. The length of the cylinder does not enter. -/
theorem exists_gradient_bound [T2Space Q] [CompactSpace Q] (J : H.CompatibleJ) (hn : 2 ≤ n) (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {Φ : Q → W} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ Φ) (hinj : Injective Φ) (L : ℝ) : ∃ U : Set Q, IsOpen U ∧ (∀ t, γ.1 t ∈ U) ∧ ∃ B, 0 ≤ B ∧
    ∀ (I : Set ℝ) (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (s₀ s₁ : ℝ), IsOpen I → IsJCyl J I a u → Icc s₀ s₁ ⊆ I → (∀ s ∈ Icc s₀ s₁, ∀ t, u (s, t) ∈ U) → (∀ τ, ∫ q in Icc s₀ s₁ ×ˢ Icc τ (τ + 1), cylOm H u q ≤ L) →
      (∀ τ, ∫ t in τ..τ + 1, |fderiv ℝ a (s₀, t) (1, 0)| ≤ L) → (∀ τ, ∫ t in τ..τ + 1, |fderiv ℝ a (s₁, t) (1, 0)| ≤ L) →
      ∀ s ∈ Icc (s₀ + 1) (s₁ - 1), ∀ t, ‖fderiv ℝ (fun x => ((a x, Φ (u x)) : ℝ × W)) (s, t)‖ ≤ B := by
  obtain ⟨Γ, Ψ, O, G, hT, -, hG, hGO⟩ := exists_tubeLoop (J := J) hn hP hγ hΦ hinj
  obtain ⟨ε, hε, B, hB, h⟩ := exists_gradient_bound_tube hT L
  set K : Set (Fin (finrank ℝ E) → ℝ) := cthickening 1 (Γ.g '' Icc 0 1) with hK
  have hKc : IsCompact K := (isCompact_Icc.image Γ.smooth_g.continuous).cthickening
  have hgS : ∀ t, Γ.g t ∈ Γ.g '' Icc 0 1 := fun t => by
    refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    have := (show Function.Periodic Γ.g 1 from Γ.per).sub_int_mul_eq ⌊t⌋ (x := t)
    rwa [mul_one] at this
  obtain ⟨M, hM0, hM⟩ := exists_bound_on_compact hKc (hG.continuous_fderiv (by simp)).continuousOn
  refine ⟨O ∩ ⋃ τ : ℝ, Ψ ⁻¹' ball (Γ.g τ) (min ε 1), hT.isOpen.inter (isOpen_iUnion fun τ => isOpen_ball.preimage hT.smooth.continuous), fun t => ⟨hT.mem t, ?_⟩, B + M * B, by positivity, fun I a u s₀ s₁ hI hu hsI hU hA h0 h1 s hs t => ?_⟩
  · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact mem_iUnion.2 ⟨t, by change Ψ (γ.1 (t : S¹)) ∈ ball (Γ.g t) (min ε 1); rw [hT.loop]; exact mem_ball_self (lt_min hε one_pos)⟩
  · have hs' : s ∈ Icc s₀ s₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hp : (s, t) ∈ I ×ˢ (univ : Set ℝ) := ⟨hsI hs', mem_univ _⟩
    have hop : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
    have b1 := h I a u s₀ s₁ hI hu hsI (fun s hs t => by
      obtain ⟨c1, c2⟩ := hU s hs t
      obtain ⟨τ, hτ⟩ := mem_iUnion.1 c2
      exact ⟨c1, τ, (mem_ball_iff_norm.1 hτ).le.trans (min_le_left _ _)⟩) hA h0 h1 s hs t
    obtain ⟨d1, -⟩ := fderiv_read hT.smooth ((hu.smooth_a.contDiffAt (hop.mem_nhds hp)).differentiableAt (by simp)) ((hu.smooth_u.contMDiffAt (hop.mem_nhds hp)).mdifferentiableAt (by simp))
    set f : ℝ × ℝ → ℝ × (Fin (finrank ℝ E) → ℝ) := fun x => (a x, Ψ (u x)) with hf
    have d2 := d1.differentiableAt.hasFDerivAt
    have d5 : HasFDerivAt a ((ContinuousLinearMap.fst ℝ ℝ (Fin (finrank ℝ E) → ℝ)).comp (fderiv ℝ f (s, t))) (s, t) := d2.fst
    have d6 : HasFDerivAt (fun x => Ψ (u x)) ((ContinuousLinearMap.snd ℝ ℝ (Fin (finrank ℝ E) → ℝ)).comp (fderiv ℝ f (s, t))) (s, t) := d2.snd
    have d3 : HasFDerivAt (fun x => ((a x, G (Ψ (u x))) : ℝ × W)) (((ContinuousLinearMap.fst ℝ ℝ _).comp (fderiv ℝ f (s, t))).prod ((fderiv ℝ G (Ψ (u (s, t)))).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp (fderiv ℝ f (s, t))))) (s, t) :=
      d5.prodMk (HasFDerivAt.comp (g := G) (s, t) (hG.differentiable (by simp) _).hasFDerivAt d6)
    have d4 : (fun x => ((a x, Φ (u x)) : ℝ × W)) =ᶠ[𝓝 (s, t)] fun x => (a x, G (Ψ (u x))) := by
      have : ContinuousAt u (s, t) := (hu.smooth_u.contMDiffAt (hop.mem_nhds hp)).continuousAt
      filter_upwards [this.eventually (hT.isOpen.mem_nhds (hU s hs' t).1)] with x hx
      rw [hGO _ hx]
    rw [(d3.congr_of_eventuallyEq d4).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have e1 := (fderiv ℝ f (s, t)).le_of_opNorm_le b1 v
    have e2 : ‖fderiv ℝ G (Ψ (u (s, t)))‖ ≤ M := hM _ (by
      obtain ⟨τ, hτ⟩ := mem_iUnion.1 (hU s hs' t).2
      exact mem_cthickening_of_dist_le _ (Γ.g τ) _ _ (hgS τ) ((mem_ball.1 hτ).le.trans (min_le_right _ _)))
    refine max_le ?_ ?_
    · refine (norm_fst_le (fderiv ℝ f (s, t) v)).trans (e1.trans ?_)
      rw [add_mul]; nlinarith [mul_nonneg (mul_nonneg hM0 hB) (norm_nonneg v)]
    · refine ((fderiv ℝ G (Ψ (u (s, t)))).le_of_opNorm_le e2 _).trans ?_
      have e3 := (norm_snd_le (fderiv ℝ f (s, t) v)).trans e1
      change M * ‖(fderiv ℝ f (s, t) v).2‖ ≤ _
      nlinarith [mul_nonneg hB (norm_nonneg v), mul_le_mul_of_nonneg_left e3 hM0]

end SFT
