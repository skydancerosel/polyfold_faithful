import SFT.Building.NeckGradient

/-!
# Holomorphic cylinders near a periodic orbit are near trivial cylinders

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 5.1–5.3 and 10.2.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*
(arXiv 1808.07147), §18.3. The argument is ours.

* `TubeLoop.eq_trivial`: a solution on the plane over the orbit, with bounded gradient and period `i`, is a trivial cylinder `(κ τ s + b, g(κ t + m))` with an integer `κ`.
* `exists_near_tube`: a cylinder with bounded gradient near the orbit is near such a trivial cylinder on every loop far from the ends.
* `exists_index`: two loops `g(κ t + m)`, `g(κ' t + m')` which are near have `κ = κ'`; so `κ` is constant along the cylinder.
* **`exists_nearCyl`**: the hypothesis `NearCyl` of the theorems on the ends and the necks, from a bound for the area and for the two boundary integrals, if the cylinder stays in a neighbourhood of the orbit
  and one loop has the right index. The second part is for half-cylinders.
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

/-! ## 1. Trivial cylinders -/

section Loop

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The index of a loop** `t ↦ g(κ t + m)` does not change under small changes of the loop. -/
theorem exists_index {g : ℝ → V} (hg : Continuous g) (hper : ∀ t, g (t + 1) = g t) (hinj : ∀ t t', g t = g t' → ∃ n : ℤ, t' = t + n) :
    ∃ ρ, 0 < ρ ∧ ∀ (κ κ' : ℤ) (m m' : ℝ), (∀ t : ℝ, ‖g (κ * t + m) - g (κ' * t + m')‖ < ρ) → κ = κ' := by
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn (nonempty_Icc.2 zero_le_one) (f := fun x => ‖g (x + 1 / 2) - g x‖) (by fun_prop)
  have h0 : 0 < ‖g (x₀ + 1 / 2) - g x₀‖ := norm_pos_iff.2 fun h => by
    obtain ⟨n, hn⟩ := hinj _ _ (sub_eq_zero.1 h).symm
    have h1 : (2 * n : ℝ) = 1 := by linarith
    have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast h1
    omega
  refine ⟨_, h0, fun κ κ' m m' h => by_contra fun hne => ?_⟩
  have hd : ((κ : ℝ) - κ') ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
  set t : ℝ := (1 / 2 + m' - m) / (κ - κ') with ht
  have h1 : (κ : ℝ) * t + m = κ' * t + m' + 1 / 2 := by
    have : ((κ : ℝ) - κ') * t = 1 / 2 + m' - m := by rw [ht]; field_simp
    linarith
  have h2 := h t
  set y : ℝ := κ' * t + m' with hy
  have hp : Function.Periodic g 1 := hper
  have h3 : ∀ x, g (Int.fract y + x) = g (y + x) := fun x => by
    have := hp.sub_int_mul_eq ⌊y⌋ (x := y + x)
    rw [mul_one] at this
    rw [← this]; congr 1; rw [Int.fract]; ring
  have h4 := hx₀ (⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩ : Int.fract y ∈ Icc (0 : ℝ) 1)
  have h5 := h3 0
  rw [add_zero, add_zero] at h5
  change ‖g (x₀ + 1 / 2) - g x₀‖ ≤ ‖g (Int.fract y + 1 / 2) - g (Int.fract y)‖ at h4
  rw [h3, h5, ← h1] at h4
  linarith

end Loop

namespace TubeLoop

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Γ : TubeLoop V}

/-- **A solution on the plane over the orbit with bounded gradient and period `i` is a trivial cylinder.** -/
theorem eq_trivial {F : ℂ → ℝ × V} (hF : IsLocalCurve Γ.Jc univ F) (hr : ∀ z, ∃ t, (F z).2 = Γ.g t) {B : ℝ} (hB : ∀ z, ‖fderiv ℝ F z‖ ≤ B) (hper : ∀ z, F (z + Complex.I) = F z) :
    ∃ (κ : ℤ) (b m : ℝ), ∀ s t : ℝ, F ⟨s, t⟩ = (κ * Γ.τ * s + b, Γ.g (κ * t + m)) := by
  have hs : ContDiff ℝ ∞ F := contDiffOn_univ.1 hF.smooth
  have h1 : Differentiable ℝ fun z => (F z).1 := (contDiff_fst.comp hs).differentiable (by simp)
  have h2 : Differentiable ℝ fun z => (F z).2 := (contDiff_snd.comp hs).differentiable (by simp)
  set ℓ : ℂ →L[ℝ] ℝ := fderiv ℝ (fun z => (F z).1) 0 with hℓ
  have hFd : ∀ z, HasFDerivAt (fun z => (F z).1) ℓ z := fun z => by rw [hℓ, ← exists_affine hF hr hB z]; exact (h1 z).hasFDerivAt
  have hFa : ∀ z, (F z).1 = ℓ z + (F 0).1 := fun z => by
    have h2 : ∀ z, HasFDerivAt (fun z => (F z).1 - ℓ z) (0 : ℂ →L[ℝ] ℝ) z := fun z => by have := (hFd z).sub ℓ.hasFDerivAt; rwa [sub_self] at this
    have h3 := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun z => (h2 z).differentiableAt) (fun z => (h2 z).fderiv) z 0
    simp only [map_zero, sub_zero] at h3
    linarith
  have hI : ℓ Complex.I = 0 := by
    have a1 := congrArg Prod.fst (hper 0)
    rw [zero_add, hFa Complex.I] at a1
    linarith
  set T := ℓ 1 with hT
  have hfl : ∀ z, fderiv ℝ (fun z => (F z).2) z 1 = 0 ∧ fderiv ℝ (fun z => (F z).2) z Complex.I = T • Γ.ρ (F z).2 := fun z => by
    obtain ⟨b1, b2⟩ := flow hF hr z
    rw [(hFd z).fderiv] at b1 b2
    rw [hI, neg_zero, zero_smul] at b1
    exact ⟨b1, b2⟩
  -- the second coordinate does not depend on `s`
  have hsd : ∀ s t : ℝ, HasDerivAt (fun s : ℝ => (F ⟨s, t⟩).2) 0 s := fun s t => by
    have a1 : HasDerivAt (fun s : ℝ => (⟨s, t⟩ : ℂ)) 1 s := by
      have := (Complex.ofRealCLM.hasDerivAt (x := s)).add_const (t * Complex.I)
      refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      apply Complex.ext <;> simp
    have := (h2 ⟨s, t⟩).hasFDerivAt.comp_hasDerivAt s a1
    rwa [(hfl _).1] at this
  have hs0 : ∀ s t : ℝ, (F ⟨s, t⟩).2 = (F ⟨0, t⟩).2 := fun s t => is_const_of_deriv_eq_zero (fun s => (hsd s t).differentiableAt) (fun s => (hsd s t).deriv) s 0
  have htd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (F ⟨0, t⟩).2) (T • Γ.ρ (F ⟨0, t⟩).2) t := fun t => by
    have a1 : HasDerivAt (fun t : ℝ => (⟨0, t⟩ : ℂ)) Complex.I t := by
      have := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
      refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      apply Complex.ext <;> simp
    have := (h2 ⟨0, t⟩).hasFDerivAt.comp_hasDerivAt t a1
    rwa [(hfl _).2] at this
  -- the flow line
  obtain ⟨m, hm⟩ := hr 0
  have hgd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Γ.g (T / Γ.τ * t + m)) (T • Γ.ρ (Γ.g (T / Γ.τ * t + m))) t := fun t => by
    have a1 : HasDerivAt (fun t : ℝ => T / Γ.τ * t + m) (T / Γ.τ) t := by simpa using ((hasDerivAt_id t).const_mul (T / Γ.τ)).add_const m
    refine (((Γ.smooth_g.differentiable (by simp) _).hasDerivAt).scomp t a1).congr_deriv ?_
    rw [ρ, Γ.hol, smul_smul, div_eq_mul_inv]
  obtain ⟨M, hM⟩ : ∃ M, ∀ t, Γ.g t ∈ closedBall (0 : V) M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image Γ.smooth_g.continuous (s := Icc (0 : ℝ) 1)).isBounded.subset_closedBall 0
    refine ⟨M, fun t => hM ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩⟩
    have := (show Function.Periodic Γ.g 1 from Γ.per).sub_int_mul_eq ⌊t⌋ (x := t)
    rwa [mul_one] at this
  obtain ⟨K, hK⟩ := ((contDiff_const.smul Γ.contDiff_ρ : ContDiff ℝ ∞ fun x => T • Γ.ρ x).contDiffOn (s := closedBall (0 : V) M)).exists_lipschitzOnWith (by simp) (convex_closedBall _ _) (isCompact_closedBall _ _)
  have heq := ODE_solution_unique_univ (v := fun _ x => T • Γ.ρ x) (s := fun _ => closedBall (0 : V) M) (t₀ := 0) (fun _ => hK) (fun t => ⟨htd t, by obtain ⟨t', ht'⟩ := hr ⟨0, t⟩; rw [ht']; exact hM _⟩)
    (fun t => ⟨hgd t, hM _⟩) (by change (F 0).2 = _; rw [hm, mul_zero, zero_add])
  have heq' : ∀ t : ℝ, (F ⟨0, t⟩).2 = Γ.g (T / Γ.τ * t + m) := fun t => congrFun heq t
  obtain ⟨κ, hκ⟩ : ∃ κ : ℤ, T / Γ.τ = κ := by
    have a1 := congrArg Prod.snd (hper 0)
    have a2 : (0 : ℂ) + Complex.I = ⟨0, 1⟩ := by apply Complex.ext <;> simp
    rw [a2, heq', hm] at a1
    obtain ⟨n, hn⟩ := Γ.inj _ _ a1.symm
    exact ⟨n, by linarith⟩
  refine ⟨κ, (F 0).1, m, fun s t => Prod.ext ?_ ?_⟩
  · have a1 : (⟨s, t⟩ : ℂ) = s • (1 : ℂ) + t • Complex.I := by apply Complex.ext <;> simp
    change _ = κ * Γ.τ * s + (F 0).1
    rw [hFa, a1, map_add, map_smul, map_smul, hI, ← hκ, div_mul_cancel₀ _ Γ.τ_pos.ne']
    simp only [smul_eq_mul, mul_zero, add_zero]; rw [mul_comm]
  · change _ = Γ.g (κ * t + m)
    rw [hs0, heq', hκ]

end TubeLoop

/-! ## 2. The loops far from the ends -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P : PeriodicOrbit E Q}

/-- The derivative in the variable `z = s + i t`. -/
theorem norm_fderiv_complex_le {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ × ℝ → W} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) {B : ℝ} (hB : ‖fderiv ℝ f p‖ ≤ B) (x₀ : ℝ) {z : ℂ} (hz : (x₀ + z.re, z.im) = p) :
    ‖fderiv ℝ (fun z : ℂ => f (x₀ + z.re, z.im)) z‖ ≤ B := by
  subst hz
  let Λ : ℂ →L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM.toContinuousLinearMap
  have h1 : HasFDerivAt (fun z : ℂ => (x₀ + z.re, z.im)) Λ z := by
    have := (Λ.hasFDerivAt (x := z)).const_add ((x₀, 0) : ℝ × ℝ)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    exact Prod.ext rfl (zero_add _).symm
  have h2 : HasFDerivAt (fun z : ℂ => f (x₀ + z.re, z.im)) ((fderiv ℝ f (x₀ + z.re, z.im)).comp Λ) z := hf.hasFDerivAt.comp z h1
  rw [h2.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hB) fun v => ?_
  refine ((fderiv ℝ f (x₀ + z.re, z.im)).le_of_opNorm_le hB _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans hB)
  exact max_le (Complex.abs_re_le_norm v) (Complex.abs_im_le_norm v)

section Tube

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Γ : TubeLoop V} {γ : S¹ → Q} {Ψ : Q → V} {O : Set Q}

/-- **The loops of a cylinder with bounded gradient near the orbit are near those of trivial cylinders**, if they are far from the ends. -/
theorem exists_near_tube (hT : IsTube J Γ γ Ψ O) (B : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ ε, 0 < ε ∧ ∃ ℓ, 0 < ℓ ∧ ∀ (I : Set ℝ) (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (s : ℝ), IsOpen I → IsJCyl J I a u → Icc (s - ℓ) (s + ℓ) ⊆ I →
    (∀ s' ∈ Icc (s - ℓ) (s + ℓ), ∀ t, u (s', t) ∈ O ∧ (∃ τ, ‖Ψ (u (s', t)) - Γ.g τ‖ ≤ ε) ∧ ‖fderiv ℝ (fun x => ((a x, Ψ (u x)) : ℝ × V)) (s', t)‖ ≤ B) →
    ∃ (κ : ℤ) (c : ℝ × ℝ), ∀ t, ‖((a (s, t), Ψ (u (s, t))) : ℝ × V) - (κ * Γ.τ * s + c.1, Γ.g (κ * t + c.2))‖ ≤ ρ := by
  by_contra hcon
  push Not at hcon
  have key : ∀ m : ℕ, _ := fun m => hcon (1 / ((m : ℝ) + 1)) (by positivity) ((m : ℝ) + 1) (by positivity)
  choose I a u s hI hu hsI hO hbad using key
  set w : ℕ → ℂ → ℝ × V := fun m z => (a m (s m + z.re, z.im), Ψ (u m (s m + z.re, z.im))) - (a m (s m, 0), 0) with hw
  have hop : ∀ m, IsOpen (I m ×ˢ (univ : Set ℝ)) := fun m => (hI m).prod isOpen_univ
  have hre : ∀ (m : ℕ), ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), s m + z.re ∈ Ioo (s m - (m + 1)) (s m + (m + 1)) := fun m z hz => by
    rw [mem_ball_zero_iff] at hz
    obtain ⟨h1, h2⟩ := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)
    exact ⟨by linarith, by linarith⟩
  have hd : ∀ m, ∀ p ∈ I m ×ˢ (univ : Set ℝ), DifferentiableAt ℝ (fun x => ((a m x, Ψ (u m x)) : ℝ × V)) p := fun m p hp =>
    (fderiv_read hT.smooth (((hu m).smooth_a.contDiffAt ((hop m).mem_nhds hp)).differentiableAt (by simp)) (((hu m).smooth_u.contMDiffAt ((hop m).mem_nhds hp)).mdifferentiableAt (by simp))).1.differentiableAt
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt Γ.r_pos
  have hwf : ∀ m, m₀ ≤ m → IsLocalCurve Γ.Jc (ball 0 ((m : ℝ) + 1)) (w m) ∧ ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), ‖fderiv ℝ (w m) z‖ ≤ B := fun m hm => by
    have h2 := ((hu m).mono (Ioo_subset_Icc_self.trans (hsI m))).curve hT isOpen_Ioo fun q hq => by
      obtain ⟨h3, ⟨τ, h4⟩, -⟩ := hO m q.1 (Ioo_subset_Icc_self hq.1) q.2
      exact ⟨h3, τ, h4.trans_lt ((Nat.one_div_le_one_div hm).trans_lt hm₀)⟩
    have e1 : ∀ z : ℂ, (s m : ℂ) + (1 : ℝ) • z = ⟨s m + z.re, z.im⟩ := fun z => by apply Complex.ext <;> simp
    have h3 := h2.rescale (isOpen_Ioo.preimage Complex.continuous_re) (O' := ball 0 ((m : ℝ) + 1)) (x := (s m : ℂ)) (t := 1) fun z hz => by
      change (s m : ℂ) + (1 : ℝ) • z ∈ _
      rw [e1]; exact hre m z hz
    simp only [e1] at h3
    refine ⟨⟨h3.smooth.sub contDiffOn_const, fun z hz => ?_⟩, fun z hz => ?_⟩
    · have h4 := h3.holo z hz
      have h5 : fderiv ℝ (w m) z = fderiv ℝ (fun z : ℂ => ((a m (s m + z.re, z.im), Ψ (u m (s m + z.re, z.im))) : ℝ × V)) z := by rw [hw]; exact fderiv_sub_const _
      have h6 : Γ.Jc (w m z) = Γ.Jc ((a m (s m + z.re, z.im), Ψ (u m (s m + z.re, z.im))) : ℝ × V) := by
        change Γ.J (Ψ _ - 0) = _; rw [sub_zero]; rfl
      rw [h5, h6]; exact h4
    · have h5 : fderiv ℝ (w m) z = fderiv ℝ (fun z : ℂ => ((a m (s m + z.re, z.im), Ψ (u m (s m + z.re, z.im))) : ℝ × V)) z := by rw [hw]; exact fderiv_sub_const _
      have h6 := Ioo_subset_Icc_self (hre m z hz)
      rw [h5]
      exact norm_fderiv_complex_le (f := fun x => ((a m x, Ψ (u m x)) : ℝ × V)) (hd m _ ⟨hsI m h6, mem_univ _⟩) (hO m _ h6 _).2.2 _ rfl
  have hlarge : ∀ R : ℝ, ∀ᶠ m : ℕ in atTop, m₀ ≤ m ∧ ball (0 : ℂ) R ⊆ ball 0 ((m : ℝ) + 1) := fun R => by
    obtain ⟨m₁, hm₁⟩ := exists_nat_ge R
    filter_upwards [eventually_ge_atTop m₀, eventually_ge_atTop m₁] with m a1 a2
    have : (m₁ : ℝ) ≤ m := by exact_mod_cast a2
    exact ⟨a1, ball_subset_ball (by linarith)⟩
  obtain ⟨φ, hφ, F, hF, hFr, hFB, hFu⟩ := Γ.exists_limit (f := w) (B := B) (M := 0) (fun R => by
      filter_upwards [hlarge R] with m hm
      exact ⟨(hwf m hm.1).1.mono hm.2, fun z hz => (hwf m hm.1).2 z (hm.2 hz)⟩) (Eventually.of_forall fun m => by simp [hw]) fun z ε hε => by
    obtain ⟨m₁, hm₁⟩ := exists_nat_one_div_lt hε
    filter_upwards [hlarge (‖z‖ + 1), eventually_ge_atTop m₁] with m hm h3
    obtain ⟨-, ⟨τ, h5⟩, -⟩ := hO m _ (Ioo_subset_Icc_self (hre m z (hm.2 (by rw [mem_ball_zero_iff]; linarith)))) z.im
    refine ⟨τ, ?_⟩
    change ‖Ψ (u m _) - 0 - _‖ ≤ ε
    rw [sub_zero]
    exact h5.trans ((Nat.one_div_le_one_div h3).trans hm₁.le)
  have hwp : ∀ m z, w m (z + Complex.I) = w m z := fun m z => by
    simp only [hw, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, add_zero, (hu m).per_a, (hu m).per_u]
  have hconv : ∀ z, Tendsto (fun m => w (φ m) z) atTop (𝓝 (F z)) := fun z => by
    obtain ⟨r, hr, h4⟩ := hFu z
    have h5 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℂ) (ℝ × V) 0).continuous.tendsto _).comp ((h4 0).tendsto_at (mem_ball_self hr))
    simpa [Function.comp_def] using h5
  obtain ⟨κ, b, m', hκ⟩ := TubeLoop.eq_trivial hF hFr hFB fun z => tendsto_nhds_unique (hconv _) (by simpa only [hwp] using hconv z)
  obtain ⟨m, hm⟩ := (eventually_on_compact (fun z => by obtain ⟨r, hr, h4⟩ := hFu z; exact ⟨r, hr, h4 0⟩) (isCompact_closedBall (0 : ℂ) 1) hρ).exists
  obtain ⟨t, ht⟩ := hbad (φ m) κ (a (φ m) (s (φ m), 0) + b - κ * Γ.τ * s (φ m), m')
  have hy : (⟨0, Int.fract t⟩ : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    have e : (⟨0, Int.fract t⟩ : ℂ) = (Int.fract t : ℝ) * Complex.I := by apply Complex.ext <;> simp
    rw [mem_closedBall_zero_iff, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg t)]
    exact (Int.fract_lt_one t).le
  have h1 := hm _ hy
  have h2 : dist (iteratedFDeriv ℝ 0 F ⟨0, Int.fract t⟩) (iteratedFDeriv ℝ 0 (w (φ m)) ⟨0, Int.fract t⟩) = ‖F ⟨0, Int.fract t⟩ - w (φ m) ⟨0, Int.fract t⟩‖ := by
    rw [dist_eq_norm, ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fun v => F v - w (φ m) v) (x := ⟨0, Int.fract t⟩)]
    congr 1
  rw [h2, norm_sub_rev, hκ] at h1
  have pa : ∀ t, a (φ m) (s (φ m), Int.fract t) = a (φ m) (s (φ m), t) := fun t => by
    have := (show Function.Periodic (fun t => a (φ m) (s (φ m), t)) 1 from (hu _).per_a _).sub_int_mul_eq ⌊t⌋ (x := t)
    rwa [mul_one] at this
  have pu : ∀ t, u (φ m) (s (φ m), Int.fract t) = u (φ m) (s (φ m), t) := fun t => by
    have := (show Function.Periodic (fun t => u (φ m) (s (φ m), t)) 1 from (hu _).per_u _).sub_int_mul_eq ⌊t⌋ (x := t)
    rwa [mul_one] at this
  have pg : Γ.g (κ * Int.fract t + m') = Γ.g (κ * t + m') := by
    have := (show Function.Periodic Γ.g 1 from Γ.per).sub_int_mul_eq (κ * ⌊t⌋) (x := κ * t + m')
    rw [mul_one] at this
    rw [← this]; congr 1; rw [Int.fract]; push_cast; ring
  refine absurd (lt_of_eq_of_lt ?_ h1) (not_lt.2 ht.le)
  congr 1
  simp only [hw, add_zero, pa, pu, pg, mul_zero, zero_add]
  refine Prod.ext ?_ ?_
  · change _ - (κ * Γ.τ * s (φ m) + (a (φ m) (s (φ m), 0) + b - κ * Γ.τ * s (φ m))) = _ - _ - b; ring
  · change _ - _ = _ - 0 - _; rw [sub_zero]

end Tube

/-! ## 3. The hypothesis `NearCyl` -/

/-- **Holomorphic cylinders near a periodic orbit are near trivial cylinders.**  The constants `B` and `ρ₁` depend on the bound `L` only; for every `ρ` there are a neighbourhood `U` of the orbit and a length `ℓ`, such
that a cylinder over `[s₀, s₁]` in `U`, with area and boundary integrals at most `L`, one loop of which is `ρ₁`-near a loop `γ(± k (t + m))`, has gradient at most `B` and loops `ρ`-near those of trivial
cylinders over `P` on `[s₀ + ℓ, s₁ - ℓ]`. -/
theorem exists_near_cyl [T2Space Q] [CompactSpace Q] (J : H.CompatibleJ) (hn : 2 ≤ n) (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {Φ : Q → W} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ Φ) (hinj : Injective Φ) (L : ℝ) : ∃ B, 0 ≤ B ∧ ∃ ρ₁, 0 < ρ₁ ∧ ∀ ρ, 0 < ρ → ∃ U : Set Q, IsOpen U ∧ (∀ t, γ.1 t ∈ U) ∧ ∃ ℓ, 0 < ℓ ∧
    ∀ (b : Bool) (I : Set ℝ) (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (s₀ s₁ : ℝ), IsOpen I → IsJCyl J I a u → Icc s₀ s₁ ⊆ I → (∀ s ∈ Icc s₀ s₁, ∀ t, u (s, t) ∈ U) → (∀ τ, ∫ q in Icc s₀ s₁ ×ˢ Icc τ (τ + 1), cylOm H u q ≤ L) →
      (∀ τ, ∫ t in τ..τ + 1, |fderiv ℝ a (s₀, t) (1, 0)| ≤ L) → (∀ τ, ∫ t in τ..τ + 1, |fderiv ℝ a (s₁, t) (1, 0)| ≤ L) →
      ∀ s' ∈ Icc (s₀ + ℓ) (s₁ - ℓ), ∀ m : ℝ, (∀ t : ℝ, ‖Φ (u (s', t)) - Φ (γ.1 ((sgn b * P.k * (t + m) : ℝ) : S¹))‖ ≤ ρ₁) →
      ∀ s ∈ Icc (s₀ + ℓ) (s₁ - ℓ), (∀ t, ‖fderiv ℝ (fun x => ((a x, Φ (u x)) : ℝ × W)) (s, t)‖ ≤ B) ∧ ∃ c : ℝ × ℝ, ∀ t, ‖((a (s, t), Φ (u (s, t))) : ℝ × W) - stdCyl b P Φ γ.1 c (s, t)‖ ≤ ρ := by
  obtain ⟨U₁, hU₁, hγU₁, B, hB, hgrad⟩ := exists_gradient_bound J hn hP hγ hΦ hinj L
  obtain ⟨Γ, Ψ, O, G, hT, hτ, hG, hGO⟩ := exists_tubeLoop (J := J) hn hP hγ hΦ hinj
  obtain ⟨ε₁, hε₁, B', -, hgrad'⟩ := exists_gradient_bound_tube hT L
  -- the loop read by `Φ`
  set y : ℝ → W := fun t => Φ (γ.1 (t : S¹)) with hy
  have hyc : Continuous y := hΦ.continuous.comp (γ.2.continuous.comp (AddCircle.continuous_mk' 1))
  have hyG : ∀ t, G (Γ.g t) = y t := fun t => by rw [← hT.loop, hGO _ (hT.mem _)]
  obtain ⟨ρ₀, hρ₀, hidx⟩ := exists_index hyc (fun t => by simp only [hy, AddCircle.coe_add_period]) fun t t' h => by
    obtain ⟨n, hn⟩ := (QuotientAddGroup.eq.1 (γ.2.inj (hinj h)))
    refine ⟨n, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hn
    linarith
  refine ⟨B, hB, ρ₀ / 2, by positivity, fun ρ hρ => ?_⟩
  -- uniform continuity of `G` near the loop
  set K : Set (Fin (finrank ℝ E) → ℝ) := cthickening 1 (Γ.g '' Icc 0 1) with hK
  have hKc : IsCompact K := (isCompact_Icc.image Γ.smooth_g.continuous).cthickening
  have hgS : ∀ t, Γ.g t ∈ Γ.g '' Icc 0 1 := fun t => by
    refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    have := (show Function.Periodic Γ.g 1 from Γ.per).sub_int_mul_eq ⌊t⌋ (x := t)
    rwa [mul_one] at this
  set ρ₂ := min ρ (ρ₀ / 4) with hρ₂
  have hρ₂0 : 0 < ρ₂ := lt_min hρ (by positivity)
  obtain ⟨η, hη, hGη⟩ := Metric.uniformContinuousOn_iff_le.1 (hKc.uniformContinuousOn_of_continuous hG.continuous.continuousOn) ρ₂ hρ₂0
  obtain ⟨ε₂, hε₂, ℓ, hℓ, hnear⟩ := exists_near_tube hT B' (ρ := min ρ₂ (min η 1)) (by positivity)
  set ε := min ε₁ ε₂ with hε
  have hε0 : 0 < ε := lt_min hε₁ hε₂
  refine ⟨U₁ ∩ (O ∩ ⋃ τ : ℝ, Ψ ⁻¹' ball (Γ.g τ) ε), hU₁.inter (hT.isOpen.inter (isOpen_iUnion fun τ => isOpen_ball.preimage hT.smooth.continuous)), fun t => ⟨hγU₁ t, hT.mem t, ?_⟩, ℓ + 1, by positivity,
    fun b I a u s₀ s₁ hI hu hsI hU hA h0 h1 s' hs' m hm => ?_⟩
  · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact mem_iUnion.2 ⟨t, by change Ψ (γ.1 (t : S¹)) ∈ ball (Γ.g t) ε; rw [hT.loop]; exact mem_ball_self hε0⟩
  have hO : ∀ s ∈ Icc s₀ s₁, ∀ t, u (s, t) ∈ O ∧ ∃ τ, ‖Ψ (u (s, t)) - Γ.g τ‖ ≤ ε := fun s hs t => by
    obtain ⟨-, c1, c2⟩ := hU s hs t
    obtain ⟨τ, hτ⟩ := mem_iUnion.1 c2
    exact ⟨c1, τ, (mem_ball_iff_norm.1 hτ).le⟩
  have hg := hgrad I a u s₀ s₁ hI hu hsI (fun s hs t => (hU s hs t).1) hA h0 h1
  have hg' := hgrad' I a u s₀ s₁ hI hu hsI (fun s hs t => ⟨(hO s hs t).1, by obtain ⟨τ, h⟩ := (hO s hs t).2; exact ⟨τ, h.trans (min_le_left _ _)⟩⟩) hA h0 h1
  -- the loops, read by `Φ`
  have hloops : ∀ s ∈ Icc (s₀ + (ℓ + 1)) (s₁ - (ℓ + 1)), ∃ (κ : ℤ) (c : ℝ × ℝ), ∀ t, ‖((a (s, t), Φ (u (s, t))) : ℝ × W) - (κ * Γ.τ * s + c.1, y (κ * t + c.2))‖ ≤ ρ₂ := fun s hs => by
    have hsub : ∀ s'' ∈ Icc (s - ℓ) (s + ℓ), s'' ∈ Icc (s₀ + 1) (s₁ - 1) := fun s'' h => ⟨by linarith [hs.1, h.1], by linarith [hs.2, h.2]⟩
    have hsub' : ∀ s'' ∈ Icc (s - ℓ) (s + ℓ), s'' ∈ Icc s₀ s₁ := fun s'' h => ⟨by linarith [hs.1, h.1], by linarith [hs.2, h.2]⟩
    obtain ⟨κ, c, hc⟩ := hnear I a u s hI hu (fun s'' h => hsI (hsub' s'' h)) fun s'' h t =>
      ⟨(hO s'' (hsub' s'' h) t).1, by obtain ⟨τ, h⟩ := (hO s'' (hsub' s'' h) t).2; exact ⟨τ, h.trans (min_le_right _ _)⟩, hg' s'' (hsub s'' h) t⟩
    refine ⟨κ, c, fun t => max_le ?_ ?_⟩
    · exact (norm_fst_le (((a (s, t), Ψ (u (s, t))) : ℝ × (Fin (finrank ℝ E) → ℝ)) - (κ * Γ.τ * s + c.1, Γ.g (κ * t + c.2)))).trans ((hc t).trans (min_le_left _ _))
    · have h2 : ‖Ψ (u (s, t)) - Γ.g (κ * t + c.2)‖ ≤ min ρ₂ (min η 1) := (norm_snd_le (((a (s, t), Ψ (u (s, t))) : ℝ × (Fin (finrank ℝ E) → ℝ)) - (κ * Γ.τ * s + c.1, Γ.g (κ * t + c.2)))).trans (hc t)
      have h3 := hGη (Ψ (u (s, t))) (mem_cthickening_of_dist_le _ (Γ.g (κ * t + c.2)) _ _ (hgS _) (by rw [dist_eq_norm]; exact h2.trans ((min_le_right _ _).trans (min_le_right _ _))))
        (Γ.g (κ * t + c.2)) (self_subset_cthickening _ (hgS _)) (by rw [dist_eq_norm]; exact h2.trans ((min_le_right _ _).trans (min_le_left _ _)))
      rw [dist_eq_norm, hGO _ (hO s (hsub' s ⟨by linarith, by linarith⟩) t).1, hyG] at h3
      exact h3
  -- the difference of two loops
  have hop : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  have hlip : ∀ s ∈ Icc (s₀ + (ℓ + 1)) (s₁ - (ℓ + 1)), ∀ s'' ∈ Icc (s₀ + (ℓ + 1)) (s₁ - (ℓ + 1)), ∀ t, ‖Φ (u (s, t)) - Φ (u (s'', t))‖ ≤ B * |s - s''| := fun s hs s'' hs'' t => by
    have hsub : ∀ p ∈ Icc (s₀ + (ℓ + 1)) (s₁ - (ℓ + 1)) ×ˢ (univ : Set ℝ), p.1 ∈ Icc (s₀ + 1) (s₁ - 1) := fun p h => ⟨by linarith [h.1.1], by linarith [h.1.2]⟩
    have h2 := ((convex_Icc (s₀ + (ℓ + 1)) (s₁ - (ℓ + 1))).prod convex_univ).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun x => ((a x, Φ (u x)) : ℝ × W))
      (f' := fun p => fderiv ℝ (fun x => ((a x, Φ (u x)) : ℝ × W)) p) (C := B) (fun p hp => by
        have hp' : p ∈ I ×ˢ (univ : Set ℝ) := ⟨hsI ⟨by linarith [(hsub p hp).1], by linarith [(hsub p hp).2]⟩, mem_univ _⟩
        exact (((hu.smooth_a.prodMk (hΦ.comp_contMDiffOn hu.smooth_u).contDiffOn).contDiffAt (hop.mem_nhds hp')).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
      (fun p hp => hg p.1 (hsub p hp) p.2) (x := (s'', t)) (y := (s, t)) ⟨hs'', mem_univ _⟩ ⟨hs, mem_univ _⟩
    refine (norm_snd_le (((a (s, t), Φ (u (s, t))) : ℝ × W) - (a (s'', t), Φ (u (s'', t))))).trans (h2.trans (le_of_eq ?_))
    congr 1
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs]
  classical
  choose! κ c hκ using hloops
  have hκ2 : ∀ s ∈ Icc (s₀ + (ℓ + 1)) (s₁ - (ℓ + 1)), ∀ t, ‖Φ (u (s, t)) - y (κ s * t + (c s).2)‖ ≤ ρ₀ / 4 := fun s hs t =>
    (norm_snd_le (((a (s, t), Φ (u (s, t))) : ℝ × W) - (κ s * Γ.τ * s + (c s).1, y (κ s * t + (c s).2)))).trans ((hκ s hs t).trans (min_le_right _ _))
  -- the index is constant
  have hconst : ∀ s ∈ Icc (s₀ + (ℓ + 1)) (s₁ - (ℓ + 1)), κ s = κ s' := fun s hs => by
    refine isPreconnected_Icc.induction₂ (fun x y => κ x = κ y) (fun x hx => ?_) (fun x y z _ _ _ h1 h2 => h1.trans h2) (fun x y _ _ h => h.symm) hs hs'
    have h2 : ∀ᶠ x' in 𝓝[Icc (s₀ + (ℓ + 1)) (s₁ - (ℓ + 1))] x, B * |x - x'| < ρ₀ / 4 := by
      have : Tendsto (fun x' => B * |x - x'|) (𝓝 x) (𝓝 (B * |x - x|)) := by apply Continuous.tendsto; fun_prop
      rw [sub_self, abs_zero, mul_zero] at this
      exact (this.eventually (gt_mem_nhds (by positivity))).filter_mono nhdsWithin_le_nhds
    filter_upwards [h2, self_mem_nhdsWithin] with x' h3 hx'
    refine hidx _ _ (c x).2 (c x').2 fun t => ?_
    have e : y (κ x * t + (c x).2) - y (κ x' * t + (c x').2) = -(Φ (u (x, t)) - y (κ x * t + (c x).2)) + (Φ (u (x, t)) - Φ (u (x', t))) + (Φ (u (x', t)) - y (κ x' * t + (c x').2)) := by abel
    rw [e]
    refine (norm_add₃_le).trans_lt ?_
    rw [norm_neg]
    linarith [hκ2 x hx t, hκ2 x' hx' t, hlip x hx x' hx' t]
  have hκb : κ s' = sgnK b P.k := by
    refine hidx _ _ (c s').2 (sgn b * P.k * m) fun t => ?_
    have h2 : (sgnK b P.k : ℝ) = sgn b * P.k := by cases b <;> simp [sgnK, sgn]
    have h3 := hm t
    have e : y (κ s' * t + (c s').2) - y ((sgnK b P.k : ℤ) * t + sgn b * P.k * m) = -(Φ (u (s', t)) - y (κ s' * t + (c s').2)) + (Φ (u (s', t)) - y (sgn b * P.k * (t + m))) := by
      rw [h2, mul_add]; abel
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_neg]
    have h4 : ‖Φ (u (s', t)) - y (sgn b * P.k * (t + m))‖ ≤ ρ₀ / 2 := h3
    linarith [hκ2 s' hs' t]
  intro s hs
  refine ⟨hg s ⟨by linarith [hs.1], by linarith [hs.2]⟩, ((c s).1, (c s).2 / (sgn b * P.k)), fun t => ?_⟩
  have hk : (0 : ℝ) < P.k := P.k_pos
  have hsb : sgn b ≠ 0 := by cases b <;> simp [sgn]
  have h2 : (κ s : ℝ) = sgn b * P.k := by rw [hconst s hs, hκb]; cases b <;> simp [sgnK, sgn]
  have h3 := (hκ s hs t).trans (min_le_left _ _)
  have e : stdCyl b P Φ γ.1 ((c s).1, (c s).2 / (sgn b * P.k)) (s, t) = (κ s * Γ.τ * s + (c s).1, y (κ s * t + (c s).2)) := by
    refine Prod.ext ?_ ?_
    · change sgn b * P.T * s + (c s).1 = _
      rw [h2, hτ, PeriodicOrbit.minPeriod]; field_simp
    · change Φ (γ.1 ((sgn b * P.k * (t + (c s).2 / (sgn b * P.k)) : ℝ) : S¹)) = Φ (γ.1 ((κ s * t + (c s).2 : ℝ) : S¹))
      rw [h2]; congr 3; field_simp
  rw [e]; exact h3

variable {N : ℕ}

/-- **The hypothesis `NearCyl` on a neck.** -/
theorem exists_nearCyl [T2Space Q] [CompactSpace Q] (J : H.CompatibleJ) (hn : 2 ≤ n) (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) {Φ : Q → RN N}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ Φ) (hinj : Injective Φ) (L : ℝ) : ∃ B, 0 ≤ B ∧ ∃ ρ₁, 0 < ρ₁ ∧ ∀ ρ, 0 < ρ → ∃ U : Set Q, IsOpen U ∧ (∀ t, γ.1 t ∈ U) ∧ ∃ ℓ, 0 < ℓ ∧
    (∀ (b : Bool) (I : Set ℝ) (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (s₀ s₁ : ℝ), IsOpen I → IsJCyl J I a u → Icc s₀ s₁ ⊆ I → (∀ s ∈ Icc s₀ s₁, ∀ t, u (s, t) ∈ U) → (∀ τ, ∫ q in Icc s₀ s₁ ×ˢ Icc τ (τ + 1), cylOm H u q ≤ L) →
      (∀ τ, ∫ t in τ..τ + 1, |fderiv ℝ a (s₀, t) (1, 0)| ≤ L) → (∀ τ, ∫ t in τ..τ + 1, |fderiv ℝ a (s₁, t) (1, 0)| ≤ L) →
      ∀ s' ∈ Icc (s₀ + ℓ) (s₁ - ℓ), ∀ m : ℝ, (∀ t : ℝ, ‖Φ (u (s', t)) - Φ (γ.1 ((sgn b * P.k * (t + m) : ℝ) : S¹))‖ ≤ ρ₁) → NearCyl J P Φ γ.1 b B ρ (Ioo (s₀ + ℓ) (s₁ - ℓ)) a u) ∧
    ∀ (b : Bool) (I : Set ℝ) (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (s₀ : ℝ), IsOpen I → IsJCyl J I a u → Ici s₀ ⊆ I → (∀ s, s₀ ≤ s → ∀ t, u (s, t) ∈ U) → (∀ s₁ τ, ∫ q in Icc s₀ s₁ ×ˢ Icc τ (τ + 1), cylOm H u q ≤ L) →
      (∀ τ, ∫ t in τ..τ + 1, |fderiv ℝ a (s₀, t) (1, 0)| ≤ L) → (∃ᶠ s₁ in atTop, ∀ τ, ∫ t in τ..τ + 1, |fderiv ℝ a (s₁, t) (1, 0)| ≤ L) →
      ∀ s', s₀ + ℓ ≤ s' → ∀ m : ℝ, (∀ t : ℝ, ‖Φ (u (s', t)) - Φ (γ.1 ((sgn b * P.k * (t + m) : ℝ) : S¹))‖ ≤ ρ₁) → NearCyl J P Φ γ.1 b B ρ (Ioi (s₀ + ℓ)) a u := by
  obtain ⟨B, hB, ρ₁, hρ₁, h⟩ := exists_near_cyl J hn hP hγ hΦ hinj L
  refine ⟨B, hB, ρ₁, hρ₁, fun ρ hρ => ?_⟩
  obtain ⟨U, hU, hγU, ℓ, hℓ, key⟩ := h ρ hρ
  refine ⟨U, hU, hγU, ℓ, hℓ, fun b I a u s₀ s₁ hI hu hsI hO hA h0 h1 s' hs' m hm => ?_, fun b I a u s₀ hI hu hsI hO hA h0 h1 s' hs' m hm => ?_⟩
  · have h2 := key b I a u s₀ s₁ hI hu hsI hO hA h0 h1 s' hs' m hm
    exact ⟨hu.mono fun s hs => hsI ⟨by linarith [hs.1], by linarith [hs.2]⟩, fun p hp => (h2 p.1 (Ioo_subset_Icc_self hp.1)).1 p.2, fun s hs => (h2 s (Ioo_subset_Icc_self hs)).2⟩
  · have h2 : ∀ s, s₀ + ℓ ≤ s → (∀ t, ‖fderiv ℝ (fun x => ((a x, Φ (u x)) : ℝ × RN N)) (s, t)‖ ≤ B) ∧ ∃ c : ℝ × ℝ, ∀ t, ‖((a (s, t), Φ (u (s, t))) : ℝ × RN N) - stdCyl b P Φ γ.1 c (s, t)‖ ≤ ρ := fun s hs => by
      obtain ⟨s₁, h3, h4, h5⟩ := (h1.and_eventually ((eventually_ge_atTop (s + ℓ)).and (eventually_ge_atTop (s' + ℓ)))).exists
      exact key b I a u s₀ s₁ hI hu (Icc_subset_Ici_self.trans hsI) (fun s hs => hO s hs.1) (hA s₁) h0 h3 s' ⟨hs', by linarith⟩ m hm s ⟨hs, by linarith⟩
    exact ⟨hu.mono fun s hs => hsI (by change s₀ ≤ s; have : s₀ + ℓ < s := hs; linarith), fun p hp => (h2 p.1 (le_of_lt hp.1)).1 p.2, fun s hs => (h2 s (le_of_lt hs)).2⟩

/-- The interval of a neck. -/
theorem cylI_cylTop_of {b : Prop} (h : b) (S₀ R : ℝ) : cylI (S₀ : WithBot ℝ) (cylTop b S₀ R) = Ioo S₀ (R - S₀) := by
  ext s; rw [mem_cylI_top]; exact ⟨fun h' => ⟨h'.1, h'.2 h⟩, fun h' => ⟨h'.1, fun _ => h'.2⟩⟩

/-- The interval of a half-cylinder. -/
theorem cylI_cylTop_not {b : Prop} (h : ¬b) (S₀ R : ℝ) : cylI (S₀ : WithBot ℝ) (cylTop b S₀ R) = Ioi S₀ := by
  ext s; rw [mem_cylI_top]; exact ⟨fun h' => h'.1, fun h' => ⟨h', fun h'' => absurd h'' h⟩⟩

end SFT
