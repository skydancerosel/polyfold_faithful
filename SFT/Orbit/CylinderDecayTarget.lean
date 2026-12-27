import SFT.Orbit.CylinderDecayOrbit

/-!
# Uniform exponential decay of holomorphic cylinders near a non-degenerate periodic orbit

Hofer–Wysocki–Zehnder, *Finite energy cylinders of small area*, Ergodic Theory Dynam. Systems 22 (2002); Fish–Hofer, *Lectures on Polyfolds and Symplectic
Field Theory*, arXiv 1808.07147, §18.3.  The argument is ours.

The target is `ℝ × Q` with a stable Hamiltonian structure and a compatible `J`; `P = ([γ], T, k)` is a periodic orbit with an admissible weight `d < 2π`; `Ψ : Q → ℝ^N` is the
coordinate of a tube around the orbit, on an open set `O`.

* `IsJCyl J I a u`: `(a, u) : I × S¹ → ℝ × Q` is `J̃`-holomorphic.
* `trivCyl b P Ψ γ (a₀, m)`: the trivial cylinder `(± T s + a₀, Ψ(γ(± k (t + m))))`.  With the sign `-` it is the trivial cylinder in the polar coordinates at a negative puncture.
* `LoopsNear`: every loop of the cylinder is `C¹`-near the loop of a trivial cylinder, which may depend on the loop.
* **`exists_cylinder_decay`**: there are `μ > d`, `ρ > 0` and `C_j` such that for all `-∞ ≤ s₁ < s₂ ≤ ∞` and all cylinders with loops `ε`-near, `ε ≤ ρ`, there is **one** trivial cylinder
  for which `|D^j(difference)| ≤ C_j ε (e^{-μ(s - s₁)} + e^{-μ(s₂ - s)})` for `s₁ + 3 ≤ s ≤ s₂ - 3`.
* **`exists_cylinder_decay_weighted`**: the integral of the square of `D^j(difference)`, with the exponential weight of rate `d` on necks and ends, over the points at distance `≥ R` from the
  finite ends is at most `C_j ε² e^{-2(μ - d)R}`.
* `isJCyl_trivial`, `loopsNear_trivial`: the trivial cylinders satisfy the hypotheses.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SFT.Orbit SFT.Fredholm SFT.Filler

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. Holomorphic cylinders -/

/-- The differential of `(a, u) : ℝ² → ℝ × Q`. -/
def cylT (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (p : ℝ × ℝ) (v : ℝ × ℝ) : ℝ × E :=
  (fderiv ℝ a p v, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u p v : E))

/-- **`(a, u) : I × S¹ → ℝ × Q` is `J̃`-holomorphic.** -/
structure IsJCyl (J : H.CompatibleJ) (I : Set ℝ) (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) : Prop where
  smooth_a : ContDiffOn ℝ ∞ a (I ×ˢ univ)
  smooth_u : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ u (I ×ˢ univ)
  per_a : ∀ s t, a (s, t + 1) = a (s, t)
  per_u : ∀ s t, u (s, t + 1) = u (s, t)
  eq : ∀ p ∈ I ×ˢ (univ : Set ℝ), cylT E a u p (1, 0) + J.Jtilde (u p) (cylT E a u p (0, 1)) = 0

variable {ι : Type} [Fintype ι]

/-- The trivial cylinder `(± T s + a₀, Ψ(γ(± k (t + m))))`. -/
def trivCyl (b : Bool) (P : PeriodicOrbit E Q) (Ψ : Q → ι → ℝ) (γ : S¹ → Q) (c : ℝ × ℝ) (p : ℝ × ℝ) : SFT.Orbit.Tgt ι :=
  (sgn b * P.T * p.1 + c.1, Ψ (γ ((sgn b * P.k * (p.2 + c.2) : ℝ) : S¹)))

/-- **Every loop of the cylinder is `C¹`-near the loop of a trivial cylinder**, which may depend on the loop. -/
def LoopsNear (b : Bool) (P : PeriodicOrbit E Q) (Ψ : Q → ι → ℝ) (γ : S¹ → Q) (I : Set ℝ) (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (ε : ℝ) : Prop :=
  ∀ s ∈ I, ∃ c : ℝ × ℝ, ∀ t, ‖((a (s, t), Ψ (u (s, t))) : SFT.Orbit.Tgt ι) - trivCyl b P Ψ γ c (s, t)‖ ≤ ε ∧
    ‖fderiv ℝ (fun p => ((a p, Ψ (u p)) : SFT.Orbit.Tgt ι)) (s, t) (0, 1) - fderiv ℝ (trivCyl b P Ψ γ c) (s, t) (0, 1)‖ ≤ ε

/-- The differential of `(a, Ψ ∘ u)`. -/
theorem hasFDerivAt_read {Ψ : Q → ι → ℝ} (hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) ∞ Ψ) {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → Q} {p : ℝ × ℝ} (ha : DifferentiableAt ℝ a p)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u p) :
    DifferentiableAt ℝ (fun p => ((a p, Ψ (u p)) : SFT.Orbit.Tgt ι)) p ∧
      ∀ v, fderiv ℝ (fun p => ((a p, Ψ (u p)) : SFT.Orbit.Tgt ι)) p v = hatV E Ψ (u p) (cylT E a u p v) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ × ℝ →L[ℝ] E, D = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u p := ⟨_, rfl⟩
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u p D := hD ▸ hu.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) Ψ (u p) (dEmb (V := ι → ℝ) E Ψ (u p)) := (hΨ.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ι → ℝ) (fun z => Ψ (u z)) p (dEmb (V := ι → ℝ) E Ψ (u p) ∘L D) := h2.comp p h1
  have h4 := ha.hasFDerivAt.prodMk h3.hasFDerivAt
  refine ⟨h4.differentiableAt, fun v => ?_⟩
  rw [h4.fderiv, hatV_apply, cylT, ← hD]; rfl

variable [DecidableEq ι] {J : H.CompatibleJ} {P : PeriodicOrbit E Q}

/-! ## 2. The theorem -/

/-- **Uniform exponential decay of holomorphic cylinders near a non-degenerate periodic orbit.**  The orbit may be multiply covered; the constants do not depend on the length of the
cylinder, which may be infinite; the rate `μ` is larger than the given admissible weight `d`. -/
theorem exists_cylinder_decay [T2Space Q] (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c : OrbitChart E (γ.1 : S¹ → Q) ι) (hι : Fintype.card ι = finrank ℝ E)
    {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A) (hE : c.Extends J A) {Ψ : Q → ι → ℝ} (hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) ∞ Ψ) {O : Set Q}
    (hγO : ∀ t, γ.1 t ∈ O) (hΨc : ∀ q ∈ O, Ψ q = c.Φ q) (hAJ : ∀ q ∈ O, ∀ w, A (Ψ q) (hatV E Ψ q w) = hatV E Ψ q (J.Jtilde q w))
    {d : ℝ} (hd : IsAdmissibleWeight J P d) (h2 : d < 2 * Real.pi) (b : Bool) :
    ∃ μ, d < μ ∧ ∃ ρ, 0 < ρ ∧ ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (s₁ : WithBot ℝ) (s₂ : WithTop ℝ) (ε : ℝ), 0 < ε → ε ≤ ρ →
      IsJCyl J (cylI s₁ s₂) a u → (∀ p ∈ cylI s₁ s₂ ×ˢ (univ : Set ℝ), u p ∈ O) → LoopsNear b P Ψ γ.1 (cylI s₁ s₂) a u ε →
      ∃ c₀ : ℝ × ℝ, ∀ (j : ℕ) (p : ℝ × ℝ), p.1 ∈ inn 3 s₁ s₂ →
        ‖iteratedFDeriv ℝ j (fun x => ((a x, Ψ (u x)) : SFT.Orbit.Tgt ι) - trivCyl b P Ψ γ.1 c₀ x) p‖ ≤ C j * ε * (wL μ s₁ p.1 + wR μ s₂ p.1) := by
  obtain ⟨S, Δ, Γ, hΔ, hS, hs, h0, hJ, hq, he, hT⟩ := exists_orbitLoop hP hγ c hι hA hE hd h2 b
  have hμ0 : 0 < (d + Δ) / 2 := by linarith [hd.1]
  obtain ⟨ρ, hρ, C, hC, h⟩ := Γ.exists_decay hS hs hμ0 (by linarith : (d + Δ) / 2 < Δ) h0
  have hZ : ∀ c₀, trivCyl b P Ψ γ.1 c₀ = Γ.Z c₀ := fun c₀ => funext fun p => by
    rw [OrbitLoop.Z, hq, he, hT, trivCyl, hΨc _ (hγO _)]
    ext <;> simp
  refine ⟨(d + Δ) / 2, by linarith, ρ, hρ, C, hC, fun a u s₁ s₂ ε hε hερ hu hO hn => ?_⟩
  have hop : IsOpen (cylI s₁ s₂ ×ˢ (univ : Set ℝ)) := (isOpen_cylI s₁ s₂).prod isOpen_univ
  have hsol : Γ.IsSol (cylI s₁ s₂) fun x => ((a x, Ψ (u x)) : SFT.Orbit.Tgt ι) :=
    { smooth := hu.smooth_a.prodMk (hΨ.comp_contMDiffOn hu.smooth_u).contDiffOn
      per := fun s t => by simp only [hu.per_a, hu.per_u]
      eq := fun p hp => by
        obtain ⟨-, h3⟩ := hasFDerivAt_read hΨ ((hu.smooth_a.contDiffAt (hop.mem_nhds hp)).differentiableAt (by simp))
          ((hu.smooth_u.contMDiffAt (hop.mem_nhds hp)).mdifferentiableAt (by simp))
        rw [h3, h3, hJ, hAJ _ (hO p hp), ← map_add, hu.eq p hp, map_zero] }
  obtain ⟨c₀, h4⟩ := h _ s₁ s₂ ε hε hερ hsol fun s hs' => by
    obtain ⟨c₀, h5⟩ := hn s hs'
    refine ⟨c₀, fun t => ⟨by rw [← hZ]; exact (h5 t).1, ?_⟩⟩
    have h6 := (h5 t).2
    rw [hZ, Γ.fderiv_Z] at h6
    simpa using h6
  exact ⟨c₀, fun j p hp => by rw [hZ]; exact h4 j p hp⟩

/-! ## 3. The estimate in the weighted norm -/

theorem measurableSet_inn (R : ℝ) (s₁ : WithBot ℝ) (s₂ : WithTop ℝ) : MeasurableSet (inn R s₁ s₂) := by
  have h1 : IsClosed {x : ℝ | s₁ ≤ ((x - R : ℝ) : WithBot ℝ)} := by
    induction s₁ using WithBot.recBotCoe with
    | bot => simp only [bot_le, setOf_true]; exact isClosed_univ
    | coe r => simp only [WithBot.coe_le_coe]; exact isClosed_le continuous_const (by fun_prop)
  have h2 : IsClosed {x : ℝ | ((x + R : ℝ) : WithTop ℝ) ≤ s₂} := by
    induction s₂ using WithTop.recTopCoe with
    | top => simp only [le_top, setOf_true]; exact isClosed_univ
    | coe r => simp only [WithTop.coe_le_coe]; exact isClosed_le (by fun_prop) continuous_const
  exact (h1.inter h2).measurableSet

theorem continuous_wL (μ : ℝ) (s₁ : WithBot ℝ) : Continuous (wL μ s₁) := by
  induction s₁ using WithBot.recBotCoe with
  | bot => exact continuous_const
  | coe r => exact (by fun_prop : Continuous fun x : ℝ => Real.exp (-(μ * (x - r))))

theorem continuous_wR (μ : ℝ) (s₂ : WithTop ℝ) : Continuous (wR μ s₂) := by
  induction s₂ using WithTop.recTopCoe with
  | top => exact continuous_const
  | coe r => exact (by fun_prop : Continuous fun x : ℝ => Real.exp (-(μ * (r - x))))

/-- The weight has a finite integral, uniformly in the length. -/
theorem lintegral_wL_le {ν : ℝ} (hν : 0 < ν) (R : ℝ) (s₁ : WithBot ℝ) (s₂ : WithTop ℝ) :
    ∫⁻ x in inn R s₁ s₂, ENNReal.ofReal (wL ν s₁ x) ≤ ENNReal.ofReal (Real.exp (-(ν * R)) / ν) := by
  induction s₁ using WithBot.recBotCoe with
  | bot => simp
  | coe r =>
    have hi : IntegrableOn (fun x => Real.exp (-ν * x)) (Ioi (r + R)) := integrableOn_exp_mul_Ioi (by linarith) _
    have e : ∀ x, wL ν (r : WithBot ℝ) x = Real.exp (ν * r) * Real.exp (-ν * x) := fun x => by rw [wL_coe, ← Real.exp_add]; congr 1; ring
    calc _ ≤ ∫⁻ x in Ici (r + R), ENNReal.ofReal (wL ν (r : WithBot ℝ) x) := lintegral_mono_set fun x hx => by
            have := WithBot.coe_le_coe.1 hx.1; rw [mem_Ici]; linarith
      _ = ∫⁻ x in Ioi (r + R), ENNReal.ofReal (Real.exp (ν * r) * Real.exp (-ν * x)) := by rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]; simp only [e]
      _ = ENNReal.ofReal (∫ x in Ioi (r + R), Real.exp (ν * r) * Real.exp (-ν * x)) :=
            (ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (Eventually.of_forall fun x => by positivity)).symm
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith), neg_div, div_neg, neg_neg, mul_div_assoc', ← Real.exp_add]
        congr 2; ring

theorem lintegral_wR_le {ν : ℝ} (hν : 0 < ν) (R : ℝ) (s₁ : WithBot ℝ) (s₂ : WithTop ℝ) :
    ∫⁻ x in inn R s₁ s₂, ENNReal.ofReal (wR ν s₂ x) ≤ ENNReal.ofReal (Real.exp (-(ν * R)) / ν) := by
  induction s₂ using WithTop.recTopCoe with
  | top => simp
  | coe r =>
    have hi : IntegrableOn (fun x => Real.exp (ν * x)) (Iic (r - R)) := integrableOn_exp_mul_Iic hν _
    have e : ∀ x, wR ν (r : WithTop ℝ) x = Real.exp (-(ν * r)) * Real.exp (ν * x) := fun x => by rw [wR_coe, ← Real.exp_add]; congr 1; ring
    calc _ ≤ ∫⁻ x in Iic (r - R), ENNReal.ofReal (wR ν (r : WithTop ℝ) x) := lintegral_mono_set fun x hx => by
            have := WithTop.coe_le_coe.1 hx.2; rw [mem_Iic]; linarith
      _ = ENNReal.ofReal (∫ x in Iic (r - R), Real.exp (-(ν * r)) * Real.exp (ν * x)) := by
            simp only [e]
            exact (ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (Eventually.of_forall fun x => by positivity)).symm
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [integral_const_mul, integral_exp_mul_Iic hν, mul_div_assoc', ← Real.exp_add]
        congr 2; ring

/-- The quotient of the decay by the weight. -/
theorem quot_le {μ d : ℝ} (s₁ : WithBot ℝ) (s₂ : WithTop ℝ) (x : ℝ) :
    ((wL μ s₁ x + wR μ s₂ x) / (wL d s₁ x + wR d s₂ x)) ^ 2 ≤ 2 * (wL (2 * (μ - d)) s₁ x + wR (2 * (μ - d)) s₂ x) := by
  have hL : wL μ s₁ x / (wL d s₁ x + wR d s₂ x) ≤ wL (μ - d) s₁ x := by
    induction s₁ using WithBot.recBotCoe with
    | bot => simp
    | coe r =>
      have h1 := wR_nonneg d s₂ x
      have h2 : 0 < wL d (r : WithBot ℝ) x := Real.exp_pos _
      rw [div_le_iff₀ (by linarith)]
      have h3 : wL μ (r : WithBot ℝ) x = wL (μ - d) (r : WithBot ℝ) x * wL d (r : WithBot ℝ) x := by simp only [wL_coe]; rw [← Real.exp_add]; congr 1; ring
      rw [h3, mul_add]
      exact le_add_of_nonneg_right (mul_nonneg (wL_nonneg _ _ _) h1)
  have hR : wR μ s₂ x / (wL d s₁ x + wR d s₂ x) ≤ wR (μ - d) s₂ x := by
    induction s₂ using WithTop.recTopCoe with
    | top => simp
    | coe r =>
      have h1 := wL_nonneg d s₁ x
      have h2 : 0 < wR d (r : WithTop ℝ) x := Real.exp_pos _
      rw [div_le_iff₀ (by linarith)]
      have h3 : wR μ (r : WithTop ℝ) x = wR (μ - d) (r : WithTop ℝ) x * wR d (r : WithTop ℝ) x := by simp only [wR_coe]; rw [← Real.exp_add]; congr 1; ring
      rw [h3, mul_add]
      exact le_add_of_nonneg_left (mul_nonneg (wR_nonneg _ _ _) h1)
  have eL : wL (μ - d) s₁ x ^ 2 = wL (2 * (μ - d)) s₁ x := by
    induction s₁ using WithBot.recBotCoe with
    | bot => simp
    | coe r => simp only [wL_coe]; rw [sq, ← Real.exp_add]; congr 1; ring
  have eR : wR (μ - d) s₂ x ^ 2 = wR (2 * (μ - d)) s₂ x := by
    induction s₂ using WithTop.recTopCoe with
    | top => simp
    | coe r => simp only [wR_coe]; rw [sq, ← Real.exp_add]; congr 1; ring
  rw [add_div, ← eL, ← eR]
  have p0 : 0 ≤ wL d s₁ x + wR d s₂ x := add_nonneg (wL_nonneg _ _ _) (wR_nonneg _ _ _)
  have p1 := div_nonneg (wL_nonneg μ s₁ x) p0
  have p2 := div_nonneg (wR_nonneg μ s₂ x) p0
  nlinarith [sq_nonneg (wL (μ - d) s₁ x - wR (μ - d) s₂ x), pow_le_pow_left₀ (add_nonneg p1 p2) (add_le_add hL hR) 2]

/-- **The estimate in the weighted norm.**  The factor `(e^{-d(s - s₁)} + e^{-d(s₂ - s)})⁻¹` is the exponential weight of rate `d`: `e^{d s}` on an end `[0, ∞)`, and up to a factor `2`
the function `e^{d min(s - s₁, s₂ - s)}` on a neck.  The part of the cylinder at distance `≥ R` from its finite ends contributes at most `C ε² e^{-2(μ - d)R}`. -/
theorem lintegral_weighted_le {μ d : ℝ} (hμ : d < μ) {C ε R : ℝ} (hR : 3 ≤ R) (hC : 0 ≤ C) (hε : 0 ≤ ε) {s₁ : WithBot ℝ} {s₂ : WithTop ℝ} {f : ℝ × ℝ → ℝ} (h0 : ∀ p, 0 ≤ f p)
    (h : ∀ p : ℝ × ℝ, p.1 ∈ inn 3 s₁ s₂ → f p ≤ C * ε * (wL μ s₁ p.1 + wR μ s₂ p.1)) :
    ∫⁻ p in inn R s₁ s₂ ×ˢ Ioc (0 : ℝ) 1, ENNReal.ofReal ((f p / (wL d s₁ p.1 + wR d s₂ p.1)) ^ 2) ≤
      ENNReal.ofReal (2 * (C * ε) ^ 2 * (Real.exp (-(2 * (μ - d) * R)) / (μ - d))) := by
  have hν : 0 < 2 * (μ - d) := by linarith
  set g : ℝ → ENNReal := fun x => ENNReal.ofReal (2 * (C * ε) ^ 2) * (ENNReal.ofReal (wL (2 * (μ - d)) s₁ x) + ENNReal.ofReal (wR (2 * (μ - d)) s₂ x)) with hg
  have mL : Measurable fun x => ENNReal.ofReal (wL (2 * (μ - d)) s₁ x) := (continuous_wL _ _).measurable.ennreal_ofReal
  have mR : Measurable fun x => ENNReal.ofReal (wR (2 * (μ - d)) s₂ x) := (continuous_wR _ _).measurable.ennreal_ofReal
  have hgm : Measurable g := (mL.add mR).const_mul _
  calc _ ≤ ∫⁻ p in inn R s₁ s₂ ×ˢ Ioc (0 : ℝ) 1, g p.1 := by
        refine setLIntegral_mono (hgm.comp measurable_fst) fun p hp => ?_
        have h1 : p.1 ∈ inn 3 s₁ s₂ := inn_shift hp.1 (by rw [sub_self, abs_zero]; linarith)
        have w0 : 0 ≤ wL d s₁ p.1 + wR d s₂ p.1 := add_nonneg (wL_nonneg _ _ _) (wR_nonneg _ _ _)
        rw [hg]
        simp only
        rw [← ENNReal.ofReal_add (wL_nonneg _ _ _) (wR_nonneg _ _ _), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : f p / (wL d s₁ p.1 + wR d s₂ p.1) ≤ C * ε * ((wL μ s₁ p.1 + wR μ s₂ p.1) / (wL d s₁ p.1 + wR d s₂ p.1)) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (h p h1) w0
        calc _ ≤ (C * ε * ((wL μ s₁ p.1 + wR μ s₂ p.1) / (wL d s₁ p.1 + wR d s₂ p.1))) ^ 2 := pow_le_pow_left₀ (div_nonneg (h0 p) w0) h2 2
          _ = (C * ε) ^ 2 * ((wL μ s₁ p.1 + wR μ s₂ p.1) / (wL d s₁ p.1 + wR d s₂ p.1)) ^ 2 := by ring
          _ ≤ (C * ε) ^ 2 * (2 * (wL (2 * (μ - d)) s₁ p.1 + wR (2 * (μ - d)) s₂ p.1)) := mul_le_mul_of_nonneg_left (quot_le _ _ _) (by positivity)
          _ = _ := by ring
    _ = ∫⁻ x in inn R s₁ s₂, g x := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod (fun p : ℝ × ℝ => g p.1) (hgm.comp measurable_fst).aemeasurable]
        simp
    _ = ENNReal.ofReal (2 * (C * ε) ^ 2) * ((∫⁻ x in inn R s₁ s₂, ENNReal.ofReal (wL (2 * (μ - d)) s₁ x)) + ∫⁻ x in inn R s₁ s₂, ENNReal.ofReal (wR (2 * (μ - d)) s₂ x)) := by
        refine (lintegral_const_mul _ (mL.add mR)).trans ?_
        congr 1
        exact lintegral_add_left mL _
    _ ≤ ENNReal.ofReal (2 * (C * ε) ^ 2) * (ENNReal.ofReal (Real.exp (-(2 * (μ - d) * R)) / (2 * (μ - d))) + ENNReal.ofReal (Real.exp (-(2 * (μ - d) * R)) / (2 * (μ - d)))) := by
        gcongr
        · exact lintegral_wL_le hν R s₁ s₂
        · exact lintegral_wR_le hν R s₁ s₂
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have : μ - d ≠ 0 := by linarith
        field_simp; ring

/-- **Smallness in the weighted norm**, for the coordinates of a tube, which exist by `exists_tubeFun`.
Every smooth function on `Q` is, near the orbit, a smooth function of `Ψ`. -/
theorem exists_cylinder_decay_weighted [T2Space Q] [HasProperEmbedding E Q] (hn : 2 ≤ n) (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps)
    {d : ℝ} (hd : IsAdmissibleWeight J P d) (h2 : d < 2 * Real.pi) (b : Bool) :
    ∃ (Ψ : Q → Fin (finrank ℝ E) → ℝ) (O : Set Q), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) ∞ Ψ ∧ IsOpen O ∧ (∀ t, γ.1 t ∈ O) ∧ 
      (∀ f : Q → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → ∃ G : (Fin (finrank ℝ E) → ℝ) → ℝ, ContDiff ℝ ∞ G ∧ ∃ O' : Set Q, IsOpen O' ∧ (∀ t, γ.1 t ∈ O') ∧ ∀ q ∈ O', G (Ψ q) = f q) ∧
    ∃ μ, d < μ ∧ ∃ ρ, 0 < ρ ∧ ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (s₁ : WithBot ℝ) (s₂ : WithTop ℝ) (ε : ℝ), 0 < ε → ε ≤ ρ →
      IsJCyl J (cylI s₁ s₂) a u → (∀ p ∈ cylI s₁ s₂ ×ˢ (univ : Set ℝ), u p ∈ O) → LoopsNear b P Ψ γ.1 (cylI s₁ s₂) a u ε →
      ∃ c₀ : ℝ × ℝ, ∀ (j : ℕ),
        (∀ p : ℝ × ℝ, p.1 ∈ inn 3 s₁ s₂ → ‖iteratedFDeriv ℝ j (fun x => ((a x, Ψ (u x)) : SFT.Orbit.Tgt _) - trivCyl b P Ψ γ.1 c₀ x) p‖ ≤ C j * ε * (wL μ s₁ p.1 + wR μ s₂ p.1)) ∧
        ∀ R, 3 ≤ R → ∫⁻ p in inn R s₁ s₂ ×ˢ Ioc (0 : ℝ) 1,
          ENNReal.ofReal ((‖iteratedFDeriv ℝ j (fun x => ((a x, Ψ (u x)) : SFT.Orbit.Tgt _) - trivCyl b P Ψ γ.1 c₀ x) p‖ / (wL d s₁ p.1 + wR d s₂ p.1)) ^ 2) ≤
            ENNReal.ofReal (2 * (C j * ε) ^ 2 * (Real.exp (-(2 * (μ - d) * R)) / (μ - d))) := by
  obtain ⟨c, A, Ψ, O, hA, hE, hΨ, hO, hγO, hΨc, hAJ, hf⟩ := exists_tubeFun (J := J) hn hP hγ
  obtain ⟨μ, hμ, ρ, hρ, C, hC, h⟩ := exists_cylinder_decay hP hγ c (Fintype.card_fin _) hA hE hΨ hγO hΨc hAJ hd h2 b
  refine ⟨Ψ, O, hΨ, hO, hγO, hf, μ, hμ, ρ, hρ, C, hC, fun a u s₁ s₂ ε hε hερ hu huO hn => ?_⟩
  obtain ⟨c₀, h3⟩ := h a u s₁ s₂ ε hε hερ hu huO hn
  exact ⟨c₀, fun j => ⟨fun p hp => h3 j p hp, fun R hR => lintegral_weighted_le hμ hR (hC j) hε.le (fun p => norm_nonneg _) fun p hp => h3 j p hp⟩⟩

/-! ## 4. The trivial cylinders -/

/-- **The trivial cylinders satisfy the hypotheses** on `ℝ × S¹`; their loops are `ε`-near for every `ε ≥ 0`. -/
theorem isJCyl_trivial (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (b : Bool) (a₀ : ℝ) :
    IsJCyl J (cylI ⊥ ⊤) (fun p => sgn b * P.T * p.1 + a₀) (fun p => γ.1 ((sgn b * P.k * p.2 : ℝ) : S¹)) := by
  have hlin : ContDiff ℝ ∞ fun p : ℝ × ℝ => sgn b * P.k * p.2 := contDiff_const.mul contDiff_snd
  have hper : ∀ t : ℝ, ((sgn b * P.k * (t + 1) : ℝ) : S¹) = ((sgn b * P.k * t : ℝ) : S¹) := fun t => by
    cases b
    · rw [sgn_false, show (-1 : ℝ) * P.k * (t + 1) = -1 * P.k * t - P.k • (1 : ℝ) by simp; ring, AddCircle.coe_sub, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero, sub_zero]
    · rw [sgn_true, show (1 : ℝ) * P.k * (t + 1) = 1 * P.k * t + P.k • (1 : ℝ) by simp; ring, AddCircle.coe_add, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero, add_zero]
  refine ⟨((contDiff_const.mul contDiff_fst).add contDiff_const).contDiffOn, (γ.2.smooth.comp hlin.contMDiff).contMDiffOn, fun s t => rfl, fun s t => by simp only [hper], fun p _ => ?_⟩
  set r : ℝ := sgn b * P.k * p.2 with hr
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ.1 t) r ((1 : ℝ →L[ℝ] ℝ).smulRight (P.minPeriod • H.reeb (γ.1 (r : S¹)))) :=
    (hP γ hγ r (mem_univ _)).hasMFDerivAt univ_mem
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => sgn b * P.k * p.2) ((sgn b * (P.k : ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd.const_mul _
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun p : ℝ × ℝ => γ.1 ((sgn b * P.k * p.2 : ℝ) : S¹)) p
      (((1 : ℝ →L[ℝ] ℝ).smulRight (P.minPeriod • H.reeb (γ.1 (r : S¹)))) ∘L ((sgn b * (P.k : ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
    HasMFDerivAt.comp (g := fun t : ℝ => γ.1 (t : S¹)) (f := fun p : ℝ × ℝ => sgn b * P.k * p.2) p h1 h2.hasMFDerivAt
  have h4 : HasFDerivAt (fun p : ℝ × ℝ => sgn b * P.T * p.1 + a₀) ((sgn b * P.T) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := (hasFDerivAt_fst.const_mul _).add_const _
  have h5 : ∀ v : ℝ × ℝ, cylT E (fun p => sgn b * P.T * p.1 + a₀) (fun p => γ.1 ((sgn b * P.k * p.2 : ℝ) : S¹)) p v = (sgn b * P.T * v.1, (sgn b * P.T * v.2) • H.reeb (γ.1 (r : S¹))) := fun v => by
    refine Prod.ext (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) h4.fderiv) ((congrArg (fun L : ℝ × ℝ →L[ℝ] E => L v) h3.mfderiv).trans ?_)
    change ((sgn b * (P.k : ℝ)) * v.2) • P.minPeriod • H.reeb (γ.1 (r : S¹)) = _
    rw [smul_smul, ← P.k_mul_minPeriod]; congr 1; ring
  have h6 := J.Jtilde_eq (γ.1 (r : S¹)) 0 (sgn b * P.T) (H.xi (γ.1 (r : S¹))).zero_mem
  rw [add_zero, zero_smul, map_zero, add_zero] at h6
  rw [h5, h5]
  simp only [mul_one, mul_zero, zero_smul]
  refine (congrArg (fun x => ((sgn b * P.T, (0 : E)) : ℝ × E) + x) h6).trans ?_
  ext <;> simp

theorem loopsNear_trivial (b : Bool) (P : PeriodicOrbit E Q) (Ψ : Q → ι → ℝ) (γ : S¹ → Q) (I : Set ℝ) (a₀ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    LoopsNear b P Ψ γ I (fun p => sgn b * P.T * p.1 + a₀) (fun p => γ ((sgn b * P.k * p.2 : ℝ) : S¹)) ε := fun s _ => ⟨(a₀, 0), fun t => by
  have : (fun p : ℝ × ℝ => ((sgn b * P.T * p.1 + a₀, Ψ (γ ((sgn b * P.k * p.2 : ℝ) : S¹))) : SFT.Orbit.Tgt ι)) = trivCyl b P Ψ γ (a₀, 0) := funext fun p => by simp [trivCyl]
  rw [this, sub_self, norm_zero, ← congrFun this (s, t), sub_self, norm_zero]
  exact ⟨hε, hε⟩⟩

end SFT
