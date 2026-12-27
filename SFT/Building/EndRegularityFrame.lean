import SFT.Building.EndRegularityLoop
import SFT.Filler.OrbitNeckFrame

/-!
# The frame along the asymptotic loop of an end

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definition 18.15, Definition 18.21 and §18.3.

* `spec_reflect`: the reflection `t ↦ -t` of the loop changes the sign of the spectrum of the asymptotic operator.
* `exists_gap_of`: if `0` is the only point of the spectrum in `[-d, d]`, then this holds for some `Δ > d`.
* **`exists_frameLoop`**: at a positive (`b = true`) or negative (`b = false`) end asymptotic to `P` the coordinates of a tube and the frame of the special coordinates
  give a `FrameLoop` whose loop is `t ↦ (0, Φ(γ(± k t)))`; an admissible weight below `2π` lies below its gap, and the orbit cylinder is a solution.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module MeasureTheory
open scoped Manifold RealInnerProductSpace ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General SFT.Orbit SFT.Fredholm

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

/-! ## 1. The spectrum -/

section Spec

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}

/-- The loop `t ↦ -S(-t)`. -/
def reflS (S : C(S¹, V →L[ℝ] V)) : C(S¹, V →L[ℝ] V) := ⟨fun x => -S (-x), (S.continuous.comp continuous_neg).neg⟩

lemma isSymm_reflS (h : IsSymm S) : IsSymm (reflS S) := fun x u v => by
  change ⟪-(S (-x) u), v⟫ = ⟪u, -(S (-x) v)⟫
  rw [inner_neg_left, inner_neg_right, h]

lemma isLoopSmooth_reflS (h : IsLoopSmooth S) : IsLoopSmooth (reflS S) := (h.comp contDiff_neg).neg

/-- **The spectrum of the reflected loop.** -/
theorem spec_reflect {μ : ℝ} (h : μ ∈ specSet (SFT.Fredholm.asymOp J (reflS S))) : -μ ∈ specSet (SFT.Fredholm.asymOp J S) := by
  obtain ⟨u, hu, h1⟩ := mem_specSet_iff_loop.1 h
  refine mem_specSet_iff_loop.2 ⟨u.comp ⟨fun x => -x, continuous_neg⟩, fun h2 => hu (ContinuousMap.ext fun x => ?_), fun t => ?_⟩
  · have := congrArg (fun f : C(S¹, V) => f (-x)) h2
    simpa using this
  · have h3 := (h1 (-t)).scomp t (hasDerivAt_neg t)
    refine h3.congr_deriv ?_
    change (-1 : ℝ) • J.J (-(S (-((-t : ℝ) : S¹)) (u ((-t : ℝ) : S¹))) + μ • u ((-t : ℝ) : S¹)) = J.J (S (t : S¹) (u (-(t : S¹))) + (-μ) • u (-(t : S¹)))
    rw [← map_smul, AddCircle.coe_neg, neg_neg]
    congr 1
    module

/-- **A gap above `d`.** -/
theorem exists_gap_of (hS : IsSymm S) (hs : IsLoopSmooth S) {d : ℝ} (h : ∀ μ ∈ specSet (SFT.Fredholm.asymOp J S), |μ| ≤ d → μ = 0) : ∃ Δ, d < Δ ∧ GapEnds J Δ S S := by
  have hf := finite_specSet (isSymmLoop_jLoop (J := J) hS) (d + 1)
  have h1 : ∀ᶠ Δ in 𝓝[>] d, ∀ μ ∈ specSet (loopOp J (jLoop J S)) ∩ Icc (-(d + 1)) (d + 1), d < |μ| → Δ < |μ| :=
    (hf.eventually_all).2 fun μ _ => by
      by_cases h2 : d < |μ|
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h2)] with Δ hΔ _ using hΔ
      · exact .of_forall fun _ h3 => absurd h3 h2
  have h1' : ∀ᶠ Δ in 𝓝[>] d, Δ < d + 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one d))
  have h1'' : ∀ᶠ Δ in 𝓝[>] d, d < Δ := self_mem_nhdsWithin
  obtain ⟨Δ, h2, h3, h4⟩ := (h1.and (h1'.and h1'')).exists
  have key : ∀ μ ∈ specSet (SFT.Fredholm.asymOp J S), |μ| < Δ → μ = 0 := fun μ hμ h5 => by
    by_contra h6
    have h7 : d < |μ| := not_le.1 fun h8 => h6 (h μ hμ h8)
    have h8 : |μ| ≤ d + 1 := h5.le.trans h3.le
    exact absurd (h2 μ ⟨hμ, abs_le.1 h8⟩ h7) (not_lt.2 h5.le)
  exact ⟨Δ, h4, hS, hS, hs, hs, fun μ hμ h => h.1.ne' (key μ hμ (by rw [abs_of_pos h.1]; exact h.2)), fun μ hμ h => h.2.ne (key μ hμ (by rw [abs_of_neg h.2]; linarith [h.1]))⟩

end Spec

/-! ## 2. The frame -/

section Frame

open SFT.Filler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P : PeriodicOrbit E Q} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The term of order zero at an end: `asymS` or its reflection. -/
theorem exists_endS (hP : IsReebOrbit H P) {φ : StdCoord J} (hφ : φ.IsFor P) {d : ℝ} (hd : IsAdmissibleWeight J P d) (h2 : d < 2 * Real.pi) (b : Bool) :
    ∃ S : C(S¹, SumV (StdE (n - 1)) →L[ℝ] SumV (StdE (n - 1))), (∀ t : ℝ, S (t : S¹) = sgn b • asymS φ P ((sgn b * t : ℝ) : S¹)) ∧
      ∃ Δ, d < Δ ∧ GapEnds (sumCS (stdCS (n - 1))) Δ S S := by
  have h1 : ∀ μ ∈ specSet (SFT.Fredholm.asymOp (sumCS (stdCS (n - 1))) (asymS φ P)), |μ| ≤ d → μ = 0 := by
    refine spec_sum h2 fun μ hμ => ?_
    have h3 : μ ∈ jSpectrum J P := by
      rw [jSpectrum_eq hP hφ]
      rw [SFT.Fredholm.asymOp, jLoop_skewLoop] at hμ
      exact hμ
    by_contra h4
    exact (eq_empty_iff_forall_notMem.1 hd.2) μ ⟨h3, abs_le.1 (not_lt.1 h4)⟩
  cases b
  · refine ⟨reflS (asymS φ P), fun t => ?_, exists_gap_of (isSymm_reflS (isSymm_asymS hP hφ)) (isLoopSmooth_reflS (isLoopSmooth_asymS φ P)) fun μ hμ hle => ?_⟩
    · rw [sgn_false, neg_one_smul, neg_one_mul]; rfl
    · exact neg_eq_zero.1 (h1 _ (spec_reflect hμ) (by rwa [abs_neg]))
  · exact ⟨asymS φ P, fun t => by rw [sgn_true, one_smul, one_mul], exists_gap_of (isSymm_asymS hP hφ) (isLoopSmooth_asymS φ P) h1⟩

/-- **The frame along the asymptotic loop of an end.** -/
theorem exists_frameLoop [T2Space Q] (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c : OrbitChart E (γ.1 : S¹ → Q) ι) (hι : Fintype.card ι = finrank ℝ E)
    {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A) (hE : c.Extends J A) {d : ℝ} (hd : IsAdmissibleWeight J P d) (h2 : d < 2 * Real.pi) (b : Bool) :
    ∃ (S : C(S¹, SumV (StdE (n - 1)) →L[ℝ] SumV (StdE (n - 1)))) (Δ : ℝ) (Γ : FrameLoop (SumV (StdE (n - 1))) (SFT.Orbit.Tgt ι) (sumCS (stdCS (n - 1))) S),
      d < Δ ∧ GapEnds (sumCS (stdCS (n - 1))) Δ S S ∧ (∀ x, Γ.J x = A x.2) ∧ (∀ t : ℝ, Γ.q t = (0, c.Φ (γ.1 ((sgn b * P.k * t : ℝ) : S¹)))) ∧
      ∀ t, ((sgn b * P.T, 0) : SFT.Orbit.Tgt ι) + A (Γ.q t).2 (deriv Γ.q t) = 0 := by
  obtain ⟨φ, e⟩ := lemma_18_13_std (J := J) hP _ hγ
  have hφ : φ.IsFor P := ⟨_, hγ, e⟩
  have hH := isHol_dataAt hP hγ c hA hE (contDiff_const (c := (0 : ℝ))) (0 : ℝ × Par4)
  obtain ⟨γ, γ2⟩ := γ
  change φ.loop = γ at e
  subst e
  obtain ⟨S, hS, Δ, h3, h4⟩ := exists_endS hP hφ hd h2 b
  obtain ⟨Fr, hFr⟩ := Fredholm.exists_frame (c.contDiff_frameK P) (c.frameK_add_one P) (c.injective_frameK P)
  obtain ⟨ε, hε, hsq⟩ := exists_radius_orbit c hι γ2 hE
  let D := c.dataAt γ2 hA P.k (contDiff_const (c := (0 : ℝ)) : ContDiff ℝ ∞ fun _ : ℝ × Par4 => (0 : ℝ))
  have hD : ∀ p, c.IsFrozenAt J P.k D p 0 := fun p => ⟨hE, fun _ => rfl⟩
  let F := orbitEnd hP hφ c hι hFr (contDiff_const (c := (0 : ℝ))) hD hε (fun p t => hsq _) b (univ : Set (ℝ × Par4))
  have hl : ContDiff ℝ ∞ fun t : ℝ => ((0 : ℝ × Par4), t) := contDiff_const.prodMk contDiff_id
  have dq : ∀ t, deriv (fun t => F.q (0, t)) t = fderiv ℝ F.q (0, t) (0, 1) := fun t =>
    (((F.smooth_q.differentiable (by simp)) (0, t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t (0 : ℝ × Par4)).prodMk (hasDerivAt_id t))).deriv
  have dG : ∀ t, deriv (fun t => F.G (0, t)) t = fderiv ℝ F.G (0, t) (0, 1) := fun t =>
    (((F.smooth_G.differentiable (by simp)) (0, t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t (0 : ℝ × Par4)).prodMk (hasDerivAt_id t))).deriv
  have hJ : ContDiff ℝ ∞ fun x : SFT.Orbit.Tgt ι => A x.2 := hA.comp contDiff_snd
  have dJ : ∀ x v, fderiv ℝ F.J (0, x) (0, v) = fderiv ℝ (fun x : SFT.Orbit.Tgt ι => A x.2) x v := fun x v => by
    have a1 := HasFDerivAt.comp (g := fun x : SFT.Orbit.Tgt ι => A x.2) (f := (Prod.snd : (ℝ × Par4) × SFT.Orbit.Tgt ι → SFT.Orbit.Tgt ι)) (0, x)
      ((hJ.differentiable (by simp) x).hasFDerivAt) hasFDerivAt_snd
    exact congrArg (fun T : (ℝ × Par4) × SFT.Orbit.Tgt ι →L[ℝ] _ => T (0, v)) a1.fderiv
  let Γ : FrameLoop (SumV (StdE (n - 1))) (SFT.Orbit.Tgt ι) (sumCS (stdCS (n - 1))) S :=
    { J := fun x => A x.2
      q := fun t => F.q (0, t)
      G := fun t => F.G (0, t)
      L := fun t => F.L (0, t)
      smooth_J := hJ
      smooth_q := F.smooth_q.comp hl
      smooth_G := F.smooth_G.comp hl
      smooth_L := F.smooth_L.comp hl
      per_q := F.per_q 0
      per_G := F.per_G 0
      per_L := F.per_L 0
      L_G := F.L_G 0 (mem_univ _)
      G_L := F.G_L 0 (mem_univ _)
      J_eq := F.J_eq 0 (mem_univ _)
      S_eq := fun t u => by
        have h5 := F.S_eq 0 (mem_univ _) t u
        rw [← dG, ← dq, dJ] at h5
        rw [hS]
        refine h5.trans ?_
        change F.G (0, t) ((sgn b • asymS φ P ((sgn b * t + 0 / P.k : ℝ) : S¹)) u) = _
        rw [zero_div, add_zero]
      ε := F.ε
      ε_pos := F.ε_pos
      sq := F.sq 0 (mem_univ _) }
  have hq : ∀ t, Γ.q t = (0, D.q (0, sgn b * t)) := fun t => rfl
  refine ⟨S, Δ, Γ, h3, h4, fun _ => rfl, fun t => ?_, fun t => ?_⟩
  · rw [hq, (hD 0).q_eq, add_zero, ← mul_assoc, mul_comm (P.k : ℝ)]
  · have h5 : HasDerivAt Γ.q (sgn b • ((0 : ℝ), D.qt (0, sgn b * t))) t := by
      have h6 := hasDerivAt_sgn b 0 t (g := fun t => D.q (0, t)) (D.hasDerivAt_q 0 _)
      simp only [add_zero] at h6
      exact ((hasDerivAt_const t (0 : ℝ)).prodMk h6).congr_deriv (by simp)
    have h7 := hH (sgn b * t)
    change ((P.T, 0) : SFT.Orbit.Tgt ι) + A (D.q (0, sgn b * t)) (0, D.qt (0, sgn b * t)) = 0 at h7
    rw [h5.deriv, hq, map_smul, show ((sgn b * P.T, 0) : SFT.Orbit.Tgt ι) = sgn b • ((P.T, 0) : SFT.Orbit.Tgt ι) by ext <;> simp, ← smul_add, h7, smul_zero]

end Frame

end SFT
