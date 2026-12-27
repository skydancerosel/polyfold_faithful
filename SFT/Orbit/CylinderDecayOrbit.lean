import SFT.Orbit.CylinderDecay
import SFT.Building.EndRegularityOrbit

/-!
# The loop with a frame at a non-degenerate periodic orbit

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definition 18.15, Definition 18.21 and §18.3.

* `ker_refl`, `exists_cst_of_ker`: the kernel of the asymptotic operator consists of the constant loops `(z, 0)`.
* **`exists_orbitLoop`**: at a periodic orbit `P = ([γ], T, k)` with an admissible weight `d < 2π` the coordinates of a tube give an `OrbitLoop` with the loop
  `t ↦ (0, Φ(γ(± k t)))`, the direction `(1, 0)` and the period `± T`; the only point of the spectrum of its operator in `[-Δ, Δ]` is `0`, for some `Δ > d`.  All coverings are allowed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module MeasureTheory
open scoped Manifold RealInnerProductSpace ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General SFT.Orbit SFT.Fredholm SFT.Filler

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

/-! ## 1. The kernel -/

theorem ker_refl {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J : ComplexStr V} {S S' : C(S¹, V →L[ℝ] V)} (b : Bool)
    (h : ∀ t : ℝ, S' (t : S¹) = sgn b • S ((sgn b * t : ℝ) : S¹)) {κ : C(S¹, V)} (hκ : κ ∈ kerLoops J S') :
    ∃ κ' ∈ kerLoops J S, ∀ t : ℝ, κ (t : S¹) = κ' ((sgn b * t : ℝ) : S¹) := by
  cases b
  · refine ⟨κ.comp ⟨fun x => -x, continuous_neg⟩, mem_kerLoops.2 fun t => ?_, fun t => ?_⟩
    · have h3 := (mem_kerLoops.1 hκ (-t)).scomp t (hasDerivAt_neg t)
      refine h3.congr_deriv ?_
      rw [h, sgn_false, neg_one_mul, neg_neg]
      change (-1 : ℝ) • J.J ((-1 : ℝ) • S (t : S¹) (κ ((-t : ℝ) : S¹)) + (0 : ℝ) • κ ((-t : ℝ) : S¹)) = J.J (S (t : S¹) (κ (-(t : S¹))) + (0 : ℝ) • κ (-(t : S¹)))
      rw [← map_smul, AddCircle.coe_neg]
      congr 1
      module
    · change κ (t : S¹) = κ (-((sgn false * t : ℝ) : S¹))
      rw [sgn_false, neg_one_mul, AddCircle.coe_neg, neg_neg]
  · refine ⟨κ, ?_, fun t => by rw [sgn_true, one_mul]⟩
    have : S' = S := ContinuousMap.ext fun x => by
      induction x using QuotientAddGroup.induction_on with
      | H t => exact (h t).trans (by rw [sgn_true, one_smul, one_mul])
    rwa [this] at hκ

section Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P : PeriodicOrbit E Q} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_cst_of_ker (hP : IsReebOrbit H P) {φ : StdCoord J} (hφ : φ.IsFor P) {d : ℝ} (hd : IsAdmissibleWeight J P d) (b : Bool)
    {S : C(S¹, SumV (StdE (n - 1)) →L[ℝ] SumV (StdE (n - 1)))} (hS : ∀ t : ℝ, S (t : S¹) = sgn b • asymS φ P ((sgn b * t : ℝ) : S¹))
    {κ : C(S¹, SumV (StdE (n - 1)))} (hκ : κ ∈ kerLoops (sumCS (stdCS (n - 1))) S) : ∃ z : ℂ, ∀ t : ℝ, κ (t : S¹) = (sumE (StdE (n - 1))).symm (z, 0) := by
  obtain ⟨κ', h1, h2⟩ := ker_refl b hS hκ
  obtain ⟨z, rfl⟩ := eq_cstLoop (J₀ := stdCS (n - 1)) (fun h3 => by
    rw [asymOp_skewLoop, ← jSpectrum_eq hP hφ] at h3
    exact (eq_empty_iff_forall_notMem.1 hd.2) 0 ⟨h3, by linarith [hd.1], hd.1.le⟩) h1
  exact ⟨z, h2⟩

/-! ## 2. The loop -/

/-- **The loop with a frame at a periodic orbit.** -/
theorem exists_orbitLoop [T2Space Q] (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c : OrbitChart E (γ.1 : S¹ → Q) ι) (hι : Fintype.card ι = finrank ℝ E)
    {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A) (hE : c.Extends J A) {d : ℝ} (hd : IsAdmissibleWeight J P d) (h2 : d < 2 * Real.pi) (b : Bool) :
    ∃ (S : C(S¹, SumV (StdE (n - 1)) →L[ℝ] SumV (StdE (n - 1)))) (Δ : ℝ) (Γ : OrbitLoop (SumV (StdE (n - 1))) (SFT.Orbit.Tgt ι) (sumCS (stdCS (n - 1))) S),
      d < Δ ∧ IsSymm S ∧ IsLoopSmooth S ∧ (∀ ν ∈ specSet (SFT.Fredholm.asymOp (sumCS (stdCS (n - 1))) S), |ν| ≤ Δ → ν = 0) ∧ (∀ x, Γ.J x = A x.2) ∧
      (∀ t : ℝ, Γ.q t = (0, c.Φ (γ.1 ((sgn b * P.k * t : ℝ) : S¹)))) ∧ Γ.e = (1, 0) ∧ Γ.T = sgn b * P.T := by
  obtain ⟨φ, e⟩ := lemma_18_13_std (J := J) hP _ hγ
  have hφ : φ.IsFor P := ⟨_, hγ, e⟩
  have hH := isHol_dataAt hP hγ c hA hE (contDiff_const (c := (0 : ℝ))) (0 : ℝ × Par4)
  obtain ⟨γ, γ2⟩ := γ
  change φ.loop = γ at e
  subst e
  obtain ⟨S, hS, Δ₀, h3, h4⟩ := exists_endS hP hφ hd h2 b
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
  -- the derivative of the loop
  set V : ℝ → ι → ℝ := fun t => fderiv ℝ c.psi (sgn b * P.k * t, 0) (1, 0) with hV
  have hk : (P.k : ℝ) ≠ 0 := by have := P.one_le; positivity
  have hsk : sgn b * (P.k : ℝ) ≠ 0 := mul_ne_zero (by cases b <;> simp [sgn_true, sgn_false]) hk
  have hq : ∀ t, F.q (0, t) = ((0 : ℝ), c.Φ (φ.loop ((sgn b * P.k * t : ℝ) : S¹))) := fun t => by
    change ((0 : ℝ), D.q (0, sgn b * t)) = _
    rw [(hD 0).q_eq, add_zero, ← mul_assoc, mul_comm (P.k : ℝ)]
  have hq' : ∀ t, HasDerivAt (fun t => F.q (0, t)) ((sgn b * P.k) • ((0 : ℝ), V t)) t := fun t => by
    rw [funext hq]
    have h6 := HasDerivAt.scomp t (c.hasDerivAt_loop (sgn b * P.k * t)) ((hasDerivAt_id t).const_mul (sgn b * (P.k : ℝ)))
    exact ((hasDerivAt_const t (0 : ℝ)).prodMk h6).congr_deriv (by ext <;> simp [hV])
  have cV : Continuous fun t => ‖V t‖ := by
    have h6 : Continuous fun t => deriv (fun t => F.q (0, t)) t := ((F.smooth_q.comp hl).continuous_deriv (by simp))
    have h7 : (fun t => ‖V t‖) = fun t => ‖(sgn b * (P.k : ℝ))⁻¹ • (deriv (fun t => F.q (0, t)) t).2‖ := funext fun t => by
      rw [(hq' t).deriv, Prod.smul_snd, inv_smul_smul₀ hsk]
    rw [h7]; exact ((continuous_snd.comp h6).const_smul (sgn b * (P.k : ℝ))⁻¹).norm
  have pV : Function.Periodic (fun t => ‖V t‖) 1 := fun t => by
    have h6 : deriv (fun t => F.q (0, t)) (t + 1) = deriv (fun t => F.q (0, t)) t := by
      rw [← deriv_comp_add_const]; congr 1; exact funext fun t => F.per_q 0 t
    rw [(hq' _).deriv, (hq' t).deriv] at h6
    have h7 := congrArg Prod.snd (smul_right_injective _ hsk h6)
    exact congrArg norm h7
  obtain ⟨m, hm, hVm⟩ : ∃ m, 0 < m ∧ ∀ t, m ≤ ‖V t‖ := by
    obtain ⟨t₀, -, h6⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one' ℝ)) cV.continuousOn
    refine ⟨‖V t₀‖, norm_pos_iff.2 fun h7 => ?_, fun t => ?_⟩
    · have := c.injective_dpsi (sgn b * P.k * t₀) (h7.trans (map_zero _).symm)
      simpa using congrArg Prod.fst this
    · obtain ⟨s, hs, h8⟩ := pV.exists_mem_Ico₀ one_pos t
      exact (isMinOn_iff.1 h6 s ⟨hs.1, hs.2.le⟩).trans_eq h8.symm
  let Γ₀ : FrameLoop (SumV (StdE (n - 1))) (SFT.Orbit.Tgt ι) (sumCS (stdCS (n - 1))) S :=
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
  let Γ : OrbitLoop (SumV (StdE (n - 1))) (SFT.Orbit.Tgt ι) (sumCS (stdCS (n - 1))) S :=
    { Γ₀ with
      e := (1, 0)
      T := sgn b * P.T
      inv := fun x r => by
        change A (x + r • ((1 : ℝ), (0 : ι → ℝ))).2 = A x.2
        rw [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero]
      hol := fun t => by
        change (sgn b * P.T) • ((1 : ℝ), (0 : ι → ℝ)) + A (F.q (0, t)).2 (deriv (fun t => F.q (0, t)) t) = 0
        have h5 : HasDerivAt (fun t => F.q (0, t)) (sgn b • ((0 : ℝ), D.qt (0, sgn b * t))) t := by
          have h6 := hasDerivAt_sgn b 0 t (g := fun t => D.q (0, t)) (D.hasDerivAt_q 0 _)
          simp only [add_zero] at h6
          exact ((hasDerivAt_const t (0 : ℝ)).prodMk h6).congr_deriv (by simp)
        have h7 := hH (sgn b * t)
        change ((P.T, 0) : SFT.Orbit.Tgt ι) + A (D.q (0, sgn b * t)) (0, D.qt (0, sgn b * t)) = 0 at h7
        rw [h5.deriv, map_smul, show ((sgn b * P.T) • ((1 : ℝ), (0 : ι → ℝ)) : SFT.Orbit.Tgt ι) = sgn b • ((P.T, 0) : SFT.Orbit.Tgt ι) by ext <;> simp]
        change sgn b • ((P.T, 0) : SFT.Orbit.Tgt ι) + sgn b • A (D.q (0, sgn b * t)) (0, D.qt (0, sgn b * t)) = 0
        rw [← smul_add, h7, smul_zero]
      ker := fun κ hκ => by
        obtain ⟨z, hz⟩ := exists_cst_of_ker hP hφ hd b hS hκ
        refine ⟨z.re, (sgn b * P.k)⁻¹ * (P.minPeriod⁻¹ * z.im), fun t => ?_⟩
        change vecE ι (Fr.G (sgn b * t + 0 / P.k) (κ (t : S¹))) = z.re • ((1 : ℝ), (0 : ι → ℝ)) + _ • deriv (fun t => F.q (0, t)) t
        rw [(hq' t).deriv, hz, hFr, zero_div, add_zero, c.vecE_frameK, c.frame_apply, modR_apply, ContinuousLinearEquiv.apply_symm_apply, smul_smul, mul_right_comm,
          inv_mul_cancel₀ hsk, one_mul, show P.k * (sgn b * t) = sgn b * P.k * t by ring,
          show ((P.minPeriod⁻¹ * z.im, (0 : StdE (n - 1))) : ℝ × StdE (n - 1)) = (P.minPeriod⁻¹ * z.im) • ((1 : ℝ), (0 : StdE (n - 1))) by ext <;> simp, map_smul]
        ext <;> simp [hV]
      ind := min 1 (‖sgn b * (P.k : ℝ)‖ * m) / 2
      ind_pos := by have := norm_pos_iff.2 hsk; positivity
      le_ind := fun r ρ t => by
        change _ ≤ ‖r • ((1 : ℝ), (0 : ι → ℝ)) + ρ • deriv (fun t => F.q (0, t)) t‖
        rw [(hq' t).deriv]
        set K := ‖sgn b * (P.k : ℝ)‖ with hK
        have g1 : |r| ≤ ‖r • ((1 : ℝ), (0 : ι → ℝ)) + ρ • (sgn b * (P.k : ℝ)) • ((0 : ℝ), V t)‖ := by
          refine le_trans (le_of_eq ?_) (norm_fst_le _)
          simp
        have g2 : |ρ| * (K * m) ≤ ‖r • ((1 : ℝ), (0 : ι → ℝ)) + ρ • (sgn b * (P.k : ℝ)) • ((0 : ℝ), V t)‖ := by
          refine le_trans ?_ (norm_snd_le _)
          simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, norm_smul, Real.norm_eq_abs ρ]
          gcongr
          exact hVm t
        have g3 := min_le_left 1 (K * m)
        have g4 := min_le_right 1 (K * m)
        nlinarith [mul_le_mul_of_nonneg_left g3 (abs_nonneg r), mul_le_mul_of_nonneg_left g4 (abs_nonneg ρ)] }
  refine ⟨S, (d + Δ₀) / 2, Γ, by linarith, h4.symm_p, h4.smooth_p, fun ν hν hle => ?_, fun _ => rfl, hq, rfl, rfl⟩
  by_contra hne
  have h5 : |ν| < Δ₀ := by linarith
  rcases lt_or_gt_of_ne hne with h6 | h6
  · exact h4.gap_p ν hν ⟨by linarith [neg_abs_le ν], h6⟩
  · exact h4.gap_m ν hν ⟨h6, (le_abs_self ν).trans_lt h5⟩

end Orbit

end SFT
