import SFT.Building.CurveLimit
import SFT.Building.NeckEnergy
import SFT.Building.PiecesNearHol

/-!
# The neighbourhood of a periodic orbit as a `TubeLoop`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.1–18.3, the coordinates near a periodic orbit. The argument is ours.

* **`exists_tubeLoop`**: near a periodic orbit there is a smooth map `Ψ : Q → V` to a vector space of the same dimension which carries the orbit to the loop of a `TubeLoop`, and `J̃` to its endomorphisms;
  a given embedding `Φ` of `Q` is a smooth function `G` of `Ψ` there.
* `IsJCyl.curve`: a `J̃`-holomorphic cylinder near the orbit, read by `Ψ`, is a solution of `f_t = J(f) f_s`.
* `energy_lower`: a lower bound for the integral of `|∇a|²/(1 + (a - c)²)` if `a` is nearly affine on a long strip.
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P : PeriodicOrbit E Q}

/-! ## 1. The neighbourhood -/

/-- **A neighbourhood of a periodic orbit**, with the coordinate `Ψ` on the open set `O`. -/
structure IsTube (J : H.CompatibleJ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Γ : TubeLoop V) (γ : S¹ → Q) (Ψ : Q → V) (O : Set Q) : Prop where
  smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Ψ
  isOpen : IsOpen O
  mem : ∀ t, γ t ∈ O
  loop : ∀ t : ℝ, Ψ (γ (t : S¹)) = Γ.g t
  J_eq : ∀ q ∈ O, ∀ w, Γ.J (Ψ q) (hatV E Ψ q w) = hatV E Ψ q (J.Jtilde q w)

/-- **The coordinates near a periodic orbit.** -/
theorem exists_tubeLoop [T2Space Q] [HasProperEmbedding E Q] (hn : 2 ≤ n) (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {Φ : Q → W} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ Φ) (hinj : Injective Φ) :
    ∃ (Γ : TubeLoop (Fin (finrank ℝ E) → ℝ)) (Ψ : Q → Fin (finrank ℝ E) → ℝ) (O : Set Q) (G : (Fin (finrank ℝ E) → ℝ) → W), IsTube J Γ γ.1 Ψ O ∧ Γ.τ = P.minPeriod ∧ ContDiff ℝ ∞ G ∧ ∀ q ∈ O, G (Ψ q) = Φ q := by
  obtain ⟨c, A, Ψ, O, hA, hE, hΨ, hO, hγO, hΨc, hAJ, hf⟩ := exists_tubeFun (J := J) hn hP hγ
  let e : W ≃L[ℝ] (Fin (finrank ℝ W) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hfi := fun i => hf (fun q => e (Φ q) i) (((contDiff_apply ℝ ℝ i).comp e.contDiff).contMDiff.comp hΦ)
  choose G₀ hG₀ O' hO' hγO' hGΦ using hfi
  let G : (Fin (finrank ℝ E) → ℝ) → W := fun x => e.symm fun i => G₀ i x
  have hG : ContDiff ℝ ∞ G := e.symm.contDiff.comp (contDiff_pi.2 hG₀)
  let O₁ : Set Q := O ∩ ⋂ i, O' i
  have hO₁ : IsOpen O₁ := hO.inter (isOpen_iInter_of_finite hO')
  have hγO₁ : ∀ t, γ.1 t ∈ O₁ := fun t => ⟨hγO t, mem_iInter.2 fun i => hγO' i t⟩
  have hGO : ∀ q ∈ O₁, G (Ψ q) = Φ q := fun q hq => by
    change e.symm _ = _
    rw [ContinuousLinearEquiv.symm_apply_eq]
    exact funext fun i => hGΦ i q (mem_iInter.1 hq.2 i)
  -- the radius
  obtain ⟨r, hr, hsq⟩ : ∃ r > 0, ∀ (t : ℝ) (x : Fin (finrank ℝ E) → ℝ), ‖x - c.Φ (γ.1 (t : S¹))‖ < r → ∀ v, A x (A x v) = -v := by
    obtain ⟨φ, e⟩ := lemma_18_13_std (J := J) hP _ hγ
    obtain ⟨γ, γ2⟩ := γ
    change φ.loop = γ at e
    subst e
    obtain ⟨r, hr, h⟩ := exists_radius_orbit c (Fintype.card_fin _) γ2 hE
    refine ⟨r, hr, fun t x hx v => ?_⟩
    have h1 := h t (x - c.Φ (φ.loop (t : S¹))) hx v
    have h2 : c.hat t + (x - c.Φ (φ.loop (t : S¹))) = x := add_sub_cancel _ _
    rwa [h2] at h1
  have hτ : 0 < P.minPeriod := div_pos P.T_pos P.k_pos
  have hgs : ContDiff ℝ ∞ fun t : ℝ => Ψ (γ.1 (t : S¹)) := contMDiff_iff_contDiff.1 (hΨ.comp γ.2.smooth)
  have hder : ∀ t : ℝ, deriv (fun t : ℝ => Ψ (γ.1 (t : S¹))) t = P.minPeriod • dEmb (V := Fin (finrank ℝ E) → ℝ) E Ψ (γ.1 (t : S¹)) (H.reeb (γ.1 (t : S¹))) := fun t => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ.1 (t : S¹)) t ((ContinuousLinearMap.id ℝ ℝ).smulRight (P.minPeriod • H.reeb (γ.1 (t : S¹)))) := (hP γ hγ t (mem_univ _)).hasMFDerivAt univ_mem
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) (fun t : ℝ => Ψ (γ.1 (t : S¹))) t
        ((dEmb (V := Fin (finrank ℝ E) → ℝ) E Ψ (γ.1 (t : S¹))).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (P.minPeriod • H.reeb (γ.1 (t : S¹))))) :=
      ((hΨ _).mdifferentiableAt (by simp)).hasMFDerivAt.comp t h1
    rw [deriv_eq_of_smulRight (hasMFDerivAt_iff_hasFDerivAt.1 h2), map_smul]
  refine ⟨{ J := A, g := fun t => Ψ (γ.1 (t : S¹)), τ := P.minPeriod, r := r, smooth_J := hA, smooth_g := hgs, per := fun t => by simp only [AddCircle.coe_add_period], inj := fun t t' h => ?_,
            τ_pos := hτ, r_pos := hr, hol := fun t => ?_, sq := fun x t hx => hsq t x (by rwa [← hΨc _ (hγO _)]) }, Ψ, O₁, G, ⟨hΨ, hO₁, hγO₁, fun _ => rfl, fun q hq => hAJ q hq.1⟩, rfl, hG, hGO⟩
  · have h1 : γ.1 (t : S¹) = γ.1 (t' : S¹) := hinj (by rw [← hGO _ (hγO₁ _), ← hGO _ (hγO₁ _), h])
    obtain ⟨n, hn⟩ := (QuotientAddGroup.eq.1 (γ.2.inj h1))
    refine ⟨n, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hn
    linarith
  · have h1 : ((1 : ℝ), (0 : Fin (finrank ℝ E) → ℝ)) = hatV E Ψ (γ.1 (t : S¹)) (1, 0) := by rw [hatV_apply, map_zero]
    rw [h1, hAJ _ (hγO _), hder, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul, J.Jtilde_apply, hatV_apply]
    have h2 : H.lam (γ.1 (t : S¹)) ![(0 : E)] = 0 := by rw [← oneL_apply, map_zero]
    simp only [h2, neg_zero, one_smul, map_zero, add_zero]

/-! ## 2. Holomorphic cylinders in the tube -/

section Curve

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Γ : TubeLoop V} {γ : S¹ → Q} {Ψ : Q → V} {O : Set Q}

/-- The derivative of a cylinder read by `Ψ`. -/
theorem fderiv_read (hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Ψ) {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → Q} {p : ℝ × ℝ} (ha : DifferentiableAt ℝ a p) (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u p) :
    HasFDerivAt (fun p => ((a p, Ψ (u p)) : ℝ × V)) ((fderiv ℝ a p).prod ((dEmb (V := V) E Ψ (u p)).comp (dPl u p))) p ∧
      ∀ v, fderiv ℝ (fun p => ((a p, Ψ (u p)) : ℝ × V)) p v = hatV E Ψ (u p) (cylT E a u p v) := by
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) (fun z => Ψ (u z)) p ((dEmb (V := V) E Ψ (u p)).comp (dPl u p)) :=
    ((hΨ _).mdifferentiableAt (by simp)).hasMFDerivAt.comp p (hasMFDerivAt_dPl hu)
  have h4 := ha.hasFDerivAt.prodMk (hasMFDerivAt_iff_hasFDerivAt.1 h3)
  refine ⟨h4, fun v => ?_⟩
  rw [h4.fderiv, hatV_apply]; rfl

/-- **A holomorphic cylinder in the tube is a solution of `f_t = J(f) f_s`.** -/
theorem IsJCyl.curve (hT : IsTube J Γ γ Ψ O) {I : Set ℝ} (hI : IsOpen I) {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → Q} (hu : IsJCyl J I a u) (hO : ∀ p ∈ I ×ˢ (univ : Set ℝ), u p ∈ O ∧ ∃ t, ‖Ψ (u p) - Γ.g t‖ < Γ.r) :
    IsLocalCurve Γ.Jc {z | z.re ∈ I} fun z => (a (z.re, z.im), Ψ (u (z.re, z.im))) := by
  let L : ℂ →L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM.toContinuousLinearMap
  have hL1 : L 1 = (1, 0) := rfl
  have hL2 : L Complex.I = (0, 1) := rfl
  have hop : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  have hs : ContDiffOn ℝ ∞ (fun p => ((a p, Ψ (u p)) : ℝ × V)) (I ×ˢ univ) := hu.smooth_a.prodMk (hT.smooth.comp_contMDiffOn hu.smooth_u).contDiffOn
  refine ⟨hs.comp L.contDiff.contDiffOn fun z hz => ⟨hz, mem_univ _⟩, fun z hz => ?_⟩
  have hp : L z ∈ I ×ˢ (univ : Set ℝ) := ⟨hz, mem_univ _⟩
  obtain ⟨h1, h2⟩ := fderiv_read hT.smooth ((hu.smooth_a.contDiffAt (hop.mem_nhds hp)).differentiableAt (by simp)) ((hu.smooth_u.contMDiffAt (hop.mem_nhds hp)).mdifferentiableAt (by simp))
  have h3 : ∀ v, fderiv ℝ (fun z : ℂ => ((a (z.re, z.im), Ψ (u (z.re, z.im))) : ℝ × V)) z v = hatV E Ψ (u (L z)) (cylT E a u (L z) (L v)) := fun v => by
    rw [← h2]
    exact congrArg (fun K : ℂ →L[ℝ] ℝ × V => K v) (h1.differentiableAt.hasFDerivAt.comp z L.hasFDerivAt).fderiv
  obtain ⟨hO1, t, ht⟩ := hO _ hp
  have h4 := hu.eq _ hp
  have h5 : cylT E a u (L z) (0, 1) = J.Jtilde (u (L z)) (cylT E a u (L z) (1, 0)) := by
    rw [eq_neg_of_add_eq_zero_left h4, map_neg, J.Jtilde_Jtilde, neg_neg]
  rw [h3, h3, hL1, hL2, h5]
  exact (hT.J_eq _ hO1 _).symm

end Curve

/-! ## 3. A lower bound for the energy -/

/-- **A function which is nearly affine on a long strip has large energy.** -/
theorem energy_lower {a : ℝ × ℝ → ℝ} {R : Set (ℝ × ℝ)} {c κ : ℝ} (hκ : 0 < κ) (x : ℂ) {e : ℂ} (he : ‖e‖ = 1) (N : ℕ)
    (hi : IntegrableOn (fun p => (1 + (a p - c) ^ 2)⁻¹ * (fderiv ℝ a p (1, 0) ^ 2 + fderiv ℝ a p (0, 1) ^ 2)) R)
    (h : ∀ j < N, ∀ z ∈ ball (x + (2 * j / κ : ℝ) • e) (1 / κ), (z.re, z.im) ∈ R ∧ |a (z.re, z.im) - c| ≤ 2 ∧ κ ^ 2 / 4 ≤ fderiv ℝ a (z.re, z.im) (1, 0) ^ 2 + fderiv ℝ a (z.re, z.im) (0, 1) ^ 2) :
    N * (Real.pi / 20) ≤ ∫ p in R, (1 + (a p - c) ^ 2)⁻¹ * (fderiv ℝ a p (1, 0) ^ 2 + fderiv ℝ a p (0, 1) ^ 2) := by
  set G : ℝ × ℝ → ℝ := fun p => (1 + (a p - c) ^ 2)⁻¹ * (fderiv ℝ a p (1, 0) ^ 2 + fderiv ℝ a p (0, 1) ^ 2) with hG
  set T : Set ℂ := ⋃ j ∈ Finset.range N, ball (x + (2 * j / κ : ℝ) • e) (1 / κ) with hT
  set S : Set (ℝ × ℝ) := Complex.measurableEquivRealProd.symm ⁻¹' T with hS
  have hTm : MeasurableSet T := (isOpen_biUnion fun _ _ => isOpen_ball).measurableSet
  have hSm : MeasurableSet S := Complex.measurableEquivRealProd.symm.measurable hTm
  have hSz : ∀ p ∈ S, ∃ j < N, (⟨p.1, p.2⟩ : ℂ) ∈ ball (x + (2 * j / κ : ℝ) • e) (1 / κ) := fun p hp => by
    obtain ⟨j, hj, h1⟩ := mem_iUnion₂.1 hp
    exact ⟨j, Finset.mem_range.1 hj, h1⟩
  have hSR : S ⊆ R := fun p hp => by obtain ⟨j, hj, h1⟩ := hSz p hp; exact (h j hj _ h1).1
  have hvol : volume S = N * (ENNReal.ofReal (1 / κ) ^ 2 * NNReal.pi) := by
    rw [hS, (Complex.volume_preserving_equiv_real_prod.symm).measure_preimage hTm.nullMeasurableSet, hT, measure_biUnion_finset]
    · simp only [Complex.volume_ball, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · intro i _ j _ hij
      refine ball_disjoint_ball ?_
      have h1 : (x + (2 * i / κ : ℝ) • e) - (x + (2 * j / κ : ℝ) • e) = (2 * (i - j) / κ : ℝ) • e := by rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
      rw [dist_eq_norm, h1, norm_smul, he, mul_one, Real.norm_eq_abs, abs_div, abs_of_pos hκ, abs_mul, ← add_div]
      have h2 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
        have : (1 : ℤ) ≤ |(i : ℤ) - j| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hij))
        exact_mod_cast this
      rw [abs_two]; gcongr; linarith
    · exact fun _ _ => measurableSet_ball
  have hreal : volume.real S = N * ((1 / κ) ^ 2 * Real.pi) := by
    rw [measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]; simp
  have hlow : κ ^ 2 / 20 * volume.real S ≤ ∫ p in S, G p := by
    refine setIntegral_ge_of_const_le_real hSm (by rw [hvol]; exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) (by simp))) (fun p hp => ?_) (hi.mono_set hSR)
    obtain ⟨j, hj, h1⟩ := hSz p hp
    obtain ⟨-, h2, h3⟩ := h j hj _ h1
    replace h2 : |a p - c| ≤ 2 := h2
    have h4 : (a p - c) ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (a p - c)]
    have h5 : (1 : ℝ) / 5 ≤ (1 + (a p - c) ^ 2)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
    calc κ ^ 2 / 20 = 1 / 5 * (κ ^ 2 / 4) := by ring
      _ ≤ G p := mul_le_mul h5 h3 (by positivity) (by positivity)
  refine le_trans (le_of_eq ?_) (hlow.trans (setIntegral_mono_set hi (Eventually.of_forall fun p => ?_) hSR.eventuallyLE))
  · rw [hreal]; field_simp
  · change 0 ≤ G p; rw [hG]; positivity

end SFT
