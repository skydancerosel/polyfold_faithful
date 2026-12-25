import SFT.Filler.NeckLocalPar
import SFT.Filler.GluedLinearizationCases
import SFT.Fredholm.LoopPairs
import SFT.Fredholm.OrbitFillerExample

/-!
# The frames at a periodic orbit

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11, Theorem 11.3, §18.3.1, Lemma 18.14, Definition 18.21.

* **`eventually_sq`**, `exists_radius_orbit`: if `card ι = dim Q`, every extension `𝐉` of `J̃` has `𝐉² = -1` near `Φ(γ)`.
* `orbitEnd`: the frame of `SFT.Fredholm.OrbitFrame` along the asymptotic loop of an end, in the coordinates `t` and `-t'`; in the frame the operator is
  `∂_s + (i ⊕ J₀) ∂_t ± asymS`.
* **`exists_neckFrame_orbit`**: the frames at the two ends of a broken trajectory; the asymptotic constants are those in `ℂ ⊕ 0`.
* **`exists_localPar_orbit`**: the uniform local parametrix of the filled operators `𝓛_v` at a periodic orbit, on every level, for all admissible weights `δ_m < 2π`.
* `exists_localPar_ell`: the orbits of an irrational ellipsoid.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Manifold
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.General SFT.Fredholm
open GWMemoir.Neck (IsCutoff glTwist glLength)
open SFT.Orbit (vecE CRData)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : ComplexStr F}
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## 1. The complex structure near the orbit -/

section Square

variable {φ : SpecialCoord J J₀} (c : OrbitChart E φ.loop ι) (hι : Fintype.card ι = finrank ℝ E)
include hι

include φ in
lemma finrank_prod_eq : finrank ℝ (ℝ × F) = finrank ℝ (ι → ℝ) := by
  let e : (ℝ × F) ≃ₗ[ℝ] E := LinearEquiv.ofBijective (φ.D (0, 0) : ℝ × F →ₗ[ℝ] E) (φ.bij _ (φ.axis_mem 0))
  rw [e.finrank_eq, finrank_fintype_fun_eq_card, hι]

lemma surjective_dpsi (u : ℝ) : Surjective (fderiv ℝ c.psi (u, 0)) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (fderiv ℝ c.psi (u, 0) : ℝ × F →ₗ[ℝ] (ι → ℝ))) (finrank_prod_eq (φ := φ) hι)).1 (c.injective_dpsi u)

/-- The frame is onto. -/
lemma surjective_frame {τ : ℝ} (hτ : τ ≠ 0) (u : ℝ) : Surjective (c.frame τ u) := fun ⟨a, w⟩ => by
  obtain ⟨⟨h, Δ⟩, rfl⟩ := surjective_dpsi c hι u w
  refine ⟨(sumE F).symm (⟨a, τ * h⟩, Δ), ?_⟩
  rw [c.frame_apply, modR_apply, (sumE F).apply_symm_apply]
  simp only [inv_mul_cancel_left₀ hτ]

/-- **`𝐉² = -1` near the orbit**, for every extension `𝐉` of `J̃`, if `card ι = dim Q`. -/
theorem eventually_sq {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hE : c.Extends J A) (u : ℝ) :
    ∀ᶠ x in 𝓝 (c.Φ (φ.loop u)), ∀ v, A x (A x v) = -v := by
  have hy := c.axis_mem u
  have h1 := (c.contDiffAt_psi hy).hasStrictFDerivAt (by simp)
  have h2 := h1.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (surjective_dpsi c hι u))
  rw [c.psi_axis] at h2
  rw [← h2, eventually_map]
  let e : (ℝ × F) ≃L[ℝ] (ι → ℝ) := ContinuousLinearEquiv.ofBijective (fderiv ℝ c.psi (u, 0)) (LinearMap.ker_eq_bot.2 (c.injective_dpsi u)) (LinearMap.range_eq_top.2 (surjective_dpsi c hι u))
  have h3 : ∀ᶠ y in 𝓝 (u, (0 : F)), Surjective (fderiv ℝ c.psi y) := by
    have h4 : ContinuousAt (fderiv ℝ c.psi) (u, 0) := ((c.contDiffAt_psi hy).fderiv_right (m := ∞) (by simp)).continuousAt
    have h5 : range ((↑) : ((ℝ × F) ≃L[ℝ] (ι → ℝ)) → ℝ × F →L[ℝ] (ι → ℝ)) ∈ 𝓝 (fderiv ℝ c.psi (u, 0)) := ContinuousLinearEquiv.nhds e
    filter_upwards [h4 h5] with y hy
    obtain ⟨e', he'⟩ := hy
    rw [← he']; exact e'.surjective
  filter_upwards [c.dom_mem hy, h3] with y hy hs v
  obtain ⟨a, w⟩ := v
  obtain ⟨x, rfl⟩ := hs w
  have h6 := fun a v => hE _ hy.2 a v
  rw [c.fderiv_psi hy]
  refine (congrArg _ (h6 a _)).trans ((h6 _ _).trans ?_)
  rw [Prod.mk.eta, J.Jtilde_Jtilde]
  exact Prod.ext rfl (map_neg _ _)

/-- **A radius which does not depend on the point of the orbit.** -/
theorem exists_radius_orbit (hγ : IsEmbeddedLoop E φ.loop) {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hE : c.Extends J A) :
    ∃ ε > 0, ∀ (u : ℝ) (z : ι → ℝ), ‖z‖ < ε → ∀ v, A (c.hat u + z) (A (c.hat u + z) v) = -v := by
  have hK : IsCompact (c.hat '' Icc 0 1) := isCompact_Icc.image (c.contDiff_hat hγ).continuous
  obtain ⟨ε, hε, h⟩ := hK.exists_thickening_subset_open (t := interior {x | ∀ v, A x (A x v) = -v}) isOpen_interior (by
    rintro _ ⟨u, -, rfl⟩
    exact mem_interior_iff_mem_nhds.2 (eventually_sq c hι hE u))
  refine ⟨ε, hε, fun u z hz => ?_⟩
  have h1 : c.hat u = c.hat (Int.fract u) := by
    have h2 : Function.Periodic c.hat 1 := c.hat_add_one
    have h3 := h2.int_mul ⌊u⌋ (Int.fract u)
    rwa [mul_one, Int.fract_add_floor] at h3
  refine interior_subset (h (Metric.mem_thickening_iff.2 ⟨c.hat u, ?_, by simpa [dist_eq_norm] using hz⟩))
  rw [h1]
  exact ⟨_, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩

end Square

/-! ## 2. The frame at an end -/

section Ends

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

lemma sgn_true : sgn true = 1 := by simp [sgn]
lemma sgn_false : sgn false = -1 := by simp [sgn]

lemma per_sgn {X : Type*} {f : ℝ → X} (hf : ∀ t, f (t + 1) = f t) (b : Bool) (a t : ℝ) : f (sgn b * (t + 1) + a) = f (sgn b * t + a) := by
  cases b
  · rw [sgn_false, ← hf]; congr 1; ring
  · rw [sgn_true, ← hf (1 * t + a)]; congr 1; ring

lemma fderiv_line {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : W × ℝ → X} (hf : ContDiff ℝ ∞ f) {p : W} {t : ℝ} {v : X} (h : HasDerivAt (fun t => f (p, t)) v t) :
    fderiv ℝ f (p, t) (0, 1) = v := by
  have h1 := ((hf.differentiable (by simp)) (p, t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t p).prodMk (hasDerivAt_id t))
  exact h1.unique h

lemma hasDerivAt_sgn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : ℝ → X} {v : X} (b : Bool) (a t : ℝ) (h : HasDerivAt g v (sgn b * t + a)) :
    HasDerivAt (fun t => g (sgn b * t + a)) (sgn b • v) t := by
  have h1 : HasDerivAt (fun t : ℝ => sgn b * t + a) (sgn b) t := by simpa using ((hasDerivAt_id t).const_mul (sgn b)).add_const a
  exact h.scomp t h1

variable {P : PeriodicOrbit E Q} (hP : IsReebOrbit H P) {φ : StdCoord J} (hφ : φ.IsFor P) (c : OrbitChart E φ.loop ι) (hι : Fintype.card ι = finrank ℝ E)
  {Fr : Frame (SumV (StdE (n - 1))) (Option ι)} (hFr : Fr.G = c.frameK P) {D : CRData W ι} {μ : W → ℝ} (hμ : ContDiff ℝ ∞ μ) (hD : ∀ p, c.IsFrozenAt J P.k D p (μ p))
  {ε : ℝ} (hε : 0 < ε) (hsq : ∀ p t (z : ι → ℝ), ‖z‖ < ε → ∀ v, D.J (p, D.q (p, t) + z) (D.J (p, D.q (p, t) + z) v) = -v)

include hι hFr in
lemma surjective_G (t : ℝ) : Surjective (Fr.G t) := by
  rw [hFr]
  exact (vecE ι).symm.surjective.comp (surjective_frame c hι P.minPeriod_pos.ne' _)

include hι hFr in
lemma G_L (t : ℝ) (x : Option ι → ℝ) : Fr.G t (Fr.L t x) = x := by
  obtain ⟨v, rfl⟩ := surjective_G c hι hFr t x
  rw [Fr.left]

include hμ in
/-- `∂_t` of the frame. -/
lemma fderiv_frame (b : Bool) (p : W) (t : ℝ) : fderiv ℝ (fun x : W × ℝ => (vecE ι : (Option ι → ℝ) →L[ℝ] SFT.Orbit.Tgt ι).comp (Fr.G (sgn b * x.2 + μ x.1 / P.k))) (p, t) (0, 1) =
    sgn b • (vecE ι : (Option ι → ℝ) →L[ℝ] SFT.Orbit.Tgt ι).comp (deriv Fr.G (sgn b * t + μ p / P.k)) := by
  have sG : ContDiff ℝ ∞ fun x : W × ℝ => (vecE ι : (Option ι → ℝ) →L[ℝ] SFT.Orbit.Tgt ι).comp (Fr.G (sgn b * x.2 + μ x.1 / P.k)) :=
    contDiff_const.clm_comp (Fr.smooth_G.comp ((contDiff_const.mul contDiff_snd).add ((hμ.comp contDiff_fst).div_const _)))
  refine fderiv_line sG ?_
  have h2 := hasDerivAt_sgn b (μ p / P.k) t ((Fr.smooth_G.differentiable (by simp)) _).hasDerivAt
  have h3 := (ContinuousLinearMap.compL ℝ (SumV (StdE (n - 1))) (Option ι → ℝ) (SFT.Orbit.Tgt ι) (vecE ι)).hasFDerivAt.comp_hasDerivAt t h2
  exact h3.congr_deriv (map_smul _ _ _)

/-- **The frame at an end of a trajectory**, in the coordinate `t` for `b = true` and `-t'` for `b = false`; `μ(p)` is the phase. -/
def orbitEnd (b : Bool) (K : Set W) : EndFrame W (SumV (StdE (n - 1))) (SFT.Orbit.Tgt ι) K (sumCS (stdCS (n - 1))).J where
  J x := D.J (x.1, x.2.2)
  q x := (0, D.q (x.1, sgn b * x.2))
  G x := (vecE ι : (Option ι → ℝ) →L[ℝ] SFT.Orbit.Tgt ι).comp (Fr.G (sgn b * x.2 + μ x.1 / P.k))
  L x := (Fr.L (sgn b * x.2 + μ x.1 / P.k)).comp ((vecE ι).symm : SFT.Orbit.Tgt ι →L[ℝ] (Option ι → ℝ))
  J₁ _ := (sumCS (stdCS (n - 1))).J
  S p t := sgn b • asymS φ P ((sgn b * t + μ p / P.k : ℝ) : S¹)
  smooth_J := D.smooth_J.comp (contDiff_fst.prodMk contDiff_snd.snd)
  smooth_q := contDiff_const.prodMk (D.smooth_q.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
  smooth_G := contDiff_const.clm_comp (Fr.smooth_G.comp ((contDiff_const.mul contDiff_snd).add ((hμ.comp contDiff_fst).div_const _)))
  smooth_L := (Fr.smooth_L.comp ((contDiff_const.mul contDiff_snd).add ((hμ.comp contDiff_fst).div_const _))).clm_comp contDiff_const
  per_q p t := by
    have h := per_sgn (f := fun t => D.q (p, t)) (D.periodic p) b 0 t
    simp only [add_zero] at h
    simp only [h]
  per_G p t := by simp only [per_sgn Fr.per_G]
  per_L p t := by simp only [per_sgn Fr.per_L]
  L_G p _ t u := by
    change Fr.L _ ((vecE ι).symm (vecE ι (Fr.G _ u))) = u
    rw [ContinuousLinearEquiv.symm_apply_apply, Fr.left]
  G_L p _ t u := by
    change vecE ι (Fr.G _ (Fr.L _ ((vecE ι).symm u))) = u
    rw [G_L c hι hFr, ContinuousLinearEquiv.apply_symm_apply]
  J_eq p _ t u := by
    have h := (intertwines_orbit hP hφ hFr (hD p)).J_eq (sgn b * t) u
    rw [Fredholm.app_crMatJ] at h
    exact ((vecE ι).symm_apply_eq.1 h)
  S_eq p _ t u := by
    have h := (intertwines_orbit hP hφ hFr (hD p)).S_eq (sgn b * t) u
    rw [Fredholm.app_crMatJ, Fredholm.app_crMatS, ← map_add, (vecE ι).symm_apply_eq] at h
    have h4 : HasDerivAt (fun t => ((0 : ℝ), D.q (p, sgn b * t))) (sgn b • ((0 : ℝ), D.qt (p, sgn b * t))) t := by
      have h5 := hasDerivAt_sgn b 0 t (g := fun t => D.q (p, t)) (D.hasDerivAt_q p _)
      simp only [add_zero] at h5
      have h6 := (hasDerivAt_const t (0 : ℝ)).prodMk h5
      exact h6.congr_deriv (by simp)
    have sq : ContDiff ℝ ∞ fun x : W × ℝ => ((0 : ℝ), D.q (x.1, sgn b * x.2)) := contDiff_const.prodMk (D.smooth_q.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
    rw [fderiv_frame hμ, fderiv_line sq h4, map_smul]
    have h7 : ∀ z : SFT.Orbit.Tgt ι, fderiv ℝ (fun x : W × SFT.Orbit.Tgt ι => D.J (x.1, x.2.2)) (p, ((0 : ℝ), D.q (p, sgn b * t))) (0, z) = fderiv ℝ D.J (p, D.q (p, sgn b * t)) (0, z.2) := fun z => by
      have h8 : HasFDerivAt (fun x : W × SFT.Orbit.Tgt ι => (x.1, x.2.2)) ((ContinuousLinearMap.fst ℝ W (SFT.Orbit.Tgt ι)).prod ((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp (ContinuousLinearMap.snd ℝ W (SFT.Orbit.Tgt ι))))
          (p, ((0 : ℝ), D.q (p, sgn b * t))) := ((ContinuousLinearMap.fst ℝ W (SFT.Orbit.Tgt ι)).prod ((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp (ContinuousLinearMap.snd ℝ W (SFT.Orbit.Tgt ι)))).hasFDerivAt
      have h9 := HasFDerivAt.comp (p, ((0 : ℝ), D.q (p, sgn b * t))) ((D.smooth_J.differentiable (by simp)) (p, D.q (p, sgn b * t))).hasFDerivAt h8
      rw [show fderiv ℝ (fun x : W × SFT.Orbit.Tgt ι => D.J (x.1, x.2.2)) (p, ((0 : ℝ), D.q (p, sgn b * t))) = _ from h9.fderiv]; rfl
    rw [h7]
    rw [CRData.zeroOrd_apply] at h
    simp only [smul_apply, map_smul]
    rw [← smul_add]
    exact congrArg (sgn b • ·) h
  ε := ε
  ε_pos := hε
  sq p _ t z hz v := hsq p _ z.2 ((norm_snd_le z).trans_lt hz) v
  close p _ := by rw [sub_self, ContinuousLinearMap.zero_comp, norm_zero]; norm_num

lemma asymS_mem (b : Bool) (a : ℝ) : (fun t : ℝ => sgn b • asymS φ P ((sgn b * t + a : ℝ) : S¹)) ∈ Fredholm.loopRot (asymS φ P) ∪ reflSet (Fredholm.loopRot (asymS φ P)) := by
  cases b
  · refine Or.inr ⟨a, funext fun t => ?_⟩
    simp only [sgn_false]
    rw [neg_one_smul, neg_neg]; congr 3; ring
  · refine Or.inl ⟨a, funext fun t => ?_⟩
    simp only [sgn_true]
    rw [one_smul, one_mul]

end Ends

/-! ## 3. The constants -/

section Constants

variable {P : PeriodicOrbit E Q}

variable (n P) in
/-- `e₁ = (1, 0)`, `e₂ = (τ i, 0)` in `ℂ ⊕ F`, `τ = T / k`: the frame maps them to `X₁`, `X₂`. -/
def eC (j : Fin 2) : SumV (StdE (n - 1)) := (if j = 0 then cstLoop (StdE (n - 1)) 1 else cstLoop (StdE (n - 1)) (P.minPeriod * Complex.I) : C(S¹, SumV (StdE (n - 1)))) 0

lemma eC_eq (j : Fin 2) (x : S¹) : (if j = 0 then cstLoop (StdE (n - 1)) 1 else cstLoop (StdE (n - 1)) (P.minPeriod * Complex.I) : C(S¹, SumV (StdE (n - 1)))) x = eC n P j := by
  unfold eC; split_ifs <;> rfl

lemma sumE_eC (j : Fin 2) : sumE _ (eC n P j) = (if j = 0 then 1 else P.minPeriod * Complex.I, 0) := by
  unfold eC; split_ifs <;> exact sumE_cstLoop _ _

lemma prC_eC (j : Fin 2) : prC (StdE (n - 1)) (eC n P j) = eC n P j := by
  refine (sumE _).injective ?_
  rw [prC, sumE_sumMap, sumE_eC]; simp

/-- The asymptotic constants are the combinations of `e₁`, `e₂`. -/
lemma exists_eC {v : SumV (StdE (n - 1))} (hv : prC (StdE (n - 1)) v = v) : ∃ x : Fin 2 → ℝ, v = ∑ j, x j • eC n P j := by
  refine ⟨![(sumE _ v).1.re, P.minPeriod⁻¹ * (sumE _ v).1.im], (sumE _).injective ?_⟩
  have h2 : (sumE _ v).2 = 0 := by
    have := congrArg (fun v => (sumE _ v).2) hv
    simp only [prC, sumE_sumMap] at this
    exact this.symm.trans (zero_apply _)
  have hτ := P.minPeriod_pos.ne'
  rw [map_sum, Fin.sum_univ_two, map_smul, map_smul, sumE_eC, sumE_eC]
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp
  · simp; field_simp
  · simp [h2]

end Constants

/-! ## 4. The frames of a neck -/

section Neck

variable [T2Space Q] {P : PeriodicOrbit E Q} (hP : IsReebOrbit H P) {φ : StdCoord J} (hφ : φ.IsFor P) (c : OrbitChart E φ.loop ι) (hι : Fintype.card ι = finrank ℝ E)
  (hγ : IsEmbeddedLoop E φ.loop) {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A) (hE : c.Extends J A) (p₀ : Par4)
  {Fr : Frame (SumV (StdE (n - 1))) (Option ι)} (hFr : Fr.G = c.frameK P)

variable (P) in
/-- The phases of the two ends. -/
def phE (p₀ : Par4) : Bool → ℝ × Par4 → ℝ
  | true => phX p₀
  | false => phY P.k p₀

lemma contDiff_phE (b : Bool) : ContDiff ℝ ∞ (phE P p₀ b) := by
  cases b
  exacts [contDiff_phY P.k p₀, contDiff_phX p₀]

/-- The weight for the constants, from the dual loops `Y_j` of the splicing. -/
def wE (b : Bool) (x : (ℝ × Par4) × ℝ) : SumV (StdE (n - 1)) →L[ℝ] SumV (StdE (n - 1)) :=
  ∑ j, ∑ i, (c.loops hγ hA P.k).Y j i (((P.k : ℤ) : ℝ) * (sgn b * x.2) + phE P p₀ b x.1) •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ι => ℝ) i).comp (Fr.G (sgn b * x.2 + phE P p₀ b x.1 / P.k))).smulRight (eC n P j)

lemma wE_apply (b : Bool) (p : ℝ × Par4) (t : ℝ) (u : SumV (StdE (n - 1))) : wE c hγ hA p₀ (Fr := Fr) (P := P) b (p, t) u =
    ∑ j, (∑ i, (c.loops hγ hA P.k).Y j i (((P.k : ℤ) : ℝ) * (sgn b * t) + phE P p₀ b p) * Fr.G (sgn b * t + phE P p₀ b p / P.k) u i) • eC n P j := by
  simp only [wE, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_smul, Finset.sum_smul]

lemma contDiff_wE (b : Bool) : ContDiff ℝ ∞ (wE c hγ hA p₀ (Fr := Fr) (P := P) b) := by
  have h1 : ContDiff ℝ ∞ fun x : (ℝ × Par4) × ℝ => phE P p₀ b x.1 := (contDiff_phE p₀ b).comp contDiff_fst
  refine ContDiff.sum fun j _ => ContDiff.sum fun i _ => ContDiff.smul (((c.loops hγ hA P.k).smooth_Y j i).comp ?_) (ContDiff.smulRight ?_ contDiff_const)
  · exact (contDiff_const.mul (contDiff_const.mul contDiff_snd)).add h1
  · exact contDiff_const.clm_comp (Fr.smooth_G.comp ((contDiff_const.mul contDiff_snd).add (h1.div_const _)))

lemma per_loop {f : ℝ → ℝ} (hf : Function.Periodic f 1) (b : Bool) (k : ℤ) (m t : ℝ) : f ((k : ℝ) * (sgn b * (t + 1)) + m) = f ((k : ℝ) * (sgn b * t) + m) := by
  cases b
  · rw [sgn_false, ← per_int hf k]; congr 1; ring
  · rw [sgn_true, ← per_int hf k ((k : ℝ) * (1 * t) + m)]; congr 1; ring

include hP hφ hFr hE in
/-- **The frame maps `e_j` to `X_j`.** -/
lemma G_eC {μ : ℝ × Par4 → ℝ} (hμ : ContDiff ℝ ∞ μ) (p : ℝ × Par4) (t : ℝ) (j : Fin 2) (i : Option ι) :
    Fr.G (t + μ p / P.k) (eC n P j) i = (c.loops hγ hA P.k).X i j (((P.k : ℤ) : ℝ) * t + μ p) := by
  have hD : c.IsFrozenAt J P.k (c.dataAt hγ hA P.k hμ) p (μ p) := ⟨hE, fun _ => rfl⟩
  have h := congrFun ((intertwines_orbit hP hφ hFr hD).X_eq t (Pi.single j 1)) i
  simp only [eC_eq] at h
  rw [loops_X_eq c hγ hA (k_ne_zero P) hμ]
  have h1 : ∑ l, (Pi.single j (1 : ℝ) : Fin 2 → ℝ) l • eC n P l = eC n P j := by simp [Pi.single_apply, ite_smul]
  rw [h1] at h
  rw [← h]
  change ∑ l, (crMatX (c.dataAt hγ hA P.k hμ) P.k).B i l (p, t) * (Pi.single j (1 : ℝ) : Fin 2 → ℝ) l = _
  simp [Pi.single_apply]

include hP hφ hFr hE in
/-- **The mean of the weight is `1` on the constants.** -/
lemma int_wE (b : Bool) (p : ℝ × Par4) {v : SumV (StdE (n - 1))} (hv : prC (StdE (n - 1)) v = v) :
    prC (StdE (n - 1)) (∫ t in Ioc (0 : ℝ) 1, wE c hγ hA p₀ (Fr := Fr) (P := P) b (p, t) v) = v := by
  have hc : Continuous fun t : ℝ => wE c hγ hA p₀ (Fr := Fr) (P := P) b (p, t) := (contDiff_wE c hγ hA p₀ b).continuous.comp (by fun_prop)
  have key : ∀ l, ∫ t in Ioc (0 : ℝ) 1, wE c hγ hA p₀ (Fr := Fr) (P := P) b (p, t) (eC n P l) = eC n P l := fun l => by
    let L := c.loops hγ hA P.k
    let f : Fin 2 → ℝ → ℝ := fun j u => ∑ i, L.Y j i u * L.X i l u
    have hf : ∀ j, Continuous (f j) := fun j => continuous_finsetSum _ fun i _ => (L.smooth_Y j i).continuous.mul (L.smooth_X i l).continuous
    have pf : ∀ j, Function.Periodic (f j) 1 := fun j u => by simp only [f, L.periodic_Y _ _ u, L.periodic_X _ _ u]
    have e1 : ∀ t, wE c hγ hA p₀ (Fr := Fr) (P := P) b (p, t) (eC n P l) = ∑ j, f j (((P.k : ℤ) : ℝ) * (sgn b * t) + phE P p₀ b p) • eC n P j := fun t => by
      rw [wE_apply]
      simp only [G_eC hP hφ c hγ hA hE hFr (contDiff_phE p₀ b)]; rfl
    have e2 : ∀ j, ∫ t in Ioc (0 : ℝ) 1, f j (((P.k : ℤ) : ℝ) * (sgn b * t) + phE P p₀ b p) = if j = l then 1 else 0 := fun j => by
      have hk : (P.k : ℤ) ≠ 0 := by exact_mod_cast k_ne_zero P
      rw [← L.dual j l]
      cases b
      · have h := integral_covered (hf j) (pf j) (neg_ne_zero.2 hk) (phE P p₀ false p)
        rw [← h]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [sgn_false]; congr 1; push_cast; ring
      · have h := integral_covered (hf j) (pf j) hk (phE P p₀ true p)
        rw [← h]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [sgn_true]; congr 1; ring
    simp only [e1]
    have c3 := integral_finsetSum (μ := volume.restrict (Ioc (0 : ℝ) 1)) Finset.univ (f := fun j t => f j (((P.k : ℤ) : ℝ) * (sgn b * t) + phE P p₀ b p) • eC n P j)
      fun j _ => ((((hf j).comp (by fun_prop : Continuous fun t : ℝ => ((P.k : ℤ) : ℝ) * (sgn b * t) + phE P p₀ b p)).smul continuous_const).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
    refine c3.trans ?_
    simp only [integral_smul_const, e2]
    simp [ite_smul]
  obtain ⟨x, rfl⟩ := exists_eC (P := P) hv
  have hi := (hc.integrableOn_Icc (μ := volume) (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  rw [← ContinuousLinearMap.integral_apply hi, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, ContinuousLinearMap.integral_apply hi, key, prC_eC]

include hFr in
/-- The frame depends on `k t` modulo `ℤ`. -/
lemma G_congr {x y : ℝ} {m : ℤ} (h : (P.k : ℝ) * x = P.k * y + m) : Fr.G x = Fr.G y := by
  have h1 : Function.Periodic (c.frame P.minPeriod) 1 := fun u => by simp only [OrbitChart.frame, c.fderiv_psi_add_one]
  have h2 := h1.int_mul m (P.k * y)
  rw [mul_one] at h2
  rw [hFr, OrbitChart.frameK, OrbitChart.frameK, h, h2]

lemma asymS_congr {x y : ℝ} {m : ℤ} (h : (P.k : ℝ) * x = P.k * y + m) : asymS φ P (x : S¹) = asymS φ P (y : S¹) := by
  have h1 : ((P.k * x : ℝ) : S¹) = ((P.k * y : ℝ) : S¹) := by
    rw [h, AddCircle.coe_add, show ((m : ℝ) : S¹) = 0 from (AddCircle.coe_eq_zero_iff 1).2 ⟨m, by simp⟩, add_zero]
  refine ContinuousLinearMap.ext fun v => (sumE _).injective ?_
  rw [asymS, sumE_sumS, sumE_sumS, skewLoop_apply, skewLoop_apply, asymLoop, coverLoop_coe, coverLoop_coe, h1]

include hP hφ hι hE in
/-- **The frames at the two ends of a broken trajectory**, for all parameters: `gap = ρ` is any bound `|μ| ≥ ρ` on the spectrum of the asymptotic operator, `ρ ≤ 2π`. -/
theorem exists_neckFrame_orbit (K : Set (ℝ × Par4)) {ρ : ℝ} (h0 : 0 < ρ) (h : ∀ μ ∈ jSpectrum J P, ρ ≤ |μ|) (h1 : ρ ≤ 2 * Real.pi) :
    ∃ Φ : NeckFrame (ℝ × Par4) (SumV (StdE (n - 1))) (SFT.Orbit.Tgt ι) K, Φ.gap = ρ ∧
      IsNeckFrame (c.neck hγ hA (k_ne_zero P) P.T p₀) (c.dataAt hγ hA P.k (contDiff_phX p₀)) (c.dataAt hγ hA P.k (contDiff_phY P.k p₀)) Φ := by
  obtain ⟨Fr, hFr⟩ := Fredholm.exists_frame (c.contDiff_frameK P) (c.frameK_add_one P) (c.injective_frameK P)
  obtain ⟨ε, hε, hsq⟩ := exists_radius_orbit c hι hγ hE
  have hD : ∀ b p, c.IsFrozenAt J P.k (c.dataAt hγ hA P.k (contDiff_phE p₀ b)) p (phE P p₀ b p) := fun b p => ⟨hE, fun _ => rfl⟩
  have hJ0 := (sumCS (stdCS (n - 1))).sq
  let N := c.neck hγ hA (k_ne_zero P) P.T p₀
  let Φ : NeckFrame (ℝ × Par4) (SumV (StdE (n - 1))) (SFT.Orbit.Tgt ι) K :=
    { J₀ := (sumCS (stdCS (n - 1))).J
      pr := prC (StdE (n - 1))
      gap := ρ
      loops := Fredholm.loopRot (asymS φ P) ∪ reflSet (Fredholm.loopRot (asymS φ P))
      cls := loopClass_orbit_of_spec hP hφ h0 h h1
      side := fun b => orbitEnd hP hφ c hι hFr (contDiff_phE p₀ b) (hD b) hε (fun p t => hsq _) b K
      S_mem := fun b p _ => asymS_mem b _
      comm := fun b p _ t v => by
        change _ = (sumCS (stdCS (n - 1))).J ((sumCS (stdCS (n - 1))).J _)
        change (orbitEnd hP hφ c hι hFr (contDiff_phE p₀ b) (hD b) hε (fun p t => hsq _) b K).S p t ((sumCS (stdCS (n - 1))).J ((sumCS (stdCS (n - 1))).J v)) = _
        rw [hJ0, hJ0, map_neg]
      J₁_pr := fun b p _ v => by
        change prC (StdE (n - 1)) ((sumCS (stdCS (n - 1))).J ((sumCS (stdCS (n - 1))).J (prC (StdE (n - 1)) v))) = (sumCS (stdCS (n - 1))).J ((sumCS (stdCS (n - 1))).J (prC (StdE (n - 1)) v))
        rw [hJ0, map_neg]
        exact congrArg _ ((loopClass_orbit_of_spec hP hφ h0 h h1).pr_pr v)
      W := wE c hγ hA p₀ (Fr := Fr) (P := P)
      smooth_W := contDiff_wE c hγ hA p₀
      per_W := fun b p t => ContinuousLinearMap.ext fun u => by
        rw [wE_apply, wE_apply]
        simp only [per_loop ((c.loops hγ hA P.k).periodic_Y _ _), per_sgn Fr.per_G]
      int_W := fun b p _ v hv => int_wE hP hφ c hγ hA hE p₀ hFr b p hv }
  refine ⟨Φ, rfl, ?_⟩
  have aJ : ∀ p t z, act N.Jx p t z = A (c.hat (P.k * t + phX p₀ p)) z := fun p t z => by
    rw [act, app_congr (fun i j t => (c.neck_J hγ hA (k_ne_zero P) P.T p₀ i j (p, t)).1), Fredholm.app_crMatJ, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]; rfl
  have aS : ∀ p t z, act N.Sx p t z = (c.dataAt hγ hA P.k (contDiff_phX p₀)).zeroOrd (p, t) z := fun p t z => by
    rw [act, app_congr (fun i j t => (c.neck_S hγ hA (k_ne_zero P) P.T p₀ i j (p, t)).1), Fredholm.app_crMatS, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hGt : ∀ p t u, (Φ.side true).G (p, t) u = vecE ι (Fr.G (t + phX p₀ p / P.k) u) := fun p t u => by
    change vecE ι (Fr.G (sgn true * t + phX p₀ p / P.k) u) = _
    rw [sgn_true, one_mul]
  have hI := fun p => intertwines_orbit hP hφ hFr (hD true p)
  constructor
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · intro p t
    change ((0 : ℝ), (c.dataAt hγ hA P.k (contDiff_phX p₀)).q (p, sgn true * t)) = _
    rw [sgn_true, one_mul]
  · intro p t
    change ((0 : ℝ), (c.dataAt hγ hA P.k (contDiff_phY P.k p₀)).q (p, sgn false * t)) = _
    rw [sgn_false, neg_one_mul]
  · intro p _ t u
    have h2 := (hI p).J_eq t u
    rw [Fredholm.app_crMatJ, (vecE ι).symm_apply_eq] at h2
    rw [aJ, hGt, hGt]; exact h2
  · intro p _ t u
    have h2 := (hI p).S_eq t u
    rw [Fredholm.app_crMatJ, Fredholm.app_crMatS, ← map_add, (vecE ι).symm_apply_eq] at h2
    have h3 : (Φ.side true).Gt (p, t) u = vecE ι (deriv Fr.G (t + phX p₀ p / P.k) u) := by
      refine (congrArg (fun L : SumV (StdE (n - 1)) →L[ℝ] SFT.Orbit.Tgt ι => L u) (fderiv_frame (P := P) (contDiff_phE (P := P) p₀ true) true p t)).trans ?_
      rw [sgn_true, one_smul, one_mul]; rfl
    have h4 : (Φ.side true).S p t = asymS φ P ((t + phX p₀ p / P.k : ℝ) : S¹) := by
      change sgn true • asymS φ P ((sgn true * t + phX p₀ p / P.k : ℝ) : S¹) = _
      rw [sgn_true, one_smul, one_mul]
    rw [aJ, aS, h3, h4, hGt, hGt]; exact h2
  · intro p _
    refine ⟨eC n P, prC_eC, fun j t => ?_, fun t u => ?_⟩
    · rw [hGt]
      refine congrArg (vecE ι) (funext fun i => ?_)
      rw [G_eC hP hφ c hγ hA hE hFr (contDiff_phX p₀)]; rfl
    · have h2 : Φ.W true (p, t) u = _ := wE_apply c hγ hA p₀ true p t u
      rw [hGt, ContinuousLinearEquiv.symm_apply_apply, h2, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine (map_smul _ _ _).trans ?_
      refine congrArg₂ (· • ·) ?_ (prC_eC j)
      rw [sgn_true, one_mul]; rfl
  · intro p _ hv ha
    have hr : 0 < p.1 := pos_of_ne hv.2 ha
    obtain ⟨m, hm⟩ := phase_match (T := P.T) (P.k : ℤ) p₀ hv.1 hr
    set ϑ := glTwist (N.a p) with hϑ
    have hk := P.k_pos.ne'
    have hm' : ∀ t, (P.k : ℝ) * (sgn true * t + phX p₀ p / P.k) = P.k * (sgn false * (ϑ - t) + phY P.k p₀ p / P.k) + m := fun t => by
      have h2 := hm t
      rw [mul_add, mul_add, mul_div_cancel₀ _ hk, mul_div_cancel₀ _ hk, sgn_true, sgn_false, one_mul]
      rw [Int.cast_natCast] at h2
      have e1 : glTwist (coreGl P.T (cenPar p₀ p)) = ϑ := rfl
      rw [e1] at h2
      rw [h2]; ring
    have g1 := fun t => G_congr c hFr (hm' t)
    have g2 : ∀ t, Fr.L (sgn true * t + phX p₀ p / P.k) = Fr.L (sgn false * (ϑ - t) + phY P.k p₀ p / P.k) := fun t => ContinuousLinearMap.ext fun x => by
      obtain ⟨u, rfl⟩ := surjective_G c hι hFr (sgn true * t + phX p₀ p / P.k) x
      rw [Fr.left, g1 t, Fr.left]
    refine ⟨⟨fun _ => rfl, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩, fun t => ?_⟩
    · have h2 := (matching_dataAt c hγ hA (k_ne_zero P) p₀ hv.1 hr).q_eq t
      refine congrArg (Prod.mk (0 : ℝ)) ?_
      change (c.dataAt hγ hA P.k (contDiff_phY P.k p₀)).q (p, sgn false * (ϑ - t)) = (c.dataAt hγ hA P.k (contDiff_phX p₀)).q (p, sgn true * t)
      rw [sgn_true, sgn_false, one_mul, show (-1 : ℝ) * (ϑ - t) = t - ϑ by ring]
      exact h2.symm
    · exact congrArg ((vecE ι : (Option ι → ℝ) →L[ℝ] SFT.Orbit.Tgt ι).comp ·) (g1 t).symm
    · exact congrArg (ContinuousLinearMap.comp · ((vecE ι).symm : SFT.Orbit.Tgt ι →L[ℝ] (Option ι → ℝ))) (g2 t).symm
    · change sgn false • asymS φ P ((sgn false * (ϑ - t) + phY P.k p₀ p / P.k : ℝ) : S¹) = -(sgn true • asymS φ P ((sgn true * t + phX p₀ p / P.k : ℝ) : S¹))
      rw [asymS_congr (φ := φ) (hm' t), sgn_true, sgn_false, one_smul, neg_one_smul]
    · refine ContinuousLinearMap.ext fun u => ?_
      refine (wE_apply c hγ hA p₀ false p (ϑ - t) u).trans (Eq.trans ?_ (wE_apply c hγ hA p₀ true p t u).symm)
      have h2 : ((P.k : ℤ) : ℝ) * (sgn true * t) + phX p₀ p = (((P.k : ℤ) : ℝ) * (sgn false * (ϑ - t)) + phY P.k p₀ p) + m := by
        have h3 := hm t
        rw [sgn_true, sgn_false, one_mul, h3]
        have e1 : glTwist (coreGl P.T (cenPar p₀ p)) = ϑ := rfl
        rw [e1]; ring
      change ∑ j, (∑ i, (c.loops hγ hA P.k).Y j i (((P.k : ℤ) : ℝ) * (sgn false * (ϑ - t)) + phY P.k p₀ p) * Fr.G (sgn false * (ϑ - t) + phY P.k p₀ p / P.k) u i) • eC n P j =
        ∑ j, (∑ i, (c.loops hγ hA P.k).Y j i (((P.k : ℤ) : ℝ) * (sgn true * t) + phX p₀ p) * Fr.G (sgn true * t + phX p₀ p / P.k) u i) • eC n P j
      rw [h2, g1 t]
      simp only [per_int ((c.loops hγ hA P.k).periodic_Y _ _)]

end Neck

/-! ## 5. The local parametrix -/

section Parametrix

variable [T2Space Q] {P : PeriodicOrbit E Q} {γ : S¹ → Q} (c : OrbitChart E γ ι) (hι : Fintype.card ι = finrank ℝ E)
  {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A)

lemma le_abs_of_admissible {d μ : ℝ} (h : IsAdmissibleWeight J P d) (hμ : μ ∈ jSpectrum J P) : d ≤ |μ| := by
  by_contra h1
  have h2 := abs_lt.1 (not_le.1 h1)
  exact (eq_empty_iff_forall_notMem.1 h.2) μ ⟨hμ, h2.1.le, h2.2.le⟩

include hι in
/-- The frames for a chart along any representative of the orbit. -/
theorem exists_neckFrame_rep (hP : IsReebOrbit H P) (hγ : IsEmbeddedLoop E γ) (hr : (⟨γ, hγ⟩ : EmbeddedLoop E Q) ∈ P.reps) (hE : c.Extends J A) (p₀ : Par4)
    (K : Set (ℝ × Par4)) {ρ : ℝ} (h0 : 0 < ρ) (h : ∀ μ ∈ jSpectrum J P, ρ ≤ |μ|) (h1 : ρ ≤ 2 * Real.pi) :
    ∃ Φ : NeckFrame (ℝ × Par4) (SumV (StdE (n - 1))) (SFT.Orbit.Tgt ι) K, Φ.gap = ρ ∧
      IsNeckFrame (c.neck hγ hA (k_ne_zero P) P.T p₀) (c.dataAt hγ hA P.k (contDiff_phX p₀)) (c.dataAt hγ hA P.k (contDiff_phY P.k p₀)) Φ := by
  obtain ⟨φ, e⟩ := lemma_18_13_std (J := J) hP _ hr
  have hφ : φ.IsFor P := ⟨_, hr, e⟩
  change φ.loop = γ at e
  subst e
  exact exists_neckFrame_orbit hP hφ c hι hγ hA hE p₀ K h0 h h1

include hι in
/-- **The uniform local parametrix of the filled operators at a periodic orbit**: `𝓛_v` is the linearization of the filled section at the smooth map `h₀`, `v = (r, p)` runs
through the parameters with `r ≥ 0` for which the filled section is defined, and `v = 0` is the broken trajectory.  The weights are admissible for the orbit and below `2π`. -/
theorem exists_localPar_orbit (hP : IsReebOrbit H P) (hγ : IsEmbeddedLoop E γ) (hr : (⟨γ, hγ⟩ : EmbeddedLoop E Q) ∈ P.reps) (hE : c.Extends J A) (p₀ : Par4)
    {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ) (hδ : ∀ m, IsAdmissibleWeight J P (δ m) ∧ δ m < 2 * Real.pi)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ} (hβ : IsCutoff β)
    {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)) (m : ℕ) :
    ∃ σ₀ : ℝ, 0 ≤ σ₀ ∧ ∀ σ, σ₀ ≤ σ → ∀ (b : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m)
      (b' : (pairSc ℓ δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m), IsCutOp σ b → IsCutOp σ b' →
      Nonempty (LocalPar (fun v : ↥((c.neck hγ hA (k_ne_zero P) P.T p₀).D ∩ (c.neck hγ hA (k_ne_zero P) P.T p₀).C) =>
        linFill (c.neck hγ hA (k_ne_zero P) P.T p₀) (c.dataAt hγ hA P.k (contDiff_phX p₀)) (c.dataAt hγ hA P.k (contDiff_phY P.k p₀)) hℓ δ h0 hmono hβ hh v)
        ⟨0, zero_mem_neck c hγ hA (k_ne_zero P) P.T_pos p₀⟩ m (fun _ => b) fun _ => b') := by
  obtain ⟨ρ, a1, a2, a3, a4⟩ := exists_sup_weight h0 hmono fun m => (hδ m).2
  obtain ⟨Φ, e, hΦ⟩ := exists_neckFrame_rep (J := J) c hι hA hP hγ hr hE p₀ (Metric.closedBall 0 1) a1
    (fun μ hμ => a4 _ fun m => le_abs_of_admissible (hδ m).1 hμ) a2
  exact exists_localPar_linFill hΦ (isCRNeck_orbit hP (γ := ⟨γ, hγ⟩) hr c hA hE p₀) (isCompact_closedBall _ _) (Metric.closedBall_mem_nhds _ one_pos)
    (zero_mem_neck c hγ hA (k_ne_zero P) P.T_pos p₀) (coreGl_zero P.T (p₀ + 0)) hℓ δ h0 hmono (fun m => by rw [e]; exact a3 m) hβ hh m

end Parametrix

/-! ## 6. The orbits of an irrational ellipsoid -/

section Example

open SFT.Ellipsoid

/-- **The orbits `γ₁^k` of an irrational ellipsoid**, with the weights of a weight sequence. -/
theorem exists_localPar_ell {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (w : WeightSequence (ellCJ hb)) (c : OrbitChart R3 (circ b) (Fin 3)) (A : (Fin 3 → ℝ) → SFT.Orbit.Tgt (Fin 3) →L[ℝ] SFT.Orbit.Tgt (Fin 3))
      (hA : ContDiff ℝ ∞ A), c.Extends (ellCJ hb) A ∧ ∀ p₀ : Par4,
        let P := circOrb hb k hk
        let hγ := isEmbeddedLoop_circ hb
        let N := c.neck hγ hA (k_ne_zero P) P.T p₀
        let δ : ℕ → ℝ := fun m => (w.δ m).δ (some ⟨P, isReebOrbit_circle hb k hk⟩)
        let h0 : 0 < δ 0 := (w.δ 0).pos _
        let hmono : StrictMono δ := w.strictMono _
        ∀ {h₀ : (pairSc 3 δ h0.le hmono (Option (Fin 3))) 0} (hh : ∀ m, h₀ ∈ range ((pairSc 3 δ h0.le hmono (Option (Fin 3))).toBase m)) (m : ℕ),
          ∃ (a : (pairSc 3 δ h0.le hmono (Option (Fin 3))) m →L[ℝ] (pairSc 3 δ h0.le hmono (Option (Fin 3))) m)
            (a' : (pairSc 2 δ h0.le hmono (Option (Fin 3))) m →L[ℝ] (pairSc 2 δ h0.le hmono (Option (Fin 3))) m) (σ : ℝ), IsCutOp σ a ∧ IsCutOp σ a' ∧
            Nonempty (LocalPar (fun v : ↥(N.D ∩ N.C) => linFill N (c.dataAt hγ hA P.k (contDiff_phX p₀)) (c.dataAt hγ hA P.k (contDiff_phY P.k p₀)) le_rfl δ h0 hmono
              GWMemoir.Neck.isCutoff_stdCutoff hh v) ⟨0, zero_mem_neck c hγ hA (k_ne_zero P) P.T_pos p₀⟩ m (fun _ => a) fun _ => a') := by
  obtain ⟨w, c, A, hA, hE, -⟩ := exists_isFilledVersion_ell hb hirr k hk
  refine ⟨w, c, A, hA, hE, ?_⟩
  intro p₀ P hγ N δ h0 hmono h₀ hh m
  obtain ⟨σ, -, h⟩ := exists_localPar_orbit (J := ellCJ hb) c (by simp) hA (P := P) (isReebOrbit_circle hb k hk) hγ rfl hE p₀ h0 hmono
    (fun m => ⟨(w.δ m).admissible ⟨P, isReebOrbit_circle hb k hk⟩, (w.δ m).lt _⟩) le_rfl GWMemoir.Neck.isCutoff_stdCutoff hh m
  obtain ⟨a, ha⟩ := exists_cutOp 3 (by omega) (h0 := h0.le) (hmono := hmono) (ι := Fin 3) (m := m) σ
  obtain ⟨a', ha'⟩ := exists_cutOp 2 (by omega) (h0 := h0.le) (hmono := hmono) (ι := Fin 3) (m := m) σ
  exact ⟨a, a', σ, fun _ => ha, fun _ => ha', h σ le_rfl a a' (fun _ => ha) fun _ => ha'⟩

/-- `b = √2`, `k = 2`. -/
example := exists_localPar_ell (Real.one_le_sqrt.2 (by norm_num) : (1 : ℝ) ≤ √2) irrational_sqrt_two 2 one_le_two

end Example

end SFT.Filler
