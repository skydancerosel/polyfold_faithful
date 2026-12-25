import SFT.Building.BundleTransitionLocalRules
import SFT.Building.PunctureTransition

/-!
# The rules for the transported forms at the free punctures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2 and 11.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, the proof of
Proposition 3.39; blueprint for the stable buildings, 14.5.

* **`exists_log_form_at`**: a smooth family of functions `f_w` near `0 ∈ ℂ` is `f_w(z) = z exp(A(w) + U(w, z))` for all those `w` near `w₀` for which `f_w` is holomorphic and `f_w(0) = 0`. The
isomorphisms `Φ_t` are given for the parameters of the points of the chart only.
* `Corr.structure`, `Corr.unique`: corresponding vectors and the complex structures.
* **`isLocalRule_puncture`**: the rule at a free puncture of `S'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

/-! ## 1. The normal form for the holomorphic members of a family -/

/-- **The normal form of the holomorphic members of a smooth family.** -/
theorem exists_log_form_at {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {f : W × ℂ → ℂ} {w₀ : W} (hf : ∀ᶠ y in 𝓝 (w₀, (0 : ℂ)), ContDiffAt ℝ ∞ f y)
    (hd : deriv (fun z => f (w₀, z)) 0 ≠ 0) :
    ∃ (A : W → ℂ) (U : W × ℂ → ℂ), (∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ A w) ∧ (∀ᶠ y in 𝓝 (w₀, (0 : ℂ)), ContDiffAt ℝ ∞ U y) ∧ (∀ w, U (w, 0) = 0) ∧
      ∀ᶠ y : W × ℂ in 𝓝 (w₀, (0 : ℂ)), (∀ z, ‖z‖ ≤ ‖y.2‖ → DifferentiableAt ℂ (fun z => f (y.1, z)) z) → f (y.1, 0) = 0 → f y = y.2 * Complex.exp (A y.1 + U y) := by
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_eventuallyEq hf
  have hfg : f =ᶠ[𝓝 (w₀, 0)] g := hgf.symm
  let q : W × ℂ → ℂ := fun y => ∫ s in (0 : ℝ)..1, fderiv ℝ g (y.1, (s : ℂ) * y.2) ((0 : W), (1 : ℂ))
  have hc : ContDiff ℝ ∞ fun y : (W × ℂ) × ℝ => ((y.1.1, (y.2 : ℂ) * y.1.2) : W × ℂ) :=
    (contDiff_fst.comp contDiff_fst).prodMk ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul (contDiff_snd.comp contDiff_fst))
  have hq : ContDiff ℝ ∞ q := NcAny.contDiff_integral01_infty (f := fun (y : W × ℂ) (s : ℝ) => fderiv ℝ g (y.1, (s : ℂ) * y.2) ((0 : W), (1 : ℂ)))
    (((hg.fderiv_right (m := ∞) le_rfl).comp hc).clm_apply contDiff_const)
  -- a product neighbourhood
  obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff_ball.1 hfg.eventually_nhds
  have mem : ∀ {w : W} {z : ℂ}, w ∈ ball w₀ ε → z ∈ ball (0 : ℂ) ε → (w, z) ∈ ball (w₀, (0 : ℂ)) ε := fun hw hz => by
    rw [← ball_prod_same]; exact ⟨hw, hz⟩
  have cl : ∀ {w : W} {ζ : ℂ}, w ∈ ball w₀ ε → ζ ∈ ball (0 : ℂ) ε → DifferentiableAt ℂ (fun z => f (w, z)) ζ → HasDerivAt (fun z => g (w, z)) (fderiv ℝ g (w, ζ) ((0 : W), (1 : ℂ))) ζ := fun {w ζ} hw hζ e2 => by
    have e1 := hB _ (mem hw hζ)
    have e3 : (fun z => f (w, z)) =ᶠ[𝓝 ζ] fun z => g (w, z) := ((Continuous.prodMk_right w).tendsto ζ).eventually e1
    have e4 : HasDerivAt (fun z => g (w, z)) (deriv (fun z => g (w, z)) ζ) ζ := (e2.congr_of_eventuallyEq e3.symm).hasDerivAt
    have e5 : HasFDerivAt (fun z => g (w, z)) ((fderiv ℝ g (w, ζ)).comp (ContinuousLinearMap.inr ℝ W ℂ)) ζ :=
      ((hg.differentiable (by simp)) (w, ζ)).hasFDerivAt.comp ζ (hasFDerivAt_prodMk_right w ζ)
    have e6 := e5.unique (e4.hasFDerivAt.restrictScalars ℝ)
    have e8 : fderiv ℝ g (w, ζ) ((0 : W), (1 : ℂ)) = deriv (fun z => g (w, z)) ζ := by simpa using congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) e6
    rw [e8]; exact e4
  have key : ∀ {w : W} {z : ℂ}, w ∈ ball w₀ ε → z ∈ ball (0 : ℂ) ε → (∀ ζ, ‖ζ‖ ≤ ‖z‖ → DifferentiableAt ℂ (fun z => f (w, z)) ζ) → f (w, 0) = 0 → f (w, z) = z * q (w, z) := fun {w z} hw hz hol h0 => by
    have hs : ∀ s ∈ uIcc (0 : ℝ) 1, ‖(s : ℂ) * z‖ ≤ ‖z‖ := fun s hs => by
      rw [uIcc_of_le zero_le_one] at hs
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    have h1 : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => g (w, (s : ℂ) * z)) (z * fderiv ℝ g (w, (s : ℂ) * z) ((0 : W), (1 : ℂ))) s :=
      fun s h => by
        have a1 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z s := by simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const z
        have a2 := (cl hw (mem_ball_zero_iff.2 ((hs s h).trans_lt (mem_ball_zero_iff.1 hz))) (hol _ (hs s h))).scomp s a1
        exact a2
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (Continuous.intervalIntegrable (continuous_const.mul
      (((hg.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const)) _ _)
    rw [intervalIntegral.integral_const_mul] at h2
    have e1 := (hB _ (mem hw hz)).self_of_nhds
    have e2 := (hB _ (mem hw (mem_ball_self hε))).self_of_nhds
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul] at h2
    rw [e1, ← sub_zero (g (w, z)), ← h0, e2]
    exact h2.symm
  have q0 : q (w₀, 0) ≠ 0 := by
    have h1 : q (w₀, 0) = fderiv ℝ g (w₀, 0) ((0 : W), (1 : ℂ)) := by simp [q]
    rw [h1, ← (cl (mem_ball_self hε) (mem_ball_self hε) (differentiableAt_of_deriv_ne_zero hd)).deriv]
    have e3 : (fun z => f (w₀, z)) =ᶠ[𝓝 0] fun z => g (w₀, z) :=
      ((Continuous.prodMk_right w₀).tendsto 0).eventually (hB _ (mem (mem_ball_self hε) (mem_ball_self hε)))
    rwa [← e3.deriv_eq]
  let L : W × ℂ → ℂ := fun y => Complex.log (q y / q (w₀, 0)) + Complex.log (q (w₀, 0))
  have hsl : ∀ᶠ y in 𝓝 (w₀, (0 : ℂ)), q y / q (w₀, 0) ∈ Complex.slitPlane :=
    (hq.continuous.div_const _).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by
      beta_reduce; rw [div_self q0]; exact Complex.one_mem_slitPlane))
  have hL : ∀ᶠ y in 𝓝 (w₀, (0 : ℂ)), ContDiffAt ℝ ∞ L y := hsl.mono fun y hy =>
    (((Complex.contDiffAt_log hy).restrict_scalars ℝ).comp y (hq.contDiffAt.div_const _)).add contDiffAt_const
  have hLe : ∀ᶠ y in 𝓝 (w₀, (0 : ℂ)), Complex.exp (L y) = q y := hsl.mono fun y hy => by
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hy), Complex.exp_log q0, div_mul_cancel₀ _ q0]
  have hA : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ (fun w => L (w, 0)) w :=
    (((Continuous.prodMk_left (0 : ℂ)).tendsto w₀).eventually hL).mono fun w hw =>
      ContDiffAt.comp (g := L) (f := fun w => (w, (0 : ℂ))) w hw (contDiffAt_id.prodMk contDiffAt_const)
  refine ⟨fun w => L (w, 0), fun y => L y - L (y.1, 0), hA, ?_, fun w => sub_self _, ?_⟩
  · filter_upwards [hL, (continuous_fst.tendsto (w₀, (0 : ℂ))).eventually hA] with y h1 h2
    exact h1.sub (ContDiffAt.comp (g := fun w => L (w, 0)) (f := Prod.fst) y h2 contDiffAt_fst)
  · filter_upwards [hLe, Metric.ball_mem_nhds _ hε] with y h1 h2 h3 h4
    rw [← ball_prod_same] at h2
    rw [add_sub_cancel, h1]
    exact key h2.1 h2.2 h3 h4

/-- **A map which commutes with the complex structures at a point, in holomorphic charts.** -/
theorem read_holo' {S S' : NodedSurface} {φ : OpenPartialHomeomorph S.S ℂ} {ψ : OpenPartialHomeomorph S'.S ℂ} {c : S.S} {c' : S'.S} (hφ : S.IsHolChart φ c) (hψ : S'.IsHolChart ψ c') {G : S'.S → S.S} {ζ : ℂ} (hζ : ζ ∈ ψ.target)
    (hG : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) G (ψ.symm ζ)) (hs : G (ψ.symm ζ) ∈ φ.source)
    (hJ : ∀ v, tm S' S G (ψ.symm ζ) (S'.j.J (ψ.symm ζ) v) = S.j.J (G (ψ.symm ζ)) (tm S' S G (ψ.symm ζ) v)) :
    DifferentiableAt ℂ (fun z => φ (G (ψ.symm z))) ζ ∧ (Injective (tm S' S G (ψ.symm ζ)) → deriv (fun z => φ (G (ψ.symm z))) ζ ≠ 0) := by
  have hy := ψ.map_target hζ
  have h1 := hψ.hasMFDerivAt_symm hy
  rw [ψ.right_inv hζ] at h1
  have h2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) G (ψ.symm ζ) (tm S' S G (ψ.symm ζ)) := hG.hasMFDerivAt
  have h3 : HasFDerivAt (fun z => φ (G (ψ.symm z))) ((S.dφ φ (G (ψ.symm ζ))).comp ((tm S' S G (ψ.symm ζ)).comp (S'.vec ψ (ψ.symm ζ)))) ζ :=
    ((hφ.hasMFDerivAt hs).comp ζ (h2.comp ζ h1)).hasFDerivAt
  have h4 : ∀ v, S.dφ φ (G (ψ.symm ζ)) (S.j.J (G (ψ.symm ζ)) v) = Complex.I * S.dφ φ (G (ψ.symm ζ)) v := fun v => (hφ.2.2 _ hs).2 v
  have h5 : DifferentiableAt ℂ (fun z => φ (G (ψ.symm z))) ζ := by
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h3.differentiableAt, ?_⟩
    rw [h3.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    have h6 := hψ.J_vec hy 1
    rw [mul_one] at h6
    rw [← h6, hJ, h4, smul_eq_mul]
  refine ⟨h5, fun hi h0 => ?_⟩
  have h7 : fderiv ℝ (fun z => φ (G (ψ.symm z))) ζ 1 = 0 := by rw [h5.fderiv_restrictScalars ℝ]; simpa using h0
  rw [h3.fderiv] at h7
  simp only [ContinuousLinearMap.comp_apply] at h7
  have h8 := congrArg (S.vec φ (G (ψ.symm ζ))) h7
  rw [hφ.vec_dφ hs, map_zero] at h8
  have h9 := congrArg (S'.dφ ψ (ψ.symm ζ)) (hi (h8.trans (map_zero _).symm))
  rw [hψ.dφ_vec hy, map_zero] at h9
  exact one_ne_zero h9

/-! ## 2. Corresponding vectors -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable {X X' : ChartData δ}

section Vectors

variable {x : X.Sp 0} {x' : X'.Sp 0} {hx : x ∈ X.O} {hx' : x' ∈ X'.O} {Ψ : Building.Iso (glued x hx) (glued x' hx')} {y : X.Srf.S} {y' : X'.Srf.S} {v w v' w' : E2}

theorem Corr.unique (h : Corr Ψ y y' v v') (h' : Corr Ψ y y' w v') (hy : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1)) : v = w :=
  (MultiDisks.D_bijective (X.𝓕.agrees_parO x) hy).1 (Ψ.φ.D_injective _ (h.vec.trans h'.vec.symm))

/-- **The complex structures correspond.** -/
theorem Corr.structure (D : X.FormData) (D' : X'.FormData) (h : Corr Ψ y y' v v') (hy : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1)) (hy' : y' ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar x'.1)) :
    Corr Ψ y y' ((X.strJ x.2).J y v) ((X'.strJ x'.2).J y' v') where
  point := h.point
  vec := by
    have n1 := neckGluing_building X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO x) (mem_hatDom hx) (D.good x hx).free (isBuilding hx)
    have n2 := neckGluing_building X'.𝓕.𝔅 X'.L X'.hB (X'.𝓕.agrees_parO x') (mem_hatDom hx') (D'.good x' hx').free (isBuilding hx')
    rw [← below_eq_dom X.𝓕.𝔅 X.hB (mem_hatDom hx)] at hy
    rw [← below_eq_dom X'.𝓕.𝔅 X'.hB (mem_hatDom hx')] at hy'
    have a1 := n1.cover.holo y hy v
    have a2 := n2.cover.holo y' hy' v'
    have a3 := congrArg (fun L : E2 →L[ℝ] E2 => L (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar x.1) (X.𝓕.agrees_parO x) y v)) (Ψ.φ.holo (pr x y))
    rw [← withK_str hx, ← withK_str hx']
    refine (congrArg (Ψ.φ.D (pr x y)) a1).trans (a3.trans (Eq.trans ?_ a2.symm))
    have a4 := h.vec
    have a5 := h.point
    refine (congrArg (fun u => (glued x' hx').dom.j.J (Ψ.φ.φ (pr x y)) u) a4).trans ?_
    rw [a5]; rfl

end Vectors

/-! ## 3. The disc at a free puncture -/

theorem mem_mid_free {z₀ : X.Srf.S} (hz : z₀ ∈ X.Wt.pts) (hn : z₀ ∉ X.Srf.nodalPts) {x : X.Sp 0} (hx : x ∈ X.O) {z : ℂ} (h : ‖z‖ ≤ 1) : (X.𝓕.𝔅.chart z₀).symm z ∈ X.Nk.mid (hatPar x.1) := fun i hi b hb =>
  Set.disjoint_left.1 (X.𝓕.𝔅.disjoint_disc ((mem_pts_iff X.hB).1 hz) (Or.inr (nodePt_nodal X.hB (i, b))) fun e => hn (e ▸ nodePt_nodal X.hB (i, b))) ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩
    (image_mono (closedBall_subset_closedBall (Necks.exp_le_one (Necks.NeckGluing.mid_pos (hatPar_mem (mem_hatDom hx)) i hi))) hb)

/-- On the disc at a free puncture `j(v) = j`. -/
theorem strJ_free {z₀ : X.Srf.S} (hz : z₀ ∈ X.Wt.pts) (hn : z₀ ∉ X.Srf.nodalPts) {x : X.Sp 0} (hx : x ∈ X.O) {z : ℂ} (h : ‖z‖ ≤ 1) :
    (X.strJ x.2).J ((X.𝓕.𝔅.chart z₀).symm z) = X.Srf.j.J ((X.𝓕.𝔅.chart z₀).symm z) := by
  have hf : z₀ ∈ X.B.neg ∪ X.B.pos := (free_or_nodal ((mem_pts_iff X.hB).1 hz)).resolve_right fun h => hn (mem_nodalPts_sigma.2 h)
  exact X.𝓕.free_agrees z₀ hf _ _ ⟨z, mem_closedBall_zero_iff.2 h, by rw [chart_free hf]; rfl⟩ _ (mem_V hx _)

/-- The disc at a free puncture lies in the part of `S` which is used for the glued surface. -/
theorem chart_symm_zero (z₀ : X.Srf.S) : (X.𝓕.𝔅.chart z₀).symm 0 = z₀ := by
  have h := chart_hol (𝔅 := X.𝓕.𝔅) z₀
  rw [← h.2.1, (X.𝓕.𝔅.chart z₀).left_inv h.1]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v)
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {T : Type*} [TopologicalSpace T] {θ : T → P} {p : T → X.Sp 0} {p' : T → X'.Sp 0}
  {t₀ : T} {hp : ∀ t, p t ∈ X.O} {hp' : ∀ t, p' t ∈ X'.O} {Φ : ∀ t, Building.Iso (glued (p t) (hp t)) (glued (p' t) (hp' t))}
  {h0 : 0 ≤ (δ.δ 0).δ none} {hmono : StrictMono fun m => (δ.δ m).δ none}

/-- **The normal form at a free puncture `z₀'` of `S'`**: there are a free puncture `z₀` of `S` and functions `A`, `U` such that `Φ_t⁻¹` is `z ↦ z exp(A(θ(t)) + U(θ(t), z))` in the coordinates of the discs. -/
theorem exists_punctureRel (D : X.FormData) (D' : X'.FormData) (hθ : ContinuousAt θ t₀) (hΦ : SmoothFamilyAt θ p p' (isoRel Φ) t₀) {z₀' : X'.Srf.S} (hz : z₀' ∈ X'.Wt.pts) (hn : z₀' ∉ X'.Srf.nodalPts) :
    ∃ (z₀ : X.Srf.S) (A : P → ℂ) (U : P × ℂ → ℂ), z₀ ∈ X.Wt.pts ∧ z₀ ∉ X.Srf.nodalPts ∧ isoRel Φ t₀ z₀ z₀' ∧ (∀ᶠ w in 𝓝 (θ t₀), ContDiffAt ℝ ∞ A w) ∧ (∀ᶠ y in 𝓝 (θ t₀, (0 : ℂ)), ContDiffAt ℝ ∞ U y) ∧
      (∀ w, U (w, 0) = 0) ∧ ∃ ρ > 0, ∀ᶠ t in 𝓝 t₀, ∀ z : ℂ, ‖z‖ < ρ → isoRel Φ t ((X.𝓕.𝔅.chart z₀).symm (z * Complex.exp (A (θ t) + U (θ t, z)))) ((X'.𝓕.𝔅.chart z₀').symm z) := by
  have hψ := X'.𝓕.𝔅.isDisk X'.hB hz
  set ψ := X'.𝓕.𝔅.chart z₀' with hψ'
  have hψ0 : ψ.symm 0 = z₀' := chart_symm_zero z₀'
  have hd' : ∀ t, ∀ z : ℂ, ‖z‖ ≤ 1 → ψ.symm z ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (p' t).1) := fun t z h => mid_subset_dom (hp' t) (mem_mid_free hz hn (hp' t) h)
  have hd0 : z₀' ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (p' t₀).1) := hψ0 ▸ hd' t₀ 0 (by simp)
  -- the smooth representatives
  obtain ⟨G, z₀, g1, hz₀, hnz, g2⟩ : ∃ (G : P × X'.Srf.S → X.Srf.S) (z₀ : X.Srf.S), (∀ᶠ q in 𝓝 (θ t₀, z₀'), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ G q) ∧ G (θ t₀, z₀') = z₀ ∧ z₀ ∉ X.Srf.nodalPts ∧
      ∀ᶠ z in 𝓝 (t₀, z₀'), G (θ z.1, z.2) ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (p z.1).1) ∧ isoRel Φ z.1 (G (θ z.1, z.2)) z.2 := by
    have h' := exists_pieceLift (hp := hp) (hp' := hp') (Φ := Φ) hΦ
    obtain ⟨e, h1⟩ := h'
    obtain ⟨c', y₀⟩ := z₀'
    obtain ⟨c, rfl⟩ := e.surjective c'
    obtain ⟨F, f1, f2, f3⟩ := h1 c y₀ hd0 hn
    obtain ⟨G, a1, a2⟩ := exists_pieceComp (A := ℝ) (a₀ := 0) (ρ := fun q : ℝ × X.Srf.S => q.2) f1 (Eventually.of_forall fun _ => contMDiffAt_snd)
    refine ⟨fun q => G ((q.1, 0), q.2), inPiece X.Y c (F (θ t₀, y₀)), ?_, a2 _ _ _, f2, (eventually_piece (Y := X'.Y)).2 ?_⟩
    · have t1 : Tendsto (fun q : P × X'.Srf.S => (((q.1, (0 : ℝ)), q.2) : (P × ℝ) × X'.Srf.S)) (𝓝 (θ t₀, inPiece X'.Y (e c) y₀)) (𝓝 ((θ t₀, 0), inPiece X'.Y (e c) y₀)) :=
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).tendsto (θ t₀, inPiece X'.Y (e c) y₀)
      filter_upwards [t1.eventually a1] with q hq
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, P × ℝ).prod 𝓘(ℝ, E2)) (g := G) (f := fun q : P × X'.Srf.S => (((q.1, (0 : ℝ)), q.2) : (P × ℝ) × X'.Srf.S)) q hq
        (((contDiff_id.prodMk contDiff_const).contMDiff.comp contMDiff_fst).contMDiffAt.prodMk contMDiffAt_snd)
    · filter_upwards [f3] with z hz
      rw [a2]; exact hz
  have hz₀p : z₀ ∈ X.Wt.pts := (pts_iff D D' (Φ t₀) (hz₀ ▸ g2.self_of_nhds.1) hd0 (hz₀ ▸ g2.self_of_nhds.2)).2 hz
  have hφ := X.𝓕.𝔅.isDisk X.hB hz₀p
  set φ := X.𝓕.𝔅.chart z₀ with hφ'
  have t1 : Tendsto (fun z : T × X'.Srf.S => z.1) (𝓝 (t₀, z₀')) (𝓝 t₀) := continuousAt_fst
  have t1' : Tendsto (fun z : T × ℂ => z.1) (𝓝 (t₀, 0)) (𝓝 t₀) := continuousAt_fst
  have tG : Tendsto (fun z : T × X'.Srf.S => G (θ z.1, z.2)) (𝓝 (t₀, z₀')) (𝓝 z₀) := by
    have h1 : Tendsto (fun z : T × X'.Srf.S => (θ z.1, z.2)) (𝓝 (t₀, z₀')) (𝓝 (θ t₀, z₀')) := (hθ.tendsto.comp t1).prodMk_nhds continuousAt_snd
    have := g1.self_of_nhds.continuousAt.tendsto.comp h1
    rwa [hz₀] at this
  have uφ : ∀ᶠ y in 𝓝 z₀, y ∈ φ.source ∧ ‖φ y‖ < 1 := by
    have h1 := (φ.continuousAt hφ.hol.1).norm
    exact Filter.Eventually.and (φ.open_source.mem_nhds hφ.hol.1) (h1.eventually (gt_mem_nhds (by change ‖φ z₀‖ < 1; rw [hφ.hol.2.1, norm_zero]; exact one_pos)))
  have uψ : ∀ᶠ y in 𝓝 z₀', y ∈ ψ.source ∧ ‖ψ y‖ < 1 := by
    have h1 := (ψ.continuousAt hψ.hol.1).norm
    exact Filter.Eventually.and (ψ.open_source.mem_nhds hψ.hol.1) (h1.eventually (gt_mem_nhds (by change ‖ψ z₀'‖ < 1; rw [hψ.hol.2.1, norm_zero]; exact one_pos)))
  -- the derivatives commute with the complex structures
  have key : ∀ᶠ z in 𝓝 (t₀, z₀'), MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => G (θ z.1, y)) z.2 ∧ Injective (tm X'.Srf X.Srf (fun y => G (θ z.1, y)) z.2) ∧
      ∀ v, tm X'.Srf X.Srf (fun y => G (θ z.1, y)) z.2 (X'.Srf.j.J z.2 v) = X.Srf.j.J (G (θ z.1, z.2)) (tm X'.Srf X.Srf (fun y => G (θ z.1, y)) z.2 v) := by
    have h1 : Tendsto (fun z : T × X'.Srf.S => (θ z.1, z.2)) (𝓝 (t₀, z₀')) (𝓝 (θ t₀, z₀')) := (hθ.tendsto.comp t1).prodMk_nhds continuousAt_snd
    filter_upwards [h1.eventually g1, g2.eventually_nhds, tG.eventually uφ, continuousAt_snd.eventually uψ] with z z1 z2 z3 z4
    have a1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => G (θ z.1, y)) z.2 :=
      (ContMDiffAt.comp (I' := 𝓘(ℝ, P).prod 𝓘(ℝ, E2)) (g := G) (f := fun y : X'.Srf.S => (θ z.1, y)) z.2 z1 (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have a2 : Tendsto (fun y : X'.Srf.S => (z.1, y)) (𝓝 z.2) (𝓝 z) := tendsto_const_nhds.prodMk_nhds tendsto_id
    have e4 : ψ.symm (ψ z.2) = z.2 := ψ.left_inv z4.1
    have e3 : φ.symm (φ (G (θ z.1, z.2))) = G (θ z.1, z.2) := φ.left_inv z3.1
    have b1 : z.2 ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (p' z.1).1) := e4 ▸ hd' z.1 _ z4.2.le
    have b2 := z2.self_of_nhds.1
    have c1 := Corr.of_lift (Φ := Φ z.1) a1 b2 b1 ((a2.eventually z2).mono fun y hy => hy.2)
    have j1 : (X.strJ (p z.1).2).J (G (θ z.1, z.2)) = X.Srf.j.J (G (θ z.1, z.2)) := by have := strJ_free hz₀p hnz (hp z.1) z3.2.le; rwa [← hφ', e3] at this
    have j2 : (X'.strJ (p' z.1).2).J z.2 = X'.Srf.j.J z.2 := by have := strJ_free hz hn (hp' z.1) z4.2.le; rwa [← hψ', e4] at this
    refine ⟨a1, fun v w hvw => ?_, fun v => ?_⟩
    · have k1 := (c1 v).vec
      have k2 := (c1 w).vec
      rw [show mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => G (θ z.1, y)) z.2 v = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => G (θ z.1, y)) z.2 w from hvw, k2] at k1
      exact ((MultiDisks.D_bijective (X'.𝓕.agrees_parO (p' z.1)) b1).1 k1).symm
    · have k1 := (c1 v).structure D D' b2 b1
      rw [j1, j2] at k1
      exact (c1 _).unique k1 b2
  -- the family in the coordinates
  have tψ : Tendsto ψ.symm (𝓝 0) (𝓝 z₀') := by
    have := ψ.continuousAt_symm (ψ.map_source hψ.hol.1)
    rwa [ContinuousAt, ψ.left_inv hψ.hol.1, hψ.hol.2.1] at this
  have ht0 : (0 : ℂ) ∈ ψ.target := hψ.target (by simp)
  let f : P × ℂ → ℂ := fun q => φ (G (q.1, ψ.symm q.2))
  have hf : ∀ᶠ q in 𝓝 (θ t₀, (0 : ℂ)), ContDiffAt ℝ ∞ f q := by
    have h1 : Tendsto (fun q : P × ℂ => (q.1, ψ.symm q.2)) (𝓝 (θ t₀, 0)) (𝓝 (θ t₀, z₀')) := continuousAt_fst.prodMk_nhds (tψ.comp continuousAt_snd)
    have h2 := g1.self_of_nhds.continuousAt.tendsto.comp h1
    rw [hz₀] at h2
    filter_upwards [h1.eventually g1, h2.eventually (φ.open_source.mem_nhds hφ.hol.1), continuousAt_snd.eventually (ψ.open_target.mem_nhds ht0)] with q q1 q2 q3
    have s1 : ContMDiffAt 𝓘(ℝ, P × ℂ) (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) ∞ (fun q : P × ℂ => (q.1, ψ.symm q.2)) q :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk ((hψ.hol.smooth_symm _ q3).comp q contDiff_snd.contMDiff.contMDiffAt)
    exact contMDiffAt_iff_contDiffAt.1 ((hφ.hol.smooth _ q2).comp q (ContMDiffAt.comp (g := G) (f := fun q : P × ℂ => (q.1, ψ.symm q.2)) q q1 s1))
  have tz : Tendsto (fun z : T × ℂ => (z.1, ψ.symm z.2)) (𝓝 (t₀, 0)) (𝓝 (t₀, z₀')) := continuousAt_fst.prodMk_nhds (tψ.comp continuousAt_snd)
  have hol : ∀ᶠ z : T × ℂ in 𝓝 (t₀, 0), DifferentiableAt ℂ (fun ζ => f (θ z.1, ζ)) z.2 ∧ deriv (fun ζ => f (θ z.1, ζ)) z.2 ≠ 0 := by
    filter_upwards [tz.eventually key, (tG.comp tz).eventually uφ, continuousAt_snd.eventually (ψ.open_target.mem_nhds ht0)] with z z1 z2 z3
    have h1 := read_holo' hφ.hol hψ.hol (G := fun y => G (θ z.1, y)) z3 z1.1 z2.1 z1.2.2
    exact ⟨h1.1, h1.2 z1.2.1⟩
  obtain ⟨A, U, u1, u2, u3, u4⟩ := exists_log_form_at hf hol.self_of_nhds.2
  have hfix : ∀ᶠ t in 𝓝 t₀, f (θ t, 0) = 0 := by
    have h1 : Tendsto (fun t => (t, z₀')) (𝓝 t₀) (𝓝 (t₀, z₀')) := tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [h1.eventually g2, (tG.comp h1).eventually uφ] with t t1 t2
    have h2 : z₀' ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (p' t).1) := hψ0 ▸ hd' t 0 (by simp)
    have h3 := hφ.sep _ ((pts_iff D D' (Φ t) t1.1 h2 t1.2).2 hz) t2.1 t2.2.le
    change φ (G (θ t, ψ.symm 0)) = 0
    rw [hψ0, h3, hφ.hol.2.1]
  have tθ : Tendsto (fun z : T × ℂ => (θ z.1, z.2)) (𝓝 (t₀, 0)) (𝓝 (θ t₀, 0)) := (hθ.tendsto.comp t1').prodMk_nhds continuousAt_snd
  have hall := (hol.and (tθ.eventually u4)).and ((tz.eventually g2).and ((tG.comp tz).eventually uφ))
  obtain ⟨V, hV, V', hV', hVV⟩ := mem_nhds_prod_iff.1 hall
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1 hV'
  refine ⟨z₀, A, U, hz₀p, hnz, hz₀ ▸ g2.self_of_nhds.2, u1, u2, u3, ρ, hρ, ?_⟩
  filter_upwards [hV, hfix] with t ht ht0 z hzρ
  have m : ∀ ζ : ℂ, ‖ζ‖ < ρ → (t, ζ) ∈ V ×ˢ V' := fun ζ h => ⟨ht, hρV (mem_ball_zero_iff.2 h)⟩
  obtain ⟨⟨-, m2⟩, m3, m4⟩ := hVV (m z hzρ)
  have h1 : f (θ t, z) = z * Complex.exp (A (θ t) + U (θ t, z)) := m2 (fun ζ hζ => (hVV (m ζ (hζ.trans_lt hzρ))).1.1.1) ht0
  rw [← h1]
  have h2 : φ.symm (f (θ t, z)) = G (θ t, ψ.symm z) := φ.left_inv m4.1
  rw [h2]
  exact m3.2

/-- **The rule at a free puncture of `S'`.** -/
theorem isLocalRule_puncture (D : X.FormData) (D' : X'.FormData) (hθ : ContinuousAt (pars θ p p') t₀) (hΦ : SmoothFamilyAt θ p p' (isoRel Φ) t₀) {z₀' : X'.Srf.S} (hz : z₀' ∈ X'.Wt.pts) (hn : z₀' ∉ X'.Srf.nodalPts) :
    IsLocalRule hJ (fun m => (δ.δ m).δ none) h0 hmono X.Wt X'.Wt (pars θ p p') (midSet p') (fun t => TransRel J₀ (Φ t)) t₀ z₀' := by
  have c1 : ContinuousAt θ t₀ := (continuous_fst.comp continuous_fst).continuousAt.comp hθ
  obtain ⟨z₀, A, U, h1, h2, h3, h4, h5, h6, ρ, h7, h8⟩ := exists_punctureRel D D' c1 hΦ hz hn
  have hψ := X'.𝓕.𝔅.isDisk X'.hB hz
  have hφ := X.𝓕.𝔅.isDisk X.hB h1
  have d1 : z₀ ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (p t₀).1) := by have := mid_subset_dom (hp t₀) (mem_mid_free h1 h2 (hp t₀) (z := 0) (by simp)); rwa [chart_symm_zero] at this
  have d2 : z₀' ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (p' t₀).1) := by have := mid_subset_dom (hp' t₀) (mem_mid_free hz hn (hp' t₀) (z := 0) (by simp)); rwa [chart_symm_zero] at this
  have hw := fun m => weight_eq D D' (Φ t₀) d1 d2 h3 h1 m
  have t1 : Tendsto (fun w : Pars P X X' => w.1.1) (𝓝 (pars θ p p' t₀)) (𝓝 (θ t₀)) := (continuous_fst.comp continuous_fst).continuousAt
  have t2 : Tendsto (fun z : Pars P X X' × (ℂ × ℂ) => (z.1.1.1, z.2.1)) (𝓝 (pars θ p p' t₀, 0)) (𝓝 (θ t₀, 0)) :=
    ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk (continuous_fst.comp continuous_snd)).tendsto (pars θ p p' t₀, (0 : ℂ × ℂ))
  have hρ' : 0 < min ρ (1 / 2) := lt_min h7 (by norm_num)
  refine isLocalRule_end hJ (β := X.β) X.hβ hφ hφ hψ h1 h1 hz (fun m => (hw m).le) (fun m => (hw m).le) hθ (A := fun w => A w.1.1) (Bf := fun _ => 0) (a := fun _ => 0) (a' := fun _ => 0)
    (U := fun z => U (z.1.1.1, z.2.1)) ?_ continuousAt_const ?_ (fun w => h6 _) contDiff_const contDiff_const rfl rfl (Eventually.of_forall fun t => by simp) (fun t η η' h => ⟨h.anti', h.zero' _ hz⟩)
    (Eventually.of_forall fun t h => absurd rfl h) (T₂ := -Real.log (min ρ (1 / 2))) ?_
  · filter_upwards [t1.eventually h4] with w hw using ContDiffAt.comp (g := A) (f := fun w : Pars P X X' => w.1.1) w hw (contDiffAt_fst.comp w contDiffAt_fst)
  · filter_upwards [t2.eventually h5] with z hz
    exact ContDiffAt.comp (g := U) (f := fun z : Pars P X X' × (ℂ × ℂ) => (z.1.1.1, z.2.1)) z hz ((contDiffAt_fst.comp z (contDiffAt_fst.comp z contDiffAt_fst)).prodMk (contDiffAt_fst.comp z contDiffAt_snd))
  · filter_upwards [h8] with t ht η η' hK σ r hσ hr hσr hrM hσf
    have hρ1 : min ρ (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hr0 : 0 ≤ r.1 := le_trans (by linarith [Real.log_neg hρ' hρ1]) hr
    have hz' : ∀ u : ℝ × ℝ, 0 ≤ u.1 → ‖expPolar u‖ ≤ 1 := fun u hu => by rw [GWMemoir.norm_expPolar]; exact Necks.exp_le_one hu
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    refine hK.val_polar hφ hψ hσ hr0 (by linarith) (fun v => ?_) (fun v => ?_) (mem_mid_free h1 h2 (hp t) (hz' _ (by linarith))) hrM ?_
    · exact shiftJ_eq_id (strJ_free h1 h2 (hp t) (hz' _ (by linarith))) v
    · exact shiftJ_eq_id (strJ_free hz hn (hp' t) (hz' _ hr0)) v
    · filter_upwards [hσf, continuous_expPolar.norm.continuousAt.eventually (gt_mem_nhds ((norm_expPolar_lt hρ' hρ1 hr).trans_le (min_le_left _ _)))] with u u1 u2
      have h9 := ht (expPolar u) u2
      have h10 : expPolar (σ u) = expPolar u * Complex.exp (A (θ t) + U (θ t, expPolar u)) := u1
      rw [← h10] at h9
      exact h9

end ChartData

end SFT
