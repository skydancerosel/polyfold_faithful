import SFT.Building.CoreCorrection

/-!
# Smooth coefficients which are given in one holomorphic coordinate

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

* **`isSmoothCoef_of_local`**: let `φ` be a holomorphic coordinate, and `ζ` a cut-off function with support in the domain of `φ`, off `φ = 0` and off the points of `W`. If `G₀(p, z, f, D')` is smooth, then the form of type `(0,1)` with the value `ζ P G₀(p, φ(y), f, D ∘ Tφ⁻¹)` on `∂_s` is a smooth coefficient. `antiForm_coef`: it is of type `(0,1)`.
* `norm_tendsto_of_strongAt`: strong continuity is continuity in the norm on a space of finite dimension.
* **`CoreLocalAt.comp_fin`**: the substitution `(c', x') = r_b(c, x)` in the estimate near a point, where `c'` is in a space of finite dimension; here `c'` may depend on `x`.
* **`CoreLocalAt.of_chart`**: the estimate near a point for a map with the value `G₀((θ(b), c), φ(z), x(z), Dx(z))` on `∂_s`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold SFT.Fredholm

noncomputable section

namespace SFT

open EndSystem NodedSurface

/-! ## 1. Coefficients in one coordinate -/

namespace EndSystem

variable {X : NodedSurface} {W : EndSystem X} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **A coefficient which is given in one holomorphic coordinate.** -/
theorem isSmoothCoef_of_local (B : W.EndBundle G) {φ : OpenPartialHomeomorph X.S ℂ} {c : X.S} (hφ : X.IsHolChart φ c) {ζ : X.S → ℝ} (hζ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ζ) {V : Set ℂ} (hV : IsOpen V)
    (hs : ∀ y ∈ tsupport ζ, y ∈ φ.source ∧ φ y ≠ 0 ∧ y ∉ W.pts ∧ φ y ∈ V) {O : Set P} (hO : IsOpen O) {R : Set F} (hR : IsOpen R) {G₀ : P × ℂ × F × (ℂ →L[ℝ] F) → G} (hG : ContDiffOn ℝ ∞ G₀ (O ×ˢ V ×ˢ R ×ˢ univ)) :
    IsSmoothCoef W O R fun p y f D => ζ y • B.antiForm φ y (G₀ (p, φ y, f, D ∘L (X.vec φ y : ℂ →L[ℝ] E2))) := by
  intro a q hq
  obtain ⟨h1, h2, h3, -⟩ := hq
  set ψ := W.cov.ch a with hψ'
  have hψ : X.IsHolChart ψ (W.cov.ctr a) := W.cov.isHol a
  refine ContDiffAt.contDiffWithinAt ?_
  have hz : ContinuousAt ψ.symm q.2.1 := ψ.continuousAt_symm h2
  have t : Tendsto (fun q : P × ℂ × F × (ℂ →L[ℝ] F) => ψ.symm q.2.1) (𝓝 q) (𝓝 (ψ.symm q.2.1)) := hz.tendsto.comp (continuous_snd.fst.tendsto q)
  by_cases hy : ψ.symm q.2.1 ∈ tsupport ζ
  · obtain ⟨a1, a2, a3, a4⟩ := hs _ hy
    have b1 : ψ.symm q.2.1 ∈ ψ.source := ψ.map_target h2
    -- smooth functions on the surface, read in the coordinate
    have rd : ∀ {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {g : X.S → V'}, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V') ∞ g (ψ.symm q.2.1) →
        ContDiffAt ℝ ∞ (fun q : P × ℂ × F × (ℂ →L[ℝ] F) => g (ψ.symm q.2.1)) q := fun {V'} _ _ {g} hg =>
      ContDiffAt.comp (g := fun z : ℂ => g (ψ.symm z)) (f := fun q : P × ℂ × F × (ℂ →L[ℝ] F) => q.2.1) q (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := g) q.2.1 hg (hψ.smooth_symm _ h2))) contDiffAt_snd.fst
    have c1 := rd hζ.contMDiffAt
    have c2 := rd (hφ.smooth _ a1)
    have c3 := rd (B.P_coeff.smooth _ a3)
    have c4 := rd (B.K_coeff.smooth _ a3)
    have c5 := rd (hφ.smooth_factor hψ a1 b1 (EndBundle.smooth_ds hψ b1).self_of_nhds)
    have c6 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ (fun y => (X.dφ ψ y).comp (X.vec φ y)) (ψ.symm q.2.1) := by
      have k1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ (fun z => fderiv ℝ (fun w => ψ (φ.symm w)) (φ z)) (ψ.symm q.2.1) :=
        ((hψ.contDiffAt_change hφ b1 a1).fderiv_right (m := ∞) (by simp)).contMDiffAt.comp _ (hφ.smooth _ a1)
      refine k1.congr_of_eventuallyEq ?_
      filter_upwards [φ.open_source.mem_nhds a1, ψ.open_source.mem_nhds b1] with z hz hz'
      rw [(hψ.dφ_vec_change hφ hz' hz).fderiv]
    have c7 := rd c6
    have d1 : ContDiffAt ℝ ∞ (fun q : P × ℂ × F × (ℂ →L[ℝ] F) => (q.1, φ (ψ.symm q.2.1), q.2.2.1, q.2.2.2 ∘L ((X.dφ ψ (ψ.symm q.2.1)).comp (X.vec φ (ψ.symm q.2.1))))) q :=
      contDiffAt_fst.prodMk (c2.prodMk (contDiffAt_snd.snd.fst.prodMk (contDiffAt_snd.snd.snd.clm_comp c7)))
    have d2 : ContDiffAt ℝ ∞ (fun q : P × ℂ × F × (ℂ →L[ℝ] F) => G₀ (q.1, φ (ψ.symm q.2.1), q.2.2.1, q.2.2.2 ∘L ((X.dφ ψ (ψ.symm q.2.1)).comp (X.vec φ (ψ.symm q.2.1))))) q :=
      ContDiffAt.comp (g := G₀) q (hG.contDiffAt ((hO.prod (hV.prod (hR.prod isOpen_univ))).mem_nhds ⟨h1, a4, h3, mem_univ _⟩)) d1
    have d3 : ContDiffAt ℝ ∞ (fun q : P × ℂ × F × (ℂ →L[ℝ] F) => (-2 * Real.pi * φ (ψ.symm q.2.1) : ℂ)⁻¹ * X.dφ φ (ψ.symm q.2.1) (X.ds ψ (ψ.symm q.2.1))) q :=
      ((contDiffAt_const.mul c2).inv (mul_ne_zero (by simp [Real.pi_ne_zero]) a2)).mul c5
    exact c1.smul (((Complex.reCLM.contDiff.contDiffAt.comp q d3).smul (c3.clm_apply d2)).sub ((Complex.imCLM.contDiff.contDiffAt.comp q d3).smul (c4.clm_apply d2)))
  · have e : ∀ᶠ q' : P × ℂ × F × (ℂ →L[ℝ] F) in 𝓝 q, ζ (ψ.symm q'.2.1) = 0 := by
      filter_upwards [t.eventually ((isClosed_tsupport ζ).isOpen_compl.mem_nhds hy)] with q' hq' using image_eq_zero_of_notMem_tsupport hq'
    refine (contDiffAt_const (c := (0 : G))).congr_of_eventuallyEq ?_
    filter_upwards [e] with q' hq'
    simp only [hq', zero_smul]; rfl

/-- The coefficient is of type `(0,1)`. -/
theorem antiForm_coef (B : W.EndBundle G) {φ : OpenPartialHomeomorph X.S ℂ} {c : X.S} (hφ : X.IsHolChart φ c) {ζ : X.S → ℝ} (hs : ∀ y ∈ tsupport ζ, y ∈ φ.source) {y : X.S} (hy : y ∉ W.pts) (u : G) (v : E2) :
    (ζ y • B.antiForm φ y u) (X.j.J y v) = -B.K y ((ζ y • B.antiForm φ y u) v) := by
  by_cases h : y ∈ tsupport ζ
  · rw [_root_.smul_apply, B.antiForm_anti hy hφ (hs y h), _root_.smul_apply, map_smul, smul_neg]
  · simp [image_eq_zero_of_notMem_tsupport h]

end EndSystem

/-! ## 2. Substitution with parameters in a space of finite dimension -/

/-- **On a space of finite dimension strong continuity is continuity in the norm.** -/
theorem norm_tendsto_of_strongAt {G C V : Type*} [TopologicalSpace G] [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup V] [NormedSpace ℝ V] {K : G → C →L[ℝ] V} {b₀ : G} (h : StrongAt K b₀) :
    Tendsto (fun b => ‖K b - K b₀‖) (𝓝 b₀) (𝓝 0) := by
  have h1 : ContinuousAt K b₀ := by
    refine (continuousAt_clm_apply (𝕜 := ℝ)).2 fun z => ?_
    exact ContinuousAt.comp (f := fun b => (b, z)) (g := fun x : G × C => K x.1 x.2) (h z) (by fun_prop)
  have h2 := (h1.sub continuousAt_const).norm (f := fun b => K b - K b₀)
  simpa [ContinuousAt] using h2

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}
  {G C E : Type*} [TopologicalSpace G] [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup E] [NormedSpace ℝ E] {b₀ : G} {y : X.S}

/-- **Substitution, for parameters `c'` in a space of finite dimension**: `c'` may depend on `x`. -/
theorem CoreLocalAt.comp_fin {C' E' : Type*} [NormedAddCommGroup C'] [NormedSpace ℝ C'] [FiniteDimensional ℝ C'] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f' : G → C' × E' → (B.sp ℓ hℓ) m} (h : CoreLocalAt B hℓ m b₀ f' y)
    {r : G → C × E → C' × E'} {R : C × E →L[ℝ] C' × E'} (hr : Contracts r (fun _ => R) b₀) (h0 : Tendsto (fun b => r b 0) (𝓝 b₀) (𝓝 0))
    {f : G → C × E → (B.sp ℓ hℓ) m} {U : Set X.S} (hU : IsOpen U) (hy : y ∈ U) (e : ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : C × E, ‖x‖ < ε → ∀ z ∈ U, B.ev hℓ m z (f b x) = B.ev hℓ m z (f' b (r b x))) : CoreLocalAt B hℓ m b₀ f y := by
  obtain ⟨U', hU', hy', N, K, A, hK, hN, ε', hε', he'⟩ := h
  obtain ⟨ε, hε, he⟩ := e
  let A' : C' × E' →L[ℝ] (B.sp ℓ hℓ) m := (K b₀).coprod A
  -- the family of the estimate of `N` may be taken constant
  have hN' : Contracts N (fun _ => A') b₀ := fun η hη => by
    obtain ⟨ρ, hρ, h1⟩ := hN (η / 2) (half_pos hη)
    refine ⟨ρ, hρ, ?_⟩
    filter_upwards [h1, (norm_tendsto_of_strongAt hK).eventually (gt_mem_nhds (half_pos hη))] with b b1 b2 k k' hk hk'
    have c1 : N b k - N b k' - A' (k - k') = (N b k - N b k' - (K b).coprod A (k - k')) + (K b - K b₀) (k - k').1 := by
      simp only [A', ContinuousLinearMap.coprod_apply, _root_.sub_apply]; abel
    rw [c1]
    refine (norm_add_le _ _).trans ?_
    have c2 : ‖(K b - K b₀) (k - k').1‖ ≤ η / 2 * ‖k - k'‖ := ((K b - K b₀).le_opNorm _).trans (mul_le_mul b2.le (norm_fst_le _) (norm_nonneg _) (half_pos hη).le)
    linarith [b1 k k' hk hk']
  -- the bound for `r`
  obtain ⟨ρ₁, hρ₁, r1⟩ := hr 1 one_pos
  set M := ‖R‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  have rL : ∀ᶠ b in 𝓝 b₀, ∀ k k' : C × E, ‖k‖ < ρ₁ → ‖k'‖ < ρ₁ → ‖r b k - r b k'‖ ≤ M * ‖k - k'‖ := by
    filter_upwards [r1] with b hb k k' hk hk'
    have := (norm_le_norm_sub_add (r b k - r b k') (R (k - k'))).trans (add_le_add (hb k k' hk hk') (R.le_opNorm _))
    rw [hM]; linarith
  have rS : ∀ ε₁ > 0, ∃ ρ > 0, ρ ≤ ρ₁ ∧ ∀ᶠ b in 𝓝 b₀, ∀ k : C × E, ‖k‖ < ρ → ‖r b k‖ < ε₁ := fun ε₁ hε₁ => by
    refine ⟨min ρ₁ (ε₁ / 2 / M), by positivity, min_le_left _ _, ?_⟩
    filter_upwards [rL, (tendsto_zero_iff_norm_tendsto_zero.1 h0).eventually (gt_mem_nhds (half_pos hε₁))] with b b1 b2 k hk
    have c1 := b1 k 0 (hk.trans_le (min_le_left _ _)) (by simpa using hρ₁)
    have c2 := (lt_div_iff₀ hM0).1 (hk.trans_le (min_le_right _ _))
    rw [sub_zero] at c1
    linarith [norm_le_norm_sub_add (r b k) (r b 0)]
  refine ⟨U ∩ U', hU.inter hU', ⟨hy, hy'⟩, fun b x => N b (r b x), fun _ => (A'.comp R).comp (ContinuousLinearMap.inl ℝ C E), (A'.comp R).comp (ContinuousLinearMap.inr ℝ C E), StrongAt.const _, fun η hη => ?_, ?_⟩
  · obtain ⟨ρ, hρ, h1⟩ := hN' (η / 2 / M) (by positivity)
    obtain ⟨ρ₂, hρ₂, h2⟩ := hr (η / 2 / (‖A'‖ + 1)) (by positivity)
    obtain ⟨ρ₃, hρ₃, h3', h3⟩ := rS ρ hρ
    refine ⟨min ρ₂ ρ₃, lt_min hρ₂ hρ₃, ?_⟩
    filter_upwards [h1, h2, h3, rL] with b b1 b2 b3 b4 k k' hk hk'
    have k1 := hk.trans_le (min_le_right _ _)
    have k1' := hk'.trans_le (min_le_right _ _)
    have c1 := b1 _ _ (b3 k k1) (b3 k' k1')
    have c2 := b2 k k' (hk.trans_le (min_le_left _ _)) (hk'.trans_le (min_le_left _ _))
    have c3 := b4 k k' (k1.trans_le h3') (k1'.trans_le h3')
    have c4 : N b (r b k) - N b (r b k') - (((A'.comp R).comp (ContinuousLinearMap.inl ℝ C E)).coprod ((A'.comp R).comp (ContinuousLinearMap.inr ℝ C E))) (k - k') =
        (N b (r b k) - N b (r b k') - A' (r b k - r b k')) + A' (r b k - r b k' - R (k - k')) := by
      have : (((A'.comp R).comp (ContinuousLinearMap.inl ℝ C E)).coprod ((A'.comp R).comp (ContinuousLinearMap.inr ℝ C E))) (k - k') = A' (R (k - k')) := by
        rw [ContinuousLinearMap.coprod_apply]
        change A' (R ((k - k').1, 0)) + A' (R (0, (k - k').2)) = _
        rw [← map_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
      rw [this, map_sub A' (r b k - r b k')]; abel
    rw [c4]
    refine (norm_add_le _ _).trans ?_
    have c5 : η / 2 / M * ‖r b k - r b k'‖ ≤ η / 2 * ‖k - k'‖ := by
      refine (mul_le_mul_of_nonneg_left c3 (by positivity)).trans (le_of_eq ?_)
      field_simp
    have c6 : ‖A' (r b k - r b k' - R (k - k'))‖ ≤ η / 2 * ‖k - k'‖ := by
      refine (A'.le_opNorm _).trans ((mul_le_mul (by linarith : ‖A'‖ ≤ ‖A'‖ + 1) c2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_))
      field_simp
    linarith
  · obtain ⟨ρ₃, hρ₃, -, h3⟩ := rS ε' hε'
    refine ⟨min ε ρ₃, lt_min hε hρ₃, ?_⟩
    filter_upwards [he, he', h3] with b b1 b2 b3 x hx z hz
    rw [b1 x (hx.trans_le (min_le_left _ _)) z hz.1, b2 _ (b3 x (hx.trans_le (min_le_right _ _))) z hz.2]

/-! ## 3. The estimate from the values on `∂_s` -/

/-- **The estimate near a point off the points of `W`**, for a map whose values on `∂_s` in one holomorphic coordinate `φ` are a smooth function of the parameters, of `φ(z)`, `x(z)` and the derivative of `x` in this coordinate. -/
theorem CoreLocalAt.of_chart {Λ C : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] {hB : B.IsMatched} {θ : G → Λ} (hθ : ContinuousAt θ b₀)
    {f : G → C × (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m} (hyW : y ∉ W.pts) {φ : OpenPartialHomeomorph X.S ℂ} {c : X.S} (hφ : X.IsHolChart φ c) (hys : y ∈ φ.source) (h0 : φ y ≠ 0)
    {O : Set (Λ × C)} (hO : IsOpen O) (hO0 : (θ b₀, 0) ∈ O) {r : ℝ} (hr : 0 < r) {V : Set ℂ} (hV : IsOpen V) (hyV : φ y ∈ V) {G₀ : (Λ × C) × ℂ × F × (ℂ →L[ℝ] F) → F} (hG : ContDiffOn ℝ ∞ G₀ (O ×ˢ V ×ˢ ball 0 r ×ˢ univ))
    {U : Set X.S} (hU : IsOpen U) (hy : y ∈ U)
    (e : ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : C × (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, ‖x‖ < ε → ∀ z ∈ U, z ∉ W.pts →
      B.ev hℓ m z (f b x) (X.ds φ z) = G₀ ((θ b, x.1), φ z, EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m z x.2, (X.d (fun z => EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m z x.2) z) ∘L (X.vec φ z : ℂ →L[ℝ] E2))) :
    CoreLocalAt B hℓ m b₀ f y := by
  have hφc : ContinuousAt φ y := φ.continuousAt hys
  have hN : {z | z ∈ U ∧ z ∈ φ.source ∧ φ z ≠ 0 ∧ z ∉ W.pts ∧ φ z ∈ V} ∈ 𝓝 y := by
    filter_upwards [hU.mem_nhds hy, φ.open_source.mem_nhds hys, hφc.eventually_ne h0, W.finite_pts.isClosed.isOpen_compl.mem_nhds hyW, hφc.eventually (hV.mem_nhds hyV)] with z a1 a2 a3 a4 a5 using ⟨a1, a2, a3, a4, a5⟩
  obtain ⟨ζ, -, hζ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E2)) y).mem_iff.1 hN
  obtain ⟨V', hV1, hV2, hV3⟩ := _root_.mem_nhds_iff.1 ζ.eventuallyEq_one
  have hVU : ∀ z ∈ V', z ∈ tsupport ζ := fun z hz => subset_tsupport _ (by rw [mem_support, hV1 hz]; exact one_ne_zero)
  refine CoreLocalAt.of_coef (r := r) hθ hyW hO hO0 hr (isSmoothCoef_of_local B hφ ζ.contMDiff hV (fun z hz => (hζ hz).2) hO isOpen_ball hG)
    (fun p _ z hz u _ D v => antiForm_coef B hφ (fun z hz => (hζ hz).2.1) hz _ v) hV2 hV3 ?_
  obtain ⟨ε, hε, he⟩ := e
  refine ⟨ε, hε, ?_⟩
  filter_upwards [he] with b hb x hx z hz hzW
  have k1 := hζ (hVU z hz)
  have k2 : ζ z = 1 := hV1 hz
  rw [k2, one_smul, ← hb x hx z k1.1 hzW, EndBundle.antiForm_eq (B.ev_mem_forms _).1 hzW hφ k1.2.1 k1.2.2.1]

end SFT
