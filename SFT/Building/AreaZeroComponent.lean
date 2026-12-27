import SFT.Building.AreaZeroLocal
import SFT.Building.CylRegularRep
import SFT.Building.LevelFunctions
import SFT.Building.DropCylinderInterface

/-!
# Components without area

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.3 and 7.1.

* **`const_of_isVert`**: if `u^*ω = 0` on a component and all its punctures have the same sign, then there are no punctures, and `(a, u)` is constant.
* **`cyl_of_isVert`**: if `u^*ω = 0` on a sphere with one positive and one negative puncture, then `(a, u)` is `(s, t) ↦ (T s + c, γ(k t))` in coordinates `e^{-2π(s+it)}`. It is not assumed that the orbits at the two punctures agree.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SFT.Orbit
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

/-! ## 1. Harmonic functions bounded on one side -/

/-- A harmonic function on the plane which is bounded on one side is constant. -/
theorem const_of_harmonic_le {f : ℂ → ℝ} (hf : ∀ z, InnerProductSpace.HarmonicAt f z) {ε M : ℝ} (hε : ε ≠ 0) (hM : ∀ z, ε * f z ≤ M) (z : ℂ) : f z = f 0 := by
  obtain ⟨F, hF, hre⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_univ_re_eq (f := f) fun y _ => hf y
  have e : ∀ y, ‖Complex.exp ((ε : ℂ) * F y)‖ = Real.exp (ε * f y) := fun y => by
    rw [Complex.norm_exp, Complex.re_ofReal_mul]
    exact congrArg (fun x => Real.exp (ε * x)) (congrFun hre y)
  have h1 : Differentiable ℂ fun y => Complex.exp ((ε : ℂ) * F y) := fun y => ((hF y (mem_univ y)).differentiableAt.const_mul _).cexp
  have h2 := h1.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨Real.exp M, by rintro _ ⟨y, rfl⟩; rw [e]; exact Real.exp_le_exp.2 (hM y)⟩) z 0
  have h3 := congrArg norm h2
  rw [e, e] at h3
  exact mul_left_cancel₀ hε (Real.exp_injective h3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {X : NodedSurface} {a : X.S → ℝ} {u : X.S → Q} {P : Set X.S}

/-! ## 2. Punctures of one sign -/

/-- **A component without area, all punctures of which have the same sign**, has no punctures, and the map is constant on it. -/
theorem const_of_isVert (hP : P.Finite) {x : X.S} (h : ∀ y ∈ connectedComponent x, y ∉ P → IsVert J X a u y) {ε : ℝ} (hε : ε ≠ 0)
    (hl : ∀ z ∈ connectedComponent x, z ∈ P → Tendsto (fun y => ε * a y) (𝓝[≠] z) atBot) : ∀ y ∈ connectedComponent x, y ∉ P ∧ a y = a x ∧ u y = u x := by
  classical
  have : Nonempty X.S := ⟨x⟩
  have hloc : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have hoC : IsOpen (connectedComponent x) := isOpen_connectedComponent
  have hnP : ∀ y, ∀ᶠ w in 𝓝[≠] y, w ∉ P := fun y => by
    have h2 : ∀ᶠ w in 𝓝 y, w ∉ P \ {y} := (hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw' using fun h3 => hw ⟨h3, hw'⟩
  have hnP' : ∀ y ∉ P, ∀ᶠ w in 𝓝 y, w ∉ P := fun y hy => hP.isClosed.isOpen_compl.mem_nhds hy
  -- the function `exp (ε a)`, extended by `0`
  let g : X.S → ℝ := fun y => if y ∈ P then 0 else Real.exp (ε * a y)
  have g0 : ∀ y ∈ P, g y = 0 := fun y hy => if_pos hy
  have g1 : ∀ y ∉ P, g y = Real.exp (ε * a y) := fun y hy => if_neg hy
  have hg : ∀ y ∈ connectedComponent x, ContinuousAt g y := fun y hy => by
    by_cases hyP : y ∈ P
    · refine continuousAt_iff_punctured_nhds.2 ?_
      rw [g0 y hyP]
      exact (Real.tendsto_exp_atBot.comp (hl y hy hyP)).congr' ((hnP y).mono fun w hw => (g1 w hw).symm)
    · exact ((((h y hy hyP).hol.smooth_a.continuousAt.const_mul ε).rexp)).congr ((hnP' y hyP).mono fun w hw => (g1 w hw).symm)
  obtain ⟨y₀, hy₀, hmax⟩ := (isClosed_connectedComponent (x := x)).isCompact.exists_isMaxOn ⟨x, mem_connectedComponent⟩ fun y hy => (hg y hy).continuousWithinAt
  -- the maximum is positive
  have hpos : 0 < g y₀ := by
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    obtain ⟨s, hs⟩ := hφ.exists_polar_mem ((hnP x).and (nhdsWithin_le_nhds (hoC.mem_nhds mem_connectedComponent)))
    obtain ⟨-, h1, h2⟩ := hs (s, 0) le_rfl
    refine lt_of_lt_of_le ?_ (hmax h2)
    rw [g1 _ h1]; exact Real.exp_pos _
  have hgP : ∀ y, 0 < g y → y ∉ P := fun y hy hyP => by rw [g0 y hyP] at hy; exact lt_irrefl _ hy
  -- it is attained everywhere
  have key : ∀ y ∈ connectedComponent x, g y = g y₀ := by
    refine component_induction (X := X.conn) hy₀ rfl (fun y hy hyg => ?_) fun y hy hf => ?_
    · have hyP := hgP y (hyg ▸ hpos)
      have h1 : ∀ᶠ w in 𝓝 y, w ∈ connectedComponent x ∧ w ∉ P := Filter.Eventually.and (hoC.mem_nhds hy) (hnP' y hyP)
      have h2 := eventually_eq_of_isVert (h1.mono fun w hw => h w hw.1 hw.2) hε (h1.mono fun w hw => by
        have h3 : g w ≤ g y := (hmax hw.1).trans_eq hyg.symm
        rw [g1 w hw.2, g1 y hyP] at h3
        exact Real.exp_le_exp.1 h3)
      filter_upwards [h1, h2] with w hw hw'
      rw [← hyg, g1 w hw.2, g1 y hyP, hw']
    · by_contra hne
      exact hf ((hg y hy).eventually (isOpen_ne.mem_nhds hne))
  have hnot : ∀ y ∈ connectedComponent x, y ∉ P := fun y hy => hgP y (key y hy ▸ hpos)
  have ha : ∀ y ∈ connectedComponent x, a y = a x := fun y hy => by
    have h1 := (key y hy).trans (key x mem_connectedComponent).symm
    rw [g1 y (hnot y hy), g1 x (hnot x mem_connectedComponent)] at h1
    exact mul_left_cancel₀ hε (Real.exp_injective h1)
  refine fun y hy => ⟨hnot y hy, ha y hy, ?_⟩
  refine component_induction (X := X.conn) (P := fun y => u y = u x) (p := x) (x₀ := x) mem_connectedComponent rfl (fun y hy hyu => ?_) (fun y hy hf => ?_) y hy
  · have h1 : ∀ᶠ w in 𝓝 y, w ∈ connectedComponent x := hoC.mem_nhds hy
    exact (eventually_u_eq_of_isVert (h1.mono fun w hw => h w hw (hnot w hw)) (h1.mono fun w hw => (ha w hw).trans (ha y hy).symm)).mono fun w hw => hw.trans hyu
  · by_contra hne
    exact hf ((h y hy (hnot y hy)).hol.smooth_u.continuousAt.eventually (isOpen_ne.mem_nhds hne))

/-! ## 3. One positive and one negative puncture -/

theorem expPolar_eq_exp (z : ℂ) : expPolar (z.re, z.im) = Complex.exp (-2 * Real.pi * z) := by
  rw [expPolar]; congr 2; exact Complex.re_add_im z

/-- **A sphere without area with one positive and one negative puncture is an orbit cylinder.** -/
theorem cyl_of_isVert {z z' : X.S} (hs : SimplyConnectedSpace (connectedComponent z)) (hz' : z' ∈ connectedComponent z) (hne : z ≠ z') (h : ∀ y ∈ connectedComponent z, y ≠ z → y ≠ z' → IsVert J X a u y)
    {R R' : PeriodicOrbit E Q} {d d' : ℝ} (hd : 0 < d) (hd2 : d < 2 * Real.pi) (hd' : 0 < d') (hd2' : d' < 2 * Real.pi) (h1 : X.HasEnd 3 d 1 R a u z) (h2 : X.HasEnd 3 d' (-1) R' a u z') :
    ∃ φ φ', X.IsCylCoord z z' φ φ' ∧ ∃ γ ∈ R.reps, ∃ c : ℝ, ∀ p : ℝ × ℝ, a (X.polar φ p) = R.T * p.1 + c ∧ u (X.polar φ p) = γ.1 ((R.k * p.2 : ℝ) : AddCircle (1 : ℝ)) := by
  classical
  obtain ⟨N, Φ', hΦ'⟩ := (inferInstance : HasProperEmbedding E Q).exists_emb
  obtain ⟨Φ, ⟨𝒜⟩⟩ : ∃ Φ : Q → Fin N → ℝ, Nonempty (Ambient J Φ) := ⟨_, SFT.Fredholm.exists_ambient J (hΦ'.linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ))⟩
  obtain ⟨φ, φ', hc⟩ := NodedSurface.exists_cylCoord hs hz' hne
  have hloc : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have hoC : IsOpen (connectedComponent z) := isOpen_connectedComponent
  have hev : ∀ y ∈ connectedComponent z, (y = z ∨ y = z') → ∀ᶠ w in 𝓝[≠] y, IsVert J X a u w := fun y hy hyz => by
    have hf : ∀ᶠ w in 𝓝 y, w ∉ ({z, z'} : Set X.S) \ {y} := ((toFinite ({z, z'} : Set X.S)).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [hf.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin, nhdsWithin_le_nhds (hoC.mem_nhds hy)] with w hw hw' hw2
    exact h w hw2 (fun e => hw ⟨Or.inl e, hw'⟩) fun e => hw ⟨Or.inr e, hw'⟩
  have v1 := hev z mem_connectedComponent (Or.inl rfl)
  have v2 := hev z' hz' (Or.inr rfl)
  obtain ⟨c, γ, hγ, r1⟩ := h1.read (Or.inl rfl) (by norm_num) hd.le hd2 (v1.mono fun w hw => hw.hol.smooth_a.continuousAt) (v1.mono fun w hw => hw.hol.smooth_u.continuousAt) hc.pos
  obtain ⟨c', γ', hγ', r2⟩ := h2.read (Or.inr rfl) (by norm_num) hd'.le hd2' (v2.mono fun w hw => hw.hol.smooth_a.continuousAt) (v2.mono fun w hw => hw.hol.smooth_u.continuousAt) hc.neg
  have ht : ∀ w : ℂ, w ∈ φ.target := fun w => hc.target ▸ mem_univ w
  -- the map in the coordinate `s + i t`
  let e : ℂ → ℂ := fun ζ => Complex.exp (-2 * Real.pi * ζ)
  have hw : ∀ ζ : ℂ, X.polar φ (ζ.re, ζ.im) = φ.symm (e ζ) := fun ζ => congrArg φ.symm (expPolar_eq_exp ζ)
  have hv : ∀ ζ : ℂ, IsVert J X a u (φ.symm (e ζ)) := fun ζ => by
    have h3 : φ.symm (e ζ) ∈ φ.source := φ.map_target (ht _)
    have h4 : φ (φ.symm (e ζ)) = e ζ := φ.right_inv (ht _)
    rw [hc.source] at h3
    refine h _ h3.1 (fun h5 => ?_) h3.2
    rw [h5, hc.pos.2.1] at h4
    exact Complex.exp_ne_zero _ h4.symm
  have he : ∀ ζ, HasFDerivAt e ((ContinuousLinearMap.toSpanSingleton ℂ (e ζ * (-2 * Real.pi))).restrictScalars ℝ) ζ := fun ζ => by
    have h3 : HasDerivAt e (e ζ * (-2 * Real.pi)) ζ := by
      have h4 := ((hasDerivAt_id ζ).const_mul (-2 * (Real.pi : ℂ))).cexp
      rw [mul_one] at h4; exact h4
    exact h3.hasFDerivAt.restrictScalars ℝ
  have hes : ContDiff ℝ ∞ e := by
    have h3 : ContDiff ℝ ∞ fun ζ : ℂ => -2 * (Real.pi : ℂ) * ζ := contDiff_const.mul contDiff_id
    exact h3.cexp
  let A : ℂ → ℝ := fun ζ => a (φ.symm (e ζ))
  let V : ℂ → Fin N → ℝ := fun ζ => Φ (u (φ.symm (e ζ)))
  have hA : ContDiff ℝ ∞ A := contDiff_iff_contDiffAt.2 fun ζ => ((hv ζ).read 𝒜 hc.pos (ht _)).1.comp ζ hes.contDiffAt
  have hV : ContDiff ℝ ∞ V := contDiff_iff_contDiffAt.2 fun ζ => ((hv ζ).read 𝒜 hc.pos (ht _)).2.1.comp ζ hes.contDiffAt
  have hflow : ∀ ζ w, fderiv ℝ V ζ w = -(fderiv ℝ A ζ (Complex.I * w)) • Ambient.rho 𝒜 (V ζ) := fun ζ w => by
    obtain ⟨f1, f2, f3⟩ := (hv ζ).read 𝒜 hc.pos (ht _)
    have g1 := ((f1.differentiableAt (by simp)).hasFDerivAt.comp ζ (he ζ)).fderiv
    have g2 := ((f2.differentiableAt (by simp)).hasFDerivAt.comp ζ (he ζ)).fderiv
    rw [show fderiv ℝ A ζ = _ from g1, show fderiv ℝ V ζ = _ from g2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, f3]
    refine congrArg (fun x : ℂ => -(fderiv ℝ (fun z => a (φ.symm z)) (e ζ) x) • Ambient.rho 𝒜 (V ζ)) ?_
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  -- `a - T s` is harmonic
  have hH : ∀ ζ, InnerProductSpace.HarmonicAt (fun ζ => A ζ - R.T * ζ.re) ζ := fun ζ => by
    have h3 : InnerProductSpace.HarmonicAt A ζ := harmonicAt_of_flow (Eventually.of_forall fun y => hA.contDiffAt) (Eventually.of_forall fun y => hV.contDiffAt) (contDiff_rho 𝒜) (Eventually.of_forall hflow) (Eventually.of_forall fun y => rho_ne_zero 𝒜 _)
    have h4 : InnerProductSpace.HarmonicAt (fun ζ : ℂ => ((R.T : ℂ) * ζ).re) ζ := AnalyticAt.harmonicAt_re (f := fun ζ => (R.T : ℂ) * ζ) (analyticAt_const.mul analyticAt_id)
    have h5 := h3.sub h4
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun y => ?_)).1 h5
    simp
  -- bounds at the two ends
  have hev' : ∀ {f : ℝ × ℝ → ℝ}, Tendsto f (comap Prod.fst atTop) (𝓝 0) → ∃ s, 0 ≤ s ∧ ∀ p : ℝ × ℝ, s ≤ p.1 → |f p| ≤ 1 := fun {f} hf => by
    obtain ⟨t, ht, h4⟩ := mem_comap.1 (hf.eventually (closedBall_mem_nhds (0 : ℝ) one_pos))
    obtain ⟨s, hs⟩ := mem_atTop_sets.1 ht
    exact ⟨max s 0, le_max_right _ _, fun p hp => by simpa using h4 (hs p.1 ((le_max_left _ _).trans hp))⟩
  obtain ⟨s₁, -, hs₁⟩ := hev' (tendsto_of_end (by norm_num) hd r1.a_cls)
  obtain ⟨s₂, hs₂0, hs₂⟩ := hev' (tendsto_of_end (by norm_num) hd' r2.a_cls)
  have ha' : Continuous fun p : ℝ × ℝ => a (X.polar φ p) := by
    have h3 : (fun p : ℝ × ℝ => a (X.polar φ p)) = fun p => A (Complex.equivRealProdCLM.symm p) := funext fun p => by
      have := hw (Complex.equivRealProdCLM.symm p)
      exact congrArg a this
    rw [h3]; exact hA.continuous.comp Complex.equivRealProdCLM.symm.continuous
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := -s₂) (b := s₁)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn (f := fun p => a (X.polar φ p) - R.T * p.1)
    (ha'.sub (continuous_const.mul continuous_fst)).continuousOn
  have hper : ∀ p : ℝ × ℝ, X.polar φ (p.1, Int.fract p.2) = X.polar φ p := fun p => by
    have hpp : Function.Periodic (fun t => X.polar φ (p.1, t)) 1 := fun t => X.polar_add_one _ p.1 t
    have := hpp.sub_int_mul_eq (x := p.2) ⌊p.2⌋
    rwa [mul_one] at this
  obtain ⟨ε, hε, hεT⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 ≤ ε * (R'.T - R.T) := by
    rcases le_total R.T R'.T with h3 | h3
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  have hεa : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  have hle : ∀ x : ℝ, ε * x ≤ |x| := fun x => (le_abs_self _).trans_eq (by rw [abs_mul, hεa, one_mul])
  have hbd : ∀ p : ℝ × ℝ, ε * (a (X.polar φ p) - R.T * p.1) ≤ max M (max (1 + |c|) (1 + |c'|)) := fun p => by
    rcases le_total s₁ p.1 with h4 | h4
    · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
      have h5 := hs₁ p h4
      have h6 : a (X.polar φ p) - R.T * p.1 = (a (X.polar φ p) - (1 * R.T * p.1 + c)) + c := by ring
      rw [h6]; exact (hle _).trans ((abs_add_le _ _).trans (by linarith))
    rcases le_total s₂ (-p.1) with h5 | h5
    · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      have h6 := hs₂ (-p) h5
      rw [hc.polar_neg, neg_neg] at h6
      have h7 : ε * (a (X.polar φ p) - R.T * p.1) = ε * ((a (X.polar φ p) - (-1 * R'.T * (-p).1 + c')) + c') + ε * (R'.T - R.T) * p.1 := by rw [Prod.fst_neg]; ring
      rw [h7]
      have h8 := (hle ((a (X.polar φ p) - (-1 * R'.T * (-p).1 + c')) + c')).trans (abs_add_le _ _)
      have h9 : ε * (R'.T - R.T) * p.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hεT (by linarith)
      linarith
    · refine le_trans ?_ (le_max_left _ _)
      have h7 := hM (p.1, Int.fract p.2) ⟨⟨by linarith, h4⟩, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      rw [hper] at h7
      exact (hle _).trans h7
  have hconst := const_of_harmonic_le hH (ε := ε) (by rcases hε with rfl | rfl <;> norm_num) fun ζ => by
    have h3 := hbd (ζ.re, ζ.im)
    rw [hw] at h3; exact h3
  have hAc : ∀ ζ : ℂ, A ζ = R.T * ζ.re + A 0 := fun ζ => by
    have h3 := hconst ζ
    simp only [Complex.zero_re, mul_zero, sub_zero] at h3
    linarith
  -- `u` does not depend on `s`
  have hAI : ∀ ζ, fderiv ℝ A ζ Complex.I = 0 := fun ζ => by
    have h3 : HasFDerivAt A (R.T • Complex.reCLM) ζ := (((Complex.reCLM.hasFDerivAt (x := ζ)).const_smul R.T).add_const (A 0)).congr_of_eventuallyEq (Eventually.of_forall fun y => hAc y)
    rw [h3.fderiv]; simp
  have hVs : ∀ s s' t : ℝ, V ⟨s, t⟩ = V ⟨s', t⟩ := fun s s' t => by
    have hd3 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => V ((s : ℂ) + t * Complex.I)) 0 s := fun s => by
      have h3 : HasDerivAt (fun s : ℝ => (s : ℂ) + t * Complex.I) 1 s := (Complex.ofRealCLM.hasDerivAt (x := s)).add_const _
      have h4 := (hV.differentiable (by simp) ((s : ℂ) + t * Complex.I)).hasFDerivAt.comp_hasDerivAt s h3
      rwa [hflow, mul_one, hAI, neg_zero, zero_smul] at h4
    have h3 := is_const_of_deriv_eq_zero (fun s => (hd3 s).differentiableAt) (fun s => (hd3 s).deriv) s s'
    have h4 : ∀ s : ℝ, (s : ℂ) + t * Complex.I = ⟨s, t⟩ := fun s => (Complex.mk_eq_add_mul_I s t).symm
    simpa only [h4] using h3
  refine ⟨φ, φ', hc, γ, hγ, A 0, fun p => ⟨?_, ?_⟩⟩
  · exact (congrArg a (hw ⟨p.1, p.2⟩)).trans (hAc ⟨p.1, p.2⟩)
  · refine 𝒜.emb.injective ?_
    have h3 := (𝒜.emb.contMDiff.continuous.tendsto _).comp (r1.tendsto_u le_rfl p.2)
    have h4 : (Φ ∘ fun s => u (X.polar φ (s, p.2))) = fun _ => Φ (u (X.polar φ p)) := funext fun s => by
      have h5 := hVs s p.1 p.2
      exact (congrArg (fun y => Φ (u y)) (hw ⟨s, p.2⟩)).trans (h5.trans (congrArg (fun y => Φ (u y)) (hw ⟨p.1, p.2⟩)).symm)
    rw [h4, one_mul] at h3
    exact tendsto_nhds_unique tendsto_const_nhds h3

end SFT
