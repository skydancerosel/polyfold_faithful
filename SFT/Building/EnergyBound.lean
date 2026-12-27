import SFT.Building.OrderedCompactness
import SFT.Building.PeriodBound
import SFT.Building.LevelFunctions
import SFT.Building.PubBuildingIff

/-!
# The energy is bounded by the area and the periods at the positive punctures

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), Proposition 5.13, for buildings of any height.

For `φ ≥ 0` with compact support and `∫ φ = 1` let `ψ(s) = ∫_{-∞}^s φ`.  Then `d(ψ(a) u^*λ) = φ(a) da ∧ u^*λ + ψ(a) u^*dλ`, and `ψ(a)` is `1` near the positive and `0` near the negative punctures.  So the `λ`-energy of a level is the sum of the
periods at its positive punctures minus `∫ ψ(a) u^*dλ`, and `|u^*dλ| ≤ C u^*ω`.  The periods at the interfaces are bounded from the top level downwards, by the same constant and the area above.

* `IsEnergyDensity.exists_prim`: the function `ψ`.
* `DensBd.smul_fun`, `DensBd.congr`, `AngEnd.mul`: integrability, and the behaviour of `(ψ(a), u)` at a puncture.
* **`IsPubBuilding.lamEnergy_le`**: the `λ`-energy of an open and closed part is at most the sum of the periods at its positive punctures plus `C ∫ u^*ω`.
* `IsPubBuilding.period_floor_le`: the periods at the positive punctures of a level.
* **`exists_energyLE_bound`**: a constant `C`, which depends on `(λ, ω)` and `J` only, with `E ≤ A + T + C A` for buildings with area at most `A` and sum `T` of the periods at the free positive punctures.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-! ## 1. The primitive of a density -/

/-- **`ψ(s) = ∫_{-∞}^s φ`.** -/
theorem IsEnergyDensity.exists_prim {φ : ℝ → ℝ} (h : IsEnergyDensity φ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ ∧ (∀ s, HasDerivAt ψ (φ s) s) ∧ (∀ s, 0 ≤ ψ s ∧ ψ s ≤ 1) ∧ ∃ R : ℝ, (∀ s, s ≤ -R → ψ s = 0) ∧ ∀ s, R ≤ s → ψ s = 1 := by
  obtain ⟨R, hR⟩ := h.compact.isBounded.subset_closedBall 0
  have h0 : ∀ s, R < |s| → φ s = 0 := fun s hs => by
    by_contra hne
    have := hR (subset_tsupport φ hne)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    linarith
  have hc := h.smooth.continuous
  have hint : Integrable φ := hc.integrable_of_hasCompactSupport h.compact
  have hd : ∀ s, HasDerivAt (fun s => ∫ x in Iic s, φ x) (φ s) s := fun s => by
    have e : (fun s => ∫ x in Iic s, φ x) = fun s => (∫ x in Iic (0 : ℝ), φ x) + ∫ x in (0 : ℝ)..s, φ x := funext fun s => by
      rw [← intervalIntegral.integral_Iic_sub_Iic hint.integrableOn hint.integrableOn]; ring
    rw [e]
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _
  have hle : ∀ s, ∫ x in Iic s, φ x ≤ 1 := fun s => h.integral ▸ setIntegral_le_integral hint (Eventually.of_forall h.nonneg)
  refine ⟨fun s => ∫ x in Iic s, φ x, contDiff_one_iff_deriv.2 ⟨fun s => (hd s).differentiableAt, ?_⟩, hd, fun s => ⟨integral_nonneg h.nonneg, hle s⟩, |R| + 1, fun s hs => ?_, fun s hs => ?_⟩
  · rw [show deriv (fun s => ∫ x in Iic s, φ x) = φ from funext fun s => (hd s).deriv]; exact hc
  · refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => h0 x ?_
    have h1 : x ≤ s := hx
    have h2 := le_abs_self R
    rw [abs_of_nonpos (by linarith [abs_nonneg R])]; linarith
  · refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => h0 x ?_).trans h.integral
    have h1 : s < x := not_le.1 hx
    have h2 := le_abs_self R
    rw [abs_of_nonneg (by linarith [abs_nonneg R])]; linarith

/-! ## 2. Products with a function -/

section Dens

variable {m : ℕ} {X : NodalSurface m} {σ τ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} {x : X.S}

/-- Points near the centre of a chart are points near `x`. -/
theorem eventually_areaPt {p : X.S → Prop} (h : ∀ᶠ z in 𝓝[≠] x, p z) : ∀ᶠ y in 𝓝[≠] (extChartAt 𝓘(ℝ, E2) x x), y ∈ (extChartAt 𝓘(ℝ, E2) x).target ∧ p (X.areaPt x y) := by
  have h1 := (isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) x).mem_nhds (mem_extChartAt_target (I := 𝓘(ℝ, E2)) x)
  have h2 : Tendsto (X.areaPt x) (𝓝[≠] (extChartAt 𝓘(ℝ, E2) x x)) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(tendsto_areaPt x).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with y hy hne h3
    refine hne ?_
    have h4 : extChartAt 𝓘(ℝ, E2) x (X.areaPt x y) = y := (extChartAt 𝓘(ℝ, E2) x).right_inv hy
    rw [← h4]; exact congrArg _ h3
  exact Filter.Eventually.and (nhdsWithin_le_nhds h1) (h2.eventually h)

theorem DensBd.congr (h : DensBd X σ x) (e : ∀ᶠ z in 𝓝[≠] x, τ z = σ z) : DensBd X τ x := by
  obtain ⟨γ, C, h1, h2, h3⟩ := h
  refine ⟨γ, C, h1, h2, ?_⟩
  have e1 : ∀ᶠ y in 𝓝[≠] (extChartAt 𝓘(ℝ, E2) x x), X.areaDens x τ y = X.areaDens x σ y := (eventually_areaPt e).mono fun y hy => by
    simp only [NodalSurface.areaDens]; rw [hy.2]
  filter_upwards [h3, e1, eventually_eventually_nhdsWithin.2 e1, self_mem_nhdsWithin] with y a1 a2 a3 a4
  rw [a2]
  exact ⟨a1.1.congr ((nhdsWithin_eq_nhds.2 (isOpen_ne.mem_nhds a4) ▸ a3).mono fun z hz => hz.symm), a1.2⟩

theorem DensBd.smul_fun (h : DensBd X σ x) {χ : X.S → ℝ} (hc : ∀ᶠ z in 𝓝[≠] x, ContinuousAt χ z) (h1 : ∀ z, |χ z| ≤ 1) : DensBd X (fun z => χ z • σ z) x := by
  obtain ⟨γ, C, h2, h3, h4⟩ := h
  refine ⟨γ, C, h2, h3, ?_⟩
  have e : X.areaDens x (fun z => χ z • σ z) = fun y => χ (X.areaPt x y) * X.areaDens x σ y := funext fun y => by
    simp only [NodalSurface.areaDens, _root_.smul_apply, smul_eq_mul]; ring
  rw [e]
  filter_upwards [h4, eventually_areaPt hc] with y a1 a2
  refine ⟨(a2.2.comp (NodalSurface.continuousAt_areaPt a2.1)).mul a1.1, ?_⟩
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (h1 _)).trans a1.2

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {A : AreaPrim V}

/-- **The end of `(χ, f)`** at a point near which `χ` is constant. -/
theorem AngEnd.mul {c t : ℝ} {f : X.S → V} (h : AngEnd X A c f x) {χ : X.S → ℝ} (hχ : ∀ᶠ z in 𝓝[≠] x, χ z = t) : AngEnd X (mulPrim A) (t * c) (fun z => (χ z, f z)) x := by
  obtain ⟨φ, h1, h2, h3, h4, γ, C, h5, h6, h7, h8⟩ := h
  have hχ' : ∀ᶠ z in 𝓝[≠] x, χ =ᶠ[𝓝 z] fun _ => t := by
    filter_upwards [eventually_eventually_nhdsWithin.2 hχ, self_mem_nhdsWithin] with z a1 a2
    exact nhdsWithin_eq_nhds.2 (isOpen_ne.mem_nhds a2) ▸ a1
  refine ⟨φ, h1, h2, h3, ?_, γ, |t| + (1 + |t|) * C, h5, h6, by positivity, ?_⟩
  · filter_upwards [h4, hχ'] with z a1 a2
    exact (contMDiffAt_const.congr_of_eventuallyEq a2).prodMk_space a1
  have h0t : (0 : ℂ) ∈ φ.target := by rw [← h3]; exact φ.map_source h2
  filter_upwards [h8, (tendsto_symm_punct h2 h3).eventually hχ', nhdsWithin_le_nhds (φ.open_target.mem_nhds h0t)] with w ⟨a1, a2, a3, a4, a5⟩ b1 b2
  have b3 : (fun w => χ (φ.symm w)) =ᶠ[𝓝 w] fun _ => t := (φ.continuousAt_symm b2).eventually b1
  have b8 : χ (φ.symm w) = t := b3.self_of_nhds
  have b4 : (fun w => (χ (φ.symm w), f (φ.symm w))) =ᶠ[𝓝 w] fun w => (t, f (φ.symm w)) := b3.mono fun z hz => Prod.ext hz rfl
  have b5 : ∀ v, fderiv ℝ (fun w => (χ (φ.symm w), f (φ.symm w))) w v = (0, fderiv ℝ (fun w => f (φ.symm w)) w v) := fun v => by
    rw [b4.fderiv_eq, ((hasFDerivAt_const t w).prodMk (a1.differentiableAt one_ne_zero).hasFDerivAt).fderiv]; rfl
  have b6 : ∀ v : V, ‖((0 : ℝ), v)‖ = ‖v‖ := fun v => by rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg v)]
  have hC : C ≤ |t| + (1 + |t|) * C := by nlinarith [abs_nonneg t, mul_nonneg (abs_nonneg t) h7]
  have hw : (0 : ℝ) ≤ ‖w‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨(contDiffAt_const.prodMk a1).congr_of_eventuallyEq b4, ?_, ?_, ?_, ?_⟩
  · simp only [b8]
    rw [Prod.norm_mk, Real.norm_eq_abs]
    exact max_le (by nlinarith [abs_nonneg t, mul_nonneg (abs_nonneg t) h7]) (a2.trans hC)
  · simp only [b5, b8]
    have b7 : (mulPrim A).lam (t, f (φ.symm w)) (0, fderiv ℝ (fun w => f (φ.symm w)) w (Complex.I * w)) = t * A.lam (f (φ.symm w)) (fderiv ℝ (fun w => f (φ.symm w)) w (Complex.I * w)) := rfl
    rw [b7, ← mul_sub, abs_mul]
    refine (mul_le_mul_of_nonneg_left a3 (abs_nonneg t)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg t]) hw
  · rw [b5, b6]; exact a4.trans (mul_le_mul_of_nonneg_right hC hw)
  · rw [b5, b6]; exact a5.trans hC

end Dens

/-! ## 3. The `λ`-energy of a part of a building -/

section Buildings

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {X : NodedSurface} {B : BuildingData H X}

namespace BuildingData

/-- **The `λ`-energy of an open and closed part** is at most the sum of the periods at its positive punctures plus `C ∫ u^*ω`. -/
theorem IsPubBuilding.lamEnergy_le (h : B.IsPubBuilding J) (hn : 2 ≤ n) (δ : WeightSequence J) {C : ℝ}
    (hC : ∀ (q : Q) (v : E) (r : ℝ), |dForm H.lam q ![v, r • H.reeb q + J.J q v]| ≤ C * H.om q ![v, r • H.reeb q + J.J q v]) {W : Set X.S} (hW : IsClopen W) {φ : ℝ → ℝ} (hφ : IsEnergyDensity φ) :
    X.surfaceIntegral (W.indicator (lamDens H.lam φ B.a B.u)) ≤ totalPeriod (labels (B.posAll ∩ W) B.orbit) + C * B.partArea W := by
  classical
  have hB := h.isBuilding hn δ
  have hδ := (δ.δ 0).pos
  have hE := hB.isEndMap le_rfl hδ
  obtain ⟨x₀, -, -⟩ := hB.nontrivial 0 (Nat.zero_le _)
  have hne : Nonempty X.S := ⟨x₀⟩
  have : Nonempty Q := ⟨B.u x₀⟩
  obtain ⟨m, e, he, he', he''⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := Q)
  obtain ⟨A, hA1, hA2⟩ := exists_global_prim H.smooth_lam (IsProperEmbedding.of_compactSpace he he'.injective he'' : IsProperEmbedding E e)
  obtain ⟨ψ, p1, p2, p3, R, p4, p5⟩ := hφ.exists_prim
  set F : Finset X.S := hB.finite_punct.toFinset with hF
  have hmem : ∀ x, x ∈ F ↔ x ∈ B.punct := fun x => hB.finite_punct.mem_toFinset
  set χ : X.S → ℝ := fun z => if z ∈ W then ψ (B.a z) else 0 with hχd
  set η : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ := pullOm (dForm H.lam) B.u with hη
  have hχ1 : ∀ z, |χ z| ≤ 1 := fun z => by
    simp only [hχd]
    split_ifs
    · rw [abs_of_nonneg (p3 _).1]; exact (p3 _).2
    · simp
  have hWc : ∀ {z}, z ∈ W → ∀ᶠ y in 𝓝 z, y ∈ W := fun hz => hW.isOpen.mem_nhds hz
  have hWc' : ∀ {z}, z ∉ W → ∀ᶠ y in 𝓝 z, y ∉ W := fun hz => hW.isClosed.isOpen_compl.mem_nhds hz
  have hau : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ B.punct := fun x => (hB.eventually_punct x).mono fun y hy => hy.1
  have ha : ∀ x, ∀ᶠ y in 𝓝[≠] x, ContinuousAt B.a y := fun x => (hau x).mono fun y hy => (h.smooth_a y hy).continuousAt
  have hu : ∀ x, ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 B.u y := fun x => (hau x).mono fun y hy => (h.smooth_u y hy).of_le (by simp)
  set θ : X.S → ℝ := (B.posAll ∩ W).indicator fun _ => 1 with hθ
  have θ1 : ∀ {x}, x ∈ B.posAll ∩ W → θ x = 1 := fun hx => indicator_of_mem hx _
  have θ0 : ∀ {x}, x ∉ B.posAll ∩ W → θ x = 0 := fun hx => indicator_of_notMem hx _
  -- the function `χ` near a puncture, and the end of `u`
  have hend : ∀ x ∈ B.punct, ∃ c, AngEnd X.conn A c (fun y => e (B.u y)) x ∧ (∀ᶠ z in 𝓝[≠] x, χ z = θ x) ∧ (x ∈ B.posAll → -(2 * Real.pi) * c = period (B.orbit x)) := fun x hx => by
    obtain ⟨P, hP⟩ := hB.exists_orbit hx
    have hu' := (hu x).mono fun y hy => hy.continuousAt
    by_cases hp : x ∈ B.posAll
    · have h1 := hB.end_pos x hp P hP
      refine ⟨_, angEnd_of_hasEnd (Or.inl rfl) le_rfl (hδ _) P.2 (ha x) (hu x) h1 he hA1, ?_, fun _ => ?_⟩
      · by_cases hxW : x ∈ W
        · filter_upwards [(tendsto_atTop_of_hasEnd (Or.inl rfl) le_rfl (hδ _).le (ha x) hu' h1).eventually_ge_atTop R, nhdsWithin_le_nhds (hWc hxW)] with z a1 a2
          rw [θ1 ⟨hp, hxW⟩]; simp only [hχd, if_pos a2]; exact p5 _ (by linarith)
        · filter_upwards [nhdsWithin_le_nhds (hWc' hxW)] with z a2
          rw [θ0 fun h => hxW h.2]; exact if_neg a2
      · rw [hP]; have := Real.pi_pos; simp only [period]; field_simp
    · have h1 := hB.end_neg x (hx.resolve_left hp) P hP
      refine ⟨_, angEnd_of_hasEnd (Or.inr rfl) le_rfl (hδ _) P.2 (ha x) (hu x) h1 he hA1, ?_, fun h => (hp h).elim⟩
      by_cases hxW : x ∈ W
      · filter_upwards [(tendsto_atTop_of_hasEnd (Or.inr rfl) le_rfl (hδ _).le (ha x) hu' h1).eventually_ge_atTop R, nhdsWithin_le_nhds (hWc hxW)] with z a1 a2
        rw [θ0 fun h => hp h.1]; simp only [hχd, if_pos a2]; exact p4 _ (by linarith)
      · filter_upwards [nhdsWithin_le_nhds (hWc' hxW)] with z a2
        rw [θ0 fun h => hxW h.2]; exact if_neg a2
  choose! c hc1 hc2 hc3 using hend
  -- smoothness off the punctures
  have hχs : ∀ z ∉ B.punct, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) 1 χ z := fun z hz => by
    by_cases hzW : z ∈ W
    · exact ((p1.contMDiff _).comp z ((h.smooth_a z hz).of_le (by simp))).congr_of_eventuallyEq ((hWc hzW).mono fun y hy => if_pos hy)
    · exact contMDiffAt_const.congr_of_eventuallyEq ((hWc' hzW).mono fun y hy => if_neg hy)
  have hes : ∀ z ∉ B.punct, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 1 (fun y => e (B.u y)) z := fun z hz => ((he.of_le (by simp)) _).comp z ((h.smooth_u z hz).of_le (by simp))
  set G : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ := X.conn.areaHPull (mulPrim A) (fun y => (χ y, e (B.u y))) with hG
  have hG0 : ∀ z ∉ B.punct, ∀ v w : E2, G z v w = dReal χ z v * pullLam H.lam B.u z w - dReal χ z w * pullLam H.lam B.u z v + χ z * η z v w := fun z hz v w => by
    have h1 := hpull_mulPrim (X := X.conn) (A := A) ((hχs z hz).mdifferentiableAt one_ne_zero) ((hes z hz).mdifferentiableAt one_ne_zero) v w
    have hud := (h.smooth_u z hz).mdifferentiableAt (by simp)
    have h2 : ∀ v, A.lam (e (B.u z)) (X.conn.areaMD (fun y => e (B.u y)) z v) = pullLam H.lam B.u z v := fun v => by
      have h3 : X.conn.areaMD (fun y => e (B.u y)) z v = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) e (B.u z) : E →L[ℝ] EuclideanSpace ℝ (Fin m)) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) B.u z : E2 →L[ℝ] E) v) :=
        DFunLike.congr_fun (mfderiv_comp z ((he _).mdifferentiableAt (by simp)) hud) v
      exact (congrArg (A.lam (e (B.u z))) h3).trans ((hA1 _ _).trans (oneL_apply _ _).symm)
    refine h1.trans ?_
    exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg (dReal χ z v * ·) (h2 w)) (congrArg (dReal χ z w * ·) (h2 v))) (congrArg (fun T : E2 →L[ℝ] E2 →L[ℝ] ℝ => χ z * T v w) (hA2 (X := X.conn) hud).symm)
  have hG1 : ∀ z ∉ (F : Set X.S), G z = W.indicator (lamDens H.lam φ B.a B.u) z + χ z • η z := fun z hz => by
    have hz : z ∉ B.punct := fun h => hz (Finset.mem_coe.2 ((hmem z).2 h))
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => (hG0 z hz v w).trans ?_
    have h4 : ∀ v, dReal χ z v = if z ∈ W then φ (B.a z) * dReal B.a z v else 0 := fun v => by
      by_cases hzW : z ∈ W
      · have h5 : χ =ᶠ[𝓝 z] fun y => ψ (B.a y) := (hWc hzW).mono fun y hy => if_pos hy
        have h6 := (p2 (B.a z)).hasFDerivAt.hasMFDerivAt.comp z ((h.smooth_a z hz).mdifferentiableAt (by simp)).hasMFDerivAt
        have h7 : dReal χ z = ((ContinuousLinearMap.id ℝ ℝ).smulRight (φ (B.a z))).comp (dReal B.a z) := h5.mfderiv_eq.trans h6.mfderiv
        rw [h7, if_pos hzW]; simp [mul_comm]
      · have h5 : χ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := (hWc' hzW).mono fun y hy => if_neg hy
        have h7 : dReal χ z = 0 := h5.mfderiv_eq.trans mfderiv_const
        rw [h7, if_neg hzW]; rfl
    rw [h4, h4, _root_.add_apply, _root_.add_apply]
    by_cases hzW : z ∈ W
    · rw [indicator_of_mem hzW, lamDens_apply, if_pos hzW, if_pos hzW]
      change _ = _ + χ z * η z v w
      ring
    · rw [indicator_of_notMem hzW, if_neg hzW, if_neg hzW]
      change _ = (0 : ℝ) + χ z * η z v w
      ring
  -- integrability
  have hηd : ∀ x, DensBd X.conn η x := fun x => by
    by_cases hx : x ∈ B.punct
    · obtain ⟨ε, d, P, a, b1, b2, -, b3, b4⟩ := hE.ends x hx
      exact NodedSurface.densBd_end H.smooth_lam.dForm b1 le_rfl b2 b3 (hu x) b4
    · exact NodedSurface.densBd_smooth H.smooth_lam.dForm ((h.smooth_u x hx).of_le (by simp))
  have hχη : ∀ x, DensBd X.conn (fun z => χ z • η z) x := fun x => (hηd x).smul_fun ((hau x).mono fun y hy => (hχs y hy).continuousAt) hχ1
  have i1 : SurfIntegrable X.conn (fun z => χ z • η z) := surfIntegrable_of_density_le (X := X.conn) (fun z v => by
    change χ z * η z v v = 0; rw [show η z v v = 0 from pullOm_self _, mul_zero]) hχη
  have i2 : SurfIntegrable X.conn G := surfIntegrable_of_density_le (X := X.conn) (fun z v => (mulPrim A).om_self _ _) fun x => by
    by_cases hx : x ∈ B.punct
    · refine (hχη x).congr ?_
      filter_upwards [hau x, eventually_eventually_nhdsWithin.2 (hc2 x hx), self_mem_nhdsWithin] with z a1 a2 a3
      have a4 : χ =ᶠ[𝓝 z] fun _ => θ x := by rw [isOpen_compl_singleton.nhdsWithin_eq a3] at a2; exact a2
      have a5 : dReal χ z = 0 := a4.mfderiv_eq.trans mfderiv_const
      refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => (hG0 z a1 v w).trans ?_
      rw [a5]
      change (0 : ℝ) * _ - 0 * _ + _ = χ z * η z v w
      ring
    · exact densBd_hpull_of_contMDiffAt (X := X.conn) ((hχs x hx).prodMk_space (hes x hx))
  -- the integral of `G`
  have k1 : X.conn.surfaceIntegral G = totalPeriod (labels (B.posAll ∩ W) B.orbit) := by
    have k2 := integral_eq_sum_of_ends (X := X.conn) (mulPrim A) (f := fun y => (χ y, e (B.u y))) F (fun x => θ x * c x) (fun x hx => (hc1 x ((hmem x).1 hx)).mul (hc2 x ((hmem x).1 hx)))
      (fun z hz => (hχs z fun h => hz ((hmem z).2 h)).prodMk_space (hes z fun h => hz ((hmem z).2 h))) i2
    have hf : (B.posAll ∩ W).Finite := hB.finite_punct.subset fun x hx => Or.inl hx.1
    have k2 : X.conn.surfaceIntegral G = -(2 * Real.pi) * ∑ x ∈ F, θ x * c x := k2
    rw [k2, totalPeriod_labels hf, Finset.mul_sum, ← Finset.sum_subset (s₁ := hf.toFinset) (fun x hx => (hmem x).2 (Or.inl ((Finite.mem_toFinset _).1 hx).1)) fun x _ hx => by
      rw [θ0 fun h => hx ((Finite.mem_toFinset _).2 h), zero_mul, mul_zero]]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx := (Finite.mem_toFinset _).1 hx
    rw [θ1 hx, one_mul]; exact hc3 x (Or.inl hx.1) hx.1
  -- the integral of `χ u^*dλ`
  have k3 : |X.conn.surfaceIntegral fun z => χ z • η z| ≤ C * B.partArea W := by
    have i3 : SurfIntegrable X.conn (W.indicator (pullOm H.om B.u)) := (hE.integrable_form H.smooth_om le_rfl hne).indicator hW
    have halt : ∀ (x : X.S) (v : E2), W.indicator (pullOm H.om B.u) x v v = 0 := fun x v => by
      by_cases hx : x ∈ W
      · rw [indicator_of_mem hx]; exact pullOm_self _
      · rw [indicator_of_notMem hx]; rfl
    refine abs_surfaceIntegral_le_of_lines (X := X.conn) halt (fun z v => ?_) i3 i1 hB.finite_punct fun (z : X.S) hz (v : E2) => ?_
    · change χ z * η z v v = 0; rw [show η z v v = 0 from pullOm_self _, mul_zero]
    change |χ z * η z v (X.j.J z v)| ≤ C * W.indicator (pullOm H.om B.u) z v (X.j.J z v)
    by_cases hzW : z ∈ W
    · have h1 := h.hol z hz v
      rw [J.Jtilde_apply] at h1
      have h2 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) B.u z : E2 →L[ℝ] E) (X.j.J z v) = X.d B.a z v • H.reeb (B.u z) + J.J (B.u z) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) B.u z : E2 →L[ℝ] E) v) := congrArg Prod.snd h1
      have h3 : ∀ η : Form E Q 2, pullOm η B.u z v (X.j.J z v) =
          η (B.u z) ![(mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) B.u z : E2 →L[ℝ] E) v, X.d B.a z v • H.reeb (B.u z) + J.J (B.u z) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) B.u z : E2 →L[ℝ] E) v)] := fun η => by
        rw [← h2]; exact (pullOm_apply _ _).trans (twoL_apply _ _ _)
      have h4 := hC (B.u z) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) B.u z : E2 →L[ℝ] E) v) (X.d B.a z v)
      rw [← h3, ← h3] at h4
      rw [abs_mul, indicator_of_mem hzW]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ1 z)).trans h4
    · rw [show χ z = 0 from if_neg hzW, zero_mul, abs_zero, indicator_of_notMem hzW]
      exact (mul_zero C).symm.le
  -- the conclusion
  have k4 : X.conn.surfaceIntegral (W.indicator (lamDens H.lam φ B.a B.u)) = X.conn.surfaceIntegral G + -1 * X.conn.surfaceIntegral fun z => χ z • η z := by
    rw [← surfaceIntegral_smul, ← surfaceIntegral_add i2 (i1.const_smul (-1))]
    refine surfaceIntegral_congr_finite (X := X.conn) F.finite_toSet fun z hz => ?_
    rw [hG1 z hz, neg_one_smul, add_neg_cancel_right]
  have k5 := (abs_le.1 k3).1
  change X.conn.surfaceIntegral (W.indicator (lamDens H.lam φ B.a B.u)) ≤ _
  rw [k4, k1]
  linarith

/-! ## 4. The periods at the levels -/

/-- The periodic orbits at the interfaces between the levels `i` and `i + 1`, read from above and from below. -/
theorem IsBuilding.labels_iface_floor {k : ℕ} {δ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ) {i : ℕ} (hi : i < B.top) :
    labels (B.negAll ∩ {x | B.floor x = i + 1}) B.orbit = labels (B.posAll ∩ {x | B.floor x = i}) B.orbit := by
  classical
  have h1 : ∀ z ∈ B.posAll ∩ {x | B.floor x = i}, ∃ z', B.IsIface z z' := fun z hz => hz.1.resolve_left fun h => by
    have h2 := hB.floor_pos z h
    have h3 : B.floor z = i := hz.2
    omega
  choose! g hg using h1
  have himg : g '' (B.posAll ∩ {x | B.floor x = i}) = B.negAll ∩ {x | B.floor x = i + 1} := by
    ext z'
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h3 : B.floor z = i := hz.2
      exact ⟨Or.inr ⟨z, hg z hz⟩, by rw [← h3]; exact (hg z hz).2⟩
    · rintro ⟨hz | ⟨z, hz⟩, h4⟩
      · have h2 := hB.floor_neg z' hz
        have h4 : B.floor z' = i + 1 := h4
        omega
      · have h4 : B.floor z' = i + 1 := h4
        have h5 : z ∈ B.posAll ∩ {x | B.floor x = i} := ⟨Or.inr ⟨z', hz⟩, by have := hz.2; change B.floor z = i; omega⟩
        exact ⟨z, h5, Sym2.congr_right.1 (X.disjoint _ (hg z h5).1 _ hz.1 z (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))⟩
  rw [← himg]
  refine labels_image (fun z hz w hw e => ?_) fun z hz => (hB.orbit_iface _ _ (hg z hz)).symm
  have h2 := X.disjoint _ (hg z hz).1 _ (hg w hw).1 (g z) (Sym2.mem_mk_right _ _) (e ▸ Sym2.mem_mk_right _ _)
  rw [← e] at h2
  exact Sym2.congr_left.1 h2

/-- **The periods at the positive punctures of the level `i`** are bounded by those at the free positive punctures and the area above the level. -/
theorem IsPubBuilding.period_floor_le (h : B.IsPubBuilding J) (hn : 2 ≤ n) (δ : WeightSequence J) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (q : Q) (v : E) (r : ℝ), |dForm H.lam q ![v, r • H.reeb q + J.J q v]| ≤ C * H.om q ![v, r • H.reeb q + J.J q v]) :
    ∀ d i, i + d = B.top → totalPeriod (labels (B.posAll ∩ {x | B.floor x = i}) B.orbit) ≤ totalPeriod (labels B.pos B.orbit) + C * B.partArea {x | i < B.floor x} := by
  have hB := h.isBuilding hn δ
  have hδ := (δ.δ 0).pos
  have hcl : ∀ S : Set ℕ, IsClopen {x | B.floor x ∈ S} := fun S => ⟨⟨h.floor_const Sᶜ⟩, h.floor_const S⟩
  intro d
  induction d with
  | zero =>
    intro i hi
    have h1 : B.posAll ∩ {x | B.floor x = i} ⊆ B.pos := fun z hz => hz.1.resolve_right fun ⟨z', h'⟩ => by
      have h2 := h.floor_le z'
      have h3 : B.floor z = i := hz.2
      have h4 := h'.2
      omega
    have h2 := (hB.partArea_nonneg le_rfl hδ (hcl (Ioi i))).1
    exact (totalPeriod_labels_mono h.finite_pos h1 _).trans (le_add_of_nonneg_right (mul_nonneg hC0 h2))
  | succ d ih =>
    intro i hi
    have h1 := ih (i + 1) (by omega)
    have h2 := (abs_le.1 (hB.abs_totalPeriod_sub_le hC le_rfl hδ (hcl {i + 1}) fun x _ hx _ v => h.hol x hx v)).1
    have h3 := hB.partArea_union le_rfl hδ (hcl {i + 1}) (hcl (Ioi (i + 1))) (disjoint_left.2 fun x hx hx' => by
      have a1 : B.floor x = i + 1 := hx
      have a2 : i + 1 < B.floor x := hx'
      omega)
    have h4 : {x | B.floor x ∈ ({i + 1} : Set ℕ)} ∪ {x | B.floor x ∈ Ioi (i + 1)} = {x | i < B.floor x} := by
      ext x
      change B.floor x = i + 1 ∨ i + 1 < B.floor x ↔ i < B.floor x
      omega
    rw [h4] at h3
    have h5 := congrArg totalPeriod (hB.labels_iface_floor (i := i) (by omega))
    change -(C * B.partArea {x | B.floor x = i + 1}) ≤ totalPeriod (labels (B.posAll ∩ {x | B.floor x = i + 1}) B.orbit) - totalPeriod (labels (B.negAll ∩ {x | B.floor x = i + 1}) B.orbit) at h2
    change B.partArea {x | i < B.floor x} = B.partArea {x | B.floor x = i + 1} + B.partArea {x | i + 1 < B.floor x} at h3
    rw [h3, mul_add, ← h5]
    linarith

end BuildingData

/-! ## 5. The bound of the energy -/

/-- **The energy is bounded by the area and the periods at the free positive punctures**, [BEHWZ], Proposition 5.13, for stable holomorphic buildings of any height: there is a constant `C`, which depends on `(λ, ω)` and `J` only, with
`E ≤ A + T + C A`, if the area is at most `A` and `T` is the sum of the periods at the free positive punctures. -/
theorem exists_energyLE_bound (hn : 2 ≤ n) (δ : WeightSequence J) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : NodedSurface) (B : BuildingData H X), B.IsPubBuilding J → ∀ A : ℝ, X.surfaceIntegral (pullOm H.om B.u) ≤ A →
    B.EnergyLE (A + totalPeriod (labels B.pos B.orbit) + C * A) := by
  obtain ⟨C, hC0, hC⟩ := J.exists_dlam_le
  refine ⟨C, hC0, fun X B h A hA i hi φ hφ => ?_⟩
  have hB := h.isBuilding hn δ
  have hδ := (δ.δ 0).pos
  have hcl : ∀ S : Set ℕ, IsClopen {x | B.floor x ∈ S} := fun S => ⟨⟨h.floor_const Sᶜ⟩, h.floor_const S⟩
  have h1 := h.lamEnergy_le hn δ hC (hcl {i}) hφ
  have h2 := h.period_floor_le hn δ hC0 hC (B.top - i) i (by omega)
  have h3 := hB.partArea_union le_rfl hδ (hcl {i}) (hcl (Ioi i)) (disjoint_left.2 fun x hx hx' => by
    have a1 : B.floor x = i := hx
    have a2 : i < B.floor x := hx'
    omega)
  have h4 := hB.partArea_mono le_rfl hδ ((hcl {i}).union (hcl (Ioi i))) isClopen_univ (subset_univ _)
  have h5 : B.partArea univ = X.surfaceIntegral (pullOm H.om B.u) := by rw [BuildingData.partArea, indicator_univ]
  change X.surfaceIntegral ({x | B.floor x = i}.indicator (lamDens H.lam φ B.a B.u)) ≤ totalPeriod (labels (B.posAll ∩ {x | B.floor x = i}) B.orbit) + C * B.partArea {x | B.floor x = i} at h1
  change _ = B.partArea {x | B.floor x = i} + B.partArea {x | i < B.floor x} at h3
  have h6 := mul_le_mul_of_nonneg_left ((h3.symm.le.trans h4).trans (h5.le.trans hA)) hC0
  linarith

end Buildings

end SFT
