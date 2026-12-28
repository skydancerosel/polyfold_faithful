import SFT.Compactness.SmallArea
import SFT.Building.EnergyBound

/-!
# Points for the gradient in a building

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), Lemma 5.11 and Lemma 10.7. The text adds pairs of marked points to a sequence of curves until the gradient is bounded in the hyperbolic metric. The statement here is on one building, and the argument is ours.

* `IsCurveBuilding.lamMeasure_le`: the `λ`-energy of a disc without punctures is at most the energy of the building.
* **`exists_gradient_bound_building`**: a disc without punctures whose `ω`-area on `D(1/2)` is less than `ħ` has `|d(F ∘ φ⁻¹)(0)| ≤ C`.
* **`exists_points_gradient_bound`**: there are `K` and `C`, which depend on `J` and `Λ` only, such that each building of energy at most `Λ`, of any height, has at most `K` points, none of them special, with `|d(F ∘ φ⁻¹)(0)| ≤ C` for all holomorphic discs `φ⁻¹ : 𝔻 → S` which avoid the special points and these points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit

noncomputable section

namespace SFT

/-! ## 1. Sums of densities -/

section Dens

variable {m : ℕ} {X : NodalSurface m} {σ τ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} {x : X.S}

theorem densBd_zero : DensBd X (fun _ => 0) x := by
  have e : X.areaDens x (fun _ => (0 : E2 →L[ℝ] E2 →L[ℝ] ℝ)) = fun _ => 0 := funext fun y => by simp [NodalSurface.areaDens]
  exact ⟨1, 0, one_pos, le_rfl, Eventually.of_forall fun y => by rw [e]; exact ⟨continuousAt_const, by simp⟩⟩

theorem DensBd.sub (h : DensBd X σ x) (h' : DensBd X τ x) : DensBd X (fun z => σ z - τ z) x := by
  obtain ⟨γ, C, h1, h2, h3⟩ := h
  obtain ⟨γ', C', h1', h2', h3'⟩ := h'
  refine ⟨min γ γ', C + C', lt_min h1 h1', add_nonneg h2 h2', ?_⟩
  have e : X.areaDens x (fun z => σ z - τ z) = fun y => X.areaDens x σ y - X.areaDens x τ y := funext fun y => by
    simp only [NodalSurface.areaDens, _root_.sub_apply]; ring
  rw [e]
  filter_upwards [h3, h3', nhdsWithin_le_nhds (ball_mem_nhds (extChartAt 𝓘(ℝ, E2) x x) one_pos), self_mem_nhdsWithin] with y a1 a2 a3 a4
  have b0 : 0 < ‖y - extChartAt 𝓘(ℝ, E2) x x‖ := norm_pos_iff.2 (sub_ne_zero.2 a4)
  have b1 : ‖y - extChartAt 𝓘(ℝ, E2) x x‖ ≤ 1 := (mem_ball_iff_norm.1 a3).le
  refine ⟨a1.1.sub a2.1, (abs_sub _ _).trans ?_⟩
  rw [add_mul]
  refine add_le_add (a1.2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge b0 b1 ?_) h2)) (a2.2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge b0 b1 ?_) h2'))
  · linarith [min_le_left γ γ']
  · linarith [min_le_right γ γ']

end Dens

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {X : NodedSurface} {B : BuildingData H X}

/-! ## 2. The `λ`-energy as a measure -/

theorem lamDens_self (lam : Form E Q 1) (φ : ℝ → ℝ) (a : X.S → ℝ) (u : X.S → Q) (y : X.S) (v : E2) : lamDens lam φ a u y v v = 0 := by rw [lamDens_apply]; ring

/-- The density of the `λ`-energy at a point near which the map is smooth. -/
theorem densBd_lamDens [Nonempty X.S] {φ : ℝ → ℝ} (hφ : IsEnergyDensity φ) {a : X.S → ℝ} {u : X.S → Q} {x : X.S} (ha : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ a z) (hu : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u z) :
    DensBd X.conn (lamDens H.lam φ a u) x := by
  have : Nonempty Q := ⟨u x⟩
  obtain ⟨m, e, he, he', he''⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := Q)
  obtain ⟨A, hA1, hA2⟩ := exists_global_prim H.smooth_lam (IsProperEmbedding.of_compactSpace he he'.injective he'' : IsProperEmbedding E e)
  obtain ⟨ψ, p1, p2, p3, -⟩ := hφ.exists_prim
  have h1 : ∀ z, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ a z → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) 1 (fun y => ψ (a y)) z := fun z hz => (p1.contMDiff _).comp z (hz.of_le (by simp))
  have h2 : ∀ z, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u z → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 1 (fun y => e (u y)) z := fun z hz => ((he.of_le (by simp)) _).comp z (hz.of_le (by simp))
  have d1 : DensBd X.conn (X.conn.areaHPull (mulPrim A) fun y => (ψ (a y), e (u y))) x := densBd_hpull_of_contMDiffAt (X := X.conn) ((h1 x ha.self_of_nhds).prodMk_space (h2 x hu.self_of_nhds))
  have d2 : DensBd X.conn (fun z => ψ (a z) • pullOm (dForm H.lam) u z) x := (NodedSurface.densBd_smooth H.smooth_lam.dForm (hu.self_of_nhds.of_le (by simp))).smul_fun (nhdsWithin_le_nhds (ha.mono fun z hz => (h1 z hz).continuousAt)) fun z => by
    rw [abs_of_nonneg (p3 _).1]; exact (p3 _).2
  refine (d1.sub d2).congr (nhdsWithin_le_nhds ?_)
  filter_upwards [ha, hu] with z hz hz'
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have h3 := hpull_mulPrim (X := X.conn) (A := A) ((h1 z hz).mdifferentiableAt one_ne_zero) ((h2 z hz').mdifferentiableAt one_ne_zero) v w
  have hud := hz'.mdifferentiableAt (by simp)
  have h4 : ∀ v, A.lam (e (u z)) (X.conn.areaMD (fun y => e (u y)) z v) = pullLam H.lam u z v := fun v => by
    have h5 : X.conn.areaMD (fun y => e (u y)) z v = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) e (u z) : E →L[ℝ] EuclideanSpace ℝ (Fin m)) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u z : E2 →L[ℝ] E) v) :=
      DFunLike.congr_fun (mfderiv_comp z ((he _).mdifferentiableAt (by simp)) hud) v
    exact (congrArg (A.lam (e (u z))) h5).trans ((hA1 _ _).trans (oneL_apply _ _).symm)
  have h6 : ∀ v, X.conn.areaMD (fun y => ψ (a y)) z v = φ (a z) * dReal a z v := fun v => by
    have h7 := (p2 (a z)).hasFDerivAt.hasMFDerivAt.comp z (hz.mdifferentiableAt (by simp)).hasMFDerivAt
    have h8 : X.conn.areaMD (fun y => ψ (a y)) z = ((ContinuousLinearMap.id ℝ ℝ).smulRight (φ (a z))).comp (dReal a z) := h7.mfderiv
    rw [h8]; simp [mul_comm]
  have h9 : X.conn.areaHPull A (fun y => e (u y)) z v w = pullOm (dForm H.lam) u z v w := congrArg (fun T : E2 →L[ℝ] E2 →L[ℝ] ℝ => T v w) (hA2 (X := X.conn) hud).symm
  have h10 : X.conn.areaHPull (mulPrim A) (fun y => (ψ (a y), e (u y))) z v w = φ (a z) * dReal a z v * pullLam H.lam u z w - φ (a z) * dReal a z w * pullLam H.lam u z v + ψ (a z) * pullOm (dForm H.lam) u z v w :=
    h3.trans (congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· * ·) (h6 v) (h4 w)) (congrArg₂ (· * ·) (h6 w) (h4 v))) (congrArg (ψ (a z) * ·) h9))
  refine Eq.trans ?_ (congrArg (· - ψ (a z) * pullOm (dForm H.lam) u z v w) h10.symm)
  refine (lamDens_apply (S := X.S) _ _ _ _ _ _ _).trans ?_
  ring

namespace BuildingData.IsCurveBuilding

variable (h : B.IsCurveBuilding J)
include h

/-- At a puncture `|a| → ∞`. -/
theorem eventually_lt_abs (hn : 2 ≤ n) (δ : WeightSequence J) {x : X.S} (hx : x ∈ B.punct) (R : ℝ) : ∀ᶠ y in 𝓝[≠] x, R < |B.a y| := by
  obtain ⟨P, hP⟩ := h.exists_orbit hx
  have hv := h.eventually_cylHol x
  have key : ∀ {ε : ℝ}, IsEndSign ε → X.HasEnd 3 ((δ.δ 0).δ (some P)) ε P.1 B.a B.u x → ∀ᶠ y in 𝓝[≠] x, R < |B.a y| := fun {ε} hε hE => by
    filter_upwards [(tendsto_atTop_of_hasEnd hε le_rfl ((δ.δ 0).pos _).le (hv.mono fun y hy => hy.smooth_a.continuousAt) (hv.mono fun y hy => hy.smooth_u.continuousAt) hE).eventually_gt_atTop R] with y hy
    refine hy.trans_le ((le_abs_self _).trans ?_)
    rcases hε with rfl | rfl <;> simp
  rcases hx with hx | hx
  · exact key (Or.inl rfl) (h.hasEnd_pos hn δ hx hP)
  · exact key (Or.inr rfl) (h.hasEnd_neg hn δ hx hP)

/-- **The form of the `λ`-energy of an open and closed part is integrable.** -/
theorem surfIntegrable_lamDens [Nonempty X.S] (hn : 2 ≤ n) (δ : WeightSequence J) {φ : ℝ → ℝ} (hφ : IsEnergyDensity φ) {W : Set X.S} (hW : IsClopen W) : SurfIntegrable X.conn (W.indicator (lamDens H.lam φ B.a B.u)) := by
  refine surfIntegrable_of_density_le (X := X.conn) (fun z v => ?_) fun x => ?_
  · by_cases hz : z ∈ W
    · exact (congrArg (fun T : E2 →L[ℝ] E2 →L[ℝ] ℝ => T v v) (indicator_of_mem hz _)).trans (lamDens_self (X := X) _ _ _ _ _ _)
    · exact congrArg (fun T : E2 →L[ℝ] E2 →L[ℝ] ℝ => T v v) (indicator_of_notMem hz _)
  by_cases hx : x ∈ B.punct
  · obtain ⟨R, hR⟩ := hφ.compact.isBounded.subset_closedBall 0
    refine densBd_zero.congr ((h.eventually_lt_abs hn δ hx R).mono fun z hz => ?_)
    have h1 : φ (B.a z) = 0 := by
      by_contra hne
      have := hR (subset_tsupport φ hne)
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
      linarith
    have h2 : lamDens H.lam φ B.a B.u z = 0 := by rw [lamDens, h1, zero_smul]
    by_cases hzW : z ∈ W
    · rw [indicator_of_mem hzW, h2]
    · rw [indicator_of_notMem hzW]
  by_cases hxW : x ∈ W
  · have h1 := h.finite_punct.isClosed.isOpen_compl.mem_nhds hx
    refine (densBd_lamDens (H := H) hφ (Filter.Eventually.mono h1 h.smooth_a) (Filter.Eventually.mono h1 h.smooth_u)).congr (nhdsWithin_le_nhds ?_)
    exact Filter.Eventually.mono (hW.isOpen.mem_nhds hxW) fun z hz => indicator_of_mem hz _
  · refine densBd_zero.congr (nhdsWithin_le_nhds ?_)
    exact Filter.Eventually.mono (hW.isClosed.isOpen_compl.mem_nhds hxW) fun z hz => indicator_of_notMem hz _

/-- **The `λ`-energy of a disc is at most the energy of the building.** -/
theorem lintegral_gradDens_le (hn : 2 ≤ n) (hH : H.IsNondegenerate) {Λ : ℝ} (hΛ : B.EnergyLE Λ) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart X.j φ) (ht : ball 0 1 ⊆ φ.target) (hp : ∀ z ∈ ball (0 : ℂ) 1, φ.symm z ∉ B.punct)
    {f : ℝ → ℝ} (hf : IsEnergyDensity f) : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (gradDens f (fun z => B.a (φ.symm z)) z) ≤ ENNReal.ofReal Λ := by
  obtain ⟨δ⟩ := exists_weightSequence J hH
  have hne : Nonempty X.S := ⟨φ.symm 0⟩
  let _ : MeasurableSpace X.conn.S := borel X.conn.S
  have _ : BorelSpace X.conn.S := ⟨rfl⟩
  set i := B.floor (φ.symm 0) with hi
  set W : Set X.S := {x | B.floor x = i} with hW
  have hWc : IsClopen W := h.floor_const.isClopen_fiber i
  have hball : ∀ z ∈ ball (0 : ℂ) 1, φ.symm z ∈ W := fun z hz => by
    have h1 : IsPreconnected (φ.symm '' ball 0 1) := (convex_ball (0 : ℂ) 1).isPreconnected.image _ (φ.continuousOn_symm.mono ht)
    exact h.floor_const.apply_eq_of_isPreconnected h1 ⟨z, hz, rfl⟩ ⟨0, mem_ball_self one_pos, rfl⟩
  set σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ := W.indicator (lamDens H.lam f B.a B.u) with hσ
  have e1 : ∀ (x : X.S) (a : E2), σ x a a = 0 := fun x a => by
    by_cases hx : x ∈ W
    · rw [hσ, indicator_of_mem hx, lamDens_self]
    · rw [hσ, indicator_of_notMem hx]; rfl
  have e2 : ∀ z ∉ B.punct, ∀ v : E2, 0 ≤ σ z v (X.j.J z v) := fun z hz v => by
    by_cases hx : z ∈ W
    · rw [hσ, indicator_of_mem hx]; exact SFT.Compactness.lamDens_nonneg hf.nonneg (h.hol z hz v)
    · rw [hσ, indicator_of_notMem hx]; exact le_rfl
  have h2 : X.surfaceIntegral σ ≤ Λ := by
    have h3 := hΛ i (h.floor_le _) f hf
    have h4 : 0 ≤ X.surfaceIntegral (pullOm H.om B.u) := surfaceIntegral_nonneg (X := X.conn) (N := B.punct) (fun _ a => pullOm_self a) h.finite_punct fun z hz v => om_nonneg_of_hol (h.hol z hz v)
    linarith
  have h5 : SFT.Compactness.formMeasure X.conn σ univ ≤ ENNReal.ofReal Λ := by
    refine (SFT.Compactness.formMeasure_univ (X := X.conn) e1 h.finite_punct e2 (h.surfIntegrable_lamDens hn δ hf hWc)).trans_le (ENNReal.ofReal_le_ofReal ?_)
    exact h2
  -- the density in the chart
  have hcur : IsPlaneCurve J (ball 0 1) (fun z => B.a (φ.symm z)) fun z => B.u (φ.symm z) := CylHol.isPlaneCurve hφ ht fun z hz => h.cylHol (hp z hz)
  have hd : ∀ z ∈ ball (0 : ℂ) 1, SFT.Compactness.dens σ φ z = gradDens f (fun z => B.a (φ.symm z)) z := fun z hz => by
    have k1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm z := (hφ.smooth_symm z (ht hz)).mdifferentiableAt (by simp)
    have k2 := (h.smooth_a _ (hp z hz)).mdifferentiableAt (by simp)
    have k3 := (h.smooth_u _ (hp z hz)).mdifferentiableAt (by simp)
    have k4 : ∀ v : ℂ, dReal B.a (φ.symm z) (SFT.Compactness.dInv φ z v) = fderiv ℝ (fun z => B.a (φ.symm z)) z v := fun v => by
      have k5 : HasFDerivAt (fun z => B.a (φ.symm z)) ((dReal B.a (φ.symm z)).comp (SFT.Compactness.dInv φ z)) z := (k2.hasMFDerivAt.comp z k1.hasMFDerivAt).hasFDerivAt
      have k6 : fderiv ℝ (fun z => B.a (φ.symm z)) z = (dReal B.a (φ.symm z)).comp (SFT.Compactness.dInv φ z) := HasFDerivAt.fderiv k5
      rw [k6]; rfl
    have k7 : ∀ v : ℂ, pullLam H.lam B.u (φ.symm z) (SFT.Compactness.dInv φ z v) = H.lam (B.u (φ.symm z)) ![dQ E (fun z => B.u (φ.symm z)) z v] := fun v => by
      have k8 : dQ E (fun z => B.u (φ.symm z)) z = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) B.u (φ.symm z) : E2 →L[ℝ] E).comp (SFT.Compactness.dInv φ z) := (k3.hasMFDerivAt.comp z k1.hasMFDerivAt).mfderiv
      rw [k8]; exact oneL_apply _ _
    have k9 : σ (φ.symm z) = lamDens H.lam f B.a B.u (φ.symm z) := indicator_of_mem (hball z hz) _
    rw [SFT.Compactness.dens, k9, lamDens_apply, k4, k4, k7, k7, gradDens, ← hcur.lam_eq hz]
  have hc : ContinuousOn (SFT.Compactness.dens σ φ) (ball 0 1) := (hcur.continuousOn_gradDens isOpen_ball hf.smooth.continuous).congr hd
  have h6 := SFT.Compactness.formMeasure_image (X := X.conn) (σ := σ) e1 h.finite_punct e2 hφ measurableSet_ball ht (hc.aemeasurable measurableSet_ball)
  refine le_trans (le_of_eq ?_) ((h6.symm.trans_le (measure_mono (subset_univ _))).trans h5)
  refine setLIntegral_congr_fun measurableSet_ball fun z hz => ?_
  exact congrArg ENNReal.ofReal ((congrArg abs (hd z hz)).trans (abs_of_nonneg (mul_nonneg (hf.nonneg _) (by positivity)))).symm

end BuildingData.IsCurveBuilding

/-! ## 3. The bound for the gradient -/

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Φ : Q → V}

/-- **Discs of small area in a building have bounded gradient.** The constants depend on `J`, on the embedding `Φ` and on `Λ` only. -/
theorem exists_gradient_bound_building (hn : 2 ≤ n) (hH : H.IsNondegenerate) (J : H.CompatibleJ) (hΦ : IsProperEmbedding E Φ) (Λ : ℝ) : ∃ ħ : ℝ, 0 < ħ ∧ ∃ C : ℝ, ∀ (X : NodedSurface) (B : BuildingData H X), B.IsCurveBuilding J → B.EnergyLE Λ →
    ∀ φ : OpenPartialHomeomorph X.S ℂ, HolChart X.j φ → ball 0 1 ⊆ φ.target → (∀ z ∈ ball (0 : ℂ) 1, φ.symm z ∉ B.punct) →
      ∫⁻ z in ball (0 : ℂ) (1 / 2), ENNReal.ofReal (SFT.Compactness.planeOm H.om (fun z => B.u (φ.symm z)) z) < ENNReal.ofReal ħ →
        ‖fderiv ℝ (ambC Φ (fun z => B.a (φ.symm z)) fun z => B.u (φ.symm z)) 0‖ ≤ C := by
  obtain ⟨ħ, hħ, C, hC⟩ := exists_gradient_bound_of_area J hΦ Λ
  exact ⟨ħ, hħ, C, fun X B hB hΛ φ hφ ht hp hA => hC _ _ (CylHol.isPlaneCurve hφ ht fun z hz => hB.cylHol (hp z hz)) (fun f hf => hB.lintegral_gradDens_le hn hH hΛ hφ ht hp hf) hA⟩

/-- **Finitely many points which bound the gradient.** There are `K` and `C`, which depend on `J`, `Φ` and `Λ` only, such that each holomorphic building of energy at most `Λ`, of any height and genus, has at most `K` points, none of them special, with the property: for every holomorphic disc `φ⁻¹ : 𝔻 → S` which avoids the special points and these points one has `|d(F ∘ φ⁻¹)(0)| ≤ C`. -/
theorem exists_points_gradient_bound (hn : 2 ≤ n) (hH : H.IsNondegenerate) (J : H.CompatibleJ) (hΦ : IsProperEmbedding E Φ) (Λ : ℝ) : ∃ (K : ℕ) (C : ℝ), ∀ (X : NodedSurface) (B : BuildingData H X), B.IsCurveBuilding J → B.EnergyLE Λ →
    ∃ T : Finset X.S, T.card ≤ K ∧ (∀ x ∈ T, x ∉ B.special) ∧ ∀ φ : OpenPartialHomeomorph X.S ℂ, HolChart X.j φ → ball 0 1 ⊆ φ.target → (∀ z ∈ ball (0 : ℂ) 1, φ.symm z ∉ B.special ∧ φ.symm z ∉ T) →
      ‖fderiv ℝ (ambC Φ (fun z => B.a (φ.symm z)) fun z => B.u (φ.symm z)) 0‖ ≤ C := by
  obtain ⟨ħ, hħ, C, hC⟩ := exists_gradient_bound_building hn hH J hΦ Λ
  obtain ⟨K, hK⟩ := SFT.Compactness.exists_points_meeting_large_discs_building hn hH hħ Λ
  refine ⟨K, C, fun X B hB hΛ => ?_⟩
  obtain ⟨T, hT, hTs, h⟩ := hK J X B hB hΛ
  exact ⟨T, hT, hTs, fun φ hφ ht hav => hC X B hB hΛ φ hφ ht (fun z hz hp => (hav z hz).1 (BuildingData.punct_subset_special hp)) (h φ hφ ht hav)⟩

end SFT
