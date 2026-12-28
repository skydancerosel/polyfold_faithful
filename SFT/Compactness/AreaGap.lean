import SFT.Compactness.BuildingCylinders
import SFT.Building.AreaZeroStable
import SFT.Compactness.UnstableCount
import SFT.Orbit.StraightenVary

/-!
# Spheres of small area with at most two special points

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.5 to 5.7 and 10.2.  A sphere without two of its points is a cylinder `ℝ × S¹`.  If its `ω`-area is small, the density of the area decays from the ends
of each finite part `(-R, R) × S¹`, with constants which do not depend on `R`; so the area is `0`.  The statement and the proof are ours.

* `exists_cylinder_gap`: a holomorphic cylinder over `ℝ × S¹` in a building, with small area, has area `0`.
* **`exists_sphere_gap`**: there is `ħ > 0`, which depends on `J` and the bound for the energy only, such that each unstable sphere of area less than `ħ` in a building has area `0`.
* **`isVertCyl_of_area_eq_zero`**: in a stable building an unstable component of area `0` is a trivial cylinder, and it has exactly two special points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

namespace SFT.Compactness

variable {N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {Φ : Q → RN N}

/-! ## 1. The whole cylinder -/

/-- **A holomorphic cylinder over `ℝ × S¹` with small area has area `0`.** -/
theorem exists_cylinder_gap (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (hΦ : IsProperEmbedding E Φ) (Λ : ℝ) :
    ∃ ħ : ℝ, 0 < ħ ∧ ∀ (X : NodedSurface) [MeasurableSpace X.S] [BorelSpace X.S] (B : BuildingData H X), B.IsCurveBuilding J → B.EnergyLE Λ →
      ∀ (z : X.S) (φ : OpenPartialHomeomorph X.S ℂ), X.IsHolChart φ z → φ.target = univ → (∀ p : ℝ × ℝ, X.polar φ p ∉ B.punct) → B.areaMeasure (range (X.polar φ)) < ENNReal.ofReal ħ → B.areaMeasure (range (X.polar φ)) = 0 := by
  obtain ⟨δ⟩ := exists_weightSelector (J := J) hN
  obtain ⟨ħ₁, hħ₁, C₁, hC₁⟩ := exists_gradient_bound_building hn hN J hΦ Λ
  obtain ⟨ħ₂, W, L, ν, μ, hħ₂, hW, hL, hν, -, key⟩ := exists_small_area_decay J hn hN hΦ δ Real.pi_pos (by linarith [Real.pi_pos]) (C₁ * (4 * Real.pi))
  obtain ⟨M, A, -, hA, key⟩ := key 0
  refine ⟨min ħ₁ ħ₂, lt_min hħ₁ hħ₂, fun X _ _ B hB hΛ z₀ φ hφ ht hav hsmall => ?_⟩
  -- the estimate for the part `(-r, r)`
  have hstep : ∀ r : ℝ, L ≤ r → B.areaMeasure (X.polar φ '' (Ioo (-r) r ×ˢ univ)) ≤ ENNReal.ofReal (A * Real.exp (-(ν * r))) := fun r hr => by
    set ρ : ℝ := Real.exp (2 * Real.pi * (2 * r)) with hρdef
    have hρ : 0 < ρ := Real.exp_pos _
    have hρ' : ((ρ⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 hρ).ne'
    set ψ := φ.trans (Homeomorph.mulLeft₀ _ hρ').toOpenPartialHomeomorph with hψdef
    have hψs : ∀ w, ψ.symm w = φ.symm (ρ * w) := fun w => by
      change φ.symm (((ρ⁻¹ : ℝ) : ℂ)⁻¹ * w) = _
      congr 2; push_cast; rw [inv_inv]
    have hψz : X.IsHolChart ψ z₀ := by
      have hsrc : ψ.source = φ.source := (OpenPartialHomeomorph.trans_source _ _).trans (inter_eq_left.2 fun _ _ => trivial)
      refine ⟨by rw [hsrc]; exact hφ.1, ?_, fun y hy => ?_⟩
      · change ((ρ⁻¹ : ℝ) : ℂ) * φ z₀ = 0
        rw [hφ.2.1, mul_zero]
      · rw [hsrc] at hy
        have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ y (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ y) := (hφ.2.2 y hy).1.hasMFDerivAt
        have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => ((ρ⁻¹ : ℝ) : ℂ) * w) (φ y) ((((ρ⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) :=
          (((hasFDerivAt_id (𝕜 := ℂ) (φ y)).const_mul ((ρ⁻¹ : ℝ) : ℂ)).restrictScalars ℝ).hasMFDerivAt
        have h3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ψ y ((((((ρ⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ y)) := h2.comp y h1
        refine ⟨h3.mdifferentiableAt, fun v => ?_⟩
        rw [h3.mfderiv]
        exact (congrArg (fun w : ℂ => ((ρ⁻¹ : ℝ) : ℂ) * w) ((hφ.2.2 y hy).2 v)).trans (mul_left_comm _ _ _)
    have hψ : HolChart X.j ψ := ⟨hψz.smooth, hψz.smooth_symm, fun y hy => (hψz.2.2 y hy).2⟩
    have hpol : ∀ p : ℝ × ℝ, X.polar ψ p = X.polar φ (p.1 - 2 * r, p.2) := fun p => by
      change ψ.symm (expPolar p) = φ.symm (expPolar _)
      rw [hψs]
      congr 1
      rw [hρdef, expPolar, expPolar, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hψt : ∀ w, w ∈ ψ.target := fun w => by rw [hψdef, OpenPartialHomeomorph.trans_target]; exact ⟨trivial, by rw [ht]; trivial⟩
    have hψr : ∀ p, X.polar ψ p ∈ range (X.polar φ) := fun p => ⟨_, (hpol p).symm⟩
    have hhol : ∀ x ∉ (range (X.polar φ))ᶜ, CylHol J.Jtilde X.j B.a B.u x := fun x hx => by
      obtain ⟨p, rfl⟩ := notMem_compl_iff.1 hx
      exact hB.cylHol (hav p)
    have hJ : IsJCyl J (cylI ((0 : ℝ) : WithBot ℝ) (cylTop True 0 (4 * r))) (fun p => B.a (X.polar ψ p)) fun p => B.u (X.polar ψ p) :=
      isJCyl_of_curveHol (fun p _ => (hhol _ fun h => h (hψr p)).strip (holStrip_polar hψz (hψt _))) (fun s t => by rw [NodedSurface.polar_add_one]) fun s t => by rw [NodedSurface.polar_add_one]
    have h1 := (key _ _ True (4 * r) (fun _ => by linarith) hJ (fun p _ => norm_fderiv_polar_le hΦ hhol (fun χ hχ hχt hχa => ?_) hψ fun p' _ => ⟨hψt _, fun h => h (hψr p')⟩) fun s _ => ?_).2 r (by linarith)
    · have h2 : X.polar φ '' (Ioo (-r) r ×ˢ univ) = X.polar ψ '' (Ioo r (3 * r) ×ˢ univ) := by
        ext y; constructor
        · rintro ⟨p, ⟨hp, -⟩, rfl⟩
          exact ⟨(p.1 + 2 * r, p.2), ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, mem_univ _⟩, by rw [hpol]; simp⟩
        · rintro ⟨p, ⟨hp, -⟩, rfl⟩
          exact ⟨(p.1 - 2 * r, p.2), ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, mem_univ _⟩, (hpol p).symm⟩
      rw [h2, hB.areaMeasure_polar hψ measurableSet_Ioo fun p _ => ⟨hψt _, by rw [hpol]; exact hav _⟩]
      refine le_trans ?_ h1
      refine (lintegral_mono_set (μ := volume) ?_).trans (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (le_abs_self _))
      exact fun p hp => ⟨hp.1.1, fun _ => by linarith [hp.1.2], hp.2⟩
    · -- the gradient
      have h3 : ball (0 : ℂ) (1 / 2) ⊆ χ.target := (ball_subset_ball (by norm_num)).trans hχt
      have hχa' : ∀ z ∈ ball (0 : ℂ) 1, χ.symm z ∈ range (X.polar φ) := fun z hz => notMem_compl_iff.1 (hχa z hz)
      refine hC₁ X B hB hΛ χ hχ hχt (fun z hz => by obtain ⟨p, hp⟩ := hχa' z hz; rw [← hp]; exact hav p) ?_
      rw [← hB.areaMeasure_image hχ measurableSet_ball h3]
      refine (measure_mono ?_).trans_lt (hsmall.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
      rintro _ ⟨z, hz, rfl⟩
      exact hχa' z (ball_subset_ball (by norm_num) hz)
    · refine (hB.lintegral_cylOm_le_window hψ fun p _ => ⟨hψt _, by rw [hpol]; exact hav _⟩).trans_lt ((measure_mono ?_).trans_lt (hsmall.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _))))
      rintro _ ⟨p, -, rfl⟩
      exact hψr p
  -- the limit `r → ∞`
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (A * Real.exp (-(ν * r)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => A * Real.exp (-(ν * r))) atTop (𝓝 (A * 0)) := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hν)).const_mul A
    rw [mul_zero] at h1
    simpa using ENNReal.tendsto_ofReal h1
  have hzero : ∀ k : ℕ, B.areaMeasure (X.polar φ '' (Ioo (-(k : ℝ)) k ×ˢ univ)) = 0 := fun k => by
    refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
    filter_upwards [eventually_ge_atTop L, eventually_ge_atTop (k : ℝ)] with r h1 h2
    exact (measure_mono (image_mono (prod_mono_left (Ioo_subset_Ioo (by linarith) h2)))).trans (hstep r h1)
  refine measure_mono_null ?_ (measure_iUnion_null hzero)
  rintro _ ⟨p, rfl⟩
  obtain ⟨k, hk⟩ := exists_nat_gt |p.1|
  exact mem_iUnion.2 ⟨k, p, ⟨⟨(abs_lt.1 hk).1, (abs_lt.1 hk).2⟩, mem_univ _⟩, rfl⟩

/-! ## 2. Spheres -/

/-- **Spheres of small area.**  There is `ħ > 0` such that a sphere of area less than `ħ` with at most two special points, in a building of energy at most `Λ`, has area `0`. -/
theorem exists_sphere_gap (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (Λ : ℝ) :
    ∃ ħ : ℝ, 0 < ħ ∧ ∀ (X : NodedSurface) [MeasurableSpace X.S] [BorelSpace X.S] (B : BuildingData H X), B.IsCurveBuilding J → B.EnergyLE Λ →
      ∀ x : X.S, SimplyConnectedSpace (connectedComponent x) → (B.special ∩ connectedComponent x).ncard ≤ 2 → B.areaMeasure (connectedComponent x) < ENNReal.ofReal ħ → B.areaMeasure (connectedComponent x) = 0 := by
  obtain ⟨m, Φ, hΦ⟩ := (inferInstance : HasProperEmbedding E Q).exists_emb
  obtain ⟨ħ, hħ, key⟩ := exists_cylinder_gap J hn hN hΦ Λ
  refine ⟨ħ, hħ, fun X _ _ B hB hΛ x hsc hcard hsmall => ?_⟩
  have hfin : (B.special ∩ connectedComponent x).Finite := hB.finite_special.subset inter_subset_left
  -- two points of the sphere, among them the special points
  obtain ⟨z, hz, z', hz', hne, hsub⟩ : ∃ z ∈ connectedComponent x, ∃ z' ∈ connectedComponent x, z ≠ z' ∧ B.special ∩ connectedComponent x ⊆ {z, z'} := by
    have hne : Nonempty X.S := ⟨x⟩
    have hinf : (connectedComponent x).Infinite := (infinite_off_discs (X := X.conn) (Classical.choice inferInstance) x).mono inter_subset_left
    obtain ⟨t, ht1, ht2, ht3⟩ := hinf.exists_superset_ncard_eq inter_subset_right hfin hcard
    obtain ⟨z, z', hne, rfl⟩ := ncard_eq_two.1 ht3
    exact ⟨z, ht2 (Or.inl rfl), z', ht2 (Or.inr rfl), hne, ht1⟩
  have hZ : connectedComponent z = connectedComponent x := (connectedComponent_eq hz).symm
  obtain ⟨φ, φ', hc⟩ := NodedSurface.exists_cylCoord (by rw [hZ]; exact hsc) (by rw [hZ]; exact hz') hne
  have hmem : ∀ p, X.polar φ p ∈ connectedComponent x \ {z, z'} := fun p => by
    have h1 : X.polar φ p ∈ φ.source := φ.map_target (hc.target ▸ mem_univ _)
    have h2 := h1
    rw [hc.source, hZ] at h2
    refine ⟨h2.1, fun h => h.elim (fun h3 => ?_) h2.2⟩
    have h4 : φ (X.polar φ p) = expPolar p := φ.right_inv (hc.target ▸ mem_univ _)
    rw [h3, hc.pos.2.1] at h4
    exact expPolar_ne_zero p h4.symm
  have h0 := key X B hB hΛ z φ hc.pos hc.target (fun p hp => (hmem p).2 (hsub ⟨BuildingData.punct_subset_special hp, (hmem p).1⟩))
    ((measure_mono (range_subset_iff.2 fun p => (hmem p).1)).trans_lt hsmall)
  refine measure_mono_null (t := range (X.polar φ) ∪ {z, z'}) (fun y hy => ?_) (measure_union_null h0 ((toFinite ({z, z'} : Set X.S)).measure_zero _))
  by_cases h1 : y ∈ ({z, z'} : Set X.S)
  · exact Or.inr h1
  · have h2 : y ∈ φ.source := by rw [hc.source, hZ]; exact ⟨hy, fun h => h1 (Or.inr h)⟩
    have h3 : φ y ≠ 0 := fun h3 => h1 (Or.inl (φ.injOn h2 hc.pos.1 (h3.trans hc.pos.2.1.symm)))
    exact Or.inl ⟨SFT.logP (φ y), by change φ.symm (expPolar _) = y; rw [SFT.expPolar_logP h3, φ.left_inv h2]⟩

/-- **An unstable component of area `0` is a trivial cylinder**, in a building whose unstable components are not constant (Stab 2 of 7.2); in particular it has exactly two special points. -/
theorem isVertCyl_of_area_eq_zero {X : NodedSurface} [MeasurableSpace X.S] [BorelSpace X.S] {B : BuildingData H X} (hB : B.IsCurveBuilding J) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (hst : ∀ x, B.IsConstOn x → ¬ B.IsUnstable x)
    {x : X.S} (hu : B.IsUnstable x) (h0 : B.areaMeasure (connectedComponent x) = 0) : B.IsVertCyl x ∧ (B.special ∩ connectedComponent x).ncard = 2 := by
  obtain ⟨δ⟩ := exists_weightSequence J hN
  have hne : Nonempty X.S := ⟨x⟩
  have hC : IsClopen (connectedComponent x) := ⟨isClosed_connectedComponent, p1ut_isOpen_comp X.conn x⟩
  have h1 : B.area x ≤ 0 := by
    rw [hB.areaMeasure_clopen hn hN hne hC] at h0
    exact ENNReal.ofReal_eq_zero.1 h0
  have h2 : B.area x = 0 := le_antisymm h1 (hB.area_nonneg x)
  have h3 := (hB.const_or_cyl hn δ hu h2).resolve_left fun h => hst x h hu
  have h5 := h3
  obtain ⟨-, z, hz, z', hz', h4, -⟩ := h5
  exact ⟨h3, by rw [h4, ncard_pair (hB.pos_ne_neg hn δ hz hz')]⟩

end SFT.Compactness
