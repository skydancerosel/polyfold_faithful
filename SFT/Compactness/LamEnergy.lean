import SFT.Building.EnergyBound

/-!
# The `λ`-energy of a part of a building and the periods at its positive punctures

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.3 and Proposition 5.13.

For a density `φ` with `∫ φ = 1` let `ψ(s) = ∫_{-∞}^s φ`.  Then `d(ψ(a) u^*λ) = φ(a) da ∧ u^*λ + ψ(a) u^*dλ`, and Stokes' theorem gives `∫_W φ(a) da ∧ u^*λ = T(W) - ∫_W ψ(a) u^*dλ`, where `T(W)` is the sum of the periods at the positive punctures in `W`.
As `|u^*dλ| ≤ C u^*ω`, the `λ`-energy and `T(W)` differ by at most `C ∫_W u^*ω`.  `IsPubBuilding.lamEnergy_le` is the upper bound of the energy; for the bound of the periods by the energy the other half is needed.

* **`IsPubBuilding.abs_lamEnergy_sub_le`**: `|∫_W φ(a) da ∧ u^*λ - T(W)| ≤ C ∫_W u^*ω`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {X : NodedSurface} {B : BuildingData H X}

/-- **The `λ`-energy of an open and closed part** differs from the sum of the periods at its positive punctures by at most `C ∫ u^*ω`. -/
theorem IsPubBuilding.abs_lamEnergy_sub_le (h : B.IsPubBuilding J) (hn : 2 ≤ n) (δ : WeightSequence J) {C : ℝ}
    (hC : ∀ (q : Q) (v : E) (r : ℝ), |dForm H.lam q ![v, r • H.reeb q + J.J q v]| ≤ C * H.om q ![v, r • H.reeb q + J.J q v]) {W : Set X.S} (hW : IsClopen W) {φ : ℝ → ℝ} (hφ : IsEnergyDensity φ) :
    |X.surfaceIntegral (W.indicator (lamDens H.lam φ B.a B.u)) - totalPeriod (labels (B.posAll ∩ W) B.orbit)| ≤ C * B.partArea W := by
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
  change |X.conn.surfaceIntegral (W.indicator (lamDens H.lam φ B.a B.u)) - _| ≤ _
  rw [k4, k1, add_sub_cancel_left, neg_one_mul, abs_neg]
  exact k3

end SFT.BuildingData
