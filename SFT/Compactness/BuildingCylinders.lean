import SFT.Compactness.AreaCylinder
import SFT.Compactness.BuildingGradient
import SFT.Compactness.CylinderClass

/-!
# Holomorphic cylinders in a building which avoid the added points

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.7, 10.2.1 and 10.2.3.

For a holomorphic building of energy at most `Λ` there is a set `T` of points, whose number depends on `J` and `Λ` only, such that the gradient is bounded on discs which avoid `T` and the special points, and such that on each holomorphic cylinder which avoids them the
map is near one trivial cylinder or one point, with exponential decay from the ends and with constants which depend on `J` and `Λ` only.

* `norm_fderiv_polar_le`: the gradient in the coordinates `(s, t)` of a cylinder, from the gradient on discs.
* **`exists_points_cylinder_decay`**: the statement above.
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

/-- The affine map `p ↦ -2π((p - p₀)_1 + i (p - p₀)_2)`. -/
def polarAff (p₀ p : ℝ × ℝ) : ℂ := (-2 * Real.pi : ℝ) • Complex.equivRealProdCLM.symm (p - p₀)

theorem exp_polarAff (p₀ p : ℝ × ℝ) : Complex.exp (-2 * Real.pi * ((p₀.1 : ℂ) + p₀.2 * Complex.I) + polarAff p₀ p) = expPolar p := by
  rw [expPolar, polarAff]
  congr 1
  simp only [Complex.equivRealProdCLM_symm_apply, Prod.fst_sub, Prod.snd_sub, Complex.real_smul]
  push_cast; ring

theorem hasFDerivAt_polarAff (p₀ : ℝ × ℝ) : HasFDerivAt (polarAff p₀) ((-2 * Real.pi : ℝ) • (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) p₀ := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) (p - p₀)) (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) p₀ := by
    have := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp p₀ ((hasFDerivAt_id p₀).sub_const p₀)
    rwa [ContinuousLinearMap.comp_id] at this
  exact h1.const_smul (-2 * Real.pi : ℝ)

theorem norm_polarAff_fderiv_le : ‖(-2 * Real.pi : ℝ) • (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖ ≤ 4 * Real.pi := by
  have h1 : ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun p => by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h2 : |p.1| ≤ ‖p‖ := norm_fst_le p
    have h3 : |p.2| ≤ ‖p‖ := norm_snd_le p
    change |p.1| + |p.2| ≤ _
    linarith
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos]
  nlinarith [Real.pi_pos]

/-- **The gradient on a cylinder** in the coordinates `(s, t)`, if the gradient is bounded at the centres of the discs which avoid a set `P`, and the cylinder avoids `P`. -/
theorem norm_fderiv_polar_le (hΦ : IsProperEmbedding E Φ) {X : NodedSurface} {a : X.S → ℝ} {u : X.S → Q} {P : Set X.S} {C : ℝ} (hhol : ∀ x ∉ P, CylHol J.Jtilde X.j a u x)
    (hC : ∀ φ : OpenPartialHomeomorph X.S ℂ, HolChart X.j φ → ball 0 1 ⊆ φ.target → (∀ z ∈ ball (0 : ℂ) 1, φ.symm z ∉ P) → ‖fderiv ℝ (ambC Φ (fun z => a (φ.symm z)) fun z => u (φ.symm z)) 0‖ ≤ C)
    {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart X.j φ) {p₀ : ℝ × ℝ} (h : ∀ p : ℝ × ℝ, |p.1 - p₀.1| < 1 → expPolar p ∈ φ.target ∧ X.polar φ p ∉ P) :
    ‖fderiv ℝ (fun p => ((a (X.polar φ p), Φ (u (X.polar φ p))) : Tgt N)) p₀‖ ≤ C * (4 * Real.pi) := by
  have hπ := Real.pi_pos
  set b : ℂ := -2 * Real.pi * ((p₀.1 : ℂ) + p₀.2 * Complex.I) with hb
  set ψ := φ.trans (expDisc b) with hψ
  have hψs : ∀ z, ψ.symm z = φ.symm (Complex.exp (b + z)) := fun z => congrArg φ.symm (expDisc_symm b z)
  -- the points of the disc
  have hpt : ∀ z ∈ ball (0 : ℂ) 1, ∃ p : ℝ × ℝ, |p.1 - p₀.1| < 1 ∧ expPolar p = Complex.exp (b + z) := fun z hz => by
    refine ⟨(p₀.1 - z.re / (2 * Real.pi), p₀.2 - z.im / (2 * Real.pi)), ?_, ?_⟩
    · have h1 := (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)
      rw [sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_lt_iff₀ (by positivity)]
      linarith [Real.pi_gt_three]
    · rw [← exp_polarAff p₀]
      congr 2
      have hc : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hπ.ne'
      conv_rhs => rw [← Complex.re_add_im z]
      simp only [polarAff, Complex.equivRealProdCLM_symm_apply, Prod.fst_sub, Prod.snd_sub, Complex.real_smul]
      push_cast
      field_simp
      ring
  have ht : ball 0 1 ⊆ ψ.target := fun z hz => by
    obtain ⟨p, h1, h2⟩ := hpt z hz
    rw [hψ, OpenPartialHomeomorph.trans_target]
    refine ⟨ball_subset_expDisc b hz, ?_⟩
    change (expDisc b).symm z ∈ φ.target
    rw [expDisc_symm, ← h2]; exact (h p h1).1
  have hP : ∀ z ∈ ball (0 : ℂ) 1, ψ.symm z ∉ P := fun z hz => by
    obtain ⟨p, h1, h2⟩ := hpt z hz
    rw [hψs, ← h2]; exact (h p h1).2
  have hψh : HolChart X.j ψ := HolChart.expDisc hφ b
  have hcur : IsPlaneCurve J (ball 0 1) (fun z => a (ψ.symm z)) fun z => u (ψ.symm z) := CylHol.isPlaneCurve hψh ht fun z hz => hhol _ (hP z hz)
  have h1 := (hcur.differentiableAt_ambC hΦ isOpen_ball (mem_ball_self one_pos)).hasFDerivAt
  have e0 : polarAff p₀ p₀ = 0 := by rw [polarAff, sub_self, map_zero, smul_zero]
  rw [← e0] at h1
  have h2 := h1.comp p₀ (hasFDerivAt_polarAff p₀)
  have e1 : (ambC Φ (fun z => a (ψ.symm z)) fun z => u (ψ.symm z)) ∘ polarAff p₀ = fun p => ((a (X.polar φ p), Φ (u (X.polar φ p))) : Tgt N) := funext fun p => by
    have e2 : ψ.symm (polarAff p₀ p) = X.polar φ p := by rw [hψs, hb, exp_polarAff]; rfl
    simp only [comp_apply, ambC, e2]
  rw [e1] at h2
  rw [h2.fderiv, e0]
  have h3 := hC ψ hψh ht hP
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h3 norm_polarAff_fderiv_le (norm_nonneg _) ((norm_nonneg _).trans h3))

/-- **Points for the cylinders of a building.**  Let `Λ` be given, weights `δ` at the periodic orbits, and `μ₀ < 2π`.  There are `K`, `B`, `L`, rates `ν > 0` and `μ(P, ±) > δ(P)`, and constants `M(S₀)`, `A(S₀)` such that each holomorphic building of energy at most `Λ`, of any height and
genus, has at most `K` points, none of them special, with the properties:
* at the centre of each holomorphic disc which avoids the special points and these points the gradient is at most `B`;
* on each holomorphic cylinder `(s, t) ↦ φ⁻¹(e^{-2π(s + it)})` over `(S₀, R - S₀)` or `(S₀, ∞)` which avoids them, the map differs from one trivial cylinder over a periodic orbit of period at most `B`, or from one point, by at most `M e^{-μ d}`, with three derivatives, where `d` is the
  distance from the ends, and the `ω`-area at distance at least `s` from the ends is at most `A e^{-ν s}`. -/
theorem exists_points_cylinder_decay (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (hΦ : IsProperEmbedding E Φ) (δ : WeightSelector J) {μ₀ : ℝ} (h0 : 0 < μ₀) (h2 : μ₀ < 2 * Real.pi) (Λ : ℝ) :
    ∃ (K : ℕ) (B L ν : ℝ) (μ : orbits H → Bool → ℝ) (M A : ℝ → ℝ), 0 < L ∧ 0 < ν ∧ (∀ P b, δ.δ (some P) < μ P b) ∧ (∀ S₀, 0 ≤ M S₀ ∧ 0 ≤ A S₀) ∧
      ∀ (X : NodedSurface) [MeasurableSpace X.S] [BorelSpace X.S] (C : BuildingData H X), C.IsCurveBuilding J → C.EnergyLE Λ → ∃ T : Finset X.S, T.card ≤ K ∧ (∀ x ∈ T, x ∉ C.special) ∧
        (∀ φ : OpenPartialHomeomorph X.S ℂ, HolChart X.j φ → ball 0 1 ⊆ φ.target → (∀ z ∈ ball (0 : ℂ) 1, φ.symm z ∉ C.special ∧ φ.symm z ∉ T) → ‖fderiv ℝ (ambC Φ (fun z => C.a (φ.symm z)) fun z => C.u (φ.symm z)) 0‖ ≤ B) ∧
        ∀ (z : X.S) (φ : OpenPartialHomeomorph X.S ℂ), X.IsHolChart φ z → ∀ (S₀ : ℝ) (fin : Prop) (R : ℝ), (fin → 2 * S₀ + 2 * L ≤ R) →
          (∀ p : ℝ × ℝ, p.1 ∈ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) → expPolar p ∈ φ.target ∧ X.polar φ p ∉ C.special ∧ X.polar φ p ∉ T) →
          ((∃ P : orbits H, P.1.T ≤ B ∧ ∃ (b : Bool) (c m : ℝ), DecaysBoth (S₀ + L) (M S₀) (μ P b) fin R (fun p => ((C.a (X.polar φ p), Φ (C.u (X.polar φ p))) : Tgt N)) (stdEnd (loopR (Φ ∘ (rep P.1).1)) (sgn b * P.1.T) (sgnK b P.1.k) c m)) ∨
            ∃ (c : ℝ) (q : Q), DecaysBoth (S₀ + L) (M S₀) μ₀ fin R (fun p => ((C.a (X.polar φ p), Φ (C.u (X.polar φ p))) : Tgt N)) fun _ => (c, Φ q)) ∧
          ∀ s, S₀ + L ≤ s → ∫⁻ p in {p : ℝ × ℝ | s < p.1 ∧ (fin → p.1 < R - s) ∧ p.2 ∈ Ioc (0 : ℝ) 1}, ENNReal.ofReal |cylOm H (fun p => C.u (X.polar φ p)) p| ≤ ENNReal.ofReal (A S₀ * Real.exp (-(ν * s))) := by
  obtain ⟨ħ₁, hħ₁, C₁, hC₁⟩ := exists_gradient_bound_building hn hN J hΦ Λ
  set C₂ := max C₁ 0 with hC₂
  have hC0 : 0 ≤ C₂ := le_max_right _ _
  have hCB : C₂ ≤ C₂ * (4 * Real.pi) := le_mul_of_one_le_right hC0 (by linarith [Real.pi_gt_three])
  obtain ⟨ħ₂, W, L, ν, μ, hħ₂, hW, hL, hν, hμ, key⟩ := exists_small_area_decay J hn hN hΦ δ h0 h2 (C₂ * (4 * Real.pi))
  choose M A hM hA key using key
  obtain ⟨K, hK⟩ := exists_points_meeting_large_cylinders hħ₁ hħ₂ W Λ
  refine ⟨K, C₂ * (4 * Real.pi), L + 1, ν, μ, fun S₀ => M (S₀ + 1), fun S₀ => A (S₀ + 1), by linarith, hν, hμ, fun S₀ => ⟨hM _, hA _⟩, fun X _ _ C hC hΛ => ?_⟩
  obtain ⟨T, hT, hTs, hd, hc⟩ := hK X C.areaMeasure (hC.areaMeasure_univ_le hn hN hΛ) C.special
  have hgrad : ∀ φ : OpenPartialHomeomorph X.S ℂ, HolChart X.j φ → ball 0 1 ⊆ φ.target → (∀ z ∈ ball (0 : ℂ) 1, φ.symm z ∉ C.special ∪ T) → ‖fderiv ℝ (ambC Φ (fun z => C.a (φ.symm z)) fun z => C.u (φ.symm z)) 0‖ ≤ C₂ := fun φ hφ ht hav => by
    have h3 : ball (0 : ℂ) (1 / 2) ⊆ φ.target := (ball_subset_ball (by norm_num)).trans ht
    refine (hC₁ X C hC hΛ φ hφ ht (fun z hz hp => hav z hz (Or.inl (BuildingData.punct_subset_special hp))) ?_).trans (le_max_left _ _)
    rw [← hC.areaMeasure_image hφ measurableSet_ball h3]
    exact hd φ hφ ht fun z hz => ⟨fun h => hav z hz (Or.inl h), fun h => hav z hz (Or.inr h)⟩
  refine ⟨T, hT, hTs, fun φ hφ ht hav => (hgrad φ hφ ht fun z hz h => h.elim (hav z hz).1 (hav z hz).2).trans hCB, fun z φ hφ S₀ fin R hR hav => ?_⟩
  have hφ' : HolChart X.j φ := ⟨hφ.smooth, hφ.smooth_symm, fun y hy => (hφ.2.2 y hy).2⟩
  have hsub : cylI ((S₀ + 1 : ℝ) : WithBot ℝ) (cylTop fin (S₀ + 1) R) ⊆ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) := fun s hs => by
    rw [mem_cylI_top] at hs ⊢
    exact ⟨by linarith [hs.1], fun hf => by linarith [hs.2 hf]⟩
  have hnear : ∀ s ∈ cylI ((S₀ + 1 : ℝ) : WithBot ℝ) (cylTop fin (S₀ + 1) R), ∀ s', |s' - s| < 1 → s' ∈ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) := fun s hs s' hs' => by
    rw [mem_cylI_top] at hs ⊢
    have := abs_lt.1 hs'
    exact ⟨by linarith [hs.1], fun hf => by linarith [hs.2 hf]⟩
  have hhol : ∀ x ∉ C.special ∪ T, CylHol J.Jtilde X.j C.a C.u x := fun x hx => hC.cylHol fun h => hx (Or.inl (BuildingData.punct_subset_special h))
  have hJ : IsJCyl J (cylI ((S₀ + 1 : ℝ) : WithBot ℝ) (cylTop fin (S₀ + 1) R)) (fun p => C.a (X.polar φ p)) fun p => C.u (X.polar φ p) :=
    isJCyl_of_curveHol (fun p hp => (hhol _ fun h => h.elim (hav p (hsub hp)).2.1 (hav p (hsub hp)).2.2).strip (holStrip_polar hφ (hav p (hsub hp)).1)) (fun s t => by rw [NodedSurface.polar_add_one]) fun s t => by rw [NodedSurface.polar_add_one]
  have h5 := key (S₀ + 1) _ _ fin R (fun hf => by linarith [hR hf]) hJ (fun p hp => norm_fderiv_polar_le hΦ hhol hgrad hφ' fun p' hp' => ⟨(hav p' (hnear _ hp.1 _ hp')).1, fun h => h.elim (hav p' (hnear _ hp.1 _ hp')).2.1 (hav p' (hnear _ hp.1 _ hp')).2.2⟩) fun s hs => by
    -- the points at distance less than `1` from the window
    have h6 : ∀ s', |s' - s| < W + 1 → s' ∈ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) := fun s' hs' => by
      have := abs_lt.1 hs'
      have h7 : ∃ s'' ∈ Ioo (s - W) (s + W), |s' - s''| < 1 := by
        -- a point of the segment from `s` to `s'`
        refine ⟨s + W / (W + 1) * (s' - s), ?_, ?_⟩
        · have h8 : |W / (W + 1) * (s' - s)| < W := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < W / (W + 1)), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            exact mul_lt_mul_of_pos_left hs' hW
          have := abs_lt.1 h8
          exact ⟨by linarith, by linarith⟩
        · have h8 : s' - (s + W / (W + 1) * (s' - s)) = (s' - s) / (W + 1) := by field_simp; ring
          rw [h8, abs_div, abs_of_pos (by positivity : 0 < W + 1), div_lt_one (by positivity)]
          exact hs'
      obtain ⟨s'', h9, h10⟩ := h7
      exact hnear s'' (hs h9) s' h10
    refine (hC.lintegral_cylOm_le_window hφ' fun p hp => ⟨(hav p (h6 _ (by linarith))).1, fun h => (hav p (h6 _ (by linarith))).2.1 (BuildingData.punct_subset_special h)⟩).trans_lt ?_
    exact hc φ hφ' s fun p hp => hav p (h6 _ hp)
  refine ⟨h5.1.imp (fun ⟨P, hP, b, c, m, h⟩ => ⟨P, hP, b, c, m, h.mono (by linarith) le_rfl⟩) fun ⟨c, q, h⟩ => ⟨c, q, h.mono (by linarith) le_rfl⟩, fun s hs => h5.2 s (by linarith)⟩

end SFT.Compactness
