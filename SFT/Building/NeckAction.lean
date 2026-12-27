import SFT.Building.NodeDecay
import SFT.Building.NeckEnergy

/-!
# The action along a holomorphic cylinder, and local coordinates

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 5.3 and 5.4.

* **`exists_action_bound`**: the action `∫ u(s, ·)^*λ = ∫ a_s(s, t) dt` changes on `[s₀, s₁]` by at most `C ∫ u^*ω`, for `C` which depends on `(λ, ω)` and `J` only.
* `continuousOn_cylOm`: the density of the area is continuous.
* `IsJCyl.chartCurve_of`: a holomorphic cylinder in a chart of `Q`, near points which are mapped to the domain of the chart.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler SFT.Fredholm

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- **Holomorphic cylinders in a chart**, on an open set of points with values in the domain of the chart. -/
theorem IsJCyl.chartCurve_of {I : Set ℝ} (hI : IsOpen I) {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → Q} (hu : IsJCyl J I a u) {q₀ : Q} {O : Set ℂ} (hOI : ∀ z ∈ O, z.re ∈ I) (hO : ∀ z ∈ O, u (z.re, z.im) ∈ (chartAt E q₀).source) :
    IsLocalCurve (fun w : ℝ × E => cylChart J.Jtilde q₀ w.2) O fun z => (a (z.re, z.im), extChartAt 𝓘(ℝ, E) q₀ (u (z.re, z.im))) := by
  let L : ℂ →L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM.toContinuousLinearMap
  have hL1 : L 1 = (1, 0) := rfl
  have hL2 : L Complex.I = (0, 1) := rfl
  have hop : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  have hs : ∀ z ∈ O, ContDiffAt ℝ ∞ (fun p => ((a p, extChartAt 𝓘(ℝ, E) q₀ (u p)) : ℝ × E)) (L z) := fun z hz => by
    have hp : L z ∈ I ×ˢ (univ : Set ℝ) := ⟨hOI z hz, mem_univ _⟩
    refine ((hu.smooth_a.contDiffAt (hop.mem_nhds hp)).prodMk (contMDiffAt_iff_contDiffAt.1 ?_))
    exact (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) (hO z hz)).comp (L z) (hu.smooth_u.contMDiffAt (hop.mem_nhds hp))
  refine ⟨fun z hz => ((hs z hz).comp z L.contDiff.contDiffAt).contDiffWithinAt, fun z hz => ?_⟩
  have hp : L z ∈ I ×ˢ (univ : Set ℝ) := ⟨hOI z hz, mem_univ _⟩
  have hO : ∀ p, p = L z → u p ∈ (chartAt E q₀).source := fun p h => h ▸ hO z hz
  have ha := ((hu.smooth_a.contDiffAt (hop.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have h1 := hasMFDerivAt_dPl ((hu.smooth_u.contMDiffAt (hop.mem_nhds hp)).mdifferentiableAt (by simp))
  have h3 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q₀) (u (L z)) (coframeAt (E := E) q₀ (u (L z))) := by
    rw [← mfderiv_extChartAt_eq (hO _ rfl)]
    exact (mdifferentiableAt_extChartAt (hO _ rfl)).hasMFDerivAt
  have h4 : HasFDerivAt (fun p => extChartAt 𝓘(ℝ, E) q₀ (u p)) ((coframeAt (E := E) q₀ (u (L z))).comp (dPl u (L z))) (L z) := (h3.comp (L z) h1).hasFDerivAt
  have h6 : ∀ v, fderiv ℝ (fun z : ℂ => ((a (z.re, z.im), extChartAt 𝓘(ℝ, E) q₀ (u (z.re, z.im))) : ℝ × E)) z v = chartRd q₀ (u (L z)) (cylT E a u (L z) (L v)) := fun v => by
    have h7 := (HasFDerivAt.comp z (ha.prodMk h4) L.hasFDerivAt).fderiv
    refine (congrArg (fun K : ℂ →L[ℝ] ℝ × E => K v) h7).trans ?_
    rw [chartRd, idProd_apply]; rfl
  have h8 := hu.eq _ hp
  have h5 : cylT E a u (L z) (0, 1) = J.Jtilde (u (L z)) (cylT E a u (L z) (1, 0)) := by
    rw [eq_neg_of_add_eq_zero_left h8, map_neg, J.Jtilde_Jtilde, neg_neg]
  rw [h6, h6, hL1, hL2, h5]
  exact (cylChart_chartRd (hO _ rfl) _).symm

/-- The density of `u^*ω` is continuous. -/
theorem continuousOn_cylOm [T2Space Q] [CompactSpace Q] {I : Set ℝ} (hI : IsOpen I) {u : ℝ × ℝ → Q} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ u (I ×ˢ univ)) : ContinuousOn (cylOm H u) (I ×ˢ univ) := by
  have : Nonempty Q := ⟨u 0⟩
  obtain ⟨N, e, he⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  set O : Set (ℝ × ℝ) := I ×ˢ univ with hO
  have hOo : IsOpen O := hI.prod isOpen_univ
  have hes : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ e := he.contMDiff
  have hus : ContDiffOn ℝ ∞ (fun p => e (u p)) O := (hes.comp_contMDiffOn hu).contDiffOn
  obtain ⟨Oπ, π, hOπ, b1, b2, b3⟩ := exists_open_retraction he
  have h1 : ∀ p ∈ O, cylOm H u p = pullV π H.om (e (u p)) ![fderiv ℝ (fun p => e (u p)) p (1, 0), fderiv ℝ (fun p => e (u p)) p (0, 1)] := fun p hp => by
    have h3 : HasFDerivAt (fun p => e (u p)) ((dEmb (V := RN N) E e (u p)).comp (dPl u p)) p :=
      hasMFDerivAt_iff_hasFDerivAt.1 (((hes (u p)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p ((hu.contMDiffAt (hOo.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt)
    have hinv : ∀ q (v : E), (mfderiv 𝓘(ℝ, RN N) 𝓘(ℝ, E) π (e q) : RN N →L[ℝ] E) (dEmb (V := RN N) E e q v) = v := fun q v => by
      have b4 := ((b3.contMDiffAt (hOπ.mem_nhds (b1 q))).mdifferentiableAt (by simp)).hasMFDerivAt.comp q ((hes q).mdifferentiableAt (by simp)).hasMFDerivAt
      have b5 : π ∘ e = id := funext b2
      rw [b5] at b4
      exact congrArg (fun L : E →L[ℝ] E => L v) (hasMFDerivAt_unique b4 (hasMFDerivAt_id q))
    rw [h3.fderiv]
    refine Eq.trans ?_ (pullV_two _ _ _ _ _).symm
    rw [b2]
    exact (congrArg₂ (fun x y : E => H.om (u p) ![x, y]) (hinv (u p) _) (hinv (u p) _)).symm
  have h2 : ContinuousOn (fun p => twoL (RN N) (pullV π H.om (e (u p)))) O := fun p hp => by
    have h3 : ContinuousAt (pullV π H.om) (e (u p)) := (contDiffAt_pullV H.smooth_om (b3.contMDiffAt (hOπ.mem_nhds (b1 _)))).continuousAt
    exact ((twoL (RN N)).continuous.continuousAt.comp_continuousWithinAt (h3.comp_continuousWithinAt (f := fun p => e (u p)) (hus.continuousOn p hp)))
  have hduc : ContinuousOn (fderiv ℝ fun p => e (u p)) O := hus.continuousOn_fderiv_of_isOpen hOo (by simp)
  refine ((h2.clm_apply (hduc.clm_apply (continuousOn_const (c := (1, 0))))).clm_apply (hduc.clm_apply (continuousOn_const (c := (0, 1))))).congr fun p hp => ?_
  rw [h1 p hp]; exact (twoL_apply _ _ _).symm

/-- **The change of the action.** -/
theorem exists_action_bound [T2Space Q] [CompactSpace Q] (J : H.CompatibleJ) : ∃ C, 0 < C ∧ ∀ (I : Set ℝ) (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q), IsOpen I → IsJCyl J I a u → ∀ s₀ s₁ : ℝ, s₀ ≤ s₁ → Icc s₀ s₁ ⊆ I →
    ∀ τ : ℝ, |(∫ t in τ..τ + 1, fderiv ℝ a (s₁, t) (1, 0)) - ∫ t in τ..τ + 1, fderiv ℝ a (s₀, t) (1, 0)| ≤ C * ∫ p in Icc s₀ s₁ ×ˢ Icc τ (τ + 1), cylOm H u p := by
  obtain ⟨C, hC, hle⟩ := exists_dlam_le J
  refine ⟨C, hC, fun I a u hI hu s₀ s₁ hs hsI τ => ?_⟩
  have : Nonempty Q := ⟨u 0⟩
  obtain ⟨N, e, he⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  obtain ⟨A, hA1', hA2'⟩ := exists_prim_at H.smooth_lam he
  have hA1 : ∀ q (v : E), A.lam (e q) (dEmb (V := RN N) E e q v) = H.lam q ![v] := hA1'
  have hA2 : ∀ q (v w : E), A.om (e q) (dEmb (V := RN N) E e q v) (dEmb (V := RN N) E e q w) = dForm H.lam q ![v, w] := hA2'
  set O : Set (ℝ × ℝ) := I ×ˢ univ with hO
  have hOo : IsOpen O := hI.prod isOpen_univ
  have hes : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ e := he.contMDiff
  set F : ℝ × ℝ → RN N := fun p => e (u p) with hF
  have hFs : ContDiffOn ℝ ∞ F O := (hes.comp_contMDiffOn hu.smooth_u).contDiffOn
  have hsub : Icc s₀ s₁ ×ˢ Icc τ (τ + 1) ⊆ O := prod_mono hsI (subset_univ _)
  have hdF : ∀ p ∈ O, ∀ v, fderiv ℝ F p v = dEmb (V := RN N) E e (u p) (dPl u p v) := fun p hp v => by
    have h3 : HasFDerivAt F ((dEmb (V := RN N) E e (u p)).comp (dPl u p)) p :=
      hasMFDerivAt_iff_hasFDerivAt.1 (((hes (u p)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p ((hu.smooth_u.contMDiffAt (hOo.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt)
    rw [h3.fderiv]; rfl
  set Λ : ℝ × ℝ → ℝ := fun p => A.om (F p) (fderiv ℝ F p (1, 0)) (fderiv ℝ F p (0, 1)) with hΛ
  have hpt : ∀ p ∈ O, |Λ p| ≤ C * cylOm H u p := fun p hp => by
    obtain ⟨D, hD, d1, d2, d3⟩ := hu.jeq hp.1
    have h1 : Λ p = dForm H.lam (u p) ![D (1, 0), D (0, 1)] := by
      rw [hΛ]; simp only; rw [hdF p hp, hdF p hp, ← hD, hF, hA2]
    have h2 : cylOm H u p = H.om (u p) ![D (1, 0), D (0, 1)] := by rw [cylOm, ← hD]
    have h3 := hle (u p) (D (0, 1)) (-fderiv ℝ a p (0, 1))
    rw [← d3] at h3
    rw [h1, h2]; exact h3.1
  have hdFc : ContinuousOn (fderiv ℝ F) O := hFs.continuousOn_fderiv_of_isOpen hOo (by simp)
  have cΛ : ContinuousOn Λ O := ((A.cont_om.comp_continuousOn hFs.continuousOn).clm_apply (hdFc.clm_apply continuousOn_const)).clm_apply (hdFc.clm_apply continuousOn_const)
  have cω : ContinuousOn (cylOm H u) O := continuousOn_cylOm hI hu.smooth_u
  have hcpt : IsCompact (Icc s₀ s₁ ×ˢ Icc τ (τ + 1)) := isCompact_Icc.prod isCompact_Icc
  have hi : ∀ {g : ℝ × ℝ → ℝ}, ContinuousOn g O → IntegrableOn g (Icc s₀ s₁ ×ˢ Icc τ (τ + 1)) := fun h => (h.mono hsub).integrableOn_compact hcpt
  have hτ : τ ≤ τ + 1 := by linarith
  have hst := green_normed A hOo (hFs.of_le (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞)) (a := s₀) (b := s₁) (c := τ) (d := τ + 1) (by rwa [uIcc_of_le hs, uIcc_of_le hτ])
  rw [integral_rect hs hτ (cΛ.mono hsub)] at hst
  have hper : ∀ s, A.lam (F (s, τ + 1)) (fderiv ℝ F (s, τ + 1) (1, 0)) = A.lam (F (s, τ)) (fderiv ℝ F (s, τ) (1, 0)) := fun s => by
    have h1 : ∀ p : ℝ × ℝ, F (p + (0, 1)) = F p := fun p => by
      have h2 : p + (0, 1) = (p.1, p.2 + 1) := by ext <;> simp
      rw [h2, hF]; simp only [hu.per_u]
    have h2 : fderiv ℝ F ((s, τ) + (0, 1)) = fderiv ℝ F (s, τ) := by rw [← fderiv_comp_add_right]; exact congrArg (fun f => fderiv ℝ f (s, τ)) (funext h1)
    have h3 : ((s, τ) + (0, 1) : ℝ × ℝ) = (s, τ + 1) := by ext <;> simp
    rw [← h3, h2, h1]
  rw [intervalIntegral.integral_congr fun s _ => hper s, sub_self, sub_zero] at hst
  have hbd : ∀ s ∈ Icc s₀ s₁, ∫ t in τ..τ + 1, A.lam (F (s, t)) (fderiv ℝ F (s, t) (0, 1)) = ∫ t in τ..τ + 1, fderiv ℝ a (s, t) (1, 0) := fun s hs' => by
    refine intervalIntegral.integral_congr fun t _ => ?_
    obtain ⟨D, hD, d1, -, -⟩ := hu.jeq (p := (s, t)) (hsI hs')
    rw [hdF _ ⟨hsI hs', mem_univ _⟩, hF, hA1, ← hD, d1]
  rw [hbd s₁ (right_mem_Icc.2 hs), hbd s₀ (left_mem_Icc.2 hs)] at hst
  rw [← hst, ← integral_const_mul, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on (hi cΛ).norm ((hi cω).const_mul _) (measurableSet_Icc.prod measurableSet_Icc) fun p hp => ?_)
  rw [Real.norm_eq_abs]; exact hpt p (hsub hp)

end SFT
