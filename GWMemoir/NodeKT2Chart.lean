import GWMemoir.NodeKTFreeze

/-!
# The frozen structure in the chart, and frozen families moving a point at `∞`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.12 (p. 21).

* **`nodeKT2_jFrozen_chart`**: in the chart `χ`, the frozen structure `j*(κ) = Ψ_κ^* j` on `S²`
  (`nodeKT_jFrozen`) is the explicit structure `v ↦ μ v + ν v̄` of `nodeKS_jstar`:
  `Dχ(y) (j*(κ)(y) v) = nodeKS_jstar κ (χ y) (Dχ(y) v)` for `y ≠ ∞`; near `∞` it is `j`
  (`nodeKT2_jFrozen_far`).
* **`nodeKT2_KS_frozen_any`**: for any distinct marked points `P` of `S²`, possibly including
  `∞`, a Möbius map `N` moves them to finite points `z_i`; for every frozen family `γ` moving the
  `z_i` (`GWMemoir.NodeKTFrozen`) the transport along `N` maps the Kodaira–Spencer class
  `KS_P(δ)` of the family moving `P` to the class `[Dj(δ')]` of the frozen family, where
  `δ'_i = fac(P_i) δ_i / (2i)` is `δ` read in the new coordinates.
-/

set_option linter.unusedSectionVars false

open scoped Topology ContDiff Manifold
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. The frozen structure in the chart `χ` -/

section chart

/-- The kernel of `v ↦ a v + b v̄` is nonzero when `|a| = |b|`. -/
lemma nodeKT2_ker_of_D {a b : ℂ} (hD : a * (starRingEnd ℂ) a - b * (starRingEnd ℂ) b = 0) :
    ∃ v : ℂ, v ≠ 0 ∧ a * v + b * (starRingEnd ℂ) v = 0 := by
  by_cases hab : b = a
  · subst hab
    refine ⟨Complex.I, Complex.I_ne_zero, ?_⟩
    rw [Complex.conj_I]; ring
  by_cases ha : a = 0
  · subst ha
    have hb : b * (starRingEnd ℂ) b = 0 := by linear_combination -hD
    rw [Complex.mul_conj, Complex.ofReal_eq_zero, Complex.normSq_eq_zero] at hb
    exact absurd hb hab
  · have hca : (starRingEnd ℂ) a ≠ 0 := (map_ne_zero _).2 ha
    refine ⟨1 - b / a, fun h => hab ?_, ?_⟩
    · have := sub_eq_zero.1 h
      field_simp at this
      exact this.symm
    · have e : a * (1 - b / a) + b * (starRingEnd ℂ) (1 - b / a) =
          (a * (starRingEnd ℂ) a - b * (starRingEnd ℂ) b) / (starRingEnd ℂ) a := by
        simp only [map_sub, map_one, map_div₀]
        field_simp
        ring
      rw [e, hD, zero_div]

variable {κ₀ : ℂ} {h0 : κ₀ ≠ 0} {h1 : κ₀ ≠ 1} {κ : ℂ} (hκ : ‖κ - κ₀‖ < nodeKT_eps h0 h1)

include hκ in
/-- `Dψ_κ` is injective: `ψ_κ` has a differentiable inverse. -/
lemma nodeKT2_fderiv_psi_injective (z : ℂ) :
    Injective (fderiv ℝ (nodeKS_psi h0 h1 κ) z) := by
  obtain ⟨φ, hψ, hφ, hl, -, -⟩ := nodeKT_chart_of_eps hκ
  have h := (((hφ.differentiable (by simp)) (nodeKS_psi h0 h1 κ z)).hasFDerivAt.comp z
    ((hψ.differentiable (by simp)) z).hasFDerivAt)
  have e : (φ ∘ nodeKS_psi h0 h1 κ) = id := funext hl
  rw [e] at h
  have hid := (hasFDerivAt_id (𝕜 := ℝ) z).unique h
  intro v w hvw
  have := congrArg (fun L => L v) hid
  have := congrArg (fun L => L w) hid
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at *
  rw [‹v = _›, ‹w = _›, hvw]

include hκ in
/-- The Jacobian `D = |a|² - |b|²` of `ψ_κ` does not vanish. -/
lemma nodeKT2_D_ne (z : ℂ) : nodeKS_D h0 h1 κ z ≠ 0 := by
  intro hD
  obtain ⟨v, hv, hk⟩ := nodeKT2_ker_of_D hD
  apply hv
  apply nodeKT2_fderiv_psi_injective hκ z
  rw [map_zero, nodeKS_psi_fderiv]
  exact hk

include hκ in
lemma nodeKT2_PsiD_eq {y : S2} (hy : y ≠ -pt 2) :
    (nodeKT_PsiD hκ : S2 → S2) =ᶠ[𝓝 y]
      fun y' => nodeU_chart.symm (nodeKS_psi h0 h1 κ (nodeU_chart y')) := by
  filter_upwards [nodeSaMfd_chi_ev hy isOpen_univ (mem_univ _)] with y' ⟨hy', _⟩
  exact if_neg hy'

include hκ in
/-- `dΨ_κ(y) = Dχ⁻¹(ψ_κ(χ y)) ∘ Dψ_κ(χ y) ∘ Dχ(y)` for `y ≠ ∞`. -/
lemma nodeKT2_mfderiv_PsiD {y : S2} (hy : y ≠ -pt 2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeKT_PsiD hκ) y =
      (DtauS (-1) (by norm_num) (nodeKS_psi h0 h1 κ (nodeU_chart y))).comp
        ((fderiv ℝ (nodeKS_psi h0 h1 κ) (nodeU_chart y)).comp (DsigS (-1) (by norm_num) y)) := by
  have hys : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
  rw [(nodeKT2_PsiD_eq hκ hy).mfderiv_eq]
  have hd1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) nodeU_chart.symm
      (nodeKS_psi h0 h1 κ (nodeU_chart y)) := mdifferentiable_holChart_symm (-1) _ _
  have hd2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (nodeKS_psi h0 h1 κ) (nodeU_chart y) :=
    ((nodeKT_psiKS_contDiff h0 h1 κ).differentiable (by simp) _).mdifferentiableAt
  have hd3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart y :=
    (holChart_holo (-1) (by norm_num) y hys).1
  have e : (fun y' => nodeU_chart.symm (nodeKS_psi h0 h1 κ (nodeU_chart y'))) =
      nodeU_chart.symm ∘ nodeKS_psi h0 h1 κ ∘ nodeU_chart := rfl
  rw [e, mfderiv_comp y hd1 (hd2.comp y hd3), mfderiv_comp y hd2 hd3, mfderiv_eq_fderiv]
  rfl

include hκ in
/-- **The frozen structure in the chart `χ` is `nodeKS_jstar`**:
`Dχ(y) (j*(κ)(y) v) = j*_χ(κ)(χ y) (Dχ(y) v)` for `y ≠ ∞`. -/
theorem nodeKT2_jFrozen_chart {y : S2} (hy : y ≠ -pt 2) (v : E2) :
    DsigS (-1) (by norm_num) y ((nodeKT_jFrozen hκ).J y v) =
      nodeKS_jstar h0 h1 κ (nodeU_chart y) (DsigS (-1) (by norm_num) y v) := by
  set z := nodeU_chart y
  set ψ := nodeKS_psi h0 h1 κ
  have hholo := congrArg (fun L => L v) (nodeKT_pullJ_holo (nodeKT_PsiD hκ) jStd y)
  simp only [ContinuousLinearMap.comp_apply] at hholo
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeKT_PsiD hκ) y ((nodeKT_jFrozen hκ).J y v) =
    jStdMap (nodeKT_PsiD hκ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeKT_PsiD hκ) y v) at hholo
  have hPy : nodeKT_PsiD hκ y = nodeU_chart.symm (ψ z) := if_neg hy
  have e1 : ∀ X : E2, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeKT_PsiD hκ) y X =
      DtauS (-1) (by norm_num) (ψ z) (fderiv ℝ ψ z (DsigS (-1) (by norm_num) y X)) := fun X => by
    rw [nodeKT2_mfderiv_PsiD hκ hy]; rfl
  have h3 : DtauS (-1) (by norm_num) (ψ z)
      (fderiv ℝ ψ z (DsigS (-1) (by norm_num) y ((nodeKT_jFrozen hκ).J y v))) =
      DtauS (-1) (by norm_num) (ψ z) (Complex.I *
        fderiv ℝ ψ z (DsigS (-1) (by norm_num) y v)) := by
    rw [DtauS_I]
    exact (e1 _).symm.trans (hholo.trans (congrArg₂ (fun p w => jStdMap p w) hPy (e1 v)))
  have h2 := congrArg (DsigS (-1) (by norm_num) (nodeU_chart.symm (ψ z))) h3
  rw [DsigS_DtauS, DsigS_DtauS] at h2
  apply nodeKT2_fderiv_psi_injective hκ z
  rw [h2, nodeKS_psi_holo h0 h1 κ z (nodeKT2_D_ne hκ z)]

include hκ in
/-- Near `∞` (outside the support of the bump) the frozen structure is `j`. -/
theorem nodeKT2_jFrozen_far {y : S2}
    (hy : y = -pt 2 ∨ (y ≠ -pt 2 ∧ ‖κ₀‖ + nodeKS_r κ₀ + 1 < ‖nodeU_chart y‖)) :
    (nodeKT_jFrozen hκ).J y = jStdMap y := by
  have hev : (nodeKT_PsiD hκ : S2 → S2) =ᶠ[𝓝 y] id := by
    have hR := nodeKT_R_pos h0 h1
    have hloc : ∀ y' : S2, (y' = -pt 2 ∨ (y' ≠ -pt 2 ∧
        ‖κ₀‖ + nodeKS_r κ₀ ≤ ‖nodeU_chart y'‖)) → nodeKT_PsiD hκ y' = y' := by
      rintro y' (rfl | ⟨hy', hn⟩)
      · exact nodeKT_PsiD_neg hκ
      · change nodeKT_lift _ y' = y'
        rw [nodeKT_lift, if_neg hy', nodeKS_psi_far h0 h1 κ hn, nodeSa_chi_symm_chi hy']
    rcases hy with rfl | ⟨hy, hn⟩
    · have hV : IsOpen (ball (0 : ℂ) (‖κ₀‖ + nodeKS_r κ₀)⁻¹) := isOpen_ball
      have h0' : sig (-pt 2) ∈ ball (0 : ℂ) (‖κ₀‖ + nodeKS_r κ₀)⁻¹ := by
        rw [nodeSa_sig_neg_pt2]; exact mem_ball_self (inv_pos.2 hR)
      filter_upwards [nodeSaMfd_sig_ev nodeSa_pt2_ne_neg.symm hV h0'] with y' ⟨h2, hb⟩
      refine hloc y' ?_
      by_cases hy' : y' = -pt 2
      · exact Or.inl hy'
      · have hz0 : nodeU_chart y' ≠ 0 := fun h => h2 ((nodeSa_chi_eq_zero_iff hy').1 h)
        rw [mem_ball_zero_iff, nodeSa_sig_eq_inv hy' h2, norm_inv] at hb
        exact Or.inr ⟨hy', ((inv_lt_inv₀ (norm_pos_iff.2 hz0) hR).1 hb).le⟩
    · have hV : IsOpen {w : ℂ | ‖κ₀‖ + nodeKS_r κ₀ < ‖w‖} :=
        isOpen_lt continuous_const (continuous_norm : Continuous fun w : ℂ => ‖w‖)
      have hin : nodeU_chart y ∈ {w : ℂ | ‖κ₀‖ + nodeKS_r κ₀ < ‖w‖} := by
        change ‖κ₀‖ + nodeKS_r κ₀ < ‖nodeU_chart y‖; linarith
      filter_upwards [nodeSaMfd_chi_ev hy hV hin] with y' ⟨hy', hn'⟩
      exact hloc y' (Or.inr ⟨hy', le_of_lt hn'⟩)
  have hd : nodeKT_d (nodeKT_PsiD hκ) y = ContinuousLinearMap.id ℝ E2 := by
    rw [nodeKT_d, hev.mfderiv_eq, mfderiv_id]; rfl
  have hPy : nodeKT_PsiD hκ y = y := hev.self_of_nhds
  refine ContinuousLinearMap.ext fun v => ?_
  have hdv := nodeKT_dinv_d (nodeKT_PsiD hκ) y (jStdMap y v)
  rw [hd] at hdv
  change nodeKT_dinv (nodeKT_PsiD hκ) y (jStdMap (nodeKT_PsiD hκ y)
    (nodeKT_d (nodeKT_PsiD hκ) y v)) = jStdMap y v
  rw [hd, hPy]
  exact hdv

end chart

/-! ## 2. Frozen families moving a point at `∞`, through a Möbius map -/

lemma nodeKT2_hd (a : ℂ) : (0 : ℂ) * -a - 1 * 1 ≠ 0 := by norm_num

/-- `z ↦ 1/(z - a)` maps every point other than `χ⁻¹(a)` to a finite point. -/
lemma nodeKT2_mob_ne {a : ℂ} {y : S2} (hy : y ≠ nodeU_chart.symm a) :
    nodeProp24_mobD (nodeKT2_hd a) y ≠ -pt 2 := by
  intro h
  have hc := nodeKT_co_mobD (nodeKT2_hd a) y
  rw [h, nodeKT_co_neg] at hc
  by_cases hy' : y = -pt 2
  · rw [hy', nodeKT_co_neg] at hc
    simp [nodeKT_mobO] at hc
  · rw [nodeKT_co_of_ne hy'] at hc
    have hz : nodeU_chart y ≠ a := fun e => hy (by rw [← e, nodeSa_chi_symm_chi hy'])
    have : nodeU_chart y + -a ≠ 0 := by
      rw [← sub_eq_add_neg]; exact sub_ne_zero.2 hz
    exact this (by simpa [nodeKT_mobO] using hc)

/-- **The Kodaira–Spencer map of the family moving any marked points, `∞` included, is that of a
frozen family**: a Möbius map `N : z ↦ 1/(z - a)` moves the points `P` to finite points
`z'_i = χ(N(P_i))`; frozen families moving the `z'_i` exist, and for each of them the transport
along `N` maps `KS_P(δ)` to `[Dj(δ')]` with `δ'_i = (2i)⁻¹ fac(P_i) δ_i`. -/
theorem nodeKT2_KS_frozen_any {n : ℕ} {P : Fin n → S2} (hP : Injective P) :
    ∃ a : ℂ, (∀ i, nodeProp24_mobD (nodeKT2_hd a) (P i) ≠ -pt 2) ∧
      (∃ γ : Fin n → ℂ → ℂ, (∀ k, ContDiff ℝ ∞ (γ k)) ∧ nodeKT_FarAll γ ∧
        nodeKT_Kron γ fun i => nodeU_chart (nodeProp24_mobD (nodeKT2_hd a) (P i))) ∧
      ∀ {γ : Fin n → ℂ → ℂ} (hγ : ∀ k, ContDiff ℝ ∞ (γ k)) (hF : nodeKT_FarAll γ),
        nodeKT_Kron γ (fun i => nodeU_chart (nodeProp24_mobD (nodeKT2_hd a) (P i))) →
        ∀ δ : Fin n → ℂ, nodeKT_mobH1 (nodeKT2_hd a) P (nodeKT_KS P hP δ) =
          Submodule.Quotient.mk (nodeKT_DjForm hγ hF fun i => (2 * Complex.I)⁻¹ *
            ((nodeKT_mob (nodeKT2_hd a)).fac (nodeKT_co (P i)) * δ i)) := by
  obtain ⟨a, ha⟩ := ((Set.finite_range fun i => nodeU_chart (P i)).infinite_compl).nonempty
  have hne : ∀ i, P i ≠ nodeU_chart.symm a := fun i e => ha ⟨i, by
    change nodeU_chart (P i) = a
    rw [e, nodeSa_chi_chi_symm]⟩
  set N := nodeProp24_mobD (nodeKT2_hd a)
  have hfin : ∀ i, N (P i) ≠ -pt 2 := fun i => nodeKT2_mob_ne (hne i)
  have hz : ∀ i, N (P i) = nodeU_chart.symm (nodeU_chart (N (P i))) := fun i =>
    (nodeSa_chi_symm_chi (hfin i)).symm
  have hzinj : Injective fun i => nodeU_chart (N (P i)) := fun i j h =>
    hP (N.injective (nodeSa_chi_injOn (hfin i) (hfin j) h))
  refine ⟨a, hfin, nodeKT_exists_moving hzinj, fun {γ} hγ hF hK δ => ?_⟩
  rw [nodeKT_KS_mob, nodeKT_KS_frozen hγ hF (N.injective.comp hP) hz hK]
  congr 1
  funext i
  rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by simp), one_mul]

end GWMemoir
