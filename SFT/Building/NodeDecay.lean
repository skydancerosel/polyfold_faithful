import SFT.Building.ConstantDecay
import SFT.Building.ConvergesMaps
import SFT.Building.NeckTube
import SFT.Building.PiecesNearHol
import GWMemoir.General.CompactnessNeckMaps

/-!
# Holomorphic cylinders in `ℝ × Q` near a point

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 10.2; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4.

* `IsJCyl.chartCurve`: a holomorphic cylinder in a chart of `Q` is a solution of `f_t = J(f) f_s`.
* **`exists_jcyl_decay`**: a holomorphic cylinder `(s₁, s₂) × ℝ/ℤ → ℝ × Q` with values near a point has derivatives at most `C e^{-μ d}`, for every rate `μ < 2π`; `d` is the distance from the ends.
* **`exists_node_decaysOn`**: hence the remainders at a nodal pair decay from both ends up to beyond the middle of the neck.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SFT.Orbit

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- **A holomorphic cylinder in a chart** is a solution of `f_t = J(f) f_s`. -/
theorem IsJCyl.chartCurve {I : Set ℝ} (hI : IsOpen I) {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → Q} (hu : IsJCyl J I a u) {q₀ : Q} (hO : ∀ p ∈ I ×ˢ (univ : Set ℝ), u p ∈ (chartAt E q₀).source) :
    IsLocalCurve (fun w : ℝ × E => cylChart J.Jtilde q₀ w.2) {z | z.re ∈ I} fun z => (a (z.re, z.im), extChartAt 𝓘(ℝ, E) q₀ (u (z.re, z.im))) := by
  let L : ℂ →L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM.toContinuousLinearMap
  have hL1 : L 1 = (1, 0) := rfl
  have hL2 : L Complex.I = (0, 1) := rfl
  have hop : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  have hs : ContDiffOn ℝ ∞ (fun p => ((a p, extChartAt 𝓘(ℝ, E) q₀ (u p)) : ℝ × E)) (I ×ˢ univ) := fun p hp => by
    refine ((hu.smooth_a.contDiffAt (hop.mem_nhds hp)).prodMk (contMDiffAt_iff_contDiffAt.1 ?_)).contDiffWithinAt
    exact (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) (hO p hp)).comp p (hu.smooth_u.contMDiffAt (hop.mem_nhds hp))
  refine ⟨hs.comp L.contDiff.contDiffOn fun z hz => ⟨hz, mem_univ _⟩, fun z hz => ?_⟩
  have hp : L z ∈ I ×ˢ (univ : Set ℝ) := ⟨hz, mem_univ _⟩
  have ha := ((hu.smooth_a.contDiffAt (hop.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have h1 := hasMFDerivAt_dPl ((hu.smooth_u.contMDiffAt (hop.mem_nhds hp)).mdifferentiableAt (by simp))
  have h3 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q₀) (u (L z)) (coframeAt (E := E) q₀ (u (L z))) := by
    rw [← mfderiv_extChartAt_eq (hO _ hp)]
    exact (mdifferentiableAt_extChartAt (hO _ hp)).hasMFDerivAt
  have h4 : HasFDerivAt (fun p => extChartAt 𝓘(ℝ, E) q₀ (u p)) ((coframeAt (E := E) q₀ (u (L z))).comp (dPl u (L z))) (L z) := (h3.comp (L z) h1).hasFDerivAt
  have h6 : ∀ v, fderiv ℝ (fun z : ℂ => ((a (z.re, z.im), extChartAt 𝓘(ℝ, E) q₀ (u (z.re, z.im))) : ℝ × E)) z v = chartRd q₀ (u (L z)) (cylT E a u (L z) (L v)) := fun v => by
    have h7 := (HasFDerivAt.comp z (ha.prodMk h4) L.hasFDerivAt).fderiv
    refine (congrArg (fun K : ℂ →L[ℝ] ℝ × E => K v) h7).trans ?_
    rw [chartRd, idProd_apply]; rfl
  have h8 := hu.eq _ hp
  have h5 : cylT E a u (L z) (0, 1) = J.Jtilde (u (L z)) (cylT E a u (L z) (1, 0)) := by
    rw [eq_neg_of_add_eq_zero_left h8, map_neg, J.Jtilde_Jtilde, neg_neg]
  rw [h6, h6, hL1, hL2, h5]
  exact (cylChart_chartRd (hO _ hp) _).symm

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {Ψ : Q → W}

/-- **Holomorphic cylinders near a point decay exponentially**, with every rate below `2π`. -/
theorem exists_jcyl_decay (J : H.CompatibleJ) (hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ Ψ) (a₀ : ℝ) (q₀ : Q) {μ : ℝ} (hμ : 0 < μ) (hμ' : μ < 2 * Real.pi) :
    ∃ V ∈ 𝓝 ((a₀, q₀) : ℝ × Q), ∃ L₀ C : ℝ, 0 < L₀ ∧ 0 ≤ C ∧ ∀ (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (s₁ s₂ : ℝ), IsJCyl J (Ioo s₁ s₂) a u → (∀ p : ℝ × ℝ, p.1 ∈ Ioo s₁ s₂ → (a p, u p) ∈ V) →
      ∀ p : ℝ × ℝ, s₁ + L₀ ≤ p.1 → p.1 + L₀ ≤ s₂ → ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun p => ((a p, Ψ (u p)) : ℝ × W)) p‖ ≤ C * Real.exp (-(μ * min (p.1 - s₁) (s₂ - p.1))) := by
  set T : Set E := (extChartAt 𝓘(ℝ, E) q₀).target with hT
  have hTo : IsOpen T := isOpen_extChartAt_target _
  set y₀ : ℝ × E := (a₀, extChartAt 𝓘(ℝ, E) q₀ q₀) with hy₀
  have hUo : IsOpen ((univ : Set ℝ) ×ˢ T) := isOpen_univ.prod hTo
  have hyU : y₀ ∈ (univ : Set ℝ) ×ˢ T := ⟨mem_univ _, mem_extChartAt_target _⟩
  obtain ⟨r, L₀, C, hr, hL₀, hC, h⟩ := exists_const_decay (Jc := fun w : ℝ × E => cylChart J.Jtilde q₀ w.2) hUo hyU ((J.toCylJ.smooth q₀).comp contDiffOn_snd fun w hw => hw.2) (fun w hw v => cylChart_sq J.toCylJ.sq hw.2 v) hμ hμ'
  obtain ⟨r', hr', hr'T⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hUo.mem_nhds hyU)
  set g : ℝ × E → ℝ × W := fun w => (w.1, Ψ ((extChartAt 𝓘(ℝ, E) q₀).symm w.2)) with hg
  have hgs : ContDiffOn ℝ ∞ g ((univ : Set ℝ) ×ˢ T) := contDiffOn_fst.prodMk ((hΨ.comp_contMDiffOn (contMDiffOn_extChartAt_symm q₀)).contDiffOn.comp contDiffOn_snd fun w hw => hw.2)
  have hgb : ∀ j : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ closedBall y₀ r', ‖iteratedFDeriv ℝ j g w‖ ≤ K := fun j =>
    exists_bound_on_compact (isCompact_closedBall _ _) fun w hw =>
      (((hgs.contDiffAt (hUo.mem_nhds (hr'T hw))).iteratedFDeriv_right (m := 0) (i := j) (by rw [zero_add]; exact_mod_cast le_top)).continuousAt).continuousWithinAt
  choose K hK0 hK using hgb
  set K' := K 0 + K 1 + K 2 + K 3 with hK'
  have hKK : ∀ i ≤ 3, K i ≤ K' := fun i hi => by
    have := hK0 0; have := hK0 1; have := hK0 2; have := hK0 3
    interval_cases i <;> linarith
  set B := 1 + C 0 + C 1 + C 2 with hB
  have hB1 : 1 ≤ B := by linarith [hC 0, hC 1, hC 2]
  have hCB : ∀ i, 1 ≤ i → i ≤ 3 → C (i - 1) ≤ B := fun i h1 h2 => by
    interval_cases i <;> simp only [Nat.reduceSub, Nat.sub_self] <;> linarith [hC 0, hC 1, hC 2]
  have hK'0 : 0 ≤ K' := by have := hK0 0; have := hK0 1; have := hK0 2; have := hK0 3; positivity
  set c := 1 + ‖ptL‖ with hc
  have hc1 : 1 ≤ c := by linarith [norm_nonneg ptL]
  -- the neighbourhood
  have hV : {x : ℝ × Q | x.2 ∈ (chartAt E q₀).source ∧ ((x.1, extChartAt 𝓘(ℝ, E) q₀ x.2) : ℝ × E) ∈ closedBall y₀ (min r r')} ∈ 𝓝 ((a₀, q₀) : ℝ × Q) := by
    have h1 : ∀ᶠ x : ℝ × Q in 𝓝 (a₀, q₀), x.2 ∈ (chartAt E q₀).source := continuousAt_snd.eventually ((chartAt E q₀).open_source.mem_nhds (mem_chart_source E q₀))
    have h2 : ContinuousAt (fun x : ℝ × Q => ((x.1, extChartAt 𝓘(ℝ, E) q₀ x.2) : ℝ × E)) (a₀, q₀) := continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) (continuousAt_extChartAt (I := 𝓘(ℝ, E)) q₀) continuousAt_snd)
    exact h1.and (h2.eventually (closedBall_mem_nhds _ (lt_min hr hr')))
  refine ⟨_, hV, L₀, 6 * K' * B ^ 3 * c ^ 3, hL₀, by positivity, fun a u s₁ s₂ hu hin p hp1 hp2 j hj1 hj3 => ?_⟩
  set f : ℂ → ℝ × E := fun z => (a (z.re, z.im), extChartAt 𝓘(ℝ, E) q₀ (u (z.re, z.im))) with hf
  have hcur : IsLocalCurve (fun w : ℝ × E => cylChart J.Jtilde q₀ w.2) {z : ℂ | s₁ < z.re ∧ z.re < s₂} f := hu.chartCurve isOpen_Ioo fun p hp => (hin p hp.1).1
  set z : ℂ := pt p.1 p.2 with hz
  have hzI : z ∈ {z : ℂ | s₁ < z.re ∧ z.re < s₂} := ⟨by rw [hz, pt_re]; linarith, by rw [hz, pt_re]; linarith⟩
  have hdec := h f s₁ s₂ hcur (fun z => by
    have h1 : (z + Complex.I).re = z.re := by simp
    have h2 : (z + Complex.I).im = z.im + 1 := by simp
    simp only [hf, h1, h2, hu.per_a, hu.per_u]) (fun z h1 h2 => closedBall_subset_closedBall (min_le_left _ _) (hin (z.re, z.im) ⟨h1, h2⟩).2) z (by rw [hz, pt_re]; exact hp1) (by rw [hz, pt_re]; exact hp2)
  set e := Real.exp (-(μ * min (p.1 - s₁) (s₂ - p.1))) with he
  have he1 : e ≤ 1 := by
    rw [he, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hμ.le (le_min (by linarith) (by linarith))
  have he0 : 0 < e := Real.exp_pos _
  have hfz : f z ∈ closedBall y₀ r' := closedBall_subset_closedBall (min_le_right _ _) (hin (z.re, z.im) hzI).2
  have hfs : ContDiffAt ℝ ∞ f z := hcur.smooth.contDiffAt ((isOpen_strip s₁ s₂).mem_nhds hzI)
  have hgf : ContDiffAt ℝ ∞ g (f z) := hgs.contDiffAt (hUo.mem_nhds (hr'T hfz))
  have h1 := norm_iteratedFDeriv_comp_le_linear hgf hfs hj1 (C := K') (B := B) (e := e) (fun i hi => (hK i _ hfz).trans (hKK i (hi.trans hj3))) hB1 he0.le he1 fun i hi1 hi2 => by
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    exact (hdec m).trans (mul_le_mul_of_nonneg_right (hCB (m + 1) hi1 (hi2.trans hj3)) he0.le)
  have hzp : ptL p = z := ptL_apply p
  have h2 := norm_iteratedFDeriv_comp_clm_le (g := g ∘ f) ptL (x := p) (by rw [hzp]; exact hgf.comp z hfs) j
  rw [hzp] at h2
  have hfe : (fun p : ℝ × ℝ => ((a p, Ψ (u p)) : ℝ × W)) =ᶠ[𝓝 p] fun y => (g ∘ f) (ptL y) := by
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds (show p.1 ∈ Ioo s₁ s₂ from ⟨by linarith, by linarith⟩)] with q hq
    rw [ptL_apply]
    change _ = (a (q.1, q.2), Ψ ((extChartAt 𝓘(ℝ, E) q₀).symm (extChartAt 𝓘(ℝ, E) q₀ (u (q.1, q.2)))))
    rw [(extChartAt 𝓘(ℝ, E) q₀).left_inv (by rw [extChartAt_source]; exact (hin _ hq).1)]
  rw [(hfe.iteratedFDeriv ℝ j).eq_of_nhds]
  refine h2.trans ?_
  have hfac : ((j.factorial : ℕ) : ℝ) ≤ 6 := by interval_cases j <;> norm_num [Nat.factorial]
  calc _ ≤ (j.factorial * K' * B ^ j * e) * c ^ j := by gcongr; linarith
    _ ≤ (6 * K' * B ^ 3 * e) * c ^ 3 := by gcongr
    _ = _ := by ring

/-! ## 2. The remainders at a nodal pair -/

/-- A function on an interval with an exponentially decaying derivative. -/
theorem norm_sub_le_of_exp {f : ℝ → W} {μ M s s' : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M) (hs : s ≤ s') (hf : ∀ x ∈ Icc s s', DifferentiableAt ℝ f x) (hb : ∀ x ∈ Icc s s', ‖deriv f x‖ ≤ M * Real.exp (-(μ * x))) :
    ‖f s' - f s‖ ≤ M / μ * Real.exp (-(μ * s)) := by
  have hB : ∀ x, HasDerivAt (fun x => M / μ * (Real.exp (-(μ * s)) - Real.exp (-(μ * x)))) (M * Real.exp (-(μ * x))) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-(μ * x))) (Real.exp (-(μ * x)) * (-(μ * 1))) x := (((hasDerivAt_id x).const_mul μ).neg).exp
    have h2 := (h1.const_sub (Real.exp (-(μ * s)))).const_mul (M / μ)
    refine h2.congr_deriv ?_
    field_simp
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun x => f x - f s) (f' := deriv f) (a := s) (b := s')
    (fun x hx => ((hf x hx).continuousAt.sub continuousAt_const).continuousWithinAt) (fun x hx => ((hf x ⟨hx.1, hx.2.le⟩).hasDerivAt.sub_const _).hasDerivWithinAt)
    (B := fun x => M / μ * (Real.exp (-(μ * s)) - Real.exp (-(μ * x)))) (by simp) hB (fun x hx => hb x ⟨hx.1, hx.2.le⟩) (right_mem_Icc.2 hs)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [Real.exp_pos (-(μ * s'))]

open Filler in
/-- **Decay of the derivatives gives decay of the remainder**: the constant is the value in the middle of the neck, or the limit. -/
theorem decaysOn_of_derivs {N : ℕ} {F : ℝ × ℝ → Tgt N} {S M μ : ℝ} {b : Prop} {R : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M) (hs : ContDiffOn ℝ ∞ F {p | S < p.1 ∧ (b → p.1 < R / 2 + 2)}) (hp : ∀ s t, F (s, t + 1) = F (s, t))
    (hd : ∀ j, 1 ≤ j → j ≤ 3 → ∀ p : ℝ × ℝ, S < p.1 → (b → p.1 < R / 2 + 2) → ‖iteratedFDeriv ℝ j F p‖ ≤ M * Real.exp (-(μ * p.1))) (hR : b → S < R / 2) {c : Tgt N} {t₀ : ℝ}
    (hc : b → c = F (R / 2, t₀)) (hc' : ¬b → Tendsto (fun s : ℝ => F (s, t₀)) atTop (𝓝 c)) : DecaysOn S (M * (1 + Real.exp (2 * μ) / μ)) μ b R fun p => F p - c := by
  have hop := isOpen_decay S b R
  have hdiff : ∀ p : ℝ × ℝ, S < p.1 → (b → p.1 < R / 2 + 2) → DifferentiableAt ℝ F p := fun p h1 h2 => (hs.contDiffAt (hop.mem_nhds ⟨h1, h2⟩)).differentiableAt (by simp)
  have hfd : ∀ p : ℝ × ℝ, S < p.1 → (b → p.1 < R / 2 + 2) → ‖fderiv ℝ F p‖ ≤ M * Real.exp (-(μ * p.1)) := fun p h1 h2 => by
    rw [← norm_iteratedFDeriv_one]; exact hd 1 le_rfl (by norm_num) p h1 h2
  have e2 : 1 ≤ Real.exp (2 * μ) := Real.one_le_exp (by positivity)
  -- horizontal lines
  have hhor : ∀ s s', S < s → s ≤ s' → (b → s' < R / 2 + 2) → ‖F (s', t₀) - F (s, t₀)‖ ≤ M / μ * Real.exp (-(μ * s)) := fun s s' h1 h2 h3 => by
    have h4 : ∀ x ∈ Icc s s', HasDerivAt (fun x : ℝ => F (x, t₀)) (fderiv ℝ F (x, t₀) (1, 0)) x := fun x hx =>
      (hdiff (x, t₀) (h1.trans_le hx.1) fun h => hx.2.trans_lt (h3 h)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t₀))
    refine norm_sub_le_of_exp hμ hM h2 (fun x hx => (h4 x hx).differentiableAt) fun x hx => ?_
    rw [(h4 x hx).deriv]
    refine ((fderiv ℝ F (x, t₀)).le_opNorm _).trans ?_
    rw [show ‖((1 : ℝ), (0 : ℝ))‖ = 1 by simp, mul_one]
    exact hfd (x, t₀) (h1.trans_le hx.1) fun h => hx.2.trans_lt (h3 h)
  have hM' : M / μ ≤ M * (Real.exp (2 * μ) / μ) := by
    rw [← mul_div_assoc]; gcongr; exact le_mul_of_one_le_right hM e2
  have hzero : ∀ s, S < s → (b → s < R / 2 + 2) → ‖F (s, t₀) - c‖ ≤ M * (Real.exp (2 * μ) / μ) * Real.exp (-(μ * s)) := fun s h1 h2 => by
    by_cases hb : b
    · rw [hc hb]
      rcases le_or_gt s (R / 2) with h3 | h3
      · rw [norm_sub_rev]
        exact (hhor s (R / 2) h1 h3 fun _ => by linarith).trans (mul_le_mul_of_nonneg_right hM' (Real.exp_pos _).le)
      · refine (hhor (R / 2) s (hR hb) h3.le h2).trans ?_
        have h4 : Real.exp (-(μ * (R / 2))) ≤ Real.exp (2 * μ) * Real.exp (-(μ * s)) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; nlinarith [h2 hb]
        calc _ ≤ M / μ * (Real.exp (2 * μ) * Real.exp (-(μ * s))) := by gcongr
          _ = _ := by ring
    · have h3 : Tendsto (fun s' : ℝ => ‖F (s, t₀) - F (s', t₀)‖) atTop (𝓝 ‖F (s, t₀) - c‖) := (tendsto_const_nhds.sub (hc' hb)).norm
      refine (le_of_tendsto h3 ?_).trans (mul_le_mul_of_nonneg_right hM' (Real.exp_pos _).le)
      filter_upwards [eventually_ge_atTop s] with s' hs'
      rw [norm_sub_rev]; exact hhor s s' h1 hs' fun h => absurd h hb
  refine ⟨hs.sub contDiffOn_const, fun s t _ _ => by simp only [hp], fun j hj p h1 h2 => ?_⟩
  have hexp := Real.exp_pos (-(μ * p.1))
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [norm_iteratedFDeriv_zero]
    -- vertical lines
    have hF : F p = F (p.1, t₀ + Int.fract (p.2 - t₀)) := by
      have h3 : Function.Periodic (fun t => F (p.1, t)) 1 := fun t => hp p.1 t
      refine (h3.sub_int_mul_eq (x := p.2) ⌊p.2 - t₀⌋).symm.trans (congrArg (fun t => F (p.1, t)) ?_)
      rw [mul_one, Int.fract]; ring
    have h4 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => F (p.1, x)) (fderiv ℝ F (p.1, x) (0, 1)) x := fun x =>
      (hdiff (p.1, x) h1 h2).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x p.1).prodMk (hasDerivAt_id x))
    have h5 := (convex_Icc t₀ (t₀ + 1)).norm_image_sub_le_of_norm_deriv_le (f := fun x : ℝ => F (p.1, x)) (C := M * Real.exp (-(μ * p.1))) (fun x _ => (h4 x).differentiableAt) (fun x _ => by
      rw [(h4 x).deriv]
      refine ((fderiv ℝ F (p.1, x)).le_opNorm _).trans ?_
      rw [show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp, mul_one]
      exact hfd (p.1, x) h1 h2) (left_mem_Icc.2 (by linarith)) (show t₀ + Int.fract (p.2 - t₀) ∈ Icc t₀ (t₀ + 1) from ⟨by linarith [Int.fract_nonneg (p.2 - t₀)], by linarith [Int.fract_lt_one (p.2 - t₀)]⟩)
    have h6 : ‖F (p.1, t₀ + Int.fract (p.2 - t₀)) - F (p.1, t₀)‖ ≤ M * Real.exp (-(μ * p.1)) := by
      refine h5.trans (mul_le_of_le_one_right (by positivity) ?_)
      rw [add_sub_cancel_left, Real.norm_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le
    rw [hF]
    calc _ = ‖(F (p.1, t₀ + Int.fract (p.2 - t₀)) - F (p.1, t₀)) + (F (p.1, t₀) - c)‖ := by rw [sub_add_sub_cancel]
      _ ≤ M * Real.exp (-(μ * p.1)) + M * (Real.exp (2 * μ) / μ) * Real.exp (-(μ * p.1)) := (norm_add_le _ _).trans (add_le_add h6 (hzero p.1 h1 h2))
      _ = _ := by ring
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have e : ‖iteratedFDeriv ℝ (m + 1) (fun p => F p - c) p‖ = ‖iteratedFDeriv ℝ (m + 1) F p‖ := by
      rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv]
      congr 2
      exact funext fun x => fderiv_sub_const c
    rw [e]
    refine (hd (m + 1) hj0 hj p h1 h2).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM ?_) hexp.le)
    linarith [div_pos (Real.exp_pos (2 * μ)) hμ]

/-- **The remainders at a nodal pair decay from the ends up to beyond the middle of the neck**, with every rate below `2π`; `S` is the depth from which on the maps are near the point `(a₀, q₀)`. -/
theorem exists_node_decaysOn (J : H.CompatibleJ) {N : ℕ} {Ψ : Q → RN N} (hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ Ψ) (a₀ : ℝ) (q₀ : Q) {μ : ℝ} (hμ : 0 < μ) (hμ' : μ < 2 * Real.pi) :
    ∃ V ∈ 𝓝 ((a₀, q₀) : ℝ × Q), ∀ S : ℝ, ∃ S' M R₀ : ℝ, S ≤ S' ∧ ∀ (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (b : Prop) (R : ℝ) (c : Tgt N) (t₀ : ℝ), IsJCyl J (cylI S (cylTop b S R)) a u →
      (∀ p : ℝ × ℝ, p.1 ∈ cylI S (cylTop b S R) → (a p, u p) ∈ V) → (b → R₀ ≤ R) → (b → c = (a (R / 2, t₀), Ψ (u (R / 2, t₀)))) → (¬b → Tendsto (fun s : ℝ => ((a (s, t₀), Ψ (u (s, t₀))) : Tgt N)) atTop (𝓝 c)) →
        DecaysOn S' M μ b R fun p => ((a p, Ψ (u p)) : Tgt N) - c := by
  obtain ⟨V, hV, L₀, C, hL₀, hC, h⟩ := exists_jcyl_decay J hΨ a₀ q₀ hμ hμ'
  refine ⟨V, hV, fun S => ⟨S + L₀, C * Real.exp (μ * (S + 4)) * (1 + Real.exp (2 * μ) / μ), 2 * S + 2 * L₀ + 4, by linarith, fun a u b R c t₀ hu hin hR hc hc' => ?_⟩⟩
  have hmem : ∀ s, s ∈ cylI S (cylTop b S R) ↔ S < s ∧ (b → s < R - S) := fun s => mem_cylI_top
  have hop : IsOpen (cylI S (cylTop b S R)) := isOpen_cylI _ _
  have hsub : {p : ℝ × ℝ | S + L₀ < p.1 ∧ (b → p.1 < R / 2 + 2)} ⊆ cylI S (cylTop b S R) ×ˢ (univ : Set ℝ) := fun p hp =>
    ⟨(hmem _).2 ⟨by linarith [hp.1], fun hb => by linarith [hp.2 hb, hR hb]⟩, mem_univ _⟩
  refine decaysOn_of_derivs hμ (by positivity) ((hu.smooth_a.prodMk (hΨ.comp_contMDiffOn hu.smooth_u).contDiffOn).mono hsub) (fun s t => Prod.ext (hu.per_a s t) (congrArg Ψ (hu.per_u s t))) (fun j hj1 hj3 p hp1 hp2 => ?_) (fun hb => by linarith [hR hb]) hc hc'
  -- a finite part of the cylinder
  obtain ⟨s₂, h1, h2, h3⟩ : ∃ s₂ : ℝ, Ioo S s₂ ⊆ cylI S (cylTop b S R) ∧ p.1 + L₀ ≤ s₂ ∧ p.1 - S - 4 ≤ s₂ - p.1 := by
    by_cases hb : b
    · exact ⟨R - S, fun s hs => (hmem s).2 ⟨hs.1, fun _ => hs.2⟩, by linarith [hp2 hb, hR hb], by linarith [hp2 hb]⟩
    · exact ⟨2 * p.1 - S, fun s hs => (hmem s).2 ⟨hs.1, fun h => absurd h hb⟩, by linarith, by linarith⟩
  have h4 := h a u S s₂ ⟨hu.smooth_a.mono (prod_mono h1 subset_rfl), hu.smooth_u.mono (prod_mono h1 subset_rfl), hu.per_a, hu.per_u, fun p hp => hu.eq p ⟨h1 hp.1, hp.2⟩⟩ (fun p hp => hin p (h1 hp)) p hp1.le h2 j hj1 hj3
  refine h4.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  have h5 : p.1 - S - 4 ≤ min (p.1 - S) (s₂ - p.1) := le_min (by linarith) h3
  nlinarith

end SFT
