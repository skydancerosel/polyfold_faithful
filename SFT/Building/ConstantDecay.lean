import SFT.Building.ConvergesElliptic
import GWMemoir.General.CylinderDecay

/-!
# Holomorphic cylinders near a point decay exponentially

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 10.2; McDuff–Salamon, *J-holomorphic curves and symplectic topology*, Lemma 4.7.3; HWZ,
*Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179.

`J` is a smooth field of endomorphisms of a vector space `V` with `J² = -1`, defined near `y₀`; the maps are solutions of `f_t = J(f) f_s` on `(s₁, s₂) × ℝ/ℤ`. No form on `V` is given: the constant form
`ω(a, b) = ⟨J₀ a, b⟩ + ⟨J₀² a, J₀ b⟩`, `J₀ = J(y₀)`, tames `J` near `y₀`, and almost with the constants of the compatible case; this is enough for every rate `μ < 2π`.

* `exists_const_form`: the constant form.
* `exists_energy_decay`: the energy of the middle part of a cylinder near `y₀` decays with the rate `2μ`.
* **`exists_const_decay`**: there are a ball about `y₀`, a length `L₀` and constants `C_n` such that every solution on `(s₁, s₂) × ℝ/ℤ` with values in the ball has derivatives at most `C_n e^{-μ d(z)}`,
  `d(z)` the distance of `z` from the ends, for `d(z) ≥ L₀`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

section Inner

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The constant form -/

/-- **A form for which `J₀` is compatible**, with `|a|² ≤ ω(a, J₀ a)`. -/
theorem exists_const_form {J₀ : E →L[ℝ] E} (h : ∀ v, J₀ (J₀ v) = -v) : ∃ W : E →L[ℝ] E →L[ℝ] ℝ, LinearCompatible W J₀ ∧ ∀ a, ‖a‖ ^ 2 ≤ W a (J₀ a) := by
  let g : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let W : E →L[ℝ] E →L[ℝ] ℝ := g.comp J₀ - ((ContinuousLinearMap.compL ℝ E E ℝ).flip J₀).comp g
  have hW : ∀ a b, W a b = inner ℝ (J₀ a) b - inner ℝ a (J₀ b) := fun a b => rfl
  have hc : ∀ a b : E, inner ℝ a b = inner ℝ b a := fun a b => real_inner_comm b a
  have e : ∀ a, W a (J₀ a) = ‖J₀ a‖ ^ 2 + ‖a‖ ^ 2 := fun a => by
    rw [hW, h, inner_neg_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
  refine ⟨W, ⟨fun a b => ?_, h, fun a b => ?_, fun a => ?_⟩, fun a => ?_⟩
  · rw [hW, hW, hc (J₀ a) b, hc a (J₀ b)]; ring
  · rw [hW, hW, h, h, inner_neg_left, inner_neg_right]; ring
  · rw [e]; positivity
  · rw [e]; nlinarith [sq_nonneg ‖J₀ a‖]

/-- `J` near `J₀` is almost compatible with the form. -/
theorem exists_near_form {J₀ : E →L[ℝ] E} {W : E →L[ℝ] E →L[ℝ] ℝ} (hW : LinearCompatible W J₀) (hW1 : ∀ a, ‖a‖ ^ 2 ≤ W a (J₀ a)) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2) :
    ∃ τ, 0 < τ ∧ ∀ T : E →L[ℝ] E, ‖T - J₀‖ ≤ τ → ∀ v, ‖v‖ ^ 2 ≤ 2 * W v (T v) ∧ W (T v) (J₀ (T v)) ≤ (1 + 2 * θ) * W v (T v) := by
  set m := ‖W‖ with hm
  set j := ‖J₀‖ with hj
  have hm0 : 0 ≤ m := norm_nonneg _
  have hj0 : 0 ≤ j := norm_nonneg _
  set D := m * (j ^ 2 + j + 2) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨min 1 (θ / (D + 1)), lt_min one_pos (by positivity), fun T hT v => ?_⟩
  set τ := ‖T - J₀‖ with hτ
  have hτ0 : 0 ≤ τ := norm_nonneg _
  have hτ1 : τ ≤ 1 := hT.trans (min_le_left _ _)
  have hDτ : D * τ ≤ θ := by
    have h1 := (le_div_iff₀ (by positivity : 0 < D + 1)).1 (hT.trans (min_le_right _ _))
    nlinarith
  set e := (T - J₀) v with he
  have hTv : T v = J₀ v + e := by rw [he, sub_apply]; abel
  have he1 : ‖e‖ ≤ τ * ‖v‖ := (T - J₀).le_opNorm v
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
  have hWb : ∀ a b, |W a b| ≤ m * ‖a‖ * ‖b‖ := fun a b => W.le_opNorm₂ a b
  have hJb : ∀ a, ‖J₀ a‖ ≤ j * ‖a‖ := fun a => J₀.le_opNorm a
  have b1 : |W v e| ≤ m * τ * ‖v‖ ^ 2 := (hWb _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left he1 (mul_nonneg hm0 hv0)])
  have b2 : |W e (J₀ (J₀ v))| ≤ m * τ * ‖v‖ ^ 2 := by
    rw [hW.sq, map_neg, abs_neg]
    exact (hWb _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left he1 (mul_nonneg hm0 hv0)])
  have b3 : |W (J₀ v) (J₀ e)| ≤ m * j ^ 2 * τ * ‖v‖ ^ 2 := by
    refine (hWb _ _).trans ?_
    calc m * ‖J₀ v‖ * ‖J₀ e‖ ≤ m * (j * ‖v‖) * (j * (τ * ‖v‖)) := by
          gcongr
          · exact hJb v
          · exact (hJb e).trans (by gcongr)
      _ = _ := by ring
  have b4 : |W e (J₀ e)| ≤ m * j * τ * ‖v‖ ^ 2 := by
    refine (hWb _ _).trans ?_
    calc m * ‖e‖ * ‖J₀ e‖ ≤ m * (τ * ‖v‖) * (j * (1 * ‖v‖)) := by
          gcongr
          exact (hJb e).trans (by gcongr; exact he1.trans (by gcongr))
      _ = _ := by ring
  have e1 : W v (T v) = W v (J₀ v) + W v e := by rw [hTv, map_add]
  have e2 : W (T v) (J₀ (T v)) = W v (J₀ v) + W (J₀ v) (J₀ e) + W e (J₀ (J₀ v)) + W e (J₀ e) := by
    rw [hTv, map_add, map_add, add_apply, map_add, map_add, hW.inv]; ring
  have hs : m * τ * ‖v‖ ^ 2 + m * τ * ‖v‖ ^ 2 + m * j ^ 2 * τ * ‖v‖ ^ 2 + m * j * τ * ‖v‖ ^ 2 ≤ θ * ‖v‖ ^ 2 := by
    calc _ = D * τ * ‖v‖ ^ 2 := by rw [hD]; ring
      _ ≤ _ := by gcongr
  have p1 : 0 ≤ m * τ * ‖v‖ ^ 2 := by positivity
  have p2 : 0 ≤ m * j ^ 2 * τ * ‖v‖ ^ 2 := by positivity
  have p3 : 0 ≤ m * j * τ * ‖v‖ ^ 2 := by positivity
  have hv2 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  have q0 := hW1 v
  have q1 := abs_le.1 b1
  have q2 := abs_le.1 b2
  have q3 := abs_le.1 b3
  have q4 := abs_le.1 b4
  have r1 : ‖v‖ ^ 2 ≤ 2 * W v (T v) := by nlinarith
  refine ⟨r1, ?_⟩
  have r2 : W (T v) (J₀ (T v)) ≤ W v (T v) + θ * ‖v‖ ^ 2 := by linarith [q1.1, q2.2, q3.2, q4.2]
  nlinarith

/-! ## 2. The decay of the energy -/

/-- The constant form, with its primitive `½ ω(y, ·)`. -/
def constPrim (W : E →L[ℝ] E →L[ℝ] ℝ) (h : ∀ a b, W a b = -W b a) : AreaPrim E where
  om _ := W
  lam p := (1 / 2 : ℝ) • W p
  lam' _ := (1 / 2 : ℝ) • W
  hasDeriv p := ((1 / 2 : ℝ) • W).hasFDerivAt
  cont_lam' := continuous_const
  cont_om := continuous_const
  d_lam p a b := by
    change (1 / 2 : ℝ) • W a b - (1 / 2 : ℝ) • W b a = W a b
    rw [h b a, smul_eq_mul, smul_eq_mul]; ring

variable {Jc : E → E →L[ℝ] E} {y₀ : E} {U : Set E}

/-- **The energy of the middle part decays.** -/
theorem exists_energy_decay (hU : IsOpen U) (hy : y₀ ∈ U) (hs : ContDiffOn ℝ ∞ Jc U) (hsq : ∀ y ∈ U, ∀ v, Jc y (Jc y v) = -v) {μ : ℝ} (hμ : 0 < μ) (hμ' : μ < 2 * Real.pi) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ closedBall y₀ r ⊆ U ∧ ∀ (f : ℂ → E) (a b s₁ s₂ : ℝ), IsLocalCurve Jc {z : ℂ | a < z.re ∧ z.re < b} f → (∀ z, f (z + Complex.I) = f z) → a < s₁ → s₂ < b →
      (∀ z : ℂ, z.re ∈ Icc s₁ s₂ → f z ∈ closedBall y₀ r ∧ ‖fderiv ℝ f z‖ ≤ 1) → ∀ σ h d : ℝ, 0 ≤ h → h ≤ d → s₁ ≤ σ - d → σ + d ≤ s₂ →
        ∫ s in (σ - h)..(σ + h), ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (pt s t) 1‖ ^ 2 ≤ C * Real.exp (-(2 * μ * (d - h))) := by
  have hπ := Real.pi_pos
  obtain ⟨W, hW, hW1⟩ := exists_const_form (hsq y₀ hy)
  -- the constants
  set κ₁ : ℝ := 1 / (2 * μ) with hκ₁
  have hκ10 : 0 < κ₁ := by positivity
  have hlt : 1 / (4 * Real.pi) < κ₁ := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  set κ : ℝ := (1 / (4 * Real.pi) + κ₁) / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ2 : 1 / (4 * Real.pi) < κ := by rw [hκ]; linarith
  have hκ3 : κ < κ₁ := by rw [hκ]; linarith
  set θ : ℝ := min (1 / 2) ((κ₁ - κ) / (2 * κ)) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hθκ : κ * (1 + 2 * θ) ≤ κ₁ := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * κ)).1 (min_le_right (1 / 2 : ℝ) ((κ₁ - κ) / (2 * κ)))
    rw [← hθ] at this
    linarith
  obtain ⟨τ, hτ, hnear⟩ := exists_near_form hW hW1 hθ0 (min_le_left _ _)
  have hcJ : ContinuousAt Jc y₀ := (hs.contDiffAt (hU.mem_nhds hy)).continuousAt
  obtain ⟨r₁, hr₁, h1⟩ := Metric.continuousAt_iff.1 hcJ τ hτ
  obtain ⟨r₂, hr₂, h2⟩ := Metric.isOpen_iff.1 hU y₀ hy
  let P := constPrim W hW.antisymm
  obtain ⟨δ, hδ, hiso⟩ := P.exists_isoperimetric (Jc := fun _ => Jc y₀) (isCompact_closedBall y₀ 1) continuousOn_const (fun _ _ => hW) one_pos (fun _ _ a => by rw [one_mul]; exact hW1 a) hκ2
  set r := min (min 1 (δ / 2)) (min (r₁ / 2) (r₂ / 2)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hrδ : r ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hrr1 : r ≤ r₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrr2 : r ≤ r₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hJn : ∀ y ∈ closedBall y₀ r, ‖Jc y - Jc y₀‖ ≤ τ := fun y hy' => by
    rw [← dist_eq_norm]; exact (h1 ((mem_closedBall.1 hy').trans_lt (by linarith))).le
  refine ⟨r, 4 * κ₁ * ‖W‖, hr0, by positivity, fun y hy' => h2 ((mem_closedBall.1 hy').trans_lt (by linarith)), fun f a b s₁ s₂ hf hper ha hb hin σ h d hh hhd hd1 hd2 => ?_⟩
  set O : Set ℂ := {z : ℂ | a < z.re ∧ z.re < b} with hO
  have hOo : IsOpen O := isOpen_strip a b
  have hmem : ∀ z : ℂ, z.re ∈ Icc s₁ s₂ → z ∈ O := fun z hz => ⟨ha.trans_le hz.1, hz.2.trans_lt hb⟩
  have hdc : ContinuousOn (fderiv ℝ f) O := (hf.smooth.fderiv_of_isOpen hOo (m := ∞) (by simp)).continuousOn
  have hfd : ∀ z ∈ O, HasFDerivAt f (fderiv ℝ f z) z := fun z hz => ((hf.smooth.contDiffAt (hOo.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  set e : ℂ → ℝ := fun z => W (fderiv ℝ f z 1) (fderiv ℝ f z Complex.I) with he
  have hec : ContinuousOn e O := (W.continuous.comp_continuousOn (hdc.clm_apply continuousOn_const)).clm_apply (hdc.clm_apply continuousOn_const)
  have hest : ∀ z : ℂ, z.re ∈ Icc s₁ s₂ → ‖fderiv ℝ f z 1‖ ^ 2 ≤ 2 * e z ∧ W (fderiv ℝ f z Complex.I) (Jc y₀ (fderiv ℝ f z Complex.I)) ≤ (1 + 2 * θ) * e z := fun z hz => by
    have h3 := hnear _ (hJn _ (hin z hz).1) (fderiv ℝ f z 1)
    simp only [he]
    rwa [← hf.holo z (hmem z hz)] at h3
  have he0 : ∀ z : ℂ, z.re ∈ Icc s₁ s₂ → 0 ≤ e z := fun z hz => by have := (hest z hz).1; nlinarith [sq_nonneg ‖fderiv ℝ f z 1‖]
  have heW : ∀ z : ℂ, z.re ∈ Icc s₁ s₂ → e z ≤ ‖W‖ := fun z hz => by
    have h3 : ∀ v : ℂ, ‖v‖ ≤ 1 → ‖fderiv ℝ f z v‖ ≤ 1 := fun v hv => ((fderiv ℝ f z).le_opNorm v).trans (mul_le_one₀ (hin z hz).2 (norm_nonneg _) hv)
    calc e z ≤ ‖W‖ * ‖fderiv ℝ f z 1‖ * ‖fderiv ℝ f z Complex.I‖ := (le_abs_self _).trans (W.le_opNorm₂ _ _)
      _ ≤ ‖W‖ * 1 * 1 := by
        gcongr
        · exact h3 1 (by simp)
        · exact h3 Complex.I (by simp)
      _ = _ := by ring
  have hs12 : s₁ ≤ s₂ := by linarith
  -- the mean over the circles, extended to a continuous function
  set mass : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..1, e (pt s t) with hmass
  set M : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..1, e (pt (projIcc s₁ s₂ hs12 s) t) with hM
  have hMc : Continuous M := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    have h1 : Continuous fun p : ℝ × ℝ => pt (projIcc s₁ s₂ hs12 p.1) p.2 := continuous_pt.comp ((continuous_subtype_val.comp ((continuous_projIcc (h := hs12)).comp continuous_fst)).prodMk continuous_snd)
    exact hec.comp_continuous h1 fun p => hmem _ (projIcc s₁ s₂ hs12 p.1).2
  have hMe : ∀ s ∈ Icc s₁ s₂, M s = mass s := fun s hs => by simp only [hM, projIcc_of_mem hs12 hs]; rfl
  set act : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..1, P.lam (f (pt s t)) (fderiv ℝ f (pt s t) Complex.I) with hact
  have hpd : ∀ z, fderiv ℝ f (z + Complex.I) = fderiv ℝ f z := fun z => by
    have h2 : (fun w => f (w + Complex.I)) = f := funext hper
    rw [← fderiv_comp_add_right (f := f) Complex.I, h2]
  -- Stokes
  have hst : ∀ s ∈ Icc s₁ s₂, ∀ s' ∈ Icc s₁ s₂, ∫ σ in s..s', mass σ = act s' - act s := fun s hs s' hs' => by
    set F : ℝ × ℝ → E := fun p => f (ptL p) with hF
    have hO' : IsOpen (ptL ⁻¹' O) := hOo.preimage ptL.continuous
    have hFs : ContDiffOn ℝ 2 F (ptL ⁻¹' O) := (hf.smooth.comp ptL.contDiff.contDiffOn fun _ hp => hp).of_le two_le_infty
    have hFd : ∀ p ∈ ptL ⁻¹' O, ∀ w, fderiv ℝ F p w = fderiv ℝ f (ptL p) (ptL w) := fun p hp w => by
      rw [show fderiv ℝ F p = (fderiv ℝ f (ptL p)).comp ptL from ((hfd _ hp).comp p ptL.hasFDerivAt).fderiv]; rfl
    have e1 : ptL (1, 0) = 1 := by rw [ptL_apply]; apply Complex.ext <;> simp
    have e2 : ptL (0, 1) = Complex.I := by rw [ptL_apply]; apply Complex.ext <;> simp
    have hss : uIcc s s' ⊆ Icc s₁ s₂ := uIcc_subset_Icc hs hs'
    have hOm : ∀ σ ∈ uIcc s s', ∀ t : ℝ, (σ, t) ∈ ptL ⁻¹' O := fun σ hσ t => hmem _ (by rw [ptL_apply]; exact hss hσ)
    have hg := AreaPrimGreen.green P hO' hFs (a := s) (b := s') (c := 0) (d := 1) fun p hp => hOm p.1 hp.1 p.2
    have hv : ∀ σ t, F (σ, t) = f (pt σ t) := fun σ t => by rw [hF]; simp only [ptL_apply]
    have hFd' : ∀ σ ∈ uIcc s s', ∀ (t : ℝ) (w : ℝ × ℝ), fderiv ℝ F (σ, t) w = fderiv ℝ f (pt σ t) (ptL w) := fun σ hσ t w => by rw [hFd _ (hOm σ hσ t), ptL_apply (σ, t)]
    have hb1 : ∫ σ in s..s', P.lam (F (σ, 1)) (fderiv ℝ F (σ, 1) (1, 0)) = ∫ σ in s..s', P.lam (F (σ, 0)) (fderiv ℝ F (σ, 0) (1, 0)) := by
      refine intervalIntegral.integral_congr fun σ hσ => ?_
      have h3 : pt σ 1 = pt σ 0 + Complex.I := by simpa using pt_add_one σ 0
      simp only [hFd' σ hσ, hv]
      rw [h3, hper, hpd]
    have hac : ∀ σ ∈ uIcc s s', ∫ t in (0 : ℝ)..1, P.lam (F (σ, t)) (fderiv ℝ F (σ, t) (0, 1)) = act σ := fun σ hσ => by
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [hFd' σ hσ, hv, e2]
    rw [hb1, sub_self, sub_zero, hac s' right_mem_uIcc, hac s left_mem_uIcc] at hg
    rw [← hg]
    refine intervalIntegral.integral_congr fun σ hσ => intervalIntegral.integral_congr fun t _ => ?_
    simp only [hFd' σ hσ, e1, e2]
    rfl
  -- the inequality for the circles
  have hac : ∀ s ∈ Icc s₁ s₂, |act s| ≤ κ₁ * mass s := fun s hs => by
    set γ : ℝ → E := fun t => f (pt s t) with hγ
    have hd : ∀ t, HasDerivAt γ (fderiv ℝ f (pt s t) Complex.I) t := fun t => (hfd _ (hmem (pt s t) hs)).comp_hasDerivAt t (hasDerivAt_pt_im s t)
    have hγs : ContDiff ℝ 2 γ := contDiff_iff_contDiffAt.2 fun t => by
      have h1 : ContDiff ℝ 2 fun t : ℝ => ptL (s, t) := ptL.contDiff.comp (contDiff_const.prodMk contDiff_id)
      have h2 : (fun t : ℝ => ptL (s, t)) = fun t => pt s t := funext fun t => ptL_apply _
      rw [h2] at h1
      exact ((hf.smooth.contDiffAt (hOo.mem_nhds (hmem (pt s t) hs))).of_le two_le_infty).comp t h1.contDiffAt
    have h01 : γ 0 = γ 1 := by
      have h3 : pt s 1 = pt s 0 + Complex.I := by simpa using pt_add_one s 0
      simp only [hγ]; rw [h3, hper]
    have hball : ∀ t, γ t ∈ closedBall y₀ r := fun t => (hin (pt s t) hs).1
    have h4 := hiso γ hγs h01 (fun t _ => closedBall_subset_closedBall hr1 (hball t)) fun t _ => by
      have := dist_triangle_right (γ t) (γ 0) y₀
      rw [← dist_eq_norm]; linarith [mem_closedBall.1 (hball t), mem_closedBall.1 (hball 0)]
    simp only [(hd _).deriv] at h4
    refine h4.trans ?_
    have c1 : ContinuousOn (fun t : ℝ => e (pt s t)) (uIcc 0 1) := hec.comp (continuous_pt.comp (continuous_const.prodMk continuous_id)).continuousOn fun t _ => hmem _ hs
    have c0 : ContinuousOn (fun t : ℝ => fderiv ℝ f (pt s t) Complex.I) (uIcc 0 1) :=
      (hdc.clm_apply continuousOn_const).comp (continuous_pt.comp (continuous_const.prodMk continuous_id)).continuousOn fun t _ => hmem _ hs
    have c2 : ContinuousOn (fun t : ℝ => W (fderiv ℝ f (pt s t) Complex.I) (Jc y₀ (fderiv ℝ f (pt s t) Complex.I))) (uIcc 0 1) :=
      (W.continuous.comp_continuousOn c0).clm_apply ((Jc y₀).continuous.comp_continuousOn c0)
    have h5 : ∫ t in (0 : ℝ)..1, W (fderiv ℝ f (pt s t) Complex.I) (Jc y₀ (fderiv ℝ f (pt s t) Complex.I)) ≤ (1 + 2 * θ) * mass s := by
      rw [hmass, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on zero_le_one c2.intervalIntegrable (c1.intervalIntegrable.const_mul _) fun t _ => (hest (pt s t) hs).2
    have h6 : 0 ≤ mass s := intervalIntegral.integral_nonneg zero_le_one fun t _ => he0 (pt s t) hs
    calc κ * ∫ t in (0 : ℝ)..1, W (fderiv ℝ f (pt s t) Complex.I) (Jc y₀ (fderiv ℝ f (pt s t) Complex.I)) ≤ κ * ((1 + 2 * θ) * mass s) := by gcongr
      _ = κ * (1 + 2 * θ) * mass s := by ring
      _ ≤ _ := by gcongr
  have hmW : ∀ s ∈ Icc s₁ s₂, mass s ≤ ‖W‖ := fun s hs => by
    have c1 : ContinuousOn (fun t : ℝ => e (pt s t)) (uIcc 0 1) := hec.comp (continuous_pt.comp (continuous_const.prodMk continuous_id)).continuousOn fun t _ => hmem _ hs
    have := intervalIntegral.integral_mono_on (zero_le_one' ℝ) c1.intervalIntegrable (g := fun _ => ‖W‖) (intervalIntegrable_const (μ := volume) (c := ‖W‖)) fun t _ => heW (pt s t) hs
    simpa using this
  -- the differential inequality
  set Φ : ℝ → ℝ := fun T => ∫ s in (σ - T)..(σ + T), M s with hΦ
  have hd0 : 0 ≤ d := hh.trans hhd
  have hinT : ∀ T ∈ Icc 0 d, σ + T ∈ Icc s₁ s₂ ∧ σ - T ∈ Icc s₁ s₂ := fun T hT => ⟨⟨by linarith [hT.1], by linarith [hT.2]⟩, ⟨by linarith [hT.2], by linarith [hT.1]⟩⟩
  have hΦm : ∀ T ∈ Icc 0 d, Φ T = ∫ s in (σ - T)..(σ + T), mass s := fun T hT => intervalIntegral.integral_congr fun s hs => hMe s (uIcc_subset_Icc (hinT T hT).2 (hinT T hT).1 hs)
  have hder : ∀ T, HasDerivAt Φ (M (σ + T) + M (σ - T)) T := fun T => by
    have h1 : ∀ x, HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, M s) (M x) x := fun x => intervalIntegral.integral_hasDerivAt_right (hMc.intervalIntegrable _ _) (hMc.stronglyMeasurableAtFilter _ _) hMc.continuousAt
    have h4 := ((h1 (σ + T)).comp_const_add σ T).fun_sub ((h1 (σ - T)).comp_const_sub σ T)
    rw [sub_neg_eq_add] at h4
    exact h4.congr_of_eventuallyEq (Eventually.of_forall fun T => (intervalIntegral.integral_interval_sub_left (hMc.intervalIntegrable _ _) (hMc.intervalIntegrable _ _)).symm)
  have hle : ∀ T ∈ Icc 0 d, Φ T ≤ κ₁ * (M (σ + T) + M (σ - T)) := fun T hT => by
    obtain ⟨h1, h2⟩ := hinT T hT
    rw [hΦm T hT, hst _ h2 _ h1, hMe _ h1, hMe _ h2]
    linarith [hac _ h1, hac _ h2, le_abs_self (act (σ + T)), neg_abs_le (act (σ - T))]
  have hdd : d ∈ Icc 0 d := ⟨hd0, le_rfl⟩
  have hhI : h ∈ Icc 0 d := ⟨hh, hhd⟩
  have hΦd : Φ d ≤ 2 * κ₁ * ‖W‖ := by
    refine (hle d hdd).trans ?_
    rw [hMe _ (hinT d hdd).1, hMe _ (hinT d hdd).2]
    nlinarith [hmW _ (hinT d hdd).1, hmW _ (hinT d hdd).2]
  have hdec := exp_decay_of_le_deriv hκ10 (fun T _ => (hder T).hasDerivWithinAt) hle hhI
  have hexp : Real.exp (-(d - h) / κ₁) = Real.exp (-(2 * μ * (d - h))) := by congr 1; rw [hκ₁]; field_simp
  rw [hexp] at hdec
  -- the comparison with `|f_s|²`
  have hle2 : σ - h ≤ σ + h := by linarith
  have cN : ContinuousOn (fun z => ‖fderiv ℝ f z 1‖ ^ 2) O := ((hdc.clm_apply continuousOn_const).norm.pow 2)
  have hN : ContinuousOn (fun s => ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (pt s t) 1‖ ^ 2) (uIcc (σ - h) (σ + h)) := by
    have h1 : Continuous fun s : ℝ => ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (pt (projIcc s₁ s₂ hs12 s) t) 1‖ ^ 2 := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
      have h1 : Continuous fun p : ℝ × ℝ => pt (projIcc s₁ s₂ hs12 p.1) p.2 := continuous_pt.comp ((continuous_subtype_val.comp ((continuous_projIcc (h := hs12)).comp continuous_fst)).prodMk continuous_snd)
      exact cN.comp_continuous h1 fun p => hmem _ (projIcc s₁ s₂ hs12 p.1).2
    refine h1.continuousOn.congr fun s hs => ?_
    simp only [projIcc_of_mem hs12 (uIcc_subset_Icc (hinT h hhI).2 (hinT h hhI).1 hs)]
  have key : ∫ s in (σ - h)..(σ + h), ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (pt s t) 1‖ ^ 2 ≤ 2 * Φ h := by
    rw [hΦ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hle2 hN.intervalIntegrable ((hMc.const_mul 2).intervalIntegrable _ _) fun s hs => ?_
    have hs' : s ∈ Icc s₁ s₂ := ⟨(hinT h hhI).2.1.trans hs.1, hs.2.trans (hinT h hhI).1.2⟩
    rw [hMe s hs', hmass, ← intervalIntegral.integral_const_mul]
    have hc : ∀ {g : ℂ → ℝ}, ContinuousOn g O → IntervalIntegrable (fun t : ℝ => g (pt s t)) volume 0 1 := fun hg =>
      (hg.comp_continuous (continuous_pt.comp (continuous_const.prodMk continuous_id)) fun t => hmem (pt s t) hs').intervalIntegrable _ _
    exact intervalIntegral.integral_mono_on zero_le_one (hc cN) ((hc hec).const_mul 2) fun t _ => (hest (pt s t) hs').1
  calc _ ≤ 2 * Φ h := key
    _ ≤ 2 * (Real.exp (-(2 * μ * (d - h))) * (2 * κ₁ * ‖W‖)) := by gcongr; exact hdec.trans (by gcongr)
    _ = _ := by ring

/-- The derivative is controlled on small squares by the energy. -/
theorem sq_le_energy {f : ℂ → E} {O : Set ℂ} (hdc : ContinuousOn (fderiv ℝ f) O) (hper : ∀ z, f (z + Complex.I) = f z) {z : ℂ} (hO : ∀ w : ℂ, |w.re - z.re| ≤ 1 / 2 → w ∈ O) {ρ g : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2)
    (hg : 0 ≤ g) (h : ∀ w : ℂ, |w.re - z.re| ≤ ρ → |w.im - z.im| ≤ ρ → g ≤ ‖fderiv ℝ f w 1‖) :
    (2 * ρ) ^ 2 * g ^ 2 ≤ ∫ s in (z.re - 1 / 2)..(z.re + 1 / 2), ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (pt s t) 1‖ ^ 2 := by
  have hpd : ∀ z, fderiv ℝ f (z + Complex.I) = fderiv ℝ f z := fun z => by
    have h2 : (fun w => f (w + Complex.I)) = f := funext hper
    rw [← fderiv_comp_add_right (f := f) Complex.I, h2]
  set G : ℝ → ℝ → ℝ := fun s t => ‖fderiv ℝ f (pt s t) 1‖ ^ 2 with hG
  have hGp : ∀ s, Function.Periodic (G s) 1 := fun s t => by simp only [hG, pt_add_one, hpd]
  have cN : ContinuousOn (fun z => ‖fderiv ℝ f z 1‖ ^ 2) O := ((hdc.clm_apply continuousOn_const).norm.pow 2)
  have hh : z.re - 1 / 2 ≤ z.re + 1 / 2 := by linarith
  have c1 : ∀ s ∈ Icc (z.re - 1 / 2) (z.re + 1 / 2), Continuous (G s) := fun s hs => cN.comp_continuous (continuous_pt.comp (continuous_const.prodMk continuous_id)) fun t => hO _ (abs_le.2 ⟨by rw [pt_re]; linarith [hs.1], by rw [pt_re]; linarith [hs.2]⟩)
  have c2 : ContinuousOn (fun s => ∫ t in (0 : ℝ)..1, G s t) (Icc (z.re - 1 / 2) (z.re + 1 / 2)) := by
    have h1 : Continuous fun s : ℝ => ∫ t in (0 : ℝ)..1, G (projIcc _ _ hh s) t := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
      have h1 : Continuous fun p : ℝ × ℝ => pt (projIcc _ _ hh p.1) p.2 := continuous_pt.comp ((continuous_subtype_val.comp ((continuous_projIcc (h := hh)).comp continuous_fst)).prodMk continuous_snd)
      refine cN.comp_continuous h1 fun p => hO _ ?_
      have h2 := (projIcc _ _ hh p.1).2
      exact abs_le.2 ⟨by rw [pt_re]; linarith [h2.1], by rw [pt_re]; linarith [h2.2]⟩
    exact h1.continuousOn.congr fun s hs => by simp only [projIcc_of_mem hh hs]
  have i0 : ∀ s, 0 ≤ ∫ t in (0 : ℝ)..1, G s t := fun s => intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have i1 : ∀ s ∈ Icc (z.re - ρ) (z.re + ρ), 2 * ρ * g ^ 2 ≤ ∫ t in (0 : ℝ)..1, G s t := fun s hs => by
    have hs' : s ∈ Icc (z.re - 1 / 2) (z.re + 1 / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have e := (hGp s).intervalIntegral_add_eq 0 (z.im - 1 / 2)
    rw [zero_add] at e
    rw [e]
    calc 2 * ρ * g ^ 2 = ∫ t in (z.im - ρ)..(z.im + ρ), g ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ t in (z.im - ρ)..(z.im + ρ), G s t := by
        refine intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_const (μ := volume) (c := g ^ 2)) ((c1 s hs').intervalIntegrable _ _) fun t ht => ?_
        exact pow_le_pow_left₀ hg (h (pt s t) (abs_le.2 ⟨by rw [pt_re]; linarith [hs.1], by rw [pt_re]; linarith [hs.2]⟩) (abs_le.2 ⟨by rw [pt_im]; linarith [ht.1], by rw [pt_im]; linarith [ht.2]⟩)) 2
      _ ≤ _ := intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith) (Eventually.of_forall fun t => sq_nonneg _) ((c1 s hs').intervalIntegrable _ _)
  calc (2 * ρ) ^ 2 * g ^ 2 = ∫ s in (z.re - ρ)..(z.re + ρ), 2 * ρ * g ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ ∫ s in (z.re - ρ)..(z.re + ρ), ∫ t in (0 : ℝ)..1, G s t :=
      intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_const (μ := volume) (c := 2 * ρ * g ^ 2)) ((c2.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable) i1
    _ ≤ _ := intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith) (Eventually.of_forall fun s => i0 s) (c2.mono (by rw [uIcc_of_le hh])).intervalIntegrable

set_option maxHeartbeats 1600000 in
/-- **Holomorphic cylinders near a point decay exponentially**, with every rate below `2π`. -/
theorem exists_const_decay_inner (hU : IsOpen U) (hy : y₀ ∈ U) (hs : ContDiffOn ℝ ∞ Jc U) (hsq : ∀ y ∈ U, ∀ v, Jc y (Jc y v) = -v) {μ : ℝ} (hμ : 0 < μ) (hμ' : μ < 2 * Real.pi) :
    ∃ (r L₀ : ℝ) (C : ℕ → ℝ), 0 < r ∧ 0 < L₀ ∧ (∀ n, 0 ≤ C n) ∧ ∀ (f : ℂ → E) (s₁ s₂ : ℝ), IsLocalCurve Jc {z : ℂ | s₁ < z.re ∧ z.re < s₂} f → (∀ z, f (z + Complex.I) = f z) →
      (∀ z : ℂ, s₁ < z.re → z.re < s₂ → f z ∈ closedBall y₀ r) → ∀ z : ℂ, s₁ + L₀ ≤ z.re → z.re + L₀ ≤ s₂ → ∀ n, ‖iteratedFDeriv ℝ n (fderiv ℝ f) z‖ ≤ C n * Real.exp (-(μ * min (z.re - s₁) (s₂ - z.re))) := by
  obtain ⟨rE, CE, hrE, hCE, hrU, hE⟩ := exists_energy_decay hU hy hs hsq hμ hμ'
  obtain ⟨R, hR, hRU, hΩ⟩ := exists_frameDomain hU hs hsq hy
  set K := closedBall y₀ (R / 2) with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hKΩ : K ⊆ ball y₀ R := closedBall_subset_ball (by linarith)
  obtain ⟨ε, hε, hosc⟩ := exists_osc_gradient hΩ hKc hKΩ
  obtain ⟨M₀, hM₀, hM⟩ := exists_bound_on_compact hKc (hΩ.contDiffOn_inverse.continuousOn.mono hKΩ)
  obtain ⟨CJ, hCJ, hJ⟩ := exists_bound_on_compact hKc (hΩ.smooth.continuousOn.mono hKΩ)
  choose D hD0 hD using fun n => exists_curve_fderiv_bound hΩ hKc hKΩ n (r' := 1 / 4) (r := 1 / 2) (by norm_num)
  set M := M₀ + 1 with hMdef
  have hM1 : 0 < M := by positivity
  set θ := min 1 (1 / M) with hθ
  have hθ0 : 0 < θ := lt_min one_pos (by positivity)
  have hθM : M * θ ≤ 1 := by
    have := (le_div_iff₀ hM1).1 (min_le_right 1 (1 / M)); rw [← hθ] at this; linarith
  set ρ := 8 / θ with hρ
  have hρ0 : 0 < ρ := by positivity
  set B := D 1 * (M * Real.exp (μ / 2)) + 1 with hB
  have hB1 : 1 ≤ B := by have := mul_nonneg (hD0 1) (by positivity : 0 ≤ M * Real.exp (μ / 2)); linarith
  set κ := Real.sqrt (256 * B ^ 2 * (CE * Real.exp μ)) * (1 + CJ) ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set K₁ := max (Real.exp μ) κ with hK₁
  have hK₁0 : 0 < K₁ := lt_max_of_lt_left (Real.exp_pos _)
  refine ⟨min rE (min (R / 2) (ε / 2)), ρ + 1, fun n => D n * (M * (Real.exp (μ / 2) * (K₁ * Real.exp (μ * ρ)))), by positivity, by positivity, fun n => mul_nonneg (hD0 n) (by positivity), fun f s₁ s₂ hf hper hin => ?_⟩
  set O : Set ℂ := {z : ℂ | s₁ < z.re ∧ z.re < s₂} with hO
  have hOo : IsOpen O := isOpen_strip s₁ s₂
  have hdc : ContinuousOn (fderiv ℝ f) O := (hf.smooth.fderiv_of_isOpen hOo (m := ∞) (by simp)).continuousOn
  have hfK : MapsTo f O K := fun w hw => closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _)) (hin w hw.1 hw.2)
  -- the gradient away from the ends
  have hball : ∀ (z : ℂ) (x : ℝ), s₁ + x ≤ z.re → z.re + x ≤ s₂ → ball z x ⊆ O := fun z x h1 h2 w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    have h3 := abs_lt.1 ((Complex.abs_re_le_norm (w - z)).trans_lt hw)
    rw [Complex.sub_re] at h3
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hgrad : ∀ z : ℂ, s₁ + ρ ≤ z.re → z.re + ρ ≤ s₂ → ‖fderiv ℝ f z‖ ≤ θ := fun z h1 h2 => by
    have h3 := hball z ρ h1 h2
    have h4 := hosc f z ρ hρ0 (hf.mono h3) (hfK.mono h3 subset_rfl) (fun w hw => by
      have a1 := mem_closedBall.1 (hin w (h3 hw).1 (h3 hw).2)
      have hz := h3 (mem_ball_self hρ0)
      have a2 := mem_closedBall.1 (hin z hz.1 hz.2)
      have a3 : min rE (min (R / 2) (ε / 2)) ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
      rw [← dist_eq_norm]; linarith [dist_triangle_right (f w) (f z) y₀]) z (mem_ball_self (by positivity))
    rwa [show 8 / ρ = θ by rw [hρ]; field_simp] at h4
  set d : ℂ → ℝ := fun z => min (z.re - (s₁ + ρ)) (s₂ - ρ - z.re) with hd
  have hdle : ∀ z : ℂ, ∀ x : ℝ, x ≤ d z → s₁ + ρ + x ≤ z.re ∧ z.re + x ≤ s₂ - ρ := fun z x hx => ⟨by linarith [min_le_left (z.re - (s₁ + ρ)) (s₂ - ρ - z.re)], by linarith [min_le_right (z.re - (s₁ + ρ)) (s₂ - ρ - z.re)]⟩
  have hdlip : ∀ z w : ℂ, w ∈ ball z (1 / 2) → d z - 1 / 2 ≤ d w := fun z w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    have h3 := abs_lt.1 ((Complex.abs_re_le_norm (w - z)).trans_lt hw)
    rw [Complex.sub_re] at h3
    exact le_min (by linarith [min_le_left (z.re - (s₁ + ρ)) (s₂ - ρ - z.re), h3.1]) (by linarith [min_le_right (z.re - (s₁ + ρ)) (s₂ - ρ - z.re), h3.2])
  have hgd : ∀ z, 0 ≤ d z → ‖fderiv ℝ f z‖ ≤ θ := fun z hz => hgrad z (by linarith [(hdle z 0 hz).1]) (by linarith [(hdle z 0 hz).2])
  -- the consequences of a bound `A e^{-μ d}`
  have hstep : ∀ A : ℝ, 0 < A → (∀ w, 0 ≤ d w → ‖fderiv ℝ f w‖ ≤ A * Real.exp (-(μ * d w))) → ∀ z, 1 ≤ d z → ∀ n, ∀ w ∈ ball z (1 / 4),
      ‖iteratedFDeriv ℝ n (fderiv ℝ f) w‖ ≤ D n * (M * (Real.exp (μ / 2) * (A * Real.exp (-(μ * d z))))) := fun A hA hAb z hz n => by
    have h1 : ball z (1 / 2) ⊆ O := hball z _ (by linarith [(hdle z 1 hz).1]) (by linarith [(hdle z 1 hz).2])
    set ε' := min 1 (M * (Real.exp (μ / 2) * (A * Real.exp (-(μ * d z))))) with hε'
    have h2 := hD n f z ε' (lt_min one_pos (by positivity)) (min_le_left _ _) (hf.mono h1) (hfK.mono h1 subset_rfl) fun w hw => by
      have h3 := hdlip z w hw
      have h4 : ‖frameVec Jc y₀ f w‖ ≤ M * ‖fderiv ℝ f w‖ := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        have h5 : ‖fderiv ℝ f w 1‖ ≤ ‖fderiv ℝ f w‖ := by simpa using (fderiv ℝ f w).le_opNorm 1
        have h6 := hM (f w) (hfK (h1 hw))
        gcongr
        linarith
      refine le_min (h4.trans ((mul_le_mul_of_nonneg_left (hgd w (by linarith)) hM1.le).trans hθM)) (h4.trans (mul_le_mul_of_nonneg_left ((hAb w (by linarith)).trans ?_) hM1.le))
      rw [mul_left_comm, ← Real.exp_add]
      gcongr
      nlinarith
    exact fun w hw => (h2 w hw).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (hD0 n))
  -- the quadratic inequality
  have hquad : ∀ A : ℝ, 0 < A → (∀ w, 0 ≤ d w → ‖fderiv ℝ f w‖ ≤ A * Real.exp (-(μ * d w))) → ∀ z, 1 ≤ d z → (‖fderiv ℝ f z‖ * Real.exp (μ * d z)) ^ 2 ≤ κ * A := fun A hA hAb z hz => by
    set a := A * Real.exp (-(μ * d z)) with ha
    have ha0 : 0 < a := by positivity
    set g := ‖fderiv ℝ f z 1‖ with hg
    have hg0 : 0 ≤ g := norm_nonneg _
    have h1 : ball z (1 / 2) ⊆ O := hball z _ (by linarith [(hdle z 1 hz).1]) (by linarith [(hdle z 1 hz).2])
    have h1' : ball z (1 / 4) ⊆ O := (ball_subset_ball (by norm_num)).trans h1
    have hzO : z ∈ O := h1 (mem_ball_self (by norm_num))
    have hga : g ≤ a := by
      have h5 : ‖fderiv ℝ f z 1‖ ≤ ‖fderiv ℝ f z‖ := by simpa using (fderiv ℝ f z).le_opNorm 1
      exact h5.trans (hAb z (by linarith))
    have hfull : ‖fderiv ℝ f z‖ ≤ (1 + CJ) * g := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have e : fderiv ℝ f z v = v.re • fderiv ℝ f z 1 + v.im • Jc (f z) (fderiv ℝ f z 1) := by
        rw [← hf.holo z hzO, ← map_smul, ← map_smul, ← map_add]
        congr 1; apply Complex.ext <;> simp
      have b1 : ‖Jc (f z) (fderiv ℝ f z 1)‖ ≤ CJ * g := ((Jc (f z)).le_opNorm _).trans (by gcongr; exact hJ _ (hfK hzO))
      calc ‖fderiv ℝ f z v‖ ≤ |v.re| * g + |v.im| * ‖Jc (f z) (fderiv ℝ f z 1)‖ := by
            rw [e]; refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_smul, norm_smul]; rfl
        _ ≤ ‖v‖ * g + ‖v‖ * (CJ * g) := by gcongr; exacts [Complex.abs_re_le_norm v, Complex.abs_im_le_norm v]
        _ = _ := by ring
    -- the second derivative
    have hsec : ∀ w ∈ ball z (1 / 4), ‖fderiv ℝ (fderiv ℝ f) w‖ ≤ B * a := fun w hw => by
      rw [← norm_iteratedFDeriv_one]
      refine (hstep A hA hAb z hz 1 w hw).trans ?_
      rw [hB]; nlinarith
    have hd2 : ∀ w ∈ ball z (1 / 4), DifferentiableAt ℝ (fderiv ℝ f) w := fun w hw =>
      ((hf.smooth.fderiv_of_isOpen hOo (m := ∞) (by simp)).contDiffAt (hOo.mem_nhds (h1' hw))).differentiableAt (by simp)
    set ρ' := g / (16 * B * a) with hρ'
    have hBa : 0 < 16 * B * a := by positivity
    have hρ'0 : 0 ≤ ρ' := by positivity
    have hρ'e : ρ' * (16 * B * a) = g := div_mul_cancel₀ _ hBa.ne'
    have hρ'1 : ρ' ≤ 1 / 16 := by
      rw [hρ', div_le_iff₀ hBa]; nlinarith
    have hlow : ∀ w : ℂ, |w.re - z.re| ≤ ρ' → |w.im - z.im| ≤ ρ' → g / 2 ≤ ‖fderiv ℝ f w 1‖ := fun w hw hw' => by
      have h2 : ‖w - z‖ ≤ 2 * ρ' := (Complex.norm_le_abs_re_add_abs_im _).trans (by rw [Complex.sub_re, Complex.sub_im]; linarith)
      have h3 : w ∈ ball z (1 / 4) := by rw [mem_ball, dist_eq_norm]; linarith
      have h4 := (convex_ball z (1 / 4)).norm_image_sub_le_of_norm_fderiv_le hd2 hsec (mem_ball_self (by norm_num)) h3
      have h5 : ‖fderiv ℝ f w 1 - fderiv ℝ f z 1‖ ≤ g / 8 := by
        refine ((fderiv ℝ f w - fderiv ℝ f z).le_opNorm 1).trans ?_
        rw [norm_one, mul_one]
        refine h4.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
        rw [← hρ'e]; ring
      have h6 := norm_sub_norm_le (fderiv ℝ f z 1) (fderiv ℝ f w 1)
      rw [norm_sub_rev] at h6
      linarith
    have h7 := sq_le_energy hdc hper (z := z) (O := O) (fun w hw => ⟨by linarith [(abs_le.1 hw).1, (hdle z 1 hz).1], by linarith [(abs_le.1 hw).2, (hdle z 1 hz).2]⟩) hρ'0 (by linarith) (by positivity : 0 ≤ g / 2) hlow
    have h8 := hE f s₁ s₂ (s₁ + ρ) (s₂ - ρ) hf hper (by linarith) (by linarith) (fun w hw => ⟨closedBall_subset_closedBall (min_le_left _ _) (hin w (by linarith [hw.1]) (by linarith [hw.2])),
      (hgrad w hw.1 (by linarith [hw.2])).trans (min_le_left _ _)⟩) z.re (1 / 2) (d z) (by norm_num) (by linarith) (by linarith [(hdle z _ le_rfl).1]) (by linarith [(hdle z _ le_rfl).2])
    have h9 := h7.trans h8
    -- the algebra
    set X := Real.exp (μ * d z) with hX
    have hX0 : 0 < X := Real.exp_pos _
    have haX : a * X = A := by rw [ha, hX, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hexp : Real.exp (-(2 * μ * (d z - 1 / 2))) * X ^ 2 = Real.exp μ := by rw [hX, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have h10 : (g * X) ^ 4 ≤ 256 * B ^ 2 * (CE * Real.exp μ) * A ^ 2 := by
      have e1 : (g * X) ^ 4 = 256 * B ^ 2 * a ^ 2 * X ^ 4 * ((2 * ρ') ^ 2 * (g / 2) ^ 2) := by
        have e2 : ρ' ^ 2 * (256 * B ^ 2 * a ^ 2) = g ^ 2 := by rw [← hρ'e]; ring
        calc (g * X) ^ 4 = g ^ 2 * g ^ 2 * X ^ 4 := by ring
          _ = ρ' ^ 2 * (256 * B ^ 2 * a ^ 2) * g ^ 2 * X ^ 4 := by rw [e2]
          _ = _ := by ring
      rw [e1]
      calc _ ≤ 256 * B ^ 2 * a ^ 2 * X ^ 4 * (CE * Real.exp (-(2 * μ * (d z - 1 / 2)))) := by gcongr
        _ = 256 * B ^ 2 * (CE * (Real.exp (-(2 * μ * (d z - 1 / 2))) * X ^ 2)) * (a * X) ^ 2 := by ring
        _ = _ := by rw [hexp, haX]
    set k := 256 * B ^ 2 * (CE * Real.exp μ) with hk
    have hk0 : 0 ≤ k := by positivity
    have h11 : (g * X) ^ 2 ≤ Real.sqrt k * A := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow (Real.sqrt k), Real.sq_sqrt hk0]
      calc _ = (g * X) ^ 4 := by ring
        _ ≤ _ := h10
    calc (‖fderiv ℝ f z‖ * X) ^ 2 ≤ ((1 + CJ) * g * X) ^ 2 := by gcongr
      _ = (1 + CJ) ^ 2 * (g * X) ^ 2 := by ring
      _ ≤ (1 + CJ) ^ 2 * (Real.sqrt k * A) := by gcongr
      _ = κ * A := by rw [hκ]; ring
  -- the supremum
  have hsup : ∀ w, 0 ≤ d w → ‖fderiv ℝ f w‖ ≤ K₁ * Real.exp (-(μ * d w)) := by
    set S : Set ℝ := (fun w => ‖fderiv ℝ f w‖ * Real.exp (μ * d w)) '' {w | 0 ≤ d w} with hS
    have hbdd : BddAbove S := ⟨θ * Real.exp (μ * (s₂ - s₁)), by
      rintro _ ⟨w, hw, rfl⟩
      have h1 : d w ≤ s₂ - s₁ := by
        have h2 := hdle w (d w) le_rfl
        have h3 := hdle w 0 hw
        linarith [h2.1, h3.2]
      exact mul_le_mul (hgd w hw) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 hμ.le)) (Real.exp_pos _).le hθ0.le⟩
    have hle : ∀ w, 0 ≤ d w → ‖fderiv ℝ f w‖ * Real.exp (μ * d w) ≤ sSup S := fun w hw => le_csSup hbdd ⟨w, hw, rfl⟩
    have hconv : ∀ A w, ‖fderiv ℝ f w‖ * Real.exp (μ * d w) ≤ A → ‖fderiv ℝ f w‖ ≤ A * Real.exp (-(μ * d w)) := fun A w h => by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]; exact h
    have hA : sSup S ≤ K₁ := by
      by_contra hcon
      rw [not_le] at hcon
      set A := sSup S with hAd
      have hA0 : 0 < A := hK₁0.trans hcon
      have hne : S.Nonempty := by
        by_contra hne
        rw [not_nonempty_iff_eq_empty] at hne
        rw [hAd, hne, Real.sSup_empty] at hA0
        exact lt_irrefl _ hA0
      have hκA : κ < A := (le_max_right _ _).trans_lt hcon
      have hlt : max (Real.exp μ) (Real.sqrt (κ * A)) < A := max_lt ((le_max_left _ _).trans_lt hcon) (by
        rw [Real.sqrt_lt' hA0, sq]; exact mul_lt_mul_of_pos_right hκA hA0)
      obtain ⟨_, ⟨w, hw, rfl⟩, h1⟩ := exists_lt_of_lt_csSup hne hlt
      simp only at h1
      rcases le_or_gt 1 (d w) with h2 | h2
      · have h3 := hquad A hA0 (fun w hw => hconv A w (hle w hw)) w h2
        have h4 := Real.le_sqrt_of_sq_le h3
        exact absurd ((le_max_right _ _).trans_lt h1) (not_lt.2 h4)
      · have h3 : ‖fderiv ℝ f w‖ * Real.exp (μ * d w) ≤ 1 * Real.exp μ := mul_le_mul ((hgd w hw).trans (min_le_left _ _)) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le zero_le_one
        rw [one_mul] at h3
        exact absurd ((le_max_left _ _).trans_lt h1) (not_lt.2 h3)
    exact fun w hw => hconv K₁ w ((hle w hw).trans hA)
  intro z hz1 hz2 n
  have hdz : 1 ≤ d z := le_min (by linarith) (by linarith)
  refine (hstep K₁ hK₁0 hsup z hdz n z (mem_ball_self (by norm_num))).trans (le_of_eq ?_)
  have e1 : d z = min (z.re - s₁) (s₂ - z.re) - ρ := by
    rw [hd, ← min_sub_sub_right]; ring_nf
  rw [e1, show -(μ * (min (z.re - s₁) (s₂ - z.re) - ρ)) = μ * ρ + -(μ * min (z.re - s₁) (s₂ - z.re)) by ring, Real.exp_add]
  ring

end Inner

/-! ## 3. Any vector space -/

section Normed

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Jc : V → V →L[ℝ] V} {y₀ : V} {U : Set V}

/-- **Holomorphic cylinders near a point decay exponentially**, with every rate below `2π`. -/
theorem exists_const_decay (hU : IsOpen U) (hy : y₀ ∈ U) (hs : ContDiffOn ℝ ∞ Jc U) (hsq : ∀ y ∈ U, ∀ v, Jc y (Jc y v) = -v) {μ : ℝ} (hμ : 0 < μ) (hμ' : μ < 2 * Real.pi) :
    ∃ (r L₀ : ℝ) (C : ℕ → ℝ), 0 < r ∧ 0 < L₀ ∧ (∀ n, 0 ≤ C n) ∧ ∀ (f : ℂ → V) (s₁ s₂ : ℝ), IsLocalCurve Jc {z : ℂ | s₁ < z.re ∧ z.re < s₂} f → (∀ z, f (z + Complex.I) = f z) →
      (∀ z : ℂ, s₁ < z.re → z.re < s₂ → f z ∈ closedBall y₀ r) → ∀ z : ℂ, s₁ + L₀ ≤ z.re → z.re + L₀ ≤ s₂ → ∀ n, ‖iteratedFDeriv ℝ (n + 1) f z‖ ≤ C n * Real.exp (-(μ * min (z.re - s₁) (s₂ - z.re))) := by
  let T := toEuclidean (E := V)
  set Jc' : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) → EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    fun y => (T : V →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V))).comp ((Jc (T.symm y)).comp (T.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →L[ℝ] V)) with hJc'
  have hU' : IsOpen (T.symm ⁻¹' U) := hU.preimage T.symm.continuous
  have hs' : ContDiffOn ℝ ∞ Jc' (T.symm ⁻¹' U) := contDiffOn_const.clm_comp ((hs.comp T.symm.contDiff.contDiffOn fun _ h => h).clm_comp contDiffOn_const)
  obtain ⟨r, L₀, C, hr, hL, hC, h⟩ := exists_const_decay_inner (Jc := Jc') (y₀ := T y₀) hU' (by simpa using hy) hs' (fun y hy v => by
    change T (Jc (T.symm y) (T.symm (T (Jc (T.symm y) (T.symm v))))) = -v
    rw [T.symm_apply_apply, hsq _ hy, map_neg, T.apply_symm_apply]) hμ hμ'
  set c := ‖T.symm.toContinuousLinearMap‖ with hc
  set c' := ‖T.toContinuousLinearMap‖ with hc'
  refine ⟨r / (c' + 1), L₀, fun n => c * C n, by positivity, hL, fun n => mul_nonneg (norm_nonneg _) (hC n), fun f s₁ s₂ hf hper hin z hz1 hz2 n => ?_⟩
  set O : Set ℂ := {z : ℂ | s₁ < z.re ∧ z.re < s₂} with hO
  have hOo : IsOpen O := isOpen_strip s₁ s₂
  have hdf : ∀ z ∈ O, HasFDerivAt (fun z => T (f z)) (T.toContinuousLinearMap.comp (fderiv ℝ f z)) z := fun z hz =>
    T.toContinuousLinearMap.hasFDerivAt.comp z ((hf.smooth.contDiffAt (hOo.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hf' : IsLocalCurve Jc' O fun z => T (f z) := ⟨T.contDiff.comp_contDiffOn hf.smooth, fun z hz => by
    rw [(hdf z hz).fderiv]
    change T (fderiv ℝ f z Complex.I) = T (Jc (T.symm (T (f z))) (T.symm (T (fderiv ℝ f z 1))))
    rw [T.symm_apply_apply, T.symm_apply_apply, hf.holo z hz]⟩
  have h1 := h _ s₁ s₂ hf' (fun z => by rw [hper]) (fun z h1 h2 => by
    have h3 := mem_closedBall.1 (hin z h1 h2)
    rw [mem_closedBall, dist_eq_norm, ← map_sub]
    refine (T.toContinuousLinearMap.le_opNorm _).trans ?_
    rw [← dist_eq_norm]
    calc c' * dist (f z) y₀ ≤ (c' + 1) * (r / (c' + 1)) := by gcongr; linarith
      _ = r := mul_div_cancel₀ r (by positivity)) z hz1 hz2 n
  rw [norm_iteratedFDeriv_fderiv] at h1
  have hzO : z ∈ O := ⟨by linarith, by linarith⟩
  have hTf : ContDiffAt ℝ ∞ (fun z => T (f z)) z := T.contDiff.contDiffAt.comp z (hf.smooth.contDiffAt (hOo.mem_nhds hzO))
  have hT2 : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun z => T (f z)) z := hTf.of_le (by exact_mod_cast le_top)
  have h2 := T.symm.toContinuousLinearMap.norm_iteratedFDeriv_comp_left hT2 le_rfl
  have e : (fun z => T.symm.toContinuousLinearMap (T (f z))) = f := funext fun z => T.symm_apply_apply _
  have h3 : ‖iteratedFDeriv ℝ (n + 1) f z‖ ≤ c * ‖iteratedFDeriv ℝ (n + 1) (fun z => T (f z)) z‖ := by
    rw [show (T.symm.toContinuousLinearMap ∘ fun z => T (f z)) = f from e] at h2; exact h2
  refine h3.trans ((mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans (le_of_eq ?_))
  ring

end Normed

end SFT
