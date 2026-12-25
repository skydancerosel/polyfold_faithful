import SFT.Building.BundleTransitionRules
import GWMemoir.General.TransitionNeckFactor

/-!
# The local rule at an end

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2 and 11.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, the proof of
Proposition 3.39; blueprint for the stable buildings, 14.5.

The rule for the transported form near a point `z'` with a weight: near `z'` the change of the coordinates is `z ↦ z exp(A(t) + U(t, z, c'/z))`, with the gluing parameters `a'(t)` at `z'` and `a(t)` at
the corresponding neck of `S`; at a puncture `a = a' = 0`.

* `EndRel`: the values of the transported form on `∂_s`, for every map `σ` which gives the change of the coordinates: the value is `(Tσ)^*η` at `σ(s, t)` and, if `a ≠ 0`, `-(Tσ)^*η` at `(R - σ₁, ϑ - σ₂)`.
* **`isLocalRule_end`**: `EndRel` gives a local rule at `z'`.
* `eventually_lt_glLength`: `R → ∞` as `a → 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

/-- `R(a) → ∞` as `a → 0`. -/
theorem eventually_lt_glLength (M : ℝ) : ∀ᶠ a : ℂ in 𝓝 0, a ≠ 0 → M < glLength a := by
  have h1 : Tendsto (fun a : ℂ => ‖gluingConst a‖) (𝓝 0) (𝓝 0) := by
    have := (contDiff_gluingConst.continuous.norm).tendsto (0 : ℂ)
    rwa [gluingConst_zero, norm_zero] at this
  filter_upwards [h1.eventually (gt_mem_nhds (Real.exp_pos (-2 * Real.pi * M)))] with a ha h
  rw [gluingConst_eq h, General.norm_expPolar', Real.exp_lt_exp] at ha
  nlinarith [Real.pi_pos]

variable {X X' : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {W : EndSystem X} {W' : EndSystem X'}

/-- **The values of the transported form near an end.** `c'` is the gluing constant of `a'`; `σ` is any map near `q` which gives `z ↦ z exp(A + U(z, c'/z))` in polar coordinates. -/
def EndRel (J₀ : F →L[ℝ] F) (φ₁ φ₂ : OpenPartialHomeomorph X.S ℂ) (ψ : OpenPartialHomeomorph X'.S ℂ) (f : ℂ → ℂ) (a : ℂ) (M : Set X'.S) (T : ℝ) (η : X.S → E2 →L[ℝ] F) (η' : X'.S → E2 →L[ℝ] F) : Prop :=
  ∀ (σ : ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ), ContDiff ℝ ∞ σ → T ≤ q.1 → 1 ≤ (σ q).1 → X'.polar ψ q ∈ M → (∀ᶠ r in 𝓝 q, expPolar (σ r) = f (expPolar r)) →
    ((a ≠ 0 → (σ q).1 < glLength a / 2 + 1) → η' (X'.polar ψ q) (X'.ds ψ (X'.polar ψ q)) = conjMul J₀ ⟨(fderiv ℝ σ q (1, 0)).1, (fderiv ℝ σ q (1, 0)).2⟩ (η (X.polar φ₁ (σ q)) (X.ds φ₁ (X.polar φ₁ (σ q))))) ∧
    (a ≠ 0 → glLength a / 2 - 1 < (σ q).1 → (σ q).1 < glLength a → η' (X'.polar ψ q) (X'.ds ψ (X'.polar ψ q)) = -conjMul J₀ ⟨(fderiv ℝ σ q (1, 0)).1, (fderiv ℝ σ q (1, 0)).2⟩
      (η (X.polar φ₂ (glLength a - (σ q).1, glTwist a - (σ q).2)) (X.ds φ₂ (X.polar φ₂ (glLength a - (σ q).1, glTwist a - (σ q).2)))))

variable {T : Type*} [TopologicalSpace T] {θ : T → P} {M : T → Set X'.S} {K : T → (X.S → E2 →L[ℝ] F) → (X'.S → E2 →L[ℝ] F) → Prop} {t₀ : T}

/-- **The local rule at an end.** -/
theorem isLocalRule_end {β : ℝ → ℝ} (hβ : IsCutoff β) {φ₁ φ₂ : OpenPartialHomeomorph X.S ℂ} {ψ : OpenPartialHomeomorph X'.S ℂ} {z₁ z₂ : X.S} {z' : X'.S} (hφ₁ : W.IsDisk φ₁ z₁) (hφ₂ : W.IsDisk φ₂ z₂)
    (hψ : W'.IsDisk ψ z') (hz₁ : z₁ ∈ W.pts) (hz₂ : z₂ ∈ W.pts) (hz' : z' ∈ W'.pts) (hw₁ : ∀ m, W'.w m z' ≤ W.w m z₁) (hw₂ : ∀ m, W'.w m z' ≤ W.w m z₂) (hθ : ContinuousAt θ t₀)
    {A Bf a a' : P → ℂ} {U : P × (ℂ × ℂ) → ℂ} (hA : ∀ᶠ w in 𝓝 (θ t₀), ContDiffAt ℝ ∞ A w) (hB : ContinuousAt Bf (θ t₀)) (hU : ∀ᶠ z in 𝓝 (θ t₀, (0 : ℂ × ℂ)), ContDiffAt ℝ ∞ U z) (hU0 : ∀ w, U (w, 0) = 0)
    (ha : ContDiff ℝ ∞ a) (ha' : ContDiff ℝ ∞ a') (ha0 : a (θ t₀) = 0) (ha0' : a' (θ t₀) = 0) (hab : ∀ᶠ t in 𝓝 t₀, gluingConst (a (θ t)) = gluingConst (a' (θ t)) * Complex.exp (Bf (θ t)))
    (hK : ∀ t η η', K t η η' → (∀ y v, η' y (X'.j.J y v) = -J₀ (η' y v)) ∧ η' z' = 0) (hM : ∀ᶠ t in 𝓝 t₀, a' (θ t) ≠ 0 → ∀ q : ℝ × ℝ, 0 ≤ q.1 → X'.polar ψ q ∈ M t → q.1 < glLength (a' (θ t)) / 2 + 1)
    {T₂ : ℝ} (hval : ∀ᶠ t in 𝓝 t₀, ∀ η η', K t η η' → EndRel J₀ φ₁ φ₂ ψ (neckFactor A U (θ t) (gluingConst (a' (θ t)))) (a (θ t)) (M t) T₂ η η') :
    IsLocalRule hJ δ h0 hmono W W' θ M K t₀ z' := by
  have n1 : {w | ‖a w‖ < 1 / 2} ∈ 𝓝 (θ t₀) := (ha.continuous.norm.isOpen_preimage _ isOpen_Iio).mem_nhds (by simp [ha0])
  obtain ⟨B, Ψ, M₀, T₁, b1, b2, b3, b4, b5⟩ := exists_neckMap (T₀ := max 1 T₂) (C := ‖Bf (θ t₀)‖ + 1) hA hU (Eventually.of_forall hU0) (Eventually.of_forall fun w => ha'.contDiffAt) ha0' n1
  have hT1 : 1 ≤ T₁ := (le_max_left _ _).trans b4
  refine ⟨_, endDisc ψ T₁, mem_endDisc_self hψ.hol T₁, b5.isTransferOn hβ hβ hJ b2 ha ha' (fun t ht => b3 ht) hψ hz' (isReadCut_disk hφ₁ hz₁ hw₁) (isReadCut_disk hφ₂ hz₂ hw₂), ?_⟩
  have ta : Tendsto (fun t => a (θ t)) (𝓝 t₀) (𝓝 0) := by rw [← ha0]; exact ha.continuous.continuousAt.tendsto.comp hθ
  filter_upwards [hθ.eventually (b1.mem_nhds b2), hab, hM, hval, ta.eventually (eventually_lt_glLength (2 * M₀ + 2)), (hB.tendsto.comp hθ).norm.eventually (gt_mem_nhds (lt_add_one _))] with t c1 c2 c3 c4 c5 c6 η η' hk y hy hyM
  obtain ⟨k1, k2⟩ := hK t η η' hk
  by_cases hy0 : ψ y = 0
  · have e : y = z' := ψ.injOn hy.1 hψ.hol.1 (hy0.trans hψ.hol.2.1.symm)
    rw [neckForm_apply, endForm_zero hy0, e, k2]
  obtain ⟨q, hq⟩ := General.exists_expPolar hy0
  have hq' : ψ y = expPolar q := hq.symm
  have hqT := lt_of_mem_endDisc hy hq'
  have hyq : X'.polar ψ q = y := by change ψ.symm (expPolar q) = y; rw [hq, ψ.left_inv hy.1]
  have hq0 : 0 ≤ q.1 := by linarith
  have hs : a' (θ t) ≠ 0 → q.1 < glLength (a' (θ t)) / 2 + 1 := fun h => c3 h q hq0 (hyq.symm ▸ hyM)
  have hform : ∀ᶠ r in 𝓝 q, expPolar (Ψ (θ t, r)) = neckFactor A U (θ t) (gluingConst (a' (θ t))) (expPolar r) := by
    have h1 : ∀ᶠ r : ℝ × ℝ in 𝓝 q, T₁ < r.1 := continuousAt_fst.eventually (lt_mem_nhds hqT)
    have h2 : ∀ᶠ r : ℝ × ℝ in 𝓝 q, a' (θ t) ≠ 0 → r.1 < glLength (a' (θ t)) / 2 + 1 := by
      by_cases h : a' (θ t) = 0
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · exact (continuousAt_fst.eventually (gt_mem_nhds (hs h))).mono fun _ h _ => h
    filter_upwards [h1, h2] with r r1 r2
    exact (b5.formula _ c1 r r1.le fun h => by linarith [r2 h]).2
  have hσ1 := (b5.formula _ c1 q hqT.le fun h => by linarith [hs h]).1
  have h10 : (1 : ℝ) ≤ max 1 T₂ := le_max_left _ _
  have hσ : ContDiff ℝ ∞ fun r => Ψ (θ t, r) := b5.hyp.smooth.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨v1, v2⟩ := c4 η η' hk (fun r => Ψ (θ t, r)) q hσ (((le_max_right _ _).trans b4).trans hqT.le) (h10.trans hσ1) (hyq.symm ▸ hyM) hform
  rw [hyq] at v1 v2
  have hz : a (θ t) = 0 ↔ a' (θ t) = 0 := by
    rw [← gluingConst_eq_zero_iff, c2, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _), gluingConst_eq_zero_iff]
  by_cases h' : a' (θ t) = 0
  · have h := hz.2 h'
    have h3 := b5.neckForm_eq_zero (X := X) (β := β) (β' := β) (M := M₀) (J₀ := J₀) (φ₁ := φ₁) (φ₂ := φ₂) (η := η) (η' := η' y) c1 h10 hψ.hol hy.1 hq' hqT.le (k1 y) h' Real.smoothTransition (v1 fun h1 => absurd h h1)
    rw [← h] at h3
    exact h3
  · have h : a (θ t) ≠ 0 := fun h => h' (hz.1 h)
    have hR : glLength (a' (θ t)) ≤ glLength (a (θ t)) + (‖Bf (θ t₀)‖ + 1) := by
      have h3 := congrArg norm c2
      rw [norm_mul, gluingConst_eq h, gluingConst_eq h', General.norm_expPolar', General.norm_expPolar', Complex.norm_exp, ← Real.exp_add, Real.exp_eq_exp] at h3
      have h4 := (abs_le.1 (Complex.abs_re_le_norm (Bf (θ t)))).2
      have h5 : 0 < ‖Bf (θ t₀)‖ + 1 := by positivity
      simp only [Function.comp_apply] at c6
      have h6 : 2 * Real.pi * glLength (a' (θ t)) ≤ 2 * Real.pi * glLength (a (θ t)) + (‖Bf (θ t₀)‖ + 1) := by linarith
      nlinarith [Real.pi_gt_three]
    refine b5.neckForm_eq hβ c1 h10 hψ.hol hy.1 hq' hqT.le (k1 y) h h' hR (c5 h).le (by linarith [hs h']) ?_
    rw [hβ.one_of_le _ (by linarith [hs h']), one_smul, map_sub, map_smul, map_smul]
    have w1 : ∀ s : ℝ, 1 ≤ s → β s = 0 := fun s hs => by have := hβ.symm s; rw [hβ.one_of_le (-s) (by linarith)] at this; linarith
    have e1 : β ((Ψ (θ t, q)).1 - glLength (a (θ t)) / 2) • η' y (X'.ds ψ y) = β ((Ψ (θ t, q)).1 - glLength (a (θ t)) / 2) • conjMul J₀ ⟨(fderiv ℝ (fun r => Ψ (θ t, r)) q (1, 0)).1, (fderiv ℝ (fun r => Ψ (θ t, r)) q (1, 0)).2⟩
        (η (X.polar φ₁ (Ψ (θ t, q))) (X.ds φ₁ (X.polar φ₁ (Ψ (θ t, q))))) := by
      by_cases h4 : (Ψ (θ t, q)).1 < glLength (a (θ t)) / 2 + 1
      · rw [v1 fun _ => h4]
      · rw [w1 _ (by linarith), zero_smul, zero_smul]
    have hle : (Ψ (θ t, q)).1 < glLength (a (θ t)) := by
      have := b5.le _ c1 q hqT.le h' (by linarith [hs h']) _ hR
      linarith [c5 h]
    have e2 : (1 - β ((Ψ (θ t, q)).1 - glLength (a (θ t)) / 2)) • η' y (X'.ds ψ y) = -((1 - β ((Ψ (θ t, q)).1 - glLength (a (θ t)) / 2)) • conjMul J₀ ⟨(fderiv ℝ (fun r => Ψ (θ t, r)) q (1, 0)).1, (fderiv ℝ (fun r => Ψ (θ t, r)) q (1, 0)).2⟩
        (η (X.polar φ₂ (glLength (a (θ t)) - (Ψ (θ t, q)).1, glTwist (a (θ t)) - (Ψ (θ t, q)).2)) (X.ds φ₂ (X.polar φ₂ (glLength (a (θ t)) - (Ψ (θ t, q)).1, glTwist (a (θ t)) - (Ψ (θ t, q)).2))))) := by
      by_cases h4 : glLength (a (θ t)) / 2 - 1 < (Ψ (θ t, q)).1
      · rw [v2 h h4 hle, smul_neg]
      · rw [hβ.one_of_le _ (by linarith), sub_self, zero_smul, zero_smul, neg_zero]
    rw [← e1, sub_eq_add_neg, ← e2, ← add_smul]
    simp

end SFT
