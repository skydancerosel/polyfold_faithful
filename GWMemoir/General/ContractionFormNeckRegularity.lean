import GWMemoir.General.ContractionFormBlocks

/-!
# The values on a neck for continuously differentiable data

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §§4.4–4.5, pp. 110–121.

Let `Fx`, `Fy` be functions on the two half cylinders of a node which are of class `C¹` for `s ≥ 0`.

* `NeckReg F`: `F` is of class `C¹` at the points with `s ≥ 0`.
* `continuousAt_neckFill`: the values `neckFill` are continuous for `s > 0`.
* **`hasDerivAt_neckFill_of_reg`**: their derivative along a line of such data.
* `neckFill_congr_of_mem`: they depend only on the coefficients on a convex set which contains the values.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff βa F3 glLength glTwist βa_zero βa_one F3_zero four_lt_glLength)
open GWMemoir.General.HolAtlas

noncomputable section

namespace GWMemoir.General

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `F` is of class `C¹` at the points with `s ≥ 0`. -/
def NeckReg (F : ℝ × ℝ → V) : Prop := ∀ p : ℝ × ℝ, 0 ≤ p.1 → ContDiffAt ℝ 1 F p

lemma NeckReg.add_smul {F G : ℝ × ℝ → V} (hF : NeckReg F) (hG : NeckReg G) (t : ℝ) :
    NeckReg (F + t • G) := fun p hp => (hF p hp).add ((hG p hp).const_smul t)

lemma NeckReg.clm {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {F : ℝ × ℝ → V}
    (hF : NeckReg F) (T : V →L[ℝ] V') : NeckReg fun p => T (F p) := fun p hp =>
  T.contDiff.contDiffAt.comp p (hF p hp)

lemma NeckReg.diff {F : ℝ × ℝ → V} (hF : NeckReg F) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    DifferentiableAt ℝ F p := (hF p hp).differentiableAt (by simp)

lemma NeckReg.midInt {F : ℝ × ℝ → V} (hF : NeckReg F) {R : ℝ} (hR : 0 ≤ R) : MidInt R F := by
  have : Continuous fun t : ℝ => F (R / 2, t) := continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (g := F) (f := fun t : ℝ => (R / 2, t))
      (hF _ (by simp only; linarith)).continuousAt (by fun_prop)
  exact (this.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha : ‖a‖ < 1 / 2)
  {Fx Fy Ωx Ωy : ℝ × ℝ → V} (hx : NeckReg Fx) (hy : NeckReg Fy)

include hβ hx hy in
lemma NeckReg.contDiffAt_glue {R ϑ : ℝ} {p : ℝ × ℝ} (h0 : 0 ≤ p.1) (hR : p.1 ≤ R) :
    ContDiffAt ℝ 1 (glueVal β R ϑ Fx Fy) p := by
  have h1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => βa β R p.1) p := by
    have : ContDiff ℝ ∞ (fun p : ℝ × ℝ => βa β R p.1) := by
      unfold Neck.βa; exact hβ.smooth.comp (contDiff_fst.sub contDiff_const)
    exact (this.of_le (by exact_mod_cast le_top)).contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Fy (R - p.1, ϑ - p.2)) p :=
    ContDiffAt.comp p (f := fun p : ℝ × ℝ => (R - p.1, ϑ - p.2)) (hy _ (sub_nonneg.2 hR))
      ((contDiffAt_const.sub contDiffAt_fst).prodMk (contDiffAt_const.sub contDiffAt_snd))
  exact (h1.smul (hx p h0)).add ((contDiffAt_const.sub h1).smul h2)

include hβ hx hy in
lemma NeckReg.contDiffAt_anti {R ϑ : ℝ} (hR : 2 < R) (M : V) {p : ℝ × ℝ} (h0 : 0 ≤ p.1) :
    ContDiffAt ℝ 1 (antiVal β R ϑ M Fx Fy) p := by
  have key : ∀ {f g : ℝ × ℝ → V}, ContDiffAt ℝ 1 f p → (p.1 ≤ R → ContDiffAt ℝ 1 g (R - p.1, ϑ - p.2)) →
      ContDiffAt ℝ 1 (antiVal β R ϑ M f g) p := fun {f g} hf hg => by
    have h1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => βa β R p.1) p := by
      have : ContDiff ℝ ∞ (fun p : ℝ × ℝ => βa β R p.1) := by
        unfold Neck.βa; exact hβ.smooth.comp (contDiff_fst.sub contDiff_const)
      exact (this.of_le (by exact_mod_cast le_top)).contDiffAt
    rcases le_or_gt p.1 R with h | h
    · have h2 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => g (R - p.1, ϑ - p.2)) p :=
        ContDiffAt.comp p (f := fun p : ℝ × ℝ => (R - p.1, ϑ - p.2)) (hg h)
          ((contDiffAt_const.sub contDiffAt_fst).prodMk (contDiffAt_const.sub contDiffAt_snd))
      exact (h1.smul (h2.sub contDiffAt_const)).sub
        ((contDiffAt_const.sub h1).smul (hf.sub contDiffAt_const))
    · refine (hf.sub (contDiffAt_const (c := M))).neg.congr_of_eventuallyEq ?_
      have : ∀ᶠ q : ℝ × ℝ in 𝓝 p, R / 2 + 1 < q.1 :=
        continuousAt_const.eventually_lt continuousAt_fst (by linarith)
      filter_upwards [this] with q hq
      rw [antiVal, βa_zero hβ hq.le, zero_smul, sub_zero, one_smul, zero_sub]
  exact key (hx p h0) fun h => hy _ (sub_nonneg.2 h)

include hβ ha hx hy in
/-- **The values on a neck are continuous.** -/
theorem continuousAt_neckFill {Φ₁ Φ₂ : V → V →L[ℝ] E} (h1 : Continuous Φ₁) (h2 : Continuous Φ₂)
    (P₁ P₂ : V →L[ℝ] E) {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (neckFill β Φ₁ Φ₂ P₁ P₂ a Fx Fy) p := by
  have quasi : ∀ {F : ℝ × ℝ → V}, ContDiffAt ℝ 1 F p → ContinuousAt (fun p =>
      Φ₁ (F p) (fderiv ℝ F p (1, 0)) + Φ₂ (F p) (fderiv ℝ F p (0, 1))) p := fun hF => by
    have d := hF.continuousAt_fderiv (by simp)
    exact ((h1.continuousAt.comp hF.continuousAt).clm_apply (d.clm_apply continuousAt_const)).add
      ((h2.continuousAt.comp hF.continuousAt).clm_apply (d.clm_apply continuousAt_const))
  have hc : Continuous fun p : ℝ × ℝ => βa β (glLength a) p.1 := by
    unfold Neck.βa; exact hβ.smooth.continuous.comp (continuous_fst.sub continuous_const)
  by_cases h0 : a = 0
  · refine (quasi (hx p hp.le)).congr (Eventually.of_forall fun q => ?_)
    simp only [neckFill, if_pos h0]
  · have hR := four_lt_glLength h0 ha
    have hA := NeckReg.contDiffAt_anti hβ hx hy (R := glLength a) (ϑ := glTwist a) (by linarith)
      (midMean (glLength a) Fx Fy) hp.le
    have dA := hA.continuousAt_fderiv (by simp)
    have t2 : ContinuousAt (fun p => F4 (βa β (glLength a) p.1) •
        (P₁ (fderiv ℝ (antiVal β (glLength a) (glTwist a) (midMean (glLength a) Fx Fy) Fx Fy) p (1, 0)) +
          P₂ (fderiv ℝ (antiVal β (glLength a) (glTwist a) (midMean (glLength a) Fx Fy) Fx Fy) p
            (0, 1)))) p :=
      (contDiff_F4'.continuous.comp hc).continuousAt.smul
        ((P₁.continuous.continuousAt.comp (dA.clm_apply continuousAt_const)).add
          (P₂.continuous.continuousAt.comp (dA.clm_apply continuousAt_const)))
    rcases le_or_gt p.1 (glLength a) with h | h
    · refine (((Neck.contDiff_F3.continuous.comp hc).continuousAt.smul
        (quasi (NeckReg.contDiffAt_glue hβ hx hy (ϑ := glTwist a) hp.le h))).sub t2).congr
          (Eventually.of_forall fun q => ?_)
      simp only [neckFill, if_neg h0]; rfl
    · refine t2.neg.congr ?_
      have : ∀ᶠ q : ℝ × ℝ in 𝓝 p, glLength a / 2 + 1 < q.1 :=
        continuousAt_const.eventually_lt continuousAt_fst (by linarith)
      filter_upwards [this] with q hq
      simp only [neckFill, if_neg h0, βa_zero hβ hq.le, F3_zero, zero_smul, zero_sub]
      simp only [Pi.neg_apply, βa_zero hβ hq.le]

include hβ ha hx hy in
/-- **The derivative of the values on a neck** along `(Fx + τ Ωx, Fy + τ Ωy)`. -/
theorem hasDerivAt_neckFill_of_reg [CompleteSpace V] (hx' : NeckReg Ωx) (hy' : NeckReg Ωy)
    {Φ₁ Φ₂ : V → V →L[ℝ] E} (h1 : Differentiable ℝ Φ₁) (h2 : Differentiable ℝ Φ₂)
    (P₁ P₂ : V →L[ℝ] E) {p : ℝ × ℝ} (hp : 0 < p.1) (τ : ℝ) :
    HasDerivAt (fun t : ℝ => neckFill β Φ₁ Φ₂ P₁ P₂ a (Fx + t • Ωx) (Fy + t • Ωy) p)
      (neckFill β (derCoef Φ₁) (derCoef Φ₂) (P₁.comp (ContinuousLinearMap.snd ℝ V V))
        (P₂.comp (ContinuousLinearMap.snd ℝ V V)) a (fun q => ((Fx + τ • Ωx) q, Ωx q))
        (fun q => ((Fy + τ • Ωy) q, Ωy q)) p) τ := by
  refine hasDerivAt_neckFill τ (hx.diff hp.le) (hx'.diff hp.le) (fun _ => ⟨h1 _, h2 _⟩)
    (fun h0 => ?_) (fun h0 => ?_) fun h0 M => ?_
  · have hR := four_lt_glLength h0 ha
    exact ⟨hx.midInt (by linarith), hy.midInt (by linarith), hx'.midInt (by linarith),
      hy'.midInt (by linarith)⟩
  · have hR := four_lt_glLength h0 ha
    rcases le_or_gt p.1 (glLength a) with h | h
    · exact Or.inr ⟨(NeckReg.contDiffAt_glue hβ hx hy hp.le h).differentiableAt (by simp),
        (NeckReg.contDiffAt_glue hβ hx' hy' hp.le h).differentiableAt (by simp), h1 _, h2 _⟩
    · exact Or.inl (by rw [βa_zero hβ (by linarith), F3_zero])
  · have hR := four_lt_glLength h0 ha
    exact ⟨(NeckReg.contDiffAt_anti hβ hx hy (by linarith) M hp.le).differentiableAt (by simp),
      (NeckReg.contDiffAt_anti hβ hx' hy' (by linarith) M hp.le).differentiableAt (by simp)⟩

include hβ ha in
/-- The values depend only on the coefficients on a convex set which contains the values of `Fx`, `Fy`. -/
theorem neckFill_congr_of_mem {Φ₁ Φ₂ Ψ₁ Ψ₂ : V → V →L[ℝ] E} (P₁ P₂ : V →L[ℝ] E) {K : Set V}
    (hK : Convex ℝ K) (h1 : EqOn Φ₁ Ψ₁ K) (h2 : EqOn Φ₂ Ψ₂ K) (kx : ∀ p : ℝ × ℝ, 0 ≤ p.1 → Fx p ∈ K)
    (ky : ∀ p : ℝ × ℝ, 0 ≤ p.1 → Fy p ∈ K) {p : ℝ × ℝ} (hp : 0 < p.1) :
    neckFill β Φ₁ Φ₂ P₁ P₂ a Fx Fy p = neckFill β Ψ₁ Ψ₂ P₁ P₂ a Fx Fy p := by
  by_cases h0 : a = 0
  · simp only [neckFill, if_pos h0, h1 (kx p hp.le), h2 (kx p hp.le)]
  · have hR := four_lt_glLength h0 ha
    simp only [neckFill, if_neg h0]
    congr 1
    rcases le_or_gt p.1 (glLength a) with h | h
    · have hm : glueVal β (glLength a) (glTwist a) Fx Fy p ∈ K :=
        hK (kx p hp.le) (ky _ (sub_nonneg.2 h)) (hβ.mem _).1 (sub_nonneg.2 (hβ.mem _).2) (by ring)
      rw [h1 hm, h2 hm]
    · rw [βa_zero hβ (by linarith), F3_zero, zero_smul, zero_smul]

end GWMemoir.General
