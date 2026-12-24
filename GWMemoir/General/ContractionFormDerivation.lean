import GWMemoir.General.FilledCRSectionValues

/-!
# The derivative of the local formulas in the direction of a section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.5, pp. 113–121.

The filled section has on the necks the values `Φ₁(w) ∂_s w + Φ₂(w) ∂_t w` with `w = (u, η)` glued, and a linear part in
the anti-glued sections.  The derivative along `w + τ ζ` is of the same form, for the pair `(w, ζ)` and the
coefficients `(w, ζ) ↦ (DΦ(w) ζ, Φ(w))`.

* `derCoef Φ`: these coefficients; `contDiff_derCoef`, `derCoef_eqOn`: they are smooth, and depend on `Φ` near the point;
  **`hasDerivAt_coef`**: `d/dτ Φ(w + τ ζ)(w' + τ ζ') = derCoef Φ (w + τ ζ, ζ) (w' + τ ζ', ζ')`.
* `antiVal_add_smul`, `glueVal_add_smul`, `midMean_add_smul`: the gluing is linear.
* **`hasDerivAt_neckFill`**: the derivative of `neckFill` is `neckFill` for the derived coefficients.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff βa F3 glLength glTwist)
open GWMemoir.General.HolAtlas

noncomputable section

namespace GWMemoir.General

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## 1. The derived coefficients -/

/-- **The derived coefficients** `(w, ζ) ↦ [(w', ζ') ↦ (DΦ(w) ζ) w' + Φ(w) ζ']`. -/
def derCoef (Φ : V → V →L[ℝ] E) (z : V × V) : V × V →L[ℝ] E :=
  (fderiv ℝ Φ z.1 z.2).comp (ContinuousLinearMap.fst ℝ V V) +
    (Φ z.1).comp (ContinuousLinearMap.snd ℝ V V)

lemma derCoef_apply (Φ : V → V →L[ℝ] E) (z z' : V × V) :
    derCoef Φ z z' = fderiv ℝ Φ z.1 z.2 z'.1 + Φ z.1 z'.2 := rfl

lemma contDiff_derCoef {Φ : V → V →L[ℝ] E} (hΦ : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ (derCoef Φ) := by
  have h1 : ContDiff ℝ ∞ fun z : V × V => fderiv ℝ Φ z.1 z.2 :=
    ((hΦ.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply contDiff_snd
  exact (h1.clm_comp contDiff_const).add ((hΦ.comp contDiff_fst).clm_comp contDiff_const)

/-- The derived coefficients depend only on `Φ` near `w`. -/
lemma derCoef_congr {Φ Ψ : V → V →L[ℝ] E} {z : V × V} (h : Φ =ᶠ[𝓝 z.1] Ψ) :
    derCoef Φ z = derCoef Ψ z := by
  rw [derCoef, derCoef, h.fderiv_eq, h.eq_of_nhds]

lemma derCoef_eqOn {Φ Ψ : V → V →L[ℝ] E} {N : Set V} (hN : IsOpen N) (h : EqOn Φ Ψ N) :
    EqOn (derCoef Φ) (derCoef Ψ) (N ×ˢ univ) := fun _ hz =>
  derCoef_congr (h.eventuallyEq_of_mem (hN.mem_nhds hz.1))

/-- **The derivative along a line.** -/
theorem hasDerivAt_coef {Φ : V → V →L[ℝ] E} {w ζ w' ζ' : V} {τ : ℝ}
    (h : DifferentiableAt ℝ Φ (w + τ • ζ)) :
    HasDerivAt (fun t : ℝ => Φ (w + t • ζ) (w' + t • ζ'))
      (derCoef Φ (w + τ • ζ, ζ) (w' + τ • ζ', ζ')) τ := by
  have h1 : ∀ a b : V, HasDerivAt (fun t : ℝ => a + t • b) b τ := fun a b => by
    simpa using ((hasDerivAt_id τ).smul_const b).const_add a
  have h2 : HasDerivAt (fun t : ℝ => Φ (w + t • ζ)) (fderiv ℝ Φ (w + τ • ζ) ζ) τ :=
    HasFDerivAt.comp_hasDerivAt (l := Φ) (f := fun t : ℝ => w + t • ζ) τ h.hasFDerivAt (h1 w ζ)
  have h3 := h2.clm_apply (h1 w' ζ')
  rw [derCoef_apply]
  exact h3

/-! ## 2. The gluing is linear -/

variable {β : ℝ → ℝ} {R ϑ : ℝ}

lemma glueVal_add_smul (f g f' g' : ℝ × ℝ → V) (t : ℝ) :
    glueVal β R ϑ (f + t • f') (g + t • g') = glueVal β R ϑ f g + t • glueVal β R ϑ f' g' := by
  funext p; simp only [glueVal, Pi.add_apply, Pi.smul_apply]; module

lemma antiVal_add_smul (M M' : V) (f g f' g' : ℝ × ℝ → V) (t : ℝ) :
    antiVal β R ϑ (M + t • M') (f + t • f') (g + t • g') =
      antiVal β R ϑ M f g + t • antiVal β R ϑ M' f' g' := by
  funext p; simp only [antiVal, Pi.add_apply, Pi.smul_apply]; module

lemma antiVal_prod {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] (M : V) (M' : V')
    (f g : ℝ × ℝ → V) (f' g' : ℝ × ℝ → V') :
    antiVal β R ϑ (M, M') (fun p => (f p, f' p)) (fun p => (g p, g' p)) =
      fun p => (antiVal β R ϑ M f g p, antiVal β R ϑ M' f' g' p) := by
  funext p; simp [antiVal]

lemma glueVal_prodMk {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    (f g : ℝ × ℝ → V) (f' g' : ℝ × ℝ → V') :
    glueVal β R ϑ (fun p => (f p, f' p)) (fun p => (g p, g' p)) =
      fun p => (glueVal β R ϑ f g p, glueVal β R ϑ f' g' p) := by
  funext p; simp [glueVal]

/-- The function `t ↦ f(R/2, t)` is integrable over a period. -/
def MidInt (R : ℝ) (f : ℝ × ℝ → V) : Prop := IntegrableOn (fun t : ℝ => f (R / 2, t)) (Ioc 0 1)

lemma MidInt.add_smul {f g : ℝ × ℝ → V} (hf : MidInt R f) (hg : MidInt R g) (t : ℝ) :
    MidInt R (f + t • g) := Integrable.add hf (Integrable.smul t hg)

lemma midMean_add_smul {f g f' g' : ℝ × ℝ → V} (hf : MidInt R f) (hg : MidInt R g)
    (hf' : MidInt R f') (hg' : MidInt R g') (t : ℝ) :
    midMean R (f + t • f') (g + t • g') = midMean R f g + t • midMean R f' g' := by
  have h : ∀ {a b : ℝ × ℝ → V}, MidInt R a → MidInt R b →
      ∫ s in Ioc (0 : ℝ) 1, (a + t • b) (R / 2, s) =
        (∫ s in Ioc (0 : ℝ) 1, a (R / 2, s)) + t • ∫ s in Ioc (0 : ℝ) 1, b (R / 2, s) :=
    fun ha hb => by
    rw [← integral_smul]
    exact integral_add ha (Integrable.smul t hb)
  rw [midMean, midMean, midMean, h hf hf', h hg hg']; module

lemma midMean_prod [CompleteSpace V] {f g f' g' : ℝ × ℝ → V} (hf : MidInt R f) (hg : MidInt R g)
    (hf' : MidInt R f') (hg' : MidInt R g') :
    midMean R (fun p => (f p, f' p)) (fun p => (g p, g' p)) = (midMean R f g, midMean R f' g') := by
  have h : ∀ {a b : ℝ × ℝ → V}, MidInt R a → MidInt R b →
      ∫ s in Ioc (0 : ℝ) 1, (a (R / 2, s), b (R / 2, s)) =
        (∫ s in Ioc (0 : ℝ) 1, a (R / 2, s), ∫ s in Ioc (0 : ℝ) 1, b (R / 2, s)) :=
    fun ha hb => integral_pair ha hb
  rw [midMean, h hf hf', h hg hg', midMean, midMean]; simp

/-! ## 3. The derivative on a neck -/

section Neck

variable [CompleteSpace V] {Φ₁ Φ₂ : V → V →L[ℝ] E} {P₁ P₂ : V →L[ℝ] E} {a : ℂ}
  {Fx Fy Ωx Ωy : ℝ × ℝ → V} {p : ℝ × ℝ}

private lemma fderiv_line {f g : ℝ × ℝ → V} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (t : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (f + t • g) p v = fderiv ℝ f p v + t • fderiv ℝ g p v := by
  rw [fderiv_add hf (hg.const_smul t), fderiv_const_smul hg]; rfl

private lemma fderiv_pair_line {f g : ℝ × ℝ → V} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (t : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (fun q => ((f + t • g) q, g q)) p v = (fderiv ℝ f p v + t • fderiv ℝ g p v,
      fderiv ℝ g p v) := by
  rw [(hf.add (hg.const_smul t)).fderiv_prodMk hg, ← fderiv_line hf hg]; rfl

/-- The derivative of the quasilinear part. -/
private lemma hasDerivAt_quasi {f g : ℝ × ℝ → V} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) {τ : ℝ} (h1 : DifferentiableAt ℝ Φ₁ ((f + τ • g) p))
    (h2 : DifferentiableAt ℝ Φ₂ ((f + τ • g) p)) :
    HasDerivAt (fun t : ℝ => Φ₁ ((f + t • g) p) (fderiv ℝ (f + t • g) p (1, 0)) +
        Φ₂ ((f + t • g) p) (fderiv ℝ (f + t • g) p (0, 1)))
      (derCoef Φ₁ ((f + τ • g) p, g p) (fderiv ℝ (fun q => ((f + τ • g) q, g q)) p (1, 0)) +
        derCoef Φ₂ ((f + τ • g) p, g p) (fderiv ℝ (fun q => ((f + τ • g) q, g q)) p (0, 1))) τ := by
  simp only [fderiv_line hf hg, fderiv_pair_line hf hg]
  exact (hasDerivAt_coef h1).add (hasDerivAt_coef h2)

/-- **The derivative of the value on a neck** along `(Fx + τ Ωx, Fy + τ Ωy)`. -/
theorem hasDerivAt_neckFill (τ : ℝ) (dx : DifferentiableAt ℝ Fx p) (dx' : DifferentiableAt ℝ Ωx p)
    (h0 : a = 0 → DifferentiableAt ℝ Φ₁ ((Fx + τ • Ωx) p) ∧ DifferentiableAt ℝ Φ₂ ((Fx + τ • Ωx) p))
    (hI : a ≠ 0 → MidInt (glLength a) Fx ∧ MidInt (glLength a) Fy ∧ MidInt (glLength a) Ωx ∧
      MidInt (glLength a) Ωy)
    (hG : a ≠ 0 → F3 (βa β (glLength a) p.1) = 0 ∨
      (DifferentiableAt ℝ (glueVal β (glLength a) (glTwist a) Fx Fy) p ∧
        DifferentiableAt ℝ (glueVal β (glLength a) (glTwist a) Ωx Ωy) p ∧
        DifferentiableAt ℝ Φ₁ (glueVal β (glLength a) (glTwist a) (Fx + τ • Ωx) (Fy + τ • Ωy) p) ∧
        DifferentiableAt ℝ Φ₂ (glueVal β (glLength a) (glTwist a) (Fx + τ • Ωx) (Fy + τ • Ωy) p)))
    (hA : a ≠ 0 → ∀ M, DifferentiableAt ℝ (antiVal β (glLength a) (glTwist a) M Fx Fy) p ∧
      DifferentiableAt ℝ (antiVal β (glLength a) (glTwist a) M Ωx Ωy) p) :
    HasDerivAt (fun t : ℝ => neckFill β Φ₁ Φ₂ P₁ P₂ a (Fx + t • Ωx) (Fy + t • Ωy) p)
      (neckFill β (derCoef Φ₁) (derCoef Φ₂) (P₁.comp (ContinuousLinearMap.snd ℝ V V))
        (P₂.comp (ContinuousLinearMap.snd ℝ V V)) a (fun q => ((Fx + τ • Ωx) q, Ωx q))
        (fun q => ((Fy + τ • Ωy) q, Ωy q)) p) τ := by
  by_cases ha : a = 0
  · simp only [neckFill, if_pos ha]
    exact hasDerivAt_quasi dx dx' (h0 ha).1 (h0 ha).2
  · obtain ⟨i1, i2, i3, i4⟩ := hI ha
    simp only [neckFill, if_neg ha]
    refine HasDerivAt.sub ?_ ?_
    · rcases hG ha with h | ⟨d1, d2, d3, d4⟩
      · simp only [h, zero_smul]; exact hasDerivAt_const _ _
      · refine HasDerivAt.const_smul _ ?_
        simp only [glueVal_prodMk]
        rw [glueVal_add_smul] at d3 d4
        simp only [glueVal_add_smul]
        exact hasDerivAt_quasi d1 d2 d3 d4
    · refine HasDerivAt.const_smul _ ?_
      rw [midMean_prod (i1.add_smul i3 τ) (i2.add_smul i4 τ) i3 i4, antiVal_prod]
      simp only [midMean_add_smul i1 i2 i3 i4, antiVal_add_smul]
      have d1 := (hA ha (midMean (glLength a) Fx Fy)).1
      have d2 := (hA ha (midMean (glLength a) Ωx Ωy)).2
      simp only [fderiv_line d1 d2, fderiv_pair_line d1 d2, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd']
      have h : ∀ (P : V →L[ℝ] E) (b c : V), HasDerivAt (fun t : ℝ => P (b + t • c)) (P c) τ :=
        fun P b c => P.hasFDerivAt.comp_hasDerivAt τ
          (by simpa using ((hasDerivAt_id τ).smul_const c).const_add b)
      exact (h P₁ _ _).add (h P₂ _ _)

end Neck

end GWMemoir.General
