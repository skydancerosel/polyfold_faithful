import GWMemoir.P1NN60
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Two ghost-bubble charts of one stratum: the coefficients of the inverse neck maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57
(data (1)–(3)) and Lemmas 3.14–3.17, for the transition between the ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

In Theorem 2.57 the map `Φ(a, v, ξ) = η` is determined by `⊕_a η = ⊕'_{b(a,v)} ξ ∘ φ_(a,v)`: the
parameter `a` is the gluing parameter of the result.  The neck data of `GWMemoir.P1NN58` have the
parameter `(a, v)` of the first chart and the embeddings `T : Z_a → Z_{a′}`, `a′ = a′(a, z)`; they
pull sections from the second chart back to the first.  For the transition from the first chart
to the second the data must have the parameter `(a′, v)`, `b = a` and the embeddings `T⁻¹`.

With `c = c(a)`, `c′ = c(a′) = Λ̃(c, z) c`, the inverse is given by the solution `c = h(c′, z)` of
`c Λ̃(c, z) = c′` near `(0, z₀)` (implicit function theorem, `∂_c = Λ̃(0, z₀) = λ(0, z₀) ≠ 0`):

* **`p1nex_implicit`**: an analytic `h` with `h(c′, z) Λ̃(h(c′, z), z) = c′`, `h(0, z) = 0`, and
  uniqueness: `c Λ̃(c, z) = c′` with `c` small gives `c = h(c′, z)`.

From `T(ζ) = Q₊(ζ + κ₁c)/(1 + κ₂ζ)`, `Q₊Q₋ = Λ̃` (`GWMemoir.P1NN55`), the inverse is
`T⁻¹(η) = Q₊⁻¹(η + κ′₁c′)/(1 + κ′₂η)` with

  `κ′₁ = −κ₁/Q₋`, `κ′₂ = −κ₂/Q₊`, `d′₊ = −d₊`, `d′₋ = −d₋`, `L′ = 1/Λ̃`

at `(h(c′, z), z)` (`p1nexK1`, `p1nexK2`, `p1nexSp`, `p1nexSm`, `p1nexL`):

* **`p1nex_inv_ball`** (`p1nexIB`): on a ball around `(0, z₀)` these are analytic,
  `L′ = e^{2π(d′₋ − d′₊)}`
  (`p1nexL_eq_exp`), and at `c′ = 0`: `h = 0`, `κ′₁ = 0`, `d′₋ = 0`;
* **`p1nex_mob_inv`**: `T(Q₊⁻¹(η + κ′₁c′)/(1 + κ′₂η)) = η` (the inverse Möbius map), and the same
  on the ghost side (`p1nex_mob_inv_ghost`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. The implicit function -/

section Imp

variable {z₀ : ℂ}

/-- **The equation of the inverse**: `F((c′, z), c) = c Λ̃(c, z) − c′`. -/
def p1nexEq (q : (ℂ × ℂ) × ℂ) : ℂ := q.2 * p1ncLfCt q.2 q.1.2 - q.1.1

lemma p1nex_analyticAt_eq {q : (ℂ × ℂ) × ℂ}
    (hCt : AnalyticAt ℂ (fun x : ℂ × ℂ => p1ncLfCt x.1 x.2) (q.2, q.1.2)) :
    AnalyticAt ℂ p1nexEq q := by
  have hin : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => (q.2, q.1.2)) q :=
    analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst)
  have hg : AnalyticAt ℂ ((fun x : ℂ × ℂ => p1ncLfCt x.1 x.2) ∘
      (fun q : (ℂ × ℂ) × ℂ => (q.2, q.1.2))) q :=
    AnalyticAt.comp (g := fun x : ℂ × ℂ => p1ncLfCt x.1 x.2)
      (f := fun q : (ℂ × ℂ) × ℂ => (q.2, q.1.2)) hCt hin
  have e : p1nexEq = (Prod.snd : (ℂ × ℂ) × ℂ → ℂ) * ((fun x : ℂ × ℂ => p1ncLfCt x.1 x.2) ∘
      (fun q : (ℂ × ℂ) × ℂ => (q.2, q.1.2))) - Prod.fst ∘ Prod.fst := by
    funext q; rfl
  rw [e]
  exact (analyticAt_snd.mul hg).sub (analyticAt_fst.comp analyticAt_fst)

/-- The base point `((0, z₀), 0)`. -/
abbrev p1nexU (z₀ : ℂ) : (ℂ × ℂ) × ℂ := (((0 : ℂ), z₀), (0 : ℂ))

lemma p1nex_eq_U : p1nexEq (p1nexU z₀) = 0 := by simp [p1nexEq]

/-- **The partial derivative in `c` at the base point is multiplication by `Λ̃(0, z₀)`.** -/
lemma p1nex_fderiv_inr
    (hCt : DifferentiableAt ℂ (fun x : ℂ × ℂ => p1ncLfCt x.1 x.2) ((0 : ℂ), z₀)) (w : ℂ) :
    (fderiv ℂ p1nexEq (p1nexU z₀)) ((0 : ℂ × ℂ), w) = p1ncLfCt 0 z₀ * w := by
  set g : (ℂ × ℂ) × ℂ → ℂ := fun q => p1ncLfCt q.2 q.1.2 with hgdef
  have hin : HasFDerivAt (fun q : (ℂ × ℂ) × ℂ => (q.2, q.1.2))
      ((ContinuousLinearMap.snd ℂ (ℂ × ℂ) ℂ).prod
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ)))
      (p1nexU z₀) :=
    hasFDerivAt_snd.prodMk (hasFDerivAt_snd.comp _ hasFDerivAt_fst)
  have hg : HasFDerivAt g ((fderiv ℂ (fun x : ℂ × ℂ => p1ncLfCt x.1 x.2) ((0 : ℂ), z₀)).comp
      ((ContinuousLinearMap.snd ℂ (ℂ × ℂ) ℂ).prod
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ))))
      (p1nexU z₀) :=
    HasFDerivAt.comp (g := fun x : ℂ × ℂ => p1ncLfCt x.1 x.2)
      (f := fun q : (ℂ × ℂ) × ℂ => (q.2, q.1.2)) (p1nexU z₀) hCt.hasFDerivAt hin
  have hm := (hasFDerivAt_snd (𝕜 := ℂ) (p := p1nexU z₀)).mul hg
  have hF := hm.sub ((hasFDerivAt_fst (𝕜 := ℂ)).comp (p1nexU z₀) hasFDerivAt_fst)
  have e : p1nexEq = (Prod.snd : (ℂ × ℂ) × ℂ → ℂ) * g - Prod.fst ∘ Prod.fst := by
    funext q; simp [p1nexEq, hgdef]
  rw [e, hF.fderiv]
  simp [hgdef]

/-- **The implicit function**: an analytic `h` near `(0, z₀)` with `h Λ̃(h, z) = c′`, unique among
small solutions. -/
theorem p1nex_implicit (hz0 : z₀ ≠ 0) (hD : p1ncLfDen 0 z₀ ≠ 0) (hl : p1ncLfLam 0 z₀ ≠ 0) :
    ∃ h : ℂ × ℂ → ℂ, h ((0 : ℂ), z₀) = 0 ∧ ∃ ρ > 0, ∀ x : ℂ × ℂ, dist x ((0 : ℂ), z₀) < ρ →
      AnalyticAt ℂ h x ∧ h x * p1ncLfCt (h x) x.2 = x.1 ∧
      ∀ c : ℂ, ‖c‖ < ρ → c * p1ncLfCt c x.2 = x.1 → h x = c := by
  obtain ⟨-, hCt, -, -, -⟩ := p1nc_lf_coef_analyticAt (E := ℂ × ℂ) (x := ((0 : ℂ), z₀))
    analyticAt_fst analyticAt_snd rfl hz0 hD hl
  obtain ⟨hCt0, -, -, -⟩ := p1nc_lf_coef_zero hD hl
  have hF : AnalyticAt ℂ p1nexEq (p1nexU z₀) := p1nex_analyticAt_eq hCt
  have cdf : ContDiffAt ℂ ω p1nexEq (p1nexU z₀) := hF.contDiffAt
  have pn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hl' : p1ncLfCt 0 z₀ ≠ 0 := by rw [hCt0]; exact hl
  have if₂ : ((fderiv ℂ p1nexEq (p1nexU z₀)).comp
      (ContinuousLinearMap.inr ℂ (ℂ × ℂ) ℂ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hl'),
      ContinuousLinearMap.ext fun w => ?_⟩
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      p1nex_fderiv_inr hCt.differentiableAt]
    change ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hl') w = _
    rw [ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0, mul_comm]
  set h := cdf.implicitFunction pn if₂ with hhdef
  have h0 : h ((0 : ℂ), z₀) = 0 := cdf.implicitFunction_apply_self pn if₂
  have hc := cdf.contDiffAt_implicitFunction pn if₂
  have e1 : ∀ᶠ x in 𝓝 ((0 : ℂ), z₀), ContDiffAt ℂ ω h x := hc.eventually (by simp)
  have e2 := cdf.eventually_apply_implicitFunction pn if₂
  have e3 := cdf.eventually_apply_eq_iff_implicitFunction pn if₂
  obtain ⟨ρ₁, hρ₁, h1⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
  obtain ⟨ρ₂, hρ₂, h3⟩ := Metric.eventually_nhds_iff.1 e3
  refine ⟨h, h0, min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun x hx => ?_⟩
  have hx1 : dist x ((0 : ℂ), z₀) < ρ₁ := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : dist x ((0 : ℂ), z₀) < ρ₂ := lt_of_lt_of_le hx (min_le_right _ _)
  obtain ⟨hA, hE⟩ := h1 hx1
  refine ⟨hA.analyticAt, ?_, fun c hc' hcx => ?_⟩
  · have := hE
    rw [p1nex_eq_U] at this
    simp only [p1nexEq] at this
    exact sub_eq_zero.1 this
  · have hd : dist (x, c) (p1nexU z₀) < ρ₂ := by
      rw [Prod.dist_eq, dist_zero_right]
      exact max_lt hx2 (lt_of_lt_of_le hc' (min_le_right _ _))
    have := (h3 hd).1 (by rw [p1nex_eq_U]; simp only [p1nexEq]; rw [hcx, sub_self])
    exact this

end Imp

/-! ## 2. The coefficients of the inverse -/

section Coef

variable (h : ℂ × ℂ → ℂ)

/-- The point `(h(c′, z), z)` of the coefficients of `T`. -/
abbrev p1nexP (x : ℂ × ℂ) : ℂ × ℂ := (h x, x.2)

/-- `κ′₁ = −κ₁/Q₋`. -/
def p1nexK1 (x : ℂ × ℂ) : ℂ := -p1ncLfK1 (p1nexP h x) / p1ncLfQm (p1nexP h x)

/-- `κ′₂ = −κ₂/Q₊`. -/
def p1nexK2 (x : ℂ × ℂ) : ℂ := -p1ncLfK2 (p1nexP h x) / p1ncLfQp (p1nexP h x)

/-- `d′₊ = −d₊`. -/
def p1nexSp (x : ℂ × ℂ) : ℂ := -p1ncLfSp (p1nexP h x)

/-- `d′₋ = −d₋`. -/
def p1nexSm (x : ℂ × ℂ) : ℂ := -p1ncLfSm (p1nexP h x)

/-- `L′ = 1/Λ̃`: `c(b) = L′ c(a′)` for the new gluing parameter `b`. -/
def p1nexL (x : ℂ × ℂ) : ℂ := (p1ncLfCt (h x) x.2)⁻¹

/-- **`L′ = e^{2π(d′₋ − d′₊)}`**, where `Q₊, Q₋ ≠ 0` and the denominators of `Q±` do not
vanish. -/
lemma p1nexL_eq_exp {x : ℂ × ℂ} (hN : 1 - (p1nexP h x).1 * p1ncLfEl (p1nexP h x).1 x.2 ≠ 0)
    (hDn : p1ncLfKk (p1nexP h x).1 x.2 + (p1nexP h x).1 * p1ncLfEl (p1nexP h x).1 x.2 ≠ 0)
    (hQp : p1ncLfQp (p1nexP h x) ≠ 0) (hQm : p1ncLfQm (p1nexP h x) ≠ 0) :
    p1nexL h x = Complex.exp (2 * Real.pi * (p1nexSm h x - p1nexSp h x)) := by
  have e : Complex.exp (2 * Real.pi * (p1nexSm h x - p1nexSp h x)) =
      (Complex.exp (2 * Real.pi * p1ncLfSm (p1nexP h x)))⁻¹ *
        (Complex.exp (-2 * Real.pi * p1ncLfSp (p1nexP h x)))⁻¹ := by
    rw [← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    simp only [p1nexSm, p1nexSp]
    ring
  rw [e, p1nc_lf_exp_Sm hQm, p1nc_lf_exp_Sp hQp, ← mul_inv, mul_comm,
    p1nc_lf_QpQm hN hDn]
  rfl

/-- **The inverse Möbius map on the main side**: with `η′ = Q₊⁻¹(η + κ′₁c′)/(1 + κ′₂η)`,
`c′ = Λ̃ c = Q₊Q₋ c`, `T(η′) = Q₊(η′ + κ₁c)/(1 + κ₂η′) = η` (`1 − κ₁κ₂c ≠ 0` is the
nondegeneracy of `T`). -/
theorem p1nex_mob_inv {x : ℂ × ℂ} (hc : h x * p1ncLfCt (h x) x.2 = x.1)
    (hQp : p1ncLfQp (p1nexP h x) ≠ 0) (hQm : p1ncLfQm (p1nexP h x) ≠ 0)
    (hQ : p1ncLfQp (p1nexP h x) * p1ncLfQm (p1nexP h x) = p1ncLfCt (h x) x.2)
    (hdet : 1 - p1ncLfK1 (p1nexP h x) * p1ncLfK2 (p1nexP h x) * h x ≠ 0)
    {η : ℂ} (hη : 1 + p1nexK2 h x * η ≠ 0) :
    p1ncLfQp (p1nexP h x) * (((p1ncLfQp (p1nexP h x))⁻¹ *
        ((η + p1nexK1 h x * x.1) / (1 + p1nexK2 h x * η))) + p1ncLfK1 (p1nexP h x) * h x) /
      (1 + p1ncLfK2 (p1nexP h x) * ((p1ncLfQp (p1nexP h x))⁻¹ *
        ((η + p1nexK1 h x * x.1) / (1 + p1nexK2 h x * η)))) = η := by
  simp only [p1nexK1, p1nexK2] at hη ⊢
  set Qp := p1ncLfQp (p1nexP h x)
  set Qm := p1ncLfQm (p1nexP h x)
  set k1 := p1ncLfK1 (p1nexP h x)
  set k2 := p1ncLfK2 (p1nexP h x)
  set c := h x
  rw [← hc, ← hQ]
  have hη' : Qp - k2 * η ≠ 0 := by
    have : 1 + -k2 / Qp * η = (Qp - k2 * η) / Qp := by field_simp; ring
    intro h0; apply hη; rw [this, h0, zero_div]
  have hz : Qp⁻¹ * ((η + -k1 / Qm * (c * (Qp * Qm))) / (1 + -k2 / Qp * η)) =
      (η - Qp * k1 * c) / (Qp - k2 * η) := by
    field_simp
    ring
  rw [hz]
  have e1 : (η - Qp * k1 * c) / (Qp - k2 * η) + k1 * c =
      η * (1 - k1 * k2 * c) / (Qp - k2 * η) := by
    rw [div_add' _ _ _ hη']; congr 1; ring
  have e2 : 1 + k2 * ((η - Qp * k1 * c) / (Qp - k2 * η)) =
      Qp * (1 - k1 * k2 * c) / (Qp - k2 * η) := by
    rw [mul_div_assoc', add_div' _ _ _ hη']; congr 1; ring
  rw [e1, e2, mul_div_assoc', div_div_div_cancel_right₀ hη',
    show Qp * (η * (1 - k1 * k2 * c)) = η * (Qp * (1 - k1 * k2 * c)) by ring,
    mul_div_cancel_right₀ _ (mul_ne_zero hQp hdet)]

/-- **The inverse Möbius map on the ghost side**: with `om′ = Q₋⁻¹(om + κ′₂c′)/(1 + κ′₁om)`,
`Q₋(om′ + κ₂c)/(1 + κ₁om′) = om`. -/
theorem p1nex_mob_inv_ghost {x : ℂ × ℂ} (hc : h x * p1ncLfCt (h x) x.2 = x.1)
    (hQp : p1ncLfQp (p1nexP h x) ≠ 0) (hQm : p1ncLfQm (p1nexP h x) ≠ 0)
    (hQ : p1ncLfQp (p1nexP h x) * p1ncLfQm (p1nexP h x) = p1ncLfCt (h x) x.2)
    (hdet : 1 - p1ncLfK1 (p1nexP h x) * p1ncLfK2 (p1nexP h x) * h x ≠ 0)
    {om : ℂ} (hom : 1 + p1nexK1 h x * om ≠ 0) :
    p1ncLfQm (p1nexP h x) * (((p1ncLfQm (p1nexP h x))⁻¹ *
        ((om + p1nexK2 h x * x.1) / (1 + p1nexK1 h x * om))) + p1ncLfK2 (p1nexP h x) * h x) /
      (1 + p1ncLfK1 (p1nexP h x) * ((p1ncLfQm (p1nexP h x))⁻¹ *
        ((om + p1nexK2 h x * x.1) / (1 + p1nexK1 h x * om)))) = om := by
  simp only [p1nexK1, p1nexK2] at hom ⊢
  set Qp := p1ncLfQp (p1nexP h x)
  set Qm := p1ncLfQm (p1nexP h x)
  set k1 := p1ncLfK1 (p1nexP h x)
  set k2 := p1ncLfK2 (p1nexP h x)
  set c := h x
  rw [← hc, ← hQ]
  have hom' : Qm - k1 * om ≠ 0 := by
    have : 1 + -k1 / Qm * om = (Qm - k1 * om) / Qm := by field_simp; ring
    intro h0; apply hom; rw [this, h0, zero_div]
  have hz : Qm⁻¹ * ((om + -k2 / Qp * (c * (Qp * Qm))) / (1 + -k1 / Qm * om)) =
      (om - Qm * k2 * c) / (Qm - k1 * om) := by
    field_simp
    ring
  rw [hz]
  have e1 : (om - Qm * k2 * c) / (Qm - k1 * om) + k2 * c =
      om * (1 - k1 * k2 * c) / (Qm - k1 * om) := by
    rw [div_add' _ _ _ hom']; congr 1; ring
  have e2 : 1 + k1 * ((om - Qm * k2 * c) / (Qm - k1 * om)) =
      Qm * (1 - k1 * k2 * c) / (Qm - k1 * om) := by
    rw [mul_div_assoc', add_div' _ _ _ hom']; congr 1; ring
  rw [e1, e2, mul_div_assoc', div_div_div_cancel_right₀ hom',
    show Qm * (om * (1 - k1 * k2 * c)) = om * (Qm * (1 - k1 * k2 * c)) by ring,
    mul_div_cancel_right₀ _ (mul_ne_zero hQm hdet)]

end Coef

/-! ## 3. The inverse coefficients near `(0, z₀)` -/

section Ball

variable {z₀ : ℂ}

/-- **The inverse data near `(0, z₀)`** for an implicit function `h` and a radius `ρ`: on the
ball of radius `ρ` around `(0, z₀)`: `h` solves the equation, the forward coefficients at
`(h, z)` are analytic with nonvanishing denominators and `Q₊Q₋ = Λ̃ ≠ 0`, the inverse
coefficients and `L′` are analytic, `L′ = e^{2π(d′₋ − d′₊)}`; and at `c′ = 0`: `h = 0`,
`κ′₁ = 0`, `d′₋ = 0`. -/
def p1nexIB (z₀ : ℂ) (h : ℂ × ℂ → ℂ) (ρ : ℝ) : Prop :=
  ∀ x : ℂ × ℂ, dist x ((0 : ℂ), z₀) < ρ →
      (h x * p1ncLfCt (h x) x.2 = x.1 ∧
        (∀ c : ℂ, ‖c‖ < ρ → c * p1ncLfCt c x.2 = x.1 → h x = c) ∧
        1 - (p1nexP h x).1 * p1ncLfEl (p1nexP h x).1 x.2 ≠ 0 ∧
        p1ncLfKk (p1nexP h x).1 x.2 + (p1nexP h x).1 * p1ncLfEl (p1nexP h x).1 x.2 ≠ 0 ∧
        p1ncLfQp (p1nexP h x) ≠ 0 ∧ p1ncLfQm (p1nexP h x) ≠ 0 ∧
        p1ncLfQp (p1nexP h x) * p1ncLfQm (p1nexP h x) = p1ncLfCt (h x) x.2 ∧
        p1ncLfCt (h x) x.2 ≠ 0 ∧
        1 - p1ncLfK1 (p1nexP h x) * p1ncLfK2 (p1nexP h x) * h x ≠ 0 ∧
        AnalyticAt ℂ (p1nexK1 h) x ∧ AnalyticAt ℂ (p1nexK2 h) x ∧
        AnalyticAt ℂ (p1nexSp h) x ∧ AnalyticAt ℂ (p1nexSm h) x ∧ AnalyticAt ℂ (p1nexL h) x ∧
        p1nexL h x = Complex.exp (2 * Real.pi * (p1nexSm h x - p1nexSp h x))) ∧
      (x.1 = 0 → h x = 0 ∧ p1nexK1 h x = 0 ∧ p1nexSm h x = 0)

/-- **The inverse data exist near `(0, z₀)`** (`p1nexIB`). -/
theorem p1nex_inv_ball (hz0 : z₀ ≠ 0) (hD : p1ncLfDen 0 z₀ ≠ 0) (hl : p1ncLfLam 0 z₀ ≠ 0)
    (hslit : p1ncLfLam 0 z₀ ∈ Complex.slitPlane) :
    ∃ h : ℂ × ℂ → ℂ, ∃ ρ > 0, p1nexIB z₀ h ρ := by
  obtain ⟨h, h0, ρ₁, hρ₁, hh⟩ := p1nex_implicit hz0 hD hl
  obtain ⟨r, hr, hball⟩ := p1nc_lf_K_ball hz0 hD hl hslit
  obtain ⟨-, hCtA, -, -, -⟩ := p1nc_lf_coef_analyticAt (E := ℂ × ℂ) (x := ((0 : ℂ), z₀))
    analyticAt_fst analyticAt_snd rfl hz0 hD hl
  -- the map `x ↦ (h x, x.2)` is continuous at `(0, z₀)` with value `(0, z₀)`
  have hPc : ContinuousAt (p1nexP h) ((0 : ℂ), z₀) :=
    ((hh _ (by simpa using hρ₁)).1.continuousAt).prodMk continuousAt_snd
  have hP0 : p1nexP h ((0 : ℂ), z₀) = ((0 : ℂ), z₀) := by simp [p1nexP, h0]
  have eP : ∀ᶠ x in 𝓝 ((0 : ℂ), z₀), dist (p1nexP h x) ((0 : ℂ), z₀) < r := by
    have := hPc.eventually (Metric.ball_mem_nhds (p1nexP h ((0 : ℂ), z₀)) hr)
    simpa [hP0] using this
  have eCt : ∀ᶠ x in 𝓝 ((0 : ℂ), z₀),
      AnalyticAt ℂ (fun y : ℂ × ℂ => p1ncLfCt y.1 y.2) (p1nexP h x) :=
    hPc.eventually (by rw [hP0]; exact hCtA.eventually_analyticAt)
  have eh : ∀ᶠ x in 𝓝 ((0 : ℂ), z₀), ‖h x‖ < ρ₁ := by
    have := (hh _ (by simpa using hρ₁)).1.continuousAt.eventually
      (Metric.ball_mem_nhds (h ((0 : ℂ), z₀)) hρ₁)
    simpa [h0, dist_zero_right] using this
  obtain ⟨hK1a, hK2a, -⟩ := p1nc_lf_K_analyticAt hz0 hD hl hslit
  have hdc : ContinuousAt (fun x => 1 - p1ncLfK1 (p1nexP h x) * p1ncLfK2 (p1nexP h x) * h x)
      ((0 : ℂ), z₀) :=
    continuousAt_const.sub (((hK1a.continuousAt.comp_of_eq hPc hP0).mul
      (hK2a.continuousAt.comp_of_eq hPc hP0)).mul (hh _ (by simpa using hρ₁)).1.continuousAt)
  have edet : ∀ᶠ x in 𝓝 ((0 : ℂ), z₀),
      1 - p1ncLfK1 (p1nexP h x) * p1ncLfK2 (p1nexP h x) * h x ≠ 0 :=
    hdc.eventually_ne (by simp [h0])
  obtain ⟨ρ₂, hρ₂, h2⟩ := Metric.eventually_nhds_iff.1 (eP.and (eCt.and (eh.and edet)))
  obtain ⟨ρ₃, hρ₃, h3⟩ := Metric.eventually_nhds_iff.1 (p1nc_lf_lam_den_ev hz0 hD hl)
  refine ⟨h, min ρ₁ (min ρ₂ ρ₃), lt_min hρ₁ (lt_min hρ₂ hρ₃), fun x hx => ?_⟩
  have hx1 : dist x ((0 : ℂ), z₀) < ρ₁ := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : dist x ((0 : ℂ), z₀) < ρ₂ :=
    lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))
  have hx3 : dist x ((0 : ℂ), z₀) < ρ₃ :=
    lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hA, hsol, huniq⟩ := hh x hx1
  obtain ⟨hPr, hCtx, hhx, hdet⟩ := h2 hx2
  obtain ⟨hK1, hK2, hSp, hSm, hN, hDn, hQp, hQm, -⟩ := hball _ hPr
  have hQ := p1nc_lf_QpQm hN hDn
  have hCt0 : p1ncLfCt (h x) x.2 ≠ 0 := by
    rw [← hQ]; exact mul_ne_zero hQp hQm
  -- analyticity of `x ↦ (h x, x.2)` near `x`
  have hPa : AnalyticAt ℂ (p1nexP h) x := hA.prod analyticAt_snd
  have hnb : ∀ᶠ y in 𝓝 (p1nexP h x), dist y ((0 : ℂ), z₀) < r :=
    isOpen_ball.mem_nhds (show p1nexP h x ∈ ball ((0 : ℂ), z₀) r from hPr)
  have hQpA : AnalyticAt ℂ p1ncLfQp (p1nexP h x) := by
    have hA1 : AnalyticAt ℂ (fun y => Complex.exp (-2 * Real.pi * p1ncLfSp y)) (p1nexP h x) :=
      (analyticAt_const.mul hSp).cexp
    refine hA1.congr ?_
    filter_upwards [hnb] with y hy
    exact p1nc_lf_exp_Sp (hball y hy).2.2.2.2.2.2.1
  have hQmA : AnalyticAt ℂ p1ncLfQm (p1nexP h x) := by
    have hA1 : AnalyticAt ℂ (fun y => Complex.exp (2 * Real.pi * p1ncLfSm y)) (p1nexP h x) :=
      (analyticAt_const.mul hSm).cexp
    refine hA1.congr ?_
    filter_upwards [hnb] with y hy
    exact p1nc_lf_exp_Sm (hball y hy).2.2.2.2.2.2.2.1
  refine ⟨⟨hsol, fun c hc hcx => huniq c (lt_of_lt_of_le hc (min_le_left _ _)) hcx, hN, hDn,
    hQp, hQm, hQ, hCt0, hdet, ?_, ?_, ?_, ?_, ?_, p1nexL_eq_exp h hN hDn hQp hQm⟩, fun hx0 => ?_⟩
  · exact (hK1.comp hPa).neg.div (hQmA.comp hPa) hQm
  · exact (hK2.comp hPa).neg.div (hQpA.comp hPa) hQp
  · exact (hSp.comp hPa).neg
  · exact (hSm.comp hPa).neg
  · exact (hCtx.comp hPa).inv hCt0
  · -- at `c′ = 0`
    have hz : dist x.2 z₀ < ρ₃ := by
      have := hx3
      rw [Prod.dist_eq] at this
      exact lt_of_le_of_lt (le_max_right _ _) this
    obtain ⟨hDz, hlz⟩ := h3 (show dist x.2 z₀ < ρ₃ from hz)
    have hh0 : h x = 0 := huniq 0 (by simpa using hρ₁) (by rw [hx0, zero_mul])
    obtain ⟨hk1, -, -, -, hsm⟩ := p1nc_lf_K_zero hDz hlz
    refine ⟨hh0, ?_, ?_⟩
    · simp only [p1nexK1, p1nexP, hh0]
      rw [hk1, neg_zero, zero_div]
    · simp only [p1nexSm, p1nexP, hh0]
      rw [hsm, neg_zero]

end Ball

end GWMemoir
