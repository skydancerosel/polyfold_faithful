import GWMemoir.General.FilledCRSectionCalculus
import GWMemoir.General.CRSectionLocalCharts

/-!
# The filled section on the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.12, 4.20 and
4.21 on a neck.  `Fx`, `Fy` are functions on the half cylinders at the two points of a nodal pair with
the same asymptotic constant, `G = ⊕_a(Fx, Fy)`, `A = ⊖_a(Fx, Fy)`, and `Φ₁`, `Φ₂`, `P₁`, `P₂` are
coefficients.  The value of the filled section on `∂_s` has the form

`F₃(β_a) (Φ₁(G) ∂_s G + Φ₂(G) ∂_t G) - F₄(β_a) (P₁ ∂_s A + P₂ ∂_t A)`

for `a ≠ 0`, and `Φ₁(Fx) ∂_s Fx + Φ₂(Fx) ∂_t Fx` for `a = 0` (`neckFill`).

* `fderiv_glueVal`, `fderiv_antiVal`: the derivatives of the glued and the anti-glued functions;
* `neckFill_eq`: `neckFill` through the operations of `GWMemoir.General.FilledCRSectionCalculus`;
* **`isScCyl_neckFill`**: `neckFill` is sc-smooth from class `3` to class `2`, through `a = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff βa F3 glLength glTwist βa_zero βa_one F3_zero four_lt_glLength)

noncomputable section

namespace GWMemoir.General

open HolAtlas (F4 fderiv_periodic)

/-! ## 1. The derivatives of the glued and anti-glued functions -/

section Deriv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {β : ℝ → ℝ} (hβ : IsCutoff β)
  {R ϑ : ℝ} {f g : ℝ × ℝ → V} {M : V} {p : ℝ × ℝ}

include hβ

private lemma fderiv_cut (R : ℝ) (p v : ℝ × ℝ) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => βa β R p.1) p ∧
      fderiv ℝ (fun p : ℝ × ℝ => βa β R p.1) p v = deriv β (p.1 - R / 2) * v.1 := by
  have h1 : HasDerivAt β (deriv β (p.1 - R / 2)) (p.1 - R / 2) :=
    (hβ.smooth.differentiable (by simp) _).hasDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.1 - R / 2) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hasFDerivAt_fst).sub_const _
  have h3 := h1.comp_hasFDerivAt p h2
  refine ⟨h3.differentiableAt, ?_⟩
  have h4 : HasFDerivAt (fun p : ℝ × ℝ => βa β R p.1)
      (deriv β (p.1 - R / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := h3
  rw [h4.fderiv]; simp

/-- The derivative of the reflected function. -/
private lemma diff_reflect (hg : DifferentiableAt ℝ g (R - p.1, ϑ - p.2)) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => g (R - p.1, ϑ - p.2)) p :=
  DifferentiableAt.comp (g := g) p hg
    (((differentiableAt_const R).sub differentiableAt_fst).prodMk
      ((differentiableAt_const ϑ).sub differentiableAt_snd))

private lemma fderiv_reflect (g : ℝ × ℝ → V) (R ϑ : ℝ) (p v : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => g (R - p.1, ϑ - p.2)) p v = -fderiv ℝ g (R - p.1, ϑ - p.2) v :=
  fderiv_comp_reflect g (R, ϑ) p v

/-- **The derivative of `⊕_a`.** -/
theorem fderiv_glueVal (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g (R - p.1, ϑ - p.2)) (v : ℝ × ℝ) :
    fderiv ℝ (glueVal β R ϑ f g) p v = βa β R p.1 • fderiv ℝ f p v -
      (1 - βa β R p.1) • fderiv ℝ g (R - p.1, ϑ - p.2) v +
        (deriv β (p.1 - R / 2) * v.1) • (f p - g (R - p.1, ϑ - p.2)) := by
  obtain ⟨h1, h2⟩ := fderiv_cut hβ R p v
  have h3 := diff_reflect hβ hg
  have h5 : HasFDerivAt (glueVal β R ϑ f g) _ p := (h1.hasFDerivAt.smul hf.hasFDerivAt).add
    ((h1.hasFDerivAt.const_sub 1).smul h3.hasFDerivAt)
  rw [h5.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_apply, h2,
    fderiv_reflect hβ]
  module

/-- **The derivative of `⊖_a`**, at the points where the reflected function is differentiable and
beyond the middle of the neck. -/
theorem fderiv_antiVal (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g (R - p.1, ϑ - p.2) ∨ R / 2 + 1 < p.1) (v : ℝ × ℝ) :
    fderiv ℝ (antiVal β R ϑ M f g) p v = -(βa β R p.1 • fderiv ℝ g (R - p.1, ϑ - p.2) v) -
      (1 - βa β R p.1) • fderiv ℝ f p v +
        (deriv β (p.1 - R / 2) * v.1) • (f p + g (R - p.1, ϑ - p.2) - (2 : ℝ) • M) := by
  obtain ⟨h1, h2⟩ := fderiv_cut hβ R p v
  rcases hg with hg | hp
  · have h3 := diff_reflect hβ hg
    have h5 : HasFDerivAt (antiVal β R ϑ M f g) _ p :=
      (h1.hasFDerivAt.smul (h3.hasFDerivAt.sub_const M)).sub
        ((h1.hasFDerivAt.const_sub 1).smul (hf.hasFDerivAt.sub_const M))
    rw [h5.fderiv]
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_apply, h2,
      fderiv_reflect hβ]
    module
  · have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 p, R / 2 + 1 < q.1 :=
      continuousAt_const.eventually_lt continuousAt_fst hp
    have e : antiVal β R ϑ M f g =ᶠ[𝓝 p] fun q => -(f q - M) := by
      filter_upwards [hev] with q hq
      rw [antiVal, βa_zero hβ hq.le, zero_smul, zero_sub, sub_zero, one_smul]
    have e2 : (fun q : ℝ × ℝ => βa β R q.1) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hev] with q hq using βa_zero hβ hq.le
    have e3 : deriv β (p.1 - R / 2) * v.1 = 0 := by rw [← h2, e2.fderiv_eq]; simp
    have h6 : HasFDerivAt (fun q => -(f q - M)) (-fderiv ℝ f p) p :=
      (hf.hasFDerivAt.sub_const M).neg
    rw [e.fderiv_eq, h6.fderiv, e3, βa_zero hβ hp.le]
    simp

end Deriv

/-! ## 2. The multipliers -/

section Mult

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ

private lemma cutoff_zero {s : ℝ} (hs : 1 ≤ s) : β s = 0 := by
  have := hβ.symm s
  rw [hβ.one_of_le (-s) (by linarith)] at this; linarith

private lemma deriv_cutoff {s : ℝ} (hs : 1 < |s|) : deriv β s = 0 := by
  rcases lt_abs.1 hs with h | h
  · have e : β =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with q hq using cutoff_zero hβ (le_of_lt hq)
    rw [e.deriv_eq, deriv_const]
  · have e : β =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds (show s < -1 by linarith)] with q hq
        using hβ.one_of_le _ (le_of_lt hq)
    rw [e.deriv_eq, deriv_const]

/-- `F(β) β'` is carried by the middle of the neck. -/
lemma midCut_deriv {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    MidCut (fun s => F (β s) * deriv β s) ∧ ∀ s, 2 < |s| → F (β s) * deriv β s = 0 := by
  have h : ∀ s, 1 < |s| → F (β s) * deriv β s = 0 := fun s hs => by
    rw [deriv_cutoff hβ hs, mul_zero]
  exact ⟨⟨(hF.comp hβ.smooth).mul (contDiff_infty_iff_deriv.1 hβ.smooth).2,
    fun s hs => h s (by linarith)⟩, fun s hs => h s (by linarith)⟩

lemma midCut_ψ : MidCut (saQJVH_ψ β) :=
  ⟨(saQJVH_cbdd_ψ hβ).smooth, fun _ hs => saQJVH_ψ_zero hβ (by linarith)⟩

/-- The factor `β(s - 2)(1 - β(s))`, equal to `1 - β(s)` for `s ≤ 1`. -/
def bridge (β : ℝ → ℝ) (s : ℝ) : ℝ := β (s - 2) * (1 - β s)

lemma bridge_eq {s : ℝ} (hs : s ≤ 1) : bridge β s = 1 - β s := by
  rw [bridge, hβ.one_of_le _ (by linarith), one_mul]

lemma midCut_bridge : MidCut (bridge β) := by
  refine ⟨(hβ.smooth.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_const.sub hβ.smooth), fun s hs => ?_⟩
  rcases le_abs.1 hs with h | h
  · rw [bridge, cutoff_zero hβ (by linarith), zero_mul]
  · rw [bridge, hβ.one_of_le s (by linarith), sub_self, mul_zero]

omit hβ in
lemma contDiff_F4' : ContDiff ℝ ∞ F4 := by
  have e : F4 = fun b => F3 (1 - b) := funext fun b => by
    have := HolAtlas.F4_symm (1 - b); rw [sub_sub_cancel] at this; exact this
  rw [e]; exact Neck.contDiff_F3.comp (contDiff_const.sub contDiff_id)

omit hβ in
/-- `F₃ β = φ`, `F₃ (1 - β) = ψ`, `F₄ β = ψ`, `F₄ (1 - β) = 1 - φ`. -/
lemma mult_identities (s : ℝ) : F3 (β s) * β s = saQJVH_φ β s ∧
    F3 (β s) * (1 - β s) = saQJVH_ψ β s ∧ F4 (β s) * β s = saQJVH_ψ β s ∧
      F4 (β s) * (1 - β s) = 1 - saQJVH_φ β s := by
  have hγ : β s ^ 2 + (1 - β s) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (2 * β s - 1)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [F3, F4, saQJVH_φ, saQJVH_ψ, saQJVH_F, saQJVH_G, saQJVH_den] <;> field_simp <;> ring

end Mult

/-! ## 3. The value on a neck -/

section Fill

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The mean of the averages of two functions over the middle circle. -/
def midMean (R : ℝ) (Fx Fy : ℝ × ℝ → V) : V :=
  (1 / 2 : ℝ) • (∫ t in Ioc (0 : ℝ) 1, Fx (R / 2, t)) +
    (1 / 2 : ℝ) • ∫ t in Ioc (0 : ℝ) 1, Fy (R / 2, t)

open Classical in
/-- **The value of the filled section on `∂_s`** on a neck. -/
def neckFill (β : ℝ → ℝ) (Φ₁ Φ₂ : V → V →L[ℝ] E) (P₁ P₂ : V →L[ℝ] E) (a : ℂ) (Fx Fy : ℝ × ℝ → V)
    (p : ℝ × ℝ) : E :=
  if a = 0 then Φ₁ (Fx p) (fderiv ℝ Fx p (1, 0)) + Φ₂ (Fx p) (fderiv ℝ Fx p (0, 1)) else
    let G := glueVal β (glLength a) (glTwist a) Fx Fy
    let A := antiVal β (glLength a) (glTwist a) (midMean (glLength a) Fx Fy) Fx Fy
    F3 (βa β (glLength a) p.1) • (Φ₁ (G p) (fderiv ℝ G p (1, 0)) + Φ₂ (G p) (fderiv ℝ G p (0, 1))) -
      F4 (βa β (glLength a) p.1) • (P₁ (fderiv ℝ A p (1, 0)) + P₂ (fderiv ℝ A p (0, 1)))

variable (β : ℝ → ℝ) (a : ℂ) (wx wy : ℝ × ℝ → V)

open Classical in
/-- `⊕_a` of the remainders on the part of the neck carrying `F₃(β_a)`. -/
def glueRem (p : ℝ × ℝ) : V :=
  (if a = 0 then wx p else β (p.1 - glLength a / 2) • wx p) +
    if a = 0 then 0 else bridge β (p.1 - glLength a / 2) • wy (glLength a - p.1, glTwist a - p.2)

open Classical in
/-- `F₃(β_a) ∂_v ⊕_a`, up to the terms with `β'`. -/
def glueDer (v p : ℝ × ℝ) : V :=
  (if a = 0 then fderiv ℝ wx p v else saQJVH_φ β (p.1 - glLength a / 2) • fderiv ℝ wx p v) -
    if a = 0 then 0 else saQJVH_ψ β (p.1 - glLength a / 2) •
      fderiv ℝ wy (glLength a - p.1, glTwist a - p.2) v

open Classical in
/-- `F₃(β_a) β_a' (wx - wy(R - s, ϑ - t))`. -/
def glueCor (p : ℝ × ℝ) : V :=
  (if a = 0 then 0 else (F3 (β (p.1 - glLength a / 2)) * deriv β (p.1 - glLength a / 2)) • wx p) -
    if a = 0 then 0 else (F3 (β (p.1 - glLength a / 2)) * deriv β (p.1 - glLength a / 2)) •
      wy (glLength a - p.1, glTwist a - p.2)

open Classical in
/-- `-F₄(β_a) ∂_v ⊖_a`, up to the terms with `β'`. -/
def antiDer (v p : ℝ × ℝ) : V :=
  (if a = 0 then 0 else saQJVH_ψ β (p.1 - glLength a / 2) •
      fderiv ℝ wy (glLength a - p.1, glTwist a - p.2) v) +
    (fderiv ℝ wx p v -
      if a = 0 then fderiv ℝ wx p v else saQJVH_φ β (p.1 - glLength a / 2) • fderiv ℝ wx p v)

open Classical in
/-- `F₄(β_a) β_a' (wx + wy(R - s, ϑ - t) - [wx] - [wy])`. -/
def antiCor (p : ℝ × ℝ) : V :=
  ((if a = 0 then 0 else (F4 (β (p.1 - glLength a / 2)) * deriv β (p.1 - glLength a / 2)) • wx p) +
    if a = 0 then 0 else (F4 (β (p.1 - glLength a / 2)) * deriv β (p.1 - glLength a / 2)) •
      wy (glLength a - p.1, glTwist a - p.2)) -
  ((if a = 0 then 0 else (F4 (β (p.1 - glLength a / 2)) * deriv β (p.1 - glLength a / 2)) •
      ∫ t in Ioc (0 : ℝ) 1, wx (glLength a / 2, t)) +
    if a = 0 then 0 else (F4 (β (p.1 - glLength a / 2)) * deriv β (p.1 - glLength a / 2)) •
      ∫ t in Ioc (0 : ℝ) 1, wy (glLength a / 2, t))

variable {β a wx wy} (hβ : IsCutoff β) {Fx Fy : ℝ × ℝ → V} {c : V}
  (ha : ‖a‖ < 1 / 2) (hx : ∀ p : ℝ × ℝ, 0 < p.1 → Fx p = c + wx p)
  (hy : ∀ p : ℝ × ℝ, 0 < p.1 → Fy p = c + wy p)
  (dx : ∀ p : ℝ × ℝ, 0 < p.1 → DifferentiableAt ℝ wx p)
  (dy : ∀ p : ℝ × ℝ, 0 < p.1 → DifferentiableAt ℝ wy p)
  {K : Set V} (hK : Convex ℝ K) (Kx : ∀ p : ℝ × ℝ, 0 < p.1 → Fx p ∈ K)
  (Ky : ∀ p : ℝ × ℝ, 0 < p.1 → Fy p ∈ K)
  {Φ₁ Φ₂ Ψ₁ Ψ₂ : V → V →L[ℝ] E} (hΦ₁ : EqOn Φ₁ Ψ₁ K) (hΦ₂ : EqOn Φ₂ Ψ₂ K) (P₁ P₂ : V →L[ℝ] E)

private lemma deriv_shift {F w : ℝ × ℝ → V} (h : ∀ p : ℝ × ℝ, 0 < p.1 → F p = c + w p)
    (d : ∀ p : ℝ × ℝ, 0 < p.1 → DifferentiableAt ℝ w p) {p : ℝ × ℝ} (hp : 0 < p.1) :
    DifferentiableAt ℝ F p ∧ fderiv ℝ F p = fderiv ℝ w p := by
  have hev : F =ᶠ[𝓝 p] fun q => c + w q := by
    filter_upwards [continuousAt_const.eventually_lt continuousAt_fst hp] with q hq using h q hq
  exact ⟨((differentiableAt_const c).add (d p hp)).congr_of_eventuallyEq hev, by
    rw [hev.fderiv_eq, fderiv_const_add]⟩

include hβ ha hx hy dx dy hK Kx Ky hΦ₁ hΦ₂ in
/-- **The value on the neck through the operations in the gluing parameter**, for `s > 0`. -/
theorem neckFill_eq [FiniteDimensional ℝ V] (cx : ContinuousOn wx (Ioi 0 ×ˢ univ))
    (cy : ContinuousOn wy (Ioi 0 ×ˢ univ)) {p : ℝ × ℝ} (hp : 0 < p.1) :
    neckFill β Φ₁ Φ₂ P₁ P₂ a Fx Fy p =
      Ψ₁ (c + glueRem β a wx wy p) (glueDer β a wx wy (1, 0) p + glueCor β a wx wy p) +
        Ψ₂ (c + glueRem β a wx wy p) (glueDer β a wx wy (0, 1) p) +
          (P₁ (antiDer β a wx wy (1, 0) p - antiCor β a wx wy p) +
            P₂ (antiDer β a wx wy (0, 1) p)) := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨d1, e1⟩ := deriv_shift hx dx hp
  by_cases h0 : a = 0
  · simp only [neckFill, glueRem, glueDer, glueCor, antiDer, antiCor, if_pos h0, add_zero, sub_zero,
      sub_self, map_zero]
    rw [← hx p hp, hΦ₁ (Kx p hp), hΦ₂ (Kx p hp), e1]
  have hR : 4 < glLength a := four_lt_glLength h0 ha
  set R := glLength a
  set ϑ := glTwist a
  set b := β (p.1 - R / 2) with hb
  have hba : βa β R p.1 = b := rfl
  obtain ⟨m1, m2, m3, m4⟩ := mult_identities (β := β) (p.1 - R / 2)
  rw [← hb] at m1 m2 m3 m4
  have hsm : ∀ (L : V →L[ℝ] E) (r : ℝ) (w : V), r • L w = L (r • w) := fun L r w =>
    (L.map_smul r w).symm
  simp only [neckFill, if_neg h0]
  -- the anti-glued part
  have hmean : (2 : ℝ) • midMean R Fx Fy = (2 : ℝ) • c + (∫ t in Ioc (0 : ℝ) 1, wx (R / 2, t)) +
      ∫ t in Ioc (0 : ℝ) 1, wy (R / 2, t) := by
    have key : ∀ {F w : ℝ × ℝ → V}, (∀ p : ℝ × ℝ, 0 < p.1 → F p = c + w p) →
        ContinuousOn w (Ioi 0 ×ˢ univ) → (∫ t in Ioc (0 : ℝ) 1, F (R / 2, t)) =
          c + ∫ t in Ioc (0 : ℝ) 1, w (R / 2, t) := fun {F w} h hc => by
      have h2 : IntegrableOn (fun t => w (R / 2, t)) (Ioc 0 1) := by
        have : Continuous fun t : ℝ => w (R / 2, t) :=
          hc.comp_continuous (Continuous.prodMk_right _) fun t =>
            ⟨show (0 : ℝ) < R / 2 by linarith, mem_univ _⟩
        exact (this.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
      have e : ∀ t, F (R / 2, t) = c + w (R / 2, t) := fun t => h _ (by simp only; linarith)
      simp only [e]
      rw [integral_add (integrable_const c) h2]
      simp
    rw [midMean, key hx cx, key hy cy]; module
  have hg : DifferentiableAt ℝ Fy (R - p.1, ϑ - p.2) ∨ R / 2 + 1 < p.1 := by
    rcases lt_or_ge (R / 2 + 1) p.1 with h | h
    · exact Or.inr h
    · exact Or.inl (deriv_shift hy dy (show (0 : ℝ) < R - p.1 by linarith)).1
  have hanti : ∀ v : ℝ × ℝ, F4 b • fderiv ℝ (antiVal β R ϑ (midMean R Fx Fy) Fx Fy) p v =
      -antiDer β a wx wy v p + v.1 • antiCor β a wx wy p := fun v => by
    rw [fderiv_antiVal hβ d1 hg v, hmean, hba, e1, hx p hp]
    simp only [antiDer, antiCor, if_neg h0]
    change F4 b • (-(b • fderiv ℝ Fy (R - p.1, ϑ - p.2) v) - (1 - b) • fderiv ℝ wx p v + _) =
      -(saQJVH_ψ β (p.1 - R / 2) • fderiv ℝ wy (R - p.1, ϑ - p.2) v +
        (fderiv ℝ wx p v - saQJVH_φ β (p.1 - R / 2) • fderiv ℝ wx p v)) +
      v.1 • (((F4 b * deriv β (p.1 - R / 2)) • wx p +
        (F4 b * deriv β (p.1 - R / 2)) • wy (R - p.1, ϑ - p.2)) -
          ((F4 b * deriv β (p.1 - R / 2)) • (∫ t in Ioc (0 : ℝ) 1, wx (R / 2, t)) +
            (F4 b * deriv β (p.1 - R / 2)) • ∫ t in Ioc (0 : ℝ) 1, wy (R / 2, t)))
    rcases lt_or_ge (R / 2 + 1) p.1 with h | h
    · have b0 : b = 0 := βa_zero hβ h.le
      have d0 : deriv β (p.1 - R / 2) = 0 :=
        deriv_cutoff hβ (by rw [abs_of_pos (by linarith)]; linarith)
      rw [d0, ← m3, show saQJVH_φ β (p.1 - R / 2) = 1 - F4 b * (1 - b) by rw [m4]; ring, b0]
      module
    · have hq : (0 : ℝ) < (R - p.1, ϑ - p.2).1 := show (0 : ℝ) < R - p.1 by linarith
      rw [(deriv_shift hy dy hq).2, hy _ hq, ← m3,
        show saQJVH_φ β (p.1 - R / 2) = 1 - F4 b * (1 - b) by rw [m4]; ring]
      module
  have hA : F4 b • (P₁ (fderiv ℝ (antiVal β R ϑ (midMean R Fx Fy) Fx Fy) p (1, 0)) +
      P₂ (fderiv ℝ (antiVal β R ϑ (midMean R Fx Fy) Fx Fy) p (0, 1))) =
      -(P₁ (antiDer β a wx wy (1, 0) p - antiCor β a wx wy p) +
        P₂ (antiDer β a wx wy (0, 1) p)) := by
    rw [smul_add, hsm, hsm, hanti, hanti]
    simp only [one_smul, zero_smul, add_zero, map_add, map_neg, map_sub]
    abel
  rw [hba, hA, sub_neg_eq_add]
  refine congrArg (· + _) ?_
  -- the glued part
  rcases lt_or_ge (R / 2 + 1) p.1 with h | h
  · have b0 : b = 0 := βa_zero hβ h.le
    have d0 : deriv β (p.1 - R / 2) = 0 :=
      deriv_cutoff hβ (by rw [abs_of_pos (by linarith)]; linarith)
    have f0 : saQJVH_φ β (p.1 - R / 2) = 0 := by rw [← m1, b0, mul_zero]
    have g0 : saQJVH_ψ β (p.1 - R / 2) = 0 := by rw [← m2, b0, F3_zero, zero_mul]
    have k1 : ∀ v, glueDer β a wx wy v p = 0 := fun v => by
      simp only [glueDer, if_neg h0]
      change saQJVH_φ β (p.1 - R / 2) • _ - saQJVH_ψ β (p.1 - R / 2) • _ = (0 : V)
      rw [f0, g0, zero_smul, zero_smul, sub_zero]
    have k2 : glueCor β a wx wy p = 0 := by
      simp only [glueCor, if_neg h0]
      change (_ * deriv β (p.1 - R / 2)) • _ - (_ * deriv β (p.1 - R / 2)) • _ = (0 : V)
      rw [d0, mul_zero, zero_smul, zero_smul, sub_zero]
    rw [k1, k1, k2, add_zero, map_zero, map_zero, b0, F3_zero, zero_smul, add_zero]
  · have hq : (0 : ℝ) < (R - p.1, ϑ - p.2).1 := show (0 : ℝ) < R - p.1 by linarith
    obtain ⟨d2, e2⟩ := deriv_shift hy dy hq
    have hbm := hβ.mem (p.1 - R / 2)
    have hG : glueVal β R ϑ Fx Fy p = c + glueRem β a wx wy p := by
      simp only [glueRem, if_neg h0]
      change b • Fx p + (1 - b) • Fy (R - p.1, ϑ - p.2) =
        c + (b • wx p + bridge β (p.1 - R / 2) • wy (R - p.1, ϑ - p.2))
      rw [bridge_eq hβ (by linarith), hx p hp, hy _ hq]; module
    have hGK : glueVal β R ϑ Fx Fy p ∈ K :=
      hK (Kx p hp) (Ky _ hq) hbm.1 (sub_nonneg.2 hbm.2) (by ring)
    have hglue : ∀ v : ℝ × ℝ, F3 b • fderiv ℝ (glueVal β R ϑ Fx Fy) p v =
        glueDer β a wx wy v p + v.1 • glueCor β a wx wy p := fun v => by
      rw [fderiv_glueVal hβ d1 d2 v, hba, e1, e2, hx p hp, hy _ hq]
      simp only [glueDer, glueCor, if_neg h0]
      change F3 b • (b • fderiv ℝ wx p v - (1 - b) • fderiv ℝ wy (R - p.1, ϑ - p.2) v + _) =
        (saQJVH_φ β (p.1 - R / 2) • fderiv ℝ wx p v -
          saQJVH_ψ β (p.1 - R / 2) • fderiv ℝ wy (R - p.1, ϑ - p.2) v) +
        v.1 • ((F3 b * deriv β (p.1 - R / 2)) • wx p -
          (F3 b * deriv β (p.1 - R / 2)) • wy (R - p.1, ϑ - p.2))
      rw [← m1, ← m2]; module
    change F3 b • (Φ₁ (glueVal β R ϑ Fx Fy p) (fderiv ℝ (glueVal β R ϑ Fx Fy) p (1, 0)) +
      Φ₂ (glueVal β R ϑ Fx Fy p) (fderiv ℝ (glueVal β R ϑ Fx Fy) p (0, 1))) = _
    rw [smul_add, hsm, hsm, hglue, hglue, hΦ₁ hGK, hΦ₂ hGK, hG]
    simp only [one_smul, zero_smul, add_zero]

end Fill

/-! ## 4. Sc-smoothness -/

section Smooth

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach} {U : Set (X 0)}

lemma ae_fst_ne : ∀ᵐ p ∂cyl, p.1 ≠ (0 : ℝ) := by
  rw [cyl_eq_vol_restrict]
  refine ae_restrict_of_ae ?_
  have h : (volume : Measure (ℝ × ℝ)) ({(0 : ℝ)} ×ˢ univ) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  filter_upwards [compl_mem_ae_iff.2 h] with p hp hp0
  exact hp ⟨hp0, mem_univ _⟩

/-- **The value of the filled section on a neck is sc-smooth**, from class `3` to class `2`, in all
variables and through `a = 0`: `b(s) neckFill` for a cut-off `b` which vanishes for `s ≤ 0`. -/
theorem isScCyl_neckFill (hU : IsScDomain X U) {β : ℝ → ℝ} (hβ : IsCutoff β) {a : X 0 → ℂ}
    (ha : IsScSmooth (F := ScBanach.const ℂ) U a) (ha' : ∀ x ∈ U, ‖a x‖ < 1 / 2)
    {c : X 0 → V} (hc : ∀ ℓ : V →L[ℝ] ℝ, IsScSmooth (F := ScBanach.const ℝ) U fun x => ℓ (c x))
    {wx wy Fx Fy : X 0 → ℝ × ℝ → V} (hwx : IsScCyl δ h0 hmono 3 U wx)
    (hwy : IsScCyl δ h0 hmono 3 U wy)
    (px : ∀ x ∈ U, ∀ s t, wx x (s, t + 1) = wx x (s, t))
    (py : ∀ x ∈ U, ∀ s t, wy x (s, t + 1) = wy x (s, t))
    (cx : ∀ x ∈ U, Continuous (wx x)) (cy : ∀ x ∈ U, Continuous (wy x))
    (dx : ∀ x ∈ U, ∀ p : ℝ × ℝ, p.1 ≠ 0 → DifferentiableAt ℝ (wx x) p)
    (dy : ∀ x ∈ U, ∀ p : ℝ × ℝ, p.1 ≠ 0 → DifferentiableAt ℝ (wy x) p)
    (hx : ∀ x ∈ U, ∀ p : ℝ × ℝ, 0 < p.1 → Fx x p = c x + wx x p)
    (hy : ∀ x ∈ U, ∀ p : ℝ × ℝ, 0 < p.1 → Fy x p = c x + wy x p)
    {K : Set V} (hK : Convex ℝ K) (Kx : ∀ x ∈ U, ∀ p : ℝ × ℝ, 0 < p.1 → Fx x p ∈ K)
    (Ky : ∀ x ∈ U, ∀ p : ℝ × ℝ, 0 < p.1 → Fy x p ∈ K)
    {Φ₁ Φ₂ Ψ₁ Ψ₂ : V → V →L[ℝ] E} (hΦ₁ : EqOn Φ₁ Ψ₁ K) (hΦ₂ : EqOn Φ₂ Ψ₂ K)
    (hΨ₁ : ContDiff ℝ ∞ Ψ₁) (hΨ₂ : ContDiff ℝ ∞ Ψ₂) (P₁ P₂ : V →L[ℝ] E)
    {b : ℝ → ℝ} (hb : saQJVA_CBdd b) (hb0 : ∀ s ≤ 0, b s = 0) :
    IsScCyl δ h0 hmono 2 U fun x p => b p.1 • neckFill β Φ₁ Φ₂ P₁ P₂ (a x) (Fx x) (Fy x) p := by
  classical
  have dx' : ∀ x ∈ U, ∀ᵐ p ∂cyl, DifferentiableAt ℝ (wx x) p := fun x hx => by
    filter_upwards [ae_fst_ne] with p hp using dx x hx p hp
  have dy' : ∀ x ∈ U, ∀ᵐ p ∂cyl, DifferentiableAt ℝ (wy x) p := fun x hx => by
    filter_upwards [ae_fst_ne] with p hp using dy x hx p hp
  have hsx := hwx.fderiv_s hU (fun x hx => (cx x hx).continuousOn) dx'
  have htx := hwx.fderiv_t hU (fun x hx => (cx x hx).continuousOn) dx'
  have hsy := hwy.fderiv_s hU (fun x hx => (cy x hx).continuousOn) dy'
  have hty := hwy.fderiv_t hU (fun x hx => (cy x hx).continuousOn) dy'
  have hper : ∀ v : ℝ × ℝ, ∀ x ∈ U, ∀ s t, fderiv ℝ (wy x) (s, t + 1) v = fderiv ℝ (wy x) (s, t) v :=
    fun v x hx s t => by
      have h : (fun q : ℝ × ℝ => wy x (q + ((0 : ℝ), (1 : ℝ)))) = wy x := funext fun q => by
        rw [← py x hx q.1 q.2]; congr 1; ext <;> simp
      have := fderiv_comp_add_right (𝕜 := ℝ) (f := wy x) (x := (s, t)) ((0 : ℝ), (1 : ℝ))
      rw [h] at this
      rw [this]; simp
  have hφ := saQJVH_isCutoff_φ hβ
  have hψ := midCut_ψ hβ
  obtain ⟨h3, -⟩ := midCut_deriv hβ Neck.contDiff_F3
  obtain ⟨h4, h4'⟩ := midCut_deriv hβ contDiff_F4'
  -- the parts
  have hRem : IsScCyl δ h0 hmono 3 U fun x => glueRem β (a x) (wx x) (wy x) :=
    (hwx.low hU ha ha' hβ).add hU (hwy.midY hU ha ha' py (midCut_bridge hβ))
  have hDs : IsScCyl δ h0 hmono 2 U fun x => glueDer β (a x) (wx x) (wy x) (1, 0) :=
    (hsx.low hU ha ha' hφ).sub hU (hsy.midY hU ha ha' (hper _) hψ)
  have hDt : IsScCyl δ h0 hmono 2 U fun x => glueDer β (a x) (wx x) (wy x) (0, 1) :=
    (htx.low hU ha ha' hφ).sub hU (hty.midY hU ha ha' (hper _) hψ)
  have hCor : IsScCyl δ h0 hmono 2 U fun x => glueCor β (a x) (wx x) (wy x) :=
    ((hwx.midX hU ha ha' h3).sub hU (hwy.midY hU ha ha' py h3)).incl hU
  have hAs : IsScCyl δ h0 hmono 2 U fun x => antiDer β (a x) (wx x) (wy x) (1, 0) :=
    (hsy.midY hU ha ha' (hper _) hψ).add hU (hsx.sub hU (hsx.low hU ha ha' hφ))
  have hAt : IsScCyl δ h0 hmono 2 U fun x => antiDer β (a x) (wx x) (wy x) (0, 1) :=
    (hty.midY hU ha ha' (hper _) hψ).add hU (htx.sub hU (htx.low hU ha ha' hφ))
  have hACor : IsScCyl δ h0 hmono 2 U fun x => antiCor β (a x) (wx x) (wy x) :=
    (((hwx.midX hU ha ha' h4).add hU (hwy.midY hU ha ha' py h4)).incl hU).sub hU
      ((hwx.midAvg hU ha ha' (fun x hx => (cx x hx).continuousOn) h4 h4').add hU
        (hwy.midAvg hU ha ha' (fun x hx => (cy x hx).continuousOn) h4 h4'))
  have key := ((((IsScCyl.subst hU hΨ₁ hc hRem (hDs.add hU hCor)).add hU
    (IsScCyl.subst hU hΨ₂ hc hRem hDt)).add hU
      (((hAs.sub hU hACor).clm P₁).add hU (hAt.clm P₂)))).mulS hU hb
  refine key.congr fun x hxU => funext fun p => ?_
  rcases le_or_gt p.1 0 with hp | hp
  · simp only [hb0 _ hp, zero_smul]
  · rw [neckFill_eq hβ (ha' x hxU) (hx x hxU) (hy x hxU) (fun p hp => dx x hxU p hp.ne')
      (fun p hp => dy x hxU p hp.ne') hK (Kx x hxU) (Ky x hxU) hΦ₁ hΦ₂ P₁ P₂
      (cx x hxU).continuousOn (cy x hxU).continuousOn hp]

end Smooth

end GWMemoir.General
