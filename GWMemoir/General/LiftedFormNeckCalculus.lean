import GWMemoir.General.LiftedFormBlocks
import GWMemoir.General.TransitionCalculus

/-!
# Gluing, substitution and change of coordinates on a long neck

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57, Theorem 5.1 and the proof of
Proposition 3.39.  The families below are families of functions on the half-cylinder in the scale
`m ↦ H^{k+m, δ_m}`, and `a(z)` is a gluing parameter; all statements include the points with `a(z) = 0`.

* `IsScCyl.compCylMul`: `b(θ(z), p) F(z)(Ψ(θ(z), p))` for the families of maps of Theorem 5.1;
* `wideCut`, `wideGlue`: the glued function `β_a F₁ + (1 - β_a) F₂(R - ·, ϑ - ·)` on the part `s ≤ R/2 + M` of
  the neck, extended by a cut-off; `wideGlue_eq`; **`IsScCyl.wideGlue`**: it is sc-smooth through `a = 0`;
* `IsScCyl.mulF3`: the factor `F₃(β_a) = β_a / γ_a` of the inverse of the hat gluing;
* **`isScCyl_neckTransition`**: the composition of these operations which describes the solution `ξ'` of
  `Ξ'(q', ξ') ∘ TΦ = Ξ(q, ξ)` in a neck.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck GWMemoir.Reparam255 GWMemoir.Comp51

noncomputable section

namespace GWMemoir.General

variable {V V' W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach} {k : ℕ} {U : Set (X 0)}

/-! ## 1. Changes of coordinates with a factor -/

section Comp

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {B : Set P}
  {θ : X 0 → P}

/-- **Composition with a family of maps of the whole cylinder and multiplication by a bounded function**
(Theorem 5.1). -/
theorem IsScCyl.compCylMul (hU : IsScDomain X U) {F : X 0 → ℝ × ℝ → V} (hF : IsScCyl δ h0 hmono k U F)
    (hper : ∀ x ∈ U, ∀ s t, F x (s, t + 1) = F x (s, t))
    (hθ : IsScSmooth (F := ScBanach.const P) U θ) (hθB : ∀ x ∈ U, θ x ∈ B)
    {b : P × (ℝ × ℝ) → ℝ} {Ψ : P × (ℝ × ℝ) → ℝ × ℝ} (h : c51_Hyp B b Ψ) :
    IsScCyl δ h0 hmono k U fun x p => b (θ x, p) • F x (Ψ (θ x, p)) := by
  refine hF.famP hU h.isOpen hθ hθB (fun n => c51_isScFam k δ h0 hmono n h) (fun ℓ => ℓ)
    fun x hx ℓ v hv => ?_
  have hp := hθB x hx
  obtain ⟨c, M, hc⟩ := h.cond hp
  have e2 := c51_comp_congr hc (fun y => b (θ x, y)) hv
  filter_upwards [c51_coeFn_opH (h.ok hp) v, e2] with p h1 h2
  refine h1.trans (h2.trans ?_)
  rw [map_smul, smul_eq_mul]
  refine congrArg (b (θ x, p) * ·) (congrArg ℓ ?_)
  obtain ⟨j, hj⟩ := rot0_eq (Ψ (θ x, p)).2
  have hq : Function.Periodic (fun t => F x ((Ψ (θ x, p)).1, t)) 1 := fun t => hper x hx _ t
  change F x ((Ψ (θ x, p)).1, GWMemoir.Neck.rot 0 (Ψ (θ x, p)).2) = _
  rw [hj]
  simpa using (hq.int_mul j) (Ψ (θ x, p)).2

/-- The derivative of the maps in a fixed direction is an admissible factor. -/
lemma c51_MapHyp.fderivHyp {Ψ : P × (ℝ × ℝ) → ℝ × ℝ} (h : c51_MapHyp B Ψ) (w : ℝ × ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) :
    c51_Hyp B (fun z => L (fderiv ℝ (fun y => Ψ (z.1, y)) z.2 w)) Ψ := by
  have hs : ContDiff ℝ ∞ (fderiv ℝ Ψ) := h.smooth.fderiv_right (m := ∞) le_rfl
  have e : ∀ z : P × (ℝ × ℝ), fderiv ℝ (fun y => Ψ (z.1, y)) z.2 w = fderiv ℝ Ψ z (0, w) :=
    fun z => c51_fderiv_slice h.smooth z w
  refine ⟨h.isOpen, ?_, h.smooth, fun p s t => ?_, h.per, h.inj, h.bdd.dirX_vec h.smooth w L, h.bdd, h.det, h.disp⟩
  · simp only [e]; exact L.contDiff.comp (hs.clm_apply contDiff_const)
  · have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun y => Ψ (p, y)) (x := (s, t)) ((0 : ℝ), (1 : ℝ))
    have h2 : (fun y : ℝ × ℝ => Ψ (p, y + (0, 1))) = fun y => Ψ (p, y) + (0, 1) := funext fun y => by
      rw [← h.per p y.1 y.2]
      exact congrArg (fun y => Ψ (p, y)) (Prod.ext (add_zero _) rfl)
    rw [h2, fderiv_add_const] at h1
    simp only
    rw [h1, Prod.mk_add_mk, add_zero]

end Comp

/-! ## 2. Gluing on the long neck -/

section Glue

/-- `β(y - M - 1) (1 - β(y))`: equal to `1 - β(y)` for `y ≤ M`. -/
def wideCut (β : ℝ → ℝ) (M : ℕ) (y : ℝ) : ℝ := β (y - M - 1) * (1 - β y)

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ

lemma cutoff_eq_zero {s : ℝ} (hs : 1 ≤ s) : β s = 0 := by
  have := hβ.symm s
  rw [hβ.one_of_le (-s) (by linarith)] at this; linarith

lemma wideCut_eq {M : ℕ} {y : ℝ} (hy : y ≤ M) : wideCut β M y = 1 - β y := by
  rw [wideCut, hβ.one_of_le _ (by linarith), one_mul]

lemma contDiff_wideCut (M : ℕ) : ContDiff ℝ ∞ (wideCut β M) :=
  (hβ.smooth.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)).mul (contDiff_const.sub hβ.smooth)

lemma wideCut_eq_zero (M : ℕ) {y : ℝ} (hy : ((M + 2 : ℕ) : ℝ) ≤ |y|) : wideCut β M y = 0 := by
  push_cast at hy
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rcases le_abs.1 hy with h | h
  · rw [wideCut, cutoff_eq_zero hβ (by linarith), zero_mul]
  · rw [wideCut, hβ.one_of_le y (by linarith), sub_self, mul_zero]

omit hβ in
open Classical in
/-- **The glued function on the long neck**: `F₁` for `a = 0` and
`β(s - R/2) F₁(s, t) + (1 - β(s - R/2)) F₂(R - s, ϑ - t)` for `a ≠ 0`, `s ≤ R/2 + M`. -/
def wideGlue (β : ℝ → ℝ) (M : ℕ) (a : ℂ) (F₁ F₂ : ℝ × ℝ → V) (p : ℝ × ℝ) : V :=
  if a = 0 then F₁ p else β (p.1 - glLength a / 2) • F₁ p +
    wideCut β M (p.1 - glLength a / 2) • F₂ (glLength a - p.1, glTwist a - p.2)

omit hβ in
lemma wideGlue_periodic {M : ℕ} {a : ℂ} {F₁ F₂ : ℝ × ℝ → V} (h1 : ∀ s t, F₁ (s, t + 1) = F₁ (s, t))
    (h2 : ∀ s t, F₂ (s, t + 1) = F₂ (s, t)) (s t : ℝ) :
    wideGlue β M a F₁ F₂ (s, t + 1) = wideGlue β M a F₁ F₂ (s, t) := by
  have h3 := h2 (glLength a - s) (glTwist a - (t + 1))
  rw [show glTwist a - (t + 1) + 1 = glTwist a - t by ring] at h3
  simp only [wideGlue, h1, h3]

lemma wideGlue_eq {M : ℕ} {a : ℂ} (ha : a ≠ 0) {F₁ F₂ : ℝ × ℝ → V} {p : ℝ × ℝ} (hp : p.1 ≤ glLength a / 2 + M) :
    wideGlue β M a F₁ F₂ p = β (p.1 - glLength a / 2) • F₁ p +
      (1 - β (p.1 - glLength a / 2)) • F₂ (glLength a - p.1, glTwist a - p.2) := by
  rw [wideGlue, if_neg ha, wideCut_eq hβ (by linarith)]

variable {a : X 0 → ℂ} (hU : IsScDomain X U) (ha : IsScSmooth (F := ScBanach.const ℂ) U a)
  (ha' : ∀ x ∈ U, ‖a x‖ < 1 / 2)

include hU ha ha'

/-- **The glued function is sc-smooth, through `a = 0`.** -/
theorem IsScCyl.wideGlue {F₁ F₂ : X 0 → ℝ × ℝ → V} (h1 : IsScCyl δ h0 hmono k U F₁)
    (h2 : IsScCyl δ h0 hmono k U F₂) (hper : ∀ x ∈ U, ∀ s t, F₂ x (s, t + 1) = F₂ x (s, t)) (M : ℕ) :
    IsScCyl δ h0 hmono k U fun x => General.wideGlue β M (a x) (F₁ x) (F₂ x) := by
  refine ((h1.low hU ha ha' hβ).add hU (h2.wideY hU ha ha' hper hβ (contDiff_wideCut hβ M)
    (N := M + 2) fun y hy => wideCut_eq_zero hβ M hy)).congr fun x _ => funext fun p => ?_
  by_cases h : a x = 0
  · simp only [General.wideGlue, if_pos h, add_zero]
  · simp only [General.wideGlue, if_neg h]

open Classical in
/-- **The factor `F₃(β_a) = β_a/γ_a`** of the inverse of the hat gluing. -/
theorem IsScCyl.mulF3 {F : X 0 → ℝ × ℝ → V} (hF : IsScCyl δ h0 hmono k U F) :
    IsScCyl δ h0 hmono k U fun x p => if a x = 0 then F x p else F3 (β (p.1 - glLength (a x) / 2)) • F x p := by
  have hm : MidCut fun y => F3 (β y) - β y := by
    refine ⟨(Neck.contDiff_F3.comp hβ.smooth).sub hβ.smooth, fun s hs => ?_⟩
    rcases le_abs.1 hs with h | h
    · rw [cutoff_eq_zero hβ (by linarith), F3_zero, sub_self]
    · have h1 : F3 1 = 1 := by simp [F3]
      rw [hβ.one_of_le s (by linarith), h1, sub_self]
  refine ((hF.low hU ha ha' hβ).add hU (hF.midX hU ha ha' hm)).congr fun x _ => funext fun p => ?_
  by_cases h : a x = 0
  · simp only [if_pos h, add_zero]
  · simp only [if_neg h]
    rw [← add_smul]; congr 1; ring

end Glue

/-! ## 3. The solution in a neck -/

section Transition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β') {a a' : X 0 → ℂ}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {B : Set P} {θ : X 0 → P}

/-- **The value of `ξ'` in a neck.**  `F₁`, `F₂` are the values of `ξ` in the necks at the two points of a nodal pair
and `c + P₁`, `c + P₂` those of `(u, η)`; `c' + P₁'`, `c' + P₂'` are the values of `(u', η')`.  `Φ₁`, `Φ₂` are the
coefficients of `Γ` for `∂_s` and `∂_t`, `Φ'` those of the inverse of `Γ'`, and `σ` is the map `Φ⁻¹` in the
coordinates of the necks, with `∂_s σ = b₁ ∂_s + b₂ ∂_t`. -/
def neckTransition (β β' : ℝ → ℝ) (M : ℕ) (a a' : ℂ) (c c' : E × E) (P₁ P₂ P₁' P₂' : ℝ × ℝ → E × E)
    (Φ₁ Φ₂ Φ' : E × E → E →L[ℝ] E) (σ : ℝ × ℝ → ℝ × ℝ) (F₁ F₂ : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  Φ' (c' + wideGlue β' M a' P₁' P₂' p)
    ((fderiv ℝ σ p (1, 0)).1 • Φ₁ (c + wideGlue β M a P₁ P₂ (σ p)) (wideGlue β M a F₁ F₂ (σ p)) +
      (fderiv ℝ σ p (1, 0)).2 • Φ₂ (c + wideGlue β M a P₁ P₂ (σ p)) (wideGlue β M a F₁ F₂ (σ p)))

open Classical in
include hβ hβ' in
/-- **The solution `ξ'` is sc-smooth in a neck**, through `a = 0` (Theorem 2.57, Theorem 5.1). -/
theorem isScCyl_neckTransition (hU : IsScDomain X U) (hk2 : 2 ≤ k) (hk3 : k ≤ 3) {ε ε' : ℕ → ℝ} {e0 : 0 ≤ ε 0}
    {emono : StrictMono ε} {e0' : 0 ≤ ε' 0} {emono' : StrictMono ε'}
    (ha : IsScSmooth (F := ScBanach.const ℂ) U a) (ha1 : ∀ x ∈ U, ‖a x‖ < 1 / 2)
    (ha' : IsScSmooth (F := ScBanach.const ℂ) U a') (ha1' : ∀ x ∈ U, ‖a' x‖ < 1 / 2)
    (hθ : IsScSmooth (F := ScBanach.const P) U θ) (hθB : ∀ x ∈ U, θ x ∈ B)
    {Ψ : P × (ℝ × ℝ) → ℝ × ℝ} (hΨ : c51_MapHyp B Ψ) {c c' : X 0 → E × E}
    (hc : ∀ ℓ : E × E →L[ℝ] ℝ, IsScSmooth (F := ScBanach.const ℝ) U fun x => ℓ (c x))
    (hc' : ∀ ℓ : E × E →L[ℝ] ℝ, IsScSmooth (F := ScBanach.const ℝ) U fun x => ℓ (c' x))
    {P₁ P₂ P₁' P₂' : X 0 → ℝ × ℝ → E × E} (hP₁ : IsScCyl ε e0 emono 3 U P₁) (hP₂ : IsScCyl ε e0 emono 3 U P₂)
    (hP₁' : IsScCyl ε' e0' emono' 3 U P₁') (hP₂' : IsScCyl ε' e0' emono' 3 U P₂')
    (pP₁ : ∀ x ∈ U, ∀ s t, P₁ x (s, t + 1) = P₁ x (s, t)) (pP₂ : ∀ x ∈ U, ∀ s t, P₂ x (s, t + 1) = P₂ x (s, t))
    (pP₂' : ∀ x ∈ U, ∀ s t, P₂' x (s, t + 1) = P₂' x (s, t))
    {Φ₁ Φ₂ Φ' : E × E → E →L[ℝ] E} (hΦ₁ : ContDiff ℝ ∞ Φ₁) (hΦ₂ : ContDiff ℝ ∞ Φ₂) (hΦ' : ContDiff ℝ ∞ Φ')
    {F₁ F₂ : X 0 → ℝ × ℝ → E} (hF₁ : IsScCyl δ h0 hmono k U F₁) (hF₂ : IsScCyl δ h0 hmono k U F₂)
    (pF₁ : ∀ x ∈ U, ∀ s t, F₁ x (s, t + 1) = F₁ x (s, t)) (pF₂ : ∀ x ∈ U, ∀ s t, F₂ x (s, t + 1) = F₂ x (s, t))
    (M : ℕ) {χ : ℝ → ℝ} (hχ : saQJVA_CBdd χ) :
    IsScCyl δ h0 hmono k U fun x p => χ p.1 • if a' x = 0 then
        neckTransition β β' M (a x) (a' x) (c x) (c' x) (P₁ x) (P₂ x) (P₁' x) (P₂' x) Φ₁ Φ₂ Φ' (fun y => Ψ (θ x, y))
          (F₁ x) (F₂ x) p
      else F3 (β' (p.1 - glLength (a' x) / 2)) •
        neckTransition β β' M (a x) (a' x) (c x) (c' x) (P₁ x) (P₂ x) (P₁' x) (P₂' x) Φ₁ Φ₂ Φ' (fun y => Ψ (θ x, y))
          (F₁ x) (F₂ x) p := by
  have hG := hP₁.wideGlue hβ hU ha ha1 hP₂ pP₂ M
  have hG' := hP₁'.wideGlue hβ' hU ha' ha1' hP₂' pP₂' M
  have hH := hF₁.wideGlue hβ hU ha ha1 hF₂ pF₂ M
  have k1 := IsScCyl.substMixed hk2 hk3 hU hΦ₁ hc hG hH
  have k2 := IsScCyl.substMixed hk2 hk3 hU hΦ₂ hc hG hH
  have p1 : ∀ x ∈ U, ∀ s t, General.wideGlue β M (a x) (P₁ x) (P₂ x) (s, t + 1) = _ := fun x hx =>
    wideGlue_periodic (β := β) (M := M) (a := a x) (pP₁ x hx) (pP₂ x hx)
  have p2 : ∀ x ∈ U, ∀ s t, General.wideGlue β M (a x) (F₁ x) (F₂ x) (s, t + 1) = _ := fun x hx =>
    wideGlue_periodic (β := β) (M := M) (a := a x) (pF₁ x hx) (pF₂ x hx)
  have m1 := k1.compCylMul hU (fun x hx s t => by rw [p1 x hx, p2 x hx]) hθ hθB
    (c51_MapHyp.fderivHyp hΨ (1, 0) (ContinuousLinearMap.fst ℝ ℝ ℝ))
  have m2 := k2.compCylMul hU (fun x hx s t => by rw [p1 x hx, p2 x hx]) hθ hθB
    (c51_MapHyp.fderivHyp hΨ (1, 0) (ContinuousLinearMap.snd ℝ ℝ ℝ))
  exact ((IsScCyl.substMixed hk2 hk3 hU hΦ' hc' hG' (m1.add hU m2)).mulF3 hβ' hU ha' ha1').mulS hU hχ

end Transition

end GWMemoir.General
