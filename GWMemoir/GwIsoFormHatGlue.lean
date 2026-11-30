import GWMemoir.GwIsoFormHatSa
import GWMemoir.GwIsoIsoCore

/-!
# The hat gluing of the forms at the self-node onto the torus `S_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing
`Φ̂_a = (⊕̂_a, ⊖̂_a)` and Theorem 2.50, pp. 49–52) and §3.1 (the fibre of `(0,1)`-forms, p. 66,
the action of `R(z) = 1/z`, Definition 3.11), at the self-node of `sphereNode`, along the
constant map `u ≡ 0` into `Q = E`, for `0 < |a| < 1/2`.

**The reading on `∂_s`.**  A `(0,1)`-form `ξ` along `u ≡ 0`, anti-linear for `J(0)`, is
determined off the nodes by its value `f = ξ(∂_s)` on the vector `∂_s` of the polar coordinates
`ζ = s + it ↦ χ⁻¹(e^{-2πζ})` of the chart `χ` at `e₂` (`ξ(∂_t) = -J(0) ξ(∂_s)`).  This file works
with the reading `f : S² → E` (`0` at the nodal points), and `gwIsoFHG_F f ζ = f(χ⁻¹(e^{-2πζ}))`
is its reading on `ℂ`.  The neck at `-e₂` is read in the same coordinate `ζ`: the polar
coordinates `(s', t')` of `σ = χ ∘ R` at `-e₂` are `(-s, -t)` and `∂_{s'} = -∂_s`, which is the sign
of the second half of the node pair `gwIsoFI_pair`.  So the pair of the memoir is
`(F_f|_{s > 0}, F_f|_{s < 0})` up to the neck cut-offs, and with `λ = L + iϑ`, `L = φ(|a|) + 2`,
`b(x) = β(x - L/2)`:

* `⊕̂_a f`: `ζ ↦ b(Re ζ) F_f(ζ) + (1 - b(Re ζ)) F_f(ζ - λ)` on the glued cylinder, `f` on the
  core; this is the glued map `gwIsoG_u β a f` of `GWMemoir.GwIsoGlueMap` (`gwIsoFHG_Gl_eq`);
* `⊖̂_a f = 0`: `(1 - b(Re ζ)) F_f(ζ) = b(Re ζ) F_f(ζ - λ)` for all `ζ` (`GwIsoFHGAnti`).

**Results.**

* `gwIsoFHG_dom β a k`: the readings `f` with `f(±e₂) = 0`, locally `H^k` off `±e₂`, and
  `⊖̂_a f = 0`.  They vanish near `±e₂` (`gwIsoFHG_F_far`).
* **`gwIsoFHG_glue_mem`**: `⊕̂_a f` is locally `H^k` at every point of `S_a`.
* **`gwIsoFHG_glue_injective`**: `⊕̂_a f = 0` and `⊖̂_a f = 0` give `f = 0` (the matrix of
  `(⊕̂_a, ⊖̂_a)` has determinant `b² + (1 - b)² > 0`).
* `gwIsoFHG_spl`: the inverse, `F(ζ) = m(Re ζ) W(ζ)` with the weight `m` of
  `GWMemoir.GwIsoIsoSec` and the lift `W` of `w : S_a → E`; **`gwIsoFHG_glue_spl`**: `⊕̂_a` of it
  is `w`.
* **`gwIsoFHG_equiv`**: `⊕̂_a` is a linear bijection from `gwIsoFHG_dom β a k` onto the maps
  `S_a → E` which are locally `H^k`, for every `k`; **`gwIsoFHG_reg`**: on level `m`, if `f` lies
  in the domain for `k = 2` and `⊕̂_a f` is locally `H^{2+m}`, then `f` is locally `H^{2+m}`.
* **`gwIsoFHG_act_mem`**, **`gwIsoFHG_glue_act`**: the pull-back along `R` reads
  `f ↦ -(f ∘ R)`; it keeps the domain, and `⊕̂_a(-(f ∘ R)) = -((⊕̂_a f) ∘ R_a)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The reading on `ℂ`, the hat gluing and the hat anti-gluing -/

section Read

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The reading on `ℂ`**: `F_f(ζ) = f(χ⁻¹(e^{-2πζ}))`. -/
def gwIsoFHG_F (f : S2 → E) (ζ : ℂ) : E := f (nodeU_chart.symm (Complex.exp (-2 * Real.pi * ζ)))

/-- `f(y) = F_f(-log χ(y) / 2π)` off `±e₂`. -/
lemma gwIsoFHG_F_log {f : S2 → E} {y : S2} (h2 : y ≠ pt 2) (hn : y ≠ -pt 2) :
    gwIsoFHG_F f (-(Complex.log (nodeU_chart y)) / (2 * Real.pi)) = f y := by
  have hu0 : nodeU_chart y ≠ 0 := fun e => h2 ((nodeSa_chi_eq_zero_iff hn).1 e)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have e : -2 * (Real.pi : ℂ) * (-(Complex.log (nodeU_chart y)) / (2 * Real.pi)) =
      Complex.log (nodeU_chart y) := by
    field_simp
  unfold gwIsoFHG_F
  rw [e, Complex.exp_log hu0, nodeSa_chi_symm_chi hn]

/-- **The hat gluing read on `ℂ`**: `gwIsoG_Gl β a f ζ = b F_f(ζ) + (1 - b) F_f(ζ - λ)`, with
`b = β(Re ζ - 1 - φ(|a|)/2)`. -/
lemma gwIsoFHG_Gl_eq (β : ℝ → ℝ) (a : ℂ) (f : S2 → E) (ζ : ℂ) :
    gwIsoG_Gl β a f ζ = gwIsoIS_b β (glLength a) ζ.re • gwIsoFHG_F f ζ +
      (1 - gwIsoIS_b β (glLength a) ζ.re) • gwIsoFHG_F f (ζ - gwIsoG_lam a) := by
  rw [gwIsoG_Gl, gwIsoG_sig_symm_eq (Complex.exp_ne_zero _), ← Complex.exp_neg]
  have e : -(-2 * (Real.pi : ℂ) * (gwIsoG_lam a - ζ)) = -2 * Real.pi * (ζ - gwIsoG_lam a) := by
    ring
  rw [e]
  rfl

variable (β : ℝ → ℝ) (a : ℂ)

/-- **`⊖̂_a f = 0`, read on `ℂ`**: `(1 - b(Re ζ)) F_f(ζ) = b(Re ζ) F_f(ζ - λ)` for every `ζ`. -/
def GwIsoFHGAnti (f : S2 → E) : Prop :=
  ∀ ζ : ℂ, (1 - gwIsoIS_b β (glLength a) ζ.re) • gwIsoFHG_F f ζ =
    gwIsoIS_b β (glLength a) ζ.re • gwIsoFHG_F f (ζ - gwIsoG_lam a)

/-- **The readings on `∂_s` of the forms in the kernel of `⊖̂_a`**, of class `H^k_loc` off the
nodal points and `0` at them. -/
def gwIsoFHG_dom (k : ℕ) : Submodule ℝ (S2 → E) where
  carrier := {f | f (pt 2) = 0 ∧ f (-pt 2) = 0 ∧
    (∀ y, y ≠ pt 2 → y ≠ -pt 2 → SobInvHloc k f y) ∧ GwIsoFHGAnti β a f}
  zero_mem' := ⟨rfl, rfl, fun _ _ _ => sobInvAt_const sobInv_LE2 (0 : E) _, fun _ => by
    simp [gwIsoFHG_F]⟩
  add_mem' := by
    rintro f g ⟨h1, h2, h3, h4⟩ ⟨h1', h2', h3', h4'⟩
    refine ⟨by simp [h1, h1'], by simp [h2, h2'], fun y hy hn => (h3 y hy hn).add (h3' y hy hn),
      fun ζ => ?_⟩
    have e1 := h4 ζ
    have e2 := h4' ζ
    simp only [gwIsoFHG_F, Pi.add_apply, smul_add] at e1 e2 ⊢
    rw [e1, e2]
  smul_mem' := by
    rintro c f ⟨h1, h2, h3, h4⟩
    refine ⟨by simp [h1], by simp [h2], fun y hy hn => (h3 y hy hn).smul (h := fun _ => c)
      (Eventually.of_forall fun _ => contDiffAt_const), fun ζ => ?_⟩
    have e1 := h4 ζ
    simp only [gwIsoFHG_F, Pi.smul_apply, smul_comm _ c] at e1 ⊢
    rw [e1]

variable {β a}

lemma gwIsoFHG_mem_dom {k : ℕ} {f : S2 → E} : f ∈ gwIsoFHG_dom β a k ↔
    f (pt 2) = 0 ∧ f (-pt 2) = 0 ∧ (∀ y, y ≠ pt 2 → y ≠ -pt 2 → SobInvHloc k f y) ∧
      GwIsoFHGAnti β a f := Iff.rfl

end Read

/-! ## 2. `⊕̂_a f` is locally `H^k` on `S_a` -/

section Reg

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {k : ℕ} {f : S2 → E} (hf : ∀ y, y ≠ pt 2 → y ≠ -pt 2 → SobInvHloc k f y)

include hf in
/-- `f ∘ χ⁻¹` is locally `H^k` off `0`. -/
lemma gwIsoFHG_chi {w : ℂ} (hw : w ≠ 0) :
    SobInvAt sobInv_Lℂ k (fun w => f (nodeU_chart.symm w)) w := by
  have := (sobInvHloc_iff_hol (-1) (by norm_num) (nodeSa_chi_symm_mem w) f).1
    (hf _ (sobInv_chi_symm_ne_pt2 hw) (nodeSa_chi_symm_ne w))
  rwa [nodeSa_chi_chi_symm] at this

include hf in
/-- `f ∘ σ⁻¹` is locally `H^k` off `0`. -/
lemma gwIsoFHG_sig {w : ℂ} (hw : w ≠ 0) :
    SobInvAt sobInv_Lℂ k (fun w => f (sig.symm w)) w := by
  have hne2 : sig.symm w ≠ pt 2 := (mem_sig_source_iff _).1 (sobInv_sig_symm_mem w)
  have hneg : sig.symm w ≠ -pt 2 := by
    intro h
    apply hw
    rw [← sobInv_sig_sig_symm w, h, nodeSa_sig_neg_pt2]
  have := (sobInvHloc_iff_hol 1 (by norm_num) (sobInv_sig_symm_mem w) f).1 (hf _ hne2 hneg)
  rwa [sobInv_sig_sig_symm] at this

variable {β : ℝ → ℝ} {a : ℂ}

include hf in
/-- **The reading `gwIsoG_Gl` of `⊕̂_a f` on `ℂ` is locally `H^k` everywhere.** -/
theorem gwIsoFHG_sobInvAt_Gl (hβ : IsCutoff β) (ζ₀ : ℂ) :
    SobInvAt sobInv_Lℂ k (gwIsoG_Gl β a f) ζ₀ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hr : ContDiff ℝ ∞ fun ζ : ℂ => ζ.re - 1 - glLength a / 2 :=
    (Complex.reCLM.contDiff.sub contDiff_const).sub contDiff_const
  have hb : ContDiff ℝ ∞ fun ζ : ℂ => β (ζ.re - 1 - glLength a / 2) := hβ.smooth.comp hr
  have h1 : SobInvAt sobInv_Lℂ k
      (fun ζ => f (nodeU_chart.symm (Complex.exp (-2 * Real.pi * ζ)))) ζ₀ := by
    have := gwIsoG_sobInvAt_exp (f := fun w => f (nodeU_chart.symm w)) (c := -2 * Real.pi)
      (d := 0) (ζ₀ := ζ₀) (mul_ne_zero (by norm_num) hpi)
      (gwIsoFHG_chi hf (Complex.exp_ne_zero _))
    simpa using this
  have h2 : SobInvAt sobInv_Lℂ k
      (fun ζ => f (sig.symm (Complex.exp (-2 * Real.pi * (gwIsoG_lam a - ζ))))) ζ₀ := by
    have := gwIsoG_sobInvAt_exp (f := fun w => f (sig.symm w)) (c := 2 * Real.pi)
      (d := -2 * Real.pi * gwIsoG_lam a) (ζ₀ := ζ₀) (mul_ne_zero two_ne_zero hpi)
      (gwIsoFHG_sig hf (Complex.exp_ne_zero _))
    refine this.congr (Eventually.of_forall fun ζ => ?_)
    simp only
    congr 3
    ring
  exact (h1.smul (h := fun ζ => β (ζ.re - 1 - glLength a / 2))
    (Eventually.of_forall fun _ => hb.contDiffAt)).add
    (h2.smul (h := fun ζ => 1 - β (ζ.re - 1 - glLength a / 2))
      (Eventually.of_forall fun _ => (contDiff_const.sub hb).contDiffAt))

variable (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

include hf in
/-- **The lift of `⊕̂_a f` to `ℂ` is locally `H^k` everywhere.** -/
theorem gwIsoFHG_sobInvAt_lift (hβ : IsCutoff β) (ζ₀ : ℂ) :
    SobInvAt sobInv_Lℂ k (gwIsoG_lift β ha0 ha f) ζ₀ := by
  obtain ⟨n, hn⟩ := gwIsoG_lift_eventually (η := f) hβ ha0 ha ζ₀
  have h := (gwIsoFHG_sobInvAt_Gl hf (a := a) hβ (ζ₀ - n * gwIsoG_lam a)).comp
    (L₁ := sobInv_Lℂ) (ψ := fun ζ => ζ - n * gwIsoG_lam a)
    (φ := fun ζ => ζ + n * gwIsoG_lam a) rfl (Eventually.of_forall fun ζ =>
      ⟨(contDiff_id.sub contDiff_const).contDiffAt, by simp, differentiableAt_id.add_const _⟩)
  exact h.congr hn.symm

include hf in
/-- **`⊕̂_a f` is locally `H^k` at every point of `S_a`**, read in the charts of `S_a`. -/
theorem gwIsoFHG_sobInvHloc (hβ : IsCutoff β) (x : (gwIsoT_surf ha0 ha).S) :
    SobInvHloc k (fun x : (gwIsoT_surf ha0 ha).S => gwIsoG_u β a f x) x :=
  (gwIsoFHG_sobInvAt_lift hf ha0 ha hβ
    (gwIsoT_E.symm (extChartAt 𝓘(ℝ, E2) x x))).comp (L₁ := sobInv_LE2)
    (ψ := fun w => gwIsoT_E.symm w) (φ := fun ζ => gwIsoT_E ζ) rfl
    (Eventually.of_forall fun w =>
      ⟨gwIsoT_E.symm.toContinuousLinearEquiv.contDiff.contDiffAt, by simp,
        (gwIsoT_E.toContinuousLinearEquiv : ℂ →L[ℝ] E2).differentiableAt⟩)

end Reg

/-! ## 3. The linear map `⊕̂_a` and its injectivity on `ker ⊖̂_a` -/

section Inj

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (k : ℕ)

local notation "Sa" => NodalSurface.S (gwIsoT_surf ha0 ha)

include hβ in
lemma gwIsoFHG_glue_mem {f : S2 → E} (hf : f ∈ gwIsoFHG_dom β a k) :
    (fun x : Sa => gwIsoG_u β a f x) ∈ gwIsoFHS_H Sa E k :=
  fun x => gwIsoFHG_sobInvHloc hf.2.2.1 ha0 ha hβ x

/-- **The hat gluing `⊕̂_a`** on the readings of the forms in `ker ⊖̂_a`, into the maps `S_a → E`
which are locally `H^k`. -/
def gwIsoFHG_glue : gwIsoFHG_dom (E := E) β a k →ₗ[ℝ] gwIsoFHS_H Sa E k where
  toFun f := ⟨fun x => gwIsoG_u β a f.1 x, gwIsoFHG_glue_mem hβ ha0 ha k f.2⟩
  map_add' f g := Subtype.ext (gwIsoIC_u_add f.1 g.1)
  map_smul' c f := Subtype.ext (gwIsoIC_u_smul c f.1)

lemma gwIsoFHG_glue_apply (f : gwIsoFHG_dom (E := E) β a k) (x : Sa) :
    (gwIsoFHG_glue hβ ha0 ha k f : Sa → E) x = gwIsoG_u β a f.1 x := rfl

variable {k}

/-- The `2 × 2` system of `(⊕̂_a, ⊖̂_a)`: `b X + (1 - b) Y = 0` and `(1 - b) X = b Y` give
`X = Y = 0`. -/
lemma gwIsoFHG_system {b : ℝ} {X Y : E} (hG : b • X + (1 - b) • Y = 0)
    (hA : (1 - b) • X = b • Y) : X = 0 ∧ Y = 0 := by
  have hn : (b ^ 2 + (1 - b) ^ 2) ≠ 0 := by nlinarith [sq_nonneg (b - 1 / 2)]
  have eX : (b ^ 2 + (1 - b) ^ 2) • X =
      b • (b • X + (1 - b) • Y) + (1 - b) • ((1 - b) • X - b • Y) := by
    simp only [smul_add, smul_sub, smul_smul]; module
  have eY : (b ^ 2 + (1 - b) ^ 2) • Y =
      (1 - b) • (b • X + (1 - b) • Y) - b • ((1 - b) • X - b • Y) := by
    simp only [smul_add, smul_sub, smul_smul]; module
  rw [hG, hA, sub_self, smul_zero, smul_zero, add_zero] at eX
  rw [hG, hA, sub_self, smul_zero, smul_zero, sub_zero] at eY
  exact ⟨(smul_eq_zero.1 eX).resolve_left hn, (smul_eq_zero.1 eY).resolve_left hn⟩

include hβ ha0 ha in
/-- **A reading in `ker ⊖̂_a` vanishes near the nodal points**: `F_f(ζ) = 0` for
`Re ζ ≥ φ(|a|)/2 + 2` and for `Re ζ ≤ -φ(|a|)/2 - 2`. -/
lemma gwIsoFHG_F_far {f : S2 → E} (hA : GwIsoFHGAnti β a f) {ζ : ℂ}
    (h : glLength a / 2 + 2 ≤ ζ.re ∨ ζ.re ≤ -(glLength a / 2) - 2) : gwIsoFHG_F f ζ = 0 := by
  have hR := four_lt_glLength ha0 ha
  have hlam := gwIsoG_lam_re ha0 ha
  rcases h with h | h
  · have e := hA ζ
    rw [gwIsoIS_b_zero hβ _ h, sub_zero, one_smul, zero_smul] at e
    exact e
  · have e := hA (ζ + gwIsoG_lam a)
    rw [add_sub_cancel_right, Complex.add_re, hlam,
      gwIsoIS_b_one hβ _ (by linarith), sub_self, zero_smul, one_smul] at e
    exact e.symm

include hβ ha0 ha in
/-- **`⊕̂_a f = 0` and `⊖̂_a f = 0` give `F_f = 0`.** -/
theorem gwIsoFHG_F_eq_zero {f : S2 → E} (hA : GwIsoFHGAnti β a f)
    (hu : ∀ x : gwIsoT_Sa a, gwIsoG_u β a f x = 0) (ζ : ℂ) : gwIsoFHG_F f ζ = 0 := by
  have hR := four_lt_glLength ha0 ha
  have hL : (gwIsoT_P a).L = glLength a + 2 := gwIsoT_P_L ha0 ha
  have hlam := gwIsoG_lam_re ha0 ha
  have key : ∀ ζ : ℂ, -1 < ζ.re → ζ.re < (gwIsoT_P a).L →
      gwIsoFHG_F f ζ = 0 ∧ gwIsoFHG_F f (ζ - gwIsoG_lam a) = 0 := fun ζ h1 h2 => by
    have hG : gwIsoG_Gl β a f ζ = 0 := by
      rw [← gwIsoG_lift_eq hβ ha0 ha h1 h2]
      exact hu _
    rw [gwIsoFHG_Gl_eq] at hG
    exact gwIsoFHG_system hG (hA ζ)
  rcases lt_or_ge ζ.re (gwIsoT_P a).L with h2 | h2
  · rcases lt_or_ge (-1) ζ.re with h1 | h1
    · exact (key ζ h1 h2).1
    · have hre : (ζ + gwIsoG_lam a).re = ζ.re + (glLength a + 2) := by
        rw [Complex.add_re, hlam]
      rcases lt_or_ge (-1) (ζ + gwIsoG_lam a).re with h3 | h3
      · have := (key (ζ + gwIsoG_lam a) h3 (by rw [hre, hL]; linarith)).2
        rwa [add_sub_cancel_right] at this
      · exact gwIsoFHG_F_far hβ ha0 ha hA (Or.inr (by rw [hre] at h3; linarith))
  · exact gwIsoFHG_F_far hβ ha0 ha hA (Or.inl (by rw [hL] at h2; linarith))

include hβ ha0 ha in
lemma gwIsoFHG_eq_zero {f : S2 → E} (hf : f ∈ gwIsoFHG_dom β a k)
    (hu : ∀ x : gwIsoT_Sa a, gwIsoG_u β a f x = 0) : f = 0 := by
  funext y
  by_cases h2 : y = pt 2
  · subst h2; exact hf.1
  by_cases hn : y = -pt 2
  · subst hn; exact hf.2.1
  rw [← gwIsoFHG_F_log (f := f) h2 hn]
  exact gwIsoFHG_F_eq_zero hβ ha0 ha hf.2.2.2 hu _

/-- **`⊕̂_a` is injective on `ker ⊖̂_a`.** -/
theorem gwIsoFHG_glue_injective : Injective (gwIsoFHG_glue (E := E) hβ ha0 ha k) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext ?_
  exact gwIsoFHG_eq_zero hβ ha0 ha f.2 fun x => congrFun (congrArg Subtype.val hf) x

end Inj

/-! ## 4. The inverse: the reading spliced from a map on the torus -/

section Spl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (β : ℝ → ℝ)

/-- `F(ζ) = m(Re ζ) W(ζ)`, with the weight `m` of `GWMemoir.GwIsoIsoSec` and the lift `W`. -/
def gwIsoFHG_hat (w : (gwIsoT_surf ha0 ha).S → E) (ζ : ℂ) : E :=
  gwIsoIS_m β (glLength a) ζ.re • gwIsoIS_W ha0 ha w ζ

open Classical in
/-- **The reading spliced from `w : S_a → E`**: `0` at `±e₂`, and `F(-log χ(y)/2π)` otherwise. -/
def gwIsoFHG_spl (w : (gwIsoT_surf ha0 ha).S → E) (y : S2) : E :=
  if y = pt 2 ∨ y = -pt 2 then 0
  else gwIsoFHG_hat ha0 ha β w (-(Complex.log (nodeU_chart y)) / (2 * Real.pi))

variable {ha0 ha β} {w : (gwIsoT_surf ha0 ha).S → E}

local notation "W" => gwIsoIS_W ha0 ha w
local notation "hh" => gwIsoFHG_hat ha0 ha β w
local notation "ff" => gwIsoFHG_spl ha0 ha β w

lemma gwIsoFHG_hat_add_I (ζ : ℂ) (n : ℤ) : hh (ζ + n * Complex.I) = hh ζ := by
  have hre : (ζ + n * Complex.I).re = ζ.re := by simp
  simp only [gwIsoFHG_hat, hre, gwIsoIS_W_add w ζ _ (gwIsoIS_pi_intI n)]

lemma gwIsoFHG_hat_log (ζ : ℂ) :
    hh (-(Complex.log (Complex.exp (-2 * Real.pi * ζ))) / (2 * Real.pi)) = hh ζ := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (Complex.exp_log (Complex.exp_ne_zero (-2 * Real.pi * ζ)))
  have e : -(Complex.log (Complex.exp (-2 * Real.pi * ζ))) / (2 * Real.pi) =
      ζ + ((-n : ℤ) : ℂ) * Complex.I := by
    rw [hn]; push_cast; field_simp; ring
  rw [e, gwIsoFHG_hat_add_I]

lemma gwIsoFHG_spl_pt2 : ff (pt 2) = 0 := if_pos (Or.inl rfl)

lemma gwIsoFHG_spl_neg : ff (-pt 2) = 0 := if_pos (Or.inr rfl)

/-- **The reading of the spliced `f` on `ℂ` is `F`.** -/
lemma gwIsoFHG_F_spl (ζ : ℂ) : gwIsoFHG_F ff ζ = hh ζ := by
  have hu := Complex.exp_ne_zero (-2 * Real.pi * ζ)
  unfold gwIsoFHG_F gwIsoFHG_spl
  rw [if_neg (not_or.2 ⟨sobInv_chi_symm_ne_pt2 hu, nodeSa_chi_symm_ne _⟩), nodeSa_chi_chi_symm,
    gwIsoFHG_hat_log]

variable (hβ : IsCutoff β)

include hβ in
/-- `(1 - b(x)) m(x) = b(x) m(x - L)` for every `x`. -/
lemma gwIsoFHG_m_anti {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    (1 - gwIsoIS_b β R x) * gwIsoIS_m β R x = gwIsoIS_b β R x * gwIsoIS_m β R (x - (R + 2)) := by
  by_cases h1 : -(R / 2) ≤ x
  · by_cases h2 : x ≤ 3 * R / 2 + 2
    · exact gwIsoIS_m_anti hβ R h1 h2
    · push Not at h2
      rw [gwIsoIS_b_zero hβ R (by linarith), gwIsoIS_m_hi hβ R hR (by linarith)]
      ring
  · push Not at h1
    rw [gwIsoIS_b_one hβ R (by linarith), gwIsoIS_m_lo hβ R hR (x := x - (R + 2)) (by linarith)]
    ring

include hβ in
/-- **`⊖̂_a` of the spliced reading vanishes.** -/
theorem gwIsoFHG_spl_anti : GwIsoFHGAnti β a ff := by
  intro ζ
  have hR := four_lt_glLength ha0 ha
  rw [gwIsoFHG_F_spl, gwIsoFHG_F_spl, gwIsoFHG_hat, gwIsoFHG_hat, Complex.sub_re,
    gwIsoG_lam_re ha0 ha, gwIsoIS_W_sub_lam, smul_smul, smul_smul,
    gwIsoFHG_m_anti hβ (by linarith) ζ.re]

include hβ in
/-- **The reading of `⊕̂_a` of the spliced `f` is `W`** on `-R/2 ≤ Re ζ ≤ 3R/2 + 2`. -/
theorem gwIsoFHG_Gl_spl {ζ : ℂ} (h1 : -(glLength a / 2) ≤ ζ.re)
    (h2 : ζ.re ≤ 3 * glLength a / 2 + 2) : gwIsoG_Gl β a ff ζ = W ζ := by
  rw [gwIsoFHG_Gl_eq, gwIsoFHG_F_spl, gwIsoFHG_F_spl, gwIsoFHG_hat, gwIsoFHG_hat, Complex.sub_re,
    gwIsoG_lam_re ha0 ha, gwIsoIS_W_sub_lam, smul_smul, smul_smul, ← add_smul,
    gwIsoIS_m_glue hβ _ h1 h2, one_smul]

include hβ in
/-- **`⊕̂_a` of the spliced reading is `w`.** -/
theorem gwIsoFHG_glue_spl (x : (gwIsoT_surf ha0 ha).S) : gwIsoG_u β a ff x = w x := by
  set L := (gwIsoT_P a).L
  have hL : L = glLength a + 2 := gwIsoT_P_L ha0 ha
  have hL0 : 0 < L := gwIsoT_L_pos _
  have hR := four_lt_glLength ha0 ha
  set ζ₁ := gwIsoT_lift (gwIsoT_P a) (gwIsoT_e ha0 ha x)
  set n : ℤ := ⌊ζ₁.re / L⌋
  set ζ := ζ₁ - n * gwIsoG_lam a
  have hre : ζ.re = ζ₁.re - n * L := by
    simp only [ζ, Complex.sub_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      zero_mul, sub_zero]
    rfl
  have hn1 : (n : ℝ) ≤ ζ₁.re / L := Int.floor_le _
  have hn2 : ζ₁.re / L < n + 1 := Int.lt_floor_add_one _
  have h0 : 0 ≤ ζ.re := by
    rw [hre]; have := (le_div_iff₀ hL0).1 hn1; linarith
  have hlt : ζ.re < L := by
    rw [hre]; have := (div_lt_iff₀ hL0).1 hn2; linarith
  have hx : (gwIsoT_e ha0 ha).symm (gwIsoT_pi (gwIsoT_P a) ζ) = x := by
    rw [gwIsoG_pi_sub_zsmul, gwIsoT_pi_lift]
    exact (gwIsoT_e ha0 ha).symm_apply_apply x
  have e1 := gwIsoG_lift_eq (η := ff) hβ ha0 ha (ζ := ζ) (by linarith) hlt
  rw [gwIsoFHG_Gl_spl hβ (by linarith) (by linarith)] at e1
  simp only [gwIsoG_lift, gwIsoIS_W, hx] at e1
  exact e1

variable {k : ℕ}

include hβ in
/-- `F = m W` is locally `H^k` at every point of `ℂ`. -/
theorem gwIsoFHG_sobInvAt_hat (hw : ∀ x, SobInvHloc k w x) (ζ : ℂ) :
    SobInvAt sobInv_Lℂ k hh ζ :=
  (gwIsoMixL_sobInvAt_W hw ζ).smul (h := fun ζ => gwIsoIS_m β (glLength a) ζ.re)
    (Eventually.of_forall fun _ =>
      ((gwIsoIS_contDiff_m hβ _).comp Complex.reCLM.contDiff).contDiffAt)

include hβ in
/-- **The spliced reading is locally `H^k` off `±e₂`.** -/
theorem gwIsoFHG_spl_hloc (hw : ∀ x, SobInvHloc k w x) {y : S2} (h2 : y ≠ pt 2)
    (hn : y ≠ -pt 2) : SobInvHloc k ff y := by
  rw [sobInvHloc_iff_hol (-1) (by norm_num) ((nodeSa_mem_chi_source_iff y).2 hn)]
  set u₀ := nodeU_chart y
  have hu0 : u₀ ≠ 0 := fun e => h2 ((nodeSa_chi_eq_zero_iff hn).1 e)
  set ζ₀ : ℂ := -(Complex.log u₀) / (2 * Real.pi)
  set p₀ : ℝ × ℝ := (ζ₀.re, ζ₀.im)
  have hLp : ∀ p : ℝ × ℝ, sobInv_Lℂ p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := fun p => by
    rw [sobInv_Lℂ, Complex.equivRealProdCLM_symm_apply]
  have hexp : expPolar p₀ = u₀ := by
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [expPolar, show ((p₀.1 : ℂ) + (p₀.2 : ℂ) * Complex.I) = ζ₀ from Complex.re_add_im ζ₀]
    rw [show -2 * (Real.pi : ℂ) * ζ₀ = Complex.log u₀ by simp only [ζ₀]; field_simp,
      Complex.exp_log hu0]
  have hc : SobInvAt saGL k ((ff ∘ nodeU_chart.symm) ∘ expPolar) p₀ := by
    have := (gwIsoFHG_sobInvAt_hat hβ hw (sobInv_Lℂ p₀)).comp (L₁ := saGL)
      (ψ := fun p => sobInv_Lℂ p) (φ := fun ζ => sobInv_Lℂ.symm ζ) (w := p₀) rfl
      (Eventually.of_forall fun p => ⟨sobInv_Lℂ.contDiff.contDiffAt, by simp,
        (sobInv_Lℂ.symm : ℂ →L[ℝ] ℝ × ℝ).differentiableAt⟩)
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [comp_apply, hLp]
    exact (gwIsoFHG_F_spl _).symm
  have := saG_sobInvAt_expPolar hc
  rw [hexp] at this
  exact this

include hβ in
/-- **The spliced reading lies in the domain of `⊕̂_a`.** -/
theorem gwIsoFHG_spl_mem (hw : ∀ x, SobInvHloc k w x) : ff ∈ gwIsoFHG_dom β a k :=
  ⟨gwIsoFHG_spl_pt2, gwIsoFHG_spl_neg, fun _ h2 hn => gwIsoFHG_spl_hloc hβ hw h2 hn,
    gwIsoFHG_spl_anti hβ⟩

end Spl

/-! ## 5. The hat gluing isomorphism -/

section Equiv

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (k : ℕ)

local notation "Sa" => NodalSurface.S (gwIsoT_surf ha0 ha)

theorem gwIsoFHG_glue_surjective : Surjective (gwIsoFHG_glue (E := E) hβ ha0 ha k) := by
  rintro ⟨w, hw⟩
  exact ⟨⟨_, gwIsoFHG_spl_mem hβ hw⟩, Subtype.ext (funext fun x => gwIsoFHG_glue_spl hβ x)⟩

/-- **The hat gluing isomorphism at the self-node** (§2.4, Theorem 2.50, read on the forms):
for `0 < |a| < 1/2`, `f ↦ ⊕̂_a f` is a linear bijection from the readings on `∂_s` of the
`(0,1)`-forms in `ker ⊖̂_a`, locally `H^k` off the nodal points and `0` at them, onto the maps
`S_a → E` which are locally `H^k` at every point of the torus. -/
def gwIsoFHG_equiv : gwIsoFHG_dom (E := E) β a k ≃ₗ[ℝ] gwIsoFHS_H Sa E k :=
  LinearEquiv.ofBijective (gwIsoFHG_glue hβ ha0 ha k)
    ⟨gwIsoFHG_glue_injective hβ ha0 ha, gwIsoFHG_glue_surjective hβ ha0 ha k⟩

theorem gwIsoFHG_equiv_apply (f : gwIsoFHG_dom (E := E) β a k) (x : Sa) :
    (gwIsoFHG_equiv (E := E) hβ ha0 ha k f : Sa → E) x = gwIsoG_u β a f.1 x := rfl

theorem gwIsoFHG_equiv_symm_apply (w : gwIsoFHS_H Sa E k) :
    ((gwIsoFHG_equiv (E := E) hβ ha0 ha k).symm w : S2 → E) = gwIsoFHG_spl ha0 ha β w.1 := by
  have h : gwIsoFHG_equiv (E := E) hβ ha0 ha k ⟨_, gwIsoFHG_spl_mem hβ w.2⟩ = w :=
    Subtype.ext (funext fun x => gwIsoFHG_glue_spl hβ x)
  conv_lhs => rw [← h]
  rw [LinearEquiv.symm_apply_apply]

variable {k}

include hβ ha0 ha in
/-- **The level-wise regularity** (level `m` with `k = 2 + m`): a reading in the domain for `H²`
whose hat gluing is locally `H^k` on `S_a` is locally `H^k` off the nodal points. -/
theorem gwIsoFHG_reg {f : S2 → E} (hf : f ∈ gwIsoFHG_dom β a 2)
    (hk : ∀ x : Sa, SobInvHloc k (fun x : Sa => gwIsoG_u β a f x) x) : f ∈ gwIsoFHG_dom β a k := by
  set w : Sa → E := fun x => gwIsoG_u β a f x
  have h2 : ∀ x, SobInvHloc 2 w x := fun x => gwIsoFHG_sobInvHloc hf.2.2.1 ha0 ha hβ x
  have he : gwIsoFHG_spl ha0 ha β w = f := by
    have := gwIsoFHG_glue_injective (E := E) hβ ha0 ha (k := 2)
      (a₁ := ⟨_, gwIsoFHG_spl_mem hβ h2⟩) (a₂ := ⟨f, hf⟩)
      (Subtype.ext (funext fun x => gwIsoFHG_glue_spl hβ x))
    exact congrArg Subtype.val this
  rw [← he]
  exact gwIsoFHG_spl_mem hβ hk

end Equiv

/-! ## 6. The action of `ℤ/2` -/

section Act

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

/-- **The pull-back along `R` on the readings on `∂_s`**: `f ↦ -(f ∘ R)` (`R` reverses `∂_s`). -/
def gwIsoFHG_act (f : S2 → E) : S2 → E := fun y => -(f (gwIso_R y))

lemma gwIsoFHG_R_ne_pt2 {y : S2} (hn : y ≠ -pt 2) : gwIso_R y ≠ pt 2 := fun h =>
  hn (by rw [← gwIso_R_R y, h, gwIso_R_pt2])

lemma gwIsoFHG_R_ne_neg {y : S2} (h2 : y ≠ pt 2) : gwIso_R y ≠ -pt 2 := fun h =>
  h2 ((gwIsoT_R_eq_neg_iff y).1 h)

/-- `f ∘ R` is locally `H^k` at `y ≠ ±e₂` when `f` is at `R(y)`. -/
lemma gwIsoFHG_hloc_R {k : ℕ} {f : S2 → E} {y : S2} (hn : y ≠ -pt 2)
    (hf : SobInvHloc k f (gwIso_R y)) : SobInvHloc k (fun y => f (gwIso_R y)) y := by
  rw [sobInvHloc_iff_hol (-1) (by norm_num) ((nodeSa_mem_chi_source_iff y).2 hn)]
  have hs : gwIso_R y ∈ sig.source := (mem_sig_source_iff _).2 (gwIsoFHG_R_ne_pt2 hn)
  have h := (sobInvHloc_iff_hol 1 (by norm_num) hs f).1 hf
  have e1 : sig (gwIso_R y) = nodeU_chart y := gwIsoT_sig_R hn
  change SobInvAt sobInv_Lℂ k (fun z => f (gwIso_R (nodeU_chart.symm z))) (nodeU_chart y)
  simp only [gwIsoG_R_chi_symm]
  rw [← e1]
  exact h

/-- The reading on `ℂ` of `-(f ∘ R)` is `-F_f(-ζ)`. -/
lemma gwIsoFHG_F_act (f : S2 → E) (ζ : ℂ) :
    gwIsoFHG_F (gwIsoFHG_act f) ζ = -(gwIsoFHG_F f (-ζ)) := by
  unfold gwIsoFHG_F gwIsoFHG_act
  rw [gwIsoG_R_chi_symm, gwIsoG_sig_symm_eq (Complex.exp_ne_zero _), ← Complex.exp_neg]
  congr 4
  ring

include hβ ha0 ha in
/-- `⊖̂_a f = 0` is kept by `f ↦ -(f ∘ R)`. -/
lemma gwIsoFHG_anti_act {f : S2 → E} (hA : GwIsoFHGAnti β a f) :
    GwIsoFHGAnti β a (gwIsoFHG_act f) := by
  intro ζ
  have hlam := gwIsoG_lam_re ha0 ha
  have e := hA (gwIsoG_lam a - ζ)
  have hb : gwIsoIS_b β (glLength a) (gwIsoG_lam a - ζ).re = 1 - gwIsoIS_b β (glLength a) ζ.re := by
    rw [Complex.sub_re, hlam]
    simp only [gwIsoIS_b]
    have := hβ.symm (ζ.re - 1 - glLength a / 2)
    rw [show glLength a + 2 - ζ.re - 1 - glLength a / 2 = -(ζ.re - 1 - glLength a / 2) by ring]
    linarith
  rw [hb, sub_sub_cancel, sub_sub_cancel_left] at e
  rw [gwIsoFHG_F_act, gwIsoFHG_F_act, neg_sub, smul_neg, smul_neg, e]

variable {k : ℕ}

include hβ ha0 ha in
/-- **`f ↦ -(f ∘ R)` keeps the domain of `⊕̂_a`.** -/
theorem gwIsoFHG_act_mem {f : S2 → E} (hf : f ∈ gwIsoFHG_dom β a k) :
    gwIsoFHG_act f ∈ gwIsoFHG_dom β a k := by
  refine ⟨?_, ?_, fun y h2 hn => ?_, gwIsoFHG_anti_act hβ ha0 ha hf.2.2.2⟩
  · simp only [gwIsoFHG_act, gwIso_R_pt2, hf.2.1, neg_zero]
  · simp only [gwIsoFHG_act, gwIso_R_neg_pt2, hf.1, neg_zero]
  · have h := gwIsoFHG_hloc_R hn (hf.2.2.1 _ (gwIsoFHG_R_ne_pt2 hn) (gwIsoFHG_R_ne_neg h2))
    exact gwIsoFHS_hloc_clm h (-ContinuousLinearMap.id ℝ E)

include hβ in
/-- **`⊕̂_a(-(f ∘ R)) = -((⊕̂_a f) ∘ R_a)`** (Definition 3.11 for `g = R`). -/
theorem gwIsoFHG_glue_act (f : S2 → E) (x : gwIsoT_Sa a) :
    gwIsoG_u β a (gwIsoFHG_act f) x = -(gwIsoG_u β a f (gwIsoT_Rsa a x)) := by
  have e : gwIsoFHG_act f = (-1 : ℝ) • fun y => f (gwIso_R y) := by
    funext y; simp [gwIsoFHG_act]
  rw [e, gwIsoIC_u_smul, Pi.smul_apply, gwIsoG_u_R hβ, neg_one_smul]

end Act

end GWMemoir
