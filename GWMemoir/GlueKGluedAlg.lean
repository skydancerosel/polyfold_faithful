import GWMemoir.GlueKGluedT

/-!
# `K_a` through the glued and the anti-glued parts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, proof of Proposition 5.5
(pp. 152–160).

On the node pair, `K_a h` has the two components `A(β_a) β_a' r⁺ + B(β_a) β_a' τr⁻ + C(β_a) β_a' c'`
with `A + B + C = 0` (`glKP`, `glKN`).  With `b = β_a`, the gluing
`g = b r⁺ + (1 - b) τr⁻ - c'` and the anti-gluing `w = (b - 1) r⁺ + b τr⁻ + (1 - 2b) c'`
determine `r⁺ - c'` and `τr⁻ - c'` (the determinant is `b² + (1 - b)² > 0`), so
`A r⁺ + B τr⁻ + C c' = P₁(b) g + P₂(b) w` (`glKG_alg`).

Centred at `R/2` (`β_a(s + R/2) = β(s)`), and with `g` read through the function
`v = ψ_d · (glCutZ · g)(· + R/2)` of Proposition 4.16 (`ψ_d = e^{-d h}`, and `glCutZ = 1` near
`R/2`):

`(K_a h)(· + R/2) = μ (v - c' ψ_d) + χ₂ w(· + R/2) + c' χ₃`, with compactly supported
`μ = β' P₁(β) e^{d h}`, `χ₂ = β' P₂(β)`, `χ₃ = β' P₂(β)(1 - 2β)` (`glKG_decomp`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.NeckNeg

noncomputable section

namespace GWMemoir

open Neck (βa IsCutoff shH reflH mulHL trH kq dβa glCutZ mult_glCutZ glCutZ_one)

/-! ## 1. The coefficient functions -/

section Coeff

variable {β : ℝ → ℝ}

/-- `P₁ = (b A + (1 - b) B) / (b² + (1 - b)²)`. -/
def glKG_P1 (A B : ℝ → ℝ) (b : ℝ) : ℝ := (b * A b + (1 - b) * B b) / (b ^ 2 + (1 - b) ^ 2)

/-- `P₂ = ((b - 1) A + b B) / (b² + (1 - b)²)`. -/
def glKG_P2 (A B : ℝ → ℝ) (b : ℝ) : ℝ := ((b - 1) * A b + b * B b) / (b ^ 2 + (1 - b) ^ 2)

lemma contDiff_glKG_P1 {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (glKG_P1 A B) :=
  ((contDiff_id.mul hA).add ((contDiff_const.sub contDiff_id).mul hB)).div Neck.contDiff_gam
    fun b => Neck.gam_ne b

lemma contDiff_glKG_P2 {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (glKG_P2 A B) :=
  (((contDiff_id.sub contDiff_const).mul hA).add (contDiff_id.mul hB)).div Neck.contDiff_gam
    fun b => Neck.gam_ne b

/-- **The algebra**: `A p + B n + C c = P₁ (b p + (1 - b) n - c) + P₂ ((b - 1) p + b n + (1 - 2b) c)`
when `A + B + C = 0`. -/
lemma glKG_alg {A B C : ℝ → ℝ} (hABC : ∀ b, A b + B b + C b = 0) (b p n c : ℝ) :
    A b * p + B b * n + C b * c =
      glKG_P1 A B b * (b * p + (1 - b) * n - c) +
        glKG_P2 A B b * ((b - 1) * p + b * n + (1 - 2 * b) * c) := by
  have hγ := Neck.gam_ne b
  have hC : C b = -(A b + B b) := by linarith [hABC b]
  simp only [glKG_P1, glKG_P2, hC]
  field_simp
  ring

/-- `μ = β' P₁(β) e^{d h}`. -/
def glKG_mu (β : ℝ → ℝ) (d : ℝ) (A B : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv β s * glKG_P1 A B (β s) * Real.exp (d * negH β s)

/-- `χ₂ = β' P₂(β)`. -/
def glKG_c2 (β : ℝ → ℝ) (A B : ℝ → ℝ) (s : ℝ) : ℝ := deriv β s * glKG_P2 A B (β s)

/-- `χ₃ = β' P₂(β)(1 - 2β)`. -/
def glKG_c3 (β : ℝ → ℝ) (A B : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv β s * glKG_P2 A B (β s) * (1 - 2 * β s)

variable {A B : ℝ → ℝ} (hβ : IsCutoff β) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
include hβ hA hB

lemma contDiff_glKG_mu (d : ℝ) : ContDiff ℝ ∞ (glKG_mu β d A B) :=
  ((contDiff_deriv_cut hβ).mul ((contDiff_glKG_P1 hA hB).comp hβ.smooth)).mul
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_negH hβ)))

lemma contDiff_glKG_c2 : ContDiff ℝ ∞ (glKG_c2 β A B) :=
  (contDiff_deriv_cut hβ).mul ((contDiff_glKG_P2 hA hB).comp hβ.smooth)

lemma contDiff_glKG_c3 : ContDiff ℝ ∞ (glKG_c3 β A B) :=
  (contDiff_glKG_c2 hβ hA hB).mul (contDiff_const.sub (contDiff_const.mul hβ.smooth))

omit hA hB in
lemma glKG_deriv_zero {s : ℝ} (hs : 2 ≤ |s|) : deriv β s = 0 := GWMemoir.deriv_cut_eq_zero hβ hs

lemma glKG_mu_zero (d : ℝ) {s : ℝ} (hs : 2 ≤ |s|) : glKG_mu β d A B s = 0 := by
  simp [glKG_mu, glKG_deriv_zero hβ hs]

lemma glKG_c2_zero {s : ℝ} (hs : 2 ≤ |s|) : glKG_c2 β A B s = 0 := by
  simp [glKG_c2, glKG_deriv_zero hβ hs]

lemma glKG_c3_zero {s : ℝ} (hs : 2 ≤ |s|) : glKG_c3 β A B s = 0 := by
  simp [glKG_c3, glKG_deriv_zero hβ hs]

lemma mult_glKG_mu (d : ℝ) (m : ℕ) : Mult m (glKG_mu β d A B) :=
  mult_of_vanish (contDiff_glKG_mu hβ hA hB d) (R := 2)
    (fun s hs => glKG_mu_zero hβ hA hB d hs.le) m

lemma hasCompactSupport_glKG_mu (d : ℝ) : HasCompactSupport (glKG_mu β d A B) :=
  HasCompactSupport.intro (isCompact_Icc (a := -2) (b := 2)) fun s hs => by
    refine glKG_mu_zero hβ hA hB d ?_
    simp only [mem_Icc, not_and_or, not_le] at hs
    rcases hs with h | h
    · exact le_trans (by linarith) (neg_le_abs s)
    · exact le_trans h.le (le_abs_self s)

lemma mult_glKG_c2 (m : ℕ) : Mult m (glKG_c2 β A B) :=
  mult_of_vanish (contDiff_glKG_c2 hβ hA hB) (R := 2) (fun s hs => glKG_c2_zero hβ hA hB hs.le) m

lemma isTest_glKG_c3 : IsTest fun x : ℝ × ℝ => glKG_c3 β A B x.1 :=
  isTest_of_s (contDiff_glKG_c3 hβ hA hB) (R := 2) fun s hs => glKG_c3_zero hβ hA hB hs

end Coeff

/-! ## 2. The decomposition, centred at `R/2` -/

section Decomp

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (R : ℝ) (n : ℕ) {d : ℝ} (hd : 0 < d)

/-- `ι : H^{3+n,δ_{n+1}} → H^{2+n,δ_n}`. -/
abbrev glKG_iota :
    H (3 + n) (Neck.δ_nonneg δ h0 hmono (n + 1)) →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  inclH _ _ (by omega) (hmono.monotone (Nat.le_succ n))

/-- `v = ψ_d · ι((glCutZ · w)(· + R/2))`, the function of Proposition 4.16 attached to `w`. -/
def glKG_v (w : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) : H (2 + n + 1) zle :=
  mulHL (negPsi d β) (mult_negPsi hβ hd.le (2 + n + 1))
    (inclH zle (Neck.δ_nonneg δ h0 hmono n) (by omega) (Neck.δ_nonneg δ h0 hmono n)
      (shH (-(R / 2)) 0 (mulHL (glCutZ R) (mult_glCutZ R (3 + n)) w)))

lemma glKG_shT_fst (x : ℝ × ℝ) : (Neck.shT (-(R / 2)) 0 x).1 = x.1 + R / 2 := by
  simp [Neck.shT]

lemma glKG_βa_shift (s : ℝ) : βa β R (s + R / 2) = β s := by
  simp [βa]

lemma glKG_kq_shift (F : ℝ → ℝ) (s : ℝ) : kq β R F (s + R / 2) = F (β s) * deriv β s := by
  have e : βa β R = fun s => β (s - R / 2) := rfl
  simp only [kq, dβa, e]
  rw [deriv_comp_sub_const]
  simp

variable {A B C : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C)
  (hABC : ∀ b, A b + B b + C b = 0)

include hABC in
/-- **`K_a` through the gluing and the anti-gluing, centred at `R/2`** (`R ≥ 12`): for
`X = A(β_a) β_a' r⁺ + B(β_a) β_a' τr⁻ + c C(β_a) β_a'` with `A + B + C = 0`,
`X(· + R/2) = μ (v - c ψ_d) + χ₂ w(· + R/2) + c χ₃`, where `v = glKG_v (β_a r⁺ + (1 - β_a) τr⁻)`
and `w = (β_a - 1) r⁺ + β_a τr⁻`. -/
theorem glKG_decomp (hR : 12 ≤ R) (rP rN : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) (c : ℝ) :
    shH (-(R / 2)) 0 (glKG_iota δ h0 hmono n
        (glMulW δ h0 hmono hβ R n A hA rP + glMulW δ h0 hmono hβ R n B hB rN +
          c • glTestW δ h0 hmono hβ R n C hC)) =
      mulHW (hδ := zle) (glKG_mu β d A B) (mult_glKG_mu hβ hA hB d (2 + n))
          (hasCompactSupport_glKG_mu hβ hA hB d)
          (lowH (2 + n) zle (glKG_v δ h0 hmono hβ R n hd
              (mulHL _ (Neck.m1 hβ R (3 + n)) rP + mulHL _ (Neck.m2 hβ R (3 + n)) rN) -
            c • negPsiH (2 + n + 1) hβ hd)) +
        (mulHL (glKG_c2 β A B) (mult_glKG_c2 hβ hA hB (2 + n))
            (lowH (2 + n) _ (glKECast δ h0 hmono n (shH (-(R / 2)) 0
              (mulHL _ (Neck.m5 hβ R (3 + n)) rP + mulHL _ (Neck.m1 hβ R (3 + n)) rN)))) +
          c • toH (2 + n) (Neck.δ_nonneg δ h0 hmono n) (isTest_glKG_c3 hβ hA hB)) := by
  have hn : 0 ≤ δ n := Neck.δ_nonneg δ h0 hmono n
  have hq := (Neck.measurePreserving_shT (-(R / 2)) 0).quasiMeasurePreserving
  set gW := mulHL _ (Neck.m1 hβ R (3 + n)) rP + mulHL _ (Neck.m2 hβ R (3 + n)) rN
  set aW := mulHL _ (Neck.m5 hβ R (3 + n)) rP + mulHL _ (Neck.m1 hβ R (3 + n)) rN
  set X := glMulW δ h0 hmono hβ R n A hA rP + glMulW δ h0 hmono hβ R n B hB rN +
    c • glTestW δ h0 hmono hβ R n C hC
  set V := glKG_v δ h0 hmono hβ R n hd gW
  set W := mulHL (glCutZ R) (mult_glCutZ R (3 + n)) gW
  -- the values at `y = shT x`
  have fX := hq.ae_eq_comp (val_glMulW_add (δ := δ) (h0 := h0) (hmono := hmono) (hβ := hβ)
    (R := R) (n := n) A B C hA hB hC rP rN c)
  have fG : (valCLM (3 + n) hn gW : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun y => βa β R y.1 * valCLM _ hn rP y + (1 - βa β R y.1) * valCLM _ hn rN y := by
    filter_upwards [Lp.coeFn_add (valCLM _ hn (mulHL _ (Neck.m1 hβ R (3 + n)) rP))
        (valCLM _ hn (mulHL _ (Neck.m2 hβ R (3 + n)) rN)),
      Neck.val_mulHL _ (Neck.m1 hβ R (3 + n)) rP,
      Neck.val_mulHL _ (Neck.m2 hβ R (3 + n)) rN] with y h1 h2 h3
    change (valCLM _ hn (mulHL _ (Neck.m1 hβ R (3 + n)) rP +
      mulHL _ (Neck.m2 hβ R (3 + n)) rN) : ℝ × ℝ → ℝ) y = _
    rw [map_add, h1, Pi.add_apply, h2, h3]
  have fA : (valCLM (3 + n) hn aW : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun y => (βa β R y.1 - 1) * valCLM _ hn rP y + βa β R y.1 * valCLM _ hn rN y := by
    filter_upwards [Lp.coeFn_add (valCLM _ hn (mulHL _ (Neck.m5 hβ R (3 + n)) rP))
        (valCLM _ hn (mulHL _ (Neck.m1 hβ R (3 + n)) rN)),
      Neck.val_mulHL _ (Neck.m5 hβ R (3 + n)) rP,
      Neck.val_mulHL _ (Neck.m1 hβ R (3 + n)) rN] with y h1 h2 h3
    change (valCLM _ hn (mulHL _ (Neck.m5 hβ R (3 + n)) rP +
      mulHL _ (Neck.m1 hβ R (3 + n)) rN) : ℝ × ℝ → ℝ) y = _
    rw [map_add, h1, Pi.add_apply, h2, h3]
  have fG' := hq.ae_eq_comp fG
  have fA' := hq.ae_eq_comp fA
  have fW' := hq.ae_eq_comp (Neck.val_mulHL (hδ := hn) (glCutZ R) (mult_glCutZ R (3 + n)) gW)
  -- the values at `x`
  have fV : (valCLM (2 + n + 1) zle V : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => negPsi d β x.1 * valCLM (3 + n) hn W (Neck.shT (-(R / 2)) 0 x) := by
    filter_upwards [Neck.val_mulHL (negPsi d β) (mult_negPsi hβ hd.le (2 + n + 1))
        (inclH zle hn (by omega) hn (shH (-(R / 2)) 0 W)),
      Neck.val_shH (hδ := hn) (m := 3 + n) (-(R / 2)) 0 W] with x h1 h2
    refine h1.trans ?_
    change negPsi d β x.1 * (valCLM (3 + n) hn (shH (-(R / 2)) 0 W) : ℝ × ℝ → ℝ) x = _
    rw [h2]
  set M := mulHW (hδ := zle) (hδ' := hn) (glKG_mu β d A B) (mult_glKG_mu hβ hA hB d (2 + n))
    (hasCompactSupport_glKG_mu hβ hA hB d)
    (lowH (2 + n) zle (V - c • negPsiH (2 + n + 1) hβ hd))
  have fM : (valCLM (2 + n) hn M : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => glKG_mu β d A B x.1 * (valCLM (2 + n + 1) zle V x - c * negPsi d β x.1) := by
    filter_upwards [coeFn_mulχ (glKG_mu β d A B) (mult_glKG_mu hβ hA hB d (2 + n))
        (valCLM (2 + n) zle (lowH (2 + n) zle (V - c • negPsiH (2 + n + 1) hβ hd))),
      Lp.coeFn_sub (valCLM (2 + n + 1) zle V)
        (valCLM (2 + n + 1) zle (c • negPsiH (2 + n + 1) hβ hd)),
      Lp.coeFn_smul c (valCLM (2 + n + 1) zle (negPsiH (2 + n + 1) hβ hd)),
      val_negPsiH (m := 2 + n + 1) (hβ := hβ) (hδ := hd)] with x h1 h2 h3 h4
    rw [val_mulHW, h1]
    congr 1
    change (valCLM (2 + n + 1) zle (V - c • negPsiH (2 + n + 1) hβ hd) : ℝ × ℝ → ℝ) x = _
    rw [map_sub, h2, Pi.sub_apply, map_smul, h3, Pi.smul_apply, h4, smul_eq_mul]
  set Ap := mulHL (glKG_c2 β A B) (mult_glKG_c2 hβ hA hB (2 + n))
      (lowH (2 + n) _ (glKECast δ h0 hmono n (shH (-(R / 2)) 0 aW))) +
    c • toH (2 + n) hn (isTest_glKG_c3 hβ hA hB)
  have fAp : (valCLM (2 + n) hn Ap : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => glKG_c2 β A B x.1 * valCLM (3 + n) hn aW (Neck.shT (-(R / 2)) 0 x) +
        c * glKG_c3 β A B x.1 := by
    filter_upwards [Lp.coeFn_add (valCLM (2 + n) hn (mulHL (glKG_c2 β A B)
          (mult_glKG_c2 hβ hA hB (2 + n))
          (lowH (2 + n) _ (glKECast δ h0 hmono n (shH (-(R / 2)) 0 aW)))))
        (valCLM (2 + n) hn (c • toH (2 + n) hn (isTest_glKG_c3 hβ hA hB))),
      Neck.val_mulHL (glKG_c2 β A B) (mult_glKG_c2 hβ hA hB (2 + n))
          (lowH (2 + n) _ (glKECast δ h0 hmono n (shH (-(R / 2)) 0 aW))),
      Lp.coeFn_smul c (valCLM (2 + n) hn (toH (2 + n) hn (isTest_glKG_c3 hβ hA hB))),
      val_toH (m := 2 + n) (hδ := hn) (isTest_glKG_c3 hβ hA hB),
      Neck.val_shH (hδ := hn) (m := 3 + n) (-(R / 2)) 0 aW] with x h1 h2 h3 h4 h5
    change (valCLM (2 + n) hn (mulHL (glKG_c2 β A B) (mult_glKG_c2 hβ hA hB (2 + n))
          (lowH (2 + n) _ (glKECast δ h0 hmono n (shH (-(R / 2)) 0 aW))) +
        c • toH (2 + n) hn (isTest_glKG_c3 hβ hA hB)) : ℝ × ℝ → ℝ) x = _
    have h4' : (valCLM (2 + n) hn (toH (2 + n) hn (isTest_glKG_c3 hβ hA hB)) : ℝ × ℝ → ℝ) x =
        glKG_c3 β A B x.1 := h4
    rw [map_add, h1, Pi.add_apply, h2, map_smul, h3, Pi.smul_apply, h4', smul_eq_mul]
    change glKG_c2 β A B x.1 * (valCLM (3 + n) hn (shH (-(R / 2)) 0 aW) : ℝ × ℝ → ℝ) x + _ = _
    rw [h5]
  apply valCLM_injective
  apply Lp.ext
  filter_upwards [Neck.val_shH (hδ := hn) (m := 2 + n) (-(R / 2)) 0 (glKG_iota δ h0 hmono n X),
    Lp.coeFn_add (valCLM (2 + n) hn M) (valCLM (2 + n) hn Ap), fM, fAp, fV, fX, fG', fA', fW']
    with x h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h1, map_add (valCLM (2 + n) hn) M Ap, h2, Pi.add_apply, h3, h4, h5]
  change (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono (n + 1)) X : ℝ × ℝ → ℝ)
    (Neck.shT (-(R / 2)) 0 x) = _
  simp only [Function.comp] at h6 h7 h8 h9
  rw [h6, h9, h7, h8]
  simp only [glKG_shT_fst, glKG_βa_shift, glKG_kq_shift]
  set s := x.1
  set p := (valCLM (3 + n) hn rP : ℝ × ℝ → ℝ) (Neck.shT (-(R / 2)) 0 x)
  set q := (valCLM (3 + n) hn rN : ℝ × ℝ → ℝ) (Neck.shT (-(R / 2)) 0 x)
  by_cases hs : 2 ≤ |s|
  · rw [glKG_mu_zero hβ hA hB d hs, glKG_c2_zero hβ hA hB hs, glKG_c3_zero hβ hA hB hs,
      glKG_deriv_zero hβ hs]
    ring
  · have hs' : |s| < 2 := lt_of_not_ge hs
    have hcut : glCutZ R (s + R / 2) = 1 := by
      have := abs_lt.1 hs'
      exact glCutZ_one (by linarith) (by linarith)
    rw [hcut]
    have hE : Real.exp (d * negH β s) * negPsi d β s = 1 := by
      rw [negPsi, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have halg := glKG_alg hABC (β s) p q c
    simp only [glKG_mu, glKG_c2, glKG_c3]
    linear_combination deriv β s * halg -
      deriv β s * glKG_P1 A B (β s) * (β s * p + (1 - β s) * q - c) * hE
