import GWMemoir.GluingIso
import GWMemoir.Fibres

/-!
# The node pair in the block convention: injectivity from the glued function

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (pp. 45–50:
`⊕_a`, `⊖_a` and Theorem 2.49(1)) and Lemma 2.48.

A point of the block space carries at a node the pair `(c, [r⁺], [r⁻])`, with the remainders
`r⁺(s, t) = β(s)(f(s, t) - c)` and `r⁻(s, t) = β(-s)(g(s, t) - c)`, `β` the smooth transition,
for functions `f` (on the side `s ≥ 0`) and `g` (on the side `s ≤ 0`).  On `0 ≤ s ≤ 1` the
remainder differs from `f - c`, so the glued function `β_a f + (1 - β_a) g(· - R, · - ϑ)` is not
the first component of `Φ_a` there.

* **`saU_pair_zero`**: if the anti-glued pair vanishes (`(Φ_a x).2 = 0`) and the glued function
  `β_a(s) f(s, t) + (1 - β_a(s)) g(s - R, t - ϑ)` vanishes on `[0, R] × ℝ`, `R ≥ 4`, then
  `c = 0` and the remainders vanish on their half cylinders, so `x = 0`.
  The proof: the first component of `Φ_a x` vanishes near `s = R/2`, so its circle average
  `[·]_{R/2}` is `0` (`trH_eq_zero_of_vanish`); then `c = [·]_{R/2} - c' = 0` (`psi_phi`), the
  first component vanishes on all of `Z_a`, and `Φ_a x = 0`.
* `saU_zero_of_ae`: a continuous `1`-periodic function vanishing almost everywhere on `U × S¹`,
  `U` open, vanishes on `U × ℝ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. From almost everywhere to everywhere -/

/-- A continuous function, `1`-periodic in `t`, vanishing almost everywhere on `U × S¹`, `U`
open, vanishes on `U × ℝ`. -/
theorem saU_zero_of_ae {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    (hper : ∀ s t (n : ℤ), F (s, t + n) = F (s, t)) {U : Set ℝ} (hU : IsOpen U)
    (h : ∀ᵐ x ∂cyl, x.1 ∈ U → F x = 0) : ∀ x : ℝ × ℝ, x.1 ∈ U → F x = 0 := by
  have hin : ∀ x : ℝ × ℝ, x.1 ∈ U → x.2 ∈ Ioo (0 : ℝ) 1 → F x = 0 := by
    intro x hx ht
    by_contra hne
    set W : Set (ℝ × ℝ) := Prod.fst ⁻¹' U ∩ {y | F y ≠ 0} with hW
    have hWo : IsOpen W := (hU.preimage continuous_fst).inter (isOpen_ne_fun hF continuous_const)
    have hpos := cyl_pos_of_mem_nhds ht.1 ht.2 (hWo.mem_nhds ⟨hx, hne⟩)
    have h0 : cyl W = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [h] with y hy hyW
      exact hyW.2 (hy hyW.1)
    exact hpos.ne' h0
  intro x hx
  obtain ⟨s, t⟩ := x
  have e : F (s, t) = F (s, Int.fract t) := by
    conv_lhs => rw [← Int.fract_add_floor t]
    exact hper s _ _
  rw [e]
  have hg : Continuous fun τ : ℝ => F (s, τ) := hF.comp (continuous_const.prodMk continuous_id)
  have hcl : closure (Ioo (0 : ℝ) 1) ⊆ {τ | F (s, τ) = 0} :=
    (isClosed_eq hg continuous_const).closure_subset_iff.2 fun τ hτ => hin (s, τ) hx hτ
  rw [closure_Ioo zero_ne_one] at hcl
  exact hcl ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

/-! ## 2. The node pair -/

section Pair

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {R : ℝ} (hR2 : 2 ≤ R) (hR : 4 ≤ R) (ϑ : ℝ)

local notation "HH" => H (3 + 0) (δ_nonneg δ h0 hmono 0)
local notation "st" => Real.smoothTransition

lemma saU_st_one {s : ℝ} (hs : 1 ≤ s) : st s = 1 := Real.smoothTransition.one_of_one_le hs

include hβ hR in
/-- **The node pair vanishes when its anti-glued pair and its glued function vanish** (the
block convention for the remainders, `R ≥ 4`). -/
theorem saU_pair_zero {c : ℝ} {a b : HH} {f g : ℝ × ℝ → ℝ}
    (ha : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) a : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => st x.1 * (f x - c))
    (hb : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) b : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => st (-x.1) * (g x - c))
    (hgper : ∀ s t (n : ℤ), g (s, t + n) = g (s, t))
    (hanti : (Phi δ h0 hmono hβ hR2 ϑ 0 (c, qP δ h0 hmono 0 a, qN δ h0 hmono 0 b)).2 = 0)
    (hglue : ∀ s ∈ Icc (0 : ℝ) R, ∀ t : ℝ,
      βa β R s * f (s, t) + (1 - βa β R s) * g (s - R, t - ϑ) = 0) :
    c = 0 ∧ Van (Ioi 0) (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) a) ∧
      Van (Iio 0) (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) b) := by
  set x : (scPair δ h0 hmono) 0 := (c, qP δ h0 hmono 0 a, qN δ h0 hmono 0 b) with hx
  set χ : HH := toH (3 + 0) (δ_nonneg δ h0 hmono 0) (isTest_chiZ R)
  set V : HH := c • χ + mulHL _ (m1 hβ R (3 + 0)) a + mulHL _ (m2 hβ R (3 + 0)) (shH R ϑ b)
    with hV
  have hP1 : (Phi δ h0 hmono hβ hR2 ϑ 0 x).1 = qZ δ h0 hmono (R := R) 0 V := rfl
  have hTT : TP δ h0 hmono hR2 0 (qP δ h0 hmono 0 a) + TN δ h0 hmono hR2 0 (qN δ h0 hmono 0 b)
      = 0 := congrArg Prod.fst hanti
  -- the value of `V`
  have hbs := (measurePreserving_shT R ϑ).quasiMeasurePreserving.ae_eq_comp hb
  have hval : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) V : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      c * chiZ R x.1 + βa β R x.1 * (st x.1 * (f x - c)) +
        (1 - βa β R x.1) * (st (-(x.1 - R)) * (g (x.1 - R, x.2 - ϑ) - c)) := by
    rw [hV, map_add, map_add, map_smul]
    filter_upwards [Lp.coeFn_add (c • valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) χ +
        valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (mulHL _ (m1 hβ R (3 + 0)) a))
        (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (mulHL _ (m2 hβ R (3 + 0)) (shH R ϑ b))),
      Lp.coeFn_add (c • valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) χ)
        (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (mulHL _ (m1 hβ R (3 + 0)) a)),
      Lp.coeFn_smul c (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) χ),
      val_toH (m := 3 + 0) (hδ := δ_nonneg δ h0 hmono 0) (isTest_chiZ R),
      val_mulHL _ (m1 hβ R (3 + 0)) a, val_mulHL _ (m2 hβ R (3 + 0)) (shH R ϑ b),
      val_shH R ϑ b, ha, hbs] with y e1 e2 e3 e4 e5 e6 e7 e8 e9
    rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, Pi.smul_apply, e4, e5, e6, e7, e8, smul_eq_mul]
    have e10 := e9
    simp only [Function.comp_apply] at e10
    rw [e10]
    obtain ⟨n, hn⟩ := rot_int ϑ y.2
    simp only [shT, hn, hgper]
  -- the first component vanishes near `R/2`
  have hmid : Van (Ioo (R / 2 - 1) (R / 2 + 1)) (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) V) := by
    filter_upwards [hval] with y hy hyI
    rw [hy, chiZ_one ⟨by linarith [hyI.1], by linarith [hyI.2]⟩, saU_st_one (by linarith [hyI.1]),
      saU_st_one (by linarith [hyI.2])]
    have := hglue y.1 ⟨by linarith [hyI.1], by linarith [hyI.2]⟩ y.2
    linear_combination this
  have htr : TZ δ h0 hmono hR2 0 (qZ δ h0 hmono (R := R) 0 V) = 0 := by
    change trH (hm3 0) (R / 2) V = 0
    have e : trH (hm3 0) (R / 2) V = trH (hm3 0) 1 (shH (1 - R / 2) 0 V) := by
      rw [trH_shH, show (1 : ℝ) - (1 - R / 2) = R / 2 by ring]
    rw [e]
    refine trH_eq_zero_of_vanish (hm3 0) 1 (I := Ioo 0 2) (mult_ηZ 2 (3 + 0)) (fun s hs => ?_)
      ?_ (van_shH hmid (1 - R / 2) 0 fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    · simp only [mem_Ioo, not_and_or, not_lt] at hs
      rcases hs with hs | hs
      · simp [ηZ, Real.smoothTransition.zero_of_nonpos hs]
      · simp [ηZ, Real.smoothTransition.zero_of_nonpos (show 2 - s ≤ 0 by linarith)]
    · simp only [ηZ]
      rw [Real.smoothTransition.one_of_one_le le_rfl,
        Real.smoothTransition.one_of_one_le (by norm_num), one_mul]
  -- the constant vanishes
  have hc : c = 0 := by
    have := congrArg Prod.fst (psi_phi hβ hR2 ϑ 0 x)
    change TZ δ h0 hmono hR2 0 (qZ δ h0 hmono (R := R) 0 V) -
      (TP δ h0 hmono hR2 0 (qP δ h0 hmono 0 a) + TN δ h0 hmono hR2 0 (qN δ h0 hmono 0 b)) = c
      at this
    rw [htr, hTT, sub_zero] at this
    exact this.symm
  -- the first component vanishes on `Z_a`
  have hall : Van (Ioo 0 R) (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) V) := by
    filter_upwards [hval] with y hy hyI
    rw [hy, hc]
    have hg := hglue y.1 ⟨hyI.1.le, hyI.2.le⟩ y.2
    rcases lt_or_ge y.1 1 with h1 | h1
    · have hb1 : βa β R y.1 = 1 := βa_one hβ (by linarith)
      have hf : f y = 0 := by simpa [hb1] using hg
      rw [hb1]; simp [hf]
    rcases lt_or_ge (R - 1) y.1 with h2 | h2
    · have hb0 : βa β R y.1 = 0 := βa_zero hβ (by linarith)
      have hgz : g (y.1 - R, y.2 - ϑ) = 0 := by simpa [hb0] using hg
      rw [hb0]; simp [hgz]
    · rw [saU_st_one h1, saU_st_one (by linarith)]
      linear_combination hg
  have hP0 : Phi δ h0 hmono hβ hR2 ϑ 0 x = 0 := by
    refine Prod.ext ?_ hanti
    rw [hP1]
    exact (Submodule.Quotient.mk_eq_zero _).2 (memL.2 hall)
  have hx0 : x = 0 := by
    have := psi_phi hβ hR2 ϑ 0 x
    rw [hP0, map_zero] at this
    exact this.symm
  have hpa : qP δ h0 hmono 0 a = 0 := congrArg (fun y => y.2.1) hx0
  have hpb : qN δ h0 hmono 0 b = 0 := congrArg (fun y => y.2.2) hx0
  exact ⟨hc, memL.1 ((Submodule.Quotient.mk_eq_zero _).1 hpa),
    memL.1 ((Submodule.Quotient.mk_eq_zero _).1 hpb)⟩

end Pair

end GWMemoir
