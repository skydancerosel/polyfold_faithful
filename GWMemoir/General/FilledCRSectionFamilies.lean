import GWMemoir.SaQFredJVHHat
import GWMemoir.Prop411Terms
import GWMemoir.General.NeckProjection

/-!
# Families of operators on the half cylinders, through `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.11 and 4.12 and
Appendix 5.5: the operators in the gluing parameter `a`, `R = φ(|a|)` the gluing length and `ϑ` the
gluing angle, from which the filled section on a neck is composed.  The functions `x`, `y` on the
cylinder are the readings of a section, minus the constant at the node, in the positive coordinates at
the two points of a nodal pair.

For `χ` smooth and carried by `|s| < 3` and `0 < |a| < 1/2`:

* `midX χ`: `χ(s - R/2) x(s, t)`; `midY χ`: `χ(s - R/2) y(R - s, ϑ - t)`; `midAvg χ`:
  `χ(s - R/2) [x]_{R/2}`, with `[·]_{R/2}` the average over the circle `s = R/2`; all `0` at `a = 0`;
* `lowX φ`: `φ(s - R/2) x`, for a cut-off `φ`, and `x` at `a = 0`.

All are of class `IsScFam n` for every `n`: `(a, x) ↦ T(a) x` is sc-smooth on `{|a| < 1/2}`
(`isScFam_midX`, `isScFam_midY`, `isScFam_midAvg`, `isScFam_lowX`).  Their values are
`val_midX`, `val_midY`, `val_midAvg`, `val_lowX`, and `midX_zero`, …, at `a = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir.General

/-! ## 1. Coefficients with compact support -/

/-- A smooth function carried by `|x| < 3`. -/
structure MidCut (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  supp : ∀ x, 3 ≤ |x| → χ x = 0

lemma MidCut.cbdd {χ : ℝ → ℝ} (h : MidCut χ) : saQJVA_CBdd χ where
  smooth := h.smooth
  bdd i := by
    have hc : Continuous (iteratedDeriv i χ) := h.smooth.continuous_iteratedDeriv i (by exact_mod_cast le_top)
    have hz : ∀ x, 3 < |x| → iteratedDeriv i χ x = 0 := fun x hx => by
      have h1 : χ =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hx)] with z hz
        exact h.supp z (le_of_lt hz)
      rw [h1.iteratedDeriv_eq i]
      rcases i with _ | i <;> simp [iteratedDeriv_const]
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨max C 0, fun s => ?_⟩
    by_cases hs : |s| ≤ 3
    · exact (hC s (abs_le.1 hs)).trans (le_max_left _ _)
    · rw [hz s (not_le.1 hs), abs_zero]; exact le_max_right _ _

lemma MidCut.mult {χ : ℝ → ℝ} (h : MidCut χ) (n : ℕ) : Mult n χ := h.cbdd.mult n

lemma MidCut.loc {χ : ℝ → ℝ} (h : MidCut χ) : (mulMidK χ h.mult).Loc := loc_mulMidK _ h.supp

lemma MidCut.isTest {χ : ℝ → ℝ} (h : MidCut χ) : IsTest fun p : ℝ × ℝ => χ p.1 where
  smooth := h.smooth.comp contDiff_fst
  periodic _ _ := rfl
  bddSupp := ⟨3, fun s _ hs => h.supp s hs.le⟩

/-! ## 2. The families -/

section Families

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {χ : ℝ → ℝ}

/-- `x ↦ χ(s - R/2) x`, and `0` at `a = 0`. -/
def midX (h : MidCut χ) (ℓ : ℕ) : ℂ → ScOperator (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) :=
  fam0K (mkT0 δ h0 hmono (mulMidK χ h.mult) h.loc lA lB halfShift_AB (per_AB _) ℓ
    (ScOperator.id _) (ScOperator.id _))

/-- `y ↦ χ(s - R/2) y(R - s, ϑ - t)`, and `0` at `a = 0`. -/
def midY (h : MidCut χ) (ℓ : ℕ) : ℂ → ScOperator (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) :=
  fam0K (mkT0 δ h0 hmono (mulMidK χ h.mult) h.loc lA lC halfShift_AC (per_AC _) ℓ
    (ScOperator.id _) (saQJVA_reflSc ℓ δ h0 hmono (0, 0)))

/-- `x ↦ χ(s - R/2) [x]_{R/2}`, and `0` at `a = 0`, for `χ` carried by `|s| ≤ 2`. -/
def midAvg (h : MidCut χ) (h2 : ∀ x, 2 < |x| → χ x = 0) (a : ℂ) :
    ScOperator (Zs δ h0 hmono 3) (Zs δ h0 hmono 2) :=
  fam0K (mkT0 δ h0 hmono (rkMidK gkK1 memLp_gkK1 h.isTest)
      (loc_rkMidK memLp_gkK1 (fun _ hx => trK_zero_far hx) _ fun x hx => h2 x.1 hx) lA lB
      halfShift_AB (per_AB _) 2 (ScOperator.id _) (dsZ δ h0 hmono 2)) a +
    fam0K (mkT0 δ h0 hmono (rkMidK gkK2 memLp_gkK2 h.isTest)
      (loc_rkMidK memLp_gkK2 (fun _ hx => trK_zero_far hx) _ fun x hx => h2 x.1 hx) lA lB
      halfShift_AB (per_AB _) 3 (gkInclSc δ h0 hmono) (ScOperator.id _)) a

/-- `x ↦ φ(s - R/2) x` for a cut-off `φ`, and `x` at `a = 0`. -/
def lowX {φ : ℝ → ℝ} (hφ : IsCutoff φ) (ℓ : ℕ) (a : ℂ) :
    ScOperator (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) :=
  ScOperator.id _ + smulSc (-1) (saQJVCZ_N δ h0 hmono hφ ℓ a)

theorem isScFam_midX (h : MidCut χ) (ℓ n : ℕ) :
    IsScFam n ℂ _ _ (ballπ (ContinuousLinearMap.id ℝ ℂ)) (midX δ h0 hmono h ℓ) :=
  isScFam_fam0K _ n

theorem isScFam_midY (h : MidCut χ) (ℓ n : ℕ) :
    IsScFam n ℂ _ _ (ballπ (ContinuousLinearMap.id ℝ ℂ)) (midY δ h0 hmono h ℓ) :=
  isScFam_fam0K _ n

theorem isScFam_midAvg (h : MidCut χ) (h2 : ∀ x, 2 < |x| → χ x = 0) (n : ℕ) :
    IsScFam n ℂ _ _ (ballπ (ContinuousLinearMap.id ℝ ℂ)) (midAvg δ h0 hmono h h2) :=
  (isScFam_fam0K _ n).add (isScFam_fam0K _ n)

theorem isScFam_lowX {φ : ℝ → ℝ} (hφ : IsCutoff φ) (ℓ n : ℕ) :
    IsScFam n ℂ _ _ (ballπ (ContinuousLinearMap.id ℝ ℂ)) (lowX δ h0 hmono hφ ℓ) :=
  (isScFam_const n _ _).add
    ((saQJVCZ_isScFam_N n).sandwich (smulSc (-1) (ScOperator.id _)) (ScOperator.id _))

end Families

/-! ## 3. The values -/

section Values

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {χ : ℝ → ℝ} {ℓ : ℕ} {a : ℂ}

private lemma zero_notMem_omgA : (0 : ℂ) ∉ omgA := fun h => h.1 rfl

lemma midX_zero (h : MidCut χ) (x : (Zs δ h0 hmono ℓ) 0) : midX δ h0 hmono h ℓ 0 0 x = 0 :=
  fam0K_of_not _ zero_notMem_omgA 0 x

lemma midY_zero (h : MidCut χ) (x : (Zs δ h0 hmono ℓ) 0) : midY δ h0 hmono h ℓ 0 0 x = 0 :=
  fam0K_of_not _ zero_notMem_omgA 0 x

lemma midAvg_zero (h : MidCut χ) (h2 : ∀ x, 2 < |x| → χ x = 0) (x : (Zs δ h0 hmono 3) 0) :
    midAvg δ h0 hmono h h2 0 0 x = 0 := by
  rw [midAvg, ScOperator.add_apply]
  refine (congrArg₂ (· + ·) (fam0K_of_not _ zero_notMem_omgA 0 x)
    (fam0K_of_not _ zero_notMem_omgA 0 x)).trans (add_zero _)

lemma lowX_zero {φ : ℝ → ℝ} (hφ : IsCutoff φ) (x : (Zs δ h0 hmono ℓ) 0) :
    lowX δ h0 hmono hφ ℓ 0 0 x = x := by
  change x + (-1 : ℝ) • saQJVCZ_N δ h0 hmono hφ ℓ 0 0 x = x
  rw [show saQJVCZ_N δ h0 hmono hφ ℓ 0 0 x = 0 from saQJVCZ_N_of_not zero_notMem_omgA 0 x,
    smul_zero, add_zero]

/-- The values of the shifted reflection of a function periodic in `t`. -/
lemma ae_reflH {R ϑ : ℝ} {n : ℕ} {d : ℝ} {hd : 0 ≤ d} {y : H n hd} {g : ℝ × ℝ → ℝ}
    (hg : ∀ s t, g (s, t + 1) = g (s, t)) (hy : (valCLM n hd y : ℝ × ℝ → ℝ) =ᵐ[cyl] g) :
    (valCLM n hd (reflH R ϑ y) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => g (R - p.1, ϑ - p.2) := by
  have q := (measurePreserving_rfT R ϑ).quasiMeasurePreserving
  filter_upwards [val_reflH R ϑ y, q.ae hy] with p h1 h2
  refine h1.trans (h2.trans ?_)
  obtain ⟨k, hk⟩ := rot_int' ϑ p.2
  have e : rfT R ϑ p = (R - p.1, (ϑ - p.2) + (k : ℝ)) := Prod.ext rfl hk
  have hp : Function.Periodic (fun t => g (R - p.1, t)) 1 := fun t => hg _ t
  rw [e]
  simpa using (hp.int_mul k) (ϑ - p.2)

lemma val_midX (h : MidCut χ) (ha : a ∈ omgA) (x : (Zs δ h0 hmono ℓ) 0) :
    (valCLM (ℓ + 0) (δ_nonneg δ h0 hmono 0) (midX δ h0 hmono h ℓ a 0 x) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => χ (p.1 - glLength a / 2) * valCLM (ℓ + 0) (δ_nonneg δ h0 hmono 0) x p := by
  have e : midX δ h0 hmono h ℓ a 0 x =
      mulHL (fun s => χ (s - glLength a / 2)) ((h.cbdd.shift (glLength a / 2)).mult (ℓ + 0)) x := by
    refine (fam0K_of_mem _ ha 0 x).trans (Eq.trans ?_
      (saQJVCZ_mulHL_conj χ (h.mult _) (glLength a / 2) _ _).symm)
    change stK (mulMidK χ h.mult) lA lB (ℓ + 0) (δ_nonneg δ h0 hmono 0) (cc a) x = _
    simp only [stK, ContinuousLinearMap.comp_apply, lA_apply, lB_apply, mulMidK_P]
    rfl
  rw [e]
  exact val_mulHL _ _ _

lemma val_midY (h : MidCut χ) (ha : a ∈ omgA) {y : (Zs δ h0 hmono ℓ) 0} {g : ℝ × ℝ → ℝ}
    (hg : ∀ s t, g (s, t + 1) = g (s, t)) (hy : (valCLM (ℓ + 0) (δ_nonneg δ h0 hmono 0) y : ℝ × ℝ → ℝ) =ᵐ[cyl] g) :
    (valCLM (ℓ + 0) (δ_nonneg δ h0 hmono 0) (midY δ h0 hmono h ℓ a 0 y) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => χ (p.1 - glLength a / 2) * g (glLength a - p.1, glTwist a - p.2) := by
  have e : midY δ h0 hmono h ℓ a 0 y =
      mulHL (fun s => χ (s - glLength a / 2)) ((h.cbdd.shift (glLength a / 2)).mult (ℓ + 0))
        (reflH (glLength a) (glTwist a) y) := by
    exact (fam0K_of_mem _ ha 0 y).trans (saQJVCZ_twist χ h.mult _ _ _ _).symm
  rw [e]
  filter_upwards [val_mulHL _ ((h.cbdd.shift (glLength a / 2)).mult (ℓ + 0))
    (reflH (glLength a) (glTwist a) y), ae_reflH (R := glLength a) (ϑ := glTwist a) hg hy]
    with p h1 h2
  exact h1.trans (congrArg _ h2)

lemma val_lowX {φ : ℝ → ℝ} (hφ : IsCutoff φ) (ha : a ∈ omgA) (x : (Zs δ h0 hmono ℓ) 0) :
    (valCLM (ℓ + 0) (δ_nonneg δ h0 hmono 0) (lowX δ h0 hmono hφ ℓ a 0 x) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => φ (p.1 - glLength a / 2) * valCLM (ℓ + 0) (δ_nonneg δ h0 hmono 0) x p := by
  have e : lowX δ h0 hmono hφ ℓ a 0 x = mulHL (fun s => φ (s - glLength a / 2))
      (((saQJVA_cbdd_β hφ).shift (glLength a / 2)).mult (ℓ + 0)) x := by
    refine Eq.trans ?_ (saQJVCZ_mulHL_one_sub _ _
      (((saQJVA_cbdd_1β hφ).shift (glLength a / 2)).mult (ℓ + 0)) _).symm
    change x + (-1 : ℝ) • saQJVCZ_N δ h0 hmono hφ ℓ a 0 x = _
    rw [neg_one_smul, ← sub_eq_add_neg]
    exact congrArg (x - ·) (saQJVCZ_N_of_mem ha 0 x)
  rw [e]
  exact val_mulHL _ _ _

private lemma stK_rk_apply {K ψ : ℝ × ℝ → ℝ} (hK : MemLp K 2 cyl) (hψ : IsTest ψ) (a : ℂ) {n : ℕ}
    {d : ℝ} (hd : 0 ≤ d) (x : H n hd) :
    stK (rkMidK K hK hψ) lA lB n hd (cc a) x =
      pairing K hK (valCLM n hd (shH (-(glLength a / 2)) 0 x)) •
        shH (glLength a / 2) 0 (toH n hd hψ) := by
  simp only [stK, ContinuousLinearMap.comp_apply, lA_apply, lB_apply]
  exact map_smul (shH (glLength a / 2) 0) _ _

/-- **The average term**: `χ(s - R/2) [x]_{R/2}`. -/
lemma val_midAvg (h : MidCut χ) (h2 : ∀ x, 2 < |x| → χ x = 0) (ha : a ∈ omgA)
    (x : (Zs δ h0 hmono 3) 0) :
    (valCLM (2 + 0) (δ_nonneg δ h0 hmono 0) (midAvg δ h0 hmono h h2 a 0 x) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => χ (p.1 - glLength a / 2) * trH (hm3 0) (glLength a / 2) x := by
  set T2 : H (2 + 0) (δ_nonneg δ h0 hmono 0) :=
    shH (glLength a / 2) 0 (toH (2 + 0) (δ_nonneg δ h0 hmono 0) h.isTest) with hT2
  have e : midAvg δ h0 hmono h h2 a 0 x = trH (hm3 0) (glLength a / 2) x • T2 := by
    rw [midAvg, ScOperator.add_apply, p411_trH_eq δ h0 hmono 0 (glLength a / 2) x, add_smul]
    refine congrArg₂ (· + ·) ((fam0K_of_mem _ ha 0 x).trans ?_) ((fam0K_of_mem _ ha 0 x).trans ?_)
    · exact stK_rk_apply memLp_gkK1 h.isTest a _ _
    · refine (congrArg (gkInclSc δ h0 hmono 0) (stK_rk_apply memLp_gkK2 h.isTest a _ _)).trans
        ((map_smul (gkInclSc δ h0 hmono 0) _ _).trans ?_)
      refine congrArg _ (valCLM_injective ?_)
      apply Lp.ext
      have q := (measurePreserving_shT (glLength a / 2) 0).quasiMeasurePreserving
      have q3 := val_toH (m := 3 + 0) (hδ := δ_nonneg δ h0 hmono 0) h.isTest
      have q2 := val_toH (m := 2 + 0) (hδ := δ_nonneg δ h0 hmono 0) h.isTest
      filter_upwards [val_shH (glLength a / 2) 0 (toH (3 + 0) (δ_nonneg δ h0 hmono 0) h.isTest),
        val_shH (glLength a / 2) 0 (toH (2 + 0) (δ_nonneg δ h0 hmono 0) h.isTest),
        q.ae q3, q.ae q2] with p h1 h2 h3 h4
      exact (h1.trans h3).trans (h2.trans h4).symm
  rw [e]
  have q := (measurePreserving_shT (glLength a / 2) 0).quasiMeasurePreserving
  filter_upwards [val_smul_ae (trH (hm3 0) (glLength a / 2) x) T2,
    val_shH (glLength a / 2) 0 (toH (2 + 0) (δ_nonneg δ h0 hmono 0) h.isTest),
    q.ae (val_toH (m := 2 + 0) (hδ := δ_nonneg δ h0 hmono 0) h.isTest)] with p h1 h2 h3
  refine h1.trans ?_
  change _ * valCLM _ _ T2 p = _
  rw [hT2, h2]
  refine (congrArg _ h3).trans ((mul_comm _ _).trans ?_)
  rfl

end Values

end GWMemoir.General
