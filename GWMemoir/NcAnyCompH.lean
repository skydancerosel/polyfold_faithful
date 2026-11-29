import GWMemoir.NcAnyComp
import GWMemoir.SobolevAlgebraCompH

/-!
# Composition with smooth functions of several variables on `H^{k,δ}(ℝ × S¹)`, `k ≥ 3`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3 and Appendix 5.  For a
finite type `ι`, a smooth `G : (ι → ℝ) → ℝ` with `G 0 = 0`, `k ≥ 3` and `δ ≥ 0`:

* `compHV G u ∈ H^{k,δ}` represents `x ↦ G(u_l(x))_l` for a tuple `u : ι → H^{k,δ}`
  (`val_compHV`);
* **`lipschitz_compHV`**: on every ball of the product, `‖G ∘ u - G ∘ v‖_{k,δ} ≤ C ‖u - v‖`;
* **`bounded_compHV`**, **`continuous_compHV`**.

The proof passes `comp_lipV` of `GWMemoir.NcAnyComp` to limits of test functions, as in
`GWMemoir.SobolevAlgebraCompH` for one variable.  The norm on `ι → H^{k,δ}` is the sup norm.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

open scoped ContDiff
open Set Filter Topology MeasureTheory Finset
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.NcAny

open GWMemoir.SobAlg

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## 1. Tuples in `H^{k,δ}` -/

/-- The tuple `(φ_l)_l` of test functions in `H^{k,δ}`. -/
def toHV (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {φ : ι → ℝ × ℝ → ℝ} (hφ : ∀ l, IsTest (φ l)) :
    ι → H k hδ := fun l => toH k hδ (hφ l)

lemma sum_sq_le_card {X : Type} [NormedAddCommGroup X] (a : ι → X) :
    ∑ l, ‖a l‖ ^ 2 ≤ Fintype.card ι * ‖a‖ ^ 2 := by
  have : ∑ l, ‖a l‖ ^ 2 ≤ ∑ _l : ι, ‖a‖ ^ 2 :=
    Finset.sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm a l) 2
  simpa using this

lemma NsqV_eq_sum (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {φ : ι → ℝ × ℝ → ℝ} (hφ : ∀ l, IsTest (φ l)) :
    NsqV k δ φ = ∑ l, ‖toHV k hδ hφ l‖ ^ 2 :=
  Finset.sum_congr rfl fun l _ => (norm_sq_toH k hδ (hφ l)).symm

lemma toHV_sub (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {φ ψ : ι → ℝ × ℝ → ℝ} (hφ : ∀ l, IsTest (φ l))
    (hψ : ∀ l, IsTest (ψ l)) :
    toHV k hδ (fun l => isTest_sub (hφ l) (hψ l)) = toHV k hδ hφ - toHV k hδ hψ :=
  funext fun l => toH_sub_eq hδ (hφ l) (hψ l)

variable {δ : ℝ} {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ) {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G)
  (hG0 : G 0 = 0)

include hk hG hG0 in
/-- The Lipschitz estimate for tuples of test functions, in norms. -/
lemma norm_toH_compV_sub_le (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {φ ψ : ι → ℝ × ℝ → ℝ}
    (hφ : ∀ l, IsTest (φ l)) (hψ : ∀ l, IsTest (ψ l)), ‖toHV k hδ hφ‖ ≤ R →
      ‖toHV k hδ hψ‖ ≤ R →
      ‖toH k hδ (isTest_compV hG hG0 hφ) - toH k hδ (isTest_compV hG hG0 hψ)‖ ≤
        C * ‖toHV k hδ hφ - toHV k hδ hψ‖ := by
  set c : ℝ := (Fintype.card ι : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  obtain ⟨C, hC0, hC⟩ := comp_lipV k hδ hG hG0 (c * R ^ 2)
  have hmax : max k 3 = k := max_eq_left hk
  refine ⟨Real.sqrt (C * c), Real.sqrt_nonneg _, fun {φ ψ} hφ hψ hRφ hRψ => ?_⟩
  have hR : 0 ≤ R := (norm_nonneg _).trans hRφ
  have hb : ∀ {f : ι → ℝ × ℝ → ℝ} (hf : ∀ l, IsTest (f l)), ‖toHV k hδ hf‖ ≤ R →
      NsqV (max k 3) δ f ≤ c * R ^ 2 := fun {f} hf h => by
    rw [hmax, NsqV_eq_sum k hδ hf]
    exact (sum_sq_le_card _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) h 2) hc)
  have h3 := hC hφ hψ (hb hφ hRφ) (hb hψ hRψ)
  rw [hmax, ← norm_sq_toH k hδ (isTest_sub (isTest_compV hG hG0 hφ) (isTest_compV hG hG0 hψ)),
    toH_sub_eq hδ (isTest_compV hG hG0 hφ) (isTest_compV hG hG0 hψ),
    NsqV_eq_sum k hδ (fun l => isTest_sub (hφ l) (hψ l)), toHV_sub k hδ hφ hψ] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left (sum_sq_le_card _) hC0)
  have e : C * (c * ‖toHV k hδ hφ - toHV k hδ hψ‖ ^ 2) =
      (Real.sqrt (C * c) * ‖toHV k hδ hφ - toHV k hδ hψ‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hC0 hc)]; ring
  rw [e] at h4
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h4

include hk hG hG0 in
/-- For tuples of test functions `φₙ → u` in `(H^{k,δ})^ι`, the compositions `G ∘ φₙ` converge
in `H^{k,δ}` to an element representing `G ∘ u`. -/
theorem exists_lim_compV {φ : ℕ → ι → ℝ × ℝ → ℝ} (hφ : ∀ n l, IsTest (φ n l))
    {u : ι → H k hδ} (h : Tendsto (fun n => toHV k hδ (hφ n)) atTop (𝓝 u)) : ∃ w : H k hδ,
      Tendsto (fun n => toH k hδ (isTest_compV hG hG0 (hφ n))) atTop (𝓝 w) ∧
      (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => G (fun l => H.val (u l) x) := by
  obtain ⟨A, -, hA⟩ := exists_norm_bound h
  obtain ⟨C, hC0, hC⟩ := norm_toH_compV_sub_le hk hδ hG hG0 A
  have hP : CauchySeq (fun n => toH k hδ (isTest_compV hG hG0 (hφ n))) := by
    refine cauchySeq_of_dist_le (a := fun n => toHV k hδ (hφ n))
      (b := fun n => toHV k hδ (hφ n)) hC0 (fun n l => ?_) h.cauchySeq h.cauchySeq
    rw [dist_eq_norm, dist_eq_norm]
    have := hC (hφ n) (hφ l) (hA n) (hA l)
    nlinarith [mul_nonneg hC0 (norm_nonneg (toHV k hδ (hφ n) - toHV k hδ (hφ l)))]
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hP
  refine ⟨w, hw, ?_⟩
  have hl : ∀ l, Tendsto (fun n => toH k hδ (hφ n l)) atTop (𝓝 (u l)) := fun l =>
    tendsto_pi_nhds.1 h l
  choose g _ hgu hdg _ using fun l =>
    exists_unif_limit (a := 0) (b := 0) (by omega) hδ (fun n => hφ n l) (hl l)
  have hL := ae_eq_of_tendsto_Lp (((valCLM k hδ).continuous.tendsto w).comp hw)
    (F := fun n x => G (ptV (φ n) x))
    (fun n => val_toH_ae (k := k) hδ (isTest_compV hG hG0 (hφ n)))
    (ae_of_all _ fun x => (hG.continuous.tendsto _).comp
      (tendsto_pi_nhds.2 fun l => (hgu l).tendsto_at x))
  have hu' : ∀ l, (H.val (u l) : ℝ × ℝ → ℝ) =ᵐ[cyl] g l := fun l =>
    (dv_idx0 (H.toSub (u l))).symm.trans (hdg l)
  filter_upwards [hL, ae_all_iff.2 hu'] with x h1 h2
  rw [show H.val w x = (valCLM k hδ w : ℝ × ℝ → ℝ) x from rfl, h1]
  congr 1
  funext l
  exact (h2 l).symm

/-- The test sequences of a tuple. -/
lemma exists_test_seqV (u : ι → H k hδ) :
    ∃ φ : ℕ → ι → ℝ × ℝ → ℝ, ∃ hφ : ∀ n l, IsTest (φ n l),
      Tendsto (fun n => toHV k hδ (hφ n)) atTop (𝓝 u) := by
  choose φ hφ hφu using fun l => exists_test_seq hδ (u l)
  exact ⟨fun n l => φ l n, fun n l => hφ l n, tendsto_pi_nhds.2 fun l => hφu l⟩

/-- **`G ∘ u`** for a tuple `u : ι → H^{k,δ}`, `k ≥ 3`, `G` smooth with `G 0 = 0`. -/
def compHV (u : ι → H k hδ) : H k hδ :=
  (exists_lim_compV hk hδ hG hG0 (exists_test_seqV hδ u).choose_spec.choose
    (exists_test_seqV hδ u).choose_spec.choose_spec).choose

/-- **`compHV G u` represents `x ↦ G(u_l(x))_l`.** -/
lemma val_compHV (u : ι → H k hδ) :
    (H.val (compHV hk hδ hG hG0 u) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => G (fun l => H.val (u l) x) :=
  (exists_lim_compV hk hδ hG hG0 (exists_test_seqV hδ u).choose_spec.choose
    (exists_test_seqV hδ u).choose_spec.choose_spec).choose_spec.2

include hk hG hG0 in
lemma eq_compHV {u : ι → H k hδ} {w : H k hδ}
    (hw : (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => G (fun l => H.val (u l) x)) :
    w = compHV hk hδ hG hG0 u :=
  valCLM_injective (Lp.ext (hw.trans (val_compHV hk hδ hG hG0 u).symm))

include hk hG hG0 in
lemma tendsto_compHV {φ : ℕ → ι → ℝ × ℝ → ℝ} (hφ : ∀ n l, IsTest (φ n l)) {u : ι → H k hδ}
    (h : Tendsto (fun n => toHV k hδ (hφ n)) atTop (𝓝 u)) :
    Tendsto (fun n => toH k hδ (isTest_compV hG hG0 (hφ n))) atTop
      (𝓝 (compHV hk hδ hG hG0 u)) := by
  obtain ⟨w, hw, hwu⟩ := exists_lim_compV hk hδ hG hG0 hφ h
  rwa [← eq_compHV hk hδ hG hG0 hwu]

include hk hG hG0 in
/-- **Lipschitz on balls**: for every `R` there is `C` with
`‖G ∘ u - G ∘ v‖_{k,δ} ≤ C ‖u - v‖` for `‖u‖, ‖v‖ ≤ R` (sup norm of the tuples). -/
theorem lipschitz_compHV (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ u v : ι → H k hδ, ‖u‖ ≤ R → ‖v‖ ≤ R →
    ‖compHV hk hδ hG hG0 u - compHV hk hδ hG hG0 v‖ ≤ C * ‖u - v‖ := by
  obtain ⟨C, hC0, hC⟩ := norm_toH_compV_sub_le hk hδ hG hG0 (R + 1)
  refine ⟨C, hC0, fun u v hu hv => ?_⟩
  obtain ⟨φ, hφ, hφu⟩ := exists_test_seqV hδ u
  obtain ⟨ψ, hψ, hψv⟩ := exists_test_seqV hδ v
  have e1 : ∀ᶠ n in atTop, ‖toHV k hδ (hφ n)‖ ≤ R + 1 :=
    hφu.norm.eventually (Iic_mem_nhds (by linarith))
  have e2 : ∀ᶠ n in atTop, ‖toHV k hδ (hψ n)‖ ≤ R + 1 :=
    hψv.norm.eventually (Iic_mem_nhds (by linarith))
  refine le_of_tendsto_of_tendsto
    (((tendsto_compHV hk hδ hG hG0 hφ hφu).sub (tendsto_compHV hk hδ hG hG0 hψ hψv)).norm)
    ((hφu.sub hψv).norm.const_mul C) ?_
  filter_upwards [e1, e2] with n h1 h2
  exact hC (hφ n) (hψ n) h1 h2

include hk hG hG0 in
lemma compHV_zero : compHV hk hδ hG hG0 (0 : ι → H k hδ) = 0 := by
  refine (eq_compHV hk hδ hG hG0 ?_).symm
  filter_upwards [val_zero_ae (k := k) (hd := hδ)] with x hx
  rw [hx]
  have : (fun l => H.val ((0 : ι → H k hδ) l) x) = 0 := by
    funext l
    exact hx
  rw [this, hG0]
  rfl

include hk hG hG0 in
/-- **Bounded on bounded sets.** -/
theorem bounded_compHV (R : ℝ) :
    ∃ C, ∀ u : ι → H k hδ, ‖u‖ ≤ R → ‖compHV hk hδ hG hG0 u‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := lipschitz_compHV hk hδ hG hG0 R
  refine ⟨C * R, fun u hu => ?_⟩
  have hR : 0 ≤ R := (norm_nonneg _).trans hu
  have := hC u 0 hu (by rw [norm_zero]; exact hR)
  rw [compHV_zero, sub_zero, sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left hu hC0)

include hk hG hG0 in
/-- **Continuity** of `u ↦ G ∘ u` on `(H^{k,δ})^ι`. -/
theorem continuous_compHV : Continuous (compHV hk hδ hG hG0 (ι := ι)) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  obtain ⟨C, hC0, hC⟩ := lipschitz_compHV hk hδ hG hG0 (‖u‖ + 1)
  refine ⟨min 1 (ε / (C + 1)), by positivity, fun v hv => ?_⟩
  have hv1 : dist v u < 1 := lt_of_lt_of_le hv (min_le_left _ _)
  have hv2 : dist v u < ε / (C + 1) := lt_of_lt_of_le hv (min_le_right _ _)
  rw [dist_eq_norm] at hv1 hv2 ⊢
  have hvn : ‖v‖ ≤ ‖u‖ + 1 := by
    have := norm_le_insert' v u
    linarith [norm_sub_rev v u]
  have h := hC v u hvn (by linarith)
  calc ‖compHV hk hδ hG hG0 v - compHV hk hδ hG hG0 u‖ ≤ C * ‖v - u‖ := h
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hv2.le hC0
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

end GWMemoir.NcAny
