import GWMemoir.General.GluedLinearCylinder

/-!
# Bounded families on the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3: the weights
`e^{δ min(s, R - s)}` on the finite cylinders `[0, R] × S¹`, for families with varying lengths
`R_i ≥ 8`.  A function `q` on the neck is measured on the half `1 ≤ s ≤ R/2 + 2` with the weight
`e^{δ s}`; the other half is the same condition at the other end of the neck.

* `NeckCut R A`: `A_i` is smooth, with bounds independent of `i`, and vanishes off
  `1 ≤ s ≤ R_i/2 + 2`.
* `UniNeck k δ R q`: for every such `A` the family `A_i q_i` is bounded in `H^{k,δ}(ℝ × S¹)`.
* `neckWt ρ R`: `e^{-ρ|s|} + e^{-ρ|R - s|}`.
* **`UniNeck.mul`**: a matrix with bounds `neckWt ρ R` improves the weight by `ρ`.
* `UniCyl.toNeck`, `UniCyl.toNeck_refl`: functions given at one or the other end.
* `UniNeck.of_smooth`, `UniNeck.of_const`: smooth functions with bounds `neckWt ρ R`, `ρ > δ`, and
  constants of size `e^{-δR/2}`.
* `UniNeck.exists_mid`: the values in the middle are `O(e^{-δR/2})`.
* `UniNeck.fderiv_s`, `UniNeck.fderiv_t`: derivatives.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real NNReal ENNReal
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {ι : Type*} {k : ℕ} {δ δ' ρ : ℝ} {R : ι → ℝ}

/-- The indicator function of `a ≤ s ≤ R_i/2 + b`. -/
def neckInd (R : ι → ℝ) (a b : ℝ) (i : ι) (x : ℝ × ℝ) : ℝ :=
  (Icc a (R i / 2 + b)).indicator (fun _ => 1) x.1

lemma neckInd_nonneg (a b : ℝ) (i : ι) (x : ℝ × ℝ) : 0 ≤ neckInd R a b i x :=
  indicator_one_nonneg _ _

lemma neckInd_of_mem {a b : ℝ} {i : ι} {x : ℝ × ℝ} (h : x.1 ∈ Icc a (R i / 2 + b)) :
    neckInd R a b i x = 1 := indicator_of_mem h _

lemma neckInd_of_notMem {a b : ℝ} {i : ι} {x : ℝ × ℝ} (h : x.1 ∉ Icc a (R i / 2 + b)) :
    neckInd R a b i x = 0 := indicator_of_notMem h _

/-- `e^{-ρ|s|} + e^{-ρ|R - s|}`. -/
def neckWt (ρ : ℝ) (R : ι → ℝ) (i : ι) (x : ℝ × ℝ) : ℝ :=
  wt (-ρ) x + Real.exp (-ρ * |R i - x.1|)

lemma neckWt_nonneg (i : ι) (x : ℝ × ℝ) : 0 ≤ neckWt ρ R i x :=
  add_nonneg (wt_pos _ _).le (Real.exp_pos _).le

lemma neckWt_le (hρ : 0 ≤ ρ) (i : ι) (x : ℝ × ℝ) : neckWt ρ R i x ≤ 2 := by
  have h1 : wt (-ρ) x ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg x.1])
  have h2 : Real.exp (-ρ * |R i - x.1|) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (R i - x.1)])
  rw [neckWt]; linarith

/-- On `-1 ≤ s ≤ R/2 + 3` the second exponential is dominated by the first one. -/
lemma neckWt_le_wt (hρ : 0 ≤ ρ) (hR : ∀ i, 8 ≤ R i) {i : ι} {x : ℝ × ℝ}
    (h : x.1 ∈ Icc (-1) (R i / 2 + 3)) :
    neckWt ρ R i x ≤ (1 + Real.exp (6 * ρ)) * wt (-ρ) x := by
  have h1 := hR i
  have h2 : |x.1| ≤ |R i - x.1| + 6 := by
    rw [abs_of_nonneg (a := R i - x.1) (by linarith [h.2])]
    exact abs_le.2 ⟨by linarith [h.1, h.2], by linarith [h.2]⟩
  have h3 : Real.exp (-ρ * |R i - x.1|) ≤ Real.exp (6 * ρ) * wt (-ρ) x := by
    rw [wt, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  rw [neckWt]; linarith

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- **Cut-off functions on the neck**, supported in `1 ≤ s ≤ R_i/2 + 2`. -/
def NeckCut (R : ι → ℝ) (A : ι → ℝ × ℝ → ℝ) : Prop := UniSmooth (neckInd R 1 2) A

/-- **Bounded families on the neck**, on the half `1 ≤ s ≤ R/2 + 2`. -/
def UniNeck (k : ℕ) (δ : ℝ) (R : ι → ℝ) (q : ι → ℝ × ℝ → V) : Prop :=
  ∀ A, NeckCut R A → UniCyl k δ fun i x => A i x • q i x

/-! ## 1. Cut-off functions -/

/-- There are smooth functions with `b = 0` for `s ≤ 0` and `b = 1` for `s ≥ 1`. -/
lemma exists_smooth_step_function : ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ s ≤ 0, b s = 0) ∧ ∀ s, 1 ≤ s → b s = 1 :=
  ⟨Real.smoothTransition, Real.smoothTransition.contDiff, fun _ h =>
    Real.smoothTransition.zero_of_nonpos h, fun _ h => Real.smoothTransition.one_of_one_le h⟩

/-- **A cut-off function on a slab** `a ≤ s ≤ R/2 + b`, equal to `1` on `a + 1 ≤ s ≤ R/2 + b - 1`. -/
lemma exists_slab (R : ι → ℝ) (a b : ℝ) : ∃ A : ι → ℝ × ℝ → ℝ, UniSmooth (neckInd R a b) A ∧
    ∀ i x, x.1 ∈ Icc (a + 1) (R i / 2 + b - 1) → A i x = 1 := by
  obtain ⟨φ, hφ, h0, h1⟩ := exists_smooth_step_function
  have u1 : UniSmooth (fun (_ : ι) x => (Ici a).indicator (fun _ => (1 : ℝ)) x.1)
      fun _ (x : ℝ × ℝ) => φ (x.1 - a) := by
    have := uniSmooth_cut (ι := ι) hφ (isClosed_Ici (a := (0 : ℝ))) (fun s hs => h0 s
      (not_le.1 hs).le) (c₁ := 0) (c₂ := 1) (fun s hs => h0 s hs) (fun s hs => h1 s hs) fun _ => a
    refine this.mono (fun _ _ => indicator_one_nonneg _ _) (K := 1) fun i x => ?_
    rw [one_mul]
    simp only [indicator, mem_Ici, sub_nonneg]; exact le_rfl
  have u2 : UniSmooth (fun (i : ι) x => (Iic (R i / 2 + b)).indicator (fun _ => (1 : ℝ)) x.1)
      fun i (x : ℝ × ℝ) => φ (R i / 2 + b - x.1) := by
    have h := uniSmooth_cut (ι := ι) (b := fun s => φ (-s)) (hφ.comp contDiff_neg)
      (isClosed_Iic (a := (0 : ℝ))) (fun s hs => h0 _ (by
        have := not_le.1 (show ¬ s ≤ 0 from hs); linarith)) (a₁ := -1) (a₂ := 0) (c₁ := 1)
      (c₂ := 0) (fun s hs => h1 _ (by linarith)) (fun s hs => h0 _ (by linarith))
      fun i => R i / 2 + b
    simp only [neg_sub] at h
    refine h.mono (fun _ _ => indicator_one_nonneg _ _) (K := 1) fun i x => ?_
    rw [one_mul]
    simp only [indicator, mem_Iic, sub_nonpos]; exact le_rfl
  have u3 := u1.bilin u2 (fun _ _ => indicator_one_nonneg _ _)
    (fun _ _ => indicator_one_nonneg _ _) (ContinuousLinearMap.mul ℝ ℝ)
  refine ⟨_, u3.mono (fun _ _ => mul_nonneg (indicator_one_nonneg _ _) (indicator_one_nonneg _ _))
    (K := 1) fun i x => ?_, fun i x hx => ?_⟩
  · rw [one_mul, neckInd]
    by_cases h1 : a ≤ x.1 <;> by_cases h2 : x.1 ≤ R i / 2 + b <;>
      simp [indicator, h1, h2]
  · change φ (x.1 - a) * φ (R i / 2 + b - x.1) = 1
    rw [h1 _ (by linarith [hx.1]), h1 _ (by linarith [hx.2]), one_mul]

lemma UniSmooth.zero_of {w : ι → ℝ × ℝ → ℝ} {A : ι → ℝ × ℝ → V} (h : UniSmooth w A) {i : ι}
    {x : ℝ × ℝ} (hx : w i x = 0) : A i x = 0 := by
  obtain ⟨C, hC⟩ := h.bound 0
  have := hC i x
  rw [hx, mul_zero, norm_iteratedFDeriv_zero] at this
  exact norm_le_zero_iff.1 this

/-- Products of families with bounds `w` and `1`. -/
lemma UniSmooth.smul_one {w : ι → ℝ × ℝ → ℝ} {A : ι → ℝ × ℝ → ℝ} {B : ι → ℝ × ℝ → V}
    (hw : ∀ i x, 0 ≤ w i x) (hA : UniSmooth w A) (hB : UniSmooth (fun _ _ => 1) B) :
    UniSmooth w fun i x => A i x • B i x := by
  have := hA.bilin hB hw (fun _ _ => zero_le_one) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V)
  simp only [mul_one] at this
  exact this

lemma NeckCut.mul {A B : ι → ℝ × ℝ → ℝ} (hA : NeckCut R A) (hB : UniSmooth (fun _ _ => 1) B) :
    NeckCut R fun i x => A i x * B i x :=
  UniSmooth.smul_one (fun _ _ => neckInd_nonneg _ _ _ _) hA hB

lemma NeckCut.fderiv {A : ι → ℝ × ℝ → ℝ} (hA : NeckCut R A) (v : ℝ × ℝ) :
    NeckCut R fun i x => _root_.fderiv ℝ (A i) x v := UniSmooth.fderiv hA v

/-! ## 2. The calculus -/

namespace UniNeck

variable {q q' : ι → ℝ × ℝ → V}

lemma add (h : UniNeck k δ R q) (h' : UniNeck k δ R q') : UniNeck k δ R fun i x => q i x + q' i x :=
  fun A hA => ((h A hA).add (h' A hA)).congr fun i x => (smul_add _ _ _).symm

lemma clm (h : UniNeck k δ R q) (L : V →L[ℝ] W) : UniNeck k δ R fun i x => L (q i x) :=
  fun A hA => ((h A hA).clm L).congr fun i x => map_smul L _ _

lemma const_smul (c : ℝ) (h : UniNeck k δ R q) : UniNeck k δ R fun i x => c • q i x :=
  h.clm (c • ContinuousLinearMap.id ℝ V)

lemma neg (h : UniNeck k δ R q) : UniNeck k δ R fun i x => -q i x := by simpa using h.const_smul (-1)

lemma sub (h : UniNeck k δ R q) (h' : UniNeck k δ R q') : UniNeck k δ R fun i x => q i x - q' i x := by
  simpa [sub_eq_add_neg] using h.add h'.neg

lemma mono {k' : ℕ} (h : UniNeck k δ R q) (hk : k' ≤ k) (hδ' : 0 ≤ δ') (hd : δ' ≤ δ) :
    UniNeck k' δ' R q := fun A hA => (h A hA).mono hk hδ' hd

lemma congr (h : UniNeck k δ R q) (e : ∀ i x, x.1 ∈ Icc 1 (R i / 2 + 2) → q i x = q' i x) :
    UniNeck k δ R q' := fun A hA => (h A hA).congr fun i x => by
  by_cases hx : x.1 ∈ Icc 1 (R i / 2 + 2)
  · rw [e i x hx]
  · rw [hA.zero_of (neckInd_of_notMem hx), zero_smul, zero_smul]

/-- **Matrices with bounds `e^{-ρ|s|} + e^{-ρ|R - s|}` improve the weight by `ρ`.** -/
theorem mul [FiniteDimensional ℝ V] (hR : ∀ i, 8 ≤ R i) (h : UniNeck k δ R q) (hρ : 0 ≤ ρ)
    (hδ' : 0 ≤ δ') (hd : δ' ≤ δ + ρ) {B : ι → ℝ × ℝ → V →L[ℝ] W} (hB : UniSmooth (neckWt ρ R) B) :
    UniNeck k δ' R fun i x => B i x (q i x) := fun A hA => by
  obtain ⟨χ, hχ, hχ1⟩ := exists_slab R (-1) 3
  have hB' := hχ.bilin hB (fun _ _ => neckInd_nonneg _ _ _ _) (fun _ _ => neckWt_nonneg _ _)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (V →L[ℝ] W) →L[ℝ] (V →L[ℝ] W))
  refine ((h A hA).mul hδ' hB' (fun _ _ => mul_nonneg (neckInd_nonneg _ _ _ _)
    (neckWt_nonneg _ _)) (K := 1 + Real.exp (6 * ρ)) fun i x => ?_).congr fun i x => ?_
  · by_cases hx : x.1 ∈ Icc (-1) (R i / 2 + 3)
    · rw [neckInd_of_mem hx, one_mul]
      calc neckWt ρ R i x * wt δ' x ≤ (1 + Real.exp (6 * ρ)) * wt (-ρ) x * wt δ' x :=
            mul_le_mul_of_nonneg_right (neckWt_le_wt hρ hR hx) (wt_pos _ _).le
        _ = (1 + Real.exp (6 * ρ)) * (wt (-ρ) x * wt δ' x) := by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [wt, wt, wt, ← Real.exp_add]
            exact Real.exp_le_exp.2 (by nlinarith [abs_nonneg x.1])
    · rw [neckInd_of_notMem hx, zero_mul, zero_mul]
      exact mul_nonneg (by positivity) (wt_pos _ _).le
  · change (χ i x • B i x) (A i x • q i x) = A i x • B i x (q i x)
    by_cases hx : x.1 ∈ Icc 1 (R i / 2 + 2)
    · rw [hχ1 i x ⟨by linarith [hx.1], by linarith [hx.2]⟩, one_smul, map_smul]
    · rw [hA.zero_of (neckInd_of_notMem hx)]; simp

lemma _root_.GWMemoir.General.UniSmooth.to_neckWt {B : ι → ℝ × ℝ → V}
    (hB : UniSmooth (fun _ _ => 1) B) : UniSmooth (neckWt 0 R) B :=
  hB.mono (fun _ _ => zero_le_one) (K := 1) fun i x => by simp [neckWt, wt]

/-- Matrices with bounds independent of the family. -/
theorem mul_one [FiniteDimensional ℝ V] (hR : ∀ i, 8 ≤ R i) (h : UniNeck k δ R q) (hδ : 0 ≤ δ)
    {B : ι → ℝ × ℝ → V →L[ℝ] W} (hB : UniSmooth (fun _ _ => 1) B) :
    UniNeck k δ R fun i x => B i x (q i x) :=
  h.mul hR le_rfl hδ (by simp) hB.to_neckWt

/-- Scalar functions with bounds independent of the family. -/
theorem smul_one (h : UniNeck k δ R q) {B : ι → ℝ × ℝ → ℝ} (hB : UniSmooth (fun _ _ => 1) B) :
    UniNeck k δ R fun i x => B i x • q i x := fun A hA =>
  (h _ (hA.mul hB)).congr fun i x => mul_smul _ _ _

/-- **Functions given at the end `s = 0`.** -/
theorem _root_.GWMemoir.General.UniCyl.toNeck [FiniteDimensional ℝ V] (hδ : 0 ≤ δ)
    (h : UniCyl k δ q) : UniNeck k δ R q := fun _ hA =>
  h.smul hδ hA (fun _ _ => neckInd_nonneg _ _ _ _) (K := 1) fun i x => by
    refine mul_le_mul_of_nonneg_right ?_ (wt_pos _ _).le
    exact indicator_le_self' (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) x.1

/-- **Functions given at the end `s = R`.** -/
theorem _root_.GWMemoir.General.UniCyl.toNeck_refl [FiniteDimensional ℝ V] (hR : ∀ i, 8 ≤ R i)
    (hδ : 0 ≤ δ) (h : UniCyl k δ q) (ϑ : ι → ℝ) :
    UniNeck k δ R fun i x => q i ((R i, ϑ i) - x) := fun A hA => by
  refine (h.smul_affine hδ (Or.inr rfl) (fun i => (R i, ϑ i)) hA (fun _ _ => neckInd_nonneg _ _ _ _)
    (K := Real.exp (4 * δ)) fun i x => ?_).congr fun i x => by simp [sub_eq_add_neg]
  by_cases hx : x.1 ∈ Icc 1 (R i / 2 + 2)
  · rw [neckInd_of_mem hx, one_mul, wt, wt, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := hR i
    have h2 : |x.1| ≤ |((R i, ϑ i) + (-1 : ℝ) • x).1| + 4 := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, neg_one_mul]
      rw [abs_of_nonneg (zero_le_one.trans hx.1), abs_of_nonneg (by linarith [hx.2])]
      linarith [hx.2]
    nlinarith
  · rw [neckInd_of_notMem hx, zero_mul]
    exact mul_nonneg (Real.exp_pos _).le (wt_pos _ _).le

/-- **Smooth functions with bounds `e^{-ρ|s|} + e^{-ρ|R - s|}`** on the neck, `ρ > δ`. -/
theorem of_smooth' (hR : ∀ i, 8 ≤ R i) (hδ : 0 ≤ δ) (hρ : δ < ρ) {w : ι → ℝ × ℝ → ℝ}
    (hw : ∀ i x, 0 ≤ w i x) (h : UniSmooth w q) {K' : ℝ}
    (hK' : ∀ i x, x.1 ∈ Icc 1 (R i / 2 + 2) → w i x ≤ K' * neckWt ρ R i x) :
    UniNeck k δ R q := fun A hA => by
  have h' : UniSmooth (fun i x => neckInd R 1 2 i x * neckWt ρ R i x) fun i x => A i x • q i x := by
    refine (hA.bilin h (fun _ _ => neckInd_nonneg _ _ _ _) hw
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V)).mono (fun _ _ =>
        mul_nonneg (neckInd_nonneg _ _ _ _) (hw _ _)) (K := K') fun i x => ?_
    by_cases hx : x.1 ∈ Icc 1 (R i / 2 + 2)
    · rw [neckInd_of_mem hx, one_mul, one_mul]; exact hK' i x hx
    · rw [neckInd_of_notMem hx]; simp
  set K := 1 + Real.exp (6 * ρ) with hK
  have hK0 : 0 ≤ K := by positivity
  have hL := memLp_wt_neg (δ := ρ - δ) (by linarith)
  have hle : ∀ i x, ‖wt δ x * (neckInd R 1 2 i x * neckWt ρ R i x)‖ ≤ K * ‖wt (-(ρ - δ)) x‖ :=
    fun i x => by
      rw [Real.norm_of_nonneg (mul_nonneg (wt_pos _ _).le (mul_nonneg (neckInd_nonneg _ _ _ _)
        (neckWt_nonneg _ _))), Real.norm_of_nonneg (wt_pos _ _).le]
      by_cases hx : x.1 ∈ Icc 1 (R i / 2 + 2)
      · rw [neckInd_of_mem hx, one_mul]
        have h1 := neckWt_le_wt (by linarith) hR
          (show x.1 ∈ Icc (-1) (R i / 2 + 3) from ⟨by linarith [hx.1], by linarith [hx.2]⟩) (ρ := ρ)
        calc wt δ x * neckWt ρ R i x ≤ wt δ x * (K * wt (-ρ) x) :=
              mul_le_mul_of_nonneg_left h1 (wt_pos _ _).le
          _ = K * (wt δ x * wt (-ρ) x) := by ring
          _ = _ := by rw [wt, wt, wt, ← Real.exp_add]; congr 2; ring
      · rw [neckInd_of_notMem hx, zero_mul, mul_zero]
        exact mul_nonneg hK0 (wt_pos _ _).le
  have hm : ∀ i, AEStronglyMeasurable
      (fun x : ℝ × ℝ => wt δ x * (neckInd R 1 2 i x * neckWt ρ R i x)) cyl := fun i => by
    refine (continuous_wt δ).aestronglyMeasurable.mul (AEStronglyMeasurable.mul ?_ ?_)
    · exact ((measurable_const.indicator measurableSet_Icc).comp measurable_fst).aestronglyMeasurable
    · unfold neckWt
      exact ((continuous_wt _).add (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_fst).abs))).aestronglyMeasurable
  refine UniCyl.of_smooth hδ (fun _ _ => mul_nonneg (neckInd_nonneg _ _ _ _) (neckWt_nonneg _ _))
    (C := K * (eLpNorm (wt (-(ρ - δ))) 2 cyl).toReal) (fun i => ⟨hL.of_le_mul (hm i)
      (Eventually.of_forall (hle i)), ?_⟩) h'
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall (hle i)) 2).trans ?_
  rw [ENNReal.ofReal_mul hK0, ENNReal.ofReal_toReal hL.eLpNorm_ne_top]

theorem of_smooth (hR : ∀ i, 8 ≤ R i) (hδ : 0 ≤ δ) (hρ : δ < ρ) (h : UniSmooth (neckWt ρ R) q) :
    UniNeck k δ R q :=
  of_smooth' hR hδ hρ (fun _ _ => neckWt_nonneg _ _) h (K' := 1) fun _ _ _ => (one_mul _).ge

/-- **Constants of size `e^{-δR/2}`**, `δ > 0`. -/
theorem of_const (hδ : 0 < δ) {d : ι → V} {C : ℝ}
    (hd : ∀ i, ‖d i‖ ≤ C * Real.exp (-δ * (R i / 2))) : UniNeck k δ R fun i _ => d i :=
  fun A hA => by
  have h' : UniSmooth (fun i x => neckInd R 1 2 i x * Real.exp (-δ * (R i / 2)))
      fun i x => A i x • d i := by
    refine ⟨fun i => (hA.smooth i).smul contDiff_const, fun i s t => by simp only [hA.per],
      fun n => ?_⟩
    obtain ⟨B, hB0, hB⟩ := UniSmooth.bound' hA (fun _ _ => neckInd_nonneg _ _ _ _) n
    refine ⟨B * |C|, fun i x => ?_⟩
    have h1 := ((ContinuousLinearMap.id ℝ ℝ).smulRight (d i)).norm_iteratedFDeriv_comp_left
      ((hA.smooth i).contDiffAt (x := x)) (n := n) (by exact_mod_cast le_top)
    have h2 : ‖(ContinuousLinearMap.id ℝ ℝ).smulRight (d i)‖ ≤ |C| * Real.exp (-δ * (R i / 2)) := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      refine (mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans ?_
      exact (hd i).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    refine h1.trans ((mul_le_mul h2 (hB i x) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_))
    ring
  have hL := memLp_wt_neg (δ := δ) hδ
  have hsh : ∀ i, MeasurePreserving (Neck.shT (R i / 2) 0) cyl cyl := fun i =>
    Neck.measurePreserving_shT _ _
  have hle : ∀ i x, ‖wt δ x * (neckInd R 1 2 i x * Real.exp (-δ * (R i / 2)))‖ ≤
      Real.exp (4 * δ) * ‖(wt (-δ) ∘ Neck.shT (R i / 2) 0) x‖ := fun i x => by
    rw [Real.norm_of_nonneg (mul_nonneg (wt_pos _ _).le (mul_nonneg (neckInd_nonneg _ _ _ _)
      (Real.exp_pos _).le)), comp_apply, Real.norm_of_nonneg (wt_pos _ _).le]
    by_cases hx : x.1 ∈ Icc 1 (R i / 2 + 2)
    · rw [neckInd_of_mem hx, one_mul]
      simp only [wt, Neck.shT, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : |x.1 - R i / 2| ≤ R i / 2 - x.1 + 4 := by
        rcases le_total x.1 (R i / 2) with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith [hx.2]
      rw [abs_of_nonneg (zero_le_one.trans hx.1)]
      nlinarith
    · rw [neckInd_of_notMem hx, zero_mul, mul_zero]
      exact mul_nonneg (Real.exp_pos _).le (wt_pos _ _).le
  refine UniCyl.of_smooth hδ.le (fun _ _ => mul_nonneg (neckInd_nonneg _ _ _ _) (Real.exp_pos _).le)
    (C := Real.exp (4 * δ) * (eLpNorm (wt (-δ)) 2 cyl).toReal) (fun i =>
      ⟨(hL.comp_measurePreserving (hsh i)).of_le_mul ?_ (Eventually.of_forall (hle i)), ?_⟩) h'
  · refine (continuous_wt δ).aestronglyMeasurable.mul (AEStronglyMeasurable.mul ?_
      aestronglyMeasurable_const)
    exact ((measurable_const.indicator measurableSet_Icc).comp measurable_fst).aestronglyMeasurable
  · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall (hle i)) 2).trans ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal hL.eLpNorm_ne_top,
      eLpNorm_comp_measurePreserving hL.1 (hsh i)]

/-- **The values in the middle of the neck** are `O(e^{-δR/2})`. -/
theorem exists_mid [FiniteDimensional ℝ V] (hR : ∀ i, 8 ≤ R i) (hk : 2 ≤ k) (hδ : 0 ≤ δ)
    (h : UniNeck k δ R q) :
    ∃ C, 0 ≤ C ∧ ∀ i t, ‖q i (R i / 2, t)‖ ≤ C * Real.exp (-δ * (R i / 2)) := by
  obtain ⟨χ, hχ, hχ1⟩ := exists_slab R 1 2
  obtain ⟨C, hC⟩ := (h χ hχ).exists_sup hk hδ
  refine ⟨max C 0, le_max_right _ _, fun i t => ?_⟩
  have h1 := hC i (R i / 2, t)
  have h8 := hR i
  have h2 : |R i / 2| = R i / 2 := abs_of_nonneg (by linarith)
  rw [hχ1 i _ ⟨by simp only; linarith, by simp only; linarith⟩, one_smul] at h1
  simp only [wt, h2] at h1
  have h3 : ‖q i (R i / 2, t)‖ = ‖q i (R i / 2, t)‖ * Real.exp (δ * (R i / 2)) *
      Real.exp (-δ * (R i / 2)) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  rw [h3]
  exact mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) (Real.exp_pos _).le

/-- The partial derivatives. -/
theorem fderiv_dir [FiniteDimensional ℝ V] (hk : 2 ≤ k) (hδ : 0 ≤ δ) (h : UniNeck (k + 1) δ R q)
    (hq : ∀ i, Differentiable ℝ (q i)) {v : ℝ × ℝ} (hv : v = (1, 0) ∨ v = (0, 1)) :
    UniNeck k δ R fun i x => fderiv ℝ (q i) x v := fun A hA => by
  have h1 : UniCyl k δ fun i x => fderiv ℝ (fun y => A i y • q i y) x v := by
    rcases hv with rfl | rfl
    · exact (h A hA).fderiv_s hk
    · exact (h A hA).fderiv_t hk
  have h2 := (h _ (hA.fderiv v)).mono (Nat.le_succ k) hδ le_rfl
  refine (h1.sub h2).congr fun i x => ?_
  rw [fderiv_fun_smul ((hA.smooth i).differentiable (by simp) x) (hq i x)]
  simp

end UniNeck

end GWMemoir.General
