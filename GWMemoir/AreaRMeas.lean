import GWMemoir.ChartChange

/-!
# Changes of variables of the half-cylinder: the operators on `L²(ℝ × S¹)`

A change of variables of the half-cylinder `{s ≥ s₁}` is a smooth map `Φ` of the plane with
`Φ(s, t + 1) = Φ(s, t) + (0, 1)`, injective on the half-plane `H = {s ≥ s₁}` with
`|det DΦ| ≥ c > 0` there (`AreaR.Chg`).  On the cylinder a function is read through its
`1`-periodic extension `f ∘ red`, `red(s, t) = (s, t + 1 - ⌈t⌉)` with `t + 1 - ⌈t⌉ ∈ (0, 1]`.

* `AreaR.Chg.map_le_smul_cyl`: the push-forward of Lebesgue measure on `H ∩ (ℝ × (0, 1])`
  under `red ∘ Φ` is at most `(2N/c) · cyl`, where `Φ(H ∩ (ℝ × (0,1]))` lies in `ℝ × (-N, N]`.
* `AreaR.Chg.compMul b`: for `b` continuous and bounded with `tsupport b ⊆ H`, the operator
  `f ↦ b · (f ∘ red ∘ Φ)` on `L²(ℝ × S¹)`; it is well defined on classes and bounded.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace AreaR

/-! ## 1. The reduction to the fundamental strip -/

/-- `red(s, t) = (s, t + 1 - ⌈t⌉)`, with second coordinate in `(0, 1]`. -/
def red (x : ℝ × ℝ) : ℝ × ℝ := (x.1, x.2 + 1 - ⌈x.2⌉)

lemma red_fst (x : ℝ × ℝ) : (red x).1 = x.1 := rfl

lemma red_snd_mem (x : ℝ × ℝ) : (red x).2 ∈ Ioc (0 : ℝ) 1 := by
  simp only [red, mem_Ioc]
  constructor
  · linarith [Int.ceil_lt_add_one x.2]
  · linarith [Int.le_ceil x.2]

lemma red_of_mem {x : ℝ × ℝ} (hx : x.2 ∈ Ioc (0 : ℝ) 1) : red x = x := by
  have h : ⌈x.2⌉ = 1 := Int.ceil_eq_iff.2 ⟨by simpa using hx.1, by simpa using hx.2⟩
  simp [red, h]

lemma red_add_int (x : ℝ × ℝ) (n : ℤ) : red (x + (0, (n : ℝ))) = red x := by
  simp only [red, Prod.fst_add, Prod.snd_add, add_zero, Int.ceil_add_intCast, Int.cast_add]
  ring_nf

lemma measurable_red : Measurable red :=
  measurable_fst.prodMk ((measurable_snd.add_const 1).sub
    ((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp (Int.measurable_ceil.comp
      measurable_snd)))

/-- `1`-periodic functions in `t`. -/
def IsPer (f : ℝ × ℝ → ℝ) : Prop := ∀ s t, f (s, t + 1) = f (s, t)

lemma IsPer.comp_red {f : ℝ × ℝ → ℝ} (hf : IsPer f) (x : ℝ × ℝ) : f (red x) = f x := by
  have hp : Function.Periodic (fun t => f (x.1, t)) 1 := fun t => hf x.1 t
  have h := hp.sub_int_mul_eq (x := x.2) (⌈x.2⌉ - 1)
  simp only [mul_one, Int.cast_sub, Int.cast_one] at h
  have e : x.2 - (↑⌈x.2⌉ - 1) = x.2 + 1 - ⌈x.2⌉ := by ring
  rw [e] at h
  exact h

lemma isPer_test {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) : IsPer φ := hφ.periodic

/-! ## 2. The data -/

/-- **A change of variables of the half-cylinder `{s ≥ s₁}`.** -/
structure Chg where
  Φ : ℝ × ℝ → ℝ × ℝ
  smooth : ContDiff ℝ ∞ Φ
  equiv : ∀ s t, Φ (s, t + 1) = Φ (s, t) + (0, 1)
  s₁ : ℝ
  injOn : InjOn Φ {x | s₁ ≤ x.1}
  c : ℝ
  c_pos : 0 < c
  det : ∀ x : ℝ × ℝ, s₁ ≤ x.1 → c ≤ |(fderiv ℝ Φ x).det|
  N : ℕ
  tRange : ∀ x : ℝ × ℝ, s₁ ≤ x.1 → x.2 ∈ Ioc (0 : ℝ) 1 → (Φ x).2 ∈ Ioc (-(N : ℝ)) N
  M : ℝ
  sShift : ∀ x : ℝ × ℝ, s₁ ≤ x.1 → |(Φ x).1 - x.1| ≤ M
  bdd : ∀ m : ℕ, 1 ≤ m → ∃ C, ∀ x : ℝ × ℝ, s₁ ≤ x.1 → ‖iteratedFDeriv ℝ m Φ x‖ ≤ C

namespace Chg

variable (D : Chg)

/-- The half-plane `H = {s ≥ s₁}`. -/
def Hs : Set (ℝ × ℝ) := {x | D.s₁ ≤ x.1}

/-- `K = H ∩ (ℝ × (0, 1])`. -/
def K : Set (ℝ × ℝ) := D.Hs ∩ univ ×ˢ Ioc 0 1

/-- The reading `red ∘ Φ`. -/
def ψ (x : ℝ × ℝ) : ℝ × ℝ := red (D.Φ x)

lemma isClosed_Hs : IsClosed D.Hs := isClosed_le continuous_const continuous_fst

lemma measurableSet_Hs : MeasurableSet D.Hs := D.isClosed_Hs.measurableSet

lemma measurableSet_K : MeasurableSet D.K :=
  D.measurableSet_Hs.inter (MeasurableSet.univ.prod measurableSet_Ioc)

lemma continuous_Φ : Continuous D.Φ := D.smooth.continuous

lemma measurable_ψ : Measurable D.ψ := measurable_red.comp D.continuous_Φ.measurable

lemma ψ_fst (x : ℝ × ℝ) : (D.ψ x).1 = (D.Φ x).1 := rfl

/-- `Φ(x + (0, n)) = Φ(x) + (0, n)`. -/
lemma Φ_add_nat (x : ℝ × ℝ) : ∀ n : ℕ, D.Φ (x + (0, (n : ℝ))) = D.Φ x + (0, (n : ℝ))
  | 0 => by rw [Nat.cast_zero, Prod.mk_zero_zero, add_zero, add_zero]
  | n + 1 => by
    have h := D.equiv x.1 (x.2 + n)
    have e1 : x + (0, ((n + 1 : ℕ) : ℝ)) = (x.1, x.2 + n + 1) := by
      ext <;> simp; ring
    have e2 : (x.1, x.2 + n) = x + (0, (n : ℝ)) := by ext <;> simp
    rw [e1, h, e2, Φ_add_nat x n]
    ext <;> simp; ring

/-- For periodic `f`, `f ∘ ψ = f ∘ Φ`. -/
lemma per_comp_ψ {f : ℝ × ℝ → ℝ} (hf : IsPer f) (x : ℝ × ℝ) : f (D.ψ x) = f (D.Φ x) :=
  hf.comp_red _

/-! ## 3. The change of variables -/

/-- The constant of the change of variables. -/
def C : ℝ≥0∞ := ENNReal.ofReal D.c⁻¹ * (2 * D.N)

lemma C_ne_top : D.C ≠ (⊤ : ℝ≥0∞) :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp [ENNReal.mul_eq_top])

/-- The push-forward of Lebesgue measure on `K` under `ψ`. -/
def ν : Measure (ℝ × ℝ) := ((volume : Measure (ℝ × ℝ)).restrict D.K).map D.ψ

/-- The strip `ℝ × (n, n + 1]`. -/
def strip (n : ℤ) : Set (ℝ × ℝ) := univ ×ˢ Ioc (n : ℝ) (n + 1)

lemma strip_inter_red (n : ℤ) (S : Set (ℝ × ℝ)) :
    strip n ∩ red ⁻¹' S = (fun x => x + (0, -(n : ℝ))) ⁻¹' (strip 0 ∩ S) := by
  ext x
  simp only [strip, mem_inter_iff, mem_prod, mem_univ, true_and, mem_Ioc, mem_preimage,
    Prod.snd_add, Int.cast_zero, zero_add]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hm : (x + (0, -(n : ℝ))).2 ∈ Ioc (0 : ℝ) 1 := by
      simp only [Prod.snd_add, mem_Ioc]; constructor <;> linarith
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [← red_of_mem hm]
    have := red_add_int (x + (0, -(n : ℝ))) n
    rw [show x + (0, -(n : ℝ)) + (0, (n : ℝ)) = x by ext <;> simp] at this
    rw [← this]; exact h3
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hm : (x + (0, -(n : ℝ))).2 ∈ Ioc (0 : ℝ) 1 := by
      simp only [Prod.snd_add, mem_Ioc]; constructor <;> linarith
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    have := red_add_int (x + (0, -(n : ℝ))) n
    rw [show x + (0, -(n : ℝ)) + (0, (n : ℝ)) = x by ext <;> simp, red_of_mem hm] at this
    rw [this]; exact h3

lemma volume_strip_inter_red (n : ℤ) {S : Set (ℝ × ℝ)} :
    volume (strip n ∩ red ⁻¹' S) = cyl S := by
  rw [strip_inter_red, measure_preimage_add_right]
  rw [cyl_eq_vol_restrict]
  by_cases hS : MeasurableSet S
  · rw [Measure.restrict_apply hS, inter_comm]; simp [strip]
  · rw [Measure.restrict_apply' (MeasurableSet.univ.prod measurableSet_Ioc), inter_comm]
    simp [strip]

lemma volume_band_le (S : Set (ℝ × ℝ)) :
    volume ((univ ×ˢ Ioc (-(D.N : ℝ)) D.N) ∩ red ⁻¹' S) ≤ (2 * D.N) * cyl S := by
  have hcov : (univ ×ˢ Ioc (-(D.N : ℝ)) D.N) ∩ red ⁻¹' S ⊆
      ⋃ n ∈ Finset.Ico (-(D.N : ℤ)) D.N, strip n ∩ red ⁻¹' S := by
    rintro x ⟨⟨-, h1, h2⟩, h3⟩
    refine mem_iUnion₂.2 ⟨⌈x.2⌉ - 1, ?_, ⟨⟨mem_univ _, ?_, ?_⟩, h3⟩⟩
    · rw [Finset.mem_Ico]
      constructor
      · have : -(D.N : ℝ) < x.2 := h1
        have h4 : -(D.N : ℤ) < ⌈x.2⌉ := by
          rw [Int.lt_ceil]; exact_mod_cast this
        omega
      · have h4 : ⌈x.2⌉ ≤ (D.N : ℤ) := by rw [Int.ceil_le]; exact_mod_cast h2
        omega
    · push_cast; linarith [Int.ceil_lt_add_one x.2]
    · push_cast; linarith [Int.le_ceil x.2]
  calc volume ((univ ×ˢ Ioc (-(D.N : ℝ)) D.N) ∩ red ⁻¹' S)
      ≤ volume (⋃ n ∈ Finset.Ico (-(D.N : ℤ)) D.N, strip n ∩ red ⁻¹' S) := measure_mono hcov
    _ ≤ ∑ n ∈ Finset.Ico (-(D.N : ℤ)) D.N, volume (strip n ∩ red ⁻¹' S) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _n ∈ Finset.Ico (-(D.N : ℤ)) D.N, cyl S := by
        simp_rw [volume_strip_inter_red]
    _ = (2 * D.N) * cyl S := by
        rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
        congr 1
        have : ((D.N : ℤ) - -(D.N : ℤ)).toNat = 2 * D.N := by omega
        rw [this]; push_cast; ring

/-- **`ψ_*(vol|_K) ≤ C · cyl`**. -/
theorem map_le_smul_cyl : D.ν ≤ D.C • cyl := by
  rw [Measure.le_iff]
  intro S hS
  rw [ν, Measure.map_apply D.measurable_ψ hS, Measure.smul_apply, smul_eq_mul]
  have hK := D.measurableSet_K
  set T : Set (ℝ × ℝ) := red ⁻¹' S with hT
  have hTm : MeasurableSet T := measurable_red hS
  have h1 : ((volume : Measure (ℝ × ℝ)).restrict D.K) (D.ψ ⁻¹' S) =
      ∫⁻ x in D.K, T.indicator 1 (D.Φ x) := by
    rw [← lintegral_indicator_one (D.measurable_ψ hS)]
    rfl
  have hder : ∀ x ∈ D.K, HasFDerivWithinAt D.Φ (fderiv ℝ D.Φ x) D.K x := fun x _ =>
    ((D.smooth.differentiable (by simp)) x).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn D.Φ D.K := D.injOn.mono inter_subset_left
  have h2 : ∫⁻ x in D.K, T.indicator 1 (D.Φ x) ≤
      ∫⁻ x in D.K, ENNReal.ofReal D.c⁻¹ *
        (ENNReal.ofReal |(fderiv ℝ D.Φ x).det| * T.indicator 1 (D.Φ x)) := by
    refine setLIntegral_mono' hK fun x hx => ?_
    rw [← mul_assoc]
    refine le_mul_of_one_le_left (by simp) ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 D.c_pos.le)]
    refine ENNReal.one_le_ofReal.2 ?_
    rw [inv_mul_eq_div, le_div_iff₀ D.c_pos, one_mul]
    exact D.det x hx.1
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hK hder hinj] at h2
  have h3 : ∫⁻ y in D.Φ '' D.K, T.indicator 1 y ≤ (2 * D.N) * cyl S := by
    rw [lintegral_indicator_one hTm, Measure.restrict_apply hTm]
    refine (measure_mono ?_).trans (D.volume_band_le S)
    rintro _ ⟨hy, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨mem_univ _, D.tRange x hx.1 hx.2.2⟩, hy⟩
  rw [h1]
  refine h2.trans ?_
  rw [C, mul_assoc]
  gcongr

lemma ν_ac : D.ν ≪ cyl := Measure.absolutelyContinuous_of_le_smul D.map_le_smul_cyl

lemma ae_strip : ∀ᵐ x ∂cyl, x ∈ (univ ×ˢ Ioc (0 : ℝ) 1 : Set (ℝ × ℝ)) := by
  rw [cyl_eq_vol_restrict]
  exact ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)

/-- Almost everywhere equal functions agree almost everywhere on `H` after composing with `ψ`. -/
lemma comp_ae {f f' : ℝ × ℝ → ℝ} (h : f =ᵐ[cyl] f') :
    ∀ᵐ x ∂cyl, x ∈ D.Hs → f (D.ψ x) = f' (D.ψ x) := by
  have h1 : ∀ᵐ y ∂D.ν, f y = f' y := D.ν_ac h
  have h2 : ∀ᵐ x ∂((volume : Measure (ℝ × ℝ)).restrict D.K), f (D.ψ x) = f' (D.ψ x) :=
    ae_of_ae_map D.measurable_ψ.aemeasurable h1
  rw [ae_restrict_iff' D.measurableSet_K] at h2
  have h3 := Measure.AbsolutelyContinuous.ae_le
    (Measure.absolutelyContinuous_of_le cyl_le_vol) h2
  filter_upwards [h3, ae_strip] with x hx hs hH using hx ⟨hH, hs⟩

/-! ## 4. The operators `f ↦ b · (f ∘ ψ)` on `L²` -/

variable {D}

/-- Coefficients: continuous, bounded, supported in `H`. -/
def CB (D : Chg) (b : ℝ × ℝ → ℝ) : Prop :=
  Continuous b ∧ tsupport b ⊆ D.Hs ∧ ∃ B, 0 ≤ B ∧ ∀ x, |b x| ≤ B

lemma eq_zero_off {b : ℝ × ℝ → ℝ} (hb : tsupport b ⊆ D.Hs) {x : ℝ × ℝ} (hx : x ∉ D.Hs) :
    b x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hb h)

lemma comp_congr {b : ℝ × ℝ → ℝ} (hb : tsupport b ⊆ D.Hs) {f f' : ℝ × ℝ → ℝ}
    (h : f =ᵐ[cyl] f') :
    (fun x => b x * f (D.ψ x)) =ᵐ[cyl] fun x => b x * f' (D.ψ x) := by
  filter_upwards [D.comp_ae h] with x hx
  by_cases hK : x ∈ D.Hs
  · rw [hx hK]
  · simp [eq_zero_off hb hK]

lemma aesm_comp {b : ℝ × ℝ → ℝ} (hbc : Continuous b) (hb : tsupport b ⊆ D.Hs)
    {f : ℝ × ℝ → ℝ} (hf : AEStronglyMeasurable f cyl) :
    AEStronglyMeasurable (fun x => b x * f (D.ψ x)) cyl := by
  refine ⟨fun x => b x * hf.mk f (D.ψ x), hbc.stronglyMeasurable.mul
    (hf.stronglyMeasurable_mk.comp_measurable D.measurable_ψ), comp_congr hb hf.ae_eq_mk⟩

lemma cyl_restrict_Hs : cyl.restrict D.Hs = (volume : Measure (ℝ × ℝ)).restrict D.K := by
  rw [cyl_eq_vol_restrict, Measure.restrict_restrict D.measurableSet_Hs]
  rfl

/-- `‖b · (f ∘ ψ)‖_{L²} ≤ B C^{1/2} ‖f‖_{L²}`. -/
lemma eLpNorm_comp_le {b : ℝ × ℝ → ℝ} (hb : tsupport b ⊆ D.Hs) {B : ℝ}
    (hB : ∀ x, |b x| ≤ B) {f : ℝ × ℝ → ℝ} (hf : AEStronglyMeasurable f cyl) :
    eLpNorm (fun x => b x * f (D.ψ x)) 2 cyl ≤
      ENNReal.ofReal B * (D.C ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm f 2 cyl) := by
  have hsupp : (Function.support fun x => b x * f (D.ψ x)) ⊆ D.Hs := fun x hx => by
    by_contra hK
    exact hx (by simp [eq_zero_off hb hK])
  rw [← eLpNorm_restrict_eq_of_support_subset hsupp, cyl_restrict_Hs]
  have h2 : eLpNorm (fun x => b x * f (D.ψ x)) 2 ((volume : Measure (ℝ × ℝ)).restrict D.K) ≤
      ENNReal.ofReal B * eLpNorm (f ∘ D.ψ) 2 ((volume : Measure (ℝ × ℝ)).restrict D.K) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _)) 2
  have h3 : eLpNorm (f ∘ D.ψ) 2 ((volume : Measure (ℝ × ℝ)).restrict D.K) =
      eLpNorm f 2 D.ν :=
    (eLpNorm_map_measure (hf.mono_ac D.ν_ac) D.measurable_ψ.aemeasurable).symm
  have h4 : eLpNorm f 2 D.ν ≤ eLpNorm f 2 (D.C • cyl) := eLpNorm_mono_measure _ D.map_le_smul_cyl
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num), smul_eq_mul] at h4
  calc _ ≤ _ := h2
    _ ≤ _ := by rw [h3]; gcongr

lemma memLp_comp {b : ℝ × ℝ → ℝ} (hb : D.CB b) {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 cyl) :
    MemLp (fun x => b x * f (D.ψ x)) 2 cyl := by
  obtain ⟨hbc, hbs, B, -, hB⟩ := hb
  refine ⟨aesm_comp hbc hbs hf.1, (eLpNorm_comp_le hbs hB hf.1).trans_lt ?_⟩
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ?_ hf.2)
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) D.C_ne_top

variable (D) in
open Classical in
/-- The constant of `compMul`. -/
def cB (b : ℝ × ℝ → ℝ) : ℝ := if h : D.CB b then
  h.2.2.choose * (D.C ^ (1 / (2 : ℝ≥0∞)).toReal).toReal else 0

variable (D) in
open Classical in
/-- **`f ↦ b · (f ∘ red ∘ Φ)` on `L²(ℝ × S¹)`**, for `b` continuous, bounded, supported in `H`
(and `0` otherwise). -/
def compMul (b : ℝ × ℝ → ℝ) : Lp ℝ 2 cyl →L[ℝ] Lp ℝ 2 cyl :=
  if h : D.CB b then
    LinearMap.mkContinuous
      { toFun := fun f => (memLp_comp h (Lp.memLp f)).toLp _
        map_add' := fun f g => by
          rw [← MemLp.toLp_add]
          apply (MemLp.toLp_eq_toLp_iff _ _).2
          filter_upwards [comp_congr h.2.1 (Lp.coeFn_add f g)] with x hx
          simp only [hx, Pi.add_apply, mul_add]
        map_smul' := fun r f => by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
          apply (MemLp.toLp_eq_toLp_iff _ _).2
          filter_upwards [comp_congr h.2.1 (Lp.coeFn_smul r f)] with x hx
          simp only [hx, Pi.smul_apply, smul_eq_mul]; ring }
      (D.cB b) (fun f => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [cB, dif_pos h, Lp.norm_toLp]
        obtain ⟨hB0, hB⟩ := h.2.2.choose_spec
        have := eLpNorm_comp_le h.2.1 hB (Lp.aestronglyMeasurable f)
        have hne : ENNReal.ofReal h.2.2.choose *
            (D.C ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm f 2 cyl) ≠ (⊤ : ℝ≥0∞) :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) D.C_ne_top) (Lp.eLpNorm_ne_top f))
        refine (ENNReal.toReal_mono hne this).trans_eq ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0, ← Lp.norm_def]
        ring)
  else 0

lemma coeFn_compMul {b : ℝ × ℝ → ℝ} (hb : D.CB b) (f : Lp ℝ 2 cyl) :
    D.compMul b f =ᵐ[cyl] fun x => b x * f (D.ψ x) := by
  rw [compMul, dif_pos hb]
  exact MemLp.coeFn_toLp (memLp_comp hb (Lp.memLp f))

end Chg

end AreaR

end GWMemoir
