import GWMemoir.ChartChange

/-!
# Theorem 2.55, part 1: explicit bounds for `u ↦ b · (u ∘ ψ)` on `H^{k,δ}(ℝ × S¹)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.55, p. 56.

The operator `u ↦ a · (u ∘ ψ)` of `GWMemoir.ChartChange` (for `ψ` injective with invertible
derivative on a compact `K` in the open strip, `tsupport a ⊆ K`) is bounded on every
`H^{k,δ}`; its bound there is not explicit.  For a family `ψ_v` the bound has to be uniform
near every parameter, so this file makes it explicit:

* `rp255_map_le`: `ψ_*(vol|_K) ≤ c⁻¹ · cyl` whenever `c ≤ |det Dψ|` on `K`;
* `rp255_norm_compMul_le`: `‖b · (f ∘ ψ)‖_{L²} ≤ B κ(c) ‖f‖_{L²}` for `|b| ≤ B`, with
  `κ(c) = (c⁻¹)^{1/2}`;
* `rp255_norm_evL_le`, `rp255_norm_op_le`: the bound of the operator on `H^{k,δ}` by the number
  of terms of the chain rule, a common bound `B` of their coefficients, and `κ(c)`;
* `rp255_op_add`, `rp255_op_smul`, `rp255_op_zero_coef`: the operator is linear in the
  coefficient `a`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.Reparam255

open GWMemoir.ChartChange

/-! ## 1. The change of variables with an explicit constant -/

/-- The constant `κ(c) = (c⁻¹)^{1/2}` of the `L²` bound. -/
def rp255_κ (c : ℝ) : ℝ := (ENNReal.ofReal c⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal).toReal

lemma rp255_κ_nonneg (c : ℝ) : 0 ≤ rp255_κ c := ENNReal.toReal_nonneg

lemma rp255_κ_antitone {c c' : ℝ} (hc : 0 < c) (h : c ≤ c') : rp255_κ c' ≤ rp255_κ c := by
  unfold rp255_κ
  refine ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    ?_
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (inv_anti₀ hc h)) (by norm_num)

/-- **`ψ_*(vol|_K) ≤ c⁻¹ · cyl`** when `c ≤ |det Dψ|` on `K`. -/
theorem rp255_map_le (D : ChartChange) {c : ℝ} (hc : 0 < c)
    (hcK : ∀ x ∈ D.K, c ≤ |(fderiv ℝ D.ψ x).det|) : D.ν ≤ ENNReal.ofReal c⁻¹ • cyl := by
  rw [Measure.le_iff]
  intro S hS
  rw [ChartChange.ν, Measure.map_apply D.measurable_ψ hS, Measure.smul_apply, smul_eq_mul]
  have hK := D.measurableSet_K
  have h1 : ((volume : Measure (ℝ × ℝ)).restrict D.K) (D.ψ ⁻¹' S) =
      ∫⁻ x in D.K, S.indicator 1 (D.ψ x) := by
    rw [← lintegral_indicator_one (D.measurable_ψ hS)]
    rfl
  have hder : ∀ x ∈ D.K, HasFDerivWithinAt D.ψ (fderiv ℝ D.ψ x) D.K x := fun x _ =>
    ((D.smooth.differentiable (by simp)) x).hasFDerivAt.hasFDerivWithinAt
  have h2 : ∫⁻ x in D.K, S.indicator 1 (D.ψ x) ≤
      ∫⁻ x in D.K, ENNReal.ofReal c⁻¹ *
        (ENNReal.ofReal |(fderiv ℝ D.ψ x).det| * S.indicator 1 (D.ψ x)) := by
    refine setLIntegral_mono' hK fun x hx => ?_
    rw [← mul_assoc]
    refine le_mul_of_one_le_left (by simp) ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
    refine ENNReal.one_le_ofReal.2 ?_
    rw [inv_mul_eq_div, le_div_iff₀ hc, one_mul]
    exact hcK x hx
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hK hder D.injOn] at h2
  have h3 : ∫⁻ y in D.ψ '' D.K, S.indicator 1 y ≤ cyl S := by
    rw [lintegral_indicator_one hS, Measure.restrict_apply hS, cyl_eq_vol_restrict,
      Measure.restrict_apply hS]
    refine measure_mono (inter_subset_inter_right _ ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact openStrip_sub (D.mapsTo hx)
  rw [h1]
  exact h2.trans (by gcongr)

/-- `‖b · (f ∘ ψ)‖_{L²} ≤ B (c⁻¹)^{1/2} ‖f‖_{L²}`, as `eLpNorm`s. -/
lemma rp255_eLpNorm_comp_le (D : ChartChange) {c : ℝ} (hc : 0 < c)
    (hcK : ∀ x ∈ D.K, c ≤ |(fderiv ℝ D.ψ x).det|) {b : ℝ × ℝ → ℝ} (hb : tsupport b ⊆ D.K)
    {B : ℝ} (hB : ∀ x, |b x| ≤ B) {f : ℝ × ℝ → ℝ} (hf : AEStronglyMeasurable f cyl) :
    eLpNorm (fun x => b x * f (D.ψ x)) 2 cyl ≤
      ENNReal.ofReal B * (ENNReal.ofReal c⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm f 2 cyl) := by
  have hsupp : (Function.support fun x => b x * f (D.ψ x)) ⊆ D.K := fun x hx => by
    by_contra hK
    exact hx (by simp [eq_zero_off hb hK])
  rw [← eLpNorm_restrict_eq_of_support_subset hsupp]
  have h1 : eLpNorm (fun x => b x * f (D.ψ x)) 2 (cyl.restrict D.K) ≤
      eLpNorm (fun x => b x * f (D.ψ x)) 2 ((volume : Measure (ℝ × ℝ)).restrict D.K) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono subset_rfl cyl_le_vol)
  have h2 : eLpNorm (fun x => b x * f (D.ψ x)) 2 ((volume : Measure (ℝ × ℝ)).restrict D.K) ≤
      ENNReal.ofReal B * eLpNorm (f ∘ D.ψ) 2 ((volume : Measure (ℝ × ℝ)).restrict D.K) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _)) 2
  have h3 : eLpNorm (f ∘ D.ψ) 2 ((volume : Measure (ℝ × ℝ)).restrict D.K) =
      eLpNorm f 2 D.ν :=
    (eLpNorm_map_measure (hf.mono_ac D.ν_ac) D.continuous_ψ.aemeasurable).symm
  have h4 : eLpNorm f 2 D.ν ≤ eLpNorm f 2 (ENNReal.ofReal c⁻¹ • cyl) :=
    eLpNorm_mono_measure _ (rp255_map_le D hc hcK)
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num), smul_eq_mul] at h4
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ _ := by rw [h3]; gcongr

/-- **The explicit `L²` bound**: `‖b · (f ∘ ψ)‖ ≤ B κ(c) ‖f‖` for `|b| ≤ B`. -/
theorem rp255_norm_compMul_le (D : ChartChange) {c : ℝ} (hc : 0 < c)
    (hcK : ∀ x ∈ D.K, c ≤ |(fderiv ℝ D.ψ x).det|) {b : ℝ × ℝ → ℝ} (hbc : Continuous b)
    (hb : tsupport b ⊆ D.K) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, |b x| ≤ B) (f : Lp ℝ 2 cyl) :
    ‖D.compMul b f‖ ≤ B * rp255_κ c * ‖f‖ := by
  have hf := Lp.aestronglyMeasurable f
  have e : ‖D.compMul b f‖ = (eLpNorm (fun x => b x * f (D.ψ x)) 2 cyl).toReal := by
    rw [Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (coeFn_compMul hbc hb f))
  rw [e]
  have h := rp255_eLpNorm_comp_le D hc hcK hb hB hf
  have hne : ENNReal.ofReal B * (ENNReal.ofReal c⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal *
      eLpNorm f 2 cyl) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) (Lp.eLpNorm_ne_top f))
  refine (ENNReal.toReal_mono hne h).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0, ← Lp.norm_def, rp255_κ]
  ring

/-! ## 2. The bound on `H^{k,δ}` -/

variable {k : ℕ} {δ δ' : ℝ} {hδ : 0 ≤ δ}

lemma rp255_norm_wdvCLM_le (p : idx k) (u : H k hδ) : ‖wdvCLM k hδ p u‖ ≤ ‖u‖ :=
  norm_wdv_le u p

lemma rp255_norm_dvCLM_le (p : idx k) (u : H k hδ) : ‖dvCLM k hδ p u‖ ≤ ‖u‖ := by
  unfold dvCLM
  rw [ContinuousLinearMap.comp_apply]
  refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  calc _ ≤ 1 * ‖wdvCLM k hδ p u‖ := by gcongr; exact norm_mulOp_le zero_le_one
    _ ≤ ‖u‖ := by rw [one_mul]; exact rp255_norm_wdvCLM_le p u

lemma rp255_norm_dvAt_le (i j : ℕ) (u : H k hδ) : ‖dvAt k hδ i j u‖ ≤ ‖u‖ := by
  unfold dvAt
  split_ifs with h
  · exact rp255_norm_dvCLM_le _ u
  · simp

/-- **The bound of a sum of terms**: if every coefficient is bounded by `B`, then
`‖∑_{(b,i,j) ∈ L} b · ((∂^{(i,j)} u) ∘ ψ)‖_{L²} ≤ |L| B κ(c) ‖u‖`. -/
theorem rp255_norm_evL_le (D : ChartChange) {c : ℝ} (hc : 0 < c)
    (hcK : ∀ x ∈ D.K, c ≤ |(fderiv ℝ D.ψ x).det|) {B : ℝ} (hB0 : 0 ≤ B) (u : H k hδ) :
    ∀ {L : List Term}, CGood D.K L → (∀ T ∈ L, ∀ x, |T.1 x| ≤ B) →
      ‖evL D k hδ L u‖ ≤ L.length * B * rp255_κ c * ‖u‖
  | [], _, _ => by simp [evL]
  | T :: L, h, hB => by
    have hL : CGood D.K L := fun T' hT' => h T' (List.mem_cons_of_mem _ hT')
    have ih := rp255_norm_evL_le D hc hcK hB0 u hL fun T' hT' => hB T' (List.mem_cons_of_mem _ hT')
    obtain ⟨h1, h2⟩ := h T (List.mem_cons_self ..)
    simp only [evL, add_apply, ContinuousLinearMap.comp_apply,
      List.length_cons, Nat.cast_add, Nat.cast_one]
    refine (norm_add_le _ _).trans ?_
    have h3 := rp255_norm_compMul_le D hc hcK h1 h2 hB0 (hB T (List.mem_cons_self ..))
      (dvAt k hδ T.2.1 T.2.2 u)
    have h4 := rp255_norm_dvAt_le (hδ := hδ) T.2.1 T.2.2 u
    have h5 : B * rp255_κ c * ‖dvAt k hδ T.2.1 T.2.2 u‖ ≤ B * rp255_κ c * ‖u‖ :=
      mul_le_mul_of_nonneg_left h4 (mul_nonneg hB0 (rp255_κ_nonneg c))
    nlinarith

variable {a : ℝ × ℝ → ℝ}

/-- **The explicit bound of `u ↦ a · (u ∘ ψ)` on `H^{k,δ} → H^{k,δ'}`**: if every coefficient of
the weighted chain-rule terms is bounded by `B` and every list of terms has length `≤ N`, then
`‖a · (u ∘ ψ)‖_{k,δ'} ≤ #idx(k) · N · B · κ(c) · ‖u‖_{k,δ}`. -/
theorem rp255_norm_op_le (D : ChartChange) {c : ℝ} (hc : 0 < c)
    (hcK : ∀ x ∈ D.K, c ≤ |(fderiv ℝ D.ψ x).det|) (ha : ContDiff ℝ ∞ a)
    (haK : tsupport a ⊆ D.K) (hδ' : 0 ≤ δ') {B : ℝ} (hB0 : 0 ≤ B) {N : ℕ}
    (hB : ∀ p : idx k, ∀ T ∈ wtL δ' (terms D.ψ (L0 a) p.1.1 p.1.2), ∀ x, |T.1 x| ≤ B)
    (hN : ∀ p : idx k, (terms D.ψ (L0 a) p.1.1 p.1.2).length ≤ N) (u : H k hδ) :
    ‖ChartChange.op D k hδ ha haK hδ' u‖ ≤ (Fintype.card (idx k)) * N * B * rp255_κ c * ‖u‖ := by
  refine (norm_H_le_sum (hδ := hδ') _).trans ?_
  have hterm : ∀ p : idx k, ‖wdv (H.toSub (ChartChange.op D k hδ ha haK hδ' u)) p‖ ≤
      N * B * rp255_κ c * ‖u‖ := by
    intro p
    change ‖wdv (⟨evL D k hδ (L0 a) u, memH_evL ha haK hδ' u⟩ : Hsub k hδ') p‖ ≤ _
    rw [wdv_evL ha haK hδ' u p]
    have hG := (good_terms D.smooth (good_L0 (D := D) ha haK) p.1.1 p.1.2).cgood.wtL (δ' := δ')
    refine (rp255_norm_evL_le D hc hcK hB0 u hG (hB p)).trans ?_
    have hl : ((wtL δ' (terms D.ψ (L0 a) p.1.1 p.1.2)).length : ℝ) ≤ N := by
      rw [wtL, List.length_map]; exact_mod_cast hN p
    have := mul_nonneg (mul_nonneg hB0 (rp255_κ_nonneg c)) (norm_nonneg u)
    nlinarith
  calc ∑ p : idx k, ‖wdv (H.toSub (ChartChange.op D k hδ ha haK hδ' u)) p‖
      ≤ ∑ _p : idx k, N * B * rp255_κ c * ‖u‖ := Finset.sum_le_sum fun p _ => hterm p
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-! ## 3. Linearity in the coefficient -/

lemma rp255_compMul_add (D : ChartChange) {b₁ b₂ : ℝ × ℝ → ℝ} (h₁ : Continuous b₁)
    (h₁K : tsupport b₁ ⊆ D.K) (h₂ : Continuous b₂) (h₂K : tsupport b₂ ⊆ D.K)
    (h₃K : tsupport (fun x => b₁ x + b₂ x) ⊆ D.K) (f : Lp ℝ 2 cyl) :
    D.compMul (fun x => b₁ x + b₂ x) f = D.compMul b₁ f + D.compMul b₂ f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_compMul (h₁.add h₂) h₃K f, coeFn_compMul h₁ h₁K f, coeFn_compMul h₂ h₂K f,
    Lp.coeFn_add (D.compMul b₁ f) (D.compMul b₂ f)] with x e1 e2 e3 e4
  rw [e4, Pi.add_apply, e2, e3]
  exact e1.trans (by simp only [Pi.add_apply]; ring)

lemma rp255_compMul_smul (D : ChartChange) {b : ℝ × ℝ → ℝ} (h : Continuous b)
    (hK : tsupport b ⊆ D.K) (r : ℝ) (hrK : tsupport (fun x => r * b x) ⊆ D.K) (f : Lp ℝ 2 cyl) :
    D.compMul (fun x => r * b x) f = r • D.compMul b f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_compMul (continuous_const.mul h) hrK f, coeFn_compMul h hK f,
    Lp.coeFn_smul r (D.compMul b f)] with x e1 e2 e3
  rw [e3, Pi.smul_apply, e2, smul_eq_mul]
  exact e1.trans (by simp only [Pi.mul_apply]; ring)

theorem rp255_op_add (D : ChartChange) {b₁ b₂ : ℝ × ℝ → ℝ} (h₁ : ContDiff ℝ ∞ b₁)
    (h₁K : tsupport b₁ ⊆ D.K) (h₂ : ContDiff ℝ ∞ b₂) (h₂K : tsupport b₂ ⊆ D.K)
    (h₃ : ContDiff ℝ ∞ (fun x => b₁ x + b₂ x)) (h₃K : tsupport (fun x => b₁ x + b₂ x) ⊆ D.K)
    (hδ' : 0 ≤ δ') (u : H k hδ) :
    ChartChange.op D k hδ h₃ h₃K hδ' u =
      ChartChange.op D k hδ h₁ h₁K hδ' u + ChartChange.op D k hδ h₂ h₂K hδ' u := by
  apply valCLM_injective
  rw [map_add]
  show H.val (ChartChange.op D k hδ h₃ h₃K hδ' u) =
    H.val (ChartChange.op D k hδ h₁ h₁K hδ' u) + H.val (ChartChange.op D k hδ h₂ h₂K hδ' u)
  rw [val_op, val_op, val_op]
  exact rp255_compMul_add D h₁.continuous h₁K h₂.continuous h₂K h₃K _

theorem rp255_op_smul (D : ChartChange) {b : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ b)
    (hK : tsupport b ⊆ D.K) (r : ℝ) (hr : ContDiff ℝ ∞ (fun x => r * b x))
    (hrK : tsupport (fun x => r * b x) ⊆ D.K) (hδ' : 0 ≤ δ') (u : H k hδ) :
    ChartChange.op D k hδ hr hrK hδ' u = r • ChartChange.op D k hδ h hK hδ' u := by
  apply valCLM_injective
  rw [map_smul]
  show H.val (ChartChange.op D k hδ hr hrK hδ' u) = r • H.val (ChartChange.op D k hδ h hK hδ' u)
  rw [val_op, val_op]
  exact rp255_compMul_smul D h.continuous hK r hrK _

/-- The operator only depends on the coefficient function. -/
theorem rp255_op_congr (D : ChartChange) {b b' : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ b)
    (hK : tsupport b ⊆ D.K) (h' : ContDiff ℝ ∞ b') (hK' : tsupport b' ⊆ D.K) (e : b = b')
    (hδ' : 0 ≤ δ') (u : H k hδ) :
    ChartChange.op D k hδ h hK hδ' u = ChartChange.op D k hδ h' hK' hδ' u := by
  subst e; rfl

end GWMemoir.Reparam255
