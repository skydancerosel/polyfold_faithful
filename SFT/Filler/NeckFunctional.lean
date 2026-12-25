import SFT.Fredholm.LoopCoeff

/-!
# The parametrix on a neck for other asymptotic constants of the filler

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3–§4.5, for a node.

In `SFT.Fredholm.LoopNeck` the anti-gluing `⊖ h` is defined with the asymptotic constant `avg (⊕ h)`: the projection of the mean value over the middle loop.  At a periodic orbit the filler of the
splicing takes the constant from another functional, the integral of `⟨Y_j, ·⟩` over the middle loop.  The two operators differ by an operator of finite rank which is bounded and does not tend to `0`
for long necks.  Here the parametrix is given for every such functional, on functions without asymptotic constants.

* **`MidFun D`**: a functional `κ` of the values on the middle loops, with values in the asymptotic constants, which is the identity on them.
* `MidFun.op`: the filled operator with the constant `κ(⊕ h)`; **`MidFun.op_eq`**: its formula.  It is `D.op ∘ sh`, `sh h = h + (1 - F₃(β_a)) (avg - κ)(⊕ h)`.
* **`MidFun.par`**: the parametrix, without asymptotic constants; `MidFun.par_bound`, **`MidFun.right_bound`**, **`MidFun.left_bound`**: it is bounded and the remainders gain a derivative and the
  weight, uniformly in the lengths, the twists and the phases; `MidFun.par_lin`, `MidFun.op_mul`.
* `MidFun.ofWeight`: the functional `q ↦ pr ∫ W(t) q(R/2, t) dt`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General SFT.Fredholm SFT.Fredholm.LoopNeck
open GWMemoir.General.NeckData
open GWMemoir.Neck (F3 F4)

noncomputable section

namespace SFT.Filler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} {k : ℕ} {δ δ' : ℝ}

/-- **A functional which gives the asymptotic constants** from the values on the middle loops `s = R/2`. -/
structure MidFun (D : LoopNeck E ι) where
  /-- The functional. -/
  f : (ι → ℝ × ℝ → E) → ι → E
  pr_f : ∀ q i, D.pr (f q i) = f q i
  congr : ∀ q q' i, (∀ t, q i (D.R i / 2, t) = q' i (D.R i / 2, t)) → f q i = f q' i
  inv : ∀ q, D.rf q = q → (∀ i s t, q i (s, t + 1) = q i (s, t)) → ∀ i, f q (D.inv i) = f q i
  bound : ∃ C, 0 ≤ C ∧ ∀ q i M, (∀ t, ‖q i (D.R i / 2, t)‖ ≤ M) → ‖f q i‖ ≤ C * M
  lin : ∀ (r : ℝ) (q q' : ι → ℝ × ℝ → E) i, Continuous (q i) → Continuous (q' i) → f (fun i x => r • q i x + q' i x) i = r • f q i + f q' i
  const : ∀ (c : ι → E) i, D.pr (c i) = c i → f (fun i _ => c i) i = c i

namespace MidFun

/-! ## 1. The operator -/

section Op

variable {D : LoopNeck E ι} (κ : MidFun D) {h h' : ι → ℝ × ℝ → E}

/-- The difference of the two asymptotic constants. -/
def df (q : ι → ℝ × ℝ → E) (i : ι) : E := D.avg q i - κ.f q i

/-- `h ↦ h + (1 - F₃(β_a)) (avg - κ)(⊕ h)`. -/
def sh (h : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i x => h i x + (1 - F3 (D.b i x)) • κ.df (D.glu h) i

/-- **The filled operator with the asymptotic constant `κ(⊕ h)`.** -/
def op (h : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := D.op (κ.sh h)

lemma glu_per' (hp : ∀ i s t, h i (s, t + 1) = h i (s, t)) (i : ι) (s t : ℝ) : D.glu h i (s, t + 1) = D.glu h i (s, t) := by
  have h1 : D.rf h i (s, t + 1) = D.rf h i (s, t) := by
    have := hp (D.inv i) (D.R i - s) (D.ϑ i - t - 1)
    rw [NeckData.rf, NeckData.rf, show D.c i - (s, t + 1) = (D.R i - s, D.ϑ i - t - 1) from Prod.ext rfl (sub_add_eq_sub_sub _ _ _), ← this, sub_add_cancel]
    rfl
  rw [NeckData.glu, NeckData.glu, hp, h1]; rfl

/-- `⊕` and `⊖` of `sh h`. -/
theorem glu_sh (hp : ∀ i s t, h i (s, t + 1) = h i (s, t)) : D.glu (κ.sh h) = D.glu h ∧ D.ant (D.avg (D.glu h)) (κ.sh h) = D.ant (κ.f (D.glu h)) h :=
  glu_of (D := D.toNeckData) (rf_glu h) (fun i x => rf_ant (fun i => κ.inv _ (rf_glu h) (glu_per' hp) i) h i x)
    (fun i => avg_inv (rf_glu h) (glu_per' hp) i) fun i x => by
      conv_lhs => rw [sh, glu_ant (D := D.toNeckData) (κ.f (D.glu h)) h i x]
      rw [df]; module

/-- **The formula for the operator**: `⊕̂ (𝒯 h) = L (⊕ h)`, `⊖̂ (𝒯 h) = (∂_s + J ∂_t + S) ⊖ h` with the constant `κ(⊕ h)`. -/
theorem op_eq (hp : ∀ i s t, h i (s, t + 1) = h i (s, t)) (i : ι) (x : ℝ × ℝ) :
    κ.op h i x = F3 (D.b i x) • D.lin (D.glu h) i x - F4 (D.b i x) • ((2 : ℝ) • dbarS D.J (D.S i) (D.ant (κ.f (D.glu h)) h i) x) := by
  obtain ⟨h1, h2⟩ := κ.glu_sh hp
  rw [op, LoopNeck.op, h1, h2]

lemma exists_df : ∃ C, 0 ≤ C ∧ ∀ q i M, (∀ t, ‖q i (D.R i / 2, t)‖ ≤ M) → ‖κ.df q i‖ ≤ C * M := by
  obtain ⟨C, hC0, hC⟩ := κ.bound
  refine ⟨‖D.pr‖ + C, by positivity, fun q i M hM => (norm_sub_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add ((D.pr.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_mean_le (D := D.toNeckData) hM) (norm_nonneg _))) (hC q i M hM)

lemma df_congr {q q' : ι → ℝ × ℝ → E} {i : ι} (e : ∀ t, q i (D.R i / 2, t) = q' i (D.R i / 2, t)) : κ.df q i = κ.df q' i := by
  have e1 : D.mean q i = D.mean q' i := integral_congr_ae (Eventually.of_forall fun t => e t)
  rw [df, df, LoopNeck.avg, LoopNeck.avg, e1, κ.congr q q' i e]

lemma df_lin (r : ℝ) (q q' : ι → ℝ × ℝ → E) (i : ι) (h1 : Continuous (q i)) (h2 : Continuous (q' i)) :
    κ.df (fun i x => r • q i x + q' i x) i = r • κ.df q i + κ.df q' i := by
  have c1 : Continuous fun t : ℝ => q i (D.R i / 2, t) := h1.comp (continuous_const.prodMk continuous_id)
  have c2 : Continuous fun t : ℝ => q' i (D.R i / 2, t) := h2.comp (continuous_const.prodMk continuous_id)
  have e1 : D.mean (fun i x => r • q i x + q' i x) i = r • D.mean q i + D.mean q' i := by
    simp only [NeckData.mean]
    rw [integral_add (f := fun t => r • q i (D.R i / 2, t)) (((c1.const_smul r).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self) ((c2.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self),
      integral_smul]
  rw [df, df, df, κ.lin r q q' i h1 h2, LoopNeck.avg, LoopNeck.avg, LoopNeck.avg, e1, map_add, map_smul]; module

lemma df_const (c : ι → E) (i : ι) (hc : D.pr (c i) = c i) : κ.df (fun i _ => c i) i = 0 := by
  rw [df, κ.const c i hc, LoopNeck.avg, NeckData.mean]; simp [hc]

lemma pr_df (q : ι → ℝ × ℝ → E) (i : ι) : D.pr (κ.df q i) = κ.df q i := by rw [df, map_sub, pr_avg, κ.pr_f]

lemma df_inv {q : ι → ℝ × ℝ → E} (hq : D.rf q = q) (hp : ∀ i s t, q i (s, t + 1) = q i (s, t)) (i : ι) : κ.df q (D.inv i) = κ.df q i := by
  rw [df, df, avg_inv hq hp, κ.inv q hq hp]

end Op

/-! ## 2. The parametrix -/

section Par

variable {C : NeckCoeff E ι} {L : NeckLoops C} (κ : MidFun L.data) {ξ ξ' h : ι → ℝ × ℝ → E}

/-- The difference of the constants of `⊕` of the parametrix. -/
def ev (ξ : ι → ℝ × ℝ → E) (i : ι) : E := κ.df (L.data.q ξ) i

/-- **The parametrix**, without asymptotic constants. -/
def par (ξ : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i x => L.data.par ξ i x - L.data.parC ξ i + F3 (L.data.b i x) • κ.ev ξ i

lemma exists_ev (h0 : 0 < δ) (h1 : δ < L.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) : ∃ B, 0 ≤ B ∧ ∀ i, ‖κ.ev ξ i‖ ≤ B * Real.exp (-δ * (C.R i / 2)) := by
  obtain ⟨B, hB0, hB⟩ := (uniNeck_q (D := L.data) h0 h1 hk hξ).exists_mid L.data.R_le (by omega) h0.le
  obtain ⟨K, hK0, hK⟩ := κ.exists_df
  exact ⟨K * B, by positivity, fun i => (hK _ i _ (hB i)).trans (le_of_eq (mul_assoc _ _ _).symm)⟩

/-- `F₃(β_a) d` for small constants `d`. -/
lemma uniHalf_const (h0 : 0 < δ) {d : ι → E} {B : ℝ} (hd : ∀ i, ‖d i‖ ≤ B * Real.exp (-δ * (C.R i / 2))) : UniHalf k δ fun i x => F3 (L.data.b i x) • d i :=
  ((UniNeck.of_const (k := k) (R := L.data.R) h0 hd).smul_one (L.data.uniSmooth_phi Neck.contDiff_F3)).toHalf fun i x hx => by
    rw [b_zero hx, Neck.F3_zero, zero_smul]

/-- **The parametrix is bounded.** -/
theorem par_bound (h0 : 0 < δ) (h1 : δ < L.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) : UniHalf (k + 1) δ (κ.par ξ) := by
  obtain ⟨B, -, hB⟩ := κ.exists_ev h0 h1 hk hξ
  exact (LoopNeck.par_bound (D := L.data) h0 h1 hk hξ).2.add (uniHalf_const h0 hB)

lemma glu_F3 (d : ι → E) (hd : ∀ i, d (L.data.inv i) = d i) : L.data.glu (fun i x => F3 (L.data.b i x) • d i) = fun i _ => d i := by
  funext i x
  have h1 := Neck.e13_24 (L.data.b i x)
  simp only [NeckData.glu, NeckData.rf]
  rw [F3_refl (D := L.data.toNeckData), hd, smul_smul, smul_smul, ← add_smul, h1, one_smul]

lemma glu_add (h h' : ι → ℝ × ℝ → E) : L.data.glu (fun i x => h i x + h' i x) = fun i x => L.data.glu h i x + L.data.glu h' i x := by
  funext i x; simp only [NeckData.glu, NeckData.rf]; module

lemma glu_const (c : ι → E) (hc : ∀ i, c (L.data.inv i) = c i) : L.data.glu (fun i _ => c i) = fun i _ => c i := by
  funext i x; simp only [NeckData.glu, NeckData.rf, hc]; module

/-- `⊕` of the parametrix of `LoopNeck`. -/
lemma glu_par (h0 : 0 < δ) (h1 : δ < L.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) :
    L.data.glu (L.data.par ξ) = L.data.q ξ ∧ L.data.ant (L.data.avg (L.data.q ξ)) (L.data.par ξ) = L.data.P ξ :=
  glu_of (D := L.data.toNeckData) (LoopNeck.q_refl ξ) (LoopNeck.P_refl h0 h1 hk hξ) (avg_inv (LoopNeck.q_refl ξ) (LoopNeck.q_per h0 h1 hk hξ)) fun _ _ => rfl

lemma par_per (h0 : 0 < δ) (h1 : δ < L.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) (s t : ℝ) : L.data.par ξ i (s, t + 1) = L.data.par ξ i (s, t) := by
  have h2 : L.data.P ξ i (s, t + 1) = L.data.P ξ i (s, t) := by
    have h3 := (antSol_spec (D := L.data) h0 h1 hk hξ i).periodic (s - (L.data.c₂ i).1) (t - (L.data.c₂ i).2)
    rw [LoopNeck.P, LoopNeck.P, show ((s, t + 1) : ℝ × ℝ) - L.data.c₂ i = (s - (L.data.c₂ i).1, t - (L.data.c₂ i).2 + 1) from Prod.ext rfl (by simp; ring), h3]; rfl
  rw [LoopNeck.par, LoopNeck.par, LoopNeck.q_per h0 h1 hk hξ, h2]; rfl

lemma par_per' (h0 : 0 < δ) (h1 : δ < L.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) (s t : ℝ) : κ.par ξ i (s, t + 1) = κ.par ξ i (s, t) := by
  rw [par, par, par_per h0 h1 hk hξ]; rfl

lemma ev_inv (h0 : 0 < δ) (h1 : δ < L.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) : κ.ev ξ (L.data.inv i) = κ.ev ξ i :=
  κ.df_inv (LoopNeck.q_refl ξ) (LoopNeck.q_per h0 h1 hk hξ) i

/-- **`sh` of the parametrix** is the parametrix of `LoopNeck` up to a constant. -/
theorem sh_par (h0 : 0 < δ) (h1 : δ < L.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) :
    κ.sh (κ.par ξ) = fun i x => L.data.par ξ i x + (κ.ev ξ i - L.data.parC ξ i) := by
  have e1 : κ.par ξ = fun i x => (L.data.par ξ i x + F3 (L.data.b i x) • κ.ev ξ i) + -L.data.parC ξ i := by funext i x; rw [par]; abel
  have hi : ∀ i, -L.data.parC ξ (L.data.inv i) = -L.data.parC ξ i := fun i => by rw [LoopNeck.parC_inv h0 h1 hk hξ]
  have e2 : L.data.glu (κ.par ξ) = fun i x => (1 : ℝ) • L.data.q ξ i x + (κ.ev ξ i - L.data.parC ξ i) := by
    rw [e1, glu_add, glu_add, (glu_par h0 h1 hk hξ).1, glu_F3 _ (κ.ev_inv h0 h1 hk hξ), glu_const _ hi]
    funext i x; module
  have hpr : ∀ i, L.data.pr (κ.ev ξ i - L.data.parC ξ i) = κ.ev ξ i - L.data.parC ξ i := fun i => by
    rw [map_sub, LoopNeck.pr_parC h0 h1 hk hξ, ev, κ.pr_df]
  funext i x
  rw [sh, e2, κ.df_lin 1 (L.data.q ξ) (fun i _ => κ.ev ξ i - L.data.parC ξ i) i (LoopNeck.continuous_q h0 h1 hk hξ i) continuous_const,
    κ.df_const _ i (hpr i), par, ev]
  module

/-- The operator on functions which differ by a constant. -/
theorem op_add_const {h : ι → ℝ × ℝ → E} (hd : ∀ i, Differentiable ℝ (L.data.glu h i)) (hp : ∀ i, Continuous (L.data.glu h i)) {c : ι → E}
    (hc : ∀ i, L.data.pr (c i) = c i) (hi : ∀ i, c (L.data.inv i) = c i) (i : ι) (x : ℝ × ℝ) :
    L.data.op (fun i x => h i x + c i) i x = L.data.op h i x + F3 (L.data.b i x) • C.co.N i x (c i) := by
  have e1 : L.data.glu (fun i x => h i x + c i) = fun i x => L.data.glu h i x + c i := by rw [glu_add, glu_const c hi]
  have e2 : L.data.avg (fun i x => L.data.glu h i x + c i) i = L.data.avg (L.data.glu h) i + c i := by
    rw [LoopNeck.avg, mean_add_const (D := L.data.toNeckData) hp c (fun i t => rfl) i, map_add, hc]; rfl
  have e3 : L.data.ant (L.data.avg (fun i x => L.data.glu h i x + c i)) (fun i x => h i x + c i) i = L.data.ant (L.data.avg (L.data.glu h)) h i := by
    funext y; simp only [NeckData.ant, NeckData.rf, e2, hi]; module
  have e4 : L.data.lin (fun i x => L.data.glu h i x + c i) i x = L.data.lin (L.data.glu h) i x + C.co.N i x (c i) := by
    rw [L.lin_eq ((hd i x).add_const _), L.lin_eq (hd i x), EndLoops.op, EndLoops.op, LinCoeff.op, LinCoeff.op, fderiv_add_const, map_add, map_add, L.S_const i _ (hc i)]
    module
  rw [LoopNeck.op, LoopNeck.op, e1, e3, e4]; module

/-- **The right remainder gains a derivative and the weight.** -/
theorem right_bound (h0 : 0 < δ) (h1 : δ < L.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (h0' : 0 ≤ δ') (hd : δ' < C.ρ) :
    UniHalf (k + 1) δ' fun i x => κ.op (κ.par ξ) i x - ξ i x := by
  have hi : ∀ i, κ.ev ξ (L.data.inv i) - L.data.parC ξ (L.data.inv i) = κ.ev ξ i - L.data.parC ξ i := fun i => by
    rw [LoopNeck.parC_inv h0 h1 hk hξ, κ.ev_inv h0 h1 hk hξ]
  have hpr : ∀ i, L.data.pr (κ.ev ξ i - L.data.parC ξ i) = κ.ev ξ i - L.data.parC ξ i := fun i => by
    rw [map_sub, LoopNeck.pr_parC h0 h1 hk hξ, ev, κ.pr_df]
  have hq : ∀ i, Differentiable ℝ (L.data.q ξ i) := fun i => (((L.data.uniSmooth_Φ).smooth i).differentiable (by simp)).clm_apply
    (differentiable_two (D := L.data) h0 h1 hk (uni_rhs h0.le hξ) i)
  obtain ⟨B, hB0, hB⟩ := κ.exists_ev h0 h1 hk hξ
  obtain ⟨⟨B', hB0', hB'⟩, -⟩ := LoopNeck.par_bound (D := L.data) h0 h1 hk hξ
  have h2 : ∀ i, ‖κ.ev ξ i - L.data.parC ξ i‖ ≤ B + B' := fun i => by
    have h8 := C.R_le i
    have h3 : Real.exp (-δ * (C.R i / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    exact (norm_sub_le _ _).trans (add_le_add ((hB i).trans (mul_le_of_le_one_right hB0 h3)) ((hB' i).trans (mul_le_of_le_one_right hB0' h3)))
  have h4 : UniHalf (k + 1) δ' fun i x => F3 (L.data.b i x) • C.co.N i x (κ.ev ξ i - L.data.parC ξ i) :=
    ((UniNeck.of_smooth (k := k + 1) C.R_le h0' hd (C.co.smooth_N.apply_one (fun _ _ => neckWt_nonneg _ _) (UniSmooth.const h2))).smul_one
      (L.data.uniSmooth_phi Neck.contDiff_F3)).toHalf fun i x hx => by rw [b_zero hx, Neck.F3_zero, zero_smul]
  refine ((LoopNeck.right_bound (D := L.data) h0 h1 hk hξ h0' (hd.le.trans (le_add_of_nonneg_left h0.le))).add h4).congr fun i x _ => ?_
  have hg := (glu_par h0 h1 hk hξ).1
  rw [op, κ.sh_par h0 h1 hk hξ, op_add_const (fun i => by rw [hg]; exact hq i) (fun i => by rw [hg]; exact (hq i).continuous) hpr hi]
  abel

/-- **The left remainder gains a derivative and the weight.** -/
theorem left_bound (h0 : 0 < δ) (h1 : δ < L.gap) (hk : 2 ≤ k) (h0' : 0 < δ') (h1' : δ' < L.gap) (hρ : δ' < C.ρ) (hz : ∀ i x, x.1 ≤ 2 → h i x = 0)
    (hh : UniCyl (k + 1) δ h) (hop : UniCyl k δ (κ.op h)) : UniHalf (k + 2) δ' fun i x => κ.par (κ.op h) i x - h i x := by
  have h8 := C.R_le
  have hp := hh.per
  set d := κ.df (L.data.glu h) with hd
  have hdi : ∀ i, d (L.data.inv i) = d i := κ.df_inv (rf_glu h) (glu_per' hp)
  have hdp : ∀ i, L.data.pr (d i) = d i := κ.pr_df _
  -- the constants are small
  have gn : UniNeck (k + 1) δ C.R (L.data.glu h) := by
    have a := (hh.toNeck (R := C.R) h0.le).smul_one (L.data.uniSmooth_phi contDiff_id)
    have b := ((hh.reindex C.inv).toNeck_refl C.R_le h0.le C.ϑ).smul_one (L.data.uniSmooth_phi (φ := fun b => 1 - b) (contDiff_const.sub contDiff_id))
    exact (a.add b).congr fun i x _ => rfl
  obtain ⟨B, hB0, hB⟩ := gn.exists_mid C.R_le (by omega) h0.le
  obtain ⟨K, hK0, hK⟩ := κ.exists_df
  have hdb : ∀ i, ‖d i‖ ≤ K * B * Real.exp (-δ * (C.R i / 2)) := fun i => (hK _ i _ (hB i)).trans (le_of_eq (mul_assoc _ _ _).symm)
  have hdb' : ∀ i, ‖d i‖ ≤ K * B := fun i => (hdb i).trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by have := h8 i; nlinarith)))
  have F1 : ∀ i (x : ℝ × ℝ), x.1 ≤ 3 → F3 (L.data.b i x) = 1 := fun i x hx => by
    rw [b_one (D := L.data.toNeckData) (by have := h8 i; change x.1 ≤ C.R i / 2 - 1; linarith), Neck.F3_one]
  have hz' : ∀ i x, x.1 ≤ 2 → κ.sh h i x = 0 := fun i x hx => by rw [sh, hz i x hx, F1 i x (by linarith)]; simp
  have hs : UniCyl (k + 1) δ fun i x => κ.sh h i x - capCut x.1 • d i := by
    have cut : NeckCut C.R fun i x => capCut x.1 * F3 (L.data.b i x) := by
      obtain ⟨χ, hχ, hχ1⟩ := exists_slab C.R 1 2
      have e : (fun i (x : ℝ × ℝ) => capCut x.1 * F3 (L.data.b i x)) = fun i x => χ i x * (capCut x.1 * F3 (L.data.b i x)) := by
        funext i x
        by_cases h2 : 2 ≤ x.1
        · by_cases h3 : x.1 ≤ C.R i / 2 + 1
          · rw [hχ1 i x ⟨by linarith, by linarith⟩, one_mul]
          · rw [b_zero (D := L.data.toNeckData) (not_le.1 h3).le, Neck.F3_zero]; simp
        · rw [capCut_zero (not_le.1 h2).le]; simp
      rw [e]
      exact NeckCut.mul hχ (UniSmooth.smul_one (fun _ _ => zero_le_one) uniSmooth_capCut (L.data.uniSmooth_phi Neck.contDiff_F3))
    refine (hh.sub (UniNeck.of_const (k := k + 1) (R := C.R) h0 hdb _ cut)).congr fun i x => ?_
    rw [sh, ← hd]
    by_cases hx : x.1 ≤ 3
    · rw [F1 i x hx]; module
    · rw [capCut_one (not_le.1 hx).le]; module
  obtain ⟨-, hr⟩ := LoopNeck.left_bound (D := L.data) hk h0 h1 h0' h1' hρ hz' hdi hdp hs hdb' hop
  -- the difference of the constants
  set ξ := κ.op h with hξd
  set Kr : ι → ℝ × ℝ → E := fun i x => L.data.par ξ i x - κ.sh h i x - (L.data.parC ξ i - d i) with hKr
  have cq : ∀ i, Continuous (L.data.q ξ i) := LoopNeck.continuous_q h0 h1 hk hop
  have cg : ∀ i, Continuous (L.data.glu h i) := fun i => by
    have cb : Continuous fun x => L.data.b i x := ((L.data.uniSmooth_phi contDiff_id).smooth i).continuous
    exact (cb.smul (hh.cont i)).add ((continuous_const.sub cb).smul ((hh.cont _).comp (continuous_const.sub continuous_id)))
  have gK : L.data.glu Kr = fun i x => (1 : ℝ) • L.data.q ξ i x + ((-1 : ℝ) • L.data.glu h i x + (d i - L.data.parC ξ i)) := by
    have e1 : Kr = fun i x => (L.data.par ξ i x + -κ.sh h i x) + (d i - L.data.parC ξ i) := by funext i x; change L.data.par ξ i x - κ.sh h i x - (L.data.parC ξ i - d i) = _; abel
    have e2 : L.data.glu (fun i x => -κ.sh h i x) = fun i x => -L.data.glu (κ.sh h) i x := by
      funext i x; simp only [NeckData.glu, NeckData.rf]; module
    rw [e1, glu_add, glu_add, (glu_par h0 h1 hk hop).1, e2, (κ.glu_sh hp).1, glu_const _ fun i => by rw [hdi, LoopNeck.parC_inv h0 h1 hk hop]]
    funext i x; module
  have hsum : ∀ i, κ.df (L.data.glu Kr) i = κ.ev ξ i - d i := fun i => by
    rw [gK, κ.df_lin 1 (L.data.q ξ) (fun i x => (-1 : ℝ) • L.data.glu h i x + (d i - L.data.parC ξ i)) i (cq i) (((cg i).const_smul (-1 : ℝ)).add continuous_const),
      κ.df_lin (-1) (L.data.glu h) (fun i _ => d i - L.data.parC ξ i) i (cg i) continuous_const,
      κ.df_const _ i (by rw [map_sub, hdp, LoopNeck.pr_parC h0 h1 hk hop]), ev, hd]
    module
  obtain ⟨B₂, hB₂⟩ := (hr _ uniSmooth_halfCut).exists_sup (by omega) h0'.le
  have hmid : ∀ i t, ‖L.data.glu Kr i (C.R i / 2, t)‖ ≤ 2 * (|B₂| * Real.exp (-δ' * (C.R i / 2))) := fun i t => by
    have h3 : ∀ i s t, 2 ≤ s → ‖Kr i (s, t)‖ ≤ |B₂| * Real.exp (-δ' * s) := fun i s t hs => by
      have := hB₂ i (s, t)
      rw [halfCut_one hs, one_smul] at this
      simp only [wt, abs_of_nonneg (show (0 : ℝ) ≤ s by linarith)] at this
      have e : ‖Kr i (s, t)‖ = ‖Kr i (s, t)‖ * Real.exp (δ' * s) * Real.exp (-δ' * s) := by rw [mul_assoc, ← Real.exp_add]; simp
      rw [e]; exact mul_le_mul_of_nonneg_right (this.trans (le_abs_self _)) (Real.exp_pos _).le
    have hR := h8 i
    have b01 : 0 ≤ L.data.b i (C.R i / 2, t) ∧ L.data.b i (C.R i / 2, t) ≤ 1 := L.data.isCutoff.mem _
    have a1 := h3 i (C.R i / 2) t (by linarith)
    have a2 : ‖L.data.rf Kr i (C.R i / 2, t)‖ ≤ |B₂| * Real.exp (-δ' * (C.R i / 2)) := by
      have := h3 (C.inv i) (C.R i / 2) (C.ϑ i - t) (by linarith)
      rwa [show ((C.R i / 2, C.ϑ i - t) : ℝ × ℝ) = L.data.c i - (C.R i / 2, t) from Prod.ext (by change _ = C.R i - _; ring) rfl] at this
    rw [two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg b01.1]; exact (mul_le_of_le_one_left (norm_nonneg _) b01.2).trans a1
    · rw [norm_smul, Real.norm_of_nonneg (by linarith [b01.2])]; exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [b01.1])).trans a2
  have hconst : ∀ i, ‖κ.ev ξ i - d i‖ ≤ K * (2 * |B₂|) * Real.exp (-δ' * (C.R i / 2)) := fun i => by
    rw [← hsum]; exact (hK _ i _ (hmid i)).trans (le_of_eq (by ring))
  refine (hr.add (uniHalf_const (k := k + 2) (L := L) h0' hconst)).congr fun i x _ => ?_
  have e5 : κ.sh h i x = h i x + (1 - F3 (L.data.b i x)) • d i := rfl
  change L.data.par ξ i x - κ.sh h i x - (L.data.parC ξ i - d i) + F3 (L.data.b i x) • (κ.ev ξ i - d i) = L.data.par ξ i x - L.data.parC ξ i + F3 (L.data.b i x) • κ.ev ξ i - h i x
  rw [e5]; module

/-! ## 3. Linearity and the product rule -/

theorem par_lin (h0 : 0 < δ) (h1 : δ < L.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (hξ' : UniCyl k δ ξ') (r : ℝ) (i : ι) (x : ℝ × ℝ) :
    κ.par (fun i x => r • ξ i x + ξ' i x) i x = r • κ.par ξ i x + κ.par ξ' i x := by
  have e : L.data.q (fun i x => r • ξ i x + ξ' i x) = fun i x => r • L.data.q ξ i x + L.data.q ξ' i x :=
    funext fun i => funext fun x => LoopNeck.q_lin (D := L.data) h0 h1 hk hξ hξ' r i x
  rw [par, par, par, LoopNeck.par_lin (D := L.data) h0 h1 hk hξ hξ', LoopNeck.parC_lin (D := L.data) h0 h1 hk hξ hξ', ev, ev, ev, e,
    κ.df_lin r _ _ i (LoopNeck.continuous_q h0 h1 hk hξ i) (LoopNeck.continuous_q h0 h1 hk hξ' i)]
  module

theorem differentiable_par (h0 : 0 < δ) (h1 : δ < L.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) : Differentiable ℝ (κ.par ξ i) :=
  ((LoopNeck.differentiable_par (D := L.data) h0 h1 hk hξ i).sub_const _).add
    ((((L.data.uniSmooth_phi Neck.contDiff_F3).smooth i).differentiable (by simp)).smul_const _)

/-- **The product rule** for cut-off functions `θ(s)` with `θ = 1` for `s ≥ 5`. -/
theorem op_mul {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h1 : ∀ s, 5 ≤ s → θ s = 1) (hR : ∀ i, 14 ≤ C.R i) {h' : ι → ℝ × ℝ → E} (hd : ∀ i x, 0 < x.1 → DifferentiableAt ℝ (h i) x)
    (e : ∀ i x, 0 < x.1 → h' i x = θ x.1 • h i x) {i : ι} {x : ℝ × ℝ} (hx : 0 < x.1) :
    κ.op h' i x = θ x.1 • κ.op h i x + ((1 / 2 : ℝ) * deriv θ x.1) • h i x := by
  have hF : ∀ i (x : ℝ × ℝ), x.1 ≤ 6 → F3 (L.data.b i x) = 1 := fun i x hx => by
    rw [b_one (D := L.data.toNeckData) (by have := hR i; change x.1 ≤ C.R i / 2 - 1; linarith), Neck.F3_one]
  have e0 : ∀ i, κ.df (L.data.glu h') i = κ.df (L.data.glu h) i := fun i => κ.df_congr fun t => by
    have hRi := hR i
    have a1 : h' i (L.data.R i / 2, t) = h i (L.data.R i / 2, t) := by
      rw [e i _ (by change 0 < C.R i / 2; linarith), h1 _ (by change 5 ≤ C.R i / 2; linarith), one_smul]
    have a2 : L.data.rf h' i (L.data.R i / 2, t) = L.data.rf h i (L.data.R i / 2, t) := by
      rw [NeckData.rf, NeckData.rf, e _ _ (by change 0 < C.R i - C.R i / 2; linarith), h1 _ (by change 5 ≤ C.R i - C.R i / 2; linarith), one_smul]
    rw [NeckData.glu, NeckData.glu, a1, a2]
  have e1 : ∀ i x, 0 < x.1 → κ.sh h' i x = θ x.1 • κ.sh h i x := fun i x hx => by
    rw [sh, sh, e i x hx, e0]
    rcases le_total x.1 6 with h6 | h6
    · rw [hF i x h6]; simp
    · rw [h1 _ (by linarith)]; module
  have hd' : ∀ i x, 0 < x.1 → DifferentiableAt ℝ (κ.sh h i) x := fun i x hx => (hd i x hx).add
    ((((L.data.uniSmooth_phi (φ := fun b => 1 - F3 b) (contDiff_const.sub Neck.contDiff_F3)).smooth i).differentiable (by simp) x).smul_const _)
  rw [op, op, L.op_mul hθ h1 hR hd' e1 hx]
  rcases le_total x.1 6 with h6 | h6
  · have e2 : κ.sh h i x = h i x := by rw [sh, hF i x h6]; simp
    rw [e2]
  · have e3 : deriv θ x.1 = 0 := by
      have : θ =ᶠ[𝓝 x.1] fun _ => 1 := by filter_upwards [lt_mem_nhds (show 5 < x.1 by linarith)] with s hs using h1 s (le_of_lt hs)
      rw [this.deriv_eq, deriv_const]
    rw [e3]; simp

end Par

/-! ## 4. Functionals given by a weight -/

/-- **The functional `q ↦ pr ∫ W(t) q(R/2, t) dt`** for a loop `W` of endomorphisms. -/
def ofWeight (D : LoopNeck E ι) (W : ι → ℝ → E →L[ℝ] E) (hc : ∀ i, Continuous (W i)) (hp : ∀ i t, W i (t + 1) = W i t) {B : ℝ} (hB : ∀ i t, ‖W i t‖ ≤ B)
    (hi : ∀ i t, W (D.inv i) (D.ϑ i - t) = W i t) (h1 : ∀ i v, D.pr v = v → D.pr (∫ t in Ioc (0 : ℝ) 1, W i t v) = v) : MidFun D where
  f q i := D.pr (∫ t in Ioc (0 : ℝ) 1, W i t (q i (D.R i / 2, t)))
  pr_f q i := D.cls.pr_pr _
  congr q q' i h := by simp only [h]
  inv q hq hq' i := by
    congr 1
    have e1 : ∀ t, W i t (q i (D.R i / 2, t)) = W (D.inv i) (D.ϑ i - t) (q (D.inv i) (D.R i / 2, D.ϑ i - t)) := fun t => by
      rw [hi, ← congrFun (congrFun hq i) (D.R i / 2, t)]
      rw [NeckData.rf, show D.c i - (D.R i / 2, t) = (D.R i / 2, D.ϑ i - t) from Prod.ext (by change D.R i - D.R i / 2 = _; ring) rfl]
    rw [D.R_inv, ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
    simp only [e1]
    rw [intervalIntegral.integral_comp_sub_left (fun t => W (D.inv i) t (q (D.inv i) (D.R i / 2, t))) (D.ϑ i), sub_zero]
    have hper : Function.Periodic (fun t => W (D.inv i) t (q (D.inv i) (D.R i / 2, t))) 1 := fun t => by simp only [hp, hq']
    have := hper.intervalIntegral_add_eq (D.ϑ i - 1) 0
    rw [sub_add_cancel, zero_add] at this
    exact this.symm
  bound := by
    refine ⟨‖D.pr‖ * |B|, by positivity, fun q i M hM => (D.pr.le_opNorm _).trans ?_⟩
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) 1) (f := fun t => W i t (q i (D.R i / 2, t))) (C := |B| * M) (by simp)
      fun t _ => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((hB i t).trans (le_abs_self B)) (hM t) (norm_nonneg _) (abs_nonneg _))
    simpa using this
  lin r q q' i h h' := by
    have c1 : Continuous fun t : ℝ => W i t (q i (D.R i / 2, t)) := (hc i).clm_apply (h.comp (continuous_const.prodMk continuous_id))
    have c2 : Continuous fun t : ℝ => W i t (q' i (D.R i / 2, t)) := (hc i).clm_apply (h'.comp (continuous_const.prodMk continuous_id))
    simp only [map_add, map_smul]
    rw [integral_add (f := fun t => r • W i t (q i (D.R i / 2, t))) (((c1.const_smul r).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self) ((c2.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self),
      integral_smul, map_add, map_smul]
  const c i h := h1 i _ h

end MidFun

end SFT.Filler
