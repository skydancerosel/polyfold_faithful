import GWMemoir.General.GluedLinearNeckBound

/-!
# The remainders of the parametrix on the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3–§4.5.  For the filled
operator `𝒯 = NeckData.op` on a family of necks of arbitrary lengths `R_i ≥ 8` and its parametrix
`par = NeckData.par`, both `𝒯 ∘ par - 1` and `par ∘ 𝒯 - 1` gain a derivative and a weight, with
bounds which do not depend on the lengths.

* **`NeckData.op_par`**, **`NeckData.right_bound`**: `𝒯 (par ξ) - ξ` is bounded in `H^{k+1,δ'}` for
  `δ' ≤ δ + ρ`, if `ξ` is bounded in `H^{k,δ}`.
* `NeckData.IsFar h c₀`: `h` vanishes for `s ≤ 2`, and `h - κ c₀` is of class `H^{k,δ}`, where `κ`
  is a cut-off function and the constants `c₀` are the same at the two ends.
* **`NeckData.par_op`**, **`NeckData.left_bound`**: `par (𝒯 h) - h` is a constant, the same at the
  two ends, plus a function bounded in `H^{k+2,δ'}` for `δ' < min(ρ, 2π)`, if `h` is bounded in `H^{k+1,δ}`
  and `𝒯 h` in `H^{k,δ}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real NNReal ENNReal
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (stdCutoff isCutoff_stdCutoff IsCutoff βa F3 F4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {ι : Type*} {k : ℕ} {δ δ' : ℝ} {R : ι → ℝ}

/-! ## 1. Preliminaries -/

/-- Smooth functions supported in a fixed part of the cylinder. -/
lemma UniSmooth.toCyl {A : ι → ℝ × ℝ → V} {r : ℝ} (hδ : 0 ≤ δ)
    (hA : UniSmooth (fun _ x => (Icc (-r) r).indicator (fun _ => (1 : ℝ)) x.1) A) :
    UniCyl k δ A := by
  have hL := memLp_wt_neg (δ := 1) one_pos
  set K := Real.exp ((δ + 1) * r)
  have hle : ∀ x : ℝ × ℝ, ‖wt δ x * (Icc (-r) r).indicator (fun _ => (1 : ℝ)) x.1‖ ≤
      K * ‖wt (-1) x‖ := fun x => by
    rw [Real.norm_of_nonneg (mul_nonneg (wt_pos _ _).le (indicator_one_nonneg _ _)),
      Real.norm_of_nonneg (wt_pos _ _).le]
    by_cases hx : x.1 ∈ Icc (-r) r
    · rw [indicator_of_mem hx, mul_one, wt, wt, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := abs_le.2 hx
      nlinarith
    · rw [indicator_of_notMem hx, mul_zero]
      exact mul_nonneg (Real.exp_pos _).le (wt_pos _ _).le
  have hm : AEStronglyMeasurable
      (fun x : ℝ × ℝ => wt δ x * (Icc (-r) r).indicator (fun _ => (1 : ℝ)) x.1) cyl :=
    (continuous_wt δ).aestronglyMeasurable.mul
      ((measurable_const.indicator measurableSet_Icc).comp measurable_fst).aestronglyMeasurable
  refine UniCyl.of_smooth hδ (fun _ _ => indicator_one_nonneg _ _)
    (C := K * (eLpNorm (wt (-1)) 2 cyl).toReal) (fun _ => ⟨hL.of_le_mul hm
      (Eventually.of_forall hle), ?_⟩) hA
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall hle) 2).trans ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal hL.eLpNorm_ne_top]

lemma CylClass.congr' {F G : ℝ × ℝ → V} (h : CylClass k δ F) (e : ∀ x, F x = G x) :
    CylClass k δ G := by
  rwa [← show F = G from funext e]

/-- Functions of `s` with compact support. -/
lemma CylClass.of_cut {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) {r : ℝ} (hr : 0 ≤ r)
    (h0 : ∀ s, s ∉ Icc (-r) r → b s = 0) (hδ : 0 ≤ δ) (v : V) :
    CylClass k δ fun p : ℝ × ℝ => b p.1 • v := by
  have h1 : UniSmooth (fun (_ : Unit) x => (Icc (-r) r).indicator (fun _ => (1 : ℝ)) (x.1 - 0))
      fun _ (x : ℝ × ℝ) => b (x.1 - 0) :=
    uniSmooth_cut hb isClosed_Icc h0 (a₁ := -r - 1) (a₂ := r + 1) (c₁ := 0) (c₂ := 0)
      (fun s hs => h0 s fun h => by linarith [h.1]) (fun s hs => h0 s fun h => by linarith [h.2])
      fun _ => 0
  simp only [sub_zero] at h1
  exact (UniSmooth.toCyl (k := k) hδ
    (h1.smul_const (fun _ _ => indicator_one_nonneg _ _) (d := fun _ => v) fun _ => le_rfl)).member ()

/-- Products of one function with a smooth function, composed with a translation or a reflection. -/
lemma CylClass.smul_affine [FiniteDimensional ℝ V] {F : ℝ × ℝ → V} (h : CylClass k δ F) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (c : ℝ × ℝ) {A : ℝ × ℝ → ℝ}
    (hA : UniSmooth (fun (_ : Unit) _ => 1) fun _ => A) :
    CylClass k δ fun x => A x • F (c + ε • x) := by
  refine (h.uni.smul_affine h.nonneg hε (fun _ => c) hA (fun _ _ => zero_le_one)
    (K := Real.exp (δ * |c.1|)) fun i x => ?_).member ()
  rw [one_mul, wt, wt, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : |x.1| ≤ |(c + ε • x).1| + |c.1| := by
    have e : ε * x.1 = (c + ε • x).1 - c.1 := by simp
    have : |x.1| = |ε * x.1| := by rcases hε with rfl | rfl <;> simp
    rw [this, e]; exact abs_sub _ _
  nlinarith [h.nonneg]

lemma CylClass.mul_bdd [FiniteDimensional ℝ V] {F : ℝ × ℝ → V} (h : CylClass k δ F)
    {A : ℝ × ℝ → V →L[ℝ] W} (hA : UniSmooth (fun (_ : Unit) _ => 1) fun _ => A) :
    CylClass k δ fun x => A x (F x) :=
  (h.uni.mul h.nonneg hA (fun _ _ => zero_le_one) (K := 1) fun _ _ => le_rfl).member ()

/-- Matrices with bounds `w`, applied to bounded vectors. -/
lemma UniSmooth.apply_one {w : ι → ℝ × ℝ → ℝ} {A : ι → ℝ × ℝ → V →L[ℝ] W} {v : ι → ℝ × ℝ → V}
    (hA : UniSmooth w A) (hw : ∀ i x, 0 ≤ w i x) (hv : UniSmooth (fun _ _ => 1) v) :
    UniSmooth w fun i x => A i x (v i x) := by
  have := hA.bilin hv hw (fun _ _ => zero_le_one) (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
  simp only [mul_one] at this
  exact this

lemma UniSmooth.one_apply {w : ι → ℝ × ℝ → ℝ} {A : ι → ℝ × ℝ → V →L[ℝ] W} {v : ι → ℝ × ℝ → V}
    (hA : UniSmooth (fun _ _ => 1) A) (hw : ∀ i x, 0 ≤ w i x) (hv : UniSmooth w v) :
    UniSmooth w fun i x => A i x (v i x) := by
  have := hA.bilin hv (fun _ _ => zero_le_one) hw (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
  simp only [one_mul] at this
  exact this

/-- Families on the neck which vanish off `2 ≤ s ≤ R/2 + 1`. -/
lemma UniNeck.toCyl {q : ι → ℝ × ℝ → V} (h : UniNeck k δ R q)
    (h0 : ∀ i x, x.1 ≤ 2 ∨ R i / 2 + 1 ≤ x.1 → q i x = 0) : UniCyl k δ q := by
  obtain ⟨χ, hχ, hχ1⟩ := exists_slab R 1 2
  refine (h χ hχ).congr fun i x => ?_
  by_cases hx : x.1 ≤ 2 ∨ R i / 2 + 1 ≤ x.1
  · rw [h0 i x hx, smul_zero]
  · push Not at hx
    rw [hχ1 i x ⟨by linarith [hx.1], by linarith [hx.2]⟩, one_smul]

/-- The cut-off function `κ`: `0` for `s ≤ 2` and `1` for `s ≥ 3`. -/
def capCut (s : ℝ) : ℝ := Real.smoothTransition (s - 2)

lemma contDiff_capCut : ContDiff ℝ ∞ capCut :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

lemma capCut_zero {s : ℝ} (hs : s ≤ 2) : capCut s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma capCut_one {s : ℝ} (hs : 3 ≤ s) : capCut s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma uniSmooth_capCut : UniSmooth (fun (_ : ι) _ => 1) fun _ (x : ℝ × ℝ) => capCut x.1 := by
  have := (uniSmooth_cut (ι := ι) contDiff_capCut isClosed_univ
    (fun s hs => absurd (mem_univ s) hs) (a₁ := 2) (a₂ := 3) (c₁ := 0) (c₂ := 1)
    (fun s hs => capCut_zero hs) (fun s hs => capCut_one hs) fun _ => 0).mono
    (fun _ _ => indicator_one_nonneg _ _) (w' := fun _ _ => 1) (K := 1) fun i x => by simp
  simpa using this

namespace NeckData

variable {D : NeckData E ι} {ξ h : ι → ℝ × ℝ → E}

/-! ## 2. The right remainder -/

lemma q_refl (ξ : ι → ℝ × ℝ → E) : D.rf (D.q ξ) = D.q ξ := by
  funext i x
  change D.q ξ (D.inv i) (D.c i - x) = _
  simp only [q]
  rw [show D.Φ (D.inv i) (D.c i - x) = D.Φ i x from D.Φ_refl i x]
  congr 1
  change D.rf (D.w ξ) i x = _
  rw [w_eq_two, rf_two]

lemma q_per (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) (s t : ℝ) :
    D.q ξ i (s, t + 1) = D.q ξ i (s, t) := by
  rw [q, q, Φ_per, w_eq_two, two_per h0 h1 hk (uni_rhs h0.le hξ)]

lemma antC_refl (ξ : ι → ℝ × ℝ → E) (i : ι) (y : ℝ × ℝ) :
    D.antC ξ (D.inv i) y = D.antC ξ i (-y) := by
  have h := rf_antF (D := D) ξ i (-y + D.c₂ i)
  change D.antF ξ (D.inv i) (D.c i - (-y + D.c₂ i)) = _ at h
  rw [antC, antC, c₂_inv, ← h]
  congr 2
  rw [← c₂_add]; abel

lemma antSol_inv (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) :
    D.antSol ξ (D.inv i) =
      ((D.antSol ξ i).1, fun p => -(D.antSol ξ i).2 (-p) - (2 : ℝ) • (D.antSol ξ i).1) := by
  refine IsDbarSol.eq D.J_sq ?_
  have h2 := (dbarSol_spec D.J_sq h0 h1 hk (antC_class (D := D) i h0.le hξ)).2.reflect
  have e : (fun p => D.antC ξ i (-p)) = D.antC ξ (D.inv i) :=
    funext fun p => (antC_refl ξ i p).symm
  rw [e] at h2
  exact h2

lemma P_refl (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) (x : ℝ × ℝ) :
    D.rf (D.P ξ) i x = -D.P ξ i x := by
  change D.P ξ (D.inv i) (D.c i - x) = _
  rw [P, P, antSol_inv h0 h1 hk hξ, c₂_inv]
  have e : -(D.c i - x - D.c₂ i) = x - D.c₂ i := by rw [← c₂_add]; abel
  simp only [e]
  module

/-- The value at the node is the same at the two ends. -/
lemma parC_inv (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) :
    D.parC ξ (D.inv i) = D.parC ξ i := by
  rw [parC, parC, mean_inv (q_refl ξ) (q_per h0 h1 hk hξ), antSol_inv h0 h1 hk hξ]

/-- **The filled operator on the parametrix.** -/
theorem op_par (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι)
    (x : ℝ × ℝ) :
    D.op (D.par ξ) i x = ξ i x + F3 (D.b i x) • D.B i x (D.w ξ i x) := by
  obtain ⟨hg, ha⟩ := glu_of (q_refl ξ) (P_refl h0 h1 hk hξ)
    (mean_inv (q_refl ξ) (q_per h0 h1 hk hξ)) (h := D.par ξ) fun i x => rfl
  have e1 : D.lin (D.q ξ) i x = D.gluF ξ i x + D.B i x (D.w ξ i x) := by
    have e : (fun y => D.Ψ i y (D.q ξ i y)) = D.w ξ i := funext fun y => D.Ψ_Φ i y _
    have e' : D.Ψ i x (D.q ξ i x) = D.w ξ i x := D.Ψ_Φ i x _
    rw [lin, e, e']
    congr 1
    rw [w_eq_two, dbarC_two h0 h1 hk (uni_rhs h0.le hξ), b_refl,
      show D.Ψ (D.inv i) (D.c i - x) = D.Ψ i x from D.Ψ_refl i x,
      show D.gluF ξ (D.inv i) (D.c i - x) = -D.gluF ξ i x from rf_gluF ξ i x, map_neg,
      show D.b i x • D.Ψ i x (D.gluF ξ i x) - (1 - D.b i x) • -D.Ψ i x (D.gluF ξ i x) =
        D.Ψ i x (D.gluF ξ i x) by module, D.Φ_Ψ]
  have e2 : (2 : ℝ) • dbarC D.J (D.P ξ i) x = D.antF ξ i x := by
    have h2 := (dbarSol_spec D.J_sq h0 h1 hk (antC_class (D := D) i h0.le hξ)).2.choose_spec.2.2.2
      (x + -D.c₂ i)
    have e : D.P ξ i = fun y => (D.antSol ξ i).2 (y + -D.c₂ i) + (D.antSol ξ i).1 :=
      funext fun y => by rw [P, sub_eq_add_neg]
    rw [e, dbarC_add_const, dbarC_shift]
    refine (congrArg _ h2).trans ?_
    rw [antC, neg_add_cancel_right, smul_smul]
    norm_num
  rw [op, hg, ha, e1, e2]
  conv_rhs => rw [gluF_antF (D := D) ξ i x]
  module

/-- **The right remainder gains a derivative and the weight** `ρ`, uniformly. -/
theorem right_bound (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ)
    (h0' : 0 ≤ δ') (hd : δ' ≤ δ + D.ρ) :
    UniHalf (k + 1) δ' fun i x => D.op (D.par ξ) i x - ξ i x := by
  have h2 := ((uniNeck_two (D := D) h0 h1 hk (uni_rhs (D := D) h0.le hξ)).mul D.R_le D.ρ_pos.le h0' hd
    D.smooth_B).smul_one (D.uniSmooth_phi Neck.contDiff_F3)
  refine (h2.toHalf fun i x hx => ?_).congr fun i x _ => ?_
  · rw [b_zero hx, Neck.F3_zero, zero_smul]
  · rw [op_par h0 h1 hk hξ, add_sub_cancel_left]; rfl

/-! ## 3. The left remainder -/

variable (D) in
/-- **Sections near a node**: `h` vanishes for `s ≤ 2`, and `h - κ c₀` is of class `H^{k,δ}`, with
constants `c₀` which are the same at the two ends. -/
structure IsFar (k : ℕ) (δ : ℝ) (h : ι → ℝ × ℝ → E) (c₀ : ι → E) : Prop where
  zero : ∀ i x, x.1 ≤ 2 → h i x = 0
  inv : ∀ i, c₀ (D.inv i) = c₀ i
  cls : ∀ i, CylClass k δ fun x => h i x - capCut x.1 • c₀ i

section Left

variable {c₀ : ι → E}

lemma IsFar.per (H : D.IsFar k δ h c₀) (i : ι) (s t : ℝ) : h i (s, t + 1) = h i (s, t) := by
  have := (H.cls i).per s t
  simpa using this

lemma IsFar.differentiable (H : D.IsFar k δ h c₀) (hk : 3 ≤ k) (i : ι) : Differentiable ℝ (h i) := by
  have h1 := ((H.cls i).contDiff_one hk).differentiable (by simp)
  have h2 : Differentiable ℝ fun x : ℝ × ℝ => capCut x.1 • c₀ i :=
    ((contDiff_capCut.comp contDiff_fst).smul contDiff_const).differentiable (by simp)
  have e : h i = (fun x => h i x - capCut x.1 • c₀ i) + fun x => capCut x.1 • c₀ i :=
    funext fun x => by simp
  rw [e]
  exact h1.add h2

lemma rf_per (H : D.IsFar k δ h c₀) (i : ι) (s t : ℝ) : D.rf h i (s, t + 1) = D.rf h i (s, t) := by
  have := H.per (D.inv i) (D.R i - s) (D.ϑ i - t - 1)
  rw [rf, rf, show D.c i - (s, t + 1) = (D.R i - s, D.ϑ i - t - 1) from Prod.ext rfl
    (sub_add_eq_sub_sub _ _ _), ← this, sub_add_cancel]
  rfl

lemma glu_per (H : D.IsFar k δ h c₀) (i : ι) (s t : ℝ) :
    D.glu h i (s, t + 1) = D.glu h i (s, t) := by
  rw [glu, glu, H.per, rf_per H]; rfl

lemma glu_mean_inv (H : D.IsFar k δ h c₀) (i : ι) :
    D.mean (D.glu h) (D.inv i) = D.mean (D.glu h) i := mean_inv (rf_glu h) (glu_per H) i

/-- `⊕̂ (𝒯 h) = L (⊕ h)` and `⊖̂ (𝒯 h) = (∂_s + J ∂_t) ⊖ h`. -/
lemma gluF_op (H : D.IsFar k δ h c₀) :
    D.gluF (D.op h) = D.lin (D.glu h) ∧
      D.antF (D.op h) = fun i x => (2 : ℝ) • dbarC D.J (D.ant (D.mean (D.glu h)) h i) x := by
  refine gluF_of (rf_lin (rf_glu h)) (fun i x => ?_) fun i x => rfl
  change (2 : ℝ) • dbarC D.J (D.ant (D.mean (D.glu h)) h (D.inv i)) (D.c i - x) = _
  have e : D.ant (D.mean (D.glu h)) h (D.inv i) = fun y =>
      (-1 : ℝ) • D.ant (D.mean (D.glu h)) h i (D.c i - y) := funext fun y => by
    have := rf_ant (glu_mean_inv H) h i (D.c i - y)
    rw [neg_one_smul, ← this, rf, sub_sub_cancel]
  rw [e, dbarC_const_smul, dbarC_reflect, sub_sub_cancel]
  simp

/-- The function `β(s - R/2)` on one neck, as a function on the cylinder. -/
lemma phi_single {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : ι) :
    UniSmooth (fun (_ : Unit) _ => 1) fun _ x => φ (D.b i x) :=
  (D.uniSmooth_phi hφ).reindex fun _ => i

/-- The gluing is of class `H^{k,δ}` on each neck. -/
lemma glu_class (H : D.IsFar k δ h c₀) (hδ : 0 ≤ δ) (i : ι) : CylClass k δ (D.glu h i) := by
  have a := (H.cls i).smul_affine (Or.inl rfl) 0 (phi_single (D := D) contDiff_id i)
  have b := (H.cls (D.inv i)).smul_affine (Or.inr rfl) (D.c i)
    (phi_single (D := D) (φ := fun b => 1 - b) (contDiff_const.sub contDiff_id) i)
  have h8 := D.R_le i
  have hc : ContDiff ℝ ∞ fun s => D.β (s - D.R i / 2) * capCut s +
      (1 - D.β (s - D.R i / 2)) * capCut (D.R i - s) :=
    ((D.isCutoff.smooth.comp (contDiff_id.sub contDiff_const)).mul contDiff_capCut).add
      ((contDiff_const.sub (D.isCutoff.smooth.comp (contDiff_id.sub contDiff_const))).mul
        (contDiff_capCut.comp (contDiff_const.sub contDiff_id)))
  have d := CylClass.of_cut (k := k) (δ := δ) hc (r := D.R i) (by linarith) (fun s hs => by
    rcases lt_or_ge s 2 with h | h
    · rw [capCut_zero h.le, D.isCutoff.one_of_le _ (by linarith)]; simp
    · have h' : D.R i < s := by
        by_contra h'; exact hs ⟨by linarith, not_lt.1 h'⟩
      rw [capCut_zero (s := D.R i - s) (by linarith), D.isCutoff.zero_of_ge (by linarith)]; simp)
    hδ (c₀ i)
  refine ((a.add b).add d).congr' fun x => ?_
  simp only [glu, rf, H.inv, b_eq, id, one_smul, zero_add, neg_one_smul, ← sub_eq_add_neg,
    show (D.c i - x).1 = D.R i - x.1 from rfl]
  module

/-- The solution of the anti-glued part is `⊖ h`. -/
lemma antSol_op (H : D.IsFar k δ h c₀) (hk : 3 ≤ k) (h0 : 0 < δ) (h1 : δ < 2 * π) (i : ι) :
    D.antSol (D.op h) i = (D.mean (D.glu h) i - c₀ i, fun y =>
      D.ant (D.mean (D.glu h)) h i (y + D.c₂ i) - (D.mean (D.glu h) i - c₀ i)) := by
  refine IsDbarSol.eq D.J_sq ⟨δ, h0, h1, ?_, fun p => ?_⟩
  · set d := D.mean (D.glu h) i - c₀ i with hd
    have u : ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ →
        UniSmooth (fun (_ : Unit) _ => 1) fun _ (x : ℝ × ℝ) => φ (D.β x.1) := fun {φ} hφ => by
      have := (phi_single (D := D) hφ i).comp_affine (Or.inl rfl) fun _ => D.c₂ i
      simpa [b_eq, c₂] using this
    have a := ((H.cls (D.inv i)).mono hk h0.le le_rfl).smul_affine (Or.inr rfl) (D.c₂ i)
      (u contDiff_id)
    have b := ((H.cls i).mono hk h0.le le_rfl).smul_affine (Or.inl rfl) (D.c₂ i)
      (u (φ := fun b => -(1 - b)) (contDiff_const.sub contDiff_id).neg)
    have e := CylClass.of_cut (k := 3) (δ := δ) (b := fun s => 2 * (stdCutoff s - D.β s))
      (contDiff_const.mul (isCutoff_stdCutoff.smooth.sub D.isCutoff.smooth)) (r := 1) zero_le_one
      (fun s hs => by
        rcases lt_or_ge s (-1) with h | h
        · rw [isCutoff_stdCutoff.one_of_le _ h.le, D.isCutoff.one_of_le _ h.le]; simp
        · have h' : 1 < s := by
            by_contra h'; exact hs ⟨h, not_lt.1 h'⟩
          rw [isCutoff_stdCutoff.zero_of_ge h'.le, D.isCutoff.zero_of_ge h'.le]; simp) h0.le d
    refine ((a.add b).add e).congr' fun y => ?_
    have h8 := D.R_le i
    have e1 : D.c₂ i + (-1 : ℝ) • y = D.c i - (y + D.c₂ i) := by rw [← c₂_add]; module
    have e2 : D.c₂ i + (1 : ℝ) • y = y + D.c₂ i := by module
    have e3 : D.b i (y + D.c₂ i) = D.β y.1 := by rw [b_eq, c₂]; simp
    have e4 : D.β y.1 * capCut (D.c i - (y + D.c₂ i)).1 = D.β y.1 := by
      rcases le_or_gt y.1 1 with h | h
      · rw [capCut_one, mul_one]
        simp only [c, c₂, Prod.fst_sub, Prod.fst_add]; linarith
      · rw [D.isCutoff.zero_of_ge h.le, zero_mul]
    have e5 : (1 - D.β y.1) * capCut (y + D.c₂ i).1 = 1 - D.β y.1 := by
      rcases le_or_gt (-1) y.1 with h | h
      · rw [capCut_one, mul_one]
        simp only [c₂, Prod.fst_add]; linarith
      · rw [D.isCutoff.one_of_le _ h.le]; simp
    simp only [ant, rf, H.inv, e1, e2, e3, id]
    have e6 : ∀ v : E, D.β y.1 • (capCut (D.c i - (y + D.c₂ i)).1 • v) = D.β y.1 • v := fun v => by
      rw [smul_smul, e4]
    have e7 : ∀ v : E, -(1 - D.β y.1) • (capCut (y + D.c₂ i).1 • v) = -(1 - D.β y.1) • v :=
      fun v => by rw [neg_smul, neg_smul, smul_smul, e5]
    rw [smul_sub (D.β y.1), smul_sub (-(1 - D.β y.1)), e6, e7, hd]
    module
  · rw [show (fun y => D.ant (D.mean (D.glu h)) h i (y + D.c₂ i) - (D.mean (D.glu h) i - c₀ i)) =
      fun y => D.ant (D.mean (D.glu h)) h i (y + D.c₂ i) + -(D.mean (D.glu h) i - c₀ i) from
      funext fun y => sub_eq_add_neg _ _, dbarC_add_const, dbarC_shift, (gluF_op H).2]
    simp only [smul_smul]
    norm_num

variable (D) in
/-- The term of order zero, `β_a Ψ B Ψ (⊕ h)`. -/
def zer (h : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i x =>
  D.b i x • D.Ψ i x (D.B i x (D.Ψ i x (D.glu h i x)))

/-- **The term of order zero is bounded with a better weight.** -/
theorem uni_zer (H : D.IsFar k δ h c₀) (h0 : 0 < δ) (h0' : 0 < δ') (h1' : δ' < D.ρ)
    (hh : UniCyl k δ fun i x => h i x - capCut x.1 • c₀ i) {C : ℝ} (hC : ∀ i, ‖c₀ i‖ ≤ C) :
    UniCyl k δ' (D.zer h) := by
  have hΨ := D.smooth_Ψ
  have hd : δ' ≤ δ + D.ρ := by linarith
  have a : UniNeck k δ D.R fun i x => _ := (hh.toNeck h0.le).smul_one (D.uniSmooth_phi contDiff_id)
  have b : UniNeck k δ D.R fun i x => _ :=
    ((hh.reindex D.inv).toNeck_refl D.R_le h0.le D.ϑ).smul_one
      (D.uniSmooth_phi (φ := fun b => 1 - b) (contDiff_const.sub contDiff_id))
  have e := (((a.add b).mul_one D.R_le h0.le hΨ).mul D.R_le D.ρ_pos.le h0'.le hd
    D.smooth_B).mul_one D.R_le h0'.le hΨ
  have u1 : UniSmooth (fun _ _ => 1) fun i (x : ℝ × ℝ) =>
      (id (D.b i x) • capCut x.1 + (1 - D.b i x) • capCut (D.c i + (-1 : ℝ) • x).1) • c₀ i :=
    ((UniSmooth.smul_one (fun _ _ => zero_le_one) (D.uniSmooth_phi contDiff_id)
      uniSmooth_capCut).add (UniSmooth.smul_one (fun _ _ => zero_le_one)
        (D.uniSmooth_phi (φ := fun b => 1 - b) (contDiff_const.sub contDiff_id))
        (uniSmooth_capCut.comp_affine (Or.inr rfl) D.c))).smul_const (fun _ _ => zero_le_one) hC
  have f : UniNeck k δ' D.R fun i x => _ := UniNeck.of_smooth D.R_le h0'.le h1'
    (hΨ.one_apply (fun _ _ => neckWt_nonneg _ _) (D.smooth_B.apply_one
      (fun _ _ => neckWt_nonneg _ _) (hΨ.apply_one (fun _ _ => zero_le_one) u1)))
  have g : UniNeck k δ' D.R (D.zer h) := by
    refine ((e.add f).smul_one (D.uniSmooth_phi contDiff_id)).congr fun i x _ => ?_
    simp only [zer, id]
    rw [← map_add, ← map_add, ← map_add]
    congr 4
    simp only [glu, rf, H.inv, neg_one_smul, ← sub_eq_add_neg, smul_eq_mul,
      show ((D.R i, D.ϑ i) : ℝ × ℝ) = D.c i from rfl]
    module
  refine g.toCyl fun i x hx => ?_
  rcases hx with hx | hx
  · have h8 := D.R_le i
    have : D.glu h i x = 0 := by
      rw [glu, H.zero i x hx, b_one (by linarith)]; simp
    rw [zer, this]; simp
  · rw [zer, b_zero hx, zero_smul]

variable (D) in
/-- `Ψ (⊕ h)`. -/
def gau (h : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i y => D.Ψ i y (D.glu h i y)

lemma differentiable_glu (H : D.IsFar k δ h c₀) (hk : 3 ≤ k) (hδ : 0 ≤ δ) (i : ι) :
    Differentiable ℝ (D.glu h i) :=
  ((glu_class H hδ i).contDiff_one hk).differentiable (by simp)

lemma differentiable_gau (H : D.IsFar k δ h c₀) (hk : 3 ≤ k) (hδ : 0 ≤ δ) (i : ι) :
    Differentiable ℝ (D.gau h i) :=
  (differentiable_Ψ i).clm_apply (differentiable_glu H hk hδ i)

lemma gau_refl (h : ι → ℝ × ℝ → E) (i : ι) (x : ℝ × ℝ) :
    D.gau h (D.inv i) x = D.gau h i (D.c i - x) := by
  have h2 := D.Ψ_refl i (D.c i - x)
  have h3 := congrFun (congrFun (rf_glu (D := D) h) i) (D.c i - x)
  rw [show ((D.R i, D.ϑ i) : ℝ × ℝ) = D.c i from rfl, sub_sub_cancel] at h2
  rw [rf, sub_sub_cancel] at h3
  rw [gau, gau, h2, h3]

/-- The solutions with right side `½ β_a (∂_s + J ∂_t) v`, `v = Ψ (⊕ h)`, give `v` up to a constant. -/
theorem two_gau (H : D.IsFar k δ h c₀) (hk : 3 ≤ k) (h0 : 0 < δ) (h1 : δ < 2 * π)
    {G : ι → ℝ × ℝ → E} {k' : ℕ} (hk' : 2 ≤ k') (hG : UniCyl k' δ G)
    (e : ∀ i x, G i x = D.b i x • dbarC D.J (D.gau h i) x) (i : ι) (x : ℝ × ℝ) :
    D.two G i x = D.gau h i x - (2 : ℝ) • (dbarSol D.J (G i)).1 := by
  set κ := (dbarSol D.J (G i)).1 with hκ
  set κ' := (dbarSol D.J (G (D.inv i))).1 with hκ'
  have s1 := (dbarSol_spec D.J_sq h0 h1 hk' (hG.member i)).1.mono (show 3 ≤ k' + 1 by omega)
    h0.le le_rfl
  have s2 := (dbarSol_spec D.J_sq h0 h1 hk' (hG.member (D.inv i))).1.mono
    (show 3 ≤ k' + 1 by omega) h0.le le_rfl
  have h8 := D.R_le i
  have a := CylClass.smul_affine s2 (Or.inr rfl) (D.c i)
    (UniSmooth.const (c := fun _ : Unit => (1 : ℝ)) (C := 1) fun _ => by simp)
  have v : CylClass 3 δ (D.gau h i) := ((glu_class H h0.le i).mono hk h0.le le_rfl).mul_bdd
    (D.smooth_Ψ.reindex fun _ => i)
  have d := CylClass.of_cut (k := 3) (δ := δ)
    (b := fun s => 2 * (1 - stdCutoff s - stdCutoff (D.R i - s)))
    (contDiff_const.mul ((contDiff_const.sub isCutoff_stdCutoff.smooth).sub
      (isCutoff_stdCutoff.smooth.comp (contDiff_const.sub contDiff_id)))) (r := D.R i + 1)
    (by linarith) (fun s hs => by
      rcases lt_or_ge s (-1) with h | h
      · rw [isCutoff_stdCutoff.one_of_le _ h.le, isCutoff_stdCutoff.zero_of_ge (by linarith)]; simp
      · have h' : D.R i + 1 < s := by
          by_contra h'; exact hs ⟨by linarith, not_lt.1 h'⟩
        rw [isCutoff_stdCutoff.zero_of_ge (by linarith), isCutoff_stdCutoff.one_of_le _ (by linarith)]
        simp) h0.le κ'
  have key : IsDbarSol D.J (fun _ => 0) (κ - κ', fun y => (D.two G i y - D.gau h i y) +
      (2 : ℝ) • κ') := by
    refine ⟨δ, h0, h1, ?_, fun p => ?_⟩
    · refine (((CylClass.add s1 a).sub v).add d).congr' fun y => ?_
      have e1 : D.c i + (-1 : ℝ) • y = D.c i - y := by module
      simp only [e1, one_smul, two, ← hκ, ← hκ', show (D.c i - y).1 = D.R i - y.1 from rfl]
      module
    · have e2 : dbarC D.J (D.gau h (D.inv i)) (D.c i - p) = -dbarC D.J (D.gau h i) p := by
        rw [show D.gau h (D.inv i) = fun y => D.gau h i (D.c i - y) from
          funext fun y => gau_refl h i y, dbarC_reflect, sub_sub_cancel]
      rw [dbarC_add_const, dbarC_sub (differentiable_two h0 h1 hk' hG i p)
        (differentiable_gau H hk h0.le i p), dbarC_two h0 h1 hk' hG, e, e, b_refl, e2]
      module
  have k1 := (key.eq D.J_sq).symm.trans (dbarSol_zero D.J_sq)
  have k2 : κ = κ' := sub_eq_zero.1 (congrArg Prod.fst k1)
  have k3 : (D.two G i x - D.gau h i x) + (2 : ℝ) • κ' = 0 := congrFun (congrArg Prod.snd k1) x
  rw [← k2] at k3
  rw [← sub_eq_zero, ← k3]; abel

lemma mean_add {q q' : ι → ℝ × ℝ → E} (hq : ∀ i, Continuous (q i)) (hq' : ∀ i, Continuous (q' i))
    (i : ι) : D.mean (fun i x => q i x + q' i x) i = D.mean q i + D.mean q' i := by
  have h1 : ∀ {q : ι → ℝ × ℝ → E}, (∀ i, Continuous (q i)) →
      IntegrableOn (fun t => q i (D.R i / 2, t)) (Ioc (0 : ℝ) 1) := fun {q} hq =>
    (((hq i).comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
      (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  exact integral_add (h1 hq) (h1 hq')

/-- **The parametrix on the filled operator**: there are functions `N` and constants `κ` with
`par (𝒯 h) - h = (N̄ - 2κ) + F₃(β_a) (N - N̄)`, `N̄` the mean value of `N` in the middle of the neck,
which are bounded in `H^{k+2,δ'}`, `δ' < 2π`. -/
theorem par_op (hk : 2 ≤ k) (h0 : 0 < δ) (h1 : δ < 2 * π) (h0' : 0 < δ') (h1' : δ' < 2 * π)
    (hρ : δ' < D.ρ) (hz : ∀ i x, x.1 ≤ 2 → h i x = 0) (hi : ∀ i, c₀ (D.inv i) = c₀ i)
    (hh : UniCyl (k + 1) δ fun i x => h i x - capCut x.1 • c₀ i) {C : ℝ} (hC : ∀ i, ‖c₀ i‖ ≤ C)
    (hop : UniCyl k δ (D.op h)) :
    ∃ (N : ι → ℝ × ℝ → E) (κ : ι → E), UniNeck (k + 2) δ' D.R N ∧ (∃ C', ∀ i, ‖κ i‖ ≤ C') ∧
      (∀ i, D.parC (D.op h) i = c₀ i + (D.mean N i - (2 : ℝ) • κ i)) ∧
      ∀ i x, D.par (D.op h) i x - h i x = (D.mean N i - (2 : ℝ) • κ i) +
        F3 (D.b i x) • (N i x - D.mean N i) := by
  have H : D.IsFar (k + 1) δ h c₀ := ⟨hz, hi, fun i => hh.member i⟩
  have hzer := uni_zer H h0 h0' hρ hh hC
  set δ₀ := min δ δ' with hδ₀
  have p0 : 0 < δ₀ := lt_min h0 h0'
  have p1 : δ₀ < 2 * π := (min_le_left _ _).trans_lt h1
  have hr := uni_rhs (D := D) h0.le hop
  have z0 := hzer.mono (Nat.le_succ k) p0.le (min_le_right δ δ')
  have hG := (hr.mono le_rfl p0.le (min_le_left δ δ')).sub z0
  have eG : ∀ i x, D.b i x • D.Ψ i x (D.gluF (D.op h) i x) - D.zer h i x =
      D.b i x • dbarC D.J (D.gau h i) x := fun i x => by
    rw [(gluF_op H).1, lin, map_add, D.Ψ_Φ, zer, smul_add, add_sub_cancel_right]
    rfl
  obtain ⟨Cκ, hκ⟩ := (hG.dbarSol D.J_sq p0 p1 hk).1
  set κ : ι → E := fun i => (dbarSol D.J fun x =>
    D.b i x • D.Ψ i x (D.gluF (D.op h) i x) - D.zer h i x).1 with hκd
  have hw : ∀ i x, D.w (D.op h) i x = D.gau h i x - (2 : ℝ) • κ i + D.two (D.zer h) i x :=
    fun i x => by
      have H0 : D.IsFar (k + 1) δ₀ h c₀ :=
        ⟨hz, hi, fun i => (H.cls i).mono le_rfl p0.le (min_le_left _ _)⟩
      rw [← two_gau H0 (by omega) p0 p1 hk hG eG i x, w_eq_two]
      have hs : ∀ j, dbarSol D.J (fun x => D.b j x • D.Ψ j x (D.gluF (D.op h) j x)) =
          dbarSol D.J (fun x => D.b j x • D.Ψ j x (D.gluF (D.op h) j x) - D.zer h j x) +
            dbarSol D.J (D.zer h j) := fun j => by
        have := (dbarSol_spec D.J_sq p0 p1 hk (hG.member j)).2.add
          (dbarSol_spec D.J_sq p0 p1 hk (z0.member j)).2
        simp only [sub_add_cancel] at this
        exact this.eq D.J_sq
      simp only [two, hs, Prod.snd_add, Pi.add_apply]
      abel
  -- the function `N`
  set N : ι → ℝ × ℝ → E := fun i x => D.Φ i x (D.two (D.zer h) i x) -
    (D.Φ i x - D.A i) ((2 : ℝ) • κ i) with hNd
  have hN : UniNeck (k + 2) δ' D.R N := by
    have hκ2 : ∀ i, ‖(2 : ℝ) • κ i‖ ≤ 2 * Cκ := fun i => by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      exact mul_le_mul_of_nonneg_left (hκ i) zero_le_two
    exact ((uniNeck_two h0' h1' (by omega) hzer).mul_one D.R_le h0'.le
      D.uniSmooth_Φ).sub (UniNeck.of_smooth D.R_le h0'.le hρ
        (D.smooth_Φ.apply_one (fun _ _ => neckWt_nonneg _ _) (UniSmooth.const hκ2)))
  obtain ⟨CA, hCA⟩ := D.A_le
  set κ' : ι → E := fun i => D.A i (κ i) with hκ'
  have hq : ∀ i x, D.q (D.op h) i x = D.glu h i x + (N i x + -((2 : ℝ) • κ' i)) := fun i x => by
    rw [q, hw, map_add, map_sub, gau, D.Φ_Ψ, hNd]
    simp only [sub_apply, map_smul, hκ']
    module
  have cN : ∀ i, Continuous (N i) := fun i => by
    have a1 := (differentiable_Φ (D := D) i).continuous
    have a2 := (differentiable_two (D := D) h0' h1' (by omega) hzer i).continuous
    exact (a1.clm_apply a2).sub ((a1.sub continuous_const).clm_apply continuous_const)
  have hm : ∀ i, D.mean (D.q (D.op h)) i = D.mean (D.glu h) i + (D.mean N i - (2 : ℝ) • κ' i) :=
    fun i => by
      rw [show D.q (D.op h) = fun i x => D.glu h i x + (N i x + -((2 : ℝ) • κ' i)) from
        funext fun i => funext fun x => hq i x,
        mean_add (q := D.glu h) (q' := fun i x => N i x + -((2 : ℝ) • κ' i))
          (fun i => (glu_class H h0.le i).cont) (fun i => (cN i).add continuous_const),
        mean_add_const (q := N) (q' := fun i x => N i x + -((2 : ℝ) • κ' i)) cN
          (fun i => -((2 : ℝ) • κ' i)) fun i t => rfl, ← sub_eq_add_neg]
  have ha := antSol_op H (by omega) h0 h1
  refine ⟨N, κ', hN, ⟨CA * Cκ, fun i => (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hCA i) (hκ i) (norm_nonneg _) ((norm_nonneg _).trans (hCA i)))⟩, fun i => ?_, fun i x => ?_⟩
  · rw [parC, hm, ha]; module
  · have e1 : D.P (D.op h) i x = D.ant (D.mean (D.glu h)) h i x := by
      rw [P, ha]
      simp only [sub_add_cancel]
    rw [par, hm, hq, e1]
    conv_lhs => rw [glu_ant (D := D) (D.mean (D.glu h)) h i x]
    module

/-- **The left remainder gains a derivative, and the weight up to `2π`**, uniformly in the lengths
of the necks: `par (𝒯 h) - h` is a bounded constant, the same at the two ends, plus a function
bounded in `H^{k+2,δ'}`. -/
theorem left_bound (hk : 2 ≤ k) (h0 : 0 < δ) (h1 : δ < 2 * π) (h0' : 0 < δ') (h1' : δ' < 2 * π)
    (hρ : δ' < D.ρ) (hz : ∀ i x, x.1 ≤ 2 → h i x = 0) (hi : ∀ i, c₀ (D.inv i) = c₀ i)
    (hh : UniCyl (k + 1) δ fun i x => h i x - capCut x.1 • c₀ i) {C : ℝ} (hC : ∀ i, ‖c₀ i‖ ≤ C)
    (hop : UniCyl k δ (D.op h)) :
    (∃ C', ∀ i, ‖D.parC (D.op h) i - c₀ i‖ ≤ C') ∧
      UniHalf (k + 2) δ' fun i x =>
        D.par (D.op h) i x - h i x - (D.parC (D.op h) i - c₀ i) := by
  obtain ⟨N, κ, hN, ⟨Cκ, hκ⟩, e1, e2⟩ := par_op hk h0 h1 h0' h1' hρ hz hi hh hC hop
  obtain ⟨B, hB0, hB⟩ := exists_mean (D := D) (by omega) h0'.le hN
  refine ⟨⟨B + 2 * Cκ, fun i => ?_⟩, ?_⟩
  · rw [e1, add_sub_cancel_left]
    refine (norm_sub_le _ _).trans (add_le_add ((hB i).trans ?_) ?_)
    · refine mul_le_of_le_one_right hB0 (Real.exp_le_one_iff.2 ?_)
      have := D.R_le i
      nlinarith
    · rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      exact mul_le_mul_of_nonneg_left (hκ i) zero_le_two
  · have h2 := (hN.sub (UniNeck.of_const h0' hB)).smul_one (D.uniSmooth_phi Neck.contDiff_F3)
    refine (h2.toHalf fun i x hx => ?_).congr fun i x _ => ?_
    · rw [b_zero hx, Neck.F3_zero, zero_smul]
    · rw [e1, e2]; abel

end Left

end NeckData

end GWMemoir.General
