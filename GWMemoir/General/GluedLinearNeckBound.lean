import GWMemoir.General.GluedLinearNeck

/-!
# Uniform bounds for the parametrix on the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3–§4.5: the parametrix
`NeckData.par` of the filled operator `NeckData.op` on a family of necks of arbitrary lengths
`R_i ≥ 8`.  All bounds are uniform in the family, hence they do not depend on the gluing
parameter.

* `UniHalf k δ q`: `A_i q_i` is bounded in `H^{k,δ}` for cut-off functions `A_i` vanishing for
  `s ≤ 1`.
* **`NeckData.par_bound`**: `par ξ` is a common constant for the two ends plus a function bounded in
  `H^{k+1,δ}`, if `ξ` is bounded in `H^{k,δ}`.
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

/-- Scaling of the bounds. -/
lemma UniSmooth.scale {w : ι → ℝ × ℝ → ℝ} {A : ι → ℝ × ℝ → V} (h : UniSmooth w A)
    (hw : ∀ i x, 0 ≤ w i x) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    UniSmooth (fun i x => a i * w i x) fun i x => a i • A i x := by
  refine ⟨fun i => contDiff_const.smul (h.smooth i), fun i s t => by simp only [h.per],
    fun n => ?_⟩
  obtain ⟨B, hB0, hB⟩ := h.bound' hw n
  refine ⟨B, fun i x => ?_⟩
  have h1 := (a i • ContinuousLinearMap.id ℝ V).norm_iteratedFDeriv_comp_left
    ((h.smooth i).contDiffAt (x := x)) (n := n) (by exact_mod_cast le_top)
  have h2 : ‖a i • ContinuousLinearMap.id ℝ V‖ ≤ a i := by
    rw [norm_smul, Real.norm_of_nonneg (ha i)]
    exact mul_le_of_le_one_right (ha i) ContinuousLinearMap.norm_id_le
  refine h1.trans ((mul_le_mul h2 (hB i x) (norm_nonneg _) (ha i)).trans (le_of_eq ?_))
  ring

/-- Constants depending on the index. -/
lemma UniSmooth.smul_const {w : ι → ℝ × ℝ → ℝ} {A : ι → ℝ × ℝ → ℝ} (h : UniSmooth w A)
    (hw : ∀ i x, 0 ≤ w i x) {d : ι → V} {C : ℝ} (hd : ∀ i, ‖d i‖ ≤ C) :
    UniSmooth w fun i x => A i x • d i :=
  UniSmooth.smul_one hw h (UniSmooth.const hd)

/-- A single function is a bounded family. -/
lemma CylClass.uni {F : ℝ × ℝ → V} (h : CylClass k δ F) : UniCyl k δ fun _ : Unit => F :=
  ⟨fun _ => h.cont, fun _ => h.per, fun ℓ => by
    obtain ⟨hδ, a, ha⟩ := h.cls ℓ
    exact ⟨‖a‖, fun _ => ⟨hδ, a, ha, le_rfl⟩⟩⟩

lemma CylClass.reflect [FiniteDimensional ℝ V] {F : ℝ × ℝ → V} (h : CylClass k δ F) :
    CylClass k δ fun p => F (-p) := by
  have h1 := h.uni.smul_affine h.nonneg (Or.inr rfl) (fun _ => 0)
    (UniSmooth.const (c := fun _ : Unit => (1 : ℝ)) (C := 1) fun _ => by simp)
    (fun _ _ => zero_le_one) (K := 1) fun i x => by simp [wt]
  simpa using h1.member ()

lemma stdCutoff_neg (s : ℝ) : stdCutoff (-s) = 1 - stdCutoff s := by
  linarith [isCutoff_stdCutoff.symm s]

lemma IsDbarSol.reflect {J : E →L[ℝ] E} {G : ℝ × ℝ → E} {x : E × (ℝ × ℝ → E)}
    (hx : IsDbarSol J G x) :
    IsDbarSol J (fun p => G (-p)) (x.1, fun p => -x.2 (-p) - (2 : ℝ) • x.1) := by
  obtain ⟨δ, h0, h1, h2, h3⟩ := hx
  refine ⟨δ, h0, h1, ?_, fun p => ?_⟩
  · have h4 := (CylClass.reflect h2).const_smul (-1)
    have e : (fun p : ℝ × ℝ => (-1 : ℝ) • (x.2 (-p) + (2 * stdCutoff (-p).1) • x.1)) =
        fun p => -x.2 (-p) - (2 : ℝ) • x.1 + (2 * stdCutoff p.1) • x.1 := funext fun p => by
      rw [Prod.fst_neg, stdCutoff_neg]; module
    rw [e] at h4
    exact h4
  · have h5 := dbarC_reflect J x.2 0 p
    simp only [zero_sub] at h5
    simp only [sub_eq_add_neg]
    rw [dbarC_add_const, show (fun p => -x.2 (-p)) = fun p => (-1 : ℝ) • x.2 (-p) from
      funext fun p => (neg_one_smul _ _).symm, dbarC_const_smul, h5, h3]
    simp

lemma dbarSol_smul {J : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v) (h0 : 0 < δ) (h1 : δ < 2 * π)
    (hk : 2 ≤ k) {G : ℝ × ℝ → E} (hG : CylClass k δ G) (c : ℝ) :
    dbarSol J (fun p => c • G p) = c • dbarSol J G :=
  ((dbarSol_spec hJ h0 h1 hk hG).2.smul c).eq hJ

lemma IsDbarSol.differentiable {J : E →L[ℝ] E} {G : ℝ × ℝ → E} {x : E × (ℝ × ℝ → E)}
    (hx : IsDbarSol J G x) : Differentiable ℝ x.2 := by
  obtain ⟨δ, h0, h1, h2, h3⟩ := hx
  exact (h2.contDiff_one le_rfl).differentiable (by simp)

lemma IsDbarSol.periodic {J : E →L[ℝ] E} {G : ℝ × ℝ → E} {x : E × (ℝ × ℝ → E)}
    (hx : IsDbarSol J G x) (s t : ℝ) : x.2 (s, t + 1) = x.2 (s, t) := by
  obtain ⟨δ, h0, h1, h2, h3⟩ := hx
  have := h2.per s t
  simpa using this

/-- **Bounded families on the half cylinders** `s ≥ 1`. -/
def UniHalf (k : ℕ) (δ : ℝ) (q : ι → ℝ × ℝ → V) : Prop :=
  ∀ A : ι → ℝ × ℝ → ℝ, UniSmooth (fun _ x => (Ici 1).indicator (fun _ => (1 : ℝ)) x.1) A →
    UniCyl k δ fun i x => A i x • q i x

namespace UniHalf

variable {q q' : ι → ℝ × ℝ → V}

lemma add (h : UniHalf k δ q) (h' : UniHalf k δ q') : UniHalf k δ fun i x => q i x + q' i x :=
  fun A hA => ((h A hA).add (h' A hA)).congr fun i x => (smul_add _ _ _).symm

lemma congr (h : UniHalf k δ q) (e : ∀ i x, 1 ≤ x.1 → q i x = q' i x) : UniHalf k δ q' :=
  fun A hA => (h A hA).congr fun i x => by
    by_cases hx : 1 ≤ x.1
    · rw [e i x hx]
    · rw [hA.zero_of (indicator_of_notMem hx _), zero_smul, zero_smul]

lemma _root_.GWMemoir.General.UniCyl.toHalf [FiniteDimensional ℝ V] (hδ : 0 ≤ δ)
    (h : UniCyl k δ q) : UniHalf k δ q := fun _ hA =>
  h.smul hδ hA (fun _ _ => indicator_one_nonneg _ _) (K := 1) fun i x =>
    mul_le_mul_of_nonneg_right (indicator_le_self' (f := fun _ => (1 : ℝ))
      (fun _ _ => zero_le_one) x.1) (wt_pos _ _).le

/-- Families on the neck which vanish for `s ≥ R/2 + 1`. -/
lemma _root_.GWMemoir.General.UniNeck.toHalf (h : UniNeck k δ R q)
    (h0 : ∀ i x, R i / 2 + 1 ≤ x.1 → q i x = 0) : UniHalf k δ q := fun A hA => by
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := exists_smooth_step_function
  have h1 : UniSmooth (fun (i : ι) x => (Iic (0 : ℝ)).indicator (fun _ => (1 : ℝ))
      (x.1 - (R i / 2 + 2))) fun i (x : ℝ × ℝ) => φ (-(x.1 - (R i / 2 + 2))) :=
    uniSmooth_cut (b := fun s => φ (-s)) (hφ.comp contDiff_neg) (isClosed_Iic (a := (0 : ℝ)))
      (fun s hs => hφ0 _ (by have := not_le.1 (show ¬ s ≤ 0 from hs); linarith)) (a₁ := -1)
      (a₂ := 0) (c₁ := 1) (c₂ := 0) (fun s hs => hφ1 _ (by linarith))
      (fun s hs => hφ0 _ (by linarith)) _
  have h2 : NeckCut R fun i x => A i x * φ (-(x.1 - (R i / 2 + 2))) := by
    refine (hA.bilin h1 (fun _ _ => indicator_one_nonneg _ _) (fun _ _ => indicator_one_nonneg _ _)
      (ContinuousLinearMap.mul ℝ ℝ)).mono (fun _ _ => mul_nonneg (indicator_one_nonneg _ _)
        (indicator_one_nonneg _ _)) (K := 1) fun i x => ?_
    rw [one_mul, neckInd]
    by_cases a : 1 ≤ x.1 <;> by_cases b : x.1 ≤ R i / 2 + 2 <;> simp [indicator, a, b]
  refine (h _ h2).congr fun i x => ?_
  by_cases hx : R i / 2 + 1 ≤ x.1
  · rw [h0 i x hx, smul_zero, smul_zero]
  · rw [hφ1 _ (by linarith [not_le.1 hx]), mul_one]

end UniHalf

namespace NeckData

variable {D : NeckData E ι} {ξ h : ι → ℝ × ℝ → E}

/-! ## 2. The cut-off functions and the matrices -/

lemma b_eq (i : ι) (x : ℝ × ℝ) : D.b i x = D.β (x.1 - D.R i / 2) := rfl

lemma b_one {i : ι} {x : ℝ × ℝ} (hx : x.1 ≤ D.R i / 2 - 1) : D.b i x = 1 :=
  Neck.βa_one D.isCutoff hx

lemma b_zero {i : ι} {x : ℝ × ℝ} (hx : D.R i / 2 + 1 ≤ x.1) : D.b i x = 0 :=
  Neck.βa_zero D.isCutoff hx

variable (D) in
/-- Functions of `β_a`. -/
lemma uniSmooth_phi {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    UniSmooth (fun _ _ => 1) fun i x => φ (D.b i x) :=
  (uniSmooth_cut (b := fun s => φ (D.β s)) (hφ.comp D.isCutoff.smooth) isClosed_univ
    (fun s hs => absurd (mem_univ s) hs) (a₁ := -1) (a₂ := 1) (c₁ := φ 1) (c₂ := φ 0)
    (fun s hs => by rw [D.isCutoff.one_of_le s hs]) (fun s hs => by rw [D.isCutoff.zero_of_ge hs])
    fun i => D.R i / 2).mono (fun _ _ => indicator_one_nonneg _ _) (K := 1) fun i x => by simp

variable (D) in
/-- Functions of `β_a` which vanish for `β_a = 0` and `β_a = 1`. -/
lemma uniSmooth_phi_mid {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : φ 0 = 0) (h1 : φ 1 = 0) :
    UniSmooth (fun i x => (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x.1 - D.R i / 2))
      fun i x => φ (D.b i x) :=
  uniSmooth_cut (b := fun s => φ (D.β s)) (hφ.comp D.isCutoff.smooth) isClosed_Icc
    (fun s hs => by
      rcases lt_or_ge s (-1) with h | h
      · rw [D.isCutoff.one_of_le s h.le, h1]
      · rcases lt_or_ge 1 s with h' | h'
        · rw [D.isCutoff.zero_of_ge h'.le, h0]
        · exact absurd ⟨h, h'⟩ hs) (a₁ := -1) (a₂ := 1) (c₁ := φ 1) (c₂ := φ 0)
    (fun s hs => by rw [D.isCutoff.one_of_le s hs]) (fun s hs => by rw [D.isCutoff.zero_of_ge hs])
    fun i => D.R i / 2

variable (D) in
/-- The gauge transformations are bounded. -/
lemma uniSmooth_Φ : UniSmooth (fun _ _ => 1) D.Φ := by
  obtain ⟨C, hC⟩ := D.A_le
  have h1 := (D.smooth_Φ.mono (fun _ _ => neckWt_nonneg _ _) (w' := fun _ _ => 1) (K := 2)
    fun i x => by rw [_root_.mul_one]; exact neckWt_le D.ρ_pos.le i x).add (UniSmooth.const hC)
  simpa using h1

lemma Φ_per (i : ι) (s t : ℝ) : D.Φ i (s, t + 1) = D.Φ i (s, t) :=
  D.uniSmooth_Φ.per i s t

lemma differentiable_Φ (i : ι) : Differentiable ℝ (D.Φ i) :=
  (D.uniSmooth_Φ.smooth i).differentiable (by simp)

lemma differentiable_Ψ (i : ι) : Differentiable ℝ (D.Ψ i) :=
  (D.smooth_Ψ.smooth i).differentiable (by simp)

/-! ## 3. The solutions at the two ends -/

variable (D) in
/-- The sum of the solutions of `½ (∂_s + J ∂_t) V = G` at the two ends. -/
def two (G : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i x =>
  (dbarSol D.J (G i)).2 x + (dbarSol D.J (G (D.inv i))).2 (D.c i - x)

lemma w_eq_two (ξ : ι → ℝ × ℝ → E) :
    D.w ξ = D.two fun i x => D.b i x • D.Ψ i x (D.gluF ξ i x) := rfl

lemma rf_two (G : ι → ℝ × ℝ → E) : D.rf (D.two G) = D.two G := by
  funext i x
  change D.two G (D.inv i) (D.c i - x) = _
  simp only [two, D.inv_inv, c_inv, sub_sub_cancel]
  exact add_comm _ _

section Sol

variable {G : ι → ℝ × ℝ → E}

lemma dbarC_two (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hG : UniCyl k δ G) (i : ι)
    (x : ℝ × ℝ) : dbarC D.J (D.two G i) x = G i x - G (D.inv i) (D.c i - x) := by
  have a := (dbarSol_spec D.J_sq h0 h1 hk (hG.member i)).2
  have b := (dbarSol_spec D.J_sq h0 h1 hk (hG.member (D.inv i))).2
  have hr : DifferentiableAt ℝ (fun y => (dbarSol D.J (G (D.inv i))).2 (D.c i - y)) x :=
    (b.differentiable _).comp x (differentiableAt_id.const_sub _)
  rw [show D.two G i = fun y => (dbarSol D.J (G i)).2 y +
    (dbarSol D.J (G (D.inv i))).2 (D.c i - y) from rfl, dbarC_add (a.differentiable x) hr,
    dbarC_reflect, a.choose_spec.2.2.2, b.choose_spec.2.2.2]
  exact (sub_eq_add_neg _ _).symm

lemma differentiable_two (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hG : UniCyl k δ G) (i : ι) :
    Differentiable ℝ (D.two G i) :=
  (dbarSol_spec D.J_sq h0 h1 hk (hG.member i)).2.differentiable.add
    ((dbarSol_spec D.J_sq h0 h1 hk (hG.member (D.inv i))).2.differentiable.comp
      (differentiable_id.const_sub _))

lemma two_per (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hG : UniCyl k δ G) (i : ι) (s t : ℝ) :
    D.two G i (s, t + 1) = D.two G i (s, t) := by
  have a := (dbarSol_spec D.J_sq h0 h1 hk (hG.member i)).2.periodic s t
  have b := (dbarSol_spec D.J_sq h0 h1 hk (hG.member (D.inv i))).2.periodic (D.R i - s)
    (D.ϑ i - t - 1)
  rw [two, two, a]
  congr 1
  rw [show D.c i - (s, t + 1) = (D.R i - s, D.ϑ i - t - 1) from Prod.ext rfl
    (sub_add_eq_sub_sub _ _ _), ← b]
  rw [sub_add_cancel]
  rfl

/-- **The solutions are bounded on the necks.** -/
theorem uniNeck_two (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hG : UniCyl k δ G) :
    UniNeck (k + 1) δ D.R (D.two G) := by
  have hS := (hG.dbarSol D.J_sq h0 h1 hk).2
  have a : UniNeck (k + 1) δ D.R _ := hS.toNeck h0.le
  have b : UniNeck (k + 1) δ D.R _ := (hS.reindex D.inv).toNeck_refl D.R_le h0.le D.ϑ
  refine (a.add b).congr fun i x hx => ?_
  have h8 := D.R_le i
  have e1 : stdCutoff x.1 = 0 := isCutoff_stdCutoff.zero_of_ge hx.1
  have e2 : stdCutoff (((D.R i, D.ϑ i) : ℝ × ℝ) - x).1 = 0 :=
    isCutoff_stdCutoff.zero_of_ge (by simp only [Prod.fst_sub]; linarith [hx.2])
  simp only [e1, e2, mul_zero, zero_smul, add_zero]
  rfl

end Sol

/-! ## 4. The right sides -/

/-- `β_a Φ⁻¹ ⊕̂ ξ` is bounded. -/
lemma uni_rhs (hδ : 0 ≤ δ) (hξ : UniCyl k δ ξ) :
    UniCyl k δ fun i x => D.b i x • D.Ψ i x (D.gluF ξ i x) := by
  have a := hξ.smul hδ (D.uniSmooth_phi (φ := fun b => b * b) (contDiff_id.mul contDiff_id))
    (fun _ _ => zero_le_one) (K := 1) fun _ _ => le_rfl
  have b := (hξ.reindex D.inv).smul_affine hδ (Or.inr rfl) D.c
    (D.uniSmooth_phi_mid (φ := fun b => b * (1 - b))
      (contDiff_id.mul (contDiff_const.sub contDiff_id)) (by simp) (by simp))
    (fun _ _ => indicator_one_nonneg _ _) (K := Real.exp (2 * δ)) fun i x => by
      by_cases hx : x.1 - D.R i / 2 ∈ Icc (-1 : ℝ) 1
      · rw [indicator_of_mem hx, one_mul, wt, wt, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h8 := D.R_le i
        have h2 : |x.1| ≤ |(D.c i + (-1 : ℝ) • x).1| + 2 := by
          simp only [c, Prod.fst_add, Prod.smul_fst, smul_eq_mul, neg_one_mul]
          rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith [hx.2])]
          linarith [hx.2]
        nlinarith
      · rw [indicator_of_notMem hx, zero_mul]
        exact mul_nonneg (Real.exp_pos _).le (wt_pos _ _).le
  refine ((a.sub b).mul hδ D.smooth_Ψ (fun _ _ => zero_le_one) (K := 1)
    fun _ _ => le_rfl).congr fun i x => ?_
  rw [← map_smul]
  congr 1
  simp only [gluF, rf, neg_one_smul, ← sub_eq_add_neg]
  module

variable (D) in
/-- `½ ⊖̂ ξ`, centred in the middle of the neck. -/
def antC (ξ : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i y => (1 / 2 : ℝ) • D.antF ξ i (y + D.c₂ i)

/-- **The anti-glued part is of size `e^{-δR/2}`** in the middle of the neck. -/
lemma uni_antC (hδ : 0 ≤ δ) (hξ : UniCyl k δ ξ) :
    UniCyl k δ fun i y => Real.exp (δ * (D.R i / 2)) • D.antC ξ i y := by
  have hb : ∀ i (y : ℝ × ℝ), D.b i (y + D.c₂ i) = D.β y.1 := fun i y => by
    rw [b_eq, c₂]; simp
  have u1 : UniSmooth (fun (_ : ι) x => (Iic (1 : ℝ)).indicator (fun _ => (1 : ℝ)) (x.1 - 0))
      fun _ (x : ℝ × ℝ) => -(1 / 2 * D.β (x.1 - 0)) :=
    uniSmooth_cut (b := fun s => -(1 / 2 * D.β s)) (contDiff_const.mul D.isCutoff.smooth).neg
      isClosed_Iic (fun s hs => by
        rw [D.isCutoff.zero_of_ge (not_le.1 (show ¬ s ≤ 1 from hs)).le]; simp) (a₁ := -1) (a₂ := 1)
      (c₁ := -(1 / 2)) (c₂ := 0) (fun s hs => by rw [D.isCutoff.one_of_le s hs]; simp)
      (fun s hs => by rw [D.isCutoff.zero_of_ge hs]; simp) fun _ => 0
  have u2 : UniSmooth (fun (_ : ι) x => (Ici (-1 : ℝ)).indicator (fun _ => (1 : ℝ)) (x.1 - 0))
      fun _ (x : ℝ × ℝ) => -(1 / 2 * (1 - D.β (x.1 - 0))) :=
    uniSmooth_cut (b := fun s => -(1 / 2 * (1 - D.β s)))
      (contDiff_const.mul (contDiff_const.sub D.isCutoff.smooth)).neg
      isClosed_Ici (fun s hs => by
        rw [D.isCutoff.one_of_le s (not_le.1 (show ¬ -1 ≤ s from hs)).le]; simp) (a₁ := -1)
      (a₂ := 1) (c₁ := 0) (c₂ := -(1 / 2)) (fun s hs => by rw [D.isCutoff.one_of_le s hs]; simp)
      (fun s hs => by rw [D.isCutoff.zero_of_ge hs]; simp) fun _ => 0
  have he : ∀ i, 0 ≤ Real.exp (δ * (D.R i / 2)) := fun i => (Real.exp_pos _).le
  have a := (hξ.reindex D.inv).smul_affine hδ (Or.inr rfl) D.c₂
    (u1.scale (fun _ _ => indicator_one_nonneg _ _) he)
    (fun i _ => mul_nonneg (he i) (indicator_one_nonneg _ _)) (K := Real.exp (2 * δ)) fun i x => by
      by_cases hx : x.1 - 0 ∈ Iic (1 : ℝ)
      · rw [indicator_of_mem hx, _root_.mul_one, wt, wt, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h8 := D.R_le i
        have hx' : x.1 ≤ 1 := by simpa using hx
        have h2 : D.R i / 2 + |x.1| ≤ |(D.c₂ i + (-1 : ℝ) • x).1| + 2 := by
          simp only [c₂, Prod.fst_add, Prod.smul_fst, smul_eq_mul, neg_one_mul]
          rw [abs_of_nonneg (a := D.R i / 2 + -x.1) (by linarith)]
          have : |x.1| ≤ -x.1 + 2 := abs_le.2 ⟨by linarith, by linarith⟩
          linarith
        nlinarith
      · rw [indicator_of_notMem hx, mul_zero, zero_mul]
        exact mul_nonneg (Real.exp_pos _).le (wt_pos _ _).le
  have b := hξ.smul_affine hδ (Or.inl rfl) D.c₂
    (u2.scale (fun _ _ => indicator_one_nonneg _ _) he)
    (fun i _ => mul_nonneg (he i) (indicator_one_nonneg _ _)) (K := Real.exp (2 * δ)) fun i x => by
      by_cases hx : x.1 - 0 ∈ Ici (-1 : ℝ)
      · rw [indicator_of_mem hx, _root_.mul_one, wt, wt, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h8 := D.R_le i
        have hx' : -1 ≤ x.1 := by simpa using hx
        have h2 : D.R i / 2 + |x.1| ≤ |(D.c₂ i + (1 : ℝ) • x).1| + 2 := by
          simp only [c₂, Prod.fst_add, Prod.smul_fst, smul_eq_mul, one_mul]
          rw [abs_of_nonneg (a := D.R i / 2 + x.1) (by linarith)]
          have : |x.1| ≤ x.1 + 2 := abs_le.2 ⟨by linarith, by linarith⟩
          linarith
        nlinarith
      · rw [indicator_of_notMem hx, mul_zero, zero_mul]
        exact mul_nonneg (Real.exp_pos _).le (wt_pos _ _).le
  refine (a.add b).congr fun i y => ?_
  have e1 : D.c₂ i + (-1 : ℝ) • y = D.c i - (y + D.c₂ i) := by
    rw [← c₂_add]; module
  have e2 : D.c₂ i + (1 : ℝ) • y = y + D.c₂ i := by module
  simp only [antC, antF, rf, hb, e1, e2, sub_zero, smul_eq_mul]
  module

lemma antC_class (i : ι) (hδ : 0 ≤ δ) (hξ : UniCyl k δ ξ) : CylClass k δ (D.antC ξ i) := by
  have := ((uni_antC (D := D) hδ hξ).member i).const_smul (Real.exp (δ * (D.R i / 2)))⁻¹
  simpa [smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne'] using this

lemma antSol_eq (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) :
    D.antSol ξ i = Real.exp (-δ * (D.R i / 2)) •
      dbarSol D.J fun y => Real.exp (δ * (D.R i / 2)) • D.antC ξ i y := by
  rw [dbarSol_smul D.J_sq h0 h1 hk (antC_class i h0.le hξ), smul_smul, ← Real.exp_add]
  simp only [neg_mul, neg_add_cancel, Real.exp_zero, one_smul]
  rfl

/-! ## 5. The parametrix is bounded -/

/-- `⊕` of the parametrix is bounded. -/
lemma uniNeck_q (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) :
    UniNeck (k + 1) δ D.R (D.q ξ) :=
  UniNeck.mul_one D.R_le (uniNeck_two h0 h1 hk (uni_rhs h0.le hξ)) h0.le
    D.uniSmooth_Φ

lemma exists_mean {q : ι → ℝ × ℝ → E} (hk : 2 ≤ k) (hδ : 0 ≤ δ) (hq : UniNeck k δ D.R q) :
    ∃ C, 0 ≤ C ∧ ∀ i, ‖D.mean q i‖ ≤ C * Real.exp (-δ * (D.R i / 2)) := by
  obtain ⟨C, hC0, hC⟩ := hq.exists_mid D.R_le hk hδ
  exact ⟨C, hC0, fun i => norm_mean_le (hC i)⟩

lemma exists_antSol (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) :
    ∃ C, 0 ≤ C ∧ ∀ i, ‖(D.antSol ξ i).1‖ ≤ C * Real.exp (-δ * (D.R i / 2)) := by
  obtain ⟨C, hC⟩ := ((uni_antC (D := D) h0.le hξ).dbarSol D.J_sq h0 h1 hk).1
  refine ⟨max C 0, le_max_right _ _, fun i => ?_⟩
  rw [antSol_eq h0 h1 hk hξ, Prod.smul_fst, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC i).trans (le_max_left _ _)) (Real.exp_pos _).le

/-- **The parametrix is bounded**, uniformly in the lengths of the necks: `par ξ` is a constant,
which is small, plus a function bounded in `H^{k+1,δ}`. -/
theorem par_bound (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) :
    (∃ C, 0 ≤ C ∧ ∀ i, ‖D.parC ξ i‖ ≤ C * Real.exp (-δ * (D.R i / 2))) ∧
      UniHalf (k + 1) δ fun i x => D.par ξ i x - D.parC ξ i := by
  have hq := uniNeck_q (D := D) h0 h1 hk hξ
  obtain ⟨C, hC0, hC⟩ := exists_mean (by omega) h0.le hq
  obtain ⟨C', hC0', hC'⟩ := exists_antSol (D := D) h0 h1 hk hξ
  refine ⟨⟨C + C', by positivity, fun i => (norm_sub_le _ _).trans ?_⟩, ?_⟩
  · rw [add_mul]; exact add_le_add (hC i) (hC' i)
  have hS := ((uni_antC (D := D) h0.le hξ).dbarSol D.J_sq h0 h1 hk).2
  -- the solution of the anti-glued part
  have a : UniCyl (k + 1) δ fun i x => (Real.exp (-δ * (D.R i / 2)) • -F4 (D.b i x)) •
      ((dbarSol D.J fun y => Real.exp (δ * (D.R i / 2)) • D.antC ξ i y).2 (-D.c₂ i + (1 : ℝ) • x) +
        (2 * stdCutoff (-D.c₂ i + (1 : ℝ) • x).1) •
          (dbarSol D.J fun y => Real.exp (δ * (D.R i / 2)) • D.antC ξ i y).1) := by
    refine hS.smul_affine h0.le (Or.inl rfl) (fun i => -D.c₂ i)
      (((D.uniSmooth_phi Neck.contDiff_F4.neg)).scale (fun _ _ => zero_le_one)
        fun i => (Real.exp_pos (-δ * (D.R i / 2))).le)
      (fun i _ => mul_nonneg (Real.exp_pos _).le zero_le_one) (K := 1) fun i x => ?_
    rw [_root_.mul_one, one_mul, wt, wt, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h8 := D.R_le i
    have h2 : |x.1| ≤ |(-D.c₂ i + (1 : ℝ) • x).1| + D.R i / 2 := by
      simp only [c₂, Prod.fst_add, Prod.smul_fst, smul_eq_mul, one_mul, Prod.fst_neg]
      have := abs_add_le (-(D.R i / 2) + x.1) (D.R i / 2)
      rw [abs_of_nonneg (a := D.R i / 2) (by linarith)] at this
      simpa using this
    nlinarith
  -- the constants
  have hφ : UniSmooth (fun (_ : ι) _ => 1) fun i (x : ℝ × ℝ) =>
      1 - F4 (D.b i x) + F4 (D.b i x) • (2 * stdCutoff (x.1 - D.R i / 2)) := by
    have c1 := D.uniSmooth_phi (φ := fun b => 1 - F4 b) (contDiff_const.sub Neck.contDiff_F4)
    have c3 := (uniSmooth_cut (ι := ι) (b := fun s => 2 * stdCutoff s)
      (contDiff_const.mul isCutoff_stdCutoff.smooth) isClosed_univ
      (fun s hs => absurd (mem_univ s) hs) (a₁ := -1) (a₂ := 1) (c₁ := 2 * 1) (c₂ := 2 * 0)
      (fun s hs => by rw [isCutoff_stdCutoff.one_of_le s hs])
      (fun s hs => by rw [isCutoff_stdCutoff.zero_of_ge hs]) fun i => D.R i / 2).mono
      (fun _ _ => indicator_one_nonneg _ _) (w' := fun _ _ => 1) (K := 1) fun i x => by simp
    exact c1.add (UniSmooth.smul_one (fun _ _ => zero_le_one) (D.uniSmooth_phi Neck.contDiff_F4) c3)
  have b := ((UniNeck.of_const (k := k + 1) (R := D.R) h0 hC').smul_one hφ).add
    ((hq.sub (UniNeck.of_const h0 hC)).smul_one (D.uniSmooth_phi Neck.contDiff_F3))
  refine ((b.toHalf fun i x hx => ?_).add (a.toHalf h0.le)).congr fun i x _ => ?_
  · rw [b_zero hx, Neck.F3_zero, show F4 0 = 1 by norm_num [F4],
      isCutoff_stdCutoff.zero_of_ge (by linarith)]
    simp
  · have e1 : -D.c₂ i + (1 : ℝ) • x = x - D.c₂ i := by module
    have e2 : (x - D.c₂ i).1 = x.1 - D.R i / 2 := rfl
    have e3 := antSol_eq (D := D) h0 h1 hk hξ i
    rw [par, parC, P, e1, e2, e3]
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
    set r := Real.exp (-δ * (D.R i / 2))
    set d := (dbarSol D.J fun y => Real.exp (δ * (D.R i / 2)) • D.antC ξ i y).1
    set H := (dbarSol D.J fun y => Real.exp (δ * (D.R i / 2)) • D.antC ξ i y).2 (x - D.c₂ i)
    simp only [smul_eq_mul]
    module

end NeckData

end GWMemoir.General
