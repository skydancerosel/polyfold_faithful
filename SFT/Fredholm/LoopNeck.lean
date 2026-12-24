import SFT.Fredholm.LoopSolutions

/-!
# The filled operator on a neck over a periodic orbit, and its parametrix

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §11 and §18.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179,
§4.3–§4.5 (the case of a node).

As in `GWMemoir.General.GluedLinearNeck`, with `½ (∂_s + J ∂_t + S(t))` for `½ (∂_s + J ∂_t)`; the asymptotic constants are those in the image `K` of the
projection `pr`, on which `S = 0`, and the mean value in the anti-gluing is replaced by its projection.  The two ends of a neck have the loops `S_x(t)`
and `S_y(t') = -S_x(ϑ - t')`; the bounds do not depend on the length `R`, the twist `ϑ` and the phase of the loop.

* **`LoopNeck E ι`**: the data of `NeckData E ι`, a class of loops (`LoopClass`), and the loops at the ends.
* `LoopNeck.op`: the filled operator `⊕̂ (𝒯 h) = L (⊕ h)`, `⊖̂ (𝒯 h) = (∂_s + J ∂_t + S) ⊖ h`; `LoopNeck.par`: the parametrix; `LoopNeck.parC`: its value at the end.
* **`LoopNeck.par_bound`**, **`LoopNeck.right_bound`**: the parametrix is bounded, and the right remainder gains a derivative and the weight.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Real NNReal ENNReal
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General
open GWMemoir.Neck (stdCutoff isCutoff_stdCutoff IsCutoff βa F3 F4)

noncomputable section

namespace SFT.Fredholm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} {k : ℕ} {δ δ' : ℝ}

/-! ## 1. The data -/

variable (E ι) in
/-- **A family of necks with loops**: the gauge converges to matrices `A` which preserve the space of the asymptotic constants. -/
structure LoopNeck extends NeckData E ι where
  /-- The projection onto the asymptotic constants. -/
  pr : E →L[ℝ] E
  /-- The bound for the weights. -/
  gap : ℝ
  /-- The class of the loops. -/
  loops : Set (ℝ → E →L[ℝ] E)
  cls : LoopClass J pr gap loops
  /-- The loop at the end. -/
  S : ι → ℝ → E →L[ℝ] E
  S_mem : ∀ i, S i ∈ loops
  S_refl : ∀ i t, S (inv i) (ϑ i - t) = -S i t
  A_pr : ∀ i v, pr (A i (pr v)) = A i (pr v)

namespace LoopNeck

open NeckData

variable (D : LoopNeck E ι)

/-- **The operator `L = Φ ∘ ½ (∂_s + J ∂_t + S) ∘ Ψ + B Ψ`.** -/
def lin (q : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i x =>
  D.Φ i x (dbarS D.J (D.S i) (fun y => D.Ψ i y (q i y)) x) + D.B i x (D.Ψ i x (q i x))

/-- The projection of the mean value in the middle of the neck. -/
def avg (q : ι → ℝ × ℝ → E) (i : ι) : E := D.pr (D.mean q i)

/-- **The filled operator on the necks.** -/
def op (h : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i x =>
  F3 (D.b i x) • D.lin (D.glu h) i x - F4 (D.b i x) • ((2 : ℝ) • dbarS D.J (D.S i) (D.ant (D.avg (D.glu h)) h i) x)

/-- The sum of the solutions of `½ (∂_s + J ∂_t + S) V = G` at the two ends. -/
def two (G : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i x =>
  (loopSol D.J (D.S i) D.pr (G i)).2 x + (loopSol D.J (D.S (D.inv i)) D.pr (G (D.inv i))).2 (D.c i - x)

/-- The sum of the solutions at the two ends, for the right side `β_a Φ⁻¹ ⊕̂ ξ`. -/
def w (ξ : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := D.two fun i x => D.b i x • D.Ψ i x (D.gluF ξ i x)

/-- `⊕` of the parametrix. -/
def q (ξ : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i x => D.Φ i x (D.w ξ i x)

/-- The loop in the coordinates centred in the middle of the neck. -/
def Sc (i : ι) (t : ℝ) : E →L[ℝ] E := D.S i (t + (D.c₂ i).2)

/-- The solution for the anti-glued part, centred in the middle of the neck. -/
def antSol (ξ : ι → ℝ × ℝ → E) (i : ι) : E × (ℝ × ℝ → E) := loopSol D.J (D.Sc i) D.pr (D.antC ξ i)

/-- `⊖` of the parametrix. -/
def P (ξ : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i x => (D.antSol ξ i).2 (x - D.c₂ i) + (D.antSol ξ i).1

/-- **The parametrix on the necks.** -/
def par (ξ : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i x =>
  D.avg (D.q ξ) i + F3 (D.b i x) • (D.q ξ i x - D.avg (D.q ξ) i) - F4 (D.b i x) • D.P ξ i x

/-- The value of the parametrix at the end. -/
def parC (ξ : ι → ℝ × ℝ → E) (i : ι) : E := D.avg (D.q ξ) i - (D.antSol ξ i).1

/-! ## 2. Reflections -/

variable {D} {ξ h : ι → ℝ × ℝ → E}

lemma S_eq (i : ι) : (fun t => -D.S (D.inv i) ((D.c i).2 - t)) = D.S i := funext fun t => by
  rw [show (D.c i).2 = D.ϑ i from rfl, D.S_refl, neg_neg]

lemma S_inv_eq (i : ι) : D.S (D.inv i) = fun t => -D.S i ((D.c i).2 - t) := funext fun t => by
  have h := D.S_refl i ((D.c i).2 - t)
  rw [show D.ϑ i = (D.c i).2 from rfl, sub_sub_cancel] at h
  exact h

lemma Sc_mem (i : ι) : D.Sc i ∈ D.loops := D.cls.rot _ (D.S_mem i) _

lemma Sc_inv (i : ι) : D.Sc (D.inv i) = fun t => -D.Sc i (-t) := funext fun t => by
  have h : (D.c i).2 - (t + (D.c₂ i).2) = -t + (D.c₂ i).2 := by simp only [c, c₂]; ring
  rw [Sc, S_inv_eq, c₂_inv, Sc]
  simp only [h]

lemma S_const (i : ι) (t : ℝ) {v : E} (hv : D.pr v = v) : D.S i t v = 0 := D.cls.const (D.S_mem i) hv t

lemma pr_avg (q : ι → ℝ × ℝ → E) (i : ι) : D.pr (D.avg q i) = D.avg q i := D.cls.pr_pr _

/-- The operator changes the sign under the exchange of the ends. -/
lemma rf_lin {q : ι → ℝ × ℝ → E} (hq : D.rf q = q) (i : ι) (x : ℝ × ℝ) : D.rf (D.lin q) i x = -D.lin q i x := by
  have hq' : ∀ y, q (D.inv i) (D.c i - y) = q i y := fun y => congrFun (congrFun hq i) y
  have h1 : (fun y => D.Ψ (D.inv i) y (q (D.inv i) y)) = fun y => (fun z => D.Ψ i z (q i z)) (D.c i - y) := funext fun y => by
    have h2 := D.Ψ_refl i (D.c i - y)
    have h3 := hq' (D.c i - y)
    rw [show ((D.R i, D.ϑ i) : ℝ × ℝ) = D.c i from rfl, sub_sub_cancel] at h2
    rw [sub_sub_cancel] at h3
    rw [h2, h3]
  change D.lin q (D.inv i) (D.c i - x) = _
  simp only [lin]
  rw [h1, S_inv_eq, dbarS_reflect D.J (D.S i) (fun z => D.Ψ i z (q i z)), sub_sub_cancel, hq',
    show D.Φ (D.inv i) (D.c i - x) = D.Φ i x from D.Φ_refl i x,
    show D.Ψ (D.inv i) (D.c i - x) = D.Ψ i x from D.Ψ_refl i x,
    show D.B (D.inv i) (D.c i - x) = -D.B i x from D.B_refl i x, map_neg]
  simp only [neg_apply]
  abel

lemma avg_inv {q : ι → ℝ × ℝ → E} (hq : D.rf q = q) (hp : ∀ i s t, q i (s, t + 1) = q i (s, t)) (i : ι) :
    D.avg q (D.inv i) = D.avg q i := by rw [avg, avg, mean_inv hq hp]

/-! ## 3. The solutions at the two ends -/

lemma rf_two (G : ι → ℝ × ℝ → E) : D.rf (D.two G) = D.two G := by
  funext i x
  change D.two G (D.inv i) (D.c i - x) = _
  simp only [two, D.inv_inv, c_inv, sub_sub_cancel]
  exact add_comm _ _

section Sol

variable {G : ι → ℝ × ℝ → E}

lemma dbarS_two (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hG : UniCyl k δ G) (i : ι) (x : ℝ × ℝ) :
    dbarS D.J (D.S i) (D.two G i) x = G i x - G (D.inv i) (D.c i - x) := by
  have a := (D.cls.loopSol_spec (D.S_mem i) h0 h1 hk (hG.member i)).2
  have b := (D.cls.loopSol_spec (D.S_mem (D.inv i)) h0 h1 hk (hG.member (D.inv i))).2
  have hr : DifferentiableAt ℝ (fun y => (loopSol D.J (D.S (D.inv i)) D.pr (G (D.inv i))).2 (D.c i - y)) x :=
    (b.differentiable _).comp x (differentiableAt_id.const_sub _)
  have e := dbarS_reflect D.J (D.S (D.inv i)) (loopSol D.J (D.S (D.inv i)) D.pr (G (D.inv i))).2 (D.c i) x
  rw [S_eq] at e
  rw [show D.two G i = fun y => (loopSol D.J (D.S i) D.pr (G i)).2 y +
    (loopSol D.J (D.S (D.inv i)) D.pr (G (D.inv i))).2 (D.c i - y) from rfl, dbarS_add (a.differentiable x) hr, e, a.eqn, b.eqn]
  exact (sub_eq_add_neg _ _).symm

lemma differentiable_two (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hG : UniCyl k δ G) (i : ι) : Differentiable ℝ (D.two G i) :=
  (D.cls.loopSol_spec (D.S_mem i) h0 h1 hk (hG.member i)).2.differentiable.add
    ((D.cls.loopSol_spec (D.S_mem (D.inv i)) h0 h1 hk (hG.member (D.inv i))).2.differentiable.comp (differentiable_id.const_sub _))

lemma two_per (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hG : UniCyl k δ G) (i : ι) (s t : ℝ) :
    D.two G i (s, t + 1) = D.two G i (s, t) := by
  have a := (D.cls.loopSol_spec (D.S_mem i) h0 h1 hk (hG.member i)).2.periodic s t
  have b := (D.cls.loopSol_spec (D.S_mem (D.inv i)) h0 h1 hk (hG.member (D.inv i))).2.periodic (D.R i - s) (D.ϑ i - t - 1)
  rw [two, two, a]
  congr 1
  rw [show D.c i - (s, t + 1) = (D.R i - s, D.ϑ i - t - 1) from Prod.ext rfl (sub_add_eq_sub_sub _ _ _), ← b]
  rw [sub_add_cancel]
  rfl

/-- **The solutions are bounded on the necks.** -/
theorem uniNeck_two (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hG : UniCyl k δ G) : UniNeck (k + 1) δ D.R (D.two G) := by
  have hS := (D.cls.uniCyl_loopSol h0 h1 hk D.S_mem hG).2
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

lemma antSol_eq (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) :
    D.antSol ξ i = Real.exp (-δ * (D.R i / 2)) • loopSol D.J (D.Sc i) D.pr fun y => Real.exp (δ * (D.R i / 2)) • D.antC ξ i y := by
  rw [D.cls.loopSol_smul (Sc_mem i) h0 h1 hk (antC_class i h0.le hξ), smul_smul, ← Real.exp_add]
  simp only [neg_mul, neg_add_cancel, Real.exp_zero, one_smul]
  rfl

/-! ## 4. The parametrix is bounded -/

/-- `⊕` of the parametrix is bounded. -/
lemma uniNeck_q (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) : UniNeck (k + 1) δ D.R (D.q ξ) :=
  UniNeck.mul_one D.R_le (uniNeck_two h0 h1 hk (uni_rhs h0.le hξ)) h0.le D.uniSmooth_Φ

lemma exists_avg {q : ι → ℝ × ℝ → E} (hk : 2 ≤ k) (hδ : 0 ≤ δ) (hq : UniNeck k δ D.R q) :
    ∃ C, 0 ≤ C ∧ ∀ i, ‖D.avg q i‖ ≤ C * Real.exp (-δ * (D.R i / 2)) := by
  obtain ⟨C, hC0, hC⟩ := exists_mean (D := D.toNeckData) hk hδ hq
  refine ⟨‖D.pr‖ * C, by positivity, fun i => (D.pr.le_opNorm _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _)

lemma exists_antSol (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) :
    ∃ C, 0 ≤ C ∧ ∀ i, ‖(D.antSol ξ i).1‖ ≤ C * Real.exp (-δ * (D.R i / 2)) := by
  obtain ⟨C, hC⟩ := (D.cls.uniCyl_loopSol h0 h1 hk (Sc_mem (D := D)) (uni_antC (D := D.toNeckData) h0.le hξ)).1
  refine ⟨max C 0, le_max_right _ _, fun i => ?_⟩
  rw [antSol_eq h0 h1 hk hξ, Prod.smul_fst, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC i).trans (le_max_left _ _)) (Real.exp_pos _).le

/-- **The parametrix is bounded**, uniformly in the lengths, the twists and the phases: `par ξ` is a constant, which is small, plus a function bounded in
`H^{k+1,δ}`. -/
theorem par_bound (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) :
    (∃ C, 0 ≤ C ∧ ∀ i, ‖D.parC ξ i‖ ≤ C * Real.exp (-δ * (D.R i / 2))) ∧ UniHalf (k + 1) δ fun i x => D.par ξ i x - D.parC ξ i := by
  have hq := uniNeck_q (D := D) h0 h1 hk hξ
  obtain ⟨C, hC0, hC⟩ := exists_avg (by omega) h0.le hq
  obtain ⟨C', hC0', hC'⟩ := exists_antSol (D := D) h0 h1 hk hξ
  refine ⟨⟨C + C', by positivity, fun i => (norm_sub_le _ _).trans ?_⟩, ?_⟩
  · rw [add_mul]; exact add_le_add (hC i) (hC' i)
  have hS := (D.cls.uniCyl_loopSol h0 h1 hk (Sc_mem (D := D)) (uni_antC (D := D.toNeckData) h0.le hξ)).2
  -- the solution of the anti-glued part
  have a : UniCyl (k + 1) δ fun i x => (Real.exp (-δ * (D.R i / 2)) • -F4 (D.b i x)) •
      ((loopSol D.J (D.Sc i) D.pr fun y => Real.exp (δ * (D.R i / 2)) • D.antC ξ i y).2 (-D.c₂ i + (1 : ℝ) • x) +
        (2 * stdCutoff (-D.c₂ i + (1 : ℝ) • x).1) •
          (loopSol D.J (D.Sc i) D.pr fun y => Real.exp (δ * (D.R i / 2)) • D.antC ξ i y).1) := by
    refine hS.smul_affine h0.le (Or.inl rfl) (fun i => -D.c₂ i)
      (((D.uniSmooth_phi Neck.contDiff_F4.neg)).scale (fun _ _ => zero_le_one) fun i => (Real.exp_pos (-δ * (D.R i / 2))).le)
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
  have hφ : UniSmooth (fun (_ : ι) _ => 1) fun i (x : ℝ × ℝ) => 1 - F4 (D.b i x) + F4 (D.b i x) • (2 * stdCutoff (x.1 - D.R i / 2)) := by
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
  · rw [b_zero hx, Neck.F3_zero, show F4 0 = 1 by norm_num [F4], isCutoff_stdCutoff.zero_of_ge (by linarith)]
    simp
  · have e1 : -D.c₂ i + (1 : ℝ) • x = x - D.c₂ i := by module
    have e2 : (x - D.c₂ i).1 = x.1 - D.R i / 2 := rfl
    have e3 := antSol_eq (D := D) h0 h1 hk hξ i
    rw [par, parC, P, e1, e2, e3]
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
    set r := Real.exp (-δ * (D.R i / 2))
    set d := (loopSol D.J (D.Sc i) D.pr fun y => Real.exp (δ * (D.R i / 2)) • D.antC ξ i y).1
    set H := (loopSol D.J (D.Sc i) D.pr fun y => Real.exp (δ * (D.R i / 2)) • D.antC ξ i y).2 (x - D.c₂ i)
    simp only [smul_eq_mul]
    module

/-! ## 5. The right remainder -/

lemma q_refl (ξ : ι → ℝ × ℝ → E) : D.rf (D.q ξ) = D.q ξ := by
  funext i x
  change D.q ξ (D.inv i) (D.c i - x) = _
  simp only [q]
  rw [show D.Φ (D.inv i) (D.c i - x) = D.Φ i x from D.Φ_refl i x]
  congr 1
  change D.rf (D.w ξ) i x = _
  rw [w, rf_two]

lemma q_per (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) (s t : ℝ) :
    D.q ξ i (s, t + 1) = D.q ξ i (s, t) := by
  rw [q, q, Φ_per, w, two_per h0 h1 hk (uni_rhs h0.le hξ)]

lemma antSol_spec (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) :
    IsLoopSol D.J (D.Sc i) D.pr (D.antC ξ i) (D.antSol ξ i) :=
  (D.cls.loopSol_spec (Sc_mem i) h0 h1 hk (antC_class (D := D.toNeckData) i h0.le hξ)).2

lemma antSol_inv (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) :
    D.antSol ξ (D.inv i) = ((D.antSol ξ i).1, fun p => -(D.antSol ξ i).2 (-p) - (2 : ℝ) • (D.antSol ξ i).1) := by
  refine D.cls.sol_eq (Sc_mem _) ?_
  have h2 := (antSol_spec h0 h1 hk hξ i).reflect fun t v => D.cls.S_pr _ (Sc_mem i) t v
  have e : (fun p => D.antC ξ i (-p)) = D.antC ξ (D.inv i) := funext fun p => (antC_refl ξ i p).symm
  rw [e] at h2
  rw [Sc_inv]
  exact h2

lemma P_refl (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) (x : ℝ × ℝ) : D.rf (D.P ξ) i x = -D.P ξ i x := by
  change D.P ξ (D.inv i) (D.c i - x) = _
  rw [P, P, antSol_inv h0 h1 hk hξ, c₂_inv]
  have e : -(D.c i - x - D.c₂ i) = x - D.c₂ i := by rw [← c₂_add]; abel
  simp only [e]
  module

/-- The value at the end is the same at the two ends. -/
lemma parC_inv (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) : D.parC ξ (D.inv i) = D.parC ξ i := by
  rw [parC, parC, avg_inv (q_refl ξ) (q_per h0 h1 hk hξ), antSol_inv h0 h1 hk hξ]

/-- The value at the end is one of the asymptotic constants. -/
lemma pr_parC (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) : D.pr (D.parC ξ i) = D.parC ξ i := by
  rw [parC, map_sub, pr_avg, (antSol_spec h0 h1 hk hξ i).1]

/-- The operator `∂_s + J ∂_t + S` on `⊖` of the parametrix. -/
lemma dbarS_P (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) (x : ℝ × ℝ) :
    dbarS D.J (D.S i) (D.P ξ i) x = D.antC ξ i (x - D.c₂ i) := by
  have hs := antSol_spec h0 h1 hk hξ i
  have e : D.P ξ i = fun y => (D.antSol ξ i).2 (y + -D.c₂ i) + (D.antSol ξ i).1 := funext fun y => by rw [P, sub_eq_add_neg]
  have h3 := dbarS_shift D.J (D.Sc i) (D.antSol ξ i).2 (-D.c₂ i) x
  have h4 : (fun t => D.Sc i (t + (-D.c₂ i).2)) = D.S i := funext fun t => by rw [Sc, Prod.snd_neg, neg_add_cancel_right]
  rw [h4] at h3
  rw [e, dbarS_add_const fun t => S_const i t hs.1, h3, hs.eqn, sub_eq_add_neg]

/-- **The filled operator on the parametrix.** -/
theorem op_par (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) (x : ℝ × ℝ) :
    D.op (D.par ξ) i x = ξ i x + F3 (D.b i x) • D.B i x (D.w ξ i x) := by
  obtain ⟨hg, ha⟩ := glu_of (D := D.toNeckData) (q_refl ξ) (P_refl h0 h1 hk hξ)
    (avg_inv (q_refl ξ) (q_per h0 h1 hk hξ)) (h := D.par ξ) fun i x => rfl
  have e1 : D.lin (D.q ξ) i x = D.gluF ξ i x + D.B i x (D.w ξ i x) := by
    have e : (fun y => D.Ψ i y (D.q ξ i y)) = D.w ξ i := funext fun y => D.Ψ_Φ i y _
    have e' : D.Ψ i x (D.q ξ i x) = D.w ξ i x := D.Ψ_Φ i x _
    rw [lin, e, e']
    congr 1
    rw [w, dbarS_two h0 h1 hk (uni_rhs h0.le hξ), b_refl,
      show D.Ψ (D.inv i) (D.c i - x) = D.Ψ i x from D.Ψ_refl i x,
      show D.gluF ξ (D.inv i) (D.c i - x) = -D.gluF ξ i x from rf_gluF ξ i x, map_neg,
      show D.b i x • D.Ψ i x (D.gluF ξ i x) - (1 - D.b i x) • -D.Ψ i x (D.gluF ξ i x) =
        D.Ψ i x (D.gluF ξ i x) by module, D.Φ_Ψ]
  have e2 : (2 : ℝ) • dbarS D.J (D.S i) (D.P ξ i) x = D.antF ξ i x := by
    rw [dbarS_P h0 h1 hk hξ, antC, sub_add_cancel, smul_smul]
    norm_num
  rw [op, hg, ha, e1, e2]
  conv_rhs => rw [gluF_antF (D := D.toNeckData) ξ i x]
  module

/-- **The right remainder gains a derivative and the weight** `ρ`, uniformly. -/
theorem right_bound (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (h0' : 0 ≤ δ') (hd : δ' ≤ δ + D.ρ) :
    UniHalf (k + 1) δ' fun i x => D.op (D.par ξ) i x - ξ i x := by
  have h2 := ((uniNeck_two (D := D) h0 h1 hk (uni_rhs (D := D.toNeckData) h0.le hξ)).mul D.R_le D.ρ_pos.le h0' hd
    D.smooth_B).smul_one (D.uniSmooth_phi Neck.contDiff_F3)
  refine (h2.toHalf fun i x hx => ?_).congr fun i x _ => ?_
  · rw [b_zero hx, Neck.F3_zero, zero_smul]
  · rw [op_par h0 h1 hk hξ, add_sub_cancel_left]; rfl

lemma differentiable_par (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) : Differentiable ℝ (D.par ξ i) := by
  have d1 : Differentiable ℝ (D.q ξ i) := (((D.uniSmooth_Φ).smooth i).differentiable (by simp)).clm_apply
    (differentiable_two (D := D) h0 h1 hk (uni_rhs h0.le hξ) i)
  have d3 : Differentiable ℝ (D.P ξ i) :=
    ((antSol_spec h0 h1 hk hξ i).differentiable.comp (differentiable_id.sub_const _)).add_const _
  have d4 : ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → Differentiable ℝ fun x => φ (D.b i x) := fun hφ =>
    ((D.uniSmooth_phi hφ).smooth i).differentiable (by simp)
  exact ((((d4 Neck.contDiff_F3).smul (d1.sub_const _)).const_add _)).sub ((d4 Neck.contDiff_F4).smul d3)

end LoopNeck

end SFT.Fredholm
