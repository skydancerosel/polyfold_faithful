import SFT.Fredholm.LoopNeckLeft

/-!
# Coefficients which converge to an operator over a periodic orbit

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §11 and §18.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179,
§4.3–§4.5 (the case of a node).

The operator is `½ (∂_s + 𝒥 ∂_t + S(t)) + N`, where `(𝒥, N)` are coefficients in the sense of `GWMemoir.General.LinCoeff` and `S` is a loop at the end.

* **`EndLoops C`**: the loops for the coefficients `C`: a class (`LoopClass`), the loops, and the compatibility of the limit of `𝒥` with them; it holds if the
  limit is `J₀`, and if `S = 0` and all constants are admitted.
* **`EndLoops.op_eq`**: in the gauge `Φ = ½ (1 - 𝒥 J₀)` the operator is `Φ ∘ ½ (∂_s + J₀ ∂_t + S) ∘ Φ⁻¹ + B Φ⁻¹`, and `B` decays.
* **`EndLoops.par_bound`**, **`EndLoops.right_bound`**, **`EndLoops.left_bound`**: the parametrix at an end which is not glued.
* **`NeckLoops`**, `NeckLoops.data`: the data on a family of necks, as a `LoopNeck`; `NeckLoops.op_mul`: the product rule.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Real NNReal ENNReal
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT.Fredholm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} {w : ι → ℝ × ℝ → ℝ}
  {k : ℕ} {δ δ' : ℝ}

/-! ## 1. The loops -/

/-- **The loops at the ends**, for given coefficients. -/
structure EndLoops (C : LinCoeff E w) where
  /-- The projection onto the asymptotic constants. -/
  pr : E →L[ℝ] E
  /-- The bound for the weights. -/
  gap : ℝ
  /-- The class of the loops. -/
  loops : Set (ℝ → E →L[ℝ] E)
  cls : LoopClass C.J₀ pr gap loops
  /-- The loop. -/
  S : ι → ℝ → E →L[ℝ] E
  S_mem : ∀ i, S i ∈ loops
  comm : ∀ i t v, S i t (C.J₁ i (C.J₀ v)) = C.J₁ i (C.J₀ (S i t v))
  J₁_pr : ∀ i v, pr (C.J₁ i (C.J₀ (pr v))) = C.J₁ i (C.J₀ (pr v))

namespace EndLoops

variable {C : LinCoeff E w} (L : EndLoops C)

/-- The operator `½ (∂_s + 𝒥 ∂_t + S) + N`. -/
def op (q : ι → ℝ × ℝ → E) (i : ι) (x : ℝ × ℝ) : E := C.op q i x + (1 / 2 : ℝ) • L.S i x.2 (q i x)

/-- The term of order zero in the gauge. -/
def zero (i : ι) (x : ℝ × ℝ) : E →L[ℝ] E :=
  C.zero i x + (1 / 2 : ℝ) • ((L.S i x.2).comp (C.gauge i x) - (C.gauge i x).comp (L.S i x.2))

/-- **The operator in the gauge.** -/
theorem op_eq {q : ι → ℝ × ℝ → E} {i : ι} {x : ℝ × ℝ} (hq : DifferentiableAt ℝ (q i) x) :
    C.gauge i x (dbarS C.J₀ (L.S i) (fun y => C.gaugeInv i y (q i y)) x) + L.zero i x (C.gaugeInv i x (q i x)) = L.op q i x := by
  rw [op, ← C.op_eq hq, dbarS, zero]
  simp only [map_add, map_smul, add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply, C.gauge_gaugeInv]
  module

lemma smooth_S : UniSmooth (fun _ _ => 1) fun i (x : ℝ × ℝ) => L.S i x.2 :=
  L.cls.smooth.reindex fun i => (⟨L.S i, L.S_mem i⟩ : L.loops)

lemma smooth_zero : UniSmooth w L.zero := by
  have hw := C.w_nonneg
  have h1 := L.smooth_S.bilin C.smooth_gauge_sub (fun _ _ => zero_le_one) hw (ContinuousLinearMap.compL ℝ E E E)
  have h2 := C.smooth_gauge_sub.bilin L.smooth_S hw (fun _ _ => zero_le_one) (ContinuousLinearMap.compL ℝ E E E)
  simp only [one_mul, mul_one] at h1 h2
  have h3 := C.smooth_zero.add ((h1.add (h2.clm (-ContinuousLinearMap.id ℝ (E →L[ℝ] E)))).clm ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (E →L[ℝ] E)))
  refine cast (congrArg _ (funext fun i => funext fun x => ?_)) h3
  ext v
  simp only [zero, add_apply, smul_apply, sub_apply, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.id_apply, one_apply_eq_self, map_sub, map_smul, L.comm]
  module

lemma S_const (i : ι) (t : ℝ) {v : E} (hv : L.pr v = v) : L.S i t v = 0 := L.cls.const (L.S_mem i) hv t

/-- The limit of the gauge preserves the asymptotic constants. -/
lemma gauge_pr (i : ι) (v : E) : L.pr (((1 / 2 : ℝ) • (1 - (C.J₁ i).comp C.J₀)) (L.pr v)) = ((1 / 2 : ℝ) • (1 - (C.J₁ i).comp C.J₀)) (L.pr v) := by
  simp only [smul_apply, sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, map_smul, map_sub, L.J₁_pr, L.cls.pr_pr]

end EndLoops

/-! ## 2. The ends without gluing -/

namespace EndLoops

variable {ρ : ℝ} {C : LinCoeff E fun (_ : ι) x => wt (-ρ) x} (L : EndLoops C) {ξ ξ' h : ι → ℝ × ℝ → E}

/-- **The parametrix at an end which is not glued.** -/
def par (ξ : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i x =>
  C.gauge i x ((loopSol C.J₀ (L.S i) L.pr fun y => C.gaugeInv i y (ξ i y)).2 x)

/-- The solution at the end is bounded for `s ≥ 1`. -/
lemma uniHalf_sol {G : ι → ℝ × ℝ → E} (h0 : 0 < δ) (h1 : δ < L.gap) (hk : 2 ≤ k) (hG : UniCyl k δ G) :
    UniHalf (k + 1) δ fun i => (loopSol C.J₀ (L.S i) L.pr (G i)).2 :=
  ((L.cls.uniCyl_loopSol h0 h1 hk L.S_mem hG).2.toHalf h0.le).congr fun i x hx => by
    rw [Neck.isCutoff_stdCutoff.zero_of_ge hx]; simp

/-- **The parametrix is bounded.** -/
theorem par_bound (h0 : 0 < δ) (h1 : δ < L.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) : UniHalf (k + 1) δ (L.par ξ) :=
  (L.uniHalf_sol h0 h1 hk (C.uni_gaugeInv h0.le hξ)).mul_one h0.le C.smooth_gauge

lemma sol_spec (h0 : 0 < δ) (h1 : δ < L.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) :
    IsLoopSol C.J₀ (L.S i) L.pr (fun y => C.gaugeInv i y (ξ i y)) (loopSol C.J₀ (L.S i) L.pr fun y => C.gaugeInv i y (ξ i y)) :=
  (L.cls.loopSol_spec (L.S_mem i) h0 h1 hk ((C.uni_gaugeInv h0.le hξ).member i)).2

lemma differentiable_par (h0 : 0 < δ) (h1 : δ < L.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) : Differentiable ℝ (L.par ξ i) :=
  ((C.smooth_gauge.smooth i).differentiable (by simp)).clm_apply (L.sol_spec h0 h1 hk hξ i).differentiable

theorem op_par (h0 : 0 < δ) (h1 : δ < L.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) (x : ℝ × ℝ) :
    L.op (L.par ξ) i x = ξ i x + L.zero i x ((loopSol C.J₀ (L.S i) L.pr fun y => C.gaugeInv i y (ξ i y)).2 x) := by
  rw [← L.op_eq (L.differentiable_par h0 h1 hk hξ i x)]
  have e : (fun y => C.gaugeInv i y (L.par ξ i y)) = (loopSol C.J₀ (L.S i) L.pr fun y => C.gaugeInv i y (ξ i y)).2 :=
    funext fun y => C.gaugeInv_gauge i y _
  rw [show C.gaugeInv i x (L.par ξ i x) = _ from congrFun e x, e, (L.sol_spec h0 h1 hk hξ i).eqn, C.gauge_gaugeInv]

/-- **The right remainder gains a derivative and the weight** `ρ`. -/
theorem right_bound (h0 : 0 < δ) (h1 : δ < L.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (h0' : 0 ≤ δ') (hd : δ' ≤ δ + ρ) :
    UniHalf (k + 1) δ' fun i x => L.op (L.par ξ) i x - ξ i x :=
  ((L.uniHalf_sol h0 h1 hk (C.uni_gaugeInv h0.le hξ)).mul h0' hd L.smooth_zero).congr
    fun i x _ => by rw [L.op_par h0 h1 hk hξ, add_sub_cancel_left]

/-- **The left remainder**: `par (L h) - h + κ c₀` is bounded in `H^{k+2,δ'}`, if `h - κ c₀` is bounded in `H^{k+1,δ}` and `c₀` is an asymptotic constant. -/
theorem left_bound (hk : 2 ≤ k) (h0 : 0 < δ) (h0' : 0 < δ') (h1' : δ' < L.gap) (hρ : δ' < ρ) {c₀ : ι → E}
    (hc : ∀ i, L.pr (c₀ i) = c₀ i) (hh : UniCyl (k + 1) δ fun i x => h i x - capCut x.1 • c₀ i) {B : ℝ} (hB : ∀ i, ‖c₀ i‖ ≤ B) :
    UniHalf (k + 2) δ' fun i x => L.par (L.op h) i x - h i x + capCut x.1 • c₀ i := by
  set η : ι → ℝ × ℝ → E := fun i x => h i x - capCut x.1 • c₀ i with hη
  set z₁ : ι → ℝ × ℝ → E := fun i x => C.gaugeInv i x (L.zero i x (C.gaugeInv i x (η i x))) with hz₁
  set z₂ : ι → ℝ × ℝ → E := fun i x => C.gaugeInv i x (C.op (fun i x => capCut x.1 • c₀ i) i x) with hz₂
  have b₁ : UniCyl (k + 1) δ' z₁ := C.uni_gaugeInv h0'.le ((C.uni_gaugeInv h0.le hh).mul h0'.le
    L.smooth_zero (fun _ _ => (wt_pos _ _).le) (K := 1) fun i x => by
      rw [one_mul, wt, wt, wt, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [abs_nonneg x.1]))
  have b₂ : UniCyl (k + 1) δ' z₂ := C.uni_gaugeInv h0'.le (C.uni_op_const h0'.le hρ hB)
  have s₁ := fun i => (L.cls.loopSol_spec (L.S_mem i) h0' h1' (by omega) (b₁.member i)).2
  have s₂ := fun i => (L.cls.loopSol_spec (L.S_mem i) h0' h1' (by omega) (b₂.member i)).2
  have dη : ∀ i, Differentiable ℝ (η i) := fun i => ((hh.member i).contDiff_one (by omega)).differentiable (by simp)
  have dκ : ∀ i, Differentiable ℝ fun x : ℝ × ℝ => capCut x.1 • c₀ i := fun i =>
    ((contDiff_capCut.comp contDiff_fst).smul contDiff_const).differentiable (by simp)
  have s₀ : ∀ i, IsLoopSol C.J₀ (L.S i) L.pr (fun x => dbarS C.J₀ (L.S i) (fun y => C.gaugeInv i y (η i y)) x)
      (0, fun y => C.gaugeInv i y (η i y)) := fun i => by
    refine ⟨map_zero _, δ, h0, ?_, fun p => rfl⟩
    have := ((C.uni_gaugeInv h0.le hh).member i).mono (show 3 ≤ k + 1 by omega) h0.le le_rfl
    simpa [AsymClass] using this
  have e : ∀ i, (fun x => C.gaugeInv i x (L.op h i x)) = fun x =>
      dbarS C.J₀ (L.S i) (fun y => C.gaugeInv i y (η i y)) x + z₁ i x + z₂ i x := fun i => funext fun x => by
    have e1 : L.op h i x = L.op η i x + C.op (fun i x => capCut x.1 • c₀ i) i x := by
      have e2 : h i = fun y => η i y + capCut y.1 • c₀ i := funext fun y => (sub_add_cancel _ _).symm
      have e3 : fderiv ℝ (h i) x = fderiv ℝ (η i) x + fderiv ℝ (fun y : ℝ × ℝ => capCut y.1 • c₀ i) x := by
        conv_lhs => rw [e2]
        exact fderiv_fun_add (dη i x) (dκ i x)
      have e4 : L.S i x.2 (h i x) = L.S i x.2 (η i x) := by
        rw [show h i x = η i x + capCut x.1 • c₀ i from congrFun e2 x, map_add, map_smul, L.S_const i _ (hc i), smul_zero, add_zero]
      rw [op, op, e4, LinCoeff.op, LinCoeff.op, LinCoeff.op, e3, show h i x = η i x + capCut x.1 • c₀ i from congrFun e2 x]
      simp only [add_apply, map_add]
      module
    rw [e1, map_add, ← L.op_eq (dη i x), map_add, C.gaugeInv_gauge]
  have key : ∀ i x, L.par (L.op h) i x - h i x + capCut x.1 • c₀ i =
      C.gauge i x ((loopSol C.J₀ (L.S i) L.pr (z₁ i)).2 x + (loopSol C.J₀ (L.S i) L.pr (z₂ i)).2 x) := fun i x => by
    have h5 := L.cls.sol_eq (L.S_mem i) (((s₀ i).add (s₁ i)).add (s₂ i))
    rw [par, e i, h5]
    simp only [Prod.snd_add, Pi.add_apply, map_add, C.gauge_gaugeInv, hη]
    abel
  refine UniHalf.congr (((L.uniHalf_sol h0' h1' (by omega) b₁).add
    (L.uniHalf_sol h0' h1' (by omega) b₂)).mul_one h0'.le C.smooth_gauge) fun i x _ => (key i x).symm

theorem par_lin (h0 : 0 < δ) (h1 : δ < L.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (hξ' : UniCyl k δ ξ') (r : ℝ) (i : ι) (x : ℝ × ℝ) :
    L.par (fun i x => r • ξ i x + ξ' i x) i x = r • L.par ξ i x + L.par ξ' i x := by
  have h2 := L.cls.loopSol_lin (L.S_mem i) h0 h1 hk ((C.uni_gaugeInv h0.le hξ).member i) ((C.uni_gaugeInv h0.le hξ').member i) r
  have h3 : (fun y => C.gaugeInv i y (r • ξ i y + ξ' i y)) = fun y => r • C.gaugeInv i y (ξ i y) + C.gaugeInv i y (ξ' i y) := by
    funext y; rw [map_add, map_smul]
  rw [par, h3, h2]
  simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
  rfl

end EndLoops

/-! ## 3. Necks -/

/-- **The loops on a family of necks**: at the other end the loop is `-S(ϑ - t)`. -/
structure NeckLoops (C : NeckCoeff E ι) extends EndLoops C.co where
  S_refl : ∀ i t, S (C.inv i) (C.ϑ i - t) = -S i t

namespace NeckLoops

variable {C : NeckCoeff E ι} (L : NeckLoops C)

lemma zero_refl (i : ι) (x : ℝ × ℝ) : L.zero (C.inv i) ((C.R i, C.ϑ i) - x) = -L.zero i x := by
  have h : L.S (C.inv i) ((C.R i, C.ϑ i) - x).2 = -L.S i x.2 := L.S_refl i x.2
  rw [EndLoops.zero, EndLoops.zero, C.zero_refl, C.gauge_refl, h, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg]
  module

/-- **The data of the parametrix**, with the gauge `½ (1 - 𝒥 J₀)`. -/
def data : LoopNeck E ι where
  toNeckData := { C.data with
    B := L.zero
    smooth_B := L.smooth_zero
    B_refl := L.zero_refl }
  pr := L.pr
  gap := L.gap
  loops := L.loops
  cls := L.cls
  S := L.S
  S_mem := L.S_mem
  S_refl := L.S_refl
  A_pr := L.gauge_pr

/-- **The operator** `L = ½ (∂_s + 𝒥 ∂_t + S) + N`. -/
theorem lin_eq {q : ι → ℝ × ℝ → E} {i : ι} {x : ℝ × ℝ} (hq : DifferentiableAt ℝ (q i) x) : L.data.lin q i x = L.op q i x := L.op_eq hq

end NeckLoops

/-! ## 4. Cut-off functions -/

section Mul

variable {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h1 : ∀ s, 5 ≤ s → θ s = 1)

include hθ in
/-- **The product rule for `L`.** -/
theorem EndLoops.op_mul {C : LinCoeff E w} (L : EndLoops C) {q q' : ι → ℝ × ℝ → E} {i : ι} {x : ℝ × ℝ} (hq : DifferentiableAt ℝ (q i) x)
    (h : q' i =ᶠ[𝓝 x] fun y => θ y.1 • q i y) : L.op q' i x = θ x.1 • L.op q i x + ((1 / 2 : ℝ) * deriv θ x.1) • q i x := by
  rw [EndLoops.op, EndLoops.op, C.op_mul hθ hq h, h.self_of_nhds, map_smul]
  module

include hθ h1 in
/-- **The product rule for the filled operator on a neck.** -/
theorem NeckLoops.op_mul {C : NeckCoeff E ι} (L : NeckLoops C) (hR : ∀ i, 14 ≤ C.R i) {h h' : ι → ℝ × ℝ → E}
    (hd : ∀ i x, 0 < x.1 → DifferentiableAt ℝ (h i) x)
    (e : ∀ i x, 0 < x.1 → h' i x = θ x.1 • h i x) {i : ι} {x : ℝ × ℝ} (hx : 0 < x.1) :
    L.data.op h' i x = θ x.1 • L.data.op h i x + ((1 / 2 : ℝ) * deriv θ x.1) • h i x := by
  have hRi := hR i
  have hb1 : ∀ y : ℝ × ℝ, y.1 ≤ C.R i / 2 - 1 → L.data.b i y = 1 := fun y hy => NeckData.b_one (D := L.data.toNeckData) hy
  have hb0 : ∀ y : ℝ × ℝ, C.R i / 2 + 1 ≤ y.1 → L.data.b i y = 0 := fun y hy => NeckData.b_zero (D := L.data.toNeckData) hy
  have hfar : ∀ i (y : ℝ × ℝ), 5 ≤ y.1 → h' i y = h i y := fun i y hy => by
    rw [e i y (by linarith), h1 _ hy, one_smul]
  have hrf : ∀ y : ℝ × ℝ, y.1 ≤ C.R i / 2 + 1 → L.data.rf h' i y = L.data.rf h i y := fun y hy =>
    hfar _ _ (by change 5 ≤ C.R i - y.1; linarith)
  rcases lt_or_ge x.1 (C.R i / 2 - 1) with hx1 | hx1
  · -- the part near the end
    have hn : ∀ᶠ y : ℝ × ℝ in 𝓝 x, 0 < y.1 ∧ y.1 ≤ C.R i / 2 - 1 := by
      filter_upwards [(continuous_fst.tendsto x).eventually (lt_mem_nhds hx),
        (continuous_fst.tendsto x).eventually (gt_mem_nhds hx1)] with y h1 h2 using ⟨h1, h2.le⟩
    have eg : ∀ g : ι → ℝ × ℝ → E, L.data.glu g i =ᶠ[𝓝 x] g i := fun g => by
      filter_upwards [hn] with y hy
      rw [NeckData.glu, hb1 y hy.2]; simp
    have e1 : ∀ g : ι → ℝ × ℝ → E, DifferentiableAt ℝ (L.data.glu g i) x →
        L.data.op g i x = L.op (L.data.glu g) i x := fun g hg => by
      rw [LoopNeck.op, hb1 x hx1.le, Neck.F3_one, L.lin_eq hg]
      simp [Neck.F4]
    have d1 : DifferentiableAt ℝ (L.data.glu h i) x := (hd i x hx).congr_of_eventuallyEq (eg h)
    have e2 : L.data.glu h' i =ᶠ[𝓝 x] fun y => θ y.1 • L.data.glu h i y := by
      filter_upwards [eg h, eg h', hn] with y h2 h3 h4
      rw [h2, h3, e i y h4.1]
    have d2 : DifferentiableAt ℝ (L.data.glu h' i) x :=
      ((hasFDerivAt_theta hθ x).differentiableAt.smul d1).congr_of_eventuallyEq e2
    rw [e1 h d1, e1 h' d2, L.toEndLoops.op_mul hθ d1 e2, (eg h).self_of_nhds]
  · -- the rest of the neck
    have h5 : 5 < x.1 := by linarith
    have ed : deriv θ x.1 = 0 := by
      have : θ =ᶠ[𝓝 x.1] fun _ => 1 := by
        filter_upwards [lt_mem_nhds h5] with s hs using h1 s (le_of_lt hs)
      rw [this.deriv_eq, deriv_const]
    rw [ed, mul_zero, zero_smul, add_zero, h1 _ h5.le, one_smul]
    have hn : ∀ᶠ y : ℝ × ℝ in 𝓝 x, 5 ≤ y.1 := by
      filter_upwards [(continuous_fst.tendsto x).eventually (lt_mem_nhds h5)] with y hy using le_of_lt hy
    have eg : ∀ y : ℝ × ℝ, 5 ≤ y.1 → y.1 ≤ C.R i / 2 + 1 → L.data.glu h' i y = L.data.glu h i y :=
      fun y h2 h3 => by rw [NeckData.glu, NeckData.glu, hfar i y h2, hrf y h3]
    have em : L.data.avg (L.data.glu h') i = L.data.avg (L.data.glu h) i := by
      refine congrArg L.pr (integral_congr_ae (Eventually.of_forall fun t => ?_))
      exact eg _ (by change 5 ≤ C.R i / 2; linarith) (by change C.R i / 2 ≤ _; linarith)
    have ea : L.data.ant (L.data.avg (L.data.glu h')) h' i =ᶠ[𝓝 x] L.data.ant (L.data.avg (L.data.glu h)) h i := by
      filter_upwards [hn] with y hy
      rw [NeckData.ant, NeckData.ant, em, hfar i y hy]
      rcases le_total y.1 (C.R i / 2 + 1) with h2 | h2
      · rw [hrf y h2]
      · rw [hb0 y h2, zero_smul, zero_smul]
    rw [LoopNeck.op, LoopNeck.op, dbarS_congr ea]
    rcases lt_or_ge x.1 (C.R i / 2 + 1) with h2 | h2
    · have e5 : L.data.glu h' i =ᶠ[𝓝 x] L.data.glu h i := by
        filter_upwards [hn, (continuous_fst.tendsto x).eventually (gt_mem_nhds h2)] with y h3 h4
          using eg y h3 (le_of_lt h4)
      have e6 : (fun y => L.data.Ψ i y (L.data.glu h' i y)) =ᶠ[𝓝 x] fun y => L.data.Ψ i y (L.data.glu h i y) := by
        filter_upwards [e5] with y hy; rw [hy]
      rw [LoopNeck.lin, LoopNeck.lin, e5.self_of_nhds, dbarS_congr e6]
    · rw [hb0 x h2, Neck.F3_zero, zero_smul, zero_smul]

/-- On the part of a neck where `β_a = 1` the filled operator is the operator of the end. -/
theorem NeckLoops.op_near {C : NeckCoeff E ι} (L : NeckLoops C) {h : ι → ℝ × ℝ → E} {i : ι} {x : ℝ × ℝ}
    (hd : DifferentiableAt ℝ (h i) x) (hx : x.1 < C.R i / 2 - 1) : L.data.op h i x = L.op h i x := by
  have hb1 : ∀ y : ℝ × ℝ, y.1 ≤ C.R i / 2 - 1 → L.data.b i y = 1 := fun y hy => NeckData.b_one (D := L.data.toNeckData) hy
  have eg : L.data.glu h i =ᶠ[𝓝 x] h i := by
    filter_upwards [(continuous_fst.tendsto x).eventually (gt_mem_nhds hx)] with y hy
    rw [NeckData.glu, hb1 y (le_of_lt hy)]; simp
  have d1 : DifferentiableAt ℝ (L.data.glu h i) x := hd.congr_of_eventuallyEq eg
  rw [LoopNeck.op, hb1 x hx.le, Neck.F3_one, L.lin_eq d1, EndLoops.op, EndLoops.op, LinCoeff.op, LinCoeff.op, eg.fderiv_eq,
    eg.self_of_nhds]
  simp [Neck.F4]

lemma EndLoops.op_zero {C : LinCoeff E w} (L : EndLoops C) {q : ι → ℝ × ℝ → E} {i : ι} {x : ℝ × ℝ} (h : q i =ᶠ[𝓝 x] fun _ => 0) :
    L.op q i x = 0 := by
  rw [EndLoops.op, LinCoeff.op, h.fderiv_eq, h.self_of_nhds]; simp

end Mul

end SFT.Fredholm
