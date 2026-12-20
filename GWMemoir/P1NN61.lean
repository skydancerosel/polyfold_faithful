import GWMemoir.ParamIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The target change against the convex-combination gluing: the pointwise algebra

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1–3.2 (the transitions
between two ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`, Lemmas 3.14–3.17, Prop 3.12,
Thm 3.13).

In the neck, a chart object is read through the convex combination
`⊕_a ξ = β ξ⁺ + (1 − β) ξ⁻(· − R, · − ϑ)` of the chart coordinates of its two sides.  A change of
target chart composes the coordinates with a smooth map `G`, which in general is not affine and
does not commute with the convex combination.  The deviation

  `Δ(β, x, y) = G(βx + (1 − β)y) − β G(x) − (1 − β) G(y)`

vanishes for `β ∈ {0, 1}` and to second order in `x − y`.  With `m = βx + (1 − β)y` and
`w = x − y` it is `Φ(β, m, w) = G(m) − β G(m + (1 − β)w) − (1 − β) G(m − βw)`
(`p1ndt_dev_eq_phi`), and **Hadamard's lemma twice** gives smooth `B_{ij}` with

  `Φ(β, m, w) = Σ_{i,j} w_i w_j B_{ij}(β, m, w)`   (`p1ndt_phi_eq_sum`).

* `p1ndtHad F j`: `∫₀¹ ∂_{w_j} F(x, s w) ds`, smooth (`p1ndt_contDiff_had`), with
  `F(x, w) − F(x, 0) = Σ_j w_j · p1ndtHad F j (x, w)` (`p1ndt_hadamard`);
* `p1ndtPhi`, `p1ndt_phi_zero` (`w = 0`), `p1ndt_phi_beta_zero`, `p1ndt_phi_beta_one`;
* `p1ndt_had_phi_zero`: the first-order coefficients vanish at `w = 0`;
* `p1ndtB F i j`, `p1ndt_contDiff_B`, **`p1ndt_phi_eq_sum`**.
-/

set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Filter MeasureTheory Finset

noncomputable section

namespace GWMemoir

/-! ## 1. Hadamard's lemma in the second variable, with a parameter -/

section Had

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {p : ℕ}

/-- `∫₀¹ ∂_{w_j} F(x, s w) ds`. -/
def p1ndtHad (F : X × (Fin p → ℝ) → ℝ) (j : Fin p) (q : X × (Fin p → ℝ)) : ℝ :=
  ∫ s in (0 : ℝ)..1, fderiv ℝ F (q.1, s • q.2) ((0 : X), (Pi.single j 1 : Fin p → ℝ))

lemma p1ndt_contDiff_had {F : X × (Fin p → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (j : Fin p) :
    ContDiff ℝ ∞ (p1ndtHad F j) := by
  have hγ : ContDiff ℝ ∞ fun y : (X × (Fin p → ℝ)) × ℝ =>
      ((y.1.1, y.2 • y.1.2) : X × (Fin p → ℝ)) := by
    fun_prop
  exact paramInt_contDiff (((hF.fderiv_right (m := ∞) le_rfl).comp hγ).clm_apply contDiff_const)

/-- **Hadamard's lemma**: `F(x, w) − F(x, 0) = Σ_j w_j ∫₀¹ ∂_{w_j} F(x, s w) ds`. -/
lemma p1ndt_hadamard {F : X × (Fin p → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (x : X)
    (w : Fin p → ℝ) : F (x, w) - F (x, 0) = ∑ j, w j * p1ndtHad F j (x, w) := by
  set γ : ℝ → X × (Fin p → ℝ) := fun s => (x, s • w)
  have hγ : ∀ s, HasDerivAt γ ((0 : X), w) s := fun s => by
    have h1 := (hasDerivAt_id s).smul_const w
    simp only [one_smul] at h1
    exact (hasDerivAt_const s x).prodMk h1
  have hdF := hF.differentiable (by simp)
  have hd : ∀ s, HasDerivAt (fun s => F (γ s)) (fderiv ℝ F (γ s) ((0 : X), w)) s := fun s =>
    (hdF (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)
  have hγc : Continuous γ := by fun_prop
  have hcont : ∀ v, Continuous fun s => fderiv ℝ F (γ s) v := fun v =>
    ((hF.continuous_fderiv (by simp)).comp hγc).clm_apply continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((hcont _).intervalIntegrable 0 1)
  have e1 : γ 1 = (x, w) := by simp [γ]
  have e0 : γ 0 = (x, 0) := by simp [γ]
  rw [e1, e0] at hftc
  rw [← hftc]
  have hv : (((0 : X), w) : X × (Fin p → ℝ)) =
      ∑ j, w j • (((0 : X), (Pi.single j 1 : Fin p → ℝ)) : X × (Fin p → ℝ)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; simp
    · rw [Prod.snd_sum]
      simp only [Prod.smul_snd]
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
  have hpt : ∀ s, fderiv ℝ F (γ s) ((0 : X), w) =
      ∑ j, w j * fderiv ℝ F (γ s) ((0 : X), (Pi.single j 1 : Fin p → ℝ)) := fun s => by
    rw [hv, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum fun j _ =>
    ((hcont _).const_mul _).intervalIntegrable 0 1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul]
  rfl

/-- At `w = 0` the coefficient is the partial derivative. -/
lemma p1ndt_had_zero (F : X × (Fin p → ℝ) → ℝ) (j : Fin p) (x : X) :
    p1ndtHad F j (x, 0) = fderiv ℝ F (x, 0) ((0 : X), (Pi.single j 1 : Fin p → ℝ)) := by
  simp [p1ndtHad]

/-- The partial derivative in `w` along a line: `∂_{w_j} F(x, 0) = d/dτ F(x, τ e_j)|_{τ=0}`. -/
lemma p1ndt_fderiv_dir {F : X × (Fin p → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (x : X) (j : Fin p)
    {L : ℝ} (hL : HasDerivAt (fun τ : ℝ => F (x, τ • (Pi.single j 1 : Fin p → ℝ))) L 0) :
    fderiv ℝ F (x, 0) ((0 : X), (Pi.single j 1 : Fin p → ℝ)) = L := by
  have hdF := hF.differentiable (by simp)
  have hγ : HasDerivAt (fun τ : ℝ => ((x, τ • (Pi.single j 1 : Fin p → ℝ)) : X × (Fin p → ℝ)))
      ((0 : X), (Pi.single j 1 : Fin p → ℝ)) 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1 : Fin p → ℝ)
    simp only [one_smul] at h1
    exact (hasDerivAt_const (0 : ℝ) x).prodMk h1
  have hdF0 : HasFDerivAt F (fderiv ℝ F (x, 0))
      ((x, (0 : ℝ) • (Pi.single j 1 : Fin p → ℝ)) : X × (Fin p → ℝ)) := by
    rw [zero_smul]; exact (hdF (x, 0)).hasFDerivAt
  have h := hdF0.comp_hasDerivAt (x := (0 : ℝ)) hγ
  exact h.unique hL

end Had

/-! ## 2. The deviation of the convex combination -/

section Phi

variable {n : ℕ}

/-- `Φ(β, m, w) = F(m) − β F(m + (1 − β) w) − (1 − β) F(m − β w)`. -/
def p1ndtPhi (F : (Fin n → ℝ) → ℝ) (q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ)) : ℝ :=
  F q.1.2 - q.1.1 * F (q.1.2 + (1 - q.1.1) • q.2) - (1 - q.1.1) * F (q.1.2 - q.1.1 • q.2)

variable {F : (Fin n → ℝ) → ℝ}

lemma p1ndt_contDiff_phi (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (p1ndtPhi F) := by
  unfold p1ndtPhi
  have h1 : ContDiff ℝ ∞ fun q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
      q.1.2 + (1 - q.1.1) • q.2 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
      q.1.2 - q.1.1 • q.2 := by fun_prop
  exact ((hF.comp (contDiff_snd.comp contDiff_fst)).sub
    ((contDiff_fst.comp contDiff_fst).mul (hF.comp h1))).sub
    ((contDiff_const.sub (contDiff_fst.comp contDiff_fst)).mul (hF.comp h2))

/-- **The deviation in the variables `m`, `w`**: for `m = βx + (1 − β)y`, `w = x − y`,
`G(m) − β G(x) − (1 − β) G(y) = Φ(β, m, w)`. -/
lemma p1ndt_dev_eq_phi (F : (Fin n → ℝ) → ℝ) (β : ℝ) (x y : Fin n → ℝ) :
    F (β • x + (1 - β) • y) - β * F x - (1 - β) * F y =
      p1ndtPhi F ((β, β • x + (1 - β) • y), x - y) := by
  simp only [p1ndtPhi]
  have e1 : β • x + (1 - β) • y + (1 - β) • (x - y) = x := by module
  have e2 : β • x + (1 - β) • y - β • (x - y) = y := by module
  rw [e1, e2]

lemma p1ndt_phi_zero (F : (Fin n → ℝ) → ℝ) (x : ℝ × (Fin n → ℝ)) : p1ndtPhi F (x, 0) = 0 := by
  simp only [p1ndtPhi, smul_zero, add_zero, sub_zero]; ring

lemma p1ndt_phi_beta_zero (F : (Fin n → ℝ) → ℝ) (m w : Fin n → ℝ) :
    p1ndtPhi F ((0, m), w) = 0 := by
  simp [p1ndtPhi]

lemma p1ndt_phi_beta_one (F : (Fin n → ℝ) → ℝ) (m w : Fin n → ℝ) :
    p1ndtPhi F ((1, m), w) = 0 := by
  simp [p1ndtPhi]

/-- The first-order coefficients of `Φ` vanish at `w = 0`. -/
lemma p1ndt_had_phi_zero (hF : ContDiff ℝ ∞ F) (j : Fin n) (x : ℝ × (Fin n → ℝ)) :
    p1ndtHad (p1ndtPhi F) j (x, 0) = 0 := by
  rw [p1ndt_had_zero]
  set e : Fin n → ℝ := Pi.single j 1
  have hdF := hF.differentiable (by simp)
  have hA : HasDerivAt (fun τ : ℝ => x.2 + (1 - x.1) • (τ • e)) ((1 - x.1) • e) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_smul (1 - x.1)
    simp only [one_smul] at this
    exact this.const_add x.2
  have hB : HasDerivAt (fun τ : ℝ => x.2 - x.1 • (τ • e)) (-(x.1 • e)) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_smul x.1
    simp only [one_smul] at this
    simpa [sub_eq_add_neg] using this.neg.const_add x.2
  have hA' := (hdF _).hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hA
  have hB' := (hdF _).hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hB
  simp only [zero_smul, smul_zero, add_zero, sub_zero] at hA' hB'
  have hD : HasDerivAt (fun τ : ℝ => p1ndtPhi F (x, τ • e))
      (0 - x.1 * fderiv ℝ F x.2 ((1 - x.1) • e) - (1 - x.1) * fderiv ℝ F x.2 (-(x.1 • e))) 0 := by
    have := ((hasDerivAt_const (0 : ℝ) (F x.2)).sub (hA'.const_mul x.1)).sub
      (hB'.const_mul (1 - x.1))
    exact this
  rw [p1ndt_fderiv_dir (p1ndt_contDiff_phi hF) x j hD]
  simp only [map_smul, map_neg, smul_eq_mul]
  ring

/-- The second-order coefficients `B_{ij} = ∫₀¹ ∂_{w_i} A_j(β, m, s w) ds`,
`A_j = ∫₀¹ ∂_{w_j} Φ(β, m, s w) ds`. -/
def p1ndtB (F : (Fin n → ℝ) → ℝ) (i j : Fin n) : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) → ℝ :=
  p1ndtHad (p1ndtHad (p1ndtPhi F) j) i

lemma p1ndt_contDiff_B (hF : ContDiff ℝ ∞ F) (i j : Fin n) : ContDiff ℝ ∞ (p1ndtB F i j) :=
  p1ndt_contDiff_had (p1ndt_contDiff_had (p1ndt_contDiff_phi hF) j) i

/-- **Second-order Hadamard**: `Φ(β, m, w) = Σ_{i,j} w_i w_j B_{ij}(β, m, w)`. -/
theorem p1ndt_phi_eq_sum (hF : ContDiff ℝ ∞ F) (x : ℝ × (Fin n → ℝ)) (w : Fin n → ℝ) :
    p1ndtPhi F (x, w) = ∑ i, ∑ j, w i * w j * p1ndtB F i j (x, w) := by
  have h1 := p1ndt_hadamard (p1ndt_contDiff_phi hF) x w
  rw [p1ndt_phi_zero, sub_zero] at h1
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 := p1ndt_hadamard (p1ndt_contDiff_had (p1ndt_contDiff_phi hF) j) x w
  rw [p1ndt_had_phi_zero hF, sub_zero] at h2
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [p1ndtB]
  ring

/-- **The deviation of the convex combination is quadratic in `x − y`.** -/
theorem p1ndt_dev_eq_sum (hF : ContDiff ℝ ∞ F) (β : ℝ) (x y : Fin n → ℝ) :
    F (β • x + (1 - β) • y) - β * F x - (1 - β) * F y =
      ∑ i, ∑ j, (x - y) i * (x - y) j * p1ndtB F i j ((β, β • x + (1 - β) • y), x - y) := by
  rw [p1ndt_dev_eq_phi, p1ndt_phi_eq_sum hF]

end Phi

/-! ## 3. A witness -/

/-- For `F(x) = x₀²` on `ℝ¹` the deviation is `−β(1 − β)(x₀ − y₀)²`: it is not zero, so the
window term is needed for non-affine target changes. -/
example (β x y : ℝ) : (fun v : Fin 1 → ℝ => v 0 ^ 2) (β • (fun _ => x) + (1 - β) • fun _ => y) -
    β * (fun v : Fin 1 → ℝ => v 0 ^ 2) (fun _ => x) -
    (1 - β) * (fun v : Fin 1 → ℝ => v 0 ^ 2) (fun _ => y) = -(β * (1 - β)) * (x - y) ^ 2 := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

end GWMemoir
