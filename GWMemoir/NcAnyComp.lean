import GWMemoir.SobolevAlgebraComp

/-!
# Composition with smooth functions of several variables: the estimates for test functions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3 and Appendix 5: the
nonlinear Cauchy–Riemann section composes the coordinates `η₁, …, η_n` of a section of class
`H^{3+m,δ}` with smooth functions of all of them, `G(η₁, …, η_n)`.  `GWMemoir.SobolevAlgebraComp`
gives the estimates for a smooth `G : ℝ → ℝ`; this file gives them for a smooth
`G : (ι → ℝ) → ℝ`, `ι` a finite type, with `G 0 = 0`, and a tuple `φ = (φ_l)_l` of test functions
on the cylinder.

* `ptV φ x = (φ_l(x))_l`, `NsqV k ν φ = ∑_l ‖φ_l‖²_{k,ν}`;
* `pG G l = ∂_l G`, `shG G l = ∂_l G - ∂_l G(0)`; the chain rule
  `∂(G ∘ φ) = ∑_l ∂_l G(φ) ∂φ_l` (`Dv_compV`);
* `comp_sup1V`: the pointwise differences of `G ∘ φ - G ∘ ψ` and of its first derivatives are
  bounded by `C ∑_l ‖φ_l - ψ_l‖²_{3,0}` on bounded sets;
* **`comp_lipV`**: for every `k`, `δ ≥ 0`, `R`, there is `C` with
  `‖G ∘ φ - G ∘ ψ‖²_{k,δ} ≤ C ∑_l ‖φ_l - ψ_l‖²_{max(k,3),δ}` whenever
  `∑_l ‖φ_l‖²_{max(k,3),δ}, ∑_l ‖ψ_l‖²_{max(k,3),δ} ≤ R`.  By induction on `k`, as for one
  variable: `∂(G ∘ φ) - ∂(G ∘ ψ) = ∑_l ((G_l(φ) - G_l(ψ)) ∂φ_l + ∂_lG(0) ∂(φ_l - ψ_l) +
  G_l(ψ) ∂(φ_l - ψ_l))` with `G_l = ∂_l G - ∂_l G(0)`, and the induction hypothesis is used for
  every `G_l` with the weight `0`;
* `comp_bddV`: `‖G ∘ φ‖²_{k,δ} ≤ C ∑_l ‖φ_l‖²_{max(k,3),δ}` on bounded sets.

No bound on `G` or its derivatives is assumed: the tuples are bounded pointwise on bounded sets
(the Sobolev embedding), and `G` is used only on a compact box.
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

/-! ## 1. Tuples of test functions -/

/-- The point `(φ_l(x))_l`. -/
def ptV (φ : ι → ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ι → ℝ := fun l => φ l x

/-- `∑_l ‖φ_l‖²_{k,ν}`. -/
def NsqV (k : ℕ) (ν : ℝ) (φ : ι → ℝ × ℝ → ℝ) : ℝ := ∑ l, Nsq k ν (φ l)

lemma NsqV_nonneg (k : ℕ) (ν : ℝ) (φ : ι → ℝ × ℝ → ℝ) : 0 ≤ NsqV k ν φ :=
  Finset.sum_nonneg fun l _ => Nsq_nonneg k ν (φ l)

lemma Nsq_le_NsqV (k : ℕ) (ν : ℝ) (φ : ι → ℝ × ℝ → ℝ) (l : ι) :
    Nsq k ν (φ l) ≤ NsqV k ν φ :=
  Finset.single_le_sum (f := fun l => Nsq k ν (φ l)) (fun l _ => Nsq_nonneg k ν (φ l))
    (Finset.mem_univ l)

lemma NsqV_mono {k k' : ℕ} (h : k ≤ k') (ν : ℝ) (φ : ι → ℝ × ℝ → ℝ) :
    NsqV k ν φ ≤ NsqV k' ν φ :=
  Finset.sum_le_sum fun l _ => Nsq_mono h ν (φ l)

lemma NsqV_mono_wt {ν ν' : ℝ} (h0 : 0 ≤ ν) (h : ν ≤ ν') (k : ℕ) {φ : ι → ℝ × ℝ → ℝ}
    (hφ : ∀ l, IsTest (φ l)) : NsqV k ν φ ≤ NsqV k ν' φ :=
  Finset.sum_le_sum fun l _ => Nsq_mono_wt h0 h k (hφ l)

lemma NsqV_zero_fun (k : ℕ) (ν : ℝ) : NsqV k ν (fun (_ : ι) (_ : ℝ × ℝ) => (0 : ℝ)) = 0 := by
  simp only [NsqV, Nsq_zero_fun, Finset.sum_const_zero]

lemma contDiff_ptV {φ : ι → ℝ × ℝ → ℝ} (hφ : ∀ l, ContDiff ℝ ∞ (φ l)) :
    ContDiff ℝ ∞ (ptV φ) :=
  contDiff_pi.2 hφ

lemma isTest_sum {κ : Type} (s : Finset κ) {f : κ → ℝ × ℝ → ℝ} (hf : ∀ j, IsTest (f j)) :
    IsTest (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTest_zero
  | insert a s ha ih =>
    have e : (fun x => ∑ j ∈ insert a s, f j x) = f a + fun x => ∑ j ∈ s, f j x := by
      funext x; rw [Finset.sum_insert ha]; rfl
    rw [e]; exact (hf a).add ih

/-- **`G ∘ φ` is a test function** for `G` smooth with `G 0 = 0`. -/
lemma isTest_compV {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (hG0 : G 0 = 0)
    {φ : ι → ℝ × ℝ → ℝ} (hφ : ∀ l, IsTest (φ l)) : IsTest (fun x => G (ptV φ x)) where
  smooth := hG.comp (contDiff_ptV fun l => (hφ l).smooth)
  periodic s t := by
    have : ptV φ (s, t + 1) = ptV φ (s, t) := funext fun l => (hφ l).periodic s t
    simp only [this]
  bddSupp := by
    choose R hR using fun l => (hφ l).bddSupp
    refine ⟨∑ l, |R l|, fun s t h => ?_⟩
    have : ptV φ (s, t) = 0 := funext fun l => hR l s t (lt_of_le_of_lt ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun l => |R l|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l))) h)
    rw [this, hG0]

/-! ## 2. Partial derivatives and the chain rule -/

/-- The `l`-th unit vector. -/
def eV (l : ι) : ι → ℝ := fun j => if l = j then 1 else 0

/-- `∂_l G`. -/
def pG (G : (ι → ℝ) → ℝ) (l : ι) (y : ι → ℝ) : ℝ := fderiv ℝ G y (eV l)

/-- `G_l = ∂_l G - ∂_l G(0)`. -/
def shG (G : (ι → ℝ) → ℝ) (l : ι) (y : ι → ℝ) : ℝ := pG G l y - pG G l 0

lemma contDiff_pG {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (l : ι) : ContDiff ℝ ∞ (pG G l) :=
  (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma contDiff_shG {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (l : ι) : ContDiff ℝ ∞ (shG G l) :=
  (contDiff_pG hG l).sub contDiff_const

@[simp] lemma shG_zero (G : (ι → ℝ) → ℝ) (l : ι) : shG G l 0 = 0 := sub_self _

/-- A linear form on `ι → ℝ` in coordinates. -/
lemma clm_apply_eq_sum (L : (ι → ℝ) →L[ℝ] ℝ) (w : ι → ℝ) : L w = ∑ l, w l * L (eV l) := by
  have := LinearMap.pi_apply_eq_sum_univ L.toLinearMap w
  simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
  exact this

lemma fderiv_apply_eq_sum {G : (ι → ℝ) → ℝ} (y w : ι → ℝ) :
    fderiv ℝ G y w = ∑ l, w l * pG G l y :=
  clm_apply_eq_sum _ w

/-- **The chain rule**: `∂_v (G ∘ φ) = ∑_l ∂_l G(φ) ∂_v φ_l`. -/
lemma Dv_compV {G : (ι → ℝ) → ℝ} (hG : Differentiable ℝ G) {φ : ι → ℝ × ℝ → ℝ}
    (hφ : ∀ l, Differentiable ℝ (φ l)) (v : ℝ × ℝ) :
    Dv v (fun x => G (ptV φ x)) = fun x => ∑ l, pG G l (ptV φ x) * Dv v (φ l) x := by
  funext x
  have hP : HasFDerivAt (ptV φ) (ContinuousLinearMap.pi fun l => fderiv ℝ (φ l) x) x :=
    hasFDerivAt_pi.2 fun l => (hφ l x).hasFDerivAt
  change fderiv ℝ (G ∘ ptV φ) x v = _
  rw [((hG (ptV φ x)).hasFDerivAt.comp x hP).fderiv]
  change fderiv ℝ G (ptV φ x) (fun l => fderiv ℝ (φ l) x v) = _
  rw [fderiv_apply_eq_sum]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-! ## 3. Pointwise bounds -/

lemma norm_sq_le_sum (y : ι → ℝ) : ‖y‖ ^ 2 ≤ ∑ l, (y l) ^ 2 := by
  have h : ‖y‖ ≤ Real.sqrt (∑ l, (y l) ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun l => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    exact Finset.single_le_sum (f := fun l => (y l) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ l)
  have := pow_le_pow_left₀ (norm_nonneg _) h 2
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this

lemma norm_ptV_le {φ : ι → ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) {x : ℝ × ℝ}
    (h : ∀ l, |φ l x| ≤ M) : ‖ptV φ x‖ ≤ M :=
  (pi_norm_le_iff_of_nonneg hM).2 fun l => by rw [Real.norm_eq_abs]; exact h l

/-- On the ball of radius `M`, a smooth function is bounded and Lipschitz. -/
lemma exists_lipV {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (M : ℝ) : ∃ L, 0 ≤ L ∧
    (∀ y z, ‖y‖ ≤ M → ‖z‖ ≤ M → |G y - G z| ≤ L * ‖y - z‖) ∧ ∀ y, ‖y‖ ≤ M → |G y| ≤ L := by
  have hK : IsCompact (Metric.closedBall (0 : ι → ℝ) M) := isCompact_closedBall 0 M
  obtain ⟨L1, hL1⟩ := hK.exists_bound_of_continuousOn
    (hG.continuous_fderiv (by simp)).continuousOn
  obtain ⟨L2, hL2⟩ := hK.exists_bound_of_continuousOn hG.continuous.continuousOn
  refine ⟨max (max L1 L2) 0, le_max_right _ _, fun y z hy hz => ?_, fun y hy => ?_⟩
  · have hy' : y ∈ Metric.closedBall (0 : ι → ℝ) M := by rwa [mem_closedBall_zero_iff]
    have hz' : z ∈ Metric.closedBall (0 : ι → ℝ) M := by rwa [mem_closedBall_zero_iff]
    have := (convex_closedBall (0 : ι → ℝ) M).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => (hG.differentiable (by simp) w)) (fun w hw => (hL1 w hw).trans
        ((le_max_left L1 L2).trans (le_max_left _ 0))) hz' hy'
    simpa [Real.norm_eq_abs] using this
  · have := hL2 y (by rwa [mem_closedBall_zero_iff])
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_right L1 L2).trans (le_max_left _ 0))

lemma sq_sub_le_of_lip {G : (ι → ℝ) → ℝ} {L M : ℝ}
    (hL : ∀ y z, ‖y‖ ≤ M → ‖z‖ ≤ M → |G y - G z| ≤ L * ‖y - z‖) {y z : ι → ℝ} (hy : ‖y‖ ≤ M)
    (hz : ‖z‖ ≤ M) : (G y - G z) ^ 2 ≤ L ^ 2 * ∑ l, (y l - z l) ^ 2 := by
  have h1 := hL y z hy hz
  have h2 : (G y - G z) ^ 2 ≤ L ^ 2 * ‖y - z‖ ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg L))
  exact norm_sq_le_sum (y - z)

lemma abs_le_of_NsqV {φ : ι → ℝ × ℝ → ℝ} (hφ : ∀ l, IsTest (φ l)) {k : ℕ} (hk : 2 ≤ k)
    {ν R : ℝ} (hν : 0 ≤ ν) (h : NsqV k ν φ ≤ R) (l : ι) (x : ℝ × ℝ) :
    |φ l x| ≤ Real.sqrt (K0 * R) :=
  abs_le_of_Nsq (hφ l) hk hν ((Nsq_le_NsqV k ν φ l).trans h) x

lemma norm_ptV_le_of_NsqV {φ : ι → ℝ × ℝ → ℝ} (hφ : ∀ l, IsTest (φ l)) {k : ℕ} (hk : 2 ≤ k)
    {ν R : ℝ} (hν : 0 ≤ ν) (h : NsqV k ν φ ≤ R) (x : ℝ × ℝ) :
    ‖ptV φ x‖ ≤ Real.sqrt (K0 * R) :=
  norm_ptV_le (Real.sqrt_nonneg _) fun l => abs_le_of_NsqV hφ hk hν h l x

/-! ## 4. Energies of sums -/

lemma En_sum_le {κ : Type} (s : Finset κ) {f : κ → ℝ × ℝ → ℝ} (hf : ∀ j, IsTest (f j))
    {ν : ℝ} (hν : 0 ≤ ν) :
    En ν (fun x => ∑ j ∈ s, f j x) ≤ s.card * ∑ j ∈ s, En ν (f j) := by
  rw [En]
  have hint : ∀ j, Integrable (fun x => (wt ν x * f j x) ^ 2) cyl := fun j =>
    integrable_wsq (hf j) hν
  have hR : Integrable (fun x => (s.card : ℝ) * ∑ j ∈ s, (wt ν x * f j x) ^ 2) cyl :=
    (integrable_finsetSum s fun j _ => hint j).const_mul _
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hR
    (ae_of_all _ fun x => ?_)).trans (le_of_eq ?_)
  · rw [Finset.mul_sum]
    exact sq_sum_le_card_mul_sum_sq
  · rw [integral_const_mul, integral_finsetSum s fun j _ => hint j]
    rfl

lemma pD_sum {κ : Type} (s : Finset κ) {f : κ → ℝ × ℝ → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (a b : ℕ) : pD a b (fun x => ∑ j ∈ s, f j x) = fun x => ∑ j ∈ s, pD a b (f j) x := by
  have e1 : (fun x => ∑ j ∈ s, f j x) = fun x => ∑ j ∈ s, (1 : ℝ) * f j x := by
    funext x; simp
  change (Dv (1, 0))^[a] ((Dv (0, 1))^[b] (fun x => ∑ j ∈ s, f j x)) = _
  rw [e1, iterate_Dv_sum s (fun _ => 1) f hf,
    iterate_Dv_sum s (fun _ => 1) _ (fun j => contDiff_iterate_Dv (hf j) _ b)]
  funext x; simp only [one_mul]; rfl

lemma Nsq_sum_le {κ : Type} (s : Finset κ) {f : κ → ℝ × ℝ → ℝ} (hf : ∀ j, IsTest (f j))
    {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    Nsq k ν (fun x => ∑ j ∈ s, f j x) ≤ s.card * ∑ j ∈ s, Nsq k ν (f j) := by
  rw [Nsq]
  calc ∑ p ∈ idx k, En ν (pD p.1 p.2 (fun x => ∑ j ∈ s, f j x))
      ≤ ∑ p ∈ idx k, (s.card : ℝ) * ∑ j ∈ s, En ν (pD p.1 p.2 (f j)) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [pD_sum s (fun j => (hf j).smooth)]
        exact En_sum_le s (fun j => (hf j).pD _ _) hν
    _ = s.card * ∑ j ∈ s, Nsq k ν (f j) := by
        rw [← Finset.mul_sum, Finset.sum_comm]; rfl

/-- `En ν (G ∘ φ - G ∘ ψ) ≤ L² ∑_l En ν (φ_l - ψ_l)` when `φ, ψ` take values in the ball of
radius `M`. -/
lemma En_compV_le {G : (ι → ℝ) → ℝ} {φ ψ : ι → ℝ × ℝ → ℝ} (hφ : ∀ l, IsTest (φ l))
    (hψ : ∀ l, IsTest (ψ l)) {ν M L : ℝ} (hν : 0 ≤ ν) (hφM : ∀ x, ‖ptV φ x‖ ≤ M)
    (hψM : ∀ x, ‖ptV ψ x‖ ≤ M)
    (hL : ∀ y z, ‖y‖ ≤ M → ‖z‖ ≤ M → |G y - G z| ≤ L * ‖y - z‖) :
    En ν (fun x => G (ptV φ x) - G (ptV ψ x)) ≤
      L ^ 2 * ∑ l, En ν (fun x => φ l x - ψ l x) := by
  have hint : ∀ l, Integrable (fun x => (wt ν x * (φ l x - ψ l x)) ^ 2) cyl := fun l =>
    integrable_wsq (isTest_sub (hφ l) (hψ l)) hν
  rw [En]
  simp only [En]
  rw [← integral_finsetSum _ fun l _ => hint l, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((integrable_finsetSum _ fun l _ => hint l).const_mul _) (ae_of_all _ fun x => ?_)
  have h1 := sq_sub_le_of_lip hL (hφM x) (hψM x)
  simp only [ptV] at h1
  change (wt ν x * (G (ptV φ x) - G (ptV ψ x))) ^ 2 ≤
    L ^ 2 * ∑ l, (wt ν x * (φ l x - ψ l x)) ^ 2
  have e : ∑ l, (wt ν x * (φ l x - ψ l x)) ^ 2 = (wt ν x) ^ 2 * ∑ l, (φ l x - ψ l x) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [e, mul_pow]
  nlinarith [sq_nonneg (wt ν x), mul_le_mul_of_nonneg_left h1 (sq_nonneg (wt ν x))]

/-! ## 5. First-order pointwise differences -/

/-- **First-order pointwise differences**: if `∑_l ‖φ_l‖²_{3,0}, ∑_l ‖ψ_l‖²_{3,0} ≤ R`, then
for `i + j ≤ 1`, `(∂^{(i,j)}(G ∘ φ) - ∂^{(i,j)}(G ∘ ψ))² ≤ C ∑_l ‖φ_l - ψ_l‖²_{3,0}`. -/
lemma comp_sup1V {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (R : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ {φ ψ : ι → ℝ × ℝ → ℝ}, (∀ l, IsTest (φ l)) → (∀ l, IsTest (ψ l)) →
      NsqV 3 0 φ ≤ R → NsqV 3 0 ψ ≤ R → ∀ i j, i + j ≤ 1 → ∀ x,
        (pD i j (fun x => G (ptV φ x)) x - pD i j (fun x => G (ptV ψ x)) x) ^ 2 ≤
          C * NsqV 3 0 (fun l x => φ l x - ψ l x) := by
  set R' := max R 0
  have hR' : 0 ≤ R' := le_max_right _ _
  set M := Real.sqrt (K0 * R')
  obtain ⟨L, -, hL, -⟩ := exists_lipV hG M
  choose L' hL'0 hL' hL'b using fun l => exists_lipV (contDiff_pG hG l) M
  set Lm := ∑ l, L' l
  have hLm : ∀ l, L' l ≤ Lm := fun l =>
    Finset.single_le_sum (f := L') (fun l _ => hL'0 l) (Finset.mem_univ l)
  have hLm0 : 0 ≤ Lm := Finset.sum_nonneg fun l _ => hL'0 l
  set c : ℝ := (Fintype.card ι : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hK := K0_nonneg
  refine ⟨L ^ 2 * K0 + c * (c * (2 * (Lm ^ 2 * K0 * (K0 * R') + Lm ^ 2 * K0))),
    by positivity, ?_⟩
  intro φ ψ hφ hψ hRφ hRψ i j hij x
  replace hRφ := hRφ.trans (le_max_left R 0)
  replace hRψ := hRψ.trans (le_max_left R 0)
  have hd : ∀ l, IsTest (fun x => φ l x - ψ l x) := fun l => isTest_sub (hφ l) (hψ l)
  set D := NsqV 3 0 (fun l x => φ l x - ψ l x)
  have hN : 0 ≤ D := NsqV_nonneg _ _ _
  have hφM : ∀ x, ‖ptV φ x‖ ≤ M := norm_ptV_le_of_NsqV hφ (by norm_num) le_rfl hRφ
  have hψM : ∀ x, ‖ptV ψ x‖ ≤ M := norm_ptV_le_of_NsqV hψ (by norm_num) le_rfl hRψ
  have e0 : ∀ l, (φ l x - ψ l x) ^ 2 ≤ K0 * Nsq 3 0 (fun x => φ l x - ψ l x) := fun l => by
    have := pD_sq_le (hd l) (show 0 + 0 + 2 ≤ 3 by norm_num) x
    simpa using this
  have e0s : ∑ l, (φ l x - ψ l x) ^ 2 ≤ K0 * D := by
    rw [show D = ∑ l, Nsq 3 0 (fun x => φ l x - ψ l x) from rfl, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => e0 l
  have eD : ∀ l, Nsq 3 0 (fun x => φ l x - ψ l x) ≤ D := fun l =>
    Nsq_le_NsqV 3 0 (fun l x => φ l x - ψ l x) l
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hij with h0 | h1
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    simp only [pD_zero]
    have h3 := sq_sub_le_of_lip hL (hφM x) (hψM x)
    simp only [ptV] at h3
    have : L ^ 2 * ∑ l, (φ l x - ψ l x) ^ 2 ≤ L ^ 2 * (K0 * D) :=
      mul_le_mul_of_nonneg_left e0s (sq_nonneg L)
    have h4 : 0 ≤ c * (c * (2 * (Lm ^ 2 * K0 * (K0 * R') + Lm ^ 2 * K0))) * D := by positivity
    nlinarith
  · obtain ⟨v, hv⟩ : ∃ v, ∀ f : ℝ × ℝ → ℝ, pD i j f = Dv v f := by
      rcases (show (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(1, 0), fun f => rfl⟩
      · exact ⟨(0, 1), fun f => rfl⟩
    have hdφ : ∀ l, Differentiable ℝ (φ l) := fun l => (hφ l).smooth.differentiable (by simp)
    have hdψ : ∀ l, Differentiable ℝ (ψ l) := fun l => (hψ l).smooth.differentiable (by simp)
    have hdG := hG.differentiable (by simp)
    rw [hv, hv, Dv_compV hdG hdφ, Dv_compV hdG hdψ, ← Finset.sum_sub_distrib]
    have eφ : ∀ l, (Dv v (φ l) x) ^ 2 ≤ K0 * R' := fun l => by
      have := pD_sq_le (hφ l) (show i + j + 2 ≤ 3 by omega) x
      rw [hv] at this
      exact this.trans (mul_le_mul_of_nonneg_left ((Nsq_le_NsqV 3 0 φ l).trans hRφ) hK)
    have ed : ∀ l, (Dv v (φ l) x - Dv v (ψ l) x) ^ 2 ≤ K0 * D := fun l => by
      have := pD_sq_le (hd l) (show i + j + 2 ≤ 3 by omega) x
      rw [hv, Dv_sub (hdφ l) (hdψ l)] at this
      exact this.trans (mul_le_mul_of_nonneg_left (eD l) hK)
    have term : ∀ l, (pG G l (ptV φ x) * Dv v (φ l) x - pG G l (ptV ψ x) * Dv v (ψ l) x) ^ 2 ≤
        2 * (Lm ^ 2 * K0 * (K0 * R') + Lm ^ 2 * K0) * D := by
      intro l
      have h2 := hL' l _ _ (hφM x) (hψM x)
      have h3 : (pG G l (ptV φ x) - pG G l (ptV ψ x)) ^ 2 ≤ Lm ^ 2 * (K0 * D) := by
        have h5 : (pG G l (ptV φ x) - pG G l (ptV ψ x)) ^ 2 ≤
            (L' l) ^ 2 * ∑ m, (φ m x - ψ m x) ^ 2 := sq_sub_le_of_lip (hL' l) (hφM x) (hψM x)
        refine h5.trans (mul_le_mul (pow_le_pow_left₀ (hL'0 l) (hLm l) 2) e0s
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
      have h4 : (pG G l (ptV ψ x)) ^ 2 ≤ Lm ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hL'b l _ (hψM x)).trans (hLm l)) 2
      have e : pG G l (ptV φ x) * Dv v (φ l) x - pG G l (ptV ψ x) * Dv v (ψ l) x =
          (pG G l (ptV φ x) - pG G l (ptV ψ x)) * Dv v (φ l) x +
            pG G l (ptV ψ x) * (Dv v (φ l) x - Dv v (ψ l) x) := by ring
      rw [e]
      have t1 : ((pG G l (ptV φ x) - pG G l (ptV ψ x)) * Dv v (φ l) x) ^ 2 ≤
          Lm ^ 2 * K0 * (K0 * R') * D := by
        rw [mul_pow]
        calc (pG G l (ptV φ x) - pG G l (ptV ψ x)) ^ 2 * Dv v (φ l) x ^ 2
            ≤ (Lm ^ 2 * (K0 * D)) * (K0 * R') :=
              mul_le_mul h3 (eφ l) (sq_nonneg _) (by positivity)
          _ = Lm ^ 2 * K0 * (K0 * R') * D := by ring
      have t2 : (pG G l (ptV ψ x) * (Dv v (φ l) x - Dv v (ψ l) x)) ^ 2 ≤ Lm ^ 2 * K0 * D := by
        rw [mul_pow, mul_assoc]
        exact mul_le_mul h4 (ed l) (sq_nonneg _) (sq_nonneg _)
      have t3 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by
        nlinarith [sq_nonneg (a - b)]
      refine (t3 _ _).trans ?_
      nlinarith
    have hs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l =>
      pG G l (ptV φ x) * Dv v (φ l) x - pG G l (ptV ψ x) * Dv v (ψ l) x)
    rw [Finset.card_univ] at hs
    refine hs.trans ?_
    have hsum := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => term l
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have h6 : (Fintype.card ι : ℝ) * ∑ l, (pG G l (ptV φ x) * Dv v (φ l) x -
        pG G l (ptV ψ x) * Dv v (ψ l) x) ^ 2 ≤
        c * (c * (2 * (Lm ^ 2 * K0 * (K0 * R') + Lm ^ 2 * K0) * D)) :=
      mul_le_mul_of_nonneg_left hsum hc
    have h7 : 0 ≤ L ^ 2 * K0 * D := by positivity
    nlinarith

/-! ## 6. The induction -/

/-- The `l`-th summand of `∂_v (G ∘ φ - G ∘ ψ)`:
`(G_l(φ) - G_l(ψ)) ∂_v φ_l + ∂_l G(0) ∂_v(φ_l - ψ_l) + G_l(ψ) ∂_v(φ_l - ψ_l)`. -/
def termV (G : (ι → ℝ) → ℝ) (v : ℝ × ℝ) (φ ψ : ι → ℝ × ℝ → ℝ) (l : ι) (x : ℝ × ℝ) : ℝ :=
  ((shG G l (ptV φ x) - shG G l (ptV ψ x)) * Dv v (φ l) x +
    pG G l 0 * Dv v (fun x => φ l x - ψ l x) x) +
      shG G l (ptV ψ x) * Dv v (fun x => φ l x - ψ l x) x

lemma Dv_compV_sub {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) {φ ψ : ι → ℝ × ℝ → ℝ}
    (hφ : ∀ l, IsTest (φ l)) (hψ : ∀ l, IsTest (ψ l)) (v : ℝ × ℝ) :
    Dv v (fun x => G (ptV φ x) - G (ptV ψ x)) = fun x => ∑ l, termV G v φ ψ l x := by
  have hdφ : ∀ l, Differentiable ℝ (φ l) := fun l => (hφ l).smooth.differentiable (by simp)
  have hdψ : ∀ l, Differentiable ℝ (ψ l) := fun l => (hψ l).smooth.differentiable (by simp)
  have hdG := hG.differentiable (by simp)
  have hGφ : Differentiable ℝ (fun x => G (ptV φ x)) :=
    (hG.comp (contDiff_ptV fun l => (hφ l).smooth)).differentiable (by simp)
  have hGψ : Differentiable ℝ (fun x => G (ptV ψ x)) :=
    (hG.comp (contDiff_ptV fun l => (hψ l).smooth)).differentiable (by simp)
  rw [Dv_sub hGφ hGψ, Dv_compV hdG hdφ, Dv_compV hdG hdψ]
  funext x
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [termV, Dv_sub (hdφ l) (hdψ l)]
  simp only [shG]
  ring

/-- One summand of the induction step: the bound for `termV` in `H^{k,δ}`. -/
lemma term_bound {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) {R : ℝ}
    (hR : 0 ≤ R) {v : ℝ × ℝ} {a0 b0 : ℕ} (hab0 : a0 + b0 = 1) (hv : ∀ φ, Dv v φ = pD a0 b0 φ)
    (l : ι) {CI : ℝ} (hCI0 : 0 ≤ CI)
    (hCI : ∀ {φ ψ : ι → ℝ × ℝ → ℝ}, (∀ m, IsTest (φ m)) → (∀ m, IsTest (ψ m)) →
      NsqV (max k 3) 0 φ ≤ R → NsqV (max k 3) 0 ψ ≤ R →
      Nsq k 0 (fun x => shG G l (ptV φ x) - shG G l (ptV ψ x)) ≤
        CI * NsqV (max k 3) 0 (fun m x => φ m x - ψ m x))
    {CS : ℝ} (hCS0 : 0 ≤ CS)
    (hCS : ∀ {φ ψ : ι → ℝ × ℝ → ℝ}, (∀ m, IsTest (φ m)) → (∀ m, IsTest (ψ m)) →
      NsqV 3 0 φ ≤ R → NsqV 3 0 ψ ≤ R → ∀ i j, i + j ≤ 1 → ∀ x,
        (pD i j (fun x => shG G l (ptV φ x)) x - pD i j (fun x => shG G l (ptV ψ x)) x) ^ 2 ≤
          CS * NsqV 3 0 (fun m x => φ m x - ψ m x)) :
    ∃ C, 0 ≤ C ∧ ∀ {φ ψ : ι → ℝ × ℝ → ℝ}, (∀ m, IsTest (φ m)) → (∀ m, IsTest (ψ m)) →
      NsqV (max (k + 1) 3) δ φ ≤ R → NsqV (max (k + 1) 3) δ ψ ≤ R →
      IsTest (termV G v φ ψ l) ∧ Nsq k δ (termV G v φ ψ l) ≤
        C * NsqV (max (k + 1) 3) δ (fun m x => φ m x - ψ m x) := by
  set G1 := shG G l
  have hG1 : ContDiff ℝ ∞ G1 := contDiff_shG hG l
  set k' := max (k + 1) 3 - 1
  set c := pG G l 0
  set c2 : ℝ := ((idx 2).card : ℝ)
  set ck : ℝ := ((idx k).card : ℝ)
  set ck' : ℝ := ((idx k').card : ℝ)
  have hc2 : 0 ≤ c2 := Nat.cast_nonneg _
  have hck : 0 ≤ ck := Nat.cast_nonneg _
  have hck' : 0 ≤ ck' := Nat.cast_nonneg _
  have hK0 := K0_nonneg
  have hCδ := Csup_nonneg hδ
  have hKL := KL_nonneg k
  set Q := KL k * ((K0 * CI + CS) * ck * R + Csup δ * c2 * ck' * R * CI) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨6 * Q + 4 * c ^ 2 * ck, by positivity, ?_⟩
  intro φ ψ hφ hψ hRφ hRψ
  set D := NsqV (max (k + 1) 3) δ (fun m x => φ m x - ψ m x)
  have hd : ∀ m, IsTest (fun x => φ m x - ψ m x) := fun m => isTest_sub (hφ m) (hψ m)
  have hD0 : 0 ≤ D := NsqV_nonneg _ _ _
  have monoV : ∀ {f : ι → ℝ × ℝ → ℝ}, (∀ m, IsTest (f m)) → ∀ {j : ℕ}, j ≤ max (k + 1) 3 →
      ∀ {ν : ℝ}, 0 ≤ ν → ν ≤ δ → NsqV j ν f ≤ NsqV (max (k + 1) 3) δ f :=
    fun hf j hj ν hν hνδ => (NsqV_mono hj ν _).trans (NsqV_mono_wt hν hνδ _ hf)
  have m1φ : NsqV (max k 3) 0 φ ≤ R := (monoV hφ (by omega) le_rfl hδ).trans hRφ
  have m1ψ : NsqV (max k 3) 0 ψ ≤ R := (monoV hψ (by omega) le_rfl hδ).trans hRψ
  have m3φ : NsqV 3 0 φ ≤ R := (monoV hφ (by omega) le_rfl hδ).trans hRφ
  have m3ψ : NsqV 3 0 ψ ≤ R := (monoV hψ (by omega) le_rfl hδ).trans hRψ
  have hφl : Nsq (max (k + 1) 3) δ (φ l) ≤ R := (Nsq_le_NsqV _ _ φ l).trans hRφ
  have hφ1 : Nsq (k + 1) δ (φ l) ≤ R :=
    ((Nsq_mono (by omega) δ _).trans (Nsq_le_NsqV _ _ φ l)).trans hRφ
  have dk : NsqV (max k 3) 0 (fun m x => φ m x - ψ m x) ≤ D := monoV hd (by omega) le_rfl hδ
  have d3 : NsqV 3 0 (fun m x => φ m x - ψ m x) ≤ D := monoV hd (by omega) le_rfl hδ
  have dl : Nsq (max (k + 1) 3) δ (fun x => φ l x - ψ l x) ≤ D :=
    Nsq_le_NsqV _ _ (fun m x => φ m x - ψ m x) l
  have dk1 : Nsq (k + 1) δ (fun x => φ l x - ψ l x) ≤ D := (Nsq_mono (by omega) δ _).trans dl
  have hφ1T := isTest_compV hG1 (shG_zero G l) hφ
  have hψ1T := isTest_compV hG1 (shG_zero G l) hψ
  have hFT := isTest_sub hφ1T hψ1T
  have hz : ∀ m, IsTest ((fun (_ : ι) (_ : ℝ × ℝ) => (0 : ℝ)) m) := fun _ => isTest_zero
  have hFA1 : ∀ i j, i + j + 2 ≤ max k 3 → ∀ x,
      (pD i j (fun x => G1 (ptV φ x) - G1 (ptV ψ x)) x) ^ 2 ≤ (K0 * CI + CS) * D := by
    intro i j hij x
    by_cases h : i + j + 2 ≤ k
    · refine (pD_sq_le hFT h x).trans ?_
      have := (hCI hφ hψ m1φ m1ψ).trans (mul_le_mul_of_nonneg_left dk hCI0)
      nlinarith [mul_le_mul_of_nonneg_left this hK0, mul_nonneg hCS0 hD0]
    · rw [pD_sub hφ1T.smooth hψ1T.smooth]
      refine (hCS hφ hψ m3φ m3ψ i j (by omega) x).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left d3 hCS0, mul_nonneg (mul_nonneg hK0 hCI0) hD0]
  have hFA2 : Nsq k 0 (fun x => G1 (ptV φ x) - G1 (ptV ψ x)) ≤ CI * D :=
    (hCI hφ hψ m1φ m1ψ).trans (mul_le_mul_of_nonneg_left dk hCI0)
  have hpt0 : ∀ x, ptV (fun (_ : ι) (_ : ℝ × ℝ) => (0 : ℝ)) x = 0 := fun x => rfl
  have hF2A2 : Nsq k 0 (fun x => G1 (ptV ψ x)) ≤ CI * R := by
    have := hCI hψ hz m1ψ (by rw [NsqV_zero_fun]; exact hR)
    simp only [hpt0, G1, shG_zero, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left m1ψ hCI0)
  have hF2A1 : ∀ i j, i + j + 2 ≤ max k 3 → ∀ x,
      (pD i j (fun x => G1 (ptV ψ x)) x) ^ 2 ≤ (K0 * CI + CS) * R := by
    intro i j hij x
    by_cases h : i + j + 2 ≤ k
    · refine (pD_sq_le hψ1T h x).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hF2A2 hK0, mul_nonneg hCS0 hR]
    · have := hCS hψ hz m3ψ (by rw [NsqV_zero_fun]; exact hR) i j (by omega) x
      simp only [hpt0, G1, shG_zero, pD_zero_fun', sub_zero] at this
      refine this.trans ?_
      nlinarith [mul_le_mul_of_nonneg_left m3ψ hCS0, mul_nonneg (mul_nonneg hK0 hCI0) hR]
  have hgT : ∀ {f : ℝ × ℝ → ℝ}, IsTest f → IsTest (Dv v f) := fun hf => by
    rw [hv]; exact hf.pD _ _
  have hg1 : ∀ {f : ℝ × ℝ → ℝ} {B : ℝ}, IsTest f → Nsq (max (k + 1) 3) δ f ≤ B →
      ∀ i j, i + j + max k 3 ≤ k + 1 → ∀ x,
        (wt δ x * pD i j (Dv v f) x) ^ 2 ≤ Csup δ * c2 * (ck' * B) := by
    intro f B hf hB i j hij x
    refine (wt_pD_sq_le (hgT hf) hδ (show i + j + 2 ≤ k' by omega) x).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCδ hc2)
    rw [hv]
    exact (Nsq_pD_le hf (show a0 + b0 + k' ≤ max (k + 1) 3 by omega) δ).trans
      (mul_le_mul_of_nonneg_left hB hck')
  have hg2 : ∀ {f : ℝ × ℝ → ℝ} {B : ℝ}, IsTest f → Nsq (k + 1) δ f ≤ B →
      Nsq k δ (Dv v f) ≤ ck * B := by
    intro f B hf hB
    rw [hv]
    exact (Nsq_pD_le hf (show a0 + b0 + k ≤ k + 1 by omega) δ).trans
      (mul_le_mul_of_nonneg_left hB hck)
  have hX : Nsq k δ (fun x => (G1 (ptV φ x) - G1 (ptV ψ x)) * Dv v (φ l) x) ≤ Q * D := by
    refine (Nsq_mul_le_split hFT (hgT (hφ l)) hδ (mul_nonneg (by positivity) hD0)
      (mul_nonneg (mul_nonneg hCδ hc2) (mul_nonneg hck' hR)) hFA1 hFA2 (hg1 (hφ l) hφl)
      (hg2 (hφ l) hφ1)).trans (le_of_eq ?_)
    rw [hQ]; ring
  have hZ : Nsq k δ (fun x => G1 (ptV ψ x) * Dv v (fun x => φ l x - ψ l x) x) ≤ Q * D := by
    refine (Nsq_mul_le_split hψ1T (hgT (hd l)) hδ (mul_nonneg (by positivity) hR)
      (mul_nonneg (mul_nonneg hCδ hc2) (mul_nonneg hck' hD0)) hF2A1 hF2A2 (hg1 (hd l) dl)
      (hg2 (hd l) dk1)).trans (le_of_eq ?_)
    rw [hQ]; ring
  have hY : Nsq k δ (fun x => c * Dv v (fun x => φ l x - ψ l x) x) ≤ c ^ 2 * ck * D := by
    rw [Nsq_const_mul (hgT (hd l)).smooth, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg2 (hd l) dk1) (sq_nonneg c)
  have hXT := isTest_mul hFT (hgT (hφ l))
  have hYT := (hgT (hd l)).const_mul c
  have hZT := isTest_mul hψ1T (hgT (hd l))
  have hXYT : IsTest (fun x => (G1 (ptV φ x) - G1 (ptV ψ x)) * Dv v (φ l) x +
      c * Dv v (fun x => φ l x - ψ l x) x) := hXT.add hYT
  have hTT : IsTest (termV G v φ ψ l) := hXYT.add hZT
  refine ⟨hTT, ?_⟩
  refine (Nsq_add_le hXYT hZT hδ k).trans ?_
  have h1 := Nsq_add_le hXT hYT hδ k
  have : Nsq k δ (fun x => (G1 (ptV φ x) - G1 (ptV ψ x)) * Dv v (φ l) x +
      c * Dv v (fun x => φ l x - ψ l x) x) ≤ 2 * (Q * D + c ^ 2 * ck * D) :=
    h1.trans (by gcongr)
  rw [show (6 * Q + 4 * c ^ 2 * ck) * D = 6 * (Q * D) + 4 * (c ^ 2 * ck * D) by ring]
  linarith

/-- **Composition with a smooth function of several variables, on bounded sets**: for `G`
smooth with `G 0 = 0`, every `k`, `δ ≥ 0` and `R`, there is `C` with
`‖G ∘ φ - G ∘ ψ‖²_{k,δ} ≤ C ∑_l ‖φ_l - ψ_l‖²_{max(k,3),δ}` for tuples of test functions with
`∑_l ‖φ_l‖²_{max(k,3),δ}, ∑_l ‖ψ_l‖²_{max(k,3),δ} ≤ R`. -/
theorem comp_lipV (k : ℕ) : ∀ {δ : ℝ}, 0 ≤ δ → ∀ {G : (ι → ℝ) → ℝ}, ContDiff ℝ ∞ G → G 0 = 0 →
    ∀ R : ℝ, ∃ C, 0 ≤ C ∧ ∀ {φ ψ : ι → ℝ × ℝ → ℝ}, (∀ l, IsTest (φ l)) →
      (∀ l, IsTest (ψ l)) → NsqV (max k 3) δ φ ≤ R → NsqV (max k 3) δ ψ ≤ R →
      Nsq k δ (fun x => G (ptV φ x) - G (ptV ψ x)) ≤
        C * NsqV (max k 3) δ (fun l x => φ l x - ψ l x) := by
  induction k with
  | zero =>
    intro δ hδ G hG hG0 R
    set R' := max R 0
    obtain ⟨L, -, hL, -⟩ := exists_lipV hG (Real.sqrt (K0 * R'))
    have hc : (0 : ℝ) ≤ (idx 0).card := Nat.cast_nonneg _
    refine ⟨(idx 0).card * L ^ 2, by positivity, fun {φ ψ} hφ hψ hRφ hRψ => ?_⟩
    have hφM := norm_ptV_le_of_NsqV hφ (by norm_num) hδ (hRφ.trans (le_max_left R 0))
    have hψM := norm_ptV_le_of_NsqV hψ (by norm_num) hδ (hRψ.trans (le_max_left R 0))
    have h1 := En_compV_le hφ hψ hδ hφM hψM hL
    have h2 : ∑ l, En δ (fun x => φ l x - ψ l x) ≤
        NsqV (max 0 3) δ (fun l x => φ l x - ψ l x) :=
      Finset.sum_le_sum fun l _ => En_le_Nsq (a := 0) (b := 0) (by norm_num) δ _
    calc Nsq 0 δ (fun x => G (ptV φ x) - G (ptV ψ x))
        ≤ (idx 0).card * En δ (fun x => G (ptV φ x) - G (ptV ψ x)) := Nsq_zero_le _ _
      _ ≤ (idx 0).card * (L ^ 2 * NsqV (max 0 3) δ (fun l x => φ l x - ψ l x)) := by
          gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg L))
      _ = (idx 0).card * L ^ 2 * NsqV (max 0 3) δ (fun l x => φ l x - ψ l x) := by ring
  | succ k ih =>
    intro δ hδ G hG hG0 R
    set R' := max R 0
    have hR' : 0 ≤ R' := le_max_right _ _
    choose CI hCI0 hCI using fun l => ih le_rfl (contDiff_shG hG l) (shG_zero G l) R'
    choose CS hCS0 hCS using fun l => comp_sup1V (contDiff_shG hG l) R'
    choose Cs hCs0 hCs using fun l => term_bound (k := k) hδ hG hR' (v := (1, 0)) (a0 := 1)
      (b0 := 0) rfl (fun _ => rfl) l (hCI0 l) (hCI l) (hCS0 l) (hCS l)
    choose Ct hCt0 hCt using fun l => term_bound (k := k) hδ hG hR' (v := (0, 1)) (a0 := 0)
      (b0 := 1) rfl (fun _ => rfl) l (hCI0 l) (hCI l) (hCS0 l) (hCS l)
    obtain ⟨L, -, hL, -⟩ := exists_lipV hG (Real.sqrt (K0 * R'))
    have hc : (0 : ℝ) ≤ (idx (k + 1)).card := Nat.cast_nonneg _
    set cι : ℝ := (Fintype.card ι : ℝ)
    have hcι : 0 ≤ cι := Nat.cast_nonneg _
    have hCs' : 0 ≤ ∑ l, Cs l := Finset.sum_nonneg fun l _ => hCs0 l
    have hCt' : 0 ≤ ∑ l, Ct l := Finset.sum_nonneg fun l _ => hCt0 l
    refine ⟨(idx (k + 1)).card * (L ^ 2 + cι * ∑ l, Cs l + cι * ∑ l, Ct l), by positivity,
      fun {φ ψ} hφ hψ hRφ hRψ => ?_⟩
    replace hRφ := hRφ.trans (le_max_left R 0)
    replace hRψ := hRψ.trans (le_max_left R 0)
    have hφM := norm_ptV_le_of_NsqV hφ (by omega) hδ hRφ
    have hψM := norm_ptV_le_of_NsqV hψ (by omega) hδ hRψ
    have hf : ContDiff ℝ ∞ (fun x => G (ptV φ x) - G (ptV ψ x)) :=
      (hG.comp (contDiff_ptV fun l => (hφ l).smooth)).sub
        (hG.comp (contDiff_ptV fun l => (hψ l).smooth))
    have h1 := En_compV_le hφ hψ hδ hφM hψM hL
    set D := NsqV (max (k + 1) 3) δ (fun l x => φ l x - ψ l x)
    have h2 : ∑ l, En δ (fun x => φ l x - ψ l x) ≤ D :=
      Finset.sum_le_sum fun l _ => En_le_Nsq (a := 0) (b := 0) (by omega) δ _
    have hD := NsqV_nonneg (max (k + 1) 3) δ (fun l x => φ l x - ψ l x)
    have hdir : ∀ (v : ℝ × ℝ) (Cv : ι → ℝ), (∀ l, IsTest (termV G v φ ψ l) ∧
        Nsq k δ (termV G v φ ψ l) ≤ Cv l * D) →
        Nsq k δ (Dv v (fun x => G (ptV φ x) - G (ptV ψ x))) ≤ cι * ∑ l, Cv l * D := by
      intro v Cv hCv
      rw [Dv_compV_sub hG hφ hψ v]
      refine (Nsq_sum_le Finset.univ (fun l => (hCv l).1) hδ k).trans ?_
      rw [Finset.card_univ]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => (hCv l).2) hcι
    have hs := hdir (1, 0) Cs fun l => hCs l hφ hψ hRφ hRψ
    have ht := hdir (0, 1) Ct fun l => hCt l hφ hψ hRφ hRψ
    rw [← Finset.sum_mul] at hs ht
    calc Nsq (k + 1) δ (fun x => G (ptV φ x) - G (ptV ψ x))
        ≤ (idx (k + 1)).card * (En δ (fun x => G (ptV φ x) - G (ptV ψ x)) +
            Nsq k δ (Ds (fun x => G (ptV φ x) - G (ptV ψ x))) +
            Nsq k δ (Dt (fun x => G (ptV φ x) - G (ptV ψ x)))) := Nsq_succ_le hf k δ
      _ ≤ (idx (k + 1)).card * (L ^ 2 * D + cι * ((∑ l, Cs l) * D) +
            cι * ((∑ l, Ct l) * D)) := by
          gcongr
          · exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg L))
          · exact hs
          · exact ht
      _ = (idx (k + 1)).card * (L ^ 2 + cι * ∑ l, Cs l + cι * ∑ l, Ct l) * D := by ring

/-- **The bound on bounded sets**: `‖G ∘ φ‖²_{k,δ} ≤ C ∑_l ‖φ_l‖²_{max(k,3),δ}` if
`∑_l ‖φ_l‖²_{max(k,3),δ} ≤ R`. -/
theorem comp_bddV (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G)
    (hG0 : G 0 = 0) (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {φ : ι → ℝ × ℝ → ℝ}, (∀ l, IsTest (φ l)) →
      NsqV (max k 3) δ φ ≤ R → Nsq k δ (fun x => G (ptV φ x)) ≤ C * NsqV (max k 3) δ φ := by
  obtain ⟨C, hC0, hC⟩ := comp_lipV k hδ hG hG0 (max R 0)
  refine ⟨C, hC0, fun {φ} hφ hR => ?_⟩
  have := hC hφ (fun _ => isTest_zero) (hR.trans (le_max_left _ _))
    (by rw [NsqV_zero_fun]; exact le_max_right _ _)
  have hpt0 : ∀ x, ptV (fun (_ : ι) (_ : ℝ × ℝ) => (0 : ℝ)) x = 0 := fun x => rfl
  simpa [hpt0, hG0] using this

end GWMemoir.NcAny
