import GWMemoir.P1NN51
import GWMemoir.Glue257WFlat

/-!
# Two ghost-bubble charts of one stratum: exponential decay of corrections in the neck

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.1, (5.4)–(5.5)
(the normal form of the embeddings of Theorem 2.57), as needed for the neck maps of the
transition between the ghost-bubble charts `N_s(c)`, `N_s(c')` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`
(Lemmas 3.14–3.17).

The normal form asks that every derivative of the correction `r(p, z)` decays like `e^{−ε s}`
on the half-cylinder `s = Re z ≥ 0`.  Here are the rules used to check this for the corrections
of `GWMemoir.P1NN51`: decaying functions are stable under multiplication by functions with
bounded derivatives (`p1nc_lf_dec_mul`), under sums, and under composition with a function
`G` with `G(0) = 0` and bounded derivatives (`p1nc_lf_dec_comp`, by the Faà di Bruno bound with
the decaying inner derivatives).

## Main results

* `p1ncLfDec S ε f`: `f` is `C^∞` and, for each order `k`, `‖D^k f(p, z)‖ ≤ C e^{−ε Re z}` for
  `p ∈ S` and `Re z ≥ 0`; `p1ncLfBdd S f`: `f` is `C^∞` with bounded derivatives on `S`.
* `p1nc_lf_dec_mul`, `p1nc_lf_dec_add`, `p1nc_lf_dec_sub`, `p1nc_lf_dec_mono`,
  **`p1nc_lf_dec_comp`**.
* `p1nc_lf_bdd_of_compact`: compactly supported smooth functions have bounded derivatives.
* `p1nc_lf_dec_Ep`: `e^{−2π(z + 1)}` times a bounded function of `Re z` decays with the rate `2π`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Nat
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

open Neck.Trans257 (glw257_mul_le glw257_comp_le glw257_comp_clm_le glw257_iter_of_ev)

/-! ## 1. The two predicates -/

section Pred

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- `f` is `C^∞` with bounded derivatives of every order on `S`. -/
def p1ncLfBdd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set X) (f : X → F) :
    Prop :=
  ContDiff ℝ ∞ f ∧ ∀ k : ℕ, ∃ C, 0 ≤ C ∧ ∀ x ∈ S, ‖iteratedFDeriv ℝ k f x‖ ≤ C

/-- **Exponential decay of all derivatives** on the half-cylinder `Re z ≥ 0`, uniformly for
`p ∈ S`, with the rate `ε`. -/
def p1ncLfDec (S : Set P) (ε : ℝ) (f : P × ℂ → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ k : ℕ, ∃ C, 0 ≤ C ∧ ∀ p ∈ S, ∀ z : ℂ, 0 ≤ z.re →
    ‖iteratedFDeriv ℝ k f (p, z)‖ ≤ C * Real.exp (-(ε * z.re))

/-- The half-cylinder over `S`. -/
def p1ncLfHalf (S : Set P) : Set (P × ℂ) := {q | q.1 ∈ S ∧ 0 ≤ q.2.re}

lemma p1nc_lf_le_inf (n : ℕ) : ((n : ℕ∞) : WithTop ℕ∞) ≤ (((⊤ : ℕ∞)) : WithTop ℕ∞) :=
  GWMemoir.Comp51.le_inf_nat n

/-- Bounds for all orders up to `n` at once. -/
lemma p1nc_lf_unif {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set X} {f : X → F}
    {g : X → ℝ} (h : ∀ k : ℕ, ∃ C, 0 ≤ C ∧ ∀ x ∈ S, ‖iteratedFDeriv ℝ k f x‖ ≤ C * g x)
    (hg : ∀ x ∈ S, 0 ≤ g x) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ S, ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ C * g x := by
  choose C hC0 hC using h
  refine ⟨∑ i ∈ Finset.range (n + 1), C i, Finset.sum_nonneg fun i _ => hC0 i,
    fun x hx i hi => (hC i x hx).trans (mul_le_mul_of_nonneg_right ?_ (hg x hx))⟩
  exact Finset.single_le_sum (f := C) (fun j _ => hC0 j) (Finset.mem_range.2 (by omega))

lemma p1nc_lf_bdd_unif {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set X}
    {f : X → F} (h : p1ncLfBdd S f) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ S, ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := p1nc_lf_unif (g := fun _ => (1 : ℝ))
    (fun k => by obtain ⟨C, h0, h1⟩ := h.2 k; exact ⟨C, h0, fun x hx => by simpa using h1 x hx⟩)
    (fun _ _ => zero_le_one) n
  exact ⟨C, hC0, fun x hx i hi => by simpa using hC x hx i hi⟩

lemma p1nc_lf_dec_unif {S : Set P} {ε : ℝ} {f : P × ℂ → ℂ} (h : p1ncLfDec S ε f) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ S, ∀ z : ℂ, 0 ≤ z.re → ∀ i ≤ n,
      ‖iteratedFDeriv ℝ i f (p, z)‖ ≤ C * Real.exp (-(ε * z.re)) := by
  obtain ⟨C, hC0, hC⟩ := p1nc_lf_unif (S := p1ncLfHalf S)
    (g := fun q : P × ℂ => Real.exp (-(ε * q.2.re)))
    (fun k => by
      obtain ⟨C, h0, h1⟩ := h.2 k
      exact ⟨C, h0, fun q hq => h1 q.1 hq.1 q.2 hq.2⟩)
    (fun _ _ => (Real.exp_pos _).le) n
  exact ⟨C, hC0, fun p hp z hz i hi => hC (p, z) ⟨hp, hz⟩ i hi⟩

/-- **Compactly supported smooth functions have bounded derivatives.** -/
lemma p1nc_lf_bdd_of_compact {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (S : Set X) : p1ncLfBdd S f := by
  refine ⟨hf, fun k => ?_⟩
  obtain ⟨C, hC⟩ := (hf.continuous_iteratedFDeriv (p1nc_lf_le_inf k)).bounded_above_of_compact_support
    (hs.iteratedFDeriv k)
  exact ⟨max C 0, le_max_right _ _, fun x _ => (hC x).trans (le_max_left _ _)⟩

lemma p1nc_lf_bdd_mono {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {S S' : Set X}
    {f : X → F} (h : p1ncLfBdd S f) (hS : S' ⊆ S) : p1ncLfBdd S' f :=
  ⟨h.1, fun k => by obtain ⟨C, h0, h1⟩ := h.2 k; exact ⟨C, h0, fun x hx => h1 x (hS hx)⟩⟩

lemma p1nc_lf_dec_mono_set {S S' : Set P} {ε : ℝ} {f : P × ℂ → ℂ} (h : p1ncLfDec S ε f)
    (hS : S' ⊆ S) : p1ncLfDec S' ε f :=
  ⟨h.1, fun k => by
    obtain ⟨C, h0, h1⟩ := h.2 k; exact ⟨C, h0, fun p hp z hz => h1 p (hS hp) z hz⟩⟩

/-- A smaller rate. -/
lemma p1nc_lf_dec_mono {S : Set P} {ε ε' : ℝ} {f : P × ℂ → ℂ} (h : p1ncLfDec S ε f)
    (hε : ε' ≤ ε) : p1ncLfDec S ε' f := by
  refine ⟨h.1, fun k => ?_⟩
  obtain ⟨C, h0, h1⟩ := h.2 k
  refine ⟨C, h0, fun p hp z hz => (h1 p hp z hz).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h0)⟩
  nlinarith

end Pred

/-! ## 2. Bounded functions -/

section Bdd

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **A coefficient `κ(p)`** is bounded on the half-cylinder over `S`. -/
lemma p1nc_lf_bdd_fst {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set P}
    {κ : P → F} (h : p1ncLfBdd S κ) : p1ncLfBdd (p1ncLfHalf S) (fun q : P × ℂ => κ q.1) := by
  refine ⟨h.1.comp contDiff_fst, fun k => ?_⟩
  obtain ⟨C, h0, h1⟩ := h.2 k
  refine ⟨C, h0, fun q hq => ?_⟩
  have e : (fun q : P × ℂ => κ q.1) = κ ∘ ContinuousLinearMap.fst ℝ P ℂ := rfl
  rw [e]
  exact (glw257_comp_clm_le h.1 _ (ContinuousLinearMap.norm_fst_le ℝ P ℂ) q k).trans (h1 q.1 hq.1)

/-- **A function of `z`** bounded on `ℂ` is bounded on the half-cylinder. -/
lemma p1nc_lf_bdd_snd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℂ → F}
    (h : p1ncLfBdd univ g) (T : Set (P × ℂ)) : p1ncLfBdd T (fun q : P × ℂ => g q.2) := by
  refine ⟨h.1.comp contDiff_snd, fun k => ?_⟩
  obtain ⟨C, h0, h1⟩ := h.2 k
  refine ⟨C, h0, fun q _ => ?_⟩
  have e : (fun q : P × ℂ => g q.2) = g ∘ ContinuousLinearMap.snd ℝ P ℂ := rfl
  rw [e]
  exact (glw257_comp_clm_le h.1 _ (ContinuousLinearMap.norm_snd_le ℝ P ℂ) q k).trans (h1 q.2 (mem_univ _))

lemma p1nc_lf_bdd_mul {S : Set X} {f g : X → ℂ} (hf : p1ncLfBdd S f) (hg : p1ncLfBdd S g) :
    p1ncLfBdd S (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun k => ?_⟩
  obtain ⟨A, hA0, hA⟩ := p1nc_lf_bdd_unif hf k
  obtain ⟨B, hB0, hB⟩ := p1nc_lf_bdd_unif hg k
  exact ⟨2 ^ k * A * B, by positivity, fun x hx =>
    glw257_mul_le hf.1 hg.1 x k (hA x hx) (hB x hx) k le_rfl⟩

lemma p1nc_lf_bdd_const (c : ℂ) (S : Set X) : p1ncLfBdd S (fun _ : X => c) := by
  refine ⟨contDiff_const, fun k => ⟨‖c‖, norm_nonneg _, fun x _ => ?_⟩⟩
  exact Neck.Trans257.glw257_iter_const_le c x k

/-- `ℝ`-valued functions as `ℂ`-valued ones. -/
lemma p1nc_lf_bdd_ofReal {S : Set X} {f : X → ℝ} (hf : p1ncLfBdd S f) :
    p1ncLfBdd S (fun x => (f x : ℂ)) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp hf.1, fun k => ?_⟩
  obtain ⟨C, h0, h1⟩ := hf.2 k
  refine ⟨C, h0, fun x hx => ?_⟩
  have e : (fun x => (f x : ℂ)) = Complex.ofRealLI ∘ f := rfl
  rw [e, LinearIsometry.norm_iteratedFDeriv_comp_left _ hf.1.contDiffAt (p1nc_lf_le_inf k)]
  exact h1 x hx

end Bdd

/-! ## 3. Decay under products, sums and compositions -/

section Dec

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Bounded times decaying is decaying.** -/
theorem p1nc_lf_dec_mul {S : Set P} {ε : ℝ} {g f : P × ℂ → ℂ}
    (hg : p1ncLfBdd (p1ncLfHalf S) g) (hf : p1ncLfDec S ε f) :
    p1ncLfDec S ε (fun q => g q * f q) := by
  refine ⟨hg.1.mul hf.1, fun k => ?_⟩
  obtain ⟨A, hA0, hA⟩ := p1nc_lf_bdd_unif hg k
  obtain ⟨B, hB0, hB⟩ := p1nc_lf_dec_unif hf k
  refine ⟨2 ^ k * A * B, by positivity, fun p hp z hz => ?_⟩
  have := glw257_mul_le hg.1 hf.1 (p, z) k (hA (p, z) ⟨hp, hz⟩) (hB p hp z hz) k le_rfl
  calc _ ≤ 2 ^ k * A * (B * Real.exp (-(ε * z.re))) := this
    _ = _ := by ring

lemma p1nc_lf_dec_add {S : Set P} {ε : ℝ} {f g : P × ℂ → ℂ} (hf : p1ncLfDec S ε f)
    (hg : p1ncLfDec S ε g) : p1ncLfDec S ε (fun q => f q + g q) := by
  refine ⟨hf.1.add hg.1, fun k => ?_⟩
  obtain ⟨A, hA0, hA⟩ := hf.2 k
  obtain ⟨B, hB0, hB⟩ := hg.2 k
  refine ⟨A + B, by positivity, fun p hp z hz => ?_⟩
  have e : (fun q => f q + g q) = f + g := rfl
  rw [e, iteratedFDeriv_add_apply (hf.1.contDiffAt.of_le (p1nc_lf_le_inf k))
    (hg.1.contDiffAt.of_le (p1nc_lf_le_inf k))]
  refine (norm_add_le _ _).trans ?_
  linarith [hA p hp z hz, hB p hp z hz]

lemma p1nc_lf_dec_neg {S : Set P} {ε : ℝ} {f : P × ℂ → ℂ} (hf : p1ncLfDec S ε f) :
    p1ncLfDec S ε (fun q => -f q) := by
  refine ⟨hf.1.neg, fun k => ?_⟩
  obtain ⟨A, hA0, hA⟩ := hf.2 k
  refine ⟨A, hA0, fun p hp z hz => ?_⟩
  have e : (fun q => -f q) = -f := rfl
  rw [e, iteratedFDeriv_neg_apply, norm_neg]
  exact hA p hp z hz

lemma p1nc_lf_dec_sub {S : Set P} {ε : ℝ} {f g : P × ℂ → ℂ} (hf : p1ncLfDec S ε f)
    (hg : p1ncLfDec S ε g) : p1ncLfDec S ε (fun q => f q - g q) := by
  have := p1nc_lf_dec_add hf (p1nc_lf_dec_neg hg)
  simpa [sub_eq_add_neg] using this

/-- **Composition with a function vanishing at `0`.** For `G` with `G(0) = 0` and bounded
derivatives on `ℂ` and `y` decaying with the rate `ε ≥ 0`, `G ∘ y` decays with the rate `ε`:
for `k = 0` by the mean value inequality, for `k ≥ 1` by the Faà di Bruno bound with
`D = M e^{−ε Re z/k}`. -/
theorem p1nc_lf_dec_comp {S : Set P} {ε : ℝ} (hε : 0 ≤ ε) {G : ℂ → ℂ} (hG : p1ncLfBdd univ G)
    (hG0 : G 0 = 0) {y : P × ℂ → ℂ} (hy : p1ncLfDec S ε y) : p1ncLfDec S ε (G ∘ y) := by
  refine ⟨hG.1.comp hy.1, fun k => ?_⟩
  obtain ⟨Cg, hCg0, hCg⟩ := p1nc_lf_bdd_unif hG (max k 1)
  obtain ⟨Cy, hCy0, hCy⟩ := p1nc_lf_dec_unif hy k
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    refine ⟨Cg * Cy, by positivity, fun p hp z hz => ?_⟩
    rw [norm_iteratedFDeriv_zero, Function.comp_apply]
    have hd : ∀ u ∈ (univ : Set ℂ), ‖fderiv ℝ G u‖ ≤ Cg := fun u _ => by
      rw [← norm_iteratedFDeriv_one]; exact hCg u (mem_univ _) 1 (le_max_right _ _)
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => (hG.1.differentiable (by simp)) u) hd convex_univ (mem_univ 0)
      (mem_univ (y (p, z)))
    rw [hG0, sub_zero, sub_zero] at hmv
    have hy0 := hCy p hp z hz 0 le_rfl
    rw [norm_iteratedFDeriv_zero] at hy0
    calc ‖G (y (p, z))‖ ≤ Cg * ‖y (p, z)‖ := hmv
      _ ≤ Cg * (Cy * Real.exp (-(ε * z.re))) := mul_le_mul_of_nonneg_left hy0 hCg0
      _ = _ := by ring
  · set M := max Cy 1 with hMdef
    have hM1 : 1 ≤ M := le_max_right _ _
    refine ⟨k ! * Cg * M ^ k, by positivity, fun p hp z hz => ?_⟩
    have hk : (0 : ℝ) < k := by exact_mod_cast hkpos
    set D := M * Real.exp (-(ε * z.re) / k) with hD
    have hεs : 0 ≤ ε * z.re := mul_nonneg hε hz
    have hDi : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i y (p, z)‖ ≤ D ^ i := by
      intro i h1 h2
      refine (hCy p hp z hz i h2).trans ?_
      rw [hD, mul_pow, ← Real.exp_nat_mul]
      refine mul_le_mul ((le_max_left _ _).trans (le_self_pow₀ hM1 (by omega)))
        (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
      have hi : (i : ℝ) ≤ k := by exact_mod_cast h2
      have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast h1
      rw [mul_div_assoc', le_div_iff₀ hk]
      nlinarith
    have hC : ∀ i, i ≤ k → ‖iteratedFDeriv ℝ i G (y (p, z))‖ ≤ Cg := fun i hi =>
      hCg _ (mem_univ _) i (hi.trans (le_max_left _ _))
    have h := norm_iteratedFDeriv_comp_le hG.1 hy.1 (p1nc_lf_le_inf k) (p, z) hC hDi
    refine h.trans (le_of_eq ?_)
    rw [hD, mul_pow, ← Real.exp_nat_mul]
    have : (k : ℝ) * (-(ε * z.re) / k) = -(ε * z.re) := by field_simp
    rw [this]; ring

end Dec

/-! ## 4. The decaying exponential -/

section Exp

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma p1nc_lf_Ep_eq : p1ncLfEp = fun w => Complex.exp (-2 * Real.pi) *
    Complex.exp ((-2 * Real.pi : ℂ) * w) := by
  funext w
  rw [p1ncLfEp, ← Complex.exp_add]
  ring_nf

lemma p1nc_lf_norm_2pi : ‖(-2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
  rw [show (-2 * Real.pi : ℂ) = ((-2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_neg (by nlinarith [Real.pi_pos])]
  ring

/-- **The derivatives of `E₊`**: `‖D^i E₊(z)‖ ≤ (2π)^i e^{−2π Re z}`. -/
lemma p1nc_lf_iter_Ep (i : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ i p1ncLfEp z‖ ≤ (2 * Real.pi) ^ i * Real.exp (-(2 * Real.pi * z.re)) := by
  have hc : ContDiffAt ℂ i p1ncLfEp z := by
    rw [p1nc_lf_Ep_eq]
    exact (contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffAt
  rw [← hc.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    p1nc_lf_Ep_eq, iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul, norm_mul,
    norm_mul, norm_pow, p1nc_lf_norm_2pi, Complex.norm_exp, Complex.norm_exp]
  have e1 : (-2 * Real.pi : ℂ).re = -2 * Real.pi := by simp
  have e2 : ((-2 * Real.pi : ℂ) * z).re = -2 * Real.pi * z.re := by simp
  rw [e1, e2]
  have h1 : Real.exp (-2 * Real.pi) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have h2 : 0 ≤ (2 * Real.pi) ^ i * Real.exp (-2 * Real.pi * z.re) := by positivity
  calc Real.exp (-2 * Real.pi) * ((2 * Real.pi) ^ i * Real.exp (-2 * Real.pi * z.re))
      ≤ 1 * ((2 * Real.pi) ^ i * Real.exp (-2 * Real.pi * z.re)) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = _ := by rw [one_mul]; ring_nf

lemma p1nc_lf_contDiff_Ep' : ContDiff ℝ ∞ p1ncLfEp := p1nc_lf_contDiff_Ep

/-- **`E₊(z)` decays with the rate `2π`.** -/
lemma p1nc_lf_dec_Ep0 (S : Set P) : p1ncLfDec S (2 * Real.pi) (fun q : P × ℂ => p1ncLfEp q.2) := by
  refine ⟨p1nc_lf_contDiff_Ep.comp contDiff_snd, fun k => ⟨(2 * Real.pi) ^ k, by positivity,
    fun p _ z _ => ?_⟩⟩
  have e : (fun q : P × ℂ => p1ncLfEp q.2) = p1ncLfEp ∘ ContinuousLinearMap.snd ℝ P ℂ := rfl
  rw [e]
  exact (glw257_comp_clm_le p1nc_lf_contDiff_Ep _ (ContinuousLinearMap.norm_snd_le ℝ P ℂ) (p, z) k).trans
    (p1nc_lf_iter_Ep k z)

/-- **`E₊(z)` times a bounded function of `z` decays with the rate `2π`.** -/
lemma p1nc_lf_dec_Ep (S : Set P) {χ : ℂ → ℂ} (hχ : p1ncLfBdd univ χ) :
    p1ncLfDec S (2 * Real.pi) (fun q : P × ℂ => χ q.2 * p1ncLfEp q.2) :=
  p1nc_lf_dec_mul (p1nc_lf_bdd_snd hχ _) (p1nc_lf_dec_Ep0 S)

end Exp

end GWMemoir
