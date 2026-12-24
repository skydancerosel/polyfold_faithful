import GWMemoir.General.HalfCylinderExtension

/-!
# Bounds and uniform convergence of all partial derivatives up to a given order

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.1, the estimates
(5.12)–(5.20) for `u ∘ φ`.  This file contains the calculus of the derivatives `∂_s^i ∂_t^j`,
`i + j ≤ n`, on an open set `U` of the `(s, t)`-plane.

* `JetDom U n M f`: `f` and its partial derivatives up to order `n` are bounded on `U` by the
  function `M`; `JetDom.add`, `JetDom.mul`, `JetDom.pD`.
* `jetSum n V`: the sum of the absolute values of the derivatives of `V` up to order `n`;
  `jetSum_le`: it is bounded by the sum over `pD a b`, `a + b ≤ n`.
* **`JetDom.comp`**: `|∂^α (h · V ∘ ψ)| ≤ K M (∑_{|β| ≤ n} |∂^β V|) ∘ ψ`, with `K` depending only on
  `n` and on a bound of the derivatives of `ψ` (the chain rule (5.12)).
* `BddSmooth V`: smooth with all partial derivatives bounded.
* `JetConv U n f g`: uniform convergence on `U` of `f_k` to `g` with all partial derivatives up to
  order `n`; `JetConv.add`, `JetConv.mul`, **`JetConv.comp`**.
* `reOf c h x = Re (c h(s + it))`; **`jetDom_reOf`**: bounds of the complex derivatives of a
  holomorphic function bound all partial derivatives.
-/

set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {U : Set (ℝ × ℝ)} {n : ℕ}

/-! ## 1. Bounds -/

/-- `f` and all its partial derivatives up to order `n` are bounded by `M` on `U`. -/
def JetDom (U : Set (ℝ × ℝ)) : ℕ → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → Prop
  | 0, M, f => ∀ x ∈ U, |f x| ≤ M x
  | n + 1, M, f => (∀ x ∈ U, |f x| ≤ M x) ∧ JetDom U n M (Ds f) ∧ JetDom U n M (Dt f)

namespace JetDom

variable {M N : ℝ × ℝ → ℝ} {f g : ℝ × ℝ → ℝ}

lemma le (h : JetDom U n M f) {x : ℝ × ℝ} (hx : x ∈ U) : |f x| ≤ M x := by
  cases n with
  | zero => exact h x hx
  | succ n => exact h.1 x hx

lemma pred (h : JetDom U (n + 1) M f) : JetDom U n M f := by
  induction n generalizing f with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1, ih h.2.1, ih h.2.2⟩

lemma of_le {m : ℕ} (h : JetDom U n M f) (hmn : m ≤ n) : JetDom U m M f := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih h.pred

lemma mono (h : JetDom U n M f) (hMN : ∀ x ∈ U, M x ≤ N x) : JetDom U n N f := by
  induction n generalizing f with
  | zero => exact fun x hx => (h x hx).trans (hMN x hx)
  | succ n ih => exact ⟨fun x hx => (h.1 x hx).trans (hMN x hx), ih h.2.1, ih h.2.2⟩

lemma subset {U' : Set (ℝ × ℝ)} (h : JetDom U n M f) (hU : U' ⊆ U) : JetDom U' n M f := by
  induction n generalizing f with
  | zero => exact fun x hx => h x (hU hx)
  | succ n ih => exact ⟨fun x hx => h.1 x (hU hx), ih h.2.1, ih h.2.2⟩

lemma congr (hU : IsOpen U) (h : JetDom U n M f) (hfg : EqOn f g U) : JetDom U n M g := by
  induction n generalizing f g with
  | zero => exact fun x hx => by rw [← hfg hx]; exact h x hx
  | succ n ih => exact ⟨fun x hx => by rw [← hfg hx]; exact h.1 x hx,
      ih h.2.1 (Ds_congr hU hfg), ih h.2.2 (Dt_congr hU hfg)⟩

lemma iterate_Dt {m : ℕ} : ∀ {b : ℕ} {f : ℝ × ℝ → ℝ}, JetDom U (m + b) M f →
    JetDom U m M (Dt^[b] f)
  | 0, _, h => h
  | b + 1, f, h => by
    rw [Function.iterate_succ_apply]
    exact iterate_Dt (b := b) h.2.2

lemma iterate_Ds {m : ℕ} : ∀ {a : ℕ} {f : ℝ × ℝ → ℝ}, JetDom U (m + a) M f →
    JetDom U m M (Ds^[a] f)
  | 0, _, h => h
  | a + 1, f, h => by
    rw [Function.iterate_succ_apply]
    exact iterate_Ds (a := a) h.2.1

/-- The bound for the derivatives `∂_s^a ∂_t^b`. -/
lemma pD (h : JetDom U n M f) {a b : ℕ} (hab : a + b ≤ n) {x : ℝ × ℝ} (hx : x ∈ U) :
    |CylinderSobolev.pD a b f x| ≤ M x := by
  have h1 : JetDom U ((0 + a) + b) M f := h.of_le (by omega)
  exact (iterate_Ds (iterate_Dt h1)) x hx

/-- A function vanishing on the open set `U`. -/
lemma of_zero (hU : IsOpen U) (hM : ∀ x ∈ U, 0 ≤ M x) (hf : ∀ x ∈ U, f x = 0) :
    JetDom U n M f := by
  have hz : ∀ n, JetDom U n M fun _ => 0 := fun n => by
    induction n with
    | zero => exact fun x hx => by simpa using hM x hx
    | succ n ih =>
      have e1 : Ds (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := by funext x; simp [Ds]
      have e2 : Dt (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := by funext x; simp [Dt]
      exact ⟨fun x hx => by simpa using hM x hx, by rw [e1]; exact ih, by rw [e2]; exact ih⟩
  exact (hz n).congr hU fun x hx => (hf x hx).symm

/-- Bounds on two open sets give a bound on the union. -/
lemma union {U' : Set (ℝ × ℝ)} (h : JetDom U n M f) (h' : JetDom U' n M f) :
    JetDom (U ∪ U') n M f := by
  induction n generalizing f with
  | zero => exact fun x hx => hx.elim (h x) (h' x)
  | succ n ih => exact ⟨fun x hx => hx.elim (h.1 x) (h'.1 x), ih h.2.1 h'.2.1, ih h.2.2 h'.2.2⟩

end JetDom

section Rules

variable {f g : ℝ × ℝ → ℝ}

lemma diffAt (hU : IsOpen U) (h : ContDiffOn ℝ ∞ f U) {x : ℝ × ℝ} (hx : x ∈ U) :
    DifferentiableAt ℝ f x := (h.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

lemma Ds_add_on (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    EqOn (Ds fun x => f x + g x) (fun x => Ds f x + Ds g x) U := fun x hx => by
  simp only [Ds]; rw [fderiv_fun_add (diffAt hU hf hx) (diffAt hU hg hx)]; rfl

lemma Dt_add_on (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    EqOn (Dt fun x => f x + g x) (fun x => Dt f x + Dt g x) U := fun x hx => by
  simp only [Dt]; rw [fderiv_fun_add (diffAt hU hf hx) (diffAt hU hg hx)]; rfl

lemma Ds_mul_on (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    EqOn (Ds fun x => f x * g x) (fun x => Ds f x * g x + f x * Ds g x) U := fun x hx => by
  simp only [Ds]
  rw [fderiv_fun_mul (diffAt hU hf hx) (diffAt hU hg hx)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring

lemma Dt_mul_on (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    EqOn (Dt fun x => f x * g x) (fun x => Dt f x * g x + f x * Dt g x) U := fun x hx => by
  simp only [Dt]
  rw [fderiv_fun_mul (diffAt hU hf hx) (diffAt hU hg hx)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring

/-- The chain rule for `V ∘ ψ`, `ψ = (ψ₁, ψ₂)`. -/
lemma fderiv_comp_pair (hU : IsOpen U) {ψ₁ ψ₂ : ℝ × ℝ → ℝ} (h1 : ContDiffOn ℝ ∞ ψ₁ U)
    (h2 : ContDiffOn ℝ ∞ ψ₂ U) {V : ℝ × ℝ → ℝ} (hV : ContDiff ℝ ∞ V) {x : ℝ × ℝ} (hx : x ∈ U)
    (v : ℝ × ℝ) : fderiv ℝ (fun x => V (ψ₁ x, ψ₂ x)) x v =
      fderiv ℝ ψ₁ x v * Ds V (ψ₁ x, ψ₂ x) + fderiv ℝ ψ₂ x v * Dt V (ψ₁ x, ψ₂ x) := by
  have hψ : HasFDerivAt (fun x => (ψ₁ x, ψ₂ x)) ((fderiv ℝ ψ₁ x).prod (fderiv ℝ ψ₂ x)) x :=
    (diffAt hU h1 hx).hasFDerivAt.prodMk (diffAt hU h2 hx).hasFDerivAt
  have hVd : HasFDerivAt V (fderiv ℝ V (ψ₁ x, ψ₂ x)) (ψ₁ x, ψ₂ x) :=
    ((hV.differentiable (by simp)) _).hasFDerivAt
  rw [show (fun x => V (ψ₁ x, ψ₂ x)) = V ∘ fun x => (ψ₁ x, ψ₂ x) from rfl,
    (hVd.comp x hψ).fderiv]
  have e : (fderiv ℝ ψ₁ x v, fderiv ℝ ψ₂ x v) =
      fderiv ℝ ψ₁ x v • ((1 : ℝ), (0 : ℝ)) + fderiv ℝ ψ₂ x v • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, e, map_add, map_smul,
    map_smul]
  rfl

lemma Ds_comp_on (hU : IsOpen U) {ψ₁ ψ₂ : ℝ × ℝ → ℝ} (h1 : ContDiffOn ℝ ∞ ψ₁ U)
    (h2 : ContDiffOn ℝ ∞ ψ₂ U) {V : ℝ × ℝ → ℝ} (hV : ContDiff ℝ ∞ V) :
    EqOn (Ds fun x => V (ψ₁ x, ψ₂ x)) (fun x => Ds ψ₁ x * Ds V (ψ₁ x, ψ₂ x) +
      Ds ψ₂ x * Dt V (ψ₁ x, ψ₂ x)) U := fun _ hx => fderiv_comp_pair hU h1 h2 hV hx _

lemma Dt_comp_on (hU : IsOpen U) {ψ₁ ψ₂ : ℝ × ℝ → ℝ} (h1 : ContDiffOn ℝ ∞ ψ₁ U)
    (h2 : ContDiffOn ℝ ∞ ψ₂ U) {V : ℝ × ℝ → ℝ} (hV : ContDiff ℝ ∞ V) :
    EqOn (Dt fun x => V (ψ₁ x, ψ₂ x)) (fun x => Dt ψ₁ x * Ds V (ψ₁ x, ψ₂ x) +
      Dt ψ₂ x * Dt V (ψ₁ x, ψ₂ x)) U := fun _ hx => fderiv_comp_pair hU h1 h2 hV hx _

lemma contDiffOn_comp_pair {ψ₁ ψ₂ : ℝ × ℝ → ℝ} (h1 : ContDiffOn ℝ ∞ ψ₁ U)
    (h2 : ContDiffOn ℝ ∞ ψ₂ U) {V : ℝ × ℝ → ℝ} (hV : ContDiff ℝ ∞ V) :
    ContDiffOn ℝ ∞ (fun x => V (ψ₁ x, ψ₂ x)) U := hV.comp_contDiffOn (h1.prodMk h2)

end Rules

namespace JetDom

variable {M N : ℝ × ℝ → ℝ} {f g : ℝ × ℝ → ℝ}

lemma add (hU : IsOpen U) (hfs : ContDiffOn ℝ ∞ f U) (hgs : ContDiffOn ℝ ∞ g U)
    (hf : JetDom U n M f) (hg : JetDom U n N g) :
    JetDom U n (fun x => M x + N x) fun x => f x + g x := by
  induction n generalizing f g with
  | zero => exact fun x hx => (abs_add_le _ _).trans (add_le_add (hf x hx) (hg x hx))
  | succ n ih =>
    exact ⟨fun x hx => (abs_add_le _ _).trans (add_le_add (hf.1 x hx) (hg.1 x hx)),
      (ih (contDiffOn_Ds hU hfs) (contDiffOn_Ds hU hgs) hf.2.1 hg.2.1).congr hU
        (Ds_add_on hU hfs hgs).symm,
      (ih (contDiffOn_Dt hU hfs) (contDiffOn_Dt hU hgs) hf.2.2 hg.2.2).congr hU
        (Dt_add_on hU hfs hgs).symm⟩

lemma mul (hU : IsOpen U) (hfs : ContDiffOn ℝ ∞ f U) (hgs : ContDiffOn ℝ ∞ g U)
    (hf : JetDom U n M f) (hg : JetDom U n N g) :
    JetDom U n (fun x => 2 ^ n * (M x * N x)) fun x => f x * g x := by
  have h0 : ∀ x ∈ U, |f x * g x| ≤ M x * N x := fun x hx => by
    rw [abs_mul]
    exact mul_le_mul (hf.le hx) (hg.le hx) (abs_nonneg _) ((abs_nonneg _).trans (hf.le hx))
  induction n generalizing f g with
  | zero => exact fun x hx => by simpa using h0 x hx
  | succ n ih =>
    have hMN : ∀ x ∈ U, 0 ≤ M x * N x := fun x hx => (abs_nonneg _).trans (h0 x hx)
    have h0' : ∀ {f g : ℝ × ℝ → ℝ}, JetDom U n M f → JetDom U n N g →
        ∀ x ∈ U, |f x * g x| ≤ M x * N x := fun {f g} hf hg x hx => by
      rw [abs_mul]
      exact mul_le_mul (hf.le hx) (hg.le hx) (abs_nonneg _) ((abs_nonneg _).trans (hf.le hx))
    have key : ∀ {f' g' : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ f' U → ContDiffOn ℝ ∞ g' U →
        JetDom U n M f' → JetDom U n N g' →
        JetDom U n (fun x => 2 ^ (n + 1) * (M x * N x)) fun x => f' x * g x + f x * g' x :=
      fun {f' g'} hfs' hgs' hf' hg' => by
        have a1 := ih hfs' hgs hf' hg.pred (h0' hf' hg.pred)
        have a2 := ih hfs hgs' hf.pred hg' (h0' hf.pred hg')
        refine (JetDom.add hU (hfs'.mul hgs) (hfs.mul hgs') a1 a2).mono fun x hx => ?_
        rw [pow_succ]; linarith
    refine ⟨fun x hx => (h0 x hx).trans (le_mul_of_one_le_left (hMN x hx)
        (one_le_pow₀ (by norm_num))), ?_, ?_⟩
    · exact (key (contDiffOn_Ds hU hfs) (contDiffOn_Ds hU hgs) hf.2.1 hg.2.1).congr hU
        (Ds_mul_on hU hfs hgs).symm
    · exact (key (contDiffOn_Dt hU hfs) (contDiffOn_Dt hU hgs) hf.2.2 hg.2.2).congr hU
        (Dt_mul_on hU hfs hgs).symm

end JetDom

/-! ## 2. The chain rule -/

/-- The sum of the absolute values of the partial derivatives of `V` up to order `n`. -/
def jetSum : ℕ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ
  | 0, V, y => |V y|
  | n + 1, V, y => |V y| + jetSum n (Ds V) y + jetSum n (Dt V) y

lemma jetSum_nonneg : ∀ (n : ℕ) (V : ℝ × ℝ → ℝ) (y : ℝ × ℝ), 0 ≤ jetSum n V y
  | 0, _, _ => abs_nonneg _
  | n + 1, _, y => add_nonneg (add_nonneg (abs_nonneg _) (jetSum_nonneg n _ y))
      (jetSum_nonneg n _ y)

lemma abs_le_jetSum (n : ℕ) (V : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : |V y| ≤ jetSum n V y := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    simp only [jetSum]
    linarith [jetSum_nonneg n (Ds V) y, jetSum_nonneg n (Dt V) y]

lemma jetSum_le_succ : ∀ (n : ℕ) (V : ℝ × ℝ → ℝ) (y : ℝ × ℝ), jetSum n V y ≤ jetSum (n + 1) V y
  | 0, V, y => abs_le_jetSum 1 V y
  | n + 1, V, y => by
    have h1 := jetSum_le_succ n (Ds V) y
    have h2 := jetSum_le_succ n (Dt V) y
    simp only [jetSum] at h1 h2 ⊢
    linarith

/-- `jetSum` is bounded by the sum of the `|∂_s^a ∂_t^b V|`, `a + b ≤ n`. -/
theorem jetSum_le : ∀ (n : ℕ) {V : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ V → ∀ (m : ℕ), n ≤ m →
    ∀ y : ℝ × ℝ, jetSum n V y ≤ 3 ^ n * ∑ p : CylinderSobolev.idx m, |pD p.1.1 p.1.2 V y|
  | 0, V, _, m, _, y => by
    have := Finset.single_le_sum (f := fun p : CylinderSobolev.idx m => |pD p.1.1 p.1.2 V y|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (idx0 m))
    simpa [jetSum, idx0] using this
  | n + 1, V, hV, m, hm, y => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h1 := jetSum_le n (contDiff_Ds hV) m (by omega) y
    have h2 := jetSum_le n (contDiff_Dt hV) m (by omega) y
    set S := ∑ p : CylinderSobolev.idx (m + 1), |pD p.1.1 p.1.2 V y| with hS
    have h0 : |V y| ≤ S := by
      have := Finset.single_le_sum
        (f := fun p : CylinderSobolev.idx (m + 1) => |pD p.1.1 p.1.2 V y|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ (idx0 (m + 1)))
      exact this
    have e1 : ∑ p : CylinderSobolev.idx m, |pD p.1.1 p.1.2 (Ds V) y| ≤ S := by
      have hinj : Function.Injective fun p : CylinderSobolev.idx m =>
          (⟨(p.1.1 + 1, p.1.2), mem_idx.2 (by have := mem_idx.1 p.2; omega)⟩ :
            CylinderSobolev.idx (m + 1)) := fun p q h => by
        simp only [Subtype.mk.injEq, Prod.mk.injEq, add_left_inj] at h
        exact Subtype.ext (Prod.ext h.1 h.2)
      refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg
        (s := Finset.univ.map ⟨_, hinj⟩) fun p => abs_nonneg _)
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun p _ => by rw [← pD_succ_s hV]; rfl
    have e2 : ∑ p : CylinderSobolev.idx m, |pD p.1.1 p.1.2 (Dt V) y| ≤ S := by
      have hinj : Function.Injective fun p : CylinderSobolev.idx m =>
          (⟨(p.1.1, p.1.2 + 1), mem_idx.2 (by have := mem_idx.1 p.2; omega)⟩ :
            CylinderSobolev.idx (m + 1)) := fun p q h => by
        simp only [Subtype.mk.injEq, Prod.mk.injEq, add_left_inj] at h
        exact Subtype.ext (Prod.ext h.1 h.2)
      refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg
        (s := Finset.univ.map ⟨_, hinj⟩) fun p => abs_nonneg _)
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun p _ => by rw [← pD_succ_t]; rfl
    have hS0 : 0 ≤ S := (abs_nonneg _).trans h0
    have h3 : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
    have h1' := h1.trans (mul_le_mul_of_nonneg_left e1 (by positivity))
    have h2' := h2.trans (mul_le_mul_of_nonneg_left e2 (by positivity))
    simp only [jetSum]
    rw [pow_succ]
    nlinarith

/-- The constant of the chain rule. -/
def compConst (B : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => 1 + compConst B n * (1 + 2 * (2 ^ n * B))

lemma compConst_nonneg {B : ℝ} (hB : 0 ≤ B) : ∀ n, 0 ≤ compConst B n
  | 0 => zero_le_one
  | n + 1 => by have := compConst_nonneg hB n; simp only [compConst]; positivity

/-- The bounds of the first derivatives of `ψ = (ψ₁, ψ₂)` and of their derivatives up to order
`n`. -/
structure MapJet (U : Set (ℝ × ℝ)) (n : ℕ) (B : ℝ) (ψ₁ ψ₂ : ℝ × ℝ → ℝ) : Prop where
  s1 : JetDom U n (fun _ => B) (Ds ψ₁)
  s2 : JetDom U n (fun _ => B) (Ds ψ₂)
  t1 : JetDom U n (fun _ => B) (Dt ψ₁)
  t2 : JetDom U n (fun _ => B) (Dt ψ₂)

lemma MapJet.pred {B : ℝ} {ψ₁ ψ₂ : ℝ × ℝ → ℝ} (h : MapJet U (n + 1) B ψ₁ ψ₂) :
    MapJet U n B ψ₁ ψ₂ := ⟨h.s1.pred, h.s2.pred, h.t1.pred, h.t2.pred⟩

/-- **The chain rule bound** (5.12): `|∂^α (h · V ∘ ψ)| ≤ K M (∑_{|β| ≤ n} |∂^β V|) ∘ ψ`. -/
theorem JetDom.comp (hU : IsOpen U) {B : ℝ} (hB : 0 ≤ B) {ψ₁ ψ₂ : ℝ × ℝ → ℝ}
    (h1 : ContDiffOn ℝ ∞ ψ₁ U) (h2 : ContDiffOn ℝ ∞ ψ₂ U) :
    ∀ {n : ℕ}, MapJet U n B ψ₁ ψ₂ → ∀ {M h V : ℝ × ℝ → ℝ}, (∀ x ∈ U, 0 ≤ M x) →
      ContDiffOn ℝ ∞ h U → ContDiff ℝ ∞ V → JetDom U n M h →
      JetDom U n (fun x => compConst B n * (M x * jetSum n V (ψ₁ x, ψ₂ x)))
        fun x => h x * V (ψ₁ x, ψ₂ x) := by
  intro n
  have h0 : ∀ {n : ℕ} {M h V : ℝ × ℝ → ℝ}, JetDom U n M h → ∀ x ∈ U,
      |h x * V (ψ₁ x, ψ₂ x)| ≤ M x * jetSum n V (ψ₁ x, ψ₂ x) := fun {n M h V} hh x hx => by
    rw [abs_mul]
    exact mul_le_mul (hh.le hx) (abs_le_jetSum _ _ _) (abs_nonneg _)
      ((abs_nonneg _).trans (hh.le hx))
  induction n with
  | zero =>
    intro _ M h V _ _ _ hh x hx
    simpa [compConst] using h0 hh x hx
  | succ n ih =>
    intro hψ M h V hM hhs hV hh
    have hK := compConst_nonneg hB n
    have key : ∀ {h' g₁ g₂ : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ h' U → ContDiffOn ℝ ∞ g₁ U →
        ContDiffOn ℝ ∞ g₂ U → JetDom U n M h' → JetDom U n (fun _ => B) g₁ →
        JetDom U n (fun _ => B) g₂ →
        JetDom U n (fun x => compConst B (n + 1) * (M x * jetSum (n + 1) V (ψ₁ x, ψ₂ x)))
          fun x => h' x * V (ψ₁ x, ψ₂ x) + (h x * g₁ x * Ds V (ψ₁ x, ψ₂ x) +
            h x * g₂ x * Dt V (ψ₁ x, ψ₂ x)) :=
      fun {h' g₁ g₂} hs' hg₁ hg₂ hj' hj₁ hj₂ => by
        have hM' : ∀ x ∈ U, 0 ≤ 2 ^ n * (M x * B) := fun x hx =>
          mul_nonneg (by positivity) (mul_nonneg (hM x hx) hB)
        have a0 := ih hψ.pred hM hs' hV hj'
        have a1 := ih hψ.pred hM' (hhs.mul hg₁) (contDiff_Ds hV)
          (JetDom.mul hU hhs hg₁ hh.pred hj₁)
        have a2 := ih hψ.pred hM' (hhs.mul hg₂) (contDiff_Dt hV)
          (JetDom.mul hU hhs hg₂ hh.pred hj₂)
        have c0 := contDiffOn_comp_pair h1 h2 hV
        have c1 := contDiffOn_comp_pair h1 h2 (contDiff_Ds hV)
        have c2 := contDiffOn_comp_pair h1 h2 (contDiff_Dt hV)
        refine (JetDom.add hU (hs'.mul c0) (((hhs.mul hg₁).mul c1).add ((hhs.mul hg₂).mul c2)) a0
          (JetDom.add hU ((hhs.mul hg₁).mul c1) ((hhs.mul hg₂).mul c2) a1 a2)).mono
          fun x hx => ?_
        have j0 := jetSum_le_succ n V (ψ₁ x, ψ₂ x)
        have j1 : jetSum n (Ds V) (ψ₁ x, ψ₂ x) ≤ jetSum (n + 1) V (ψ₁ x, ψ₂ x) := by
          simp only [jetSum]
          linarith [abs_nonneg (V (ψ₁ x, ψ₂ x)), jetSum_nonneg n (Dt V) (ψ₁ x, ψ₂ x)]
        have j2 : jetSum n (Dt V) (ψ₁ x, ψ₂ x) ≤ jetSum (n + 1) V (ψ₁ x, ψ₂ x) := by
          simp only [jetSum]
          linarith [abs_nonneg (V (ψ₁ x, ψ₂ x)), jetSum_nonneg n (Ds V) (ψ₁ x, ψ₂ x)]
        set J := jetSum (n + 1) V (ψ₁ x, ψ₂ x)
        have hJ : 0 ≤ J := jetSum_nonneg _ _ _
        have hMx := hM x hx
        have hM'x := hM' x hx
        have b0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left j0 hMx) hK
        have b1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left j1 hM'x) hK
        have b2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left j2 hM'x) hK
        have b3 : 0 ≤ M x * J := mul_nonneg hMx hJ
        simp only [compConst]
        calc _ ≤ compConst B n * (M x * J) + (compConst B n * (2 ^ n * (M x * B) * J) +
              compConst B n * (2 ^ n * (M x * B) * J)) := add_le_add b0 (add_le_add b1 b2)
          _ ≤ 1 * (M x * J) + (compConst B n * (M x * J) +
              (compConst B n * (2 ^ n * (M x * B) * J) +
              compConst B n * (2 ^ n * (M x * B) * J))) := by linarith
          _ = _ := by ring
    have hc : 1 ≤ compConst B (n + 1) := by
      simp only [compConst]
      have : 0 ≤ compConst B n * (1 + 2 * (2 ^ n * B)) := by positivity
      linarith
    refine ⟨fun x hx => (h0 hh x hx).trans (le_mul_of_one_le_left
      (mul_nonneg (hM x hx) (jetSum_nonneg _ _ _)) hc), ?_, ?_⟩
    · refine (key (contDiffOn_Ds hU hhs) (contDiffOn_Ds hU h1) (contDiffOn_Ds hU h2) hh.2.1
        hψ.pred.s1 hψ.pred.s2).congr hU fun x hx => ?_
      rw [Ds_mul_on hU hhs (contDiffOn_comp_pair h1 h2 hV) hx]
      simp only
      rw [Ds_comp_on hU h1 h2 hV hx]; ring
    · refine (key (contDiffOn_Dt hU hhs) (contDiffOn_Dt hU h1) (contDiffOn_Dt hU h2) hh.2.2
        hψ.pred.t1 hψ.pred.t2).congr hU fun x hx => ?_
      rw [Dt_mul_on hU hhs (contDiffOn_comp_pair h1 h2 hV) hx]
      simp only
      rw [Dt_comp_on hU h1 h2 hV hx]; ring

/-! ## 3. Functions with bounded derivatives -/

/-- Smooth functions on the plane all of whose partial derivatives are bounded. -/
structure BddSmooth (V : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ V
  bdd : ∀ a b, ∃ C, ∀ y, |CylinderSobolev.pD a b V y| ≤ C

namespace BddSmooth

variable {V : ℝ × ℝ → ℝ}

lemma ds (h : BddSmooth V) : BddSmooth (Ds V) :=
  ⟨contDiff_Ds h.smooth, fun a b => by
    obtain ⟨C, hC⟩ := h.bdd (a + 1) b
    exact ⟨C, fun y => by rw [← pD_succ_s h.smooth]; exact hC y⟩⟩

lemma dt (h : BddSmooth V) : BddSmooth (Dt V) :=
  ⟨contDiff_Dt h.smooth, fun a b => by
    obtain ⟨C, hC⟩ := h.bdd a (b + 1)
    exact ⟨C, fun y => by rw [← pD_succ_t]; exact hC y⟩⟩

lemma of_test (h : IsTest V) : BddSmooth V := ⟨h.smooth, fun a b => (h.pD a b).bounded⟩

lemma jetSum_bdd : ∀ (n : ℕ) {V : ℝ × ℝ → ℝ}, BddSmooth V → ∃ C, 0 ≤ C ∧ ∀ y, jetSum n V y ≤ C
  | 0, V, h => by
    obtain ⟨C, hC⟩ := h.bdd 0 0
    exact ⟨C, (abs_nonneg _).trans (hC 0), hC⟩
  | n + 1, V, h => by
    obtain ⟨C, hC⟩ := h.bdd 0 0
    obtain ⟨C₁, h1, hC₁⟩ := jetSum_bdd n h.ds
    obtain ⟨C₂, h2, hC₂⟩ := jetSum_bdd n h.dt
    refine ⟨C + C₁ + C₂, by linarith [(abs_nonneg _).trans (hC 0)], fun y => ?_⟩
    exact add_le_add (add_le_add (hC y) (hC₁ y)) (hC₂ y)

lemma lipschitz (h : BddSmooth V) : ∃ L, 0 ≤ L ∧ ∀ y y' : ℝ × ℝ, |V y - V y'| ≤ L * ‖y - y'‖ := by
  obtain ⟨C₁, hC₁⟩ := h.bdd 1 0
  obtain ⟨C₂, hC₂⟩ := h.bdd 0 1
  have h1 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
  have h2 : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0)
  refine ⟨C₁ + C₂, by positivity, fun y y' => ?_⟩
  have hd : ∀ x ∈ (univ : Set (ℝ × ℝ)), DifferentiableAt ℝ V x := fun x _ =>
    (h.smooth.differentiable (by simp)) x
  have hb : ∀ x ∈ (univ : Set (ℝ × ℝ)), ‖fderiv ℝ V x‖ ≤ C₁ + C₂ := fun x _ => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have e1 : fderiv ℝ V x v = v.1 * Ds V x + v.2 * Dt V x := by
      conv_lhs => rw [e, map_add, map_smul, map_smul]
      rfl
    rw [e1, Real.norm_eq_abs]
    have b1 : |Ds V x| ≤ C₁ := hC₁ x
    have b2 : |Dt V x| ≤ C₂ := hC₂ x
    have n1 : |v.1| ≤ ‖v‖ := norm_fst_le v
    have n2 : |v.2| ≤ ‖v‖ := norm_snd_le v
    calc |v.1 * Ds V x + v.2 * Dt V x| ≤ |v.1| * |Ds V x| + |v.2| * |Dt V x| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ ‖v‖ * C₁ + ‖v‖ * C₂ := by gcongr
      _ = (C₁ + C₂) * ‖v‖ := by ring
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le hd hb (mem_univ y') (mem_univ y)

end BddSmooth

/-! ## 4. Uniform convergence of the derivatives -/

/-- `f_k → g` uniformly on `U`, with all partial derivatives up to order `n`. -/
def JetConv (U : Set (ℝ × ℝ)) (n : ℕ) (f : ℕ → ℝ × ℝ → ℝ) (g : ℝ × ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ k in atTop, JetDom U n (fun _ => ε) fun x => f k x - g x

/-- `f` has bounded partial derivatives up to order `n` on `U`. -/
def JetBdd (U : Set (ℝ × ℝ)) (n : ℕ) (f : ℝ × ℝ → ℝ) : Prop :=
  ∃ C, 0 ≤ C ∧ JetDom U n (fun _ => C) f

namespace JetConv

variable {f f' : ℕ → ℝ × ℝ → ℝ} {g g' : ℝ × ℝ → ℝ}

lemma pred (h : JetConv U (n + 1) f g) : JetConv U n f g := fun ε hε =>
  (h ε hε).mono fun _ hk => hk.pred

lemma of_le {m : ℕ} (h : JetConv U n f g) (hmn : m ≤ n) : JetConv U m f g := fun ε hε =>
  (h ε hε).mono fun _ hk => hk.of_le hmn

lemma ds (hU : IsOpen U) (hf : ∀ k, ContDiffOn ℝ ∞ (f k) U) (hg : ContDiffOn ℝ ∞ g U)
    (h : JetConv U (n + 1) f g) : JetConv U n (fun k => Ds (f k)) (Ds g) := fun ε hε =>
  (h ε hε).mono fun k hk => hk.2.1.congr hU fun x hx => by
    simp only [Ds]; rw [fderiv_fun_sub (diffAt hU (hf k) hx) (diffAt hU hg hx)]; rfl

lemma dt (hU : IsOpen U) (hf : ∀ k, ContDiffOn ℝ ∞ (f k) U) (hg : ContDiffOn ℝ ∞ g U)
    (h : JetConv U (n + 1) f g) : JetConv U n (fun k => Dt (f k)) (Dt g) := fun ε hε =>
  (h ε hε).mono fun k hk => hk.2.2.congr hU fun x hx => by
    simp only [Dt]; rw [fderiv_fun_sub (diffAt hU (hf k) hx) (diffAt hU hg hx)]; rfl

lemma succ (hU : IsOpen U) (hf : ∀ k, ContDiffOn ℝ ∞ (f k) U) (hg : ContDiffOn ℝ ∞ g U)
    (h0 : JetConv U 0 f g) (h1 : JetConv U n (fun k => Ds (f k)) (Ds g))
    (h2 : JetConv U n (fun k => Dt (f k)) (Dt g)) : JetConv U (n + 1) f g := fun ε hε => by
  filter_upwards [h0 ε hε, h1 ε hε, h2 ε hε] with k k0 k1 k2
  refine ⟨k0, k1.congr hU fun x hx => ?_, k2.congr hU fun x hx => ?_⟩
  · simp only [Ds]; rw [fderiv_fun_sub (diffAt hU (hf k) hx) (diffAt hU hg hx)]; rfl
  · simp only [Dt]; rw [fderiv_fun_sub (diffAt hU (hf k) hx) (diffAt hU hg hx)]; rfl

lemma congr (hU : IsOpen U) (h : JetConv U n f g) (hf : ∀ᶠ k in atTop, EqOn (f k) (f' k) U)
    (hg : EqOn g g' U) : JetConv U n f' g' := fun ε hε => by
  filter_upwards [h ε hε, hf] with k hk hfk
  exact hk.congr hU fun x hx => by rw [hfk hx, hg hx]

lemma add (hU : IsOpen U) (hf : ∀ k, ContDiffOn ℝ ∞ (f k) U) (hg : ContDiffOn ℝ ∞ g U)
    (hf' : ∀ k, ContDiffOn ℝ ∞ (f' k) U) (hg' : ContDiffOn ℝ ∞ g' U)
    (h : JetConv U n f g) (h' : JetConv U n f' g') :
    JetConv U n (fun k x => f k x + f' k x) fun x => g x + g' x := fun ε hε => by
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε)] with k k1 k2
  refine ((JetDom.add hU ((hf k).sub hg) ((hf' k).sub hg') k1 k2).mono fun _ _ => ?_).congr hU
    fun x _ => ?_
  · linarith
  · ring

/-- Products of convergent sequences with bounded limits converge. -/
theorem mul (hU : IsOpen U) (hf : ∀ k, ContDiffOn ℝ ∞ (f k) U) (hg : ContDiffOn ℝ ∞ g U)
    (hf' : ∀ k, ContDiffOn ℝ ∞ (f' k) U) (hg' : ContDiffOn ℝ ∞ g' U)
    (hb : JetBdd U n g) (hb' : JetBdd U n g')
    (h : JetConv U n f g) (h' : JetConv U n f' g') :
    JetConv U n (fun k x => f k x * f' k x) fun x => g x * g' x := fun ε hε => by
  obtain ⟨C, hC0, hC⟩ := hb
  obtain ⟨C', hC0', hC'⟩ := hb'
  -- `(f - g)(f' - g') + g (f' - g') + (f - g) g'`
  set K : ℝ := 2 ^ n * (1 + C + C') with hK
  have hKp : 0 < K := by positivity
  set η := min 1 (ε / K) with hη
  have hηp : 0 < η := lt_min one_pos (div_pos hε hKp)
  filter_upwards [h η hηp, h' η hηp] with k k1 k2
  have s1 := (hf k).sub hg
  have s2 := (hf' k).sub hg'
  have a1 := JetDom.mul hU s1 s2 k1 k2
  have a2 := JetDom.mul hU hg s2 hC k2
  have a3 := JetDom.mul hU s1 hg' k1 hC'
  refine ((JetDom.add hU ((s1.mul s2).add (hg.mul s2)) (s1.mul hg')
    (JetDom.add hU (s1.mul s2) (hg.mul s2) a1 a2) a3).mono fun _ _ => ?_).congr hU fun x _ => ?_
  · have e1 : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hηp.le
    have e2 : K * η ≤ ε := by
      calc K * η ≤ K * (ε / K) := mul_le_mul_of_nonneg_left (min_le_right _ _) hKp.le
        _ = ε := by field_simp
    have e3 : (0 : ℝ) < 2 ^ n := by positivity
    have e4 := mul_le_mul_of_nonneg_left e1 e3.le
    calc 2 ^ n * (η * η) + 2 ^ n * (C * η) + 2 ^ n * (η * C') ≤ K * η := by rw [hK]; linarith
      _ ≤ ε := e2
  · ring

end JetConv

namespace JetBdd

variable {f g : ℝ × ℝ → ℝ}

lemma of_le {m : ℕ} (h : JetBdd U n f) (hmn : m ≤ n) : JetBdd U m f := by
  obtain ⟨C, hC0, hC⟩ := h
  exact ⟨C, hC0, hC.of_le hmn⟩

/-- A sequence converging to a function with bounded derivatives is eventually bounded. -/
lemma eventually (hU : IsOpen U) {F : ℕ → ℝ × ℝ → ℝ} (hF : ∀ k, ContDiffOn ℝ ∞ (F k) U)
    (hg : ContDiffOn ℝ ∞ g U) (h : JetConv U n F g) (hb : JetBdd U n g) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ k in atTop, JetDom U n (fun _ => C) (F k) := by
  obtain ⟨C, hC0, hC⟩ := hb
  refine ⟨1 + C, by positivity, (h 1 one_pos).mono fun k hk => ?_⟩
  exact (JetDom.add hU ((hF k).sub hg) hg hk hC).congr hU fun x _ => by ring

/-- `V ∘ ψ` has bounded derivatives. -/
lemma comp (hU : IsOpen U) {ψ₁ ψ₂ : ℝ × ℝ → ℝ} (h1 : ContDiffOn ℝ ∞ ψ₁ U)
    (h2 : ContDiffOn ℝ ∞ ψ₂ U) {B : ℝ} (hB : 0 ≤ B) (hψ : MapJet U n B ψ₁ ψ₂)
    {V : ℝ × ℝ → ℝ} (hV : BddSmooth V) : JetBdd U n fun x => V (ψ₁ x, ψ₂ x) := by
  obtain ⟨C, hC0, hC⟩ := hV.jetSum_bdd n
  have h1' : JetDom U n (fun _ => 1) fun _ : ℝ × ℝ => (1 : ℝ) := by
    cases n with
    | zero => exact fun x _ => by simp
    | succ n =>
      exact ⟨fun x _ => by simp, JetDom.of_zero hU (fun _ _ => zero_le_one) fun x _ => by simp [Ds],
        JetDom.of_zero hU (fun _ _ => zero_le_one) fun x _ => by simp [Dt]⟩
  have hK := compConst_nonneg hB n
  refine ⟨compConst B n * C, by positivity, ?_⟩
  refine ((JetDom.comp hU hB h1 h2 hψ (fun _ _ => zero_le_one) contDiffOn_const hV.smooth
    h1').mono fun x _ => ?_).congr hU fun x _ => one_mul _
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (hC _) hK

end JetBdd

/-- **The chain rule for limits**: if `ψ_k → ψ` with all derivatives up to order `n`, then
`V ∘ ψ_k → V ∘ ψ`, for every `V` with bounded derivatives. -/
theorem JetConv.comp (hU : IsOpen U) {ψ₁ ψ₂ : ℕ → ℝ × ℝ → ℝ} {χ₁ χ₂ : ℝ × ℝ → ℝ}
    (h1 : ∀ k, ContDiffOn ℝ ∞ (ψ₁ k) U) (h2 : ∀ k, ContDiffOn ℝ ∞ (ψ₂ k) U)
    (g1 : ContDiffOn ℝ ∞ χ₁ U) (g2 : ContDiffOn ℝ ∞ χ₂ U) {B : ℝ} (hB : 0 ≤ B) :
    ∀ {n : ℕ}, MapJet U n B χ₁ χ₂ → JetConv U n ψ₁ χ₁ → JetConv U n ψ₂ χ₂ →
      ∀ {V : ℝ × ℝ → ℝ}, BddSmooth V →
        JetConv U n (fun k x => V (ψ₁ k x, ψ₂ k x)) fun x => V (χ₁ x, χ₂ x) := by
  have h0 : JetConv U 0 ψ₁ χ₁ → JetConv U 0 ψ₂ χ₂ → ∀ {V : ℝ × ℝ → ℝ}, BddSmooth V →
      JetConv U 0 (fun k x => V (ψ₁ k x, ψ₂ k x)) fun x => V (χ₁ x, χ₂ x) := by
    intro c1 c2 V hV ε hε
    obtain ⟨L, hL0, hL⟩ := hV.lipschitz
    have hη : 0 < ε / (L + 1) := by positivity
    filter_upwards [c1 _ hη, c2 _ hη] with k k1 k2
    intro x hx
    refine (hL _ _).trans ?_
    have : ‖(ψ₁ k x, ψ₂ k x) - (χ₁ x, χ₂ x)‖ ≤ ε / (L + 1) := by
      rw [Prod.mk_sub_mk, Prod.norm_mk]
      exact max_le (k1 x hx) (k2 x hx)
    calc L * _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left this hL0
      _ ≤ (L + 1) * (ε / (L + 1)) := by gcongr; linarith
      _ = ε := by field_simp
  intro n
  induction n with
  | zero => intro _ c1 c2 V hV; exact h0 c1 c2 hV
  | succ n ih =>
    intro hψ c1 c2 V hV
    have cV := ih hψ.pred c1.pred c2.pred hV.ds
    have cV' := ih hψ.pred c1.pred c2.pred hV.dt
    have bV := JetBdd.comp hU g1 g2 hB hψ.pred hV.ds
    have bV' := JetBdd.comp hU g1 g2 hB hψ.pred hV.dt
    refine JetConv.succ hU (fun k => contDiffOn_comp_pair (h1 k) (h2 k) hV.smooth)
      (contDiffOn_comp_pair g1 g2 hV.smooth)
      (h0 (c1.of_le (Nat.zero_le _)) (c2.of_le (Nat.zero_le _)) hV) ?_ ?_
    · have e1 := JetConv.mul hU (fun k => contDiffOn_Ds hU (h1 k)) (contDiffOn_Ds hU g1)
        (fun k => contDiffOn_comp_pair (h1 k) (h2 k) hV.ds.smooth)
        (contDiffOn_comp_pair g1 g2 hV.ds.smooth) ⟨B, hB, hψ.pred.s1⟩ bV (c1.ds hU h1 g1) cV
      have e2 := JetConv.mul hU (fun k => contDiffOn_Ds hU (h2 k)) (contDiffOn_Ds hU g2)
        (fun k => contDiffOn_comp_pair (h1 k) (h2 k) hV.dt.smooth)
        (contDiffOn_comp_pair g1 g2 hV.dt.smooth) ⟨B, hB, hψ.pred.s2⟩ bV' (c2.ds hU h2 g2) cV'
      exact (JetConv.add hU (fun k => (contDiffOn_Ds hU (h1 k)).mul
          (contDiffOn_comp_pair (h1 k) (h2 k) hV.ds.smooth))
        ((contDiffOn_Ds hU g1).mul (contDiffOn_comp_pair g1 g2 hV.ds.smooth))
        (fun k => (contDiffOn_Ds hU (h2 k)).mul
          (contDiffOn_comp_pair (h1 k) (h2 k) hV.dt.smooth))
        ((contDiffOn_Ds hU g2).mul (contDiffOn_comp_pair g1 g2 hV.dt.smooth)) e1 e2).congr hU
        (Eventually.of_forall fun k => (Ds_comp_on hU (h1 k) (h2 k) hV.smooth).symm)
        (Ds_comp_on hU g1 g2 hV.smooth).symm
    · have e1 := JetConv.mul hU (fun k => contDiffOn_Dt hU (h1 k)) (contDiffOn_Dt hU g1)
        (fun k => contDiffOn_comp_pair (h1 k) (h2 k) hV.ds.smooth)
        (contDiffOn_comp_pair g1 g2 hV.ds.smooth) ⟨B, hB, hψ.pred.t1⟩ bV (c1.dt hU h1 g1) cV
      have e2 := JetConv.mul hU (fun k => contDiffOn_Dt hU (h2 k)) (contDiffOn_Dt hU g2)
        (fun k => contDiffOn_comp_pair (h1 k) (h2 k) hV.dt.smooth)
        (contDiffOn_comp_pair g1 g2 hV.dt.smooth) ⟨B, hB, hψ.pred.t2⟩ bV' (c2.dt hU h2 g2) cV'
      exact (JetConv.add hU (fun k => (contDiffOn_Dt hU (h1 k)).mul
          (contDiffOn_comp_pair (h1 k) (h2 k) hV.ds.smooth))
        ((contDiffOn_Dt hU g1).mul (contDiffOn_comp_pair g1 g2 hV.ds.smooth))
        (fun k => (contDiffOn_Dt hU (h2 k)).mul
          (contDiffOn_comp_pair (h1 k) (h2 k) hV.dt.smooth))
        ((contDiffOn_Dt hU g2).mul (contDiffOn_comp_pair g1 g2 hV.dt.smooth)) e1 e2).congr hU
        (Eventually.of_forall fun k => (Dt_comp_on hU (h1 k) (h2 k) hV.smooth).symm)
        (Dt_comp_on hU g1 g2 hV.smooth).symm

/-! ## 5. Real parts of holomorphic functions -/

/-- `z = s + i t`. -/
def toC (x : ℝ × ℝ) : ℂ := x.1 + x.2 * Complex.I

lemma continuous_toC : Continuous toC := by unfold toC; fun_prop

@[simp] lemma toC_re (x : ℝ × ℝ) : (toC x).re = x.1 := by simp [toC]
@[simp] lemma toC_im (x : ℝ × ℝ) : (toC x).im = x.2 := by simp [toC]

lemma hasFDerivAt_toC (x : ℝ × ℝ) : HasFDerivAt toC
    ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
      (Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) x := by
  have : toC = fun x => ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
      (Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) x := by
    funext x; simp [toC, mul_comm]
  exact (ContinuousLinearMap.hasFDerivAt _).congr_of_eventuallyEq
    (Eventually.of_forall (congrFun this))

lemma contDiff_toC : ContDiff ℝ ∞ toC := by
  unfold toC
  exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)

section Holo

variable {Ω : Set ℂ} {h : ℂ → ℂ}

/-- `Re (c h(s + i t))`. -/
def reOf (c : ℂ) (h : ℂ → ℂ) (x : ℝ × ℝ) : ℝ := (c * h (toC x)).re

lemma fderiv_reOf (hΩ : IsOpen Ω) (hh : DifferentiableOn ℂ h Ω) (c : ℂ) {x : ℝ × ℝ}
    (hx : toC x ∈ Ω) (v : ℝ × ℝ) : fderiv ℝ (reOf c h) x v = (c * (toC v * deriv h (toC x))).re := by
  have h1 : HasFDerivAt h ((ContinuousLinearMap.toSpanSingleton ℂ
      (deriv h (toC x))).restrictScalars ℝ) (toC x) :=
    (((hh.differentiableAt (hΩ.mem_nhds hx)).hasDerivAt).hasFDerivAt).restrictScalars ℝ
  have h2 := h1.comp x (hasFDerivAt_toC x)
  have h3 := Complex.reCLM.hasFDerivAt.comp x (h2.const_mul c)
  have e : reOf c h = Complex.reCLM ∘ fun y => c * (h ∘ toC) y := rfl
  rw [e, h3.fderiv]
  simp [toC, mul_comm]
  ring

lemma Ds_reOf (hΩ : IsOpen Ω) (hh : DifferentiableOn ℂ h Ω) (c : ℂ) :
    EqOn (Ds (reOf c h)) (reOf c (deriv h)) (toC ⁻¹' Ω) := fun x hx => by
  simp only [Ds]; rw [fderiv_reOf hΩ hh c hx]; simp [toC, reOf]

lemma Dt_reOf (hΩ : IsOpen Ω) (hh : DifferentiableOn ℂ h Ω) (c : ℂ) :
    EqOn (Dt (reOf c h)) (reOf (c * Complex.I) (deriv h)) (toC ⁻¹' Ω) := fun x hx => by
  simp only [Dt]; rw [fderiv_reOf hΩ hh c hx]
  simp only [toC, reOf]; congr 1; push_cast; ring

lemma contDiffOn_reOf (hΩ : IsOpen Ω) (hh : DifferentiableOn ℂ h Ω) (c : ℂ) :
    ContDiffOn ℝ ∞ (reOf c h) (toC ⁻¹' Ω) := by
  have h1 : ContDiffOn ℝ ∞ h Ω := (hh.contDiffOn (n := ∞) hΩ).restrict_scalars ℝ
  have h2 : ContDiffOn ℝ ∞ (fun x => h (toC x)) (toC ⁻¹' Ω) :=
    h1.comp contDiff_toC.contDiffOn fun x hx => hx
  exact Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul h2)

/-- **Bounds of the complex derivatives give bounds of all partial derivatives.** -/
theorem jetDom_reOf (hΩ : IsOpen Ω) {C : ℝ} : ∀ {n : ℕ} {h : ℂ → ℂ} {c : ℂ},
    DifferentiableOn ℂ h Ω → ‖c‖ ≤ 1 → (∀ j ≤ n, ∀ z ∈ Ω, ‖deriv^[j] h z‖ ≤ C) →
      JetDom (toC ⁻¹' Ω) n (fun _ => C) (reOf c h) := by
  have h0 : ∀ {h : ℂ → ℂ} {c : ℂ}, ‖c‖ ≤ 1 → (∀ z ∈ Ω, ‖h z‖ ≤ C) →
      ∀ x ∈ toC ⁻¹' Ω, |reOf c h x| ≤ C := fun {h c} hc hC x hx => by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    calc ‖c‖ * ‖h (toC x)‖ ≤ 1 * ‖h (toC x)‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ ≤ C := by rw [one_mul]; exact hC _ hx
  intro n
  induction n with
  | zero => intro h c _ hc hC; exact h0 hc (hC 0 le_rfl)
  | succ n ih =>
    intro h c hh hc hC
    have hU : IsOpen (toC ⁻¹' Ω) := hΩ.preimage continuous_toC
    have hh' : DifferentiableOn ℂ (deriv h) Ω := hh.deriv hΩ
    have hC' : ∀ j ≤ n, ∀ z ∈ Ω, ‖deriv^[j] (deriv h) z‖ ≤ C := fun j hj z hz => by
      rw [← Function.iterate_succ_apply]; exact hC (j + 1) (by omega) z hz
    refine ⟨h0 hc (hC 0 (Nat.zero_le _)), (ih hh' hc hC').congr hU (Ds_reOf hΩ hh c).symm,
      (ih hh' ?_ hC').congr hU (Dt_reOf hΩ hh c).symm⟩
    rw [norm_mul, Complex.norm_I, mul_one]; exact hc

end Holo

end GWMemoir.General
