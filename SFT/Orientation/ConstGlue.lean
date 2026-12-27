import SFT.Orientation.ConstAverage

/-!
# Gluing with a common asymptotic constant

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 (the total gluing map), §4.3 (Propositions 4.12 and 4.15) and §4.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §11 and §18.3.

A pair `u₁ = ξ₁ + (1 - β) b`, `u₂ = ξ₂ + β b` with a common constant `b ∈ ker A` at the neck; `u` is an additional parameter, for the constants at the other ends. `(c, σ; -σ, c)` is a matrix of cut-off functions, `l` the mean value of the two maps in the middle of the neck.
In the coordinates of the middle of the neck
`⊕_R = c (y₁ - l) + σ (y₂ - l) + l`, `⊖_R = -σ (y₁ - l) + c (y₂ - l)`, `y = (u₁(s + R), u₂(s - R))`; for `(β, 1 - β)` this is the total gluing of the source. `⊖_R` has antipodal constants.

* `mulM`: the matrix of cut-off functions as an isomorphism.
* **`totE`**: the total gluing map `(ξ, b, u) ↦ ((⊕_R, u), ⊖_R)` is an isomorphism for `R ≥ 4`.
* `colN`: the operator on the common constant; `gluedL`: the operator `D_{glZ}` on the glued cylinder with the other constants.
* **`tot_intertwines`**: the total gluing takes `T + κ_R` to `D_{glZ} ⊕ D_{anti}`.
* `constGlueOr`: the glued orientation; **`const_neck_transport`**: the transport of an orientation `r` through a stabilization of `T`, for `R → ∞`, is the glued orientation, together with `1 ⊗ 1*` for the isomorphism `D_{anti}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace unitInterval
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm
open Polyfold.ZhouLine (IsTest1)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

universe v
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}
variable {k m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (hs : IsLoopSmooth S)
variable {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ)

/-- `β` for the calculations. -/
local notation "β₀" => stdCutoff

/-! ## 1. The matrix of cut-off functions -/

/-- `e^{-2ρ}`. -/
def fe (ρ : ℝ → ℝ) (s : ℝ) : ℝ := Real.exp (-(ρ s)) * Real.exp (-(ρ s))

theorem fe_mul (s : ℝ) : (mC ρ θ 1 s * mC ρ θ 1 s + mS ρ θ 1 s * mS ρ θ 1 s) * fe ρ s = 1 := by
  rw [mC_sq, fe, mul_mul_mul_comm, ← Real.exp_add, one_mul, add_neg_cancel, Real.exp_zero, one_mul]

include h in
theorem smooth_fe : ContDiff ℝ ∞ (fe ρ) := h.smooth_ρ.neg.exp.mul h.smooth_ρ.neg.exp

include h in
theorem fe_one {s : ℝ} (hs : 1 ≤ |s|) : fe ρ s = 1 := by rw [fe, h.ρ_zero s hs]; simp

include h in
theorem fc_right {s : ℝ} (hs : 1 ≤ s) : mC ρ θ 1 s = 0 := by rw [h.mC_right 1 hs, one_mul, Real.cos_pi_div_two]
include h in
theorem fs_right {s : ℝ} (hs : 1 ≤ s) : mS ρ θ 1 s = 1 := by rw [h.mS_right 1 hs, one_mul, Real.sin_pi_div_two]
include h in
theorem fc_left {s : ℝ} (hs : s ≤ -1) : mC ρ θ 1 s = 1 := h.mC_left 1 hs
include h in
theorem fs_left {s : ℝ} (hs : s ≤ -1) : mS ρ θ 1 s = 0 := h.mS_left 1 hs

include h in
theorem mult_ec (l : ℕ) : Mult l fun s => fe ρ s * mC ρ θ 1 s := ExpEnds.mult (Am := 1) (Ap := 0) ⟨(smooth_fe h).mul (h.smooth_mC 1), fun s hs => by rw [fe_one h (le_abs.2 (Or.inl hs.le)), fc_right h hs.le]; simp, fun s hs => by rw [fe_one h (le_abs.2 (Or.inr (by linarith))), fc_left h hs.le]; simp⟩ l
include h in
theorem mult_es (l : ℕ) : Mult l fun s => fe ρ s * mS ρ θ 1 s := ExpEnds.mult (Am := 0) (Ap := 1) ⟨(smooth_fe h).mul (h.smooth_mS 1), fun s hs => by rw [fe_one h (le_abs.2 (Or.inl hs.le)), fs_right h hs.le]; simp, fun s hs => by rw [fs_left h hs.le]; simp⟩ l

variable (n m hδ) in
/-- `(v₁, v₂) ↦ (f v₁ + g v₂, -g v₁ + f v₂)`. -/
def matL {f g : ℝ → ℝ} (hf : ∀ l, Mult l f) (hg : ∀ l, Mult l g) : P n m hδ →L[ℝ] P n m hδ :=
  let p₁ := ContinuousLinearMap.fst ℝ (Fin n → H m hδ) (Fin n → H m hδ)
  let p₂ := ContinuousLinearMap.snd ℝ (Fin n → H m hδ) (Fin n → H m hδ)
  (cutN n m hδ f hf ∘L p₁ + cutN n m hδ g hg ∘L p₂).prod (cutN n m hδ f hf ∘L p₂ - cutN n m hδ g hg ∘L p₁)

theorem matL_apply {f g : ℝ → ℝ} (hf : ∀ l, Mult l f) (hg : ∀ l, Mult l g) (v : P n m hδ) : matL n m hδ hf hg v = (cutN n m hδ f hf v.1 + cutN n m hδ g hg v.2, cutN n m hδ f hf v.2 - cutN n m hδ g hg v.1) := rfl

theorem ev_matL {f g : ℝ → ℝ} (hf : ∀ l, Mult l f) (hg : ∀ l, Mult l g) (v : P n m hδ) (i : Fin n) : ∀ᵐ x ∂cyl, ev (matL n m hδ hf hg v).1 i x = f x.1 * ev v.1 i x + g x.1 * ev v.2 i x ∧ ev (matL n m hδ hf hg v).2 i x = f x.1 * ev v.2 i x - g x.1 * ev v.1 i x := by
  filter_upwards [ev_add (cutN n m hδ f hf v.1) (cutN n m hδ g hg v.2) i, ev_sub (cutN n m hδ f hf v.2) (cutN n m hδ g hg v.1) i, ev_cutN hf v.1 i, ev_cutN hf v.2 i, ev_cutN hg v.1 i, ev_cutN hg v.2 i] with x a1 a2 a3 a4 a5 a6
  rw [matL_apply, a1, a2, a3, a4, a5, a6]; exact ⟨rfl, rfl⟩

theorem mult_neg {f : ℝ → ℝ} (hf : ∀ l, Mult l f) (l : ℕ) : Mult l fun s => -f s := by
  obtain ⟨C, hC⟩ := (hf l).bdd
  exact ⟨(hf l).smooth.neg, C, fun i hi s => by
    have : iteratedDeriv i (fun s => -f s) s = -iteratedDeriv i f s := iteratedDeriv_fun_neg i f s
    rw [this, abs_neg]; exact hC i hi s⟩

variable (n m hδ) in
/-- **The matrix `(c, σ; -σ, c)`** as an isomorphism. -/
def mulM (h : NeckMatrix ρ θ) : P n m hδ ≃L[ℝ] P n m hδ :=
  ContinuousLinearEquiv.equivOfInverse (matL n m hδ (h.mult_mC 1) (h.mult_mS 1)) (matL n m hδ (mult_ec h) (mult_neg (mult_es h)))
    (fun v => Prod.ext (ext_ev fun i => by
      filter_upwards [ev_matL (h.mult_mC 1) (h.mult_mS 1) v i, ev_matL (mult_ec h) (mult_neg (mult_es h)) (matL n m hδ (h.mult_mC 1) (h.mult_mS 1) v) i] with x a1 a2
      rw [a2.1, a1.1, a1.2]; linear_combination ev v.1 i x * fe_mul (ρ := ρ) (θ := θ) x.1) (ext_ev fun i => by
      filter_upwards [ev_matL (h.mult_mC 1) (h.mult_mS 1) v i, ev_matL (mult_ec h) (mult_neg (mult_es h)) (matL n m hδ (h.mult_mC 1) (h.mult_mS 1) v) i] with x a1 a2
      rw [a2.2, a1.1, a1.2]; linear_combination ev v.2 i x * fe_mul (ρ := ρ) (θ := θ) x.1))
    (fun v => Prod.ext (ext_ev fun i => by
      filter_upwards [ev_matL (mult_ec h) (mult_neg (mult_es h)) v i, ev_matL (h.mult_mC 1) (h.mult_mS 1) (matL n m hδ (mult_ec h) (mult_neg (mult_es h)) v) i] with x a1 a2
      rw [a2.1, a1.1, a1.2]; linear_combination ev v.1 i x * fe_mul (ρ := ρ) (θ := θ) x.1) (ext_ev fun i => by
      filter_upwards [ev_matL (mult_ec h) (mult_neg (mult_es h)) v i, ev_matL (h.mult_mC 1) (h.mult_mS 1) (matL n m hδ (mult_ec h) (mult_neg (mult_es h)) v) i] with x a1 a2
      rw [a2.2, a1.1, a1.2]; linear_combination ev v.2 i x * fe_mul (ρ := ρ) (θ := θ) x.1))

theorem mulM_apply (v : P n m hδ) : mulM n m hδ h v = matL n m hδ (h.mult_mC 1) (h.mult_mS 1) v := rfl

/-! ## 2. The total gluing map -/

/-- `χ̂₁ = β(s - 3) (1 - β(s + R))`. -/
def k₁ (R s : ℝ) : ℝ := β₀ (s - 3) * (1 - β₀ (s + R))
/-- `χ̂₂ = β(-s - 3) β(s - R)`. -/
def k₂ (R s : ℝ) : ℝ := β₀ (-s - 3) * β₀ (s - R)

theorem test_k₁ (R : ℝ) : IsTest1 (k₁ R) := by
  refine isTest1_of (L := 4 + |R|) ((isCutoff_stdCutoff.smooth.comp (contDiff_id.sub contDiff_const)).mul (contDiff_const.sub (isCutoff_stdCutoff.smooth.comp (contDiff_id.add contDiff_const)))) fun s h => ?_
  have h1 := le_abs_self R
  have h2 := abs_nonneg R
  rcases lt_abs.1 h with h | h
  · rw [k₁, isCutoff_stdCutoff.zero_of_ge (by linarith), zero_mul]
  · rw [k₁, isCutoff_stdCutoff.one_of_le (s + R) (by linarith), sub_self, mul_zero]

theorem test_k₂ (R : ℝ) : IsTest1 (k₂ R) := by
  refine isTest1_of (L := 4 + |R|) ((isCutoff_stdCutoff.smooth.comp (contDiff_neg.sub contDiff_const)).mul (isCutoff_stdCutoff.smooth.comp (contDiff_id.sub contDiff_const))) fun s h => ?_
  have h1 := le_abs_self R
  have h2 := abs_nonneg R
  rcases lt_abs.1 h with h | h
  · rw [k₂, isCutoff_stdCutoff.zero_of_ge (s := s - R) (by linarith), mul_zero]
  · rw [k₂, isCutoff_stdCutoff.zero_of_ge (by linarith), zero_mul]

theorem k₁_one {R s : ℝ} (h1 : s ≤ 2) (h2 : 1 ≤ s + R) : k₁ R s = 1 := by rw [k₁, isCutoff_stdCutoff.one_of_le _ (by linarith), isCutoff_stdCutoff.zero_of_ge h2]; ring
theorem k₂_one {R s : ℝ} (h1 : -2 ≤ s) (h2 : s - R ≤ -1) : k₂ R s = 1 := by rw [k₂, isCutoff_stdCutoff.one_of_le _ (by linarith), isCutoff_stdCutoff.one_of_le _ h2]; ring

/-- `1 - c - σ`. -/
def w₀ (ρ θ : ℝ → ℝ) (s : ℝ) : ℝ := 1 - mC ρ θ 1 s - mS ρ θ 1 s
/-- `c - σ - 2β + 1`. -/
def w₁ (ρ θ : ℝ → ℝ) (s : ℝ) : ℝ := mC ρ θ 1 s - mS ρ θ 1 s - 2 * β₀ s + 1

include h in
theorem test_w₀ : IsTest1 (w₀ ρ θ) := isTest1_of (L := 1) ((contDiff_const.sub (h.smooth_mC 1)).sub (h.smooth_mS 1)) fun s hs => by
  rcases lt_abs.1 hs with h' | h'
  · rw [w₀, fc_right h h'.le, fs_right h h'.le]; ring
  · rw [w₀, fc_left h (by linarith), fs_left h (by linarith)]; ring

include h in
theorem test_w₁ : IsTest1 (w₁ ρ θ) := isTest1_of (L := 1) ((((h.smooth_mC 1).sub (h.smooth_mS 1)).sub (contDiff_const.mul isCutoff_stdCutoff.smooth)).add contDiff_const) fun s hs => by
  rcases lt_abs.1 hs with h' | h'
  · rw [w₁, fc_right h h'.le, fs_right h h'.le, isCutoff_stdCutoff.zero_of_ge h'.le]; ring
  · rw [w₁, fc_left h (by linarith), fs_left h (by linarith), isCutoff_stdCutoff.one_of_le s (by linarith)]; ring

variable [FiniteDimensional ℝ (kerLoops J S)]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

/-- `½ λ(y₁ + y₂)` as a continuous map. -/
def avC (lam : (Fin n → H m hδ) →L[ℝ] kerLoops J S) : P n m hδ →L[ℝ] kerLoops J S := (1 / 2 : ℝ) • (lam ∘L (ContinuousLinearMap.fst ℝ (Fin n → H m hδ) (Fin n → H m hδ) + ContinuousLinearMap.snd ℝ (Fin n → H m hδ) (Fin n → H m hδ)))

theorem avC_apply (lam : (Fin n → H m hδ) →L[ℝ] kerLoops J S) (y : P n m hδ) : avC lam y = avP lam y := rfl

/-- The part of the total gluing map without the constants: `((ξ, b, u) ↦ (((M B_R ξ)₁, u), ((M B_R ξ)₂, b))`. -/
def totA (n m : ℕ) (hδ : 0 ≤ δ) (J : ComplexStr V) (S : C(S¹, V →L[ℝ] V)) (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] (h : NeckMatrix ρ θ) (R : ℝ) : (P n m hδ × (kerLoops J S × U)) ≃L[ℝ] (((Fin n → H m hδ) × U) × ((Fin n → H m hδ) × kerLoops J S)) :=
  (((B n m hδ R).trans (mulM n m hδ h)).prodCongr (ContinuousLinearEquiv.prodComm ℝ (kerLoops J S) U)).trans (ContinuousLinearEquiv.prodProdProdComm ℝ (Fin n → H m hδ) (Fin n → H m hδ) U (kerLoops J S))

theorem isTest1_add {f g : ℝ → ℝ} (hf : IsTest1 f) (hg : IsTest1 g) : IsTest1 fun s => f s + g s := by
  obtain ⟨L, hL, hL'⟩ := hf.bdd
  obtain ⟨L', hL1, hL1'⟩ := hg.bdd
  exact ⟨hf.smooth.add hg.smooth, L + L', by positivity, fun s hs => by rw [hL' s (by linarith), hL1' s (by linarith), add_zero]⟩

/-- `c χ̂₁ + σ χ̂₂ + 1 - c - σ`: the common constant on the glued cylinder; `1` in the neck. -/
def kR (ρ θ : ℝ → ℝ) (R s : ℝ) : ℝ := mC ρ θ 1 s * k₁ R s + mS ρ θ 1 s * k₂ R s + w₀ ρ θ s

include h in
theorem test_kR (R : ℝ) : IsTest1 (kR ρ θ R) := isTest1_add (isTest1_add (isTest1_mul (test_k₁ R) (h.smooth_mC 1)) (isTest1_mul (test_k₂ R) (h.smooth_mS 1))) (test_w₀ h)

include h in
theorem c_k₁ {R s : ℝ} (h1 : 1 ≤ s + R) : mC ρ θ 1 s * k₁ R s = mC ρ θ 1 s := by
  rcases le_or_gt 1 s with h' | h'
  · rw [fc_right h h', zero_mul]
  · rw [k₁_one (by linarith) h1, mul_one]

include h in
theorem s_k₂ {R s : ℝ} (h1 : s - R ≤ -1) : mS ρ θ 1 s * k₂ R s = mS ρ θ 1 s := by
  rcases le_or_gt s (-1) with h' | h'
  · rw [fs_left h h', zero_mul]
  · rw [k₂_one (by linarith) h1, mul_one]

include h in
theorem kR_one {R s : ℝ} (h1 : 1 ≤ s + R) (h2 : s - R ≤ -1) : kR ρ θ R s = 1 := by rw [kR, c_k₁ h h1, s_k₂ h h2, w₀]; ring

/-- The terms with the constants, as a function of the mean value and of `b`. -/
def totF (hs : IsLoopSmooth S) (b : OrthonormalBasis (Fin n) ℝ V) (m : ℕ) (hδ : 0 ≤ δ) (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] (h : NeckMatrix ρ θ) (R : ℝ) : (kerLoops J S × kerLoops J S) →L[ℝ] (((Fin n → H m hδ) × U) × ((Fin n → H m hδ) × kerLoops J S)) :=
  let p₁ := ContinuousLinearMap.fst ℝ (kerLoops J S) (kerLoops J S)
  let p₂ := ContinuousLinearMap.snd ℝ (kerLoops J S) (kerLoops J S)
  ((cutC b J m hδ hs (test_w₀ h) ∘L p₁ + cutC b J m hδ hs (test_kR h R) ∘L p₂).prod 0).prod ((-(cutC b J m hδ hs (test_w₁ h) ∘L p₁)).prod (p₁ - p₂))

/-- `(ξ, b, u) ↦ (½ λ(B_R ξ), b)`. -/
def totG (lam : (Fin n → H m hδ) →L[ℝ] kerLoops J S) (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] (R : ℝ) : (P n m hδ × (kerLoops J S × U)) →L[ℝ] (kerLoops J S × kerLoops J S) :=
  (avC lam ∘L (B n m hδ R : P n m hδ →L[ℝ] P n m hδ) ∘L ContinuousLinearMap.fst ℝ (P n m hδ) (kerLoops J S × U)).prod (ContinuousLinearMap.fst ℝ (kerLoops J S) U ∘L ContinuousLinearMap.snd ℝ (P n m hδ) (kerLoops J S × U))

/-- **The total gluing map** `(ξ, b, u) ↦ ((⊕_R, u), ⊖_R)`. -/
def totL (lam : (Fin n → H m hδ) →L[ℝ] kerLoops J S) (hs : IsLoopSmooth S) (b : OrthonormalBasis (Fin n) ℝ V) (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] (h : NeckMatrix ρ θ) (R : ℝ) :
    (P n m hδ × (kerLoops J S × U)) →L[ℝ] (((Fin n → H m hδ) × U) × ((Fin n → H m hδ) × kerLoops J S)) := (totA n m hδ J S U h R : _ →L[ℝ] _) + totF hs b m hδ U h R ∘L totG lam U R

theorem totL_apply (lam : (Fin n → H m hδ) →L[ℝ] kerLoops J S) (R : ℝ) (x : P n m hδ × (kerLoops J S × U)) : totL lam hs b U h R x =
    (((mulM n m hδ h (B n m hδ R x.1)).1 + (cutL b J m hδ hs (test_w₀ h) (avP lam (B n m hδ R x.1)) + cutL b J m hδ hs (test_kR h R) x.2.1), x.2.2), ((mulM n m hδ h (B n m hδ R x.1)).2 + -cutL b J m hδ hs (test_w₁ h) (avP lam (B n m hδ R x.1)), avP lam (B n m hδ R x.1))) :=
  Prod.ext (Prod.ext rfl (add_zero _)) (Prod.ext rfl (add_sub_cancel _ _))

variable {lam : (Fin n → H m hδ) →L[ℝ] kerLoops J S} {μ : (ℝ → ℝ) → ℝ}

theorem totL_injective (hl : IsAverage (b := b) hs lam μ) {R : ℝ} (hR : 4 ≤ R) : Function.Injective (totL lam hs b U h R) := (injective_iff_map_eq_zero _).2 fun x hx => by
  rw [totL_apply] at hx
  set y := B n m hδ R x.1 with hy
  have e1 := (Prod.ext_iff.1 (Prod.ext_iff.1 hx).1).1
  have u0 : x.2.2 = 0 := (Prod.ext_iff.1 (Prod.ext_iff.1 hx).1).2
  have e2 := (Prod.ext_iff.1 (Prod.ext_iff.1 hx).2).1
  have a0 : avP lam y = 0 := (Prod.ext_iff.1 (Prod.ext_iff.1 hx).2).2
  have e1' : (mulM n m hδ h y).1 + cutL b J m hδ hs (test_kR h R) x.2.1 = 0 := by
    have : (mulM n m hδ h y).1 + (cutL b J m hδ hs (test_w₀ h) (avP lam y) + cutL b J m hδ hs (test_kR h R) x.2.1) = 0 := e1
    rwa [a0, map_zero, zero_add] at this
  have e2' : (mulM n m hδ h y).2 = 0 := by
    have : (mulM n m hδ h y).2 + -cutL b J m hδ hs (test_w₁ h) (avP lam y) = 0 := e2
    rwa [a0, map_zero, neg_zero, add_zero] at this
  have T : IsTest1 fun s => (fe ρ s * (mC ρ θ 1 s + mS ρ θ 1 s)) * psi s := isTest1_mul test_psi ((smooth_fe h).mul ((h.smooth_mC 1).add (h.smooth_mS 1)))
  have key : cutN n m hδ psi mult_psi (y.1 + y.2) = -cutL b J m hδ hs T x.2.1 := ext_ev fun i => by
    have f1 := ev_zero (m := m) (hδ := hδ) i
    have f2 := f1
    rw [← e1'] at f1
    rw [← e2'] at f2
    filter_upwards [f1, f2, ev_matL (h.mult_mC 1) (h.mult_mS 1) y i, ev_add (mulM n m hδ h y).1 (cutL b J m hδ hs (test_kR h R) x.2.1) i, ev_cutL (b := b) (m := m) (hδ := hδ) hs (test_kR h R) x.2.1 i, ev_cutL (b := b) (m := m) (hδ := hδ) hs T x.2.1 i,
      ev_cutN mult_psi (y.1 + y.2) i, ev_add y.1 y.2 i, ev_neg (cutL b J m hδ hs T x.2.1) i] with z g1 g2 g3 g4 g5 g6 g7 g8 g9
    rw [g7, g8, g9, g6]
    rw [g4, g5, mulM_apply, g3.1] at g1
    rw [mulM_apply, g3.2] at g2
    by_cases h0 : psi z.1 = 0
    · rw [h0]; ring
    · have h3 := abs_le.1 (not_lt.1 fun h => h0 (psi_zero z.1 h))
      rw [kR_one h (by linarith [h3.1]) (by linarith [h3.2])] at g1
      linear_combination psi z.1 * fe ρ z.1 * ((mC ρ θ 1 z.1 + mS ρ θ 1 z.1) * g1 + (mC ρ θ 1 z.1 - mS ρ θ 1 z.1) * g2) - psi z.1 * (ev y.1 i z + ev y.2 i z) * fe_mul (ρ := ρ) (θ := θ) z.1
  have b0 : x.2.1 = 0 := by
    refine hl.eq_zero hs T (fun s hs' => ?_) (a := x.2.1) ?_
    · rw [psi_one hs', mul_one]
      exact mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (neckMatrix_pos h ⟨zero_le_one, le_rfl⟩).2.1
    · have h1 := congrArg lam key
      rw [hl.loc mult_psi fun s => psi_one, map_neg] at h1
      have h2 : lam (y.1 + y.2) = 0 := (smul_eq_zero.1 a0).resolve_left (by norm_num)
      rw [h2] at h1
      exact neg_eq_zero.1 h1.symm
  have m0 : mulM n m hδ h y = 0 := Prod.ext (by rwa [b0, map_zero, add_zero] at e1') e2'
  have y0 : y = 0 := (map_eq_zero_iff _ (mulM n m hδ h).injective).1 m0
  exact Prod.ext ((map_eq_zero_iff _ (B n m hδ R).injective).1 y0) (Prod.ext b0 u0)

theorem totL_bijective (hl : IsAverage (b := b) hs lam μ) {R : ℝ} (hR : 4 ≤ R) : Function.Bijective (totL lam hs b U h R) := by
  have hb : Function.Bijective (totA n m hδ J S U h R : (P n m hδ × (kerLoops J S × U)) →L[ℝ] (((Fin n → H m hδ) × U) × ((Fin n → H m hδ) × kerLoops J S))) := (totA n m hδ J S U h R).bijective
  have hF : (totA n m hδ J S U h R : (P n m hδ × (kerLoops J S × U)) →L[ℝ] (((Fin n → H m hδ) × U) × ((Fin n → H m hδ) × kerLoops J S))).IsFredholm := isFredholm_of_surjective_of_finite_ker hb.2 (by rw [LinearMap.ker_eq_bot.2 hb.1]; infer_instance)
  have hK : IsCompactOperator (totF hs b m hδ U h R ∘L totG lam U R) := (isCompactOperator_of_locallyCompactSpace_dom (totG lam U R)).clm_comp (totF hs b m hδ U h R)
  exact bijective_of_compact hF hb hK (totL_injective hs h hl hR)

/-- **The total gluing map as an isomorphism.** -/
def totE (hl : IsAverage (b := b) hs lam μ) (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U] {R : ℝ} (hR : 4 ≤ R) : (P n m hδ × (kerLoops J S × U)) ≃L[ℝ] (((Fin n → H m hδ) × U) × ((Fin n → H m hδ) × kerLoops J S)) :=
  ContinuousLinearEquiv.ofBijective (totL lam hs b U h R) (LinearMap.ker_eq_bot.2 (totL_bijective hs h hl hR).1) (LinearMap.range_eq_top.2 (totL_bijective hs h hl hR).2)

theorem totE_apply (hl : IsAverage (b := b) hs lam μ) {R : ℝ} (hR : 4 ≤ R) (x : P n m hδ × (kerLoops J S × U)) : totE hs h hl U hR x = totL lam hs b U h R x := rfl

/-! ## 3. The operators -/

section Ops

variable {Z₁ Z₂ : Fin n → Fin n → ℝ × ℝ → ℝ} (c : NeckCoef Z₁ Z₂ (matS b S))

/-- `β(s - 5) (1 - β)`. -/
theorem test_x₁ (r : ℝ) : IsTest1 fun s => β₀ (s - r - 3) * (1 - β₀ s) := by
  refine isTest1_of (L := 4 + |r|) ((isCutoff_stdCutoff.smooth.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)).mul (contDiff_const.sub isCutoff_stdCutoff.smooth)) fun s h => ?_
  have h1 := le_abs_self r
  have h2 := abs_nonneg r
  rcases lt_abs.1 h with h | h
  · rw [isCutoff_stdCutoff.zero_of_ge (by linarith), zero_mul]
  · rw [isCutoff_stdCutoff.one_of_le s (by linarith), sub_self, mul_zero]

theorem test_x₂ (r : ℝ) : IsTest1 fun s => β₀ (-s - r - 3) * β₀ s := by
  refine isTest1_of (L := 4 + |r|) ((isCutoff_stdCutoff.smooth.comp ((contDiff_neg.sub contDiff_const).sub contDiff_const)).mul isCutoff_stdCutoff.smooth) fun s h => ?_
  have h1 := le_abs_self r
  have h2 := abs_nonneg r
  rcases lt_abs.1 h with h | h
  · rw [isCutoff_stdCutoff.zero_of_ge (s := s) (by linarith), mul_zero]
  · rw [isCutoff_stdCutoff.zero_of_ge (by linarith), zero_mul]

variable (J) in
/-- **The operator on the common constant**: `b ↦ (D_{Z₁}((1 - β) b), D_{Z₂}(β b))`; `(1 - β) b` and `β b` are cut off where `Z₁`, `Z₂` agree with `S`, and `D_S ((1 - β) b) = -β' b`, `D_S (β b) = β' b`. -/
def colN (k : ℕ) (hδ : 0 ≤ δ) (hs : IsLoopSmooth S) (c : NeckCoef Z₁ Z₂ (matS b S)) : kerLoops J S →L[ℝ] P n k hδ :=
  difP J hs c ∘L (cutC b J (k + 1) hδ hs (test_x₁ 4)).prod (cutC b J (k + 1) hδ hs (test_x₂ 4)) + (-(cutC b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff))).prod (cutC b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff))

/-- The cut-off functions in `colN` can be taken farther away. -/
theorem colN_eq {R : ℝ} (hR : 4 ≤ R) (a : kerLoops J S) : colN J k hδ hs c a = difP J hs c (cutL b J (k + 1) hδ hs (test_x₁ R) a, cutL b J (k + 1) hδ hs (test_x₂ R) a) + (-cutL b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff) a, cutL b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff) a) := by
  change difP J hs c (cutL b J (k + 1) hδ hs (test_x₁ 4) a, cutL b J (k + 1) hδ hs (test_x₂ 4) a) + _ = _
  refine congrArg₂ (· + ·) ?_ rfl
  rw [← difP_eta hs c, ← difP_eta hs c (cutL b J (k + 1) hδ hs (test_x₁ R) a, _)]
  refine congrArg _ (Prod.ext (ext_ev fun i => ?_) (ext_ev fun i => ?_))
  · change ∀ᵐ x ∂cyl, ev (cutN n (k + 1) hδ (fun s => β₀ (-2 + s)) (mult_cutM isCutoff_stdCutoff (-2)) (cutL b J (k + 1) hδ hs (test_x₁ 4) a)) i x = ev (cutN n (k + 1) hδ (fun s => β₀ (-2 + s)) (mult_cutM isCutoff_stdCutoff (-2)) (cutL b J (k + 1) hδ hs (test_x₁ R) a)) i x
    filter_upwards [ev_cutN (mult_cutM isCutoff_stdCutoff (-2)) (cutL b J (k + 1) hδ hs (test_x₁ 4) a) i, ev_cutN (mult_cutM isCutoff_stdCutoff (-2)) (cutL b J (k + 1) hδ hs (test_x₁ R) a) i, ev_cutL (b := b) (m := k + 1) (hδ := hδ) hs (test_x₁ 4) a i, ev_cutL (b := b) (m := k + 1) (hδ := hδ) hs (test_x₁ R) a i] with x a1 a2 a3 a4
    rw [a1, a2, a3, a4]
    rcases le_or_gt 3 x.1 with h | h
    · rw [isCutoff_stdCutoff.zero_of_ge (by linarith : 1 ≤ -2 + x.1), zero_mul, zero_mul]
    · rw [isCutoff_stdCutoff.one_of_le (x.1 - 4 - 3) (by linarith), isCutoff_stdCutoff.one_of_le (x.1 - R - 3) (by linarith)]
  · change ∀ᵐ x ∂cyl, ev (cutN n (k + 1) hδ (fun s => β₀ (-2 - s)) (mult_cutP isCutoff_stdCutoff (-2)) (cutL b J (k + 1) hδ hs (test_x₂ 4) a)) i x = ev (cutN n (k + 1) hδ (fun s => β₀ (-2 - s)) (mult_cutP isCutoff_stdCutoff (-2)) (cutL b J (k + 1) hδ hs (test_x₂ R) a)) i x
    filter_upwards [ev_cutN (mult_cutP isCutoff_stdCutoff (-2)) (cutL b J (k + 1) hδ hs (test_x₂ 4) a) i, ev_cutN (mult_cutP isCutoff_stdCutoff (-2)) (cutL b J (k + 1) hδ hs (test_x₂ R) a) i, ev_cutL (b := b) (m := k + 1) (hδ := hδ) hs (test_x₂ 4) a i, ev_cutL (b := b) (m := k + 1) (hδ := hδ) hs (test_x₂ R) a i] with x a1 a2 a3 a4
    rw [a1, a2, a3, a4]
    rcases le_or_gt x.1 (-3) with h | h
    · rw [isCutoff_stdCutoff.zero_of_ge (by linarith : 1 ≤ -2 - x.1), zero_mul, zero_mul]
    · rw [isCutoff_stdCutoff.one_of_le (-x.1 - 4 - 3) (by linarith), isCutoff_stdCutoff.one_of_le (-x.1 - R - 3) (by linarith)]

theorem hasDerivAt_comp_sub (r s : ℝ) : HasDerivAt (fun s => β₀ (s - r)) (deriv β₀ (s - r)) s :=
  (HasDerivAt.comp (h₂ := β₀) (h := fun s => s - r) s (hasDerivAt_cut (s - r)) ((hasDerivAt_id' s).sub_const r)).congr_deriv (mul_one _)
theorem hasDerivAt_comp_neg (r s : ℝ) : HasDerivAt (fun s => β₀ (-s - r)) (-deriv β₀ (-s - r)) s :=
  (HasDerivAt.comp (h₂ := β₀) (h := fun s => -s - r) s (hasDerivAt_cut (-s - r)) ((hasDerivAt_id' s).fun_neg.sub_const r)).congr_deriv (by ring)

theorem deriv_zero' {s : ℝ} (h : 1 < |s|) : deriv β₀ s = 0 := by
  rcases lt_abs.1 h with h' | h'
  · have : β₀ =ᶠ[𝓝 s] fun _ => 0 := by filter_upwards [Ioi_mem_nhds h'] with x hx using isCutoff_stdCutoff.zero_of_ge (le_of_lt hx)
    rw [this.deriv_eq, deriv_const]
  · have : β₀ =ᶠ[𝓝 s] fun _ => 1 := by filter_upwards [Iio_mem_nhds (by linarith : s < -1)] with x hx using isCutoff_stdCutoff.one_of_le _ (le_of_lt hx)
    rw [this.deriv_eq, deriv_const]

theorem test_d₁ : IsTest1 fun s => deriv β₀ (s - 3) := isTest1_of (L := 4) ((contDiff_infty_iff_deriv.1 isCutoff_stdCutoff.smooth).2.comp (contDiff_id.sub contDiff_const)) fun s h => deriv_zero' (by
  rcases lt_abs.1 h with h | h
  · exact lt_abs.2 (Or.inl (by linarith))
  · exact lt_abs.2 (Or.inr (by linarith)))

theorem test_d₂ : IsTest1 fun s => -deriv β₀ (-s - 3) := isTest1_of (L := 4) ((contDiff_infty_iff_deriv.1 isCutoff_stdCutoff.smooth).2.comp (contDiff_neg.sub contDiff_const)).neg fun s h => by
  rw [deriv_zero', neg_zero]
  rcases lt_abs.1 h with h | h
  · exact lt_abs.2 (Or.inr (by linarith))
  · exact lt_abs.2 (Or.inl (by linarith))

theorem test_of_deriv {χ χ' : ℝ → ℝ} (h : IsTest1 χ) (hd : ∀ s, HasDerivAt χ (χ' s) s) : IsTest1 χ' := by
  have : χ' = deriv χ := funext fun s => (hd s).deriv.symm
  exact this ▸ h.deriv

/-- Two operators which agree where `χ ≠ 0`. -/
theorem cut_dOp_eq {J' : Fin n → Fin n → ℝ} {χ q : ℝ → ℝ} (hχ : ∀ l, Mult l χ) (hq : ∀ l, Mult l q) (hd : ∀ s, HasDerivAt χ (q s) s) {Z Z' : Fin n → Fin n → ℝ × ℝ → ℝ} (h : IsCoefMat Z) (h' : IsCoefMat Z') (e : ∀ i l x, χ x.1 * (Z i l x - Z' i l x) = 0) (u : Fin n → H (k + 1) hδ) :
    cutN n k hδ χ hχ (dOp k hδ J' Z h u) = cutN n k hδ χ hχ (dOp k hδ J' Z' h' u) := by
  have h1 := dOp_cut (J' := J') hχ hq hd h h (fun i l x => by rw [sub_self, mul_zero]) u
  rw [dOp_cut (J' := J') hχ hq hd h h' e u] at h1
  exact (add_right_cancel h1).symm

theorem dOp_eq_of_cut {J' : Fin n → Fin n → ℝ} {χ q : ℝ → ℝ} (hχ : ∀ l, Mult l χ) (hq : ∀ l, Mult l q) (hd : ∀ s, HasDerivAt χ (q s) s) {Z Z' : Fin n → Fin n → ℝ × ℝ → ℝ} (h : IsCoefMat Z) (h' : IsCoefMat Z') (e : ∀ i l x, χ x.1 * (Z i l x - Z' i l x) = 0) {u : Fin n → H (k + 1) hδ} (hu : cutN n (k + 1) hδ χ hχ u = u) :
    dOp k hδ J' Z h u = dOp k hδ J' Z' h' u := by
  have h1 := dOp_cut (J' := J') hχ hq hd h h' e u
  rw [← dOp_cut (J' := J') hχ hq hd h' h' (fun i l x => by rw [sub_self, mul_zero]) u, hu] at h1
  exact h1

theorem cutN_cutL_zero {f χ : ℝ → ℝ} (hf : ∀ l, Mult l f) (hχ : IsTest1 χ) (e : ∀ s, f s * χ s = 0) (a : kerLoops J S) : cutN n m hδ f hf (cutL b J m hδ hs hχ a) = 0 := ext_ev fun i => by
  filter_upwards [ev_cutN hf (cutL b J m hδ hs hχ a) i, ev_cutL (b := b) (m := m) (hδ := hδ) hs hχ a i, ev_zero (m := m) (hδ := hδ) i] with x a1 a2 a3
  rw [a1, a2, a3]; linear_combination lp b a i x * e x.1

theorem hasDerivAt_x₁ (r s : ℝ) : HasDerivAt (fun s => β₀ (s - r - 3) * (1 - β₀ s)) (deriv β₀ (s - r - 3) * (1 - β₀ s) + β₀ (s - r - 3) * (0 - deriv β₀ s)) s := by
  have h1 : HasDerivAt (fun s => β₀ (s - r - 3)) (deriv β₀ (s - r - 3)) s := by
    have := hasDerivAt_comp_sub (r + 3) s
    simpa only [sub_add_eq_sub_sub] using this
  exact h1.mul ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_cut s))

theorem hasDerivAt_x₂ (r s : ℝ) : HasDerivAt (fun s => β₀ (-s - r - 3) * β₀ s) (-deriv β₀ (-s - r - 3) * β₀ s + β₀ (-s - r - 3) * deriv β₀ s) s := by
  have h1 : HasDerivAt (fun s => β₀ (-s - r - 3)) (-deriv β₀ (-s - r - 3)) s := by
    have := hasDerivAt_comp_neg (r + 3) s
    simpa only [sub_add_eq_sub_sub] using this
  exact h1.mul (hasDerivAt_cut s)

/-- The common constant on the first cylinder, seen from the middle of the neck. -/
theorem sh_colN₁ (hS : IsSymm S) {R : ℝ} (hR : 4 ≤ R) (a : kerLoops J S) : shN n k hδ (-R) (colN J k hδ hs c a).1 = dOp k hδ (matJ b J) (shZ (-R) Z₁) (isCoef_shZ (-R) c.h₁) (cutL b J (k + 1) hδ hs (test_k₁ R) a) - cutL b J k hδ hs test_d₁ a := by
  have T' := test_of_deriv (test_x₁ R) (hasDerivAt_x₁ R)
  have Te : IsTest1 fun s => deriv β₀ (s - R - 3) := isTest1_of (L := 4 + |R|) ((contDiff_infty_iff_deriv.1 isCutoff_stdCutoff.smooth).2.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)) fun s h => deriv_zero' (by
    have h1 := le_abs_self R
    have h2 := abs_nonneg R
    rcases lt_abs.1 h with h | h
    · exact lt_abs.2 (Or.inl (by linarith))
    · exact lt_abs.2 (Or.inr (by linarith)))
  have e1 : (colN J k hδ hs c a).1 = dOp k hδ (matJ b J) Z₁ c.h₁ (cutL b J (k + 1) hδ hs (test_x₁ R) a) - cutL b J k hδ hs Te a := by
    rw [colN_eq hs c hR]
    change dOp k hδ (matJ b J) Z₁ c.h₁ (cutL b J (k + 1) hδ hs (test_x₁ R) a) - dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) (cutL b J (k + 1) hδ hs (test_x₁ R) a) + -cutL b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff) a = _
    rw [dOp_cutL hs (test_x₁ R) T' hS (hasDerivAt_x₁ R), ← cutL_add hs T' (isTest1_deriv_cut isCutoff_stdCutoff) Te (fun s => ?_) a]
    · abel
    · rcases le_or_gt s 1 with h | h
      · rw [deriv_zero' (s := s - R - 3) (lt_abs.2 (Or.inr (by linarith))), isCutoff_stdCutoff.one_of_le (s - R - 3) (by linarith)]; ring
      · rw [deriv_zero' (s := s) (lt_abs.2 (Or.inl h)), isCutoff_stdCutoff.zero_of_ge h.le]; ring
  rw [e1, map_sub, shN_dOp, shN_cutL hs (test_x₁ R) (test_k₁ R) (-R) (fun s => ?_), shN_cutL hs Te test_d₁ (-R) (fun s => ?_)]
  · rw [show s - -R - R - 3 = s - 3 by ring]
  · rw [k₁, show s - -R - R - 3 = s - 3 by ring, sub_neg_eq_add]

/-- The common constant on the second cylinder, seen from the middle of the neck. -/
theorem sh_colN₂ (hS : IsSymm S) {R : ℝ} (hR : 4 ≤ R) (a : kerLoops J S) : shN n k hδ R (colN J k hδ hs c a).2 = dOp k hδ (matJ b J) (shZ R Z₂) (isCoef_shZ R c.h₂) (cutL b J (k + 1) hδ hs (test_k₂ R) a) - cutL b J k hδ hs test_d₂ a := by
  have T' := test_of_deriv (test_x₂ R) (hasDerivAt_x₂ R)
  have Te : IsTest1 fun s => -deriv β₀ (-s - R - 3) := isTest1_of (L := 4 + |R|) ((contDiff_infty_iff_deriv.1 isCutoff_stdCutoff.smooth).2.comp ((contDiff_neg.sub contDiff_const).sub contDiff_const)).neg fun s h => by
    rw [deriv_zero', neg_zero]
    have h1 := le_abs_self R
    have h2 := abs_nonneg R
    rcases lt_abs.1 h with h | h
    · exact lt_abs.2 (Or.inr (by linarith))
    · exact lt_abs.2 (Or.inl (by linarith))
  have e1 : (colN J k hδ hs c a).2 = dOp k hδ (matJ b J) Z₂ c.h₂ (cutL b J (k + 1) hδ hs (test_x₂ R) a) - cutL b J k hδ hs Te a := by
    rw [colN_eq hs c hR]
    change dOp k hδ (matJ b J) Z₂ c.h₂ (cutL b J (k + 1) hδ hs (test_x₂ R) a) - dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) (cutL b J (k + 1) hδ hs (test_x₂ R) a) + cutL b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff) a = _
    rw [dOp_cutL hs (test_x₂ R) T' hS (hasDerivAt_x₂ R), ← cutL_add hs Te (isTest1_deriv_cut isCutoff_stdCutoff) T' (fun s => ?_) a]
    · abel
    · rcases le_or_gt (-1) s with h | h
      · rw [deriv_zero' (s := -s - R - 3) (lt_abs.2 (Or.inr (by linarith))), isCutoff_stdCutoff.one_of_le (-s - R - 3) (by linarith)]; ring
      · rw [deriv_zero' (s := s) (lt_abs.2 (Or.inr (by linarith))), isCutoff_stdCutoff.one_of_le s h.le]; ring
  rw [e1, map_sub, shN_dOp, shN_cutL hs (test_x₂ R) (test_k₂ R) R (fun s => ?_), shN_cutL hs Te test_d₂ R (fun s => ?_)]
  · rw [show -(s - R) - R - 3 = -s - 3 by ring]
  · rw [k₂, show -(s - R) - R - 3 = -s - 3 by ring]

/-- `c'`. -/
def dc (ρ θ : ℝ → ℝ) (s : ℝ) : ℝ := 1 * (deriv ρ s * mC ρ θ 1 s - deriv θ s * mS ρ θ 1 s)
/-- `σ'`. -/
def ds (ρ θ : ℝ → ℝ) (s : ℝ) : ℝ := 1 * (deriv ρ s * mS ρ θ 1 s + deriv θ s * mC ρ θ 1 s)

include h in
theorem lims_c : Lims (mC ρ θ 1) (dc ρ θ) 1 (Real.cos (1 * (Real.pi / 2))) := lims_mC h 1
include h in
theorem lims_s : Lims (mS ρ θ 1) (ds ρ θ) 0 (Real.sin (1 * (Real.pi / 2))) := lims_mS h 1

include h c in
theorem coef_c₁ {R : ℝ} (hR : 6 ≤ R) (i l : Fin n) (x : ℝ × ℝ) : mC ρ θ 1 x.1 * (glZ Z₁ Z₂ (matS b S) R i l x - shZ (-R) Z₁ i l x) = 0 := by
  rcases le_or_gt 1 x.1 with h' | h'
  · rw [fc_right h h', zero_mul]
  · rw [c.glZ_left i l (by linarith), sub_self, mul_zero]

include h c in
theorem coef_s₂ {R : ℝ} (hR : 6 ≤ R) (i l : Fin n) (x : ℝ × ℝ) : mS ρ θ 1 x.1 * (glZ Z₁ Z₂ (matS b S) R i l x - shZ R Z₂ i l x) = 0 := by
  rcases le_or_gt x.1 (-1) with h' | h'
  · rw [fs_left h h', zero_mul]
  · rw [c.glZ_right i l (by linarith), sub_self, mul_zero]

include h c in
theorem coef_s₁ {R : ℝ} (hR : 6 ≤ R) (i l : Fin n) (x : ℝ × ℝ) : mS ρ θ 1 x.1 * (matS b S i l x - shZ (-R) Z₁ i l x) = 0 := by
  rcases le_or_gt x.1 (-1) with h' | h'
  · rw [fs_left h h', zero_mul]
  · rw [c.shZ₁ i l (by linarith), sub_self, mul_zero]

include h c in
theorem coef_c₂ {R : ℝ} (hR : 6 ≤ R) (i l : Fin n) (x : ℝ × ℝ) : mC ρ θ 1 x.1 * (matS b S i l x - shZ R Z₂ i l x) = 0 := by
  rcases le_or_gt 1 x.1 with h' | h'
  · rw [fc_right h h', zero_mul]
  · rw [c.shZ₂ i l (by linarith), sub_self, mul_zero]

include c in
theorem coef_Psi {R : ℝ} (hR : 6 ≤ R) (i l : Fin n) (x : ℝ × ℝ) : Psi x.1 * (glZ Z₁ Z₂ (matS b S) R i l x - matS b S i l x) = 0 := by
  rcases le_or_gt 5 |x.1| with h' | h'
  · rw [show Psi x.1 = 0 from theta_eq_zero isCutoff_stdCutoff 3 (by linarith), zero_mul]
  · have := abs_lt.1 h'
    rw [c.glZ_left i l (by linarith), c.shZ₁ i l (by linarith), sub_self, mul_zero]

/-- The two shifted operators. -/
def pairD (J : ComplexStr V) (c : NeckCoef Z₁ Z₂ (matS b S)) (R : ℝ) (y : P n (k + 1) hδ) : P n k hδ := (dOp k hδ (matJ b J) (shZ (-R) Z₁) (isCoef_shZ (-R) c.h₁) y.1, dOp k hδ (matJ b J) (shZ R Z₂) (isCoef_shZ R c.h₂) y.2)

theorem glued_mulM {R : ℝ} (hR : 6 ≤ R) (y : P n (k + 1) hδ) : dOp k hδ (matJ b J) (glZ Z₁ Z₂ (matS b S) R) (c.isCoef_glZ R) (mulM n (k + 1) hδ h y).1 = (mulM n k hδ h (pairD J c R y)).1 +
    (cutN n k hδ _ (mult_of_isTest1 (lims_c h).test_deriv) (lowN n k hδ y.1) + cutN n k hδ _ (mult_of_isTest1 (lims_s h).test_deriv) (lowN n k hδ y.2)) := by
  change dOp k hδ (matJ b J) (glZ Z₁ Z₂ (matS b S) R) (c.isCoef_glZ R) (cutN n (k + 1) hδ _ (h.mult_mC 1) y.1 + cutN n (k + 1) hδ _ (h.mult_mS 1) y.2) = cutN n k hδ _ (h.mult_mC 1) (dOp k hδ (matJ b J) (shZ (-R) Z₁) (isCoef_shZ (-R) c.h₁) y.1) + cutN n k hδ _ (h.mult_mS 1) (dOp k hδ (matJ b J) (shZ R Z₂) (isCoef_shZ R c.h₂) y.2) + _
  rw [map_add, dOp_cut (h.mult_mC 1) (mult_of_isTest1 (lims_c h).test_deriv) (lims_c h).hasDeriv _ (isCoef_shZ (-R) c.h₁) (coef_c₁ h c hR), dOp_cut (h.mult_mS 1) (mult_of_isTest1 (lims_s h).test_deriv) (lims_s h).hasDeriv _ (isCoef_shZ R c.h₂) (coef_s₂ h c hR)]
  abel

theorem anti_mulM {R : ℝ} (hR : 6 ≤ R) (y : P n (k + 1) hδ) : dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) (mulM n (k + 1) hδ h y).2 = (mulM n k hδ h (pairD J c R y)).2 +
    (cutN n k hδ _ (mult_of_isTest1 (lims_c h).test_deriv) (lowN n k hδ y.2) - cutN n k hδ _ (mult_of_isTest1 (lims_s h).test_deriv) (lowN n k hδ y.1)) := by
  change dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) (cutN n (k + 1) hδ _ (h.mult_mC 1) y.2 - cutN n (k + 1) hδ _ (h.mult_mS 1) y.1) = cutN n k hδ _ (h.mult_mC 1) (dOp k hδ (matJ b J) (shZ R Z₂) (isCoef_shZ R c.h₂) y.2) - cutN n k hδ _ (h.mult_mS 1) (dOp k hδ (matJ b J) (shZ (-R) Z₁) (isCoef_shZ (-R) c.h₁) y.1) + _
  rw [map_sub, dOp_cut (h.mult_mC 1) (mult_of_isTest1 (lims_c h).test_deriv) (lims_c h).hasDeriv _ (isCoef_shZ R c.h₂) (coef_c₂ h c hR), dOp_cut (h.mult_mS 1) (mult_of_isTest1 (lims_s h).test_deriv) (lims_s h).hasDeriv _ (isCoef_shZ (-R) c.h₁) (coef_s₁ h c hR)]
  abel

include h in
theorem test_w₀' : IsTest1 fun s => 0 - dc ρ θ s - ds ρ θ s := test_of_deriv (test_w₀ h) fun s => ((hasDerivAt_const s (1 : ℝ)).sub ((lims_c h).hasDeriv s)).sub ((lims_s h).hasDeriv s)
include h in
theorem test_w₁' : IsTest1 fun s => dc ρ θ s - ds ρ θ s - 2 * deriv β₀ s := test_of_deriv (test_w₁ h) fun s => ((((lims_c h).hasDeriv s).sub ((lims_s h).hasDeriv s)).sub ((hasDerivAt_cut s).const_mul 2)).add_const 1

/-- `D(w₀ a) = w₀' a` on the glued cylinder. -/
theorem glued_w₀ (hS : IsSymm S) {R : ℝ} (hR : 6 ≤ R) (a : kerLoops J S) : dOp k hδ (matJ b J) (glZ Z₁ Z₂ (matS b S) R) (c.isCoef_glZ R) (cutL b J (k + 1) hδ hs (test_w₀ h) a) = cutL b J k hδ hs (test_w₀' h) a := by
  have hu : cutN n (k + 1) hδ Psi (mult_of_isTest1 test_Psi) (cutL b J (k + 1) hδ hs (test_w₀ h) a) = cutL b J (k + 1) hδ hs (test_w₀ h) a := cutN_cutL hs (test_w₀ h) (test_w₀ h) _ (fun s => by
    rw [mul_comm]
    refine mul_Psi (fun s hs' => ?_) s
    rcases lt_abs.1 hs' with h' | h'
    · rw [w₀, fc_right h h'.le, fs_right h h'.le]; ring
    · rw [w₀, fc_left h (by linarith), fs_left h (by linarith)]; ring) a
  rw [dOp_eq_of_cut (mult_of_isTest1 test_Psi) (mult_of_isTest1 test_Psi.deriv) (fun s => (test_Psi.smooth.differentiable (by simp) s).hasDerivAt) (c.isCoef_glZ R) (isCoef_matS hs) (coef_Psi c hR) hu]
  exact dOp_cutL hs (test_w₀ h) (test_w₀' h) hS (fun s => ((hasDerivAt_const s (1 : ℝ)).sub ((lims_c h).hasDeriv s)).sub ((lims_s h).hasDeriv s)) a

theorem dc_zero' (h : NeckMatrix ρ θ) {s : ℝ} (hs : 1 < |s|) : dc ρ θ s = 0 := (lims_c h).deriv_zero hs
theorem ds_zero' (h : NeckMatrix ρ θ) {s : ℝ} (hs : 1 < |s|) : ds ρ θ s = 0 := (lims_s h).deriv_zero hs

/-- The operator on the common constant, on the glued cylinder. -/
theorem glued_kR (hS : IsSymm S) {R : ℝ} (hR : 6 ≤ R) (a : kerLoops J S) : dOp k hδ (matJ b J) (glZ Z₁ Z₂ (matS b S) R) (c.isCoef_glZ R) (cutL b J (k + 1) hδ hs (test_kR h R) a) = (mulM n k hδ h (B n k hδ R (colN J k hδ hs c a))).1 := by
  have t1 := isTest1_mul (test_k₁ R) (h.smooth_mC 1)
  have t2 := isTest1_mul (test_k₂ R) (h.smooth_mS 1)
  have e1 : cutL b J (k + 1) hδ hs (test_kR h R) a = cutN n (k + 1) hδ _ (h.mult_mC 1) (cutL b J (k + 1) hδ hs (test_k₁ R) a) + cutN n (k + 1) hδ _ (h.mult_mS 1) (cutL b J (k + 1) hδ hs (test_k₂ R) a) + cutL b J (k + 1) hδ hs (test_w₀ h) a := by
    rw [cutN_cutL hs (test_k₁ R) t1 _ (fun _ => rfl), cutN_cutL hs (test_k₂ R) t2 _ (fun _ => rfl), cutL_add hs t1 t2 (isTest1_add t1 t2) (fun _ => rfl), cutL_add hs (isTest1_add t1 t2) (test_w₀ h) (test_kR h R) (fun _ => rfl)]
  rw [e1, map_add, map_add, dOp_cut (h.mult_mC 1) (mult_of_isTest1 (lims_c h).test_deriv) (lims_c h).hasDeriv _ (isCoef_shZ (-R) c.h₁) (coef_c₁ h c hR), dOp_cut (h.mult_mS 1) (mult_of_isTest1 (lims_s h).test_deriv) (lims_s h).hasDeriv _ (isCoef_shZ R c.h₂) (coef_s₂ h c hR), glued_w₀ hs h c hS hR]
  change _ = cutN n k hδ _ (h.mult_mC 1) (shN n k hδ (-R) (colN J k hδ hs c a).1) + cutN n k hδ _ (h.mult_mS 1) (shN n k hδ R (colN J k hδ hs c a).2)
  rw [sh_colN₁ hs c hS (by linarith), sh_colN₂ hs c hS (by linarith), map_sub, map_sub, cutN_cutL_zero hs (h.mult_mC 1) test_d₁ (fun s => ?_), cutN_cutL_zero hs (h.mult_mS 1) test_d₂ (fun s => ?_), lowN_cutL, lowN_cutL]
  · have e2 : cutN n k hδ _ (mult_of_isTest1 (lims_c h).test_deriv) (cutL b J k hδ hs (test_k₁ R) a) + cutN n k hδ _ (mult_of_isTest1 (lims_s h).test_deriv) (cutL b J k hδ hs (test_k₂ R) a) + cutL b J k hδ hs (test_w₀' h) a = 0 := ext_ev fun i => by
      filter_upwards [ev_add (cutN n k hδ _ (mult_of_isTest1 (lims_c h).test_deriv) (cutL b J k hδ hs (test_k₁ R) a) + cutN n k hδ _ (mult_of_isTest1 (lims_s h).test_deriv) (cutL b J k hδ hs (test_k₂ R) a)) (cutL b J k hδ hs (test_w₀' h) a) i,
        ev_add (cutN n k hδ _ (mult_of_isTest1 (lims_c h).test_deriv) (cutL b J k hδ hs (test_k₁ R) a)) (cutN n k hδ _ (mult_of_isTest1 (lims_s h).test_deriv) (cutL b J k hδ hs (test_k₂ R) a)) i, ev_cutN (mult_of_isTest1 (lims_c h).test_deriv) (cutL b J k hδ hs (test_k₁ R) a) i, ev_cutN (mult_of_isTest1 (lims_s h).test_deriv) (cutL b J k hδ hs (test_k₂ R) a) i,
        ev_cutL (b := b) (m := k) (hδ := hδ) hs (test_k₁ R) a i, ev_cutL (b := b) (m := k) (hδ := hδ) hs (test_k₂ R) a i, ev_cutL (b := b) (m := k) (hδ := hδ) hs (test_w₀' h) a i, ev_zero (m := k) (hδ := hδ) i] with x a1 a2 a3 a4 a5 a6 a7 a8
      rw [a1, a2, a3, a4, a5, a6, a7, a8]
      rcases le_or_gt |x.1| 1 with h' | h'
      · have := abs_le.1 h'
        rw [k₁_one (by linarith) (by linarith), k₂_one (by linarith) (by linarith)]; ring
      · rw [dc_zero' h h', ds_zero' h h']; ring
    rw [sub_zero, sub_zero, ← add_zero (cutN n k hδ _ (h.mult_mC 1) _ + cutN n k hδ _ (h.mult_mS 1) _), ← e2]; abel
  · rcases le_or_gt s (-1) with h' | h'
    · rw [fs_left h h', zero_mul]
    · rw [deriv_zero' (s := -s - 3) (lt_abs.2 (Or.inr (by linarith))), neg_zero, mul_zero]
  · rcases le_or_gt 1 s with h' | h'
    · rw [fc_right h h', zero_mul]
    · rw [deriv_zero' (s := s - 3) (lt_abs.2 (Or.inr (by linarith))), mul_zero]

theorem hasDerivAt_k₁ (R s : ℝ) : HasDerivAt (k₁ R) (deriv β₀ (s - 3) * (1 - β₀ (s + R)) + β₀ (s - 3) * (0 - deriv β₀ (s + R))) s := by
  have h1 := hasDerivAt_comp_sub (-R) s
  simp only [sub_neg_eq_add] at h1
  exact (hasDerivAt_comp_sub 3 s).mul ((hasDerivAt_const s (1 : ℝ)).sub h1)

theorem hasDerivAt_k₂ (R s : ℝ) : HasDerivAt (k₂ R) (-deriv β₀ (-s - 3) * β₀ (s - R) + β₀ (-s - 3) * deriv β₀ (s - R)) s := (hasDerivAt_comp_neg 3 s).mul (hasDerivAt_comp_sub R s)

/-- The operator on the common constant does not appear in the anti-glued part. -/
theorem anti_colN (hS : IsSymm S) {R : ℝ} (hR : 6 ≤ R) (a : kerLoops J S) : (mulM n k hδ h (B n k hδ R (colN J k hδ hs c a))).2 = 0 := by
  have neg : ∀ {a b c : ℝ}, a * (b - c) = 0 → a * (c - b) = 0 := fun h => by linear_combination -h
  have T1 := test_of_deriv (test_k₁ R) (hasDerivAt_k₁ R)
  have T2 := test_of_deriv (test_k₂ R) (hasDerivAt_k₂ R)
  change cutN n k hδ _ (h.mult_mC 1) (shN n k hδ R (colN J k hδ hs c a).2) - cutN n k hδ _ (h.mult_mS 1) (shN n k hδ (-R) (colN J k hδ hs c a).1) = 0
  rw [sh_colN₁ hs c hS (by linarith), sh_colN₂ hs c hS (by linarith), map_sub, map_sub, cut_dOp_eq (h.mult_mC 1) (mult_of_isTest1 (lims_c h).test_deriv) (lims_c h).hasDeriv (isCoef_shZ R c.h₂) (isCoef_matS hs) (fun i l x => neg (coef_c₂ h c hR i l x)),
    cut_dOp_eq (h.mult_mS 1) (mult_of_isTest1 (lims_s h).test_deriv) (lims_s h).hasDeriv (isCoef_shZ (-R) c.h₁) (isCoef_matS hs) (fun i l x => neg (coef_s₁ h c hR i l x)), dOp_cutL hs (test_k₁ R) T1 hS (hasDerivAt_k₁ R), dOp_cutL hs (test_k₂ R) T2 hS (hasDerivAt_k₂ R)]
  have e1 : cutN n k hδ _ (h.mult_mC 1) (cutL b J k hδ hs T2 a) = cutN n k hδ _ (h.mult_mC 1) (cutL b J k hδ hs test_d₂ a) := by
    rw [cutN_cutL hs T2 (isTest1_mul T2 (h.smooth_mC 1)) _ (fun _ => rfl)]
    refine (cutN_cutL hs test_d₂ (isTest1_mul T2 (h.smooth_mC 1)) _ (fun s => ?_) a).symm
    rcases le_or_gt 1 s with h' | h'
    · rw [fc_right h h', zero_mul, zero_mul]
    · rw [isCutoff_stdCutoff.one_of_le (s - R) (by linarith), deriv_zero' (s := s - R) (lt_abs.2 (Or.inr (by linarith)))]; ring
  have e2 : cutN n k hδ _ (h.mult_mS 1) (cutL b J k hδ hs T1 a) = cutN n k hδ _ (h.mult_mS 1) (cutL b J k hδ hs test_d₁ a) := by
    rw [cutN_cutL hs T1 (isTest1_mul T1 (h.smooth_mS 1)) _ (fun _ => rfl)]
    refine (cutN_cutL hs test_d₁ (isTest1_mul T1 (h.smooth_mS 1)) _ (fun s => ?_) a).symm
    rcases le_or_gt s (-1) with h' | h'
    · rw [fs_left h h', zero_mul, zero_mul]
    · rw [isCutoff_stdCutoff.zero_of_ge (s := s + R) (by linarith), deriv_zero' (s := s + R) (lt_abs.2 (Or.inl (by linarith)))]; ring
  rw [e1, e2, sub_self, sub_self, sub_self]

/-- `M N y = M' (y - (l, l))`. -/
theorem mulM_nN (lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S) (y : P n (k + 1) hδ) : mulM n k hδ h (nN h b hs lam y) =
    (cutN n k hδ _ (mult_of_isTest1 (lims_c h).test_deriv) (lowN n k hδ y.1) + cutN n k hδ _ (mult_of_isTest1 (lims_s h).test_deriv) (lowN n k hδ y.2) + cutL b J k hδ hs (test_w₀' h) (avP lam y),
      cutN n k hδ _ (mult_of_isTest1 (lims_c h).test_deriv) (lowN n k hδ y.2) - cutN n k hδ _ (mult_of_isTest1 (lims_s h).test_deriv) (lowN n k hδ y.1) - (cutL b J k hδ hs (test_w₁' h) (avP lam y) + (2 : ℝ) • cutL b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff) (avP lam y))) := by
  set l := avP lam y with hl
  set A₁ := cutN n k hδ _ (mult_of_isTest1 (lims_c h).test_deriv) (lowN n k hδ y.1)
  set A₂ := cutN n k hδ _ (mult_of_isTest1 (lims_c h).test_deriv) (lowN n k hδ y.2)
  set E₁ := cutN n k hδ _ (mult_of_isTest1 (lims_s h).test_deriv) (lowN n k hδ y.1)
  set E₂ := cutN n k hδ _ (mult_of_isTest1 (lims_s h).test_deriv) (lowN n k hδ y.2)
  set r₁ := y.1 - cutL b J (k + 1) hδ hs test_Psi l with hr₁
  set r₂ := y.2 - cutL b J (k + 1) hδ hs test_Psi l with hr₂
  have e0 : nN h b hs lam y = (cutN n k hδ _ (mult_of_isTest1 h.test_ρ) (lowN n k hδ r₁) + cutN n k hδ _ (mult_of_isTest1 h.test_θ) (lowN n k hδ r₂), cutN n k hδ _ (mult_of_isTest1 h.test_ρ) (lowN n k hδ r₂) - cutN n k hδ _ (mult_of_isTest1 h.test_θ) (lowN n k hδ r₁)) := rfl
  have val : ∀ i, ∀ᵐ x ∂cyl, ev (nN h b hs lam y).1 i x = deriv ρ x.1 * (ev y.1 i x - lp b l i x) + deriv θ x.1 * (ev y.2 i x - lp b l i x) ∧ ev (nN h b hs lam y).2 i x = deriv ρ x.1 * (ev y.2 i x - lp b l i x) - deriv θ x.1 * (ev y.1 i x - lp b l i x) := fun i => by
    rw [e0]
    filter_upwards [ev_add (cutN n k hδ _ (mult_of_isTest1 h.test_ρ) (lowN n k hδ r₁)) (cutN n k hδ _ (mult_of_isTest1 h.test_θ) (lowN n k hδ r₂)) i, ev_sub (cutN n k hδ _ (mult_of_isTest1 h.test_ρ) (lowN n k hδ r₂)) (cutN n k hδ _ (mult_of_isTest1 h.test_θ) (lowN n k hδ r₁)) i,
      ev_cutN (mult_of_isTest1 h.test_ρ) (lowN n k hδ r₁) i, ev_cutN (mult_of_isTest1 h.test_ρ) (lowN n k hδ r₂) i, ev_cutN (mult_of_isTest1 h.test_θ) (lowN n k hδ r₁) i, ev_cutN (mult_of_isTest1 h.test_θ) (lowN n k hδ r₂) i,
      ev_sub y.1 (cutL b J (k + 1) hδ hs test_Psi l) i, ev_sub y.2 (cutL b J (k + 1) hδ hs test_Psi l) i, ev_cutL (b := b) (m := k + 1) (hδ := hδ) hs test_Psi l i] with x a1 a2 a3 a4 a5 a6 a7 a8 a9
    have q1 := mul_Psi (fun s hs => h.deriv_ρ hs) x.1
    have q2 := mul_Psi (fun s hs => h.deriv_θ hs) x.1
    rw [a1, a2, a3, a4, a5, a6, ev_lowN, ev_lowN, hr₁, hr₂, a7, a8, a9]
    constructor
    · linear_combination -lp b l i x * (q1 + q2)
    · linear_combination -lp b l i x * (q1 - q2)
  refine Prod.ext (ext_ev fun i => ?_) (ext_ev fun i => ?_)
  · filter_upwards [val i, ev_matL (h.mult_mC 1) (h.mult_mS 1) (nN h b hs lam y) i, ev_add (A₁ + E₂) (cutL b J k hδ hs (test_w₀' h) l) i, ev_add A₁ E₂ i, ev_cutN (mult_of_isTest1 (lims_c h).test_deriv) (lowN n k hδ y.1) i, ev_cutN (mult_of_isTest1 (lims_s h).test_deriv) (lowN n k hδ y.2) i,
      ev_cutL (b := b) (m := k) (hδ := hδ) hs (test_w₀' h) l i] with x v0 a1 a2 a3 a4 a5 a6
    rw [mulM_apply, a1.1, v0.1, v0.2, a2, a3, a4, a5, a6, ev_lowN, ev_lowN, dc, ds]; ring
  · filter_upwards [val i, ev_matL (h.mult_mC 1) (h.mult_mS 1) (nN h b hs lam y) i, ev_sub (A₂ - E₁) (cutL b J k hδ hs (test_w₁' h) l + (2 : ℝ) • cutL b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff) l) i, ev_sub A₂ E₁ i,
      ev_add (cutL b J k hδ hs (test_w₁' h) l) ((2 : ℝ) • cutL b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff) l) i, ev_smul (2 : ℝ) (cutL b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff) l) i,
      ev_cutN (mult_of_isTest1 (lims_c h).test_deriv) (lowN n k hδ y.2) i, ev_cutN (mult_of_isTest1 (lims_s h).test_deriv) (lowN n k hδ y.1) i,
      ev_cutL (b := b) (m := k) (hδ := hδ) hs (test_w₁' h) l i, ev_cutL (b := b) (m := k) (hδ := hδ) hs (isTest1_deriv_cut isCutoff_stdCutoff) l i] with x v0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    rw [mulM_apply, a1.2, v0.1, v0.2, a2, a3, a4, a5, a6, a7, a8, a9, ev_lowN, ev_lowN, dc, ds]; ring

/-! ## 4. The total gluing and the operators -/

/-- The operator on all constants, `(b, u) ↦ colN b + C' u`. -/
def colC (hs : IsLoopSmooth S) (c : NeckCoef Z₁ Z₂ (matS b S)) (C' : U →L[ℝ] P n k hδ) : (kerLoops J S × U) →L[ℝ] P n k hδ := (colN J k hδ hs c).coprod C'

/-- **The operator on the glued cylinder**, `(p, u) ↦ D_{glZ} p + (M B_R C' u)₁`: the other constants are transported by the shifts. -/
def gluedL (J : ComplexStr V) (c : NeckCoef Z₁ Z₂ (matS b S)) (C' : U →L[ℝ] P n k hδ) (h : NeckMatrix ρ θ) (R : ℝ) : ((Fin n → H (k + 1) hδ) × U) →L[ℝ] (Fin n → H k hδ) :=
  (dOp k hδ (matJ b J) (glZ Z₁ Z₂ (matS b S) R) (c.isCoef_glZ R)).coprod (ContinuousLinearMap.fst ℝ (Fin n → H k hδ) (Fin n → H k hδ) ∘L (mulM n k hδ h : P n k hδ →L[ℝ] P n k hδ) ∘L (B n k hδ R : P n k hδ →L[ℝ] P n k hδ) ∘L C')

theorem gluedL_apply (C' : U →L[ℝ] P n k hδ) (R : ℝ) (p : (Fin n → H (k + 1) hδ) × U) : gluedL J c C' h R p = dOp k hδ (matJ b J) (glZ Z₁ Z₂ (matS b S) R) (c.isCoef_glZ R) p.1 + (mulM n k hδ h (B n k hδ R (C' p.2))).1 := rfl

/-- A map which is supported away from the neck does not appear in the anti-glued part. -/
theorem anti_eta {R : ℝ} (hR : 6 ≤ R) {v : P n k hδ} (hv : eta₂ n k hδ v = v) : (mulM n k hδ h (B n k hδ R v)).2 = 0 := by
  have z : ∀ {f g : ℝ → ℝ} (hf : ∀ l, Mult l f) (hg : ∀ l, Mult l g) (r : ℝ), (∀ s, f s * g (s - r) = 0) → ∀ w : Fin n → H k hδ, cutN n k hδ f hf (shN n k hδ r (cutN n k hδ g hg w)) = 0 := fun {f g} hf hg r e w => by
    refine ext_ev fun i => ?_
    have e1 : ev (shN n k hδ r (cutN n k hδ g hg w)) i = ⇑(valCLM k hδ (mulF k hδ _ (isCoef_shift r (isCoef_of_s hg)) (shH r 0 (w i)))) := congrArg (fun q => ⇑(valCLM k hδ q)) (shH_mulF r (isCoef_of_s hg) (w i))
    filter_upwards [ev_cutN hf (shN n k hδ r (cutN n k hδ g hg w)) i, val_mulF (isCoef_shift r (isCoef_of_s hg)) (shH r 0 (w i)), ev_zero (m := k) (hδ := hδ) i] with x a1 a2 a3
    rw [a1, a3, e1, a2]
    linear_combination (valCLM k hδ (shH r 0 (w i)) x) * e x.1
  have h1 : cutN n k hδ _ (h.mult_mC 1) (shN n k hδ R (cutN n k hδ _ (mult_cutP isCutoff_stdCutoff (-2)) v.2)) = 0 := z _ _ R (fun s => by
    rcases le_or_gt 1 s with h' | h'
    · rw [fc_right h h', zero_mul]
    · rw [isCutoff_stdCutoff.zero_of_ge (by linarith : 1 ≤ -2 - (s - R)), mul_zero]) v.2
  have h2 : cutN n k hδ _ (h.mult_mS 1) (shN n k hδ (-R) (cutN n k hδ _ (mult_cutM isCutoff_stdCutoff (-2)) v.1)) = 0 := z _ _ (-R) (fun s => by
    rcases le_or_gt s (-1) with h' | h'
    · rw [fs_left h h', zero_mul]
    · rw [isCutoff_stdCutoff.zero_of_ge (by linarith : 1 ≤ -2 + (s - -R)), mul_zero]) v.1
  rw [← hv]
  exact (congrArg₂ (· - ·) h1 h2).trans (sub_zero _)

variable {T : FredholmOp (P n (k + 1) hδ × (kerLoops J S × U)) (P n k hδ)} {C' : U →L[ℝ] P n k hδ}

theorem shuffle₆ {X : Type*} [AddCommGroup X] (a d₁ d₂ l k c : X) : a + (d₁ + d₂) + (l + k) + c = a + (k + c) + (d₁ + d₂ + l) := by abel

/-- **The total gluing map takes `T + κ_R` to `D_{glZ} ⊕ D_{anti}`.** -/
theorem tot_intertwines (hS : IsSymm S) (hT : IsNeckOp J c (colC hs c C') T) (hC' : ∀ u, eta₂ n k hδ (C' u) = C' u) (lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S) {R : ℝ} (hR : 6 ≤ R) (x : P n (k + 1) hδ × (kerLoops J S × U)) :
    (gluedL J c C' h R (totL lam hs b U h R x).1, dAnti b J k hδ hS hs isCutoff_stdCutoff (totL lam hs b U h R x).2) = mulM n k hδ h (B n k hδ R ((neckOp (b := b) T hs h lam R).1 x)) := by
  set y := B n (k + 1) hδ R x.1 with hy
  have e1 : B n k hδ R ((neckOp (b := b) T hs h lam R).1 x) = pairD J c R y + (B n k hδ R (colN J k hδ hs c x.2.1) + B n k hδ R (C' x.2.2)) + nN h b hs lam y := by
    have f1 : (neckOp (b := b) T hs h lam R).1 x = T.1 x + loc R (nN h b hs lam) x.1 := rfl
    have f2 : colC hs c C' x.2 = colN J k hδ hs c x.2.1 + C' x.2.2 := rfl
    rw [f1, hT x, f2, map_add, map_add, map_add, loc_apply, ContinuousLinearEquiv.apply_symm_apply, pair_B R c.h₁ c.h₂ x.1]; rfl
  rw [e1, map_add, map_add, map_add, mulM_nN, totL_apply, ← hy]
  refine Prod.ext ?_ ?_
  · rw [gluedL_apply]
    change dOp k hδ (matJ b J) (glZ Z₁ Z₂ (matS b S) R) (c.isCoef_glZ R) ((mulM n (k + 1) hδ h y).1 + (cutL b J (k + 1) hδ hs (test_w₀ h) (avP lam y) + cutL b J (k + 1) hδ hs (test_kR h R) x.2.1)) + (mulM n k hδ h (B n k hδ R (C' x.2.2))).1 =
      (mulM n k hδ h (pairD J c R y)).1 + ((mulM n k hδ h (B n k hδ R (colN J k hδ hs c x.2.1))).1 + (mulM n k hδ h (B n k hδ R (C' x.2.2))).1) + _
    rw [map_add, map_add, glued_mulM h c hR, glued_w₀ hs h c hS hR, glued_kR hs h c hS hR]
    exact shuffle₆ _ _ _ _ _ _
  · have k1 : dAnti b J k hδ hS hs isCutoff_stdCutoff ((mulM n (k + 1) hδ h y).2 + -cutL b J (k + 1) hδ hs (test_w₁ h) (avP lam y), avP lam y) =
        dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) ((mulM n (k + 1) hδ h y).2 + -cutL b J (k + 1) hδ hs (test_w₁ h) (avP lam y)) + cutL b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff) (-avP lam y - avP lam y) := rfl
    have k2 := dOp_cutL (b := b) (J := J) (m := k) (hδ := hδ) hs (test_w₁ h) (test_w₁' h) hS (fun s => ((((lims_c h).hasDeriv s).sub ((lims_s h).hasDeriv s)).sub ((hasDerivAt_cut s).const_mul 2)).add_const 1) (avP lam y)
    refine k1.trans ?_
    rw [map_add, map_neg, k2, anti_mulM hs h c hR]
    change _ = (mulM n k hδ h (pairD J c R y)).2 + ((mulM n k hδ h (B n k hδ R (colN J k hδ hs c x.2.1))).2 + (mulM n k hδ h (B n k hδ R (C' x.2.2))).2) + _
    rw [anti_colN hs h c hS hR, anti_eta h hR (hC' _), map_sub, map_neg]
    module

/-! ## 5. The glued orientation and the transport -/

variable (hδ0 : 0 < δ) (h0 : ∀ ν ∈ specSet (asymOp J S), |ν| ≤ δ → ν = 0) (hS : IsSymm S)

/-- `D` on maps with antipodal constants, as a Fredholm operator. -/
def antiOp (b : OrthonormalBasis (Fin n) ℝ V) (k : ℕ) (hδ : 0 ≤ δ) (hs : IsLoopSmooth S) (hδ0 : 0 < δ) (h0 : ∀ ν ∈ specSet (asymOp J S), |ν| ≤ δ → ν = 0) (hS : IsSymm S) : FredholmOp ((Fin n → H (k + 1) hδ) × kerLoops J S) (Fin n → H k hδ) :=
  ⟨dAnti b J k hδ hS hs isCutoff_stdCutoff, isFredholm_of_surjective_of_finite_ker (dAnti_bijective hδ0 h0 hS hs isCutoff_stdCutoff).2 (by rw [LinearMap.ker_eq_bot.2 (dAnti_bijective hδ0 h0 hS hs isCutoff_stdCutoff).1]; infer_instance)⟩

theorem isIso_antiOp : IsIso (antiOp b k hδ hs hδ0 h0 hS) := dAnti_bijective hδ0 h0 hS hs isCutoff_stdCutoff

/-- **The total gluing map takes `T` to `D_{glZ} ⊕ D_{anti}` up to a compact operator.** -/
theorem near_tot {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) (hT : IsNeckOp J c (colC hs c C') T) (hC' : ∀ u, eta₂ n k hδ (C' u) = C' u) {R : ℝ} (hR4 : 4 ≤ R) (hR : 6 ≤ R) (F₃ : (gluedL J c C' h R).IsFredholm) :
    Near (totE hs h hl U hR4) ((B n k hδ R).trans (mulM n k hδ h)) T (prodOp ⟨_, F₃⟩ (antiOp b k hδ hs hδ0 h0 hS)) := by
  have e := eq_conjOp (totE hs h hl U hR4) ((B n k hδ R).trans (mulM n k hδ h)) (T := neckOp (b := b) T hs h lam R) (T' := prodOp ⟨_, F₃⟩ (antiOp b k hδ hs hδ0 h0 hS)) (tot_intertwines hs h c hS hT hC' lam hR)
  have k1 : Cpt T (neckOp (b := b) T hs h lam R) := cpt_neckOp T hs h lam R
  change Cpt (conjOp _ _ T) _
  rw [e]
  exact Cpt.conj (totE hs h hl U hR4) ((B n k hδ R).trans (mulM n k hδ h)) (conjOp_spec _ _ _) (conjOp_spec _ _ _) k1

/-- **The glued orientation** of the operator on the glued cylinder: `r` is carried by the total gluing map and the segment of compact perturbations to `D_{glZ} ⊕ D_{anti}`, and `D_{anti}` has the orientation `1 ⊗ 1*`. -/
def constGlueOr {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) (hT : IsNeckOp J c (colC hs c C') T) (hC' : ∀ u, eta₂ n k hδ (C' u) = C' u) {R : ℝ} (hR4 : 4 ≤ R) (hR : 6 ≤ R) (F₃ : (gluedL J c C' h R).IsFredholm) (r : Or T) : Or (⟨_, F₃⟩ : FredholmOp _ _) :=
  (exists_unique_sumRay (unitOr (isIso_antiOp (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS)) (glue (near_tot hs h c hδ0 h0 hS hl hT hC' hR4 hR F₃) r)).choose

theorem sumRay_constGlueOr {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) (hT : IsNeckOp J c (colC hs c C') T) (hC' : ∀ u, eta₂ n k hδ (C' u) = C' u) {R : ℝ} (hR4 : 4 ≤ R) (hR : 6 ≤ R) (F₃ : (gluedL J c C' h R).IsFredholm) (r : Or T) :
    sumRay (constGlueOr hs h c hδ0 h0 hS hl hT hC' hR4 hR F₃ r) (unitOr (isIso_antiOp (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS)) = glue (near_tot hs h c hδ0 h0 hS hl hT hC' hR4 hR F₃) r :=
  (exists_unique_sumRay (unitOr (isIso_antiOp (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS)) (glue (near_tot hs h c hδ0 h0 hS hl hT hC' hR4 hR F₃) r)).choose_spec.1

/-- **The transport of orientations when the length of the neck goes to infinity, with asymptotic constants.** `T` is the operator on pairs with a common constant `b ∈ ker A` at the neck and further parameters `u`, for the constants at the other ends. For every stabilization of `T` and every large `R`, the operator
`T + κ_R` is stabilized by the same data; the orientation which comes from `r` by the transport through the stabilized operators is, after the total gluing map, the sum of the glued orientation of the operator on the glued cylinder and of `1 ⊗ 1*` for the isomorphism `D_{anti}` on the maps with antipodal constants. -/
theorem const_neck_transport {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) (hT : IsNeckOp J c (colC hs c C') T) (hC' : ∀ u, eta₂ n k hδ (C' u) = C' u)
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (𝒮 : Stab (P n (k + 1) hδ × (kerLoops J S × U)) (P n k hδ) X Y) (h𝒮 : 𝒮.Good T) :
    ∀ᶠ R in atTop, ∃ (hR4 : 4 ≤ R) (hR : 6 ≤ R) (h' : 𝒮.Good (neckOp (b := b) T hs h lam R)), ∀ (F₃ : (gluedL J c C' h R).IsFredholm) (r : Or T),
      conjOr (T' := prodOp ⟨_, F₃⟩ (antiOp b k hδ hs hδ0 h0 hS)) (totE hs h hl U hR4) ((B n k hδ R).trans (mulM n k hδ h)) (tot_intertwines hs h c hS hT hC' lam hR) (Stab.move h𝒮 h' r) =
        sumRay (constGlueOr hs h c hδ0 h0 hS hl hT hC' hR4 hR F₃ r) (unitOr (isIso_antiOp (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS)) := by
  filter_upwards [const_transport hs h hδ0 h0 hS c hl hT 𝒮 h𝒮, eventually_ge_atTop (6 : ℝ)] with R hR' hR
  obtain ⟨h', κ, e⟩ := hR'
  have hR4 : 4 ≤ R := by linarith
  refine ⟨hR4, hR, h', fun F₃ r => ?_⟩
  rw [e, sumRay_constGlueOr]
  exact (tr_conj _ _ (conjOp_spec _ _ _) (tot_intertwines hs h c hS hT hC' lam hR) κ (near_tot hs h c hδ0 h0 hS hl hT hC' hR4 hR F₃) r).symm

end Ops

end SFT.Orientation
