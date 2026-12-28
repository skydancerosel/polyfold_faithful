import SFT.Invariance.BlockAlgebra
import SFT.Invariance.NormalExp

/-!
# Normally ordered products of words

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3. The normally ordered product of two words puts the letters together, without contractions.

* `WHat.wd`: the word `q_N p_P ħ^h T^A` in the second completion.
* **`WHat.nprod_wd`**: `:(q_N p_P)(q_{N'} p_{P'}): = (-1)^{|N'||P|} q_{N N'} p_{P P'}`.
* **`WHat.eq_nexp_of_layers`**: if `U = ∑ U_k` with `U_0 = 1` and `(k + 1) U_{k+1} = :F U_k:`, then `U = :e^F:`. This is the form in which the exponential comes from a count: the factor `k + 1` is the number of the components one can take off.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

noncomputable section

namespace SFT.Weyl.WHat

open Function Filter
open scoped NNReal

variable {O : Type*} {V : Vars O} {K : ℝ≥0}

/-! ## 1. Words -/

variable (V K) in
/-- The word `q_N p_P ħ^h T^A` in the second completion. -/
def wd (N P : List O) (h : ℤ) (A : ℝ) : WHat V K := toHat V K ⟨wordT V N P h A, wordT_mem_hatSub _ _ _ _⟩

theorem wd_ne {N P : List O} {h : ℤ} {A : ℝ} {m : Mon O} (hm : (wd V K N P h A).1 m ≠ 0) : m = ⟨cnt N, cnt P, h, A⟩ := by
  classical
  change (wordT V N P h A).1 m ≠ 0 at hm
  rw [wordT_apply] at hm
  exact (ite_ne_right_iff.1 hm).1.1

theorem wd_par (N P : List O) (h : ℤ) (A : ℝ) : Par (parity V N + parity V P) (wd V K N P h A) := fun m hm => by
  rw [wd_ne hm, mpar_cnt]

theorem wd_mul_of_nil (N P : List O) (h h' : ℤ) (A A' : ℝ) : wd V K N [] h A * wd V K [] P h' A' = wd V K N P (h + h') (A + A') := by
  rw [wd, wd, wd, ← map_mul]
  refine congrArg _ (Subtype.ext ?_)
  change wordT V N [] h A * wordT V [] P h' A' = wordT V N P (h + h') (A + A')
  simp only [wordT, word, List.map_nil, List.prod_nil, mul_one, one_mul]
  rw [← mon_central_mul, mul_assoc, ← mul_assoc (mon V ⟨0, 0, h, A⟩), mon_central]
  simp only [mul_assoc]

theorem wd_mul_neg (N N' : List O) (h h' : ℤ) (A A' : ℝ) : wd V K N [] h A * wd V K N' [] h' A' = wd V K (N ++ N') [] (h + h') (A + A') := by
  rw [wd, wd, wd, ← map_mul]
  refine congrArg _ (Subtype.ext ?_)
  change wordT V N [] h A * wordT V N' [] h' A' = wordT V (N ++ N') [] (h + h') (A + A')
  simp only [wordT, word, List.map_nil, List.prod_nil, mul_one, List.map_append, List.prod_append]
  rw [← mon_central_mul, mul_assoc, ← mul_assoc (mon V ⟨0, 0, h, A⟩), mon_central]
  simp only [mul_assoc]

theorem wd_mul_pos (P P' : List O) (h h' : ℤ) (A A' : ℝ) : wd V K [] P h A * wd V K [] P' h' A' = wd V K [] (P ++ P') (h + h') (A + A') := by
  rw [wd, wd, wd, ← map_mul]
  refine congrArg _ (Subtype.ext ?_)
  change wordT V [] P h A * wordT V [] P' h' A' = wordT V [] (P ++ P') (h + h') (A + A')
  simp only [wordT, word, List.map_nil, List.prod_nil, one_mul, List.map_append, List.prod_append]
  rw [← mon_central_mul, mul_assoc, ← mul_assoc (mon V ⟨0, 0, h, A⟩), mon_central]
  simp only [mul_assoc]

theorem wd_nil_p {N : List O} {h : ℤ} {A : ℝ} {m : Mon O} (hm : (wd V K N [] h A).1 m ≠ 0) : m.p = 0 := by
  rw [wd_ne hm]; simp [cnt]

theorem wd_nil_q {P : List O} {h : ℤ} {A : ℝ} {m : Mon O} (hm : (wd V K [] P h A).1 m ≠ 0) : m.q = 0 := by
  rw [wd_ne hm]; simp [cnt]

/-- **The normally ordered product of two words**: the letters are put together without contractions; the positive ends of the first word pass the negative ends of the second one. -/
theorem nprod_wd (N P N' P' : List O) (h h' : ℤ) (A A' : ℝ) :
    nprod (wd V K N P h A) (wd V K N' P' h' A') = (χ (parity V N' * parity V P) : ℚ) • wd V K (N ++ N') (P ++ P') (h + h') (A + A') := by
  have e1 : wd V K N P h A = nprod (wd V K N [] h A) (wd V K [] P 0 0) := by
    rw [← mul_eq_nprod (Or.inl fun m => wd_nil_p), wd_mul_of_nil, add_zero, add_zero]
  have e2 : wd V K N' P' h' A' = nprod (wd V K N' [] h' A') (wd V K [] P' 0 0) := by
    rw [← mul_eq_nprod (Or.inl fun m => wd_nil_p), wd_mul_of_nil, add_zero, add_zero]
  have e3 : nprod (wd V K [] P 0 0) (wd V K N' [] h' A') = (χ (parity V N' * parity V P) : ℚ) • nprod (wd V K N' [] h' A') (wd V K [] P 0 0) := by
    have hp : parity V ([] : List O) = 0 := by simp [parity, wpar]
    have h1 := wd_par (V := V) (K := K) N' [] h' A'
    have h2 := wd_par (V := V) (K := K) [] P 0 0
    rw [hp, add_zero] at h1
    rw [hp, zero_add] at h2
    have h3 := nprod_comm h1 (gr V K (parity V N') (wd V K [] P 0 0))
    rw [gr_self, h2.gr, nprod_smul] at h3
    exact h3.symm
  have e4 : nprod (wd V K [] P 0 0) (wd V K [] P' 0 0) = wd V K [] (P ++ P') 0 0 := by
    rw [← mul_eq_nprod (Or.inr fun m => wd_nil_q), wd_mul_pos, add_zero, add_zero]
  have e5 : nprod (wd V K N [] h A) (wd V K N' [] h' A') = wd V K (N ++ N') [] (h + h') (A + A') := by
    rw [← mul_eq_nprod (Or.inl fun m => wd_nil_p), wd_mul_neg]
  have hs : ∀ (a : ℚ) (f g : WHat V K), nprod (a • f) g = a • nprod f g := fun a f g => by
    rw [← M_apply, M_smul]; rfl
  rw [e1, e2, nprod_assoc, ← nprod_assoc (wd V K [] P 0 0), e3, hs, nprod_smul, nprod_assoc (wd V K N' [] h' A'), e4, ← nprod_assoc, e5,
    ← mul_eq_nprod (Or.inl fun m => wd_nil_p), wd_mul_of_nil, add_zero, add_zero]

/-! ## 2. The exponential from the number of the factors -/

/-- **`:e^F:` from the number of the factors**: if `U = ∑ U_k` with `U_0 = 1` and `(k + 1) U_{k+1} = :F U_k:`, then `U = :e^F:`. -/
theorem eq_nexp_of_layers {M₀ : Set (Mon O)} {F W : WHat V K} (h : ExpData M₀ F) (U : ℕ → WHat V K) (h0 : U 0 = 1) (hs : ∀ k : ℕ, ((k : ℚ) + 1) • U (k + 1) = nprod F (U k)) (hW : ∀ m, W.1 m = ∑ᶠ k, (U k).1 m) : W = nexp h := by
  have key : ∀ k, U k = ex F k := fun k => by
    induction k with
    | zero => rw [h0, ex_zero]
    | succ k ih =>
      have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
      rw [← inv_smul_smul₀ hk (U (k + 1)), hs, ih, ex, ex, nprod_smul, smul_smul, npow_succ, Nat.factorial_succ, Nat.cast_mul, mul_inv, Nat.cast_succ]
  exact WHat.ext fun m => by rw [hW, nexp_apply]; exact finsum_congr fun k => by rw [key]

end SFT.Weyl.WHat
