import SFT.Algebra.WeylRelations
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Module

/-!
# Examples for the completed Weyl algebra

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2.

* `exampleVars`: letters `o ∈ ℕ` with the periods `o + 1` and the parity of `o`; `sumP`: the infinite series `∑ p_o` is an element of the algebra.
* `W.p_sq_mul_q_sq`: `p² q² = q² p² + 4 κ ħ q p + 2 κ² ħ²` for an even letter: two curves with two common ends.
* `W.example_three`: the product of two monomials with one common letter, with signs, for all parities.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

variable {O : Type*} {V : Vars O}

/-! ## 1. Letters, and an infinite series -/

/-- Infinitely many letters, even and odd. -/
def exampleVars : Vars ℕ where
  κ o := o + 1
  κ_pos o := o.succ_pos
  odd o := Odd o
  T o := o + 1
  T_pos o := by positivity
  finite_le C := (Set.finite_Iic ⌊C⌋₊).subset fun o ho => Nat.le_floor (by have : (o : ℝ) + 1 ≤ C := ho; linarith)

open Classical in
/-- The infinite series `∑_o p_o`. -/
def sumP : W exampleVars := ⟨fun m => if ∃ o, m = ⟨0, Finsupp.single o 1, 0, 0⟩ then 1 else 0, by
  have key : ∀ m : Mon ℕ, (if ∃ o, m = ⟨0, Finsupp.single o 1, 0, 0⟩ then (1 : ℚ) else 0) ≠ 0 → ∃ o, m = ⟨0, Finsupp.single o 1, 0, 0⟩ :=
    fun m h => by by_contra h'; exact h (if_neg h')
  refine (mem_W _).2 ⟨fun m h => ?_, ⟨0, fun m h => ?_⟩, fun C => ?_⟩
  · obtain ⟨o, rfl⟩ := key m h
    exact fun o' _ => ⟨by simp, by simp only [Finsupp.single_apply]; split_ifs <;> omega⟩
  · obtain ⟨o, rfl⟩ := key m h
    simp
  · refine ((exampleVars.finite_le C).image fun o => (⟨0, Finsupp.single o 1, 0, 0⟩ : Mon ℕ)).subset ?_
    rintro m ⟨h, hC⟩
    obtain ⟨o, rfl⟩ := key m h
    exact ⟨o, by simpa [Vars.act] using hC, rfl⟩⟩

/-- The support of `sumP` is infinite. -/
theorem sumP_infinite : (Function.support sumP.1).Infinite := by
  classical
  refine Set.infinite_of_injective_forall_mem (f := fun o : ℕ => (⟨0, Finsupp.single o 1, 0, 0⟩ : Mon ℕ)) (fun a b h => ?_) fun o => ?_
  · exact Finsupp.single_left_injective one_ne_zero (congrArg Mon.p h)
  · change (if _ then (1 : ℚ) else 0) ≠ 0
    rw [if_pos ⟨o, rfl⟩]; exact one_ne_zero

/-! ## 2. Two common ends -/

/-- Two ends over an even orbit: `p² q² = q² p² + 4 κ ħ q p + 2 κ² ħ²`. -/
theorem W.p_sq_mul_q_sq {o : O} (h : ¬ V.odd o) : W.p V o ^ 2 * W.q V o ^ 2 =
    W.q V o ^ 2 * W.p V o ^ 2 + (4 * V.κ o : ℚ) • (W.ħ V * W.q V o * W.p V o) + (2 * V.κ o ^ 2 : ℚ) • W.ħ V ^ 2 := by
  have e : W.p V o * W.q V o = W.q V o * W.p V o + (V.κ o : ℚ) • W.ħ V := by
    rw [W.p_mul_q_self]; simp [sgn, h]
  have hq := (W.ħ_comm (W.q V o)).eq
  have hp := (W.ħ_comm (W.p V o)).eq
  generalize W.q V o = q at *
  generalize W.p V o = p at *
  generalize W.ħ V = z at *
  generalize (V.κ o : ℚ) = k at *
  have e1 : p * q ^ 2 = q ^ 2 * p + (2 * k) • (z * q) := by
    calc p * q ^ 2 = p * q * q := by rw [pow_two, mul_assoc]
      _ = q * (p * q) + k • (z * q) := by rw [e, add_mul, smul_mul_assoc, mul_assoc, e]
      _ = _ := by rw [e, mul_add, mul_smul_comm, ← hq, ← mul_assoc, ← pow_two]; module
  calc p ^ 2 * q ^ 2 = p * (p * q ^ 2) := by rw [pow_two p, mul_assoc]
    _ = (p * q ^ 2) * p + (2 * k) • (z * (p * q)) := by
        rw [e1, mul_add, mul_smul_comm, ← mul_assoc p z, ← hp, mul_assoc z, ← mul_assoc p, e1]
    _ = _ := by
        rw [e1, e, add_mul, smul_mul_assoc, mul_add, mul_smul_comm, mul_assoc (q ^ 2), ← pow_two p, ← pow_two z, mul_assoc z q p]
        module

/-- Example: `κ = 2` gives `p² q² = q² p² + 8 ħ q p + 8 ħ²`. -/
example {o : O} (h : ¬ V.odd o) (hκ : V.κ o = 2) : W.p V o ^ 2 * W.q V o ^ 2 =
    W.q V o ^ 2 * W.p V o ^ 2 + (8 : ℚ) • (W.ħ V * W.q V o * W.p V o) + (8 : ℚ) • W.ħ V ^ 2 := by
  rw [W.p_sq_mul_q_sq h, hκ]; norm_num

/-! ## 3. One common end, with signs -/

/-- The sign `(-1)^{|o|}`. -/
def psgn (V : Vars O) (o : O) : ℚ := sgn V o o

theorem example_sign {γ δ ε N P : O} (k : ℚ) (hu : psgn V P * psgn V γ * psgn V δ = -1) (hv : psgn V N * psgn V γ * psgn V ε = -1) :
    psgn V N * (psgn V γ * psgn V δ) * (sgn V ε γ * sgn V ε δ * (k * sgn V N δ * sgn V ε P)) = -(sgn V γ δ * sgn V δ ε) * k := by
  unfold psgn sgn at *
  by_cases g : V.odd γ <;> by_cases d : V.odd δ <;> by_cases e : V.odd ε <;> by_cases n : V.odd N <;> by_cases p : V.odd P <;>
    simp only [g, d, e, n, p, and_true, and_false, and_self, if_true, if_false] at hu hv ⊢ <;>
    first | (exfalso; norm_num at hu; done) | (exfalso; norm_num at hv; done) | ring

/-- **One contraction.** `u` has the positive end `P` and the negative ends `γ, δ`; `v` has the positive ends `γ, ε` and the negative end `N`; both are odd. With the signs `(-1)^{|N|}` and `(-1)^{|γ|+|δ|}` for the negative ends, the contracted term is `-(-1)^{|γ||δ|+|δ||ε|} κ_γ ħ q_δ q_N p_P p_ε`. -/
theorem W.example_three {γ δ ε N P : O} (h1 : γ ≠ δ) (h2 : γ ≠ ε) (h3 : δ ≠ ε)
    (hu : psgn V P * psgn V γ * psgn V δ = -1) (hv : psgn V N * psgn V γ * psgn V ε = -1) :
    (psgn V N • (W.q V N * (W.p V γ * W.p V ε))) * ((psgn V γ * psgn V δ) • (W.q V γ * W.q V δ * W.p V P)) =
      (psgn V N * psgn V δ * sgn V ε γ * sgn V ε δ * sgn V γ δ) • (W.q V N * W.q V γ * W.q V δ * (W.p V γ * W.p V ε * W.p V P)) +
        (-(sgn V γ δ * sgn V δ ε) * V.κ γ) • (W.ħ V * (W.q V δ * W.q V N * (W.p V P * W.p V ε))) := by
  have a1 := W.p_mul_q_of_ne (V := V) h2.symm
  have a2 := W.p_mul_q_of_ne (V := V) h3.symm
  have a3 := W.p_mul_q_of_ne (V := V) h1
  have a4 := W.p_mul_q_self (V := V) γ
  have a5 := W.qq (V := V) N δ
  have a6 := W.pp (V := V) ε P
  have a7 := fun f => (W.ħ_comm (V := V) f).eq
  have e1 : W.q V N * (W.p V γ * W.p V ε) * (W.q V γ * W.q V δ * W.p V P) =
      (sgn V ε γ * sgn V ε δ) • (W.q V N * (W.p V γ * W.q V γ) * W.q V δ * (W.p V ε * W.p V P)) := by
    calc _ = W.q V N * W.p V γ * (W.p V ε * W.q V γ) * W.q V δ * W.p V P := by simp only [mul_assoc]
      _ = sgn V ε γ • (W.q V N * W.p V γ * W.q V γ * (W.p V ε * W.q V δ) * W.p V P) := by
          rw [a1]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = _ := by rw [a2]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, smul_smul]
  have e2 : W.q V N * (W.p V γ * W.q V γ) * W.q V δ * (W.p V ε * W.p V P) =
      (sgn V γ γ * sgn V γ δ) • (W.q V N * W.q V γ * W.q V δ * (W.p V γ * W.p V ε * W.p V P)) +
        (V.κ γ * sgn V N δ * sgn V ε P) • (W.ħ V * (W.q V δ * W.q V N * (W.p V P * W.p V ε))) := by
    have b1 : W.q V N * (W.q V γ * W.p V γ) * W.q V δ * (W.p V ε * W.p V P) =
        sgn V γ δ • (W.q V N * W.q V γ * W.q V δ * (W.p V γ * W.p V ε * W.p V P)) := by
      calc _ = W.q V N * W.q V γ * (W.p V γ * W.q V δ) * (W.p V ε * W.p V P) := by simp only [mul_assoc]
        _ = _ := by rw [a3]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    have b2 : W.q V N * W.ħ V * W.q V δ * (W.p V ε * W.p V P) =
        (sgn V N δ * sgn V ε P) • (W.ħ V * (W.q V δ * W.q V N * (W.p V P * W.p V ε))) := by
      rw [← a7 (W.q V N), a6, mul_assoc (W.ħ V), a5]
      simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, smul_smul]
      rw [mul_comm]
    rw [a4, mul_add, add_mul, add_mul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, b1, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, b2,
      smul_smul, smul_smul, ← mul_assoc (V.κ γ : ℚ)]
  rw [smul_mul_smul_comm, e1, e2]
  simp only [smul_add, smul_smul]
  congr 2
  · unfold psgn sgn
    by_cases g : V.odd γ <;> by_cases d : V.odd δ <;> by_cases e : V.odd ε <;> simp [g, d, e]
  · exact example_sign _ hu hv

/-- Example: `κ_γ = 3`, the letters `δ`, `ε` are odd and the others even. The contracted term is `+3 ħ q_δ q_N p_P p_ε`. -/
example {γ δ ε N P : O} (h1 : γ ≠ δ) (h2 : γ ≠ ε) (h3 : δ ≠ ε) (hκ : V.κ γ = 3)
    (g : ¬ V.odd γ) (d : V.odd δ) (e : V.odd ε) (n : ¬ V.odd N) (p : ¬ V.odd P) :
    (W.q V N * (W.p V γ * W.p V ε)) * (-(W.q V γ * W.q V δ * W.p V P)) =
      W.q V N * W.q V γ * W.q V δ * (W.p V γ * W.p V ε * W.p V P) + (3 : ℚ) • (W.ħ V * (W.q V δ * W.q V N * (W.p V P * W.p V ε))) := by
  have := W.example_three (V := V) (N := N) (P := P) h1 h2 h3 (by simp [psgn, sgn, g, d, p]) (by simp [psgn, sgn, g, e, n])
  simpa [psgn, sgn, g, d, e, n, hκ] using this

end SFT.Weyl
