import SFT.Algebra.WeylWord
import Mathlib.Tactic.NoncommRing

/-!
# The differential of a solution of `H H = 0`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2: an odd element `H` of the Weyl algebra with `H H = 0` gives the differential `D = [H, ·]` with the graded commutator.

* `W.grade`: the automorphism which is `(-1)^{|f|}` on the homogeneous elements; `W.IsOdd`.
* `W.D H f = H f - (-1)^{|f|} f H`.
* **`W.D_mul`**: `D` is a graded derivation. **`W.D_D`**: `D ∘ D = 0` for odd `H` with `H H = 0`. `W.D_self`: `[H, H] = 2 H H`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

variable {O : Type*} {V : Vars O}

/-- The sum of the values. -/
def tot : (O →₀ ZMod 2) →+ ZMod 2 := Finsupp.liftAddHom fun _ => AddMonoidHom.id _

variable (V) in
/-- The parity of a monomial. -/
def Vars.mpar (m : Mon O) : ZMod 2 := tot (V.par m.q + V.par m.p)

theorem mpar_of_c {m m' n : Mon O} (h : V.c m m' n ≠ 0) : V.mpar n = V.mpar m + V.mpar m' := by
  unfold Vars.mpar
  rw [Vars.par_of_L (Vars.c_ne_zero h).2, map_add]

theorem tot_par_cnt (l : List O) : tot (V.par (cnt l)) = parity V l := by
  classical
  induction l with
  | nil => simp [parity]
  | cons a l ih =>
    rw [cnt_cons, map_add, map_add, ih, V.par_single, show parity V (a :: l) = V.π a + parity V l from wpar_cons _ _ _]
    simp [tot, Vars.π]

theorem mpar_cnt (N P : List O) (h : ℤ) (A : ℝ) : V.mpar ⟨cnt N, cnt P, h, A⟩ = parity V N + parity V P := by
  rw [Vars.mpar, map_add, tot_par_cnt, tot_par_cnt]

/-- **The grading automorphism**: `(-1)^{|f|}` on homogeneous elements. -/
def W.grade : W V →ₗ[ℚ] W V where
  toFun f := ⟨fun m => χ (V.mpar m) * f.1 m, V.data.adm_mono (fun _ hm => right_ne_zero_of_mul hm) f.2⟩
  map_add' _ _ := W.ext fun _ => mul_add _ _ _
  map_smul' _ _ := W.ext fun _ => mul_left_comm _ _ _

theorem W.grade_apply (f : W V) (m : Mon O) : (W.grade f).1 m = χ (V.mpar m) * f.1 m := rfl

theorem W.grade_mul (f g : W V) : W.grade (f * g) = W.grade f * W.grade g := by
  refine W.ext fun n => ?_
  rw [W.grade_apply, W.mul_apply, W.mul_apply, ← smul_eq_mul, smul_finsum]
  refine finsum_congr fun p => ?_
  rw [W.grade_apply, W.grade_apply, smul_eq_mul]
  by_cases h : V.c p.1 p.2 n = 0
  · simp [h]
  · rw [mpar_of_c h, χ_add]; ring

theorem W.grade_grade (f : W V) : W.grade (W.grade f) = f := W.ext fun m => by
  rw [W.grade_apply, W.grade_apply, ← mul_assoc, χ_mul_self, one_mul]

theorem W.grade_one : W.grade (1 : W V) = 1 := by
  calc W.grade (1 : W V) = W.grade 1 * W.grade (W.grade 1) := by rw [W.grade_grade, mul_one]
    _ = W.grade (1 * W.grade 1) := (W.grade_mul _ _).symm
    _ = 1 := by rw [one_mul, W.grade_grade]

theorem W.grade_wordT (N P : List O) (h : ℤ) (A : ℝ) : W.grade (wordT V N P h A) = χ (parity V N + parity V P) • wordT V N P h A := by
  classical
  refine W.ext fun m => ?_
  change _ = _ * (wordT V N P h A).1 m
  rw [W.grade_apply, wordT_apply]
  split_ifs with h1
  · rw [h1.1, mpar_cnt]
  · simp

/-- The odd elements. -/
def W.IsOdd (f : W V) : Prop := W.grade f = -f

/-- **The graded commutator with `H`** for odd `H`: `D f = H f - (-1)^{|f|} f H`. -/
def W.D (H : W V) : W V →ₗ[ℚ] W V := LinearMap.mulLeft ℚ H - (LinearMap.mulRight ℚ H).comp W.grade

theorem W.D_apply (H f : W V) : W.D H f = H * f - W.grade f * H := rfl

/-- The commutator with a homogeneous element. -/
theorem W.D_of_homogeneous (H f : W V) (a : ZMod 2) (hf : W.grade f = χ a • f) : W.D H f = H * f - χ a • (f * H) := by
  rw [W.D_apply, hf, smul_mul_assoc]

/-- **The graded Leibniz rule.** -/
theorem W.D_mul (H f g : W V) : W.D H (f * g) = W.D H f * g + W.grade f * W.D H g := by
  simp only [W.D_apply, W.grade_mul, sub_mul, mul_sub, mul_assoc]; abel

theorem W.D_grade {H : W V} (h : W.IsOdd H) (f : W V) : W.D H (W.grade f) = -W.grade (W.D H f) := by
  have h' : W.grade H = -H := h
  simp only [W.D_apply, map_sub, W.grade_mul, W.grade_grade, h']; noncomm_ring

/-- **`D ∘ D = 0`** if `H` is odd and `H H = 0`. -/
theorem W.D_D {H : W V} (h : W.IsOdd H) (h2 : H * H = 0) (f : W V) : W.D H (W.D H f) = 0 := by
  have h' : W.grade H = -H := h
  have e : W.D H (W.D H f) = H * H * f - f * (H * H) := by
    simp only [W.D_apply, map_sub, W.grade_mul, W.grade_grade, h']; noncomm_ring
  rw [e, h2, zero_mul, mul_zero, sub_zero]

/-- `[H, H] = 2 H H`. -/
theorem W.D_self {H : W V} (h : W.IsOdd H) : W.D H H = 2 * (H * H) := by
  have h' : W.grade H = -H := h
  rw [W.D_apply, h']; noncomm_ring

end SFT.Weyl
