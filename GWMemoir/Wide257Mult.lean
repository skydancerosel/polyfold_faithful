import GWMemoir.Pull257Loc

/-!
# Order-zero families with multipliers of any compact support

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (p. 58),
and Appendix 5.1 (the moving windows of (M3), (M4)).

The order-zero terms `Term0K` of `GWMemoir.Neck` use middle operators localized in `|s| ≤ 4`
(`MidK.Loc`); multiplications qualify when the multiplier is carried by `|s| < 3`.  This file
treats a smooth multiplier `G` vanishing for `|x| ≥ N`, for any `N`.

**The decomposition.**  With `ρ(y) = β'(2y - 1) - β'(2y + 1)` (carried by `|y| < 1`) and the
centres `x_j = j - N`, `0 ≤ j ≤ 2N`, `Σ_j ρ(y - x_j) = 1` for `|y| ≤ N` (a telescoping sum), so

  `G(y) = Σ_j g_j(y - x_j)`,  `g_j(y) = G(y + x_j) ρ(y)`,

with every `g_j` carried by `|y| < 1`.  Multiplication by `g_j(s - x_j - (α c)₁)` is the
multiplication by `g_j(s - (α c)₁)` conjugated by the translation `T_{x_j}` of the cylinder
(`wide257_T`, an sc-operator with constant shift).  So `u ↦ G(s - (α c)₁) u(shift)` is a finite
sum of order-zero terms (`wide257_term`), and its family in `a` is in the class `IsScFam n`
(`wide257_isScFam_fam`).

## Main results

* `wide257_T`: the translation `u ↦ u(s - x, t)` as an sc-operator.
* `wide257_sum_g`: `G = Σ_j g_j(· - x_j)`.
* `wide257_stK`, `wide257_val_stK`: the wide multiplication-and-shift and its values.
* `wide257_fam`, `wide257_isScFam_fam`, `wide257_fam_of_mem`: the family of order-zero terms.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

namespace Trans257

open Glue249

/-! ## 1. Translations and finite sums of sc-operators -/

section Sums

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The translation `u ↦ u(s - x, t)` as an sc-operator on `Zs k`. -/
def wide257_T (k : ℕ) (x : ℝ) : ScOperator (Zs δ h0 hmono k) (Zs δ h0 hmono k) :=
  ofValSc (fun _ => shH x 0) fun _ u u' h => val_shH_eq x 0 u u' h

variable {X Y : ScBanach}

/-- The finite sum `Σ_{j < n} f j` of sc-operators. -/
def wide257_sum (f : ℕ → ScOperator X Y) : ℕ → ScOperator X Y
  | 0 => ScOperator.zeroOp X Y
  | n + 1 => wide257_sum f n + f n

lemma wide257_sum_apply (f : ℕ → ScOperator X Y) (n m : ℕ) (x : X m) :
    wide257_sum f n m x = ∑ j ∈ Finset.range n, f j m x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

/-- A finite sum of families in the class `IsScFam n` is in the class. -/
theorem wide257_isScFam_sum {n : ℕ} {B : Set ℂ} (T : ℕ → ℂ → ScOperator X Y)
    (hT : ∀ j, IsScFam n ℂ X Y B (T j)) (N : ℕ) :
    IsScFam n ℂ X Y B (fun a => wide257_sum (fun j => T j a) N) := by
  induction N with
  | zero => exact isScFam_const n B (ScOperator.zeroOp X Y)
  | succ N ih => exact ih.add (hT N)

end Sums

/-! ## 2. The partition of unity -/

section Part

variable {β' : ℝ → ℝ} (hβ' : IsCutoff β')

/-- `ρ(y) = β'(2y - 1) - β'(2y + 1)`, carried by `|y| < 1`. -/
def wide257_ρ (β' : ℝ → ℝ) (y : ℝ) : ℝ := β' (2 * y - 1) - β' (2 * y + 1)

/-- The centres `x_j = j - N`. -/
def wide257_ctr (N j : ℕ) : ℝ := (j : ℝ) - N

include hβ' in
lemma wide257_ρ_zero {y : ℝ} (hy : 1 ≤ |y|) : wide257_ρ β' y = 0 := by
  rcases le_abs'.1 hy with h | h
  · rw [wide257_ρ, hβ'.one_of_le _ (by linarith), hβ'.one_of_le _ (by linarith), sub_self]
  · rw [wide257_ρ, hβ'.zero_of_ge (s := 2 * y - 1) (by linarith),
      hβ'.zero_of_ge (s := 2 * y + 1) (by linarith), sub_self]

include hβ' in
lemma wide257_contDiff_ρ : ContDiff ℝ ∞ (wide257_ρ β') :=
  (hβ'.smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
    (hβ'.smooth.comp ((contDiff_const.mul contDiff_id).add contDiff_const))

include hβ' in
/-- **`Σ_j ρ(y - x_j) = 1`** for `|y| ≤ N`. -/
lemma wide257_sum_ρ {N : ℕ} {y : ℝ} (hy : |y| ≤ N) :
    ∑ j ∈ Finset.range (2 * N + 1), wide257_ρ β' (y - wide257_ctr N j) = 1 := by
  set f : ℕ → ℝ := fun j => β' (2 * (y - wide257_ctr N j) + 1)
  have e : ∀ j, wide257_ρ β' (y - wide257_ctr N j) = f (j + 1) - f j := by
    intro j
    simp only [f, wide257_ρ, wide257_ctr]
    push_cast
    ring_nf
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_range_sub]
  have hy' := abs_le.1 hy
  simp only [f, wide257_ctr]
  push_cast
  rw [hβ'.one_of_le _ (by linarith), hβ'.zero_of_ge (s := 2 * (y - (0 - N)) + 1) (by linarith),
    sub_zero]

/-- The pieces `g_j(y) = G(y + x_j) ρ(y)`. -/
def wide257_g (β' G : ℝ → ℝ) (N j : ℕ) (y : ℝ) : ℝ := G (y + wide257_ctr N j) * wide257_ρ β' y

include hβ' in
lemma wide257_g_zero (G : ℝ → ℝ) (N j : ℕ) {y : ℝ} (hy : 3 ≤ |y|) : wide257_g β' G N j y = 0 := by
  rw [wide257_g, wide257_ρ_zero hβ' (by linarith), mul_zero]

include hβ' in
lemma wide257_contDiff_g {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (N j : ℕ) :
    ContDiff ℝ ∞ (wide257_g β' G N j) :=
  (hG.comp (contDiff_id.add contDiff_const)).mul (wide257_contDiff_ρ hβ')

include hβ' in
/-- **`G = Σ_j g_j(· - x_j)`** when `G` vanishes for `|y| ≥ N`. -/
lemma wide257_sum_g {G : ℝ → ℝ} {N : ℕ} (hG0 : ∀ y, (N : ℝ) ≤ |y| → G y = 0) (y : ℝ) :
    ∑ j ∈ Finset.range (2 * N + 1), wide257_g β' G N j (y - wide257_ctr N j) = G y := by
  have e : ∀ j, wide257_g β' G N j (y - wide257_ctr N j) =
      G y * wide257_ρ β' (y - wide257_ctr N j) := by
    intro j; simp only [wide257_g, sub_add_cancel]
  rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum]
  rcases le_total |y| N with h | h
  · rw [wide257_sum_ρ hβ' h, mul_one]
  · rw [hG0 y h, zero_mul]

variable {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (N : ℕ)

include hβ' hG in
lemma wide257_mult_g (j n : ℕ) : Mult n (wide257_g β' G N j) :=
  em257_mult (wide257_contDiff_g hβ' hG N j) (fun _ h => wide257_g_zero hβ' G N j h) n

/-- Multiplication by `g_j` as a middle operator. -/
def wide257_M (j : ℕ) : MidK := mulMidK (wide257_g β' G N j) (wide257_mult_g hβ' hG N j)

lemma wide257_loc_M (j : ℕ) : (wide257_M hβ' hG N j).Loc :=
  loc_mulMidK _ fun _ h => wide257_g_zero hβ' G N j h

end Part

/-! ## 3. The wide multiplication-and-shift -/

section Wide

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β' : ℝ → ℝ} (hβ' : IsCutoff β') {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (N : ℕ)

local notation "hdm" m => δ_nonneg δ h0 hmono m

/-- `u ↦ G(s - (α c)₁) u(shift)`, as the sum of the conjugated pieces. -/
def wide257_stK (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (n : ℕ) {d : ℝ} (hd : 0 ≤ d) (c : ℝ × ℝ) :
    H n hd →L[ℝ] H n hd :=
  ∑ j ∈ Finset.range (2 * N + 1), (shH (wide257_ctr N j) 0).comp
    ((stK (wide257_M hβ' hG N j) α γ n hd c).comp (shH (-wide257_ctr N j) 0))

lemma wide257_stK_apply (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (n : ℕ) {d : ℝ} (hd : 0 ≤ d) (c : ℝ × ℝ)
    (u : H n hd) :
    wide257_stK hβ' hG N α γ n hd c u = ∑ j ∈ Finset.range (2 * N + 1),
      shH (wide257_ctr N j) 0 (stK (wide257_M hβ' hG N j) α γ n hd c
        (shH (-wide257_ctr N j) 0 u)) := by
  simp only [wide257_stK, _root_.sum_apply, ContinuousLinearMap.comp_apply]

variable {δ h0 hmono}

lemma wide257_coeFn_sum {n : ℕ} {d : ℝ} {hd : 0 ≤ d} (f : ℕ → H n hd) (M : ℕ) :
    (valCLM n hd (∑ j ∈ Finset.range M, f j) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ j ∈ Finset.range M, (valCLM n hd (f j) : ℝ × ℝ → ℝ) x := by
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, map_zero]
    exact Lp.coeFn_zero _ _ _
  | succ M ih =>
    simp only [Finset.sum_range_succ, map_add]
    filter_upwards [Lp.coeFn_add (valCLM n hd (∑ j ∈ Finset.range M, f j)) (valCLM n hd (f M)),
      ih] with x h1 h2
    rw [h1, Pi.add_apply, h2]

/-- **The values of the wide multiplication-and-shift.** -/
lemma wide257_val_stK (hG0 : ∀ y, (N : ℝ) ≤ |y| → G y = 0) (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (c : ℝ × ℝ) {n : ℕ} {d : ℝ} {hd : 0 ≤ d} (u : H n hd) :
    valCLM n hd (wide257_stK hβ' hG N α γ n hd c u) =ᵐ[cyl] fun x =>
      G (x.1 - (α c).1) * valCLM n hd u (shT ((α c).1 + (γ c).1) ((α c).2 + (γ c).2) x) := by
  set A := (α c).1 + (γ c).1
  set B := (α c).2 + (γ c).2
  have hpiece : ∀ j, ∀ᵐ x ∂cyl,
      (valCLM n hd ((shH (wide257_ctr N j) 0) (stK (wide257_M hβ' hG N j) α γ n hd c
        (shH (-wide257_ctr N j) 0 u))) : ℝ × ℝ → ℝ) x =
      wide257_g β' G N j ((x.1 - (α c).1) - wide257_ctr N j) *
        valCLM n hd u (shT A B x) := by
    intro j
    have hq1 := (measurePreserving_shT (wide257_ctr N j) 0).quasiMeasurePreserving
    have hq2 := (measurePreserving_shT A B).quasiMeasurePreserving
    have e1 := val_shH (wide257_ctr N j) 0
      (stK (wide257_M hβ' hG N j) α γ n hd c (shH (-wide257_ctr N j) 0 u))
    have e2 := hq1.ae_eq_comp (cc257_val_stK (wide257_g β' G N j)
      (fun n => wide257_mult_g hβ' hG N j n) α γ c (shH (-wide257_ctr N j) 0 u))
    have e3 := hq1.ae_eq_comp (hq2.ae_eq_comp (val_shH (-wide257_ctr N j) 0 u))
    filter_upwards [e1, e2, e3] with x x1 x2 x3
    simp only [Function.comp] at x2 x3
    rw [x1]
    change _ = _ at x2
    rw [show (wide257_M hβ' hG N j) = mulMidK (wide257_g β' G N j)
      (wide257_mult_g hβ' hG N j) from rfl, x2, x3]
    have hpt : shT (-wide257_ctr N j) 0 (shT A B (shT (wide257_ctr N j) 0 x)) = shT A B x := by
      simp only [shT, rot_rot, add_zero, zero_add]
      refine Prod.ext ?_ rfl
      ring
    rw [hpt]
    congr 1
    simp only [shT]
    ring_nf
  have hall := ae_all_iff.2 hpiece
  have hsum := wide257_coeFn_sum (fun j => (shH (wide257_ctr N j) 0)
    (stK (wide257_M hβ' hG N j) α γ n hd c (shH (-wide257_ctr N j) 0 u))) (2 * N + 1)
  have hw : wide257_stK hβ' hG N α γ n hd c u = ∑ j ∈ Finset.range (2 * N + 1),
      (shH (wide257_ctr N j) 0)
        (stK (wide257_M hβ' hG N j) α γ n hd c (shH (-wide257_ctr N j) 0 u)) := by
    simp only [wide257_stK, _root_.sum_apply, ContinuousLinearMap.comp_apply]
  filter_upwards [hall, hsum] with x x1 x2
  rw [hw, x2, Finset.sum_congr rfl fun j _ => x1 j, ← Finset.sum_mul,
    wide257_sum_g hβ' hG0 (x.1 - (α c).1)]

lemma wide257_val_stK_eq (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (c : ℝ × ℝ) {n n' : ℕ} {d d' : ℝ}
    {hd : 0 ≤ d} {hd' : 0 ≤ d'} (u : H n hd) (u' : H n' hd')
    (h : valCLM n hd u = valCLM n' hd' u') :
    valCLM n hd (wide257_stK hβ' hG N α γ n hd c u) =
      valCLM n' hd' (wide257_stK hβ' hG N α γ n' hd' c u') := by
  simp only [wide257_stK, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact val_shH_eq _ _ _ _ (val_stK_eq α γ c _ _ (val_shH_eq _ _ _ _ h))

variable (δ h0 hmono)

/-- The wide multiplication-and-shift as an sc-operator on `Zs 3`. -/
def wide257_stScK (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (c : ℝ × ℝ) :
    ScOperator (Zs δ h0 hmono 3) (Zs δ h0 hmono 3) :=
  ofValSc (fun m => wide257_stK hβ' hG N α γ (3 + m) (hdm m) c)
    fun _ x y h => wide257_val_stK_eq hβ' hG N α γ c x y h

end Wide

/-! ## 4. The family of order-zero terms -/

section Fam

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β' : ℝ → ℝ} (hβ' : IsCutoff β') {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (N : ℕ)
variable {X Y : ScBanach}

local notation "hdm" m => δ_nonneg δ h0 hmono m

/-- The order-zero term of the piece `j`: `L ∘ T_{x_j} ∘ S_{g_j} ∘ T_{-x_j} ∘ R`. -/
def wide257_term (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (hαγ : HalfShift α γ)
    (hper : ∀ M : MidK, StK.Per ⟨M, α, γ⟩) (L : ScOperator (Zs δ h0 hmono 3) Y)
    (R : ScOperator X (Zs δ h0 hmono 3)) (j : ℕ) : Term0K δ h0 hmono X Y :=
  cc257_mkT0 δ h0 hmono (wide257_M hβ' hG N j) (wide257_loc_M hβ' hG N j) α γ hαγ (hper _) 3
    (L.comp (wide257_T δ h0 hmono 3 (wide257_ctr N j)))
    ((wide257_T δ h0 hmono 3 (-wide257_ctr N j)).comp R)

/-- **The family `a ↦ L ∘ (u ↦ G(s - (α c)₁) u(shift)) ∘ R`**, `c = (R(a), ϑ(a))`. -/
def wide257_fam (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (hαγ : HalfShift α γ)
    (hper : ∀ M : MidK, StK.Per ⟨M, α, γ⟩) (L : ScOperator (Zs δ h0 hmono 3) Y)
    (R : ScOperator X (Zs δ h0 hmono 3)) (a : ℂ) : ScOperator X Y :=
  wide257_sum (fun j => fam0K (wide257_term δ h0 hmono hβ' hG N α γ hαγ hper L R j) a)
    (2 * N + 1)

theorem wide257_isScFam_fam (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (hαγ : HalfShift α γ)
    (hper : ∀ M : MidK, StK.Per ⟨M, α, γ⟩) (L : ScOperator (Zs δ h0 hmono 3) Y)
    (R : ScOperator X (Zs δ h0 hmono 3)) (n : ℕ) :
    IsScFam n ℂ X Y (ballπ (ContinuousLinearMap.id ℝ ℂ))
      (wide257_fam δ h0 hmono hβ' hG N α γ hαγ hper L R) :=
  wide257_isScFam_sum _ (fun _ => isScFam_fam0K _ n) _

lemma wide257_fam_of_mem (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (hαγ : HalfShift α γ)
    (hper : ∀ M : MidK, StK.Per ⟨M, α, γ⟩) (L : ScOperator (Zs δ h0 hmono 3) Y)
    (R : ScOperator X (Zs δ h0 hmono 3)) {a : ℂ} (ha : a ∈ omgA) (m : ℕ) (x : X m) :
    wide257_fam δ h0 hmono hβ' hG N α γ hαγ hper L R a m x =
      L m (wide257_stK hβ' hG N α γ (3 + m) (hdm m) (cc a) (R m x)) := by
  rw [wide257_fam, wide257_sum_apply]
  simp only [fam0K_of_mem _ ha]
  erw [wide257_stK_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

lemma wide257_fam_of_not (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (hαγ : HalfShift α γ)
    (hper : ∀ M : MidK, StK.Per ⟨M, α, γ⟩) (L : ScOperator (Zs δ h0 hmono 3) Y)
    (R : ScOperator X (Zs δ h0 hmono 3)) {a : ℂ} (ha : a ∉ omgA) (m : ℕ) (x : X m) :
    wide257_fam δ h0 hmono hβ' hG N α γ hαγ hper L R a m x = 0 := by
  rw [wide257_fam, wide257_sum_apply]
  simp only [fam0K_of_not _ ha, Finset.sum_const_zero]

end Fam

end Trans257

end GWMemoir.Neck
