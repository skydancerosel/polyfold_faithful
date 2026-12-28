import SFT.Examples.PantsUniqueForm
import SFT.Examples.PantsExample

/-!
# Uniqueness of the solution on the plane

For the holomorphic spheres with three punctures in `ℝ × Q_A`, as in Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §3.1.

* `IsSol.add`: sums of solutions.
* **`EigenBasis.PantsLift.uM_eq`**: if the vectors of two `PantsLift`s are related by a power of the matrix, their maps to `Q_A` agree.
* **`exists_zpow`**: the solutions `(k, m)` of `k² + 3km - 3m² = 1` with `k ≡ 1` modulo `3` are the vectors `(k/3, m) = Bʲ (1/3, 0)`, `B = (1 1; 3 4)`.
* **`exists_zpow_v`**: so for the area `1/21` and an orbit through `(1/3, 0)` the vector of a `PantsLift` is `Bʲ (1/3, 0)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff MatrixGroups
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-! ## 1. Sums of solutions -/

namespace Pants

variable {μ r s r' s' : ℝ} {ξ ξ' : dom.S → ℂ}

theorem al_add {p q : ℂ → ℝ} {z : ℂ} (hp : DifferentiableAt ℝ p z) (hq : DifferentiableAt ℝ q z) (m : ℝ) : al m (r + r') (fun z => p z + q z) z = al m r p z + al m r' q z := by
  rw [al, al, al, fderiv_fun_add hp hq, mul_add, add_smul, add_smul]; abel

/-- Sums of solutions. -/
theorem IsSol.add (h : IsSol μ r s ξ) (h' : IsSol μ r' s' ξ') : IsSol μ (r + r') (s + s') fun y => ξ y + ξ' y := by
  refine ⟨fun y hy => (h.smooth y hy).add (h'.smooth y hy), fun x hx => ?_, fun z h0 h1 => ?_⟩
  · obtain ⟨δ, hδ, a1⟩ := h.end_ x hx
    obtain ⟨δ', hδ', a2⟩ := h'.end_ x hx
    exact ⟨min δ δ', lt_min hδ hδ', (end_mono a1 le_rfl (lt_min hδ hδ').le (min_le_left _ _)).add (end_mono a2 le_rfl (lt_min hδ hδ').le (min_le_right _ _))⟩
  · have d1 := (h.contDiffAt h0 h1).differentiableAt (by simp)
    have d2 := (h'.contDiffAt h0 h1).differentiableAt (by simp)
    have e1 := al_add (r := r) (r' := r') (Complex.reCLM.differentiableAt.comp z d1) (Complex.reCLM.differentiableAt.comp z d2) μ
    have e2 := al_add (r := s) (r' := s') (Complex.imCLM.differentiableAt.comp z d1) (Complex.imCLM.differentiableAt.comp z d2) (-μ)
    change al μ (r + r') (fun z => (ξ (pt z)).re + (ξ' (pt z)).re) z = _ at e1
    change al (-μ) (s + s') (fun z => (ξ (pt z)).im + (ξ' (pt z)).im) z = _ at e2
    obtain ⟨a1, a2⟩ := h.eq z h0 h1
    obtain ⟨b1, b2⟩ := h'.eq z h0 h1
    change al μ (r + r') (fun z => (ξ (pt z)).re + (ξ' (pt z)).re) z 1 = al (-μ) (s + s') (fun z => (ξ (pt z)).im + (ξ' (pt z)).im) z Complex.I ∧ al μ (r + r') (fun z => (ξ (pt z)).re + (ξ' (pt z)).re) z Complex.I = -al (-μ) (s + s') (fun z => (ξ (pt z)).im + (ξ' (pt z)).im) z 1
    rw [e1, e2]
    refine ⟨congrArg₂ (· + ·) a1 b1, (congrArg₂ (· + ·) a2 b2).trans (neg_add _ _).symm⟩

/-- **Uniqueness**: two solutions with the same product `r s ≠ 0` and the same sign of `r` are equal. -/
theorem IsSol.eq_of_mul_eq (hμ : 0 < μ) (h : IsSol μ r s ξ) (h' : IsSol μ r' s' ξ') (hrs : r * s = r' * s') (h0 : r * s ≠ 0) (hr : 0 < r * r') : r = r' ∧ s = s' ∧ ∀ y ∉ punct, ξ y = ξ' y := by
  have r0 := left_ne_zero_of_mul h0
  have s0 := right_ne_zero_of_mul h0
  have h1 := (h.smul r').add (h'.smul (-r))
  have h2 : r' * r + -r * r' = 0 := by ring
  rw [h2] at h1
  obtain h3 | ⟨-, h3, h4⟩ := h1.dichotomy hμ
  · rw [zero_mul] at h3; exact absurd h3 (lt_irrefl _)
  have h5 : r' * s = r * s' := by linarith
  have h6 : r * r = r' * r' := by
    refine mul_right_cancel₀ s0 ?_
    linear_combination r * hrs - r' * h5
  have h7 : r = r' := by
    rcases mul_self_eq_mul_self_iff.1 h6 with h7 | h7
    · exact h7
    · rw [h7] at hr; nlinarith [mul_self_nonneg r']
  subst h7
  refine ⟨rfl, mul_left_cancel₀ r0 h5, fun y hy => ?_⟩
  have h8 := h4 y hy
  have h9 : r • (ξ y - ξ' y) = 0 := by rw [smul_sub, sub_eq_add_neg, ← neg_smul]; exact h8
  exact sub_eq_zero.1 ((smul_eq_zero.1 h9).resolve_left r0)

end Pants

open Pants hiding dt pt
open MappingTorus E3 QuotientMfd

local notation "pt" => Pants.pt

/-! ## 2. The maps of two solutions -/

namespace EigenBasis.PantsLift

variable {A : SL(2, ℤ)} {e : EigenBasis A} {L L' : e.PantsLift}

/-- **The map does not depend on the solution**: if `v' = Bⁱ v` and `U(v) S(v) ≠ 0`, the maps agree. -/
theorem uM_eq {i : ℤ} (hv : L'.v = mapL (A ^ i) L.v) (h0 : e.U L.v * e.S L.v ≠ 0) : ∀ y ∉ punct, L'.uM y = L.uM y := by
  have hU : e.U L'.v = Real.exp (i * e.μ) * e.U L.v := by rw [hv, e.U_map]
  have hS : e.S L'.v = Real.exp (-(i * e.μ)) * e.S L.v := by rw [hv, e.S_map]
  have x : ∀ a b : ℝ, a + b = 0 → Real.exp a * Real.exp b = 1 := fun a b h => by rw [← Real.exp_add, h, Real.exp_zero]
  have x1 := x (-e.μ * L.θ) (e.μ * L.θ) (by ring)
  have x2 := x (-e.μ * L'.θ) (e.μ * L'.θ) (by ring)
  have x3 := x (i * e.μ) (-(i * e.μ)) (by ring)
  have k1 : Real.exp (-e.μ * L.θ) * e.U L.v * (Real.exp (e.μ * L.θ) * e.S L.v) = e.U L.v * e.S L.v := by linear_combination (e.U L.v * e.S L.v) * x1
  have k2 : Real.exp (-e.μ * L'.θ) * e.U L'.v * (Real.exp (e.μ * L'.θ) * e.S L'.v) = e.U L.v * e.S L.v := by
    rw [hU, hS]; linear_combination (e.U L.v * e.S L.v) * (Real.exp (i * e.μ) * Real.exp (-(i * e.μ))) * x2 + (e.U L.v * e.S L.v) * x3
  have u0 := left_ne_zero_of_mul h0
  obtain ⟨h1, -, h3⟩ := L.sol.eq_of_mul_eq e.pos L'.sol (k1.trans k2.symm) (by rw [k1]; exact h0) (by
    rw [hU, show Real.exp (-e.μ * L.θ) * e.U L.v * (Real.exp (-e.μ * L'.θ) * (Real.exp (i * e.μ) * e.U L.v)) = Real.exp (-e.μ * L.θ) * Real.exp (-e.μ * L'.θ) * Real.exp (i * e.μ) * (e.U L.v * e.U L.v) by ring]
    have := mul_self_pos.2 u0
    positivity)
  have hθ : L'.θ = L.θ + i := by
    rw [hU, ← mul_assoc, ← Real.exp_add] at h1
    have h4 := Real.exp_injective (mul_right_cancel₀ u0 h1)
    have h5 : e.μ * L'.θ = e.μ * (L.θ + i) := by linarith
    exact mul_left_cancel₀ e.pos.ne' h5
  intro y hy
  obtain ⟨z, z0, z1, rfl⟩ := not_punct.1 hy
  rw [uM, uM, Zc_pt]
  refine proj_eq_iff.2 ⟨⟨i, 0, 0⟩, ?_⟩
  have hs : ∀ w : E3, (⟨i, 0, 0⟩ : DeckGroup A) • w = mapL (A ^ i) w + (i : ℝ) • dt := fun w => by
    rw [DeckGroup.smul_def]
    congr 1
    refine ext' ?_ ?_ ?_
    · change (i : ℝ) = i * t dt; rw [t_dt]; ring
    · change ((0 : ℤ) : ℝ) = i * E3.x dt; rw [x_dt]; simp
    · change ((0 : ℤ) : ℝ) = i * E3.y dt; rw [y_dt]; simp
  have tl : ∀ M : e.PantsLift, t (M.lft tD z) = tD z + M.θ := fun M => by rw [lft, e.t_lineP rfl]
  have Ul : ∀ M : e.PantsLift, e.U (M.lft tD z) = M.cU tD z := fun M => by
    rw [lft, lineP, zero_add, map_add, map_add, map_smul, map_smul, map_smul, U_eU, U_eS, show e.U MappingTorus.dt = 0 from e.U_bas]; simp
  have Sl : ∀ M : e.PantsLift, e.S (M.lft tD z) = M.cS tD z := fun M => by
    rw [lft, lineP, zero_add, map_add, map_add, map_smul, map_smul, map_smul, S_eU, S_eS, show e.S MappingTorus.dt = 0 from e.S_bas]; simp
  have hE : ∀ m : ℝ, Real.exp (m * (tD z + (L.θ + i))) = Real.exp (i * m) * Real.exp (m * (tD z + L.θ)) := fun m => by rw [← Real.exp_add]; congr 1; ring
  rw [hs]
  refine e.ext_tUS ?_ ?_ ?_
  · change t (L.lft tD z) + i * t dt = _
    rw [t_dt, tl, tl, hθ]; ring
  · rw [map_add, map_smul, show e.U MappingTorus.dt = 0 from e.U_bas, smul_zero, add_zero, e.U_map, Ul, Ul, cU, cU, hU, hθ, hE, h3 _ hy]; ring
  · rw [map_add, map_smul, show e.S MappingTorus.dt = 0 from e.S_bas, smul_zero, add_zero, e.S_map, Sl, Sl, cS, cS, hS, hθ, hE, h3 _ hy, mul_neg]; ring

end EigenBasis.PantsLift

/-! ## 3. The equation `k² + 3km - 3m² = 1` -/

theorem mul_col (M N : SL(2, ℤ)) : (M * N) 0 0 = M 0 0 * N 0 0 + M 0 1 * N 1 0 ∧ (M * N) 1 0 = M 1 0 * N 0 0 + M 1 1 * N 1 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  constructor <;> rw [Matrix.mul_apply, Fin.sum_univ_two]

theorem succ_col (j : ℤ) : (mat1134 ^ (1 + j)) 0 0 = (mat1134 ^ j) 0 0 + (mat1134 ^ j) 1 0 ∧ (mat1134 ^ (1 + j)) 1 0 = 3 * (mat1134 ^ j) 0 0 + 4 * (mat1134 ^ j) 1 0 := by
  have h := mul_col mat1134 (mat1134 ^ j)
  rw [zpow_add, zpow_one, h.1, h.2, show mat1134 0 0 = 1 from rfl, show mat1134 0 1 = 1 from rfl, show mat1134 1 0 = 3 from rfl, show mat1134 1 1 = 4 from rfl]
  constructor <;> ring

theorem pred_col (j : ℤ) : (mat1134 ^ (-1 + j)) 0 0 = 4 * (mat1134 ^ j) 0 0 - (mat1134 ^ j) 1 0 ∧ (mat1134 ^ (-1 + j)) 1 0 = -3 * (mat1134 ^ j) 0 0 + (mat1134 ^ j) 1 0 := by
  have h := mul_col mat1134⁻¹ (mat1134 ^ j)
  have h0 : ((mat1134⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![4, -1; -3, 1] := by decide
  rw [zpow_add, zpow_neg_one, h.1, h.2, h0]
  constructor
  · change (4 : ℤ) * _ + (-1) * _ = _; ring
  · change (-3 : ℤ) * _ + 1 * _ = _; ring

/-- The first column of `Bʲ` is `(1, 0)` modulo `3`. -/
theorem col_mod (j : ℤ) : (mat1134 ^ j) 0 0 % 3 = 1 ∧ (mat1134 ^ j) 1 0 % 3 = 0 := by
  induction j using Int.induction_on with
  | zero => rw [zpow_zero]; decide
  | succ i ih => rw [add_comm, (succ_col _).1, (succ_col _).2]; omega
  | pred i ih => rw [sub_eq_neg_add, (pred_col _).1, (pred_col _).2]; omega

/-- **The solutions of `k² + 3km - 3m² = 1`** with `k ≡ 1` modulo `3` are the vectors `Bʲ (1, 0) = (k, 3m)`. -/
theorem exists_zpow (n : ℕ) : ∀ k m : ℤ, |m| ≤ n → k ^ 2 + 3 * k * m - 3 * m ^ 2 = 1 → k % 3 = 1 → ∃ j : ℤ, (mat1134 ^ j) 0 0 = k ∧ (mat1134 ^ j) 1 0 = 3 * m := by
  induction n with
  | zero =>
    intro k m hm h1 h2
    have hm0 : m = 0 := abs_nonpos_iff.1 (by simpa using hm)
    subst hm0
    have hk : (k - 1) * (k + 1) = 0 := by linarith
    rcases mul_eq_zero.1 hk with h | h
    · obtain rfl : k = 1 := by omega
      exact ⟨0, by rw [zpow_zero]; decide⟩
    · omega
  | succ n ih =>
    intro k m hm h1 h2
    push_cast at hm
    by_cases hm0 : m = 0
    · subst hm0; exact ih k 0 (by simp) h1 h2
    have key : |m - k| < |m| ∨ |k + 4 * m| < |m| := by
      rcases lt_or_gt_of_ne hm0 with hneg | hpos
      · by_cases hk : k < 0
        · left
          have h3 : 2 * m < k := by by_contra h; push Not at h; nlinarith
          rw [abs_of_neg hneg, abs_lt]; constructor <;> linarith
        · right
          push Not at hk
          have h3 : -3 * m < k := by by_contra h; push Not at h; nlinarith [mul_nonneg hk (by linarith : 0 ≤ -3 * m - k)]
          have h4 : k < -5 * m := by by_contra h; push Not at h; nlinarith
          rw [abs_of_neg hneg, abs_lt]; constructor <;> linarith
      · by_cases hk : 0 < k
        · left
          have h3 : k < 2 * m := by by_contra h; push Not at h; nlinarith
          rw [abs_of_pos hpos, abs_lt]; constructor <;> linarith
        · right
          push Not at hk
          have h3 : k < -3 * m := by by_contra h; push Not at h; nlinarith [mul_nonneg (by linarith : 0 ≤ -k) (by linarith : 0 ≤ k + 3 * m)]
          have h4 : -5 * m < k := by by_contra h; push Not at h; nlinarith
          rw [abs_of_pos hpos, abs_lt]; constructor <;> linarith
    rcases key with h3 | h3
    · obtain ⟨j, a1, a2⟩ := ih (4 * k - 3 * m) (m - k) (by omega) (by linear_combination h1) (by omega)
      refine ⟨1 + j, ?_, ?_⟩
      · rw [(succ_col j).1, a1, a2]; ring
      · rw [(succ_col j).2, a1, a2]; ring
    · obtain ⟨j, a1, a2⟩ := ih (k + 3 * m) (k + 4 * m) (by omega) (by linear_combination h1) (by omega)
      refine ⟨-1 + j, ?_, ?_⟩
      · rw [(pred_col j).1, a1, a2]; ring
      · rw [(pred_col j).2, a1, a2]; ring

/-- **The vector of a `PantsLift` of area `1/21`** with an orbit through `(1/3, 0)` is `Bʲ (1/3, 0)`. -/
theorem exists_zpow_v (e : EigenBasis mat1134) {v : E3} (hv : t v = 0) {d : DeckGroup mat1134} (hd : v = EigenBasis.mv d (E3.mk 0 (1 / 3) 0)) (ha : -(kap e.μ * (e.U v * e.S v)) = 1 / 21) :
    ∃ j : ℤ, v = mapL (mat1134 ^ j) (E3.mk 0 (1 / 3) 0) := by
  have b1 : E3.x (E3.mk 0 (1 / 3) 0) = 1 / 3 := rfl
  have b2 : E3.y (E3.mk 0 (1 / 3) 0) = 0 := rfl
  have hx : E3.x v = (mat1134 ^ d.k) 0 0 / 3 + d.m := by
    have h1 : E3.x v = E3.x (mapL (mat1134 ^ d.k) (E3.mk 0 (1 / 3) 0)) + d.m - d.k * E3.x dt := by rw [hd]; rfl
    rw [h1, x_dt, x_mapL, b1, b2]; ring
  have hy : E3.y v = (mat1134 ^ d.k) 1 0 / 3 + d.n := by
    have h1 : E3.y v = E3.y (mapL (mat1134 ^ d.k) (E3.mk 0 (1 / 3) 0)) + d.n - d.k * E3.y dt := by rw [hd]; rfl
    rw [h1, y_dt, y_mapL, b1, b2]; ring
  obtain ⟨c1, c2⟩ := col_mod d.k
  obtain ⟨c, hc⟩ : ∃ c, (mat1134 ^ d.k) 1 0 = 3 * c := ⟨(mat1134 ^ d.k) 1 0 / 3, by omega⟩
  set k : ℤ := (mat1134 ^ d.k) 0 0 + 3 * d.m with hk
  have hx' : E3.x v = k / 3 := by rw [hx, hk]; push_cast; ring
  have hy' : E3.y v = (c + d.n : ℤ) := by rw [hy, hc]; push_cast; ring
  rw [e.kap_mul v hv, stdOm_eq, x_mapL, y_mapL, show mat1134 0 0 = 1 from rfl, show mat1134 0 1 = 1 from rfl, show mat1134 1 0 = 3 from rfl, show mat1134 1 1 = 4 from rfl, hx', hy'] at ha
  have h1 : (k : ℝ) ^ 2 + 3 * k * (c + d.n : ℤ) - 3 * ((c + d.n : ℤ) : ℝ) ^ 2 = 1 := by
    push_cast at ha ⊢
    rw [div_eq_iff (by norm_num)] at ha
    linarith
  have h2 : k ^ 2 + 3 * k * (c + d.n) - 3 * (c + d.n) ^ 2 = 1 := by exact_mod_cast h1
  obtain ⟨j, j1, j2⟩ := exists_zpow (c + d.n).natAbs k (c + d.n) (by simp) h2 (by omega)
  refine ⟨j, ext' ?_ ?_ ?_⟩
  · rw [t_mapL]; exact hv
  · rw [x_mapL, b1, b2, hx', j1]; ring
  · rw [y_mapL, b1, b2, hy', j2]; push_cast; ring

end SFT
