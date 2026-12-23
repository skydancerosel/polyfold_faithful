import GWMemoir.G1WB1
import Mathlib.Data.NNRat.BigOperators

/-!
# The branches and the weight function on `P(4, 6)`

`ℂ*` acts on `ℂ² \ 0` by `λ · (x, y) = (λ⁴ x, λ⁶ y)`, and on the fibre `ℂ` by `conj λ`.

## Main definitions

* `g1wS x y u t = (1/2) conj(χ(r) u + ψ(r) t)`: the branch belonging to `u⁴ = x`, `t⁶ = y`.
* `g1wLam x y v`: the average over `R₄(x) × R₆(y)` of the indicator of `v = g1wS x y u t`.

## Main results

* `g1wS_smul`, `g1wbRho_mul_norm_g1wS_le`: equivariance, and `ρ |s| ≤ 1`.
* `g1wLam_smul`: invariance; `sum_g1wLam`: total weight `1`; `g1wLam_pos_iff`.
* `g1wLam_eq_sum`: `g1wLam` as a sum over `Fin 4 × Fin 6`, from lists of the roots (a list is only
  needed where the corresponding cut-off does not vanish).
* `g1wS_eq_zero_iff`: for `(x, y) ≠ 0`, `s = 0` iff `u = -t`; `g1wLam_zero_pos_iff`: the zeros are
  the points `(t⁴, t⁶)`, `t ≠ 0`, that is the orbit of `(1, 1)`.
* `g1wLam_zero_of_eq`: the weight of the value `0` there is `2/24`; `g1wLam_zero_slice`: on the
  slices.
-/

open Set Function Topology Filter ComplexConjugate

open scoped ContDiff

noncomputable section

namespace GWMemoir

/-! ### The branches -/

/-- **The branch** `s = (1/2) conj(χ(r) u + ψ(r) t)`. -/
def g1wS (x y u t : ℂ) : ℂ :=
  1 / 2 * conj ((g1wbChi (g1wbR x y) : ℂ) * u + (g1wbPsi (g1wbR x y) : ℂ) * t)

/-- **Equivariance**: `s(λ · (x, y), λ u, λ t) = conj(λ) s(x, y, u, t)`. -/
theorem g1wS_smul {l : ℂ} (hl : l ≠ 0) (x y u t : ℂ) :
    g1wS (l ^ 4 * x) (l ^ 6 * y) (l * u) (l * t) = conj l * g1wS x y u t := by
  unfold g1wS
  rw [g1wbR_smul hl]
  simp only [map_add, map_mul]
  ring

theorem norm_g1wS_le (x y u t : ℂ) : ‖g1wS x y u t‖ ≤ 1 / 2 * (‖u‖ + ‖t‖) := by
  unfold g1wS
  rw [norm_mul, RCLike.norm_conj]
  have e : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [e]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (by norm_num)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (g1wbChi_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg u) (g1wbChi_le_one _)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (g1wbPsi_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg t) (g1wbPsi_le_one _)

/-- **`ρ |s| ≤ 1`.** -/
theorem g1wbRho_mul_norm_g1wS_le {x y u t : ℂ} (hu : u ^ 4 = x) (ht : t ^ 6 = y) :
    g1wbRho x y * ‖g1wS x y u t‖ ≤ 1 := by
  have h1 := g1wbRho_mul_norm_le_x (y := y) hu
  have h2 := g1wbRho_mul_norm_le_y (x := x) ht
  have h3 := mul_le_mul_of_nonneg_left (norm_g1wS_le x y u t) (g1wbRho_nonneg x y)
  nlinarith

/-- **The zeros of the branches**: for `(x, y) ≠ 0`, `u⁴ = x` and `t⁶ = y`, `s = 0` iff
`u = -t`. -/
theorem g1wS_eq_zero_iff {x y u t : ℂ} (h : (x, y) ≠ 0) (hu : u ^ 4 = x) (ht : t ^ 6 = y) :
    g1wS x y u t = 0 ↔ u = -t := by
  have hD := g1wbD_pos h
  have hDe : g1wbD x y = ‖u‖ ^ 24 + ‖t‖ ^ 24 := by
    unfold g1wbD; rw [← hu, ← ht, norm_pow, norm_pow]; ring
  have hR : g1wbR x y * g1wbD x y = ‖u‖ ^ 24 := by
    unfold g1wbR; rw [div_mul_cancel₀ _ hD.ne', ← hu, norm_pow]; ring
  set r := g1wbR x y with hr
  have hS : g1wS x y u t = 0 ↔ (g1wbChi r : ℂ) * u + (g1wbPsi r : ℂ) * t = 0 := by
    unfold g1wS
    rw [mul_eq_zero, or_iff_right (by norm_num), map_eq_zero]
  have key : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ 24 < b ^ 24 → a < b := fun _ hb hab =>
    lt_of_pow_lt_pow_left₀ 24 hb hab
  rw [hS]
  constructor
  · intro h0
    have hn : g1wbChi r * ‖u‖ = g1wbPsi r * ‖t‖ := by
      have h1 := congrArg norm (eq_neg_of_add_eq_zero_left h0)
      rwa [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (g1wbChi_nonneg _), Real.norm_of_nonneg (g1wbPsi_nonneg _)] at h1
    have hr1 : 1 / 3 ≤ r := by
      by_contra hlt
      push Not at hlt
      rw [g1wbPsi_eq_one (by linarith), one_mul] at hn
      have h1 : ‖u‖ < ‖t‖ := key (norm_nonneg u) (norm_nonneg t) (by nlinarith)
      have h2 := mul_le_of_le_one_left (norm_nonneg u) (g1wbChi_le_one r)
      linarith
    have hr2 : r ≤ 2 / 3 := by
      by_contra hlt
      push Not at hlt
      rw [g1wbChi_eq_one hr1, one_mul] at hn
      have h1 : ‖t‖ < ‖u‖ := key (norm_nonneg t) (norm_nonneg u) (by nlinarith)
      have h2 := mul_le_of_le_one_left (norm_nonneg t) (g1wbPsi_le_one r)
      linarith
    rw [g1wbChi_eq_one hr1, g1wbPsi_eq_one hr2, Complex.ofReal_one, one_mul, one_mul] at h0
    exact eq_neg_of_add_eq_zero_left h0
  · intro h0
    have h1 : ‖u‖ = ‖t‖ := by rw [h0, norm_neg]
    have h2 : r = 1 / 2 := by
      rw [h1] at hR hDe
      have h3 : (r - 1 / 2) * g1wbD x y = 0 := by linear_combination hR - hDe / 2
      rcases mul_eq_zero.1 h3 with h3 | h3
      · linarith
      · exact absurd h3 hD.ne'
    rw [g1wbChi_eq_one (by rw [h2]; norm_num), g1wbPsi_eq_one (by rw [h2]; norm_num), h0]
    ring

/-- At a zero of a branch the point is `(t⁴, t⁶)`, with `t ≠ 0`. -/
theorem g1wS_eq_zero_point {x y u t : ℂ} (h : (x, y) ≠ 0) (hu : u ^ 4 = x) (ht : t ^ 6 = y)
    (h0 : g1wS x y u t = 0) : t ≠ 0 ∧ x = t ^ 4 ∧ y = t ^ 6 := by
  have h1 := (g1wS_eq_zero_iff h hu ht).1 h0
  have hx : x = t ^ 4 := by rw [← hu, h1]; ring
  refine ⟨fun h2 => h ?_, hx, ht.symm⟩
  rw [hx, ← ht, h2]
  simp

/-- **At `(1, 1)` exactly the pairs `(1, -1)` and `(-1, 1)` give a zero.** -/
theorem g1wS_one_one_eq_zero_iff {u t : ℂ} (hu : u ^ 4 = 1) (ht : t ^ 6 = 1) :
    g1wS 1 1 u t = 0 ↔ (u = 1 ∧ t = -1) ∨ (u = -1 ∧ t = 1) := by
  have h : ((1 : ℂ), (1 : ℂ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  rw [g1wS_eq_zero_iff h hu ht]
  constructor
  · intro h1
    have h4 : t ^ 4 = 1 := by rw [← hu, h1]; ring
    have h2 : t ^ 2 = 1 := by
      have h3 : t ^ 6 = t ^ 4 * t ^ 2 := by ring
      rw [ht, h4, one_mul] at h3
      exact h3.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h2.trans (one_pow 2).symm) with h3 | h3
    · exact Or.inr ⟨by rw [h1, h3], h3⟩
    · exact Or.inl ⟨by rw [h1, h3, neg_neg], h3⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-! ### The weight function -/

open scoped Classical in
/-- **The weight function** `Λ(x, y, v)`: the average over `R₄(x) × R₆(y)` of
`[v = s(x, y, u, t)]`. -/
def g1wLam (x y v : ℂ) : ℚ≥0 :=
  (((g1wbRoots 4 x).card * (g1wbRoots 6 y).card : ℕ) : ℚ≥0)⁻¹ *
    ∑ p ∈ g1wbRoots 4 x ×ˢ g1wbRoots 6 y, if v = g1wS x y p.1 p.2 then 1 else 0

theorem g1wbCard_ne_zero (x y : ℂ) :
    (((g1wbRoots 4 x).card * (g1wbRoots 6 y).card : ℕ) : ℚ≥0) ≠ 0 :=
  Nat.cast_ne_zero.2 (mul_ne_zero
    (Finset.card_ne_zero.2 (g1wbRoots_nonempty (by norm_num) x))
    (Finset.card_ne_zero.2 (g1wbRoots_nonempty (by norm_num) y)))

/-- `Λ(x, y, v) > 0` iff `v` is the value of a branch. -/
theorem g1wLam_pos_iff (x y v : ℂ) :
    0 < g1wLam x y v ↔ ∃ u t : ℂ, u ^ 4 = x ∧ t ^ 6 = y ∧ v = g1wS x y u t := by
  classical
  unfold g1wLam
  rw [mul_pos_iff_of_pos_left (inv_pos.2 (pos_iff_ne_zero.2 (g1wbCard_ne_zero x y))),
    Finset.sum_pos_iff]
  constructor
  · rintro ⟨p, hp, h⟩
    rw [Finset.mem_product, mem_g1wbRoots (by norm_num), mem_g1wbRoots (by norm_num)] at hp
    by_cases hv : v = g1wS x y p.1 p.2
    · exact ⟨p.1, p.2, hp.1, hp.2, hv⟩
    · rw [if_neg hv] at h; exact absurd h (lt_irrefl _)
  · rintro ⟨u, t, hu, ht, hv⟩
    refine ⟨(u, t), Finset.mem_product.2 ⟨(mem_g1wbRoots (by norm_num)).2 hu,
      (mem_g1wbRoots (by norm_num)).2 ht⟩, ?_⟩
    rw [if_pos hv]; exact one_pos

/-- **The values of positive weight satisfy `ρ |v| ≤ 1`.** -/
theorem g1wbRho_mul_norm_le_of_g1wLam_pos {x y v : ℂ} (h : 0 < g1wLam x y v) :
    g1wbRho x y * ‖v‖ ≤ 1 := by
  obtain ⟨u, t, hu, ht, rfl⟩ := (g1wLam_pos_iff x y v).1 h
  exact g1wbRho_mul_norm_g1wS_le hu ht

open scoped Classical in
/-- **Total weight `1`**: the values of `Λ(x, y, ·)` on any finite set containing the values of the
branches add up to `1`. -/
theorem sum_g1wLam {x y : ℂ} {F : Finset ℂ}
    (hF : ∀ u t : ℂ, u ^ 4 = x → t ^ 6 = y → g1wS x y u t ∈ F) : ∑ v ∈ F, g1wLam x y v = 1 := by
  unfold g1wLam
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h : ∀ p ∈ g1wbRoots 4 x ×ˢ g1wbRoots 6 y,
      (∑ v ∈ F, if v = g1wS x y p.1 p.2 then (1 : ℚ≥0) else 0) = 1 := fun p hp => by
    rw [Finset.mem_product, mem_g1wbRoots (by norm_num), mem_g1wbRoots (by norm_num)] at hp
    rw [Finset.sum_ite_eq', if_pos (hF _ _ hp.1 hp.2)]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_product, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (g1wbCard_ne_zero x y)

/-- **Total weight `1`**, as a finitely supported sum. -/
theorem finsum_g1wLam (x y : ℂ) : ∑ᶠ v, g1wLam x y v = 1 := by
  classical
  set F := (g1wbRoots 4 x ×ˢ g1wbRoots 6 y).image fun p => g1wS x y p.1 p.2 with hF
  have hmem : ∀ u t : ℂ, u ^ 4 = x → t ^ 6 = y → g1wS x y u t ∈ F := fun u t hu ht =>
    Finset.mem_image.2 ⟨(u, t), Finset.mem_product.2 ⟨(mem_g1wbRoots (by norm_num)).2 hu,
      (mem_g1wbRoots (by norm_num)).2 ht⟩, rfl⟩
  rw [finsum_eq_sum_of_support_subset (s := F) _ fun v hv => ?_]
  · exact sum_g1wLam hmem
  · obtain ⟨u, t, hu, ht, rfl⟩ := (g1wLam_pos_iff x y v).1 (pos_iff_ne_zero.2 hv)
    exact hmem u t hu ht

/-- **Invariance**: `Λ(λ · (x, y), conj(λ) v) = Λ(x, y, v)`. -/
theorem g1wLam_smul {l : ℂ} (hl : l ≠ 0) (x y v : ℂ) :
    g1wLam (l ^ 4 * x) (l ^ 6 * y) (conj l * v) = g1wLam x y v := by
  classical
  have hl' : conj l ≠ 0 := (map_ne_zero _).2 hl
  unfold g1wLam
  rw [g1wbRoots_mul (by norm_num) hl, g1wbRoots_mul (by norm_num) hl, Finset.card_map,
    Finset.card_map, Finset.sum_product, Finset.sum_product, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun t _ => if_congr ?_ rfl rfl
  change conj l * v = g1wS _ _ (l * u) (l * t) ↔ _
  rw [g1wS_smul hl]
  exact mul_right_inj' hl'

/-! ### The weight function as a sum over `Fin 4 × Fin 6` -/

/-- An average over the `n`-th roots of `x` is an average over `Fin n`, if the roots are listed
by `U` or if the function is constant. -/
theorem g1wb_average {n : ℕ} (hn : 0 < n) {x : ℂ} {U : Fin n → ℂ} {f : ℂ → ℚ≥0}
    (h : G1wbEnum n x U ∨ ∀ u u', f u = f u') :
    ((g1wbRoots n x).card : ℚ≥0)⁻¹ * ∑ u ∈ g1wbRoots n x, f u =
      (n : ℚ≥0)⁻¹ * ∑ k, f (U k) := by
  have hn' : (n : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rcases h with h | h
  · rw [h.image hn, Finset.card_map, Finset.card_univ, Fintype.card_fin, Finset.sum_map]
    rfl
  · rw [Finset.sum_congr rfl fun u _ => h u 0, Finset.sum_congr rfl fun k _ => h (U k) 0,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      nsmul_eq_mul, inv_mul_cancel_left₀ hn', inv_mul_cancel_left₀ (Nat.cast_ne_zero.2
        (Finset.card_ne_zero.2 (g1wbRoots_nonempty hn x)))]

open scoped Classical in
/-- **`Λ` as a sum over `Fin 4 × Fin 6`** with weights `1/24`: `U` lists the fourth roots of `x`
or `χ(r) = 0`, and `T` lists the sixth roots of `y` or `ψ(r) = 0`. -/
theorem g1wLam_eq_sum {x y : ℂ} {U : Fin 4 → ℂ} {T : Fin 6 → ℂ}
    (hU : G1wbEnum 4 x U ∨ g1wbChi (g1wbR x y) = 0)
    (hT : G1wbEnum 6 y T ∨ g1wbPsi (g1wbR x y) = 0) (v : ℂ) :
    g1wLam x y v =
      ∑ l : Fin 4 × Fin 6, if v = g1wS x y (U l.1) (T l.2) then (1 / 24 : ℚ≥0) else 0 := by
  have hcu : g1wbChi (g1wbR x y) = 0 → ∀ u u' t, g1wS x y u t = g1wS x y u' t := fun h u u' t => by
    unfold g1wS; rw [h, Complex.ofReal_zero, zero_mul, zero_mul]
  have hct : g1wbPsi (g1wbR x y) = 0 → ∀ u t t', g1wS x y u t = g1wS x y u t' := fun h u t t' => by
    unfold g1wS; rw [h, Complex.ofReal_zero, zero_mul, zero_mul]
  let g : ℂ → ℂ → ℚ≥0 := fun u t => if v = g1wS x y u t then 1 else 0
  have h1 : ∀ u, ((g1wbRoots 6 y).card : ℚ≥0)⁻¹ * ∑ t ∈ g1wbRoots 6 y, g u t =
      ((6 : ℕ) : ℚ≥0)⁻¹ * ∑ j, g u (T j) := fun u =>
    g1wb_average (by norm_num) (hT.imp_right fun h t t' => by
      change (if _ then _ else _) = if _ then _ else _
      rw [hct h u t t'])
  have h2 : ((g1wbRoots 4 x).card : ℚ≥0)⁻¹ * ∑ u ∈ g1wbRoots 4 x,
      (((6 : ℕ) : ℚ≥0)⁻¹ * ∑ j, g u (T j)) =
      ((4 : ℕ) : ℚ≥0)⁻¹ * ∑ k, (((6 : ℕ) : ℚ≥0)⁻¹ * ∑ j, g (U k) (T j)) :=
    g1wb_average (by norm_num) (hU.imp_right fun h u u' => by
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      change (if _ then _ else _) = if _ then _ else _
      rw [hcu h u u'])
  have h3 : g1wLam x y v = ((g1wbRoots 4 x).card : ℚ≥0)⁻¹ * ∑ u ∈ g1wbRoots 4 x,
      (((g1wbRoots 6 y).card : ℚ≥0)⁻¹ * ∑ t ∈ g1wbRoots 6 y, g u t) := by
    unfold g1wLam
    rw [Finset.sum_product, ← Finset.mul_sum, Nat.cast_mul, mul_inv, mul_assoc]
  rw [h3, Finset.sum_congr rfl fun u _ => h1 u, h2, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ * (_ * if _ then _ else _) = _
  split_ifs
  · norm_num
  · simp

/-! ### The zeros -/

/-- **The zeros of the multisection**: for `(x, y) ≠ 0` the value `0` has positive weight iff
`(x, y) = (t⁴, t⁶)` with `t ≠ 0`, the orbit of `(1, 1)`. -/
theorem g1wLam_zero_pos_iff {x y : ℂ} (h : (x, y) ≠ 0) :
    0 < g1wLam x y 0 ↔ ∃ t : ℂ, t ≠ 0 ∧ x = t ^ 4 ∧ y = t ^ 6 := by
  rw [g1wLam_pos_iff]
  constructor
  · rintro ⟨u, t, hu, ht, h0⟩
    exact ⟨t, g1wS_eq_zero_point h hu ht h0.symm⟩
  · rintro ⟨t, -, hx, hy⟩
    have hu : (-t) ^ 4 = x := by rw [hx]; ring
    exact ⟨-t, t, hu, hy.symm, ((g1wS_eq_zero_iff h hu hy.symm).2 rfl).symm⟩

/-- **The weight of the value `0` at `(t⁴, t⁶)` is `2/24`**: the pairs `(-t, t)` and `(t, -t)`. -/
theorem g1wLam_zero_of_eq {t : ℂ} (ht : t ≠ 0) : g1wLam (t ^ 4) (t ^ 6) 0 = 2 / 24 := by
  classical
  have hxy : (t ^ 4, t ^ 6) ≠ 0 := fun h => pow_ne_zero 4 ht (congrArg Prod.fst h)
  have hne : -t ≠ t := fun h => ht (self_eq_neg.1 h.symm)
  unfold g1wLam
  rw [card_g1wbRoots (by norm_num) (pow_ne_zero 4 ht),
    card_g1wbRoots (by norm_num) (pow_ne_zero 6 ht), ← Finset.sum_filter]
  have h : (g1wbRoots 4 (t ^ 4) ×ˢ g1wbRoots 6 (t ^ 6)).filter
      (fun p => 0 = g1wS (t ^ 4) (t ^ 6) p.1 p.2) = {(-t, t), (t, -t)} := by
    ext ⟨u, w⟩
    rw [Finset.mem_filter, Finset.mem_product, mem_g1wbRoots (by norm_num),
      mem_g1wbRoots (by norm_num), Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, hw⟩, h0⟩
      change u ^ 4 = _ at hu
      change w ^ 6 = _ at hw
      have h1 := (g1wS_eq_zero_iff hxy hu hw).1 h0.symm
      have h4 : w ^ 4 = t ^ 4 := by rw [← hu, h1]; ring
      have h2 : w ^ 2 = t ^ 2 := by
        have h5 : t ^ 4 * w ^ 2 = t ^ 4 * t ^ 2 := by linear_combination hw - w ^ 2 * h4
        exact mul_left_cancel₀ (pow_ne_zero 4 ht) h5
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
      · exact Or.inl ⟨by rw [h1, h3], h3⟩
      · exact Or.inr ⟨by rw [h1, h3, neg_neg], h3⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · have h1 : (-w) ^ 4 = w ^ 4 := by ring
        exact ⟨⟨h1, rfl⟩, ((g1wS_eq_zero_iff hxy h1 rfl).2 rfl).symm⟩
      · have h1 : (-u) ^ 6 = u ^ 6 := by ring
        exact ⟨⟨rfl, h1⟩, ((g1wS_eq_zero_iff hxy rfl h1).2 (neg_neg u).symm).symm⟩
  rw [h, Finset.sum_pair (fun h => hne (congrArg Prod.fst h))]
  norm_num

/-- The exponent of the equation of the zeros on the slice `i`: `z² = 1` on `s₀(z) = (1, z)`,
`z³ = 1` on `s₁(z) = (z, 1)`. -/
def g1wbExp (i : Fin 2) : ℕ := if i = 0 then 2 else 3

@[simp] theorem g1wbExp_zero : g1wbExp 0 = 2 := rfl

@[simp] theorem g1wbExp_one : g1wbExp 1 = 3 := rfl

/-- The point `s_i(z)` is on the orbit of `(1, 1)` iff `z² = 1` (`i = 0`), `z³ = 1` (`i = 1`). -/
theorem g1wbSl_orbit_iff (i : Fin 2) (z : ℂ) :
    (∃ t : ℂ, t ≠ 0 ∧ (g1wbSl i z).1 = t ^ 4 ∧ (g1wbSl i z).2 = t ^ 6) ↔ z ^ g1wbExp i = 1 := by
  fin_cases i
  · change (∃ t : ℂ, t ≠ 0 ∧ 1 = t ^ 4 ∧ z = t ^ 6) ↔ z ^ 2 = 1
    constructor
    · rintro ⟨t, -, h1, rfl⟩
      rw [show (t ^ 6) ^ 2 = (t ^ 4) ^ 3 by ring, ← h1, one_pow]
    · intro h
      obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) (by norm_num)
      have h1 : t ^ 4 = 1 := by rw [← h]; ring
      refine ⟨t, fun h0 => ?_, h1.symm, ?_⟩
      · rw [h0] at h1; norm_num at h1
      · rw [show t ^ 6 = t ^ 4 * t ^ 2 by ring, h1, one_mul]
  · change (∃ t : ℂ, t ≠ 0 ∧ z = t ^ 4 ∧ 1 = t ^ 6) ↔ z ^ 3 = 1
    constructor
    · rintro ⟨t, -, rfl, h1⟩
      rw [show (t ^ 4) ^ 3 = (t ^ 6) ^ 2 by ring, ← h1, one_pow]
    · intro h
      have hz : z ≠ 0 := fun h0 => by rw [h0] at h; norm_num at h
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq z⁻¹ (n := 2) (by norm_num)
      have h1 : t ^ 6 = 1 := by
        rw [show t ^ 6 = (t ^ 2) ^ 3 by ring, ht, inv_pow, h, inv_one]
      refine ⟨t, fun h0 => ?_, ?_, h1.symm⟩
      · rw [h0] at h1; norm_num at h1
      · rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht]
        field_simp
        exact h

/-- **The zeros on the slices**: `z² = 1` on `s₀(z) = (1, z)`, `z³ = 1` on `s₁(z) = (z, 1)`. -/
theorem g1wLam_zero_pos_slice_iff (i : Fin 2) (z : ℂ) :
    0 < g1wLam (g1wbSl i z).1 (g1wbSl i z).2 0 ↔ z ^ g1wbExp i = 1 :=
  (g1wLam_zero_pos_iff (g1wbSl_ne_zero i z)).trans (g1wbSl_orbit_iff i z)

open scoped Classical in
/-- **The weight of the value `0` on the slices**: `2/24` at the zeros, `0` elsewhere. -/
theorem g1wLam_zero_slice (i : Fin 2) (z : ℂ) :
    g1wLam (g1wbSl i z).1 (g1wbSl i z).2 0 = if z ^ g1wbExp i = 1 then 2 / 24 else 0 := by
  split_ifs with h
  · obtain ⟨t, ht, h1, h2⟩ := (g1wbSl_orbit_iff i z).2 h
    rw [h1, h2]
    exact g1wLam_zero_of_eq ht
  · by_contra h0
    exact h ((g1wLam_zero_pos_slice_iff i z).1 (pos_iff_ne_zero.2 h0))

end GWMemoir
