import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Homogeneous functions and roots for the weighted projective line `P(4, 6)`

`ℂ*` acts on `ℂ² \ 0` by `λ · (x, y) = (λ⁴ x, λ⁶ y)`.  This file has the functions of `(x, y)` used
for a multisection with values in the conjugate of the bundle of weight `1`.

## Main definitions

* `g1wbD x y = |x|⁶ + |y|⁴`, `g1wbRho x y = (|x|⁶ + |y|⁴)^(-1/24)`,
  `g1wbR x y = |x|⁶ / (|x|⁶ + |y|⁴)`.
* `g1wbChi`, `g1wbPsi`: the cut-offs `χ` (`0` on `r ≤ 1/4`, `1` on `r ≥ 1/3`) and `ψ` (`1` on
  `r ≤ 2/3`, `0` on `r ≥ 3/4`).
* `g1wbRoots n x`: the finite set of the `n`-th roots of `x`.
* `g1wbSl i z`: the slices `s₀(z) = (1, z)`, `s₁(z) = (z, 1)`.

## Main results

* `contDiffOn_g1wbRho`, `contDiffOn_g1wbR`: smoothness on `ℂ² \ 0`; `g1wbRho_smul`, `g1wbR_smul`:
  homogeneity; `g1wbRho_mul_norm_le_x`, `g1wbRho_mul_norm_le_y`: `ρ |u| ≤ 1`, `ρ |t| ≤ 1`.
* `card_g1wbRoots`, `card_g1wbRoots_zero`, `g1wbRoots_bijOn`.
* `g1wb_local_root`: smooth local families of the `n`-th roots, with their derivatives.
-/

open Set Function Topology Filter

open scoped ContDiff

noncomputable section

namespace GWMemoir

/-! ### The homogeneous functions -/

/-- `|x|⁶ + |y|⁴`. -/
def g1wbD (x y : ℂ) : ℝ := ‖x‖ ^ 6 + ‖y‖ ^ 4

/-- `ρ = (|x|⁶ + |y|⁴)^(-1/24)`. -/
def g1wbRho (x y : ℂ) : ℝ := g1wbD x y ^ (-(1 / 24) : ℝ)

/-- `r = |x|⁶ / (|x|⁶ + |y|⁴)`. -/
def g1wbR (x y : ℂ) : ℝ := ‖x‖ ^ 6 / g1wbD x y

theorem g1wbD_nonneg (x y : ℂ) : 0 ≤ g1wbD x y := by unfold g1wbD; positivity

theorem g1wbD_pos {x y : ℂ} (h : (x, y) ≠ 0) : 0 < g1wbD x y := by
  unfold g1wbD
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun hy => h (by rw [hx, hy]; rfl)
    have := norm_pos_iff.2 hy
    positivity
  · have := norm_pos_iff.2 hx
    positivity

theorem g1wbD_smul (l x y : ℂ) : g1wbD (l ^ 4 * x) (l ^ 6 * y) = ‖l‖ ^ 24 * g1wbD x y := by
  unfold g1wbD
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  ring

theorem g1wbRho_pos {x y : ℂ} (h : (x, y) ≠ 0) : 0 < g1wbRho x y :=
  Real.rpow_pos_of_pos (g1wbD_pos h) _

theorem g1wbRho_nonneg (x y : ℂ) : 0 ≤ g1wbRho x y := Real.rpow_nonneg (g1wbD_nonneg x y) _

/-- **`ρ(λ · (x, y)) = ρ(x, y) / |λ|`.** -/
theorem g1wbRho_smul (l x y : ℂ) :
    g1wbRho (l ^ 4 * x) (l ^ 6 * y) = g1wbRho x y / ‖l‖ := by
  unfold g1wbRho
  rw [g1wbD_smul, Real.mul_rpow (by positivity) (g1wbD_nonneg x y), ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg l)]
  have e : ((24 : ℕ) : ℝ) * (-(1 / 24) : ℝ) = -1 := by norm_num
  rw [e, Real.rpow_neg_one, div_eq_mul_inv]
  exact mul_comm _ _

/-- **`r` is invariant.** -/
theorem g1wbR_smul {l : ℂ} (hl : l ≠ 0) (x y : ℂ) :
    g1wbR (l ^ 4 * x) (l ^ 6 * y) = g1wbR x y := by
  unfold g1wbR
  rw [g1wbD_smul, norm_mul, norm_pow]
  have h : ‖l‖ ^ 24 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hl)
  rw [show (‖l‖ ^ 4 * ‖x‖) ^ 6 = ‖l‖ ^ 24 * ‖x‖ ^ 6 by ring, mul_div_mul_left _ _ h]

theorem g1wbR_nonneg (x y : ℂ) : 0 ≤ g1wbR x y :=
  div_nonneg (by positivity) (g1wbD_nonneg x y)

theorem g1wbR_le_one (x y : ℂ) : g1wbR x y ≤ 1 :=
  div_le_one_of_le₀ (by unfold g1wbD; have : 0 ≤ ‖y‖ ^ 4 := by positivity
                        linarith) (g1wbD_nonneg x y)

theorem g1wbRho_mul_le {x y : ℂ} {a : ℝ} (ha : 0 ≤ a) (h : a ^ 24 ≤ g1wbD x y) :
    g1wbRho x y * a ≤ 1 := by
  rcases (g1wbD_nonneg x y).eq_or_lt with h0 | h0
  · have : g1wbRho x y = 0 := by
      unfold g1wbRho; rw [← h0]; exact Real.zero_rpow (by norm_num)
    rw [this, zero_mul]; exact zero_le_one
  · have h1 : a ≤ g1wbD x y ^ ((1 / 24 : ℝ)) := by
      have h2 := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 24)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul ha,
        show ((24 : ℕ) : ℝ) * (1 / 24) = 1 by norm_num, Real.rpow_one] at h2
    calc g1wbRho x y * a ≤ g1wbRho x y * g1wbD x y ^ ((1 / 24 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (g1wbRho_nonneg x y)
      _ = 1 := by
          unfold g1wbRho
          rw [← Real.rpow_add h0]; norm_num

/-- **`ρ |u| ≤ 1` for `u⁴ = x`.** -/
theorem g1wbRho_mul_norm_le_x {x y u : ℂ} (hu : u ^ 4 = x) : g1wbRho x y * ‖u‖ ≤ 1 := by
  refine g1wbRho_mul_le (norm_nonneg u) ?_
  unfold g1wbD
  rw [← hu, norm_pow]
  have : 0 ≤ ‖y‖ ^ 4 := by positivity
  nlinarith

/-- **`ρ |t| ≤ 1` for `t⁶ = y`.** -/
theorem g1wbRho_mul_norm_le_y {x y t : ℂ} (ht : t ^ 6 = y) : g1wbRho x y * ‖t‖ ≤ 1 := by
  refine g1wbRho_mul_le (norm_nonneg t) ?_
  unfold g1wbD
  rw [← ht, norm_pow]
  have : 0 ≤ ‖x‖ ^ 6 := by positivity
  nlinarith

/-! ### Smoothness -/

theorem contDiff_g1wbD : ContDiff ℝ ∞ fun p : ℂ × ℂ => g1wbD p.1 p.2 := by
  have h : (fun p : ℂ × ℂ => g1wbD p.1 p.2) = fun p => (‖p.1‖ ^ 2) ^ 3 + (‖p.2‖ ^ 2) ^ 2 := by
    funext p; unfold g1wbD; ring
  rw [h]
  exact ((contDiff_fst.norm_sq ℝ).pow 3).add ((contDiff_snd.norm_sq ℝ).pow 2)

theorem contDiffAt_g1wbRho {p : ℂ × ℂ} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => g1wbRho p.1 p.2) p :=
  contDiff_g1wbD.contDiffAt.rpow_const_of_ne (g1wbD_pos (x := p.1) (y := p.2) hp).ne'

theorem contDiffAt_g1wbR {p : ℂ × ℂ} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => g1wbR p.1 p.2) p := by
  have h : (fun p : ℂ × ℂ => g1wbR p.1 p.2) = fun p => (‖p.1‖ ^ 2) ^ 3 / g1wbD p.1 p.2 := by
    funext p; unfold g1wbR; ring
  rw [h]
  exact ((contDiff_fst.norm_sq ℝ).pow 3).contDiffAt.div contDiff_g1wbD.contDiffAt
    (g1wbD_pos (x := p.1) (y := p.2) hp).ne'

/-- **`ρ` is smooth on `ℂ² \ 0`.** -/
theorem contDiffOn_g1wbRho : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => g1wbRho p.1 p.2) {0}ᶜ :=
  fun _ hp => (contDiffAt_g1wbRho hp).contDiffWithinAt

/-- **`r` is smooth on `ℂ² \ 0`.** -/
theorem contDiffOn_g1wbR : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => g1wbR p.1 p.2) {0}ᶜ :=
  fun _ hp => (contDiffAt_g1wbR hp).contDiffWithinAt

/-! ### The cut-offs -/

/-- The cut-off `χ`: `0` for `r ≤ 1/4`, `1` for `r ≥ 1/3`. -/
def g1wbChi (r : ℝ) : ℝ := Real.smoothTransition (12 * r - 3)

/-- The cut-off `ψ`: `1` for `r ≤ 2/3`, `0` for `r ≥ 3/4`. -/
def g1wbPsi (r : ℝ) : ℝ := Real.smoothTransition (9 - 12 * r)

theorem contDiff_g1wbChi : ContDiff ℝ ∞ g1wbChi :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem contDiff_g1wbPsi : ContDiff ℝ ∞ g1wbPsi :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem g1wbChi_nonneg (r : ℝ) : 0 ≤ g1wbChi r := Real.smoothTransition.nonneg _

theorem g1wbChi_le_one (r : ℝ) : g1wbChi r ≤ 1 := Real.smoothTransition.le_one _

theorem g1wbPsi_nonneg (r : ℝ) : 0 ≤ g1wbPsi r := Real.smoothTransition.nonneg _

theorem g1wbPsi_le_one (r : ℝ) : g1wbPsi r ≤ 1 := Real.smoothTransition.le_one _

theorem g1wbChi_eq_zero {r : ℝ} (h : r ≤ 1 / 4) : g1wbChi r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem g1wbChi_eq_one {r : ℝ} (h : 1 / 3 ≤ r) : g1wbChi r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem g1wbPsi_eq_one {r : ℝ} (h : r ≤ 2 / 3) : g1wbPsi r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem g1wbPsi_eq_zero {r : ℝ} (h : 3 / 4 ≤ r) : g1wbPsi r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-! ### The slices -/

/-- The slices `s₀(z) = (1, z)` and `s₁(z) = (z, 1)`. -/
def g1wbSl (i : Fin 2) (z : ℂ) : ℂ × ℂ := if i = 0 then (1, z) else (z, 1)

@[simp] theorem g1wbSl_zero (z : ℂ) : g1wbSl 0 z = (1, z) := rfl

@[simp] theorem g1wbSl_one (z : ℂ) : g1wbSl 1 z = (z, 1) := rfl

theorem g1wbSl_ne_zero (i : Fin 2) (z : ℂ) : g1wbSl i z ≠ 0 := by
  intro h
  fin_cases i
  · exact one_ne_zero (congrArg Prod.fst h)
  · exact one_ne_zero (congrArg Prod.snd h)

theorem contDiff_g1wbSl (i : Fin 2) : ContDiff ℝ ∞ (g1wbSl i) := by
  fin_cases i
  · exact contDiff_const.prodMk contDiff_id
  · exact contDiff_id.prodMk contDiff_const

/-- `r` along a slice. -/
def g1wbRSl (i : Fin 2) (z : ℂ) : ℝ := g1wbR (g1wbSl i z).1 (g1wbSl i z).2

/-- `r` is smooth along the slices. -/
theorem contDiff_g1wbRSl (i : Fin 2) : ContDiff ℝ ∞ (g1wbRSl i) :=
  contDiff_iff_contDiffAt.2 fun z =>
    (contDiffAt_g1wbR (g1wbSl_ne_zero i z)).comp z (contDiff_g1wbSl i).contDiffAt

/-! ### The finite sets of roots -/

/-- The finite set of the `n`-th roots of `x`: `R₄(x) = g1wbRoots 4 x`, `R₆(y) = g1wbRoots 6 y`. -/
def g1wbRoots (n : ℕ) (x : ℂ) : Finset ℂ := (Polynomial.nthRoots n x).toFinset

theorem mem_g1wbRoots {n : ℕ} (hn : 0 < n) {x u : ℂ} : u ∈ g1wbRoots n x ↔ u ^ n = x := by
  rw [g1wbRoots, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]

theorem g1wbRoots_zero {n : ℕ} (hn : 0 < n) : g1wbRoots n 0 = {0} := by
  ext u
  rw [mem_g1wbRoots hn, Finset.mem_singleton, pow_eq_zero_iff hn.ne']

theorem g1wbRoots_nonempty {n : ℕ} (hn : 0 < n) (x : ℂ) : (g1wbRoots n x).Nonempty := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq x hn
  exact ⟨u, (mem_g1wbRoots hn).2 hu⟩

/-- `U : Fin n → ℂ` lists the `n`-th roots of `x` without repetition. -/
def G1wbEnum (n : ℕ) (x : ℂ) (U : Fin n → ℂ) : Prop :=
  Injective U ∧ ∀ u, u ^ n = x ↔ ∃ k, U k = u

/-- The `n`-th roots of `u₀ⁿ` are `ζᵏ u₀`, `ζ = exp(2πi/n)`. -/
theorem g1wbEnum_pow {n : ℕ} (hn : 0 < n) {u₀ : ℂ} (h0 : u₀ ≠ 0) :
    G1wbEnum n (u₀ ^ n)
      fun k => Complex.exp (2 * Real.pi * Complex.I / n) ^ (k : ℕ) * u₀ := by
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  refine ⟨fun j k h => ?_, fun u => ⟨fun h => ?_, ?_⟩⟩
  · exact Fin.ext (hζ.pow_inj j.2 k.2 (mul_right_cancel₀ h0 h))
  · have h1 : (u / u₀) ^ n = 1 := by rw [div_pow, h, div_self (pow_ne_zero n h0)]
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨i, hi, hi'⟩ := hζ.eq_pow_of_pow_eq_one h1
    refine ⟨⟨i, hi⟩, ?_⟩
    change Complex.exp _ ^ i * u₀ = u
    rw [hi', div_mul_cancel₀ _ h0]
  · rintro ⟨k, rfl⟩
    rw [mul_pow, ← pow_mul, mul_comm (k : ℕ) n, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

theorem G1wbEnum.image {n : ℕ} (hn : 0 < n) {x : ℂ} {U : Fin n → ℂ} (h : G1wbEnum n x U) :
    g1wbRoots n x = Finset.univ.map ⟨U, h.1⟩ := by
  ext u
  rw [mem_g1wbRoots hn, h.2 u, Finset.mem_map]
  simp

/-- **There are `n` roots of `x ≠ 0`**: `4` elements in `R₄(x)`, `6` in `R₆(y)`. -/
theorem card_g1wbRoots {n : ℕ} (hn : 0 < n) {x : ℂ} (hx : x ≠ 0) : (g1wbRoots n x).card = n := by
  obtain ⟨u, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x hn
  have hu : u ≠ 0 := fun h => hx (by rw [h, zero_pow hn.ne'])
  rw [(g1wbEnum_pow hn hu).image hn, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- `R_n(0) = {0}` has one element. -/
theorem card_g1wbRoots_zero {n : ℕ} (hn : 0 < n) : (g1wbRoots n 0).card = 1 := by
  rw [g1wbRoots_zero hn, Finset.card_singleton]

/-- `R_n(λⁿ x) = λ R_n(x)`. -/
theorem g1wbRoots_mul {n : ℕ} (hn : 0 < n) {l : ℂ} (hl : l ≠ 0) (x : ℂ) :
    g1wbRoots n (l ^ n * x) = (g1wbRoots n x).map ⟨fun u => l * u, mul_right_injective₀ hl⟩ := by
  ext u
  rw [mem_g1wbRoots hn, Finset.mem_map]
  constructor
  · intro h
    refine ⟨l⁻¹ * u, (mem_g1wbRoots hn).2 ?_, mul_inv_cancel_left₀ hl u⟩
    rw [mul_pow, h, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero n hl)]
  · rintro ⟨w, hw, rfl⟩
    rw [mem_g1wbRoots hn] at hw
    change (l * w) ^ n = _
    rw [mul_pow, hw]

/-- **`u ↦ λ u` is a bijection of `R_n(x)` onto `R_n(λⁿ x)`.** -/
theorem g1wbRoots_bijOn {n : ℕ} (hn : 0 < n) {l : ℂ} (hl : l ≠ 0) (x : ℂ) :
    BijOn (fun u => l * u) (g1wbRoots n x) (g1wbRoots n (l ^ n * x)) := by
  rw [g1wbRoots_mul hn hl, Finset.coe_map]
  exact (mul_right_injective₀ hl).injOn.bijOn_image

/-! ### Smooth local families of roots -/

/-- **Smooth families of roots near `z₀ ≠ 0`**: on an open neighbourhood `V` of `z₀` there are `n`
smooth functions listing the `n`-th roots of `z`, with `U_k' = U_k / (n z)`. -/
theorem g1wb_local_root {n : ℕ} (hn : 0 < n) {z₀ : ℂ} (h0 : z₀ ≠ 0) :
    ∃ (V : Set ℂ) (U : Fin n → ℂ → ℂ), IsOpen V ∧ z₀ ∈ V ∧ (∀ z ∈ V, z ≠ 0) ∧
      (∀ k, ∀ z ∈ V, ContDiffAt ℝ ∞ (U k) z) ∧ (∀ z ∈ V, G1wbEnum n z fun k => U k z) ∧
      ∀ k, ∀ z ∈ V, HasDerivAt (U k) (U k z / (n * z)) z := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq z₀ hn
  have ha0 : a ≠ 0 := fun h => h0 (by rw [← ha, h, zero_pow hn.ne'])
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  let w : ℂ → ℂ := fun z => a * Complex.exp (Complex.log (z / z₀) / n)
  let V : Set ℂ := (fun z => z / z₀) ⁻¹' Complex.slitPlane
  have hV0 : ∀ z ∈ V, z ≠ 0 := fun z hz h => by
    have h1 : z / z₀ ∈ Complex.slitPlane := hz
    rw [h, zero_div] at h1
    exact Complex.slitPlane_ne_zero h1 rfl
  have hwpow : ∀ z ∈ V, w z ^ n = z := fun z hz => by
    change (a * Complex.exp (Complex.log (z / z₀) / n)) ^ n = z
    rw [mul_pow, ha, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hn0,
      Complex.exp_log (div_ne_zero (hV0 z hz) h0), mul_div_cancel₀ _ h0]
  have hw0 : ∀ z, w z ≠ 0 := fun z => mul_ne_zero ha0 (Complex.exp_ne_zero _)
  have hws : ∀ z ∈ V, ContDiffAt ℝ ∞ w z := fun z hz => by
    have h1 : ContDiffAt ℂ ∞ (fun z : ℂ => z / z₀) z := contDiffAt_id.div_const z₀
    have h3 : ContDiffAt ℂ ∞ (fun z : ℂ => Complex.log (z / z₀)) z :=
      ContDiffAt.comp (g := Complex.log) z (Complex.contDiffAt_log hz) h1
    have h2 : ContDiffAt ℂ ∞ w z := contDiffAt_const.mul (h3.div_const (n : ℂ)).cexp
    exact h2.restrict_scalars ℝ
  have hwd : ∀ z ∈ V, HasDerivAt w (w z / (n * z)) z := fun z hz => by
    have h1 : HasDerivAt (fun z : ℂ => z / z₀) (1 / z₀) z := (hasDerivAt_id z).div_const z₀
    have h2 := (((h1.clog hz).div_const (n : ℂ)).cexp).const_mul a
    refine h2.congr_deriv ?_
    have hz0 := hV0 z hz
    change _ = a * Complex.exp (Complex.log (z / z₀) / n) / (n * z)
    field_simp
  refine ⟨V, fun k z => Complex.exp (2 * Real.pi * Complex.I / n) ^ (k : ℕ) * w z,
    Complex.isOpen_slitPlane.preimage (continuous_id.div_const z₀), ?_, hV0, fun k z hz =>
      contDiffAt_const.mul (hws z hz), fun z hz => ?_, fun k z hz => ?_⟩
  · change z₀ / z₀ ∈ Complex.slitPlane
    rw [div_self h0]; exact Complex.one_mem_slitPlane
  · have h1 := g1wbEnum_pow hn (hw0 z)
    rwa [hwpow z hz] at h1
  · exact ((hwd z hz).const_mul _).congr_deriv (by ring)

end GWMemoir
