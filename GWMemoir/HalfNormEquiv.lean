import GWMemoir.HalfNormExt

/-!
# The intrinsic norm on the half-cylinders, part 2: equivalence with the restriction norm

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (p. 49) and §4.3.

`GWMemoir.Scales` defines `H^{ℓ+m,δ_m}(ℝ^± × S¹)` (`scHalfPosOff`, `scHalfNegOff`) as the
quotient of `H^{ℓ+m,δ_m}(ℝ × S¹)` by the maps vanishing on `ℝ^± × S¹`, with the quotient norm
`‖v‖ = inf {‖u‖_{ℓ+m,δ_m} : u ↦ v}`, the norm of `u` taken on all of `ℝ × S¹`.  The memoir's norm is
the intrinsic one,

  `|v|²_{ℝ^±} = ∑_{|α| ≤ ℓ+m} ∫_{ℝ^± × S¹} |D^α v|² e^{2δ_m |s|} ds dt`
  `           = ∑_p ‖1_{ℝ^±}(s) e^{δ_m|s|} ∂^p u‖²_{L²(ℝ × S¹)}`     (`halfN_PSq`, `halfN_NSq`)

on any representative `u` (`halfN_PSq_eq`, `halfN_NSq_eq`); `halfN_guDv_wP_restrict` writes each
term as the `L²` norm over `[0, ∞) × S¹` for the restricted measure.

* `halfN_van_dv_pos`, `halfN_van_dv_neg`: the weak derivatives of a map vanishing on `ℝ^± × S¹`
  vanish there, so the intrinsic norm depends only on the class.
* **`halfN_P_norm_equiv_of`, `halfN_N_norm_equiv_of`**: with the explicit constant
  `C = (N (M e^{δ_m} k + 1))² N + 1`, `k = ℓ + m`, `N` the number of multi-indices of order
  `≤ k`, `M` any constant of the pointwise reflection bound (`halfN_GBound`):
  `|v|² ≤ ‖v‖² ≤ C |v|²`.
* `halfN_P_norm_equiv`, `halfN_N_norm_equiv`: the same with `M` from `zaN_G_bound`
  (`halfN_GBound_witness`).

The reflection is across `s = 0` only (`GWMemoir.HalfNormExt`).
-/

open Set Filter Topology MeasureTheory Finset
open scoped ENNReal NNReal ContDiff
open Polyfold Polyfold.CylinderSobolev

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. Locality of the weak derivatives on a half-cylinder -/

section Local

variable {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

lemma halfN_van_mono {I J : Set ℝ} (hJ : J ⊆ I) {f : Lp ℝ 2 cyl} (h : Van I f) : Van J f := by
  filter_upwards [h] with x hx hxJ
  exact hx (hJ hxJ)

lemma halfN_inv_le (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
  have h1 : (1 : ℝ) ≤ n + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  calc 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
    _ ≤ _ := h1

/-- **Locality on `ℝ⁺ × S¹`**: `w = 0` on `(0, ∞) × S¹` gives `∂^p w = 0` there. -/
theorem halfN_van_dv_pos {w : H k hd} (hw : Van (Set.Ioi 0) (valCLM k hd w))
    (p : CylinderSobolev.idx k) : ∀ᵐ x ∂cyl, 0 < x.1 → dv (H.toSub w) p x = 0 := by
  have hl : ∀ n : ℕ, ∀ᵐ x ∂cyl, x.1 ∈ Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) →
      dv (H.toSub w) p x = 0 := fun n =>
    zaN_van_dv_loc (α := 0) (β := (n : ℝ) + 2) (by positivity) (halfN_inv_le n) (by linarith)
      (halfN_van_mono (fun s hs => hs.1) hw) p
  filter_upwards [ae_all_iff.2 hl] with x hx hx0
  obtain ⟨n, hn⟩ := exists_nat_gt (max x.1 (1 / x.1))
  have h1 := (le_max_left x.1 (1 / x.1)).trans_lt hn
  have h2 := (le_max_right x.1 (1 / x.1)).trans_lt hn
  refine hx n ⟨?_, by linarith⟩
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hx0] at h2
  nlinarith

/-- **Locality on `ℝ⁻ × S¹`**: `w = 0` on `(-∞, 0) × S¹` gives `∂^p w = 0` there. -/
theorem halfN_van_dv_neg {w : H k hd} (hw : Van (Set.Iio 0) (valCLM k hd w))
    (p : CylinderSobolev.idx k) : ∀ᵐ x ∂cyl, x.1 < 0 → dv (H.toSub w) p x = 0 := by
  have hl : ∀ n : ℕ, ∀ᵐ x ∂cyl, x.1 ∈ Icc (-((n : ℝ) + 1)) (-(1 / ((n : ℝ) + 1))) →
      dv (H.toSub w) p x = 0 := fun n => by
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have := halfN_inv_le n
    exact zaN_van_dv_loc (α := -((n : ℝ) + 2)) (β := 0) (by linarith) (by linarith)
      (by linarith) (halfN_van_mono (fun s hs => hs.2) hw) p
  filter_upwards [ae_all_iff.2 hl] with x hx hx0
  have hx0' : 0 < -x.1 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max (-x.1) (1 / (-x.1)))
  have h1 := (le_max_left (-x.1) (1 / (-x.1))).trans_lt hn
  have h2 := (le_max_right (-x.1) (1 / (-x.1))).trans_lt hn
  have h3 : 1 / ((n : ℝ) + 1) ≤ -x.1 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hx0'] at h2
    nlinarith
  exact hx n ⟨by linarith, by linarith⟩

/-- Two representatives agree, for the weight `W`, when `∂^p (u - u') = 0` where `W ≠ 0`. -/
lemma halfN_guDv_congr_of {W : ℝ → ℝ} {u u' : H k hd} {p : CylinderSobolev.idx k}
    (h : ∀ᵐ x ∂cyl, W x.1 ≠ 0 → dv (H.toSub (u - u')) p x = 0) :
    guDv W u p = guDv W u' p := by
  unfold guDv
  refine eLpNorm_congr_ae ?_
  have h2 := dv_lin 1 (-1) u u' p
  rw [show (1 : ℝ) • u + (-1 : ℝ) • u' = u - u' by rw [one_smul, neg_one_smul, sub_eq_add_neg]]
    at h2
  filter_upwards [h, h2] with x hx1 hx2
  show W x.1 * dv (H.toSub u) p x = W x.1 * dv (H.toSub u') p x
  by_cases hW : W x.1 = 0
  · rw [hW, zero_mul, zero_mul]
  · have e := hx1 hW
    rw [hx2] at e
    have : dv (H.toSub u) p x = dv (H.toSub u') p x := by linarith
    rw [this]

/-- The intrinsic norm on `ℝ⁺ × S¹` is the same on two representatives of one class. -/
lemma halfN_guSq_wP_congr {u u' : H k hd} (h : Van (Set.Ioi 0) (valCLM k hd (u - u'))) :
    guSq (halfN_wP d) u = guSq (halfN_wP d) u' := by
  unfold guSq
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [halfN_guDv_congr_of (W := halfN_wP d) ?_]
  filter_upwards [halfN_van_dv_pos h p, zaN_ae_ne 0] with x hx hx0 hW
  refine hx (lt_of_le_of_ne ?_ (Ne.symm hx0))
  by_contra hneg
  exact hW (indicator_of_notMem (show x.1 ∉ Set.Ici (0 : ℝ) from hneg) (guE d))

/-- The intrinsic norm on `ℝ⁻ × S¹` is the same on two representatives of one class. -/
lemma halfN_guSq_wN_congr {u u' : H k hd} (h : Van (Set.Iio 0) (valCLM k hd (u - u'))) :
    guSq (halfN_wN d) u = guSq (halfN_wN d) u' := by
  unfold guSq
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [halfN_guDv_congr_of (W := halfN_wN d) ?_]
  filter_upwards [halfN_van_dv_neg h p, zaN_ae_ne 0] with x hx hx0 hW
  have hle : x.1 ≤ 0 := by
    by_contra hneg
    exact hW (indicator_of_notMem (show x.1 ∉ Set.Iic (0 : ℝ) from hneg) (guE d))
  exact hx (lt_of_le_of_ne hle hx0)

/-- `‖u‖²_{k,d} = ∑_p ‖e^{d|s|} ∂^p u‖²`, the norm of `H^{k,d}(ℝ × S¹)`. -/
lemma halfN_guSq_guE (u : H k hd) : guSq (guE d) u = ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [norm_sq_H, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), guSq]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [guDv_guE, ENNReal.ofReal_pow (norm_nonneg _)]

/-- **The intrinsic form**: `‖1_{[0,∞)} e^{d|s|} ∂^p u‖_{L²(ℝ × S¹)}` is the `L²` norm of
`e^{d|s|} ∂^p u` over `[0, ∞) × S¹`. -/
lemma halfN_guDv_wP_restrict (u : H k hd) (p : CylinderSobolev.idx k) :
    guDv (halfN_wP d) u p = eLpNorm (fun x : ℝ × ℝ => guE d x.1 * dv (H.toSub u) p x) 2
      (cyl.restrict {x : ℝ × ℝ | 0 ≤ x.1}) := by
  have hs : MeasurableSet {x : ℝ × ℝ | 0 ≤ x.1} := measurableSet_le measurable_const measurable_fst
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hs, guDv]
  congr 1
  funext x
  by_cases hx : 0 ≤ x.1
  · rw [indicator_of_mem (show x ∈ {x : ℝ × ℝ | 0 ≤ x.1} from hx), halfN_wP,
      indicator_of_mem (show x.1 ∈ Set.Ici (0 : ℝ) from hx)]
  · rw [indicator_of_notMem (show x ∉ {x : ℝ × ℝ | 0 ≤ x.1} from hx), halfN_wP,
      indicator_of_notMem (show x.1 ∉ Set.Ici (0 : ℝ) from hx), zero_mul]

/-- The same over `(-∞, 0] × S¹`. -/
lemma halfN_guDv_wN_restrict (u : H k hd) (p : CylinderSobolev.idx k) :
    guDv (halfN_wN d) u p = eLpNorm (fun x : ℝ × ℝ => guE d x.1 * dv (H.toSub u) p x) 2
      (cyl.restrict {x : ℝ × ℝ | x.1 ≤ 0}) := by
  have hs : MeasurableSet {x : ℝ × ℝ | x.1 ≤ 0} := measurableSet_le measurable_fst measurable_const
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hs, guDv]
  congr 1
  funext x
  by_cases hx : x.1 ≤ 0
  · rw [indicator_of_mem (show x ∈ {x : ℝ × ℝ | x.1 ≤ 0} from hx), halfN_wN,
      indicator_of_mem (show x.1 ∈ Set.Iic (0 : ℝ) from hx)]
  · rw [indicator_of_notMem (show x ∉ {x : ℝ × ℝ | x.1 ≤ 0} from hx), halfN_wN,
      indicator_of_notMem (show x.1 ∉ Set.Iic (0 : ℝ) from hx), zero_mul]

end Local

/-! ## 2. Extension of an arbitrary representative -/

/-- From the extension of test functions to all representatives (density of the test
functions): for `u ∈ H^{k,d}(ℝ × S¹)` and `ε > 0` there is `u'` equal to `u` on `I × S¹` with
`∑_p ‖e^{d|s|} ∂^p u'‖ ≤ C ∑_p ‖W ∂^p u‖ + ε`. -/
theorem halfN_ext_rep {k : ℕ} {d : ℝ} (hd : 0 ≤ d) {I : Set ℝ} {W : ℝ → ℝ}
    (hWm : Measurable W) (hW : ∀ s, |W s| ≤ 1 * |guE d s|) {C : ℝ} (hC0 : 0 ≤ C)
    (ext : ∀ {φ : ℝ × ℝ → ℝ}, IsTest φ → H k hd)
    (hvan : ∀ {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ), Van I (valCLM k hd (ext hφ - toH k hd hφ)))
    (hb : ∀ {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ),
      guSum (guE d) (ext hφ) ≤ ENNReal.ofReal C * guSum W (toH k hd hφ))
    (u : H k hd) (ε : ℝ) (hε : 0 < ε) :
    ∃ u' : H k hd, Van I (valCLM k hd (u' - u)) ∧
      guSum (guE d) u' ≤ ENNReal.ofReal C * guSum W u + ENNReal.ofReal ε := by
  set N := Fintype.card (CylinderSobolev.idx k)
  set ε' := ε / ((C + 1) * N + 1)
  have hε' : 0 < ε' := by positivity
  obtain ⟨_, hball, φ, hφ, rfl⟩ := Metric.dense_iff.1 (dense_test k hd) u ε' hε'
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hball
  set w := ext hφ
  refine ⟨w + (u - toH k hd hφ), ?_, ?_⟩
  · rw [show w + (u - toH k hd hφ) - u = w - toH k hd hφ by abel]
    exact hvan hφ
  have hn1 : guSum (guE d) (u - toH k hd hφ) ≤ (N : ℝ≥0∞) * ENNReal.ofReal ε' :=
    (guSum_guE_le _).trans (zaN_mulL (ENNReal.ofReal_le_ofReal hball.le) _)
  have hn2 : guSum (guE d) (toH k hd hφ - u) ≤ (N : ℝ≥0∞) * ENNReal.ofReal ε' := by
    rw [← neg_sub, show -(u - toH k hd hφ) = (-1 : ℝ) • (u - toH k hd hφ) by simp]
    refine (guSum_guE_le _).trans (zaN_mulL (ENNReal.ofReal_le_ofReal ?_) _)
    rw [norm_smul]; simpa using hball.le
  have hWle : ∀ v : H k hd, guSum W v ≤ guSum (guE d) v := fun v => by
    have h := guSum_le_mul zero_le_one hW v
    rwa [ENNReal.ofReal_one, one_mul] at h
  have h1 : guSum W (toH k hd hφ) ≤ guSum W u + (N : ℝ≥0∞) * ENNReal.ofReal ε' := by
    calc guSum W (toH k hd hφ) = guSum W (u + (toH k hd hφ - u)) := by rw [add_sub_cancel]
      _ ≤ guSum W u + guSum W (toH k hd hφ - u) := guSum_add hWm _ _
      _ ≤ _ := add_le_add le_rfl ((hWle _).trans hn2)
  calc guSum (guE d) (w + (u - toH k hd hφ))
      ≤ guSum (guE d) w + guSum (guE d) (u - toH k hd hφ) := guSum_add (measurable_guE d) _ _
    _ ≤ ENNReal.ofReal C * (guSum W u + (N : ℝ≥0∞) * ENNReal.ofReal ε') +
          (N : ℝ≥0∞) * ENNReal.ofReal ε' :=
        add_le_add ((hb hφ).trans (zaN_mulL h1 _)) hn1
    _ = ENNReal.ofReal C * guSum W u + ENNReal.ofReal ((C + 1) * N * ε') := by
        rw [mul_add, add_assoc, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hC0 zero_le_one,
          ENNReal.ofReal_natCast, ENNReal.ofReal_one]
        ring
    _ ≤ _ := by
        refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
        have hN : (0 : ℝ) ≤ (C + 1) * N := by positivity
        simp only [ε']
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith

/-! ## 3. The intrinsic norm on a quotient `H^{ℓ+m,δ_m}(I × S¹)` -/

section Quot

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The level-`m` subspace of the maps vanishing on `I × S¹`. -/
abbrev halfN_L (I : Set ℝ) (hI : MeasurableSet I) (m : ℕ) :=
  (scCylOff ℓ δ h0 hmono).levelSub (vanishHOff ℓ δ h0 hmono I hI) m

/-- The quotient map `H^{ℓ+m,δ_m}(ℝ × S¹) → H^{ℓ+m,δ_m}(I × S¹)`. -/
def halfN_q (I : Set ℝ) (hI : MeasurableSet I) (m : ℕ) :
    H (ℓ + m) (δ_nonneg δ h0 hmono m) →L[ℝ] (scRestrOff ℓ δ h0 hmono I hI) m :=
  (halfN_L ℓ δ h0 hmono I hI m).mkQL

/-- The intrinsic squared norm `∑_p ‖W ∂^p u‖²` of `v ∈ H^{ℓ+m,δ_m}(I × S¹)`, on a
representative `u`.  For the weights `halfN_wP`, `halfN_wN` it is the same on every
representative; the infimum only makes the definition independent of a choice. -/
def halfN_intrSq (I : Set ℝ) (hI : MeasurableSet I) (W : ℝ → ℝ) (m : ℕ)
    (v : (scRestrOff ℓ δ h0 hmono I hI) m) : ℝ≥0∞ :=
  ⨅ u : {u : H (ℓ + m) (δ_nonneg δ h0 hmono m) // halfN_q ℓ δ h0 hmono I hI m u = v},
    guSq W u.1

variable {ℓ δ h0 hmono}

lemma halfN_van_of_q {I : Set ℝ} {hI : MeasurableSet I} {m : ℕ}
    {u u' : H (ℓ + m) (δ_nonneg δ h0 hmono m)}
    (h : halfN_q ℓ δ h0 hmono I hI m u = halfN_q ℓ δ h0 hmono I hI m u') :
    Van I (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) (u - u')) :=
  memLo.1 ((Submodule.Quotient.eq _).1 h)

lemma halfN_q_of_van {I : Set ℝ} {hI : MeasurableSet I} {m : ℕ}
    {u u' : H (ℓ + m) (δ_nonneg δ h0 hmono m)}
    (h : Van I (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) (u - u'))) :
    halfN_q ℓ δ h0 hmono I hI m u = halfN_q ℓ δ h0 hmono I hI m u' :=
  (Submodule.Quotient.eq _).2 (memLo.2 h)

/-- The intrinsic norm is computed on any representative, when `guSq W` only sees the class. -/
theorem halfN_intrSq_eq {I : Set ℝ} {hI : MeasurableSet I} {W : ℝ → ℝ} {m : ℕ}
    (hc : ∀ u u' : H (ℓ + m) (δ_nonneg δ h0 hmono m),
      Van I (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) (u - u')) → guSq W u = guSq W u')
    {v : (scRestrOff ℓ δ h0 hmono I hI) m} (u : H (ℓ + m) (δ_nonneg δ h0 hmono m))
    (hu : halfN_q ℓ δ h0 hmono I hI m u = v) :
    halfN_intrSq ℓ δ h0 hmono I hI W m v = guSq W u := by
  refine le_antisymm (iInf_le_of_le ⟨u, hu⟩ le_rfl) (le_iInf fun u' => ?_)
  exact (hc _ _ (halfN_van_of_q (hu.trans u'.2.symm))).le

/-- **Restriction**: the intrinsic norm is at most the square of the quotient norm. -/
theorem halfN_intrSq_le_norm {I : Set ℝ} {hI : MeasurableSet I} {W : ℝ → ℝ} {m : ℕ}
    (hW : ∀ s, |W s| ≤ 1 * |guE (δ m) s|) (v : (scRestrOff ℓ δ h0 hmono I hI) m) :
    halfN_intrSq ℓ δ h0 hmono I hI W m v ≤ ENNReal.ofReal (‖v‖ ^ 2) := by
  refine le_ofReal_of_reps (S := halfN_L ℓ δ h0 hmono I hI m) v (f := fun t => t ^ 2)
    (by fun_prop) (fun x hx y _ hxy => pow_le_pow_left₀ hx hxy 2)
    fun (a : H (ℓ + m) (δ_nonneg δ h0 hmono m)) ha => ?_
  refine (iInf_le_of_le ⟨a, ha⟩ le_rfl).trans (le_of_le_of_eq ?_ (halfN_guSq_guE a))
  unfold guSq
  refine Finset.sum_le_sum fun p _ => pow_le_pow_left₀ bot_le ?_ 2
  have h := guDv_le_mul zero_le_one hW a p
  rwa [ENNReal.ofReal_one, one_mul] at h

/-- **Extension**: the square of the quotient norm is at most `C² N + 1` times the intrinsic
norm, when every representative extends with the bound `C`. -/
theorem halfN_norm_le_intrSq {I : Set ℝ} {hI : MeasurableSet I} {W : ℝ → ℝ} {m : ℕ}
    (hc : ∀ u u' : H (ℓ + m) (δ_nonneg δ h0 hmono m),
      Van I (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) (u - u')) → guSq W u = guSq W u')
    {C : ℝ} (hC0 : 0 ≤ C)
    (hext : ∀ (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) (ε : ℝ), 0 < ε →
      ∃ u' : H (ℓ + m) (δ_nonneg δ h0 hmono m),
        Van I (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) (u' - u)) ∧
        guSum (guE (δ m)) u' ≤ ENNReal.ofReal C * guSum W u + ENNReal.ofReal ε)
    (v : (scRestrOff ℓ δ h0 hmono I hI) m) :
    ENNReal.ofReal (‖v‖ ^ 2) ≤
      ENNReal.ofReal (C ^ 2 * Fintype.card (CylinderSobolev.idx (ℓ + m)) + 1) *
        halfN_intrSq ℓ δ h0 hmono I hI W m v := by
  set N := Fintype.card (CylinderSobolev.idx (ℓ + m))
  obtain ⟨u, hu⟩ := Submodule.mkQ_surjective _ v
  change halfN_q ℓ δ h0 hmono I hI m u = v at hu
  set A := ENNReal.ofReal C * guSum W u
  have hbound : ∀ ε : ℝ, 0 < ε → ENNReal.ofReal (‖v‖ ^ 2) ≤ (A + ENNReal.ofReal ε) ^ 2 := by
    intro ε hε
    obtain ⟨u', hvan, hle⟩ := hext u ε hε
    have hu' : halfN_q ℓ δ h0 hmono I hI m u' = v := (halfN_q_of_van hvan).trans hu
    have hn : ‖v‖ ≤ ‖u'‖ := by
      rw [← hu']; exact Submodule.Quotient.norm_mk_le (halfN_L ℓ δ h0 hmono I hI m) u'
    rw [ENNReal.ofReal_pow (norm_nonneg _)]
    exact pow_le_pow_left' ((ENNReal.ofReal_le_ofReal hn).trans
      ((ofReal_norm_le_guSum u').trans hle)) 2
  have hT : Tendsto (fun ε : ℝ => (A + ENNReal.ofReal ε) ^ 2) (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝 (A ^ 2)) := by
    have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
      have := ENNReal.continuous_ofReal.tendsto (0 : ℝ)
      rw [ENNReal.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 := (tendsto_const_nhds (x := A)).add h1
    rw [add_zero] at h2
    exact ((ENNReal.continuous_pow 2).tendsto A).comp h2
  have hA : ENNReal.ofReal (‖v‖ ^ 2) ≤ A ^ 2 :=
    ge_of_tendsto hT (eventually_nhdsWithin_of_forall fun ε hε => hbound ε hε)
  refine hA.trans ?_
  rw [halfN_intrSq_eq hc u hu]
  calc A ^ 2 = ENNReal.ofReal C ^ 2 * guSum W u ^ 2 := by rw [mul_pow]
    _ ≤ ENNReal.ofReal C ^ 2 * ((N : ℝ≥0∞) * guSq W u) := zaN_mulL (guSum_sq_le _ _) _
    _ = ENNReal.ofReal (C ^ 2 * N) * guSq W u := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hC0, ENNReal.ofReal_natCast,
          mul_assoc]
    _ ≤ _ := zaN_mulR (ENNReal.ofReal_le_ofReal (by linarith)) _

end Quot

/-! ## 4. The half-cylinders `ℝ⁺ × S¹` and `ℝ⁻ × S¹` -/

/-- The pointwise bound of the reflections `G_c`, with constant `M` (the hypothesis of the
explicit-constant theorems; witnessed by `halfN_GBound_witness`). -/
def halfN_GBound (k : ℕ) (M : ℝ) : Prop :=
  ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ → ∀ (c : ℝ) (a b : ℕ), a + b ≤ k → ∀ x,
    |pD a b (zaN_G k c φ) x| ≤ M * ∑ l : Fin k, ∑ q : CylinderSobolev.idx k,
      |pD q.1.1 q.1.2 φ (zaN_L (zaN_lam l) ((1 + zaN_lam l) * c) x)|

/-- **Witness**: for every `k` a constant `M ≥ 0` with `halfN_GBound k M` exists. -/
theorem halfN_GBound_witness (k : ℕ) : ∃ M, 0 ≤ M ∧ halfN_GBound k M := zaN_G_bound k

/-- The explicit constant: `(N (M e^d k + 1))² N + 1`, `N` the number of multi-indices of order
`≤ k`. -/
def halfN_const (k : ℕ) (M d : ℝ) : ℝ :=
  ((Fintype.card (CylinderSobolev.idx k) : ℝ) * (M * Real.exp d * k + 1)) ^ 2 *
    Fintype.card (CylinderSobolev.idx k) + 1

lemma halfN_one_le_const (k : ℕ) (M d : ℝ) : 1 ≤ halfN_const k M d := by
  unfold halfN_const
  have : 0 ≤ ((Fintype.card (CylinderSobolev.idx k) : ℝ) * (M * Real.exp d * k + 1)) ^ 2 *
    Fintype.card (CylinderSobolev.idx k) := by positivity
  linarith

section Halves

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The intrinsic squared norm on `H^{ℓ+m,δ_m}(ℝ⁺ × S¹)`**:
`∑_{|α| ≤ ℓ+m} ∫_{ℝ⁺ × S¹} |D^α v|² e^{2δ_m |s|} ds dt`. -/
def halfN_PSq (m : ℕ) (v : (scHalfPosOff ℓ δ h0 hmono) m) : ℝ≥0∞ :=
  halfN_intrSq ℓ δ h0 hmono (Set.Ioi 0) measurableSet_Ioi (halfN_wP (δ m)) m v

/-- **The intrinsic squared norm on `H^{ℓ+m,δ_m}(ℝ⁻ × S¹)`**:
`∑_{|α| ≤ ℓ+m} ∫_{ℝ⁻ × S¹} |D^α v|² e^{2δ_m |s|} ds dt`. -/
def halfN_NSq (m : ℕ) (v : (scHalfNegOff ℓ δ h0 hmono) m) : ℝ≥0∞ :=
  halfN_intrSq ℓ δ h0 hmono (Set.Iio 0) measurableSet_Iio (halfN_wN (δ m)) m v

variable {ℓ δ h0 hmono}

/-- `halfN_PSq` on any representative. -/
theorem halfN_PSq_eq {m : ℕ} {v : (scHalfPosOff ℓ δ h0 hmono) m}
    (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) (hu : qPo ℓ δ h0 hmono m u = v) :
    halfN_PSq ℓ δ h0 hmono m v = guSq (halfN_wP (δ m)) u :=
  halfN_intrSq_eq (fun _ _ h => halfN_guSq_wP_congr h) u hu

/-- `halfN_NSq` on any representative. -/
theorem halfN_NSq_eq {m : ℕ} {v : (scHalfNegOff ℓ δ h0 hmono) m}
    (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) (hu : qNo ℓ δ h0 hmono m u = v) :
    halfN_NSq ℓ δ h0 hmono m v = guSq (halfN_wN (δ m)) u :=
  halfN_intrSq_eq (fun _ _ h => halfN_guSq_wN_congr h) u hu

/-- **Equivalence on `ℝ⁺ × S¹`, explicit constant**: for `M` with `halfN_GBound (ℓ+m) M`,
`|v|² ≤ ‖v‖² ≤ C |v|²` with `C = halfN_const (ℓ+m) M δ_m`. -/
theorem halfN_P_norm_equiv_of {m : ℕ} {M : ℝ} (hM0 : 0 ≤ M) (hM : halfN_GBound (ℓ + m) M)
    (v : (scHalfPosOff ℓ δ h0 hmono) m) :
    halfN_PSq ℓ δ h0 hmono m v ≤ ENNReal.ofReal (‖v‖ ^ 2) ∧
      ENNReal.ofReal (‖v‖ ^ 2) ≤
        ENNReal.ofReal (halfN_const (ℓ + m) M (δ m)) * halfN_PSq ℓ δ h0 hmono m v := by
  have hd := δ_nonneg δ h0 hmono m
  refine ⟨halfN_intrSq_le_norm (halfN_abs_wP_le (δ m)) v, ?_⟩
  exact halfN_norm_le_intrSq (fun _ _ h => halfN_guSq_wP_congr h) (by positivity)
    (fun u ε hε => halfN_ext_rep hd (halfN_measurable_wP (δ m)) (halfN_abs_wP_le (δ m))
      (by positivity) (fun hφ => halfN_extPH (ℓ + m) hd hφ) (fun hφ => halfN_van_extP hd hφ)
      (fun hφ => halfN_extP_bound_of hd hM0 hM hφ) u ε hε) v

/-- **Equivalence on `ℝ⁻ × S¹`, explicit constant**. -/
theorem halfN_N_norm_equiv_of {m : ℕ} {M : ℝ} (hM0 : 0 ≤ M) (hM : halfN_GBound (ℓ + m) M)
    (v : (scHalfNegOff ℓ δ h0 hmono) m) :
    halfN_NSq ℓ δ h0 hmono m v ≤ ENNReal.ofReal (‖v‖ ^ 2) ∧
      ENNReal.ofReal (‖v‖ ^ 2) ≤
        ENNReal.ofReal (halfN_const (ℓ + m) M (δ m)) * halfN_NSq ℓ δ h0 hmono m v := by
  have hd := δ_nonneg δ h0 hmono m
  refine ⟨halfN_intrSq_le_norm (halfN_abs_wN_le (δ m)) v, ?_⟩
  exact halfN_norm_le_intrSq (fun _ _ h => halfN_guSq_wN_congr h) (by positivity)
    (fun u ε hε => halfN_ext_rep hd (halfN_measurable_wN (δ m)) (halfN_abs_wN_le (δ m))
      (by positivity) (fun hφ => halfN_extNH (ℓ + m) hd hφ) (fun hφ => halfN_van_extN hd hφ)
      (fun hφ => halfN_extN_bound_of hd hM0 hM hφ) u ε hε) v

variable (ℓ δ h0 hmono)

/-- **The intrinsic and restriction norms on `H^{ℓ+m,δ_m}(ℝ⁺ × S¹)` are equivalent.** -/
theorem halfN_P_norm_equiv (m : ℕ) : ∃ C, 1 ≤ C ∧ ∀ v : (scHalfPosOff ℓ δ h0 hmono) m,
    halfN_PSq ℓ δ h0 hmono m v ≤ ENNReal.ofReal (‖v‖ ^ 2) ∧
      ENNReal.ofReal (‖v‖ ^ 2) ≤ ENNReal.ofReal C * halfN_PSq ℓ δ h0 hmono m v := by
  obtain ⟨M, hM0, hM⟩ := halfN_GBound_witness (ℓ + m)
  exact ⟨_, halfN_one_le_const _ _ _, fun v => halfN_P_norm_equiv_of hM0 hM v⟩

/-- **The intrinsic and restriction norms on `H^{ℓ+m,δ_m}(ℝ⁻ × S¹)` are equivalent.** -/
theorem halfN_N_norm_equiv (m : ℕ) : ∃ C, 1 ≤ C ∧ ∀ v : (scHalfNegOff ℓ δ h0 hmono) m,
    halfN_NSq ℓ δ h0 hmono m v ≤ ENNReal.ofReal (‖v‖ ^ 2) ∧
      ENNReal.ofReal (‖v‖ ^ 2) ≤ ENNReal.ofReal C * halfN_NSq ℓ δ h0 hmono m v := by
  obtain ⟨M, hM0, hM⟩ := halfN_GBound_witness (ℓ + m)
  exact ⟨_, halfN_one_le_const _ _ _, fun v => halfN_N_norm_equiv_of hM0 hM v⟩

end Halves

end GWMemoir.Neck
