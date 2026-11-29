import GWMemoir.ZaNormProps

/-!
# The intrinsic norm on the half-cylinders, part 1: extension across `s = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 and §4.3.

The intrinsic squared norm of `H^{k,d}(ℝ^± × S¹)` is
`∑_{|α| ≤ k} ∫_{ℝ^± × S¹} |D^α u|² e^{2d|s|} ds dt`.  On a representative on `ℝ × S¹` it is
`∑_p ‖w^± ∂^p u‖²_{L²}` with the weights `halfN_wP d = 1_{[0,∞)} e^{d|s|}` and
`halfN_wN d = 1_{(-∞,0]} e^{d|s|}`.

Here a test function `φ` is extended from `ℝ⁺ × S¹` (resp. `ℝ⁻ × S¹`) to `ℝ × S¹` by the
higher-order reflection `G_0 φ` of `GWMemoir.ZaNormRefl`, across `s = 0` only:

* `halfN_extPF k φ = G_0 φ + 1_{s > 0} (φ - G_0 φ)`: `φ` for `s > 0`, `G_0 φ` for `s ≤ 0`;
* `halfN_extNF k φ = φ + 1_{s > 0} (G_0 φ - φ)`: `φ` for `s ≤ 0`, `G_0 φ` for `s > 0`.

Both lie in `H^{k,d}(ℝ × S¹)` with the piecewise derivatives (`halfN_extPH`, `halfN_extNH`), and

  `∑_p ‖e^{d|s|} ∂^p E^± φ‖_{L²(ℝ × S¹)} ≤ C ∑_p ‖w^± ∂^p φ‖_{L²}`,   `C = N (M e^d k + 1)`

(`halfN_extP_bound`, `halfN_extN_bound`), with `N` the number of multi-indices `|α| ≤ k` and `M`
the constant of the pointwise bound `zaN_G_bound`.

**The weight near the reflection.**  `G_0 φ` vanishes for `|s| > ε = 1/(k+1)`, and for `|s| ≤ ε`
it only uses the values of `φ` at `s' = -λ_j s`, `λ_j = j + 1 ≤ k`, so `|s'| ≤ λ_j ε ≤ 1` and `s'`
lies on the other side of `0`.  There the weight is `e^{d|s|} ≤ e^{dε} ≤ e^d` on the reflected
side, and `e^{d|s'|} ≥ 1` at the reflected point.  So the weight changes by at most the factor
`e^d` (`halfN_condP`, `halfN_condN`).  Since `e^{d|s|}` is even and `λ_j ≥ 1`, in fact
`e^{d|s|} ≤ e^{d|s'|}`; the cruder factor `e^d` is all the bound uses.  The Jacobian of
`s ↦ -λ_j s` is `λ_j ≥ 1`, so the change of variables does not increase `L²` norms
(`zaN_eLpNorm_comp_L_le`).
-/

open Set Filter Topology MeasureTheory Finset
open scoped ENNReal NNReal ContDiff
open Polyfold Polyfold.CylinderSobolev

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. The intrinsic weights -/

/-- The weight of the intrinsic norm on `ℝ⁺ × S¹`: `e^{d|s|}` on `[0, ∞)`, `0` elsewhere. -/
def halfN_wP (d s : ℝ) : ℝ := (Set.Ici 0).indicator (guE d) s

/-- The weight of the intrinsic norm on `ℝ⁻ × S¹`: `e^{d|s|}` on `(-∞, 0]`, `0` elsewhere. -/
def halfN_wN (d s : ℝ) : ℝ := (Set.Iic 0).indicator (guE d) s

lemma halfN_measurable_wP (d : ℝ) : Measurable (halfN_wP d) :=
  (measurable_guE d).indicator measurableSet_Ici

lemma halfN_measurable_wN (d : ℝ) : Measurable (halfN_wN d) :=
  (measurable_guE d).indicator measurableSet_Iic

lemma halfN_abs_wP_le (d s : ℝ) : |halfN_wP d s| ≤ 1 * |guE d s| := by
  rw [one_mul]; unfold halfN_wP
  by_cases hs : s ∈ Set.Ici (0 : ℝ)
  · rw [indicator_of_mem hs]
  · rw [indicator_of_notMem hs, abs_zero]; exact abs_nonneg _

lemma halfN_abs_wN_le (d s : ℝ) : |halfN_wN d s| ≤ 1 * |guE d s| := by
  rw [one_mul]; unfold halfN_wN
  by_cases hs : s ∈ Set.Iic (0 : ℝ)
  · rw [indicator_of_mem hs]
  · rw [indicator_of_notMem hs, abs_zero]; exact abs_nonneg _

lemma halfN_one_le_guE {d : ℝ} (hd : 0 ≤ d) (s : ℝ) : 1 ≤ guE d s :=
  Real.one_le_exp (mul_nonneg hd (abs_nonneg _))

lemma halfN_guE_le_exp {d : ℝ} (hd : 0 ≤ d) {s : ℝ} (hs : |s| ≤ 1) : guE d s ≤ Real.exp d :=
  Real.exp_le_exp.2 (by nlinarith [abs_nonneg s])

/-! ## 2. A piece bound for general weights -/

/-- The weighted derivatives `W(s) ∂^q φ` of a test function, as functions. -/
def halfN_F {k : ℕ} (W : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (q : CylinderSobolev.idx k) (x : ℝ × ℝ) : ℝ :=
  W x.1 * pD q.1.1 q.1.2 φ x

variable {k : ℕ} {φ : ℝ × ℝ → ℝ}

lemma halfN_measurable_F {W : ℝ → ℝ} (hW : Measurable W) (hφ : IsTest φ)
    (q : CylinderSobolev.idx k) : Measurable (halfN_F (k := k) W φ q) :=
  (hW.comp measurable_fst).mul (hφ.pD q.1.1 q.1.2).smooth.continuous.measurable

lemma halfN_eLpNorm_F {d : ℝ} (hd : 0 ≤ d) {W : ℝ → ℝ} (hφ : IsTest φ)
    (q : CylinderSobolev.idx k) :
    eLpNorm (halfN_F (k := k) W φ q) 2 cyl = guDv W (toH k hd hφ) q := by
  unfold guDv halfN_F
  refine eLpNorm_congr_ae ?_
  filter_upwards [dv_toH_ae (k := k) (hd := hd) hφ q] with x hx
  rw [hx]

/-- **The piece across `s = c`, general weights**: if `|om| ≤ B` on the part of `S` within `ε` of
`c` and the intrinsic weight `W` is `≥ 1` in absolute value at the reflected points, the
`om`-weighted derivatives of `G_c φ` on `S` are bounded by `M B` times the `W`-weighted derivatives
of `φ` at the reflected points. -/
lemma halfN_piece_bound {om W : ℝ → ℝ} {B M : ℝ} (hB : 0 ≤ B) (hM0 : 0 ≤ M)
    (hM : ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ → ∀ (c : ℝ) (a b : ℕ), a + b ≤ k → ∀ x,
      |pD a b (zaN_G k c φ) x| ≤ M * ∑ l : Fin k, ∑ q : CylinderSobolev.idx k,
        |pD q.1.1 q.1.2 φ (zaN_L (zaN_lam l) ((1 + zaN_lam l) * c) x)|)
    (hφ : IsTest φ) {a b : ℕ} (hab : a + b ≤ k) (c : ℝ) (S : Set ℝ)
    (hS : ∀ s ∈ S, |s - c| ≤ zaN_eps k →
      |om s| ≤ B ∧ ∀ l : Fin k, 1 ≤ |W (c - zaN_lam l * (s - c))|)
    (x : ℝ × ℝ) :
    |S.indicator om x.1 * pD a b (zaN_G k c φ) x| ≤ M * B *
      ∑ l : Fin k, ∑ q, |halfN_F (k := k) W φ q (zaN_L (zaN_lam l) ((1 + zaN_lam l) * c) x)| := by
  have hpos : 0 ≤ M * B *
      ∑ l : Fin k, ∑ q, |halfN_F (k := k) W φ q (zaN_L (zaN_lam l) ((1 + zaN_lam l) * c) x)| := by
    positivity
  by_cases hxS : x.1 ∈ S
  swap
  · rw [indicator_of_notMem hxS, zero_mul, abs_zero]; exact hpos
  by_cases hx : zaN_eps k < |x.1 - c|
  · rw [zaN_pD_G_zero φ c a b hx, mul_zero, abs_zero]; exact hpos
  push Not at hx
  obtain ⟨hw, hmem⟩ := hS x.1 hxS hx
  rw [indicator_of_mem hxS, abs_mul]
  have hpt : ∀ (l : Fin k) (q : CylinderSobolev.idx k),
      |pD q.1.1 q.1.2 φ (zaN_L (zaN_lam l) ((1 + zaN_lam l) * c) x)| ≤
        |halfN_F (k := k) W φ q (zaN_L (zaN_lam l) ((1 + zaN_lam l) * c) x)| := by
    intro l q
    unfold halfN_F
    rw [abs_mul]
    refine le_mul_of_one_le_left (abs_nonneg _) ?_
    rw [zaN_L_fst]; exact hmem l
  calc |om x.1| * |pD a b (zaN_G k c φ) x|
      ≤ B * (M * ∑ l : Fin k, ∑ q : CylinderSobolev.idx k,
          |pD q.1.1 q.1.2 φ (zaN_L (zaN_lam l) ((1 + zaN_lam l) * c) x)|) :=
        mul_le_mul hw (hM φ hφ.smooth c a b hab x) (abs_nonneg _) hB
    _ ≤ B * (M * ∑ l : Fin k, ∑ q,
          |halfN_F (k := k) W φ q (zaN_L (zaN_lam l) ((1 + zaN_lam l) * c) x)|) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun q _ => hpt l q) hM0) hB
    _ = _ := by ring

/-- **The bound for one derivative of a one-ended extension.**  If `e^{d|s|} ∂^p E` splits
pointwise into the reflected piece on `S'` and the `W`-weighted derivative of `φ`, then
`‖e^{d|s|} ∂^p E‖ ≤ (M e^d k + 1) ∑_q ‖W ∂^q φ‖`. -/
lemma halfN_guDv_ext_le {d : ℝ} (hd : 0 ≤ d) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ → ∀ (c : ℝ) (a b : ℕ), a + b ≤ k → ∀ x,
      |pD a b (zaN_G k c φ) x| ≤ M * ∑ l : Fin k, ∑ q : CylinderSobolev.idx k,
        |pD q.1.1 q.1.2 φ (zaN_L (zaN_lam l) ((1 + zaN_lam l) * c) x)|)
    (hφ : IsTest φ) {W : ℝ → ℝ} (hW : Measurable W) {S' : Set ℝ} (hS' : MeasurableSet S')
    (hcond : ∀ s ∈ S', |s - 0| ≤ zaN_eps k →
      |guE d s| ≤ Real.exp d ∧ ∀ l : Fin k, 1 ≤ |W (0 - zaN_lam l * (s - 0))|)
    (E : H k hd) (p : CylinderSobolev.idx k) {D : ℝ × ℝ → ℝ}
    (hdv : dv (H.toSub E) p =ᵐ[cyl] D)
    (hsplit : ∀ x, |guE d x.1 * D x| ≤
      |S'.indicator (guE d) x.1 * pD p.1.1 p.1.2 (zaN_G k 0 φ) x| +
        |W x.1 * pD p.1.1 p.1.2 φ x|) :
    guDv (guE d) E p ≤ ENNReal.ofReal (M * Real.exp d * k + 1) * guSum W (toH k hd hφ) := by
  have hab := mem_idx.1 p.2
  set M' := M * Real.exp d
  have hM' : 0 ≤ M' := by positivity
  set S := guSum W (toH k hd hφ)
  have hFS : ∑ _l : Fin k, ∑ q : CylinderSobolev.idx k, eLpNorm (halfN_F (k := k) W φ q) 2 cyl =
      (k : ℝ≥0∞) * S := by
    simp only [halfN_eLpNorm_F hd hφ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rfl
  have hT0 := zaN_eLpNorm_le_sum (halfN_F (k := k) W φ) (halfN_measurable_F hW hφ)
    (fun l => (1 + zaN_lam l) * 0) hM'
    (halfN_piece_bound (Real.exp_pos d).le hM0 hM hφ hab 0 S' hcond)
  rw [hFS] at hT0
  have hT1 : eLpNorm (fun x => W x.1 * pD p.1.1 p.1.2 φ x) 2 cyl ≤ S := by
    rw [show (fun x => W x.1 * pD p.1.1 p.1.2 φ x) = halfN_F (k := k) W φ p from rfl,
      halfN_eLpNorm_F hd hφ]
    exact Finset.single_le_sum (f := fun q => guDv W (toH k hd hφ) q)
      (fun _ _ => bot_le) (Finset.mem_univ p)
  have hm0 : AEStronglyMeasurable
      (fun x : ℝ × ℝ => |S'.indicator (guE d) x.1 * pD p.1.1 p.1.2 (zaN_G k 0 φ) x|) cyl :=
    (continuous_abs.measurable.comp ((((measurable_guE d).indicator hS').comp
      measurable_fst).mul ((zaN_isTest_G hφ 0).pD _ _).smooth.continuous.measurable))
        |>.aestronglyMeasurable
  have hm1 : AEStronglyMeasurable
      (fun x : ℝ × ℝ => |W x.1 * pD p.1.1 p.1.2 φ x|) cyl :=
    (continuous_abs.measurable.comp (halfN_measurable_F (k := k) hW hφ p))
      |>.aestronglyMeasurable
  calc guDv (guE d) E p
      = eLpNorm (fun x => guE d x.1 * D x) 2 cyl := by
        unfold guDv
        refine eLpNorm_congr_ae ?_
        filter_upwards [hdv] with x hx
        rw [hx]
    _ ≤ eLpNorm ((fun x => |S'.indicator (guE d) x.1 * pD p.1.1 p.1.2 (zaN_G k 0 φ) x|) +
          fun x => |W x.1 * pD p.1.1 p.1.2 φ x|) 2 cyl := by
        refine eLpNorm_mono fun x => ?_
        simp only [Pi.add_apply, Real.norm_eq_abs]
        exact (hsplit x).trans (le_abs_self _)
    _ ≤ eLpNorm (fun x => |S'.indicator (guE d) x.1 * pD p.1.1 p.1.2 (zaN_G k 0 φ) x|) 2 cyl +
          eLpNorm (fun x => |W x.1 * pD p.1.1 p.1.2 φ x|) 2 cyl :=
        eLpNorm_add_le hm0 hm1 (by norm_num)
    _ = eLpNorm (fun x => S'.indicator (guE d) x.1 * pD p.1.1 p.1.2 (zaN_G k 0 φ) x) 2 cyl +
          eLpNorm (fun x => W x.1 * pD p.1.1 p.1.2 φ x) 2 cyl := by
        simp only [← Real.norm_eq_abs, eLpNorm_norm]
    _ ≤ ENNReal.ofReal M' * ((k : ℝ≥0∞) * S) + S := by gcongr
    _ = ENNReal.ofReal (M' * k + 1) * S := by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul hM',
          ENNReal.ofReal_natCast, ENNReal.ofReal_one]
        ring

/-- Summing over the multi-indices. -/
lemma halfN_guSum_ext_le {d : ℝ} (hd : 0 ≤ d) {A : ℝ} (E : H k hd)
    {S : ℝ≥0∞} (h : ∀ p : CylinderSobolev.idx k, guDv (guE d) E p ≤ ENNReal.ofReal A * S) :
    guSum (guE d) E ≤ ENNReal.ofReal (Fintype.card (CylinderSobolev.idx k) * A) * S := by
  calc guSum (guE d) E ≤ ∑ _p : CylinderSobolev.idx k, ENNReal.ofReal A * S :=
        Finset.sum_le_sum fun p _ => h p
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
        ring

/-! ## 3. The extension from `ℝ⁺ × S¹` -/

/-- **The extension from `ℝ⁺ × S¹`**: `E⁺ φ = G_0 φ + 1_{s > 0} (φ - G_0 φ)`. -/
def halfN_extPF (k : ℕ) (φ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  zaN_G k 0 φ + (zaN_hs 0).indicator (φ - zaN_G k 0 φ)

/-- Its derivatives `∂_s^a ∂_t^b`, piecewise. -/
def halfN_extPD (k : ℕ) (φ : ℝ × ℝ → ℝ) (a b : ℕ) : ℝ × ℝ → ℝ :=
  pD a b (zaN_G k 0 φ) + (zaN_hs 0).indicator (pD a b (φ - zaN_G k 0 φ))

theorem halfN_hwd_extP (hφ : IsTest φ) {a b : ℕ} (hab : a + b ≤ k) :
    HasWeakDeriv a b (halfN_extPF k φ) (halfN_extPD k φ a b) := by
  have hG0 := zaN_isTest_G (k := k) hφ 0
  have hD1 := zaN_isTest_sub hφ hG0
  have h1 := hG0.smPer.hasWeakDeriv a b
  have h2 := zaN_hwd_hs hD1 0 b a fun i hi t => by
    rw [zaN_pD_sub hφ.smooth hG0.smooth, Pi.sub_apply,
      zaN_G_match hφ.smooth 0 (by omega : i < k) b t, sub_self]
  have ms0 := zaN_measurableSet_hs 0
  exact h1.add h2 (hG0.memLp 2) ((hD1.memLp 2).indicator ms0) ((hG0.pD a b).memLp 2)
    (((hD1.pD a b).memLp 2).indicator ms0)

lemma halfN_memLp_extPF (hφ : IsTest φ) : MemLp (halfN_extPF k φ) 2 cyl := by
  have hG0 := zaN_isTest_G (k := k) hφ 0
  exact (hG0.memLp 2).add (((zaN_isTest_sub hφ hG0).memLp 2).indicator (zaN_measurableSet_hs 0))

lemma halfN_memLp_extPD (hφ : IsTest φ) (a b : ℕ) : MemLp (halfN_extPD k φ a b) 2 cyl := by
  have hG0 := zaN_isTest_G (k := k) hφ 0
  exact ((hG0.pD a b).memLp 2).add ((((zaN_isTest_sub hφ hG0).pD a b).memLp 2).indicator
    (zaN_measurableSet_hs 0))

lemma halfN_memLp_wt_extPD (hφ : IsTest φ) (d : ℝ) (a b : ℕ) :
    MemLp (fun x => wt d x * halfN_extPD k φ a b x) 2 cyl := by
  have hG0 := zaN_isTest_G (k := k) hφ 0
  have e : (fun x => wt d x * halfN_extPD k φ a b x) =
      (fun x => wt d x * pD a b (zaN_G k 0 φ) x) +
        (zaN_hs 0).indicator (fun x => wt d x * pD a b (φ - zaN_G k 0 φ) x) := by
    funext x
    simp only [halfN_extPD, Pi.add_apply, mul_add, indicator_mul_right]
  rw [e]
  exact (hG0.pD a b).memLp_wt d |>.add
    ((((zaN_isTest_sub hφ hG0).pD a b).memLp_wt d).indicator (zaN_measurableSet_hs 0))

variable (k) in
/-- **`E⁺ φ` as an element of `H^{k,d}(ℝ × S¹)`.** -/
def halfN_extPH {d : ℝ} (hd : 0 ≤ d) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) : H k hd :=
  (⟨(halfN_memLp_extPF (k := k) hφ).toLp _, fun a b hab =>
    ⟨halfN_extPD k φ a b, (halfN_hwd_extP hφ hab).congr_ae
      (halfN_memLp_extPF hφ).coeFn_toLp.symm (ae_eq_refl _), halfN_memLp_wt_extPD hφ d a b⟩⟩ :
    Hsub k hd)

lemma halfN_dv_extPH {d : ℝ} (hd : 0 ≤ d) (hφ : IsTest φ) (p : CylinderSobolev.idx k) :
    dv (H.toSub (halfN_extPH k hd hφ)) p =ᵐ[cyl] halfN_extPD k φ p.1.1 p.1.2 :=
  dv_unique _ p ((halfN_hwd_extP hφ (mem_idx.1 p.2)).congr_ae
    (halfN_memLp_extPF hφ).coeFn_toLp.symm (ae_eq_refl _)) (halfN_memLp_extPD hφ _ _)

lemma halfN_extPF_eq {x : ℝ × ℝ} (h0 : 0 < x.1) : halfN_extPF k φ x = φ x := by
  simp only [halfN_extPF, Pi.add_apply, zaN_hs_apply, Pi.sub_apply, if_pos h0]
  ring

/-- `E⁺ φ = φ` on `ℝ⁺ × S¹`. -/
theorem halfN_van_extP {d : ℝ} (hd : 0 ≤ d) (hφ : IsTest φ) :
    Van (Set.Ioi 0) (valCLM k hd (halfN_extPH k hd hφ - toH k hd hφ)) := by
  rw [map_sub]
  have h2 : (valCLM k hd (halfN_extPH k hd hφ) : ℝ × ℝ → ℝ) =ᵐ[cyl] halfN_extPF k φ :=
    (halfN_memLp_extPF hφ).coeFn_toLp
  have h3 : (valCLM k hd (toH k hd hφ) : ℝ × ℝ → ℝ) =ᵐ[cyl] φ := (hφ.memLp 2).coeFn_toLp
  filter_upwards [Lp.coeFn_sub (valCLM k hd (halfN_extPH k hd hφ)) (valCLM k hd (toH k hd hφ)),
    h2, h3] with x hx1 hx2 hx3 hx
  rw [hx1, Pi.sub_apply, hx2, hx3, halfN_extPF_eq hx, sub_self]

/-- The pointwise splitting of `e^{d|s|} ∂^p E⁺ φ`. -/
lemma halfN_extP_split {d : ℝ} (hφ : IsTest φ) (a b : ℕ) (x : ℝ × ℝ) :
    |guE d x.1 * halfN_extPD k φ a b x| ≤
      |(Set.Iic 0).indicator (guE d) x.1 * pD a b (zaN_G k 0 φ) x| +
        |halfN_wP d x.1 * pD a b φ x| := by
  have hG0 := zaN_isTest_G (k := k) hφ 0
  have e : halfN_extPD k φ a b x = pD a b (zaN_G k 0 φ) x +
      (if 0 < x.1 then pD a b φ x - pD a b (zaN_G k 0 φ) x else 0) := by
    simp only [halfN_extPD, Pi.add_apply, zaN_hs_apply, zaN_pD_sub hφ.smooth hG0.smooth,
      Pi.sub_apply]
  rw [e]
  rcases le_or_gt x.1 0 with h0 | h0
  · rw [if_neg (not_lt.2 h0), indicator_of_mem (show x.1 ∈ Set.Iic 0 from h0), add_zero]
    have := abs_nonneg (halfN_wP d x.1 * pD a b φ x)
    linarith
  · rw [if_pos h0, add_sub_cancel,
      show halfN_wP d x.1 = guE d x.1 from indicator_of_mem (show x.1 ∈ Set.Ici 0 from h0.le) _]
    have := abs_nonneg ((Set.Iic 0).indicator (guE d) x.1 * pD a b (zaN_G k 0 φ) x)
    linarith

/-- **The weight near the reflection, `ℝ⁺` side**: for `-ε ≤ s ≤ 0`, `e^{d|s|} ≤ e^d`, and the
reflected points `-λ_l s ∈ [0, 1]` carry the weight `halfN_wP d = e^{d|·|} ≥ 1`. -/
lemma halfN_condP {d : ℝ} (hd : 0 ≤ d) :
    ∀ s ∈ Set.Iic (0 : ℝ), |s - 0| ≤ zaN_eps k →
      |guE d s| ≤ Real.exp d ∧ ∀ l : Fin k, 1 ≤ |halfN_wP d (0 - zaN_lam l * (s - 0))| := by
  intro s hs hx
  rw [sub_zero] at hx
  have hε := zaN_eps_le_one k
  refine ⟨by rw [abs_of_pos (guE_pos _ _)]; exact halfN_guE_le_exp hd (by linarith), fun l => ?_⟩
  have hl1 := zaN_one_le_lam l
  have hs' : s ≤ 0 := hs
  have hmem : 0 - zaN_lam l * (s - 0) ∈ Set.Ici (0 : ℝ) := by
    simp only [Set.mem_Ici]; nlinarith
  rw [halfN_wP, indicator_of_mem hmem, abs_of_pos (guE_pos _ _)]
  exact halfN_one_le_guE hd _

/-- **The extension bound from `ℝ⁺ × S¹`**, with the explicit constant
`C = N (M e^d k + 1)`, `M` any constant of the pointwise bound `zaN_G_bound`:
`∑_p ‖e^{d|s|} ∂^p E⁺ φ‖ ≤ C ∑_p ‖1_{[0,∞)} e^{d|s|} ∂^p φ‖`. -/
theorem halfN_extP_bound_of {d : ℝ} (hd : 0 ≤ d) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ → ∀ (c : ℝ) (a b : ℕ), a + b ≤ k → ∀ x,
      |pD a b (zaN_G k c φ) x| ≤ M * ∑ l : Fin k, ∑ q : CylinderSobolev.idx k,
        |pD q.1.1 q.1.2 φ (zaN_L (zaN_lam l) ((1 + zaN_lam l) * c) x)|)
    (hφ : IsTest φ) :
    guSum (guE d) (halfN_extPH k hd hφ) ≤
      ENNReal.ofReal (Fintype.card (CylinderSobolev.idx k) * (M * Real.exp d * k + 1)) *
        guSum (halfN_wP d) (toH k hd hφ) :=
  halfN_guSum_ext_le hd _ fun p =>
    halfN_guDv_ext_le hd hM0 hM hφ (halfN_measurable_wP d) measurableSet_Iic (halfN_condP hd) _ p
      (halfN_dv_extPH hd hφ p) (halfN_extP_split hφ _ _)

theorem halfN_extP_bound (k : ℕ) {d : ℝ} (hd : 0 ≤ d) : ∃ C, 0 ≤ C ∧
    ∀ {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ),
    guSum (guE d) (halfN_extPH k hd hφ) ≤ ENNReal.ofReal C * guSum (halfN_wP d) (toH k hd hφ) := by
  obtain ⟨M, hM0, hM⟩ := zaN_G_bound k
  exact ⟨_, by positivity, fun hφ => halfN_extP_bound_of hd hM0 hM hφ⟩

/-! ## 4. The extension from `ℝ⁻ × S¹` -/

/-- **The extension from `ℝ⁻ × S¹`**: `E⁻ φ = φ + 1_{s > 0} (G_0 φ - φ)`. -/
def halfN_extNF (k : ℕ) (φ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  φ + (zaN_hs 0).indicator (zaN_G k 0 φ - φ)

/-- Its derivatives `∂_s^a ∂_t^b`, piecewise. -/
def halfN_extND (k : ℕ) (φ : ℝ × ℝ → ℝ) (a b : ℕ) : ℝ × ℝ → ℝ :=
  pD a b φ + (zaN_hs 0).indicator (pD a b (zaN_G k 0 φ - φ))

theorem halfN_hwd_extN (hφ : IsTest φ) {a b : ℕ} (hab : a + b ≤ k) :
    HasWeakDeriv a b (halfN_extNF k φ) (halfN_extND k φ a b) := by
  have hG0 := zaN_isTest_G (k := k) hφ 0
  have hD2 := zaN_isTest_sub hG0 hφ
  have h1 := hφ.smPer.hasWeakDeriv a b
  have h3 := zaN_hwd_hs hD2 0 b a fun i hi t => by
    rw [zaN_pD_sub hG0.smooth hφ.smooth, Pi.sub_apply,
      zaN_G_match hφ.smooth 0 (by omega : i < k) b t, sub_self]
  have ms0 := zaN_measurableSet_hs 0
  exact h1.add h3 (hφ.memLp 2) ((hD2.memLp 2).indicator ms0) ((hφ.pD a b).memLp 2)
    (((hD2.pD a b).memLp 2).indicator ms0)

lemma halfN_memLp_extNF (hφ : IsTest φ) : MemLp (halfN_extNF k φ) 2 cyl := by
  have hG0 := zaN_isTest_G (k := k) hφ 0
  exact (hφ.memLp 2).add (((zaN_isTest_sub hG0 hφ).memLp 2).indicator (zaN_measurableSet_hs 0))

lemma halfN_memLp_extND (hφ : IsTest φ) (a b : ℕ) : MemLp (halfN_extND k φ a b) 2 cyl := by
  have hG0 := zaN_isTest_G (k := k) hφ 0
  exact ((hφ.pD a b).memLp 2).add ((((zaN_isTest_sub hG0 hφ).pD a b).memLp 2).indicator
    (zaN_measurableSet_hs 0))

lemma halfN_memLp_wt_extND (hφ : IsTest φ) (d : ℝ) (a b : ℕ) :
    MemLp (fun x => wt d x * halfN_extND k φ a b x) 2 cyl := by
  have hG0 := zaN_isTest_G (k := k) hφ 0
  have e : (fun x => wt d x * halfN_extND k φ a b x) =
      (fun x => wt d x * pD a b φ x) +
        (zaN_hs 0).indicator (fun x => wt d x * pD a b (zaN_G k 0 φ - φ) x) := by
    funext x
    simp only [halfN_extND, Pi.add_apply, mul_add, indicator_mul_right]
  rw [e]
  exact (hφ.pD a b).memLp_wt d |>.add
    ((((zaN_isTest_sub hG0 hφ).pD a b).memLp_wt d).indicator (zaN_measurableSet_hs 0))

variable (k) in
/-- **`E⁻ φ` as an element of `H^{k,d}(ℝ × S¹)`.** -/
def halfN_extNH {d : ℝ} (hd : 0 ≤ d) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) : H k hd :=
  (⟨(halfN_memLp_extNF (k := k) hφ).toLp _, fun a b hab =>
    ⟨halfN_extND k φ a b, (halfN_hwd_extN hφ hab).congr_ae
      (halfN_memLp_extNF hφ).coeFn_toLp.symm (ae_eq_refl _), halfN_memLp_wt_extND hφ d a b⟩⟩ :
    Hsub k hd)

lemma halfN_dv_extNH {d : ℝ} (hd : 0 ≤ d) (hφ : IsTest φ) (p : CylinderSobolev.idx k) :
    dv (H.toSub (halfN_extNH k hd hφ)) p =ᵐ[cyl] halfN_extND k φ p.1.1 p.1.2 :=
  dv_unique _ p ((halfN_hwd_extN hφ (mem_idx.1 p.2)).congr_ae
    (halfN_memLp_extNF hφ).coeFn_toLp.symm (ae_eq_refl _)) (halfN_memLp_extND hφ _ _)

lemma halfN_extNF_eq {x : ℝ × ℝ} (h0 : x.1 ≤ 0) : halfN_extNF k φ x = φ x := by
  simp only [halfN_extNF, Pi.add_apply, zaN_hs_apply, Pi.sub_apply, if_neg (not_lt.2 h0)]
  ring

/-- `E⁻ φ = φ` on `ℝ⁻ × S¹`. -/
theorem halfN_van_extN {d : ℝ} (hd : 0 ≤ d) (hφ : IsTest φ) :
    Van (Set.Iio 0) (valCLM k hd (halfN_extNH k hd hφ - toH k hd hφ)) := by
  rw [map_sub]
  have h2 : (valCLM k hd (halfN_extNH k hd hφ) : ℝ × ℝ → ℝ) =ᵐ[cyl] halfN_extNF k φ :=
    (halfN_memLp_extNF hφ).coeFn_toLp
  have h3 : (valCLM k hd (toH k hd hφ) : ℝ × ℝ → ℝ) =ᵐ[cyl] φ := (hφ.memLp 2).coeFn_toLp
  filter_upwards [Lp.coeFn_sub (valCLM k hd (halfN_extNH k hd hφ)) (valCLM k hd (toH k hd hφ)),
    h2, h3] with x hx1 hx2 hx3 hx
  rw [hx1, Pi.sub_apply, hx2, hx3, halfN_extNF_eq (le_of_lt hx), sub_self]

/-- The pointwise splitting of `e^{d|s|} ∂^p E⁻ φ`. -/
lemma halfN_extN_split {d : ℝ} (hφ : IsTest φ) (a b : ℕ) (x : ℝ × ℝ) :
    |guE d x.1 * halfN_extND k φ a b x| ≤
      |(Set.Ioi 0).indicator (guE d) x.1 * pD a b (zaN_G k 0 φ) x| +
        |halfN_wN d x.1 * pD a b φ x| := by
  have hG0 := zaN_isTest_G (k := k) hφ 0
  have e : halfN_extND k φ a b x = pD a b φ x +
      (if 0 < x.1 then pD a b (zaN_G k 0 φ) x - pD a b φ x else 0) := by
    simp only [halfN_extND, Pi.add_apply, zaN_hs_apply, zaN_pD_sub hG0.smooth hφ.smooth,
      Pi.sub_apply]
  rw [e]
  rcases le_or_gt x.1 0 with h0 | h0
  · rw [if_neg (not_lt.2 h0), add_zero,
      show halfN_wN d x.1 = guE d x.1 from indicator_of_mem (show x.1 ∈ Set.Iic 0 from h0) _]
    have := abs_nonneg ((Set.Ioi 0).indicator (guE d) x.1 * pD a b (zaN_G k 0 φ) x)
    linarith
  · rw [if_pos h0, add_sub_cancel, indicator_of_mem (show x.1 ∈ Set.Ioi 0 from h0)]
    have := abs_nonneg (halfN_wN d x.1 * pD a b φ x)
    linarith

/-- **The weight near the reflection, `ℝ⁻` side**: for `0 < s ≤ ε`, `e^{d|s|} ≤ e^d`, and the
reflected points `-λ_l s ∈ [-1, 0]` carry the weight `halfN_wN d = e^{d|·|} ≥ 1`. -/
lemma halfN_condN {d : ℝ} (hd : 0 ≤ d) :
    ∀ s ∈ Set.Ioi (0 : ℝ), |s - 0| ≤ zaN_eps k →
      |guE d s| ≤ Real.exp d ∧ ∀ l : Fin k, 1 ≤ |halfN_wN d (0 - zaN_lam l * (s - 0))| := by
  intro s hs hx
  rw [sub_zero] at hx
  have hε := zaN_eps_le_one k
  refine ⟨by rw [abs_of_pos (guE_pos _ _)]; exact halfN_guE_le_exp hd (by linarith), fun l => ?_⟩
  have hl1 := zaN_one_le_lam l
  have hs' : 0 < s := hs
  have hmem : 0 - zaN_lam l * (s - 0) ∈ Set.Iic (0 : ℝ) := by
    simp only [Set.mem_Iic]; nlinarith
  rw [halfN_wN, indicator_of_mem hmem, abs_of_pos (guE_pos _ _)]
  exact halfN_one_le_guE hd _

/-- **The extension bound from `ℝ⁻ × S¹`**, with the explicit constant `C = N (M e^d k + 1)`. -/
theorem halfN_extN_bound_of {d : ℝ} (hd : 0 ≤ d) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ → ∀ (c : ℝ) (a b : ℕ), a + b ≤ k → ∀ x,
      |pD a b (zaN_G k c φ) x| ≤ M * ∑ l : Fin k, ∑ q : CylinderSobolev.idx k,
        |pD q.1.1 q.1.2 φ (zaN_L (zaN_lam l) ((1 + zaN_lam l) * c) x)|)
    (hφ : IsTest φ) :
    guSum (guE d) (halfN_extNH k hd hφ) ≤
      ENNReal.ofReal (Fintype.card (CylinderSobolev.idx k) * (M * Real.exp d * k + 1)) *
        guSum (halfN_wN d) (toH k hd hφ) :=
  halfN_guSum_ext_le hd _ fun p =>
    halfN_guDv_ext_le hd hM0 hM hφ (halfN_measurable_wN d) measurableSet_Ioi (halfN_condN hd) _ p
      (halfN_dv_extNH hd hφ p) (halfN_extN_split hφ _ _)

theorem halfN_extN_bound (k : ℕ) {d : ℝ} (hd : 0 ≤ d) : ∃ C, 0 ≤ C ∧
    ∀ {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ),
    guSum (guE d) (halfN_extNH k hd hφ) ≤ ENNReal.ofReal C * guSum (halfN_wN d) (toH k hd hφ) := by
  obtain ⟨M, hM0, hM⟩ := zaN_G_bound k
  exact ⟨_, by positivity, fun hφ => halfN_extN_bound_of hd hM0 hM hφ⟩

end GWMemoir.Neck
