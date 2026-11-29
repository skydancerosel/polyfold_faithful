import GWMemoir.ZaNormPiece

/-!
# The intrinsic norm on `Z_a`, part 2: the reflected functions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 and §4.3 (p. 107).

For a test function `φ` and `c ∈ ℝ` (`c = 0` or `c = R`),
`G_c φ (s, t) = χ(s - c) ∑_{j < k} c_j φ(c - λ_j (s - c), t)` with the Hestenes coefficients `c_j`,
`λ_j = j + 1`, and the cut-off `χ` of width `ε = 1/(k+1)` (`zaN_G`).  It is a test function
(`zaN_isTest_G`), it agrees with `φ` to order `k - 1` on `{c} × S¹` (`zaN_G_match`), it vanishes
for `|s - c| > ε`, and its derivatives of order `≤ k` are bounded pointwise by those of `φ` at the
reflected points, with a constant depending on `k` only (`zaN_G_bound`).  The reflected points
of `|s - c| ≤ ε` lie within distance `1` of `c`.  `zaN_eLpNorm_comp_L_le`: composing with
`(s, t) ↦ (A - λ s, t)`, `λ ≥ 1`, does not increase the `L²` norm.
-/

open Set Filter Topology MeasureTheory Finset
open scoped ENNReal NNReal ContDiff
open Polyfold Polyfold.CylinderSobolev

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. Change of variables -/

lemma zaN_mp_L {lam : ℝ} (hlam : 0 < lam) (A : ℝ) :
    MeasurePreserving (zaN_L lam A) cyl (ENNReal.ofReal lam⁻¹ • cyl) := by
  have h1 : MeasurePreserving (fun s : ℝ => A - lam * s) volume
      (ENNReal.ofReal lam⁻¹ • volume) := by
    refine ⟨by fun_prop, ?_⟩
    have e : (fun s : ℝ => A - lam * s) = (fun s => A - s) ∘ (fun s => lam * s) := rfl
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), Real.map_volume_mul_left hlam.ne',
      Measure.map_smul, (Measure.measurePreserving_sub_left volume A).map_eq,
      abs_of_pos (inv_pos.2 hlam)]
  have h2 := h1.prod (MeasurePreserving.id (volume.restrict (Ioc (0 : ℝ) 1)))
  rw [Measure.prod_smul_left] at h2
  exact h2

/-- Composing with `(s, t) ↦ (A - λ s, t)`, `λ ≥ 1`, does not increase the `L²` norm. -/
lemma zaN_eLpNorm_comp_L_le {F : ℝ × ℝ → ℝ} (hF : Measurable F) {lam : ℝ} (hlam : 1 ≤ lam)
    (A : ℝ) : eLpNorm (F ∘ zaN_L lam A) 2 cyl ≤ eLpNorm F 2 cyl := by
  rw [eLpNorm_comp_measurePreserving hF.aestronglyMeasurable (zaN_mp_L (by linarith) A),
    eLpNorm_smul_measure_of_ne_top (by norm_num), smul_eq_mul]
  refine mul_le_of_le_one_left bot_le ?_
  exact ENNReal.rpow_le_one (ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hlam)) (by norm_num)

/-- An `L²` bound from a pointwise bound by reflected functions. -/
lemma zaN_eLpNorm_le_sum {k : ℕ} {ι : Type*} [Fintype ι] (F : ι → ℝ × ℝ → ℝ)
    (hF : ∀ q, Measurable (F q)) (A : Fin k → ℝ) {M : ℝ} (hM : 0 ≤ M) {T : ℝ × ℝ → ℝ}
    (hT : ∀ x, |T x| ≤ M * ∑ l : Fin k, ∑ q, |F q (zaN_L (zaN_lam l) (A l) x)|) :
    eLpNorm T 2 cyl ≤ ENNReal.ofReal M * ∑ _l : Fin k, ∑ q, eLpNorm (F q) 2 cyl := by
  have hG : ∀ (l : Fin k) q, AEStronglyMeasurable
      (fun x => |F q (zaN_L (zaN_lam l) (A l) x)|) cyl := fun _ q =>
    (continuous_abs.measurable.comp
      ((hF q).comp (zaN_contDiff_L _ _).continuous.measurable)).aestronglyMeasurable
  calc eLpNorm T 2 cyl
      ≤ eLpNorm (M • ∑ l : Fin k, ∑ q, fun x => |F q (zaN_L (zaN_lam l) (A l) x)|) 2 cyl := by
        refine eLpNorm_mono fun x => ?_
        simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Real.norm_eq_abs]
        exact (hT x).trans (le_abs_self _)
    _ = ENNReal.ofReal M *
          eLpNorm (∑ l : Fin k, ∑ q, fun x => |F q (zaN_L (zaN_lam l) (A l) x)|) 2 cyl := by
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hM]
    _ ≤ _ := by
        gcongr
        refine (eLpNorm_sum_le (fun l _ => ?_) (by norm_num)).trans
          (Finset.sum_le_sum fun l _ => ?_)
        · exact Finset.aestronglyMeasurable_sum _ fun q _ => hG l q
        · refine (eLpNorm_sum_le (fun q _ => hG l q) (by norm_num)).trans
            (Finset.sum_le_sum fun q _ => ?_)
          have e : (fun x => |F q (zaN_L (zaN_lam l) (A l) x)|) =
              fun x => ‖(F q ∘ zaN_L (zaN_lam l) (A l)) x‖ := rfl
          rw [e, eLpNorm_norm]
          exact zaN_eLpNorm_comp_L_le (hF q) (zaN_one_le_lam l) (A l)

/-! ## 2. The reflected functions -/

variable (k : ℕ)

/-- `∑_j c_j φ(c - λ_j (s - c), t)`. -/
def zaN_H (c : ℝ) (φ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑ j : Fin k, zaN_coef k j * (φ ∘ zaN_L (zaN_lam j) ((1 + zaN_lam j) * c)) x

/-- **The reflection across `s = c`**: `G_c φ (s, t) = χ(s - c) ∑_j c_j φ(c - λ_j (s - c), t)`. -/
def zaN_G (c : ℝ) (φ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := zaN_cut k (x.1 - c) * zaN_H k c φ x

variable {k}

lemma zaN_L_fst (lam c : ℝ) (x : ℝ × ℝ) :
    (zaN_L lam ((1 + lam) * c) x).1 = c - lam * (x.1 - c) := by
  simp only [zaN_L]; ring

lemma zaN_contDiff_H {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (c : ℝ) :
    ContDiff ℝ ∞ (zaN_H k c φ) :=
  ContDiff.sum fun _ _ => contDiff_const.mul (hφ.comp (zaN_contDiff_L _ _))

lemma zaN_contDiff_cutc (c : ℝ) : ContDiff ℝ ∞ (fun x : ℝ × ℝ => zaN_cut k (x.1 - c)) :=
  (zaN_contDiff_cut k).comp (contDiff_fst.sub contDiff_const)

lemma zaN_isTest_G {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (c : ℝ) : IsTest (zaN_G k c φ) where
  smooth := (zaN_contDiff_cutc c).mul (zaN_contDiff_H hφ.smooth c)
  periodic s t := by simp only [zaN_G, zaN_H, Function.comp_apply, zaN_L, hφ.periodic]
  bddSupp := ⟨|c| + 1, fun s t hs => by
    rw [zaN_G, zaN_cut_zero k, zero_mul]
    have := zaN_eps_le_one k
    have h1 : |s| - |c| ≤ |s - c| := abs_sub_abs_le_abs_sub s c
    linarith⟩

lemma zaN_pD_H {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (a b : ℕ) :
    pD a b (zaN_H k c φ) = fun x => ∑ j : Fin k, zaN_coef k j *
      ((-zaN_lam j) ^ a * pD a b φ (zaN_L (zaN_lam j) ((1 + zaN_lam j) * c) x)) := by
  unfold zaN_H
  rw [zaN_pD_lin (fun j => hφ.comp (zaN_contDiff_L _ _))]
  funext x
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zaN_pD_comp_L hφ]

/-- **Matching on `{c} × S¹`**: `∂_s^i ∂_t^b G_c φ = ∂_s^i ∂_t^b φ` there, for `i < k`. -/
lemma zaN_G_match {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (c : ℝ) {i : ℕ} (hi : i < k)
    (b : ℕ) (t : ℝ) : pD i b (zaN_G k c φ) (c, t) = pD i b φ (c, t) := by
  set U : Set (ℝ × ℝ) := {x | |x.1 - c| < zaN_eps k / 2}
  have hU : IsOpen U :=
    isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
  have heq : EqOn (zaN_G k c φ) (zaN_H k c φ) U := fun x hx => by
    simp only [zaN_G]; rw [zaN_cut_one k (le_of_lt hx), one_mul]
  have hcU : ((c, t) : ℝ × ℝ) ∈ U := by
    change |c - c| < _
    rw [sub_self, abs_zero]; exact half_pos (zaN_eps_pos k)
  rw [zaN_pD_eqOn hU heq i b hcU, zaN_pD_H hφ]
  have hL : ∀ j : Fin k, zaN_L (zaN_lam j) ((1 + zaN_lam j) * c) (c, t) = (c, t) := fun j => by
    simp only [zaN_L]; congr 1; ring
  simp only [hL]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, zaN_coef_spec k hi, one_mul]

/-- `G_c φ` vanishes, with its derivatives, for `|s - c| > ε`. -/
lemma zaN_pD_G_zero (φ : ℝ × ℝ → ℝ) (c : ℝ) (a b : ℕ) {x : ℝ × ℝ}
    (hx : zaN_eps k < |x.1 - c|) : pD a b (zaN_G k c φ) x = 0 := by
  set U : Set (ℝ × ℝ) := {x | zaN_eps k < |x.1 - c|}
  have hU : IsOpen U :=
    isOpen_lt continuous_const (continuous_abs.comp (continuous_fst.sub continuous_const))
  have heq : EqOn (zaN_G k c φ) 0 U := fun y hy => by
    simp only [zaN_G, Pi.zero_apply]; rw [zaN_cut_zero k (le_of_lt hy), zero_mul]
  rw [zaN_pD_eqOn hU heq a b hx, SobAlg.pD_zero_fun]; rfl

lemma zaN_pD_cutc (c : ℝ) (i j : ℕ) : pD i j (fun x : ℝ × ℝ => zaN_cut k (x.1 - c)) =
    fun x => if j = 0 then iteratedDeriv i (zaN_cut k) (x.1 - c) else 0 := by
  have h := zaN_pD_fst (g := fun s => zaN_cut k (s - c))
    ((zaN_contDiff_cut k).comp (contDiff_id.sub contDiff_const)) i j
  simp only [iteratedDeriv_comp_sub_const] at h
  exact h

lemma zaN_abs_dsum_le {a b : ℕ} (X : ℕ → ℕ → ℝ) {Y : ℝ}
    (h : ∀ i ≤ a, ∀ j ≤ b, |X i j| ≤ Y) :
    |∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1), X i j| ≤ ((a : ℝ) + 1) * ((b + 1) * Y) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ range (a + 1), |∑ j ∈ range (b + 1), X i j|
      ≤ ∑ i ∈ range (a + 1), ((b : ℝ) + 1) * Y := Finset.sum_le_sum fun i hi => by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j ∈ range (b + 1), |X i j| ≤ ∑ j ∈ range (b + 1), Y :=
              Finset.sum_le_sum fun j hj => h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) j
                (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
          _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- **The pointwise bound** on the derivatives of `G_c φ`, with a constant depending on `k`
only. -/
lemma zaN_G_bound (k : ℕ) : ∃ M, 0 ≤ M ∧ ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ →
    ∀ (c : ℝ) (a b : ℕ), a + b ≤ k → ∀ x, |pD a b (zaN_G k c φ) x| ≤ M *
      ∑ l : Fin k, ∑ q : CylinderSobolev.idx k,
        |pD q.1.1 q.1.2 φ (zaN_L (zaN_lam l) ((1 + zaN_lam l) * c) x)| := by
  obtain ⟨K, hK0, hK⟩ := zaN_cut_bdd k
  set B := (∑ l : Fin k, |zaN_coef k l|) * ((k : ℝ) + 1) ^ k
  have hB0 : 0 ≤ B := by positivity
  refine ⟨((k : ℝ) + 1) * (((k : ℝ) + 1) * (4 ^ k * (K * B))), by positivity,
    fun φ hφ c a b hab x => ?_⟩
  set S := ∑ l : Fin k, ∑ q : CylinderSobolev.idx k,
    |pD q.1.1 q.1.2 φ (zaN_L (zaN_lam l) ((1 + zaN_lam l) * c) x)|
  have hS0 : 0 ≤ S := by positivity
  have hH : ∀ a' b', a' + b' ≤ k → |pD a' b' (zaN_H k c φ) x| ≤ B * S := by
    intro a' b' hab'
    rw [zaN_pD_H hφ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have hl1 := zaN_one_le_lam l
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < zaN_lam l),
      ← mul_assoc]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) hB0
    · refine mul_le_mul (Finset.single_le_sum (f := fun l => |zaN_coef k l|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ l)) ?_ (by positivity) (by positivity)
      have hlk : zaN_lam l ≤ (k : ℝ) + 1 := by
        unfold zaN_lam
        have : ((l : ℕ) : ℝ) ≤ k := by exact_mod_cast l.2.le
        linarith
      calc zaN_lam l ^ a' ≤ zaN_lam l ^ k := pow_le_pow_right₀ hl1 (by omega)
        _ ≤ ((k : ℝ) + 1) ^ k := pow_le_pow_left₀ (by linarith) hlk k
    · exact Finset.single_le_sum (f := fun q : CylinderSobolev.idx k =>
        |pD q.1.1 q.1.2 φ (zaN_L (zaN_lam l) ((1 + zaN_lam l) * c) x)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ ⟨(a', b'), mem_idx.2 hab'⟩)
  have e : zaN_G k c φ =
      fun x => (fun y : ℝ × ℝ => zaN_cut k (y.1 - c)) x * zaN_H k c φ x := rfl
  rw [e, SobAlg.pD_mul (zaN_contDiff_cutc c) (zaN_contDiff_H hφ c)]
  simp only [zaN_pD_cutc]
  refine (zaN_abs_dsum_le _ (Y := 4 ^ k * (K * (B * S))) fun i hi j hj => ?_).trans ?_
  · have hc1 : ((a.choose i : ℕ) : ℝ) * (b.choose j : ℕ) ≤ 4 ^ k := by
      have h1 : ((a.choose i : ℕ) : ℝ) ≤ 2 ^ k := by
        have := (Nat.choose_le_two_pow a i).trans
          (Nat.pow_le_pow_right (n := 2) (by norm_num) (show a ≤ k by omega))
        exact_mod_cast this
      have h2 : ((b.choose j : ℕ) : ℝ) ≤ 2 ^ k := by
        have := (Nat.choose_le_two_pow b j).trans
          (Nat.pow_le_pow_right (n := 2) (by norm_num) (show b ≤ k by omega))
        exact_mod_cast this
      calc ((a.choose i : ℕ) : ℝ) * (b.choose j : ℕ) ≤ 2 ^ k * 2 ^ k :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 4 ^ k := by rw [← mul_pow]; norm_num
    have hp : |if j = 0 then iteratedDeriv i (zaN_cut k) (x.1 - c) else 0| ≤ K := by
      split_ifs
      · exact hK i (by omega) _
      · simpa using hK0
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (a.choose i : ℝ) * (b.choose j : ℝ)),
      abs_mul]
    exact mul_le_mul hc1 (mul_le_mul hp (hH _ _ (by omega)) (abs_nonneg _) hK0)
      (by positivity) (by positivity)
  · have ha : (a : ℝ) + 1 ≤ k + 1 := by
      have : (a : ℝ) ≤ k := by exact_mod_cast (by omega : a ≤ k)
      linarith
    have hb : (b : ℝ) + 1 ≤ k + 1 := by
      have : (b : ℝ) ≤ k := by exact_mod_cast (by omega : b ≤ k)
      linarith
    have hY : 0 ≤ 4 ^ k * (K * (B * S)) := by positivity
    calc ((a : ℝ) + 1) * ((b + 1) * (4 ^ k * (K * (B * S))))
        ≤ ((k : ℝ) + 1) * ((k + 1) * (4 ^ k * (K * (B * S)))) :=
          mul_le_mul ha (mul_le_mul hb le_rfl hY (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring

end GWMemoir.Neck
