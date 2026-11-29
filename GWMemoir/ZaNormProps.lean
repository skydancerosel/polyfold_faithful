import GWMemoir.ZaNormExt

/-!
# The intrinsic norm on `Z_a` and Propositions 4.13, 4.14 with it

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3, pp. 107–108.

The space `H^{ℓ+m}(Z_a)`, `Z_a = [0, R] × S¹`, is the quotient of `H^{ℓ+m,δ_m}(ℝ × S¹)` by the
maps vanishing on `(0, R) × S¹` (`GWMemoir.Scales`).  The norm of (4.7) on it, with weight
`-δ_m` and the factor `e^{δ_m R}` of p. 108, is intrinsic:

  `|q|²_{Z_a} = e^{δ_m R} ∑_{|α| ≤ ℓ+m} ∫_{[0,R] × S¹} |D^α q|² e^{-2δ_m |s - R/2|} ds dt`
  `          = ∑_{|α| ≤ ℓ+m} ‖1_{[0,R]} guZ ∂^α q‖²`   (`zaN_intrSq`, `zaN_intrSq_eq_47`).

It is computed on any representative: the weak derivatives of a representative on
`(0, R) × S¹` depend only on its class (`zaN_van_dv`, `zaN_intrSq_eq`).
`GWMemoir.GluingUniformEst` uses instead the infimum over the representatives of the weighted norm
on all of `ℝ × S¹` (`guZSq`).

* `zaN_intrSq_le_guZSq`: the intrinsic norm is at most the infimum norm (restriction).
* `zaN_guZSq_le_intrSq`: **the uniform extension bound**: for every `ℓ, m` there is `C`,
  independent of `R ≥ 2`, with `guZSq ≤ C · zaN_intrSq`.  It comes from the extension of test
  functions by higher-order reflection across `s = 0` and `s = R` (`GWMemoir.ZaNormExt`) and the
  density of the test functions.
* `memoir_proposition_4_13_intrinsic`, `memoir_proposition_4_14_intrinsic`: Propositions 4.13
  and 4.14 with the intrinsic norm on `Z_a`, `C_m` independent of the gluing parameter.

The norm on the half-cylinder spaces (`ξ ∈ F`, `(η⁺, η⁻) ∈ E`) stays the quotient norm of
`GWMemoir.Scales`.
-/

open Set Filter Topology MeasureTheory Finset
open scoped ENNReal NNReal ContDiff
open Polyfold Polyfold.CylinderSobolev

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. The weak derivatives on `(0, R) × S¹` depend only on the class -/

lemma zaN_mulL {b c : ℝ≥0∞} (h : b ≤ c) (a : ℝ≥0∞) : a * b ≤ a * c := by gcongr
lemma zaN_mulR {b c : ℝ≥0∞} (h : b ≤ c) (a : ℝ≥0∞) : b * a ≤ c * a := by gcongr

section Local

variable {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- Localized: `w = 0` on `(α, β) × S¹` gives `∂^p w = 0` on `[α', β'] × S¹`. -/
lemma zaN_van_dv_loc {α α' β' β : ℝ} (h1 : α < α') (h2 : α' ≤ β') (h3 : β' < β)
    {w : H k hd} (hw : Van (Ioo α β) (valCLM k hd w)) (p : CylinderSobolev.idx k) :
    ∀ᵐ x ∂cyl, x.1 ∈ Icc α' β' → dv (H.toSub w) p x = 0 := by
  set α₀ := (α + α') / 2
  set β₀ := (β' + β) / 2
  obtain ⟨χ, hχ, hχ0, hχ1, hχb⟩ := exists_cutoff (a := α₀) (c := α') (d := β') (b := β₀)
    (by simp only [α₀]; linarith) h2 (by simp only [β₀]; linarith)
  obtain ⟨Rχ, hRχ⟩ := cutoff_bddSupp hχ0
  have hχab : ∀ s, |χ s| ≤ 1 := fun s => abs_le.2 ⟨by linarith [(hχb s).1], (hχb s).2⟩
  set g := dv (H.toSub w) p
  have hg := (dv_spec (H.toSub w) p).1
  have hgL := dv_memLp (H.toSub w) p
  have hw' : ∀ᵐ x ∂cyl, x.1 ∈ Ioo α β → (H.toSub w : Lp ℝ 2 cyl) x = 0 := hw
  set U : Set (ℝ × ℝ) := {y | y.1 < α₀} ∪ {y | β₀ < y.1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_fst continuous_const).union (isOpen_lt continuous_const continuous_fst)
  have key : ∀ φ, IsTest φ → ∫ x, (χ x.1 * g x) * φ x ∂cyl = 0 := by
    intro φ hφ
    have hψ : IsTest (fun x => χ x.1 * φ x) :=
      isTest_mul_smPer hχ (R := Rχ + 1) (fun s hs => hRχ s (by linarith)) hφ.smPer
    have heq : EqOn (fun x => χ x.1 * φ x) 0 U := fun y hy => by
      simp only [Pi.zero_apply]
      rcases hy with hy | hy
      · rw [hχ0 y.1 (Or.inl (le_of_lt hy)), zero_mul]
      · rw [hχ0 y.1 (Or.inr (le_of_lt hy)), zero_mul]
    have hz : ∫ x, (H.toSub w : Lp ℝ 2 cyl) x * pD p.1.1 p.1.2 (fun x => χ x.1 * φ x) x ∂cyl
        = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hw'] with x hx
      by_cases hxI : x.1 ∈ Ioo α β
      · rw [hx hxI, zero_mul]; rfl
      · have hxU : x ∈ U := by
          simp only [Set.mem_Ioo, not_and_or, not_lt] at hxI
          rcases hxI with h | h
          · left; change x.1 < α₀; simp only [α₀]; linarith
          · right; change β₀ < x.1; simp only [β₀]; linarith
        rw [zaN_pD_eqOn hU heq p.1.1 p.1.2 hxU, SobAlg.pD_zero_fun]
        simp
    have h := hg _ hψ
    rw [hz] at h
    have h' : ∫ x, g x * (χ x.1 * φ x) ∂cyl = 0 := by
      rcases mul_eq_zero.1 h.symm with h0 | h0
      · exact absurd h0 (pow_ne_zero _ (by norm_num))
      · exact h0
    rw [← h']
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only; ring
  have hzero := ae_eq_zero_of_forall_test (memLp_cutoff_mul hχ.continuous hχab hgL) key
  filter_upwards [hzero] with x hx hxI
  have h1 : χ x.1 * g x = 0 := hx
  rwa [(hχ1 x.1 hxI).1, one_mul] at h1

/-- **Locality of the weak derivatives**: `w = 0` on `(0, R) × S¹` gives `∂^p w = 0` there. -/
theorem zaN_van_dv {R : ℝ} {w : H k hd} (hw : Van (Ioo 0 R) (valCLM k hd w))
    (p : CylinderSobolev.idx k) : ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 R → dv (H.toSub w) p x = 0 := by
  rcases le_or_gt R 0 with hR | hR
  · exact ae_of_all _ fun x hx => absurd (hx.1.trans hx.2) (not_lt.2 hR)
  have hl : ∀ n : ℕ, ∀ᵐ x ∂cyl, x.1 ∈ Icc (2 * (R / (n + 4))) (R - 2 * (R / (n + 4))) →
      dv (H.toSub w) p x = 0 := fun n => by
    have he : 0 < R / (n + 4) := by positivity
    have h4 : 4 * (R / (n + 4)) ≤ R := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have := Nat.cast_nonneg (α := ℝ) n
      nlinarith
    exact zaN_van_dv_loc (α := 0) (β := R) (by linarith) (by linarith) (by linarith) hw p
  have hall := ae_all_iff.2 hl
  filter_upwards [hall] with x hx hxI
  have hm : 0 < min x.1 (R - x.1) := lt_min hxI.1 (by linarith [hxI.2])
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * R / min x.1 (R - x.1))
  have key : 2 * (R / (n + 4)) ≤ min x.1 (R - x.1) := by
    rw [div_lt_iff₀ hm] at hn
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  exact hx n ⟨by linarith [min_le_left x.1 (R - x.1)], by linarith [min_le_right x.1 (R - x.1)]⟩

lemma zaN_ae_ne (c : ℝ) : ∀ᵐ x ∂cyl, x.1 ≠ c := by
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_)
    (show cyl (Icc c c ×ˢ (univ : Set ℝ)) = 0 by rw [cyl_slab, sub_self, ENNReal.ofReal_zero])
  have hx' : x.1 = c := not_not.1 hx
  exact ⟨⟨hx'.ge, hx'.le⟩, mem_univ _⟩

/-- The intrinsic weighted derivatives of two representatives of one class agree. -/
lemma zaN_guDv_wZ_congr {R : ℝ} {u u' : H k hd} (h : Van (Ioo 0 R) (valCLM k hd (u - u')))
    (p : CylinderSobolev.idx k) : guDv (zaN_wZ d R) u p = guDv (zaN_wZ d R) u' p := by
  unfold guDv
  refine eLpNorm_congr_ae ?_
  have h1 := zaN_van_dv h p
  have h2 := dv_lin 1 (-1) u u' p
  rw [show (1 : ℝ) • u + (-1 : ℝ) • u' = u - u' by rw [one_smul, neg_one_smul, sub_eq_add_neg]]
    at h2
  filter_upwards [h1, h2, zaN_ae_ne 0, zaN_ae_ne R] with x hx1 hx2 hx3 hx4
  by_cases hI : x.1 ∈ Icc 0 R
  · have hIoo : x.1 ∈ Ioo 0 R := ⟨lt_of_le_of_ne hI.1 (Ne.symm hx3), lt_of_le_of_ne hI.2 hx4⟩
    have e := hx1 hIoo
    rw [hx2] at e
    have : dv (H.toSub u) p x = dv (H.toSub u') p x := by linarith
    rw [this]
  · simp only [zaN_wZ, indicator_of_notMem hI, zero_mul]

lemma zaN_guSq_wZ_congr {R : ℝ} {u u' : H k hd} (h : Van (Ioo 0 R) (valCLM k hd (u - u'))) :
    guSq (zaN_wZ d R) u = guSq (zaN_wZ d R) u' := by
  unfold guSq; simp only [zaN_guDv_wZ_congr h]

lemma zaN_guSum_wZ_congr {R : ℝ} {u u' : H k hd} (h : Van (Ioo 0 R) (valCLM k hd (u - u'))) :
    guSum (zaN_wZ d R) u = guSum (zaN_wZ d R) u' := by
  unfold guSum; simp only [zaN_guDv_wZ_congr h]

/-- On a representative, `‖1_{[0,R]} guZ ∂^p u‖ = e^{dR/2} ‖1_{[0,R]} e^{-d|s-R/2|} ∂^p u‖`. -/
lemma zaN_guDv_wZ_eq (R : ℝ) (u : H k hd) (p : CylinderSobolev.idx k) :
    guDv (zaN_wZ d R) u p = ENNReal.ofReal (Real.exp (d * R / 2)) *
      eLpNorm (fun x : ℝ × ℝ => (Icc 0 R).indicator (fun s => Real.exp (-d * |s - R / 2|)) x.1 *
        dv (H.toSub u) p x) 2 cyl := by
  unfold guDv
  rw [← Real.enorm_eq_ofReal (Real.exp_pos _).le, ← eLpNorm_const_smul]
  congr 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, zaN_wZ]
  by_cases hx : x.1 ∈ Icc 0 R
  · rw [indicator_of_mem hx, indicator_of_mem hx, guZ_eq_of_mem hx, mul_assoc]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]; simp

/-- On a representative, `∑_p ‖1_{[0,R]} guZ ∂^p u‖² = e^{dR} ‖u‖²_{k,-d}` of (4.7) on
`[0, R] × S¹`. -/
lemma zaN_guSq_wZ_eq_47 (R : ℝ) (u : H k hd) :
    guSq (zaN_wZ d R) u = ENNReal.ofReal (Real.exp (d * R)) * memoirNormSq47 R (-d) u := by
  rw [memoirNormSq47, guSq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h2 : ENNReal.ofReal (Real.exp (d * R)) = ENNReal.ofReal (Real.exp (d * R / 2)) ^ 2 := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [zaN_guDv_wZ_eq, h2, mul_pow]

lemma zaN_guSum_wZ_le (R : ℝ) (u : H k hd) : guSum (zaN_wZ d R) u ≤ guSum (guE d) u := by
  have hb : ∀ s, |zaN_wZ d R s| ≤ 1 * |guE d s| := fun s => by
    rw [one_mul]
    refine (zaN_wZ_le_guZ d R s).trans ?_
    rw [abs_of_pos (guZ_pos _ _ _), abs_of_pos (guE_pos _ _)]
    exact (w1 hd).trans_eq (by simp)
  have h := guSum_le_mul zero_le_one hb u
  rwa [ENNReal.ofReal_one, one_mul] at h

lemma zaN_guSum_guZ_le (R : ℝ) (u : H k hd) : guSum (guZ d R) u ≤ guSum (guE d) u := by
  have hb : ∀ s, |guZ d R s| ≤ 1 * |guE d s| := fun s => by
    rw [one_mul, abs_of_pos (guZ_pos _ _ _), abs_of_pos (guE_pos _ _)]
    exact (w1 hd).trans_eq (by simp)
  have h := guSum_le_mul zero_le_one hb u
  rwa [ENNReal.ofReal_one, one_mul] at h

lemma zaN_guSq_wZ_le (R : ℝ) (u : H k hd) : guSq (zaN_wZ d R) u ≤ guSq (guZ d R) u := by
  unfold guSq
  refine Finset.sum_le_sum fun p _ => pow_le_pow_left₀ bot_le ?_ 2
  have hb : ∀ s, |zaN_wZ d R s| ≤ 1 * |guZ d R s| := fun s => by
    rw [one_mul]; exact zaN_wZ_le_guZ d R s
  have h := guDv_le_mul zero_le_one hb u p
  rwa [ENNReal.ofReal_one, one_mul] at h

end Local

/-! ## 2. Extension of an arbitrary representative -/

/-- **Uniform extension, on representatives**: for `u ∈ H^{k,d}(ℝ × S¹)` and `ε > 0` there is
`u'` equal to `u` on `(0, R) × S¹` with
`∑_p ‖guZ ∂^p u'‖ ≤ C ∑_p ‖1_{[0,R]} guZ ∂^p u‖ + ε`, `C` independent of `R ≥ 2`. -/
theorem zaN_ext_rep (k : ℕ) {d : ℝ} (hd : 0 ≤ d) : ∃ C, 0 ≤ C ∧ ∀ R, 2 ≤ R →
    ∀ (u : H k hd) (ε : ℝ), 0 < ε → ∃ u' : H k hd, Van (Ioo 0 R) (valCLM k hd (u' - u)) ∧
      guSum (guZ d R) u' ≤ ENNReal.ofReal C * guSum (zaN_wZ d R) u + ENNReal.ofReal ε := by
  obtain ⟨C, hC0, hC⟩ := zaN_ext_bound k hd
  set N := Fintype.card (CylinderSobolev.idx k)
  refine ⟨C, hC0, fun R hR u ε hε => ?_⟩
  set ε' := ε / ((C + 1) * N + 1)
  have hε' : 0 < ε' := by positivity
  obtain ⟨_, hball, φ, hφ, rfl⟩ := Metric.dense_iff.1 (dense_test k hd) u ε' hε'
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hball
  set w := zaN_extH k hd R hφ
  refine ⟨w + (u - toH k hd hφ), ?_, ?_⟩
  · rw [show w + (u - toH k hd hφ) - u = w - toH k hd hφ by abel]
    exact zaN_van_ext hd hφ
  have hn1 : guSum (guE d) (u - toH k hd hφ) ≤ (N : ℝ≥0∞) * ENNReal.ofReal ε' :=
    (guSum_guE_le _).trans (zaN_mulL (ENNReal.ofReal_le_ofReal hball.le) _)
  have hn2 : guSum (guE d) (toH k hd hφ - u) ≤ (N : ℝ≥0∞) * ENNReal.ofReal ε' := by
    rw [← neg_sub, show -(u - toH k hd hφ) = (-1 : ℝ) • (u - toH k hd hφ) by simp]
    refine (guSum_guE_le _).trans (zaN_mulL (ENNReal.ofReal_le_ofReal ?_) _)
    rw [norm_smul]; simpa using hball.le
  have h1 : guSum (zaN_wZ d R) (toH k hd hφ) ≤
      guSum (zaN_wZ d R) u + (N : ℝ≥0∞) * ENNReal.ofReal ε' := by
    calc guSum (zaN_wZ d R) (toH k hd hφ)
        = guSum (zaN_wZ d R) (u + (toH k hd hφ - u)) := by rw [add_sub_cancel]
      _ ≤ guSum (zaN_wZ d R) u + guSum (zaN_wZ d R) (toH k hd hφ - u) :=
          guSum_add (zaN_measurable_wZ d R) _ _
      _ ≤ _ := add_le_add le_rfl ((zaN_guSum_wZ_le R _).trans hn2)
  calc guSum (guZ d R) (w + (u - toH k hd hφ))
      ≤ guSum (guZ d R) w + guSum (guZ d R) (u - toH k hd hφ) :=
        guSum_add (measurable_guZ d R) _ _
    _ ≤ ENNReal.ofReal C * (guSum (zaN_wZ d R) u + (N : ℝ≥0∞) * ENNReal.ofReal ε') +
          (N : ℝ≥0∞) * ENNReal.ofReal ε' :=
        add_le_add ((hC R hR hφ).trans (zaN_mulL h1 _))
          ((zaN_guSum_guZ_le R _).trans hn1)
    _ = ENNReal.ofReal C * guSum (zaN_wZ d R) u + ENNReal.ofReal ((C + 1) * N * ε') := by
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

/-! ## 3. The intrinsic norm on `H^{ℓ+m}(Z_a)` -/

section Intrinsic

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The intrinsic squared norm on `H^{ℓ+m}(Z_a)`** (Memoir p. 107, (4.7) with weight `-δ_m`,
times `e^{δ_m R}` as on p. 108): `∑_{|α| ≤ ℓ+m} ‖1_{[0,R]} guZ ∂^α q‖²_{L²}` on a representative
`q`.  It is the same on every representative (`zaN_intrSq_eq`); the infimum only makes the
definition independent of a choice. -/
def zaN_intrSq (R : ℝ) (m : ℕ) (v : (scFinOff ℓ δ h0 hmono R) m) : ℝ≥0∞ :=
  ⨅ u : {u : H (ℓ + m) (δ_nonneg δ h0 hmono m) // qZo ℓ δ h0 hmono (R := R) m u = v},
    guSq (zaN_wZ (δ m) R) u.1

variable {ℓ δ h0 hmono}

lemma zaN_van_of_qZo {R : ℝ} {m : ℕ} {u u' : H (ℓ + m) (δ_nonneg δ h0 hmono m)}
    (h : qZo ℓ δ h0 hmono (R := R) m u = qZo ℓ δ h0 hmono (R := R) m u') :
    Van (Ioo 0 R) (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) (u - u')) :=
  memLo.1 ((Submodule.Quotient.eq _).1 h)

lemma zaN_qZo_of_van {R : ℝ} {m : ℕ} {u u' : H (ℓ + m) (δ_nonneg δ h0 hmono m)}
    (h : Van (Ioo 0 R) (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) (u - u'))) :
    qZo ℓ δ h0 hmono (R := R) m u = qZo ℓ δ h0 hmono (R := R) m u' :=
  (Submodule.Quotient.eq _).2 (memLo.2 h)

/-- The intrinsic norm is computed on any representative. -/
theorem zaN_intrSq_eq {R : ℝ} {m : ℕ} {v : (scFinOff ℓ δ h0 hmono R) m}
    (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) (hu : qZo ℓ δ h0 hmono (R := R) m u = v) :
    zaN_intrSq ℓ δ h0 hmono R m v = guSq (zaN_wZ (δ m) R) u := by
  refine le_antisymm (iInf_le_of_le ⟨u, hu⟩ le_rfl) (le_iInf fun u' => ?_)
  exact (zaN_guSq_wZ_congr (zaN_van_of_qZo (hu.trans u'.2.symm))).le

/-- The intrinsic norm is `e^{δ_m R}` times the norm (4.7) with weight `-δ_m` on `[0, R] × S¹`,
on any representative. -/
theorem zaN_intrSq_eq_47 {R : ℝ} {m : ℕ} {v : (scFinOff ℓ δ h0 hmono R) m}
    (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) (hu : qZo ℓ δ h0 hmono (R := R) m u = v) :
    zaN_intrSq ℓ δ h0 hmono R m v =
      ENNReal.ofReal (Real.exp (δ m * R)) * memoirNormSq47 R (-δ m) u := by
  rw [zaN_intrSq_eq u hu, zaN_guSq_wZ_eq_47]

/-- **Restriction**: the intrinsic norm is at most the infimum norm `guZSq`. -/
theorem zaN_intrSq_le_guZSq (R : ℝ) (m : ℕ) (v : (scFinOff ℓ δ h0 hmono R) m) :
    zaN_intrSq ℓ δ h0 hmono R m v ≤ guZSq ℓ δ h0 hmono R m v :=
  le_iInf fun u => (iInf_le_of_le u le_rfl).trans (zaN_guSq_wZ_le R u.1)

/-- **The uniform extension bound**: for every `ℓ, m` there is `C > 0`, independent of
`R ≥ 2`, with `guZSq ≤ C · zaN_intrSq` on `H^{ℓ+m}(Z_a)`. -/
theorem zaN_guZSq_le_intrSq (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (m : ℕ) :
    ∃ C, 0 < C ∧ ∀ R, 2 ≤ R → ∀ v : (scFinOff ℓ δ h0 hmono R) m,
      guZSq ℓ δ h0 hmono R m v ≤ ENNReal.ofReal C * zaN_intrSq ℓ δ h0 hmono R m v := by
  have hd := δ_nonneg δ h0 hmono m
  obtain ⟨C, hC0, hC⟩ := zaN_ext_rep (ℓ + m) hd
  set N := Fintype.card (CylinderSobolev.idx (ℓ + m))
  refine ⟨C ^ 2 * N + 1, by positivity, fun R hR v => ?_⟩
  obtain ⟨u, hu⟩ := Submodule.mkQ_surjective _ v
  change qZo ℓ δ h0 hmono (R := R) m u = v at hu
  set A := ENNReal.ofReal C * guSum (zaN_wZ (δ m) R) u
  have hbound : ∀ ε : ℝ, 0 < ε → guZSq ℓ δ h0 hmono R m v ≤ (A + ENNReal.ofReal ε) ^ 2 := by
    intro ε hε
    obtain ⟨u', hvan, hle⟩ := hC R hR u ε hε
    have hu' : qZo ℓ δ h0 hmono (R := R) m u' = v := (zaN_qZo_of_van hvan).trans hu
    exact (guZSq_le u' hu').trans ((guSq_le_guSum_sq _ _).trans (pow_le_pow_left' hle 2))
  have hT : Tendsto (fun ε : ℝ => (A + ENNReal.ofReal ε) ^ 2) (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝 (A ^ 2)) := by
    have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
      have := ENNReal.continuous_ofReal.tendsto (0 : ℝ)
      rw [ENNReal.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 := (tendsto_const_nhds (x := A)).add h1
    rw [add_zero] at h2
    exact ((ENNReal.continuous_pow 2).tendsto A).comp h2
  have hA : guZSq ℓ δ h0 hmono R m v ≤ A ^ 2 :=
    ge_of_tendsto hT (eventually_nhdsWithin_of_forall fun ε hε => hbound ε hε)
  refine hA.trans ?_
  rw [zaN_intrSq_eq u hu]
  calc A ^ 2 = ENNReal.ofReal C ^ 2 * guSum (zaN_wZ (δ m) R) u ^ 2 := by rw [mul_pow]
    _ ≤ ENNReal.ofReal C ^ 2 * ((N : ℝ≥0∞) * guSq (zaN_wZ (δ m) R) u) :=
        zaN_mulL (guSum_sq_le _ _) _
    _ = ENNReal.ofReal (C ^ 2 * N) * guSq (zaN_wZ (δ m) R) u := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hC0, ENNReal.ofReal_natCast,
          mul_assoc]
    _ ≤ _ := zaN_mulR (ENNReal.ofReal_le_ofReal (by linarith)) _

/-- **The norms are uniformly equivalent**: `zaN_intrSq ≤ guZSq ≤ C · zaN_intrSq`, `C`
independent of `R ≥ 2`. -/
theorem zaN_norm_equiv (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (m : ℕ) :
    ∃ C, 1 ≤ C ∧ ∀ R, 2 ≤ R → ∀ v : (scFinOff ℓ δ h0 hmono R) m,
      zaN_intrSq ℓ δ h0 hmono R m v ≤ guZSq ℓ δ h0 hmono R m v ∧
        guZSq ℓ δ h0 hmono R m v ≤ ENNReal.ofReal C * zaN_intrSq ℓ δ h0 hmono R m v := by
  obtain ⟨C, hC, h⟩ := zaN_guZSq_le_intrSq ℓ δ h0 hmono m
  refine ⟨C + 1, by linarith, fun R hR v => ⟨zaN_intrSq_le_guZSq R m v, (h R hR v).trans ?_⟩⟩
  exact zaN_mulR (ENNReal.ofReal_le_ofReal (by linarith)) _

end Intrinsic

/-! ## 4. Propositions 4.13 and 4.14 with the intrinsic norm -/

section Props

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- The squared norm of `Ĝ^a_m` with the intrinsic norm on `Z_a`:
`|(q, p)|² = e^{δ_m R} (‖q‖²_{ℓ+m,-δ_m} + ‖p‖²_{ℓ+m,δ_m})` (Memoir p. 108). -/
def zaN_GHatSq (R : ℝ) (m : ℕ) (y : (scGHat ℓ δ h0 hmono R) m) : ℝ≥0∞ :=
  zaN_intrSq ℓ δ h0 hmono R m y.1 + guSq (guC (δ m) R) y.2

lemma zaN_GHatSq_le (R : ℝ) (m : ℕ) (y : (scGHat ℓ δ h0 hmono R) m) :
    zaN_GHatSq ℓ δ h0 hmono R m y ≤ guGHatSq ℓ δ h0 hmono R m y :=
  add_le_add (zaN_intrSq_le_guZSq R m y.1) le_rfl

lemma zaN_guGHatSq_le {C : ℝ} (hC : 1 ≤ C) {R : ℝ} {m : ℕ} {y : (scGHat ℓ δ h0 hmono R) m}
    (h : guZSq ℓ δ h0 hmono R m y.1 ≤ ENNReal.ofReal C * zaN_intrSq ℓ δ h0 hmono R m y.1) :
    guGHatSq ℓ δ h0 hmono R m y ≤ ENNReal.ofReal C * zaN_GHatSq ℓ δ h0 hmono R m y := by
  unfold guGHatSq zaN_GHatSq
  rw [mul_add]
  refine add_le_add h (le_mul_of_one_le_left bot_le ?_)
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hC

/-- **Proposition 4.13 with the intrinsic norm on `Z_a`**, at offset `ℓ`: for every `m` there is
`C > 0`, independent of `R ≥ 2` and `ϑ`, with
`C⁻¹ |ξ|²_{F_m} ≤ |Φ̂_a ξ|²_{Ĝ^a_m} ≤ C |ξ|²_{F_m}`. -/
theorem memoir_proposition_4_13_intrinsic_off (m : ℕ) : ∃ C, 0 < C ∧ ∀ R (hR2 : 2 ≤ R) ϑ
    (ξ : (scFHat ℓ δ h0 hmono) m),
    ENNReal.ofReal (‖ξ‖ ^ 2) ≤
        ENNReal.ofReal C * zaN_GHatSq ℓ δ h0 hmono R m (PhiHat ℓ δ h0 hmono hβ hR2 ϑ m ξ) ∧
      zaN_GHatSq ℓ δ h0 hmono R m (PhiHat ℓ δ h0 hmono hβ hR2 ϑ m ξ) ≤
        ENNReal.ofReal C * ENNReal.ofReal (‖ξ‖ ^ 2) := by
  obtain ⟨C₀, hC₀, h⟩ := memoir_proposition_4_13_off ℓ δ h0 hmono hβ m
  obtain ⟨Ce, hCe, he⟩ := zaN_norm_equiv ℓ δ h0 hmono m
  refine ⟨C₀ * Ce, by positivity, fun R hR2 ϑ ξ => ⟨?_, ?_⟩⟩
  · refine (h R hR2 ϑ ξ).1.trans ?_
    rw [ENNReal.ofReal_mul hC₀.le, mul_assoc]
    exact zaN_mulL (zaN_guGHatSq_le ℓ δ h0 hmono hCe (he R hR2 _).2) _
  · refine (zaN_GHatSq_le ℓ δ h0 hmono R m _).trans ((h R hR2 ϑ ξ).2.trans ?_)
    exact zaN_mulR (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hC₀.le hCe)) _

/-- **Proposition 4.13** (Memoir p. 108) **with the intrinsic norm on `Z_a`**, for the memoir's
`F = H^{2,δ₀}(ℝ⁺ × S¹) ⊕ H^{2,δ₀}(ℝ⁻ × S¹)` (`ℓ = 2`): for every `m` there is `C_m > 0`,
independent of the gluing parameter, with
`C_m⁻¹ |ξ|_{F_m} ≤ |Φ̂_a ξ|_{Ĝ^a_m} ≤ C_m |ξ|_{F_m}` for `0 < |a| < 1/2` (in squares, `C = C_m²`),
where `|·|_{Ĝ^a_m}` uses the norm (4.7) on `Z_a = [0, R] × S¹` itself. -/
theorem memoir_proposition_4_13_intrinsic (m : ℕ) : ∃ C, 0 < C ∧ ∀ {a : ℂ} (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) (ξ : (scFHat 2 δ h0 hmono) m),
    ENNReal.ofReal (‖ξ‖ ^ 2) ≤ ENNReal.ofReal C * zaN_GHatSq 2 δ h0 hmono (glLength a) m
        (PhiHat 2 δ h0 hmono hβ (two_le_glLength ha0 ha) (glTwist a) m ξ) ∧
      zaN_GHatSq 2 δ h0 hmono (glLength a) m
          (PhiHat 2 δ h0 hmono hβ (two_le_glLength ha0 ha) (glTwist a) m ξ) ≤
        ENNReal.ofReal C * ENNReal.ofReal (‖ξ‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := memoir_proposition_4_13_intrinsic_off 2 δ h0 hmono hβ m
  exact ⟨C, hC, fun ha0 ha ξ => h _ _ _ ξ⟩

variable {δ h0 hmono}

/-- The squared norm of `G^a_m` with the intrinsic norm on `Z_a` (Memoir p. 108):
`|[q]_a - p_∞|² + e^{δ_m R} (‖q - [q]_a + p_∞‖²_{3+m,-δ_m} + ‖p̂‖²_{3+m,δ_m})`. -/
def zaN_GSq {R : ℝ} (hR2 : 2 ≤ R) (m : ℕ) (y : (scG δ h0 hmono R) m) : ℝ≥0∞ :=
  ENNReal.ofReal (cPsi δ h0 hmono hR2 m y ^ 2) +
    (zaN_intrSq 3 δ h0 hmono R m (qrV δ h0 hmono m y -
        cPsi δ h0 hmono hR2 m y • gZ δ h0 hmono (R := R) m) +
      guSq (guC (δ m) R) (qrW δ h0 hmono m y))

/-- **Proposition 4.14 with the intrinsic norm on `Z_a`**: for every `m` there is `C > 0`,
independent of `R ≥ 2` and `ϑ`, with `C⁻¹ |x|²_{E_m} ≤ |Φ_a x|²_{G^a_m} ≤ C |x|²_{E_m}`. -/
theorem memoir_proposition_4_14_intrinsic_off (m : ℕ) : ∃ C, 0 < C ∧ ∀ R (hR2 : 2 ≤ R) ϑ
    (x : (scPair δ h0 hmono) m),
    ENNReal.ofReal (‖x‖ ^ 2) ≤
        ENNReal.ofReal C * zaN_GSq hR2 m (Phi δ h0 hmono hβ hR2 ϑ m x) ∧
      zaN_GSq hR2 m (Phi δ h0 hmono hβ hR2 ϑ m x) ≤
        ENNReal.ofReal C * ENNReal.ofReal (‖x‖ ^ 2) := by
  obtain ⟨C₀, hC₀, h⟩ := memoir_proposition_4_14_off hβ (δ := δ) (h0 := h0) (hmono := hmono) m
  obtain ⟨Ce, hCe, he⟩ := zaN_norm_equiv 3 δ h0 hmono m
  refine ⟨C₀ * Ce, by positivity, fun R hR2 ϑ x => ⟨?_, ?_⟩⟩
  · refine (h R hR2 ϑ x).1.trans ?_
    rw [ENNReal.ofReal_mul hC₀.le, mul_assoc]
    refine zaN_mulL ?_ _
    unfold guGSq zaN_GSq
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Ce := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hCe
    rw [mul_add, mul_add]
    exact add_le_add (le_mul_of_one_le_left bot_le h1)
      (add_le_add (he R hR2 _).2 (le_mul_of_one_le_left bot_le h1))
  · refine le_trans ?_ ((h R hR2 ϑ x).2.trans
      (zaN_mulR (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hC₀.le hCe)) _))
    unfold guGSq zaN_GSq
    exact add_le_add le_rfl (add_le_add (he R hR2 _).1 le_rfl)

/-- **Proposition 4.14** (Memoir p. 108, Total Gluing Estimate) **with the intrinsic norm on
`Z_a`**: for every `m` there is `C_m > 0`, independent of the gluing parameter, with
`C_m⁻¹ |(η⁺, η⁻)|_{E_m} ≤ |Φ_a(η⁺, η⁻)|_{G^a_m} ≤ C_m |(η⁺, η⁻)|_{E_m}` for `0 < |a| < 1/2`
(in squares, `C = C_m²`), where `|·|_{G^a_m}` uses the norm (4.7) on `Z_a` itself. -/
theorem memoir_proposition_4_14_intrinsic (m : ℕ) : ∃ C, 0 < C ∧ ∀ {a : ℂ} (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) (x : (scPair δ h0 hmono) m),
    ENNReal.ofReal (‖x‖ ^ 2) ≤ ENNReal.ofReal C * zaN_GSq (two_le_glLength ha0 ha) m
        (Phi δ h0 hmono hβ (two_le_glLength ha0 ha) (glTwist a) m x) ∧
      zaN_GSq (two_le_glLength ha0 ha) m
          (Phi δ h0 hmono hβ (two_le_glLength ha0 ha) (glTwist a) m x) ≤
        ENNReal.ofReal C * ENNReal.ofReal (‖x‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := memoir_proposition_4_14_intrinsic_off hβ (δ := δ) (h0 := h0)
    (hmono := hmono) m
  exact ⟨C, hC, fun ha0 ha x => h _ _ _ x⟩

end Props

end GWMemoir.Neck
