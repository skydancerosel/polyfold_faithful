import GWMemoir.P1NN56

/-!
# Two ghost-bubble charts of one stratum: the neck maps as data of Theorem 2.57

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57
(data (1)–(3)), for the transition between the ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`
(Lemmas 3.14–3.17).

`p1ncLfHyp ε V h b κ₁ κ₂ d₊ d₋ M` collects what the neck maps `N₊ = p1ncLfNp κ₁ κ₂ d₊`,
`N₋ = p1ncLfNm κ₁ κ₂ d₋` of `GWMemoir.P1NN56` need to be data of Theorem 2.57 for `h > 0`
(`h257_Data`): the new gluing parameter `b` with `b(0, v) = 0`, `|b| < 1/2`, `b ≠ 0` off
`a = 0`; `c(b) = e^{2π(d₋ − d₊)} c(a)`; `κ₁ = 0` and `d₋ = 0` over `a = 0` (the ghost side is the
identity there); bounds `|κ₁|, |κ₂|, |d₊|, |d₋| ≤ M` and `M e^{−2π(1 + h)} ≤ 1/8`, `3M + 1 ≤ h`.

## Main results

* `p1nc_lf_strip_small`: on `Z_a(−h)`, `|E₊|, |ξ| ≤ e^{−2π(1 + h)}`.
* `p1nc_lf_Np_maps`, `p1nc_lf_Nm_maps`, **`p1nc_lf_covP`** (`Z'_b(−H) ⊂ N₊(Z_a(−h))` for
  `H = h + 3M + 2`, by the inverse Möbius transformation), `p1nc_lf_Nm_zero`.
* **`p1ncLfData`**: the data `h257_Data W h` with `Fp = N₊`, `Fm = N₋`, `H = h + 3M + 2`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

open Neck (glLength glTwist)
open Neck.Trans257

/-! ## 1. The hypotheses -/

section Hyp

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **What the neck maps need to be data of Theorem 2.57.** -/
structure p1ncLfHyp (ε : ℝ) (V : Set W) (h : ℝ) (b k1 k2 dp dm : ℂ × W → ℂ) (M : ℝ) : Prop where
  h_pos : 0 < h
  ε_pos : 0 < ε
  ε_le : ε ≤ h257_ρ h
  isOpen_V : IsOpen V
  b_smooth : ContDiffOn ℝ ∞ b (tr257_dom ε V)
  b_zero : ∀ v ∈ V, b (0, v) = 0
  b_lt : ∀ p ∈ tr257_dom ε V, ‖b p‖ < 1 / 2
  b_ne : ∀ p ∈ tr257_dom ε V, p.1 ≠ 0 → b p ≠ 0
  k1_smooth : ContDiff ℝ ∞ k1
  k2_smooth : ContDiff ℝ ∞ k2
  dp_smooth : ContDiff ℝ ∞ dp
  dm_smooth : ContDiff ℝ ∞ dm
  cb : ∀ p ∈ tr257_dom ε V,
    sdnl_cZ (b p) = Complex.exp (2 * Real.pi * (dm p - dp p)) * sdnl_cZ p.1
  k1_zero : ∀ v ∈ V, k1 (0, v) = 0
  dm_zero : ∀ v ∈ V, dm (0, v) = 0
  M_nonneg : 0 ≤ M
  k1_le : ∀ p ∈ tr257_dom ε V, ‖k1 p‖ ≤ M
  k2_le : ∀ p ∈ tr257_dom ε V, ‖k2 p‖ ≤ M
  dp_le : ∀ p ∈ tr257_dom ε V, ‖dp p‖ ≤ M
  dm_le : ∀ p ∈ tr257_dom ε V, ‖dm p‖ ≤ M
  small : M * Real.exp (-2 * Real.pi * (1 + h)) ≤ 1 / 8
  big : 3 * M + 1 ≤ h

end Hyp

/-! ## 2. Small arguments on the strips -/

section Small

variable {h : ℝ}

lemma p1nc_lf_Xv_zero (w : ℂ) : p1ncLfXv 0 w = 0 := by simp [p1ncLfXv, sdnl_cZ_zero]

/-- **On `Z_a(−h)` both small arguments are at most `e^{−2π(1 + h)}`.** -/
lemma p1nc_lf_strip_small {a z : ℂ} (hz : z ∈ h257_stripP h a) :
    ‖p1ncLfEp z‖ ≤ Real.exp (-2 * Real.pi * (1 + h)) ∧
      ‖p1ncLfXv a z‖ ≤ Real.exp (-2 * Real.pi * (1 + h)) := by
  by_cases ha : a = 0
  · subst ha
    refine ⟨?_, by rw [p1nc_lf_Xv_zero, norm_zero]; positivity⟩
    rw [p1nc_lf_norm_Ep]
    have := hz.1
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  · have := p1nc_lf_Ep_small ha hz.1 (hz.2.resolve_left ha)
    rw [p1nc_lf_Xv_eq]
    exact this

lemma p1nc_lf_neg_mem_stripP {a z : ℂ} (hz : z ∈ h257_stripM h a) : -z ∈ h257_stripP h a := by
  refine ⟨by simp only [Complex.neg_re]; linarith [hz.1], ?_⟩
  rcases hz.2 with h0 | h0
  · exact Or.inl h0
  · right; simp only [Complex.neg_re]; linarith

lemma p1nc_lf_norm_c_le {a z : ℂ} (hz : z ∈ h257_stripP h a) :
    ‖sdnl_cZ a‖ ≤ Real.exp (-2 * Real.pi * (1 + h)) * Real.exp (-2 * Real.pi * (1 + h)) := by
  obtain ⟨h1, h2⟩ := p1nc_lf_strip_small hz
  have e : sdnl_cZ a = p1ncLfXv a z * p1ncLfEp z := by
    rw [p1nc_lf_Xv_eq, mul_assoc, inv_mul_cancel₀ (p1nc_lf_Ep_ne z), mul_one]
  rw [e, norm_mul]
  exact mul_le_mul h2 h1 (norm_nonneg _) (by positivity)

lemma p1nc_lf_mul_small {M e : ℝ} {k x : ℂ} (hk : ‖k‖ ≤ M) (hx : ‖x‖ ≤ e) (hM : 0 ≤ M)
    (hs : M * e ≤ 1 / 8) : ‖k * x‖ ≤ 1 / 8 := by
  rw [norm_mul]
  exact (mul_le_mul hk hx (norm_nonneg _) hM).trans hs

lemma p1nc_lf_one_add_ne {x : ℂ} (hx : ‖x‖ ≤ 1 / 2) : 1 + x ≠ 0 := fun h => by
  have : ‖x‖ = 1 := by rw [show x = -1 by linear_combination h]; simp
  linarith

end Small

/-! ## 3. The fields -/

section Fields

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}

/-- The small arguments of `N₊` on `Z_a(−h)`. -/
lemma p1nc_lf_Np_small (H : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) {z : ℂ} (hz : z ∈ h257_stripP h p.1) :
    ‖k2 p * p1ncLfEp z‖ ≤ 1 / 8 ∧ ‖k1 p * p1ncLfXv p.1 z‖ ≤ 1 / 8 :=
  ⟨p1nc_lf_mul_small (H.k2_le p hp) (p1nc_lf_strip_small hz).1 H.M_nonneg H.small,
    p1nc_lf_mul_small (H.k1_le p hp) (p1nc_lf_strip_small hz).2 H.M_nonneg H.small⟩

/-- The small arguments of `N₋` (through `−z`). -/
lemma p1nc_lf_Np_small' (H : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) {z : ℂ} (hz : z ∈ h257_stripP h p.1) :
    ‖k1 p * p1ncLfEp z‖ ≤ 1 / 8 ∧ ‖k2 p * p1ncLfXv p.1 z‖ ≤ 1 / 8 :=
  ⟨p1nc_lf_mul_small (H.k1_le p hp) (p1nc_lf_strip_small hz).1 H.M_nonneg H.small,
    p1nc_lf_mul_small (H.k2_le p hp) (p1nc_lf_strip_small hz).2 H.M_nonneg H.small⟩

lemma p1nc_lf_det_ne (H : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) {z : ℂ} (hz : z ∈ h257_stripP h p.1) :
    1 - k1 p * k2 p * sdnl_cZ p.1 ≠ 0 := by
  intro h0
  have hc := p1nc_lf_norm_c_le hz
  have hM := H.M_nonneg
  have hs := H.small
  have hn : ‖k1 p * k2 p * sdnl_cZ p.1‖ = 1 := by
    rw [show k1 p * k2 p * sdnl_cZ p.1 = 1 by linear_combination -h0]; simp
  rw [norm_mul, norm_mul] at hn
  have he := Real.exp_pos (-2 * Real.pi * (1 + h))
  have h1 : ‖k1 p‖ * ‖k2 p‖ * ‖sdnl_cZ p.1‖ ≤ M * M * (Real.exp (-2 * Real.pi * (1 + h)) *
      Real.exp (-2 * Real.pi * (1 + h))) :=
    mul_le_mul (mul_le_mul (H.k1_le p hp) (H.k2_le p hp) (norm_nonneg _) hM) hc
      (norm_nonneg _) (by positivity)
  have h0 : 0 ≤ M * Real.exp (-2 * Real.pi * (1 + h)) := by positivity
  have h2 : M * M * (Real.exp (-2 * Real.pi * (1 + h)) * Real.exp (-2 * Real.pi * (1 + h))) ≤
      1 / 64 := by nlinarith
  linarith

/-- **Holomorphy of the main side.** -/
theorem p1nc_lf_Np_holo (H : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) :
    DifferentiableOn ℂ (p1ncLfNp k1 k2 dp p) (h257_stripP h p.1) := fun z hz => by
  obtain ⟨h2, h1⟩ := p1nc_lf_Np_small H hp hz
  exact (p1nc_lf_Np_differentiableAt (by linarith) (by linarith)).differentiableWithinAt

/-- **Holomorphy of the ghost side.** -/
theorem p1nc_lf_Nm_holo (H : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) :
    DifferentiableOn ℂ (p1ncLfNm k1 k2 dm p) (h257_stripM h p.1) := fun z hz => by
  obtain ⟨h2, h1⟩ := p1nc_lf_Np_small' H hp (p1nc_lf_neg_mem_stripP hz)
  have hN : DifferentiableAt ℂ (p1ncLfNp k2 k1 (fun q => -dm q) p) (-z) :=
    p1nc_lf_Np_differentiableAt (by linarith) (by linarith)
  have hc : DifferentiableAt ℂ (fun w : ℂ => -p1ncLfNp k2 k1 (fun q => -dm q) p (-w)) z :=
    (hN.comp z differentiableAt_id.neg).neg
  exact hc.differentiableWithinAt

/-- **Injectivity of the main side** on `Z_a(−h)`, modulo `iℤ`. -/
theorem p1nc_lf_Np_inj' (H : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) {z w : ℂ} (hz : z ∈ h257_stripP h p.1) (hw : w ∈ h257_stripP h p.1)
    (hk : ∃ k : ℤ, p1ncLfNp k1 k2 dp p z = p1ncLfNp k1 k2 dp p w + k * Complex.I) :
    ∃ k : ℤ, z = w + k * Complex.I := by
  obtain ⟨z2, z1⟩ := p1nc_lf_Np_small H hp hz
  obtain ⟨w2, w1⟩ := p1nc_lf_Np_small H hp hw
  exact p1nc_lf_Np_inj (by linarith) (by linarith) (by linarith) (by linarith)
    (p1nc_lf_det_ne H hp hz) hk

/-- **Injectivity of the ghost side** on `Z_a(−h)`, modulo `iℤ`. -/
theorem p1nc_lf_Nm_inj' (H : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) {z w : ℂ} (hz : z ∈ h257_stripM h p.1) (hw : w ∈ h257_stripM h p.1)
    (hk : ∃ k : ℤ, p1ncLfNm k1 k2 dm p z = p1ncLfNm k1 k2 dm p w + k * Complex.I) :
    ∃ k : ℤ, z = w + k * Complex.I := by
  have hz' := p1nc_lf_neg_mem_stripP hz
  have hw' := p1nc_lf_neg_mem_stripP hw
  obtain ⟨z2, z1⟩ := p1nc_lf_Np_small' H hp hz'
  obtain ⟨w2, w1⟩ := p1nc_lf_Np_small' H hp hw'
  obtain ⟨k, hk⟩ := hk
  have hdet : 1 - k2 p * k1 p * sdnl_cZ p.1 ≠ 0 := by
    rw [mul_comm (k2 p)]; exact p1nc_lf_det_ne H hp hz'
  obtain ⟨k', hk'⟩ := p1nc_lf_Np_inj (k1 := k2) (k2 := k1) (dp := fun q => -dm q) (p := p)
    (z := -z) (w := -w) (by linarith) (by linarith)
    (by linarith) (by linarith) hdet ⟨-k, by
      simp only [p1ncLfNm] at hk; push_cast; linear_combination -hk⟩
  exact ⟨-k', by push_cast; linear_combination -hk'⟩

/-- `R(b) = R(a) − Re(d₋ − d₊)`. -/
lemma p1nc_lf_len_b (H : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) :
    glLength (b p) = glLength p.1 - (dm p - dp p).re :=
  p1nc_lf_len_rel ha (H.b_ne p hp ha) (H.cb p hp)

lemma p1nc_lf_re_le {x : ℂ} {M : ℝ} (hx : ‖x‖ ≤ M) : |x.re| ≤ M :=
  (Complex.abs_re_le_norm x).trans hx

/-- **The main side maps `Z_a(−h)` into `Z_b`.** -/
theorem p1nc_lf_Np_maps (H : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) {z : ℂ} (hz : z ∈ h257_stripP h p.1) :
    p1ncLfNp k1 k2 dp p z ∈ tr257_stripP (b p) := by
  obtain ⟨h2, h1⟩ := p1nc_lf_Np_small H hp hz
  have hre := p1nc_lf_Np_re (k1 := k1) (k2 := k2) (dp := dp) (p := p) (w := z) (by linarith)
    (by linarith)
  have hdp := p1nc_lf_re_le (H.dp_le p hp)
  have hdm := p1nc_lf_re_le (H.dm_le p hp)
  have hbig := H.big
  have hz1 := hz.1
  rw [abs_le] at hre hdp hdm
  refine ⟨by linarith, ?_⟩
  by_cases ha : p.1 = 0
  · left
    have : p = (0, p.2) := Prod.ext ha rfl
    rw [this]; exact H.b_zero p.2 hp.2
  · right
    rw [p1nc_lf_len_b H hp ha, Complex.sub_re]
    have := hz.2.resolve_left ha
    linarith

/-- **The ghost side maps `Z_a(−h)` into `Z_b`.** -/
theorem p1nc_lf_Nm_maps (H : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) {z : ℂ} (hz : z ∈ h257_stripM h p.1) :
    p1ncLfNm k1 k2 dm p z ∈ tr257_stripM (b p) := by
  have hz' := p1nc_lf_neg_mem_stripP hz
  obtain ⟨h2, h1⟩ := p1nc_lf_Np_small' H hp hz'
  have hre := p1nc_lf_Np_re (k1 := k2) (k2 := k1) (dp := fun q => -dm q) (p := p) (w := -z)
    (by linarith) (by linarith)
  have hdp := p1nc_lf_re_le (H.dp_le p hp)
  have hdm := p1nc_lf_re_le (H.dm_le p hp)
  have hbig := H.big
  have hz1 := hz.1
  rw [abs_le] at hre hdp hdm
  have e : (p1ncLfNm k1 k2 dm p z).re = -(p1ncLfNp k2 k1 (fun q => -dm q) p (-z)).re := by
    simp [p1ncLfNm]
  simp only [Complex.neg_re] at hre
  refine ⟨by rw [e]; linarith, ?_⟩
  by_cases ha : p.1 = 0
  · left
    have : p = (0, p.2) := Prod.ext ha rfl
    rw [this]; exact H.b_zero p.2 hp.2
  · right
    rw [p1nc_lf_len_b H hp ha, Complex.sub_re, e]
    have := hz.2.resolve_left ha
    linarith

/-- **The two sides are compatible** for `a ≠ 0`. -/
theorem p1nc_lf_compat (H : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) {z : ℂ} (hz : z ∈ h257_stripP h p.1) :
    ∃ k : ℤ, p1ncLfNm k1 k2 dm p (z - (glLength p.1 + glTwist p.1 * Complex.I)) =
      p1ncLfNp k1 k2 dp p z - (glLength (b p) + glTwist (b p) * Complex.I) + k * Complex.I := by
  obtain ⟨h2, h1⟩ := p1nc_lf_Np_small H hp hz
  exact p1nc_lf_Np_compat ha (H.b_ne p hp ha) (H.cb p hp) (by linarith) (by linarith)

/-- **Over `a = 0` the ghost side is the identity.** -/
theorem p1nc_lf_Nm_zero (H : p1ncLfHyp ε V h b k1 k2 dp dm M) {v : W} (hv : v ∈ V) (w : ℂ) :
    p1ncLfNm k1 k2 dm (0, v) w = w := by
  rw [p1nc_lf_Nm_eq, H.k1_zero v hv, H.dm_zero v hv, p1nc_lf_Xv_zero]
  simp [p1nc_lf_Lg_zero]

lemma p1nc_lf_exp_neg_4pi : Real.exp (-(4 * Real.pi)) ≤ 1 / 13 := by
  have h1 := Real.add_one_le_exp (4 * Real.pi)
  have hpi := Real.pi_gt_three
  rw [Real.exp_neg]
  rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num
  linarith

/-- **`Z'_b(−H) ⊂ N₊(Z_a(−h))`** for `H = h + 3M + 2`: the inverse Möbius transformation. -/
theorem p1nc_lf_covP (H : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) {w : ℂ} (hw : h + 3 * M + 2 ≤ w.re)
    (hor : p.1 = 0 ∨ w.re ≤ glLength (b p) - (h + 3 * M + 2)) :
    ∃ z ∈ h257_stripP h p.1, ∃ k : ℤ, p1ncLfNp k1 k2 dp p z = w + k * Complex.I := by
  have hpi := Real.pi_pos
  have hM := H.M_nonneg
  have hs := H.small
  set e := Real.exp (-2 * Real.pi * (1 + h)) with he_def
  have he : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [H.h_pos])
  have h4 := p1nc_lf_exp_neg_4pi
  have h4p := Real.exp_pos (-(4 * Real.pi))
  have hdp := p1nc_lf_re_le (H.dp_le p hp)
  have hdm := p1nc_lf_re_le (H.dm_le p hp)
  rw [abs_le] at hdp hdm
  set Q := Complex.exp (-2 * Real.pi * dp p) with hQ_def
  have hQ0 : Q ≠ 0 := Complex.exp_ne_zero _
  set η := p1ncLfEp w / Q with hη_def
  set c := sdnl_cZ p.1 with hc_def
  have hηn : ‖η‖ = Real.exp (-2 * Real.pi * (w.re + 1) + 2 * Real.pi * (dp p).re) := by
    rw [hη_def, norm_div, p1nc_lf_norm_Ep, hQ_def, Complex.norm_exp, ← Real.exp_sub]
    congr 1; simp <;> ring
  have hη_up : ‖η‖ ≤ e * Real.exp (-(4 * Real.pi)) := by
    rw [hηn, he_def, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hk2 := H.k2_le p hp
  have hk1 := H.k1_le p hp
  have hk2η : ‖k2 p * η‖ ≤ 1 / 8 := by
    rw [norm_mul]
    calc ‖k2 p‖ * ‖η‖ ≤ M * e := mul_le_mul hk2 (hη_up.trans (by nlinarith)) (norm_nonneg _) hM
      _ ≤ 1 / 8 := hs
  have hd0 : 1 - k2 p * η ≠ 0 := by
    have := p1nc_lf_one_add_ne (x := -(k2 p * η)) (by rw [norm_neg]; linarith)
    rwa [← sub_eq_add_neg] at this
  have hdlo : 7 / 8 ≤ ‖1 - k2 p * η‖ := by
    have := norm_sub_norm_le (1 : ℂ) (k2 p * η)
    rw [norm_one] at this; linarith
  have hdhi : ‖1 - k2 p * η‖ ≤ 9 / 8 := by
    have := norm_sub_le (1 : ℂ) (k2 p * η)
    rw [norm_one] at this; linarith
  set ζ := (η - k1 p * c) / (1 - k2 p * η) with hζ_def
  -- bounds on `ζ`, by cases
  have hcases : 0 < ‖ζ‖ ∧ ‖ζ‖ < e ∧ (p.1 ≠ 0 →
      Real.exp (-2 * Real.pi * (glLength p.1 + 1 - h)) < ‖ζ‖) := by
    by_cases ha : p.1 = 0
    · have hc0 : c = 0 := by rw [hc_def, ha, sdnl_cZ_zero]
      have hζe : ‖ζ‖ = ‖η‖ / ‖1 - k2 p * η‖ := by rw [hζ_def, hc0, mul_zero, sub_zero, norm_div]
      have hη0 : 0 < ‖η‖ := by rw [hηn]; exact Real.exp_pos _
      refine ⟨by rw [hζe]; positivity, ?_, fun h' => absurd ha h'⟩
      rw [hζe, div_lt_iff₀ (by linarith)]
      nlinarith
    · have hb := H.b_ne p hp ha
      have hlen := p1nc_lf_len_b H hp ha
      rw [Complex.sub_re] at hlen
      have hw2 := hor.resolve_left ha
      have hcn : ‖c‖ = Real.exp (-2 * Real.pi * (glLength p.1 + 2)) := p1nc_lf_norm_cZ ha
      have hc_up : ‖c‖ ≤ e * e * Real.exp (-(4 * Real.pi)) := by
        rw [hcn, he_def, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
      have hMc : M * ‖c‖ ≤ e * Real.exp (-(4 * Real.pi)) := by
        calc M * ‖c‖ ≤ M * (e * e * Real.exp (-(4 * Real.pi))) :=
              mul_le_mul_of_nonneg_left hc_up hM
          _ = (M * e) * (e * Real.exp (-(4 * Real.pi))) := by ring
          _ ≤ 1 * (e * Real.exp (-(4 * Real.pi))) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := one_mul _
      have hk1c : ‖k1 p * c‖ ≤ M * ‖c‖ := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right hk1 (norm_nonneg _)
      have hnum_up : ‖η - k1 p * c‖ ≤ ‖η‖ + M * ‖c‖ :=
        (norm_sub_le _ _).trans (by linarith)
      have hnum_lo : ‖η‖ - M * ‖c‖ ≤ ‖η - k1 p * c‖ := by
        have := norm_sub_norm_le η (k1 p * c); linarith
      -- the lower bound on `η`
      have hη_lo : Real.exp (4 * Real.pi) * (‖c‖ / e) ≤ ‖η‖ := by
        rw [hηn, hcn, he_def, ← Real.exp_sub, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
      have hMe' : M * ‖c‖ ≤ (1 / 8) * (‖c‖ / e) := by
        have : M ≤ 1 / 8 / e := by rw [le_div_iff₀ he]; linarith
        calc M * ‖c‖ ≤ 1 / 8 / e * ‖c‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
          _ = _ := by ring
      have h13 : 13 ≤ Real.exp (4 * Real.pi) := by
        have := Real.add_one_le_exp (4 * Real.pi)
        have := Real.pi_gt_three
        linarith
      have hc0 : 0 < ‖c‖ := by rw [hcn]; exact Real.exp_pos _
      have hce : 0 < ‖c‖ / e := div_pos hc0 he
      have hζe : ‖ζ‖ = ‖η - k1 p * c‖ / ‖1 - k2 p * η‖ := by rw [hζ_def, norm_div]
      have hlow : ‖c‖ / e < ‖ζ‖ := by
        rw [hζe, lt_div_iff₀ (by linarith)]
        nlinarith
      refine ⟨hce.trans hlow, ?_, fun _ => ?_⟩
      · rw [hζe, div_lt_iff₀ (by linarith)]
        nlinarith
      · have : Real.exp (-2 * Real.pi * (glLength p.1 + 1 - h)) = ‖c‖ / e := by
          rw [hcn, he_def, ← Real.exp_sub]; congr 1; ring
        rw [this]; exact hlow
  obtain ⟨hζ0, hζe, hζR⟩ := hcases
  have hζne : ζ ≠ 0 := norm_pos_iff.1 hζ0
  -- the point `z`
  set z : ℂ := ((-Real.log ‖ζ‖ / (2 * Real.pi) - 1 : ℝ) : ℂ) +
    ((-Complex.arg ζ / (2 * Real.pi) : ℝ) : ℂ) * Complex.I with hz_def
  have hzre : z.re = -Real.log ‖ζ‖ / (2 * Real.pi) - 1 := by
    rw [hz_def, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
  have hEz : p1ncLfEp z = ζ := by
    have e1 : -2 * (Real.pi : ℂ) * (z + 1) = (Real.log ‖ζ‖ : ℂ) + (Complex.arg ζ : ℂ) * Complex.I := by
      rw [hz_def]; push_cast
      have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp; ring
    rw [p1ncLfEp, e1, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hζ0]
    exact Complex.norm_mul_exp_arg_mul_I ζ
  have hlog_up : Real.log ‖ζ‖ < -2 * Real.pi * (1 + h) := (Real.log_lt_iff_lt_exp hζ0).2 hζe
  have hzS : z ∈ h257_stripP h p.1 := by
    refine ⟨?_, ?_⟩
    · rw [hzre, lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]; nlinarith
    · by_cases ha : p.1 = 0
      · exact Or.inl ha
      · right
        have hl := (Real.lt_log_iff_exp_lt hζ0).2 (hζR ha)
        rw [hzre, sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
        nlinarith
  refine ⟨z, hzS, ?_⟩
  obtain ⟨h2, h1⟩ := p1nc_lf_Np_small H hp hzS
  have hdet := p1nc_lf_det_ne H hp hzS
  have hE := p1nc_lf_Np_exp (k1 := k1) (k2 := k2) (dp := dp) (p := p) (w := z) (by linarith)
    (by linarith)
  rw [hEz] at hE h2
  have h1z : 1 + k2 p * ζ ≠ 0 := p1nc_lf_one_add_ne (by linarith)
  have hmob : (ζ + k1 p * sdnl_cZ p.1) / (1 + k2 p * ζ) = η := by
    have hd0' : 1 - η * k2 p ≠ 0 := by rw [mul_comm]; exact hd0
    rw [div_eq_iff h1z, hζ_def, ← hc_def]
    field_simp
    ring
  rw [hmob, hη_def, mul_div_cancel₀ _ hQ0] at hE
  exact p1nc_lf_Ep_inj hE

end Fields

/-! ## 4. The data -/

section Data

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}

/-- **The neck maps as data of Theorem 2.57**, with `H = h + 3M + 2`. -/
def p1ncLfData (H : p1ncLfHyp ε V h b k1 k2 dp dm M) : h257_Data W h where
  h_pos := H.h_pos
  ε := ε
  ε_pos := H.ε_pos
  ε_le := H.ε_le
  V := V
  isOpen_V := H.isOpen_V
  b := b
  b_smooth := H.b_smooth
  b_zero := H.b_zero
  b_lt := H.b_lt
  b_ne := H.b_ne
  Fp := p1ncLfNp k1 k2 dp
  Fm := p1ncLfNm k1 k2 dm
  Fp_smooth := (p1nc_lf_contDiff_Np H.k1_smooth H.k2_smooth H.dp_smooth).contDiffOn
  Fm_smooth := (p1nc_lf_contDiff_Nm H.k1_smooth H.k2_smooth H.dm_smooth).contDiffOn
  Fp_holo _ hp := p1nc_lf_Np_holo H hp
  Fm_holo _ hp := p1nc_lf_Nm_holo H hp
  Fp_per := p1nc_lf_Np_per k1 k2 dp
  Fm_per := p1nc_lf_Nm_per k1 k2 dm
  Fp_inj _ hp _ hz _ hw hk := p1nc_lf_Np_inj' H hp hz hw hk
  Fm_inj _ hp _ hz _ hw hk := p1nc_lf_Nm_inj' H hp hz hw hk
  Fp_maps _ hp _ hz := p1nc_lf_Np_maps H hp hz
  Fm_maps _ hp _ hz := p1nc_lf_Nm_maps H hp hz
  compat _ hp ha _ hz := p1nc_lf_compat H hp ha hz
  H := h + 3 * M + 2
  H_pos := by have := H.h_pos; have := H.M_nonneg; linarith
  covP _ hp _ hw hor := p1nc_lf_covP H hp hw hor
  covM p hp ha w hw := by
    have hp' : p = (0, p.2) := Prod.ext ha rfl
    refine ⟨w, ⟨by have := H.M_nonneg; linarith, Or.inl ha⟩, 0, ?_⟩
    rw [hp', p1nc_lf_Nm_zero H hp.2]; simp

@[simp] lemma p1ncLfData_Fp (H : p1ncLfHyp ε V h b k1 k2 dp dm M) :
    (p1ncLfData H).Fp = p1ncLfNp k1 k2 dp := rfl

@[simp] lemma p1ncLfData_Fm (H : p1ncLfHyp ε V h b k1 k2 dp dm M) :
    (p1ncLfData H).Fm = p1ncLfNm k1 k2 dm := rfl

@[simp] lemma p1ncLfData_b (H : p1ncLfHyp ε V h b k1 k2 dp dm M) : (p1ncLfData H).b = b := rfl

end Data

end GWMemoir
