import GWMemoir.P1TCa6

/-!
# The parameters towards a chart at `D₁₂₃` and towards a corner chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73) and
Lemmas 3.14–3.17, for the transitions of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near an object with one node, a main
sphere and a ghost sphere with three marked points.

The source is given by its gluing parameter `a`, the points `1/W₀`, `1/W₁` of the main sphere and
the ghost marks `w`, in the coordinate `1/χ` (`GWMemoir.P1TCa6`), all `C^∞` functions on a normed
space near `z₀`, with `a(z₀) = 0`.

* **`p1tc1_par_T`**: the target ghost marks are `1/λ′, 0, 1/(λ′κ′)`; the solution is explicit;
* **`p1tc1_par_C`**: the target ghost marks are `1, c₂′, −ic₂′`; the value `q = C(0)` is the root of
  a quadratic equation with small quadratic coefficient.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Manifold
open Set Function Filter Metric Polyfold

noncomputable section

namespace GWMemoir

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {z₀ : Z}

/-- `P` as a function of `q`, `(W₀ − W₁)P = (1 + i) − (W₀ + iW₁)cq`. -/
def p1tcP (W₀ W₁ c q : ℂ) : ℂ :=
  ((1 + Complex.I) - (W₀ + Complex.I * W₁) * (c * q)) / (W₀ - W₁)

/-- `κ₂ = W₀(P + cq) − 1`. -/
def p1tcK (W₀ W₁ c q : ℂ) : ℂ := W₀ * (p1tcP W₀ W₁ c q + c * q) - 1

lemma p1tc_eqs {W₀ W₁ c q : ℂ} (h : W₀ ≠ W₁) :
    1 + p1tcK W₀ W₁ c q = W₀ * (p1tcP W₀ W₁ c q + c * q) ∧
      1 + Complex.I * p1tcK W₀ W₁ c q = W₁ * (Complex.I * p1tcP W₀ W₁ c q + c * q) := by
  have hd : W₀ - W₁ ≠ 0 := sub_ne_zero.2 h
  refine ⟨by rw [p1tcK]; ring, ?_⟩
  have hP : (W₀ - W₁) * p1tcP W₀ W₁ c q =
      (1 + Complex.I) - (W₀ + Complex.I * W₁) * (c * q) := by
    rw [p1tcP]; field_simp
  rw [p1tcK]
  linear_combination Complex.I * hP + (1 - W₁ * c * q) * Complex.I_sq

section Lin

variable {a W₀ W₁ q Q : Z → ℂ} (ha : p1ccSm a z₀) (h0 : p1ccSm W₀ z₀) (h1 : p1ccSm W₁ z₀)
  (hq : p1ccSm q z₀) (ha0 : a z₀ = 0) (hne : W₀ z₀ ≠ W₁ z₀)

include ha in
lemma p1tc_cs : p1ccSm (fun z => sdnl_cZ (a z)) z₀ :=
  p1ccSm.comp (f := a) (g := sdnl_cZ) (p1ccSm.of_contDiff sdnl_contDiff_cZ) ha

include ha h0 h1 hq hne in
/-- `P`, `κ₂` and `μ = κ₂c/P` are smooth. -/
lemma p1tc_PK_smooth (ha0 : a z₀ = 0) :
    p1ccSm (fun z => p1tcP (W₀ z) (W₁ z) (sdnl_cZ (a z)) (q z)) z₀ ∧
      p1ccSm (fun z => p1tcK (W₀ z) (W₁ z) (sdnl_cZ (a z)) (q z)) z₀ ∧
      p1tcP (W₀ z₀) (W₁ z₀) (sdnl_cZ (a z₀)) (q z₀) ≠ 0 ∧
      p1ccSm (fun z => p1tcK (W₀ z) (W₁ z) (sdnl_cZ (a z)) (q z) * sdnl_cZ (a z) /
        p1tcP (W₀ z) (W₁ z) (sdnl_cZ (a z)) (q z)) z₀ := by
  have hc := p1tc_cs ha
  have hcq := hc.mul hq
  have hPs : p1ccSm (fun z => p1tcP (W₀ z) (W₁ z) (sdnl_cZ (a z)) (q z)) z₀ :=
    ((p1ccSm.const _).sub ((h0.add ((p1ccSm.const _).mul h1)).mul hcq)).div (h0.sub h1)
      (sub_ne_zero.2 hne)
  have hKs : p1ccSm (fun z => p1tcK (W₀ z) (W₁ z) (sdnl_cZ (a z)) (q z)) z₀ :=
    (h0.mul (hPs.add hcq)).sub (p1ccSm.const _)
  have hP0 : p1tcP (W₀ z₀) (W₁ z₀) (sdnl_cZ (a z₀)) (q z₀) ≠ 0 := by
    rw [p1tcP, ha0, sdnl_cZ_zero, zero_mul, mul_zero, sub_zero]
    exact div_ne_zero p1tt_one_add_I (sub_ne_zero.2 hne)
  exact ⟨hPs, hKs, hP0, (hKs.mul hc).div hPs hP0⟩

include ha h0 h1 hq ha0 hne in
/-- The equations of `P1tcEq` near `z₀`. -/
lemma p1tc_eq_near (hQ : p1ccSm Q z₀) (hQ0 : Q z₀ ≠ 0) :
    ∀ᶠ z in 𝓝 z₀, P1tcEq (W₀ z) (W₁ z) (sdnl_cZ (a z))
      (p1tcP (W₀ z) (W₁ z) (sdnl_cZ (a z)) (q z)) (Q z)
      (p1tcK (W₀ z) (W₁ z) (sdnl_cZ (a z)) (q z)) (q z) := by
  obtain ⟨hPs, hKs, hP0, hμ⟩ := p1tc_PK_smooth ha h0 h1 hq hne ha0
  have hcq := (p1tc_cs ha).mul hq
  have e0 : sdnl_cZ (a z₀) * q z₀ = 0 := by rw [ha0, sdnl_cZ_zero, zero_mul]
  filter_upwards [hPs.cont.eventually_ne hP0, hQ.cont.eventually_ne hQ0,
    (hPs.add hcq).cont.eventually_ne (by rw [e0, add_zero]; exact hP0),
    (((p1ccSm.const Complex.I).mul hPs).add hcq).cont.eventually_ne
      (by rw [e0, add_zero]; exact mul_ne_zero Complex.I_ne_zero hP0),
    ((p1ccSm.const 1).sub (hq.mul hμ)).cont.eventually_ne (by
      simp only [ha0, sdnl_cZ_zero, mul_zero, zero_div, sub_zero]; exact one_ne_zero),
    (h0.sub h1).cont.eventually_ne (sub_ne_zero.2 hne)] with z f1 f2 f3 f4 f5 f6
  obtain ⟨g1, g2⟩ := p1tc_eqs (c := sdnl_cZ (a z)) (q := q z) (sub_ne_zero.1 f6)
  exact ⟨f1, f2, f3, f4, f5, g1, g2⟩

end Lin

/-! ## 1. Towards a chart at `D₁₂₃` -/

/-- **The parameters towards the ghost marks `1/λ′, 0, 1/(λ′κ′)`.** -/
theorem p1tc1_par_T {l' : ℂ} (hl' : l' ≠ 0) {a W₀ W₁ w₀ w₁ w₂ : Z → ℂ} (ha : p1ccSm a z₀)
    (h0 : p1ccSm W₀ z₀) (h1 : p1ccSm W₁ z₀) (hw₀ : p1ccSm w₀ z₀) (hw₁ : p1ccSm w₁ z₀)
    (hw₂ : p1ccSm w₂ z₀) (ha0 : a z₀ = 0) (hne : W₀ z₀ ≠ W₁ z₀) (h01 : w₀ z₀ ≠ w₁ z₀)
    (h21 : w₂ z₀ ≠ w₁ z₀) :
    ∃ (N : Set Z) (F : Z → ℂ × P1tcW) (κ' : Z → ℂ), IsOpen N ∧ z₀ ∈ N ∧ ContDiffOn ℝ ∞ F N ∧
      ContDiffOn ℝ ∞ κ' N ∧ F z₀ = ((0 : ℂ), (F z₀).2) ∧
      κ' z₀ = (w₀ z₀ - w₁ z₀) / (w₂ z₀ - w₁ z₀) ∧ ∀ z ∈ N,
        p1tcB (F z) = a z ∧ (a z = 0 ↔ (F z).1 = 0) ∧ F z ∈ p1ttLa p1tcK1 p1tcK2 ∧ κ' z ≠ 0 ∧
        p1tcD (F z) (pt 0) = p1ttU (W₀ z) ∧ p1tcD (F z) (pt 1) = p1ttU (W₁ z) ∧
        p1tcC (F z) (p1ttU (1 / l')) = p1ttU (w₀ z) ∧ p1tcC (F z) (p1ttU 0) = p1ttU (w₁ z) ∧
        p1tcC (F z) (p1ttU (1 / (l' * κ' z))) = p1ttU (w₂ z) := by
  obtain ⟨hPs, hKs, hP0, hμ⟩ := p1tc_PK_smooth ha h0 h1 hw₁ hne ha0
  set P : Z → ℂ := fun z => p1tcP (W₀ z) (W₁ z) (sdnl_cZ (a z)) (w₁ z) with hP
  set k : Z → ℂ := fun z => p1tcK (W₀ z) (W₁ z) (sdnl_cZ (a z)) (w₁ z) with hk
  set μ : Z → ℂ := fun z => k z * sdnl_cZ (a z) / P z with hμd
  have hμ0 : μ z₀ = 0 := by simp only [hμd, ha0, sdnl_cZ_zero, mul_zero, zero_div]
  set Q : Z → ℂ := fun z => (1 - μ z * w₀ z) / (l' * (w₀ z - w₁ z)) with hQd
  have hd0 : l' * (w₀ z₀ - w₁ z₀) ≠ 0 := mul_ne_zero hl' (sub_ne_zero.2 h01)
  have hQs : p1ccSm Q z₀ := ((p1ccSm.const 1).sub (hμ.mul hw₀)).div
    ((p1ccSm.const _).mul (hw₀.sub hw₁)) hd0
  have hQz : Q z₀ = 1 / (l' * (w₀ z₀ - w₁ z₀)) := by
    simp only [hQd]; rw [hμ0, zero_mul, sub_zero]
  have hQ0 : Q z₀ ≠ 0 := by rw [hQz]; exact one_div_ne_zero hd0
  set κ' : Z → ℂ := fun z => (1 - μ z * w₂ z) / (Q z * l' * (w₂ z - w₁ z)) with hκd
  have hd2 : Q z₀ * l' * (w₂ z₀ - w₁ z₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hQ0 hl') (sub_ne_zero.2 h21)
  have hκs : p1ccSm κ' z₀ := ((p1ccSm.const 1).sub (hμ.mul hw₂)).div
    ((hQs.mul (p1ccSm.const _)).mul (hw₂.sub hw₁)) hd2
  have hκz : κ' z₀ = (w₀ z₀ - w₁ z₀) / (w₂ z₀ - w₁ z₀) := by
    have e1 : w₀ z₀ - w₁ z₀ ≠ 0 := sub_ne_zero.2 h01
    have e2 : w₂ z₀ - w₁ z₀ ≠ 0 := sub_ne_zero.2 h21
    simp only [hκd]; rw [hμ0, zero_mul, sub_zero, hQz]
    field_simp
  have hκ0 : κ' z₀ ≠ 0 := by
    rw [hκz]; exact div_ne_zero (sub_ne_zero.2 h01) (sub_ne_zero.2 h21)
  obtain ⟨N, F, hNo, hzN, hF, hF0, H⟩ := p1tc1_germ ha hPs hQs hKs hw₁ ha0
    (p1tc_eq_near ha h0 h1 hw₁ ha0 hne hQs hQ0)
  obtain ⟨N', hN', hN'o, hzN'⟩ := _root_.eventually_nhds_iff.1 (hκs.and
    ((hκs.cont.eventually_ne hκ0).and ((hQs.cont.eventually_ne hQ0).and
      (((hw₀.sub hw₁).cont.eventually_ne (sub_ne_zero.2 h01)).and
        ((hw₂.sub hw₁).cont.eventually_ne (sub_ne_zero.2 h21))))))
  refine ⟨N ∩ N', F, κ', hNo.inter hN'o, ⟨hzN, hzN'⟩, hF.mono inter_subset_left,
    fun z hz => (hN' z hz.2).1.contDiffWithinAt, hF0, hκz, fun z hz => ?_⟩
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := H z hz.1
  obtain ⟨-, g1, g2, g3, g4⟩ := hN' z hz.2
  refine ⟨f1, f2, f3, g1, f4, f5, f6 _ _ ?_, f6 _ _ ?_, f6 _ _ ?_⟩
  · change 1 / l' * (1 - μ z * w₀ z) = Q z * (w₀ z - w₁ z)
    simp only [hQd]
    field_simp
  · rw [zero_mul, sub_self, mul_zero]
  · change 1 / (l' * κ' z) * (1 - μ z * w₂ z) = Q z * (w₂ z - w₁ z)
    have e : κ' z * (Q z * l' * (w₂ z - w₁ z)) = 1 - μ z * w₂ z := by
      simp only [hκd]
      exact div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero g2 hl') g4)
    rw [← e]
    field_simp

/-! ## 2. Towards a corner chart -/

/-- **The parameters towards the ghost marks `1, c₂′, −ic₂′`**; at `z₀` the marks
`w_s, w_i, w_j` are distinct and `w_s ≠ (w_j + iw_i)/(1 + i)`, the point which
corresponds to `u = 0`. -/
theorem p1tc1_par_C {a W₀ W₁ ws wi wj : Z → ℂ} (ha : p1ccSm a z₀)
    (h0 : p1ccSm W₀ z₀) (h1 : p1ccSm W₁ z₀) (hws : p1ccSm ws z₀) (hwi : p1ccSm wi z₀)
    (hwj : p1ccSm wj z₀) (ha0 : a z₀ = 0) (hne : W₀ z₀ ≠ W₁ z₀) (hij : wi z₀ ≠ wj z₀)
    (hsq : (1 + Complex.I) * ws z₀ ≠ wj z₀ + Complex.I * wi z₀) :
    ∃ (N : Set Z) (F : Z → ℂ × P1tcW) (c₂ : Z → ℂ), IsOpen N ∧ z₀ ∈ N ∧ ContDiffOn ℝ ∞ F N ∧
      ContDiffOn ℝ ∞ c₂ N ∧ F z₀ = ((0 : ℂ), (F z₀).2) ∧
      ∀ z ∈ N,
        p1tcB (F z) = a z ∧ (a z = 0 ↔ (F z).1 = 0) ∧ F z ∈ p1ttLa p1tcK1 p1tcK2 ∧ c₂ z ≠ 0 ∧
        p1tcD (F z) (pt 0) = p1ttU (W₀ z) ∧ p1tcD (F z) (pt 1) = p1ttU (W₁ z) ∧
        p1tcC (F z) (p1ttU 1) = p1ttU (ws z) ∧ p1tcC (F z) (p1ttU (c₂ z)) = p1ttU (wi z) ∧
        p1tcC (F z) (p1ttU (-Complex.I * c₂ z)) = p1ttU (wj z) := by
  have hI := p1tt_one_add_I
  have hc := p1tc_cs ha
  -- the quadratic equation for `q`
  set s : Z → ℂ := fun z => (wj z + Complex.I * wi z) / (1 + Complex.I) with hs
  set A : Z → ℂ := fun z => W₀ z + Complex.I * W₁ z with hA
  set K : Z → ℂ := fun z => Complex.I * W₀ z + W₁ z with hK
  set R : Z → ℂ := fun z => (1 + Complex.I) * (W₀ z * W₁ z) with hR
  set T : Z → ℂ := fun z => wi z + Complex.I * wj z with hT
  set Y : Z → ℂ := fun z => (1 + Complex.I) * (wi z * wj z) with hY
  set S : Z → ℂ := fun z => wj z + Complex.I * wi z with hS
  have hSs : p1ccSm S z₀ := hwj.add ((p1ccSm.const _).mul hwi)
  have hss : p1ccSm s z₀ := hSs.div (p1ccSm.const _) hI
  have hAs : p1ccSm A z₀ := h0.add ((p1ccSm.const _).mul h1)
  have hKs : p1ccSm K z₀ := ((p1ccSm.const _).mul h0).add h1
  have hRs : p1ccSm R z₀ := (p1ccSm.const _).mul (h0.mul h1)
  have hTs : p1ccSm T z₀ := hwi.add ((p1ccSm.const _).mul hwj)
  have hYs : p1ccSm Y z₀ := (p1ccSm.const _).mul (hwi.mul hwj)
  set c : Z → ℂ := fun z => sdnl_cZ (a z) with hcd
  have hc0 : c z₀ = 0 := by simp only [hcd, ha0, sdnl_cZ_zero]
  set α : Z → ℂ := fun z => c z * ((1 + Complex.I) * A z - c z * (R z * T z)) with hα
  set b : Z → ℂ := fun z => c z * (K z * T z - A z * S z + c z * (R z * Y z)) -
    (1 + Complex.I) ^ 2 with hb
  set γ : Z → ℂ := fun z => (1 + Complex.I) * S z - c z * (K z * Y z) with hγ
  have hαs : p1ccSm α z₀ := hc.mul (((p1ccSm.const _).mul hAs).sub (hc.mul (hRs.mul hTs)))
  have hbs : p1ccSm b z₀ := (hc.mul (((hKs.mul hTs).sub (hAs.mul hSs)).add
    (hc.mul (hRs.mul hYs)))).sub (p1ccSm.const _)
  have hγs : p1ccSm γ z₀ := ((p1ccSm.const _).mul hSs).sub (hc.mul (hKs.mul hYs))
  have hsS : ∀ z, (1 + Complex.I) * s z = S z := fun z => mul_div_cancel₀ _ hI
  obtain ⟨e, hes, he0, heq⟩ := p1cc_quad_root (qa := α) (qb := fun z => 2 * (α z * s z) + b z)
    (qc := fun z => α z * s z ^ 2 + b z * s z + γ z) hαs
    (((p1ccSm.const 2).mul (hαs.mul hss)).add hbs)
    (((hαs.mul hss.sq).add (hbs.mul hss)).add hγs)
    (by simp only [hα, hb, hc0, zero_mul, mul_zero, zero_sub, zero_add]
        exact neg_ne_zero.2 (pow_ne_zero 2 hI))
    (by simp only [hα, hb, hγ, hc0, zero_mul, zero_sub, zero_add, sub_zero]
        rw [← hsS]; ring)
  set q : Z → ℂ := fun z => s z + e z with hq
  have hqs : p1ccSm q z₀ := hss.add hes
  have hq0 : (1 + Complex.I) * q z₀ = S z₀ := by simp only [hq]; rw [he0, add_zero, hsS]
  have hqeq : ∀ᶠ z in 𝓝 z₀, α z * q z ^ 2 + b z * q z + γ z = 0 := by
    filter_upwards [heq] with z hz
    simp only [hq]
    linear_combination hz
  obtain ⟨hPs, hks, hP0, hμ⟩ := p1tc_PK_smooth ha h0 h1 hqs hne ha0
  set P : Z → ℂ := fun z => p1tcP (W₀ z) (W₁ z) (c z) (q z) with hP
  set k : Z → ℂ := fun z => p1tcK (W₀ z) (W₁ z) (c z) (q z) with hk
  set μ : Z → ℂ := fun z => k z * c z / P z with hμd
  have hμ0 : μ z₀ = 0 := by simp only [hμd, hc0, mul_zero, zero_div]
  -- the numbers `Q` and `c₂′`
  have hsq' : ws z₀ - q z₀ ≠ 0 := fun h => hsq (by
    rw [sub_eq_zero.1 h]; exact hq0)
  have hiq : wi z₀ - q z₀ ≠ 0 := fun h => hij (by
    have h1 : wi z₀ = q z₀ := sub_eq_zero.1 h
    have h2 : (1 + Complex.I) * wi z₀ = wj z₀ + Complex.I * wi z₀ := by rw [h1, hq0, ← h1]
    linear_combination h2)
  set Q : Z → ℂ := fun z => (1 - μ z * ws z) / (ws z - q z) with hQd
  have hQs : p1ccSm Q z₀ := ((p1ccSm.const 1).sub (hμ.mul hws)).div (hws.sub hqs) hsq'
  have hQz : Q z₀ = 1 / (ws z₀ - q z₀) := by simp only [hQd]; rw [hμ0, zero_mul, sub_zero]
  have hQ0 : Q z₀ ≠ 0 := by rw [hQz]; exact one_div_ne_zero hsq'
  have hdi : ∀ {w : Z → ℂ}, p1ccSm w z₀ → p1ccSm (fun z => 1 - μ z * w z) z₀ := fun hw =>
    (p1ccSm.const 1).sub (hμ.mul hw)
  have hdi0 : ∀ w : Z → ℂ, 1 - μ z₀ * w z₀ ≠ 0 := fun w => by
    rw [hμ0, zero_mul, sub_zero]; exact one_ne_zero
  set c₂ : Z → ℂ := fun z => Q z * (wi z - q z) / (1 - μ z * wi z) with hc₂
  have hc₂s : p1ccSm c₂ z₀ := (hQs.mul (hwi.sub hqs)).div (hdi hwi) (hdi0 wi)
  have hc₂0 : c₂ z₀ ≠ 0 := div_ne_zero (mul_ne_zero hQ0 hiq) (hdi0 wi)
  obtain ⟨N, F, hNo, hzN, hF, hF0, H⟩ := p1tc1_germ ha hPs hQs hks hqs ha0
    (p1tc_eq_near ha h0 h1 hqs ha0 hne hQs hQ0)
  obtain ⟨N', hN', hN'o, hzN'⟩ := _root_.eventually_nhds_iff.1 ((hc₂s.and
    ((hc₂s.cont.eventually_ne hc₂0).and (hPs.cont.eventually_ne hP0))).and
      ((((hws.sub hqs).cont.eventually_ne hsq').and
        ((hdi hwi).cont.eventually_ne (hdi0 wi))).and
        (((h0.sub h1).cont.eventually_ne (sub_ne_zero.2 hne)).and hqeq)))
  refine ⟨N ∩ N', F, c₂, hNo.inter hN'o, ⟨hzN, hzN'⟩, hF.mono inter_subset_left,
    fun z hz => (hN' z hz.2).1.1.contDiffWithinAt, hF0, fun z hz => ?_⟩
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := H z hz.1
  obtain ⟨⟨-, g1, g2⟩, ⟨g3, g4⟩, g5, g6⟩ := hN' z hz.2
  have hc2e : c₂ z * (1 - μ z * wi z) = Q z * (wi z - q z) := div_mul_cancel₀ _ g4
  refine ⟨f1, f2, f3, g1, f4, f5, f6 _ _ ?_, f6 _ _ hc2e, f6 _ _ ?_⟩
  · change 1 * (1 - μ z * ws z) = Q z * (ws z - q z)
    rw [one_mul]
    exact (div_mul_cancel₀ _ g3).symm
  · change -Complex.I * c₂ z * (1 - μ z * wj z) = Q z * (wj z - q z)
    -- the quadratic equation in the form `(w_j − q)(1 − μw_i) + i(w_i − q)(1 − μw_j) = 0`
    have hPe : (W₀ z - W₁ z) * P z = (1 + Complex.I) - A z * (c z * q z) :=
      mul_div_cancel₀ _ g5
    have hke : (W₀ z - W₁ z) * k z = K z - R z * (c z * q z) := by
      have : k z = W₀ z * (P z + c z * q z) - 1 := rfl
      rw [this]
      simp only [hK, hR, hA] at hPe ⊢
      linear_combination W₀ z * hPe
    have hμe : μ z * P z = k z * c z := div_mul_cancel₀ _ g2
    have key : (W₀ z - W₁ z) * P z * ((wj z - q z) * (1 - μ z * wi z) +
        Complex.I * (wi z - q z) * (1 - μ z * wj z)) = 0 := by
      have e1 : (W₀ z - W₁ z) * P z * ((wj z - q z) * (1 - μ z * wi z) +
          Complex.I * (wi z - q z) * (1 - μ z * wj z)) =
          (W₀ z - W₁ z) * P z * (S z - (1 + Complex.I) * q z) -
            c z * ((W₀ z - W₁ z) * k z) * (Y z - T z * q z) := by
        simp only [hS, hY, hT]
        linear_combination (W₀ z - W₁ z) * (-(wi z * (wj z - q z)) -
          Complex.I * wj z * (wi z - q z)) * hμe
      rw [e1, hPe, hke]
      simp only [hα, hb, hγ] at g6
      linear_combination g6
    have key' := (mul_eq_zero.1 key).resolve_left (mul_ne_zero g5 g2)
    have h7 : (1 - μ z * wi z) *
        (-Complex.I * c₂ z * (1 - μ z * wj z) - Q z * (wj z - q z)) = 0 := by
      linear_combination (-Complex.I) * (1 - μ z * wj z) * hc2e - Q z * key'
    exact sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left g4)

end GWMemoir
