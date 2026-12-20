import GWMemoir.P1Inp31

/-!
# The parameter at `D₁₂₃` of a corner configuration

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the charts at `D₁₂₃`
and the corner charts), Lemmas 3.14–3.17, for Theorem 1.12 (three marked points, degree 1:
compactness).

A parameter `z = (q, a₁, a₂)` of a corner with anchors `(e_i, e_j)` and label `τ_m` has the
configuration `p(z) = (p1cptCP m)⁻¹ (M_Q(χ⁻¹ c₁), M_Q(χ⁻¹(c₁c₂)), M_Q(χ⁻¹(-i c₁c₂)))`,
`Q = (e_i, e_j, q)`, `c_k = c(a_k)` (`GWMemoir.p1cmCTrip`).  In the chart `χ` its three values
are `c₁ ξ₀, c₁ η, c₁ ξ₂` with `(ξ₀, η, ξ₂)` = `(1, -i c₂, c₂)`, `(c₂, 1, -i c₂)`,
`(c₂, -i c₂, 1)` for `m = 0, 1, 2` (`GWMemoir.p1inzXi`).

The configuration is read by `T_λ` with the same anchors at the middle value
`q' = M_Q(χ⁻¹ y)`, `y = c₁ η`.  The map `M_{Q'}⁻¹ M_Q` fixes `e₀`, `e₁` and sends `χ⁻¹ y` to
`e₂`; in `χ` it is `H_y(x) = (x - y)/(1 - y(1 - i + i x))` (**`p1inz_frame`**, from the
uniqueness of Möbius maps through three points: `χ(e₀) = 1`, `χ(e₁) = i`).  So `p(z)` is the
configuration of `T_λ` at

* `q' = M_Q(χ⁻¹(c₁ η))`,
* `a' = c⁻¹(λ u₀)`, `u₀ = H_y(c₁ ξ₀) = c₁(ξ₀ - η)/D₀`,
* `κ' = ((ξ₀ - η)/(ξ₂ - η)) · (D₂/D₀)`, `D_k = 1 - y(1 - i + i c₁ ξ_k)`

(`GWMemoir.p1inzPar`, **`p1inz_cfg`** for `a₁ ≠ 0`).  The factor `(ξ₀ - η)/(ξ₂ - η)` is the
ghost coordinate `κ_m(c₂)` of the corner (`p1inz_kr_eq`), and at `a₁ = 0` the parameter is
`(q, 0, κ_m(c(a₂)))` (`p1inz_par_zero`).  It depends continuously on `z` at every
`(q₀, 0, a₂)` with `a₂ ≠ 0` (**`continuousAt_p1inzPar`**), and lies in the domain of `T_λ`
near it when `κ_m(c(a₂)) ∈ Λ_λ` (**`p1inz_eventually_TDom`**).

## Main results

* `p1inzDen`, `p1inzH`, **`p1inz_frame`**: the change of the third point of the frame;
* `p1inzXi`, `p1inzQ`, `p1inzU`, `p1inzK`, `p1inzPar`: the parameter at `D₁₂₃`;
* `p1inz_kr_eq`, `p1inz_par_zero`, **`continuousAt_p1inzPar`**, **`p1inz_eventually_TDom`**;
* **`p1inz_cfg`**: for `a₁ ≠ 0` the configuration of `T_λ` at the parameter is `p(z)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. The change of the third point of a frame -/

/-- The denominator `1 - y(1 - i + i x)` of `H_y`. -/
def p1inzDen (y x : ℂ) : ℂ := 1 - y * (1 - Complex.I + Complex.I * x)

/-- **The Möbius map `H_y`** fixing `1 = χ(e₀)`, `i = χ(e₁)` with `H_y(y) = 0`:
`H_y(x) = (x - y)/(1 - y(1 - i + i x))`. -/
def p1inzH (y x : ℂ) : ℂ := (x - y) / p1inzDen y x

lemma p1inz_norm_one_sub_I : ‖(1 - Complex.I : ℂ)‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, Complex.norm_I]; norm_num

/-- `D(y, x) ≠ 0` for `|y|, |x| < 1/4`. -/
lemma p1inzDen_ne {y x : ℂ} (hy : ‖y‖ < 1 / 4) (hx : ‖x‖ < 1 / 4) : p1inzDen y x ≠ 0 := by
  intro h
  have e : y * (1 - Complex.I + Complex.I * x) = 1 := by
    rw [p1inzDen] at h; linear_combination -h
  have h1 : ‖1 - Complex.I + Complex.I * x‖ ≤ 9 / 4 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    linarith [p1inz_norm_one_sub_I]
  have h2 := congrArg norm e
  rw [norm_mul, norm_one] at h2
  nlinarith [norm_nonneg y, norm_nonneg (1 - Complex.I + Complex.I * x)]

lemma p1inz_ne_of_small {w w' : ℂ} (hw : ‖w‖ < 1 / 4) (hw' : ‖w'‖ = 1) : w ≠ w' := by
  rintro rfl; linarith

/-- **The change of the third point of a frame**: for `(A, B, q) ∈ Conf₃`, `0 < |y| < 1/4`
and `q' = M_{(A, B, q)}(χ⁻¹ y)`, `(A, B, q') ∈ Conf₃` and
`M_{(A, B, q')}(χ⁻¹ H_y(x)) = M_{(A, B, q)}(χ⁻¹ x)` whenever `D(y, x) ≠ 0`. -/
theorem p1inz_frame {A B q : S2} (hQ : (A, B, q) ∈ p1Conf3) {y : ℂ} (hy0 : y ≠ 0)
    (hy : ‖y‖ < 1 / 4) :
    (A, B, p1cfMob (A, B, q) (nodeU_chart.symm y)) ∈ p1Conf3 ∧
      ∀ x : ℂ, p1inzDen y x ≠ 0 →
        p1cfMob (A, B, p1cfMob (A, B, q) (nodeU_chart.symm y)) (nodeU_chart.symm (p1inzH y x)) =
          p1cfMob (A, B, q) (nodeU_chart.symm x) := by
  set Q : S2 × S2 × S2 := (A, B, q) with hQd
  set q' := p1cfMob Q (nodeU_chart.symm y) with hq'
  have hpt := p1cpt_mob_pt Q hQ
  have hinj := p1cpt_mob_injective hQ
  have hy1 : y ≠ 1 := p1inz_ne_of_small hy norm_one
  have hyI : y ≠ Complex.I := p1inz_ne_of_small hy Complex.norm_I
  have h0y : (pt 0 : S2) ≠ nodeU_chart.symm y := fun e => hy1 (by
    rw [← nodeSa_chi_chi_symm y, ← e, nodeU_chart_pt0])
  have h1y : (pt 1 : S2) ≠ nodeU_chart.symm y := fun e => hyI (by
    rw [← nodeSa_chi_chi_symm y, ← e, nodeU_chart_pt1])
  have hQ' : (A, B, q') ∈ p1Conf3 := by
    refine ⟨hQ.1, fun e => h0y (hinj ?_), fun e => h1y (hinj ?_)⟩
    · rw [hpt.1]; exact e
    · rw [hpt.2.1]; exact e
  refine ⟨hQ', fun x hx => ?_⟩
  -- the Möbius map `H_y` as an automorphism
  have hr : -Complex.I * y ≠ 0 := mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hy0
  have hd : 1 * (1 - y + Complex.I * y) - -y * (-Complex.I * y) ≠ 0 := by
    have e : 1 * (1 - y + Complex.I * y) - -y * (-Complex.I * y) = p1inzDen y y := by
      simp only [p1inzDen]; ring
    rw [e]; exact p1inzDen_ne hy hy
  set H := p1tsMobAut hr hd with hH
  have hden : ∀ w : ℂ, p1inzDen y w ≠ 0 →
      nodeU_chart (nodeU_chart.symm w) ≠ -(1 - y + Complex.I * y) / (-Complex.I * y) := by
    intro w hw e
    rw [nodeSa_chi_chi_symm] at e
    apply hw
    have e' : -Complex.I * y * w = -(1 - y + Complex.I * y) := by
      rw [e]; field_simp
    simp only [p1inzDen]
    linear_combination e'
  have hHx : ∀ w : ℂ, p1inzDen y w ≠ 0 →
      H.φ (nodeU_chart.symm w) = nodeU_chart.symm (p1inzH y w) := by
    intro w hw
    change nodeSaMfd_mob 1 (-y) (-Complex.I * y) (1 - y + Complex.I * y) _ = _
    rw [nodeSaMfd_mob_of (nodeSa_chi_symm_ne w) (hden w hw), nodeSa_chi_chi_symm]
    congr 1
    simp only [nodeSaMfd_F, p1inzH, p1inzDen]
    congr 1 <;> ring
  -- the two automorphisms agree at `e₀`, `e₁`, `χ⁻¹ y`
  set Φ₁ := p1MobAut ⟨Q, hQ⟩ with hΦ₁
  set Φ₂ := p1MAutComp H (p1MobAut ⟨(A, B, q'), hQ'⟩) with hΦ₂
  have hD1 : p1inzDen y 1 ≠ 0 := by
    intro e; apply hy1; simp only [p1inzDen] at e; linear_combination -e
  have hDI : p1inzDen y Complex.I ≠ 0 := by
    intro e
    have e' : 1 + Complex.I * y = 0 := by
      simp only [p1inzDen] at e; linear_combination e + y * Complex.I_sq
    have h1 : ‖Complex.I * y‖ < 1 := by
      rw [norm_mul, Complex.norm_I, one_mul]; linarith
    have e'' : Complex.I * y = -1 := by linear_combination e'
    rw [e'', norm_neg, norm_one] at h1
    exact lt_irrefl _ h1
  have hDy : p1inzDen y y ≠ 0 := p1inzDen_ne hy hy
  have hH0 : H.φ (pt 0) = pt 0 := by
    rw [← nodeSa_chi_symm_one, hHx 1 hD1]
    congr 1
    rw [p1inzH, div_eq_one_iff_eq hD1]
    simp only [p1inzDen]; ring
  have hH1 : H.φ (pt 1) = pt 1 := by
    rw [← nodeSa_chi_symm_I, hHx _ hDI]
    congr 1
    rw [p1inzH, div_eq_iff hDI]
    simp only [p1inzDen]
    linear_combination (-y + Complex.I * y) * Complex.I_sq
  have hHy : H.φ (nodeU_chart.symm y) = pt 2 := by
    rw [hHx y hDy, p1inzH, sub_self, zero_div, nodeSa_chi_symm_zero]
  have hpt' := p1cpt_mob_pt _ hQ'
  have hT : (pt 0, pt 1, nodeU_chart.symm y) ∈ p1Conf3 :=
    ⟨fun e => absurd (pt_injective e) (by decide), h0y, h1y⟩
  have hΦ : Φ₁.φ = Φ₂.φ := by
    refine p1iny_holAut_eq Φ₁ Φ₂ ⟨_, hT⟩ fun k => ?_
    change p1Mob ⟨Q, hQ⟩ (p1Pt ⟨_, hT⟩ k) = p1Mob ⟨(A, B, q'), hQ'⟩ (H.φ (p1Pt ⟨_, hT⟩ k))
    rw [← p1cfMob_of hQ, ← p1cfMob_of hQ']
    fin_cases k
    · change p1cfMob Q (pt 0) = p1cfMob (A, B, q') (H.φ (pt 0))
      rw [hH0, hpt.1, hpt'.1]
    · change p1cfMob Q (pt 1) = p1cfMob (A, B, q') (H.φ (pt 1))
      rw [hH1, hpt.2.1, hpt'.2.1]
    · change p1cfMob Q (nodeU_chart.symm y) = p1cfMob (A, B, q') (H.φ (nodeU_chart.symm y))
      rw [hHy, hpt'.2.2]
  have e := congrFun hΦ (nodeU_chart.symm x)
  change p1Mob ⟨Q, hQ⟩ _ = p1Mob ⟨(A, B, q'), hQ'⟩ (H.φ _) at e
  rw [← p1cfMob_of hQ, ← p1cfMob_of hQ', hHx x hx] at e
  exact e.symm

/-! ## 2. The parameter at `D₁₂₃` -/

/-- **The values of the corner `τ_m` divided by `c₁`**, in the order of `(p1cptCP m)⁻¹`:
`(1, -i c, c)`, `(c, 1, -i c)`, `(c, -i c, 1)` for `m = 0, 1, 2`. -/
def p1inzXi : Fin 3 → ℂ → ℂ × ℂ × ℂ
  | 0, c => (1, -Complex.I * c, c)
  | 1, c => (c, 1, -Complex.I * c)
  | 2, c => (c, -Complex.I * c, 1)

lemma continuous_p1inzXi (m : Fin 3) : Continuous (p1inzXi m) := by
  fin_cases m
  · exact continuous_const.prodMk ((continuous_const.mul continuous_id).prodMk continuous_id)
  · exact continuous_id.prodMk (continuous_const.prodMk (continuous_const.mul continuous_id))
  · exact continuous_id.prodMk ((continuous_const.mul continuous_id).prodMk continuous_const)

/-- The values `ξ₀, η, ξ₂` have norm at most `1` for `|c| < 1/4`. -/
lemma p1inzXi_norm (m : Fin 3) {c : ℂ} (hc : ‖c‖ < 1 / 4) :
    ‖(p1inzXi m c).1‖ ≤ 1 ∧ ‖(p1inzXi m c).2.1‖ ≤ 1 ∧ ‖(p1inzXi m c).2.2‖ ≤ 1 := by
  have h1 : ‖-Complex.I * c‖ ≤ 1 := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; linarith
  have h2 : ‖c‖ ≤ 1 := by linarith
  fin_cases m
  · exact ⟨norm_one.le, h1, h2⟩
  · exact ⟨h2, norm_one.le, h1⟩
  · exact ⟨h2, h1, norm_one.le⟩

/-- `η ≠ 0`, `ξ₀ ≠ η`, `ξ₂ ≠ η` for `0 < |c| < 1/4`. -/
lemma p1inzXi_ne (m : Fin 3) {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1 / 4) :
    (p1inzXi m c).2.1 ≠ 0 ∧ (p1inzXi m c).1 - (p1inzXi m c).2.1 ≠ 0 ∧
      (p1inzXi m c).2.2 - (p1inzXi m c).2.1 ≠ 0 := by
  have hIc : ‖Complex.I * c‖ < 1 / 4 := by rw [norm_mul, Complex.norm_I, one_mul]; exact hc
  have hI0 : -Complex.I * c ≠ 0 := mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hc0
  have h1 : (1 : ℂ) + Complex.I * c ≠ 0 := by
    intro e
    have e' : Complex.I * c = -1 := by linear_combination e
    rw [e', norm_neg, norm_one] at hIc; norm_num at hIc
  have h2 : c + Complex.I * c ≠ 0 := by
    rw [show c + Complex.I * c = (1 + Complex.I) * c by ring]
    exact mul_ne_zero p1inv_one_add_I_ne hc0
  have h3 : c - 1 ≠ 0 := sub_ne_zero.2 (p1inz_ne_of_small hc norm_one)
  fin_cases m
  · refine ⟨hI0, ?_, ?_⟩
    · change (1 : ℂ) - -Complex.I * c ≠ 0
      rw [show (1 : ℂ) - -Complex.I * c = 1 + Complex.I * c by ring]; exact h1
    · change c - -Complex.I * c ≠ 0
      rw [show c - -Complex.I * c = c + Complex.I * c by ring]; exact h2
  · refine ⟨one_ne_zero, h3, ?_⟩
    change -Complex.I * c - 1 ≠ 0
    rw [show -Complex.I * c - 1 = -(1 + Complex.I * c) by ring]; exact neg_ne_zero.2 h1
  · refine ⟨hI0, ?_, ?_⟩
    · change c - -Complex.I * c ≠ 0
      rw [show c - -Complex.I * c = c + Complex.I * c by ring]; exact h2
    · change (1 : ℂ) - -Complex.I * c ≠ 0
      rw [show (1 : ℂ) - -Complex.I * c = 1 + Complex.I * c by ring]; exact h1

/-- **The ghost factor** `(ξ₀ - η)/(ξ₂ - η)`. -/
def p1inzKr (m : Fin 3) (c : ℂ) : ℂ :=
  ((p1inzXi m c).1 - (p1inzXi m c).2.1) / ((p1inzXi m c).2.2 - (p1inzXi m c).2.1)

/-- **The ghost factor is the ghost coordinate of the corner**: `κ_m(c(a₂))` for `a₂ ≠ 0`. -/
lemma p1inz_kr_eq (m : Fin 3) {a₂ : ℂ} (ha : a₂ ≠ 0) :
    p1inzKr m (nodeDef212_cc a₂) = p1clsKap m a₂ := by
  rw [nodeDef212_cc_of_ne ha]
  set c := nodeSa_c a₂
  fin_cases m
  · change ((1 : ℂ) - -Complex.I * c) / (c - -Complex.I * c) = p1cmKap0 c
    rw [p1cmKap0, show (1 : ℂ) - -Complex.I * c = 1 + Complex.I * c by ring,
      show c - -Complex.I * c = (1 + Complex.I) * c by ring]
  · change (c - 1) / (-Complex.I * c - 1) = p1cmKap c
    rw [p1cmKap, show c - 1 = -(1 - c) by ring,
      show -Complex.I * c - 1 = -(1 + Complex.I * c) by ring, neg_div_neg_eq]
  · change (c - -Complex.I * c) / (1 - -Complex.I * c) = p1cmKap2 c
    rw [p1cmKap2, show c - -Complex.I * c = (1 + Complex.I) * c by ring,
      show (1 : ℂ) - -Complex.I * c = 1 + Complex.I * c by ring]

variable (m i j : Fin 3) (l : ℂ)

/-- The point `y = c₁ η` of the middle value. -/
def p1inzY (z : S2 × ℂ × ℂ) : ℂ := nodeDef212_cc z.2.1 * (p1inzXi m (nodeDef212_cc z.2.2)).2.1

/-- **The middle value** `q' = M_Q(χ⁻¹(c₁ η))`, `Q = (e_i, e_j, q)`. -/
def p1inzQ (z : S2 × ℂ × ℂ) : S2 := p1cfMob (pt i, pt j, z.1) (nodeU_chart.symm (p1inzY m z))

/-- **The first value in the frame of `q'`**: `u₀ = c₁ (ξ₀ - η)/D(y, c₁ ξ₀)`. -/
def p1inzU (z : S2 × ℂ × ℂ) : ℂ :=
  nodeDef212_cc z.2.1 * ((p1inzXi m (nodeDef212_cc z.2.2)).1 -
      (p1inzXi m (nodeDef212_cc z.2.2)).2.1) /
    p1inzDen (p1inzY m z) (nodeDef212_cc z.2.1 * (p1inzXi m (nodeDef212_cc z.2.2)).1)

/-- **The cross-ratio at `D₁₂₃`**: `κ' = κ_m(c₂) · D(y, c₁ ξ₂)/D(y, c₁ ξ₀)`. -/
def p1inzK (z : S2 × ℂ × ℂ) : ℂ :=
  p1inzKr m (nodeDef212_cc z.2.2) *
    (p1inzDen (p1inzY m z) (nodeDef212_cc z.2.1 * (p1inzXi m (nodeDef212_cc z.2.2)).2.2) /
      p1inzDen (p1inzY m z) (nodeDef212_cc z.2.1 * (p1inzXi m (nodeDef212_cc z.2.2)).1))

/-- **The parameter at `D₁₂₃` of a corner parameter**: `(q', c⁻¹(λ u₀), κ')`. -/
def p1inzPar (z : S2 × ℂ × ℂ) : S2 × ℂ × ℂ :=
  (p1inzQ m i j z, nodeDef212_ccInv (l * p1inzU m z), p1inzK m z)

variable {m i j l}

/-- **At `a₁ = 0` the parameter is `(q, 0, κ_m(c₂))`.** -/
theorem p1inz_par_zero {q : S2} (hQ : (pt i, pt j, q) ∈ p1Conf3) (a₂ : ℂ) :
    p1inzPar m i j l (q, 0, a₂) = (q, 0, p1inzKr m (nodeDef212_cc a₂)) := by
  have hY : p1inzY m (q, 0, a₂) = 0 := by
    simp only [p1inzY, nodeDef212_cc_zero, zero_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change p1cfMob (pt i, pt j, q) (nodeU_chart.symm (p1inzY m (q, 0, a₂))) = q
    rw [hY, nodeSa_chi_symm_zero]; exact (p1cpt_mob_pt _ hQ).2.2
  · change nodeDef212_ccInv (l * p1inzU m (q, 0, a₂)) = 0
    simp only [p1inzU, nodeDef212_cc_zero, zero_mul, zero_div, mul_zero, p1cpt_ccInv_zero]
  · change p1inzKr m (nodeDef212_cc a₂) * (p1inzDen (p1inzY m (q, 0, a₂)) _ /
      p1inzDen (p1inzY m (q, 0, a₂)) _) = _
    simp only [hY, p1inzDen, zero_mul, sub_zero, div_one, mul_one]

lemma p1inz_continuous_c1 : Continuous fun z : S2 × ℂ × ℂ => nodeDef212_cc z.2.1 :=
  nodeDef212_continuous_cc.comp (continuous_fst.comp continuous_snd)

lemma p1inz_continuous_xi (m : Fin 3) :
    Continuous fun z : S2 × ℂ × ℂ => p1inzXi m (nodeDef212_cc z.2.2) :=
  (continuous_p1inzXi m).comp (nodeDef212_continuous_cc.comp (continuous_snd.comp continuous_snd))

lemma p1inz_continuous_Y (m : Fin 3) : Continuous (p1inzY m) :=
  p1inz_continuous_c1.mul (continuous_fst.comp (continuous_snd.comp (p1inz_continuous_xi m)))

lemma p1inz_continuous_den {f g : S2 × ℂ × ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => p1inzDen (f z) (g z) :=
  continuous_const.sub (hf.mul (continuous_const.add (continuous_const.mul hg)))

lemma p1inz_den_zero (x : ℂ) : p1inzDen 0 x = 1 := by simp [p1inzDen]

/-- **The parameter is continuous at `(q₀, 0, a₂)`** for `(e_i, e_j, q₀) ∈ Conf₃` and
`0 < |a₂| < 1/2`. -/
theorem continuousAt_p1inzPar {q₀ : S2} (hQ : (pt i, pt j, q₀) ∈ p1Conf3) {a₂ : ℂ}
    (ha0 : a₂ ≠ 0) (ha : ‖a₂‖ < 1 / 2) : ContinuousAt (p1inzPar m i j l) (q₀, 0, a₂) := by
  have hc1 := p1inz_continuous_c1
  have hX := p1inz_continuous_xi m
  have hY := p1inz_continuous_Y m
  have hX0 : Continuous fun z : S2 × ℂ × ℂ => (p1inzXi m (nodeDef212_cc z.2.2)).1 :=
    continuous_fst.comp hX
  have hX1 : Continuous fun z : S2 × ℂ × ℂ => (p1inzXi m (nodeDef212_cc z.2.2)).2.1 :=
    continuous_fst.comp (continuous_snd.comp hX)
  have hX2 : Continuous fun z : S2 × ℂ × ℂ => (p1inzXi m (nodeDef212_cc z.2.2)).2.2 :=
    continuous_snd.comp (continuous_snd.comp hX)
  have hD0 : Continuous fun z : S2 × ℂ × ℂ =>
      p1inzDen (p1inzY m z) (nodeDef212_cc z.2.1 * (p1inzXi m (nodeDef212_cc z.2.2)).1) :=
    p1inz_continuous_den hY (hc1.mul hX0)
  have hD2 : Continuous fun z : S2 × ℂ × ℂ =>
      p1inzDen (p1inzY m z) (nodeDef212_cc z.2.1 * (p1inzXi m (nodeDef212_cc z.2.2)).2.2) :=
    p1inz_continuous_den hY (hc1.mul hX2)
  have hY0 : p1inzY m (q₀, 0, a₂) = 0 := by simp only [p1inzY, nodeDef212_cc_zero, zero_mul]
  have hD00 : p1inzDen (p1inzY m (q₀, 0, a₂))
      (nodeDef212_cc (0 : ℂ) * (p1inzXi m (nodeDef212_cc a₂)).1) ≠ 0 := by
    rw [hY0, p1inz_den_zero]; exact one_ne_zero
  have hc2 := p1ins_norm_cc ha
  have hne := p1inzXi_ne m (nodeDef212_cc_ne_zero ha0) hc2
  -- the middle value
  have hq : ContinuousAt (p1inzQ m i j) (q₀, 0, a₂) :=
    p1ins_continuousAt_mobChi
      (continuous_const.prodMk (continuous_const.prodMk continuous_fst)).continuousAt
      hY.continuousAt hQ
  -- the gluing parameter
  have hU : ContinuousAt (p1inzU m) (q₀, 0, a₂) :=
    ((hc1.mul (hX0.sub hX1)).continuousAt).div hD0.continuousAt hD00
  have hU0 : l * p1inzU m (q₀, 0, a₂) = 0 := by
    simp only [p1inzU, nodeDef212_cc_zero, zero_mul, zero_div, mul_zero]
  have hA : ContinuousAt (fun z => nodeDef212_ccInv (l * p1inzU m z)) (q₀, 0, a₂) :=
    ContinuousAt.comp (g := nodeDef212_ccInv) (f := fun z => l * p1inzU m z)
      (by rw [hU0]; exact p1cpt_continuousAt_ccInv (by rw [norm_zero]; exact nodeDef212_r0_pos))
      (continuousAt_const.mul hU)
  -- the cross-ratio
  have hKr : ContinuousAt (fun z : S2 × ℂ × ℂ => p1inzKr m (nodeDef212_cc z.2.2)) (q₀, 0, a₂) :=
    ((hX0.sub hX1).continuousAt).div ((hX2.sub hX1).continuousAt) hne.2.2
  have hK : ContinuousAt (p1inzK m) (q₀, 0, a₂) :=
    hKr.mul (hD2.continuousAt.div hD0.continuousAt hD00)
  exact hq.prodMk (hA.prodMk hK)

/-- **`P1TripLam λ` is an open condition on `κ`.** -/
lemma p1inz_isOpen_lam (l : ℂ) : IsOpen {κ : ℂ | P1TripLam l κ} := by
  refine (isOpen_ne.inter (isOpen_ne.inter ?_))
  by_cases h : Real.exp (-2 * Real.pi) < ‖l‖
  · simp only [h, true_and]
    exact isOpen_lt continuous_const (continuous_norm.comp (continuous_const.mul continuous_id))
  · simp only [h, false_and]
    exact isOpen_empty

/-- **Near `(q₀, 0, a₂)` the parameter lies in the domain of `T_λ`**, for
`(e_i, e_j, q₀) ∈ Conf₃`, `0 < |a₂| < 1/2` and `κ_m(c(a₂)) ∈ Λ_λ`; moreover `|λ u₀| < r₀`
(the domain of `c⁻¹`). -/
theorem p1inz_eventually_TDom {q₀ : S2} (hQ : (pt i, pt j, q₀) ∈ p1Conf3) {a₂ : ℂ}
    (ha0 : a₂ ≠ 0) (ha : ‖a₂‖ < 1 / 2) (hl : P1TripLam l (p1clsKap m a₂)) :
    ∀ᶠ z in 𝓝 (q₀, (0 : ℂ), a₂), P1cmTDom i j l (p1inzPar m i j l z) ∧
      ‖l * p1inzU m z‖ < nodeDef212_r0 := by
  have hc := continuousAt_p1inzPar (m := m) (l := l) hQ ha0 ha
  have h0 := p1inz_par_zero (m := m) (l := l) hQ a₂
  rw [p1inz_kr_eq m ha0] at h0
  have hT : P1cmTDom i j l (q₀, 0, p1clsKap m a₂) :=
    ⟨hQ, by rw [norm_zero]; norm_num, hl⟩
  have hO : IsOpen {z : S2 × ℂ × ℂ | P1cmTDom i j l z} := by
    refine ((p1Conf3.isOpen.preimage (continuous_const.prodMk
      (continuous_const.prodMk continuous_fst))).inter ?_)
    exact (isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
      continuous_const).inter ((p1inz_isOpen_lam l).preimage (continuous_snd.comp continuous_snd))
  have h1 : ∀ᶠ z in 𝓝 (q₀, (0 : ℂ), a₂), P1cmTDom i j l (p1inzPar m i j l z) :=
    hc.eventually (hO.mem_nhds (by rw [h0]; exact hT))
  have hU : ContinuousAt (fun z => ‖l * p1inzU m z‖) (q₀, 0, a₂) := by
    have hc1 := p1inz_continuous_c1
    have hX := p1inz_continuous_xi m
    have hD0 : Continuous fun z : S2 × ℂ × ℂ =>
        p1inzDen (p1inzY m z) (nodeDef212_cc z.2.1 * (p1inzXi m (nodeDef212_cc z.2.2)).1) :=
      p1inz_continuous_den (p1inz_continuous_Y m) (hc1.mul (continuous_fst.comp hX))
    have hD00 : p1inzDen (p1inzY m (q₀, 0, a₂))
        (nodeDef212_cc (0 : ℂ) * (p1inzXi m (nodeDef212_cc a₂)).1) ≠ 0 := by
      simp only [p1inzY, nodeDef212_cc_zero, zero_mul, p1inz_den_zero]; exact one_ne_zero
    exact continuous_norm.continuousAt.comp (continuousAt_const.mul
      (((hc1.mul ((continuous_fst.comp hX).sub (continuous_fst.comp (continuous_snd.comp
        hX)))).continuousAt).div hD0.continuousAt hD00))
  have h2 : ∀ᶠ z in 𝓝 (q₀, (0 : ℂ), a₂), ‖l * p1inzU m z‖ < nodeDef212_r0 :=
    hU.eventually_lt continuousAt_const (by
      simp only [p1inzU, nodeDef212_cc_zero, zero_mul, zero_div, mul_zero, norm_zero]
      exact nodeDef212_r0_pos)
  exact h1.and h2

/-! ## 3. The configuration of `T_λ` at the parameter -/

/-- **The corner configuration in the order `(p1cptCP m)⁻¹`**: its values are
`M_Q(χ⁻¹(c₁ ξ₀)), M_Q(χ⁻¹(c₁ η)), M_Q(χ⁻¹(c₁ ξ₂))`. -/
lemma p1inz_cpinv (m i j : Fin 3) (z : S2 × ℂ × ℂ) :
    p1insCPinv m (p1cmCTrip i j z) =
      (p1cfMob (pt i, pt j, z.1) (nodeU_chart.symm
          (nodeDef212_cc z.2.1 * (p1inzXi m (nodeDef212_cc z.2.2)).1)),
        p1cfMob (pt i, pt j, z.1) (nodeU_chart.symm
          (nodeDef212_cc z.2.1 * (p1inzXi m (nodeDef212_cc z.2.2)).2.1)),
        p1cfMob (pt i, pt j, z.1) (nodeU_chart.symm
          (nodeDef212_cc z.2.1 * (p1inzXi m (nodeDef212_cc z.2.2)).2.2))) := by
  set c₁ := nodeDef212_cc z.2.1
  set c₂ := nodeDef212_cc z.2.2
  fin_cases m
  · change (p1cfMob _ (nodeU_chart.symm c₁), p1cfMob _ (nodeU_chart.symm (-Complex.I * (c₁ * c₂))),
      p1cfMob _ (nodeU_chart.symm (c₁ * c₂))) = _
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [p1inzXi] <;> congr 2 <;> ring
  · change (p1cfMob _ (nodeU_chart.symm (c₁ * c₂)), p1cfMob _ (nodeU_chart.symm c₁),
      p1cfMob _ (nodeU_chart.symm (-Complex.I * (c₁ * c₂)))) = _
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [p1inzXi] <;> congr 2 <;> ring
  · change (p1cfMob _ (nodeU_chart.symm (c₁ * c₂)),
      p1cfMob _ (nodeU_chart.symm (-Complex.I * (c₁ * c₂))), p1cfMob _ (nodeU_chart.symm c₁)) = _
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [p1inzXi] <;> congr 2 <;> ring

/-- **For `a₁ ≠ 0` the configuration of `T_λ` at the parameter is the corner configuration**:
for `z ∈ P1cmCDom i j` with `a₁, a₂ ≠ 0`, `λ ≠ 0` and `|λ u₀| < r₀`, the gluing parameter `a'` is
nonzero and `p1cmTCfg i j λ (p1inzPar z) = (p1cptCP m)⁻¹ (p1cmCTrip i j z)`. -/
theorem p1inz_cfg {z : S2 × ℂ × ℂ} (hz : P1cmCDom i j z) (h1 : z.2.1 ≠ 0) (h2 : z.2.2 ≠ 0)
    (hl : l ≠ 0) (hU : ‖l * p1inzU m z‖ < nodeDef212_r0) :
    (p1inzPar m i j l z).2.1 ≠ 0 ∧
      p1cmTCfg i j l (p1inzPar m i j l z) = p1insCPinv m (p1cmCTrip i j z) := by
  obtain ⟨hQ, hn1, hn2⟩ := hz
  set c₁ := nodeDef212_cc z.2.1 with hc₁d
  set c₂ := nodeDef212_cc z.2.2 with hc₂d
  have hc1 : ‖c₁‖ < 1 / 4 := p1ins_norm_cc hn1
  have hc2 : ‖c₂‖ < 1 / 4 := p1ins_norm_cc hn2
  have hc10 : c₁ ≠ 0 := nodeDef212_cc_ne_zero h1
  obtain ⟨hn0, hn1', hn2'⟩ := p1inzXi_norm m hc2
  obtain ⟨hη0, h0η, h2η⟩ := p1inzXi_ne m (nodeDef212_cc_ne_zero h2) hc2
  set ξ₀ := (p1inzXi m c₂).1 with hξ₀
  set η := (p1inzXi m c₂).2.1 with hη
  set ξ₂ := (p1inzXi m c₂).2.2 with hξ₂
  have hsm : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → ‖c₁ * ξ‖ < 1 / 4 := fun ξ hξ => by
    rw [norm_mul]
    calc ‖c₁‖ * ‖ξ‖ ≤ ‖c₁‖ * 1 := mul_le_mul_of_nonneg_left hξ (norm_nonneg _)
      _ < 1 / 4 := by rw [mul_one]; exact hc1
  set y := c₁ * η with hy
  have hYd : p1inzY m z = y := rfl
  have hy0 : y ≠ 0 := mul_ne_zero hc10 hη0
  have hys : ‖y‖ < 1 / 4 := hsm η hn1'
  have hD0 : p1inzDen y (c₁ * ξ₀) ≠ 0 := p1inzDen_ne hys (hsm ξ₀ hn0)
  have hD2 : p1inzDen y (c₁ * ξ₂) ≠ 0 := p1inzDen_ne hys (hsm ξ₂ hn2')
  obtain ⟨hQ', hfr⟩ := p1inz_frame hQ hy0 hys
  set U := p1inzU m z with hUd
  have hUe : U = c₁ * (ξ₀ - η) / p1inzDen y (c₁ * ξ₀) := rfl
  have hU0 : U ≠ 0 := by
    rw [hUe]; exact div_ne_zero (mul_ne_zero hc10 h0η) hD0
  have hA : nodeDef212_cc (p1inzPar m i j l z).2.1 = l * U := nodeDef212_cc_ccInv hU
  have hA0 : (p1inzPar m i j l z).2.1 ≠ 0 := by
    intro e
    rw [e, nodeDef212_cc_zero] at hA
    exact mul_ne_zero hl hU0 hA.symm
  refine ⟨hA0, ?_⟩
  have hK : (p1inzPar m i j l z).2.2 =
      (ξ₀ - η) / (ξ₂ - η) * (p1inzDen y (c₁ * ξ₂) / p1inzDen y (c₁ * ξ₀)) := rfl
  have hq' : (p1inzPar m i j l z).1 = p1cfMob (pt i, pt j, z.1) (nodeU_chart.symm y) := rfl
  have e0 : nodeDef212_cc (p1inzPar m i j l z).2.1 / l = p1inzH y (c₁ * ξ₀) := by
    rw [hA, mul_div_cancel_left₀ _ hl, hUe, p1inzH]
    congr 1; ring
  have e2 : nodeDef212_cc (p1inzPar m i j l z).2.1 / (l * (p1inzPar m i j l z).2.2) =
      p1inzH y (c₁ * ξ₂) := by
    rw [hA, hK, hUe, p1inzH]
    field_simp
    ring
  rw [p1inz_cpinv m i j z]
  change (p1cfMob (pt i, pt j, (p1inzPar m i j l z).1)
      (nodeU_chart.symm (nodeDef212_cc (p1inzPar m i j l z).2.1 / l)),
    (p1inzPar m i j l z).1, p1cfMob (pt i, pt j, (p1inzPar m i j l z).1)
      (nodeU_chart.symm (nodeDef212_cc (p1inzPar m i j l z).2.1 /
        (l * (p1inzPar m i j l z).2.2)))) = _
  rw [e0, e2, hq', hfr _ hD0, hfr _ hD2]

end GWMemoir
