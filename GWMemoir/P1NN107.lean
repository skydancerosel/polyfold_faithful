import GWMemoir.P1NN106
import GWMemoir.P1CornerSig

/-!
# The hypotheses of the lift at a general pair of base points over `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, Lemma 3.15, Theorem 2.57
and Proposition 3.39 (pp. 58, 73, 94).

Let `exp(η_{x₀'})(y) = g(exp(η_{x₀})(M y))` on the main sphere and `exp(η_{x₀'}) = g ∘ exp(η_{x₀})`
on the ghost sphere.

* `p1ng1_cen_ex_pos`, **`p1ng1_margin`**: the margin of the cut-off reading `K` of the moved section
  is bounded below by one constant for all heights `H < 1` near `1`;
* **`p1ng1_cf_zero`**: over `a′ = 0` the domain map `M_{p(0, v)}` is `μ_Q`, `Q = χ⁻¹(Z v)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (famDom)

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The margin -/

/-- `1 + ⟨c(y), w⟩ > 0` for the values `w` of `ex_y`. -/
lemma p1ng1_cen_ex_pos (y : S2) (v : E2) :
    0 < 1 + inner ℝ (p1lCen (y : E3)) ((p1NLoc.ex ⟨y, v⟩ : S2) : E3) := by
  have h1 : 1 + inner ℝ (p1lCen (y : E3)) ((p1NLoc.ex ⟨y, v⟩ : S2) : E3) ≠ 0 :=
    p1NLocEx_mem_img y v
  have h2 := (abs_le.1 (abs_real_inner_le_norm (p1lCen (y : E3))
    ((p1NLoc.ex ⟨y, v⟩ : S2) : E3))).1
  rw [norm_p1lCen, norm_eq_of_mem_sphere, mul_one] at h2
  exact lt_of_le_of_ne (by linarith) (Ne.symm h1)

lemma p1ng1_continuous_cen : Continuous fun y : S2 => p1lCen (y : E3) :=
  continuous_iff_continuousAt.2 fun y =>
    ContinuousAt.comp (g := p1lCen) (contDiffAt_p1lCen y).continuousAt
      continuous_subtype_val.continuousAt

/-- The points of height close to `1` are close to `e₂`. -/
lemma p1ng1_ht_nhds {U : Set S2} (hU : U ∈ 𝓝 (pt 2 : S2)) :
    ∃ H < 1, ∀ y, H < p1nsHt y → y ∈ U := by
  have hc : IsCompact (interior U)ᶜ := isOpen_interior.isClosed_compl.isCompact
  rcases (interior U)ᶜ.eq_empty_or_nonempty with he | hne
  · exact ⟨0, one_pos, fun y _ => interior_subset (by
      by_contra h
      have : y ∈ (interior U)ᶜ := h
      rw [he] at this; exact this)⟩
  · obtain ⟨y₀, hy₀, hmax⟩ := hc.exists_isMaxOn hne contMDiff_p1nsHt.continuous.continuousOn
    refine ⟨p1nsHt y₀, not_le.1 fun h => ?_, fun y hy => interior_subset ?_⟩
    · exact hy₀ (p1ng1_eq_pt2_of_ht h ▸ mem_interior_iff_mem_nhds.2 hU)
    · by_contra h
      exact absurd (hmax h) (not_le.2 hy)

section Margin

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- Above height `4/5`, `K = φ⁻¹(φ(M y) + Z(y))`. -/
lemma p1ng1Kq_near {cf : Pa → p1Conf3} {H : ℝ} (q : ((ScBanach.const Pa).prod EU) 0) {y : S2}
    (hy : 4 / 5 ≤ p1nsHt (p1nf4Mu cf q.1 y)) :
    p1ng1Kq hA δ h0 hmono hD cf H q y = (((φp).symm (φp (p1nf4Mu cf q.1 y) +
      p1nf4Zq hA δ h0 hmono hD cf (p1ng1Phi H) q y) : S2) : E3) := by
  have hθ : p1nsTht (p1nf4Mu cf q.1 y) = 1 := p1nsCut_eq_one (by norm_num) hy
  rw [p1ng1Kq, p1nnKE, hθ, sub_self, zero_smul, zero_add, one_smul]
  rfl

/-- `|Z(y) − ζ(e₂)| ≤ |ζ(M y) − ζ(e₂)|`. -/
lemma p1ng1Zq_near {cf : Pa → p1Conf3} {H : ℝ} (q : ((ScBanach.const Pa).prod EU) 0) (y : S2) :
    ‖p1nf4Zq hA δ h0 hmono hD cf (p1ng1Phi H) q y -
        p1nsZeta p1nsChit (ηe q.2) (Sum.inl (pt 2))‖ ≤
      ‖(p1nsZeta p1nsChit (ηe q.2) (Sum.inl (p1nf4Mu cf q.1 y)) : E2) -
        p1nsZeta p1nsChit (ηe q.2) (Sum.inl (pt 2))‖ := by
  set w := p1nf4Mu cf q.1 y
  have h01 : 0 ≤ p1ng1Phi H w ∧ p1ng1Phi H w ≤ 1 := by
    have h1 : 0 ≤ p1nsCut H ((1 + H) / 2) w := Real.smoothTransition.nonneg _
    have h2 : p1nsCut H ((1 + H) / 2) w ≤ 1 := Real.smoothTransition.le_one _
    change 0 ≤ 1 - p1nsCut H ((1 + H) / 2) w ∧ 1 - p1nsCut H ((1 + H) / 2) w ≤ 1
    exact ⟨by linarith, by linarith⟩
  have key : ∀ (c : ℝ) (a b : E2), 0 ≤ c → c ≤ 1 → ‖c • a + (1 - c) • b - b‖ ≤ ‖a - b‖ := by
    intro c a b hc0 hc1
    have e : c • a + (1 - c) • b - b = c • (a - b) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    exact mul_le_of_le_one_left (norm_nonneg _) hc1
  exact key _ _ _ h01.1 h01.2

/-- **The margin of the moved section, uniformly in the cut-off height**: if
`exp(η')(y) = g(exp(η)(M y))` on the main sphere, `M = M_{p(κ)}`, and `M(e₂) = e₂`, there are
`m > 0` and `H_m < 1` such that `1 + ⟨c(y), g(K_H(y))⟩ ≥ 4m` for all `y` and `H_m ≤ H < 1`. -/
theorem p1ng1_margin {cf : Pa → p1Conf3} {g : S2 → S2} (hg : Continuous g) {κ : Pa}
    {x₀ x₀' : EU 0} (hM2 : p1Mob (cf κ) (pt 2) = pt 2)
    (hrel : ∀ y, p1NPre p1NLoc (ηe x₀') (Sum.inl y) =
      g (p1NPre p1NLoc (ηe x₀) (Sum.inl (p1Mob (cf κ) y)))) :
    ∃ m : ℝ, 0 < m ∧ ∃ Hm : ℝ, Hm < 1 ∧ ∀ H : ℝ, Hm ≤ H → H < 1 → ∀ y : S2,
      4 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
        ((g (retr (p1ng1Kq hA δ h0 hmono hD cf H
          ((κ, x₀) : ((ScBanach.const Pa).prod EU) 0) y)) : S2) : E3) := by
  set M : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ := p1nf4Mu cf κ with hM
  have hMy : ∀ y, M y = p1Mob (cf κ) y := fun _ => rfl
  -- the bound on the whole sphere
  have hc' : Continuous fun y : S2 => p1NPre p1NLoc (ηe x₀') (Sum.inl y) :=
    (p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD x₀').1).comp continuous_inl
  have hF : Continuous fun y : S2 => 1 + inner ℝ (p1lCen (y : E3))
      ((p1NPre p1NLoc (ηe x₀') (Sum.inl y) : S2) : E3) :=
    continuous_const.add (p1ng1_continuous_cen.inner (continuous_subtype_val.comp hc'))
  obtain ⟨y₁, -, hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := S2)) hF.continuousOn
  set m₁ := 1 + inner ℝ (p1lCen (y₁ : E3)) ((p1NPre p1NLoc (ηe x₀') (Sum.inl y₁) : S2) : E3)
    with hm₁
  have hm₁0 : 0 < m₁ := p1ng1_cen_ex_pos y₁ _
  have hmin' : ∀ y : S2, m₁ ≤ 1 + inner ℝ (p1lCen (y : E3))
      ((p1NPre p1NLoc (ηe x₀') (Sum.inl y) : S2) : E3) := fun y => hmin (mem_univ y)
  -- near the node
  set ζ := p1nsZeta p1nsChit (ηe x₀) with hζ
  have hζc : Continuous fun y : S2 => ζ (Sum.inl y) :=
    (p1ns_zeta_continuous (contMDiff_p1nsCut _ _).continuous (fun y hy => p1nsChit_eq_zero hy)
      (p1NEta_spec hA δ h0 hmono hD x₀).1).comp continuous_inl
  set v₀ : E2 := ζ (Sum.inl (pt 2)) with hv₀
  have h2s : (pt 2 : S2) ∈ (φp).source := mem_extChartAt_source _
  have hK2 : (φp).symm v₀ = p1NPre p1NLoc (ηe x₀) (Sum.inl (pt 2)) := by
    have h := p1NLoc_chart h2s (p1lCen_of_chart_lt h2s
      (by rw [p1ng_phi_pt2, norm_zero]; exact one_pos)) (ηe x₀ (Sum.inl (pt 2)))
    have e1 : v₀ = tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2)
        (ηe x₀ (Sum.inl (pt 2))) := by
      change p1nsChit (pt 2) • _ = _
      rw [p1nsChit_eq_one (by rw [p1nsHt_pt2]; norm_num), one_smul]
    rw [p1ng_phi_pt2, zero_add, ← e1] at h
    exact h.symm
  have hG : Continuous fun v : E2 => 1 + inner ℝ ((pt 2 : S2) : E3)
      ((g ((φp).symm v) : S2) : E3) :=
    continuous_const.add (continuous_const.inner
      (continuous_subtype_val.comp (hg.comp (p1nn_continuous_symm (pt 2)))))
  have hcen2 : p1lCen ((pt 2 : S2) : E3) = ((pt 2 : S2) : E3) :=
    p1ns_cen_eq (by rw [p1nsHt_pt2]; norm_num)
  have hG0 : m₁ ≤ 1 + inner ℝ ((pt 2 : S2) : E3) ((g ((φp).symm v₀) : S2) : E3) := by
    have h := hmin' (pt 2)
    rwa [hrel, hM2, ← hK2, hcen2] at h
  have hev : ∀ᶠ v in 𝓝 v₀, m₁ / 2 < 1 + inner ℝ ((pt 2 : S2) : E3)
      ((g ((φp).symm v) : S2) : E3) :=
    hG.continuousAt.eventually (lt_mem_nhds (by linarith))
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.1 hev
  have e1 : ∀ᶠ w in 𝓝 (pt 2 : S2), ‖φp w‖ < r / 2 := by
    have h := (continuousAt_extChartAt (I := 𝓘(ℝ, E2)) (pt 2 : S2)).norm
    have h2 : ‖φp (pt 2 : S2)‖ < r / 2 := by rw [p1ng_phi_pt2, norm_zero]; positivity
    exact h.eventually (gt_mem_nhds h2)
  have e2 : ∀ᶠ w in 𝓝 (pt 2 : S2), ‖ζ (Sum.inl w) - v₀‖ < r / 2 := by
    have h := ((hζc.continuousAt (x := pt 2)).sub_const v₀).norm
    have h2 : ‖ζ (Sum.inl (pt 2)) - v₀‖ < r / 2 := by rw [← hv₀, sub_self, norm_zero]; positivity
    exact h.eventually (gt_mem_nhds h2)
  have e3 : ∀ᶠ w in 𝓝 (pt 2 : S2), 1 / 2 < p1nsHt (M.symm w) := by
    have hs2 : M.symm (pt 2) = pt 2 := by
      have h := M.symm_apply_apply (pt 2)
      rwa [hMy, hM2] at h
    exact (contMDiff_p1nsHt.continuous.comp M.symm.continuous).continuousAt.eventually
      (lt_mem_nhds (by change 1 / 2 < p1nsHt (M.symm (pt 2)); rw [hs2, p1nsHt_pt2]; norm_num))
  obtain ⟨H₁, hH₁, hH₁'⟩ := p1ng1_ht_nhds (e1.and (e2.and e3))
  refine ⟨m₁ / 8, by positivity, max H₁ (4 / 5), max_lt hH₁ (by norm_num), fun H hH hH1 y => ?_⟩
  by_cases hy : p1nsHt (p1nf4Mu cf κ y) ≤ H
  · have hK := p1ng1KE_act hA δ h0 hmono hD (cf := cf) hH1
      ((κ, x₀) : ((ScBanach.const Pa).prod EU) 0) (y := y) hy
    have h := hmin' y
    rw [hrel] at h
    have h8 : 4 * (m₁ / 8) ≤ m₁ := by linarith
    rw [hK, retr_coe]
    exact h8.trans h
  · have hy' : H < p1nsHt (p1nf4Mu cf κ y) := not_le.1 hy
    obtain ⟨k1, k2, k3⟩ := hH₁' (M y) (lt_of_le_of_lt ((le_max_left _ _).trans hH) hy')
    rw [M.symm_apply_apply] at k3
    have hK := p1ng1Kq_near hA δ h0 hmono hD (cf := cf) (H := H)
      ((κ, x₀) : ((ScBanach.const Pa).prod EU) 0) (y := y)
      (((le_max_right H₁ (4 / 5)).trans hH).trans hy'.le)
    have hZv := (p1ng1Zq_near hA δ h0 hmono hD (cf := cf) (H := H)
      ((κ, x₀) : ((ScBanach.const Pa).prod EU) 0) y).trans_lt k2
    rw [hK, retr_coe, p1ns_cen_eq k3.le]
    refine le_trans (by linarith) (le_of_lt (hrb ?_))
    rw [dist_eq_norm, add_sub_assoc]
    exact (norm_add_le _ _).trans_lt (by linarith [k1, hZv])

end Margin

/-! ## 2. The domain map over `a′ = 0` -/

section Dom

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : ℂ × ℂ → ℂ} {Z : W → ℂ}
  {z₀ : ℂ} {ρ : ℝ}

lemma p1ng1_mob0_pt0 : nodeSa_mob (0 : ℂ) (pt 0) = pt 0 := by
  rw [nodeSa_mob_of (p1csg_ne_neg (Or.inl rfl)) p1nn_pt01, nodeU_chart_pt0, nodeSa_M]
  have h1 : (1 : ℂ) - Complex.I ≠ 0 := nodeSa_one_sub_I_ne
  rw [show ((1 : ℂ) - Complex.I) * (1 - 0) / ((1 - 0) * (1 - Complex.I)) = 1 by
    rw [sub_zero, mul_one, one_mul, div_self h1]]
  have := nodeU_chart_pt0
  rw [← this, nodeSa_chi_symm_chi (p1csg_ne_neg (Or.inl rfl))]

/-- Over `a′ = 0` the domain map fixes `e₀` and `e₂`. -/
lemma p1ng1_cf_zero_fix (hIB : p1nexIB z₀ h ρ) {v : W}
    (hκ : ((0 : ℂ), v) ∈ p1nf4LamC h Z (Metric.ball ((0 : ℂ), z₀) ρ)) :
    p1Mob (p1nf4Cf h Z ((0 : ℂ), v)) (pt 0) = pt 0 ∧
      p1Mob (p1nf4Cf h Z ((0 : ℂ), v)) (pt 2) = pt 2 := by
  have hκ' := hκ
  obtain ⟨hO, hn1, hn2, hzc, hl0, hDen⟩ := hκ
  obtain ⟨hP0, hP2, hPn⟩ := p1nf4_P_ne (κ := ((0 : ℂ), v)) hl0 hDen
  have h0 : h (sdnl_cZ (0 : ℂ), Z v) = 0 := ((hIB _ hO).2 sdnl_cZ_zero).1
  have e : p1nf4Cf h Z ((0 : ℂ), v) = p1nf4Dom (sdnl_cZ (0 : ℂ)) (h (sdnl_cZ (0 : ℂ), Z v))
    (p1nf4P h Z ((0 : ℂ), v)) := rfl
  have h01 : ‖(0 : ℂ)‖ < 1 := by rw [norm_zero]; exact one_pos
  constructor
  · rw [e, h0, sdnl_cZ_zero, p1nf4_mob_dom h01 h01 hP0 hP2, p1ng1_mob0_pt0]
    have e2 : p1MobInv (p1nnConf (p1nf4P h Z ((0 : ℂ), v)) hP0 hP2) (pt 0) = pt 0 :=
      p1MobInv_eval (p1nnConf (p1nf4P h Z ((0 : ℂ), v)) hP0 hP2) 0
    rw [e2]
    conv_lhs => rw [← p1ng1_mob0_pt0]
    exact nodeSa_mobInv_mob one_ne_zero.symm Complex.I_ne_zero.symm (pt 0)
  · have h1 := p1ng1_dom_zero_pt2 hIB hκ' (p1Mob_p1MobInv (p1nf4Cf h Z ((0 : ℂ), v)) (pt 2))
    have h2 := p1Mob_p1MobInv (p1nf4Cf h Z ((0 : ℂ), v)) (pt 2)
    rwa [h1] at h2

/-- **Over `a′ = 0` the domain map is `μ_Q`**, `Q = χ⁻¹(Z v)`. -/
theorem p1ng1_cf_zero (hIB : p1nexIB z₀ h ρ) {v : W}
    (hκ : ((0 : ℂ), v) ∈ p1nf4LamC h Z (Metric.ball ((0 : ℂ), z₀) ρ)) {Q : S2}
    (hQ0 : Q ≠ pt 0) (hQ2 : Q ≠ pt 2) (hQ : nodeU_chart.symm (Z v) = Q) (y : S2) :
    p1Mob (p1nf4Cf h Z ((0 : ℂ), v)) y = p1nnMu Q hQ0 hQ2 y := by
  obtain ⟨f0, f2⟩ := p1ng1_cf_zero_fix hIB hκ
  have f1 := p1ng1_dom_pt1 hκ
  rw [p1Mob_eval] at f0 f1 f2
  have e : p1nf4Cf h Z ((0 : ℂ), v) = p1nnConf Q hQ0 hQ2 := by
    apply Subtype.ext
    refine Prod.ext f0 (Prod.ext (f1.trans hQ) f2)
  rw [e]; rfl

end Dom

end GWMemoir
