import GWMemoir.P1NN103
import GWMemoir.P1Inp20

/-!
# The domain maps over `a′ = 0` and the inverse function data

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 and
Lemmas 3.14–3.17 (transitions between ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`).

* **`p1ng1_inv_ball`**: an inverse function `h` with the properties `p1nexIB` which is `C^∞` on the
  same ball;
* `p1ng1_dom_zero_pt2`: over `a′ = 0` the domain map takes the value `e₂` only at `e₂`;
* `p1ng1_conj`: the relation of the two domain maps in terms of the ghost inversions
  `y ↦ χ⁻¹(c/χ(y))`;
* `p1ng1_near_sub`: `x ↦ exp(η_x)` is continuous in `C⁰` near the node;
* **`p1ng1_exists_nbhd`**: if the readings of `exp(η_{x₀})` on the ghost sphere lie in an open set
  `O`, then for `x` near `x₀` so do the readings on the ghost sphere, near `e₂` on the main sphere,
  and those of `⊕_a exp(η_x)` on the part `[S, R(a) − S]` of the neck;
* **`p1ng1_exists_ext`**: a `C^∞` map `G` of `ℝ²` with `G = φ g φ⁻¹` near a given compact set;
* `p1ng1_seq_zero`: gluing parameters tending to `0` inside a neighbourhood.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257

/-! ## 1. The inverse function -/

/-- **An inverse function which is `C^∞` on the ball.** -/
theorem p1ng1_inv_ball {z₀ : ℂ} (hz0 : z₀ ≠ 0) (hD : p1ncLfDen 0 z₀ ≠ 0)
    (hl : p1ncLfLam 0 z₀ ≠ 0) (hslit : p1ncLfLam 0 z₀ ∈ Complex.slitPlane) :
    ∃ h : ℂ × ℂ → ℂ, ∃ ρ > 0, p1nexIB z₀ h ρ ∧
      ∀ x ∈ Metric.ball ((0 : ℂ), z₀) ρ, ContDiffAt ℝ ∞ h x := by
  obtain ⟨h, ρ, hρ, hIB⟩ := p1nex_inv_ball hz0 hD hl hslit
  obtain ⟨h', h0, ρ', hρ', hh⟩ := p1nex_implicit hz0 hD hl
  have hc : ContinuousAt h' ((0 : ℂ), z₀) := (hh _ (by rw [dist_self]; exact hρ')).1.continuousAt
  obtain ⟨r, hr, hrb⟩ := Metric.continuousAt_iff.1 hc ρ hρ
  set r' := min ρ (min ρ' r) with hr'
  have hr'0 : 0 < r' := lt_min hρ (lt_min hρ' hr)
  have heq : ∀ x : ℂ × ℂ, dist x ((0 : ℂ), z₀) < r' → h x = h' x := fun x hx => by
    refine ((hIB x (hx.trans_le (min_le_left _ _))).1.2.1 (h' x) ?_
      (hh x (hx.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).2.1)
    have := hrb (hx.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rwa [h0, dist_zero_right] at this
  refine ⟨h, r', hr'0, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hIB x (hx.trans_le (min_le_left _ _))
    exact ⟨⟨a1, fun c hc => a2 c (hc.trans_le (min_le_left _ _)), a3⟩, a4⟩
  · have ha := (hh x (lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _)))).1
    refine (ha.contDiffAt.restrict_scalars ℝ).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy using heq y hy

/-! ## 2. The domain map over `a′ = 0` -/

lemma p1ng1_mob0_pt2 : nodeSa_mob (0 : ℂ) (pt 2) = pt 2 := by
  have h0 : nodeU_chart (pt 2 : S2) = 0 := by
    rw [← nodeSa_chi_symm_zero, nodeSa_chi_chi_symm]
  rw [nodeSa_mob_of (pt_ne_neg 2) p1nn_pt12.symm, h0, nodeSa_M]
  simp [nodeSa_chi_symm_zero]

section DomZero

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {z₀ : ℂ} {h : ℂ × ℂ → ℂ} {ρ : ℝ} {Z : W → ℂ}

/-- Over `a′ = 0` the domain map takes the value `e₂` only at `e₂`. -/
lemma p1ng1_dom_zero_pt2 (hIB : p1nexIB z₀ h ρ) {v : W}
    (hκ : ((0 : ℂ), v) ∈ p1nf4LamC h Z (Metric.ball ((0 : ℂ), z₀) ρ)) {y : S2}
    (hy : p1Mob (p1nf4Cf h Z ((0 : ℂ), v)) y = pt 2) : y = pt 2 := by
  obtain ⟨hO, hn1, hn2, hzc, hl0, hDen⟩ := hκ
  obtain ⟨hP0, hP2, hPn⟩ := p1nf4_P_ne (κ := ((0 : ℂ), v)) hl0 hDen
  have h0 : h (sdnl_cZ (0 : ℂ), Z v) = 0 := ((hIB _ hO).2 sdnl_cZ_zero).1
  have e : p1nf4Cf h Z ((0 : ℂ), v) = p1nf4Dom (sdnl_cZ (0 : ℂ)) (h (sdnl_cZ (0 : ℂ), Z v))
    (p1nf4P h Z ((0 : ℂ), v)) := rfl
  have h01 : ‖(0 : ℂ)‖ < 1 := by rw [norm_zero]; exact one_pos
  refine p1Mob_injective (p1nf4Cf h Z ((0 : ℂ), v)) (hy.trans ?_)
  rw [e, h0, sdnl_cZ_zero, p1nf4_mob_dom h01 h01 hP0 hP2, p1ng1_mob0_pt2]
  have e2 : p1MobInv (p1nnConf (p1nf4P h Z ((0 : ℂ), v)) hP0 hP2) (pt 2) = pt 2 :=
    p1MobInv_eval (p1nnConf (p1nf4P h Z ((0 : ℂ), v)) hP0 hP2) 2
  rw [e2]
  conv_lhs => rw [← nodeSa_mobInv_mob (c := (0 : ℂ)) one_ne_zero.symm Complex.I_ne_zero.symm (pt 2)]
  rw [p1ng1_mob0_pt2]

variable {ε : ℝ} {V : Set W} {h₁ : ℝ} {M : ℝ}

/-- **The relation of the two domain maps** for `a′ ≠ 0`, `a = b(a′, v)`:
`M_{p(κ)}(χ⁻¹(c(a′)/χ z)) = χ⁻¹(c(a)/χ(M_{p′(κ)} z))`. -/
lemma p1ng1_conj (hρ : 0 < ρ) (hIB : p1nexIB z₀ h ρ)
    (Hy : p1ncLfHyp ε V h₁ (p1nexB h Z) (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
      (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSp h) Z)
      (p1ncLfKc z₀ ρ (p1nexSm h) Z) M)
    {p : ℂ × W} (hp : p ∈ tr257_dom ε V) (h1 : ‖sdnl_cZ p.1‖ < ρ / 4)
    (h2 : ‖Z p.2 - z₀‖ ≤ ρ / 4) (hκ : p ∈ p1nf4LamC h Z (Metric.ball ((0 : ℂ), z₀) ρ))
    (ha : p.1 ≠ 0) (hb : p1nexB h Z p ≠ 0) (z : S2) :
    p1Mob (p1nf4Cf h Z p) (p1ng1Inv (nodeSa_c p.1) z) =
      p1ng1Inv (nodeSa_c (p1nexB h Z p)) (p1Mob (p1ng1Cg h Z p) z) := by
  have := p1ng1_ghost_conj hIB hκ ha z
  have e := p1ney_cZ_B hρ hIB Hy hp h1.le h2
  rw [← sdnl_cZ_eq ha, ← sdnl_cZ_eq hb, e]
  exact this

end DomZero

/-! ## 3. Sequences of gluing parameters, and heights -/

/-- Every height `< 1` is below the height of some `y(b, 0)`. -/
lemma p1ng1_exists_ht_gt {H : ℝ} (hH : H < 1) : ∃ b : ℝ, H < p1nsHt (p1ng1Pt b 0) := by
  have hc : Continuous fun w : ℂ => p1nsHt (nodeU_chart.symm w) :=
    contMDiff_p1nsHt.continuous.comp nodeU_continuous_chart_symm
  have h0 : H < p1nsHt (nodeU_chart.symm (0 : ℂ)) := by
    rw [nodeSa_chi_symm_zero, p1nsHt_pt2]; exact hH
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hc) 0 h0
  have hq : H < p1nsHt (nodeU_chart.symm ((r / 2 : ℝ) : ℂ)) := by
    refine hrb ?_
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  obtain ⟨b, hb⟩ := p1ng1_exists_ht (q := nodeU_chart.symm ((r / 2 : ℝ) : ℂ))
    (p1ng1_ht_lt_one fun e => by
      have h1 := congrArg nodeU_chart (e.trans nodeSa_chi_symm_zero.symm)
      rw [nodeSa_chi_chi_symm, nodeSa_chi_chi_symm] at h1
      have h2 : r / 2 = 0 := by exact_mod_cast h1
      linarith)
  exact ⟨b, hq.trans hb⟩

lemma p1ng1_ht_pt_lt_one (b : ℝ) : p1nsHt (p1ng1Pt b 0) < 1 := by
  refine p1ng1_ht_lt_one fun e => ?_
  have h1 := congrArg nodeU_chart (e.trans nodeSa_chi_symm_zero.symm)
  rw [p1ng1Pt, nodeSa_chi_chi_symm, nodeSa_chi_chi_symm] at h1
  have h2 := norm_expPolar (b + 1, (0 : ℝ))
  rw [h1, norm_zero] at h2
  exact (Real.exp_pos _).ne h2

/-- Gluing parameters `aᵢ ≠ 0`, `aᵢ → 0`, with `(aᵢ, x)` in a given neighbourhood of `(0, x)`. -/
lemma p1ng1_seq_zero {E : Type} [TopologicalSpace E] {U : Set (ℂ × E)} (hU : IsOpen U) {x : E}
    (hx : ((0 : ℂ), x) ∈ U) :
    ∃ a : ℕ → ℂ, (∀ i, a i ≠ 0) ∧ (∀ i, (a i, x) ∈ U) ∧ Tendsto a atTop (𝓝 0) := by
  have hc : Continuous fun a : ℂ => (a, x) := continuous_id.prodMk continuous_const
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 (hU.preimage hc) 0 hx
  have ht : Tendsto (fun i : ℕ => ((r / 2 * (1 / ((i : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (r / 2)
    rw [mul_zero] at h1
    have := (Complex.continuous_ofReal.tendsto 0).comp h1
    rwa [Complex.ofReal_zero] at this
  refine ⟨_, fun i => ?_, fun i => hrU ?_, ht⟩
  · have : (0 : ℝ) < r / 2 * (1 / ((i : ℝ) + 1)) := by positivity
    exact_mod_cast this.ne'
  · have h0 : (0 : ℝ) < r / 2 * (1 / ((i : ℝ) + 1)) := by positivity
    have h1 : (1 : ℝ) / ((i : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) i]
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg h0.le]
    nlinarith

/-! ## 4. Neighbourhoods in `C⁰` -/

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- The points `y(s, t)` tend to `e₂` as `s → ∞`, uniformly in `t`. -/
lemma p1ng1_pt_nhds {U : Set S2} (hU : U ∈ 𝓝 (pt 2 : S2)) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ s, S ≤ s → ∀ t, p1ng1Pt s t ∈ U := by
  have hc : ContinuousAt (fun w : ℂ => nodeU_chart.symm w) 0 :=
    nodeU_continuous_chart_symm.continuousAt
  have h1 : (fun w : ℂ => nodeU_chart.symm w) ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
    hc.preimage_mem_nhds (by rw [nodeSa_chi_symm_zero]; exact hU)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 h1
  have ht : Tendsto (fun s : ℝ => Real.exp (-2 * Real.pi * (s + 1))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact (tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop_of_neg
      (by linarith [Real.pi_pos])
  obtain ⟨S, hS⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hr))
  refine ⟨max S 1, le_max_right _ _, fun s hs t => hrU ?_⟩
  rw [mem_ball_zero_iff, norm_expPolar]
  exact hS s ((le_max_left _ _).trans hs)

section C0

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **`x ↦ exp(η_x)` is continuous in `C⁰`** on the disc `‖φ‖ < 1` and on the ghost sphere. -/
theorem p1ng1_near_sub (hs0 : ∀ j, 1 ≤ A.s0 j) {ε : ℝ} (hε : 0 < ε) (x₀ : EU 0) :
    ∀ᶠ x in 𝓝 x₀, (∀ y : S2, y ≠ -pt 2 → ‖φp y‖ < 1 →
        ‖φp (p1NPre p1NLoc (ηe x) (Sum.inl y)) - φp (p1NPre p1NLoc (ηe x₀) (Sum.inl y))‖ < ε) ∧
      ∀ y : S2, ‖φp (p1NPre p1NLoc (ηe x) (Sum.inr y)) -
        φp (p1NPre p1NLoc (ηe x₀) (Sum.inr y))‖ < ε := by
  obtain ⟨r, hr, h⟩ := p1ng1_exists_close hA δ h0 hmono hs0 hε
  filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
  set w : EU 0 := x + (-1 : ℝ) • x₀ with hw
  have hwn : ‖w.1‖ < r := by
    have : w = x - x₀ := by rw [hw, neg_one_smul, sub_eq_add_neg]
    change ‖w‖ < r
    rw [this, ← dist_eq_norm]; exact hx
  have hηw : ηe w = ηe x + (-1 : ℝ) • ηe x₀ := by rw [hw, p1NEta_add, p1NEta_smul]
  obtain ⟨hc, -, hrep, -⟩ := p1NEta_spec hA δ h0 hmono hD w
  have hcl := h _ w.1 hc hrep hwn
  constructor
  · intro y hy hy1
    have h1 := (hcl (Sum.inl y) (inl_mem_p1nfC.2 ⟨hy, by linarith⟩)).2
    have e1 : φp (p1NPre p1NLoc (ηe w) (Sum.inl y)) - φp y = _ :=
      p1nf_chart_sub hy hy1 (ηe w (Sum.inl y))
    have e2 : φp (p1NPre p1NLoc (ηe x) (Sum.inl y)) - φp y = _ :=
      p1nf_chart_sub hy hy1 (ηe x (Sum.inl y))
    have e3 : φp (p1NPre p1NLoc (ηe x₀) (Sum.inl y)) - φp y = _ :=
      p1nf_chart_sub hy hy1 (ηe x₀ (Sum.inl y))
    have e4 : ηe w (Sum.inl y) = ηe x (Sum.inl y) + (-1 : ℝ) • ηe x₀ (Sum.inl y) :=
      congrFun hηw _
    have h1' : ‖φp (p1NPre p1NLoc (ηe w) (Sum.inl y)) - φp y‖ < ε := h1
    have e5 : φp (p1NPre p1NLoc (ηe x) (Sum.inl y)) - φp (p1NPre p1NLoc (ηe x₀) (Sum.inl y)) =
        φp (p1NPre p1NLoc (ηe w) (Sum.inl y)) - φp y := by
      rw [e1, e4, map_add, map_smul, ← e2, ← e3, neg_one_smul]
      abel
    rw [e5]; exact h1'
  · intro y
    have h1 := (hcl (Sum.inr y) (inr_mem_p1nfC y)).2
    have h1' : ‖φp (p1NPre p1NLoc (ηe w) (Sum.inr y)) - φp (pt 2 : S2)‖ < ε := h1
    have e4 : ηe w (Sum.inr y) = ηe x (Sum.inr y) + (-1 : ℝ) • ηe x₀ (Sum.inr y) :=
      congrFun hηw _
    rw [p1ng_phi_pt2, sub_zero, p1ng1_loc_inr, e4, neg_one_smul, ← sub_eq_add_neg] at h1'
    rw [p1ng1_loc_inr, p1ng1_loc_inr]; exact h1'

/-- **Readings in an open set near `(0, x₀)`.** -/
theorem p1ng1_exists_nbhd (hs0 : ∀ j, 1 ≤ A.s0 j) {O : Set E2} (hOo : IsOpen O) (x₀ : EU 0)
    (hOg : ∀ y, φp (p1NPre p1NLoc (ηe x₀) (Sum.inr y)) ∈ O) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ᶠ x in 𝓝 x₀,
      (∀ y, φp (p1NPre p1NLoc (ηe x) (Sum.inr y)) ∈ O) ∧
      (∀ s, S ≤ s → ∀ t, φp (p1NPre p1NLoc (ηe x) (Sum.inl (p1ng1Pt s t))) ∈ O) ∧
      ∀ (β : ℝ → ℝ), IsCutoff β → ∀ (a : ℂ) (d : ℝ) (ζ : twoSpheres.S → E2),
        P1NGluNeck 1 d (ηe x) ζ → ∀ s, S ≤ s → s ≤ glLength a - S → ∀ t,
          φp (p1NGl β a (p1NPre p1NLoc (ηe x)) (p1ng1Pt s t)) ∈ O := by
  obtain ⟨hc₀, hm₀, -, -⟩ := p1NEta_spec hA δ h0 hmono hD x₀
  have hpc := p1ng1_continuous_pre hc₀
  have hfr : Continuous fun y : S2 => φp (p1NPre p1NLoc (ηe x₀) (Sum.inr y)) :=
    (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) (pt 2 : S2)).comp_continuous
      (hpc.comp continuous_inr) fun y => p1ng1_inr_source _ y
  obtain ⟨ρ, hρ, hρO⟩ := (isCompact_range hfr).exists_thickening_subset_open hOo
    (by rintro _ ⟨y, rfl⟩; exact hOg y)
  set v₀ : E2 := φp (p1NPre p1NLoc (ηe x₀) (Sum.inr (pt 2))) with hv₀
  have hbO : ∀ (y : S2) (v : E2), ‖v - φp (p1NPre p1NLoc (ηe x₀) (Sum.inr y))‖ < ρ → v ∈ O :=
    fun y v hv => hρO (Metric.mem_thickening_iff.2 ⟨_, ⟨y, rfl⟩, by rwa [dist_eq_norm]⟩)
  -- the main sphere near `e₂`
  have h2 : (pt 2 : S2) ≠ -pt 2 := pt_ne_neg 2
  have h21 : ‖φp (pt 2 : S2)‖ < 1 := by rw [p1ng_phi_pt2, norm_zero]; exact one_pos
  have hsrc : p1NPre p1NLoc (ηe x₀) (Sum.inl (pt 2)) ∈ (φp).source := by
    have := p1NLoc_chart (p1ng_mem_source h2) (p1lCen_of_chart_lt (p1ng_mem_source h2) h21)
      (ηe x₀ (Sum.inl (pt 2)))
    change p1NLoc.ex ⟨pt 2, _⟩ ∈ _
    rw [this]
    exact (φp).map_target (by rw [S2_target]; exact mem_univ _)
  have hval : φp (p1NPre p1NLoc (ηe x₀) (Sum.inl (pt 2))) = v₀ := by
    have e1 : φp (p1NPre p1NLoc (ηe x₀) (Sum.inl (pt 2))) - φp (pt 2 : S2) = _ :=
      p1nf_chart_sub h2 h21 (ηe x₀ (Sum.inl (pt 2)))
    rw [p1ng_phi_pt2, sub_zero, tangentCoordChange_self (mem_extChartAt_source _)] at e1
    rw [e1, hv₀, p1ng1_loc_inr]
    exact hm₀ _ _ rfl
  have hU1 : ∀ᶠ y in 𝓝 (pt 2 : S2),
      ‖φp (p1NPre p1NLoc (ηe x₀) (Sum.inl y)) - v₀‖ < ρ / 2 := by
    have hcA : ContinuousAt (fun y : S2 => φp (p1NPre p1NLoc (ηe x₀) (Sum.inl y))) (pt 2) :=
      ContinuousAt.comp (f := fun y : S2 => p1NPre p1NLoc (ηe x₀) (Sum.inl y))
        (continuousAt_extChartAt' hsrc) (hpc.comp continuous_inl).continuousAt
    have h3 := (hcA.sub_const v₀).norm
    have h4 : ‖φp (p1NPre p1NLoc (ηe x₀) (Sum.inl (pt 2))) - v₀‖ < ρ / 2 := by
      rw [hval, sub_self, norm_zero]; positivity
    exact h3.eventually (gt_mem_nhds h4)
  have hU2 : ∀ᶠ y in 𝓝 (pt 2 : S2),
      ‖φp (p1NPre p1NLoc (ηe x₀) (Sum.inr y)) - v₀‖ < ρ / 2 := by
    have h3 := (hfr.continuousAt (x := pt 2)).sub_const v₀ |>.norm
    have h4 : ‖φp (p1NPre p1NLoc (ηe x₀) (Sum.inr (pt 2))) - v₀‖ < ρ / 2 := by
      rw [← hv₀, sub_self, norm_zero]; positivity
    exact h3.eventually (gt_mem_nhds h4)
  obtain ⟨S, hS1, hS⟩ := p1ng1_pt_nhds (hU1.and hU2)
  refine ⟨S, hS1, ?_⟩
  filter_upwards [p1ng1_near_sub hA δ h0 hmono hD hs0 (half_pos hρ) x₀] with x hx
  have hL : ∀ s, S ≤ s → ∀ t,
      ‖φp (p1NPre p1NLoc (ηe x) (Sum.inl (p1ng1Pt s t))) - v₀‖ < ρ := fun s hs t => by
    have e1 := hx.1 (p1ng1Pt s t) (p1ng1_pt_ne s t)
      (by linarith [p1ng1_norm_phi_pt (hS1.trans hs) t])
    have e2 := (hS s hs t).1
    have e3 := norm_add_le (φp (p1NPre p1NLoc (ηe x) (Sum.inl (p1ng1Pt s t))) -
      φp (p1NPre p1NLoc (ηe x₀) (Sum.inl (p1ng1Pt s t))))
      (φp (p1NPre p1NLoc (ηe x₀) (Sum.inl (p1ng1Pt s t))) - v₀)
    rw [sub_add_sub_cancel] at e3
    linarith
  have hR : ∀ s, S ≤ s → ∀ t,
      ‖φp (p1NPre p1NLoc (ηe x) (Sum.inr (p1ng1Pt s t))) - v₀‖ < ρ := fun s hs t => by
    have e1 := hx.2 (p1ng1Pt s t)
    have e2 := (hS s hs t).2
    have e3 := norm_add_le (φp (p1NPre p1NLoc (ηe x) (Sum.inr (p1ng1Pt s t))) -
      φp (p1NPre p1NLoc (ηe x₀) (Sum.inr (p1ng1Pt s t))))
      (φp (p1NPre p1NLoc (ηe x₀) (Sum.inr (p1ng1Pt s t))) - v₀)
    rw [sub_add_sub_cancel] at e3
    linarith
  refine ⟨fun y => hbO y _ ((hx.2 y).trans (by linarith)), fun s hs t => hbO (pt 2) _ (hL s hs t),
    fun β hβ a d ζ hN s hs hsR t => hbO (pt 2) _ ?_⟩
  -- the convex combination of the two readings
  have hy := p1ng1_pt_ne s t
  have hy1 : ‖φp (p1ng1Pt s t)‖ < 1 := by linarith [p1ng1_norm_phi_pt (hS1.trans hs) t]
  have hχ : nodeU_chart (p1ng1Pt s t) = expPolar (s + 1, t) := by
    rw [p1ng1Pt, nodeSa_chi_chi_symm]
  have hne : nodeU_chart (p1ng1Pt s t) ≠ 0 := by rw [hχ]; exact expPolar_ne_zero _
  have hy' : nodeU_chart.symm (nodeSa_c a / nodeU_chart (p1ng1Pt s t)) =
      p1ng1Pt (glLength a - s) (glTwist a - t) := by
    rw [hχ, p1nez_c_div]; rfl
  rw [p1NGl_eq_neck p1NLoc_affine hN β a hy hy1, (φp).right_inv (by rw [S2_target]; exact mem_univ _),
    nodeSec_G, if_neg hy, if_neg hne, hy']
  set c := nodeSec_b β (glLength a) (nodeU_chart (p1ng1Pt s t)) with hc
  have hc01 : 0 ≤ c ∧ c ≤ 1 := by
    rw [hc, nodeSec_b, if_neg hne]; exact ⟨(hβ.mem _).1, (hβ.mem _).2⟩
  have e1 := hL s hs t
  have e2 := hR (glLength a - s) (by linarith) (glTwist a - t)
  rw [(p1ng_pre_inl p1NLoc_affine hN hy hy1).2] at e1
  rw [(p1ng_pre_inr p1NLoc_affine hN _).2] at e2
  have hcv := (convex_ball v₀ ρ) (mem_ball_iff_norm.2 e1) (mem_ball_iff_norm.2 e2) hc01.1
    (sub_nonneg.2 hc01.2) (add_sub_cancel c 1)
  have e3 := mem_ball_iff_norm.1 hcv
  rw [smul_add, add_assoc] at e3
  exact e3

end C0

/-! ## 5. The target change in the chart at `e₂` -/

/-- **A `C^∞` extension of `φ g φ⁻¹`** from an open neighbourhood `O` of a compact set `K` with
`g(φ⁻¹ K)` in the domain of `φ`. -/
theorem p1ng1_exists_ext {g : S2 → S2} (hgs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) {K : Set E2}
    (hK : IsCompact K) (hKs : ∀ v ∈ K, g ((φp).symm v) ∈ (φp).source) :
    ∃ (O : Set E2) (Ge : E2 → E2), IsOpen O ∧ K ⊆ O ∧ ContDiff ℝ ∞ Ge ∧
      (∀ v ∈ O, g ((φp).symm v) ∈ (φp).source) ∧ ∀ v ∈ O, Ge v = φp (g ((φp).symm v)) := by
  have hUo : IsOpen (p1nnGO g) := isOpen_p1nnGO hgs.continuous
  obtain ⟨K₁, hK₁, hKK₁, hK₁U⟩ := exists_compact_between hK hUo hKs
  obtain ⟨K₂, hK₂, hK₁₂, hK₂U⟩ := exists_compact_between hK₁ hUo hK₁U
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, E2)
    (s := (interior K₂)ᶜ) (t := K₁) isOpen_interior.isClosed_compl hK₁.isClosed
    (disjoint_left.2 fun v hv hv' => hv (hK₁₂ hv'))
  refine ⟨interior K₁, fun v => f v • p1nnGRd g v, isOpen_interior, hKK₁, ?_,
    fun v hv => hK₁U (interior_subset hv), fun v hv => ?_⟩
  · refine p1mc_contDiff_smul_of_closed (K := K₂) f.contMDiff.contDiff (fun y hy => ?_)
      hK₂.isClosed hUo hK₂U (contDiffOn_p1nnGRd hgs)
    exact hf0 fun h => hy (interior_subset h)
  · have h1 : f v = 1 := hf1 (interior_subset hv)
    change f v • p1nnGRd g v = _
    rw [h1, one_smul]
    rfl

end GWMemoir
