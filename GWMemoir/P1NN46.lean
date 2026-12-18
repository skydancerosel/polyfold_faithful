import GWMemoir.P1NN45

/-!
# Two ghost-bubble charts of one stratum: the margin over `a = 0` for nearby centres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (the transitions between charts of the same type), for the
ghost-bubble charts `N_s(c)`, `N_s(c')` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The last hypothesis of `GWMemoir.p1nl_zero_slice_u` is the margin at the base point,
`4m ≤ 1 + ⟨c(y), g(N K(μ y, A, Z))⟩` for every `y`.  At `x = 0` (`A = Z = 0`) it is
`1 + ⟨c(y), g(μ(y))⟩` (`GWMemoir.p1nnIP_zero`), with `μ = μ_{y₁}`, `y₁ = M_c⁻¹(c'₁)`.  As
`c' → c`, `g = M_{c'}⁻¹ M_c → id` and `μ_{y₁} → id` uniformly (`y₁ → e₁`), and
`⟨c(y), y⟩ ≥ 0`, `‖c(y)‖ ≤ 1`; so the margin at `x = 0` is `≥ 1/2` for all `c'` near `c`
(**`p1nl_pair_margin0`**).  By `GWMemoir.p1nn_moved_near` it is then `≥ 1/4` at every `x` near
`0` (**`p1nl_pair_margin`**).

Together with `GWMemoir.p1nl_pair_data` this gives **`p1nl_pair_hyps`**: for every `c'` in a
neighbourhood of `c`, data for which all hypotheses of `GWMemoir.p1nl_zero_slice_u` other than
the base point hold, and the base point conditions hold for every `x₁` near `0`.

## Main results

* `p1nl_continuousAt_confT`, `p1nl_eventually_mu_close`: `μ_{y₁} → id` uniformly as `y₁ → e₁`;
* `p1nl_margin_of_close`: `1 + ⟨c(y), w⟩ ≥ 1/2` when `|w − y| < 1/2`;
* **`p1nl_pair_margin0`**, **`p1nl_pair_margin`**, **`p1nl_pair_hyps`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The domain maps near the identity -/

section Mu

/-- `y₁ ↦ (e₀, y₁, e₂)` is continuous at `e₁`. -/
lemma p1nl_continuousAt_confT : ContinuousAt p1nnConfT (pt 1 : S2) := by
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  have hv : Continuous fun y₁ : S2 => ((pt 0 : S2), y₁, (pt 2 : S2)) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  refine hv.continuousAt.congr ?_
  filter_upwards [isOpen_ne.mem_nhds p1nn_pt01.symm, isOpen_ne.mem_nhds p1nn_pt12] with y h0 h2
  exact (p1nnConfT_val h0 h2).symm

/-- `μ_{e₁} = id`. -/
lemma p1nl_mu_one (y : S2) : p1Mob (p1nnConfT (pt 1)) y = y := by
  rw [p1nnConfT_eq p1nn_pt01.symm p1nn_pt12]
  exact p1nnMu_one y

/-- `(y₁, y) ↦ μ_{y₁}(y)` is continuous at `(e₁, y)`. -/
lemma p1nl_continuousAt_mu (y : S2) :
    ContinuousAt (fun q : S2 × S2 => p1Mob (p1nnConfT q.1) q.2) (pt 1, y) := by
  have hp : ContinuousAt (fun q : S2 × S2 => ((p1nnConfT q.1, q.2) : p1Conf3 × S2)) (pt 1, y) :=
    (ContinuousAt.comp (f := fun q : S2 × S2 => q.1) (g := p1nnConfT) (x := ((pt 1 : S2), y))
      p1nl_continuousAt_confT continuousAt_fst).prodMk continuousAt_snd
  have hM : Continuous fun q : p1Conf3 × S2 => p1Mob q.1 q.2 := contMDiff_p1Mob.continuous
  exact ContinuousAt.comp (g := fun q : p1Conf3 × S2 => p1Mob q.1 q.2)
    (f := fun q : S2 × S2 => ((p1nnConfT q.1, q.2) : p1Conf3 × S2)) hM.continuousAt hp

/-- **`μ_{y₁} → id` uniformly** as `y₁ → e₁`. -/
theorem p1nl_eventually_mu_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y₁ in 𝓝 (pt 1 : S2), ∀ y : S2, dist (p1Mob (p1nnConfT y₁) y) y < ε := by
  have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (pt 1 : S2))
    (P := fun y₁ y => dist (p1Mob (p1nnConfT y₁) y) y < ε) fun y _ => by
      have hc : ContinuousAt (fun q : S2 × S2 => dist (p1Mob (p1nnConfT q.1) q.2) q.2)
          (pt 1, y) :=
        (p1nl_continuousAt_mu y).dist continuousAt_snd
      have h0 : dist (p1Mob (p1nnConfT (pt 1)) y) y < ε := by
        rw [p1nl_mu_one, dist_self]; exact hε
      exact hc.eventually (isOpen_lt continuous_id continuous_const |>.mem_nhds h0)
  exact h.mono fun y₁ hy₁ y => hy₁ y (mem_univ y)

end Mu

/-! ## 2. The margin at `x = 0` -/

section Margin0

/-- `‖c(x)‖ ≤ 1`. -/
lemma p1nl_norm_cen_le (x : E3) : ‖p1lCen x‖ ≤ 1 := by
  rw [p1lCen, norm_smul, norm_inv, norm_norm]
  by_cases h : ‖p1lM x‖ = 0
  · rw [h, inv_zero, zero_mul]; exact zero_le_one
  · rw [inv_mul_cancel₀ h]

/-- **The margin of a point close to `y`**: `1 + ⟨c(y), w⟩ ≥ 1/2` when `|w − y| < 1/2`. -/
theorem p1nl_margin_of_close {w y : S2} (h : dist w y < 1 / 2) :
    1 / 2 ≤ 1 + inner ℝ (p1lCen (y : E3)) (w : E3) := by
  have hd : ‖(w : E3) - y‖ < 1 / 2 := by rwa [Subtype.dist_eq, dist_eq_norm] at h
  have e : inner ℝ (p1lCen (y : E3)) (w : E3) =
      inner ℝ (p1lCen (y : E3)) (y : E3) + inner ℝ (p1lCen (y : E3)) ((w : E3) - y) := by
    rw [← inner_add_right, add_sub_cancel]
  have h1 := p1nn_inner_cen_nonneg y
  have h2 : |inner ℝ (p1lCen (y : E3)) ((w : E3) - y)| ≤ 1 / 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := p1nl_norm_cen_le (y : E3)
    nlinarith [norm_nonneg ((w : E3) - y), norm_nonneg (p1lCen (y : E3))]
  rw [e]
  linarith [neg_abs_le (inner ℝ (p1lCen (y : E3)) ((w : E3) - y))]

variable (c : p1Conf3)

/-- **`g ∘ μ_{y₁} → id` uniformly** as `c' → c`, `y₁ = M_c⁻¹(c'₁)`. -/
theorem p1nl_eventually_gmu_close :
    ∀ᶠ c' in 𝓝 c, ∀ y : S2,
      dist (p1MobInv c' (p1Mob c (p1Mob (p1nnConfT (p1MobInv c (p1Pt c' 1))) y))) y < 1 / 2 := by
  filter_upwards [p1nl_eventually_close c (ε := 1 / 4) (by norm_num),
    p1nl_tendsto_y c (p1nl_eventually_mu_close (ε := 1 / 4) (by norm_num))] with c' hg hμ y
  calc dist (p1MobInv c' (p1Mob c (p1Mob (p1nnConfT (p1MobInv c (p1Pt c' 1))) y))) y
      ≤ dist (p1MobInv c' (p1Mob c (p1Mob (p1nnConfT (p1MobInv c (p1Pt c' 1))) y)))
          (p1Mob (p1nnConfT (p1MobInv c (p1Pt c' 1))) y) +
        dist (p1Mob (p1nnConfT (p1MobInv c (p1Pt c' 1))) y) y := dist_triangle _ _ _
    _ < 1 / 4 + 1 / 4 := add_lt_add (hg _) (hμ y)
    _ = 1 / 2 := by norm_num

/-- **The margin at `x = 0` for nearby centres**: for all `c'` near `c` and every chart point
`κ₀` (in the chart at `z`) of `y₁ = M_c⁻¹(c'₁)`, the margin at `(ι⁻¹ κ₀, y, 0, 0)` is
`≥ 4 · 1/8` for every `y`. -/
theorem p1nl_pair_margin0 :
    ∀ᶠ c' in 𝓝 c, ∀ (z : S2) (κ₀ : E2),
      (extChartAt 𝓘(ℝ, E2) z).symm κ₀ = p1MobInv c (p1Pt c' 1) → ∀ y : S2,
        4 * (1 / 8 : ℝ) ≤ p1nnIP (p1nnQc z) (p1MobInv c' ∘ p1Mob c) (t4zlR.symm κ₀, y, 0, 0) := by
  filter_upwards [p1nl_eventually_gmu_close c] with c' hc' z κ₀ hκ y
  rw [p1nnIP_zero, p1nnMuQ_apply, p1nnQc_symm, hκ]
  have := p1nl_margin_of_close (hc' y)
  have e : (4 : ℝ) * (1 / 8) = 1 / 2 := by norm_num
  rw [e]
  exact this

end Margin0

/-! ## 3. The margin near `x = 0`, and all hypotheses for nearby centres -/

section Near

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **The margin near `x = 0`**: if `G` is continuous on `‖x‖ < r₀`, `r₀ > 0`, `G 0 = 0`,
`ψ_z⁻¹(κ₀) ≠ e₀, e₂`, `g` is continuous and the margin at `(ι⁻¹ κ₀, y, 0, 0)` is `≥ 4m` for every
`y`, then for every `x` near `0` the margin at `(ι⁻¹(κ₀ + G x), y, A, Z)` is `≥ 4 · m/2`. -/
theorem p1nl_pair_margin (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1) {gf : S2 → S2}
    (hg : Continuous gf) {r₀ : ℝ} {z : S2} {κ₀ : E2} {G : EU 0 → E2} (hr₀ : 0 < r₀)
    (hGc : ContinuousOn G {x | ‖x‖ < r₀}) (hG0 : G 0 = 0)
    (hy0 : (extChartAt 𝓘(ℝ, E2) z).symm κ₀ ≠ pt 0)
    (hy2 : (extChartAt 𝓘(ℝ, E2) z).symm κ₀ ≠ pt 2) {m : ℝ} (hm : 0 < m)
    (hmar0 : ∀ y : S2, 4 * m ≤ p1nnIP (p1nnQc z) gf (t4zlR.symm κ₀, y, 0, 0)) :
    ∀ᶠ x in 𝓝 (0 : EU 0), ∀ y : S2, 4 * (m / 2) ≤ p1nnIP (p1nnQc z) gf
      (t4zlR.symm (κ₀ + G x), y,
        p1nnAq hA δ h0 hmono hD (p1nnQc z) ((t4zlR.symm (κ₀ + G x) : ℂ), x) y,
        p1nnZq hA δ h0 hmono hD (p1nnQc z) p1nnPhiB ((t4zlR.symm (κ₀ + G x) : ℂ), x) y) := by
  obtain ⟨As⟩ := ncM_sectionAtlas
  have hx₀ : t4zlR.symm (κ₀ + G 0) ∈ p1nnLamQ (p1nnQc z) := by
    rw [hG0, add_zero]
    change p1nnQc z (t4zlR.symm κ₀) ≠ pt 0 ∧ p1nnQc z (t4zlR.symm κ₀) ≠ pt 2
    rw [p1nnQc_symm]
    exact ⟨hy0, hy2⟩
  obtain ⟨BX, hBXo, hBX₁, hBXΛ, X, hXs, hXr⟩ := p1nn_exists_inputs hA δ h0 hmono hD hG h1 As δ
    h0 hmono (contMDiff_p1nnQc z) hx₀
  have h00 : ‖(0 : EU 0)‖ < r₀ := by rw [norm_zero]; exact hr₀
  have hmar₁ : ∀ y : S2, 4 * m ≤ p1nnIP (p1nnQc z) gf (t4zlR.symm (κ₀ + G 0), y,
      p1nnAq hA δ h0 hmono hD (p1nnQc z) ((t4zlR.symm (κ₀ + G 0) : ℂ), 0) y,
      p1nnZq hA δ h0 hmono hD (p1nnQc z) p1nnPhiB ((t4zlR.symm (κ₀ + G 0) : ℂ), 0) y) := by
    intro y
    rw [p1nnAq_zero, p1nnZq_zero, hG0, add_zero]
    exact hmar0 y
  have h := p1nn_moved_near hA δ h0 hmono hD (contMDiff_p1nnQc z) hg hBXo hBXΛ
    ((hXs 0).continuousOn_base) (fun q hq => ⟨(hXr q hq).2.1, (hXr q hq).2.2.1⟩) κ₀ hGc h00
    hBX₁ hm hmar₁ one_pos
  filter_upwards [h] with x hx y
  have e : 4 * (m / 2) = 2 * m := by ring
  rw [e]
  exact hx.2.2.1 y

/-- **All hypotheses of the overlap over `a = 0` for nearby centres** (except the base point
itself): for every `c'` in a neighbourhood of `c`, `_hg` holds, and there are `r₀, z, κ₀, G` and a
family `ρ, Λ, d` satisfying `_hQe, _hQ, _hGc, _hGs, _hd, _hΛ, _hΛb, _hF` of
`GWMemoir.p1nl_zero_slice_u`, and `m > 0` such that for every `x₁` near `0`: `‖x₁‖ < r₀`,
`κ₀ + G x₁ ∈ ball κ₀ ρ` and the margin at `x₁` is `≥ 4m`. -/
theorem p1nl_pair_hyps (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1) (c : p1Conf3) :
    ∀ᶠ c' in 𝓝 c,
      (∀ v : E2, ‖v‖ < 1 → (p1MobInv c' ∘ p1Mob c) ((φ₂).symm v) ∈ (φ₂).source) ∧
      ∃ (r₀ : ℝ) (z : S2) (κ₀ : E2) (G : EU 0 → E2), 0 < r₀ ∧
        (∀ x : EU 0, ‖x‖ < r₀ →
          p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x))) = p1Pt c' 1) ∧
        (∀ x : EU 0, ‖x‖ < r₀ → ∀ y : S2,
          p1nnU0 c x (Sum.inl y) = p1Pt c' 1 → y = (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x)) ∧
        ContinuousOn G {x | ‖x‖ < r₀} ∧
        IsScSmooth (F := ScBanach.const E2) {x : EU 0 | ‖x‖ < r₀} G ∧
        ∃ (ρF : ℝ) (Λ dd : ℂ × E2 → ℂ), ContDiff ℝ ∞ Λ ∧ ContDiff ℝ ∞ dd ∧
          (∀ p, ‖Λ p - 1‖ ≤ 1 / 8) ∧ P1NNFam1 z κ₀ ρF Λ dd ∧
          ∃ m : ℝ, 0 < m ∧ ∀ᶠ x₁ in 𝓝 (0 : EU 0), ‖x₁‖ < r₀ ∧ κ₀ + G x₁ ∈ ball κ₀ ρF ∧
            ∀ y : S2, 4 * m ≤ p1nnIP (p1nnQc z) (p1MobInv c' ∘ p1Mob c)
              (t4zlR.symm (κ₀ + G x₁), y,
                p1nnAq hA δ h0 hmono hD (p1nnQc z) ((t4zlR.symm (κ₀ + G x₁) : ℂ), x₁) y,
                p1nnZq hA δ h0 hmono hD (p1nnQc z) p1nnPhiB
                  ((t4zlR.symm (κ₀ + G x₁) : ℂ), x₁) y) := by
  filter_upwards [p1nl_pair_data hA δ h0 hmono hD hG h1 c, p1nl_pair_margin0 c,
    p1nl_tendsto_y c (p1nl_good_y hG h1)] with c' hdat hmar hgood
  obtain ⟨hg, r₀, z, κ₀, G, hr₀, hQe, hQ, hGc, hGs, hG0, hκ, ρF, Λ, dd, hρF, hΛ, hd, hΛb, hF⟩ :=
    hdat
  obtain ⟨-, -, hy0, hy2, -⟩ := hgood
  have hgc : Continuous (p1MobInv c' ∘ p1Mob c) :=
    (contMDiff_p1MobInv_left c').continuous.comp (contMDiff_p1Mob_left c).continuous
  have hm := p1nl_pair_margin hA δ h0 hmono hD hG h1 hgc hr₀ hGc hG0 (hκ ▸ hy0) (hκ ▸ hy2)
    (by norm_num : (0 : ℝ) < 1 / 8) (hmar z κ₀ hκ)
  refine ⟨hg, r₀, z, κ₀, G, hr₀, hQe, hQ, hGc, hGs, ρF, Λ, dd, hΛ, hd, hΛb, hF, 1 / 8 / 2,
    by norm_num, ?_⟩
  filter_upwards [p1nl_pair_data_ball hA δ h0 hmono hD hr₀ hGc hG0 hρF, hm] with x a b
  exact ⟨a.1, a.2, b⟩

end Near

/-! ## 4. Witness -/

/-- **Witness for `p1nl_margin_of_close`**: `w = y`. -/
theorem p1nl_margin_of_close_witness (y : S2) : 1 / 2 ≤ 1 + inner ℝ (p1lCen (y : E3)) (y : E3) :=
  p1nl_margin_of_close (by rw [dist_self]; norm_num)

end GWMemoir
