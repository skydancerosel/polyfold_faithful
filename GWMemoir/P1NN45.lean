import GWMemoir.P1NN44

/-!
# Two ghost-bubble charts of one stratum: the data of the overlap over `a = 0` for nearby centres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (the transitions between charts of the same type), for the
ghost-bubble charts `N_s(c)`, `N_s(c')` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

`GWMemoir.p1nl_zero_slice_u` describes the overlap over `a = 0` under hypotheses on the pair
`(c, c')`: the map `g = M_{c'}⁻¹ ∘ M_c` sends the disc `|φ₂| < 1` into the chart at `e₂`
(`_hg`); the moved stabilization point `Q(x) = ψ_z⁻¹(κ₀ + G x)` with `G` sc-smooth
(`_hQe`, `_hQ`, `_hGc`, `_hGs`, from `GWMemoir.p1nn_q0_fun`); the family of the domain maps
(`P1NNFam1`, from `GWMemoir.p1nn_fam1_exists`).  Here all of these are obtained for every `c'` in a
neighbourhood of `c` (depending only on `c` and the atlas), with in addition `G 0 = 0`, so that
`κ₀ + G x₁` lies in the ball of the family for all small `x₁`.

The moved point at `x = 0` is `y = M_c⁻¹(c'₁)`, which is `e₁` at `c' = c`.  The conditions on `y`
(outside the neck region `p1nzpN A`, not `e₀, e₂, −e₂`, and `λ(χ(y))` close to `1`) are open
and hold at `e₁`; `c' ↦ M_c⁻¹(c'₁)` is continuous.  That `e₁` lies outside the neck region uses
`GlueCharts`: the nodes of the atlas are distinct (`p1nl_node_injective`), so there are at most
two of them and the radius of the neck region is `≤ 2 e^{−4π} < 1 = |χ(e₁)|`.

## Main results

* `p1nl_node_injective`, `p1nl_nn_le_two`, `p1nl_rho_lt_one`, **`p1nl_pt1_not_mem_N`**;
* **`p1nl_eventually_hg`**: `_hg` for all `c'` near `c`;
* `p1nl_eventually_close`: `g → id` uniformly as `c' → c`;
* `p1nl_good_y`: the open conditions on the moved point hold near `e₁`;
* **`p1nl_pair_data`**: for all `c'` near `c`, `_hg` and data `r₀, z, κ₀, G, ρ, Λ, d` satisfying
  `_hQe`, `_hQ`, `_hGc`, `_hGs`, `G 0 = 0`, and the family hypotheses of
  `GWMemoir.p1nl_zero_slice_u`;
* `p1nl_pair_data_ball`: for such data, `κ₀ + G x` lies in the ball of the family for all `x`
  near `0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)
open Neck.Trans257 (lift257_η)

local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The point `e₁` lies outside the neck region -/

section Neck

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}

/-- **The nodes of an atlas with `GlueCharts` are distinct**: each node lies in the source of
its chart, and the sources of distinct charts are disjoint. -/
theorem p1nl_node_injective (hG : GlueCharts A) : Injective A.node := fun j j' h => by
  by_contra hne
  have h1 : A.node j ∈ (A.hol j).source := (A.isHol j).1
  have h2 : A.node j' ∈ (A.hol j').source := (A.isHol j').1
  rw [← h] at h2
  exact Set.disjoint_left.1 (hG.disjoint j j' hne) h1 h2

/-- **At most two nodes.** -/
theorem p1nl_nn_le_two (hG : GlueCharts A) : A.nn ≤ 2 := by
  classical
  set f : Fin A.nn → Bool := fun j => decide (A.node j = Sum.inl (pt 2)) with hf
  have hinj : Injective f := by
    intro j j' e
    apply p1nl_node_injective hG
    rcases A.node_cases j with h | h <;> rcases A.node_cases j' with h' | h'
    · rw [h, h']
    · exfalso
      simp [hf, h, h'] at e
      exact e rfl
    · exfalso
      simp [hf, h, h'] at e
      exact e rfl
    · rw [h, h']
  have := Fintype.card_le_of_injective f hinj
  simpa using this

lemma p1nl_exp_lt_half : Real.exp (-2 * Real.pi * (1 + 1)) < 1 / 2 := by
  have h1 : 2 < Real.exp (2 * Real.pi * (1 + 1)) := by
    have := Real.add_one_le_exp (2 * Real.pi * (1 + 1))
    nlinarith [Real.pi_gt_three]
  have h2 : Real.exp (-2 * Real.pi * (1 + 1)) = (Real.exp (2 * Real.pi * (1 + 1)))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [h2]
  have hpos : 0 < Real.exp (2 * Real.pi * (1 + 1)) := Real.exp_pos _
  rw [inv_lt_comm₀ hpos (by norm_num), one_div, inv_inv]
  exact h1

/-- **The radius of the neck region is `< 1`.** -/
theorem p1nl_rho_lt_one (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1) : p1nzpRho A < 1 := by
  have e : p1nzpRho A = A.nn * Real.exp (-2 * Real.pi * (1 + 1)) := by
    rw [p1nzpRho]
    simp only [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [e]
  have hn : (A.nn : ℝ) ≤ 2 := by exact_mod_cast p1nl_nn_le_two hG
  have hpos : 0 < Real.exp (-2 * Real.pi * (1 + 1)) := Real.exp_pos _
  have := p1nl_exp_lt_half
  calc (A.nn : ℝ) * Real.exp (-2 * Real.pi * (1 + 1)) ≤ 2 * Real.exp (-2 * Real.pi * (1 + 1)) :=
        mul_le_mul_of_nonneg_right hn hpos.le
    _ < 2 * (1 / 2) := mul_lt_mul_of_pos_left this two_pos
    _ = 1 := by norm_num

/-- **`e₁` lies outside the neck region.** -/
theorem p1nl_pt1_not_mem_N (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1) :
    (pt 1 : S2) ∉ p1nzpN A := by
  rintro ⟨z, hz, hzp⟩
  have e : z = Complex.I := by
    rw [← nodeU_chart_pt1, ← hzp, nodeSa_chi_chi_symm]
  rw [mem_closedBall, dist_zero_right, e, Complex.norm_I] at hz
  exact absurd (lt_of_le_of_lt hz (p1nl_rho_lt_one hG h1)) (lt_irrefl _)

end Neck

/-! ## 2. Nearby centres -/

section Near

variable (c : p1Conf3)

/-- `(c', y) ↦ M_{c'}⁻¹(M_c y)` is continuous. -/
lemma p1nl_continuous_g :
    Continuous fun q : p1Conf3 × S2 => p1MobInv q.1 (p1Mob c q.2) :=
  contMDiff_p1MobInv.continuous.comp
    (continuous_fst.prodMk ((contMDiff_p1Mob_left c).continuous.comp continuous_snd))

/-- **`g` maps a compact set into an open set containing it**, for all `c'` near `c`. -/
theorem p1nl_eventually_mapsTo {K U : Set S2} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) : ∀ᶠ c' in 𝓝 c, ∀ y ∈ K, p1MobInv c' (p1Mob c y) ∈ U := by
  refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
  have hc := (p1nl_continuous_g c).continuousAt (x := (c, y))
  have hm : p1MobInv c (p1Mob c y) ∈ U := by rw [p1MobInv_p1Mob]; exact hKU hy
  exact hc.eventually (hU.mem_nhds hm)

/-- **`g → id` uniformly** as `c' → c`. -/
theorem p1nl_eventually_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c' in 𝓝 c, ∀ y : S2, dist (p1MobInv c' (p1Mob c y)) y < ε := by
  have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := c)
    (P := fun c' y => dist (p1MobInv c' (p1Mob c y)) y < ε) fun y _ => by
      have hc : ContinuousAt (fun q : p1Conf3 × S2 => dist (p1MobInv q.1 (p1Mob c q.2)) q.2)
          (c, y) :=
        ((p1nl_continuous_g c).dist continuous_snd).continuousAt
      have h0 : dist (p1MobInv c (p1Mob c y)) y < ε := by
        rw [p1MobInv_p1Mob, dist_self]; exact hε
      exact hc.eventually (isOpen_lt continuous_id continuous_const |>.mem_nhds h0)
  exact h.mono fun c' hc' y => hc' y (mem_univ y)

/-- **The hypothesis `_hg` for all `c'` near `c`**: `g = M_{c'}⁻¹ ∘ M_c` sends the disc
`|φ₂| < 1` into the chart at `e₂`. -/
theorem p1nl_eventually_hg :
    ∀ᶠ c' in 𝓝 c, ∀ v : E2, ‖v‖ < 1 → (p1MobInv c' ∘ p1Mob c) ((φ₂).symm v) ∈ (φ₂).source := by
  set K : Set S2 := (φ₂).symm '' closedBall (0 : E2) 1 with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall (0 : E2) 1).image (contMDiff_s2_symm (pt 2 : S2)).continuous
  have hKU : K ⊆ (φ₂).source := by
    rintro _ ⟨v, -, rfl⟩
    exact (φ₂).map_target (by rw [S2_target]; trivial)
  have hU : IsOpen (φ₂).source := by
    rw [extChartAt_source]; exact (chartAt E2 (pt 2 : S2)).open_source
  filter_upwards [p1nl_eventually_mapsTo c hKc hU hKU] with c' hc' v hv
  exact hc' _ ⟨v, mem_closedBall_zero_iff.2 hv.le, rfl⟩

/-- **The moved point at `x = 0`** is `M_c⁻¹(c'₁)`; it tends to `e₁` as `c' → c`. -/
theorem p1nl_tendsto_y :
    Tendsto (fun c' : p1Conf3 => p1MobInv c (p1Pt c' 1)) (𝓝 c) (𝓝 (pt 1)) := by
  have hc : Continuous fun c' : p1Conf3 => p1MobInv c (p1Pt c' 1) :=
    (contMDiff_p1MobInv_left c).continuous.comp
      ((continuous_fst.comp continuous_snd).comp continuous_subtype_val)
  have e : p1MobInv c (p1Pt c 1) = pt 1 := p1MobInv_eval c 1
  convert hc.tendsto c using 2
  exact e.symm

end Near

/-! ## 3. The conditions on the moved point -/

section Good

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}

/-- **The open conditions on the moved point hold near `e₁`**: outside the neck region, not
`−e₂, e₀, e₂`, and `|λ(χ(y)) − 1| < min 1 (η/2)`. -/
theorem p1nl_good_y (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1) :
    ∀ᶠ y in 𝓝 (pt 1 : S2), y ∉ p1nzpN A ∧ y ≠ -pt 2 ∧ y ≠ pt 0 ∧ y ≠ pt 2 ∧
      ‖p1nnLam (nodeU_chart y) - 1‖ < min 1 (lift257_η / 2) := by
  have e1 : ∀ᶠ y in 𝓝 (pt 1 : S2), y ∉ p1nzpN A :=
    (p1nzp_isCompact_N A).isClosed.isOpen_compl.mem_nhds (p1nl_pt1_not_mem_N hG h1)
  have e2 : ∀ᶠ y in 𝓝 (pt 1 : S2), y ≠ -pt 2 := isOpen_ne.mem_nhds (pt_ne_neg 1)
  have e3 : ∀ᶠ y in 𝓝 (pt 1 : S2), y ≠ pt 0 := isOpen_ne.mem_nhds p1nn_pt01.symm
  have e4 : ∀ᶠ y in 𝓝 (pt 1 : S2), y ≠ pt 2 := isOpen_ne.mem_nhds p1nn_pt12
  -- continuity of `y ↦ λ(χ(y))` at `e₁`
  have hsrc : (pt 1 : S2) ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff _).2 (pt_ne_neg 1)
  have hχ : ContinuousAt (nodeU_chart : S2 → ℂ) (pt 1) := nodeU_chart.continuousAt hsrc
  have hden : Complex.I * (1 - nodeU_chart (pt 1)) ≠ 0 := by
    rw [nodeU_chart_pt1]
    refine mul_ne_zero Complex.I_ne_zero (sub_ne_zero.2 ?_)
    intro h
    have := congrArg Complex.im h
    simp at this
  have hlam : ContinuousAt (fun y : S2 => p1nnLam (nodeU_chart y)) (pt 1) := by
    unfold p1nnLam
    exact ((hχ.mul continuousAt_const).div (continuousAt_const.mul (continuousAt_const.sub hχ))
      hden)
  have hlam1 : p1nnLam (nodeU_chart (pt 1)) = 1 := by rw [nodeU_chart_pt1, p1nnLam_I]
  have hm : 0 < min 1 (lift257_η / 2) := lt_min one_pos (half_pos p1nn_eta_pos)
  have e5 : ∀ᶠ y in 𝓝 (pt 1 : S2), ‖p1nnLam (nodeU_chart y) - 1‖ < min 1 (lift257_η / 2) := by
    have h := (hlam.sub (continuousAt_const (y := (1 : ℂ)))).norm
    have h0 : ‖p1nnLam (nodeU_chart (pt 1)) - 1‖ < min 1 (lift257_η / 2) := by
      rw [hlam1, sub_self, norm_zero]; exact hm
    exact h.eventually (isOpen_lt continuous_id continuous_const |>.mem_nhds h0)
  filter_upwards [e1, e2, e3, e4, e5] with y a1 a2 a3 a4 a5
  exact ⟨a1, a2, a3, a4, a5⟩

end Good

/-! ## 4. The data of the overlap over `a = 0` for nearby centres -/

section Data

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **The data of the overlap over `a = 0` for every `c'` near `c`**: `_hg`, and `r₀ > 0`, `z`,
`κ₀`, `G` with `_hQe`, `_hQ`, `_hGc`, `_hGs` of `GWMemoir.p1nl_zero_slice_u` and `G 0 = 0`,
`ψ_z⁻¹(κ₀) = M_c⁻¹(c'₁)`, and a family `ρ > 0`, `Λ`, `d` with `_hd`, `_hΛ`, `_hΛb`, `_hF`. -/
theorem p1nl_pair_data (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1) (c : p1Conf3) :
    ∀ᶠ c' in 𝓝 c,
      (∀ v : E2, ‖v‖ < 1 → (p1MobInv c' ∘ p1Mob c) ((φ₂).symm v) ∈ (φ₂).source) ∧
      ∃ (r₀ : ℝ) (z : S2) (κ₀ : E2) (G : EU 0 → E2), 0 < r₀ ∧
        (∀ x : EU 0, ‖x‖ < r₀ →
          p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x))) = p1Pt c' 1) ∧
        (∀ x : EU 0, ‖x‖ < r₀ → ∀ y : S2,
          p1nnU0 c x (Sum.inl y) = p1Pt c' 1 → y = (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x)) ∧
        ContinuousOn G {x | ‖x‖ < r₀} ∧
        IsScSmooth (F := ScBanach.const E2) {x : EU 0 | ‖x‖ < r₀} G ∧
        G 0 = 0 ∧ (extChartAt 𝓘(ℝ, E2) z).symm κ₀ = p1MobInv c (p1Pt c' 1) ∧
        ∃ (ρF : ℝ) (Λ dd : ℂ × E2 → ℂ), 0 < ρF ∧ ContDiff ℝ ∞ Λ ∧ ContDiff ℝ ∞ dd ∧
          (∀ p, ‖Λ p - 1‖ ≤ 1 / 8) ∧ P1NNFam1 z κ₀ ρF Λ dd := by
  filter_upwards [p1nl_eventually_hg c, p1nl_tendsto_y c (p1nl_good_y hG h1)] with c' hg hy
  obtain ⟨hyN, hyn, hy0, hy2, hylam⟩ := hy
  set y := p1MobInv c (p1Pt c' 1) with hydef
  refine ⟨hg, ?_⟩
  obtain ⟨r₀, z, κ, G, hr₀, hQe, hQ, hGc, hGs⟩ := p1nn_q0_fun hA δ h0 hmono hD (c := c) (c' := c')
    hyN
  -- the value at `x = 0`
  have hU0 : ∀ y' : S2, p1nnU0 c (0 : EU 0) (Sum.inl y') = p1Mob c y' := fun y' => by
    change p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD 0) (Sum.inl y') = _
    rw [p1NEta_zero hA δ h0 hmono hD]
    exact p1NMap0_of_zero p1NLoc c rfl
  have hQ0 : (extChartAt 𝓘(ℝ, E2) z).symm (κ + G 0) = y := by
    have e := hQe 0 (by rw [norm_zero]; exact hr₀)
    rw [hU0] at e
    rw [hydef, ← e, p1MobInv_p1Mob]
  -- recentre: `κ₀ = κ + G 0`, `G' = G - G 0`
  set κ₀ := κ + G 0 with hκ₀
  set G' : EU 0 → E2 := fun x => G x - G 0 with hG'
  have hsum : ∀ x, κ₀ + G' x = κ + G x := fun x => by
    change κ + G 0 + (G x - G 0) = κ + G x
    abel
  have hU : IsOpen {x : EU 0 | ‖x‖ < r₀} := isOpen_lt continuous_norm continuous_const
  have hUd : IsScDomain EU {x : EU 0 | ‖x‖ < r₀} := p1nsi_isScDomain hU
  have hG's : IsScSmooth (F := ScBanach.const E2) {x : EU 0 | ‖x‖ < r₀} G' := by
    have hc : IsScSmooth (E := EU) (F := ScBanach.const E2) {x : EU 0 | ‖x‖ < r₀}
        fun _ => -G 0 :=
      isScSmooth_const_of_mem_smooth hUd
        ((ScScale.mem_smooth_iff _).2 fun m => ⟨-G 0, ScBanach.const_toBase _ m (-G 0)⟩)
    have h := IsScSmooth.add hUd hGs hc
    refine IsScSmooth.congr hUd (fun x _ => ?_) h
    change G x + -G 0 = G x - G 0
    abel
  -- the family
  have hlam1 : ‖p1nnLam (nodeU_chart y) - 1‖ < 1 := lt_of_lt_of_le hylam (min_le_left _ _)
  have hlameta : ‖p1nnLam (nodeU_chart y) - 1‖ < lift257_η / 2 :=
    lt_of_lt_of_le hylam (min_le_right _ _)
  have hCh : p1nnChLam z κ₀ = p1nnLam (nodeU_chart y) := by
    rw [p1nnChLam, hκ₀, hQ0]
  have hκU : κ₀ ∈ p1nnChU z := by
    refine ⟨by rw [S2_target]; trivial, ?_⟩
    change (extChartAt 𝓘(ℝ, E2) z).symm κ₀ ≠ -pt 2 ∧ (extChartAt 𝓘(ℝ, E2) z).symm κ₀ ≠ pt 0 ∧
      (extChartAt 𝓘(ℝ, E2) z).symm κ₀ ≠ pt 2
    rw [hκ₀, hQ0]
    exact ⟨hyn, hy0, hy2⟩
  have hsl : p1nnChLam z κ₀ ∈ Complex.slitPlane := by
    rw [hCh]
    have := Complex.mem_slitPlane_of_norm_lt_one hlam1
    rwa [add_sub_cancel] at this
  have hS : ‖p1nnChLam z κ₀ - 1‖ * ‖p1nnE (1 - 1)‖ < lift257_η / 2 := by
    have hE : p1nnE ((1 : ℂ) - 1) = 1 := by simp [p1nnE]
    rw [hE, norm_one, mul_one, hCh]
    exact hlameta
  obtain ⟨ρF, Λ, dd, hρF, hΛ, hd, hΛb, hF⟩ := p1nn_fam1_exists hκU hsl hS
  refine ⟨r₀, z, κ₀, G', hr₀, fun x hx => ?_, fun x hx y' hy' => ?_, ?_, hG's, ?_, hQ0,
    ρF, Λ, dd, hρF, hΛ, hd, hΛb, hF⟩
  · rw [hsum]; exact hQe x hx
  · rw [hsum]; exact hQ x hx y' hy'
  · exact hGc.sub continuousOn_const
  · simp [hG']

/-- **The base point condition `_hb₁` for small `x₁`**: if `G` is continuous on `‖x‖ < r₀`,
`r₀ > 0`, `G 0 = 0` and `ρ > 0`, then `κ₀ + G x ∈ ball κ₀ ρ` for all `x` near `0`. -/
theorem p1nl_pair_data_ball {r₀ ρF : ℝ} {κ₀ : E2} {G : EU 0 → E2} (hr₀ : 0 < r₀)
    (hGc : ContinuousOn G {x | ‖x‖ < r₀}) (hG0 : G 0 = 0) (hρF : 0 < ρF) :
    ∀ᶠ x in 𝓝 (0 : EU 0), ‖x‖ < r₀ ∧ κ₀ + G x ∈ ball κ₀ ρF := by
  have hU : IsOpen {x : EU 0 | ‖x‖ < r₀} := isOpen_lt continuous_norm continuous_const
  have h0U : (0 : EU 0) ∈ {x : EU 0 | ‖x‖ < r₀} := by
    change ‖(0 : EU 0)‖ < r₀; rw [norm_zero]; exact hr₀
  have hc : ContinuousAt (fun x => κ₀ + G x) 0 :=
    continuousAt_const.add (hGc.continuousAt (hU.mem_nhds h0U))
  have hm : κ₀ + G 0 ∈ ball κ₀ ρF := by rw [hG0, add_zero]; exact mem_ball_self hρF
  filter_upwards [hU.mem_nhds h0U, hc.eventually (isOpen_ball.mem_nhds hm)] with x a b
  exact ⟨a, b⟩

end Data

/-! ## 5. Witness -/

/-- **Witness for the neighbourhoods of `p1nl_pair_data`**: `c` itself lies in every
neighbourhood of `c`, and at `c' = c` the moved point at `x = 0` is `e₁`. -/
theorem p1nl_pair_data_witness (c : p1Conf3) :
    p1MobInv c (p1Pt c 1) = pt 1 ∧
      ∀ v : E2, ‖v‖ < 1 → (p1MobInv c ∘ p1Mob c) ((φ₂).symm v) ∈ (φ₂).source := by
  refine ⟨p1MobInv_eval c 1, fun v _ => ?_⟩
  change p1MobInv c (p1Mob c _) ∈ _
  rw [p1MobInv_p1Mob]
  exact (φ₂).map_target (by rw [S2_target]; trivial)

end GWMemoir
