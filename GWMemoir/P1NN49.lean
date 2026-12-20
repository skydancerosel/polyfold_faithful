import GWMemoir.P1NN48

/-!
# Two ghost-bubble charts of one stratum: the preimage of the moved stabilization point over `a ≠ 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.15 (the
moved stabilization point of the transitions between charts of the same type), for the
ghost-bubble charts `N_s(c)`, `N_s(c')` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

For `q = (a, η)`, `a ≠ 0`, the transition `N_s(c) → N_s(c')` gives `p` with
`u_q(μ_p⁻¹(−e₂)) = c'₁` (`GWMemoir.p1nn_tau_ne_spec`).  Here the point `w` with
`u_q(w) = c'₁` is shown to be `Ψ_a(Q)` for `Q` the solution on the main sphere over `a = 0`
(`GWMemoir.p1nn_tau_zero_q0`), when `y' = M_c⁻¹(c'₁)` satisfies `‖φ(y')‖ ≥ 3/2` (`φ` the chart at
`e₂`; `‖φ(e₁)‖ = 2`).  The argument is the one of `GWMemoir.p1nsg_gl_sig` with the neck region
`‖φ‖ < 1/2`: there the glued map has `‖φ‖ < 1/2 + 1 = 3/2`; elsewhere it is `exp_{u₀}(η)` on the
main sphere (`p1NGl_of_far`, `2e^{−2π} < 1/2`).

* **`p1nc_lf_gl_unique`**: `⊕_a exp_{u₀}(η)(z) = y'` only for `z = Q`;
* **`p1nc_lf_mapSa_unique`**: `M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹` takes the value `M_c(y')` only at
  `Ψ_a(Q) = nodeSa_mob (nodeSa_c a) Q`;
* **`p1nc_lf_usa_unique`**: the chart form, for `x` in the chart `N_s(c)` of radius `r`
  (`P1NFRad`) over `a ≠ 0`: `u_x(w) = c'₁` only for `w = Ψ_a(Q(x))`, if `Q(x)` is the only
  solution of `u_x(y) = c'₁` on the main sphere over `a = 0`;
* **`p1nc_lf_tau_ne`**: hence the point `p` of `p1nn_tau_ne_spec` has `μ_p(Ψ_a(Q x)) = −e₂`,
  and with `GWMemoir.p1nc_lf_chi_p`, `p ≠ −e₂`, `χ(p) = π(c(a), χ(Q x))` and
  `a(τ q) = p1ncLfA a (χ(Q x))` (`GWMemoir.p1nc_lf_apar`).
* `p1nc_lf_phi_pt1`: `y' = e₁` (`c' = c`) satisfies `‖φ(y')‖ ≥ 3/2`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-- The chart of `S²` at `e₂`. -/
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The glued map -/

section Glued

variable {η : Section E2 twoSpheres} {ζ : twoSpheres.S → E2} {d : ℝ} {β : ℝ → ℝ} {a : ℂ}

lemma p1nc_lf_exp_small : 2 * Real.exp (-(2 * Real.pi)) < 1 / 2 := by
  have h1 : 2 * Real.pi + 1 ≤ Real.exp (2 * Real.pi) := by
    have := Real.add_one_le_exp (2 * Real.pi); linarith
  have h2 : (4 : ℝ) < Real.exp (2 * Real.pi) := by nlinarith [Real.pi_gt_three]
  rw [Real.exp_neg]
  have h3 : 0 < Real.exp (2 * Real.pi) := Real.exp_pos _
  rw [mul_inv_lt_iff₀ h3]
  linarith

/-- The glued section `nodeSec_G` of a section with values in `‖v‖ < ε` has values in
`‖v‖ < ε`. -/
lemma p1nc_lf_norm_G_lt (hβ : IsCutoff β) {ε : ℝ} (hsm : ∀ z, ‖ζ z‖ < ε) (a : ℂ) (y : S2) :
    ‖nodeSec_G β a ζ y‖ < ε := by
  unfold nodeSec_G
  split_ifs
  · exact hsm _
  · exact hsm _
  · obtain ⟨hb0, hb1⟩ := p1np_b_mem hβ (glLength a) (nodeU_chart y)
    set b := nodeSec_b β (glLength a) (nodeU_chart y)
    set v₁ := ζ (Sum.inl y : S22)
    set v₂ := ζ (Sum.inr (nodeU_chart.symm (nodeSa_c a / nodeU_chart y)) : S22)
    have h1 : ‖v₁‖ < ε := hsm _
    have h2 : ‖v₂‖ < ε := hsm _
    calc ‖b • v₁ + (1 - b) • v₂‖ ≤ ‖b • v₁‖ + ‖(1 - b) • v₂‖ := norm_add_le _ _
      _ = b * ‖v₁‖ + (1 - b) * ‖v₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb0,
          abs_of_nonneg (by linarith)]
      _ < ε := by
        rcases hb0.lt_or_eq with hb | hb
        · nlinarith
        · rw [← hb]; linarith

/-- **The glued map takes the value `y'` only at `Q`**, for `‖φ(y')‖ ≥ 3/2`, `0 < |a| < 1/2`,
a section `η` with the reading `ζ` at the node (`P1NGluNeck 1 d η ζ`), if `exp_{u₀}(η)` takes the
value `y'` on the main sphere only at `Q`. -/
theorem p1nc_lf_gl_unique (hβ : IsCutoff β) (hN : P1NGluNeck 1 d η ζ) (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) {y' Q : S2} (hφ : 3 / 2 ≤ ‖φp y'‖)
    (hsig : ∀ z : S2, p1NPre p1NLoc η (Sum.inl z) = y' → z = Q) {z : S2}
    (hz : p1NGl β a (p1NPre p1NLoc η) z = y') : z = Q := by
  by_cases hn : z ≠ -pt 2 ∧ ‖φp z‖ < 1 / 2
  · exfalso
    rw [p1NGl_eq_neck p1NLoc_affine hN β a hn.1 (by linarith [hn.2])] at hz
    have h1 := congrArg (fun y => ‖φp y‖) hz
    simp only [p1ng_phi_symm] at h1
    obtain ⟨hb0, hb1⟩ := p1np_b_mem hβ (glLength a) (nodeU_chart z)
    have h2 := norm_add_le (nodeSec_b β (glLength a) (nodeU_chart z) • φp z)
      (nodeSec_G β a ζ z)
    have h3 : ‖nodeSec_b β (glLength a) (nodeU_chart z) • φp z‖ ≤ ‖φp z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0]
      exact mul_le_of_le_one_left (norm_nonneg _) hb1
    have h4 := p1np_norm_G_lt hβ hN.small a z
    linarith [hn.2]
  · refine hsig z ?_
    rw [← hz]
    refine (p1NGl_of_far hβ a _ ?_).symm
    by_cases hzm : z = -pt 2
    · exact Or.inl hzm
    · refine Or.inr (lt_of_lt_of_le (p1ng_small_of p1nc_lf_exp_small ha0 ha) ?_)
      by_contra hc
      exact hn ⟨hzm, not_le.1 hc⟩

/-- **The map over `a ≠ 0` takes the value `M_c(y')` only at `Ψ_a(Q)`**, under the hypotheses of
`p1nc_lf_gl_unique`. -/
theorem p1nc_lf_mapSa_unique (hβ : IsCutoff β) (hN : P1NGluNeck 1 d η ζ) (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) {y' Q : S2} (hφ : 3 / 2 ≤ ‖φp y'‖)
    (hsig : ∀ z : S2, p1NPre p1NLoc η (Sum.inl z) = y' → z = Q) (c : p1Conf3) {w : S2}
    (hw : p1NMapSa p1NLoc c β a η w = p1Mob c y') : w = nodeSa_mob (nodeSa_c a) Q := by
  have h1 : p1NGl β a (p1NPre p1NLoc η) (nodeSa_mobInv (nodeSa_c a) w) = y' :=
    p1Mob_injective c hw
  have h2 := p1nc_lf_gl_unique hβ hN ha0 ha hφ hsig h1
  rw [← h2]
  exact (nodeSa_mob_mobInv (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha) w).symm

/-- `y' = e₁` satisfies `‖φ(y')‖ ≥ 3/2`. -/
lemma p1nc_lf_phi_pt1 : 3 / 2 ≤ ‖φp (pt 1 : S2)‖ := by
  rw [p1np_norm_phi_pt1]; norm_num

end Glued

/-! ## 2. The chart form -/

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}

section Obj

variable {c c' : p1Conf3} {r : ℝ} (h : P1NFRad hA δ h0 hmono hD c r)

include h hβ in
/-- **The preimage of `c'₁` over `a ≠ 0`**: for `x` in the chart of radius `r` with `a ≠ 0`, if
`Q` is the only solution of `u_x(y) = c'₁` on the main sphere over `a = 0` and
`‖φ(M_c⁻¹ c'₁)‖ ≥ 3/2`, then `u_{(a, x)}(w) = c'₁` only for `w = Ψ_a(Q)`. -/
theorem p1nc_lf_usa_unique (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0)
    {Q : S2} (hφ : 3 / 2 ≤ ‖φp (p1MobInv c (p1Pt c' 1))‖)
    (hQ : ∀ y : S2, p1nnU0 c x.1.2 (Sum.inl y) = p1Pt c' 1 → y = Q) {w : S2}
    (hw : p1nnUSa c β x.1.1 x.1.2 w = p1Pt c' 1) : w = nodeSa_mob (nodeSa_c x.1.1) Q := by
  obtain ⟨ζ, hN⟩ := (h.glu x.1.2 (p1np_norm_lt x)).neck
  have hs := saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2).1
  refine p1nc_lf_mapSa_unique hβ hN ha0 hs hφ (fun z hz => hQ z ?_) c ?_
  · change p1Mob c (p1NPre p1NLoc _ (Sum.inl z)) = _
    rw [hz, p1Mob_p1MobInv]
  · rw [p1Mob_p1MobInv]; exact hw

/-- **Witness for `p1nc_lf_usa_unique`** at `c' = c`: `M_c⁻¹(c₁) = e₁`. -/
lemma p1nc_lf_usa_unique_hyp (c : p1Conf3) : 3 / 2 ≤ ‖φp (p1MobInv c (p1Pt c 1))‖ := by
  rw [← p1Mob_eval c 1, p1MobInv_p1Mob]; exact p1nc_lf_phi_pt1

end Obj

/-! ## 3. The transition over `a ≠ 0` -/

section Pair

variable {c c' : p1Conf3} {r r' : ℝ}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h' : P1NFRad hA δ h0 hmono hD c' r') (hS' : P1NPSig hA δ h0 hmono hD r')
  (h1 : ∀ j, A.s0 j = 1)
  (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
  (hN' : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h' ⊆ ⋃ i, Ob i)

local notation "Φ₁" => p1nstN s h hS h1 hN (haut := haut)
local notation "Φ₂" => p1nstN s h' hS' h1 hN' (haut := haut)

/-- **The transition over `a ≠ 0` through the moved stabilization point**: for `q = (a, η)`,
`a ≠ 0`, in the overlap, if `Q ≠ −e₂` is the only solution of `u_η(y) = c'₁` on the main sphere
over `a = 0` and `‖φ(M_c⁻¹ c'₁)‖ ≥ 3/2`, the point `p` of `p1nn_tau_ne_spec` has
`μ_p(Ψ_a(Q)) = −e₂`; with `χ(Q) ≠ c(a)`, `1 + (λ(c(a), χ Q) − 1)i ≠ 0` it has `p ≠ −e₂`,
`χ(p) = π(c(a), χ Q)`, and with `‖a(τ q)‖ < η` the gluing parameter of `τ q` is
`a′(a, χ Q) = p1ncLfA a (χ Q)`. -/
theorem p1nc_lf_tau_ne {q : (Φ₁).O} (hq : q ∈ p1nstV Φ₁ Φ₂) (ha : q.down.1.1 ≠ 0) {Q : S2}
    (hQn : Q ≠ -pt 2) (hφ : 3 / 2 ≤ ‖φp (p1MobInv c (p1Pt c' 1))‖)
    (hQ : ∀ y : S2, p1nnU0 c q.down.1.2 (Sum.inl y) = p1Pt c' 1 → y = Q)
    (hzc : nodeU_chart Q ≠ nodeSa_c q.down.1.1)
    (hDen : p1ncLfDen (nodeSa_c q.down.1.1) (nodeU_chart Q) ≠ 0)
    (hη : ‖(p1nstTau Φ₁ Φ₂ q).down.1.1‖ < sdnl_η) :
    (p1nstTau Φ₁ Φ₂ q).down.1.1 = p1ncLfA q.down.1.1 (nodeU_chart Q) ∧
      ∃ (p : S2) (hp0 : p ≠ pt 0) (hp2 : p ≠ pt 2), p ≠ -pt 2 ∧
        nodeU_chart p = p1ncLfPi (nodeSa_c q.down.1.1) (nodeU_chart Q) ∧
        p1nnMu p hp0 hp2 (nodeSa_mob (nodeSa_c q.down.1.1) Q) = -pt 2 ∧
        p1nnMu p hp0 hp2 (nodeU_chart.symm (nodeSa_kappa (nodeSa_c q.down.1.1))) =
          nodeU_chart.symm (nodeSa_kappa (nodeSa_c (p1nstTau Φ₁ Φ₂ q).down.1.1)) ∧
        ∀ y, p1nnUSa c' β (p1nstTau Φ₁ Φ₂ q).down.1.1 (p1nstTau Φ₁ Φ₂ q).down.1.2
          (p1nnMu p hp0 hp2 y) = p1nnUSa c β q.down.1.1 q.down.1.2 y := by
  obtain ⟨ha', p, hp0, hp2, hk, hrel, hsig⟩ := p1nn_tau_ne_spec s h hS h' hS' h1 hN hN' hq ha
  have hs := saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 q.down.2).1
  have hw := p1nc_lf_usa_unique h q.down ha hφ hQ hsig
  have hμ : p1nnMu p hp0 hp2 (nodeSa_mob (nodeSa_c q.down.1.1) Q) = -pt 2 := by
    rw [← hw]; exact p1Mob_p1MobInv _ _
  have hμ' : p1nnMu p hp0 hp2 (nodeSa_mob (nodeSa_c q.down.1.1)
      (nodeU_chart.symm (nodeU_chart Q))) = -pt 2 := by
    rw [nodeSa_chi_symm_chi hQn]; exact hμ
  have hc1 := nodeSa_c_ne_one ha hs
  obtain ⟨hpn, hχ⟩ := p1nc_lf_chi_p hc1 hzc hDen hμ'
  exact ⟨p1nc_lf_apar ha ha' hη hc1 hzc hDen hk hμ', p, hp0, hp2, hpn, hχ, hμ, hk, hrel⟩

end Pair

end GWMemoir
