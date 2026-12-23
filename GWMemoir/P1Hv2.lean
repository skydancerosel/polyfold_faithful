import GWMemoir.P1Hu1
import GWMemoir.P1Hv1

/-!
# The derivative of the maps of a twisted chart at the slice points of a chain

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, for the chain
`A – B – C` with the main sphere `A`, whose slice points are `e₀` and `e₁`.  Let
`U_x(y) = M_{A(y)}(exp_y(η_x(y)))` be the map of a twisted chart on `A` over `a = 0`.

* `p1hv2_nondeg_two`: the derivative at a slice point is injective if for all sections near the
  given one, which vanish at the two slice points, the value there is taken on a fixed disc only
  once;
* `p1hv2_exists_lift`: a section at the node `A ∼ B` which vanishes at the two slice points is, on
  `A`, the section of a point of `E_c`, with a bound of the norm;
* `P1hhRad.ε_pos'`: the radius `ε` of the slice of a chart is positive;
* **`P1hhOK.nondeg`**: in a chart at a twisted centre on the chain `dU_x(e₀)` and `dU_x(e₁)` are
  injective for all points of the chart;
* **`p1hv2_moved`**: the two points of `A` with given values of `U_x`, sc-smooth in `x`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The derivative at a slice point -/

section Nondeg

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono) (Q : S2)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD
local notation "φ₁" => extChartAt 𝓘(ℝ, E2) Q

/-- **The derivative at a slice point `Q` is injective**, if for all points `x'` near `x` with
`η_{x'}(e₀) = 0` the value at `Q` is taken on a fixed disc only at `Q`.  Here
`{Q, P} = {e₀, e₁}`. -/
theorem p1hv2_nondeg_two (hδ0 : δ 0 < 2 * Real.pi) {C : S2 → p1Conf3}
    (hC : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ C) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) {P : S2}
    (hQP : Q ≠ P) (hPQ : (Q = pt 0 ∧ P = pt 1) ∨ (Q = pt 1 ∧ P = pt 0)) {x : EU 0}
    (hx0 : ηe x (Sum.inl (pt 0)) = 0)
    (hsig : ∀ x' : EU 0, ‖x' - x‖ < r → ηe x' (Sum.inl (pt 0)) = 0 → ∀ z : S2, dist z Q ≤ ε →
      p1hk1U hA δ h0 hmono hD C x' z = p1Mob (C Q) Q → z = Q)
    (hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1hk1U hA δ h0 hmono hD C x) Q) :
    Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1hk1U hA δ h0 hmono hD C x) Q) := by
  have hxQ : ηe x (Sum.inl Q) = 0 := by
    rcases hPQ with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hx0
    · exact (p1NEta_spec hA δ h0 hmono hD x).2.2.2
  set U := p1hk1U hA δ h0 hmono hD C x with hU
  set X₀ : E2 := φ₁ Q with hX₀
  have hX1 : (φ₁).symm X₀ = Q := p1hu1_symm_self Q
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  by_contra hv0
  -- the readings in `ℝ³`
  have hs : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁).symm X₀ :=
    (p1hu1_symm_smooth Q X₀).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁) Q :=
    (contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt (by simp)
  have hι : ∀ q : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) q :=
    fun q => (contMDiff_coe_sphere (n := 2) (m := ∞) q).mdifferentiableAt (by simp)
  set v' : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁) Q v with hv'
  have hback : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁).symm X₀ v' = v := by
    have hs' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁).symm (φ₁ Q) := hs
    have h1 := mfderiv_comp (I' := 𝓘(ℝ, E2)) Q hs' hf
    have h2 : (φ₁).symm ∘ (φ₁) =ᶠ[𝓝 Q] id := by
      filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) Q] with y hy
      exact (φ₁).left_inv hy
    rw [h2.mfderiv_eq, mfderiv_id] at h1
    exact (congrArg (fun L : E2 →L[ℝ] E2 => L v) h1).symm
  -- the curve
  have hγ : HasFDerivAt (fun X : E2 => (((φ₁).symm X : S2) : E3))
      ((incD ((φ₁).symm X₀)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁).symm X₀)) X₀ := by
    have h := ((hι _).comp X₀ hs).hasMFDerivAt
    rw [mfderiv_comp X₀ (hι _) hs] at h
    exact hasMFDerivAt_iff_hasFDerivAt.1 h
  have hdU : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) U ((φ₁).symm X₀) := by rw [hX1]; exact hd
  have hg : HasFDerivAt (fun X : E2 => ((U ((φ₁).symm X) : S2) : E3))
      ((incD (U ((φ₁).symm X₀))).comp ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) U ((φ₁).symm X₀)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁).symm X₀))) X₀ := by
    have h1 := hdU.comp X₀ hs
    have h := ((hι _).comp X₀ h1).hasMFDerivAt
    rw [mfderiv_comp X₀ (hι _) h1, mfderiv_comp X₀ hdU hs] at h
    exact hasMFDerivAt_iff_hasFDerivAt.1 h
  set w₀ : E3 := incD Q v with hw₀
  have hw0 : w₀ ≠ 0 := fun h => hv0
    ((retrD_incD Q v).symm.trans ((congrArg (retrD Q) h).trans (map_zero _)))
  -- the two derivatives along `v'`
  have hline : HasDerivAt (fun τ : ℝ => X₀ + τ • v') v' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v').const_add X₀
  have hl0 : X₀ + (0 : ℝ) • v' = X₀ := by rw [zero_smul, add_zero]
  have hγ1 : HasDerivAt (fun τ : ℝ => (((φ₁).symm (X₀ + τ • v') : S2) : E3)) w₀ 0 := by
    have hγ' := hγ
    rw [← hl0] at hγ'
    have h := hγ'.comp_hasDerivAt (0 : ℝ) hline
    refine h.congr_deriv ?_
    rw [hl0]
    change incD ((φ₁).symm X₀) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁).symm X₀ v') = _
    rw [hback, hX1]
  have hg1 : HasDerivAt (fun τ : ℝ => ((U ((φ₁).symm (X₀ + τ • v')) : S2) : E3)) 0 0 := by
    have hg' := hg
    rw [← hl0] at hg'
    have h := hg'.comp_hasDerivAt (0 : ℝ) hline
    refine h.congr_deriv ?_
    rw [hl0]
    change incD (U ((φ₁).symm X₀)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) U ((φ₁).symm X₀)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁).symm X₀ v')) = 0
    have e : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) U ((φ₁).symm X₀) v = 0 := by rw [hX1]; exact hv
    rw [hback]
    exact (congrArg (incD (U ((φ₁).symm X₀))) e).trans (map_zero _)
  -- the function `λ`
  set g : E3 → ℝ := fun p => inner ℝ w₀ p * ‖p - (P : E3)‖ ^ 2 with hg0
  have hgd : ContDiff ℝ ∞ g := (contDiff_const.inner ℝ contDiff_id).mul
    ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  set l : S2 → ℝ := fun y => g (y : E3) with hl
  have hlsm : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ l := fun y =>
    ContMDiffAt.comp (I' := 𝓘(ℝ, E3)) (g := g) y hgd.contMDiff.contMDiffAt
      (contMDiff_coe_sphere (n := 2) (m := ∞) y)
  have hwQ : inner ℝ w₀ (Q : E3) = 0 := by
    rw [real_inner_comm]; exact inner_incD Q v
  have hlQ : l Q = 0 := by
    change inner ℝ w₀ (Q : E3) * _ = 0
    rw [hwQ, zero_mul]
  have hlP : l P = 0 := by
    change _ * ‖(P : E3) - (P : E3)‖ ^ 2 = 0
    rw [sub_self, norm_zero]; ring
  have hl1 : l (pt 1) = 0 := by
    rcases hPQ with ⟨-, h⟩ | ⟨h, -⟩
    · rw [← h]; exact hlP
    · rw [← h]; exact hlQ
  have hl0' : l (pt 0) = 0 := by
    rcases hPQ with ⟨h, -⟩ | ⟨-, h⟩
    · rw [← h]; exact hlQ
    · rw [← h]; exact hlP
  set N₀ : ℝ := ‖(Q : E3) - (P : E3)‖ ^ 2 with hN₀
  have hN₀p : 0 < N₀ := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h => hQP (Subtype.ext h))) 2
  obtain ⟨b, B, hB, hbn, hb⟩ := p1hk1_exists_field hA δ h0 hmono hD hδ0 hlsm hl1
  obtain ⟨K, N, hK, hNo, hN, hsol⟩ := p1hu1_solve hA δ h0 hmono hD Q hC hb
  set t : S2 := p1Mob (C Q) Q with ht
  have hU1 : U Q = t := p1hu1U_sigma hA δ h0 hmono hD Q C hxQ
  -- the slopes
  have hsl : Tendsto (fun τ : ℝ => τ⁻¹ * l ((φ₁).symm (X₀ + τ • v'))) (𝓝[≠] 0)
      (𝓝 (inner ℝ w₀ w₀ * N₀)) := by
    have h1 : HasDerivAt (fun τ : ℝ => l ((φ₁).symm (X₀ + τ • v'))) (inner ℝ w₀ w₀ * N₀) 0 := by
      have e0 : (((φ₁).symm (X₀ + (0 : ℝ) • v') : S2) : E3) = Q := by rw [hl0, hX1]
      have h := (innerSL ℝ w₀).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ1
      have h' := h.mul (hγ1.sub_const (P : E3)).norm_sq
      refine h'.congr_deriv ?_
      simp only [Function.comp, e0, innerSL_apply_apply, hwQ, zero_mul, add_zero]
      rfl
    have h2 := h1.tendsto_slope_zero
    refine h2.congr fun τ => ?_
    rw [zero_add, zero_smul, add_zero, hX1, hlQ, sub_zero, smul_eq_mul]
  have hsg : Tendsto (fun τ : ℝ => ‖τ⁻¹ • ((t : E3) - ((U ((φ₁).symm (X₀ + τ • v')) : S2) : E3))‖)
      (𝓝[≠] 0) (𝓝 0) := by
    have h2 := hg1.tendsto_slope_zero.norm
    rw [norm_zero] at h2
    refine h2.congr fun τ => ?_
    rw [zero_add, zero_smul, add_zero, hX1, hU1, ← norm_neg, ← smul_neg, neg_sub]
  have hww : (0 : ℝ) < inner ℝ w₀ w₀ * N₀ := mul_pos (real_inner_self_pos.2 hw0) hN₀p
  have hquot : Tendsto (fun τ : ℝ => B * (K * ‖τ⁻¹ • ((t : E3) -
      ((U ((φ₁).symm (X₀ + τ • v')) : S2) : E3))‖ / |τ⁻¹ * l ((φ₁).symm (X₀ + τ • v'))|))
      (𝓝[≠] 0) (𝓝 0) := by
    have h := ((hsg.const_mul K).div hsl.abs (abs_pos.2 hww.ne').ne').const_mul B
    simpa using h
  -- a small `τ`
  have hlc : Continuous fun τ : ℝ => X₀ + τ • v' := by fun_prop
  have hqc : Continuous fun τ : ℝ => (φ₁).symm (X₀ + τ • v') :=
    (p1hu1_symm_smooth Q).continuous.comp hlc
  have h1 : ∀ᶠ τ : ℝ in 𝓝[≠] 0, (X₀ + τ • v', (t : E3)) ∈ N := by
    refine nhdsWithin_le_nhds ?_
    refine (hlc.prodMk continuous_const).continuousAt.preimage_mem_nhds (hNo.mem_nhds ?_)
    change (X₀ + (0 : ℝ) • v', (t : E3)) ∈ N
    rw [hl0]; exact hN
  have h2 : ∀ᶠ τ : ℝ in 𝓝[≠] 0,
      (X₀ + τ • v', ((U ((φ₁).symm (X₀ + τ • v')) : S2) : E3)) ∈ N := by
    refine nhdsWithin_le_nhds ?_
    refine (hlc.continuousAt.prodMk hg1.continuousAt).preimage_mem_nhds (hNo.mem_nhds ?_)
    change (X₀ + (0 : ℝ) • v', ((U ((φ₁).symm (X₀ + (0 : ℝ) • v')) : S2) : E3)) ∈ N
    rw [hl0, hX1, hU1]; exact hN
  have h3 : ∀ᶠ τ : ℝ in 𝓝[≠] 0, dist ((φ₁).symm (X₀ + τ • v')) Q ≤ ε := by
    refine nhdsWithin_le_nhds ?_
    refine hqc.continuousAt.preimage_mem_nhds (closedBall_mem_nhds_of_mem ?_)
    rw [hl0, hX1]; exact mem_ball_self hε
  have h4 : ∀ᶠ τ : ℝ in 𝓝[≠] 0, 0 < τ⁻¹ * l ((φ₁).symm (X₀ + τ • v')) :=
    hsl.eventually (lt_mem_nhds hww)
  have h5 := hquot.eventually (gt_mem_nhds hr)
  obtain ⟨τ, k1, k2, k3, k4, k5, k6⟩ := (h1.and (h2.and (h3.and (h4.and
    (h5.and self_mem_nhdsWithin))))).exists
  have hτ : τ ≠ 0 := k6
  set q := (φ₁).symm (X₀ + τ • v') with hq
  have hlq : l q ≠ 0 := fun h => by rw [h, mul_zero] at k4; exact lt_irrefl _ k4
  obtain ⟨c, hc, hval⟩ := hsol x (X₀ + τ • v') q t (U q) rfl rfl rfl hlq k1 k2
  have hcn : ‖b c‖ < r := by
    refine (hbn c).trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hc.trans (le_of_eq ?_)) hB)
      k5)
    rw [norm_smul, abs_mul τ⁻¹ (l q), norm_inv, Real.norm_eq_abs, abs_inv]
    have hτ' : |τ| ≠ 0 := abs_ne_zero.2 hτ
    have hl' : |l q| ≠ 0 := abs_ne_zero.2 hlq
    generalize |l q| = L at hl' ⊢
    field_simp
  have hxc : ηe (x + b c) (Sum.inl (pt 0)) = 0 := by
    rw [p1NEta_add]
    change ηe x (Sum.inl (pt 0)) + ηe (b c) (Sum.inl (pt 0)) = 0
    rw [hx0, hb, hl0', zero_smul, map_zero, add_zero]
  have hq1 := hsig (x + b c) (by rwa [add_sub_cancel_left]) hxc q k3 hval
  exact hlq (by rw [hq1]; exact hlQ)

end Nondeg

/-! ## 2. The sections on the chain -/

section Chain

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (hs1 : ∀ j, C.A.s0 j = 1)

include hσ in
/-- **From the first node to the chain**: a section at the node `A ∼ B` which vanishes at the slice
points `e₀`, `e₁` of `A` is, on `A`, the section of a point of `E_c`. -/
theorem p1hv2_exists_lift : ∃ K : ℝ, 0 ≤ K ∧ ∀ d : (p1ccE1 C) 0,
    p1ccEt1 C d (Sum.inl (pt 0)) = 0 → ∃ y : (ntEuSc C) 0, ‖y‖ ≤ K * ‖d‖ ∧
      ∀ z, ntocEta C y (NTSph.comp chain3.k 0 z) = p1ccEt1 C d (Sum.inl z) := by
  refine ⟨‖p1ciTr1 C 0‖, norm_nonneg _, fun d hd => ?_⟩
  have h := p1NEta_spec _ _ _ _ (p1ccD1 C) d
  have hm := p1ciTr1_mem_Eu hσ h.1 h.2.1 hd h.2.2.2 h.2.2.1
  refine ⟨⟨p1ciTr1 C 0 d.1, hm⟩, (p1ciTr1 C 0).le_opNorm d.1, fun z => ?_⟩
  have e := p1cc_eta_eq (x := ⟨p1ciTr1 C 0 d.1, hm⟩) (isContSection_p1ciS1 h.1)
    (p1ciTr1_isRep h.2.2.1)
  rw [e, p1cc_S1_A]

/-- The map of the chain for the local addition of the charts. -/
lemma p1hv2_U (hL : C.L = p1NLoc) (x : (ntEuSc C) 0) : p1hhU C x = p1ccUx x := by
  rw [p1hhU, hL]; rfl

local notation "UA" => p1hk1U (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C)

/-- The twisted map on `A` is the map of the section at the first node. -/
lemma p1hv2_UA (c : S2 → p1Conf3) (x : (ntEuSc C) 0) (y : S2) :
    UA c (p1ccOA hσ 0 x) y = p1Mob (c y) (p1ccUx x (NTSph.comp chain3.k 0 y)) :=
  congrArg (p1Mob (c y)) (p1ccUx_OA_inl hσ x y)

/-- **The radius `ε` of the slice may be taken positive**: `0 < ε`. -/
theorem P1hhRad.ε_pos' {D : P1hhDat} {κ e ε : ℝ} (h : P1hhRad C D κ e ε) : 0 < ε := by
  by_contra hε
  have hε := not_lt.1 hε
  have hG : Continuous fun p : p1Conf3 × S2 =>
      dist (p1hhX D.A 0 0 (p1Mob p.1 p.2)) (p1hhX D.A 0 0 p.2) := by
    have hX : Continuous (p1hhX D.A 0 0) := by
      have e : p1hhX D.A 0 0 = fun z => p1Mob (p1hhCmp D.A 0 z) z := funext fun z => by
        rw [p1hhX, p1hhCx_zero]
      rw [e]
      have h1 : Continuous ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
          fun z => ((p1hhCmp D.A 0 z, z) : p1Conf3 × S2)) :=
        contMDiff_p1Mob.continuous.comp ((p1hhCmp_smooth D.A 0).continuous.prodMk continuous_id)
      exact h1
    exact (hX.comp contMDiff_p1Mob.continuous).dist (hX.comp continuous_snd)
  have h1 : ∀ᶠ c in 𝓝 p1Std, ∀ z ∈ (univ : Set S2),
      dist (p1hhX D.A 0 0 (p1Mob c z)) (p1hhX D.A 0 0 z) < 2 * κ := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun z _ => ?_
    refine hG.continuousAt.eventually (gt_mem_nhds ?_)
    change dist (p1hhX D.A 0 0 (p1Mob p1Std z)) (p1hhX D.A 0 0 z) < 2 * κ
    rw [p1Mob_std, dist_self]; linarith [h.κpos]
  obtain ⟨N, hN, hNo, hN1⟩ := _root_.mem_nhds_iff.1 h1
  have hin : Topology.IsInducing (Subtype.val : p1Conf3 → S2 × S2 × S2) :=
    Topology.IsInducing.subtypeVal
  obtain ⟨N', hN'o, rfl⟩ := hin.isOpen_iff.1 hNo
  have h2 : ∀ᶠ q in 𝓝 (pt 1 : S2), (pt 0, q, pt 2) ∈ N' := by
    have hc : Continuous fun q : S2 => ((pt 0, q, pt 2) : S2 × S2 × S2) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (hN'o.mem_nhds hN1)
  have h30 : ∀ᶠ q in 𝓝 (pt 1 : S2), q ≠ pt 0 :=
    isOpen_ne.mem_nhds fun h => absurd (pt_injective h) (by decide)
  have h32 : ∀ᶠ q in 𝓝 (pt 1 : S2), q ≠ pt 2 :=
    isOpen_ne.mem_nhds fun h => absurd (pt_injective h) (by decide)
  have h3 : ∀ᶠ q in 𝓝 (pt 1 : S2), q ≠ pt 0 ∧ q ≠ pt 2 := h30.and h32
  have h4 : ∃ᶠ q in 𝓝 (pt 1 : S2), q ≠ pt 1 := by
    have hX : Tendsto (extChartAt 𝓘(ℝ, E2) (pt 1 : S2)).symm
        (𝓝[≠] (extChartAt 𝓘(ℝ, E2) (pt 1 : S2) (pt 1))) (𝓝 (pt 1 : S2)) := by
      have h5 := (p1hk2_symm_smooth (pt 1)).continuous.tendsto
        (extChartAt 𝓘(ℝ, E2) (pt 1 : S2) (pt 1))
      rw [extChartAt_to_inv] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    refine hX.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with X hX' h5
    refine hX' ?_
    have h6 := congrArg (extChartAt 𝓘(ℝ, E2) (pt 1 : S2)) h5
    rwa [(extChartAt 𝓘(ℝ, E2) (pt 1 : S2)).right_inv (s2_mem_target _ X)] at h6
  obtain ⟨q, hq1, hqN, hq0, hq2⟩ := (h4.and_eventually (h2.and h3)).exists
  set c := p1hk2Ro q hq0 hq2 with hc
  have e1 : p1Mob c (pt 1) = q := p1Mob_eval c 1
  have e2 : p1Mob c (pt 2) = pt 2 := p1Mob_eval c 2
  have hs : ‖(0 : ℂ)‖ < D.s := by rw [norm_zero]; exact D.spos
  obtain ⟨z, hz⟩ := h.sep 0 0 0 0 hs hs hs hs Iff.rfl Iff.rfl (p1MobAut c)
    (by rw [p1hhNd_zero]; exact e2) (Or.inr (by
      change ε < dist (p1Mob c (pt 1)) (pt 1)
      rw [e1]; exact hε.trans_lt (dist_pos.2 hq1)))
  exact absurd (hN (show c ∈ _ from hqN) z (mem_univ _)) (not_lt.2 hz)

include hσ hs1 in
/-- **In a chart at a twisted centre on the chain the derivative of every map at the slice points
is injective.** -/
theorem P1hhOK.nondeg (hL : C.L = p1NLoc) {D : P1hhDat} (hO : P1hhOK C D) {x : (ntEuSc C) 0}
    (hx : ‖x‖ < D.r) {q : S2} (hq : q = pt 0 ∨ q = pt 1) :
    Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (UA (p1hhCmp D.A 0) (p1ccOA hσ 0 x)) q) := by
  obtain ⟨κ, e, ε, h⟩ := hO
  have hC := p1hhCmp_smooth D.A 0
  obtain ⟨K, hK, hlift⟩ := p1hv2_exists_lift hσ
  have h01 : (pt 0 : S2) ≠ pt 1 := fun h => absurd (pt_injective h) (by decide)
  set r : ℝ := (D.r - ‖x‖) / (K + 1) with hr
  have hK1 : 0 < K + 1 := by linarith
  have hr0 : 0 < r := div_pos (sub_pos.2 hx) hK1
  have hx0 : p1ccEt1 C (p1ccOA hσ 0 x) (Sum.inl (pt 0)) = 0 := by
    rw [p1ccOA_eta, p1ccZA_inl]; exact (p1cc_eta_sig hσ x).1
  -- the maps near the given one are maps of the chart
  have key : ∀ x' : (p1ccE1 C) 0, ‖x' - p1ccOA hσ 0 x‖ < r →
      p1ccEt1 C x' (Sum.inl (pt 0)) = 0 → ∃ y : (ntEuSc C) 0, ‖y‖ < D.r ∧
        ∀ z, UA (p1hhCmp D.A 0) x' z = D.A.act (p1hhU C y) (NTSph.comp chain3.k 0 z) := by
    intro x' hx' h0
    obtain ⟨d, rfl⟩ : ∃ d, x' = p1ccOA hσ 0 x + d := ⟨x' - p1ccOA hσ 0 x, by abel⟩
    rw [add_sub_cancel_left] at hx'
    have ea : ∀ z : S2, (p1ccEt1 C (p1ccOA hσ 0 x + d) (Sum.inl z) : E2) =
        (p1ccEt1 C (p1ccOA hσ 0 x) (Sum.inl z) : E2) + (p1ccEt1 C d (Sum.inl z) : E2) := fun z =>
      congrFun (p1NEta_add (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C) (p1ccOA hσ 0 x) d)
        (Sum.inl z)
    obtain ⟨y, hy, hyz⟩ := hlift d (by
      have h1 := ea (pt 0)
      rw [hx0, zero_add] at h1
      exact h1.symm.trans h0)
    refine ⟨x + y, (norm_add_le _ _).trans_lt ?_, fun z => ?_⟩
    · have h1 : ‖y‖ ≤ (K + 1) * ‖d‖ := hy.trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      have h2 : (K + 1) * ‖d‖ < D.r - ‖x‖ := by
        rw [hr, lt_div_iff₀ hK1] at hx'; linarith
      linarith
    · rw [p1hv2_U hL]
      change p1Mob (p1hhCmp D.A 0 z) (p1NLoc.ex ⟨z, p1ccEt1 C _ (Sum.inl z)⟩) =
        p1Mob (p1hhCmp D.A 0 z) (p1ccUx (x + y) (NTSph.comp chain3.k 0 z))
      rw [p1ccUx_A, p1cc_eta_add, Pi.add_apply, hyz z, ea, p1ccOA_eta, p1ccZA_inl]
  have hQ : ∀ i : Fin 3, p1hhV D.A (NTSph.comp chain3.k 0 (pt i)) =
      p1Mob (p1hhCmp D.A 0 (pt i)) (pt i) := fun i => by
    change p1Mob (p1hhCmp D.A 0 (pt i)) (ntCentre3.fold _) = _
    rw [p1hh_fold0]
  have hmd : ∀ i : Fin 3, i ≠ 2 → MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (UA (p1hhCmp D.A 0) (p1ccOA hσ 0 x)) (pt i) := fun i hi =>
    p1hk2_mdiff _ _ _ _ _ (p1csA1_glueCharts C) (p1cc_s0A1 hs1) hC _
      fun h => hi (pt_injective h)
  rcases hq with rfl | rfl
  · refine p1hv2_nondeg_two _ _ _ _ _ (pt 0) (C.hδ 0) hC hr0 h.ε_pos' h01 (Or.inl ⟨rfl, rfl⟩) hx0
      (fun x' hx' h0 z hz hv => ?_) (hmd 0 (by decide))
    obtain ⟨y, hy, hyz⟩ := key x' hx' h0
    exact h.sig0 y hy z hz (by rw [← hyz, hv, hQ])
  · refine p1hv2_nondeg_two _ _ _ _ _ (pt 1) (C.hδ 0) hC hr0 h.ε_pos' h01.symm
      (Or.inr ⟨rfl, rfl⟩) hx0 (fun x' hx' h0 z hz hv => ?_) (hmd 1 (by decide))
    obtain ⟨y, hy, hyz⟩ := key x' hx' h0
    exact h.sig1 y hy z hz (by rw [← hyz, hv, hQ])

/-! ## 3. The moved points -/

include hs1 in
/-- **The two moved points on `A`**, in the coordinate `1/χ`: let the twisted maps `U'_{x₀'}` and
`U_{x₀} ∘ M_e` on `A` be equal, `M_e(e₂) = e₂`, and let the derivatives of `U'_{x₀'}` at `e₀`,
`e₁` be injective.  The points `1/w₀(x)`, `1/w₁(x)` which `U_x` maps to `U'_{x₀'}(e₀)`, `U'_{x₀'}(e₁)` are
sc-smooth in `x` near `x₀`. -/
theorem p1hv2_moved {c c' : S2 → p1Conf3} (hc : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c)
    {x₀ x₀' : (ntEuSc C) 0} {e : p1Conf3} (he2 : p1Mob e (pt 2) = pt 2)
    (hrel : ∀ y, p1Mob (c' y) (p1ccUx x₀' (NTSph.comp chain3.k 0 y)) =
      p1Mob (c (p1Mob e y)) (p1ccUx x₀ (NTSph.comp chain3.k 0 (p1Mob e y))))
    (hinj : ∀ q : S2, q = pt 0 ∨ q = pt 1 →
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (UA c' (p1ccOA hσ 0 x₀')) q)) :
    ∃ (U : Set ((ntEuSc C) 0)) (w : (ntEuSc C) 0 → ℂ × ℂ), IsOpen U ∧ x₀ ∈ U ∧
      IsScSmooth (F := ScBanach.const (ℂ × ℂ)) U w ∧
      (w x₀).1 ≠ (w x₀).2 ∧ p1Mob e (pt 0) = p1ttU (w x₀).1 ∧ p1Mob e (pt 1) = p1ttU (w x₀).2 ∧
      ∀ x ∈ U, p1Mob (c (p1ttU (w x).1)) (p1ccUx x (NTSph.comp chain3.k 0 (p1ttU (w x).1))) =
          p1Mob (c' (pt 0)) (pt 0) ∧
        p1Mob (c (p1ttU (w x).2)) (p1ccUx x (NTSph.comp chain3.k 0 (p1ttU (w x).2))) =
          p1Mob (c' (pt 1)) (pt 1) := by
  have hGC := p1csA1_glueCharts C
  have h1 := p1cc_s0A1 (C := C) hs1
  have hne : ∀ i : Fin 3, i ≠ 2 → p1Mob e (pt i) ≠ pt 2 := fun i hi h =>
    hi (pt_injective (p1Mob_injective e (h.trans he2.symm)))
  have hrel' : ∀ y, UA c' (p1ccOA hσ 0 x₀') y = UA c (p1ccOA hσ 0 x₀) (p1Mob e y) := fun y => by
    rw [p1hv2_UA, p1hv2_UA]; exact hrel y
  have hval : ∀ i : Fin 3, ntocEta C x₀' (NTSph.comp chain3.k 0 (pt i)) = 0 →
      UA c (p1ccOA hσ 0 x₀) (p1Mob e (pt i)) = p1Mob (c' (pt i)) (pt i) := fun i h => by
    rw [← hrel', p1hv2_UA, p1ccUx_A, h]
    exact congrArg (p1Mob (c' (pt i))) (p1NLoc.ex_zero (pt i))
  have hi : ∀ i : Fin 3, i ≠ 2 →
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (UA c' (p1ccOA hσ 0 x₀')) (pt i)) →
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (UA c (p1ccOA hσ 0 x₀)) (p1Mob e (pt i))) :=
      fun i hi hj => by
    have hU := p1hk2_mdiff (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C) hGC h1 hc
      (p1ccOA hσ 0 x₀) (hne i hi)
    refine p1hu1_inj_comp hU ((contMDiff_p1Mob_left e _).mdifferentiableAt (by simp)) ?_
    have ee : UA c (p1ccOA hσ 0 x₀) ∘ p1Mob e = UA c' (p1ccOA hσ 0 x₀') :=
      funext fun y => (hrel' y).symm
    rw [ee]; exact hj
  obtain ⟨U₀, w₀, hU₀, hx₀, hs₀, hb₀, hv₀⟩ := p1hk2_moved (p1csA1_isStdNeck C) C.δ C.h0 C.hmono
    (p1ccD1 C) hGC h1 hc (hne 0 (by decide)) (hval 0 (p1cc_eta_sig hσ x₀').1)
    (hi 0 (by decide) (hinj _ (Or.inl rfl)))
  obtain ⟨U₁, w₁, hU₁, hx₁, hs₁, hb₁, hv₁⟩ := p1hk2_moved (p1csA1_isStdNeck C) C.δ C.h0 C.hmono
    (p1ccD1 C) hGC h1 hc (hne 1 (by decide)) (hval 1 (p1cc_eta_sig hσ x₀').2)
    (hi 1 (by decide) (hinj _ (Or.inr rfl)))
  have hOc : Continuous fun x : (ntEuSc C) 0 => p1ccOA hσ 0 x := (p1ccOA hσ 0).continuous
  set U : Set ((ntEuSc C) 0) := (fun x => p1ccOA hσ 0 x) ⁻¹' (U₀ ∩ U₁) with hU
  have hUo : IsOpen U := (hU₀.inter hU₁).preimage hOc
  have hUd := p1nsi_isScDomain hUo
  have hOs := (p1ccOA hσ).isScSmooth hUd
  refine ⟨U, fun x => (w₀ (p1ccOA hσ 0 x), w₁ (p1ccOA hσ 0 x)), hUo, ⟨hx₀, hx₁⟩, ?_, fun h => ?_,
    hb₀.symm, hb₁.symm, fun x hx => ⟨?_, ?_⟩⟩
  · have a0 : IsScSmooth (F := ScBanach.const ℂ) U fun x => w₀ (p1ccOA hσ 0 x) :=
      IsScSmooth.comp hUd (p1nsi_isScDomain hU₀) hs₀ hOs fun x hx => hx.1
    have a1 : IsScSmooth (F := ScBanach.const ℂ) U fun x => w₁ (p1ccOA hσ 0 x) :=
      IsScSmooth.comp hUd (p1nsi_isScDomain hU₁) hs₁ hOs fun x hx => hx.2
    have h1 : IsScSmooth (E := (ScBanach.const ℂ).prod (ScBanach.const ℂ))
        (F := ScBanach.const (ℂ × ℂ)) univ (fun p : ℂ × ℂ => p) :=
      IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) contDiff_id.contDiffOn
    exact h1.comp hUd (isScDomain_univ _) (a0.scPair hUd a1) (mapsTo_univ _ _)
  · have h' : w₀ (p1ccOA hσ 0 x₀) = w₁ (p1ccOA hσ 0 x₀) := h
    have h2 : p1Mob e (pt 0) = p1Mob e (pt 1) := by rw [← hb₀, ← hb₁, h']
    exact absurd (pt_injective (p1Mob_injective e h2)) (by decide)
  · have h := hv₀ _ hx.1
    rwa [p1hv2_UA] at h
  · have h := hv₁ _ hx.2
    rwa [p1hv2_UA] at h

end Chain

end GWMemoir
