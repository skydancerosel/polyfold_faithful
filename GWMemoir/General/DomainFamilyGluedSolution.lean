import GWMemoir.General.DomainFamilyNeckSystem

/-!
# The glued isomorphism of a solution

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Theorems 2.13 and 2.19.

## Main results

* `neck_low`: the lower Lipschitz bound of the function `f (1 + β μ(c / w))`, uniformly in `c`.
* `NeckFrame.lam`, `NeckFrame.lamN`: the numbers `Q_x(0) Q_y(0)`, by which the plumbing parameters change.
* `NeckFrame.eventually_maps`, `eventually_lt`, `eventually_off_disk`, `eventually_sep`: conditions for small `u`.
* **`NeckFrame.exists_neckGluing`**: for small solutions and small parameters all conditions of `NeckGluing`
  hold.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface SmallDiskStructure

variable {m : ℕ} {X : NodalSurface m} {Z : Set X.S}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E → AlmostComplexStructure E2 X.S}

/-! ## 1. The lower bound -/

/-- One half of the bound: `|w'| ≤ |w|`. -/
lemma neck_low_aux {f μ : ℂ → ℂ} {β : ℂ → ℝ} {c w w' : ℂ} {κ C Λ r : ℝ} (hκ : 0 < κ) (hC : 0 < C)
    (hf1 : κ * ‖w - w'‖ ≤ ‖f w - f w'‖) (hf2 : κ * ‖f w'‖ ≤ ‖w'‖)
    (hμ1 : ‖μ (c / w)‖ ≤ C * ‖c / w‖) (hμ2 : ‖μ (c / w) - μ (c / w')‖ ≤ C * ‖c / w - c / w'‖)
    (hβ : β w ∈ Icc (0 : ℝ) 1) (hβ' : β w' ∈ Icc (0 : ℝ) 1) (hβL : |β w - β w'| ≤ Λ * ‖w - w'‖) (hΛ : 0 ≤ Λ)
    (hw : w ≠ 0) (hw' : w' ≠ 0) (hle : ‖w'‖ ≤ ‖w‖) (hr : ‖c / w‖ ≤ r) (h1 : C * r ≤ 1 / 4)
    (h2 : C * r ≤ κ ^ 2 / 8) (h3 : Λ * C * ‖c‖ ≤ κ ^ 2 / 8) :
    κ / 2 * ‖w - w'‖ ≤ ‖f w * (1 + β w * μ (c / w)) - f w' * (1 + β w' * μ (c / w'))‖ := by
  have hwp := norm_pos_iff.2 hw
  have hwp' := norm_pos_iff.2 hw'
  set d := ‖w - w'‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have e : f w * (1 + β w * μ (c / w)) - f w' * (1 + β w' * μ (c / w')) =
      (f w - f w') * (1 + β w * μ (c / w)) +
        f w' * ((β w - β w' : ℝ) * μ (c / w) + β w' * (μ (c / w) - μ (c / w'))) := by push_cast; ring
  have a1 : ‖(β w : ℂ) * μ (c / w)‖ ≤ 1 / 4 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.1]
    calc β w * ‖μ (c / w)‖ ≤ 1 * (C * r) := mul_le_mul hβ.2 (hμ1.trans (by gcongr)) (norm_nonneg _) zero_le_one
      _ ≤ 1 / 4 := by linarith
  have a2 : 3 / 4 ≤ ‖1 + (β w : ℂ) * μ (c / w)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-((β w : ℂ) * μ (c / w)))
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have a3 : 3 / 4 * (κ * d) ≤ ‖(f w - f w') * (1 + β w * μ (c / w))‖ := by
    rw [norm_mul, mul_comm]
    exact mul_le_mul hf1 a2 (by norm_num) (norm_nonneg _)
  have a4 : ‖((β w - β w' : ℝ) : ℂ) * μ (c / w)‖ ≤ Λ * d * (C * (‖c‖ / ‖w‖)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [norm_div] at hμ1
    exact mul_le_mul hβL hμ1 (norm_nonneg _) (by positivity)
  have a5 : ‖(β w' : ℂ) * (μ (c / w) - μ (c / w'))‖ ≤ C * (‖c‖ * d / (‖w‖ * ‖w'‖)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ'.1]
    have b1 : ‖c / w - c / w'‖ = ‖c‖ * d / (‖w‖ * ‖w'‖) := by
      rw [show c / w - c / w' = -(c * (w - w')) / (w * w') by field_simp; ring, norm_div, norm_neg, norm_mul,
        norm_mul]
    rw [b1] at hμ2
    calc _ ≤ 1 * (C * (‖c‖ * d / (‖w‖ * ‖w'‖))) := mul_le_mul hβ'.2 hμ2 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have a6 : ‖f w' * ((β w - β w' : ℝ) * μ (c / w) + β w' * (μ (c / w) - μ (c / w')))‖ ≤ κ / 4 * d := by
    rw [norm_mul]
    have b1 : ‖f w'‖ ≤ ‖w'‖ / κ := by rw [le_div_iff₀ hκ, mul_comm]; exact hf2
    have b2 := (norm_add_le _ _).trans (add_le_add a4 a5)
    have b3 : ‖c‖ / ‖w‖ ≤ r := by rwa [norm_div] at hr
    calc ‖f w'‖ * _ ≤ ‖w'‖ / κ * (Λ * d * (C * (‖c‖ / ‖w‖)) + C * (‖c‖ * d / (‖w‖ * ‖w'‖))) :=
          mul_le_mul b1 b2 (norm_nonneg _) (by positivity)
      _ = (‖w'‖ / ‖w‖ * (Λ * C * ‖c‖) + C * (‖c‖ / ‖w‖)) / κ * d := by field_simp
      _ ≤ (1 * (κ ^ 2 / 8) + κ ^ 2 / 8) / κ * d := by
          gcongr
          · exact div_le_one_of_le₀ hle hwp.le
          · exact (mul_le_mul_of_nonneg_left b3 hC.le).trans h2
      _ = κ / 4 * d := by field_simp; ring
  rw [e]
  have a7 := norm_sub_norm_le ((f w - f w') * (1 + β w * μ (c / w)))
    (-(f w' * ((β w - β w' : ℝ) * μ (c / w) + β w' * (μ (c / w) - μ (c / w')))))
  rw [norm_neg, sub_neg_eq_add] at a7
  linarith

/-- **The lower Lipschitz bound** of `f (1 + β μ(c / w))`. -/
theorem neck_low {f μ : ℂ → ℂ} {β : ℂ → ℝ} {c : ℂ} {κ C Λ r r₀ : ℝ} {B : Set ℂ} (hκ : 0 < κ) (hC : 0 < C)
    (hf1 : ∀ w ∈ B, ∀ w' ∈ B, κ * ‖w - w'‖ ≤ ‖f w - f w'‖) (hf2 : ∀ w ∈ B, κ * ‖f w‖ ≤ ‖w‖)
    (hμ1 : ∀ ξ, ‖ξ‖ ≤ r₀ → ‖μ ξ‖ ≤ C * ‖ξ‖)
    (hμ2 : ∀ ξ ξ', ‖ξ‖ ≤ r₀ → ‖ξ'‖ ≤ r₀ → ‖μ ξ - μ ξ'‖ ≤ C * ‖ξ - ξ'‖)
    (hβ : ∀ w, β w ∈ Icc (0 : ℝ) 1) (hβL : ∀ w w', |β w - β w'| ≤ Λ * ‖w - w'‖) (hΛ : 0 ≤ Λ) (hr0 : 0 < r)
    (hrr : r ≤ r₀) (h1 : C * r ≤ 1 / 4) (h2 : C * r ≤ κ ^ 2 / 8) (h3 : Λ * C * ‖c‖ ≤ κ ^ 2 / 8)
    {w w' : ℂ} (hw : w ∈ B) (hw' : w' ∈ B) (ha : c ≠ 0 → ‖c‖ / r < ‖w‖) (ha' : c ≠ 0 → ‖c‖ / r < ‖w'‖) :
    κ / 2 * ‖w - w'‖ ≤ ‖f w * (1 + β w * μ (c / w)) - f w' * (1 + β w' * μ (c / w'))‖ := by
  by_cases h0 : c = 0
  · have e : μ 0 = 0 := by
      have := hμ1 0 (by rw [norm_zero]; linarith)
      rw [norm_zero, mul_zero] at this
      exact norm_le_zero_iff.1 this
    subst h0
    rw [zero_div, zero_div, e, mul_zero, mul_zero, add_zero, mul_one, mul_one]
    refine le_trans ?_ (hf1 w hw w' hw')
    have := norm_nonneg (w - w')
    nlinarith
  have hcp := norm_pos_iff.2 h0
  have hq : 0 < ‖c‖ / r := by positivity
  have hne : ∀ w, ‖c‖ / r < ‖w‖ → w ≠ 0 ∧ ‖c / w‖ ≤ r := fun w hw => by
    have hwp := hq.trans hw
    refine ⟨norm_pos_iff.1 hwp, ?_⟩
    rw [norm_div, div_le_iff₀ hwp]
    rw [div_lt_iff₀ hr0] at hw
    linarith
  obtain ⟨a1, a2⟩ := hne w (ha h0)
  obtain ⟨b1, b2⟩ := hne w' (ha' h0)
  rcases le_total ‖w'‖ ‖w‖ with hle | hle
  · exact neck_low_aux hκ hC (hf1 w hw w' hw') (hf2 w' hw') (hμ1 _ (a2.trans hrr))
      (hμ2 _ _ (a2.trans hrr) (b2.trans hrr)) (hβ w) (hβ w') (hβL w w') hΛ a1 b1 hle a2 h1 h2 h3
  · have := neck_low_aux hκ hC (hf1 w' hw' w hw) (hf2 w hw) (hμ1 _ (b2.trans hrr))
      (hμ2 _ _ (b2.trans hrr) (a2.trans hrr)) (hβ w') (hβ w) (hβL w' w) hΛ b1 a1 hle b2 h1 h2 h3
    rwa [norm_sub_rev w' w, norm_sub_rev (f w' * _)] at this

/-! ## 2. The change of the plumbing parameters -/

namespace NeckFrame

variable {𝒟 𝒟₁ : SmallDiskStructure X} (Q : NeckFrame 𝒟 𝒟₁) {k₀ : AlmostComplexStructure E2 X.S}
  (hk : k₀ = X.j) (𝒜 : DiscAtlas k₀ Z) (L : LocalAddition E2 X.S)

/-- The number `Q_x(0) Q_y(0)`. -/
def lam (x : nodalPts X) (u : 𝒜.FieldSpace) : ℂ :=
  circQ Q.R 0 ((Q.neck hk x).outer 𝒜 L u) * circQ Q.R 0 ((Q.neck hk (partner x)).outer 𝒜 L u)

lemma lam_partner (x : nodalPts X) (u : 𝒜.FieldSpace) : Q.lam hk 𝒜 L (partner x) u = Q.lam hk 𝒜 L x u := by
  rw [lam, partner_partner, mul_comm]; rfl

/-- The factor of the plumbing parameter at a nodal pair. -/
def lamN (u : 𝒜.FieldSpace) (e : X.nodes) : ℂ := Q.lam hk 𝒜 L (exists_nodeOf e).choose u

lemma lamN_nodeOf (u : 𝒜.FieldSpace) (x : nodalPts X) : Q.lamN hk 𝒜 L u (nodeOf x) = Q.lam hk 𝒜 L x u := by
  rw [lamN]
  rcases nodeOf_eq_iff.1 (exists_nodeOf (nodeOf x)).choose_spec.symm with h | h
  · rw [h]
  · rw [h, lam_partner]

/-- The new plumbing parameters `c' = c Q_x(0) Q_y(0)`. -/
def newPar (c : X.nodes → ℂ) (u : 𝒜.FieldSpace) (e : X.nodes) : ℂ := c e * Q.lamN hk 𝒜 L u e

/-- The new parameters are smooth functions of `(c, u)`. -/
lemma contDiffAt_newPar : ∀ᶠ a in 𝓝 ((0, 0) : (X.nodes → ℂ) × 𝒜.FieldSpace),
    ContDiffAt ℝ ∞ (fun a : (X.nodes → ℂ) × 𝒜.FieldSpace => Q.newPar hk 𝒜 L a.1 a.2) a := by
  have hsnd : Tendsto (fun a : (X.nodes → ℂ) × 𝒜.FieldSpace => a.2) (𝓝 (0, 0)) (𝓝 0) :=
    continuous_snd.tendsto _
  have h1 : ∀ x, ∀ᶠ a in 𝓝 ((0, 0) : (X.nodes → ℂ) × 𝒜.FieldSpace), ContDiffAt ℝ ∞
      (fun a : (X.nodes → ℂ) × 𝒜.FieldSpace => circQ Q.R 0 ((Q.neck hk x).outer 𝒜 L a.2)) a := fun x => by
    filter_upwards [hsnd.eventually ((Q.neck hk x).eventually_outer 𝒜 L).eventually_nhds] with a ha
    exact ((circInt (circK Q.R 0)).contDiff.contDiffAt).comp a
      (ContDiffAt.comp a (g := (Q.neck hk x).outer 𝒜 L) ((Q.neck hk x).contDiffAt_outer 𝒜 L ha) contDiffAt_snd)
  filter_upwards [eventually_all.2 h1] with a ha
  refine contDiffAt_pi.2 fun e => ContDiffAt.mul ?_ ((ha _).mul (ha _))
  exact ((contDiff_apply ℝ ℂ e).comp contDiff_fst).contDiffAt

/-! ## 3. Conditions for small fields -/

lemma pt_mem_closedBall {x : nodalPts X} {w : ℂ} (hw : ‖w‖ ≤ 4 * Q.R) : 𝒟.pt x w ∈ 𝒟₁.disk x 1 :=
  Q.maps x w (mem_closedBall_zero_iff.2 hw)

lemma tendsto_psi_pt (x : nodalPts X) {w : ℂ} (hw : ‖w‖ ≤ 4 * Q.R) :
    Tendsto (fun a : 𝒜.FieldSpace × ℂ => 𝒜.psi L a.1 (𝒟.pt x a.2)) (𝓝 (0, w)) (𝓝 (𝒟.pt x w)) := by
  have h2 : Tendsto (fun a : 𝒜.FieldSpace × ℂ => a.1) (𝓝 (0, w)) (𝓝 0) := continuous_fst.tendsto _
  have h3 : Tendsto (fun a : 𝒜.FieldSpace × ℂ => a.2) (𝓝 (0, w)) (𝓝 w) := continuous_snd.tendsto _
  have h4 : ContinuousAt (𝒟.pt x) w := (contMDiffAt_pt (hw.trans Q.lt.le)).continuousAt
  have h5 := h2.prodMk_nhds (h4.tendsto.comp h3)
  have h6 := (𝒜.tendsto_psi L (𝒟.pt x w)).comp h5
  exact h6

theorem eventually_maps : ∀ᶠ u : 𝒜.FieldSpace in 𝓝 0, ∀ x w, ‖w‖ ≤ 4 * Q.R →
    𝒜.psi L u (𝒟.pt x w) ∈ 𝒟₁.disk x 1 := by
  refine eventually_all.2 fun x => ?_
  have h1 := domainFamily_eventually_forall_compact (p₀ := (0 : 𝒜.FieldSpace)) (isCompact_closedBall (0 : ℂ) (4 * Q.R))
    (Q := fun u w => 𝒜.psi L u (𝒟.pt x w) ∈ 𝒟₁.disk x 1) fun w hw =>
      (Q.tendsto_psi_pt 𝒜 L x (mem_closedBall_zero_iff.1 hw)).eventually
        ((isOpen_disk x 1).mem_nhds (Q.maps x w hw))
  filter_upwards [h1] with u hu w hw using hu w (mem_closedBall_zero_iff.2 hw)

/-- There is a bound `b < 1` for the values in the discs. -/
theorem eventually_lt : ∃ b < 1, 0 < b ∧ ∀ᶠ u : 𝒜.FieldSpace in 𝓝 0, ∀ x w, ‖w‖ ≤ 4 * Q.R →
    ‖(Q.neck hk x).fx 𝒜 L u w‖ ≤ b := by
  have h1 : ∀ x : nodalPts X, ∀ᶠ b in 𝓝[<] (1 : ℝ), ∀ᶠ u : 𝒜.FieldSpace in 𝓝 0, ∀ w, ‖w‖ ≤ 4 * Q.R →
      ‖(Q.neck hk x).fx 𝒜 L u w‖ ≤ b := fun x => by
    have h2 := domainFamily_eventually_forall_compact (p₀ := ((0, 1) : 𝒜.FieldSpace × ℝ))
      (isCompact_closedBall (0 : ℂ) (4 * Q.R))
      (Q := fun a w => ‖(Q.neck hk x).fx 𝒜 L a.1 w‖ < a.2) fun w hw => by
        have a1 : Tendsto (fun q : (𝒜.FieldSpace × ℝ) × ℂ => q.1.2) (𝓝 ((0, 1), w)) (𝓝 1) :=
          (continuous_snd.comp continuous_fst).tendsto _
        have a2 : Tendsto (fun q : (𝒜.FieldSpace × ℝ) × ℂ => (q.1.1, q.2)) (𝓝 ((0, 1), w)) (𝓝 (0, w)) :=
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd).tendsto _
        have a3 := (((Q.neck hk x).tendsto_fx (𝒜 := 𝒜) L hw).comp a2).norm
        refine a3.eventually_lt a1 ?_
        exact (Q.maps x w hw).2
    obtain ⟨O₁, hO₁, O₂, hO₂, hO⟩ := mem_nhds_prod_iff.1 h2
    filter_upwards [mem_nhdsWithin_of_mem_nhds hO₂] with b hb
    filter_upwards [hO₁] with u hu w hw
    exact le_of_lt (hO (mk_mem_prod hu hb) w (mem_closedBall_zero_iff.2 hw))
  have h3 : ∀ᶠ b in 𝓝[<] (1 : ℝ), 0 < b := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds one_pos)
  obtain ⟨b, h4, h5, h6⟩ := ((eventually_all.2 h1).and (h3.and self_mem_nhdsWithin)).exists
  exact ⟨b, h6, h5, eventually_all.2 h4⟩

/-- Points outside of the discs are mapped outside of smaller discs. -/
theorem eventually_off_disk : ∃ ρ > 0, ∀ᶠ u : 𝒜.FieldSpace in 𝓝 0, ∀ (x : nodalPts X) (p : X.S),
    p ∉ 𝒟.disk x (4 * Q.R) → 𝒜.psi L u p ∉ 𝒟₁.cdisk x ρ := by
  have h1 : ∀ x : nodalPts X, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ u : 𝒜.FieldSpace in 𝓝 0, ∀ p : X.S,
      p ∉ 𝒟.disk x (4 * Q.R) → 𝒜.psi L u p ∉ 𝒟₁.cdisk x ρ := fun x => by
    have hK : IsCompact (𝒟.disk x (4 * Q.R))ᶜ := (isOpen_disk x _).isClosed_compl.isCompact
    have h2 := domainFamily_eventually_forall_compact (p₀ := ((0, 0) : 𝒜.FieldSpace × ℝ)) hK
      (Q := fun a p => 𝒜.psi L a.1 p ∉ 𝒟₁.cdisk x a.2) fun p hp => by
        have hne : x.1 ≠ p := fun h => hp (h ▸ self_mem_disk x (by linarith [Q.pos]))
        obtain ⟨U, V, hU, hV, hxU, hpV, hUV⟩ := t2_separation hne
        have a1 : ∀ᶠ ρ in 𝓝 (0 : ℝ), 𝒟₁.cdisk x ρ ⊆ U := by
          have b1 : ContinuousAt (𝒟₁.pt x) 0 :=
            (contMDiffAt_pt (𝒟 := 𝒟₁) (x := x) (z := 0) (by simp)).continuousAt
          have b2 : 𝒟₁.pt x ⁻¹' U ∈ 𝓝 (0 : ℂ) := b1.preimage_mem_nhds (hU.mem_nhds (by rwa [pt_zero]))
          obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 b2
          filter_upwards [gt_mem_nhds hε] with ρ hρ q hq
          have := hεU (mem_ball_zero_iff.2 (hq.2.trans_lt hρ))
          rwa [mem_preimage, pt_chart hq.1] at this
        have a2 : Tendsto (fun q : (𝒜.FieldSpace × ℝ) × X.S => q.1.2) (𝓝 ((0, 0), p)) (𝓝 0) :=
          (continuous_snd.comp continuous_fst).tendsto _
        have a3 : Tendsto (fun q : (𝒜.FieldSpace × ℝ) × X.S => (q.1.1, q.2)) (𝓝 ((0, 0), p)) (𝓝 (0, p)) :=
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd).tendsto _
        filter_upwards [a2.eventually a1, ((𝒜.tendsto_psi L p).comp a3).eventually (hV.mem_nhds hpV)]
          with q b1 b2 b3
        exact disjoint_left.1 hUV (b1 b3) b2
    obtain ⟨O₁, hO₁, O₂, hO₂, hO⟩ := mem_nhds_prod_iff.1 h2
    filter_upwards [mem_nhdsWithin_of_mem_nhds hO₂] with ρ hρ
    filter_upwards [hO₁] with u hu p hp
    exact hO (mk_mem_prod hu hρ) p hp
  obtain ⟨ρ, h4, h5⟩ := ((eventually_all.2 h1).and self_mem_nhdsWithin).exists
  exact ⟨ρ, h5, eventually_all.2 h4⟩

/-- Points of the smaller disc and points outside of the disc have different images, also after a small change
of the coordinate. -/
theorem eventually_sep : ∃ ε > 0, ∀ᶠ u : 𝒜.FieldSpace in 𝓝 0, ∀ (x : nodalPts X) (w : ℂ) (q : X.S) (η : ℂ),
    ‖w‖ ≤ 3 * Q.R → q ∉ 𝒟.disk x (4 * Q.R) → ‖η‖ < ε →
      𝒟₁.pt x ((Q.neck hk x).fx 𝒜 L u w * (1 + η)) ≠ 𝒜.psi L u q := by
  have h1 : ∀ x : nodalPts X, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ u : 𝒜.FieldSpace in 𝓝 0, ∀ (w : ℂ) (q : X.S) (η : ℂ),
      ‖w‖ ≤ 3 * Q.R → q ∉ 𝒟.disk x (4 * Q.R) → ‖η‖ < ε →
        𝒟₁.pt x ((Q.neck hk x).fx 𝒜 L u w * (1 + η)) ≠ 𝒜.psi L u q := fun x => by
    have hK : IsCompact ((closedBall (0 : ℂ) (3 * Q.R)) ×ˢ (𝒟.disk x (4 * Q.R))ᶜ) :=
      (isCompact_closedBall _ _).prod (isOpen_disk x _).isClosed_compl.isCompact
    have h2 := domainFamily_eventually_forall_compact (p₀ := ((0, 0) : 𝒜.FieldSpace × ℂ)) hK
      (Q := fun a b => 𝒟₁.pt x ((Q.neck hk x).fx 𝒜 L a.1 b.1 * (1 + a.2)) ≠ 𝒜.psi L a.1 b.2) (by
        rintro ⟨w, q⟩ ⟨hw, hq⟩
        have hw3 := mem_closedBall_zero_iff.1 hw
        have hR := Q.pos
        have hw' : w ∈ closedBall (0 : ℂ) (4 * Q.R) := mem_closedBall_zero_iff.2 (by dsimp only at hw3; linarith)
        have hwn := mem_closedBall_zero_iff.1 hw'
        have hne : 𝒟.pt x w ≠ q := fun h => hq (h ▸ pt_mem_disk (hwn.trans Q.lt.le)
          (by dsimp only at hw3; linarith))
        have t1 : Tendsto (fun z : (𝒜.FieldSpace × ℂ) × (ℂ × X.S) => (z.1.1, z.2.1)) (𝓝 ((0, 0), (w, q)))
            (𝓝 (0, w)) := ((continuous_fst.comp continuous_fst).prodMk
              (continuous_fst.comp continuous_snd)).tendsto _
        have t2 : Tendsto (fun z : (𝒜.FieldSpace × ℂ) × (ℂ × X.S) => (z.1.1, z.2.2)) (𝓝 ((0, 0), (w, q)))
            (𝓝 (0, q)) := ((continuous_fst.comp continuous_fst).prodMk
              (continuous_snd.comp continuous_snd)).tendsto _
        have t3 : Tendsto (fun z : (𝒜.FieldSpace × ℂ) × (ℂ × X.S) => 1 + z.1.2) (𝓝 ((0, 0), (w, q)))
            (𝓝 (1 + 0)) := (continuous_const.add (continuous_snd.comp continuous_fst)).tendsto _
        have t4 := (((Q.neck hk x).tendsto_fx (𝒜 := 𝒜) L hw').comp t1).mul t3
        have hm := Q.maps x w hw'
        have e1 : (Q.neck hk x).trans w * (1 + 0) = 𝒟₁.chart x (𝒟.pt x w) := by rw [add_zero, mul_one]; rfl
        rw [e1] at t4
        have t5 : ContinuousAt (𝒟₁.pt x) (𝒟₁.chart x (𝒟.pt x w)) := (contMDiffAt_pt hm.2.le).continuousAt
        have t6 := t5.tendsto.comp t4
        rw [pt_chart hm.1] at t6
        have t7 := (𝒜.tendsto_psi L q).comp t2
        have t8 : {p : X.S × X.S | p.1 ≠ p.2} ∈ 𝓝 (𝒟.pt x w, q) :=
          (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne
        exact (t6.prodMk_nhds t7) t8)
    obtain ⟨O₁, hO₁, O₂, hO₂, hO⟩ := mem_nhds_prod_iff.1 h2
    obtain ⟨ε₀, hε₀, hεO⟩ := Metric.mem_nhds_iff.1 hO₂
    have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ε₀ := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε₀)
    filter_upwards [h3] with ε hε
    filter_upwards [hO₁] with u hu w q η hw hq hη
    exact hO (mk_mem_prod hu (hεO (mem_ball_zero_iff.2 (hη.trans hε)))) (w, q)
      ⟨mem_closedBall_zero_iff.2 hw, hq⟩
  obtain ⟨ε, h4, h5⟩ := ((eventually_all.2 h1).and self_mem_nhdsWithin).exists
  exact ⟨ε, h5, eventually_all.2 h4⟩

end NeckFrame

/-! ## 4. All conditions -/

section All

variable {𝒟 𝒟₁ : SmallDiskStructure X} (Q : NeckFrame 𝒟 𝒟₁) (hJ0 : J 0 = X.j) (𝒜 : DiscAtlas (J 0) Z)
  (L : LocalAddition E2 X.S)

/-- **The constants.**  Uniform bounds for all necks and all small fields. -/
theorem NeckFrame.exists_constants : ∃ κ > 0, ∃ C > 0, ∃ r₀ > 0, r₀ ≤ Q.R / 2 ∧ ∀ᶠ u : 𝒜.FieldSpace in 𝓝 0,
    ∀ x, (∀ w ∈ closedBall (0 : ℂ) (4 * Q.R), ∀ w' ∈ closedBall (0 : ℂ) (4 * Q.R),
        κ * ‖w - w'‖ ≤ ‖(Q.neck hJ0 x).fx 𝒜 L u w - (Q.neck hJ0 x).fx 𝒜 L u w'‖ ∧
          κ * ‖(Q.neck hJ0 x).fx 𝒜 L u w - (Q.neck hJ0 x).fx 𝒜 L u w'‖ ≤ ‖w - w'‖) ∧
      (∀ ξ, ‖ξ‖ ≤ r₀ → circQ Q.R ξ ((Q.neck hJ0 x).outer 𝒜 L u) ≠ 0 ∧
        ‖circQ Q.R ξ ((Q.neck hJ0 x).outer 𝒜 L u)‖ ≤ C ∧ ‖(Q.neck hJ0 x).muX 𝒜 L u ξ‖ ≤ C * ‖ξ‖) ∧
      ∀ ξ ξ', ‖ξ‖ ≤ r₀ → ‖ξ'‖ ≤ r₀ →
        ‖(Q.neck hJ0 x).muX 𝒜 L u ξ - (Q.neck hJ0 x).muX 𝒜 L u ξ'‖ ≤ C * ‖ξ - ξ'‖ := by
  choose κ hκ h1 using fun x : nodalPts X => (Q.neck hJ0 x).exists_biLipschitz 𝒜 L
  choose C hC r hr hrR h2 using fun x : nodalPts X => (Q.neck hJ0 x).exists_mu_bound 𝒜 L
  have e1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, t ≤ κ x := eventually_all.2 fun x =>
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hκ x))
  have e2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ x, t ≤ r x) ∧ t ≤ Q.R / 2 := (eventually_all.2 fun x =>
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hr x))).and
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (half_pos Q.pos)))
  obtain ⟨κ₀, k1, k2⟩ := (e1.and self_mem_nhdsWithin).exists
  obtain ⟨r₀, ⟨k3, k4⟩, k5⟩ := (e2.and self_mem_nhdsWithin).exists
  obtain ⟨C₀, hC₀⟩ := (finite_range C).bddAbove
  have k6 : ∀ x, C x ≤ max C₀ 1 := fun x => (hC₀ (mem_range_self x)).trans (le_max_left _ _)
  refine ⟨κ₀, k2, max C₀ 1, lt_max_of_lt_right one_pos, r₀, k5, k4, ?_⟩
  filter_upwards [eventually_all.2 h1, eventually_all.2 h2] with u a1 a2 x
  refine ⟨fun w hw w' hw' => ?_, fun ξ hξ => ?_, fun ξ ξ' hξ hξ' => ?_⟩
  · obtain ⟨b1, b2⟩ := a1 x w hw w' hw'
    exact ⟨(mul_le_mul_of_nonneg_right (k1 x) (norm_nonneg _)).trans b1,
      (mul_le_mul_of_nonneg_right (k1 x) (norm_nonneg _)).trans b2⟩
  · obtain ⟨b1, -, b2, b3⟩ := (a2 x).1 ξ (hξ.trans (k3 x))
    exact ⟨b1, b2.trans (k6 x), b3.trans (mul_le_mul_of_nonneg_right (k6 x) (norm_nonneg _))⟩
  · exact ((a2 x).2 ξ ξ' (hξ.trans (k3 x)) (hξ'.trans (k3 x))).trans
      (mul_le_mul_of_nonneg_right (k6 x) (norm_nonneg _))

/-- The cut-off function is Lipschitz. -/
lemma NeckFrame.exists_lip : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ w w', |Q.β w - Q.β w'| ≤ Λ * ‖w - w'‖ := by
  have hc : HasCompactSupport Q.β := (isCompact_closedBall (0 : ℂ) (3 * Q.R)).of_isClosed_subset
    (isClosed_tsupport _) fun w hw => mem_closedBall_zero_iff.2 (Q.β_supp w hw)
  obtain ⟨Λ, hΛ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc (Q.smooth_β) (by simp)
  refine ⟨Λ, Λ.2, fun w w' => ?_⟩
  have := hΛ.dist_le_mul w w'
  rwa [Real.dist_eq, dist_eq_norm] at this

/-- **For small solutions and small parameters all conditions of `NeckGluing` hold.** -/
theorem NeckFrame.exists_neckGluing (hZ : nodalPts X ⊆ Z) (hm : ∀ i, X.marked i ∈ Z) :
    ∃ r κ ρ : ℝ, 0 < r ∧ r < Q.R ∧ ∃ ε > 0, ∀ᶠ u : 𝒜.FieldSpace in 𝓝 0, ∀ c : PlumbingPar X, (∀ e, ‖c.1 e‖ < ε) →
      (∀ e, ‖Q.newPar hJ0 𝒜 L c.1 u e‖ < 1) ∧ (∀ x, Q.lam hJ0 𝒜 L x u ≠ 0) ∧
      (∀ x w, NeckAdm c Q.R r x w → ‖c.at' x / w‖ < Q.R ∧
        circQ Q.R (c.at' x / w) ((Q.neck hJ0 x).outer 𝒜 L u) ≠ 0) ∧
      ∀ c' : PlumbingPar X, c'.1 = Q.newPar hJ0 𝒜 L c.1 u →
        ∀ (N : (X.nodes → ℂ) × 𝒜.FieldSpace → 𝒜.EndSpace) (k : AlmostComplexStructure E2 X.S) (v : E),
          Q.IsSolution hJ0 N L k c.1 u v → NeckGluing 𝒟 𝒟₁ k (J v) c c' (𝒜.psi L u)
            (fun x => (Q.neck hJ0 x).gx 𝒜 L (c.at' x) u) Q.R r κ ρ := by
  obtain ⟨κ, hκ, C, hC, r₀, hr₀, hr₀R, hcon⟩ := Q.exists_constants hJ0 𝒜 L
  obtain ⟨b, hb1, hb0, hbu⟩ := Q.eventually_lt hJ0 𝒜 L
  obtain ⟨ρ, hρ, hρu⟩ := Q.eventually_off_disk 𝒜 L
  obtain ⟨ε₀, hε₀, hsep⟩ := Q.eventually_sep hJ0 𝒜 L
  obtain ⟨Λ, hΛ, hβL⟩ := Q.exists_lip
  have hR := Q.pos
  -- the radius `r`
  have small : ∀ (f : ℝ → ℝ) (a : ℝ), Continuous f → f 0 < a → ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < a := fun f a hf h =>
    mem_nhdsWithin_of_mem_nhds (hf.continuousAt.eventually (gt_mem_nhds h))
  obtain ⟨r, ⟨r1, r2, r3, r4, r5, r6⟩, hr⟩ : ∃ r, (r < r₀ ∧ C * r < 1 / 4 ∧ C * r < κ ^ 2 / 8 ∧ C * r < ε₀ ∧
      b * (1 + C * r) < 1 ∧ r * (C * C) < κ / 2) ∧ 0 < r := by
    refine (((small (fun t => t) _ continuous_id hr₀).and ((small (fun t => C * t) _ (by fun_prop) ?_).and
      ((small (fun t => C * t) _ (by fun_prop) ?_).and ((small (fun t => C * t) _ (by fun_prop) ?_).and
        ((small (fun t => b * (1 + C * t)) _ (by fun_prop) ?_).and
          (small (fun t => t * (C * C)) _ (by fun_prop) ?_)))))).and self_mem_nhdsWithin).exists
    · simp
    · simp only [mul_zero]; positivity
    · simpa using hε₀
    · simpa using hb1
    · simpa using hκ
  -- the bound for the parameters
  obtain ⟨s, ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩, hs⟩ : ∃ s, (s < r ∧ C * C * s < ρ * (κ / 2) ∧
      C * C * s < κ / 2 * r * (κ / 2) ∧ C * C * (s * s) < ρ ∧ C * C * (s * s) < ρ * ρ ∧ C * C * (s * s) < 1 ∧
      Λ * C * (s * s) < κ ^ 2 / 8 ∧ s * s < Q.R ^ 2 / 4) ∧ 0 < s := by
    refine (((small (fun t => t) _ continuous_id hr).and ((small (fun t => C * C * t) _ (by fun_prop) ?_).and
      ((small (fun t => C * C * t) _ (by fun_prop) ?_).and
      ((small (fun t => C * C * (t * t)) _ (by fun_prop) ?_).and
      ((small (fun t => C * C * (t * t)) _ (by fun_prop) ?_).and
      ((small (fun t => C * C * (t * t)) _ (by fun_prop) ?_).and
      ((small (fun t => Λ * C * (t * t)) _ (by fun_prop) ?_).and
        (small (fun t => t * t) _ (by fun_prop) ?_)))))))).and self_mem_nhdsWithin).exists
    all_goals simp only [mul_zero]; positivity
  refine ⟨r, κ / 2, ρ, hr, by linarith, s * s, by positivity, ?_⟩
  filter_upwards [hcon, hbu, hρu, hsep, 𝒜.eventually_isHomeomorph_psi L] with u u1 u2 u3 u4 u5 c hc
  have hlam : ∀ x, Q.lam hJ0 𝒜 L x u ≠ 0 ∧ ‖Q.lam hJ0 𝒜 L x u‖ ≤ C * C := fun x => by
    obtain ⟨a1, a2, -⟩ := (u1 x).2.1 0 (by rw [norm_zero]; exact hr₀.le)
    obtain ⟨b1, b2, -⟩ := (u1 (partner x)).2.1 0 (by rw [norm_zero]; exact hr₀.le)
    refine ⟨mul_ne_zero a1 b1, ?_⟩
    rw [NeckFrame.lam, norm_mul]
    exact mul_le_mul a2 b2 (norm_nonneg _) hC.le
  -- the numbers `c / w` in the neck
  have hq : ∀ x w, NeckAdm c Q.R r x w → ‖c.at' x / w‖ ≤ r ∧ (w ≠ 0 ∨ c.at' x = 0) := fun x w hw => by
    by_cases h0 : c.at' x = 0
    · rw [h0, zero_div, norm_zero]; exact ⟨hr.le, Or.inr rfl⟩
    · have h1 := hw.2 h0
      have hwp : 0 < ‖w‖ := lt_of_le_of_lt (by positivity) h1
      refine ⟨?_, Or.inl (norm_pos_iff.1 hwp)⟩
      rw [norm_div, div_le_iff₀ hwp]
      rw [div_lt_iff₀ hr] at h1
      linarith
  refine ⟨fun e => ?_, fun x => (hlam x).1, fun x w hw => ⟨(hq x w hw).1.trans_lt (by linarith),
    ((u1 x).2.1 _ ((hq x w hw).1.trans r1.le)).1⟩, fun c' hc' N k v hsol => ?_⟩
  · obtain ⟨x, rfl⟩ := exists_nodeOf e
    rw [NeckFrame.newPar, Q.lamN_nodeOf, norm_mul]
    calc _ ≤ s * s * (C * C) := mul_le_mul (hc _).le (hlam x).2 (norm_nonneg _) (by positivity)
      _ < 1 := by linarith
  have hcx : ∀ x, ‖c.at' x‖ < s * s := fun x => hc (nodeOf x)
  have hc'x : ∀ x, c'.at' x = c.at' x * Q.lam hJ0 𝒜 L x u := fun x => by
    have : c'.at' x = Q.newPar hJ0 𝒜 L c.1 u (nodeOf x) := by rw [← hc']; rfl
    rw [this, NeckFrame.newPar, Q.lamN_nodeOf]; rfl
  have hc'n : ∀ x, ‖c'.at' x‖ ≤ C * C * ‖c.at' x‖ := fun x => by
    rw [hc'x, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hlam x).2 (norm_nonneg _)
  have hη : ∀ x w, NeckAdm c Q.R r x w → ‖(Q.β w : ℂ) * (Q.neck hJ0 x).muX 𝒜 L u (c.at' x / w)‖ ≤ C * r :=
    fun x w hw => by
      have h1 := (hq x w hw).1
      have h2 := ((u1 x).2.1 _ (h1.trans r1.le)).2.2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Q.β_mem w).1]
      calc _ ≤ 1 * (C * r) := mul_le_mul (Q.β_mem w).2 (h2.trans (mul_le_mul_of_nonneg_left h1 hC.le))
            (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
  have hfac : ∀ x w, NeckAdm c Q.R r x w →
      3 / 4 ≤ ‖1 + (Q.β w : ℂ) * (Q.neck hJ0 x).muX 𝒜 L u (c.at' x / w)‖ ∧
        ‖1 + (Q.β w : ℂ) * (Q.neck hJ0 x).muX 𝒜 L u (c.at' x / w)‖ ≤ 1 + C * r := fun x w hw => by
    have h1 := hη x w hw
    have h2 := norm_sub_norm_le (1 : ℂ) (-((Q.β w : ℂ) * (Q.neck hJ0 x).muX 𝒜 L u (c.at' x / w)))
    have h3 := norm_add_le (1 : ℂ) ((Q.β w : ℂ) * (Q.neck hJ0 x).muX 𝒜 L u (c.at' x / w))
    rw [norm_one, norm_neg, sub_neg_eq_add] at h2
    rw [norm_one] at h3
    constructor <;> linarith
  have hf0 : ∀ x, (Q.neck hJ0 x).fx 𝒜 L u 0 = 0 := fun x => by
    refine Neck.fx_zero _ _ _ _ (hZ ?_) ?_
    · change 𝒟.pt x 0 ∈ _
      rw [pt_zero]; exact x.2
    · change 𝒟₁.chart x (𝒟.pt x 0) = 0
      rw [pt_zero, 𝒟₁.zero]
  have hB : ∀ {w : ℂ}, ‖w‖ ≤ 4 * Q.R → w ∈ closedBall (0 : ℂ) (4 * Q.R) := fun hw => mem_closedBall_zero_iff.2 hw
  have h0B : (0 : ℂ) ∈ closedBall (0 : ℂ) (4 * Q.R) := hB (by rw [norm_zero]; linarith)
  have hf1 : ∀ x w, ‖w‖ ≤ 4 * Q.R → κ * ‖w‖ ≤ ‖(Q.neck hJ0 x).fx 𝒜 L u w‖ ∧
      κ * ‖(Q.neck hJ0 x).fx 𝒜 L u w‖ ≤ ‖w‖ := fun x w hw => by
    have := (u1 x).1 w (hB hw) 0 h0B
    rwa [hf0, sub_zero, sub_zero] at this
  have hsqrt : ∀ x, √‖c.at' x‖ < s := fun x => by
    rw [Real.sqrt_lt' hs, sq]; exact hcx x
  have hsq : ∀ x, √‖c.at' x‖ * √‖c.at' x‖ = ‖c.at' x‖ := fun x => Real.mul_self_sqrt (norm_nonneg _)
  exact
    { R_pos := hR
      R_lt := Q.lt
      r_pos := hr
      r_lt := by linarith
      κ_pos := half_pos hκ
      ρ_pos := hρ
      agrees := hsol.agrees
      agrees' := hsol.agrees'
      homeo := u5
      hol_off := fun p hp => by
        obtain ⟨i, hi, hd⟩ := 𝒜.cover p
        obtain ⟨T, h1, h2⟩ := (hsol.holoAt_off hp hi hd).exists_mfderiv hsol.good hi hd
        refine ⟨T, h1, ?_, h2⟩
        have h3 := hsol.good.injective_mfderiv p
        rwa [h1.mfderiv] at h3
      maps := fun x w hw => hsol.maps x w hw
      g_eq := fun x w hw hw' => by
        rw [Neck.gx_eq _ hw]
        exact pt_chart (hsol.maps x w hw').1
      g_hol := fun x w hw ha => by
        have h1 := hq x w ha
        have h2 := (hfac x w ha).1
        refine (Q.neck hJ0 x).differentiableAt_gx ((hcx x).le.trans s8.le) hw
          (h1.1.trans_lt (by change r < Q.R; linarith)) h1.2 ((u1 x).2.1 _ (h1.1.trans r1.le)).1
          (norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) h2)) (hsol.commute_neck hw)
      g_lt := fun x w ha => by
        rw [Neck.gx, norm_mul]
        calc _ ≤ b * (1 + C * r) := mul_le_mul (u2 x w ha.1) (hfac x w ha).2 (norm_nonneg _) hb0.le
          _ < 1 := r5
      g_low := fun x w w' ha ha' => neck_low (B := closedBall (0 : ℂ) (4 * Q.R)) (r₀ := r₀) (Λ := Λ) hκ hC
        (fun w hw w' hw' => ((u1 x).1 w hw w' hw').1) (fun w hw => (hf1 x w (mem_closedBall_zero_iff.1 hw)).2)
        (fun ξ hξ => ((u1 x).2.1 ξ hξ).2.2) (u1 x).2.2 Q.β_mem hβL hΛ hr r1.le r2.le r3.le
        ((mul_le_mul_of_nonneg_left (hcx x).le (by positivity)).trans s7.le) (hB ha.1) (hB ha'.1) ha.2 ha'.2
      g_bd := fun x w ha => by
        rw [Neck.gx, norm_mul]
        have h1 := (hf1 x w ha.1).1
        have h2 := (hfac x w ha).1
        have h3 : κ * ‖w‖ * (3 / 4) ≤ _ := mul_le_mul h1 h2 (by norm_num) (norm_nonneg _)
        refine le_trans ?_ h3
        have := norm_nonneg w
        nlinarith
      g_zero := fun x _ => by
        rw [Neck.gx, hf0, zero_mul]
      g_mul := fun x w w' h0 hww hw hw' => by
        have h1 := hsol.gx_mul hZ x (w := w) (w' := w') (by rw [hww]; exact h0) (by linarith) (by linarith)
          ((u1 x).2.1 _ (by linarith)).1 ((u1 (partner x)).2.1 _ (by linarith)).1
        rw [hww] at h1
        rw [c.at_partner, hc'x, h1]; rfl
      zero_iff := fun x => by rw [hc'x, mul_eq_zero, or_iff_left (hlam x).1]
      off := fun x p hp => u3 x p hp
      sep := fun x w q hw ha hq' => u4 x w q _ hw hq' ((hη x w ha).trans_lt r4)
      marked := fun i => 𝒜.psi_eq_self u (hm i)
      small₁ := fun x _ => (hsqrt x).trans s1
      small₂ := fun x h0 => by
        refine (hc'n x).trans ?_
        rw [← mul_div_assoc, le_div_iff₀ hr]
        have := norm_nonneg (c.at' x)
        nlinarith
      small₃ := fun x h0 => by
        refine (hc'n x).trans_lt ?_
        have h1 := Real.sqrt_pos.2 (norm_pos_iff.2 h0)
        have h2 : C * C * √‖c.at' x‖ < ρ * (κ / 2) :=
          (mul_le_mul_of_nonneg_left (hsqrt x).le (by positivity)).trans_lt s2
        have h3 := mul_lt_mul_of_pos_right h2 h1
        rw [mul_assoc (C * C), hsq x] at h3
        linarith
      small₄ := fun x h0 => by
        refine (hc'n x).trans_lt ?_
        have h1 := Real.sqrt_pos.2 (norm_pos_iff.2 h0)
        have h2 : C * C * √‖c.at' x‖ < κ / 2 * r * (κ / 2) :=
          (mul_le_mul_of_nonneg_left (hsqrt x).le (by positivity)).trans_lt s3
        have h3 := mul_lt_mul_of_pos_right h2 h1
        rw [mul_assoc (C * C), hsq x] at h3
        linarith
      small₅ := fun x => by
        have h1 := (hc'n x).trans (mul_le_mul_of_nonneg_left (hcx x).le (by positivity))
        exact ⟨h1.trans_lt s4, h1.trans_lt s5⟩ }

end All

end GWMemoir.General
