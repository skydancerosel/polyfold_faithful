import GWMemoir.P1CptNeckCont
import GWMemoir.CokernelSphere
import GWMemoir.P1NodeSec

/-!
# The ghost reading of a holomorphic family on the one-node chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the glued surface
`S_a`, the cut-off `β_a` of (2.2)) and §3.1 (pp. 66–68: the section spaces `H^{3,δ₀}_c(u*TQ)` along
the nodal map `u₀ = (id, e₂)` of `twoSpheres`), for Theorem 1.12, toward Gromov compactness for
`Z̄_{0,3}(ℙ¹, [ℙ¹])` (step 12.2 of the plan: the explicit nodal coordinates of the holomorphic
objects).

On the glued surface `S_a` a ghost point with coordinate `w = χ(y)` sits at the main coordinate
`z = c / w = c σ(y)` (`σ = 1/χ` the stereographic coordinate at `-e₂`, `c = c(a)`).  A map of the
main sphere read in the chart `φ` of `S²` at `e₂` is a function `Φ(q, z)` of the main coordinate
(`q` a parameter).  Its **ghost reading**, cut off to its value at the node deep in the ghost
neck, is the section along the constant map `e₂` of the ghost sphere

  `τ(c, q)(y) = β(-log|χ(y)| / 2π - m(c)) (Φ(q, c σ(y)) - Φ(q, 0))`,  `m(c) = -log|c|/4π + m₁`

(`etaGv`), `0` at the nodal point `e₂` and on the main sphere (`etaG`).  In the polar coordinates
`w = e^{-2π(s+it)}` of the ghost neck this is the neck tail `ntTail` of `GWMemoir.P1CptNeck`.

## Contents

* `toHdisc_sub`, **`norm_sq_toHdisc`**, **`continuousAt_toHdisc_param`**: the disc blocks
  `toHdisc` (smooth functions supported in the closed disc) are linear, their norm is
  `Nsq k δ`, and a family with jointly continuous derivatives is continuous into `H^{k,δ}`.
* `p1ce_contDiff_mul_of_closed`: a cut-off times a function smooth near its support is smooth.
* `etaGv`, `etaG`: the ghost reading and the section; `etaG_inl`, `etaGv_pt2`, `etaG_c_zero`
  (`τ(0, q) = 0`), `etaGv_of_ne` (the formula off `e₂`), `etaGv_zero_near` (`τ = 0` near `e₂`);
* **`continuous_etaGv`**, **`isContSection_etaG`**, **`isMatchingSection_etaG`**,
  `etaG_sigma`: `τ(c, q)` is a continuous section along `u₀` with matching values at the node,
  vanishing at the stabilization point `inl e₁`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open SobAlg Neck

/-! ## 1. Disc blocks of families -/

section Disc

variable {F G : ℝ × ℝ → ℝ}

lemma tsupport_sub_closedDisc (hFK : tsupport F ⊆ closedDisc) (hGK : tsupport G ⊆ closedDisc) :
    tsupport (F - G) ⊆ closedDisc :=
  (tsupport_sub F G).trans (union_subset hFK hGK)

/-- **`toHdisc` is additive**: `toHdisc (F - G) = toHdisc F - toHdisc G`. -/
lemma toHdisc_sub {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hF : ContDiff ℝ ∞ F)
    (hFK : tsupport F ⊆ closedDisc) (hG : ContDiff ℝ ∞ G) (hGK : tsupport G ⊆ closedDisc) :
    toHdisc (hF.sub hG) (tsupport_sub_closedDisc hFK hGK) k hδ =
      toHdisc hF hFK k hδ - toHdisc hG hGK k hδ := by
  apply valCLM_injective
  rw [map_sub]
  refine Lp.ext ?_
  filter_upwards [val_toHdisc (hF.sub hG) (tsupport_sub_closedDisc hFK hGK) k hδ,
    val_toHdisc hF hFK k hδ, val_toHdisc hG hGK k hδ,
    Lp.coeFn_sub (valCLM k hδ (toHdisc hF hFK k hδ)) (valCLM k hδ (toHdisc hG hGK k hδ))]
    with x h1 h2 h3 h4
  rw [h4, Pi.sub_apply]
  change H.val (toHdisc (hF.sub hG) (tsupport_sub_closedDisc hFK hGK) k hδ) x =
    H.val (toHdisc hF hFK k hδ) x - H.val (toHdisc hG hGK k hδ) x
  rw [h1, h2, h3]

/-- **The norm of a disc block**: `‖toHdisc F‖²_{k,δ} = Nsq k δ F`. -/
theorem norm_sq_toHdisc (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hF : ContDiff ℝ ∞ F)
    (hFK : tsupport F ⊆ closedDisc) : ‖toHdisc hF hFK k hδ‖ ^ 2 = Nsq k δ F := by
  rw [norm_sq_H, Nsq, ← Finset.sum_coe_sort (Polyfold.CylinderSobolev.idx k)]
  refine Finset.sum_congr rfl fun p _ => ?_
  set u := toHdisc hF hFK k hδ
  have hg : HasWeakDeriv p.1.1 p.1.2 ((H.toSub u : Hsub k hδ) : Lp ℝ 2 cyl)
      (pD p.1.1 p.1.2 F) :=
    (ChartChange.hasWeakDeriv_of_supp isCompact_closedDisc closedDisc_sub hF hFK _ _).congr_ae
      (memLp_of_closedDisc hF hFK).coeFn_toLp.symm (ae_eq_refl _)
  have hm : MemLp (pD p.1.1 p.1.2 F) 2 cyl :=
    (contDiff_pD hF _ _).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_of_closedDisc ((tsupport_pD_subset F _ _).trans hFK))
  have hdv : dv (H.toSub u) p =ᵐ[cyl] pD p.1.1 p.1.2 F := dv_unique (H.toSub u) p hg hm
  rw [norm_sq_eq_integral, En]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_wdv (H.toSub u) p, hdv] with x hx h2
  rw [hx, h2]

lemma closedDisc_abs_le {p : ℝ × ℝ} (hp : p ∈ closedDisc) : |p.1| ≤ 1 := by
  simp only [closedDisc, mem_ofPred_eq] at hp
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (p.2 - 1 / 2), sq_nonneg (p.1 + 1), sq_nonneg (p.1 - 1)]

/-- **A family of disc blocks with jointly continuous derivatives up to order `k` is continuous
into `H^{k,δ}`.** -/
theorem continuousAt_toHdisc_param {Q : Type*} [TopologicalSpace Q] {k : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) {F : Q → ℝ × ℝ → ℝ} (hF : ∀ q, ContDiff ℝ ∞ (F q))
    (hFK : ∀ q, tsupport (F q) ⊆ closedDisc) {q₀ : Q} {U : Set Q} (hU : U ∈ 𝓝 q₀)
    (hc : ∀ a b, a + b ≤ k →
      ContinuousOn (fun z : Q × (ℝ × ℝ) => pD a b (F z.1) z.2) (U ×ˢ univ)) :
    ContinuousAt (fun q => toHdisc (hF q) (hFK q) k hδ) q₀ := by
  have hq₀ : q₀ ∈ U := mem_of_mem_nhds hU
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set X := ((Polyfold.CylinderSobolev.idx k).card : ℝ) * (Real.exp (2 * δ * 1) * (2 * 1)) with hX
  have hX0 : 0 ≤ X := by positivity
  set η := ε / Real.sqrt (X + 1) with hηdef
  have hη : 0 < η := div_pos hε (Real.sqrt_pos.2 (by linarith))
  have hout : ∀ q a b, ∀ x ∉ closedDisc, pD a b (F q) x = 0 := fun q a b x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx ((tsupport_pD_subset _ a b).trans (hFK q) h)
  have hev : ∀ p ∈ Polyfold.CylinderSobolev.idx k, ∀ᶠ q in 𝓝 q₀, ∀ x ∈ closedDisc,
      dist (pD p.1 p.2 (F q) x) (pD p.1 p.2 (F q₀) x) < η := by
    intro p hp
    obtain ⟨v, hv, hvp⟩ := isCompact_closedDisc.mem_uniformity_of_prod
      (f := fun q x => pD p.1 p.2 (F q) x) (s := U) (q := q₀)
      ((hc p.1 p.2 (mem_idx.1 hp)).mono (prod_mono le_rfl (subset_univ _))) hq₀
      (Metric.dist_mem_uniformity hη)
    rw [nhdsWithin_eq_nhds.2 hU] at hv
    filter_upwards [hv] with q hq x hx
    exact hvp q hq x hx
  filter_upwards [(eventually_all_finset (Polyfold.CylinderSobolev.idx k)).2 hev] with q hq
  rw [dist_eq_norm, ← toHdisc_sub hδ (hF q) (hFK q) (hF q₀) (hFK q₀)]
  have hN := norm_sq_toHdisc k hδ ((hF q).sub (hF q₀)) (tsupport_sub_closedDisc (hFK q) (hFK q₀))
  have hterm : ∀ p ∈ Polyfold.CylinderSobolev.idx k, En δ (pD p.1 p.2 (F q - F q₀)) ≤
      Real.exp (2 * δ * 1) * η ^ 2 * (2 * 1) := by
    intro p hp
    have e : pD p.1 p.2 (F q - F q₀) = fun x => pD p.1 p.2 (F q) x - pD p.1 p.2 (F q₀) x :=
      pD_sub (hF q) (hF q₀) p.1 p.2
    rw [e]
    refine En_le_of_sup hδ zero_le_one (fun x hx => ?_) (fun x => ?_)
    · have hx' : x ∉ closedDisc := fun h => absurd (closedDisc_abs_le h) (not_le.2 hx)
      rw [hout q _ _ x hx', hout q₀ _ _ x hx', sub_self]
    · by_cases hx : x ∈ closedDisc
      · have h := hq p hp x hx
        rw [Real.dist_eq] at h
        exact h.le
      · rw [hout q _ _ x hx, hout q₀ _ _ x hx, sub_self, abs_zero]
        exact hη.le
  have hsum : Nsq k δ (F q - F q₀) ≤ X * η ^ 2 := by
    rw [Nsq]
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hX]
    ring
  have hη2 : η ^ 2 = ε ^ 2 / (X + 1) := by
    rw [hηdef, div_pow, Real.sq_sqrt (by linarith)]
  have hlt : X * η ^ 2 < ε ^ 2 := by
    rw [hη2, mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith [sq_pos_of_pos hε]
  have h2 : ‖toHdisc ((hF q).sub (hF q₀)) (tsupport_sub_closedDisc (hFK q) (hFK q₀)) k hδ‖ ^ 2 <
      ε ^ 2 := by
    rw [hN]; exact hsum.trans_lt hlt
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 h2

/-- A cut-off times a function smooth on an open neighbourhood of the support of the cut-off is
smooth. -/
lemma p1ce_contDiff_mul_of_closed {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {c f : Y → ℝ} {K U : Set Y} (hc : ContDiff ℝ ∞ c) (hcK : ∀ y ∉ K, c y = 0)
    (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ fun y => c y * f y := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ U
  · exact hc.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hy))
  · have hyK : y ∉ K := fun h => hy (hKU h)
    have hev : (fun _ => (0 : ℝ)) =ᶠ[𝓝 y] fun y => c y * f y := by
      filter_upwards [hK.isOpen_compl.mem_nhds hyK] with y' hy'
      rw [hcK y' hy', zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev.symm

end Disc

/-! ## 2. The cut-off weight -/

section Cut

variable {β : ℝ → ℝ}

/-- **The cut-off weight** `w ↦ β(log|w| / 2π - m)`, with the value `1` at `w = 0`. -/
def etaCw (β : ℝ → ℝ) (m : ℝ) (w : ℂ) : ℝ :=
  if w = 0 then 1 else β (Real.log ‖w‖ / (2 * Real.pi) - m)

lemma etaCw_of_ne {m : ℝ} {w : ℂ} (hw : w ≠ 0) :
    etaCw β m w = β (Real.log ‖w‖ / (2 * Real.pi) - m) := if_neg hw

lemma etaCw_eq_one (hβ : IsCutoff β) {m : ℝ} {w : ℂ}
    (hw : Real.log ‖w‖ / (2 * Real.pi) ≤ m - 1) : etaCw β m w = 1 := by
  unfold etaCw
  split_ifs
  · rfl
  · exact hβ.one_of_le _ (by linarith)

lemma etaCw_eq_zero (hβ : IsCutoff β) {m : ℝ} {w : ℂ} (hw : w ≠ 0)
    (h : m + 1 ≤ Real.log ‖w‖ / (2 * Real.pi)) : etaCw β m w = 0 := by
  rw [etaCw_of_ne hw]; exact hβ.zero_of_ge (by linarith)

/-- **The cut-off weight is smooth** on `ℂ`. -/
lemma contDiff_etaCw (hβ : IsCutoff β) (m : ℝ) : ContDiff ℝ ∞ (etaCw β m) := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  by_cases hw : w = 0
  · subst hw
    have hev : (fun _ => (1 : ℝ)) =ᶠ[𝓝 (0 : ℂ)] etaCw β m := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos (2 * Real.pi * (m - 1)))]
        with w hw
      rw [mem_ball_zero_iff] at hw
      unfold etaCw
      split_ifs with h0
      · rfl
      · have hpos : 0 < ‖w‖ := norm_pos_iff.2 h0
        have hl : Real.log ‖w‖ < 2 * Real.pi * (m - 1) := (Real.log_lt_iff_lt_exp hpos).2 hw
        have hπ := Real.pi_pos
        have h2 : Real.log ‖w‖ / (2 * Real.pi) ≤ m - 1 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        exact (hβ.one_of_le _ (by linarith)).symm
    exact contDiffAt_const.congr_of_eventuallyEq hev.symm
  · have hev : (fun w => β (Real.log ‖w‖ / (2 * Real.pi) - m)) =ᶠ[𝓝 w] etaCw β m := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hw] with w' hw'
      exact (etaCw_of_ne hw').symm
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev.symm
    have hl : ContDiffAt ℝ ∞ (fun w : ℂ => Real.log ‖w‖) w :=
      (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hw)).comp w (contDiffAt_norm ℝ hw)
    exact hβ.smooth.contDiffAt.comp w ((hl.div_const _).sub contDiffAt_const)

lemma continuous_etaCw (hβ : IsCutoff β) (m : ℝ) : Continuous (etaCw β m) :=
  (contDiff_etaCw hβ m).continuous

end Cut

/-! ## 3. The ghost reading -/

section Ghost

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {β : ℝ → ℝ}

/-- **The ghost reading** of `Φ(q, ·)` at the gluing constant `c`, cut off at the depth
`m(c) = -log|c| / 4π + m₁` of the ghost neck:
`τ(c, q)(y) = β(log|σ(y)| / 2π - m(c)) (Φ(q, c σ(y)) - Φ(q, 0))`, and `0` at `e₂`. -/
def etaGv (β : ℝ → ℝ) (Φ : P × ℂ → E2) (m₁ : ℝ) (c : ℂ) (q : P) (y : S2) : E2 :=
  if y = pt 2 then 0 else etaCw β (ntM m₁ c) (sig y) • (Φ (q, c * sig y) - Φ (q, 0))

/-- **The ghost section** `τ(c, q)`: `0` on the main sphere, the ghost reading on the ghost
sphere. -/
def etaG (β : ℝ → ℝ) (Φ : P × ℂ → E2) (m₁ : ℝ) (c : ℂ) (q : P) : Section E2 twoSpheres :=
  Sum.elim (fun _ => 0) (etaGv β Φ m₁ c q)

variable {Φ : P × ℂ → E2} {m₁ : ℝ} {c : ℂ} {q : P}

@[simp] lemma etaG_inl (y : S2) : etaG β Φ m₁ c q (Sum.inl y) = 0 := rfl

@[simp] lemma etaG_inr (y : S2) : etaG β Φ m₁ c q (Sum.inr y) = etaGv β Φ m₁ c q y := rfl

lemma etaGv_pt2 : etaGv β Φ m₁ c q (pt 2) = 0 := if_pos rfl

lemma etaGv_of_ne {y : S2} (hy : y ≠ pt 2) :
    etaGv β Φ m₁ c q y = etaCw β (ntM m₁ c) (sig y) • (Φ (q, c * sig y) - Φ (q, 0)) := if_neg hy

/-- **At `c = 0` the ghost reading vanishes.** -/
lemma etaGv_c_zero : etaGv β Φ m₁ 0 q = 0 := by
  funext y
  unfold etaGv
  split_ifs
  · rfl
  · simp

lemma etaG_c_zero : etaG β Φ m₁ 0 q = 0 := by
  funext y
  rcases y with y | y
  · rfl
  · exact congrFun etaGv_c_zero y

/-- **The stabilization point**: `τ(c, q)(e₁) = 0` on the main sphere. -/
lemma etaG_sigma : etaG β Φ m₁ c q (Sum.inl (pt 1)) = 0 := rfl

lemma p1ce_pt2_ne : (pt 2 : S2) ≠ -pt 2 :=
  (nodeSa_mem_chi_source_iff _).1 (by rw [← nodeSa_chi_symm_zero]; exact nodeSa_chi_symm_mem 0)

lemma p1ce_chi_pt2 : nodeU_chart (pt 2) = 0 := by
  have h := nodeSa_chi_chi_symm 0
  rwa [nodeSa_chi_symm_zero] at h

lemma p1ce_pt2_mem : (pt 2 : S2) ∈ nodeU_chart.source :=
  (nodeSa_mem_chi_source_iff _).2 p1ce_pt2_ne

/-- **The ghost reading vanishes near the node.** -/
lemma etaGv_zero_near (hβ : IsCutoff β) :
    ∀ᶠ y in 𝓝 (pt 2 : S2), etaGv β Φ m₁ c q y = 0 := by
  set m := ntM m₁ c
  have hρ : 0 < Real.exp (-(2 * Real.pi * (m + 1))) := Real.exp_pos _
  have h1 := (nodeU_chart.continuousAt p1ce_pt2_mem).eventually (Metric.ball_mem_nhds _ hρ)
  rw [p1ce_chi_pt2] at h1
  filter_upwards [h1, nodeU_chart.open_source.mem_nhds p1ce_pt2_mem] with y hy hys
  by_cases hy2 : y = pt 2
  · rw [hy2]; exact etaGv_pt2
  rw [etaGv_of_ne hy2]
  have hy' : y ≠ -pt 2 := (nodeSa_mem_chi_source_iff _).1 hys
  have hχ0 : nodeU_chart y ≠ 0 := fun h => hy2 ((nodeSa_chi_eq_zero_iff hy').1 h)
  have hs : sig y = (nodeU_chart y)⁻¹ := nodeSa_sig_eq_inv hy' hy2
  have hs0 : sig y ≠ 0 := by rw [hs]; exact inv_ne_zero hχ0
  rw [dist_zero_right] at hy
  have hpos : 0 < ‖nodeU_chart y‖ := norm_pos_iff.2 hχ0
  have hl : Real.log ‖sig y‖ = -Real.log ‖nodeU_chart y‖ := by
    rw [hs, norm_inv, Real.log_inv]
  have hl2 : Real.log ‖nodeU_chart y‖ < -(2 * Real.pi * (m + 1)) :=
    (Real.log_lt_iff_lt_exp hpos).2 hy
  have hπ := Real.pi_pos
  rw [etaCw_eq_zero hβ hs0 (by rw [le_div_iff₀ (by positivity)]; linarith), zero_smul]

/-- **The ghost reading is continuous** on `S²`. -/
theorem continuous_etaGv (hβ : IsCutoff β) (hΦ : Continuous Φ) :
    Continuous (etaGv β Φ m₁ c q) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  by_cases hy₀ : y₀ = pt 2
  · subst hy₀
    refine (continuousAt_const (y := (0 : E2))).congr ?_
    filter_upwards [etaGv_zero_near (Φ := Φ) (m₁ := m₁) (c := c) (q := q) hβ] with y hy
    exact hy.symm
  · have hs : y₀ ∈ sig.source := (mem_sig_source_iff _).2 hy₀
    have hsc : ContinuousAt sig y₀ := sig.continuousAt hs
    have hg : ContinuousAt (fun y => etaCw β (ntM m₁ c) (sig y) • (Φ (q, c * sig y) - Φ (q, 0)))
        y₀ :=
      ((continuous_etaCw hβ _).continuousAt.comp hsc).smul
        ((hΦ.continuousAt.comp (continuousAt_const.prodMk (continuousAt_const.mul hsc))).sub
          continuousAt_const)
    refine hg.congr ?_
    filter_upwards [sig.open_source.mem_nhds hs] with y hy
    exact (etaGv_of_ne ((mem_sig_source_iff _).1 hy)).symm

theorem continuous_etaG (hβ : IsCutoff β) (hΦ : Continuous Φ) :
    Continuous (etaG β Φ m₁ c q) :=
  continuous_const.sumElim (continuous_etaGv hβ hΦ)

/-- **`τ(c, q)` is a continuous section along `u₀`.** -/
theorem isContSection_etaG (hβ : IsCutoff β) (hΦ : Continuous Φ) :
    IsContSection p1NFold (etaG β Φ m₁ c q) := by
  intro x
  rcases x with x | x
  · refine (continuousAt_const (y := (0 : E2))).congr ?_
    filter_upwards [isOpen_range_inl.mem_nhds (mem_range_self (f := (Sum.inl : S2 → S22)) x)]
      with y hy
    obtain ⟨y', rfl⟩ := hy
    exact (map_zero _).symm
  · refine (continuous_etaG (m₁ := m₁) (c := c) (q := q) hβ hΦ).continuousAt.congr ?_
    filter_upwards [isOpen_range_inr.mem_nhds (mem_range_self (f := (Sum.inr : S2 → S22)) x)]
      with y hy
    obtain ⟨y', rfl⟩ := hy
    exact (tangentCoordChange_self (I := 𝓘(ℝ, E2)) (mem_extChartAt_source (pt 2 : S2))).symm

lemma etaG_nodal {x : twoSpheres.S} (hx : x ∈ twoSpheres.nodalPts) :
    etaG β Φ m₁ c q x = 0 := by
  rcases twoSpheres_nodal_cases hx with rfl | rfl
  · rfl
  · exact etaGv_pt2

/-- **`τ(c, q)` has matching values at the node** (both `0`). -/
theorem isMatchingSection_etaG : IsMatchingSection twoSpheres (etaG β Φ m₁ c q) := by
  intro x y hxy
  rw [etaG_nodal ⟨_, hxy, Sym2.mem_mk_left x y⟩, etaG_nodal ⟨_, hxy, Sym2.mem_mk_right x y⟩]

end Ghost

end GWMemoir
