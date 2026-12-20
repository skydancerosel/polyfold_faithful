import GWMemoir.P1Prop16
import GWMemoir.P1GlGl57
import GWMemoir.P1Prop11

/-!
# Theorem 3.22 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: inverse gluing at limits for the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (properness of
the chart family at nodal points), for the family `P1GData2`: the field `C` of `P1p15InvLimFam`
(`GWMemoir.P1Prop15`), i.e. `P1p15InvLim` for every corner chart `C_{s,j}` whose constraints sit
at `σ = (A e₀, A e₁)` (the field `sig` of `P1FinFam`).

Let `x_n = ((a₁, a₂)_n, η_n)` be points of `C_{s,j}` with `‖η_n‖ ≤ r < r_{s,j}` and
`(a₁, a₂)_n → a₀` with `a₀₁, a₀₂ ≠ 0`, whose objects are represented at points `z_n → z₀` of the
model at a smooth centre `C'`.  The map `w₀ = ex(u_{C'}, ξ_{z₀})` of `z₀` is moved to a centre
`u` built at `w₀` (`p1g6_exists_smooth_hemi`, `p1g26_exists_atlas`, `p1g14C`) by the change of
centre `p1g10F`.  There the inverse of the gluing of `GWMemoir.P1GlGl55`–`GWMemoir.P1GlGl57` is
taken at the constant gluing parameters `a = (a₁, a₂)` (no implicit function theorem is needed
at the limit):

* `p1g56_pt` at `(a_n, v_n)`, `p1ci_proj` and `p1ci_inj11` give `v(a_n, v_n) = η_n`;
* `v(a, v)` is jointly continuous (`p1p18_continuousAt_V`), so `η_n → v(a₀, v₀)` and
  `‖v(a₀, v₀)‖ ≤ r`;
* the margin at `(a₀, v₀)` is positive: it is the limit of the margins of the glued maps of
  type `11`, which are bounded below uniformly (`p1prop11_margin_lb`, `p1prop11_corner_pt`,
  `p1prop11_ghost`); `p1p18_continuousAt_mg`, `p1p18_margin`;
* the two marked-point conditions at `Θ_C⁻¹ e₀`, `Θ_C⁻¹ e₁` hold at `(a₀, v₀)` as limits of those
  along the sequence (`p1g53_Tx_Ys`, `p1g57_continuousAt_thi`);
* at `(a₀, v₀)` the vector glues to `ex(u, ξ_{v₀}) = w₀` (`p1g56_pt`, `p1g51_Tx_eq`).

## Main results

* `p1p18_continuousAt_mg`, `p1p18_margin`: the margin at constant gluing parameters, jointly
  continuous in `(a, v, y)`, and bounded below near a point where it is positive;
* `p1p18_continuousAt_V`: the vector of the inverse at constant gluing parameters is jointly
  continuous in `(a, v)`;
* `p1p18_tg`: the target map of a represented glued point is its glued map of type `11`;
* **`p1p18_inv_lim`**: inverse gluing at a limit in the model at a smooth centre, for a corner
  chart;
* `p1p18_C_read`: a represented object of `C_{s,j}` over `a₁, a₂ ≠ 0` reads as its glued map;
* **`p1p18_invLim_C`**: `P1p15InvLim` for every corner chart `C_{s,j}` of `P1GData2` with the
  constraints at `σ = (A e₀, A e₁)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The margin at constant gluing parameters -/

section Margin

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC)
  (hDu : DiscsInChartsAt uC As) (τ : Equiv.Perm (Fin 3)) (c : p1Conf3)

set_option quotPrecheck false in
local notation "EW" => (p1g14C hu As hDu δs h0s hmonos).W

/-- **The margin at a constant pair of gluing parameters is jointly continuous** in the
parameters `a = (a₁, a₂)`, the point `v` of the model and `y`, at a point with `a₀ ∈ t4kΛ²`. -/
theorem p1p18_continuousAt_mg {a₀ : ℂ × ℂ} (ha₀ : a₀ ∈ p1cvΛ) (v₀ : EW 0) (y₀ : S2) :
    ContinuousAt (fun p : ((ℂ × ℂ) × EW 0) × S2 =>
      p1g56Mg δs h0s hmonos hu hDu τ c (fun _ => p.1.1) p.1.2 p.2) ((a₀, v₀), y₀) := by
  have hfst : Continuous fun p : ((ℂ × ℂ) × EW 0) × S2 => p.1.1 :=
    continuous_fst.comp continuous_fst
  have hΛ : ∀ᶠ p : ((ℂ × ℂ) × EW 0) × S2 in 𝓝 ((a₀, v₀), y₀), p.1.1 ∈ p1cvΛ :=
    hfst.continuousAt.eventually_mem (isOpen_p1cvΛ.mem_nhds ha₀)
  have hpr : ContinuousAt (fun p : ((ℂ × ℂ) × EW 0) × S2 =>
      ((p.1.1.1, p.1.1.2, p.2) : ℂ × ℂ × S2)) ((a₀, v₀), y₀) :=
    ((continuous_fst.comp hfst).prodMk ((continuous_snd.comp hfst).prodMk
      continuous_snd)).continuousAt
  have hth : ContinuousAt (fun p : ((ℂ × ℂ) × EW 0) × S2 =>
      p1csThif τ (p.1.1.1, p.1.1.2, p.2)) ((a₀, v₀), y₀) :=
    ContinuousAt.comp (g := p1csThif τ) (x := ((a₀, v₀), y₀))
      (contMDiffAt_p1csThif τ ha₀.1 ha₀.2 y₀).continuousAt hpr
  have hth' : ContinuousAt (fun p : ((ℂ × ℂ) × EW 0) × S2 =>
      p1csThi τ p.1.1.1 p.1.1.2 p.2) ((a₀, v₀), y₀) := by
    refine hth.congr ?_
    filter_upwards [hΛ] with p hp
    exact (p1csThi_eq_f τ hp.1 _ p.2).symm
  have hex : ContinuousAt (fun p : ((ℂ × ℂ) × EW 0) × S2 =>
      (ncM_localAddition.ex ⟨uC (p1csThi τ p.1.1.1 p.1.1.2 p.2),
        p1g20Sec (p1g14C hu As hDu δs h0s hmonos) p.1.2 (p1csThi τ p.1.1.1 p.1.1.2 p.2)⟩ : S2))
      ((a₀, v₀), y₀) :=
    ContinuousAt.comp (x := ((a₀, v₀), y₀))
      (g := fun q : EW 0 × S2 => (ncM_localAddition.ex
        ⟨uC q.2, p1g20Sec (p1g14C hu As hDu δs h0s hmonos) q.1 q.2⟩ : S2))
      (f := fun p : ((ℂ × ℂ) × EW 0) × S2 => (p.1.2, p1csThi τ p.1.1.1 p.1.1.2 p.2))
      (p1g30_continuous_ex₂ (C := p1g14C hu As hDu δs h0s hmonos)).continuousAt
      ((continuous_snd.comp continuous_fst : Continuous fun p : ((ℂ × ℂ) × EW 0) × S2 =>
        p.1.2).continuousAt.prodMk hth')
  have hT : ContinuousAt (fun p : ((ℂ × ℂ) × EW 0) × S2 =>
      p1g55Tg τ c uC p.1.1.1 p.1.1.2 (p1g20Sec (p1g14C hu As hDu δs h0s hmonos) p.1.2) p.2)
      ((a₀, v₀), y₀) :=
    ContinuousAt.comp (x := ((a₀, v₀), y₀)) (g := p1MobInv c)
      (contMDiff_p1MobInv_left c).continuous.continuousAt hex
  have hcen : ContinuousAt (fun p : ((ℂ × ℂ) × EW 0) × S2 => p1lCen ((p.2 : S2) : E3))
      ((a₀, v₀), y₀) :=
    ContinuousAt.comp (x := ((a₀, v₀), y₀)) (g := p1lCen)
      (f := fun p : ((ℂ × ℂ) × EW 0) × S2 => ((p.2 : S2) : E3)) (contDiffAt_p1lCen y₀).continuousAt
      (continuous_subtype_val.comp continuous_snd).continuousAt
  have hT' : ContinuousAt (fun p : ((ℂ × ℂ) × EW 0) × S2 => ((p1g55Tg τ c uC p.1.1.1 p.1.1.2
      (p1g20Sec (p1g14C hu As hDu δs h0s hmonos) p.1.2) p.2 : S2) : E3)) ((a₀, v₀), y₀) :=
    ContinuousAt.comp (x := ((a₀, v₀), y₀)) (g := fun y : S2 => (y : E3))
      continuous_subtype_val.continuousAt hT
  unfold p1g56Mg
  exact ContinuousAt.add continuousAt_const (ContinuousAt.inner hcen hT')

/-- **The margin is at least `2m` near `(a₀, v₀)`**, uniformly in `y`, if it is positive at the
constant parameters `a₀` and the point `v₀`. -/
theorem p1p18_margin {a₀ : ℂ × ℂ} (ha₀ : a₀ ∈ p1cvΛ) {v₀ : EW 0}
    (hpos : ∀ y, 0 < p1g56Mg δs h0s hmonos hu hDu τ c (fun _ => a₀) v₀ y) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ p : (ℂ × ℂ) × EW 0 in 𝓝 (a₀, v₀),
      ∀ y, 2 * m ≤ p1g56Mg δs h0s hmonos hu hDu τ c (fun _ => p.1) p.2 y := by
  have hc0 : Continuous fun y => p1g56Mg δs h0s hmonos hu hDu τ c (fun _ => a₀) v₀ y := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    exact (p1p18_continuousAt_mg δs h0s hmonos hu hDu τ c ha₀ v₀ y).comp
      (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨y₁, -, hy₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc0.continuousOn
  set m₀ := p1g56Mg δs h0s hmonos hu hDu τ c (fun _ => a₀) v₀ y₁
  have hm₀ : 0 < m₀ := hpos y₁
  have hev : ∀ᶠ p in 𝓝 (a₀, v₀), ∀ y ∈ (univ : Set S2),
      m₀ / 2 < p1g56Mg δs h0s hmonos hu hDu τ c (fun _ => p.1) p.2 y := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    have h := p1p18_continuousAt_mg δs h0s hmonos hu hDu τ c ha₀ v₀ y
    refine h.eventually (lt_mem_nhds ?_)
    have := hy₁ (mem_univ y)
    change m₀ ≤ _ at this
    linarith
  refine ⟨m₀ / 4, by positivity, ?_⟩
  filter_upwards [hev] with p hp y
  have := hp y (mem_univ y)
  linarith

end Margin

/-! ## 2. The vector at constant gluing parameters -/

section Vec

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (GB : GlueData (p1nsCst E3 As))
  {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC) (hDu : DiscsInChartsAt uC As)
  (gF gZ gW : P1nsCoef As 10)
  (U : ℂ × ℂ → ScOperator (blocks (reAtlasD uC As hDu) δs h0s hmonos)
    (blocks (p1nsCst E3 As) δs h0s hmonos))
  (Γ₁ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
    (blocks (p1ciA1 C) C.δ C.h0 C.hmono))
  (Γ₂ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
    (blocks (p1ciA2 C) C.δ C.h0 C.hmono))
  (Sw : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
    (blocks (p1nsCst E2 As) δs h0s hmonos))

set_option quotPrecheck false in
local notation "EW" => (p1g14C hu As hDu δs h0s hmonos).W

include hσ in
/-- **The vector of the inverse at constant gluing parameters is jointly continuous** in the
parameters `a = (a₁, a₂)` and the point `v` of the model, on the parameter sets of the four
families. -/
theorem p1p18_continuousAt_V {B₁ B₂ BS : Set ℂ} {Bu : Set (ℂ × ℂ)} (hBu : IsOpen Bu)
    (hU : ∀ n, IsScFam n (ℂ × ℂ) (blocks (reAtlasD uC As hDu) δs h0s hmonos)
      (blocks (p1nsCst E3 As) δs h0s hmonos) Bu U)
    (hB₁ : IsOpen B₁) (hΓ₁ : P1nfiNeckRep (p1csA1_isStdNeck C) C.δ C.h0 C.hmono As B₁ Γ₁)
    (hΓ₁f : ∀ n, IsScFam n ℂ (blocks (p1nsCst E2 As) δs h0s hmonos)
      (blocks (p1ciA1 C) C.δ C.h0 C.hmono) B₁ Γ₁)
    (hB₂ : IsOpen B₂) (hΓ₂ : P1ciNeckRep2 C As B₂ Γ₂)
    (hΓ₂f : ∀ n, IsScFam n ℂ (blocks (p1nsCst E2 As) δs h0s hmonos)
      (blocks (p1ciA2 C) C.δ C.h0 C.hmono) B₂ Γ₂)
    (hBS : IsOpen BS) (hSw : ∀ n, IsScFam n ℂ (blocks (p1nsCst E2 As) δs h0s hmonos)
      (blocks (p1nsCst E2 As) δs h0s hmonos) BS Sw)
    {a₀ : ℂ × ℂ} (ha₁B : a₀.1 ∈ B₁) (ha₂B : a₀.2 ∈ B₂) (haS : a₀.1 ∈ BS) (haU : a₀ ∈ Bu)
    (v₀ : EW 0) :
    ContinuousAt (fun p : (ℂ × ℂ) × EW 0 => p1g56V C hσ h1 hAs δs h0s hmonos GB hu hDu gF gZ gW
      U Γ₁ Γ₂ Sw (fun _ => p.1) p.2) (a₀, v₀) := by
  -- the input
  have hUc : ContinuousOn (famMap U) (famDom (blocks (reAtlasD uC As hDu) δs h0s hmonos) Bu) :=
    ((hU 0).isSck hBu).continuousOn_base
  have hUat : ContinuousAt (fun p : (ℂ × ℂ) × EW 0 => U p.1 0 p.2.1) (a₀, v₀) := by
    have h2 : ContinuousAt (fun p : (ℂ × ℂ) × EW 0 =>
        ((p.1, p.2.1) : ((ScBanach.const (ℂ × ℂ)).prod
          (blocks (reAtlasD uC As hDu) δs h0s hmonos)) 0)) (a₀, v₀) :=
      continuousAt_fst.prodMk ((continuous_subtype_val.comp continuous_snd :
        Continuous fun p : (ℂ × ℂ) × EW 0 => p.2.1)).continuousAt
    have h3 : (famDom (blocks (reAtlasD uC As hDu) δs h0s hmonos) Bu) ∈
        𝓝 (((a₀, v₀.1) : ((ScBanach.const (ℂ × ℂ)).prod
          (blocks (reAtlasD uC As hDu) δs h0s hmonos)) 0)) :=
      (hBu.preimage continuous_fst).mem_nhds haU
    exact ContinuousAt.comp (x := (a₀, v₀)) (g := famMap U)
      (f := fun p : (ℂ × ℂ) × EW 0 =>
        ((p.1, p.2.1) : ((ScBanach.const (ℂ × ℂ)).prod
          (blocks (reAtlasD uC As hDu) δs h0s hmonos)) 0))
      (hUc.continuousAt h3) h2
  have hX : ContinuousAt (fun p : (ℂ × ℂ) × EW 0 =>
      p1g43Xm δs h0s hmonos hu hDu U (fun _ => p.1) p.2) (a₀, v₀) := by
    have h1' : ContinuousAt (fun p : (ℂ × ℂ) × EW 0 =>
        (p1tsEnc ((p.1, 0) : (ℂ × ℂ) × (E2 × E2 × E2)) : Fin 10 → ℝ)) (a₀, v₀) :=
      (p1tsEnc.continuous.comp (continuous_fst.prodMk continuous_const)).continuousAt
    exact h1'.prodMk (hUat.prodMk continuousAt_const)
  -- the far part
  have hF : ContinuousAt (fun p : (ℂ × ℂ) × EW 0 =>
      p1ciFar C hσ h1 hAs δs h0s hmonos 0
        (p1nsF hAs GB δs h0s hmonos gF (p1g43Xm δs h0s hmonos hu hDu U (fun _ => p.1) p.2)))
      (a₀, v₀) := by
    have hc1 : Continuous (p1nsF hAs GB δs h0s hmonos gF) :=
      continuousOn_univ.1
        ((p1nsF_isScSmooth hAs GB δs h0s hmonos gF isOpen_univ) 0).continuousOn_base
    have hc2 : Continuous (p1ciFar C hσ h1 hAs δs h0s hmonos 0) :=
      continuousOn_univ.1 (ScOperator.isSc0 _).continuousOn_base
    exact (hc2.comp hc1).continuousAt.comp hX
  -- the inputs of the two necks
  have hSBZ : ContinuousAt (fun p : (ℂ × ℂ) × EW 0 =>
      p1nsSB GB δs h0s hmonos gZ 0 (p1g43Xm δs h0s hmonos hu hDu U (fun _ => p.1) p.2))
      (a₀, v₀) :=
    (continuousOn_univ.1 ((p1nsSB_isScSmooth GB δs h0s hmonos gZ isOpen_univ) 0).continuousOn_base
      ).continuousAt.comp hX
  have hSBW : ContinuousAt (fun p : (ℂ × ℂ) × EW 0 =>
      p1nsSB GB δs h0s hmonos gW 0 (p1g43Xm δs h0s hmonos hu hDu U (fun _ => p.1) p.2))
      (a₀, v₀) :=
    (continuousOn_univ.1 ((p1nsSB_isScSmooth GB δs h0s hmonos gW isOpen_univ) 0).continuousOn_base
      ).continuousAt.comp hX
  -- the first neck
  have hN1c : ContinuousOn (famMap (p1ciNk1 C As Γ₁))
      (famDom (blocks (p1nsCst E2 As) δs h0s hmonos) B₁) :=
    ((isScFam_p1ciNk1 C hσ As hB₁ hΓ₁ hΓ₁f 0).isSck hB₁).continuousOn_base
  have hN1 : ContinuousAt (fun p : (ℂ × ℂ) × EW 0 =>
      p1ciNk1 C As Γ₁ p.1.1 0
        (p1nsSB GB δs h0s hmonos gZ 0 (p1g43Xm δs h0s hmonos hu hDu U (fun _ => p.1) p.2)))
      (a₀, v₀) := by
    have h2 : ContinuousAt (fun p : (ℂ × ℂ) × EW 0 =>
        ((p.1.1, p1nsSB GB δs h0s hmonos gZ 0
          (p1g43Xm δs h0s hmonos hu hDu U (fun _ => p.1) p.2)) :
          ((ScBanach.const ℂ).prod (blocks (p1nsCst E2 As) δs h0s hmonos)) 0)) (a₀, v₀) :=
      (continuous_fst.comp continuous_fst).continuousAt.prodMk hSBZ
    have h3 : (famDom (blocks (p1nsCst E2 As) δs h0s hmonos) B₁) ∈
        𝓝 (((a₀.1, p1nsSB GB δs h0s hmonos gZ 0
          (p1g43Xm δs h0s hmonos hu hDu U (fun _ => a₀) v₀)) :
          ((ScBanach.const ℂ).prod (blocks (p1nsCst E2 As) δs h0s hmonos)) 0)) :=
      (hB₁.preimage continuous_fst).mem_nhds ha₁B
    exact ContinuousAt.comp (x := (a₀, v₀)) (g := famMap (p1ciNk1 C As Γ₁))
      (f := fun p : (ℂ × ℂ) × EW 0 =>
        ((p.1.1, p1nsSB GB δs h0s hmonos gZ 0
          (p1g43Xm δs h0s hmonos hu hDu U (fun _ => p.1) p.2)) :
          ((ScBanach.const ℂ).prod (blocks (p1nsCst E2 As) δs h0s hmonos)) 0))
      (hN1c.continuousAt h3) h2
  -- the second neck
  set N2 : ℂ × ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos) (ntEuSc C) :=
    fun q => (p1ciNk2 C As Γ₂ q.2).comp (Sw q.1) with hN2
  have hN2f : IsScFam 0 (ℂ × ℂ) (blocks (p1nsCst E2 As) δs h0s hmonos) (ntEuSc C)
      (BS ×ˢ B₂) N2 :=
    IsScFam.comp (hBS.prod hB₂)
      ((isScFam_p1ciNk2 C hσ As hB₂ hΓ₂ hΓ₂f 0).comp_clm (ContinuousLinearMap.snd ℝ ℂ ℂ)
        fun _ hq => hq.2)
      ((hSw 0).comp_clm (ContinuousLinearMap.fst ℝ ℂ ℂ) fun _ hq => hq.1)
  have hN2c : ContinuousOn (famMap N2) (famDom (blocks (p1nsCst E2 As) δs h0s hmonos)
      (BS ×ˢ B₂)) := (hN2f.isSck (hBS.prod hB₂)).continuousOn_base
  have hN2 : ContinuousAt (fun p : (ℂ × ℂ) × EW 0 =>
      N2 p.1 0
        (p1nsSB GB δs h0s hmonos gW 0 (p1g43Xm δs h0s hmonos hu hDu U (fun _ => p.1) p.2)))
      (a₀, v₀) := by
    have h2 : ContinuousAt (fun p : (ℂ × ℂ) × EW 0 =>
        ((p.1, p1nsSB GB δs h0s hmonos gW 0
          (p1g43Xm δs h0s hmonos hu hDu U (fun _ => p.1) p.2)) :
          ((ScBanach.const (ℂ × ℂ)).prod (blocks (p1nsCst E2 As) δs h0s hmonos)) 0)) (a₀, v₀) :=
      continuousAt_fst.prodMk hSBW
    have h3 : (famDom (blocks (p1nsCst E2 As) δs h0s hmonos) (BS ×ˢ B₂)) ∈
        𝓝 (((a₀, p1nsSB GB δs h0s hmonos gW 0
          (p1g43Xm δs h0s hmonos hu hDu U (fun _ => a₀) v₀)) :
          ((ScBanach.const (ℂ × ℂ)).prod (blocks (p1nsCst E2 As) δs h0s hmonos)) 0)) :=
      ((hBS.prod hB₂).preimage continuous_fst).mem_nhds ⟨haS, ha₂B⟩
    exact ContinuousAt.comp (x := (a₀, v₀)) (g := famMap N2)
      (f := fun p : (ℂ × ℂ) × EW 0 =>
        ((p.1, p1nsSB GB δs h0s hmonos gW 0
          (p1g43Xm δs h0s hmonos hu hDu U (fun _ => p.1) p.2)) :
          ((ScBanach.const (ℂ × ℂ)).prod (blocks (p1nsCst E2 As) δs h0s hmonos)) 0))
      (hN2c.continuousAt h3) h2
  exact (hF.add hN1).add hN2

end Vec

/-! ## 3. Inverse gluing at a limit -/

section Core

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc) (τ : Equiv.Perm (Fin 3)) (κ : p1Conf3)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)
  {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC) (hDu : DiscsInChartsAt uC As)

set_option quotPrecheck false in
local notation "CC" => p1g14C hu As hDu δs h0s hmonos
set_option quotPrecheck false in
local notation "DC" => parDom (ℂ × ℂ) (ntEuSc C)

include hL in
/-- **The target map of a represented glued point is its glued map of type `11`**: if
`T_x = ex(u, ξ_v)` with `x.1 ∈ t4kΛ²`, then `T'_v(y) = u_x(S_{a₁}⁻¹ y)`. -/
lemma p1p18_tg {x : DC 0} (ha : x.1 ∈ t4kΛ ×ˢ t4kΛ) {v : (CC).W 0}
    (hT : ∀ y, p1g49Tx C τ κ x y = ncM_localAddition.ex ⟨uC y, p1g20Sec CC v y⟩) (y : S2) :
    p1g55Tg τ κ uC x.1.1 x.1.2 (p1g20Sec CC v) y =
      p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C x.2)) stdCutoff x.1.1 x.1.2
        ((p1tsS x.1.1).symm y) := by
  rw [p1g55Tg]
  refine (congrArg (p1MobInv κ) (hT (p1csThi τ x.1.1 x.1.2 y)).symm).trans ?_
  rw [p1g51_Tx_eq C τ κ hL ha, p1g53_Th_thi]
  change p1MobInv κ (p1Mob κ _) = _
  rw [p1MobInv_p1Mob]

include hσ h1 hL hAs in
/-- **Inverse gluing at a limit in the model at a smooth centre, for a corner chart.**  Let
`x_n` be points of `O_C` with `‖η_n‖ ≤ r'' < r` and gluing parameters `(a₁, a₂)_n → a₀` with
`a₀₁, a₀₂ ≠ 0` and `‖a₀‖` below `ntSpA1` and `ρ_C`, whose glued maps `T_{x_n}` are represented
by points `v_n → v₀` of the model at a smooth centre `u` (`T_{x_n} = ex(u, ξ_{v_n})`).  Then
`ex(u, ξ_{v₀})` is the glued map of a point `x ∈ O_C` with gluing parameters `a₀`.

The vector of the inverse (`p1g56V`, `GWMemoir.P1GlGl56`) is taken at constant gluing
parameters: at `(a_n, v_n)` it is `η_n` (`p1g56_pt`, `p1ci_proj`, `p1ci_inj11`), it is
continuous in `(a, v)` (`p1p18_continuousAt_V`), and at `(a₀, v₀)` it glues to `ex(u, ξ_{v₀})`;
the margin at `(a₀, v₀)` is positive as the limit of the margins of the glued maps
(`p1prop11_margin_lb`), and the two marked-point conditions at `(a₀, v₀)` are limits of those
along the sequence (`p1g53_Tx_Ys`). -/
theorem p1p18_inv_lim {r : ℝ} {xs : ℕ → DC 0}
    (hxs : ∀ n, xs n ∈ p1cuO C isCutoff_stdCutoff r)
    {vs : ℕ → (CC).W 0} {v₀ : (CC).W 0} (hv : Tendsto vs atTop (𝓝 v₀))
    {a₀ : ℂ × ℂ} (ha : Tendsto (fun n => (xs n).1) atTop (𝓝 a₀))
    (ha₀ : a₀.1 ≠ 0 ∧ a₀.2 ≠ 0) (haS : ‖a₀‖ < ntSpA1 C) (haρ : ‖a₀‖ < p1cuRho C)
    {r'' : ℝ} (hr'' : r'' < r) (hxr : ∀ n, ‖(xs n).2‖ ≤ r'')
    (hT : ∀ᶠ n in atTop, ∀ y, p1g49Tx C τ κ (xs n) y =
      ncM_localAddition.ex ⟨uC y, p1g20Sec CC (vs n) y⟩) :
    ∃ x ∈ p1cuO C isCutoff_stdCutoff r, x.1 = a₀ ∧
      ∀ y, p1g49Tx C τ κ x y = ncM_localAddition.ex ⟨uC y, p1g20Sec CC v₀ y⟩ := by
  have hβ : IsCutoff stdCutoff := isCutoff_stdCutoff
  obtain ⟨e, he⟩ := id hσ
  have hρh : p1cuRho C ≤ 1 / 2 := min_le_left _ _
  have hΛ₁ : a₀.1 ∈ t4kΛ := ⟨ha₀.1, (norm_fst_le a₀).trans_lt (haρ.trans_le hρh)⟩
  have hΛ₂ : a₀.2 ∈ t4kΛ := ⟨ha₀.2, (norm_snd_le a₀).trans_lt (haρ.trans_le hρh)⟩
  have ha₀Λ : a₀ ∈ p1cvΛ := ⟨hΛ₁, hΛ₂⟩
  set as : ℕ → ℂ × ℂ := fun n => (xs n).1 with has
  have hΛn : ∀ᶠ n in atTop, as n ∈ p1cvΛ := ha.eventually (isOpen_p1cvΛ.mem_nhds ha₀Λ)
  have hmem : ∀ n, _ := fun n => (p1cuO_mem_iff C hβ).1 (hxs n)
  -- the target maps of the sequence are its glued maps
  have hTG : ∀ᶠ n in atTop, ∀ y, p1g55Tg τ κ uC (as n).1 (as n).2 (p1g20Sec CC (vs n)) y =
      p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C (xs n).2)) stdCutoff (as n).1 (as n).2
        ((p1tsS (as n).1).symm y) := by
    filter_upwards [hT, hΛn] with n hn hnΛ y
    exact p1p18_tg C hL τ κ δs h0s hmonos hu hDu hnΛ hn y
  -- the margin at the limit
  have hpn : Tendsto (fun n => (as n, vs n)) atTop (𝓝 (a₀, v₀)) := ha.prodMk_nhds hv
  obtain ⟨Kg, hKg, hKgb⟩ := p1prop11_ghost C
  have hpos : ∀ y, 0 < p1g56Mg δs h0s hmonos hu hDu τ κ (fun _ => a₀) v₀ y := by
    intro y
    obtain ⟨Ky, hKy, hKyb⟩ := p1prop11_corner_pt C (NTSph.comp chain3.k 0 y)
    obtain ⟨m, hm, hmb⟩ := p1prop11_margin_lb hβ y (Ky * r'') (Kg * r'')
    have hlim : Tendsto ((fun p : ((ℂ × ℂ) × (CC).W 0) × S2 =>
        p1g56Mg δs h0s hmonos hu hDu τ κ (fun _ => p.1.1) p.1.2 p.2) ∘
          fun n => ((as n, vs n), y))
        atTop (𝓝 (p1g56Mg δs h0s hmonos hu hDu τ κ (fun _ => a₀) v₀ y)) :=
      (p1p18_continuousAt_mg δs h0s hmonos hu hDu τ κ ha₀Λ v₀ y).tendsto.comp
        (hpn.prodMk_nhds tendsto_const_nhds)
    have hge : ∀ᶠ n in atTop, m ≤ ((fun p : ((ℂ × ℂ) × (CC).W 0) × S2 =>
        p1g56Mg δs h0s hmonos hu hDu τ κ (fun _ => p.1.1) p.1.2 p.2) ∘
          fun n => ((as n, vs n), y)) n := by
      filter_upwards [hTG, hΛn] with n hn hnΛ
      simp only [Function.comp_apply]
      unfold p1g56Mg
      rw [hn y, hL]
      exact hmb _ ((hKyb _).trans (mul_le_mul_of_nonneg_left (hxr n) hKy))
        (fun w hw0 z => (hKgb _ w hw0 z).trans (mul_le_mul_of_nonneg_left (hxr n) hKg))
        _ _ hnΛ.1 hnΛ.2
    exact hm.trans_le (ge_of_tendsto hlim hge)
  obtain ⟨m, hm, hmev⟩ := p1p18_margin δs h0s hmonos hu hDu τ κ ha₀Λ hpos
  -- the families and the glue data
  have ha₁n : ‖a₀.1‖ < glSmall (2 * ntSpSig C + 6) := lt_of_le_of_lt (norm_fst_le a₀) haS
  have ha₂n : ‖a₀.2‖ < glSmall (2 * ntSpSig C + 6) := lt_of_le_of_lt (norm_snd_le a₀) haS
  obtain ⟨B₁, hB₁o, ha₁B, hB₁p, Γ₁, hΓ₁f, hΓ₁r⟩ := p1cg_exists_neckFam1 (p1csA1_isStdNeck C)
    (p1ciA1_s0 h1) (p1csA1_glueCharts C) C.δ C.h0 C.hmono C.hδ0 (Bs := p1nsCst E2 As) δs h0s
    hmonos (ntSpSig_one C) (p1cfb_far1 C) (p1cfb_far_le C) (contMDiff_p1nsCut _ _) p1nfi_th0
    p1nfi_th1 hΛ₁ ha₁n
  have hΓ₁ : P1nfiNeckRep (p1csA1_isStdNeck C) C.δ C.h0 C.hmono As B₁ Γ₁ := hΓ₁r
  have h1₂ : ∀ j, (p1csA2 C).s0 j = 1 := fun j => by
    fin_cases j
    · exact h1 _
    · exact h1 _
  obtain ⟨B₂, hB₂o, ha₂B, hB₂p, Γ₂, hΓ₂f, hΓ₂r⟩ := p1cg_exists_neckFam2 (p1csA2_isStdNeck C)
    h1₂ (p1csA2_glueCharts C) C.δ C.h0 C.hmono C.hδ0 (Bs := p1nsCst E2 As) δs h0s hmonos
    (ntSpSig_one C) (p1cfb_far2 C) (p1cfb_far_le C) hΛ₂ ha₂n
  have hΓ₂ : P1ciNeckRep2 C As B₂ Γ₂ := hΓ₂r
  obtain ⟨BS, hBSo, ha₁S, -, Sw, hSwf, hSwr⟩ :=
    p1cs_exists_sFam (p1nsCst E2 As) δs h0s hmonos hΛ₁
  have hSr : P1cfiSRep δs h0s hmonos Sw BS := hSwr
  obtain ⟨Bu, hBuo, ha₀Bu, -, U, hUf, hUr⟩ :=
    p1g55_exists_xiFam hu As hDu δs h0s hmonos τ hΛ₁ hΛ₂
  have hUr' : P1g56XiRep δs h0s hmonos hDu τ U Bu := hUr
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  -- the bump
  set u₀ : (ℂ × ℂ) × (E2 × E2 × E2) := (a₀, 0) with hu₀
  have hu₀L : u₀ ∈ p1g55LamU := ha₀Λ
  obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.1 isOpen_p1g55LamU u₀ hu₀L
  let φb : ContDiffBump u₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hρb : ContDiff ℝ ∞ (φb : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) := φb.contDiff
  have hρs : tsupport (φb : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) ⊆ p1g55LamU := by
    rw [φb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hεL
  have hρ1 : ∀ a : ℂ × ℂ, dist a a₀ < ε / 4 →
      (φb : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) (a, 0) = 1 := by
    intro a ha'
    refine φb.one_of_mem_closedBall (Metric.mem_closedBall.2 ?_)
    change dist ((a, 0) : (ℂ × ℂ) × (E2 × E2 × E2)) (a₀, 0) ≤ ε / 4
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact ha'.le
  -- the open set of parameters
  set P : Set (ℂ × ℂ) := (((B₁ ∩ BS) ×ˢ B₂ ∩ Bu) ∩ Metric.ball 0 (p1cuRho C)) ∩
    (p1cvΛ ∩ Metric.ball a₀ (ε / 4)) with hP
  have hPo : IsOpen P :=
    ((((hB₁o.inter hBSo).prod hB₂o).inter hBuo).inter Metric.isOpen_ball).inter
      (isOpen_p1cvΛ.inter Metric.isOpen_ball)
  have ha₀P : a₀ ∈ P :=
    ⟨⟨⟨⟨⟨ha₁B, ha₁S⟩, ha₂B⟩, ha₀Bu⟩, mem_ball_zero_iff.2 haρ⟩, ha₀Λ,
      Metric.mem_ball_self (by positivity)⟩
  set gF := p1g55Coef τ κ hu As hρb hρs hm (p1g55Fv τ κ uC) fun _ => p1g55Fv_smooth hu
  set gZ := p1g55Coef τ κ hu As hρb hρs hm (p1g55Zv τ κ uC) fun _ => p1g55Zv_smooth hu
  set gW := p1g55Coef τ κ hu As hρb hρs hm (p1g55Wv τ κ uC) fun _ => p1g55Wv_smooth hu
  set G : (ℂ × ℂ) × (CC).W 0 → (ntEuSc C) 0 := fun p =>
    p1g56V C hσ h1 hAs δs h0s hmonos GB hu hDu gF gZ gW U Γ₁ Γ₂ Sw (fun _ => p.1) p.2 with hGd
  -- the facts at a point satisfying the hypotheses
  have hpt : ∀ a ∈ P, ∀ v : (CC).W 0,
      (∀ y, 2 * m ≤ p1g56Mg δs h0s hmonos hu hDu τ κ (fun _ => a) v y) →
      ncM_localAddition.ex ⟨uC (p1csThi τ a.1 a.2 (pt 0)),
        p1g20Sec CC v (p1csThi τ a.1 a.2 (pt 0))⟩ = p1Mob κ (pt 0) →
      ncM_localAddition.ex ⟨uC (p1csThi τ a.1 a.2 (pt 1)),
        p1g20Sec CC v (p1csThi τ a.1 a.2 (pt 1))⟩ = p1Mob κ (pt 1) →
      ntProj C hβ (p1ccrPar a) (G (a, v)) = G (a, v) ∧
      ∀ y, p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C (G (a, v)))) stdCutoff a.1 a.2 y =
        p1g55Tg τ κ uC a.1 a.2 (p1g20Sec CC v) (p1tsS a.1 y) := by
    intro a haP v hmar hT0 hT1
    obtain ⟨v₁, v₂, hcoe, hK₁, hK₂, hgl⟩ :=
      p1g56_pt C hσ h1 hAs δs h0s hmonos GB hu hDu τ κ hρb hρs hm U Γ₁ Γ₂ Sw hΓ₁ hΓ₂ hSr hUr'
        (α := fun _ => a) (v := v) (a₁ := a.1) (a₂ := a.2) rfl haP.2.1 haP.1.1.1.1.1
        haP.1.1.1.2 haP.1.1.1.1.2 haP.1.1.2 (hρ1 a haP.2.2) hmar hT0 hT1
    refine ⟨p1ci_proj haP.2.1.1 haP.2.1.2 ?_ _ hcoe hK₁ hK₂, fun y => ?_⟩
    · rw [LinearIsometryEquiv.norm_map, Prod.norm_def]
      exact max_lt (hB₁p _ haP.1.1.1.1.1).2 (hB₂p _ haP.1.1.1.2).2
    · rw [hL]; exact hgl y
  -- the two marked-point conditions along the sequence
  have hT01 : ∀ᶠ n in atTop, ∀ l : Fin 2,
      ncM_localAddition.ex ⟨uC (p1csThi τ (as n).1 (as n).2 (pt l.castSucc)),
        p1g20Sec CC (vs n) (p1csThi τ (as n).1 (as n).2 (pt l.castSucc))⟩ =
        p1Mob κ (pt l.castSucc) := by
    filter_upwards [hT, hΛn] with n hn hnΛ l
    exact (hn _).symm.trans (p1g53_Tx_Ys C τ κ hL he hnΛ l)
  -- along the sequence the vector is `η_n`
  have hseq : ∀ᶠ n in atTop, G (as n, vs n) = (xs n).2 := by
    filter_upwards [ha.eventually (hPo.mem_nhds ha₀P), hpn.eventually hmev, hT01, hTG]
      with n hnP hnm hn01 hnTG
    obtain ⟨hπ, hgl⟩ := hpt (as n) hnP (vs n) hnm (hn01 0) (hn01 1)
    refine p1ci_inj11 C h1 hL hβ κ (hmem n).1 hπ (hmem n).2.1 hnP.2.1.1.1 hnP.2.1.2.1
      (funext fun y => ?_)
    unfold p1CMapE11 p1CMap11
    rw [hgl y]
    have e2 := hnTG (p1tsS (as n).1 y)
    rw [Diffeomorph.symm_apply_apply] at e2
    exact congrArg (p1Mob κ) e2
  -- the limit of the vectors
  have hGc : ContinuousAt G (a₀, v₀) :=
    p1p18_continuousAt_V C hσ h1 hAs δs h0s hmonos GB hu hDu gF gZ gW U Γ₁ Γ₂ Sw hBuo
      (fun n => (hUf n).mono subset_rfl) hB₁o hΓ₁ hΓ₁f hB₂o hΓ₂ hΓ₂f hBSo hSwf ha₁B ha₂B ha₁S
      ha₀Bu v₀
  have hGt : Tendsto (fun n => (xs n).2) atTop (𝓝 (G (a₀, v₀))) :=
    (hGc.tendsto.comp hpn).congr' (hseq.mono fun n hn => hn)
  have hGle : ‖G (a₀, v₀)‖ ≤ r'' :=
    le_of_tendsto (continuous_norm.tendsto _ |>.comp hGt) (Eventually.of_forall hxr)
  -- the marked-point conditions at the limit
  have hT01₀ : ∀ l : Fin 2,
      ncM_localAddition.ex ⟨uC (p1csThi τ a₀.1 a₀.2 (pt l.castSucc)),
        p1g20Sec CC v₀ (p1csThi τ a₀.1 a₀.2 (pt l.castSucc))⟩ = p1Mob κ (pt l.castSucc) := by
    intro l
    have hc : ContinuousAt (fun p : (ℂ × ℂ) × (CC).W 0 =>
        (ncM_localAddition.ex ⟨uC (p1csThi τ p.1.1 p.1.2 (pt l.castSucc)),
          p1g20Sec CC p.2 (p1csThi τ p.1.1 p.1.2 (pt l.castSucc))⟩ : S2)) (a₀, v₀) :=
      ContinuousAt.comp (x := (a₀, v₀))
        (g := fun q : (CC).W 0 × S2 => (ncM_localAddition.ex ⟨uC q.2, p1g20Sec CC q.1 q.2⟩ : S2))
        (f := fun p : (ℂ × ℂ) × (CC).W 0 => (p.2, p1csThi τ p.1.1 p.1.2 (pt l.castSucc)))
        (p1g30_continuous_ex₂ (C := CC)).continuousAt
        (continuousAt_snd.prodMk (p1g57_continuousAt_thi τ (α := Prod.fst) continuousAt_fst
          (continuousAt_fst.eventually_mem (isOpen_p1cvΛ.mem_nhds ha₀Λ)) _))
    refine tendsto_nhds_unique (hc.tendsto.comp hpn) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hT01] with n hn
    exact (hn l).symm
  obtain ⟨hπ₀, hgl₀⟩ := hpt a₀ ha₀P v₀ hmev.self_of_nhds (hT01₀ 0) (hT01₀ 1)
  -- the point of `O_C`
  have hx : ((a₀, G (a₀, v₀)) : DC 0) ∈ p1cuO C hβ r :=
    (p1cuO_mem_iff C hβ).2 ⟨haS, hπ₀, hGle.trans_lt hr'', haρ⟩
  refine ⟨(a₀, G (a₀, v₀)), hx, rfl, fun y => ?_⟩
  rw [p1g51_Tx_eq C τ κ hL ha₀Λ y]
  change p1Mob κ (p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C (G (a₀, v₀)))) stdCutoff
    a₀.1 a₀.2 (p1csTh τ a₀.2 y)) = _
  rw [hgl₀]
  have e := p1g55Tg_Th τ κ uC a₀.1 a₀.2 (p1g20Sec CC v₀) y
  change p1Mob κ (p1g55Tg τ κ uC a₀.1 a₀.2 (p1g20Sec CC v₀) (p1csThm τ a₀.1 a₀.2 y)) = _
  rw [e, p1Mob_p1MobInv]

end Core

/-! ## 4. The corner charts of the family -/

section Fam

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **The reading of a represented object of `C_{s,j}` over `a₁, a₂ ≠ 0`**: the map of the
model is the glued map, `ex(u, η) = T_q`. -/
theorem p1p18_C_read {C : P1ggCentre} (s : Fin 3) (j : Fin nC) (q : (p1g2Psi D (.C s j)).O)
    (ha : q.down.1.1.1 ≠ 0 ∧ q.down.1.1.2 ≠ 0) {R : ℝ} {z : p1ggcO C.W R}
    (hz : p1ggcRep C R ((p1g2Psi D (.C s j)).obj q).1 z) {η : Section E2 sphere3}
    (hc : IsContSection C.u η) (hr : IsRep η (C.blk z)) (y : S2) :
    ncM_localAddition.ex ⟨C.u y, η y⟩ = p1g51Tx D s j q y := by
  have hne := p1cst_obj_ne (D.hRC s j) isCutoff_stdCutoff (p1cdTau s) (p1cuPt q.down) ha.1 ha.2
  rw [p1p12_rep_sph hne.1 hne.2 (p1csW (p1cdTau s) q.down.1.1.2) (fun i => ?_) hz hc hr y]
  · exact (p1g51_Tx_eq D.CC (p1cdTau s) (D.κC s j) D.hL (p1g51_mem D s j q ha) y).symm
  · rw [← p1cstW_eq_csW (p1cdTau s) ha.1 (p1co_half₁ (p1cuPt q.down)) ha.2
      (p1co_half₂ (p1cuPt q.down))]
    exact p1Pt_p1cstWc (p1cdTau s) _ _ i

/-- **Inverse gluing at limits at the nodal points of `C_{s,j}`**: `P1p15InvLim` for every
corner chart whose constraints sit at `σ = (A e₀, A e₁)`, with `ε` half the distance of `‖π o‖`
to `min(ntSpA1, ρ_C)` and `r` halfway between `‖η(o)‖` and the radius of the chart.  The limit
`z₀` in the model at an arbitrary smooth centre `C'` is moved to a centre `u` built at the map
of `z₀` (`p1g6_exists_smooth_hemi`, `p1g26_exists_atlas`) by the change of centre `p1g10F`;
there `p1p18_inv_lim` gives a point `x` of the chart with glued map the map of `z₀`, which is
then represented at `z₀` (`p1g51_rep_C`). -/
theorem p1p18_invLim_C (hσ : ∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) (s : Fin 3)
    (j : Fin nC) :
    P1p15InvLim (p1g2Psi D (.C s j)) (p1p15PC D s j) (p1p15NuC D s j) p1p15ZC := by
  intro o _
  have hβ : IsCutoff stdCutoff := isCutoff_stdCutoff
  have hmo := (p1cuO_mem_iff D.CC hβ).1 o.down.2
  set M := min (ntSpA1 D.CC) (p1cuRho D.CC) with hM
  have hoM : ‖o.down.1.1‖ < M := lt_min hmo.1 hmo.2.2.2
  refine ⟨(M - ‖o.down.1.1‖) / 2, by linarith, (‖o.down.1.2‖ + D.rC s j) / 2, by
    change ‖o.down.1.2‖ < _; linarith [hmo.2.2.1], fun a ha haZ => ?_⟩
  have hrC : (‖o.down.1.2‖ + D.rC s j) / 2 < D.rC s j := by linarith [hmo.2.2.1]
  have ha₀ : a.1 ≠ 0 ∧ a.2 ≠ 0 := not_or.1 haZ
  have haM : ‖a‖ < M := by
    have h := norm_le_of_mem_closedBall ha
    change ‖a‖ ≤ ‖o.down.1.1‖ + _ at h
    linarith
  intro C' R' ps z z₀ α₀ hν hrep hz hπ hα₀
  -- the map of `z₀` and a centre at it
  set ξ₀ := p1g20Sec C' z₀.down.1 with hξ₀
  obtain ⟨hc₀, hr₀⟩ := p1g20Sec_spec C' z₀.down.1
  have hw₀ : Continuous fun y => (ncM_localAddition.ex ⟨C'.u y, ξ₀ y⟩ : S2) :=
    p1g10_continuous_ex C'.hu.continuous hc₀
  obtain ⟨u, hu, hh⟩ := p1g6_exists_smooth_hemi hw₀
  obtain ⟨As, hAs, hDu, -⟩ := p1g26_exists_atlas hu.continuous
  set CC := p1g14C hu As hDu D.CC.δ D.CC.h0 D.CC.hmono with hCC
  obtain ⟨m₀, hm₀, h2m₀⟩ := p1g10_exists_margin C'.hu.continuous hu.continuous hc₀ hh
  set F := p1g10F C' CC hm₀ with hF
  have hFc : Continuous F := p1g10_continuous_F hm₀
  -- the points of the model at `u`
  have hzt : Tendsto (fun n => (z n).down.1) atTop (𝓝 z₀.down.1) :=
    (p1g10_continuous_down.tendsto _).comp hz
  have hball : ∀ᶠ n in atTop, p1g10KC C' * ‖(z n).down.1 - z₀.down.1‖ ≤ m₀ := by
    have h0 : Tendsto (fun n => p1g10KC C' * ‖(z n).down.1 - z₀.down.1‖) atTop
        (𝓝 (p1g10KC C' * ‖z₀.down.1 - z₀.down.1‖)) :=
      tendsto_const_nhds.mul ((hzt.sub tendsto_const_nhds).norm)
    rw [sub_self, norm_zero, mul_zero] at h0
    exact h0.eventually (ge_mem_nhds hm₀)
  have hsec : ∀ x : C'.W 0, p1g10KC C' * ‖x - z₀.down.1‖ ≤ m₀ →
      ∀ y, ncM_localAddition.ex ⟨u y, p1g20Sec CC (F x) y⟩ =
        ncM_localAddition.ex ⟨C'.u y, p1g20Sec C' x y⟩ := by
    intro x hx y
    obtain ⟨hcx, hrx⟩ := p1g20Sec_spec C' x
    have hin := p1g10_margin_ball C' CC hc₀ hr₀ h2m₀ hcx hrx hx
    obtain ⟨hc', hr'⟩ := p1g10F_isRep C' CC hm₀ hcx hrx hin
    rw [p1g20Sec_eq hc' hr']
    exact p1p16_ex_chg hm₀ hin y
  have hT : ∀ᶠ n in atTop, ∀ y, p1g49Tx D.CC (p1cdTau s) (D.κC s j) (ps n).down.1 y =
      ncM_localAddition.ex ⟨u y, p1g20Sec CC (F (z n).down.1) y⟩ := by
    filter_upwards [hball, hrep] with n hn hnr y
    have ha0 := p1g48_ne_of_rep D s j (ps n) hnr
    obtain ⟨hcn, hrn⟩ := p1g20Sec_spec C' (z n).down.1
    rw [hsec _ hn y]
    exact (p1p18_C_read D s j (ps n) ha0 hnr hcn hrn y).symm
  obtain ⟨x, hxO, hxa, hxT⟩ := p1p18_inv_lim D.CC hσ D.hC1 D.hL (p1cdTau s) (D.κC s j) hAs
    D.CC.δ D.CC.h0 D.CC.hmono hu hDu (xs := fun n => (ps n).down.1) (fun n => (ps n).down.2)
    ((hFc.tendsto _).comp hzt) hπ ha₀ (haM.trans_le (min_le_left _ _))
    (haM.trans_le (min_le_right _ _)) hrC hν hT
  -- the point represents `α₀`
  set q : (p1g2Psi D (.C s j)).O := ULift.up ⟨x, hxO⟩ with hq
  have hT₀ : ∀ y, p1g51Tx D s j q y = ncM_localAddition.ex ⟨C'.u y, ξ₀ y⟩ := fun y =>
    (hxT y).trans (hsec _ (by rw [sub_self, norm_zero, mul_zero]; exact hm₀.le) y)
  have hhx : ∀ y, p1g51Tx D s j q y ∈ ncM_hemi (C'.u y) := fun y => by
    rw [hT₀ y]; exact p1g10_ex_mem_hemi _ _
  have heta : p1g6Eta C'.u (p1g51Tx D s j q) = ξ₀ :=
    funext fun y => by
      change ncM_exInv (C'.u y) _ = _
      rw [hT₀ y]
      exact ncM_exInv_ex _ _
  have hq0 : q.down.1.1.1 ≠ 0 ∧ q.down.1.1.2 ≠ 0 := by
    change x.1.1 ≠ 0 ∧ x.1.2 ≠ 0
    rw [hxa]; exact ha₀
  have hrx : p1ggcRep C' R' ((p1g2Psi D (.C s j)).obj q).1 z₀ :=
    p1g51_rep_C D s j q hq0 hhx (by rw [heta]; exact hc₀) (by rw [heta]; exact hr₀)
  exact ⟨q, p1ggc_rep_iso R' _ _ _ hrx hα₀⟩

end Fam

end GWMemoir
