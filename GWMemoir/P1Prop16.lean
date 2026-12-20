import GWMemoir.P1Prop15
import GWMemoir.P1GlGl34
import GWMemoir.P1Prop8

/-!
# Theorem 3.22 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: inverse gluing at limits for the ghost-bubble charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (properness of
the chart family at nodal points), for the family `P1GData2`: the field `N` of `P1p15InvLimFam`
(`GWMemoir.P1Prop15`), i.e. `P1p15InvLim` for every ghost-bubble chart `N_{s,j}`.

Let `x_n = (a_n, η_n)` be points of `N_{s,j}` with `‖η_n‖ ≤ r < r_{s,j}`, `a_n → a₀ ≠ 0`, whose
objects are represented at points `z_n → z₀` of the model at a smooth centre `C'`.  The map
`w₀ = ex(u_{C'}, ξ_{z₀})` of `z₀` is moved to a centre `u` built at `w₀` (`p1g6_exists_smooth_hemi`,
`p1g26_exists_atlas`, `p1g14C`) by the change of centre `p1g10F`.  There the inverse of the
gluing of `GWMemoir.P1GlGl31`–`GWMemoir.P1GlGl33` is taken at the constant gluing parameter `a`
(no implicit function theorem is needed at the limit):

* `p1g32_pt` at `(a_n, v_n)` and `p1nfi_eu_eq` give `v(a_n, v_n) = η_n`;
* `v(a, v)` is jointly continuous (`p1p16_continuousAt_V`), so `η_n → v(a₀, v₀)` and
  `‖v(a₀, v₀)‖ ≤ r`;
* the margin at `(a₀, v₀)` is positive: it is the limit of the margins of the glued maps, which
  are bounded below uniformly (`p1prop8_margin_lb`); `p1p16_continuousAt_mg`, `p1p16_margin`;
* at `(a₀, v₀)` the vector glues to `ex(u, ξ_{v₀}) = w₀` (`p1g32_pt`, `p1ne_gl_vec`).

## Main results

* `p1p16_continuousAt_mg`, `p1p16_margin`: the margin at a constant gluing parameter, jointly
  continuous in `(a, v, y)`, and bounded below near a point where it is positive;
* `p1p16_continuousAt_V`: the vector of the inverse at a constant gluing parameter is jointly
  continuous in `(a, v)`;
* **`p1p16_inv_lim`**: inverse gluing at a limit in the model at a smooth centre, for `N_s`;
* `p1p16_N_read`: a represented object of `N_{s,j}` over `a ≠ 0` reads as its glued map;
* **`p1p16_invLim_N`**: `P1p15InvLim` for every ghost-bubble chart `N_{s,j}` of `P1GData2`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Margin

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC)
  (hDu : DiscsInChartsAt uC As) (s : Fin 3) (c : p1Conf3)

set_option quotPrecheck false in
local notation "CC" => p1g14C hu As hDu δs h0s hmonos

/-- **The margin at a constant gluing parameter is jointly continuous** in the parameter `a`,
the point `v` of the model and `y`, at `a₀ ∈ Λ`. -/
theorem p1p16_continuousAt_mg {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ)
    (v₀ : (p1g14C hu As hDu δs h0s hmonos).W 0) (y₀ : S2) :
    ContinuousAt (fun p : (ℂ × (p1g14C hu As hDu δs h0s hmonos).W 0) × S2 =>
      p1g32Mg δs h0s hmonos hu hDu s c (fun _ => p.1.1) p.1.2 p.2) ((a₀, v₀), y₀) := by
  have hpr : ContinuousAt (fun p : (ℂ × (CC).W 0) × S2 => ((p.1.1, p.2) : ℂ × S2))
      ((a₀, v₀), y₀) :=
    (continuousAt_fst.comp continuousAt_fst).prodMk continuousAt_snd
  have hth : ContinuousAt (fun p : (ℂ × (CC).W 0) × S2 => p1nseThif s (p.1.1, p.2))
      ((a₀, v₀), y₀) :=
    ContinuousAt.comp (g := p1nseThif s) (x := ((a₀, v₀), y₀))
      (contMDiffAt_p1nseThif s ha₀ y₀).continuousAt hpr
  have hΛ : ∀ᶠ p : (ℂ × (CC).W 0) × S2 in 𝓝 ((a₀, v₀), y₀), p.1.1 ∈ t4kΛ :=
    (continuousAt_fst.comp continuousAt_fst).eventually (isOpen_t4kΛ.mem_nhds ha₀)
  have hth' : ContinuousAt (fun p : (ℂ × (CC).W 0) × S2 => p1nseThi s p.1.1 p.2)
      ((a₀, v₀), y₀) := by
    refine hth.congr ?_
    filter_upwards [hΛ] with p hp
    exact (p1nseThi_eq_f s hp p.2).symm
  have hex : ContinuousAt (fun p : (ℂ × (CC).W 0) × S2 =>
      (ncM_localAddition.ex ⟨uC (p1nseThi s p.1.1 p.2),
        p1g20Sec CC p.1.2 (p1nseThi s p.1.1 p.2)⟩ : S2)) ((a₀, v₀), y₀) :=
    ContinuousAt.comp (x := ((a₀, v₀), y₀))
      (g := fun q : (CC).W 0 × S2 => (ncM_localAddition.ex ⟨uC q.2, p1g20Sec CC q.1 q.2⟩ : S2))
      (f := fun p : (ℂ × (CC).W 0) × S2 => (p.1.2, p1nseThi s p.1.1 p.2))
      (p1g30_continuous_ex₂ (C := CC)).continuousAt
      ((continuousAt_snd.comp continuousAt_fst).prodMk hth')
  have hT : ContinuousAt (fun p : (ℂ × (CC).W 0) × S2 =>
      p1g28Tg s c uC p.1.1 (p1g20Sec CC p.1.2) p.2) ((a₀, v₀), y₀) :=
    ContinuousAt.comp (x := ((a₀, v₀), y₀)) (g := p1MobInv c)
      (contMDiff_p1MobInv_left c).continuous.continuousAt hex
  have hcen : ContinuousAt (fun p : (ℂ × (CC).W 0) × S2 => p1lCen ((p.2 : S2) : E3))
      ((a₀, v₀), y₀) :=
    ContinuousAt.comp (x := ((a₀, v₀), y₀)) (g := p1lCen)
      (f := fun p : (ℂ × (CC).W 0) × S2 => ((p.2 : S2) : E3)) (contDiffAt_p1lCen y₀).continuousAt
      (continuous_subtype_val.comp continuous_snd).continuousAt
  have hT' : ContinuousAt (fun p : (ℂ × (CC).W 0) × S2 => ((p1g28Tg s c uC p.1.1
      (p1g20Sec CC p.1.2) p.2 : S2) : E3)) ((a₀, v₀), y₀) :=
    ContinuousAt.comp (x := ((a₀, v₀), y₀)) (g := fun y : S2 => (y : E3))
      continuous_subtype_val.continuousAt hT
  unfold p1g32Mg
  exact ContinuousAt.add continuousAt_const (ContinuousAt.inner hcen hT')

/-- **The margin is at least `2m` near `(a₀, v₀)`**, uniformly in `y`, if it is positive at
`(a₀, v₀)`. -/
theorem p1p16_margin {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) {v₀ : (p1g14C hu As hDu δs h0s hmonos).W 0}
    (hpos : ∀ y, 0 < p1g32Mg δs h0s hmonos hu hDu s c (fun _ => a₀) v₀ y) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ p : ℂ × (p1g14C hu As hDu δs h0s hmonos).W 0 in 𝓝 (a₀, v₀),
      ∀ y, 2 * m ≤ p1g32Mg δs h0s hmonos hu hDu s c (fun _ => p.1) p.2 y := by
  have hc0 : Continuous fun y => p1g32Mg δs h0s hmonos hu hDu s c (fun _ => a₀) v₀ y := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    exact (p1p16_continuousAt_mg δs h0s hmonos hu hDu s c ha₀ v₀ y).comp
      (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨y₁, -, hy₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc0.continuousOn
  set m₀ := p1g32Mg δs h0s hmonos hu hDu s c (fun _ => a₀) v₀ y₁
  have hm₀ : 0 < m₀ := hpos y₁
  have hev : ∀ᶠ p in 𝓝 (a₀, v₀), ∀ y ∈ (univ : Set S2),
      m₀ / 2 < p1g32Mg δs h0s hmonos hu hDu s c (fun _ => p.1) p.2 y := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    have h := p1p16_continuousAt_mg δs h0s hmonos hu hDu s c ha₀ v₀ y
    refine h.eventually (lt_mem_nhds ?_)
    have := hy₁ (mem_univ y)
    change m₀ ≤ _ at this
    linarith
  refine ⟨m₀ / 4, by positivity, ?_⟩
  filter_upwards [hev] with p hp y
  have := hp y (mem_univ y)
  linarith

end Margin

section Vec

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (h1 : ∀ j, A.s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (GB : GlueData (p1nsCst E3 As))
  {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC) (hDu : DiscsInChartsAt uC As)
  (gF gZ : P1nsCoef As 8)
  (U : ℂ → ScOperator (blocks (reAtlasD uC As hDu) δs h0s hmonos)
    (blocks (p1nsCst E3 As) δs h0s hmonos))
  (Γ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos) (blocks (p1NAtlas A hA) δ h0 hmono))

set_option quotPrecheck false in
local notation "CC" => p1g14C hu As hDu δs h0s hmonos

/-- **The vector of the inverse at a constant gluing parameter is jointly continuous** in the
parameter `a` and the point `v` of the model, on the parameter sets of the two families. -/
theorem p1p16_continuousAt_V {B Bu : Set ℂ} (hBo : IsOpen B) (hBuo : IsOpen Bu)
    (hU : ∀ n, IsScFam n ℂ (blocks (reAtlasD uC As hDu) δs h0s hmonos)
      (blocks (p1nsCst E3 As) δs h0s hmonos) Bu U)
    (hΓ : P1nfiNeckRep hA δ h0 hmono As B Γ)
    (hΓf : ∀ n, IsScFam n ℂ (blocks (p1nsCst E2 As) δs h0s hmonos)
      (blocks (p1NAtlas A hA) δ h0 hmono) B Γ) {a₀ : ℂ} (haB : a₀ ∈ B) (haBu : a₀ ∈ Bu)
    (v₀ : (CC).W 0) :
    ContinuousAt (fun p : ℂ × (CC).W 0 => p1g31V hA δ h0 hmono hD h1 hAs δs h0s hmonos GB hu
      hDu gF gZ U Γ (fun _ => p.1) p.2) (a₀, v₀) := by
  -- the input
  have hUc : ContinuousOn (famMap U) (famDom (blocks (reAtlasD uC As hDu) δs h0s hmonos) Bu) :=
    ((hU 0).isSck hBuo).continuousOn_base
  have hUat : ContinuousAt (fun p : ℂ × (CC).W 0 => U p.1 0 p.2.1) (a₀, v₀) := by
    have h2 : ContinuousAt (fun p : ℂ × (CC).W 0 =>
        ((p.1, p.2.1) : ((ScBanach.const ℂ).prod (blocks (reAtlasD uC As hDu) δs h0s hmonos)) 0))
        (a₀, v₀) :=
      continuousAt_fst.prodMk ((continuous_subtype_val.comp continuous_snd :
        Continuous fun p : ℂ × (CC).W 0 => p.2.1)).continuousAt
    have h3 : (famDom (blocks (reAtlasD uC As hDu) δs h0s hmonos) Bu) ∈
        𝓝 (((a₀, v₀.1) :
          ((ScBanach.const ℂ).prod (blocks (reAtlasD uC As hDu) δs h0s hmonos)) 0)) :=
      (hBuo.preimage continuous_fst).mem_nhds haBu
    exact ContinuousAt.comp (x := (a₀, v₀)) (g := famMap U)
      (f := fun p : ℂ × (CC).W 0 =>
        ((p.1, p.2.1) : ((ScBanach.const ℂ).prod (blocks (reAtlasD uC As hDu) δs h0s hmonos)) 0))
      (hUc.continuousAt h3) h2
  have hX : ContinuousAt (fun p : ℂ × (CC).W 0 =>
      p1g31Xm δs h0s hmonos hu hDu U (fun _ => p.1) p.2) (a₀, v₀) := by
    have h1' : ContinuousAt (fun p : ℂ × (CC).W 0 =>
        (p1neEnc ((p.1, 0) : ℂ × (E2 × E2 × E2)) : Fin 8 → ℝ)) (a₀, v₀) :=
      (p1neEnc.continuous.comp (continuous_fst.prodMk continuous_const)).continuousAt
    exact h1'.prodMk (hUat.prodMk continuousAt_const)
  -- the far part
  have hF : ContinuousAt (fun p : ℂ × (CC).W 0 =>
      p1nfiFar hA δ h0 hmono hD hAs δs h0s hmonos h1 0
        (p1nsF hAs GB δs h0s hmonos gF (p1g31Xm δs h0s hmonos hu hDu U (fun _ => p.1) p.2)))
      (a₀, v₀) := by
    have hc1 : Continuous (p1nsF hAs GB δs h0s hmonos gF) :=
      continuousOn_univ.1
        ((p1nsF_isScSmooth hAs GB δs h0s hmonos gF isOpen_univ) 0).continuousOn_base
    have hc2 : Continuous (p1nfiFar hA δ h0 hmono hD hAs δs h0s hmonos h1 0) :=
      continuousOn_univ.1 (ScOperator.isSc0 _).continuousOn_base
    exact (hc2.comp hc1).continuousAt.comp hX
  -- the neck part
  have hSB : ContinuousAt (fun p : ℂ × (CC).W 0 =>
      p1nsSB GB δs h0s hmonos gZ 0 (p1g31Xm δs h0s hmonos hu hDu U (fun _ => p.1) p.2))
      (a₀, v₀) :=
    (continuousOn_univ.1 ((p1nsSB_isScSmooth GB δs h0s hmonos gZ isOpen_univ) 0).continuousOn_base
      ).continuousAt.comp hX
  have hNc : ContinuousOn (famMap (p1nfiNk hA δ h0 hmono hD As Γ))
      (famDom (blocks (p1nsCst E2 As) δs h0s hmonos) B) :=
    ((isScFam_p1nfiNk hA δ h0 hmono hD As hBo hΓ hΓf 0).isSck hBo).continuousOn_base
  have hN : ContinuousAt (fun p : ℂ × (CC).W 0 =>
      p1nfiNk hA δ h0 hmono hD As Γ p.1 0
        (p1nsSB GB δs h0s hmonos gZ 0 (p1g31Xm δs h0s hmonos hu hDu U (fun _ => p.1) p.2)))
      (a₀, v₀) := by
    have h2 : ContinuousAt (fun p : ℂ × (CC).W 0 =>
        ((p.1, p1nsSB GB δs h0s hmonos gZ 0 (p1g31Xm δs h0s hmonos hu hDu U (fun _ => p.1) p.2)) :
          ((ScBanach.const ℂ).prod (blocks (p1nsCst E2 As) δs h0s hmonos)) 0)) (a₀, v₀) :=
      continuousAt_fst.prodMk hSB
    have h3 : (famDom (blocks (p1nsCst E2 As) δs h0s hmonos) B) ∈
        𝓝 (((a₀, p1nsSB GB δs h0s hmonos gZ 0 (p1g31Xm δs h0s hmonos hu hDu U (fun _ => a₀) v₀)) :
          ((ScBanach.const ℂ).prod (blocks (p1nsCst E2 As) δs h0s hmonos)) 0)) :=
      (hBo.preimage continuous_fst).mem_nhds haB
    exact ContinuousAt.comp (x := (a₀, v₀)) (g := famMap (p1nfiNk hA δ h0 hmono hD As Γ))
      (f := fun p : ℂ × (CC).W 0 =>
        ((p.1, p1nsSB GB δs h0s hmonos gZ 0 (p1g31Xm δs h0s hmonos hu hDu U (fun _ => p.1) p.2)) :
          ((ScBanach.const ℂ).prod (blocks (p1nsCst E2 As) δs h0s hmonos)) 0))
      (hNc.continuousAt h3) h2
  exact hF.add hN

end Vec

section Core

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {hβ : IsCutoff stdCutoff}
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)
  {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC) (hDu : DiscsInChartsAt uC As)

set_option quotPrecheck false in
local notation "CC" => p1g14C hu As hDu δs h0s hmonos

set_option maxHeartbeats 4000000 in
-- the proof assembles many families with large implicit arguments
include hδ0 hAs in
/-- **Inverse gluing at a limit in the model at a smooth centre, for `N_s`.**  Let `x_n` be
points of `O = p1NO r` with `‖η_n‖ ≤ r'' < r` and gluing parameters `a_n → a₀ ≠ 0`,
`|a₀| < a₁`, whose glued maps `T_{x_n}` are represented by points `v_n → v₀` of the model at a
smooth centre `u` (`T_{x_n} = ex(u, ξ_{v_n})`).  Then `ex(u, ξ_{v₀})` is the glued map of a point
`x ∈ O` with gluing parameter `a₀`.

The vector of the inverse (`p1g31V`, `GWMemoir.P1GlGl31`) is taken at the constant gluing
parameter: at `(a_n, v_n)` it is `η_n` (`p1g32_pt`, `p1nfi_eu_eq`), it is continuous in `(a, v)`
(`p1p16_continuousAt_V`), and at `(a₀, v₀)` it glues to `ex(u, ξ_{v₀})`; the margin at
`(a₀, v₀)` is positive as the limit of the margins of the glued maps (`p1prop8_margin_lb`). -/
theorem p1p16_inv_lim (s : Fin 3) (h1 : ∀ j, A.s0 j = 1) (hR : P1NFRad hA δ h0 hmono hD c r)
    {xs : ℕ → p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r} {vs : ℕ → (CC).W 0} {v₀ : (CC).W 0}
    (hv : Tendsto vs atTop (𝓝 v₀)) {a₀ : ℂ} (ha : Tendsto (fun n => (xs n).1.1) atTop (𝓝 a₀))
    (ha₀ : a₀ ≠ 0) (haA : ‖a₀‖ < saA1 hG) {r'' : ℝ} (hr'' : r'' < r)
    (hxr : ∀ n, ‖(xs n).1.2‖ ≤ r'')
    (hT : ∀ᶠ n in atTop, ∀ y, p1g14Tx c hA δ h0 hmono hD s (xs n).1 y =
      ncM_localAddition.ex ⟨uC y, p1g20Sec CC (vs n) y⟩) :
    ∃ x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r, x.1.1 = a₀ ∧
      ∀ y, p1g14Tx c hA δ h0 hmono hD s x.1 y = ncM_localAddition.ex ⟨uC y, p1g20Sec CC v₀ y⟩ := by
  have ha₀Λ : a₀ ∈ t4kΛ := ⟨ha₀, saA1_half hG haA⟩
  set as : ℕ → ℂ := fun n => (xs n).1.1 with has
  have haΛ : ∀ᶠ n in atTop, as n ∈ t4kΛ := ha.eventually (isOpen_t4kΛ.mem_nhds ha₀Λ)
  have hmem : ∀ n, _ := fun n => (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 (xs n).2
  -- the target maps of the sequence are its glued maps
  have hTg : ∀ᶠ n in atTop, ∀ y, p1g28Tg s c uC (as n) (p1g20Sec CC (vs n)) y =
      p1NGl stdCutoff (as n) (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD (xs n).1.2)) y := by
    filter_upwards [hT, haΛ] with n hn hnΛ y
    rw [p1g28Tg, ← hn, p1g30_Tx_gl s (xs n) hnΛ.1, p1nsTh_p1nseThi, p1MobInv_p1Mob]
  -- the margin at the limit
  have hpn : Tendsto (fun n => (as n, vs n)) atTop (𝓝 (a₀, v₀)) := ha.prodMk_nhds hv
  have hpos : ∀ y, 0 < p1g32Mg δs h0s hmonos hu hDu s c (fun _ => a₀) v₀ y := by
    intro y
    obtain ⟨m, hm, hmb⟩ := p1prop8_margin_lb hA δ h0 hmono hD isCutoff_stdCutoff hR y
    have hlim : Tendsto ((fun p : (ℂ × (CC).W 0) × S2 =>
        p1g32Mg δs h0s hmonos hu hDu s c (fun _ => p.1.1) p.1.2 p.2) ∘ fun n => ((as n, vs n), y))
        atTop (𝓝 (p1g32Mg δs h0s hmonos hu hDu s c (fun _ => a₀) v₀ y)) :=
      (p1p16_continuousAt_mg δs h0s hmonos hu hDu s c ha₀Λ v₀ y).tendsto.comp
        (hpn.prodMk_nhds tendsto_const_nhds)
    have hge : ∀ᶠ n in atTop, m ≤ ((fun p : (ℂ × (CC).W 0) × S2 =>
        p1g32Mg δs h0s hmonos hu hDu s c (fun _ => p.1.1) p.1.2 p.2) ∘
          fun n => ((as n, vs n), y)) n := by
      filter_upwards [hTg, haΛ] with n hn hnΛ
      simp only [Function.comp_apply]
      unfold p1g32Mg
      rw [hn y]
      exact hmb _ (hmem n).2.2 _ hnΛ
    exact hm.trans_le (ge_of_tendsto hlim hge)
  obtain ⟨m, hm, hmev⟩ := p1p16_margin δs h0s hmonos hu hDu s c ha₀Λ hpos
  -- the two families and the glue data
  obtain ⟨B, hBo, ha₀B, hBp, Γ, hΓf, hΓr⟩ := p1nse_exists_neckFam hA h1 hG δ h0 hmono hδ0
    (Bs := p1nsCst E2 As) δs h0s hmonos (contMDiff_p1nsCut _ _) p1nfi_th0 p1nfi_th1 ha₀Λ haA
  have hΓ : P1nfiNeckRep hA δ h0 hmono As B Γ := hΓr
  obtain ⟨Bu, hBuo, ha₀Bu, -, U, hUf, hUr⟩ := p1g29_exists_xiFam hu As hDu δs h0s hmonos s ha₀Λ
  have hUr' : P1g32XiRep δs h0s hmonos hDu s U Bu := hUr
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  -- the bump
  set u₀ : ℂ × (E2 × E2 × E2) := (a₀, 0) with hu₀
  have hu₀L : u₀ ∈ p1g28LamU := ha₀Λ
  obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.1 isOpen_p1g28LamU u₀ hu₀L
  let φb : ContDiffBump u₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hρ : ContDiff ℝ ∞ (φb : ℂ × (E2 × E2 × E2) → ℝ) := φb.contDiff
  have hρs : tsupport (φb : ℂ × (E2 × E2 × E2) → ℝ) ⊆ p1g28LamU := by
    rw [φb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hεL
  have hρ1 : ∀ a : ℂ, dist a a₀ < ε / 4 → (φb : ℂ × (E2 × E2 × E2) → ℝ) (a, 0) = 1 := by
    intro a ha'
    refine φb.one_of_mem_closedBall (Metric.mem_closedBall.2 ?_)
    change dist ((a, 0) : ℂ × (E2 × E2 × E2)) (a₀, 0) ≤ ε / 4
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact ha'.le
  set gF := p1g28Coef s c hu As hρ hρs hm (p1g28Fv s c uC) fun _ => p1g28Fv_smooth hu
  set gZ := p1g28Coef s c hu As hρ hρs hm (p1g28Zv s c uC) fun _ => p1g28Zv_smooth hu
  set G : ℂ × (CC).W 0 → (p1NEuSc hA δ h0 hmono hD) 0 := fun p =>
    p1g31V hA δ h0 hmono hD h1 hAs δs h0s hmonos GB hu hDu gF gZ U Γ (fun _ => p.1) p.2 with hG'
  -- the facts at a point satisfying the hypotheses
  have hpt : ∀ (a : ℂ) (v : (CC).W 0), a ∈ B → a ∈ Bu → dist a a₀ < ε / 4 →
      (∀ y, 2 * m ≤ p1g32Mg δs h0s hmonos hu hDu s c (fun _ => a) v y) →
      ncM_localAddition.ex ⟨uC (p1nsiYs s a), p1g20Sec CC v (p1nsiYs s a)⟩ = p1Mob c (pt 1) →
      p1NProj hA δ h0 hmono hD hG hσ hβ a (G (a, v)) = G (a, v) ∧
      ∀ y, p1NGl stdCutoff a (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD (G (a, v)))) y =
        p1g28Tg s c uC a (p1g20Sec CC v) y := by
    intro a v haB haU hda hmar hT1
    obtain ⟨hvv, hvx, hNk, hvF, hTc, himg⟩ :=
      p1g32_pt hA δ h0 hmono hD h1 hAs δs h0s hmonos GB hu hDu s c hρ hρs hm U Γ hΓ hUr'
        (fun a ha => (hBp a ha).1) (α := fun _ => a) (v := v) haB haU (hρ1 a hda) hmar hT1
    have e : G (a, v) = p1neEu hD hvv := hvx
    rw [e]
    exact ⟨p1ne_proj hG hσ (hBp _ haB).1.1 (hBp _ haB).2 hNk hvv,
      fun y => p1ne_gl_vec h1 (hBp _ haB).1 hTc himg hvF hNk hvv y⟩
  -- along the sequence the vector is `η_n`
  have hseq : ∀ᶠ n in atTop, G (as n, vs n) = (xs n).1.2 := by
    have hB' := ha.eventually (hBo.mem_nhds ha₀B)
    have hBu' := ha.eventually (hBuo.mem_nhds ha₀Bu)
    have hd' : ∀ᶠ n in atTop, dist (as n) a₀ < ε / 4 :=
      ha.eventually (Metric.ball_mem_nhds a₀ (by positivity))
    filter_upwards [hB', hBu', hd', hpn.eventually hmev, hT, haΛ, hTg] with n hnB hnU hnd hnm
      hnT hnΛ hnTg
    have hT1 : ncM_localAddition.ex ⟨uC (p1nsiYs s (as n)),
        p1g20Sec CC (vs n) (p1nsiYs s (as n))⟩ = p1Mob c (pt 1) :=
      (hnT _).symm.trans (p1g26_Tx_Ys s (xs n) hnΛ.1)
    obtain ⟨hpr, hgl⟩ := hpt _ _ hnB hnU hnd hnm hT1
    refine p1nfi_eu_eq (hσ := hσ) (hβ := isCutoff_stdCutoff) h1 hnΛ.1 (hmem n).1 hpr
      (hmem n).2.1 fun y => ?_
    rw [hgl y]
    exact hnTg y
  -- the limit of the vectors
  have hGc : ContinuousAt G (a₀, v₀) :=
    p1p16_continuousAt_V hA δ h0 hmono hD h1 hAs δs h0s hmonos GB hu hDu gF gZ U Γ hBo hBuo hUf
      hΓ hΓf ha₀B ha₀Bu v₀
  have hGt : Tendsto (fun n => (xs n).1.2) atTop (𝓝 (G (a₀, v₀))) :=
    (hGc.tendsto.comp hpn).congr' (hseq.mono fun n hn => hn)
  have hGle : ‖G (a₀, v₀)‖ ≤ r'' :=
    le_of_tendsto (continuous_norm.tendsto _ |>.comp hGt) (Eventually.of_forall hxr)
  -- the marked point condition at the limit
  have hT1₀ : ncM_localAddition.ex ⟨uC (p1nsiYs s a₀), p1g20Sec CC v₀ (p1nsiYs s a₀)⟩ =
      p1Mob c (pt 1) := by
    have hY : Tendsto (fun n => p1nsiYs s (as n)) atTop (𝓝 (p1nsiYs s a₀)) :=
      (p1prop8_continuousAt_Ys s ha₀Λ).tendsto.comp ha
    have hE : Tendsto (fun n => (ncM_localAddition.ex ⟨uC (p1nsiYs s (as n)),
        p1g20Sec CC (vs n) (p1nsiYs s (as n))⟩ : S2)) atTop
        (𝓝 (ncM_localAddition.ex ⟨uC (p1nsiYs s a₀), p1g20Sec CC v₀ (p1nsiYs s a₀)⟩)) :=
      ((p1g30_continuous_ex₂ (C := CC)).tendsto (v₀, p1nsiYs s a₀)).comp (hv.prodMk_nhds hY)
    refine tendsto_nhds_unique hE (tendsto_const_nhds.congr' ?_)
    filter_upwards [hT, haΛ] with n hnT hnΛ
    exact ((hnT _).symm.trans (p1g26_Tx_Ys s (xs n) hnΛ.1)).symm
  obtain ⟨hpr₀, hgl₀⟩ := hpt a₀ v₀ ha₀B ha₀Bu (by rw [dist_self]; positivity)
    hmev.self_of_nhds hT1₀
  -- the point of `O`
  have hx : ((a₀, G (a₀, v₀)) : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0) ∈
      p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r :=
    (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).2 ⟨haA, hpr₀, hGle.trans_lt hr''⟩
  refine ⟨⟨_, hx⟩, rfl, fun y => ?_⟩
  rw [p1g30_Tx_gl s ⟨_, hx⟩ ha₀ y]
  change p1Mob c (p1NGl stdCutoff a₀ (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD (G (a₀, v₀))))
    (p1nsTh s a₀ y)) = _
  rw [hgl₀, p1g28Tg_Th, p1Mob_p1MobInv]

end Core

section Fam

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **The reading of a represented object of `N_{s,j}` over `a ≠ 0`**: the map of the model is
the glued map, `ex(u, η) = T_x`. -/
theorem p1p16_N_read {C : P1ggCentre} (s : Fin 3) (j : Fin nN) (x : (p1g2Psi D (.N s j)).O)
    (ha0 : x.down.1.1 ≠ 0) {R : ℝ} {z : p1ggcO C.W R}
    (hz : p1ggcRep C R ((p1g2Psi D (.N s j)).obj x).1 z) {η : Section E2 sphere3}
    (hc : IsContSection C.u η) (hr : IsRep η (C.blk z)) (y : S2) :
    ncM_localAddition.ex ⟨C.u y, η y⟩ =
      p1g14Tx (D.cN s j) D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s x.down.1 y := by
  have hd := p1nst_obj_ne (β := stdCutoff) (hβ := isCutoff_stdCutoff) s (D.hRN s j) x.down ha0
  rw [p1p12_rep_sph hd.1 hd.2 (p1nstWx s x.down ha0)
    (p1Pt_p1nstW s ha0 (p1nst_half _ _ _ _ _ _ _ _ _ x.down)) hz hc hr y]
  exact (p1g14_Tx_eq s x.down ha0 y).symm

/-- **The change of centre of a represented map**: if `ex(u, η)` lies in the hemispheres of
`u'` with margin `m`, the section `p1g9Sec u u' η` of `u'` has the same image map. -/
lemma p1p16_ex_chg {u u' : S2 → S2} {η : Section E2 sphere3} {m : ℝ} (hm : 0 < m)
    (hin : ∀ y, m ≤ inner ℝ ((u' y : S2) : E3) (((u y : S2) : E3) + incD (u y) (η y))) (y : S2) :
    ncM_localAddition.ex ⟨u' y, p1g9Sec u u' η y⟩ = ncM_localAddition.ex ⟨u y, η y⟩ :=
  ncM_ex_exInv (p1g9_hemi_of_inner (lt_of_lt_of_le hm (hin y)))

/-- **Inverse gluing at limits at the nodal points of `N_{s,j}`**: `P1p15InvLim` for every
ghost-bubble chart, with `ε = a₁/2` and `r` halfway between `‖η(o)‖` and the radius of the
chart.  The limit `z₀` in the model at an arbitrary smooth centre `C'` is moved to a centre `u`
built at the map of `z₀` (`p1g6_exists_smooth_hemi`, `p1g26_exists_atlas`) by the change of
centre `p1g10F`; there `p1p16_inv_lim` gives a point `x` of the chart with glued map the map of
`z₀`, which is then represented at `z₀` (`p1g14_rep_N`). -/
theorem p1p16_invLim_N (s : Fin 3) (j : Fin nN) :
    P1p15InvLim (p1g2Psi D (.N s j)) (p1p15PN D s j) (p1p15NuN D s j) {0} := by
  intro o ho
  have hmo := (mem_p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
    isCutoff_stdCutoff).1 o.down.2
  have hA1 := saA1_pos D.hG
  refine ⟨saA1 D.hG / 2, half_pos hA1, (‖o.down.1.2‖ + D.rN s j) / 2, by
    change ‖o.down.1.2‖ < _; linarith [hmo.2.2], fun a ha haZ => ?_⟩
  have hrN : (‖o.down.1.2‖ + D.rN s j) / 2 < D.rN s j := by linarith [hmo.2.2]
  have ho0 : p1p15PN D s j o = 0 := ho
  have ha₀ : a ≠ 0 := haZ
  have haA : ‖a‖ < saA1 D.hG := by
    rw [mem_closedBall, ho0, dist_zero_right] at ha
    linarith
  intro C' R' ps z z₀ α₀ hν hrep hz hπ hα₀
  -- the map of `z₀` and a centre at it
  set ξ₀ := p1g20Sec C' z₀.down.1 with hξ₀
  obtain ⟨hc₀, hr₀⟩ := p1g20Sec_spec C' z₀.down.1
  have hw₀ : Continuous fun y => (ncM_localAddition.ex ⟨C'.u y, ξ₀ y⟩ : S2) :=
    p1g10_continuous_ex C'.hu.continuous hc₀
  obtain ⟨u, hu, hh⟩ := p1g6_exists_smooth_hemi hw₀
  obtain ⟨As, hAs, hDu, -⟩ := p1g26_exists_atlas hu.continuous
  set CC := p1g14C hu As hDu D.CT.δ D.CT.h0 D.CT.hmono with hCC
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
  have hT : ∀ᶠ n in atTop, ∀ y, p1g14Tx (D.cN s j) D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s
      (ps n).down.1 y = ncM_localAddition.ex ⟨u y, p1g20Sec CC (F (z n).down.1) y⟩ := by
    filter_upwards [hball, hrep] with n hn hnr y
    have ha0 : (ps n).down.1.1 ≠ 0 :=
      p1g30_ne_of_rep s (D.hRN s j) (ps n).down hnr
    obtain ⟨hcn, hrn⟩ := p1g20Sec_spec C' (z n).down.1
    rw [hsec _ hn y]
    exact (p1p16_N_read D s j (ps n) ha0 hnr hcn hrn y).symm
  obtain ⟨x, hxa, hxT⟩ := p1p16_inv_lim hAs D.CT.δ D.CT.h0 D.CT.hmono hu hDu
    (hδ0 := D.CT.hδ0) s D.h1 (D.hRN s j) (xs := fun n => (ps n).down)
    ((hFc.tendsto _).comp hzt) hπ ha₀ haA hrN hν hT
  -- the point represents `α₀`
  have hT₀ : ∀ y, p1g14Tx (D.cN s j) D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s x.1 y =
      ncM_localAddition.ex ⟨C'.u y, ξ₀ y⟩ := fun y =>
    (hxT y).trans (hsec _ (by rw [sub_self, norm_zero, mul_zero]; exact hm₀.le) y)
  have hhx : ∀ y, p1g14Tx (D.cN s j) D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s x.1 y ∈
      ncM_hemi (C'.u y) := fun y => by rw [hT₀ y]; exact p1g10_ex_mem_hemi _ _
  have heta : p1g6Eta C'.u (p1g14Tx (D.cN s j) D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s x.1) = ξ₀ :=
    funext fun y => by
      change ncM_exInv (C'.u y) _ = _
      rw [hT₀ y]
      exact ncM_exInv_ex _ _
  have hx0 : x.1.1 ≠ 0 := by rw [hxa]; exact ha₀
  have hrx : p1ggcRep C' R' ((p1g2Psi D (.N s j)).obj (ULift.up x)).1 z₀ :=
    p1g14_rep_N s (D.hRN s j) x hx0 hhx (by rw [heta]; exact hc₀) (by rw [heta]; exact hr₀)
  exact ⟨ULift.up x, p1ggc_rep_iso R' _ _ _ hrx hα₀⟩

end Fam

end GWMemoir
