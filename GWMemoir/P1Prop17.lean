import GWMemoir.P1Prop16
import GWMemoir.P1GlGl46

/-!
# Theorem 3.22 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: inverse gluing at limits for the charts at `D₁₂₃`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (properness of
the chart family at nodal points), for the family `P1GData2`: the field `T` of `P1p15InvLimFam`
(`GWMemoir.P1Prop15`), i.e. `P1p15InvLim` for every chart `T_j`.

Let `q_n = (λ_n, a_n, η_n)` be points of `T_j` with `‖η_n‖ ≤ r < r_j`, `(λ_n, a_n) → (λ, a)`,
`a ≠ 0`, whose objects are represented at points `z_n → z₀` of the model at a smooth centre
`C'`.  As for `N_{s,j}` (`GWMemoir.P1Prop16`), the map `w₀ = ex(u_{C'}, ξ_{z₀})` is moved to a
centre `u` built at `w₀` by the change of centre `p1g10F`, and there the inverse of the gluing of
`GWMemoir.P1GlGl43` is taken at the constant parameters `(a, κ_j + λ)` (no implicit function
theorem is needed at the limit):

* `p1g43_pt` at `((a_n, κ_j + λ_n), v_n)` and `p1nfi_eu_eq` give `v((a_n, κ_n), v_n) = η_n`;
* `v` is jointly continuous (`p1p17_continuousAt_V`), so `η_n → v((a, κ), v₀)` and
  `‖v((a, κ), v₀)‖ ≤ r`;
* the margin at `((a, κ), v₀)` is positive: it is the limit of the margins of the glued maps,
  which are bounded below uniformly (`p1prop8_margin_lb`); `p1p17_continuousAt_mg`,
  `p1p17_margin`;
* the two marked point conditions `T(Θ_T⁻¹ eⱼ) = M_c(eⱼ)` pass to the limit (`p1g40_Tx_Ys`,
  `p1g44_continuousAt_thi`);
* at `((a, κ), v₀)` the vector glues to `ex(u, ξ_{v₀}) = w₀` (`p1g43_pt`, `p1ne_gl_vec`), and the
  point `((κ - κ_j, a), v)` lies in the cut set of `T_j` (`p1tv_mem_O`).

## Main results

* `p1p17_continuousAt_mg`, `p1p17_margin`: the margin at constant parameters, jointly continuous
  in `((a, κ), v, y)`, and bounded below near a point where it is positive;
* `p1p17_continuousAt_V`: the vector of the inverse at constant parameters is jointly continuous
  in `((a, κ), v)`;
* **`p1p17_inv_lim`**: inverse gluing at a limit in the model at a smooth centre, for `T_j`;
* `p1p17_T_read`: a represented object of `T_j` over `a ≠ 0` reads as its glued map;
* **`p1p17_invLim_T`**: `P1p15InvLim` for every chart `T_j` of `P1GData2`.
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
  (hDu : DiscsInChartsAt uC As) (l : ℂ) (c : p1Conf3)

set_option quotPrecheck false in
local notation "CC" => p1g14C hu As hDu δs h0s hmonos

/-- **The margin at constant parameters is jointly continuous** in the parameters `(a, κ)`, the
point `v` of the model and `y`, at `(a₀, κ₀) ∈ p1tvΛ λ`. -/
theorem p1p17_continuousAt_mg {w₀ : ℂ × ℂ} (hw₀ : w₀ ∈ p1tvΛ l)
    (v₀ : (p1g14C hu As hDu δs h0s hmonos).W 0) (y₀ : S2) :
    ContinuousAt (fun p : ((ℂ × ℂ) × (p1g14C hu As hDu δs h0s hmonos).W 0) × S2 =>
      p1g43Mg δs h0s hmonos hu hDu l c (fun _ => p.1.1) p.1.2 p.2) ((w₀, v₀), y₀) := by
  have hpr : ContinuousAt (fun p : ((ℂ × ℂ) × (CC).W 0) × S2 =>
      ((p.1.1.1, p.1.1.2, p.2) : ℂ × ℂ × S2)) ((w₀, v₀), y₀) :=
    ((continuous_fst.comp (continuous_fst.comp continuous_fst)).continuousAt).prodMk
      ((continuous_snd.comp (continuous_fst.comp continuous_fst)).continuousAt.prodMk
        continuousAt_snd)
  have hth : ContinuousAt (fun p : ((ℂ × ℂ) × (CC).W 0) × S2 =>
      p1tsThif l (p.1.1.1, p.1.1.2, p.2)) ((w₀, v₀), y₀) :=
    ContinuousAt.comp (g := p1tsThif l) (x := ((w₀, v₀), y₀))
      (contMDiffAt_p1tsThif l hw₀.1 hw₀.2 y₀).continuousAt hpr
  have hΛ : ∀ᶠ p : ((ℂ × ℂ) × (CC).W 0) × S2 in 𝓝 ((w₀, v₀), y₀), p.1.1 ∈ p1tvΛ l :=
    (continuousAt_fst.comp continuousAt_fst).eventually ((isOpen_p1tvΛ l).mem_nhds hw₀)
  have hth' : ContinuousAt (fun p : ((ℂ × ℂ) × (CC).W 0) × S2 =>
      p1tsThi l p.1.1.1 p.1.1.2 p.2) ((w₀, v₀), y₀) := by
    refine hth.congr ?_
    filter_upwards [hΛ] with p hp
    exact (p1tsThi_eq_f l hp.1 _ p.2).symm
  have hex : ContinuousAt (fun p : ((ℂ × ℂ) × (CC).W 0) × S2 =>
      (ncM_localAddition.ex ⟨uC (p1tsThi l p.1.1.1 p.1.1.2 p.2),
        p1g20Sec CC p.1.2 (p1tsThi l p.1.1.1 p.1.1.2 p.2)⟩ : S2)) ((w₀, v₀), y₀) :=
    ContinuousAt.comp (x := ((w₀, v₀), y₀))
      (g := fun q : (CC).W 0 × S2 => (ncM_localAddition.ex ⟨uC q.2, p1g20Sec CC q.1 q.2⟩ : S2))
      (f := fun p : ((ℂ × ℂ) × (CC).W 0) × S2 => (p.1.2, p1tsThi l p.1.1.1 p.1.1.2 p.2))
      (p1g30_continuous_ex₂ (C := CC)).continuousAt
      ((continuousAt_snd.comp continuousAt_fst).prodMk hth')
  have hT : ContinuousAt (fun p : ((ℂ × ℂ) × (CC).W 0) × S2 =>
      p1g42Tg l c uC p.1.1.1 p.1.1.2 (p1g20Sec CC p.1.2) p.2) ((w₀, v₀), y₀) :=
    ContinuousAt.comp (x := ((w₀, v₀), y₀)) (g := p1MobInv c)
      (contMDiff_p1MobInv_left c).continuous.continuousAt hex
  have hcen : ContinuousAt (fun p : ((ℂ × ℂ) × (CC).W 0) × S2 => p1lCen ((p.2 : S2) : E3))
      ((w₀, v₀), y₀) :=
    ContinuousAt.comp (x := ((w₀, v₀), y₀)) (g := p1lCen)
      (f := fun p : ((ℂ × ℂ) × (CC).W 0) × S2 => ((p.2 : S2) : E3))
      (contDiffAt_p1lCen y₀).continuousAt
      (continuous_subtype_val.comp continuous_snd).continuousAt
  have hT' : ContinuousAt (fun p : ((ℂ × ℂ) × (CC).W 0) × S2 => ((p1g42Tg l c uC p.1.1.1 p.1.1.2
      (p1g20Sec CC p.1.2) p.2 : S2) : E3)) ((w₀, v₀), y₀) :=
    ContinuousAt.comp (x := ((w₀, v₀), y₀)) (g := fun y : S2 => (y : E3))
      continuous_subtype_val.continuousAt hT
  unfold p1g43Mg
  exact ContinuousAt.add continuousAt_const (ContinuousAt.inner hcen hT')

/-- **The margin at constant parameters is at least `2m` near `((a₀, κ₀), v₀)`**, uniformly in
`y`, if it is positive at `((a₀, κ₀), v₀)`. -/
theorem p1p17_margin {w₀ : ℂ × ℂ} (hw₀ : w₀ ∈ p1tvΛ l)
    {v₀ : (p1g14C hu As hDu δs h0s hmonos).W 0}
    (hpos : ∀ y, 0 < p1g43Mg δs h0s hmonos hu hDu l c (fun _ => w₀) v₀ y) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ p : (ℂ × ℂ) × (p1g14C hu As hDu δs h0s hmonos).W 0 in 𝓝 (w₀, v₀),
      ∀ y, 2 * m ≤ p1g43Mg δs h0s hmonos hu hDu l c (fun _ => p.1) p.2 y := by
  have hc0 : Continuous fun y => p1g43Mg δs h0s hmonos hu hDu l c (fun _ => w₀) v₀ y := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    exact (p1p17_continuousAt_mg δs h0s hmonos hu hDu l c hw₀ v₀ y).comp
      (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨y₁, -, hy₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc0.continuousOn
  set m₀ := p1g43Mg δs h0s hmonos hu hDu l c (fun _ => w₀) v₀ y₁
  have hm₀ : 0 < m₀ := hpos y₁
  have hev : ∀ᶠ p in 𝓝 (w₀, v₀), ∀ y ∈ (univ : Set S2),
      m₀ / 2 < p1g43Mg δs h0s hmonos hu hDu l c (fun _ => p.1) p.2 y := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    have h := p1p17_continuousAt_mg δs h0s hmonos hu hDu l c hw₀ v₀ y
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

variable (C : NTChart sphTree2 ntCentre2) (hEc : P1TripEc C) (h1 : ∀ j, (ntA2 C).s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (GB : GlueData (p1nsCst E3 As))
  {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC) (hDu : DiscsInChartsAt uC As)
  (gF gZ : P1nsCoef As 10)
  (U : ℂ × ℂ → ScOperator (blocks (reAtlasD uC As hDu) δs h0s hmonos)
    (blocks (p1nsCst E3 As) δs h0s hmonos))
  (Γ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
    (blocks (p1NAtlas (ntA2 C) (p1nb_isStdNeck C)) C.δ C.h0 C.hmono))

set_option quotPrecheck false in
local notation "CC" => p1g14C hu As hDu δs h0s hmonos

/-- **The vector of the inverse at constant parameters is jointly continuous** in the
parameters `(a, κ)` and the point `v` of the model, on the parameter sets of the two
families. -/
theorem p1p17_continuousAt_V {B : Set ℂ} {Bu : Set (ℂ × ℂ)} (hBo : IsOpen B) (hBuo : IsOpen Bu)
    (hU : ∀ n, IsScFam n (ℂ × ℂ) (blocks (reAtlasD uC As hDu) δs h0s hmonos)
      (blocks (p1nsCst E3 As) δs h0s hmonos) Bu U)
    (hΓ : P1nfiNeckRep (p1nb_isStdNeck C) C.δ C.h0 C.hmono As B Γ)
    (hΓf : ∀ n, IsScFam n ℂ (blocks (p1nsCst E2 As) δs h0s hmonos)
      (blocks (p1NAtlas (ntA2 C) (p1nb_isStdNeck C)) C.δ C.h0 C.hmono) B Γ)
    {w₀ : ℂ × ℂ} (hwB : w₀.1 ∈ B) (hwBu : w₀ ∈ Bu) (v₀ : (CC).W 0) :
    ContinuousAt (fun p : (ℂ × ℂ) × (CC).W 0 => p1g43V C hEc h1 hAs δs h0s hmonos GB hu
      hDu gF gZ U Γ (fun _ => p.1) p.2) (w₀, v₀) := by
  -- the input
  have hUc : ContinuousOn (famMap U) (famDom (blocks (reAtlasD uC As hDu) δs h0s hmonos) Bu) :=
    ((hU 0).isSck hBuo).continuousOn_base
  have hUat : ContinuousAt (fun p : (ℂ × ℂ) × (CC).W 0 => U p.1 0 p.2.1) (w₀, v₀) := by
    have h2 : ContinuousAt (fun p : (ℂ × ℂ) × (CC).W 0 =>
        ((p.1, p.2.1) :
          ((ScBanach.const (ℂ × ℂ)).prod (blocks (reAtlasD uC As hDu) δs h0s hmonos)) 0))
        (w₀, v₀) :=
      continuousAt_fst.prodMk ((continuous_subtype_val.comp continuous_snd :
        Continuous fun p : (ℂ × ℂ) × (CC).W 0 => p.2.1)).continuousAt
    have h3 : (famDom (blocks (reAtlasD uC As hDu) δs h0s hmonos) Bu) ∈
        𝓝 (((w₀, v₀.1) :
          ((ScBanach.const (ℂ × ℂ)).prod (blocks (reAtlasD uC As hDu) δs h0s hmonos)) 0)) :=
      (hBuo.preimage continuous_fst).mem_nhds hwBu
    exact ContinuousAt.comp (x := (w₀, v₀)) (g := famMap U)
      (f := fun p : (ℂ × ℂ) × (CC).W 0 =>
        ((p.1, p.2.1) :
          ((ScBanach.const (ℂ × ℂ)).prod (blocks (reAtlasD uC As hDu) δs h0s hmonos)) 0))
      (hUc.continuousAt h3) h2
  have hX : ContinuousAt (fun p : (ℂ × ℂ) × (CC).W 0 =>
      p1g43Xm δs h0s hmonos hu hDu U (fun _ => p.1) p.2) (w₀, v₀) := by
    have h1' : ContinuousAt (fun p : (ℂ × ℂ) × (CC).W 0 =>
        (p1tsEnc ((p.1, 0) : (ℂ × ℂ) × (E2 × E2 × E2)) : Fin 10 → ℝ)) (w₀, v₀) :=
      (p1tsEnc.continuous.comp (continuous_fst.prodMk continuous_const)).continuousAt
    exact h1'.prodMk (hUat.prodMk continuousAt_const)
  -- the far part
  have hF : ContinuousAt (fun p : (ℂ × ℂ) × (CC).W 0 =>
      p1tvFar C hEc h1 hAs δs h0s hmonos 0
        (p1nsF hAs GB δs h0s hmonos gF (p1g43Xm δs h0s hmonos hu hDu U (fun _ => p.1) p.2)))
      (w₀, v₀) := by
    have hc1 : Continuous (p1nsF hAs GB δs h0s hmonos gF) :=
      continuousOn_univ.1
        ((p1nsF_isScSmooth hAs GB δs h0s hmonos gF isOpen_univ) 0).continuousOn_base
    have hc2 : Continuous (p1tvFar C hEc h1 hAs δs h0s hmonos 0) :=
      continuousOn_univ.1 (ScOperator.isSc0 _).continuousOn_base
    exact (hc2.comp hc1).continuousAt.comp hX
  -- the neck part
  have hSB : ContinuousAt (fun p : (ℂ × ℂ) × (CC).W 0 =>
      p1nsSB GB δs h0s hmonos gZ 0 (p1g43Xm δs h0s hmonos hu hDu U (fun _ => p.1) p.2))
      (w₀, v₀) :=
    (continuousOn_univ.1 ((p1nsSB_isScSmooth GB δs h0s hmonos gZ isOpen_univ) 0).continuousOn_base
      ).continuousAt.comp hX
  have hNc : ContinuousOn (famMap (p1tvNk C As Γ))
      (famDom (blocks (p1nsCst E2 As) δs h0s hmonos) B) :=
    ((isScFam_p1tvNk C hEc As hBo hΓ hΓf 0).isSck hBo).continuousOn_base
  have hN : ContinuousAt (fun p : (ℂ × ℂ) × (CC).W 0 =>
      p1tvNk C As Γ p.1.1 0
        (p1nsSB GB δs h0s hmonos gZ 0 (p1g43Xm δs h0s hmonos hu hDu U (fun _ => p.1) p.2)))
      (w₀, v₀) := by
    have h2 : ContinuousAt (fun p : (ℂ × ℂ) × (CC).W 0 =>
        ((p.1.1, p1nsSB GB δs h0s hmonos gZ 0
          (p1g43Xm δs h0s hmonos hu hDu U (fun _ => p.1) p.2)) :
          ((ScBanach.const ℂ).prod (blocks (p1nsCst E2 As) δs h0s hmonos)) 0)) (w₀, v₀) :=
      (continuous_fst.comp continuous_fst).continuousAt.prodMk hSB
    have h3 : (famDom (blocks (p1nsCst E2 As) δs h0s hmonos) B) ∈
        𝓝 (((w₀.1, p1nsSB GB δs h0s hmonos gZ 0
          (p1g43Xm δs h0s hmonos hu hDu U (fun _ => w₀) v₀)) :
          ((ScBanach.const ℂ).prod (blocks (p1nsCst E2 As) δs h0s hmonos)) 0)) :=
      (hBo.preimage continuous_fst).mem_nhds hwB
    exact ContinuousAt.comp (x := (w₀, v₀)) (g := famMap (p1tvNk C As Γ))
      (f := fun p : (ℂ × ℂ) × (CC).W 0 =>
        ((p.1.1, p1nsSB GB δs h0s hmonos gZ 0
          (p1g43Xm δs h0s hmonos hu hDu U (fun _ => p.1) p.2)) :
          ((ScBanach.const ℂ).prod (blocks (p1nsCst E2 As) δs h0s hmonos)) 0))
      (hNc.continuousAt h3) h2
  exact hF.add hN

end Vec

section Core

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)
  {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC) (hDu : DiscsInChartsAt uC As)

set_option quotPrecheck false in
local notation "CC" => p1g14C hu As hDu δs h0s hmonos
set_option quotPrecheck false in
local notation "ET" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc D.CT)

set_option maxHeartbeats 4000000 in
-- the proof assembles many families with large implicit arguments
include hAs in
/-- **Inverse gluing at a limit in the model at a smooth centre, for `T_j`.**  Let `q_n` be
points of `T_j` with `‖η_n‖ ≤ r'' < r_j` and parameters `(λ_n, a_n) → b₀ = (λ, a)`, `a ≠ 0`,
`|a|` below `ntSpA1`, `ρ_j` and `a₁`, `κ_j + λ ∈ Λ_j`, whose glued maps `T_{q_n}` are
represented by points `v_n → v₀` of the model at a smooth centre `u`
(`T_{q_n} = ex(u, ξ_{v_n})`).  Then `ex(u, ξ_{v₀})` is the glued map of a point `q` of `T_j`
with `a(q) ≠ 0`.

The vector of the inverse (`p1g43V`, `GWMemoir.P1GlGl43`) is taken at the constant parameters
`(a, κ_j + λ)`: at `((a_n, κ_j + λ_n), v_n)` it is `η_n` (`p1g43_pt`, `p1nfi_eu_eq`), it is
continuous in `((a, κ), v)` (`p1p17_continuousAt_V`), and at `((a, κ_j + λ), v₀)` it glues to
`ex(u, ξ_{v₀})`; the margin there is positive as the limit of the margins of the glued maps
(`p1prop8_margin_lb`). -/
theorem p1p17_inv_lim (j : Fin nT) {ps : ℕ → (p1g2Psi D (.T j)).O} {vs : ℕ → (CC).W 0}
    {v₀ : (CC).W 0} (hv : Tendsto vs atTop (𝓝 v₀)) {b₀ : ℂ × (Fin sphTree2.k → ℂ)}
    (hb : Tendsto (fun n => (ps n).down.1.1) atTop (𝓝 b₀)) (ha₀ : b₀.2 p1nbJ ≠ 0)
    (haS : ‖b₀.2 p1nbJ‖ < ntSpA1 D.CT) (haρ : ‖b₀.2 p1nbJ‖ < D.ρT j)
    (haA : ‖b₀.2 p1nbJ‖ < saA1 (p1nb_glueCharts D.CT)) (hκ : D.κT j + b₀.1 ∈ D.ΛT j)
    {r'' : ℝ} (hr'' : r'' < D.rT j) (hxr : ∀ n, ‖(ps n).down.1.2‖ ≤ r'')
    (hT : ∀ᶠ n in atTop, ∀ y, p1g38Tx D j (ps n) y =
      ncM_localAddition.ex ⟨uC y, p1g20Sec CC (vs n) y⟩) :
    ∃ q : (p1g2Psi D (.T j)).O, p1g2A D j q ≠ 0 ∧
      ∀ y, p1g38Tx D j q y = ncM_localAddition.ex ⟨uC y, p1g20Sec CC v₀ y⟩ := by
  set Cn := D.CT with hCn
  have hβ : IsCutoff stdCutoff := isCutoff_stdCutoff
  set l := D.lT j with hl
  set c := D.cT j with hc
  set κ₀ := D.κT j with hκ₀
  set a₀ := b₀.2 p1nbJ with ha₀def
  set κ₁ := κ₀ + b₀.1 with hκ₁
  have ha₀Λ : a₀ ∈ t4kΛ := ⟨ha₀, saA1_half _ haA⟩
  have hκ₁L : P1TripLam l κ₁ := D.hΛT j hκ
  have hw₀Λ : ((a₀, κ₁) : ℂ × ℂ) ∈ p1tvΛ l := ⟨ha₀Λ, hκ₁L⟩
  set as : ℕ → ℂ := fun n => p1g2A D j (ps n) with has
  set ks : ℕ → ℂ := fun n => p1g40K D j (ps n) with hks
  have ha : Tendsto as atTop (𝓝 a₀) :=
    (((continuous_apply p1nbJ).comp continuous_snd).tendsto b₀).comp hb
  have hk : Tendsto ks atTop (𝓝 κ₁) :=
    ((continuous_const.add continuous_fst).tendsto b₀).comp hb
  have hw : Tendsto (fun n => ((as n, ks n) : ℂ × ℂ)) atTop (𝓝 (a₀, κ₁)) := ha.prodMk_nhds hk
  have haΛ : ∀ᶠ n in atTop, as n ∈ t4kΛ := ha.eventually (isOpen_t4kΛ.mem_nhds ha₀Λ)
  have hmem : ∀ n, _ := fun n => (mem_p1NO _ _ _ _ _ _ _ _ hβ).1 (p1g38X D j (ps n)).2
  -- the target maps of the sequence are its glued maps
  have hTg : ∀ᶠ n in atTop, ∀ y, p1g42Tg l c uC (as n) (ks n) (p1g20Sec CC (vs n)) y =
      p1NGl stdCutoff (as n) (p1NPre p1NLoc (p1NEta (p1nb_isStdNeck Cn) Cn.δ Cn.h0 Cn.hmono
        (p1nb_dense Cn) (p1g38X D j (ps n)).1.2)) y := by
    filter_upwards [hT, haΛ] with n hn hnΛ y
    rw [p1g42Tg, ← hn, p1g44_Tx_gl D j (ps n) hnΛ.1, p1g40Th_thi, p1MobInv_p1Mob]
  -- the margin at the limit
  have hpn : Tendsto (fun n => ((as n, ks n), vs n)) atTop (𝓝 ((a₀, κ₁), v₀)) :=
    hw.prodMk_nhds hv
  have hpos : ∀ y, 0 < p1g43Mg δs h0s hmonos hu hDu l c (fun _ => (a₀, κ₁)) v₀ y := by
    intro y
    obtain ⟨m, hm, hmb⟩ := p1prop8_margin_lb (p1nb_isStdNeck Cn) Cn.δ Cn.h0 Cn.hmono
      (p1nb_dense Cn) isCutoff_stdCutoff (D.hRT j) y
    have hlim : Tendsto ((fun p : ((ℂ × ℂ) × (CC).W 0) × S2 =>
        p1g43Mg δs h0s hmonos hu hDu l c (fun _ => p.1.1) p.1.2 p.2) ∘
          fun n => (((as n, ks n), vs n), y))
        atTop (𝓝 (p1g43Mg δs h0s hmonos hu hDu l c (fun _ => (a₀, κ₁)) v₀ y)) :=
      (p1p17_continuousAt_mg δs h0s hmonos hu hDu l c hw₀Λ v₀ y).tendsto.comp
        (hpn.prodMk_nhds tendsto_const_nhds)
    have hge : ∀ᶠ n in atTop, m ≤ ((fun p : ((ℂ × ℂ) × (CC).W 0) × S2 =>
        p1g43Mg δs h0s hmonos hu hDu l c (fun _ => p.1.1) p.1.2 p.2) ∘
          fun n => (((as n, ks n), vs n), y)) n := by
      filter_upwards [hTg, haΛ] with n hn hnΛ
      simp only [Function.comp_apply]
      unfold p1g43Mg
      rw [hn y]
      exact hmb _ (hmem n).2.2 _ hnΛ
    exact hm.trans_le (ge_of_tendsto hlim hge)
  obtain ⟨m, hm, hmev⟩ := p1p17_margin δs h0s hmonos hu hDu l c hw₀Λ hpos
  -- the two families and the glue data
  obtain ⟨B, hBo, ha₀B, hBp, Γ, hΓf, hΓr⟩ := p1nse_exists_neckFam (p1nb_isStdNeck Cn) D.hT1
    (p1nb_glueCharts Cn) Cn.δ Cn.h0 Cn.hmono Cn.hδ0 (Bs := p1nsCst E2 As) δs h0s hmonos
    (contMDiff_p1nsCut _ _) p1nfi_th0 p1nfi_th1 ha₀Λ haA
  have hΓ : P1nfiNeckRep (p1nb_isStdNeck Cn) Cn.δ Cn.h0 Cn.hmono As B Γ := hΓr
  obtain ⟨Bu, hBuo, hw₀Bu, hBuΛ, U, hUf, hUr⟩ :=
    p1g42_exists_xiFam hu As hDu δs h0s hmonos l ha₀Λ hκ₁L
  have hUr' : P1g43XiRep δs h0s hmonos hDu l U Bu := hUr
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  -- the bump
  set u₀ : (ℂ × ℂ) × (E2 × E2 × E2) := ((a₀, κ₁), 0) with hu₀
  have hu₀L : u₀ ∈ p1g42LamU l := hw₀Λ
  obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.1 (isOpen_p1g42LamU l) u₀ hu₀L
  let φb : ContDiffBump u₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hρb : ContDiff ℝ ∞ (φb : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) := φb.contDiff
  have hρs : tsupport (φb : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) ⊆ p1g42LamU l := by
    rw [φb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hεL
  have hρ1 : ∀ w : ℂ × ℂ, dist w (a₀, κ₁) < ε / 4 →
      (φb : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) (w, 0) = 1 := by
    intro w hw'
    refine φb.one_of_mem_closedBall (Metric.mem_closedBall.2 ?_)
    change dist ((w, 0) : (ℂ × ℂ) × (E2 × E2 × E2)) ((a₀, κ₁), 0) ≤ ε / 4
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hw'.le
  set gF := p1g42Coef l c hu As hρb hρs hm (p1g42Fv l c uC) fun _ => p1g42Fv_smooth hu
  set gZ := p1g42Coef l c hu As hρb hρs hm (p1g42Zv l c uC) fun _ => p1g42Zv_smooth hu
  set G : (ℂ × ℂ) × (CC).W 0 → (ntEuSc Cn) 0 := fun p =>
    p1g43V Cn D.hEc D.hT1 hAs δs h0s hmonos GB hu hDu gF gZ U Γ (fun _ => p.1) p.2 with hG'
  -- the facts at a point satisfying the hypotheses
  have hpt : ∀ (a κ : ℂ) (v : (CC).W 0), a ∈ B → (a, κ) ∈ Bu →
      dist ((a, κ) : ℂ × ℂ) (a₀, κ₁) < ε / 4 →
      (∀ y, 2 * m ≤ p1g43Mg δs h0s hmonos hu hDu l c (fun _ => (a, κ)) v y) →
      ncM_localAddition.ex ⟨uC (p1tsThi l a κ (pt 0)), p1g20Sec CC v (p1tsThi l a κ (pt 0))⟩ =
        p1Mob c (pt 0) →
      ncM_localAddition.ex ⟨uC (p1tsThi l a κ (pt 1)), p1g20Sec CC v (p1tsThi l a κ (pt 1))⟩ =
        p1Mob c (pt 1) →
      ∃ hv : p1neVec (p1nb_isStdNeck Cn) Cn.δ Cn.h0 Cn.hmono As δs h0s hmonos
          (p1nsSB GB δs h0s hmonos gF 0 (p1g43Xm δs h0s hmonos hu hDu U (fun _ => (a, κ)) v))
          (Γ a 0 (p1nsSB GB δs h0s hmonos gZ 0
            (p1g43Xm δs h0s hmonos hu hDu U (fun _ => (a, κ)) v))) ∈
          p1NEu (p1nb_isStdNeck Cn) Cn.δ Cn.h0 Cn.hmono,
        (G ((a, κ), v)).1 = (p1neEu (p1nb_dense Cn) hv).1 ∧
        p1NProj (p1nb_isStdNeck Cn) Cn.δ Cn.h0 Cn.hmono (p1nb_dense Cn) (p1nb_glueCharts Cn)
          (p1nb_sigDisc Cn) hβ a (p1neEu (p1nb_dense Cn) hv) = p1neEu (p1nb_dense Cn) hv ∧
        ∀ y, p1NGl stdCutoff a (p1NPre p1NLoc (p1NEta (p1nb_isStdNeck Cn) Cn.δ Cn.h0 Cn.hmono
          (p1nb_dense Cn) (p1neEu (p1nb_dense Cn) hv))) y =
            p1g42Tg l c uC a κ (p1g20Sec CC v) y := by
    intro a κ v haB haU hda hmar hT0 hT1
    obtain ⟨hvv, hvx, hNk, hvF, hTc, himg⟩ :=
      p1g43_pt Cn D.hEc D.hT1 hAs δs h0s hmonos GB hu hDu l c hρb hρs hm U Γ hΓ hUr'
        (α := fun _ => (a, κ)) (v := v) rfl (hBuΛ haU) haB haU (hρ1 _ hda) hmar hT0 hT1
    exact ⟨hvv, hvx, p1ne_proj (hD := p1nb_dense Cn) (p1nb_glueCharts Cn) (p1nb_sigDisc Cn)
      (hBp _ haB).1.1 (hBp _ haB).2 hNk hvv,
      fun y => p1ne_gl_vec (hD := p1nb_dense Cn) D.hT1 (hBp _ haB).1 hTc himg hvF hNk hvv y⟩
  -- along the sequence the vector is `η_n`
  have hseq : ∀ᶠ n in atTop, G ((as n, ks n), vs n) = (ps n).down.1.2 := by
    have hB' := ha.eventually (hBo.mem_nhds ha₀B)
    have hBu' := hw.eventually (hBuo.mem_nhds hw₀Bu)
    have hd' : ∀ᶠ n in atTop, dist ((as n, ks n) : ℂ × ℂ) (a₀, κ₁) < ε / 4 :=
      hw.eventually (Metric.ball_mem_nhds _ (by positivity))
    filter_upwards [hB', hBu', hd', hpn.eventually hmev, hT, haΛ, hTg] with n hnB hnU hnd hnm
      hnT hnΛ hnTg
    have hT0 : ncM_localAddition.ex ⟨uC (p1tsThi l (as n) (ks n) (pt 0)),
        p1g20Sec CC (vs n) (p1tsThi l (as n) (ks n) (pt 0))⟩ = p1Mob c (pt 0) :=
      (hnT _).symm.trans (p1g40_Tx_Ys D j (ps n) hnΛ.1 (Or.inl rfl))
    have hT1 : ncM_localAddition.ex ⟨uC (p1tsThi l (as n) (ks n) (pt 1)),
        p1g20Sec CC (vs n) (p1tsThi l (as n) (ks n) (pt 1))⟩ = p1Mob c (pt 1) :=
      (hnT _).symm.trans (p1g40_Tx_Ys D j (ps n) hnΛ.1 (Or.inr rfl))
    obtain ⟨hvv, hvx, hpr, hgl⟩ := hpt _ _ _ hnB hnU hnd hnm hT0 hT1
    have e := p1nfi_eu_eq (hσ := p1nb_sigDisc Cn) (hβ := isCutoff_stdCutoff) D.hT1 hnΛ.1
      (hmem n).1 hpr (hmem n).2.1 fun y => (hgl y).trans (hnTg y)
    apply Subtype.ext
    rw [hvx, e, show (p1g38X D j (ps n)).1.2 =
      p1nbIncl Cn D.hle (p1tuPt (p1t1In (ps n).down)).1.2 from rfl, p1nbIncl_val]
    rfl
  -- the limit of the vectors
  have hGc : ContinuousAt G ((a₀, κ₁), v₀) :=
    p1p17_continuousAt_V Cn D.hEc D.hT1 hAs δs h0s hmonos GB hu hDu gF gZ U Γ hBo hBuo hUf hΓ
      hΓf ha₀B hw₀Bu v₀
  have hGt : Tendsto (fun n => (ps n).down.1.2) atTop (𝓝 (G ((a₀, κ₁), v₀))) :=
    (hGc.tendsto.comp hpn).congr' (hseq.mono fun n hn => hn)
  have hGle : ‖G ((a₀, κ₁), v₀)‖ ≤ r'' :=
    le_of_tendsto (continuous_norm.tendsto _ |>.comp hGt) (Eventually.of_forall hxr)
  -- the marked point conditions at the limit
  have hlimk : ∀ k : Fin 3, (k = 0 ∨ k = 1) → ncM_localAddition.ex ⟨uC (p1tsThi l a₀ κ₁ (pt k)),
      p1g20Sec CC v₀ (p1tsThi l a₀ κ₁ (pt k))⟩ = p1Mob c (pt k) := by
    intro k hk'
    have hY : Tendsto (fun n => p1tsThi l (as n) (ks n) (pt k)) atTop
        (𝓝 (p1tsThi l a₀ κ₁ (pt k))) :=
      ((p1g44_continuousAt_thi l (α := fun w : ℂ × ℂ => w) continuousAt_id hw₀Λ (pt k) :
        ContinuousAt (fun w : ℂ × ℂ => p1tsThi l w.1 w.2 (pt k)) (a₀, κ₁)).tendsto.comp hw :)
    have hE : Tendsto (fun n => (ncM_localAddition.ex ⟨uC (p1tsThi l (as n) (ks n) (pt k)),
        p1g20Sec CC (vs n) (p1tsThi l (as n) (ks n) (pt k))⟩ : S2)) atTop
        (𝓝 (ncM_localAddition.ex ⟨uC (p1tsThi l a₀ κ₁ (pt k)),
          p1g20Sec CC v₀ (p1tsThi l a₀ κ₁ (pt k))⟩)) :=
      ((p1g30_continuous_ex₂ (C := CC)).tendsto (v₀, p1tsThi l a₀ κ₁ (pt k))).comp
        (hv.prodMk_nhds hY)
    refine tendsto_nhds_unique hE (tendsto_const_nhds.congr' ?_)
    filter_upwards [hT, haΛ] with n hnT hnΛ
    exact ((hnT _).symm.trans (p1g40_Tx_Ys D j (ps n) hnΛ.1 hk')).symm
  obtain ⟨hvv, hvx, hpr₀, hgl₀⟩ := hpt a₀ κ₁ v₀ ha₀B hw₀Bu (by rw [dist_self]; positivity)
    hmev.self_of_nhds (hlimk 0 (Or.inl rfl)) (hlimk 1 (Or.inr rfl))
  -- the point of the cut set
  have hE : (p1neEu (p1nb_dense Cn) hvv).1 ∈ ntEu Cn := by
    rw [← hvx]
    exact (G ((a₀, κ₁), v₀)).2
  have hy : ((a₀, p1neEu (p1nb_dense Cn) hvv) :
      ((ScBanach.const ℂ).prod (p1NEuSc (p1nb_isStdNeck Cn) Cn.δ Cn.h0 Cn.hmono
        (p1nb_dense Cn))) 0) ∈ p1NO (p1nb_isStdNeck Cn) Cn.δ Cn.h0 Cn.hmono (p1nb_dense Cn)
          (p1nb_glueCharts Cn) (p1nb_sigDisc Cn) Cn.hδ0 hβ (D.rT j) := by
    refine (mem_p1NO _ _ _ _ _ _ _ _ hβ).2 ⟨haA, hpr₀, ?_⟩
    have h2 := hGle
    rw [p1nb_norm_sub, hvx] at h2
    rw [p1nb_norm_sub]
    exact h2.trans_lt hr''
  have hz := p1tv_mem_O Cn hβ (κ₀ := κ₀) hκ hy haS haρ hE
  have hzx : p1nbIncl Cn D.hle (⟨_, hE⟩ : (ntEuSc Cn) 0) = p1neEu (p1nb_dense Cn) hvv :=
    Subtype.ext (p1nbIncl_val _ _ _)
  have hgl : ∀ y, p1NGl stdCutoff a₀ (p1NPre p1NLoc (p1NEta (p1nb_isStdNeck Cn) Cn.δ Cn.h0
      Cn.hmono (p1nb_dense Cn) (p1nbIncl Cn D.hle (⟨_, hE⟩ : (ntEuSc Cn) 0)))) y =
        p1g42Tg l c uC a₀ κ₁ (p1g20Sec CC v₀) y := fun y => by
    rw [hzx]
    exact hgl₀ y
  refine ⟨ULift.up ⟨_, hz⟩, ha₀, fun y => ?_⟩
  change p1g36Tx D.CT D.hle (D.lT j) (D.κT j) (D.cT j) (((κ₁ - κ₀, fun _ => a₀), ⟨_, hE⟩) : ET 0)
    y = _
  rw [p1g45_Tx_of D j _ hz ha₀ hgl y]
  change p1Mob c (p1g42Tg l c uC a₀ κ₁ (p1g20Sec CC v₀) (p1tsTh l a₀ (κ₀ + (κ₁ - κ₀)) y)) = _
  rw [add_sub_cancel, p1g42Tg_Th, p1Mob_p1MobInv]

end Core

section Fam

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **The reading of a represented object of `T_j` over `a ≠ 0`**: the map of the model is
the glued map, `ex(u, η) = T_q`. -/
theorem p1p17_T_read {C : P1ggCentre} (j : Fin nT) (q : (p1g2Psi D (.T j)).O)
    (ha0 : p1g2A D j q ≠ 0) {R : ℝ} {z : p1ggcO C.W R}
    (hz : p1ggcRep C R ((p1g2Psi D (.T j)).obj q).1 z) {η : Section E2 sphere3}
    (hc : IsContSection C.u η) (hr : IsRep η (C.blk z)) (y : S2) :
    ncM_localAddition.ex ⟨C.u y, η y⟩ = p1g38Tx D j q y := by
  rw [p1p12_rep_sph ((p1TripObjF_dom_ne (p1g38_lam D j q) (D.hRT j) (p1g38X D j q) ha0).trans
      (p1TripDomSaF_eq_sph _ _ (p1g38_lam D j q)))
    (p1TripObj_ne_dom_u (p1g38_lam D j q) (D.hRT j) (p1g38X D j q) ha0).2 _
    (p1Pt_p1tstW ha0 (p1to_half (p1g38X D j q)) (p1g38_lam D j q)) hz hc hr y]
  exact (p1g38_Tx_eq D j q ha0 y).symm

/-- **Inverse gluing at limits at the nodal points of `T_j`**: `P1p15InvLim` for every chart
`T_j`, with `ε` below `a₁/2`, `ntSpA1/2`, `ρ_j/2` and half the radius of a ball about
`κ_j + λ(o)` in `Λ_j`, and `r` halfway between `‖η(o)‖` and `r_j`.  The limit `z₀` in the model
at an arbitrary smooth centre `C'` is moved to a centre `u` built at the map of `z₀`
(`p1g6_exists_smooth_hemi`, `p1g26_exists_atlas`) by the change of centre `p1g10F`; there
`p1p17_inv_lim` gives a point `q` of `T_j` with glued map the map of `z₀`, which is then
represented at `z₀` (`p1g38_rep_T`). -/
theorem p1p17_invLim_T (j : Fin nT) :
    P1p15InvLim (p1g2Psi D (.T j)) (p1p15PT D j) (p1p15NuT D j) p1p15ZT := by
  intro o ho
  have hβ : IsCutoff stdCutoff := isCutoff_stdCutoff
  obtain ⟨hou, -⟩ := o.down.2
  obtain ⟨hoκ, hoO, -⟩ := (p1tuO_mem_iff D.CT hβ).1 hou
  obtain ⟨-, -, hor⟩ := (ntO_mem_iff D.CT hβ).1 hoO
  have hor' : ‖o.down.1.2‖ < D.rT j := hor
  have ho0 : o.down.1.1.2 p1nbJ = 0 := ho
  obtain ⟨ε₁, hε₁, hε₁Λ⟩ := Metric.isOpen_iff.1 (D.hΛo j) _ hoκ
  have hS := ntSpA1_pos D.CT
  have hρ := D.hρT j
  have hA := saA1_pos (p1nb_glueCharts D.CT)
  set ε := min (min (ε₁ / 2) (ntSpA1 D.CT / 2)) (min (D.ρT j / 2) (saA1 (p1nb_glueCharts D.CT) / 2))
    with hε
  have hε0 : 0 < ε := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  have hε1 : ε < ε₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hεS : ε < ntSpA1 D.CT := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hερ : ε < D.ρT j := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hεA : ε < saA1 (p1nb_glueCharts D.CT) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  refine ⟨ε, hε0, (‖o.down.1.2‖ + D.rT j) / 2, by
    change ‖o.down.1.2‖ < _; linarith, fun b hb hbZ => ?_⟩
  have hrT : (‖o.down.1.2‖ + D.rT j) / 2 < D.rT j := by linarith
  -- the parameters of the limit
  have hb' : dist b o.down.1.1 ≤ ε := hb
  rw [Prod.dist_eq] at hb'
  have hb2 : ‖b.2 p1nbJ‖ ≤ ε := by
    have h := dist_le_pi_dist b.2 o.down.1.1.2 p1nbJ
    rw [ho0, dist_zero_right] at h
    exact h.trans ((le_max_right _ _).trans hb')
  have hbκ : D.κT j + b.1 ∈ D.ΛT j := by
    refine hε₁Λ (Metric.mem_ball.2 ?_)
    rw [dist_add_left]
    exact ((le_max_left _ _).trans hb').trans_lt hε1
  have hb0 : b.2 p1nbJ ≠ 0 := hbZ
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
  have hT : ∀ᶠ n in atTop, ∀ y, p1g38Tx D j (ps n) y =
      ncM_localAddition.ex ⟨u y, p1g20Sec CC (F (z n).down.1) y⟩ := by
    filter_upwards [hball, hrep] with n hn hnr y
    have ha0 : p1g2A D j (ps n) ≠ 0 := p1g46_ne_of_rep D j (ps n) hnr
    obtain ⟨hcn, hrn⟩ := p1g20Sec_spec C' (z n).down.1
    rw [hsec _ hn y]
    exact (p1p17_T_read D j (ps n) ha0 hnr hcn hrn y).symm
  obtain ⟨q, hqa, hqT⟩ := p1p17_inv_lim D hAs D.CT.δ D.CT.h0 D.CT.hmono hu hDu j
    ((hFc.tendsto _).comp hzt) hπ hb0 (hb2.trans_lt hεS) (hb2.trans_lt hερ) (hb2.trans_lt hεA)
    hbκ hrT hν hT
  -- the point represents `α₀`
  have hT₀ : ∀ y, p1g38Tx D j q y = ncM_localAddition.ex ⟨C'.u y, ξ₀ y⟩ := fun y =>
    (hqT y).trans (hsec _ (by rw [sub_self, norm_zero, mul_zero]; exact hm₀.le) y)
  have hhx : ∀ y, p1g38Tx D j q y ∈ ncM_hemi (C'.u y) := fun y => by
    rw [hT₀ y]; exact p1g10_ex_mem_hemi _ _
  have heta : p1g6Eta C'.u (p1g38Tx D j q) = ξ₀ :=
    funext fun y => by
      change ncM_exInv (C'.u y) _ = _
      rw [hT₀ y]
      exact ncM_exInv_ex _ _
  have hrx : p1ggcRep C' R' ((p1g2Psi D (.T j)).obj q).1 z₀ :=
    p1g38_rep_T D j q hqa hhx (by rw [heta]; exact hc₀) (by rw [heta]; exact hr₀)
  exact ⟨q, p1ggc_rep_iso R' _ _ _ hrx hα₀⟩

end Fam

end GWMemoir
