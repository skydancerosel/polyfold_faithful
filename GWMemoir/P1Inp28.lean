import GWMemoir.P1Inp27

/-!
# The points `x_w(κ, a)` of a chart at `D₁₂₃`: continuity, the set `O_T`, the glued map `g_w`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the charts at `D₁₂₃`:
`(κ, a, η) ↦ (S_a with three ghost points, M_c ∘ ⊕_a exp_{u₀}(η))`, the splicing core `O`),
Lemmas 3.14–3.17 (target composition by Möbius maps), for Theorem 1.12 (three marked points,
degree 1: compactness).

A chart `T_j` of a family `D` lives on the tree chart `C = D.CT` (sections in `E_c`, the
sections of `E_{u₀}` vanishing at `inl e₀`, `P1TripEc`).  For the Möbius maps
`g_w = M_{P'(w)}` fixing `e₀` and `e₁` (`GWMemoir.p1inuFamT`), the vector
`V(w, a) = ζ_w + τ_w(c(a))` of `E_{u₀}` (`ζ_w` the target composition of `0` by `g_w`, `τ_w` the
ghost reading of `Φ_T`, `GWMemoir.P1Inp27`) and its splicing projection give `x_w(a) =
(a, π_a V(w, a))` (`p1inyX`), a point of the set `O` of `twoSpheres`.  Its section vanishes at
`inl e₀` (the splicing projection does not change the section on the discs), so it lies in
`E_c` (`p1iny_X_ec`), and `(κ - κ_j, a, π_a V(w, a))` is a point of the set `O_T` of `T_j`
(`p1inyTZ`, **`p1iny_eventually_T`**), continuous in `(κ, w, a)` at every `(κ₁, w₀, 0)`
(**`p1iny_continuousAt_TZ`**).  For `a ≠ 0` the glued map of its section is `g_w`
(`p1iny_gl_X`, from `GWMemoir.p1inw_gl_proj` and `GWMemoir.p1iny_gl_T`).

## Main results

* `p1inyTau`, `p1inyTau_eta`, `continuousAt_p1inyTau`: the ghost reading `τ_w(c(a))` in `E_{u₀}`;
* `p1inyZ`, `p1inyZ_eta`, `continuousAt_p1inyZ`: `ζ_w` in `E_{u₀}` of the tree chart;
* `p1inyV`, `p1inyX`, **`p1iny_continuousAt_X`**, `p1iny_eventually_O`, **`p1iny_gl_X`**;
* **`p1iny_X_ec`**: the section part of `x_w(a)` lies in `E_c`;
* `p1inyE`, `p1inyTZ`, **`p1iny_eventually_T`**, **`p1iny_continuousAt_TZ`**: the point of `O_T`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

/-! ## 1. The ghost reading of `g_w` in `E_{u₀}` -/

section Tau

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) {β : ℝ → ℝ} (hβ : IsCutoff β) {m₁ : ℝ} (hR : EtaGRad A m₁)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

open Classical in
/-- The tuple of blocks of `τ_w(c(a))` for `Φ_T` (`0` when `|c(a)| > 1`). -/
def p1inyTauV (w : Fin 4 → ℝ) (a : ℂ) : (blocks A δ h0 hmono) 0 :=
  if ‖nodeDef212_cc a‖ ≤ 1 then
    etaBlk δ h0 hmono hG hβ contDiff_p1inyPhiT m₁ (nodeDef212_cc a) w
  else 0

include hR in
lemma p1inyTauV_mem (w : Fin 4 → ℝ) (a : ℂ) :
    p1inyTauV δ h0 hmono hG hβ (m₁ := m₁) w a ∈ p1NEu hA δ h0 hmono := by
  unfold p1inyTauV
  split_ifs with h
  · exact etaBlk_mem hA hG hβ contDiff_p1inyPhiT hR h w
  · exact zero_mem _

/-- **The ghost reading `τ_w(c(a))` of `g_w = M_{P'(w)}`**, as an element of `E_{u₀}`. -/
def p1inyTau (w : Fin 4 → ℝ) (a : ℂ) : EU 0 :=
  ⟨p1inyTauV δ h0 hmono hG hβ (m₁ := m₁) w a, by
    rw [ScBanach.mem_levelSub]; exact p1inyTauV_mem hA δ h0 hmono hG hβ hR w a⟩

lemma p1inyTau_val {w : Fin 4 → ℝ} {a : ℂ} (h : ‖nodeDef212_cc a‖ ≤ 1) :
    (p1inyTau hA δ h0 hmono hD hG hβ hR w a).1 =
      etaBlk δ h0 hmono hG hβ contDiff_p1inyPhiT m₁ (nodeDef212_cc a) w :=
  if_pos h

/-- The section of `τ_w(c(a))` is the ghost section `etaG β Φ_T m₁ c(a) w`. -/
lemma p1inyTau_eta {w : Fin 4 → ℝ} {a : ℂ} (h : ‖nodeDef212_cc a‖ ≤ 1) :
    p1NEta hA δ h0 hmono hD (p1inyTau hA δ h0 hmono hD hG hβ hR w a) =
      etaG β p1inyPhiT m₁ (nodeDef212_cc a) w := by
  have hr := isRep_etaBlk (δ := δ) (h0 := h0) (hmono := hmono) hA hG hβ contDiff_p1inyPhiT hR
    h w
  rw [← p1inyTau_val hA δ h0 hmono hD hG hβ hR h] at hr
  exact p1NEta_eq hA δ h0 hmono hD (isContSection_etaG hβ contDiff_p1inyPhiT.continuous) hr

lemma p1inyTau_zero (w : Fin 4 → ℝ) : p1inyTau hA δ h0 hmono hD hG hβ hR w 0 = 0 := by
  apply Subtype.ext
  rw [p1inyTau_val hA δ h0 hmono hD hG hβ hR p1ce_norm_cc_le_one]
  simp only [nodeDef212_cc_zero]
  exact etaBlk_c_zero hG hβ contDiff_p1inyPhiT m₁ w

/-- **`(w, a) ↦ τ_w(c(a))` is continuous** at every `(w₀, a₀)` with `|c(a₀)| < 1`, for
`δ₀ < 2π`. -/
lemma continuousAt_p1inyTau (hδ : δ 0 < 2 * Real.pi) {w₀ : Fin 4 → ℝ} {a₀ : ℂ}
    (ha₀ : ‖nodeDef212_cc a₀‖ < 1) :
    ContinuousAt (fun p : (Fin 4 → ℝ) × ℂ => p1inyTau hA δ h0 hmono hD hG hβ hR p.1 p.2)
      (w₀, a₀) := by
  have hcc : Continuous fun p : (Fin 4 → ℝ) × ℂ => nodeDef212_cc p.2 :=
    nodeDef212_continuous_cc.comp continuous_snd
  have hev : ∀ᶠ p in 𝓝 (w₀, a₀), ‖nodeDef212_cc (p : (Fin 4 → ℝ) × ℂ).2‖ ≤ 1 :=
    (continuous_norm.comp hcc).continuousAt.eventually_lt continuousAt_const ha₀ |>.mono
      fun _ h => h.le
  have hc := (continuous_etaBlk (δ := δ) (h0 := h0) (hmono := hmono) hG hβ contDiff_p1inyPhiT
    m₁ hδ).comp (hcc.prodMk continuous_fst)
  have key : ContinuousAt (fun p : (Fin 4 → ℝ) × ℂ =>
      (p1inyTau hA δ h0 hmono hD hG hβ hR p.1 p.2).1) (w₀, a₀) := by
    refine hc.continuousAt.congr ?_
    filter_upwards [hev] with p hp
    exact (p1inyTau_val hA δ h0 hmono hD hG hβ hR hp).symm
  rw [Metric.continuousAt_iff] at key ⊢
  intro ε hε
  obtain ⟨d, hd, h⟩ := key ε hε
  exact ⟨d, hd, fun {x} hx => h hx⟩

end Tau

/-! ## 2. The target composition in `E_{u₀}` of the tree chart -/

section Z

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) (hEc : P1TripEc C)

set_option hygiene false in
local notation "EU2" => p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)

open Classical in
/-- **`ζ_w` as an element of `E_{u₀}`** of the atlas `ntA2 C` (`0` off `‖w‖ < mmRad`). -/
def p1inyZ (w : Fin 4 → ℝ) : EU2 0 :=
  if h : ‖w‖ < mmRad C p1inuFamT then p1nbIncl C hle (p1inuEtaT C hEc h) else 0

lemma p1inyZ_of {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1inuFamT) :
    p1inyZ C hle hEc w = p1nbIncl C hle (p1inuEtaT C hEc hw) := dif_pos hw

lemma p1inyZ_eta {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1inuFamT) :
    p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1inyZ C hle hEc w) =
      p1inuζT w := by
  rw [p1inyZ_of C hle hEc hw]
  exact p1inuEtaT_eta C hle hEc hw

lemma p1inyZ_norm {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1inuFamT) :
    ‖p1inyZ C hle hEc w‖ = ‖p1inuZT C w‖ := by
  rw [p1inyZ_of C hle hEc hw, p1nb_norm_incl]
  rfl

lemma continuousAt_p1inyZ {w₀ : Fin 4 → ℝ} (hw₀ : ‖w₀‖ < mmRad C p1inuFamT) :
    ContinuousAt (p1inyZ C hle hEc) w₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨d, hd, h⟩ := Metric.continuousAt_iff.1 (continuous_p1inuZT C).continuousAt ε hε
  refine ⟨min d (mmRad C p1inuFamT - ‖w₀‖), lt_min hd (by linarith), fun {w} hw => ?_⟩
  have hw1 : dist w w₀ < d := hw.trans_le (min_le_left _ _)
  have hw2 : ‖w‖ < mmRad C p1inuFamT := by
    have h1 : dist w w₀ < mmRad C p1inuFamT - ‖w₀‖ := hw.trans_le (min_le_right _ _)
    have h2 := norm_le_norm_add_norm_sub' w w₀
    rw [dist_eq_norm] at h1
    linarith [norm_sub_rev w w₀]
  rw [p1inyZ_of C hle hEc hw2, p1inyZ_of C hle hEc hw₀]
  exact h hw1

end Z

/-! ## 3. The points `x_w(a)` -/

section X

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {m₁ : ℝ}
  (hR : EtaGRad (ntA2 D.CT) m₁)

set_option hygiene false in
local notation "EU2" => p1NEuSc (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono
  (p1nb_dense D.CT)

set_option hygiene false in
local notation "PR" => p1NProj (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono
  (p1nb_dense D.CT) (p1nb_glueCharts D.CT) (p1nb_sigDisc D.CT) isCutoff_stdCutoff

set_option hygiene false in
local notation "ETA" => p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)

set_option hygiene false in
local notation "OT" => p1NO (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)
  (p1nb_glueCharts D.CT) (p1nb_sigDisc D.CT) D.CT.hδ0 isCutoff_stdCutoff

/-- **The vector `V(w, a) = ζ_w + τ_w(c(a))`** of `E_{u₀}` of the tree chart of `D`. -/
def p1inyV (p : (Fin 4 → ℝ) × ℂ) : EU2 0 :=
  p1inyZ D.CT D.hle D.hEc p.1 + p1inyTau (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono
    (p1nb_dense D.CT) (p1nb_glueCharts D.CT) isCutoff_stdCutoff hR p.1 p.2

/-- **The point `x_w(a) = (a, π_a V(w, a))`** of the set `O` of `twoSpheres`. -/
def p1inyX (p : (Fin 4 → ℝ) × ℂ) : ((ScBanach.const ℂ).prod EU2) 0 :=
  (p.2, PR p.2 (p1inyV hR p))

lemma p1inyV_zero (w : Fin 4 → ℝ) : p1inyV hR (w, 0) = p1inyZ D.CT D.hle D.hEc w := by
  rw [p1inyV]
  simp only
  rw [p1inyTau_zero, add_zero]

lemma p1inyX_zero (w : Fin 4 → ℝ) : (p1inyX hR (w, 0)).2 = p1inyZ D.CT D.hle D.hEc w := by
  change PR 0 _ = _
  rw [p1NProj_zero, p1inyV_zero]

/-- The section of `V(w, a)` is `ζ_w + etaG β Φ_T m₁ c(a) w`. -/
lemma p1inyV_eta {p : (Fin 4 → ℝ) × ℂ} (hw : ‖p.1‖ < mmRad D.CT p1inuFamT)
    (ha : ‖nodeDef212_cc p.2‖ ≤ 1) :
    ETA (p1inyV hR p) = p1inuζT p.1 + etaG stdCutoff p1inyPhiT m₁ (nodeDef212_cc p.2) p.1 := by
  rw [p1inyV, p1ce_eta_add, p1inyZ_eta D.CT D.hle D.hEc hw, p1inyTau_eta _ _ _ _ _ _ _ _ ha]

lemma continuousAt_p1inyV {w₀ : Fin 4 → ℝ} (hw₀ : ‖w₀‖ < mmRad D.CT p1inuFamT) :
    ContinuousAt (p1inyV hR) (w₀, 0) := by
  have h1 : ContinuousAt (fun p : (Fin 4 → ℝ) × ℂ => p1inyZ D.CT D.hle D.hEc p.1) (w₀, 0) :=
    ContinuousAt.comp (g := p1inyZ D.CT D.hle D.hEc) (f := Prod.fst) (x := (w₀, (0 : ℂ)))
      (continuousAt_p1inyZ D.CT D.hle D.hEc hw₀) continuousAt_fst
  have h2 := continuousAt_p1inyTau (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono
    (p1nb_dense D.CT) (p1nb_glueCharts D.CT) isCutoff_stdCutoff hR (D.CT.hδ 0) (w₀ := w₀)
    (a₀ := 0) (by rw [nodeDef212_cc_zero, norm_zero]; norm_num)
  exact h1.add h2

/-- **`(w, a) ↦ x_w(a)` is continuous at `(w₀, 0)`**, `‖w₀‖ < mmRad`. -/
theorem p1iny_continuousAt_X {w₀ : Fin 4 → ℝ} (hw₀ : ‖w₀‖ < mmRad D.CT p1inuFamT) :
    ContinuousAt (p1inyX hR) (w₀, 0) := by
  have hf : ContinuousAt (fun p : (Fin 4 → ℝ) × ℂ =>
      ((p.2, p1inyV hR p) : (linFamDom EU2) 0)) (w₀, 0) :=
    continuousAt_snd.prodMk (continuousAt_p1inyV hR hw₀)
  have hP : ContinuousAt (fun p : (Fin 4 → ℝ) × ℂ => PR p.2 (p1inyV hR p)) (w₀, 0) :=
    ContinuousAt.comp (g := fun q : (linFamDom EU2) 0 => PR q.1 q.2)
      (f := fun p : (Fin 4 → ℝ) × ℂ => ((p.2, p1inyV hR p) : (linFamDom EU2) 0))
      (p1inx_continuousAt_proj (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono
        (p1nb_dense D.CT) (p1nb_glueCharts D.CT) (p1nb_sigDisc D.CT) D.CT.hδ0
        isCutoff_stdCutoff (p1inyV hR (w₀, 0))) hf
  exact continuousAt_snd.prodMk hP

/-- **Near `(w₀, 0)` the point `x_w(a)` lies in `O_r`** when `‖w₀‖ < mmRad` and
`‖ζ_{w₀}‖ < r`; then also `‖w‖ < mmRad`, `‖V(w, a)‖ < r`, `|a| < 1/2` and `|a| < a₁` of the
tree chart. -/
theorem p1iny_eventually_O {w₀ : Fin 4 → ℝ} (hw₀ : ‖w₀‖ < mmRad D.CT p1inuFamT) {r : ℝ}
    (hr : ‖p1inuZT D.CT w₀‖ < r) :
    ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), p1inyX hR p ∈ OT r ∧ ‖p.1‖ < mmRad D.CT p1inuFamT ∧
      ‖p1inyV hR p‖ < r ∧ ‖p.2‖ < 1 / 2 ∧ ‖p.2‖ < ntSpA1 D.CT := by
  have hX := (p1iny_continuousAt_X hR hw₀).snd
  have hV := continuousAt_p1inyV hR hw₀
  have hX0 : ‖(p1inyX hR (w₀, 0)).2‖ < r := by
    rw [p1inyX_zero, p1inyZ_norm D.CT D.hle D.hEc hw₀]; exact hr
  have hV0 : ‖p1inyV hR (w₀, 0)‖ < r := by
    rw [p1inyV_zero, p1inyZ_norm D.CT D.hle D.hEc hw₀]; exact hr
  have h1 : ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), ‖(p1inyX hR p).2‖ < r :=
    (continuous_norm.continuousAt.comp hX).eventually_lt continuousAt_const hX0
  have h2 : ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), ‖p1inyV hR p‖ < r :=
    (continuous_norm.continuousAt.comp hV).eventually_lt continuousAt_const hV0
  have h3 : ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), ‖(p : (Fin 4 → ℝ) × ℂ).1‖ < mmRad D.CT p1inuFamT :=
    (continuous_norm.comp continuous_fst).continuousAt.eventually_lt continuousAt_const hw₀
  have h4 : ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), ‖(p : (Fin 4 → ℝ) × ℂ).2‖ <
      min (min (saA1 (p1nb_glueCharts D.CT)) (1 / 2)) (ntSpA1 D.CT) :=
    (continuous_norm.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
      (by
        simp only [Function.comp_apply, norm_zero]
        exact lt_min (lt_min (saA1_pos _) (by norm_num)) (ntSpA1_pos D.CT))
  filter_upwards [h1, h2, h3, h4] with p hp1 hp2 hp3 hp4
  have ha1 : ‖p.2‖ < saA1 (p1nb_glueCharts D.CT) :=
    hp4.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨(mem_p1NO _ _ _ _ _ _ _ _ isCutoff_stdCutoff).2 ⟨ha1, p1ce_proj_idem _ _ _ _ _ _ _
      isCutoff_stdCutoff ha1 _, hp1⟩, hp3, hp2,
    hp4.trans_le ((min_le_left _ _).trans (min_le_right _ _)), hp4.trans_le (min_le_right _ _)⟩

/-- **For `a ≠ 0` near `(w₀, 0)` the glued map of the section of `x_w(a)` is `g_w`**, when
`‖w₀‖ < mmRad`, `‖ζ_{w₀}‖ < r`, the sections of norm `< r` are admissible (`P1NGluFam`) and
`g_{w₀}(e₂) ∈ p1inxU`. -/
theorem p1iny_gl_X {w₀ : Fin 4 → ℝ} (hw₀ : ‖w₀‖ < mmRad D.CT p1inuFamT) {r : ℝ}
    (hr : ‖p1inuZT D.CT w₀‖ < r)
    (hF : P1NGluFam (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT) p1NLoc 1
      (D.CT.δ 0) r)
    (hU : p1Mob (p1inuPT w₀) (pt 2) ∈ p1inxU) :
    ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), p1inyX hR p ∈ OT r ∧ ‖p.1‖ < mmRad D.CT p1inuFamT ∧
      ‖p.2‖ < 1 / 2 ∧ ‖p.2‖ < ntSpA1 D.CT ∧
      (p.2 ≠ 0 → p1NGl stdCutoff p.2 (p1NPre p1NLoc (ETA (p1inyX hR p).2)) =
          p1Mob (p1inuPT p.1)) := by
  filter_upwards [p1iny_eventually_O hR hw₀ hr,
    p1iny_eventually_U p1inuPT contMDiff_p1inuPT hU] with p hp hUp
  obtain ⟨hO, hw, hV, ha, haS⟩ := hp
  refine ⟨hO, hw, ha, haS, fun ha0 => funext fun y => ?_⟩
  have hO' := (mem_p1NO _ _ _ _ _ _ _ _ isCutoff_stdCutoff).1 hO
  obtain ⟨ζ, hN⟩ := (hF _ hV).neck
  obtain ⟨ζ', hN'⟩ := (hF _ hO'.2.2).neck
  have hB := p1inw_gl_proj (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)
    (p1nb_glueCharts D.CT) (p1nb_sigDisc D.CT) isCutoff_stdCutoff D.hT1 ha0 hO'.1
    (p1inyV hR p) hN hN' y
  have hcc : ‖nodeDef212_cc p.2‖ ≤ 1 := by linarith [p1cpt_norm_cc_lt ha]
  change p1NGl stdCutoff p.2 (p1NPre p1NLoc (ETA (PR p.2 (p1inyV hR p)))) y = _
  rw [hB, p1inyV_eta hR hw hcc, nodeDef212_cc_of_ne ha0]
  exact p1iny_gl_T D.CT isCutoff_stdCutoff hR.two_le ha0 ha hw (hUp ha0) y

/-- **The section part of `x_w(a)` lies in `E_c`**, for `‖w‖ < mmRad` and `|a| < 1/2`: its
section vanishes at `inl e₀` (on the discs the splicing projection does not change the
section, and `ζ_w(inl e₀) = 0` since `g_w(e₀) = e₀`). -/
theorem p1iny_X_ec {p : (Fin 4 → ℝ) × ℂ} (hw : ‖p.1‖ < mmRad D.CT p1inuFamT)
    (ha : ‖p.2‖ < 1 / 2) : (p1inyX hR p).2.1 ∈ ntEu D.CT := by
  have hs0 : ∀ j, 0 ≤ (ntA2 D.CT).s0 j := fun j => by rw [D.hT1 j]; norm_num
  have hcc : ‖nodeDef212_cc p.2‖ ≤ 1 := by linarith [p1cpt_norm_cc_lt ha]
  obtain ⟨i, hi⟩ := p1ce_inDisc (p1nb_isStdNeck D.CT) hs0 (x := Sum.inl (pt 0)) (Or.inl rfl)
    p1ce_norm_chi_pt0
  have hsp := p1NEta_spec (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)
    (p1inyX hR p).2
  refine D.hEc _ (p1NEuSc_mem _ _ _ _ _ _) ⟨_, hsp.1, hsp.2.2.1, ?_⟩
  change ETA (PR p.2 (p1inyV hR p)) (Sum.inl (pt 0)) = 0
  rw [p1ce_eta_proj_disc _ _ _ _ _ _ _ _ p.2 _ i hi, p1inyV_eta hR hw hcc]
  change p1inuζT p.1 (Sum.inl (pt 0)) + 0 = 0
  rw [p1inuζT_zero, add_zero]

/-! ## 4. The point of `O_T` -/

open Classical in
/-- **The section part of `x_w(a)` in `E_c`** (`0` when it is not in `E_c`). -/
def p1inyE (p : (Fin 4 → ℝ) × ℂ) : (ntEuSc D.CT) 0 :=
  if h : (p1inyX hR p).2.1 ∈ ntEu D.CT then ⟨(p1inyX hR p).2.1, h⟩ else 0

lemma p1inyE_val {p : (Fin 4 → ℝ) × ℂ} (h : (p1inyX hR p).2.1 ∈ ntEu D.CT) :
    (p1inyE hR p).1 = (p1inyX hR p).2.1 := by
  unfold p1inyE
  exact congrArg Subtype.val (dif_pos h)

/-- `E_c` read back in `E_{u₀}` gives the section part of `x_w(a)`. -/
lemma p1inyE_incl {p : (Fin 4 → ℝ) × ℂ} (h : (p1inyX hR p).2.1 ∈ ntEu D.CT) :
    p1nbIncl D.CT D.hle (p1inyE hR p) = (p1inyX hR p).2 :=
  Subtype.ext ((p1nbIncl_val D.CT D.hle _).trans (p1inyE_val hR h))

/-- **The point `(κ - κ₀, a, π_a V(w, a))`** of `(ℂ × ℂ^1) ⊕ E_c`, for `q = (κ, w, a)`. -/
def p1inyTZ (κ₀ : ℂ) (q : ℂ × (Fin 4 → ℝ) × ℂ) :
    (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc D.CT)) 0 :=
  ((q.1 - κ₀, fun _ => q.2.2), p1inyE hR q.2)

/-- **Near `(w₀, 0)` the section part of `x_w(a)` is continuous in `E_c`.** -/
lemma p1iny_continuousAt_E {w₀ : Fin 4 → ℝ} (hw₀ : ‖w₀‖ < mmRad D.CT p1inuFamT) :
    ContinuousAt (p1inyE hR) (w₀, 0) := by
  have hX := (p1iny_continuousAt_X hR hw₀).snd
  have hev : ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), (p1inyX hR p).2.1 ∈ ntEu D.CT := by
    have h3 : ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), ‖(p : (Fin 4 → ℝ) × ℂ).1‖ < mmRad D.CT p1inuFamT :=
      (continuous_norm.comp continuous_fst).continuousAt.eventually_lt continuousAt_const hw₀
    have h4 : ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), ‖(p : (Fin 4 → ℝ) × ℂ).2‖ < 1 / 2 :=
      (continuous_norm.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
        (by simp only [Function.comp_apply, norm_zero]; norm_num)
    filter_upwards [h3, h4] with p hp3 hp4
    exact p1iny_X_ec hR hp3 hp4
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨d, hd, h⟩ := Metric.continuousAt_iff.1 hX ε hε
  obtain ⟨d', hd', h'⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min d d', lt_min hd hd', fun {p} hp => ?_⟩
  have h1 := h (hp.trans_le (min_le_left _ _))
  have hp' : (p1inyX hR p).2.1 ∈ ntEu D.CT := h' (hp.trans_le (min_le_right _ _))
  have hp0 : (p1inyX hR (w₀, 0)).2.1 ∈ ntEu D.CT := h' (by rw [dist_self]; exact hd')
  rw [dist_eq_norm, p1nb_norm_sub (nt_isScSubspace_Eu D.CT)]
  rw [dist_eq_norm, p1nb_norm_sub] at h1
  change ‖(p1inyE hR p).1 - (p1inyE hR (w₀, 0)).1‖ < ε
  rw [p1inyE_val hR hp', p1inyE_val hR hp0]
  exact h1

/-- **`(κ, w, a) ↦ (κ - κ₀, a, π_a V(w, a))` is continuous at `(κ₁, w₀, 0)`.** -/
theorem p1iny_continuousAt_TZ (κ₀ κ₁ : ℂ) {w₀ : Fin 4 → ℝ}
    (hw₀ : ‖w₀‖ < mmRad D.CT p1inuFamT) :
    ContinuousAt (p1inyTZ hR κ₀) (κ₁, w₀, 0) := by
  have hE : ContinuousAt (fun q : ℂ × (Fin 4 → ℝ) × ℂ => p1inyE hR q.2) (κ₁, w₀, 0) :=
    ContinuousAt.comp (g := p1inyE hR) (f := Prod.snd) (x := (κ₁, w₀, (0 : ℂ)))
      (p1iny_continuousAt_E hR hw₀) continuousAt_snd
  have hk : Continuous fun q : ℂ × (Fin 4 → ℝ) × ℂ =>
      ((q.1 - κ₀, fun _ => q.2.2) : ℂ × (Fin sphTree2.k → ℂ)) :=
    (continuous_fst.sub continuous_const).prodMk
      (continuous_pi fun _ => continuous_snd.comp continuous_snd)
  exact hk.continuousAt.prodMk hE

end X

/-! ## 5. The point of the chart `T_j` -/

section TPt

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {m₁ : ℝ}
  (hR : EtaGRad (ntA2 D.CT) m₁)

set_option hygiene false in
local notation "ETA" => p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)

/-- **Near `(κ₁, w₀, 0)` the point `(κ - κ_j, a, π_a V(w, a))` lies in the set of `T_j`**, for
`κ₁ ∈ Λ_j`, `‖w₀‖ < mmRad`, `‖ζ_{w₀}‖ < r_j` and `g_{w₀}(e₂) ∈ p1inxU`; there `‖w‖ < mmRad`,
`|a| < 1/2`, the section part is `x_w(a)`, and for `a ≠ 0` the glued map of its section is
`g_w`. -/
theorem p1iny_eventually_T (j : Fin nT) {κ₁ : ℂ} (hκ₁ : κ₁ ∈ D.ΛT j) {w₀ : Fin 4 → ℝ}
    (hw₀ : ‖w₀‖ < mmRad D.CT p1inuFamT) (hr : ‖p1inuZT D.CT w₀‖ < D.rT j)
    (hU : p1Mob (p1inuPT w₀) (pt 2) ∈ p1inxU) :
    ∀ᶠ q in 𝓝 (κ₁, w₀, (0 : ℂ)), p1inyTZ hR (D.κT j) q ∈
        p1t1O D.CT isCutoff_stdCutoff (D.ΛT j) (D.κT j) (D.rT j) (D.ρT j) ∧
      ‖q.2.1‖ < mmRad D.CT p1inuFamT ∧ ‖q.2.2‖ < 1 / 2 ∧
      p1nbIncl D.CT D.hle (p1inyE hR q.2) = (p1inyX hR q.2).2 ∧
      (q.2.2 ≠ 0 → p1NGl stdCutoff q.2.2 (p1NPre p1NLoc (ETA (p1inyX hR q.2).2)) =
          p1Mob (p1inuPT q.2.1)) := by
  have hX := p1iny_gl_X hR hw₀ hr (D.hRT j).glu hU
  have hX' := (continuous_snd.tendsto (κ₁, w₀, (0 : ℂ))).eventually hX
  have hk : ∀ᶠ q in 𝓝 (κ₁, w₀, (0 : ℂ)), (q : ℂ × (Fin 4 → ℝ) × ℂ).1 ∈ D.ΛT j :=
    continuous_fst.continuousAt.preimage_mem_nhds ((D.hΛo j).mem_nhds hκ₁)
  have hρ : ∀ᶠ q in 𝓝 (κ₁, w₀, (0 : ℂ)),
      ‖(q : ℂ × (Fin 4 → ℝ) × ℂ).2.2‖ < min (D.ρT j) (saA1 (p1nb_glueCharts D.CT)) :=
    (continuous_norm.comp (continuous_snd.comp continuous_snd)).continuousAt.eventually_lt
      continuousAt_const (by
        simp only [Function.comp_apply, norm_zero]
        exact lt_min (D.hρT j) (saA1_pos _))
  filter_upwards [hX', hk, hρ] with q hq hqk hqρ
  obtain ⟨hO, hw, ha, haS, hgl⟩ := hq
  have hEc := p1iny_X_ec hR hw ha
  have hinc := p1inyE_incl hR hEc
  have hn1 : ‖(fun _ => q.2.2 : Fin sphTree2.k → ℂ)‖ = ‖q.2.2‖ := by
    have : Nonempty (Fin sphTree2.k) := ⟨p1nbJ⟩
    exact pi_norm_const _
  refine ⟨⟨(p1tuO_mem_iff D.CT isCutoff_stdCutoff).2 ⟨?_, ?_, ?_⟩, ?_⟩, hw, ha, hinc, hgl⟩
  · change D.κT j + (q.1 - D.κT j) ∈ D.ΛT j
    rw [add_sub_cancel]; exact hqk
  · have hm := p1nb_mem_ntO D.CT isCutoff_stdCutoff hO haS hEc
    have e : p1inyE hR q.2 = ⟨(p1inyX hR q.2).2.1, hEc⟩ := by
      unfold p1inyE
      exact dif_pos hEc
    change ((fun _ => q.2.2 : Fin sphTree2.k → ℂ), p1inyE hR q.2) ∈
      ntO D.CT isCutoff_stdCutoff (D.rT j)
    rw [e]
    exact hm
  · change ‖(fun _ => q.2.2 : Fin sphTree2.k → ℂ)‖ < _
    rw [hn1]; exact hqρ.trans_le (min_le_right _ _)
  · change ‖(fun _ => q.2.2 : Fin sphTree2.k → ℂ)‖ < _
    rw [hn1]; exact hqρ.trans_le (min_le_left _ _)

end TPt

end GWMemoir
