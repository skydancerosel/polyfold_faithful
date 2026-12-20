import GWMemoir.P1Inp22

/-!
# The points `x_w(a)` of a ghost-bubble chart: continuity in `(w, a)` and the glued map `g_w`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the charts at a ghost
bubble, the splicing core `O`), Lemmas 3.14–3.17 (target composition by Möbius maps), for
Theorem 1.12 (three marked points, degree 1: compactness).

On a ghost-bubble chart `N_{s,j}` of a family `D` with the fit `NF : P1GBNFit D`, the vector
`V(w, a) = ζ_w + τ_w(c(a)) ∈ E_{u₀}` (`ζ_w` the target composition of `0` by `g_w = M_{P(w)}`,
`GWMemoir.p1intZ`, `τ_w` the ghost reading of `GWMemoir.P1Inp22`) and its splicing projection
give the point `x_w(a) = (a, π_a V(w, a))` (`p1inxX`).  It depends continuously on `(w, a)` at
every `(w₀, 0)` with `‖w₀‖ < mmRad` (`p1inx_continuousAt_X`), lies in `O_r` near `(w₀, 0)` when
`‖ζ_{w₀}‖ < r` (`p1inx_eventually_O`), and for `a ≠ 0` the glued map of its section is `g_w`
(`p1inx_gl_X`, from `GWMemoir.p1inw_gl_proj` and `GWMemoir.p1inx_gl`).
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
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {m₁ : ℝ} (hR : EtaGRad A m₁)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

open Classical in
/-- The tuple of blocks of `τ_w(c(a))` (`0` when `|c(a)| > 1`). -/
def p1inxTauV (w : Fin 4 → ℝ) (a : ℂ) : (blocks A δ h0 hmono) 0 :=
  if ‖nodeDef212_cc a‖ ≤ 1 then
    etaBlk δ h0 hmono hG hβ contDiff_p1inxPhi m₁ (nodeDef212_cc a) w
  else 0

include hR in
lemma p1inxTauV_mem (w : Fin 4 → ℝ) (a : ℂ) :
    p1inxTauV δ h0 hmono hG hβ (m₁ := m₁) w a ∈ p1NEu hA δ h0 hmono := by
  unfold p1inxTauV
  split_ifs with h
  · exact etaBlk_mem hA hG hβ contDiff_p1inxPhi hR h w
  · exact zero_mem _

/-- **The ghost reading `τ_w(c(a))` of `g_w`**, as an element of `E_{u₀}`. -/
def p1inxTau (w : Fin 4 → ℝ) (a : ℂ) : EU 0 :=
  ⟨p1inxTauV δ h0 hmono hG hβ (m₁ := m₁) w a, by
    rw [ScBanach.mem_levelSub]; exact p1inxTauV_mem hA δ h0 hmono hG hβ hR w a⟩

lemma p1inxTau_val {w : Fin 4 → ℝ} {a : ℂ} (h : ‖nodeDef212_cc a‖ ≤ 1) :
    (p1inxTau hA δ h0 hmono hD hG hβ hR w a).1 =
      etaBlk δ h0 hmono hG hβ contDiff_p1inxPhi m₁ (nodeDef212_cc a) w :=
  if_pos h

/-- The section of `τ_w(c(a))` is the ghost section `etaG β Φ m₁ c(a) w`. -/
lemma p1inxTau_eta {w : Fin 4 → ℝ} {a : ℂ} (h : ‖nodeDef212_cc a‖ ≤ 1) :
    p1NEta hA δ h0 hmono hD (p1inxTau hA δ h0 hmono hD hG hβ hR w a) =
      etaG β p1inxPhi m₁ (nodeDef212_cc a) w := by
  have hr := isRep_etaBlk (δ := δ) (h0 := h0) (hmono := hmono) hA hG hβ contDiff_p1inxPhi hR h w
  rw [← p1inxTau_val hA δ h0 hmono hD hG hβ hR h] at hr
  exact p1NEta_eq hA δ h0 hmono hD (isContSection_etaG hβ contDiff_p1inxPhi.continuous) hr

lemma p1inxTau_zero (w : Fin 4 → ℝ) : p1inxTau hA δ h0 hmono hD hG hβ hR w 0 = 0 := by
  apply Subtype.ext
  rw [p1inxTau_val hA δ h0 hmono hD hG hβ hR p1ce_norm_cc_le_one]
  simp only [nodeDef212_cc_zero]
  exact etaBlk_c_zero hG hβ contDiff_p1inxPhi m₁ w

/-- **`(w, a) ↦ τ_w(c(a))` is continuous** at every `(w₀, a₀)` with `|c(a₀)| < 1`, for
`δ₀ < 2π`. -/
lemma continuousAt_p1inxTau (hδ : δ 0 < 2 * Real.pi) {w₀ : Fin 4 → ℝ} {a₀ : ℂ}
    (ha₀ : ‖nodeDef212_cc a₀‖ < 1) :
    ContinuousAt (fun p : (Fin 4 → ℝ) × ℂ => p1inxTau hA δ h0 hmono hD hG hβ hR p.1 p.2)
      (w₀, a₀) := by
  have hcc : Continuous fun p : (Fin 4 → ℝ) × ℂ => nodeDef212_cc p.2 :=
    nodeDef212_continuous_cc.comp continuous_snd
  have hev : ∀ᶠ p in 𝓝 (w₀, a₀), ‖nodeDef212_cc (p : (Fin 4 → ℝ) × ℂ).2‖ ≤ 1 :=
    (continuous_norm.comp hcc).continuousAt.eventually_lt continuousAt_const ha₀ |>.mono
      fun _ h => h.le
  have hc := (continuous_etaBlk (δ := δ) (h0 := h0) (hmono := hmono) hG hβ contDiff_p1inxPhi m₁
    hδ).comp (hcc.prodMk continuous_fst)
  have key : ContinuousAt (fun p : (Fin 4 → ℝ) × ℂ =>
      (p1inxTau hA δ h0 hmono hD hG hβ hR p.1 p.2).1) (w₀, a₀) := by
    refine hc.continuousAt.congr ?_
    filter_upwards [hev] with p hp
    exact (p1inxTau_val hA δ h0 hmono hD hG hβ hR hp).symm
  rw [Metric.continuousAt_iff] at key ⊢
  intro ε hε
  obtain ⟨d, hd, h⟩ := key ε hε
  exact ⟨d, hd, fun {x} hx => h hx⟩

include hδ0 in
/-- The splicing projection is continuous at every `(0, v)`. -/
lemma p1inx_continuousAt_proj (v : EU 0) :
    ContinuousAt (fun p : (linFamDom EU) 0 => p1NProj hA δ h0 hmono hD hG hσ hβ p.1 p.2)
      ((0 : ℂ), v) := by
  have hU : IsOpen (linFamU EU (saA1 hG)) :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have hmem : ((0 : ℂ), v) ∈ linFamU EU (saA1 hG) := by
    change ‖(0 : ℂ)‖ < saA1 hG
    rw [norm_zero]; exact saA1_pos hG
  exact ((p1NProj_isScSmooth hA δ h0 hmono hD hG hσ hδ0 hβ 0).isSc0.continuousOn_base
    ).continuousAt (hU.mem_nhds hmem)

end Tau

/-! ## 2. The target composition in `E_{u₀}` of a family -/

section Z

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D)

set_option hygiene false in
local notation "EU" => p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN

lemma p1inxZ_mem {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad NF.C p1intFam) :
    p1intZ NF.C w ∈ ntEu NF.C := by
  have hrep := p1intZ_rep NF.C hw
  rw [NF.hE]
  exact (mem_p1NEu_iff (p1nb_isStdNeck NF.C) NF.C.δ NF.C.h0 NF.C.hmono).2
    ⟨p1intζ w, p1intζ_cont NF.C hw, p1intζ_match w, (p1nb_isRep_iff NF.C).1 hrep, p1intζ_one w⟩

open Classical in
/-- `ζ_w` in the blocks of the tree chart `NF.C` (`0` off `‖w‖ < mmRad`). -/
def p1inxZs (w : Fin 4 → ℝ) : (ntEuSc NF.C) 0 :=
  if h : ‖w‖ < mmRad NF.C p1intFam then
    ⟨p1intZ NF.C w, by rw [ScBanach.mem_levelSub]; exact p1inxZ_mem NF h⟩ else 0

lemma p1inxZs_of {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad NF.C p1intFam) :
    p1inxZs NF w = (⟨p1intZ NF.C w, by rw [ScBanach.mem_levelSub]; exact p1inxZ_mem NF hw⟩ :
      (ntEuSc NF.C) 0) := dif_pos hw

/-- **`ζ_w` as an element of `E_{u₀}`** of the atlas of `D`. -/
def p1inxZ (w : Fin 4 → ℝ) : EU 0 := (p1gb10ι NF 0).symm (p1inxZs NF w)

lemma p1inxZ_eta {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad NF.C p1intFam) :
    p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN (p1inxZ NF w) = p1intζ w := by
  have hk := p1bz_kEta NF (p1inxZ NF w)
  rw [p1inxZ, ContinuousLinearEquiv.apply_symm_apply] at hk
  rw [p1inxZ, hk, p1inxZs_of NF hw]
  exact ntKEta_eq NF.C (p1nb_isContSection_iff.2 (p1intζ_cont NF.C hw)) (p1intZ_rep NF.C hw)

lemma p1inxZ_norm {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad NF.C p1intFam) :
    ‖p1inxZ NF w‖ = ‖p1intZ NF.C w‖ := by
  rw [← p1bz_norm NF, p1inxZ, ContinuousLinearEquiv.apply_symm_apply, p1inxZs_of NF hw]
  rfl

lemma continuousAt_p1inxZs {w₀ : Fin 4 → ℝ} (hw₀ : ‖w₀‖ < mmRad NF.C p1intFam) :
    ContinuousAt (p1inxZs NF) w₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨d, hd, h⟩ := Metric.continuousAt_iff.1 (continuous_p1intZ NF.C).continuousAt ε hε
  refine ⟨min d (mmRad NF.C p1intFam - ‖w₀‖), lt_min hd (by linarith), fun {w} hw => ?_⟩
  have hw1 : dist w w₀ < d := hw.trans_le (min_le_left _ _)
  have hw2 : ‖w‖ < mmRad NF.C p1intFam := by
    have h1 : dist w w₀ < mmRad NF.C p1intFam - ‖w₀‖ := hw.trans_le (min_le_right _ _)
    have h2 := norm_le_norm_add_norm_sub' w w₀
    rw [dist_eq_norm] at h1
    linarith [norm_sub_rev w w₀]
  rw [p1inxZs_of NF hw2, p1inxZs_of NF hw₀]
  exact h hw1

lemma continuousAt_p1inxZ {w₀ : Fin 4 → ℝ} (hw₀ : ‖w₀‖ < mmRad NF.C p1intFam) :
    ContinuousAt (p1inxZ NF) w₀ :=
  (p1gb10ι NF 0).symm.continuous.continuousAt.comp (continuousAt_p1inxZs NF hw₀)

end Z

/-! ## 3. The points `x_w(a)` -/

section X

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D) {m₁ : ℝ}
  (hR : EtaGRad D.A m₁)

set_option hygiene false in
local notation "EU" => p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN

/-- **The vector `V(w, a) = ζ_w + τ_w(c(a))`.** -/
def p1inxV (p : (Fin 4 → ℝ) × ℂ) : EU 0 :=
  p1inxZ NF p.1 + p1inxTau D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG isCutoff_stdCutoff hR p.1 p.2

/-- **The point `x_w(a) = (a, π_a V(w, a))`.** -/
def p1inxX (p : (Fin 4 → ℝ) × ℂ) : ((ScBanach.const ℂ).prod EU) 0 :=
  (p.2, p1NProj D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ isCutoff_stdCutoff p.2
    (p1inxV NF hR p))

lemma p1inxV_zero (w : Fin 4 → ℝ) : p1inxV NF hR (w, 0) = p1inxZ NF w := by
  rw [p1inxV]
  simp only
  rw [p1inxTau_zero, add_zero]

lemma p1inxX_zero (w : Fin 4 → ℝ) : (p1inxX NF hR (w, 0)).2 = p1inxZ NF w := by
  change p1NProj _ _ _ _ _ _ _ _ 0 _ = _
  rw [p1NProj_zero, p1inxV_zero]

/-- The section of `V(w, a)` is `ζ_w + etaG β Φ m₁ c(a) w`. -/
lemma p1inxV_eta {p : (Fin 4 → ℝ) × ℂ} (hw : ‖p.1‖ < mmRad NF.C p1intFam)
    (ha : ‖nodeDef212_cc p.2‖ ≤ 1) :
    p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN (p1inxV NF hR p) =
      p1intζ p.1 + etaG stdCutoff p1inxPhi m₁ (nodeDef212_cc p.2) p.1 := by
  rw [p1inxV, p1ce_eta_add, p1inxZ_eta NF hw, p1inxTau_eta _ _ _ _ _ _ _ _ ha]

lemma continuousAt_p1inxV {w₀ : Fin 4 → ℝ} (hw₀ : ‖w₀‖ < mmRad NF.C p1intFam) :
    ContinuousAt (p1inxV NF hR) (w₀, 0) := by
  have h1 : ContinuousAt (fun p : (Fin 4 → ℝ) × ℂ => p1inxZ NF p.1) (w₀, 0) :=
    ContinuousAt.comp (g := p1inxZ NF) (f := Prod.fst) (x := (w₀, (0 : ℂ)))
      (continuousAt_p1inxZ NF hw₀) continuousAt_fst
  have h2 := continuousAt_p1inxTau D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG isCutoff_stdCutoff
    hR (D.CT.hδ 0) (w₀ := w₀) (a₀ := 0) (by rw [nodeDef212_cc_zero, norm_zero]; norm_num)
  exact h1.add h2

/-- **`(w, a) ↦ x_w(a)` is continuous at `(w₀, 0)`**, `‖w₀‖ < mmRad`. -/
theorem p1inx_continuousAt_X {w₀ : Fin 4 → ℝ} (hw₀ : ‖w₀‖ < mmRad NF.C p1intFam) :
    ContinuousAt (p1inxX NF hR) (w₀, 0) := by
  have hf : ContinuousAt (fun p : (Fin 4 → ℝ) × ℂ =>
      ((p.2, p1inxV NF hR p) : (linFamDom EU) 0)) (w₀, 0) :=
    continuousAt_snd.prodMk (continuousAt_p1inxV NF hR hw₀)
  have hP : ContinuousAt (fun p : (Fin 4 → ℝ) × ℂ =>
      p1NProj D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ isCutoff_stdCutoff p.2
        (p1inxV NF hR p)) (w₀, 0) :=
    ContinuousAt.comp (g := fun q : (linFamDom EU) 0 =>
      p1NProj D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ isCutoff_stdCutoff q.1 q.2)
      (f := fun p : (Fin 4 → ℝ) × ℂ => ((p.2, p1inxV NF hR p) : (linFamDom EU) 0))
      (p1inx_continuousAt_proj D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
        isCutoff_stdCutoff (p1inxV NF hR (w₀, 0))) hf
  exact continuousAt_snd.prodMk hP

/-- **Near `(w₀, 0)` the point `x_w(a)` lies in `O_r`** when `‖w₀‖ < mmRad` and
`‖ζ_{w₀}‖ < r`; then also `‖w‖ < mmRad`, `‖V(w, a)‖ < r` and `|c(a)| < 1/4`. -/
theorem p1inx_eventually_O {w₀ : Fin 4 → ℝ} (hw₀ : ‖w₀‖ < mmRad NF.C p1intFam) {r : ℝ}
    (hr : ‖p1intZ NF.C w₀‖ < r) :
    ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), p1inxX NF hR p ∈ p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG
        D.hσ D.CT.hδ0 isCutoff_stdCutoff r ∧ ‖p.1‖ < mmRad NF.C p1intFam ∧
      ‖p1inxV NF hR p‖ < r ∧ ‖p.2‖ < 1 / 2 := by
  have hX := (p1inx_continuousAt_X NF hR hw₀).snd
  have hV := continuousAt_p1inxV NF hR hw₀
  have hX0 : ‖(p1inxX NF hR (w₀, 0)).2‖ < r := by
    rw [p1inxX_zero, p1inxZ_norm NF hw₀]; exact hr
  have hV0 : ‖p1inxV NF hR (w₀, 0)‖ < r := by
    rw [p1inxV_zero, p1inxZ_norm NF hw₀]; exact hr
  have h1 : ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), ‖(p1inxX NF hR p).2‖ < r :=
    (continuous_norm.continuousAt.comp hX).eventually_lt continuousAt_const hX0
  have h2 : ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), ‖p1inxV NF hR p‖ < r :=
    (continuous_norm.continuousAt.comp hV).eventually_lt continuousAt_const hV0
  have h3 : ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), ‖(p : (Fin 4 → ℝ) × ℂ).1‖ < mmRad NF.C p1intFam :=
    (continuous_norm.comp continuous_fst).continuousAt.eventually_lt continuousAt_const hw₀
  have h4 : ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)),
      ‖(p : (Fin 4 → ℝ) × ℂ).2‖ < min (saA1 D.hG) (1 / 2) :=
    (continuous_norm.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
      (by simp only [Function.comp_apply, norm_zero]; exact lt_min (saA1_pos D.hG) (by norm_num))
  filter_upwards [h1, h2, h3, h4] with p hp1 hp2 hp3 hp4
  have ha1 : ‖p.2‖ < saA1 D.hG := hp4.trans_le (min_le_left _ _)
  refine ⟨(mem_p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
    isCutoff_stdCutoff).2 ⟨ha1, p1ce_proj_idem D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ
      isCutoff_stdCutoff ha1 _, hp1⟩, hp3, hp2, hp4.trans_le (min_le_right _ _)⟩

/-- **For `a ≠ 0` near `(w₀, 0)` the glued map of the section of `x_w(a)` is `g_w`**, when
`‖w₀‖ < mmRad`, `‖ζ_{w₀}‖ < r`, the sections of norm `< r` are admissible (`P1NGluFam`) and
`g_{w₀}(e₂) ∈ p1inxU`. -/
theorem p1inx_gl_X {w₀ : Fin 4 → ℝ} (hw₀ : ‖w₀‖ < mmRad NF.C p1intFam) {r : ℝ}
    (hr : ‖p1intZ NF.C w₀‖ < r)
    (hF : P1NGluFam D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN p1NLoc 1 (D.CT.δ 0) r)
    (hU : p1Mob (p1intP w₀) (pt 2) ∈ p1inxU) :
    ∀ᶠ p in 𝓝 (w₀, (0 : ℂ)), p1inxX NF hR p ∈ p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG
        D.hσ D.CT.hδ0 isCutoff_stdCutoff r ∧ ‖p.1‖ < mmRad NF.C p1intFam ∧ ‖p.2‖ < 1 / 2 ∧
      (p.2 ≠ 0 → p1NGl stdCutoff p.2 (p1NPre p1NLoc
        (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN (p1inxX NF hR p).2)) =
          p1Mob (p1intP p.1)) := by
  filter_upwards [p1inx_eventually_O NF hR hw₀ hr, p1inx_eventually_U hU] with p hp hUp
  obtain ⟨hO, hw, hV, ha⟩ := hp
  refine ⟨hO, hw, ha, fun ha0 => funext fun y => ?_⟩
  have hO' := (mem_p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
    isCutoff_stdCutoff).1 hO
  obtain ⟨ζ, hN⟩ := (hF _ hV).neck
  obtain ⟨ζ', hN'⟩ := (hF _ hO'.2.2).neck
  have hB := p1inw_gl_proj D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ isCutoff_stdCutoff
    D.h1 ha0 hO'.1 (p1inxV NF hR p) hN hN' y
  have hcc : ‖nodeDef212_cc p.2‖ ≤ 1 := by linarith [p1cpt_norm_cc_lt ha]
  change p1NGl stdCutoff p.2 (p1NPre p1NLoc (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN
    (p1NProj D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ isCutoff_stdCutoff p.2
      (p1inxV NF hR p)))) y = _
  rw [hB, p1inxV_eta NF hR hw hcc, nodeDef212_cc_of_ne ha0]
  exact p1inx_gl NF.C isCutoff_stdCutoff hR.two_le ha0 ha hw (hUp ha0) y

end X

end GWMemoir
