import GWMemoir.P1CptEtaC
import GWMemoir.P1CornerEv
import GWMemoir.P1CptCorner

/-!
# Configurations near `D₁₂₃` as marked values of corner chart objects

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, toward Gromov
compactness for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the corner charts `p1CornerUnif` of
`GWMemoir.P1CornerUnif`, on the chain `chain3` (main sphere `A`, ghosts `B`, `C`), and the
inversion `p1cpt_C_invert` of `GWMemoir.P1CptInv`.

For the gluing parameters `a = (a₁, a₂)` put `c_i = c(a_i)` (`nodeDef212_cc`) and let
`τ(a) ∈ E_c` be the two-neck ghost reading `p1cecBlk` of `F(w) = φ(χ⁻¹ w)`
(`φ = extChartAt e₂`, `GWMemoir.P1CptEtaC`).  The point `x(a) = (a, π_a τ(a))` of
`(ℂ × ℂ) ⊕ E_c` lies in the set `O_C = p1cuO C β r` of the corner chart for small `|a|`, and
the values of its object at the marked points `z_i = e₀ ∈ C`, `z_j = e₁ ∈ C`, `z_k = e₀ ∈ B` are
`M_κ(χ⁻¹(c₁ c₂))`, `M_κ(χ⁻¹(-i c₁ c₂))`, `M_κ(χ⁻¹ c₁)`: these points lie in discs, where the
splicing `π_a` does not change the section and the section is `F(c₁ c₂ σ) - F(0)` on `C`,
`F(c₁ σ) - F(0)` on `B`.  With the targets of `p1cpt_C_invert` this gives the corner statement.

## Main results

* `p1cecF`, `p1cec_ex_F`: the map `F` and `exp_{e₂}(F(w)) = χ⁻¹ w` for `2|w| < 1`;
* `p1cec_inDisc`: the points of the ghosts with `|χ| = 1` lie in discs of the chart;
* `p1cec_proj_disc`: on the discs the splicing projection does not change the section;
* `p1cecTau`, `p1cecTau_sec`, `continuousAt_p1cecTau`: `τ(a)` in `E_c`, its section, and
  continuity at `a = 0` (for `a₂ = 0` or `a₁ = 0` the blocks are those of `c₂ = 0`, `c₁ = 0`);
* `p1cecX`, **`p1cec_mem_O`**: `x(a) ∈ O_C` for `|a| < ε`;
* **`p1cec_ev`**: the evaluation `p1cEv C κ τ (x(a))` at the label `l` is
  `M_κ(χ⁻¹(p1cecTgt c₁ c₂ (τ l)))`;
* **`p1cec_corner`**: for every `r > 0` there is `ε > 0` such that every configuration `p` in
  `P1cptCCov s ε m` is the tuple of marked values of an object `z` of the corner chart with
  labelling `p1cdTau m`, centre `κ = p1cptCm s (p1cptCP m p)` and radius `r` (for every `hR`,
  `hD`), with gluing parameters `z.1 = p1cptCA s (p1cptCP m p)`;
* **`p1cec_corner_witness`**: a chart, and for every `κ` and cut-off `β` a radius `r` with
  `P1coRad C κ r`, `P1csgRad C r`, for which the corner statement holds.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open SobAlg Neck

/-! ## 1. The map `F(w) = φ(χ⁻¹ w)` and the values at the marked points -/

section Values

/-- **The map** `F(w) = φ(χ⁻¹ w)`, `φ = extChartAt e₂`. -/
def p1cecF (w : ℂ) : E2 := p1cePhi ((0 : ℝ), w)

lemma contDiff_p1cecF : ContDiff ℝ ∞ p1cecF :=
  contDiff_p1cePhi.comp (contDiff_const.prodMk contDiff_id)

lemma p1cecF_zero : p1cecF 0 = 0 := p1cePhi_zero 0

/-- `exp_{e₂}(F(w)) = χ⁻¹ w` for `2|w| < 1`. -/
lemma p1cec_ex_F {w : ℂ} (hw : 2 * ‖w‖ < 1) :
    p1NLoc.ex ⟨(pt 2 : S2), p1cecF w⟩ = nodeU_chart.symm w :=
  p1ce_ex_phi hw

lemma p1cec_pt_ne {i : Fin 3} (hi : i ≠ 2) (b : Bool) : (pt i : S2) ≠ ntSignPt b := fun h => by
  have h2 := ntSignPt_coe2 b
  rw [← h, nt_pt_coe2 hi] at h2
  cases b <;> simp at h2

variable {β : ℝ → ℝ} {F : ℂ → E2} {m₁ : ℝ}

/-- **The value on `B` at a point with `|σ| = 1`**: `F(c₁ σ) - F(0)`. -/
lemma p1cecSec_B_val (hβ : IsCutoff β) (hm : 2 ≤ m₁) {c₁ : ℂ} (c₂ : ℂ) (hc₁ : ‖c₁‖ ≤ 1)
    {z : S2} (hz : z ≠ pt 2) (hs : ‖sig z‖ = 1) :
    p1cecSec β F m₁ c₁ c₂ (NTSph.comp chain3.k 1 z) = F (c₁ * sig z) - F 0 := by
  have hcw : etaCw β (ntM m₁ c₁) (sig z) = 1 := etaCw_eq_one hβ (by
    rw [hs, Real.log_one, zero_div]; linarith [ntM_ge (m₁ := m₁) hc₁])
  rw [p1cecSec_comp1, p1cecB, p1cecIn_eq_one hβ hs.ge, one_smul, etaGv_of_ne hz, hcw, one_smul]
  rfl

/-- **The value on `C` at a point with `|σ| = 1`**: `F(c₁ c₂ σ) - F(0)`. -/
lemma p1cecSec_C_val (hβ : IsCutoff β) (hm : 2 ≤ m₁) (c₁ : ℂ) {c₂ : ℂ} (hc₂ : ‖c₂‖ ≤ 1)
    {z : S2} (hz : z ≠ pt 2) (hs : ‖sig z‖ = 1) :
    p1cecSec β F m₁ c₁ c₂ (NTSph.comp chain3.k 2 z) = F (c₁ * (c₂ * sig z)) - F (c₁ * 0) := by
  have hcw : etaCw β (ntM m₁ c₂) (sig z) = 1 := etaCw_eq_one hβ (by
    rw [hs, Real.log_one, zero_div]; linarith [ntM_ge (m₁ := m₁) hc₂])
  rw [p1cecSec_comp2, p1cecC, etaGv_of_ne hz, hcw, one_smul]
  rfl

end Values

/-! ## 2. The marked points lie in discs -/

section Disc

variable (C : NTChart chain3 ntCentre3)

/-- **The points of `chain3` on the equator with `|χ| = 1` lie in discs of the chart.** -/
theorem p1cec_inDisc (v : Fin (chain3.k + 1)) {y : S2} (hz : (y : E3) 2 = 0)
    (hy : ‖nodeU_chart y‖ = 1) :
    ∃ i, NTSph.comp chain3.k v y ∈ discSet (C.A.center i) (C.A.ε i) := by
  have hne2 : y ≠ pt 2 := fun h =>
    nt_comp_ne_signPt (k := chain3.k) (v := v) (v' := v) hz true (by rw [h]; rfl)
  have hneg : y ≠ -pt 2 := fun h =>
    nt_comp_ne_signPt (k := chain3.k) (v := v) (v' := v) hz false (by rw [h]; rfl)
  rcases C.A.cover (NTSph.comp chain3.k v y) with ⟨i, p, hp, hx'⟩ | ⟨j, hj | ⟨p, hp, hx'⟩⟩
  · refine ⟨i, ?_⟩
    rw [hx']
    refine ⟨discPt_mem_source chain3.chartsOnto _ _ p, ?_⟩
    change placeInv _ _ (extChartAt 𝓘(ℝ, E2) _ (chain3.X.discPt _ _ p)) ∈ discD
    rw [extChartAt_discPt chain3.chartsOnto, placeInv_place _ (C.A.ε_pos i).ne']
    exact mem_discD_of_core hp
  · exfalso
    obtain ⟨vb, hvb⟩ := nt_node_endPt (A := C.A) j
    exact nt_comp_ne_signPt hz vb.2 (hj.trans hvb)
  · exfalso
    obtain ⟨⟨v', b⟩, hvb⟩ := nt_node_endPt (A := C.A) j
    rw [ntoc_polar_eq C.hA j hvb p] at hx'
    have hp1 : 0 < p.1 := by linarith [C.hs0 j]
    have hlt : ‖expPolar p‖ < 1 := by
      rw [norm_expPolar, ← Real.exp_zero]
      exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
    have e := (NTSph.comp_inj.1 hx').2
    cases b
    · change y = sig.symm (expPolar p) at e
      have h1 : sig y = expPolar p := by rw [e]; exact sig_sig_symm _
      rw [nodeSa_sig_eq_inv hneg hne2] at h1
      rw [← h1, norm_inv, hy, inv_one] at hlt
      exact lt_irrefl _ hlt
    · change y = nodeU_chart.symm (expPolar p) at e
      have h1 : nodeU_chart y = expPolar p := by rw [e]; exact nodeSa_chi_chi_symm _
      rw [← h1, hy] at hlt
      exact lt_irrefl _ hlt

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "EU" => ntEuSc C

/-- **The sections of the reinsertions vanish on the discs.** -/
lemma p1cec_ins_disc (j : Fin chain3.k) (k : Fin (Module.finrank ℝ E2))
    (z : (Neck.scPair C.δ C.h0 C.hmono) 0) (i : Fin C.A.nd) {y : chain3.X.S}
    (hy : y ∈ discSet (C.A.center i) (C.A.ε i)) :
    p1teSec C (ntSpIns C j k 0 z) y = 0 := by
  have hw := ntIns_mem_sectionSpace (ntSpSig_nonneg C) (ntNodeX_ne_ntNodeY C.A j) k C.hG
    chain3.chartsOnto (nt_pairClosed C.A j) (ntExists_farBound chain3.chartsOnto C.hG).choose_spec
    (ntSpSig_far C) (ntSpSig_one C) z
  rw [sectionSpace_eq_sectionsSub continuous_const] at hw
  obtain ⟨ζ, hc, hm, hr⟩ := hw
  obtain ⟨h1, -, h3, h4⟩ := nt_transfer C hc hm hr (ntIns_fst _ _ _ _ _ _ _ _ z)
  rw [p1teSec_eq C (x := ntSpIns C j k 0 z) h1 h3]
  exact h4 i y hy

/-- **On the discs the splicing projection does not change the section.** -/
theorem p1cec_proj_disc (b : Fin chain3.k → ℂ) (v : EU 0) (i : Fin C.A.nd) {y : chain3.X.S}
    (hy : y ∈ discSet (C.A.center i) (C.A.ε i)) :
    p1teSec C (ntProj C hβ b v) y = p1teSec C v y := by
  rw [← p1teEv_apply, ← p1teEv_apply, ntProj_apply, map_add, map_sum, add_eq_left]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [ntSpD_apply, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [p1teEv_apply]
  exact p1cec_ins_disc C j k _ i hy

end Disc

/-! ## 3. The point `x(a)` of `O_C` -/

section Point

variable (C : NTChart chain3 ntCentre3) {β : ℝ → ℝ} (hβ : IsCutoff β) {m₁ : ℝ}
  (hR : P1cecRad C.A m₁)

local notation "EU" => ntEuSc C

open Classical in
/-- The tuple of blocks of `τ(a)` (`0` when `|c(a₁)| > 1` or `|c(a₂)| > 1`, which does not occur
for `|a₁|, |a₂| < 1/2`). -/
def p1cecTauV (m₁ : ℝ) (a : ℂ × ℂ) : (blocks C.A C.δ C.h0 C.hmono) 0 :=
  if ‖nodeDef212_cc a.1‖ ≤ 1 ∧ ‖nodeDef212_cc a.2‖ ≤ 1 then
    p1cecBlk C hβ contDiff_p1cecF m₁ (nodeDef212_cc a.1) (nodeDef212_cc a.2)
  else 0

include hR in
lemma p1cecTauV_mem (a : ℂ × ℂ) : p1cecTauV C hβ m₁ a ∈ ntEu C := by
  unfold p1cecTauV
  split_ifs with h
  · exact p1cecBlk_mem hβ contDiff_p1cecF hR h.1 h.2
  · exact zero_mem _

/-- **The two-neck ghost reading `τ(a)`** of `F`, as an element of `E_c`. -/
def p1cecTau (a : ℂ × ℂ) : EU 0 :=
  ⟨p1cecTauV C hβ m₁ a, by rw [ScBanach.mem_levelSub]; exact p1cecTauV_mem C hβ hR a⟩

lemma p1cecTau_val {a : ℂ × ℂ} (h : ‖nodeDef212_cc a.1‖ ≤ 1 ∧ ‖nodeDef212_cc a.2‖ ≤ 1) :
    (p1cecTau C hβ hR a).1 =
      p1cecBlk C hβ contDiff_p1cecF m₁ (nodeDef212_cc a.1) (nodeDef212_cc a.2) :=
  if_pos h

/-- **The section of `τ(a)` is the two-neck ghost reading.** -/
lemma p1cecTau_sec {a : ℂ × ℂ} (h : ‖nodeDef212_cc a.1‖ ≤ 1 ∧ ‖nodeDef212_cc a.2‖ ≤ 1) :
    p1teSec C (p1cecTau C hβ hR a) =
      p1cecSec β p1cecF m₁ (nodeDef212_cc a.1) (nodeDef212_cc a.2) := by
  have hr := isRep_p1cecBlk hβ contDiff_p1cecF hR h.1 h.2
  rw [← p1cecTau_val C hβ hR h] at hr
  exact p1teSec_eq C (isContSection_p1cecSec hβ contDiff_p1cecF.continuous) hr

lemma p1cec_cc_le {a : ℂ} (ha : ‖a‖ < 1 / 2) : ‖nodeDef212_cc a‖ ≤ 1 :=
  (p1cpt_norm_cc_lt ha).le.trans (by norm_num)

lemma p1cec_cc_zero_le : ‖nodeDef212_cc 0‖ ≤ 1 := p1cec_cc_le (by rw [norm_zero]; norm_num)

lemma p1cecTau_zero : p1cecTau C hβ hR 0 = 0 := by
  apply Subtype.ext
  rw [p1cecTau_val C hβ hR ⟨p1cec_cc_zero_le, p1cec_cc_zero_le⟩]
  simp only [Prod.fst_zero, Prod.snd_zero, nodeDef212_cc_zero]
  exact p1cecBlk_zero hβ contDiff_p1cecF m₁

/-- **`a ↦ τ(a)` is continuous** on `|a₁|, |a₂| < 1/2`, `a₁ = 0` and `a₂ = 0` included. -/
lemma continuousAt_p1cecTau {a₀ : ℂ × ℂ} (h₁ : ‖a₀.1‖ < 1 / 2) (h₂ : ‖a₀.2‖ < 1 / 2) :
    ContinuousAt (p1cecTau C hβ hR) a₀ := by
  have hcc := nodeDef212_continuous_cc
  have hev : ∀ᶠ a in 𝓝 a₀, ‖nodeDef212_cc a.1‖ ≤ 1 ∧ ‖nodeDef212_cc a.2‖ ≤ 1 := by
    have e1 : ∀ᶠ a in 𝓝 a₀, ‖a.1‖ < 1 / 2 :=
      (continuous_norm.comp continuous_fst).continuousAt.eventually (gt_mem_nhds h₁)
    have e2 : ∀ᶠ a in 𝓝 a₀, ‖a.2‖ < 1 / 2 :=
      (continuous_norm.comp continuous_snd).continuousAt.eventually (gt_mem_nhds h₂)
    filter_upwards [e1, e2] with a ha1 ha2
    exact ⟨p1cec_cc_le ha1, p1cec_cc_le ha2⟩
  have hc := (continuous_p1cecBlk (C := C) hβ contDiff_p1cecF m₁).comp
    ((hcc.comp continuous_fst).prodMk (hcc.comp continuous_snd))
  have key : ContinuousAt (fun a => (p1cecTau C hβ hR a).1) a₀ := by
    refine hc.continuousAt.congr ?_
    filter_upwards [hev] with a ha
    exact (p1cecTau_val C hβ hR ha).symm
  rw [Metric.continuousAt_iff] at key ⊢
  intro ε hε
  obtain ⟨d, hd, h⟩ := key ε hε
  exact ⟨d, hd, fun {x} hx => h hx⟩

/-- **The point `x(a) = (a, π_a τ(a))`** of `(ℂ × ℂ) ⊕ E_c`. -/
def p1cecX (a : ℂ × ℂ) : (parDom (ℂ × ℂ) (ntEuSc C)) 0 :=
  (a, ntProj C hβ (p1ccrPar a) (p1cecTau C hβ hR a))

lemma p1cec_continuousAt_proj :
    ContinuousAt (fun p : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0 => ntProj C hβ p.1 p.2)
      (p1ccrPar 0, p1cecTau C hβ hR 0) := by
  have hmem : ((p1ccrPar 0, p1cecTau C hβ hR 0) :
      (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0) ∈
      parU (Fin chain3.k → ℂ) (ntEuSc C) (ntSpA1 C) := by
    change ‖p1ccrPar (0 : ℂ × ℂ)‖ < ntSpA1 C
    rw [map_zero, norm_zero]; exact ntSpA1_pos C
  exact ((ntProj_isScSmooth C hβ 0).isSc0.continuousOn_base).continuousAt
    (isOpen_parU.mem_nhds hmem)

/-- **`a ↦ π_a τ(a)` is continuous at `a = 0`.** -/
lemma p1cec_continuousAt_F :
    ContinuousAt (fun a : ℂ × ℂ => ntProj C hβ (p1ccrPar a) (p1cecTau C hβ hR a)) 0 := by
  have hf : ContinuousAt (fun a : ℂ × ℂ =>
      ((p1ccrPar a, p1cecTau C hβ hR a) : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0)) 0 :=
    p1ccrPar.continuous.continuousAt.prodMk
      (continuousAt_p1cecTau C hβ hR (by rw [Prod.fst_zero, norm_zero]; norm_num)
        (by rw [Prod.snd_zero, norm_zero]; norm_num))
  exact ContinuousAt.comp (g := fun p : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0 =>
    ntProj C hβ p.1 p.2)
    (f := fun a : ℂ × ℂ =>
      ((p1ccrPar a, p1cecTau C hβ hR a) : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0))
    (p1cec_continuousAt_proj C hβ hR) hf

lemma p1cec_F_zero : ntProj C hβ (p1ccrPar 0) (p1cecTau C hβ hR 0) = 0 := by
  rw [p1cecTau_zero, map_zero]

/-- **For small `|a|` the point `x(a)` lies in `O_C`.** -/
theorem p1cec_mem_O {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ a : ℂ × ℂ, ‖a‖ < ε → p1cecX C hβ hR a ∈ p1cuO C hβ r := by
  have h1 := (p1cec_continuousAt_F C hβ hR).eventually (Metric.ball_mem_nhds _ hr)
  beta_reduce at h1
  rw [p1cec_F_zero] at h1
  have h2 : ∀ᶠ a in 𝓝 (0 : ℂ × ℂ), ‖a‖ < min (ntSpA1 C) (p1cuRho C) :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by
      change ‖(0 : ℂ × ℂ)‖ < _
      rw [norm_zero]; exact lt_min (ntSpA1_pos C) (p1cuRho_pos C)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  refine ⟨ε, hε, fun a ha => ?_⟩
  obtain ⟨h3, h4⟩ := hball (by rwa [dist_zero_right])
  rw [dist_zero_right] at h3
  have hA1 : ‖p1ccrPar a‖ < ntSpA1 C := by
    rw [LinearIsometryEquiv.norm_map]; exact h4.trans_le (min_le_left _ _)
  have hi := DFunLike.congr_fun (ntProj_idem C hβ hA1) (p1cecTau C hβ hR a)
  rw [ContinuousLinearMap.comp_apply] at hi
  exact (p1cuO_mem_iff C hβ).2 ⟨(LinearIsometryEquiv.norm_map p1ccrPar a).symm ▸ hA1, hi, h3,
    h4.trans_le (min_le_right _ _)⟩

end Point

/-! ## 4. The marked values -/

section Ev

variable (C : NTChart chain3 ntCentre3) {β : ℝ → ℝ} (hβ : IsCutoff β) {m₁ : ℝ}
  (hR : P1cecRad C.A m₁)

/-- **The targets at the labels `0, 1, 2`** (the points `e₀ ∈ C`, `e₁ ∈ C`, `e₀ ∈ B`):
`c₁ c₂`, `-i c₁ c₂`, `c₁`. -/
def p1cecTgt (c₁ c₂ : ℂ) : Fin 3 → ℂ := ![c₁ * c₂, -Complex.I * (c₁ * c₂), c₁]

lemma p1cec_two_norm {c₁ c₂ : ℂ} (h₁ : ‖c₁‖ < 1 / 4) (h₂ : ‖c₂‖ < 1 / 4) (t : Fin 3) :
    2 * ‖p1cecTgt c₁ c₂ t‖ < 1 := by
  have hp : ‖c₁ * c₂‖ < 1 / 4 := by
    rw [norm_mul]
    calc ‖c₁‖ * ‖c₂‖ ≤ ‖c₁‖ * 1 := by gcongr; linarith
      _ < 1 / 4 := by linarith
  fin_cases t
  · change 2 * ‖c₁ * c₂‖ < 1; linarith
  · change 2 * ‖-Complex.I * (c₁ * c₂)‖ < 1
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; linarith
  · change 2 * ‖c₁‖ < 1; linarith

/-- **The values of the object of `x(a)` at the marked points of `chain3`**, before `M_κ`:
`exp_{c.fold}(η_{x(a)})` at the point with label `t` is `χ⁻¹(p1cecTgt c₁ c₂ t)`. -/
theorem p1cec_val {a : ℂ × ℂ} (ha₁ : ‖a.1‖ < 1 / 2) (ha₂ : ‖a.2‖ < 1 / 2) (t : Fin 3) :
    p1NLoc.ex ⟨ntCentre3.fold (chain3.X.marked (chain3Lab t)),
        p1teSec C (p1cecX C hβ hR a).2 (chain3.X.marked (chain3Lab t))⟩ =
      nodeU_chart.symm (p1cecTgt (nodeDef212_cc a.1) (nodeDef212_cc a.2) t) := by
  have hm := hR.two_le
  have hc₁ := p1cpt_norm_cc_lt ha₁
  have hc₂ := p1cpt_norm_cc_lt ha₂
  have hcc : ‖nodeDef212_cc a.1‖ ≤ 1 ∧ ‖nodeDef212_cc a.2‖ ≤ 1 :=
    ⟨p1cec_cc_le ha₁, p1cec_cc_le ha₂⟩
  have h2 := p1cec_two_norm hc₁ hc₂ t
  have hsec : ∀ (v : Fin (chain3.k + 1)) (z : Fin 3), z ≠ 2 →
      p1teSec C (p1cecX C hβ hR a).2 (NTSph.comp chain3.k v (pt z)) =
        p1cecSec β p1cecF m₁ (nodeDef212_cc a.1) (nodeDef212_cc a.2)
          (NTSph.comp chain3.k v (pt z)) := fun v z hz => by
    have hn : ‖nodeU_chart (pt z)‖ = 1 := by
      fin_cases z
      · exact p1ce_norm_chi_pt0
      · exact p1ce_norm_chi_pt1
      · exact absurd rfl hz
    obtain ⟨i, hi⟩ := p1cec_inDisc C v (nt_pt_coe2 hz) hn
    rw [p1cecX, p1cec_proj_disc C hβ _ _ i hi, p1cecTau_sec C hβ hR hcc]
  fin_cases t
  · change p1NLoc.ex ⟨ntCentre3.fold (NTSph.comp chain3.k 2 (pt 0)),
        p1teSec C (p1cecX C hβ hR a).2 (NTSph.comp chain3.k 2 (pt 0))⟩ = _
    rw [p1cec_fold_ghost (by decide), hsec 2 0 (by decide),
      p1cecSec_C_val hβ hm _ hcc.2 (p1cec_pt_ne (by decide) true)
        (by rw [nodeSa_sig_pt0, norm_one]), nodeSa_sig_pt0, mul_one, mul_zero, p1cecF_zero,
      sub_zero]
    exact p1cec_ex_F h2
  · change p1NLoc.ex ⟨ntCentre3.fold (NTSph.comp chain3.k 2 (pt 1)),
        p1teSec C (p1cecX C hβ hR a).2 (NTSph.comp chain3.k 2 (pt 1))⟩ = _
    rw [p1cec_fold_ghost (by decide), hsec 2 1 (by decide),
      p1cecSec_C_val hβ hm _ hcc.2 (p1cec_pt_ne (by decide) true)
        (by rw [nodeSa_sig_pt1, norm_neg, Complex.norm_I]), nodeSa_sig_pt1, mul_zero,
      p1cecF_zero, sub_zero]
    have e : nodeDef212_cc a.1 * (nodeDef212_cc a.2 * -Complex.I) =
        p1cecTgt (nodeDef212_cc a.1) (nodeDef212_cc a.2) 1 := by
      change _ = -Complex.I * (nodeDef212_cc a.1 * nodeDef212_cc a.2); ring
    rw [e]
    exact p1cec_ex_F h2
  · change p1NLoc.ex ⟨ntCentre3.fold (NTSph.comp chain3.k 1 (pt 0)),
        p1teSec C (p1cecX C hβ hR a).2 (NTSph.comp chain3.k 1 (pt 0))⟩ = _
    rw [p1cec_fold_ghost (by decide), hsec 1 0 (by decide),
      p1cecSec_B_val hβ hm _ hcc.1 (p1cec_pt_ne (by decide) true)
        (by rw [nodeSa_sig_pt0, norm_one]), nodeSa_sig_pt0, mul_one, p1cecF_zero, sub_zero]
    exact p1cec_ex_F h2

/-- **The evaluation at `x(a)`**: `p1cEv C κ τ (x(a)) l = M_κ(χ⁻¹(p1cecTgt c₁ c₂ (τ l)))`, for
`|a₁|, |a₂| < 1/2`. -/
theorem p1cec_ev (κ : p1Conf3) (τ : Equiv.Perm (Fin 3)) {a : ℂ × ℂ} (ha₁ : ‖a.1‖ < 1 / 2)
    (ha₂ : ‖a.2‖ < 1 / 2) (l : Fin 3) :
    p1cEv C κ τ (p1cecX C hβ hR a) l =
      p1Mob κ (nodeU_chart.symm (p1cecTgt (nodeDef212_cc a.1) (nodeDef212_cc a.2) (τ l))) := by
  rw [p1cEv_apply]
  exact congrArg (p1Mob κ) (p1cec_val C hβ hR ha₁ ha₂ (τ l))

end Ev

/-! ## 5. The corner statement -/

section Corner

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **Configurations near `D₁₂₃` are marked values of corner chart objects.**  For every radius
`r > 0` there is `ε > 0` such that, for every configuration `p` in `P1cptCCov s ε m` and every
corner chart `p1CornerUnif C h1 hL hβ hR hD (p1cdTau m)` with centre `κ = p1cptCm s (p1cptCP m p)`
and radius `r`, there is an object `z` of the chart with gluing parameters
`z.1 = p1cptCA s (p1cptCP m p)` whose values at the marked points are `p`. -/
theorem p1cec_corner {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ (s : S2 × S2) (m : Fin 3) (p : S2 × S2 × S2), P1cptCCov s ε m p →
      ∀ κ : p1Conf3, κ.1 = p1cptCm s (p1cptCP m p) →
        ∀ (hR : P1coRad C κ r) (hD : P1csgRad C r),
          ∃ z : (p1CornerUnif C h1 hL hβ hR hD (p1cdTau m)).O,
            z.down.1.1 = p1cptCA s (p1cptCP m p) ∧
            (fun i => ((p1CornerUnif C h1 hL hβ hR hD (p1cdTau m)).obj z).1.u
              (((p1CornerUnif C h1 hL hβ hR hD (p1cdTau m)).obj z).1.dom.marked i)) =
              p1cptV p := by
  obtain ⟨m₁, hM⟩ := exists_p1cecRad C.hG
  obtain ⟨ε₀, hε₀, hO⟩ := p1cec_mem_O C hβ hM hr
  refine ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num), fun s m p hp κ hκ hR hD => ?_⟩
  set P := p1cptCP m p with hP
  set a := p1cptCA s P with ha
  obtain ⟨-, -, -, hconf, hk, hi, hj, -, -⟩ := p1cpt_C_invert hp.1
  have ha₁ : ‖a.1‖ < min ε₀ (1 / 2) := hp.2.1
  have ha₂ : ‖a.2‖ < min ε₀ (1 / 2) := hp.2.2
  have hna : ‖a‖ < ε₀ := by
    rw [Prod.norm_def]
    exact max_lt (ha₁.trans_le (min_le_left _ _)) (ha₂.trans_le (min_le_left _ _))
  have h₁ : ‖a.1‖ < 1 / 2 := ha₁.trans_le (min_le_right _ _)
  have h₂ : ‖a.2‖ < 1 / 2 := ha₂.trans_le (min_le_right _ _)
  set τ := p1cdTau m with hτ
  let z : (p1CornerUnif C h1 hL hβ hR hD τ).O := ULift.up ⟨p1cecX C hβ hM a, hO a hna⟩
  refine ⟨z, rfl, funext fun i => ?_⟩
  have hev := congrFun (congrArg ULift.down (p1CornerUnif_ev C h1 hL hβ hR hD τ z)) i
  refine hev.trans ?_
  change p1cEv C κ τ (p1cecX C hβ hM a) i = _
  rw [p1cec_ev C hβ hM κ τ h₁ h₂ i]
  have hκ' : κ = ⟨p1cptCm s P, hconf⟩ := Subtype.ext hκ
  rw [hκ', ← p1cfMob_of hconf]
  have key : ∀ t : Fin 3, p1cfMob (p1cptCm s P)
      (nodeU_chart.symm (p1cecTgt (nodeDef212_cc a.1) (nodeDef212_cc a.2) t)) =
        p1cptV p (τ t) := by
    intro t
    fin_cases t
    · exact hi
    · exact hj
    · change p1cfMob (p1cptCm s P) (nodeU_chart.symm (nodeDef212_cc a.1)) =
        p1cptV p (Equiv.swap m 2 2)
      rw [Equiv.swap_apply_right]
      exact hk
  rw [key (τ i), hτ, p1cdTau, Equiv.swap_apply_self]

end Corner

/-- **Witness**: a chart with `h1`, `hL`, and for every centre `κ` and cut-off `β` a radius `r`
with `P1coRad C κ r` and `P1csgRad C r` (`p1cEv_exists_chart`), for which the corner statement
holds. -/
theorem p1cec_corner_witness :
    ∃ (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc),
      ∀ (κ : p1Conf3) {β : ℝ → ℝ} (hβ : IsCutoff β), ∃ r, ∃ (hR : P1coRad C κ r)
        (hD : P1csgRad C r), ∃ ε > 0, ∀ (s : S2 × S2) (m : Fin 3) (p : S2 × S2 × S2),
          P1cptCCov s ε m p → κ.1 = p1cptCm s (p1cptCP m p) →
            ∃ z : (p1CornerUnif C h1 hL hβ hR hD (p1cdTau m)).O,
              z.down.1.1 = p1cptCA s (p1cptCP m p) ∧
              (fun i => ((p1CornerUnif C h1 hL hβ hR hD (p1cdTau m)).obj z).1.u
                (((p1CornerUnif C h1 hL hβ hR hD (p1cdTau m)).obj z).1.dom.marked i)) =
                p1cptV p := by
  obtain ⟨C, h1, hL, H⟩ := p1cEv_exists_chart
  refine ⟨C, h1, hL, fun κ β hβ => ?_⟩
  obtain ⟨r, -, hR, hD, -⟩ := H κ hβ
  obtain ⟨ε, hε, hc⟩ := p1cec_corner C h1 hL hβ hR.pos
  exact ⟨r, hR, hD, ε, hε, fun s m p hp hκ => hc s m p hp κ hκ hR hD⟩

end GWMemoir
