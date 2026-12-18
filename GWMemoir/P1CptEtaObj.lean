import GWMemoir.P1CptEtaRep
import GWMemoir.P1CptCornerEv
import GWMemoir.P1NP312Inj

/-!
# The configurations of an `N`-domain are marked values of chart objects

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 and §3.2 (the chart
of a ghost-bubble stratum through the splicing core `O`), for Theorem 1.12, toward Gromov
compactness for `Z̄_{0,3}(ℙ¹, [ℙ¹])` (step 12.2 of the plan: the explicit nodal coordinates of
the holomorphic objects).

Let `c(a) = nodeDef212_cc a` be the gluing constant.  The ghost section `τ(c(a))` of
`GWMemoir.P1CptEta` for the reading `Φ₀(z) = φ(χ⁻¹ z)` of the identity of the main sphere in the
chart `φ` of `S²` at `e₂` (`p1cePhi`) lies in `E_{u₀}` and depends continuously on `a`, with value
`0` at `a = 0` (`p1ceTau`).  Its splicing projection `π_a τ(c(a))` lies in the core, so for small
`|a|` the point `x(a) = (a, π_a τ(c(a)))` lies in the set `O_r` of the chart (**`p1ce_mem_O`**).

The correction `π_a τ - τ = ∑_k L_k(…)` vanishes on the discs of the atlas (`p1ce_eta_proj_disc`),
and the marked points `e₀` of the main sphere and `e₀, e₁` of the ghost sphere lie in discs when
the necks start at `s₀ ≥ 0` (`p1ce_inDisc`).  There the section of `x(a)` is
`0`, `φ(χ⁻¹ c(a))`, `φ(χ⁻¹(-i c(a)))`, and `exp_{e₂} = φ⁻¹` on these values.  So the marked values
of the chart object at `x(a)` and centre `c` are `M_c(e₀)`, `M_c(χ⁻¹ c(a))`, `M_c(χ⁻¹(-i c(a)))`
(**`p1ce_ev`**), for every `a`, `a = 0` included.

With the inversion `p1cpt_N_invert` at the centre `c = (p_k, e_m, q)` this gives
**`p1ce_N_obj_ev`**: there is `ε > 0` such that every configuration `p` of the inversion domain
of `N_s` with inverted gluing parameter `|a| < ε` is the tuple of marked values of the chart object
at the point `x(a) ∈ O_r` over `a`.  This removes the restriction `a = 0` of
`p1ccn_N_obj_ev_zero`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. The reading of the identity at `e₂` -/

lemma p1ce_contDiff_phi :
    ContDiff ℝ ∞ fun w : ℂ => extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm w) := by
  refine contMDiff_iff_contDiff.1 fun w => ?_
  exact ContMDiffAt.comp (g := extChartAt 𝓘(ℝ, E2) (pt 2 : S2)) (f := nodeU_chart.symm) w
    (contMDiffAt_extChartAt' (by
      rw [← extChartAt_source 𝓘(ℝ, E2)]
      exact p1n_mem_source_pt2 (nodeU_chart.map_target (mem_univ _))))
    (contMDiff_holChart_symm (-1) (by norm_num) w)

/-- **The reading `Φ₀(q, z) = φ(χ⁻¹ z)`** of the identity of the main sphere in the chart `φ` of
`S²` at `e₂` (the parameter `q ∈ ℝ` is a dummy). -/
def p1cePhi (z : ℝ × ℂ) : E2 := extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm z.2)

lemma contDiff_p1cePhi : ContDiff ℝ ∞ p1cePhi := p1ce_contDiff_phi.comp contDiff_snd

lemma p1cePhi_zero (q : ℝ) : p1cePhi (q, 0) = 0 := by
  rw [p1cePhi, nodeSa_chi_symm_zero, p1ng_phi_pt2]

/-- **`exp_{e₂} = φ⁻¹`** on the values `φ(χ⁻¹ w)`, `2|w| < 1`. -/
lemma p1ce_ex_phi {w : ℂ} (hw : 2 * ‖w‖ < 1) :
    p1NLoc.ex ⟨(pt 2 : S2), extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm w)⟩ =
      nodeU_chart.symm w := by
  set v := extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm w) with hv
  have hsrc : nodeU_chart.symm w ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
    p1n_mem_source_pt2 (nodeU_chart.map_target (mem_univ _))
  have hv1 : ‖v‖ < 1 := by rw [hv, p1np_norm_phi_symm]; exact hw
  have htcc : tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) v = v :=
    tangentCoordChange_self (mem_extChartAt_source _)
  obtain ⟨-, hs, he⟩ := p1NLoc_affine.2 (pt 2 : S2) v (mem_extChartAt_source _)
    (by rw [p1ng_phi_pt2, norm_zero]; norm_num) (by rw [htcc]; exact hv1)
  rw [p1ng_phi_pt2, zero_add, htcc] at he
  rw [← (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).left_inv hs, he, hv,
    (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).left_inv hsrc]

/-! ## 2. Discs at the marked points -/

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}

/-- **The points with `|χ| = 1` lie in discs** of an atlas with the standard neck charts whose
necks start at `s₀ ≥ 0`. -/
theorem p1ce_inDisc (hA : IsStdNeck A) (hs0 : ∀ j, 0 ≤ A.s0 j) {x : twoSpheres.S} {y : S2}
    (hx : x = Sum.inl y ∨ x = Sum.inr y) (hy : ‖nodeU_chart y‖ = 1) :
    ∃ i, x ∈ discSet (A.center i) (A.ε i) := by
  have hy2 : y ≠ pt 2 := fun h => by
    rw [h, p1ce_chi_pt2, norm_zero] at hy; exact zero_ne_one hy
  rcases A.cover x with ⟨i, p, hp, hx'⟩ | ⟨j, hj | ⟨p, hp, hx'⟩⟩
  · refine ⟨i, ?_⟩
    rw [hx']
    refine ⟨discPt_mem_source twoSpheres_target _ _ p, ?_⟩
    change placeInv _ _ (extChartAt 𝓘(ℝ, E2) _ (twoSpheres.discPt _ _ p)) ∈ discD
    rw [extChartAt_discPt twoSpheres_target, placeInv_place _ (A.ε_pos i).ne']
    exact mem_discD_of_core hp
  · exfalso
    rcases A.node_cases j with h | h <;> rcases hx with rfl | rfl
    · exact hy2 (Sum.inl_injective (hj.trans h))
    · exact Sum.inr_ne_inl (hj.trans h)
    · exact Sum.inl_ne_inr (hj.trans h)
    · exact hy2 (Sum.inr_injective (hj.trans h))
  · exfalso
    rw [NodalSurface.polar_eq, hA j] at hx'
    have hp1 : 0 < p.1 := by linarith [hs0 j]
    have hlt : ‖expPolar p‖ < 1 := by
      rw [norm_expPolar, ← Real.exp_zero]
      exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
    rcases A.node_cases j with h | h
    · rw [h] at hx'
      change x = holChartInl.symm _ at hx'
      rw [nodeSec_holChartInl_symm] at hx'
      rcases hx with rfl | rfl
      · have e : nodeU_chart y = expPolar p := by
          rw [Sum.inl_injective hx']; exact nodeSa_chi_chi_symm _
        rw [e] at hy; linarith
      · exact Sum.inr_ne_inl hx'
    · rw [h] at hx'
      change x = holChartInr.symm _ at hx'
      rw [nodeSec_holChartInr_symm] at hx'
      rcases hx with rfl | rfl
      · exact Sum.inl_ne_inr hx'
      · have e : nodeU_chart y = expPolar p := by
          rw [Sum.inr_injective hx']; exact nodeSa_chi_chi_symm _
        rw [e] at hy; linarith

lemma p1ce_chi_pt0 : nodeU_chart (pt 0) = 1 := by
  have h := nodeSa_chi_chi_symm 1
  rwa [nodeSa_chi_symm_one] at h

lemma p1ce_chi_pt1 : nodeU_chart (pt 1) = Complex.I := by
  have h := nodeSa_chi_chi_symm Complex.I
  rwa [nodeSa_chi_symm_I] at h

lemma p1ce_norm_chi_pt0 : ‖nodeU_chart (pt 0)‖ = 1 := by rw [p1ce_chi_pt0, norm_one]

lemma p1ce_norm_chi_pt1 : ‖nodeU_chart (pt 1)‖ = 1 := by rw [p1ce_chi_pt1, Complex.norm_I]

/-! ## 3. The sections of the splicing correction -/

variable (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono) (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- `η_{v + w} = η_v + η_w`. -/
lemma p1ce_eta_add (v w : EU 0) :
    p1NEta hA δ h0 hmono hD (v + w) = p1NEta hA δ h0 hmono hD v + p1NEta hA δ h0 hmono hD w := by
  have hv := p1NEta_spec hA δ h0 hmono hD v
  have hw := p1NEta_spec hA δ h0 hmono hD w
  exact p1NEta_eq hA δ h0 hmono hD (hv.1.add hw.1) (hv.2.2.1.add hw.2.2.1)

/-- **The sections of the reinsertions `L_k z` vanish on the discs.** -/
lemma p1ce_eta_ins_disc (k : Fin (Module.finrank ℝ E2)) (z : (Neck.scPair δ h0 hmono) 0)
    (i : Fin A.nd) {y : twoSpheres.S} (hy : y ∈ discSet (A.center i) (A.ε i)) :
    p1NEta hA δ h0 hmono hD (p1NInsOp hA δ h0 hmono hD hG hσ k 0 z) y = 0 := by
  have hw : saIns A δ h0 hmono (saSig_nonneg hG) 0 k z ∈ sectionSpace A δ h0 hmono :=
    saIns_mem_sectionSpace (saSig_nonneg hG) k hG (glSigma_spec hG) (saSig_far hG)
      (saSig_one hG) z
  rw [sectionSpace_eq_sectionsSub continuous_const] at hw
  obtain ⟨ζ, hc, hm, hr⟩ := hw
  obtain ⟨h1, -, h3, h4⟩ := p1n_transfer hA δ h0 hmono hc hm hr
    (saIns_fst δ h0 hmono (saSig_nonneg hG) 0 k z)
  rw [p1NEta_eq hA δ h0 hmono hD (x := p1NInsOp hA δ h0 hmono hD hG hσ k 0 z) h1 h3]
  exact h4 i y hy

/-- **On the discs the splicing projection does not change the section**: `η_{π_a v} = η_v`
there. -/
theorem p1ce_eta_proj_disc (a : ℂ) (v : EU 0) (i : Fin A.nd) {y : twoSpheres.S}
    (hy : y ∈ discSet (A.center i) (A.ε i)) :
    p1NEta hA δ h0 hmono hD (p1NProj hA δ h0 hmono hD hG hσ hβ a v) y =
      p1NEta hA δ h0 hmono hD v y := by
  rw [p1NProj_apply, p1ce_eta_add, Pi.add_apply]
  have hsum := Finset.sum_induction
    (fun k => p1NInsOp hA δ h0 hmono hD hG hσ k 0
      (Neck.spl249_proj δ h0 hmono hβ a (p1NPairOp hA δ h0 hmono hD k 0 v) -
        p1NPairOp hA δ h0 hmono hD k 0 v))
    (fun w : EU 0 => p1NEta hA δ h0 hmono hD w y = 0)
    (fun w w' hw hw' => by rw [p1ce_eta_add, Pi.add_apply, hw, hw', add_zero])
    (by rw [p1NEta_zero]; rfl)
    (fun k _ => p1ce_eta_ins_disc hA δ h0 hmono hD hG hσ k _ i hy) (s := Finset.univ)
  rw [hsum, add_zero]

/-! ## 4. The point `x(a)` of `O` -/

variable {m₁ : ℝ} (hR : EtaGRad A m₁)

open Classical in
/-- The tuple of blocks of `τ(c(a))` (`0` when `|c(a)| > 1`, which does not occur for
`|a| < 1/2`). -/
def p1ceTauV (a : ℂ) : (blocks A δ h0 hmono) 0 :=
  if ‖nodeDef212_cc a‖ ≤ 1 then etaBlk δ h0 hmono hG hβ contDiff_p1cePhi m₁ (nodeDef212_cc a) 0
  else 0

include hR in
lemma p1ceTauV_mem (a : ℂ) : p1ceTauV δ h0 hmono hG hβ (m₁ := m₁) a ∈ p1NEu hA δ h0 hmono := by
  unfold p1ceTauV
  split_ifs with h
  · exact etaBlk_mem hA hG hβ contDiff_p1cePhi hR h 0
  · exact zero_mem _

/-- **The ghost section `τ(c(a))` of the identity**, as an element of `E_{u₀}`. -/
def p1ceTau (a : ℂ) : EU 0 :=
  ⟨p1ceTauV δ h0 hmono hG hβ (m₁ := m₁) a, by
    rw [ScBanach.mem_levelSub]; exact p1ceTauV_mem hA δ h0 hmono hG hβ hR a⟩

lemma p1ceTau_val {a : ℂ} (h : ‖nodeDef212_cc a‖ ≤ 1) :
    (p1ceTau hA δ h0 hmono hD hG hβ hR a).1 =
      etaBlk δ h0 hmono hG hβ contDiff_p1cePhi m₁ (nodeDef212_cc a) 0 :=
  if_pos h

/-- The section of `τ(c(a))` is the ghost section `etaG`. -/
lemma p1ceTau_eta {a : ℂ} (h : ‖nodeDef212_cc a‖ ≤ 1) :
    p1NEta hA δ h0 hmono hD (p1ceTau hA δ h0 hmono hD hG hβ hR a) =
      etaG β p1cePhi m₁ (nodeDef212_cc a) 0 := by
  have hr := isRep_etaBlk (δ := δ) (h0 := h0) (hmono := hmono) hA hG hβ contDiff_p1cePhi hR h 0
  rw [← p1ceTau_val hA δ h0 hmono hD hG hβ hR h] at hr
  exact p1NEta_eq hA δ h0 hmono hD (isContSection_etaG hβ contDiff_p1cePhi.continuous) hr

lemma p1ce_norm_cc_le_one : ‖nodeDef212_cc 0‖ ≤ 1 := by
  rw [nodeDef212_cc_zero, norm_zero]; norm_num

lemma p1ceTau_zero : p1ceTau hA δ h0 hmono hD hG hβ hR 0 = 0 := by
  apply Subtype.ext
  rw [p1ceTau_val hA δ h0 hmono hD hG hβ hR p1ce_norm_cc_le_one]
  simp only [nodeDef212_cc_zero]
  exact etaBlk_c_zero hG hβ contDiff_p1cePhi m₁ 0

/-- **`a ↦ τ(c(a))` is continuous at `a = 0`**, for `δ₀ < 2π`. -/
lemma continuousAt_p1ceTau (hδ : δ 0 < 2 * Real.pi) :
    ContinuousAt (p1ceTau hA δ h0 hmono hD hG hβ hR) 0 := by
  have hcc := nodeDef212_continuous_cc
  have hev : ∀ᶠ a in 𝓝 (0 : ℂ), ‖nodeDef212_cc a‖ ≤ 1 := by
    have h := hcc.continuousAt.eventually (Metric.ball_mem_nhds (nodeDef212_cc 0) one_pos)
    filter_upwards [h] with a ha
    rw [nodeDef212_cc_zero, dist_zero_right] at ha
    exact ha.le
  have hc := (continuous_etaBlk (δ := δ) (h0 := h0) (hmono := hmono) hG hβ contDiff_p1cePhi m₁
    hδ).comp (hcc.prodMk (continuous_const (y := (0 : ℝ))))
  have key : ContinuousAt (fun a => (p1ceTau hA δ h0 hmono hD hG hβ hR a).1) 0 := by
    refine hc.continuousAt.congr ?_
    filter_upwards [hev] with a ha
    exact (p1ceTau_val hA δ h0 hmono hD hG hβ hR ha).symm
  rw [Metric.continuousAt_iff] at key ⊢
  intro ε hε
  obtain ⟨d, hd, h⟩ := key ε hε
  exact ⟨d, hd, fun {x} hx => h hx⟩

/-- **The point `x(a) = (a, π_a τ(c(a)))`.** -/
def p1ceX (a : ℂ) : ((ScBanach.const ℂ).prod EU) 0 :=
  (a, p1NProj hA δ h0 hmono hD hG hσ hβ a (p1ceTau hA δ h0 hmono hD hG hβ hR a))

include hδ0 in
lemma p1ce_continuousAt_proj :
    ContinuousAt (fun p : (linFamDom EU) 0 => p1NProj hA δ h0 hmono hD hG hσ hβ p.1 p.2)
      ((0 : ℂ), p1ceTau hA δ h0 hmono hD hG hβ hR 0) := by
  have hU : IsOpen (linFamU EU (saA1 hG)) :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have hmem : ((0 : ℂ), p1ceTau hA δ h0 hmono hD hG hβ hR 0) ∈ linFamU EU (saA1 hG) := by
    change ‖(0 : ℂ)‖ < saA1 hG
    rw [norm_zero]; exact saA1_pos hG
  exact ((p1NProj_isScSmooth hA δ h0 hmono hD hG hσ hδ0 hβ 0).isSc0.continuousOn_base
    ).continuousAt (hU.mem_nhds hmem)

include hδ0 in
/-- **`a ↦ π_a τ(c(a))` is continuous at `a = 0`**, with value `0` there. -/
lemma p1ce_continuousAt_F (hδ : δ 0 < 2 * Real.pi) :
    ContinuousAt (fun a : ℂ =>
      p1NProj hA δ h0 hmono hD hG hσ hβ a (p1ceTau hA δ h0 hmono hD hG hβ hR a)) 0 := by
  have hf : ContinuousAt (fun a : ℂ =>
      ((a, p1ceTau hA δ h0 hmono hD hG hβ hR a) : (linFamDom EU) 0)) 0 :=
    continuousAt_id.prodMk (continuousAt_p1ceTau hA δ h0 hmono hD hG hβ hR hδ)
  exact ContinuousAt.comp (g := fun p : (linFamDom EU) 0 =>
    p1NProj hA δ h0 hmono hD hG hσ hβ p.1 p.2)
    (f := fun a : ℂ => ((a, p1ceTau hA δ h0 hmono hD hG hβ hR a) : (linFamDom EU) 0))
    (p1ce_continuousAt_proj hA δ h0 hmono hD hG hσ hδ0 hβ hR) hf

lemma p1ce_F_zero :
    p1NProj hA δ h0 hmono hD hG hσ hβ 0 (p1ceTau hA δ h0 hmono hD hG hβ hR 0) = 0 := by
  rw [p1ceTau_zero, map_zero]

lemma p1ce_proj_idem {a : ℂ} (h : ‖a‖ < saA1 hG) (v : EU 0) :
    p1NProj hA δ h0 hmono hD hG hσ hβ a (p1NProj hA δ h0 hmono hD hG hσ hβ a v) =
      p1NProj hA δ h0 hmono hD hG hσ hβ a v := by
  have hi := DFunLike.congr_fun (p1NProj_idem hA δ h0 hmono hD hG hσ hβ h) v
  rwa [ContinuousLinearMap.comp_apply] at hi

/-- **For small `|a|` the point `x(a)` lies in `O_r`.** -/
theorem p1ce_mem_O (hδ : δ 0 < 2 * Real.pi) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ a : ℂ, ‖a‖ < ε →
      p1ceX hA δ h0 hmono hD hG hσ hβ hR a ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r := by
  have h1 := (p1ce_continuousAt_F hA δ h0 hmono hD hG hσ hδ0 hβ hR hδ).eventually
    (Metric.ball_mem_nhds _ hr)
  beta_reduce at h1
  rw [p1ce_F_zero] at h1
  have h2 : ∀ᶠ a in 𝓝 (0 : ℂ), ‖a‖ < saA1 hG :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by
      change ‖(0 : ℂ)‖ < saA1 hG
      rw [norm_zero]; exact saA1_pos hG))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  refine ⟨ε, hε, fun a ha => ?_⟩
  obtain ⟨h3, h4⟩ := hball (by rwa [dist_zero_right])
  rw [dist_zero_right] at h3
  exact (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).2
    ⟨h4, p1ce_proj_idem hA δ h0 hmono hD hG hσ hβ h4 _, h3⟩

/-! ## 5. The marked values -/

variable (hs0 : ∀ j, 0 ≤ A.s0 j)

include hs0 in
/-- **The marked values at `x(a)`**: for every centre `c` and `|a| < 1/2`, the evaluation of the
chart `N_s` at `π_a τ(c(a))` is `M_c(e₀)`, `M_c(χ⁻¹ c(a))`, `M_c(χ⁻¹(-i c(a)))` at the main label
and the two ghost labels. -/
theorem p1ce_ev (s : Fin 3) (c : p1Conf3) {a : ℂ} (ha : ‖a‖ < 1 / 2) :
    p1nfEv hA δ h0 hmono hD s c (p1ceX hA δ h0 hmono hD hG hσ hβ hR a).2 (p1NMain s) =
        p1Mob c (pt 0) ∧
      p1nfEv hA δ h0 hmono hD s c (p1ceX hA δ h0 hmono hD hG hσ hβ hR a).2 (p1NGhost s 0) =
        p1Mob c (nodeU_chart.symm (nodeDef212_cc a)) ∧
      p1nfEv hA δ h0 hmono hD s c (p1ceX hA δ h0 hmono hD hG hσ hβ hR a).2 (p1NGhost s 1) =
        p1Mob c (nodeU_chart.symm (-Complex.I * nodeDef212_cc a)) := by
  have hcc := p1cpt_norm_cc_lt ha
  have h1 : ‖nodeDef212_cc a‖ ≤ 1 := by linarith
  have hm := ntM_ge (m₁ := m₁) h1
  have h2 := hR.two_le
  set η := p1NEta hA δ h0 hmono hD (p1ceX hA δ h0 hmono hD hG hσ hβ hR a).2 with hη
  have hdisc : ∀ {x : twoSpheres.S} {y : S2}, (x = Sum.inl y ∨ x = Sum.inr y) →
      ‖nodeU_chart y‖ = 1 → η x = etaG β p1cePhi m₁ (nodeDef212_cc a) 0 x := by
    intro x y hx hy
    obtain ⟨i, hi⟩ := p1ce_inDisc hA hs0 hx hy
    rw [hη, p1ceX, p1ce_eta_proj_disc hA δ h0 hmono hD hG hσ hβ a _ i hi,
      p1ceTau_eta hA δ h0 hmono hD hG hβ hR h1]
  have hcw : etaCw β (ntM m₁ (nodeDef212_cc a)) 1 = 1 :=
    etaCw_eq_one hβ (by rw [norm_one, Real.log_one, zero_div]; linarith)
  have hcw' : etaCw β (ntM m₁ (nodeDef212_cc a)) (-Complex.I) = 1 :=
    etaCw_eq_one hβ (by rw [norm_neg, Complex.norm_I, Real.log_one, zero_div]; linarith)
  have hne0 : (pt 0 : S2) ≠ pt 2 := fun h => absurd (pt_injective h) (by decide)
  have hne1 : (pt 1 : S2) ≠ pt 2 := fun h => absurd (pt_injective h) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [p1nfEv_main]
    change p1Mob c (p1NLoc.ex ⟨pt 0, η (Sum.inl (pt 0))⟩) = _
    rw [hdisc (Or.inl rfl) p1ce_norm_chi_pt0, etaG_inl]
    exact congrArg (p1Mob c) (p1NLoc.ex_zero (pt 0))
  · rw [p1nfEv_ghost0]
    change p1Mob c (p1NLoc.ex ⟨pt 2, η (Sum.inr (pt 0))⟩) = _
    rw [hdisc (Or.inr rfl) p1ce_norm_chi_pt0, etaG_inr, etaGv_of_ne hne0, nodeSa_sig_pt0, hcw,
      one_smul, mul_one, p1cePhi_zero, sub_zero, p1cePhi]
    rw [p1ce_ex_phi (by linarith)]
  · rw [p1nfEv_ghost1]
    change p1Mob c (p1NLoc.ex ⟨pt 2, η (Sum.inr (pt 1))⟩) = _
    rw [hdisc (Or.inr rfl) p1ce_norm_chi_pt1, etaG_inr, etaGv_of_ne hne1, nodeSa_sig_pt1, hcw',
      one_smul, p1cePhi_zero, sub_zero, p1cePhi, mul_comm]
    rw [p1ce_ex_phi (by rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; linarith)]

/-! ## 6. The configurations of an `N`-domain -/

include hs0 in
/-- **Every configuration of an `N`-domain with small inverted gluing parameter is the tuple of
marked values of a chart object** (`p1ce_N_obj_ev`): for `r > 0` there is `ε > 0` such that for
every configuration `p` in the inversion domain of `N_s` with `|a| < ε`, `a` the inverted gluing
parameter, and every radius `r` of the chart at the inverted centre `c = (p_k, e_m, q)`, the point
`x(a) ∈ O_r` lies over `a` and the marked values of its chart object are `p`. -/
theorem p1ce_N_obj_ev (hδ : δ 0 < 2 * Real.pi) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ {s m : Fin 3} {p : S2 × S2 × S2} (hp : P1cptNGood (pt m) (p1cptNP s p))
      (h : P1NFRad hA δ h0 hmono hD (p1ccnNCentre hp) r),
      ‖p1cptNA (pt m) (p1cptNP s p)‖ < ε →
      ∃ x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r,
        x.1.1 = p1cptNA (pt m) (p1cptNP s p) ∧
        ∀ i, (p1nfObj s h x).u ((p1nfObj s h x).dom.marked i) = p1cptV p i := by
  obtain ⟨m₁, hR⟩ := exists_etaGRad hG
  obtain ⟨ε, hε, hO⟩ := p1ce_mem_O hA δ h0 hmono hD hG hσ hδ0 hβ hR hδ hr
  refine ⟨ε, hε, fun {s m p} hp h ha => ?_⟩
  set a := p1cptNA (pt m) (p1cptNP s p) with hadef
  obtain ⟨ha2, hQ, e0, -, e1, e2, -, -⟩ := p1cpt_N_invert hp
  refine ⟨⟨p1ceX hA δ h0 hmono hD hG hσ hβ hR a, hO a ha⟩, rfl, fun i => ?_⟩
  rw [p1nfObj_ev s h _ i]
  obtain ⟨v0, v1, v2⟩ := p1ce_ev hA δ h0 hmono hD hG hσ hβ hR hs0 s (p1ccnNCentre hp) ha2
  have hmob : ∀ y, p1Mob (p1ccnNCentre hp) y =
      p1cfMob ((p1cptNP s p).1, pt m, p1cptNQ (pt m) (p1cptNP s p)) y :=
    fun y => (p1cfMob_of hQ y).symm
  rcases p1nf_label_cases s i with rfl | rfl | rfl
  · rw [v0, hmob, e0]; rfl
  · rw [v1, hmob, e1]; rfl
  · rw [v2, hmob, e2]; rfl

/-- **Witness** for the hypotheses on the atlas: an atlas of the constant map `e₂` with the
standard neck charts, gluing charts, the stabilization point in a disc and necks starting at
`s₀ = 1 ≥ 0`; the weights `nodeWeights` have `δ₀ < 2π`. -/
theorem p1ce_exists_atlas :
    (∃ A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2)), IsStdNeck A ∧
      GlueCharts A ∧ P1NSigDisc A ∧ ∀ j, 0 ≤ A.s0 j) ∧ nodeWeights 0 < 2 * Real.pi := by
  obtain ⟨A, hA, h1, hG, -, -, hσ⟩ := p1n_exists_atlas
  exact ⟨⟨A, hA, hG, hσ, fun j => by rw [h1 j]; norm_num⟩, nodeWeights_spec.2.2 0⟩

end GWMemoir
