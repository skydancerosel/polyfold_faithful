import GWMemoir.NTBundleG6Anti

/-!
# The point `x` of `E_c` is small for small `a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the norm of
`H^{3,δ₀}_c`), (4.18) and Propositions 4.7, 4.23, for Theorem 1.12 on `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The blocks of `g6W` at `c = c(a)`, `R = R(a)` (`δ₀ = δ_0 < 2π`):

* the disc blocks of the main sphere vanish (`G6Far`); a disc block of the ghost sphere is
  `Re c · F₁ + Im c · F_i` with `F_u = β · e_k*(φ(χ⁻¹(u σ)))` independent of `a`
  (`g6_disc_bound`: `≤ K |c|`);
* the neck block of the main sphere is `e^{-πR}` times the shift by `R/2` of a profile independent of `a`
  (`g6_neck_main_bound`: `≤ K e^{(δ₀ - 2π) R/2}`);
* the neck block of the ghost sphere is a neck tail (`g6_neck_ghost_bound`, from
  `nt_neck_tail_bound`: `≤ K e^{(δ₀ - 2π) R/2}`).

**`g6W_small`**: `‖g6W‖ < ε` once `R(a)` is large.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist)

local notation "NN" => Fin (Module.finrank ℝ E2)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

lemma g6_toH_congr {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {φ ψ : ℝ × ℝ → ℝ} (h : φ = ψ) (hφ : IsTest φ)
    (hψ : IsTest ψ) : toH m hδ hφ = toH m hδ hψ := by
  subst h; rfl

lemma g6_toH_smul {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (r : ℝ) :
    toH m hδ (hφ.const_mul r) = r • toH m hδ hφ := by
  apply valCLM_injective (m := m) (hδ := hδ)
  rw [map_smul]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul r (valCLM m hδ (toH m hδ hφ)), Neck.val_toH (m := m) (hδ := hδ) hφ,
    Neck.val_toH (m := m) (hδ := hδ) (hφ.const_mul r)] with x h1 h2 h3
  rw [h1, Pi.smul_apply, h2, h3, smul_eq_mul]

lemma g6_toHdisc_comb {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {F F₁ F₂ : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hFK : tsupport F ⊆ closedDisc) (hF₁ : ContDiff ℝ ∞ F₁)
    (hF₁K : tsupport F₁ ⊆ closedDisc) (hF₂ : ContDiff ℝ ∞ F₂) (hF₂K : tsupport F₂ ⊆ closedDisc)
    (r₁ r₂ : ℝ) (h : F = fun p => r₁ * F₁ p + r₂ * F₂ p) :
    toHdisc hF hFK k hδ = r₁ • toHdisc hF₁ hF₁K k hδ + r₂ • toHdisc hF₂ hF₂K k hδ := by
  apply valCLM_injective
  rw [map_add, map_smul, map_smul]
  refine Lp.ext ?_
  filter_upwards [val_toHdisc hF hFK k hδ, val_toHdisc hF₁ hF₁K k hδ, val_toHdisc hF₂ hF₂K k hδ,
    Lp.coeFn_add (r₁ • valCLM k hδ (toHdisc hF₁ hF₁K k hδ)) (r₂ • valCLM k hδ (toHdisc hF₂ hF₂K k hδ)),
    Lp.coeFn_smul r₁ (valCLM k hδ (toHdisc hF₁ hF₁K k hδ)),
    Lp.coeFn_smul r₂ (valCLM k hδ (toHdisc hF₂ hF₂K k hδ))]
    with x h1 h2 h3 h4 h5 h6
  rw [h4, Pi.add_apply, h5, h6, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  change H.val (toHdisc hF hFK k hδ) x =
    r₁ * H.val (toHdisc hF₁ hF₁K k hδ) x + r₂ * H.val (toHdisc hF₂ hF₂K k hδ) x
  rw [h1, h2, h3, h]

variable (C : NTChart sphTree2 ntCentre2) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "hd" => Neck.δ_nonneg C.δ C.h0 C.hmono 0

/-! ## 1. The disc blocks -/

/-- **The disc blocks are `O(|c|)`.** -/
theorem g6_disc_bound (i : Fin C.A.nd) (k : NN) :
    ∃ K, 0 ≤ K ∧ ∀ (a : ℂ) (hR : G6Far C (glLength a)),
      ‖(g6W C hβ (glLength a) (nodeSa_c_ne_zero a)).1 (i, k)‖ ≤ K * ‖nodeSa_c a‖ := by
  rcases hcen : C.A.center i with z₀ | z₀
  · -- a disc of the main sphere
    refine ⟨0, le_rfl, fun a hR => ?_⟩
    rw [zero_mul]
    have h0 : ntSecDisc C.A (g6Zeta β (glLength a) (nodeSa_c a)) i k = 0 := by
      funext p
      simp only [ntSecDisc, Pi.zero_apply]
      by_cases hp : discCut p = 0
      · rw [hp, zero_mul]
      rw [g6_main_disc C hβ hR _ i z₀ p hcen (discD_of_discCut_ne hp), map_zero, mul_zero]
    change ‖toHdisc (ntContDiff_secDisc sphTree2.chartsOnto (contMDiff_g6Zeta hβ _
      (nodeSa_c_ne_zero a)) i k) (ntTsupport_secDisc i k) (3 + 0) hd‖ ≤ 0
    rw [toHdisc_eq_zero _ _ _ _ h0, norm_zero]
  · -- a disc of the ghost sphere
    obtain ⟨δ, hδ, hdist⟩ := g3t_disc_bound C
    set gi : ℝ × ℝ → S2 := fun p => (extChartAt 𝓘(ℝ, E2) z₀).symm
      (sphTree2.X.place (Sum.inr z₀) (C.A.ε i) p) with hgidef
    have hgi : ∀ p, sphTree2.X.discPt (C.A.center i) (C.A.ε i) p = Sum.inr (gi p) := fun p => by
      rw [hcen, g6_discPt_inr]; rfl
    have hgis : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ gi := by
      have h := (ContMDiff.sumElim (contMDiff_const (c := (pt 2 : S2)))
        (contMDiff_id (I := 𝓘(ℝ, E2)) (M := S2))).comp
        (contMDiff_discPt sphTree2.chartsOnto (C.A.center i) (C.A.ε i))
      convert h using 1
      funext p
      simp only [Function.comp, hgi p, Sum.elim_inr, id]
    have hdist' : ∀ p ∈ closedDisc, δ ≤ ‖((gi p : S2) : E3) - ((pt 2 : S2) : E3)‖ :=
      fun p hp => by have := hdist i p hp; rwa [hgi p] at this
    have hne : ∀ p ∈ closedDisc, gi p ≠ pt 2 := fun p hp h => by
      have := hdist' p hp; rw [h, sub_self, norm_zero] at this; linarith
    set U : Set (ℝ × ℝ) := {p | gi p ≠ pt 2}
    have hUo : IsOpen U := isOpen_ne_fun hgis.continuous continuous_const
    have hF : ∀ u : ℂ, ContDiff ℝ ∞ fun p => discCut p * crd k (g6g (u * sig (gi p))) := by
      intro u
      refine p1ce_contDiff_mul_of_closed contDiff_discCut (fun p hp => discCut_eq_zero hp)
        isCompact_closedDisc.isClosed hUo hne ?_
      intro p hp
      have hsig : ContDiffAt ℝ ∞ (fun p => sig (gi p)) p :=
        contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_holChart 1 (by norm_num)
          ((mem_sig_source_iff _).2 hp)).comp p hgis.contMDiffAt)
      exact ((g6_contDiff_crd k).contDiffAt.comp p (contDiff_g6g.contDiffAt.comp p
        (contDiffAt_const.mul hsig))).contDiffWithinAt
    have hFK : ∀ u : ℂ, tsupport (fun p => discCut p * crd k (g6g (u * sig (gi p)))) ⊆
        closedDisc := fun u => (tsupport_mul_subset_left).trans tsupport_discCut
    refine ⟨‖toHdisc (hF 1) (hFK 1) (3 + 0) hd‖ + ‖toHdisc (hF Complex.I) (hFK Complex.I) (3 + 0) hd‖,
      by positivity, fun a hR => ?_⟩
    set R := glLength a
    set c := nodeSa_c a
    have hcn : ‖c‖ = Real.exp (-2 * Real.pi * (R + 2)) := nodeSa_norm_c a
    have hval : ∀ p ∈ closedDisc,
        g6Zeta β R c (sphTree2.X.discPt (C.A.center i) (C.A.ε i) p) = g6g (c * sig (gi p)) := by
      intro p hp
      rw [hgi p]
      erw [g6Zeta_inr]
      rw [g6Km, if_neg (hne p hp), g6HP]
      have hb : nodeSec_b β R (c * sig (gi p)) = 0 := by
        refine nodeSec_b_eq_zero hβ ?_
        have hd2 : 2 * Real.exp (-Real.pi * R) < ‖((gi p : S2) : E3) - ((pt 2 : S2) : E3)‖ := by
          have := hR i p hp; rwa [hgi p] at this
        by_cases hneg : gi p = -pt 2
        · rw [hneg, nodeSa_sig_neg_pt2, mul_zero, norm_zero]; positivity
        rw [nodeSa_sig_eq_inv hneg (hne p hp), norm_mul, norm_inv, hcn]
        have hχ : Real.exp (-Real.pi * R) < ‖nodeU_chart (gi p)‖ := by
          rw [g3_norm_chi hneg]
          have := nb_norm_sub_le_phi hneg
          linarith
        have hpos : 0 < Real.exp (-Real.pi * R) := Real.exp_pos _
        rw [← div_eq_mul_inv, div_le_iff₀ (hpos.trans hχ)]
        calc Real.exp (-2 * Real.pi * (R + 2))
            = Real.exp (-2 * Real.pi * (R / 2 + 2)) * Real.exp (-Real.pi * R) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-2 * Real.pi * (R / 2 + 2)) * ‖nodeU_chart (gi p)‖ :=
              mul_le_mul_of_nonneg_left hχ.le (Real.exp_pos _).le
      rw [hb, g6P_zero, one_smul]
    have hfun : ntSecDisc C.A (g6Zeta β R c) i k = fun p =>
        c.re * (discCut p * crd k (g6g (1 * sig (gi p)))) +
          c.im * (discCut p * crd k (g6g (Complex.I * sig (gi p)))) := by
      funext p
      simp only [ntSecDisc]
      by_cases hp : p ∈ closedDisc
      · rw [hval p hp, g6g_mul, one_mul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ring
      · rw [discCut_eq_zero hp]; ring
    change ‖toHdisc (ntContDiff_secDisc sphTree2.chartsOnto (contMDiff_g6Zeta hβ R
      (nodeSa_c_ne_zero a)) i k) (ntTsupport_secDisc i k) (3 + 0) hd‖ ≤ _
    rw [g6_toHdisc_comb hd _ _ (hF 1) (hFK 1) (hF Complex.I) (hFK Complex.I) c.re c.im hfun]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := Complex.abs_re_le_norm c
    have h2 := Complex.abs_im_le_norm c
    calc _ ≤ ‖c‖ * ‖toHdisc (hF 1) (hFK 1) (3 + 0) hd‖ +
          ‖c‖ * ‖toHdisc (hF Complex.I) (hFK Complex.I) (3 + 0) hd‖ :=
          add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      _ = _ := by ring

/-! ## 2. The neck blocks -/

/-- **The main neck block** is `e^{-πR}` times a shift of a profile independent of `a`. -/
theorem g6_neck_main_bound {R : ℝ} (hR : 4 ≤ R) (k : NN) :
    ‖toH (3 + 0) hd (isTest_g6Gm hβ hR k)‖ ≤
      (Fintype.card (Polyfold.CylinderSobolev.idx (3 + 0)) * ‖toH (3 + 0) hd (isTest_g6G0 hβ k)‖) *
        Real.exp ((C.δ 0 - 2 * Real.pi) * R / 2) := by
  have e : toH (3 + 0) hd (isTest_g6Gm hβ hR k) =
      Real.exp (-Real.pi * R) • Neck.shH (R / 2) 0 (toH (3 + 0) hd (isTest_g6G0 hβ k)) := by
    rw [Neck.shH_toH, ← g6_toH_smul]
    exact g6_toH_congr hd (g6Gm_eq hβ hR k) _ _
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h := Neck.norm_shH_le (R / 2) 0 (toH (3 + 0) hd (isTest_g6G0 hβ k))
  have hR0 : |R / 2| = R / 2 := abs_of_nonneg (by linarith)
  rw [hR0] at h
  calc Real.exp (-Real.pi * R) * ‖Neck.shH (R / 2) 0 (toH (3 + 0) hd (isTest_g6G0 hβ k))‖
      ≤ Real.exp (-Real.pi * R) * (Fintype.card (Polyfold.CylinderSobolev.idx (3 + 0)) * Real.exp (C.δ 0 * (R / 2)) *
          ‖toH (3 + 0) hd (isTest_g6G0 hβ k)‖) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by
      have : Real.exp (-Real.pi * R) * Real.exp (C.δ 0 * (R / 2)) =
          Real.exp ((C.δ 0 - 2 * Real.pi) * R / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← this]; ring

/-- **The ghost neck block** is a neck tail. -/
theorem g6_neck_ghost_bound (k : NN) :
    ∃ K, 0 ≤ K ∧ ∀ a : ℂ, 0 ≤ glLength a →
      ‖toH (3 + 0) hd (isTest_g6Gg hβ a k)‖ ≤
        K * Real.exp ((C.δ 0 - 2 * Real.pi) * glLength a / 2) := by
  have hg : ContDiff ℝ ∞ fun w : ℂ => crd k (g6g w) := (g6_contDiff_crd k).comp contDiff_g6g
  obtain ⟨K0, hK0, hb⟩ := nt_neck_tail_bound (isCutoff_g6F hβ) hd
  obtain ⟨M, hM, hB⟩ := exists_ntDirBound hg 1
  refine ⟨K0 * M * Real.exp (C.δ 0), by positivity, fun a hR => ?_⟩
  set R := glLength a
  set c' : ℂ := nodeSa_c a * (Real.exp (2 * Real.pi) : ℂ)
  have hc' : ‖c'‖ = Real.exp (-2 * Real.pi * (R + 1)) := by
    rw [norm_mul, nodeSa_norm_c, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    congr 1; ring
  have e : toH (3 + 0) hd (isTest_g6Gg hβ a k) = ntTailH hd (isCutoff_g6F hβ) hg (R / 2) c' :=
    g6_toH_congr hd (g6Gg_eq_ntTail hβ a k) _ _
  have hcr : ‖c'‖ * Real.exp (2 * Real.pi * (R / 2 + 1)) ≤ 1 := by
    rw [hc', ← Real.exp_add]
    refine Real.exp_le_one_iff.2 ?_
    nlinarith [Real.pi_pos]
  rw [e]
  refine (hb _ hg 1 M (R / 2) c' hM (by linarith) hB hcr).trans (le_of_eq ?_)
  rw [hc', mul_assoc (K0 * M), mul_assoc (K0 * M), ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-! ## 3. The norm of `g6W` -/

lemma g6_exp_tendsto (K ε : ℝ) (hε : 0 < ε) :
    ∃ R₁, ∀ R, R₁ ≤ R → K * Real.exp ((C.δ 0 - 2 * Real.pi) * R / 2) < ε := by
  have hneg : (C.δ 0 - 2 * Real.pi) / 2 < 0 := by linarith [C.hδ 0]
  have h1 : Tendsto (fun R : ℝ => (C.δ 0 - 2 * Real.pi) / 2 * R) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg hneg
  have h2 : Tendsto (fun R : ℝ => K * Real.exp ((C.δ 0 - 2 * Real.pi) / 2 * R)) atTop
      (𝓝 (K * 0)) := (Real.tendsto_exp_atBot.comp h1).const_mul K
  rw [mul_zero] at h2
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (h2.eventually (gt_mem_nhds hε))
  refine ⟨R₁, fun R hR => ?_⟩
  have := hR₁ R hR
  have e : (C.δ 0 - 2 * Real.pi) * R / 2 = (C.δ 0 - 2 * Real.pi) / 2 * R := by ring
  rw [e]
  exact this

/-- **`‖g6W‖ < ε` once `R(a)` is large.** -/
theorem g6W_small (hs0 : ∀ o, C.A.s0 o = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₁, 4 ≤ R₁ ∧ ∀ a : ℂ, R₁ ≤ glLength a → G6Far C (glLength a) →
      ‖g6W C hβ (glLength a) (nodeSa_c_ne_zero a)‖ < ε := by
  choose KD hKD hD using fun ik : Fin C.A.nd × NN => g6_disc_bound C hβ ik.1 ik.2
  choose KG hKG hG using fun k : NN => g6_neck_ghost_bound C hβ k
  set KM : NN → ℝ := fun k => Fintype.card (Polyfold.CylinderSobolev.idx (3 + 0)) * ‖toH (3 + 0) hd (isTest_g6G0 hβ k)‖
  set K : ℝ := ∑ ik, KD ik + ∑ k, KG k + ∑ k, KM k with hK
  have hKM0 : ∀ k, 0 ≤ KM k := fun k => by positivity
  have hKDle : ∀ ik, KD ik ≤ K := fun ik => by
    have h1 : KD ik ≤ ∑ ik, KD ik := Finset.single_le_sum (fun j _ => hKD j) (Finset.mem_univ ik)
    have h2 : 0 ≤ ∑ k, KG k := Finset.sum_nonneg fun k _ => hKG k
    have h3 : 0 ≤ ∑ k, KM k := Finset.sum_nonneg fun k _ => hKM0 k
    linarith
  have hKG' : ∀ k, KG k ≤ K := fun k => by
    have h1 : KG k ≤ ∑ k, KG k := Finset.single_le_sum (fun j _ => hKG j) (Finset.mem_univ k)
    have h2 : 0 ≤ ∑ ik, KD ik := Finset.sum_nonneg fun k _ => hKD k
    have h3 : 0 ≤ ∑ k, KM k := Finset.sum_nonneg fun k _ => hKM0 k
    linarith
  have hKM : ∀ k, KM k ≤ K := fun k => by
    have h1 : KM k ≤ ∑ k, KM k := Finset.single_le_sum (fun j _ => hKM0 j) (Finset.mem_univ k)
    have h2 : 0 ≤ ∑ ik, KD ik := Finset.sum_nonneg fun k _ => hKD k
    have h3 : 0 ≤ ∑ k, KG k := Finset.sum_nonneg fun k _ => hKG k
    linarith
  obtain ⟨R₂, hR₂⟩ := g6_exp_tendsto C K (ε / 2) (by linarith)
  refine ⟨max 4 R₂, le_max_left _ _, fun a hRa hR => ?_⟩
  set R := glLength a
  have hR4 : 4 ≤ R := (le_max_left _ _).trans hRa
  set E := Real.exp ((C.δ 0 - 2 * Real.pi) * R / 2) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hcE : ‖nodeSa_c a‖ ≤ E := by
    rw [nodeSa_norm_c, hE]
    refine Real.exp_le_exp.2 ?_
    nlinarith [C.hδ0, Real.pi_pos]
  have hKE : K * E < ε / 2 := hR₂ R ((le_max_right _ _).trans hRa)
  have hK0 : 0 ≤ K := by
    have h1 : 0 ≤ ∑ ik, KD ik := Finset.sum_nonneg fun k _ => hKD k
    have h2 : 0 ≤ ∑ k, KG k := Finset.sum_nonneg fun k _ => hKG k
    have h3 : 0 ≤ ∑ k, KM k := Finset.sum_nonneg fun k _ => hKM0 k
    linarith
  have hbound : ‖g6W C hβ R (nodeSa_c_ne_zero a)‖ ≤ K * E := by
    refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun ik => ?_,
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ok => ?_⟩
    · exact (hD ik a hR).trans (mul_le_mul (hKDle ik) hcE (norm_nonneg _) hK0)
    · obtain ⟨o, k⟩ := ok
      rcases twoSpheres_nodal_cases (g3t_node_nodal C o) with ho | ho
      · rw [g6_blk_inl C hβ hs0 hR4 (nodeSa_c_ne_zero a) ho k]
        refine norm_prod_le_iff.2 ⟨by rw [norm_zero]; positivity, ?_⟩
        exact (g6_neck_main_bound C hβ hR4 k).trans (mul_le_mul_of_nonneg_right (hKM k) hE0)
      · rw [g6_blk_inr C hβ hs0 a ho k]
        refine norm_prod_le_iff.2 ⟨by rw [norm_zero]; positivity, ?_⟩
        exact (hG k a (by linarith)).trans (mul_le_mul_of_nonneg_right (hKG' k) hE0)
  linarith

end GWMemoir
