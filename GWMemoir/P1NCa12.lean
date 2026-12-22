import GWMemoir.P1NCa11

/-!
# The parameters of the transitions near one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73) and
Lemmas 3.14–3.17, for the transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a nodal map with
one node, whose ghost sphere carries two marked points.

* `p1nc1Sc_inj`: the scalings are injective;
* **`p1nc1_par`**: along sc-smooth data `a(s)`, `c(s)`, `w(s)` near an isomorphism `e` of the first
  sphere there are parameters `GWMemoir.P1ncPar` with `D_A(e₀) = 1/w₀`, `D_A(e₁) = 1/w₁`,
  `D_B(e₀) = e₀`, `D_C(e₀) = e₀`, `D_C(e₁) = e₁`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "mI" => Complex.I
local notation "kI" => (1 - Complex.I)

lemma p1nc1Sc_inj (c : ℂ) : Injective (p1nc1Sc c) := by
  by_cases hc : c = 0
  · intro y y' h
    rwa [p1nc1Sc, p1nc1Sc, dif_pos hc, dif_pos hc] at h
  · intro y y' h
    rw [p1nc1Sc_of hc, p1nc1Sc_of hc] at h
    exact (sdlJ_scale c hc).injective h

lemma p1nc1Sc_pt0 {c : ℂ} (hc : c ≠ 0) : p1nc1Sc c (pt 0) = nodeU_chart.symm c := by
  rw [← nodeSa_chi_symm_one, p1nc1Sc_chi hc, mul_one]

/-- The Möbius map of the ghost sphere is the identity over `c₁c₂ = 0`, and it fixes `e₀`, `e₁` near
such a point. -/
lemma p1nc1_domC_marks {q : ℂ × p1ccPar} (h : q ∈ p1mxU mI kI) {K1 K2 Dm : ℂ × p1ccPar → ℂ}
    (e1 : K1 q = p1mxK1 mI kI q) (e2 : K2 q = p1mxK2 q)
    (e3 : Complex.exp (2 * Real.pi * Dm q) = p1mxQm kI q) (hq : q ∈ p1ttLa K1 K2)
    (hs : ‖q.2.1 * sdnl_cZ q.1 * p1ccS mI kI q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2‖ < 1) :
    p1Mob (p1ttCg K1 K2 Dm q) (pt 0) = pt 0 ∧ p1Mob (p1ttCg K1 K2 Dm q) (pt 1) = pt 1 := by
  have key : ∀ t : ℂ, ‖t‖ = 1 →
      1 + q.2.1 * sdnl_cZ q.1 * p1ccS mI kI q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2 * t ≠ 0 := by
    intro t ht h0
    have h1 := congrArg norm (eq_neg_of_add_eq_zero_right h0)
    rw [norm_mul, ht, mul_one, norm_neg, norm_one] at h1
    exact absurd h1 hs.ne
  have k1 := key 1 norm_one
  have kI' := key mI Complex.norm_I
  constructor
  · rw [← nodeSa_chi_symm_one, p1mx_domC h e1 e2 e3 hq k1]
    rw [mul_one] at k1
    rw [p1cc_DC_one h (by ring) k1]
  · rw [← nodeSa_chi_symm_I, p1mx_domC h e1 e2 e3 hq kI', p1cc_DC_I h kI']

/-- **The parameters of a transition near one node.** -/
theorem p1nc1_par {S : ScBanach} {U : Set (S 0)} (hU : IsOpen U) {s₀ : S 0} (hs₀ : s₀ ∈ U)
    {a c : S 0 → ℂ} {w : S 0 → ℂ × ℂ} (has : IsScSmooth (F := ScBanach.const ℂ) U a)
    (hcs : IsScSmooth (F := ScBanach.const ℂ) U c)
    (hws : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) U w) (hc : ∀ s ∈ U, c s ≠ 0)
    (ha₀ : a s₀ = 0) (hw : (w s₀).1 ≠ (w s₀).2) {e : p1Conf3} {c₀' : ℂ} (hc₀' : c₀' ≠ 0)
    (he2 : p1Mob e (pt 2) = pt 2) (h0 : p1Mob e (pt 0) = p1ttU (w s₀).1)
    (h1 : p1Mob e (pt 1) = p1ttU (w s₀).2)
    (hcc : p1Mob e (nodeU_chart.symm c₀') = nodeU_chart.symm (c s₀)) :
    ∃ (V : Set (S 0)) (P : S 0 → ℂ × p1ccPar) (K1 K2 Dp Dm : ℂ × p1ccPar → ℂ)
      (M : ℝ) (Vw : Set p1ccPar), V ⊆ U ∧
      P1ncPar V s₀ a c (fun s => (P s).2.1) P (p1ccB (p1mxQp mI kI) (p1mxQm kI)) K1 K2 Dp Dm M Vw
        (p1mxUA mI kI) (p1mxCA mI kI) ∧
      (P s₀).2.1 = c₀' ∧ (∀ y, p1Mob (p1mxCA mI kI (P s₀)) y = p1Mob e y) ∧
      (∀ y, p1Mob (p1ttCg K1 K2 Dm (P s₀)) y = y) ∧
      ∀ s ∈ V, p1Mob (p1mxCA mI kI (P s)) (pt 0) = p1ttU (w s).1 ∧
        p1Mob (p1mxCA mI kI (P s)) (pt 1) = p1ttU (w s).2 ∧
        p1Mob (p1ttCf K1 K2 Dp (P s)) (pt 0) = pt 0 ∧
        p1Mob (p1ttCg K1 K2 Dm (P s)) (pt 0) = pt 0 ∧
        p1Mob (p1ttCg K1 K2 Dm (P s)) (pt 1) = pt 1 ∧
        p1pm (Complex.exp (2 * Real.pi * (Dm (P s) - Dp (P s)))) (P s).1 = a s := by
  have hUd := p1nsi_isScDomain hU
  have hzs : IsScSmooth (F := ScBanach.const (ℂ × ℂ × ℂ × ℂ)) U
      fun s => (c s, a s, (w s).1, (w s).2) := by
    have e1 := p1cc_sm_comp (f := fun v : ℂ => (v, (0 : ℂ), (0 : ℂ), (0 : ℂ)))
      (by fun_prop) hU hcs
    have e2 := p1cc_sm_comp (f := fun v : ℂ => ((0 : ℂ), v, (0 : ℂ), (0 : ℂ)))
      (by fun_prop) hU has
    have e3 := p1cc_sm_comp (f := fun v : ℂ × ℂ => ((0 : ℂ), (0 : ℂ), v.1, v.2))
      (by fun_prop) hU hws
    refine IsScSmooth.congr hUd (fun s _ => ?_) ((e1.add hUd e2).add hUd e3)
    change (c s + 0 + 0, 0 + a s + 0, 0 + 0 + (w s).1, 0 + 0 + (w s).2) = _
    simp only [add_zero, zero_add]
  obtain ⟨b1, b2, b3⟩ := p1nc1_base hw he2 h0 h1 (hc s₀ hs₀) hc₀' hcc
  obtain ⟨V, P, w₀, K1, K2, Dp, Dm, M, Vw, hVo, hsV, hVU, hw₀, hP₀, hPs, hC, hPV⟩ :=
    p1mx_par_sc hU hzs hs₀ ha₀ hw b1
  have hVd := p1nsi_isScDomain hVo
  have hw₀' : w₀ = (c₀', p1ccAB (w s₀).1 (w s₀).2) := by rw [hw₀]; exact Prod.ext b2 rfl
  have hP2 : (P s₀).2 = w₀ := by rw [hP₀]
  have hP1 : (P s₀).1 = 0 := by rw [hP₀]
  have hPc : (P s₀).2.1 = c₀' := by rw [hP2, hw₀']
  have hPat : ContinuousAt P s₀ :=
    (hPs.isSc1.isSc0.continuousOn_base : ContinuousOn P V).continuousAt (hVo.mem_nhds hsV)
  have hcz : sdnl_cZ (P s₀).1 = 0 := by rw [hP1, sdnl_cZ_zero]
  obtain ⟨-, u1, -, -, u5, u6, -, u8⟩ := hPV s₀ hsV
  have hS : ContinuousAt (fun q : ℂ × p1ccPar => q.2.1 * sdnl_cZ q.1 *
      p1ccS mI kI q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2) (P s₀) := by
    obtain ⟨h1, h2, -, -⟩ := p1mx_coord_smooth
    exact (h1.continuous.continuousAt.mul h2.continuous.continuousAt).mul
      (p1mx_S_smoothAt mI kI (p1ccOk.E_ne u1.1)).continuousAt
  have hev : ∀ᶠ s in 𝓝 s₀, ‖(P s).2.1 * sdnl_cZ (P s).1 *
      p1ccS mI kI (P s).2.1 (sdnl_cZ (P s).1) (P s).2.2.1 (P s).2.2.2‖ < 1 ∧ (P s).2.1 ≠ 0 := by
    refine (hPat.eventually (hS.norm.eventually (gt_mem_nhds ?_))).and
      (hPat.snd.fst.eventually_ne ?_)
    · change ‖(P s₀).2.1 * sdnl_cZ (P s₀).1 * _‖ < 1
      rw [hcz, mul_zero, zero_mul, norm_zero]; exact one_pos
    · rw [hPc]; exact hc₀'
  have hla₀ : P s₀ ∈ p1ttLa K1 K2 := p1ttLa_zero hP1
  obtain ⟨V', hV', hV'o, hsV'⟩ := eventually_nhds_iff.1 (hev.and (hPat.eventually
    ((p1tt_families hC.k1_smooth hC.k2_smooth hC.dp_smooth hC.dm_smooth).1.mem_nhds hla₀)))
  have hV₁o : IsOpen (V ∩ V') := hVo.inter hV'o
  have hV₁d := p1nsi_isScDomain hV₁o
  have hla : ∀ s ∈ V ∩ V', P s ∈ p1ttLa K1 K2 := fun s hs => (hV' s hs.2).2
  have hsc : ∀ s ∈ V ∩ V', ∀ y, p1Mob (p1mxCA mI kI (P s)) (p1nc1Sc (P s).2.1 y) =
      p1nc1Sc (c s) (p1Mob (p1ttCf K1 K2 Dp (P s)) y) := fun s hs y => by
    obtain ⟨u0, u1, -, -, u5, u6, u7, -⟩ := hPV s hs.1
    have hcs0 := hc s (hVU hs.1)
    rw [p1nc1Sc_of (hV' s hs.2).1.2, p1nc1Sc_of hcs0]
    exact p1mx_CA_scale u1 u5 u6 u7 (hla s hs) (hV' s hs.2).1.2 hcs0 u0.c1 y
  refine ⟨V ∩ V', P, K1, K2, Dp, Dm, M, Vw, inter_subset_left.trans hVU,
    { isOpen := hV₁o
      mem := ⟨hsV, hsV'⟩
      P_smooth := hPs.of_subset hV₁d inter_subset_left
      P_zero := hP1
      coef := hP2 ▸ P1tc1Coef.of_mx hC
      Λ_open := p1mx_isOpen_UA mI kI
      cA_smooth := fun κ hκ => p1mx_CA_smooth hκ
      c'_smooth := p1cc_sm_comp (f := fun q : ℂ × p1ccPar => q.2.1) (by fun_prop) hV₁o
        (hPs.of_subset hV₁d inter_subset_left)
      c'_ne := fun s hs => (hV' s hs.2).1.2
      P_mem := fun s hs => (hPV s hs.1).2.1
      P_la := fun s hs => hla s hs
      P_bf := fun s hs => (hPV s hs.1).2.2.1
      zero := fun s hs => (hPV s hs.1).2.2.2.1
      scale := hsc }, hPc, fun y => ?_, fun y => ?_, fun s hs => ?_⟩
  · rw [hP₀]; exact (b3 _ hw₀').2 y
  · have h : p1Mob (p1ttCg K1 K2 Dm (P s₀)) = p1Mob p1Std := p1tt_mob_ext fun i => by
      have hA := p1ccOk.A_ne u1.1
      have key : ∀ t : ℂ, p1Mob (p1ttCg K1 K2 Dm (P s₀)) (nodeU_chart.symm t) =
          nodeU_chart.symm t := fun t => by
        rw [p1mx_domC u1.1 u5 u6 u8 hla₀ (by
          rw [hcz, mul_zero, zero_mul, zero_mul, add_zero]; exact one_ne_zero),
          p1cc_DC_zero hA (by rw [hcz, mul_zero])]
      rw [p1Mob_std]
      fin_cases i
      · have := key 1; rwa [nodeSa_chi_symm_one] at this
      · have := key mI; rwa [nodeSa_chi_symm_I] at this
      · have := key 0; rwa [nodeSa_chi_symm_zero] at this
    rw [h, p1Mob_std]
  · obtain ⟨u0, u1, u3, -, u5, u6, u7, u8⟩ := hPV s hs.1
    obtain ⟨m0, m1⟩ := p1nc1_CA_marks u1 u0
    obtain ⟨n0, n1⟩ := p1nc1_domC_marks u1.1 u5 u6 u8 (hla s hs) (hV' s hs.2).1.1
    have hE : Complex.exp (2 * Real.pi * (Dm (P s) - Dp (P s))) =
        p1mxQp mI kI (P s) * p1mxQm kI (P s) := by
      rw [← u7, ← u8, ← Complex.exp_add]; congr 1; ring
    refine ⟨m0, m1, p1nc1Sc_inj (c s) ?_, n0, n1, by rw [hE]; exact u3⟩
    have hcs0 := hc s (hVU hs.1)
    have hc'0 := (hV' s hs.2).1.2
    rw [← hsc s hs, p1nc1Sc_pt0 hc'0, p1nc1Sc_pt0 hcs0, p1mx_domA u1 (p1ccOk.F_ne u1.1)]
    congr 1
    have k1 : (P s).2.2.1 + (P s).2.2.2 * (P s).2.1 * 1 ≠ 0 := by
      rw [mul_one]; exact p1ccOk.F_ne u1.1
    have e := p1cc_DA_DB u1.1 k1
    rw [mul_one, p1cc_DB_one u1.1, mul_one] at e
    rw [e]; exact u0.c1

end GWMemoir
