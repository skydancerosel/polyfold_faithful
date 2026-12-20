import GWMemoir.P1BunG13

/-!
# The zeros of the filled section of a chart on `sphTree2` over every gluing parameter of the
chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116),
Propositions 4.7, 4.23 (pp. 102–118) and Theorem 1.12 (p. 9), on a chart
`C : NTChart sphTree2 ntCentre2` with local addition `p1NLoc` and necks `s₀ = 1`.

`GWMemoir.nt_fillG_zero_iff_glued_sphTree2_smoothO` identifies the zeros of `f′` over `a ≠ 0`
with the holomorphic glued maps for `R(a) > R₀`, with `R₀` built from a distance `δ > 0` of the
closed discs to the nodal points obtained by compactness (`GWMemoir.g3t_disc_bound`).  The far
bound `σ_far = ntSpFar C` of the necks gives this distance explicitly: a point `z` of a closed
disc read in the neck chart of its sphere has `|χ(z)| ≥ e^{-2π σ_far}` (`p1bz_disc_chi`).  The
gluing parameters of the domain of the patching have `R(a) > 2 ntSpSig + 6 > 2 σ_far`
(`ntSpA1 = glSmall (2 ntSpSig + 6)`), so the disc points are away from the glued region for
every `a` of the chart:

* **`p1bz_disc_far`**: for `R > 2 σ_far`, every disc point `z` (on either sphere) has
  `z = -e₂` or `2 e^{-π R} < ‖φ(z)‖`;
* **`p1bz_zero_iff_regO`**: as `GWMemoir.nt_fillG_zero_iff_glued_sphTree2_regO`, for every
  `(a, x)` of `O` with `‖a‖ < ntSpA1 C`, `a ≠ 0`, no further bound on `R(a)`;
* **`p1bz_zero_iff_smoothO`**: there is `r₀ > 0` such that `f′(a, x) = 0` iff the glued map is
  holomorphic, for every `(a, x)` of `O` with `x` a smooth point, `‖x‖ < r₀`, `a ≠ 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist isCutoff_stdCutoff)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

section Two

variable (C : NTChart sphTree2 ntCentre2)

/-! ## 1. The disc points read in the necks -/

lemma p1bz_farBound : ntFarBound C.A (ntSpFar C) :=
  (ntExists_farBound sphTree2.chartsOnto C.hG).choose_spec

lemma p1bz_secT_cover (ζ : ℂ) : ∃ a : Fin 2, ζ ∈ secT a := by
  by_cases h : ζ.re ≤ 0
  · exact ⟨0, by simp [secT, h]⟩
  · refine ⟨1, ?_⟩
    simp only [secT, if_true]
    change -(‖ζ‖ / 2) ≤ ζ.re
    have : 0 ≤ ‖ζ‖ / 2 := by positivity
    linarith [not_le.1 h]

/-- **A disc point read in a neck chart is at least `e^{-2π σ_far}` from the node.** -/
theorem p1bz_disc_hol (i : Fin C.A.nd) {q : ℝ × ℝ} (hq : q ∈ closedDisc) (o : Fin C.A.nn)
    (hs : sphTree2.X.discPt (C.A.center i) (C.A.ε i) q ∈ (C.A.hol o).source) :
    Real.exp (-2 * Real.pi * ntSpFar C) ≤
      ‖C.A.hol o (sphTree2.X.discPt (C.A.center i) (C.A.ε i) q)‖ := by
  set y := sphTree2.X.discPt (C.A.center i) (C.A.ε i) q
  set w := C.A.hol o y
  have hpi := Real.pi_pos
  have hF := p1bz_farBound C
  have hw0 : w ≠ 0 := by
    intro h
    have hn : C.A.hol o (C.A.node o) = 0 := (C.A.isHol o).2.1
    have hns : C.A.node o ∈ (C.A.hol o).source := (C.A.isHol o).1
    exact C.hG.avoid i q hq o ((C.A.hol o).injOn hs hns (h.trans hn.symm))
  have hσ1 : C.A.s0 o + 1 ≤ ntSpFar C := hF.1 o
  by_cases hsm : ‖w‖ < rN (C.A.s0 o)
  · obtain ⟨a, ha⟩ := p1bz_secT_cover w
    have hK : q ∈ KDn C.A i o a := by
      refine ⟨hq, subset_tsupport _ ?_, ha⟩
      change chiSN (C.A.hol o) (C.A.s0 o) y ≠ 0
      rw [chiSN_of_mem hs]
      refine (Real.smoothTransition.pos_of_pos ?_).ne'
      refine div_pos ?_ (gN_den_pos _)
      rw [← rN_sq]
      exact sub_pos.2 (pow_lt_pow_left₀ hsm (norm_nonneg _) two_ne_zero)
    have h := hF.2 i o a q hK
    change -Real.log ‖w‖ / (2 * Real.pi) ≤ ntSpFar C at h
    rw [div_le_iff₀ (by positivity)] at h
    have hl : -2 * Real.pi * ntSpFar C ≤ Real.log ‖w‖ := by linarith
    calc Real.exp (-2 * Real.pi * ntSpFar C) ≤ Real.exp (Real.log ‖w‖) := Real.exp_le_exp.2 hl
      _ = ‖w‖ := Real.exp_log (norm_pos_iff.2 hw0)
  · refine le_trans ?_ (not_lt.1 hsm)
    rw [rN]
    exact Real.exp_le_exp.2 (by nlinarith)

lemma p1bz_hol_inl {o : Fin C.A.nn} (ho : C.A.node o = Sum.inl (pt 2)) :
    C.A.hol o = holChartInl := by
  rw [C.hA o, sphTree2_nodeChart _ (g3t_node_nodal C o), ho]; rfl

lemma p1bz_hol_inr {o : Fin C.A.nn} (ho : C.A.node o = Sum.inr (pt 2)) :
    C.A.hol o = holChartInr := by
  rw [C.hA o, sphTree2_nodeChart _ (g3t_node_nodal C o), ho]; rfl

/-- **The disc points, read in `χ`, are at least `e^{-2π σ_far}` from `e₂`**, on both
spheres. -/
theorem p1bz_disc_chi (i : Fin C.A.nd) {q : ℝ × ℝ} (hq : q ∈ closedDisc) (z : S2)
    (hz : sphTree2.X.discPt (C.A.center i) (C.A.ε i) q = Sum.inl z ∨
      sphTree2.X.discPt (C.A.center i) (C.A.ε i) q = Sum.inr z) (hz2 : z ≠ -pt 2) :
    Real.exp (-2 * Real.pi * ntSpFar C) ≤ ‖nodeU_chart z‖ := by
  have hmem : s(Sum.inl (pt 2), Sum.inr (pt 2)) ∈ sphTree2.X.nodes := ⟨p1nbJ, rfl⟩
  have hzs : z ∈ (holChart (-1) (by norm_num)).source := (nodeSa_mem_chi_source_iff z).2 hz2
  rcases hz with hz | hz
  · obtain ⟨o, ho⟩ := C.A.nodal_node _ hmem (Sum.inl (pt 2)) (Sym2.mem_mk_left _ _)
    have hh := p1bz_hol_inl C ho
    have hs : sphTree2.X.discPt (C.A.center i) (C.A.ε i) q ∈ (C.A.hol o).source := by
      rw [hz, hh, holChartInl, OpenPartialHomeomorph.lift_openEmbedding_source]
      exact ⟨z, hzs, rfl⟩
    have h := p1bz_disc_hol C i hq o hs
    rw [hz, hh] at h
    exact h.trans_eq (congrArg norm (OpenPartialHomeomorph.lift_openEmbedding_apply _ _))
  · obtain ⟨o, ho⟩ := C.A.nodal_node _ hmem (Sum.inr (pt 2)) (Sym2.mem_mk_right _ _)
    have hh := p1bz_hol_inr C ho
    have hs : sphTree2.X.discPt (C.A.center i) (C.A.ε i) q ∈ (C.A.hol o).source := by
      rw [hz, hh, holChartInr, OpenPartialHomeomorph.lift_openEmbedding_source]
      exact ⟨z, hzs, rfl⟩
    have h := p1bz_disc_hol C i hq o hs
    rw [hz, hh] at h
    exact h.trans_eq (congrArg norm (OpenPartialHomeomorph.lift_openEmbedding_apply _ _))

/-- **For `R > 2 σ_far` the disc points lie outside the glued region**: every point `z` of a
closed disc (on either sphere) has `z = -e₂` or `2 e^{-π R} < ‖φ(z)‖`. -/
theorem p1bz_disc_far {R : ℝ} (hR : 2 * ntSpFar C < R) (i : Fin C.A.nd) {q : ℝ × ℝ}
    (hq : q ∈ closedDisc) (z : S2)
    (hz : sphTree2.X.discPt (C.A.center i) (C.A.ε i) q = Sum.inl z ∨
      sphTree2.X.discPt (C.A.center i) (C.A.ε i) q = Sum.inr z) :
    z = -pt 2 ∨ 2 * Real.exp (-Real.pi * R) < ‖φp z‖ := by
  by_cases hz2 : z = -pt 2
  · exact Or.inl hz2
  · right
    have h := p1bz_disc_chi C i hq z hz hz2
    rw [p1ng_norm_phi hz2]
    have hpi := Real.pi_pos
    have : Real.exp (-Real.pi * R) < Real.exp (-2 * Real.pi * ntSpFar C) :=
      Real.exp_lt_exp.2 (by nlinarith)
    linarith

/-- On the domain of the patching, `R(a) > 2 ntSpSig + 6`. -/
lemma p1bz_len {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < ntSpA1 C) :
    2 * ntSpSig C + 6 < glLength a :=
  lt_glLength ha0 ha

lemma p1bz_far_lt_sig : ntSpFar C < ntSpSig C := by
  have : 0 ≤ ∑ j, |C.A.s0 j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  simp only [ntSpSig]; linarith [le_abs_self (ntSpFar C)]

/-! ## 2. The zeros of the filled section over every `a ≠ 0` of the chart -/

variable (hcap : NTNodeDiscs ntCentre2)

/-- **The zeros of the filled section over every `a ≠ 0` of the domain of the patching, under
`NTZeroHypO` and `P1NGlRegO`**: as `GWMemoir.nt_fillG_zero_iff_glued_sphTree2_regO`, with no
lower bound on `R(a)` beyond `‖a‖ < ntSpA1 C`. -/
theorem p1bz_zero_iff_regO (hL : C.L = p1NLoc) (hs0 : ∀ o, C.A.s0 o = 1)
    (hb : NTCapBall C (ntPtdRad C hcap)) (p : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0)
    (hp : p ∈ ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap})
    (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
    (ha0 : p.1 p1nbJ ≠ 0) (ha : ‖p.1 p1nbJ‖ < 1 / 2)
    (H : NTZeroHypO C hcap p.2) (hη : P1NGlRegO (ntKEta C p.2)) (s : Fin 3) (c : p1Conf3) :
    (p1NDomSa s (p.1 p1nbJ) ha0 ha).dbar jStd
        (p1NMapSa p1NLoc c Neck.stdCutoff (p.1 p1nbJ) (ntKEta C p.2)) = 0 ↔
      ntFillG C hcap (fun _ => ntcE C) p = 0 := by
  set a := p.1 p1nbJ with hadef
  set R := glLength a with hRdef
  set η := ntKEta C p.2
  have hpi := Real.pi_pos
  have hR : 2 * ntSpSig C + 6 < R :=
    p1bz_len C ha0 ((norm_le_pi_norm p.1 p1nbJ).trans_lt hpa)
  have hsig := ntSpSig_one C
  have hfar := p1bz_far_lt_sig C
  have hR8 : 8 < R := by linarith
  have hRf : 2 * ntSpFar C < R := by linarith
  have haj : ∀ j, p.1 j ≠ 0 := fun j => by rw [p1nb_fin_eq j]; exact ha0
  have hRj : ∀ j, (1 : ℝ) + 1 < glLength (p.1 j) / 2 := fun j => by
    rw [p1nb_fin_eq j]; linarith
  have hσ1 : ∀ o, C.A.s0 o + 1 ≤ 3 := fun o => by rw [hs0]; norm_num
  have hσ2 : ∀ j j', (3 : ℝ) + 2 < glLength (p.1 j) / 2 + C.A.s0 j' := fun j j' => by
    rw [p1nb_fin_eq j, hs0]; linarith
  have hDe := ntDeNear_ntcE C (ntCentreUp_two C) 1
  have hexp : ntExp ntCentre2 C.L η = p1NPre p1NLoc η :=
    (ntbg_exp_two C η).trans (by rw [hL])
  have hMid := g4_glHolMid_iff hs0 ha0 ha (by linarith) hη
  rw [p1NMapSa_dbar_zero_iff_gl ha0 ha p1NLoc s c _ η
    (g4_gl_mdifferentiableAt isCutoff_stdCutoff hη (by linarith))]
  constructor
  · intro h0
    obtain ⟨hi, hii, hiii⟩ := g4_pieces_of_dbar_gl isCutoff_stdCutoff hη h0
    refine nt_fillG_eq_zero_of_dbarO hb _ hp hpa hO haj H le_rfl hRj hσ1 hσ2 hDe ?_ ?_
      (hMid.2 fun y h1 _ => hiii y h1)
    · intro i q hq
      rw [hexp]
      have hd := p1bz_disc_far C hRf i (q := q) (show q ∈ closedDisc from hq.le)
      generalize hy : sphTree2.X.discPt (C.A.center i) (C.A.ε i) q = y at hd ⊢
      change S2 ⊕ S2 at y
      rcases y with z | z
      · exact hi z (hd z (Or.inl rfl))
      · exact hii z (hd z (Or.inr rfl))
    · intro o q hq1 hq3
      rw [hexp]
      rw [hs0] at hq1
      have hb' : 2 * Real.exp (-Real.pi * R) < ‖φp (nodeU_chart.symm (expPolar q))‖ := by
        rw [g3t_norm_phi_polar]
        have h6 : Real.exp (-Real.pi * R) < Real.exp (-2 * Real.pi * 3) :=
          Real.exp_lt_exp.2 (by nlinarith)
        have : Real.exp (-2 * Real.pi * 3) ≤ Real.exp (-2 * Real.pi * q.1) :=
          Real.exp_le_exp.2 (by nlinarith)
        linarith
      rcases twoSpheres_nodal_cases (g3t_node_nodal C o) with ho | ho
      · rw [g3t_polar_inl C ho]; exact hi _ (Or.inr hb')
      · rw [g3t_polar_inr C ho]; exact hii _ (Or.inr hb')
  · intro h0
    obtain ⟨hd, hn, hM⟩ := nt_fillG_zero_dbarO hb _ hp hpa hO haj H le_rfl hRj hσ1 hσ2 hDe h0
    rw [hexp] at hd hn
    have key : ∀ y : sphTree2.X.S, ∀ z : S2, (y = Sum.inl z ∨ y = Sum.inr z) →
        (z = -pt 2 ∨ 2 * Real.exp (-6 * Real.pi) < ‖φp z‖) →
        sphTree2.X.dbar jStd (p1NPre p1NLoc η) y = 0 := by
      intro y z hyz hz
      rcases C.A.cover y with ⟨i, q, hq, hy⟩ | ⟨o, hy | ⟨q, hq, hy⟩⟩
      · rw [hy]; exact hd i q hq
      · exfalso
        have hz' : z = pt 2 := by
          rcases twoSpheres_nodal_cases (g3t_node_nodal C o) with ho | ho <;>
            rw [ho] at hy <;> rcases hyz with rfl | rfl <;> first
              | exact Sum.inl.inj hy | exact Sum.inr.inj hy | exact absurd hy Sum.inl_ne_inr
              | exact absurd hy Sum.inr_ne_inl
        rw [hz', p1ng_phi_pt2, norm_zero] at hz
        rcases hz with h | h
        · exact pt_ne_neg 2 h
        · have := Real.exp_pos (-6 * Real.pi); linarith
      · rw [hs0] at hq
        have hzq : z = nodeU_chart.symm (expPolar q) := by
          rcases twoSpheres_nodal_cases (g3t_node_nodal C o) with ho | ho
          · rw [g3t_polar_inl C ho] at hy
            rcases hyz with rfl | rfl
            · exact Sum.inl.inj hy
            · exact absurd hy Sum.inr_ne_inl
          · rw [g3t_polar_inr C ho] at hy
            rcases hyz with rfl | rfl
            · exact absurd hy Sum.inl_ne_inr
            · exact Sum.inr.inj hy
        have hq3 : q.1 < 3 := by
          rcases hz with h | h
          · exact absurd (hzq ▸ h) (nodeSa_chi_symm_ne _)
          · rw [hzq, g3t_norm_phi_polar] at h
            by_contra hc
            have : Real.exp (-2 * Real.pi * q.1) ≤ Real.exp (-6 * Real.pi) :=
              Real.exp_le_exp.2 (by nlinarith)
            linarith
        rw [hy]
        exact hn o q (by rw [hs0]; linarith) hq3
    refine g4_dbar_gl_of_pieces isCutoff_stdCutoff hη (by linarith) (fun z hz => ?_)
      (fun z hz => ?_) (hMid.1 hM)
    · exact key (Sum.inl z) z (Or.inl rfl) hz
    · exact key (Sum.inr z) z (Or.inr rfl) hz

/-- **The zeros of the filled section at the smooth points of small norm, over every `a ≠ 0` of
the domain of the patching**: on a chart on `sphTree2` with local addition `p1NLoc` and necks
`s₀ = 1`, under `NTCapBall`, there is `r₀ > 0` such that for `(a, x)` in `O` with `x` a smooth
point of `E_c`, `‖x‖ < r₀`, `a ≠ 0` and `‖a‖ < 1/2`: `f′(a, x) = 0` iff
`∂̄_{jStd}(p1NMapSa p1NLoc c β a η_x) = 0` on `S_a`. -/
theorem p1bz_zero_iff_smoothO (hL : C.L = p1NLoc) (hs0 : ∀ o, C.A.s0 o = 1)
    (hb : NTCapBall C (ntPtdRad C hcap)) :
    ∃ r₀ > 0, ∀ p : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0,
      p ∈ ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap} →
      ‖p.1‖ < ntSpA1 C → ntProj C isCutoff_stdCutoff p.1 p.2 = p.2 →
      p.2 ∈ (ntEuSc C).smooth → ‖p.2‖ < r₀ →
      ∀ (ha0 : p.1 p1nbJ ≠ 0) (ha : ‖p.1 p1nbJ‖ < 1 / 2) (s : Fin 3) (c : p1Conf3),
      ((p1NDomSa s (p.1 p1nbJ) ha0 ha).dbar jStd
          (p1NMapSa p1NLoc c Neck.stdCutoff (p.1 p1nbJ) (ntKEta C p.2)) = 0 ↔
        ntFillG C hcap (fun _ => ntcE C) p = 0) := by
  obtain ⟨r₁, hr₁, hreg⟩ := ntg4_exists_p1NGlRegO C hL hs0
  obtain ⟨r₂, hr₂, hH⟩ := ntZeroHypO_exists C hcap hb
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun p hp hpa hO hsm hr ha0 ha s c => ?_⟩
  have hp2 : ‖p.2‖ < ntPtdRad C hcap := hp.2
  exact p1bz_zero_iff_regO C hcap hL hs0 hb p hp hpa hO ha0 ha
    (hH p.2 (hr.trans_le (min_le_right _ _)) hp2)
    (hreg p.2 hsm (hr.trans_le (min_le_left _ _))) s c

end Two

end GWMemoir
