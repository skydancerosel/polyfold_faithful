import GWMemoir.NTBundleG4Reg
import GWMemoir.P1CornerInjRd
import GWMemoir.P1CornerRegTwo
import GWMemoir.P1CornerGlueNeck

/-!
# The map `exp_c(η_x)` of a tree chart off the nodal points: `C¹` and `C^∞`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68, the
scale `H^{3+m,δ_m}_c` and `E_c`) and Proposition 4.23 (p. 118), for the charts
`C : NTChart T c` on a tree of spheres, and for the corner charts on the chain `chain3`.

Let `x ∈ E_c`, `η = η_x = ntKEta C x` its section and `u = exp_c(η) = ntExp c C.L η`.

* `p1bw7_contMDiffAt_of_secAt`: near a point `y₀` where the reading `Γ_{c(y) → c(z)} η(y)`
  (`secAt c.fold z η`) is `C^∞` and the pair `(φ_{c(z)}(c(y₀)), Γ η(y₀))` lies in the domain
  `qDom` of the local addition read in the chart at `c(z)`, `u` is `C^∞` at `y₀`;
* `p1bw7_secAt_disc`, `p1bw7_secAt_neck`: at a smooth point `x` the reading is `C^∞` on the disc
  cores (`GWMemoir.ntg4_contDiffAt_rd`) and on the necks for `s ≥ s₀ + 1`
  (`GWMemoir.ntg4_contDiffAt_nkRd`);
* **`p1bw7_contMDiffAt_smooth`**: for a smooth point `x` with `P1nzSmall` (the small sections of
  `GWMemoir.ntoc_exists_small`), `u` is `C^∞` at every point off the nodal points;
  **`p1bw7_exists_smooth`**: there is `r > 0` with this for all smooth `x` with `‖x‖ < r`;
* **`p1bw7_exists_c1`**: there is `r > 0` such that for every `x` with `‖x‖ < r` (smooth or not)
  `u` is `C¹` off the nodal points (`GWMemoir.ntoc_contMDiffAt`, `H³_loc ⊂ C¹`).

On `chain3` (`u_v = p1cgCmp u v`, the pairs `p1cgW1 u = (u_A, u_B)`, `p1cgW2 u = (u_B ∘ r, u_C)`
of the two nodes, `φ` the chart of `S²` at `e₂`, `χ = nodeU_chart`):

* `P1bw7Cmp n u`: the components `u_A`, `u_B`, `u_C` are `C^n` off their nodal points (`e₂`,
  `±e₂`, `e₂`), and the readings `w ↦ φ(W(χ⁻¹ w))` of both pairs on both spheres are `C^n` at
  every `w ≠ 0` where the value is not `-e₂`;
* **`p1bw7_cmp_of_reg`**: `P1bw7Cmp n u` for `n ≤ ∞` when `u` is `C^n` off the nodal points;
  `p1bw7_W_mdiff`: then `W ∘ inl`, `W ∘ inr` are differentiable at `χ⁻¹ w`, `w ≠ 0`;
* for `C.L = p1NLoc` the values on the ghosts are never `-e₂` (`p1bw7_ghost_ne`,
  `p1bw7_ghost_read_loc`), nor those of `u_A ∘ χ⁻¹` on `‖w‖ < 1/2` (`p1bw7_main_ne`,
  `p1bw7_main_read_loc`);
* **`p1bw7_exists_chain3`**: on a chart on `chain3` there is `r > 0` with `P1bw7Cmp 1` for
  `‖x‖ < r` and `P1bw7Cmp ∞` for smooth `x` with `‖x‖ < r`; `p1bw7_exists_chain3_sat`: a chart
  with `C.L = p1NLoc` (`nt_exists_chart_chain3`), with `x = 0` among the smooth points.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The map `u` from the reading of `η` -/

section Gen

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **`u = exp_c(η)` is `C^∞` where the reading of `η` at `z` is**, when the pair read at `z`
lies in the domain of the local addition in the chart at `c(z)`. -/
theorem p1bw7_contMDiffAt_of_secAt {η : Section E2 T.X} {z y₀ : T.X.S}
    (h1 : c.fold y₀ ∈ (extChartAt 𝓘(ℝ, E2) (c.fold z)).source)
    (h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (secAt c.fold z η) y₀)
    (h3 : p1nzG c.fold z η y₀ ∈ S2Q.qDom C.L (c.fold z)) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (ntExp c C.L η) y₀ := by
  set w := c.fold z
  have hfold : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ c.fold y₀ := c.contMDiff_fold y₀
  have hφ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y => extChartAt 𝓘(ℝ, E2) w (c.fold y)) y₀ :=
    (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at h1)).comp y₀ hfold
  have hG : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 × E2) ∞ (p1nzG c.fold z η) y₀ :=
    hφ.prodMk_space h2
  have hqE : ContDiffAt ℝ ∞ (S2Q.qE C.L w) (p1nzG c.fold z η y₀) :=
    (S2Q.contDiffOn_qE C.L w).contDiffAt ((S2Q.isOpen_qDom C.L w).mem_nhds h3)
  have hsymm : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) w).symm
      (S2Q.qE C.L w (p1nzG c.fold z η y₀)) :=
    (contMDiffOn_extChartAt_symm w).contMDiffAt
      ((isOpen_extChartAt_target w).mem_nhds (S2Q.qE_mem_target C.L w h3))
  have hK := hsymm.comp y₀ (hqE.contMDiffAt.comp y₀ hG)
  refine hK.congr_of_eventuallyEq ?_
  have hU1 : ∀ᶠ y in 𝓝 y₀, c.fold y ∈ (extChartAt 𝓘(ℝ, E2) w).source :=
    hfold.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source w).mem_nhds h1)
  have hU2 : ∀ᶠ y in 𝓝 y₀, p1nzG c.fold z η y ∈ S2Q.qDom C.L w :=
    hG.continuousAt.preimage_mem_nhds ((S2Q.isOpen_qDom C.L w).mem_nhds h3)
  filter_upwards [hU1, hU2] with y hy1 hy2
  change C.L.ex ⟨c.fold y, η y⟩ = (extChartAt 𝓘(ℝ, E2) w).symm (S2Q.qE C.L w _)
  rw [p1nz_ex_eq C.L c.fold z η hy1, S2Q.qE_symm C.L w hy2]

/-- **From the neck coordinates to the holomorphic coordinate**: if `q ↦ K(e^{-2π(s+it)})` is
`C^∞` at `q`, then `K` is `C^∞` at `e^{-2π(s+it)}`. -/
lemma p1bw7_of_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℂ → E}
    {q : ℝ × ℝ} (h : ContDiffAt ℝ ∞ (fun q => K (expPolar q)) q) :
    ContDiffAt ℝ ∞ K (expPolar q) := by
  have hl := contDiffAt_saGLog q (w := expPolar q)
    (by rw [div_self (expPolar_ne_zero q)]; exact Complex.one_mem_slitPlane)
  have h' : ContDiffAt ℝ ∞ (fun q => K (expPolar q)) (saGLog q (expPolar q)) := by
    rw [saGLog_expPolar]; exact h
  refine (h'.comp _ hl).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds (expPolar_ne_zero q)] with w hw
  simp only [Function.comp_apply, expPolar_saGLog q hw]

variable {x : (ntEuSc C) 0} (hx : x ∈ (ntEuSc C).smooth)

include hx in
/-- **On a disc core the reading of `η_x` at the centre is `C^∞`**, `x` smooth. -/
theorem p1bw7_secAt_disc (i : Fin C.A.nd) {p : ℝ × ℝ}
    (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (secAt c.fold (C.A.center i) (ntKEta C x))
      (T.X.discPt (C.A.center i) (C.A.ε i) p) := by
  set z := C.A.center i
  set y₀ := T.X.discPt z (C.A.ε i) p
  have hsrc : y₀ ∈ (extChartAt 𝓘(ℝ, E2) z).source := discPt_mem_source T.chartsOnto _ _ _
  have hrd := ntg4_contDiffAt_rd C hx i (mem_discD_of_core hp)
  have hrd' : ContDiffAt ℝ ∞ (ntRd c.fold (c.fold z) z (ntKEta C x))
      (extChartAt 𝓘(ℝ, E2) z y₀) := by
    rw [extChartAt_discPt T.chartsOnto]; exact hrd
  have hch : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z) y₀ :=
    contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hsrc)
  refine (hrd'.contMDiffAt.comp y₀ hch).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds' hsrc] with y hy
  simp only [Function.comp_apply, ntRd, (extChartAt 𝓘(ℝ, E2) z).left_inv hy]

include hx in
/-- **On a neck (`s > s₀`) the reading of `η_x` at the nodal point is `C^∞`**, `x` smooth. -/
theorem p1bw7_secAt_neck (j : Fin C.A.nn) {q : ℝ × ℝ} (hq : C.A.s0 j < q.1) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (secAt c.fold (C.A.node j) (ntKEta C x))
      (T.X.polar (C.A.hol j) q) := by
  set η := ntKEta C x
  set K : ℂ → E2 := fun w => secAt c.fold (C.A.node j) η ((C.A.hol j).symm w)
  have hK : ContDiffAt ℝ ∞ K (expPolar q) := by
    refine p1bw7_of_polar ?_
    refine (ntg4_contDiffAt_nkRd C hx j hq).congr_of_eventuallyEq
      (Eventually.of_forall fun q' => ?_)
    change tangentCoordChange 𝓘(ℝ, E2) (c.fold (T.X.polar (C.A.hol j) q'))
        (c.fold (C.A.node j)) (c.fold (T.X.polar (C.A.hol j) q')) (η (T.X.polar (C.A.hol j) q'))
      = _
    rw [C.fold_node j]
    rfl
  have hsrc : T.X.polar (C.A.hol j) q ∈ (C.A.hol j).source :=
    C.A.polar_mem_source j hq.le
  have hhol : (C.A.hol j) (T.X.polar (C.A.hol j) q) = expPolar q :=
    (C.A.hol j).right_inv (by rw [C.hG.target j]; trivial)
  have hK' : ContDiffAt ℝ ∞ K ((C.A.hol j) (T.X.polar (C.A.hol j) q)) := by rw [hhol]; exact hK
  refine (hK'.contMDiffAt.comp _ (C.hG.smooth j _ hsrc)).congr_of_eventuallyEq ?_
  filter_upwards [(C.A.hol j).open_source.mem_nhds hsrc] with y hy
  simp only [Function.comp_apply, K, (C.A.hol j).left_inv hy]

include hx in
/-- **`u = exp_c(η_x)` is `C^∞` off the nodal points** at a smooth point `x` whose section is
small (`P1nzSmall`). -/
theorem p1bw7_contMDiffAt_smooth (hs : P1nzSmall C.L C.ntAtlas (ntKEta C x)) {y : T.X.S}
    (hy : y ∉ T.X.nodalPts) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (ntExp c C.L (ntKEta C x)) y := by
  rcases C.ntAtlas.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · exact p1bw7_contMDiffAt_of_secAt C
      (nt_discsInCharts C i p (closedDisc_sub_KP (p1sa_core_sub hp)))
      (p1bw7_secAt_disc C hx i hp) (hs.1 i p hp)
  · exact absurd (C.node_nodal j) hy
  · exact p1bw7_contMDiffAt_of_secAt C (C.ntAtlas.neck_chart j p (by linarith)).2
      (p1bw7_secAt_neck C hx j (by have h' : C.A.s0 j + 1 ≤ p.1 := hp; linarith))
      ((hs.2 j).2 p hp)

omit hx in
/-- **`C^∞` off the nodal points at the small smooth points**: there is `r > 0` such that for
every smooth point `x` of `E_c` with `‖x‖ < r`, `exp_c(η_x)` is `C^∞` off the nodal points. -/
theorem p1bw7_exists_smooth : ∃ r > 0, ∀ x : (ntEuSc C) 0, x ∈ (ntEuSc C).smooth → ‖x‖ < r →
    ∀ y : T.X.S, y ∉ T.X.nodalPts →
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (ntExp c C.L (ntKEta C x)) y := by
  obtain ⟨r, hr, hsm⟩ := ntoc_exists_small C C.L
  refine ⟨r, hr, fun x hx hxr y hy => ?_⟩
  obtain ⟨hc, -, hrep, -⟩ := ntKEta_spec C x
  exact p1bw7_contMDiffAt_smooth C hx (hsm (ntKEta C x) x.1 hc hrep hxr) hy

omit hx in
/-- **`C¹` off the nodal points at the small points**: there is `r > 0` such that for every
`x` of `E_c` with `‖x‖ < r` (smooth or not), `exp_c(η_x)` is `C¹` off the nodal points
(`H³_loc ⊂ C¹`). -/
theorem p1bw7_exists_c1 : ∃ r > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < r →
    ∀ y : T.X.S, y ∉ T.X.nodalPts →
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (ntExp c C.L (ntKEta C x)) y := by
  obtain ⟨r, hr, hsm⟩ := ntoc_exists_small C C.L
  refine ⟨r, hr, fun x hxr y hy => ?_⟩
  obtain ⟨hc, -, hrep, -⟩ := ntKEta_spec C x
  exact ntoc_contMDiffAt C C.L contMDiff_id hc hrep (hsm (ntKEta C x) x.1 hc hrep hxr) hy

end Gen

/-! ## 2. The components and the pairs of the two nodes on `chain3` -/

section Chain

variable {n : WithTop ℕ∞} (u : chain3.X.S → S2)

/-- **The regularity of `u` on `chain3` read on the components and at the two nodes**: the three
components are `C^n` off their nodal points, and the readings `w ↦ φ(W(χ⁻¹ w))` of the pairs
`W = p1cgW1 u = (u_A, u_B)` and `W = p1cgW2 u = (u_B ∘ r, u_C)` on both spheres are `C^n` at every
`w ≠ 0` where the value is not `-e₂`. -/
structure P1bw7Cmp (n : WithTop ℕ∞) (u : chain3.X.S → S2) : Prop where
  cmp0 : ∀ z : S2, z ≠ pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) n (p1cgCmp u 0) z
  cmp1 : ∀ z : S2, z ≠ pt 2 → z ≠ -pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) n (p1cgCmp u 1) z
  cmp2 : ∀ z : S2, z ≠ pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) n (p1cgCmp u 2) z
  W1_inl : ∀ w : ℂ, w ≠ 0 → p1cgW1 u (Sum.inl (nodeU_chart.symm w)) ≠ -pt 2 →
    ContDiffAt ℝ n (fun w : ℂ => φp (p1cgW1 u (Sum.inl (nodeU_chart.symm w)))) w
  W1_inr : ∀ w : ℂ, w ≠ 0 → p1cgW1 u (Sum.inr (nodeU_chart.symm w)) ≠ -pt 2 →
    ContDiffAt ℝ n (fun w : ℂ => φp (p1cgW1 u (Sum.inr (nodeU_chart.symm w)))) w
  W2_inl : ∀ w : ℂ, w ≠ 0 → p1cgW2 u (Sum.inl (nodeU_chart.symm w)) ≠ -pt 2 →
    ContDiffAt ℝ n (fun w : ℂ => φp (p1cgW2 u (Sum.inl (nodeU_chart.symm w)))) w
  W2_inr : ∀ w : ℂ, w ≠ 0 → p1cgW2 u (Sum.inr (nodeU_chart.symm w)) ≠ -pt 2 →
    ContDiffAt ℝ n (fun w : ℂ => φp (p1cgW2 u (Sum.inr (nodeU_chart.symm w)))) w

/-- `χ⁻¹ w ≠ e₂` for `w ≠ 0`. -/
lemma p1bw7_chi_ne_pt2 {w : ℂ} (hw : w ≠ 0) : nodeU_chart.symm w ≠ pt 2 := fun h => by
  have e := nodeSa_chi_chi_symm w
  rw [h, holChart_neg_pt2] at e
  exact hw e.symm

/-- `r(χ⁻¹ w) ≠ e₂`. -/
lemma p1bw7_flip_ne_pt2 (w : ℂ) : rotS ntFlip (nodeU_chart.symm w) ≠ pt 2 := fun h => by
  have e := congrArg (rotS ntFlip) h
  rw [p1cg_flip_flip, p1ci_flip_pt2] at e
  exact nodeSa_chi_symm_ne w e

/-- `r(χ⁻¹ w) ≠ -e₂` for `w ≠ 0`. -/
lemma p1bw7_flip_ne_neg {w : ℂ} (hw : w ≠ 0) : rotS ntFlip (nodeU_chart.symm w) ≠ -pt 2 :=
  fun h => by
    have e := congrArg (rotS ntFlip) h
    rw [p1cg_flip_flip, ntFlip_rotS_neg_pt2] at e
    exact p1bw7_chi_ne_pt2 hw e

/-- The reading `w ↦ φ(f(χ⁻¹ w))` of a map `C^n` at `χ⁻¹ w` with value `≠ -e₂`. -/
lemma p1bw7_read {f : S2 → S2} {w : ℂ} (hn : n ≤ ∞)
    (hf : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) n f (nodeU_chart.symm w))
    (hv : f (nodeU_chart.symm w) ≠ -pt 2) :
    ContDiffAt ℝ n (fun w : ℂ => φp (f (nodeU_chart.symm w))) w := by
  have hs : f (nodeU_chart.symm w) ∈ (chartAt E2 (pt 2 : S2)).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, E2))]; exact p1ng_mem_source hv
  have hχ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) n nodeU_chart.symm w :=
    (contMDiff_holChart_symm (-1) (by norm_num) w).of_le hn
  exact contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' hs).comp w (hf.comp w hχ))

/-- **The components and the pairs of `u`** from the regularity of `u` off the nodal points. -/
theorem p1bw7_cmp_of_reg (hn : n ≤ ∞)
    (hu : ∀ y : chain3.X.S, y ∉ chain3.X.nodalPts → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) n u y) :
    P1bw7Cmp n u := by
  have hc : ∀ (v : Fin (chain3.k + 1)) (z : S2), NTSph.comp chain3.k v z ∉ chain3.X.nodalPts →
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) n (p1cgCmp u v) z := fun v z hz =>
    (hu _ hz).comp z ((NTSph.contMDiff_comp chain3.k v z).of_le hn)
  have h0 : ∀ z : S2, z ≠ pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) n (p1cgCmp u 0) z :=
    fun z hz => hc 0 z (p1cr_nn0 hz)
  have h1 : ∀ z : S2, z ≠ pt 2 → z ≠ -pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) n (p1cgCmp u 1) z :=
    fun z hz hz' => hc 1 z (p1cr_nn1 hz hz')
  have h2 : ∀ z : S2, z ≠ pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) n (p1cgCmp u 2) z :=
    fun z hz => hc 2 z (p1cr_nn2 hz)
  refine ⟨h0, h1, h2, fun w hw hv => ?_, fun w hw hv => ?_, fun w hw hv => ?_,
    fun w hw hv => ?_⟩
  · exact p1bw7_read (f := p1cgCmp u 0) hn (h0 _ (p1bw7_chi_ne_pt2 hw)) hv
  · exact p1bw7_read (f := p1cgCmp u 1) hn
      (h1 _ (p1bw7_chi_ne_pt2 hw) (nodeSa_chi_symm_ne w)) hv
  · refine p1bw7_read (f := fun z => p1cgCmp u 1 (rotS ntFlip z)) hn ?_ hv
    exact (h1 _ (p1bw7_flip_ne_pt2 w) (p1bw7_flip_ne_neg hw)).comp _
      (((contMDiff_rotS ntFlip) _).of_le hn)
  · exact p1bw7_read (f := p1cgCmp u 2) hn (h2 _ (p1bw7_chi_ne_pt2 hw)) hv

/-- **`W ∘ inl`, `W ∘ inr` are differentiable at `χ⁻¹ w`, `w ≠ 0`**, for both pairs, when `u`
is `C^n`, `n ≠ 0`, off the nodal points. -/
theorem p1bw7_W_mdiff (hn : n ≤ ∞) (hn0 : n ≠ 0) (H : P1bw7Cmp n u) {w : ℂ} (hw : w ≠ 0) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => p1cgW1 u (Sum.inl y)) (nodeU_chart.symm w) ∧
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => p1cgW1 u (Sum.inr y))
        (nodeU_chart.symm w) ∧
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => p1cgW2 u (Sum.inl y))
        (nodeU_chart.symm w) ∧
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => p1cgW2 u (Sum.inr y))
        (nodeU_chart.symm w) := by
  refine ⟨(H.cmp0 _ (p1bw7_chi_ne_pt2 hw)).mdifferentiableAt hn0,
    (H.cmp1 _ (p1bw7_chi_ne_pt2 hw) (nodeSa_chi_symm_ne w)).mdifferentiableAt hn0, ?_,
    (H.cmp2 _ (p1bw7_chi_ne_pt2 hw)).mdifferentiableAt hn0⟩
  exact ((H.cmp1 _ (p1bw7_flip_ne_pt2 w) (p1bw7_flip_ne_neg hw)).comp _
    (((contMDiff_rotS ntFlip) _).of_le hn)).mdifferentiableAt hn0

/-! ## 3. The local addition `p1NLoc`: the values on the ghosts -/

variable (η : Section E2 chain3.X)

/-- For `p1NLoc`, `u_B` and `u_C` never take the value `-e₂`. -/
lemma p1bw7_ghost_ne {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (z : S2) :
    p1cgCmp (ntExp ntCentre3 p1NLoc η) v z ≠ -pt 2 :=
  ((p1cgRead_loc η).ghost v hv z).1

/-- For `p1NLoc`, `u_A(χ⁻¹ w) ≠ -e₂` for `‖w‖ < 1/2`. -/
lemma p1bw7_main_ne {w : ℂ} (hw : ‖w‖ < 1 / 2) :
    p1cgCmp (ntExp ntCentre3 p1NLoc η) 0 (nodeU_chart.symm w) ≠ -pt 2 :=
  ((p1cgRead_loc η).main _ (nodeSa_chi_symm_ne w)
    (by rw [g3_norm_phi_symm]; linarith)).1

/-- **The readings on the ghosts for `p1NLoc`**, without a condition on the values. -/
theorem p1bw7_ghost_read_loc (H : P1bw7Cmp n (ntExp ntCentre3 p1NLoc η)) {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ n (fun w : ℂ => φp (p1cgW1 (ntExp ntCentre3 p1NLoc η)
        (Sum.inr (nodeU_chart.symm w)))) w ∧
      ContDiffAt ℝ n (fun w : ℂ => φp (p1cgW2 (ntExp ntCentre3 p1NLoc η)
        (Sum.inl (nodeU_chart.symm w)))) w ∧
      ContDiffAt ℝ n (fun w : ℂ => φp (p1cgW2 (ntExp ntCentre3 p1NLoc η)
        (Sum.inr (nodeU_chart.symm w)))) w :=
  ⟨H.W1_inr w hw (p1bw7_ghost_ne η (by decide) _),
    H.W2_inl w hw (p1bw7_ghost_ne η (by decide) _),
    H.W2_inr w hw (p1bw7_ghost_ne η (by decide) _)⟩

/-- **The reading on the main sphere for `p1NLoc`** at `0 < ‖w‖ < 1/2`. -/
theorem p1bw7_main_read_loc (H : P1bw7Cmp n (ntExp ntCentre3 p1NLoc η)) {w : ℂ} (hw : w ≠ 0)
    (hw' : ‖w‖ < 1 / 2) :
    ContDiffAt ℝ n (fun w : ℂ => φp (p1cgW1 (ntExp ntCentre3 p1NLoc η)
        (Sum.inl (nodeU_chart.symm w)))) w :=
  H.W1_inl w hw (p1bw7_main_ne η hw')

/-! ## 4. The corner charts on `chain3` -/

/-- **The corner charts**: for a chart `C` on `chain3`, there is `r > 0` such that `u = exp_c(η_x)`
has the regularity `P1bw7Cmp 1` for `‖x‖ < r` and `P1bw7Cmp ∞` for smooth `x` with `‖x‖ < r`. -/
theorem p1bw7_exists_chain3 (C : NTChart chain3 ntCentre3) :
    ∃ r > 0, (∀ x : (ntEuSc C) 0, ‖x‖ < r → P1bw7Cmp 1 (ntExp ntCentre3 C.L (ntKEta C x))) ∧
      ∀ x : (ntEuSc C) 0, x ∈ (ntEuSc C).smooth → ‖x‖ < r →
        P1bw7Cmp ∞ (ntExp ntCentre3 C.L (ntKEta C x)) := by
  obtain ⟨r₁, hr₁, h₁⟩ := p1bw7_exists_c1 C
  obtain ⟨r₂, hr₂, h₂⟩ := p1bw7_exists_smooth C
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x hx => ?_, fun x hs hx => ?_⟩
  · exact p1bw7_cmp_of_reg _ (by simp) (h₁ x (lt_of_lt_of_le hx (min_le_left _ _)))
  · exact p1bw7_cmp_of_reg _ le_rfl (h₂ x hs (lt_of_lt_of_le hx (min_le_right _ _)))

/-- **Satisfiability**: there is a chart on `chain3` with `C.L = p1NLoc` and `r > 0` as in
`p1bw7_exists_chain3`; the point `x = 0` is smooth with `‖0‖ < r`. -/
theorem p1bw7_exists_chain3_sat :
    ∃ C : NTChart chain3 ntCentre3, C.L = p1NLoc ∧ ∃ r > 0,
      (∀ x : (ntEuSc C) 0, ‖x‖ < r → P1bw7Cmp 1 (ntExp ntCentre3 p1NLoc (ntKEta C x))) ∧
      (∀ x : (ntEuSc C) 0, x ∈ (ntEuSc C).smooth → ‖x‖ < r →
        P1bw7Cmp ∞ (ntExp ntCentre3 p1NLoc (ntKEta C x))) ∧
      P1bw7Cmp ∞ (ntExp ntCentre3 p1NLoc (ntKEta C 0)) := by
  obtain ⟨C, -, hL, -⟩ := nt_exists_chart_chain3
  obtain ⟨r, hr, h1, h2⟩ := p1bw7_exists_chain3 C
  rw [hL] at h1 h2
  exact ⟨C, hL, r, hr, h1, h2, h2 0 (Submodule.zero_mem _) (by simpa using hr)⟩

end Chain

end GWMemoir
