import GWMemoir.P1BunZ4
import GWMemoir.P1BunZ5

/-!
# The zeros of the Cauchy–Riemann section on the ghost-bubble charts `N_{s,j}`: the holomorphic
objects over `a ≠ 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116),
Propositions 4.7, 4.23 (pp. 102–118) and Theorem 1.12 (p. 9: the section `∂̄_J` vanishes exactly
at the holomorphic objects), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the family `P1GData2`.

At a point `(a, η)` of a chart `N_{s,j}` with `a ≠ 0` and `‖η‖` below the radius of the zeros,
`η` is `C¹` off the nodal points (`H³_loc ⊂ C¹`, `p1bz6_regD`), with no smoothness of `η` as a
point of the sc-space.  If the object is holomorphic, its reading in the neck is `C^∞` on
`s > 1` (elliptic regularity, `GWMemoir.p1bz5_contDiffOn_F`), which is the regularity used by
the Cauchy–Riemann equation of the glued readings (`NTGlHolMid`):

* `p1bz6_glHolMid`: a holomorphic glued map gives `NTGlHolMid` with `s₁ = 1`;
* **`p1bz6_fillG_zero`**: a holomorphic glued map gives `f′(a, x) = 0`, under `NTZeroHypO` and
  the `C¹` regularity `P1NGlRegD`;
* **`p1bz6_g_zero`**: on `N_{s,j}`, a holomorphic object over `a ≠ 0` is a zero of `p1gb10g`;
* **`p1bz6_holSmooth`**: `P1BZHolSmooth` (a zero is a smooth point,
  `GWMemoir.p1bz_eta_smooth_of_zero`);
* **`p1bz6_zeros`**: `P1GBNZeros F` for radii `rN s j ≤ p1bzRadF F`;
  **`p1bz6_exists_cover_zeros`**: a covering family with `P1GBNZeros F` for every `In`, `h322`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The `C¹` regularity at the points of small norm -/

section Reg

variable (C : NTChart sphTree2 ntCentre2)

/-- `inr y`, `y ≠ e₂`, is not a nodal point. -/
lemma p1bz6_inr_not_nodal {y : S2} (hy : y ≠ pt 2) :
    (Sum.inr y : sphTree2.X.S) ∉ sphTree2.X.nodalPts := fun h => by
  rw [p1nb_nodalPts] at h
  rcases twoSpheres_nodal_cases h with h' | h'
  · exact Sum.inr_ne_inl h'
  · exact hy (Sum.inr.inj h')

/-- **`P1NGlRegD η_x` at the points `x` of `E_c` with `P1nzSmall η_x`** (smooth or not):
`exp_{u₀}(η_x)` is `C¹` off the nodal points (`GWMemoir.ntoc_contMDiffAt`). -/
theorem p1bz6_regD (hL : C.L = p1NLoc) (x : (ntEuSc C) 0)
    (hs : P1nzSmall C.L C.ntAtlas (ntKEta C x)) : P1NGlRegD (ntKEta C x) := by
  obtain ⟨hc, -, hrep, -⟩ := ntKEta_spec C x
  have e2 : ∀ w, ntExp ntCentre2 C.L (ntKEta C x) w = p1NPre p1NLoc (ntKEta C x) w :=
    fun w => congrFun ((ntbg_exp_two C (ntKEta C x)).trans (by rw [hL])) w
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have h := ntoc_contMDiffAt C C.L contMDiff_id hc hrep hs (ntg4_inl_not_nodal hy)
    have h' := (contMDiffAt_inl_iff (M := S2) (M' := NTSph 0)
      (f := fun y => id (ntExp ntCentre2 C.L (ntKEta C x) y))).1 h
    exact (h'.congr_of_eventuallyEq (Eventually.of_forall fun z => (e2 _).symm)).mdifferentiableAt
      (by norm_num)
  · have h := ntoc_contMDiffAt C C.L contMDiff_id hc hrep hs (p1bz6_inr_not_nodal hy)
    have h' := (contMDiffAt_inr_iff (M := S2) (M' := NTSph 0)
      (f := fun y => id (ntExp ntCentre2 C.L (ntKEta C x) y))).1 h
    have hW : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
        (fun z => p1NPre p1NLoc (ntKEta C x) (Sum.inr z)) y :=
      (h'.congr_of_eventuallyEq (Eventually.of_forall fun z => (e2 _).symm)).mdifferentiableAt
        (by norm_num)
    have hsW := g3_pre_inr_mem (ntKEta C x) y
    have hφ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2))
        (p1NPre p1NLoc (ntKEta C x) (Sum.inr y)) :=
      contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hsW)
    refine ((hφ.mdifferentiableAt (by simp)).comp y hW).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    exact (g3_phi_pre_inr (ntKEta C x) z).symm

end Reg

/-! ## 2. The zeros of the filled section at the holomorphic glued maps -/

section Two

variable {C : NTChart sphTree2 ntCentre2}

/-- **A holomorphic glued map gives `NTGlHolMid`** (with `s₁ = 1`), under `P1NGlRegD`: the
readings in the neck are `C^∞` there by elliptic regularity (`GWMemoir.p1bz5_contDiffOn_F`). -/
theorem p1bz6_glHolMid (hs0 : ∀ o, C.A.s0 o = 1)
    {p : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0}
    (ha0 : p.1 p1nbJ ≠ 0) (ha : ‖p.1 p1nbJ‖ < 1 / 2) (hR : 2 < glLength (p.1 p1nbJ))
    (hη : P1NGlRegD (ntKEta C p.2))
    (h0 : sphere3.dbar jStd
      (p1NGl Neck.stdCutoff (p.1 p1nbJ) (p1NPre p1NLoc (ntKEta C p.2))) = 0) :
    NTGlHolMid C (fun _ => ntcE C) p 1 := by
  have hFs := p1bz5_contDiffOn_F hη h0
  have hpc := (p1bz5_pieces_of_dbar_gl isCutoff_stdCutoff hη h0).2.2
  have hs : ∀ j, (1 : ℝ) < glLength (p.1 j) - 1 := fun j => by rw [p1nb_fin_eq j]; linarith
  have hFat : ∀ y : ℝ × ℝ, 1 < y.1 →
      ContDiffAt ℝ ∞ (g3F Neck.stdCutoff (p.1 p1nbJ) (ntKEta C p.2)) y := fun y hy =>
    hFs.contDiffAt ((isOpen_lt continuous_const continuous_fst).mem_nhds hy)
  have hF : ∀ j l, ContDiffOn ℝ ∞ (ntcGlRd C (glLength (p.1 j)) (glTwist (p.1 j))
      (ntNodeX C.A j) (ntNodeY C.A j) (ntcZeta C j p.2) l)
        {x | x.1 ∈ Ioo 1 (glLength (p.1 j) - 1)} := by
    intro j l
    rw [p1nb_fin_eq j]
    intro y hy
    have h := ((contDiff_const (c := crd l (ntcZeta C p1nbJ p.2 (Sum.inl (pt 2))))).contDiffAt
      |> ((crdL l).contDiff.contDiffAt.comp y (hFat y hy.1)).sub)
    exact (h.congr_of_eventuallyEq (g3t_glRd_ev hs0 ha0 ha l hy)).contDiffWithinAt
  rw [ntc_glHolMid_iff_cr C hs hF, ← p1ncs_J0]
  have hcr : ∀ y : ℝ × ℝ, y.1 ∈ Ioo 1 (glLength (p.1 p1nbJ) - 1) → ∀ k,
      Ds (ntcGlRd C (glLength (p.1 p1nbJ)) (glTwist (p.1 p1nbJ)) (ntNodeX C.A p1nbJ)
          (ntNodeY C.A p1nbJ) (ntcZeta C p1nbJ p.2) k) y +
        ∑ l, Jm p1ncJ0 k l * Dt (ntcGlRd C (glLength (p.1 p1nbJ)) (glTwist (p.1 p1nbJ))
          (ntNodeX C.A p1nbJ) (ntNodeY C.A p1nbJ) (ntcZeta C p1nbJ p.2) l) y =
      crd k (fderiv ℝ (g3F Neck.stdCutoff (p.1 p1nbJ) (ntKEta C p.2)) y (1, 0) +
          p1ncJ0 (fderiv ℝ (g3F Neck.stdCutoff (p.1 p1nbJ) (ntKEta C p.2)) y (0, 1))) :=
    fun y hy k => g3t_cr_crd p1ncJ0
      ((hFat y hy.1).differentiableAt (by simp))
      (fun l => g3t_glRd_ev hs0 ha0 ha l hy) k
  intro j k y h1 _
  rw [p1nb_fin_eq j] at h1 ⊢
  rw [hcr y h1 k]
  exact (g3t_eq_zero_iff_crd _).1 (hpc y h1.1) k

variable (hcap : NTNodeDiscs ntCentre2)

/-- **A holomorphic glued map is a zero of the filled section**, over every `a ≠ 0` of the
domain of the patching, under `NTZeroHypO` and the `C¹` regularity `P1NGlRegD` (no smoothness
of `x`). -/
theorem p1bz6_fillG_zero (hL : C.L = p1NLoc) (hs0 : ∀ o, C.A.s0 o = 1)
    (hb : NTCapBall C (ntPtdRad C hcap)) (p : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0)
    (hp : p ∈ ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap})
    (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
    (ha0 : p.1 p1nbJ ≠ 0) (ha : ‖p.1 p1nbJ‖ < 1 / 2)
    (H : NTZeroHypO C hcap p.2) (hη : P1NGlRegD (ntKEta C p.2)) (s : Fin 3) (c : p1Conf3)
    (h : (p1NDomSa s (p.1 p1nbJ) ha0 ha).dbar jStd
        (p1NMapSa p1NLoc c Neck.stdCutoff (p.1 p1nbJ) (ntKEta C p.2)) = 0) :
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
  rw [p1NMapSa_dbar_zero_iff_gl ha0 ha p1NLoc s c _ η
    (p1bz5_gl_mdifferentiableAt isCutoff_stdCutoff hη (by linarith))] at h
  obtain ⟨hi, hii, -⟩ := p1bz5_pieces_of_dbar_gl isCutoff_stdCutoff hη h
  refine nt_fillG_eq_zero_of_dbarO hb _ hp hpa hO haj H le_rfl hRj hσ1 hσ2 hDe ?_ ?_
    (p1bz6_glHolMid hs0 ha0 ha (by linarith) hη h)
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
    have hb' : 2 * Real.exp (-Real.pi * R) <
        ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm (expPolar q))‖ := by
      rw [g3t_norm_phi_polar]
      have h6 : Real.exp (-Real.pi * R) < Real.exp (-2 * Real.pi * 3) :=
        Real.exp_lt_exp.2 (by nlinarith)
      have : Real.exp (-2 * Real.pi * 3) ≤ Real.exp (-2 * Real.pi * q.1) :=
        Real.exp_le_exp.2 (by nlinarith)
      linarith
    rcases twoSpheres_nodal_cases (g3t_node_nodal C o) with ho | ho
    · rw [g3t_polar_inl C ho]; exact hi _ (Or.inr hb')
    · rw [g3t_polar_inr C ho]; exact hii _ (Or.inr hb')

end Two

/-! ## 3. The holomorphic objects of the charts `N_{s,j}` over `a ≠ 0` -/

section N

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (F : P1GBNFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **A holomorphic object over `a ≠ 0` is a zero of the section**: at every point `(a, η)` of
`N_{s,j}` with `a ≠ 0` and `‖η‖ < p1bzRadF F` (no smoothness of `η`), if the object is
holomorphic then `p1gb10g` vanishes. -/
theorem p1bz6_g_zero (s : Fin 3) (j : Fin nN) (x : (p1gbΨ D In h322 (.N s j)).O)
    (ha0 : x.down.1.1 ≠ 0) (hr : ‖x.down.1.2‖ < p1bzRadF F)
    (h : ((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj x)).dbar jStd = 0) :
    p1gb10g F In h322 s j x = 0 := by
  have hyO : x.down.1 ∈ p1gb10O D s j := x.down.2
  have ha : ‖x.down.1.1‖ < 1 / 2 :=
    saA1_half D.hG ((mem_p1NO _ _ _ _ _ _ _ _ _).1 hyO).1
  obtain ⟨⟨hpa, hproj⟩, hpr⟩ := (p1gb10_mem_iff F (D.rN s j) x.down.1).1 hyO
  have hpa' : ‖(p1gb10L F x.down.1).1‖ < ntSpA1 F.C := by
    have : ‖(p1gb10L F x.down.1).1‖ < p1b3A F.C := hpa
    rwa [p1gb9_p1b3A_eq] at this
  have hpr' : ‖(p1gb10L F x.down.1).2‖ < D.rN s j := hpr
  have hpp : p1gb10L F x.down.1 ∈ ppDom (Fin sphTree2.k → ℂ) (ntEuSc F.C) (ntA0 F.C)
      {x | ‖x‖ < ntPtdRad F.C ntNodeDiscs_centre2} :=
    ⟨hpa'.trans_le (p1gb9_ntSpA1_le_ntA0 F.C),
      hpr'.trans_le ((F.hrR s j).trans (ntIdxRad_le F.C ntNodeDiscs_centre2))⟩
  have hnorm : ‖(p1gb10L F x.down.1).2‖ < p1bzRadF F := by
    change ‖p1gb10ι F 0 x.down.1.2‖ < _
    rw [p1bz_norm]; exact hr
  obtain ⟨H, hsm, -⟩ := p1bzRad_spec F.C F.hL F.hs0 hnorm
  have hη := p1bz6_regD F.C F.hL _ hsm
  rw [p1gb13_obj_dbar_iff F In h322 s j x ha0 ha] at h
  rw [p1gb13_g_eq_zero_iff]
  exact p1bz6_fillG_zero ntNodeDiscs_centre2 F.hL F.hs0 (p1gb10_capBall F)
    (p1gb10L F x.down.1) hpp hpa' hproj ha0 ha H hη s (D.cN s j) h

variable {F} in
/-- **`P1BZHolSmooth`**: for radii `rN s j ≤ p1bzRadF F`, a point `(a, η)` of `N_{s,j}` with
`a ≠ 0` whose object is holomorphic has `η` a smooth point of `E_{u₀}`. -/
theorem p1bz6_holSmooth (hrN : ∀ s j, D.rN s j ≤ p1bzRadF F) : P1BZHolSmooth In h322 :=
  fun s j x ha0 h => p1bz_eta_smooth_of_zero F In h322 s j x
    (p1bz6_g_zero F In h322 s j x ha0
      ((p1bz_norm_lt In h322 s j x).trans_le (hrN s j)) h)

variable {F} in
/-- **The zeros on the ghost-bubble charts**: for radii `rN s j ≤ p1bzRadF F`, the fields
`hz0`, `hz1` of `P1GBNodal` hold for `p1gb10g` on every `N_{s,j}`. -/
theorem p1bz6_zeros (hrN : ∀ s j, D.rN s j ≤ p1bzRadF F) : P1GBNZeros F In h322 :=
  p1bz_zeros In h322 hrN (p1bz6_holSmooth In h322 hrN)

end N

/-- **A covering family on which the zeros hold**: for every `nT`, the family of
`GWMemoir.p1bz_exists_cover`, with a fit `F` such that `P1GBNZeros F In h322` holds for every
`In`, `h322`. -/
theorem p1bz6_exists_cover_zeros (nT : ℕ) :
    ∃ (nN nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      ∃ F : P1GBNFit D, ∀ (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)),
        P1GBNZeros F In h322 := by
  obtain ⟨nN, nC, D, h1, h2, h3, h4, F, hrN⟩ := p1bz_exists_cover nT
  exact ⟨nN, nC, D, h1, h2, h3, h4, F, fun In h322 => p1bz6_zeros In h322 hrN⟩

end GWMemoir
