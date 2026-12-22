import GWMemoir.P1BunT26
import GWMemoir.P1BunT5

/-!
# The section of `N_{s,j}` is carried to the section of the smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.9(ii), (4.2)
(p. 102), Theorem 2.49 (pp. 79–80) and (4.18) (p. 116).

At a point `(a, η)` of `N_{s,j}` on the overlap with the smooth chart, `τ(a, η) = (p, ξ)`, the
filled section `f′ ∘ L` (`p1gb10G`) and the section `s2F ξ` of the smooth chart are represented
by pointwise forms `F` and `F_sm = Γ⁻¹ ∂̄(ex ξ)`, and the fibre map `p1bu1NA` takes `F` to
`F_sm`:

* `p1bv_isFormRep_N`: `F = B (∂̄ G)` represents `f′ ∘ L (a, η)`;
* `p1bv_isFormRep_sm`: `F_sm` represents the section of `Ψ_sm` at `(p, ξ)`;
* **`p1bv_sec_N`**: both together with `P1Bu1Base`, `P1Bu1Sec`, and `NA F = F_sm`.

The hypothesis `rN s j ≤ p1bzRadF F` holds on the covering families of
`GWMemoir.p1bz_exists_cover`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC}

/-- The radius of the smooth chart is at most `s2Rad`. -/
lemma p1bv_rSm_le (D : P1GData2 nN nT nC) : D.rSm ≤ s2Rad jStd D.As :=
  (min_le_right _ _).trans ((s2RegRad_le_eta D.As).trans (s2EtaRad_le jStd D.As))

/-- `P1Bu1Base` at the points of the overlap of `N_{s,j}` and `Ψ_sm`. -/
theorem p1bv_base_N (s : Fin 3) (j : Fin nN) {x : (p1g2Psi D (.N s j)).O}
    (hx : x ∈ p1g2V D (.N s j)) :
    P1Bu1Base x.down.1.1 s
      (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN x.down.1.2)
      (p1bu1Aut (D.cN s j) (p1nstTau (p1g2Psi D (.N s j)) (p1g2Psi D .sm) x).1)
      (p1H0Sec D.hAs D.δs D.h0s D.hmonos (p1ssXi D.hAs D.δs D.h0s D.hmonos
        (p1nstTau (p1g2Psi D (.N s j)) (p1g2Psi D .sm) x)).1) :=
  p1bu1_base _ _ _ _ _ _ _ _ (p1bv_rSm_le D) hx

variable (NF : P1GBNFit D)

/-- The data at a point of `N_{s,j}`: the retract of the tree chart and `NTZeroHypO`. -/
lemma p1bv_data_N (s : Fin 3) (j : Fin nN) (hrN : D.rN s j ≤ p1bzRadF NF)
    {y : _} (hy : y ∈ p1gb10O D s j) :
    p1gb10L NF y ∈ ppDom (Fin sphTree2.k → ℂ) (ntEuSc NF.C) (ntA0 NF.C)
        {x | ‖x‖ < ntPtdRad NF.C ntNodeDiscs_centre2} ∧
      ‖(p1gb10L NF y).1‖ < ntSpA1 NF.C ∧
      ntProj NF.C isCutoff_stdCutoff (p1gb10L NF y).1 (p1gb10L NF y).2 = (p1gb10L NF y).2 ∧
      NTZeroHypO NF.C ntNodeDiscs_centre2 (p1gb10L NF y).2 := by
  obtain ⟨⟨hpa, hproj⟩, hpr⟩ := (p1gb10_mem_iff NF (D.rN s j) y).1 hy
  have hpa' : ‖(p1gb10L NF y).1‖ < ntSpA1 NF.C := by
    have : ‖(p1gb10L NF y).1‖ < p1b3A NF.C := hpa
    rwa [p1gb9_p1b3A_eq] at this
  have hpr' : ‖(p1gb10L NF y).2‖ < D.rN s j := hpr
  exact ⟨⟨hpa'.trans_le (p1gb9_ntSpA1_le_ntA0 NF.C),
      hpr'.trans_le ((NF.hrR s j).trans (ntIdxRad_le NF.C ntNodeDiscs_centre2))⟩, hpa', hproj,
    (p1bzRad_spec NF.C NF.hL NF.hs0 (hpr'.trans_le hrN)).1⟩

/-- The glued map is differentiable at every point of the sphere. -/
theorem p1bv_glued_mdiff_N (s : Fin 3) (j : Fin nN) (hrN : D.rN s j ≤ p1bzRadF NF)
    {y : _} (hy : y ∈ p1gb10O D s j) (ha : y.1 ∈ t4kΛ) (z : S2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1bu1G y.1 (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN y.2)) z := by
  obtain ⟨-, hpa, -, H⟩ := p1bv_data_N NF s j hrN hy
  have hη := p1bv_reg NF.C ntNodeDiscs_centre2 NF.hL H
  have hR : 8 < glLength y.1 := p1bv_len hpa (show (p1gb10L NF y).1 p1nbJ ≠ 0 from ha.1)
  have e : p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN y.2 = ntKEta NF.C (p1gb10L NF y).2 :=
    p1bz_kEta NF y.2
  rw [e]
  exact p1bz5_gl_mdifferentiableAt isCutoff_stdCutoff hη.regD (by linarith) z

/-- **`B (∂̄ G)` represents the filled section of `N_{s,j}`** at every point `(a, η)` with
`a ≠ 0`, for `rN s j ≤ p1bzRadF`. -/
theorem p1bv_isFormRep_N (s : Fin 3) (j : Fin nN) (hrN : D.rN s j ≤ p1bzRadF NF)
    {y : _} (hy : y ∈ p1gb10O D s j) (ha : y.1 ∈ t4kΛ) :
    IsFormRep (A := NF.C.ntAtlas) (δ := NF.C.δ) (h0 := NF.C.h0) (hmono := NF.C.hmono)
      (p1bvF ha (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN y.2) (p1bu1_hU _) :
        Form E2 twoSpheres) (p1gb10G NF y).1 := by
  obtain ⟨hpp, hpa', hproj, H⟩ := p1bv_data_N NF s j hrN hy
  have h := p1bvF_isFormRep NF.hL NF.hs0 (p1gb10_capBall NF) hpp hpa' hproj H
    (show (p1gb10L NF y).1 p1nbJ ∈ t4kΛ from ha)
  have e : p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN y.2 = ntKEta NF.C (p1gb10L NF y).2 :=
    p1bz_kEta NF y.2
  rw [e]
  exact h

/-- **`F_sm = Γ⁻¹ ∂̄(ex ξ)` represents the section of the smooth chart** at `(p, ξ)`. -/
theorem p1bv_isFormRep_sm (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
    (z : (p1gbΨ D In h322 .sm).O) :
    IsFormRep (A := D.As) (δ := D.δs) (h0 := D.h0s) (hmono := D.hmonos)
      (s2Fu jStd ncMU (p1H0Sec D.hAs D.δs D.h0s D.hmonos
        (p1ssXi D.hAs D.δs D.h0s D.hmonos z).1)) ((p1gbGsm D In h322 z).1).down.1 :=
  (p1Sm_section_eq D.hAs D.GS D.δs D.h0s D.hmonos z.1
    ((p1ss_xi_lt z).trans_le (p1bv_rSm_le D))).1

/-- **The section of `N_{s,j}` is carried to the section of the smooth chart.**  At every point
`x = (a, η)` of `N_{s,j}` on the overlap, with `τ(x) = (p, ξ)`, the filled section
`f′ ∘ L (a, η)` is represented by a form `F` with `P1Bu1Sec`, the section of `Ψ_sm` at `(p, ξ)` is
represented by `F_sm`, and the fibre map takes `F` to `F_sm`: `NA F = F_sm`. -/
theorem p1bv_sec_N (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
    (s : Fin 3) (j : Fin nN) (hrN : D.rN s j ≤ p1bzRadF NF)
    (x : (p1gbΨ D In h322 (.N s j)).O) (hx : x ∈ p1g2V D (.N s j)) :
    ∃ (H : P1Bu1Base x.down.1.1 s (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN x.down.1.2)
        (p1bu1Aut (D.cN s j) (p1bt3Tau (In := In) (h322 := h322) (.N s j) x).1)
        (p1H0Sec D.hAs D.δs D.h0s D.hmonos (p1ssXi D.hAs D.δs D.h0s D.hmonos
          (p1bt3Tau (In := In) (h322 := h322) (.N s j) x)).1))
      (F : Form E2 twoSpheres),
      IsFormRep (A := NF.C.ntAtlas) (δ := NF.C.δ) (h0 := NF.C.h0) (hmono := NF.C.hmono) F
        (p1gb10G NF x.down.1).1 ∧
      P1Bu1Sec H.ha H.hU F ∧
      IsFormRep (A := D.As) (δ := D.δs) (h0 := D.h0s) (hmono := D.hmonos) (p1bu1NA H F)
        ((p1gbGsm D In h322 (p1bt3Tau (.N s j) x)).1).down.1 := by
  have H := p1bv_base_N s j hx
  have hG := p1bv_glued_mdiff_N NF s j hrN x.down.2 H.ha
  have hF := p1bvF_sec H.ha (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN x.down.1.2) H.hU hG
  refine ⟨H, _, p1bv_isFormRep_N NF s j hrN x.down.2 H.ha, hF, ?_⟩
  rw [p1bu1NA_sec H hG hF]
  exact p1bv_isFormRep_sm In h322 _

end GWMemoir
