import GWMemoir.P1BunT55

/-!
# The ambient fibre maps of the corner charts: assembly

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8, Lemma 3.17
(pp. 72–74) and §4 (pp. 101–121): over the overlap of a corner chart `C_{s,j}` with the smooth chart
both gluing parameters are `≠ 0`, and the fibre map is `NA ∘ Dn_{a₂}` for `Θ_C(a₁, a₂)`.

* `p1bv_base_C`: the base data at the points of the overlap;
* `P1BvKC`, `P1BvKCi`: an operator represents `NA ∘ Dn`, its inverse `Up ∘ NB`; `p1bvKC_unique`;
* **`p1bv_exists_HC`**: ambient fibre maps `P1Bt5Amb` for `C_{s,j}` which represent them;
* **`p1bv_HC_sec`**: they carry the section to the section, for `rC s j ≤ p1bw12Rad D`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Asm

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC}

local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC)
local notation "FS" => s2FibSc jStd D.hAs D.δs D.h0s D.hmonos
local notation "repC" => IsFormRep (A := D.CC.ntAtlas) (δ := D.CC.δ) (h0 := D.CC.h0)
  (hmono := D.CC.hmono)
local notation "repS" => IsFormRep (A := D.As) (δ := D.δs) (h0 := D.h0s) (hmono := D.hmonos)

/-! ## 1. The base data and the represented maps -/

/-- `P1BvtBase` at the points of the overlap of `C_{s,j}` and `Ψ_sm`. -/
theorem p1bv_base_C (s : Fin 3) (j : Fin nC) {x : (p1g2Psi D (.C s j)).O}
    (hx : x ∈ p1g2V D (.C s j)) :
    P1BvtBase x.down.1.1.1 (p1bvThC (p1cdTau s) x.down.1.1.1 x.down.1.1.2)
      (p1bvcEta x.down.1.1.2 (ntKEta D.CC x.down.1.2))
      (p1bu1Aut (D.κC s j) (p1nstTau (p1g2Psi D (.C s j)) (p1g2Psi D .sm) x).1)
      (p1H0Sec D.hAs D.δs D.h0s D.hmonos (p1ssXi D.hAs D.δs D.h0s D.hmonos
        (p1nstTau (p1g2Psi D (.C s j)) (p1g2Psi D .sm) x)).1) :=
  p1bvC_base (h1 := D.hC1) (hL := D.hL) (hC := p1g2Sub D (.C s j))
    (haut := p1g2_haut D) D.rSm_pos D.rSm_le
    (p1g2Sub D .sm) (p1bv_rSm_le D) hx

/-- Both gluing parameters are `≠ 0` on the overlap. -/
lemma p1bv_Λ_C (s : Fin 3) (j : Fin nC) {x : (p1g2Psi D (.C s j)).O} (hx : x ∈ p1g2V D (.C s j)) :
    x.down.1.1.1 ∈ t4kΛ ∧ x.down.1.1.2 ∈ t4kΛ := by
  have h := p1cst_V_ne_zero (h1 := D.hC1) (hL := D.hL) (hC := p1g2Sub D (.C s j))
    (haut := p1g2_haut D) D.rSm_pos D.rSm_le
    (p1g2Sub D .sm) hx
  exact ⟨⟨h.1, p1co_half₁ (p1cuPt x.down)⟩, ⟨h.2, p1co_half₂ (p1cuPt x.down)⟩⟩

/-- **`L` represents the fibre map `NA ∘ Dn` at `u`.** -/
def P1BvKC (s : Fin 3) (j : Fin nC) (u : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0)
    (L : (ΦC).X 0 →L[ℝ] (FS) 0) : Prop :=
  ∀ (x : (p1g2Psi D (.C s j)).O) (hx : x ∈ p1g2V D (.C s j)), x.down.1 = u →
    ∀ (F : Form E2 chain3.X) (w : (ntFib D.CC) 0), IsAntiOff jStd chain3.X ntCentre3.fold F →
      repC F w.1 → repS (p1bvtNA (p1bv_base_C s j hx) (p1bvcDn x.down.1.1.2 F)) (L w).1

/-- **`M` represents the inverse fibre map `Up ∘ NB` at `u`.** -/
def P1BvKCi (s : Fin 3) (j : Fin nC) (u : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0)
    (M : (FS) 0 →L[ℝ] (ΦC).X 0) : Prop :=
  ∀ (x : (p1g2Psi D (.C s j)).O) (hx : x ∈ p1g2V D (.C s j)), x.down.1 = u →
    ∀ (ϖ : Form E2 sphere3) (w : (FS) 0), IsAntiOff jStd sphere3 ncMU ϖ → repS ϖ w.1 →
      repC (p1bvcUp x.down.1.1.2 (p1bvtNB (p1bv_base_C s j hx) ϖ)) ((M w : (ntFib D.CC) 0)).1

/-- **At most one operator represents the fibre map** at a point of the overlap. -/
lemma p1bvKC_unique {s : Fin 3} {j : Fin nC} {x : (p1g2Psi D (.C s j)).O}
    (hx : x ∈ p1g2V D (.C s j)) {L L' : (ΦC).X 0 →L[ℝ] (FS) 0} (h : P1BvKC s j x.down.1 L)
    (h' : P1BvKC s j x.down.1 L') : L = L' := by
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨F, hF, hr⟩ := p1bz9_ex_form (w : (ntFib D.CC) 0).2
  exact Subtype.ext ((h x hx rfl F w hF hr).unique (h' x hx rfl F w hF hr))

/-- The gluing parameters in the coordinates of the tree chart. -/
lemma p1bv_par_C {s : Fin 3} {j : Fin nC} (x : (p1g2Psi D (.C s j)).O) :
    ‖p1bcℓ x.down.1.1‖ < ntSpA1 D.CC ∧ ∀ i, ‖p1bcℓ x.down.1.1 i‖ < 1 / 2 := by
  refine ⟨by rw [p1bcℓ_norm]; exact ((p1cuO_mem_iff D.CC isCutoff_stdCutoff).1 x.down.2).1,
    fun i => ?_⟩
  rcases p1bw9_fin2 i with rfl | rfl
  · exact p1co_half₁ (p1cuPt x.down)
  · exact p1co_half₂ (p1cuPt x.down)

/-- `B₁₁ H₁₁ F` represents `ρ_a w` when `F` represents `w`. -/
lemma p1bv_rho_C {s : Fin 3} {j : Fin nC} {x : (p1g2Psi D (.C s j)).O} {η : Section E2 chain3.X}
    (hη : ∀ y, IsUnit (p1byLg η y)) (ha₁ : x.down.1.1.1 ∈ t4kΛ) (ha₂ : x.down.1.1.2 ∈ t4kΛ)
    {F : Form E2 chain3.X} {w : (ntFib D.CC) 0} (hw : repC F w.1) :
    repC (p1byB11 hη ha₁ ha₂ (p1byH11 hη ha₁ ha₂ F))
      ((ΦC).P x.down.1.1 0 w : (ntFib D.CC) 0).1 := by
  have hp := p1bv_par_C x
  have h := p1by_rho_rep D.CC D.hC1 hp.1 hp.2 hw
  have e : F - p1byTau (p1bcℓ x.down.1.1) F =
      p1byB11 hη ha₁ ha₂ (p1byH11 hη ha₁ ha₂ F) := by
    rw [p1by_BH11]
    have e' : p1byTau (p1bcℓ x.down.1.1) F =
        p1byTau0 x.down.1.1.1 F + p1byTau1 x.down.1.1.2 F := by
      unfold p1byTau
      rw [if_neg (show p1bcℓ x.down.1.1 p1ccrMG ≠ 0 from ha₁.1),
        if_neg (show p1bcℓ x.down.1.1 p1ccrGG ≠ 0 from ha₂.1)]
      rfl
    rw [e', sub_sub]
  rw [e] at h
  exact h

/-! ## 2. The ambient fibre maps -/

/-- The relations of the represented maps with the projection `ρ_a`. -/
theorem p1bv_rel_C {s : Fin 3} {j : Fin nC} {x : (p1g2Psi D (.C s j)).O}
    (hx : x ∈ p1g2V D (.C s j)) {L : (ΦC).X 0 →L[ℝ] (FS) 0} {M : (FS) 0 →L[ℝ] (ΦC).X 0}
    (hL : P1BvKC s j x.down.1 L) (hM : P1BvKCi s j x.down.1 M) :
    (∀ w, (ΦC).P x.down.1.1 0 (M w) = M w) ∧
      (∀ ζ, (ΦC).P x.down.1.1 0 ζ = ζ → M (L ζ) = ζ) ∧ ∀ w, L (M w) = w := by
  have H := p1bv_base_C s j hx
  obtain ⟨ha₁, ha₂⟩ := p1bv_Λ_C s j hx
  have hη : ∀ y, IsUnit (p1byLg (ntKEta D.CC x.down.1.2) y) := p1bvC_isUnit _
  refine ⟨fun w => ?_, fun ζ hζ => ?_, fun w => ?_⟩
  · obtain ⟨ϖ, hϖ, hr⟩ := p1bz9_ex_form (w : (FS) 0).2
    have h := hM x hx rfl ϖ w hϖ hr
    obtain ⟨h₀, rfl⟩ := p1bvc_ex_F H ϖ
    rw [p1bvc_up_NB hη ha₁ ha₂] at h
    have h' := p1bv_rho_C hη ha₁ ha₂ h
    rw [p1by_HB11] at h'
    exact Subtype.ext (h'.unique h)
  · obtain ⟨F, hF, hr⟩ := p1by_ex_form (ζ : (ntFib D.CC) 0)
    have h' := p1bv_rho_C hη ha₁ ha₂ hr
    rw [hζ] at h'
    have hϖ := p1bvcF_anti ha₁ ha₂ H (p1bvc_H11_anti hη ha₁ ha₂ hF)
    have h1 := hL x hx rfl _ ζ (p1bvc_B11_anti hη ha₁ ha₂ H hϖ) h'
    rw [p1bvc_NA_dn hη ha₁ ha₂] at h1
    have h2 := hM x hx rfl _ _ hϖ h1
    rw [p1bvc_up_NB hη ha₁ ha₂] at h2
    exact Subtype.ext (h2.unique h')
  · obtain ⟨ϖ, hϖ, hr⟩ := p1bz9_ex_form (w : (FS) 0).2
    have h := hM x hx rfl ϖ w hϖ hr
    obtain ⟨h₀, rfl⟩ := p1bvc_ex_F H ϖ
    rw [p1bvc_up_NB hη ha₁ ha₂] at h
    have h1 := hL x hx rfl _ _ (p1bvc_B11_anti hη ha₁ ha₂ H hϖ) h
    rw [p1bvc_NA_dn hη ha₁ ha₂] at h1
    exact Subtype.ext (h1.unique hr)

/-- **The ambient fibre maps of `C_{s,j}`** over its overlap with the smooth chart, representing the
fibre map `NA ∘ Dn`, and its inverse `Up ∘ NB`, at every point. -/
theorem p1bv_exists_HC (In : P1G2TransIn D) (s : Fin 3) (j : Fin nC) :
    ∃ H : P1Bt5Amb (p1cuO D.CC isCutoff_stdCutoff (D.rC s j)) (ΦC) (FS) (p1g2V D (.C s j)),
      ∀ x ∈ p1g2V D (.C s j), P1BvKC s j x.down.1 (H.A x.down.1) ∧
        P1BvKCi s j x.down.1 (H.B x.down.1) := by
  have hSo : IsOpen (p1g2V D (.C s j)) := (p1g2_chartTo_C D In s j).choose_spec.isOpen
  refine Exists.elim (p1bu1_exists_amb (Φ := ΦC) (F := FS)
    (p1cu_isScRetract D.CC isCutoff_stdCutoff (D.rC s j)) hSo
    (fun u L => P1BvKC s j u L ∧ ∃ M : (FS) 0 →L[ℝ] (ΦC).X 0, P1BvKCi s j u M ∧
      ∀ ζ, (ΦC).P u.1 0 ζ = ζ → M (L ζ) = ζ)
    (fun x hx L L' h h' => p1bvKC_unique hx h.1 h'.1) fun x₀ hx₀ => ?_) fun H hH => ?_
  rotate_left
  · refine ⟨H, fun x hx => ⟨(hH x hx).1, ?_⟩⟩
    obtain ⟨-, M, hM, hML⟩ := hH x hx
    have e : H.B x.down.1 = M := ContinuousLinearMap.ext fun w => by
      have h := hML (H.B x.down.1 w) (H.hBK x.down.1 x.down.2 w)
      rw [H.hAB x hx w] at h
      exact h.symm
    rw [e]; exact hM
  obtain ⟨G, hGo, hx₀G, m, hm, hmq⟩ := p1bvC_exists_amb (h1 := D.hC1) (hL := D.hL)
    (hC := p1g2Sub D (.C s j)) (haut := p1g2_haut D) D.rSm_pos D.rSm_le (p1g2Sub D .sm) hx₀
  have hlam := fun {x : (p1g2Psi D (.C s j)).O} (hx : x ∈ p1g2V D (.C s j)) =>
    p1bvC_lam (h1 := D.hC1) (hL := D.hL) (hC := p1g2Sub D (.C s j))
    (haut := p1g2_haut D) D.rSm_pos D.rSm_le
      (p1g2Sub D .sm) hx
  obtain ⟨m1, m2⟩ := hmq x₀ hx₀ hx₀G
  obtain ⟨k1, k2, k3, k4⟩ := hlam hx₀
  have hspec := fun x : (p1g2Psi D (.C s j)).O => p1H0Sec_spec D.hAs D.δs D.h0s D.hmonos
    (p1ssXi D.hAs D.δs D.h0s D.hmonos (p1nstTau (p1g2Psi D (.C s j)) (p1g2Psi D .sm) x)).1
  have H₀ := p1bv_base_C s j hx₀
  obtain ⟨ha₁, ha₂⟩ := p1bv_Λ_C s j hx₀
  obtain ⟨O, hOB⟩ := p1bvC_exists_ops D.CC D.As D.δs D.h0s D.hmonos (p1cdTau s) ha₁ ha₂
  have H₀' : P1BvtBase ((p1bvPC (D.κC s j) (p1cdTau s)).a ((m x₀.down.1).1 : Fin 10 → ℝ))
      ((p1bvPC (D.κC s j) (p1cdTau s)).Θ ((m x₀.down.1).1 : Fin 10 → ℝ))
      (p1bvcEta x₀.down.1.1.2 (ntKEta D.CC x₀.down.1.2))
      ((p1bvPC (D.κC s j) (p1cdTau s)).N ((m x₀.down.1).1 : Fin 10 → ℝ))
      (p1H0Sec D.hAs D.δs D.h0s D.hmonos (p1ssXi D.hAs D.δs D.h0s D.hmonos
        (p1nstTau (p1g2Psi D (.C s j)) (p1g2Psi D .sm) x₀)).1) := by
    rw [m1, k2, k3, k4]; exact H₀
  obtain ⟨G', hG'o, hxG', hG'G, A, Bm, hA, hB, hall'⟩ := p1bvg_local D.hAs D.δs D.h0s D.hmonos
    (p1bvPC (D.κC s j) (p1cdTau s)) (ntFib D.CC) (fun F w => repC F w.1)
    (IsAntiOff jStd chain3.X ntCentre3.fold) D.GS hGo hx₀G hm (hspec x₀).1
    (by rw [m2]; exact (hspec x₀).2)
    (by
      rw [m1]
      intro h
      apply ha₁.1
      rw [← k2, h]
      change (p1csEnc.symm 0).1.1 = 0
      rw [map_zero]; rfl)
    (by
      rw [m1]
      filter_upwards [(isOpen_p1csLamU (D.κC s j) (p1cdTau s)).mem_nhds k1] with l hl
      exact p1bvPC_smAt hl)
    O (fun v F F' => p1bvcUp_add F F') (fun F F' x x' h h' => h.add h')
    (fun v hv F hF _ => p1bvcDn_anti (hOB v hv).2 hF) H₀'
    (fun i p hp => by
      have hsm := s2_small_of_norm_lt jStd (hspec x₀).1 (hspec x₀).2
        ((p1ss_xi_lt (p1nstTau (p1g2Psi D (.C s j)) (p1g2Psi D .sm) x₀)).trans_le (p1bv_rSm_le D))
        i p (closedDisc_sub_KP hp)
      exact s2BlkEps_spec jStd D.As i p (closedDisc_sub_KP hp) _
        (hsm.trans (by linarith [s2BlkEps_pos jStd D.As])))
  obtain ⟨Dl, hDA, hDB⟩ := p1bv_loc (Φ := ΦC) (F := FS) hA hB
  refine ⟨G', hG'o, hxG', Dl, fun y hy hyG => ?_⟩
  obtain ⟨n1, n2⟩ := hmq y hy (hG'G hyG)
  obtain ⟨-, e2, e3, e4⟩ := hlam hy
  have hall := hall' y.down.1 hyG _ _ _ (by rw [n1]; exact e2) (by rw [n1]; exact e3)
    (by rw [n1]; exact e4) (hspec y).1 (by rw [n2]; exact (hspec y).2) (p1bv_base_C s j hy)
  have hKA : P1BvKC s j y.down.1 (A y.down.1) := fun x hx hxy F w hF hw => by
    obtain rfl : x = y := ULift.ext _ _ (Subtype.ext hxy)
    exact hall.1 F w hF hw
  have hKB : P1BvKCi s j y.down.1 (Bm y.down.1) := fun x hx hxy ϖ w hϖ hw => by
    obtain rfl : x = y := ULift.ext _ _ (Subtype.ext hxy)
    exact hall.2 ϖ w hϖ hw
  have hrel := p1bv_rel_C hy hKA hKB
  rw [hDA, hDB]
  exact ⟨⟨hKA, Bm y.down.1, hKB, hrel.2.1⟩, hrel.1, hrel.2.1, hrel.2.2⟩

/-! ## 3. The section -/

/-- **The ambient fibre maps of `C_{s,j}` carry the section**: for `rC s j ≤ p1bw12Rad D` the filled
section is carried to the section of the smooth chart. -/
theorem p1bv_HC_sec (CF : P1GBCFit D) (In : P1G2TransIn D)
    (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)
    (s : Fin 3) (j : Fin nC) {x : (p1gbΨ D In h322 (.C s j)).O} (hx : x ∈ p1g2V D (.C s j))
    {L : (ΦC).X 0 →L[ℝ] (FS) 0} (hL : P1BvKC s j x.down.1 L) :
    L (p1bcCG D.CC ntNodeDiscs_centre3 (fun _ => ntcE D.CC) x.down.1) =
      ((p1gbGsm D In h322 (p1bt3Tau (.C s j) x)).1).down := by
  have H := p1bv_base_C s j hx
  obtain ⟨ha₁, ha₂⟩ := p1bv_Λ_C s j hx
  have hη : ∀ y, IsUnit (p1byLg (ntKEta D.CC x.down.1.2) y) := p1bvC_isUnit _
  have hd := p1bw11_data CF In h322 s j x
  have hreg := p1by_regC In h322 hrC s j x
  have hr := p1by_sec11 D.hL D.hC1 p1bcC_capBall hd.1 hd.2.1 hd.2.2 hreg.1
    (p1by_half In h322 s j x) hreg.2 ha₁ ha₂
  have hsmall := ((D.hRC s j).adm x.down.1.2 (p1co_lt (p1cuPt x.down))).small
  have hmd : MDifferentiable 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1cgGl11 (p1byU (ntKEta D.CC x.down.1.2)) stdCutoff x.down.1.1.1 x.down.1.1.2) := by
    intro y
    have h := (p1cr_loc11 hsmall isCutoff_stdCutoff ha₁.1 ha₁.2 ha₂.1 ha₂.2 y).contMDiffAt
    rw [D.hL] at h
    exact h.mdifferentiableAt one_ne_zero
  have e := p1bvc_NA_sec hη ha₁ ha₂ H (p1bvc_mdiff ha₁ ha₂ hmd)
  have hsm := p1bv_isFormRep_sm In h322 (p1bt3Tau (.C s j) x)
  have ha' : IsAntiOff jStd sphere3 ncMU (p1bvcF x.down.1.1.1 x.down.1.1.2
      (p1bvThC (p1cdTau s) x.down.1.1.1 x.down.1.1.2) (ntKEta D.CC x.down.1.2)
      (p1bu1Aut (D.κC s j) (p1nstTau (p1g2Psi D (.C s j)) (p1g2Psi D .sm) x).1)
      (p1H0Sec D.hAs D.δs D.h0s D.hmonos (p1ssXi D.hAs D.δs D.h0s D.hmonos
        (p1nstTau (p1g2Psi D (.C s j)) (p1g2Psi D .sm) x)).1)
      (sphere3.dbar jStd (p1cgGl11 (p1byU (ntKEta D.CC x.down.1.2)) stdCutoff
        x.down.1.1.1 x.down.1.1.2))) :=
    p1bvcF_anti ha₁ ha₂ H fun y => ContinuousLinearMap.ext
      ((NodalSurface.mem_antiLinearForms ..).1 (sphere3.dbar_mem_antiLinearForms jStd _ y))
  have h := hL x hx rfl _ (p1bcCG D.CC ntNodeDiscs_centre3 (fun _ => ntcE D.CC) x.down.1)
    (p1bvc_B11_anti hη ha₁ ha₂ H ha') hr
  rw [e] at h
  exact Subtype.ext (h.unique hsm)

end Asm

end GWMemoir
