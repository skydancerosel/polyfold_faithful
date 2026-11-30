import GWMemoir.GwIsoKCore
import GWMemoir.SaSpliceCore

/-!
# A point of the splicing core over `a ≠ 0` moved by `R`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the splicing core of
p. 68, the action of Definition 3.11), for the sphere with one nodal pair `{e₂, -e₂}` and
`R(z) = 1/z`.

The section is `ξ(y) = ρ(y₂) y₁ e` with `ρ(y₂) = χ(1 - y₂² - 4e^{-4π})`, `χ` the smooth
transition (`gwIsoK_xi`).  It is smooth, vanishes at `±e₂`, and `ξ ∘ R = -ξ`
(`gwIsoK_xi_R`).  In a stereographic neck chart `1 - y₂² = 4|w|²/(1 + |w|²)²`, so `ξ` vanishes
on `|w| ≤ e^{-2π}`, i.e. its neck representatives vanish for `s ≥ 1`
(`gwIsoK_neckRep_xi_far`).  The gluing length `φ(|a|)` exceeds 4 for `0 < |a| < 1/2`, so
`⊖_a` does not see the node pair (`saTP_eq`, `saBP_eq`, `saTN_eq`, `saBN_eq` with `σ = 0`).

* **`gwIsoK_witness_moved`**: for every `u`, every `e ≠ 0`, `δ₀ < 2π` and every cut-off, the
  representatives `v` of `ξ` satisfy `v ≠ 0`, `T v = -v ≠ v`, and `(a, v)`, `(a, T v)` lie in the
  core over every `a` with `|a| < 1/2`.  The neck representative is non-zero at
  `(s, t) = (1/2, 1/4)` (`gwIsoK_neckRep_xi_ne`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff reflH Phi Van van_of_ae van_reflH)

/-! ## 1. The cut-off and the section -/

/-- `ρ(y₂) = χ(1 - y₂² - 4e^{-4π})`: zero near `y₂ = ±1`. -/
def gwIsoK_rho (t : ℝ) : ℝ :=
  Real.smoothTransition (1 - t ^ 2 - 4 * Real.exp (-4 * Real.pi))

lemma gwIsoK_contDiff_rho : ContDiff ℝ ∞ gwIsoK_rho :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)

lemma gwIsoK_one_sub_sq {s : ℝ} (hs : s ^ 2 = 1) {N : ℝ} (hN : 0 ≤ N) :
    1 - (s * (N - 1) / (N + 1)) ^ 2 = 4 * N / (N + 1) ^ 2 := by
  have h1 : N + 1 ≠ 0 := by positivity
  rw [div_pow, mul_pow, hs, one_mul]
  field_simp
  ring

/-- `ρ = 0` at the points `s (N - 1)/(N + 1)` with `N ≤ e^{-4π}`. -/
lemma gwIsoK_rho_far {s : ℝ} (hs : s ^ 2 = 1) {N : ℝ} (hN : 0 ≤ N)
    (hNs : N ≤ Real.exp (-4 * Real.pi)) : gwIsoK_rho (s * (N - 1) / (N + 1)) = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [gwIsoK_one_sub_sq hs hN]
  have h1 : 1 ≤ (N + 1) ^ 2 := by nlinarith
  have h2 : 4 * N / (N + 1) ^ 2 ≤ 4 * N := div_le_self (by positivity) h1
  linarith

lemma gwIsoK_exp_le : Real.exp (-2 * Real.pi) ≤ 1 / 4 := by
  have h1 := Real.add_one_le_exp (2 * Real.pi)
  have h2 : Real.exp (-2 * Real.pi) * Real.exp (2 * Real.pi) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-2 * Real.pi)
  nlinarith [Real.pi_gt_three]

/-- `ρ > 0` at the points `s (N - 1)/(N + 1)` with `N = e^{-2π}`. -/
lemma gwIsoK_rho_near {s : ℝ} (hs : s ^ 2 = 1) :
    0 < gwIsoK_rho (s * (Real.exp (-2 * Real.pi) - 1) / (Real.exp (-2 * Real.pi) + 1)) := by
  set N := Real.exp (-2 * Real.pi) with hNdef
  have hN := Real.exp_pos (-2 * Real.pi)
  have hN4 : N ≤ 1 / 4 := gwIsoK_exp_le
  have hsq : Real.exp (-4 * Real.pi) = N ^ 2 := by
    rw [hNdef, sq, ← Real.exp_add]; ring_nf
  refine Real.smoothTransition.pos_of_pos ?_
  rw [gwIsoK_one_sub_sq hs hN.le, hsq]
  have h1 : 0 < (N + 1) ^ 2 := by positivity
  rw [sub_pos, lt_div_iff₀ h1]
  nlinarith [mul_pos hN hN, mul_pos (mul_pos hN hN) hN]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The coordinate `y_i` of a point of `S²`. -/
def gwIsoK_c (i : Fin 3) (y : S2) : ℝ := (y : E3) i

/-- **The section** `ξ(y) = ρ(y₂) y₁ e`. -/
def gwIsoK_xi (e : E) (y : S2) : E := (gwIsoK_rho (gwIsoK_c 2 y) * gwIsoK_c 1 y) • e

lemma gwIsoK_xi_mem (e : E) : gwIsoK_xi e ∈ gwIso_sec E := by
  refine gwIso_mem_sec_iff.2 ⟨?_, by simp [gwIsoK_xi, gwIsoK_c, pt]⟩
  have hL : ContDiff ℝ ∞ fun w : E3 => (gwIsoK_rho (w 2) * w 1) • e :=
    ((gwIsoK_contDiff_rho.comp (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff).mul
      (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff).smul contDiff_const
  exact hL.contMDiff.comp contMDiff_coe_sphere

lemma gwIsoK_c_R (y : S2) :
    gwIsoK_c 1 (gwIso_R y) = -gwIsoK_c 1 y ∧ gwIsoK_c 2 (gwIso_R y) = -gwIsoK_c 2 y := by
  unfold gwIsoK_c; rw [gwIso_R_coe, gwIso_L_apply]
  exact ⟨(gwIso_Lfun_apply _).2.1, (gwIso_Lfun_apply _).2.2⟩

lemma gwIsoK_xi_R (e : E) : gwIso_pull (gwIsoK_xi e) = (-1 : ℝ) • gwIsoK_xi e := by
  funext y
  have h := gwIsoK_c_R (y : S2)
  change gwIsoK_xi e (gwIso_R y) = (-1 : ℝ) • gwIsoK_xi e y
  simp only [gwIsoK_xi, h.1, h.2, smul_smul, gwIsoK_rho, neg_sq]
  congr 1; ring

lemma gwIsoK_xi_node {u : S2 → E} {A : SectionAtlas (E := E) sphereNode u} (e : E)
    (j : Fin A.nn) : gwIsoK_xi e (A.node j) = 0 := by
  obtain ⟨q, hq, hx⟩ := A.node_nodal j
  rw [show q = s(pt 2, -pt 2) from hq] at hx
  rcases Sym2.mem_iff.1 hx with h | h
  · rw [h]; simp [gwIsoK_xi, gwIsoK_c, pt]
  · rw [h]; simp [gwIsoK_xi, gwIsoK_c, pt]

/-! ## 2. The neck representatives -/

section Neck

variable {u : S2 → E} {A : SectionAtlas (E := E) sphereNode u} (hA : gwIso2_IsStd A) (e : E)

include hA in
/-- The neck representative of `ξ`: `χ(s) ρ(y₂) y₁ e_k*(e)` at `y = σ⁻¹(e^{-2π(s+it)})`. -/
lemma gwIsoK_neckRep_xi (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) (p : ℝ × ℝ) :
    neckRep A j k (gwIsoK_xi e) p = Real.smoothTransition (p.1 + 0) *
      ((gwIsoK_rho (gwIsoK_c 2 ((A.hol j).symm (expPolar (p.1 + 0, p.2)))) *
        gwIsoK_c 1 ((A.hol j).symm (expPolar (p.1 + 0, p.2)))) * crd k e) := by
  rw [gwIso2_neckRep_eq hA]
  change nodeSec_rho (expPolar (p.1 + 0, p.2)) * crdL k (gwIsoK_xi e
    ((A.hol j).symm (expPolar (p.1 + 0, p.2))) - gwIsoK_xi e ((A.hol j).symm 0)) = _
  rw [nodeSec_rho_expPolar, gwIso2_hol_symm_zero, gwIsoK_xi_node, sub_zero, crdL_apply]
  simp only [gwIsoK_xi, map_smul, smul_eq_mul]

lemma gwIsoK_normSq_expPolar (p : ℝ × ℝ) :
    Complex.normSq (expPolar p) = Real.exp (-4 * Real.pi * p.1) := by
  rw [Complex.normSq_eq_norm_sq, norm_expPolar_sq]

include hA in
/-- **The neck representatives of `ξ` vanish for `s ≥ 1`.** -/
lemma gwIsoK_neckRep_xi_far (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) {p : ℝ × ℝ}
    (hp : 1 ≤ p.1) : neckRep A j k (gwIsoK_xi e) p = 0 := by
  rw [gwIsoK_neckRep_xi hA]
  obtain ⟨⟨s, hs, hh⟩, -⟩ := hA j
  set w := expPolar (p.1 + 0, p.2)
  have hy : gwIsoK_c 2 ((A.hol j).symm w) =
      s * (Complex.normSq w - 1) / (Complex.normSq w + 1) :=
    (congrArg (fun φ : OpenPartialHomeomorph S2 ℂ => gwIsoK_c 2 (φ.symm w)) hh).trans
      (stereoCInv_apply s _).2.2
  have hN : Complex.normSq w ≤ Real.exp (-4 * Real.pi) := by
    rw [gwIsoK_normSq_expPolar, Real.exp_le_exp]
    simp only [add_zero]
    nlinarith [Real.pi_pos]
  rw [hy, gwIsoK_rho_far hs (Complex.normSq_nonneg _) hN]
  ring

lemma gwIsoK_expPolar_im : (expPolar ((1 / 2 : ℝ) + 0, 1 / 4)).im ≠ 0 := by
  have hz : (-2 * Real.pi * ((((1 / 2 : ℝ) + 0 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * Complex.I)).im =
      -(Real.pi / 2) := by
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_im, Complex.I_im,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.add_re]
    norm_num; ring
  rw [expPolar, Complex.exp_im]
  change Real.exp _ * Real.sin (-2 * Real.pi * ((((1 / 2 : ℝ) + 0 : ℝ) : ℂ) +
    ((1 / 4 : ℝ) : ℂ) * Complex.I)).im ≠ 0
  rw [hz, Real.sin_neg, Real.sin_pi_div_two]
  exact mul_ne_zero (Real.exp_pos _).ne' (by norm_num)

include hA in
/-- **The neck representative of `ξ` is non-zero at `(1/2, 1/4)`** when `e_k*(e) ≠ 0`. -/
lemma gwIsoK_neckRep_xi_ne (j : Fin A.nn) {k : Fin (Module.finrank ℝ E)} (hk : crd k e ≠ 0) :
    neckRep A j k (gwIsoK_xi e) ((1 / 2 : ℝ), (1 / 4 : ℝ)) ≠ 0 := by
  rw [gwIsoK_neckRep_xi hA]
  obtain ⟨⟨s, hs, hh⟩, -⟩ := hA j
  set w := expPolar ((1 / 2 : ℝ) + 0, 1 / 4)
  have hy2 : gwIsoK_c 2 ((A.hol j).symm w) =
      s * (Complex.normSq w - 1) / (Complex.normSq w + 1) :=
    (congrArg (fun φ : OpenPartialHomeomorph S2 ℂ => gwIsoK_c 2 (φ.symm w)) hh).trans
      (stereoCInv_apply s _).2.2
  have hy1 : gwIsoK_c 1 ((A.hol j).symm w) = -2 * s * w.im / (Complex.normSq w + 1) :=
    (congrArg (fun φ : OpenPartialHomeomorph S2 ℂ => gwIsoK_c 1 (φ.symm w)) hh).trans
      (stereoCInv_apply s _).2.1
  have hN : Complex.normSq w = Real.exp (-2 * Real.pi) := by
    rw [gwIsoK_normSq_expPolar]; congr 1; ring
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hn : Complex.normSq w + 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) one_pos).ne'
  refine mul_ne_zero (Real.smoothTransition.pos_of_pos (by norm_num)).ne'
    (mul_ne_zero (mul_ne_zero ?_ ?_) hk)
  · rw [hy2, hN]; exact (gwIsoK_rho_near hs).ne'
  · rw [hy1]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs0) gwIsoK_expPolar_im) hn

end Neck

/-! ## 3. The witness -/

section Witness

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

local notation "H0" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)

/-- **The anti-gluing does not see remainders vanishing for `s > 1`, resp. `s' < -1`**, once
`R ≥ 4`. -/
lemma gwIsoK_anti_far {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ} (hR2 : 2 ≤ R) (hR : 4 ≤ R)
    (ϑ c : ℝ) {w w' : H0} (hw : Van (Ioi 1) (valCLM _ _ w)) (hw' : Van (Iio (-1)) (valCLM _ _ w')) :
    (Phi δ h0 hmono hβ hR2 ϑ 0 ((c, gwIsoK_qP δ h0 hmono 0 w, gwIsoK_qN δ h0 hmono 0 w') :
      (Neck.scPair δ h0 hmono) 0)).2 = 0 := by
  have hR' : (0 : ℝ) + 2 ≤ R / 2 := by linarith
  have hw0 : Van (Ioi ((0 : ℝ) + 1)) (valCLM _ _ (w - 0)) := by rw [sub_zero, zero_add]; exact hw
  have hw0' : Van (Iio (-(0 : ℝ) - 1)) (valCLM _ _ (w' - 0)) := by
    rw [sub_zero, neg_zero, zero_sub]; exact hw'
  change (Neck.TP δ h0 hmono hR2 0 (Neck.qPo 3 δ h0 hmono 0 w) +
      Neck.TN δ h0 hmono hR2 0 (Neck.qNo 3 δ h0 hmono 0 w'),
    Neck.BP δ h0 hmono hβ hR2 0 (Neck.qPo 3 δ h0 hmono 0 w) +
      Neck.BN δ h0 hmono hβ hR2 ϑ 0 (Neck.qNo 3 δ h0 hmono 0 w')) = 0
  rw [saTP_eq δ h0 hmono hR2 hR' hw0, saTN_eq δ h0 hmono hR2 hR' hw0',
    saBP_eq δ h0 hmono hβ hR2 hR' hw0, saBN_eq δ h0 hmono hβ hR2 ϑ hR' hw0']
  refine Prod.ext ?_ ?_
  · change Neck.TP δ h0 hmono hR2 0 (0 : (Neck.scHalfPos δ h0 hmono) 0) +
      Neck.TN δ h0 hmono hR2 0 (0 : (Neck.scHalfNeg δ h0 hmono) 0) = 0
    rw [map_zero, map_zero, add_zero]
  · change Neck.BP δ h0 hmono hβ hR2 0 (0 : (Neck.scHalfPos δ h0 hmono) 0) +
      Neck.BN δ h0 hmono hβ hR2 ϑ 0 (0 : (Neck.scHalfNeg δ h0 hmono) 0) =
        (0 : (Neck.scCyl δ h0 hmono) 0)
    rw [map_zero, map_zero, add_zero]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Witness: a point of the core over every `a`, `a ≠ 0` included, moved by `R`.** For every
`u`, `e ≠ 0`, `δ₀ < 2π` and cut-off, the representatives `v` of `ξ(y) = ρ(y₂) y₁ e` satisfy
`v ≠ 0`, `T v = -v ≠ v`, and `(a, v)`, `(a, T v)` lie in the core for every `|a| < 1/2`. -/
theorem gwIsoK_witness_moved (u : S2 → E) (e : E) (he : e ≠ 0) :
    ∃ A : SectionAtlas (E := E) sphereNode u, ∃ S : gwIso_Sym A, ∃ j : Fin A.nn,
      ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ), δ 0 < 2 * Real.pi →
      ∀ {β : ℝ → ℝ} (hβ : IsCutoff β), ∃ v, v ≠ 0 ∧
        gwIso_Tlvl A S δ h0 hmono 0 v = -v ∧ gwIso_Tlvl A S δ h0 hmono 0 v ≠ v ∧
        ∀ a : ℂ, ‖a‖ < 1 / 2 → (a, v) ∈ gwIsoK_K S j δ h0 hmono hβ ∧
          (a, gwIso_Tlvl A S δ h0 hmono 0 v) ∈ gwIsoK_K S j δ h0 hmono hβ := by
  obtain ⟨A, -, ⟨S⟩, hA⟩ := gwIso2_exists_atlas (E := E) u
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  obtain ⟨hξ, hm⟩ := gwIso_mem_sec_iff.1 (gwIsoK_xi_mem e)
  refine ⟨A, S, j, fun δ h0 hmono hδ β hβ => ?_⟩
  have hrep := gwIso2_isRep_smoothBlocks hA hξ δ h0 hmono hδ
  set v := gwIso2_smoothBlocks hA hξ δ h0 hmono hδ
  have hv : v ∈ sectionSpace A δ h0 hmono := gwIso2_smoothBlocks_mem hA hξ δ h0 hmono hδ hm
  have hT : gwIso_Tlvl A S δ h0 hmono 0 v = -v := by
    have h1 := gwIso_isRep_pull (S := S) hrep
    rw [gwIsoK_xi_R] at h1
    rw [gwIso_isRep_unique h1 (hrep.smul (-1)), neg_one_smul]
  have hv0 : v ≠ 0 := by
    intro h0v
    obtain ⟨k, hk⟩ : ∃ k, crd k e ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine he ((Module.finBasis ℝ E).ext_elem fun k => ?_)
      simp only [map_zero]
      exact hcon k
    have h1 : neckRep A j k (gwIsoK_xi e) =ᵐ[cyl] 0 := by
      refine (hrep.2 j k).2.symm.trans ?_
      rw [h0v]
      exact val_zero_ae
    have hle : (volume : Measure (ℝ × ℝ)).restrict openStrip ≤ cyl := by
      rw [cyl_eq_vol_restrict]; exact Measure.restrict_mono openStrip_sub le_rfl
    have h3 := Measure.eqOn_open_of_ae_eq (h1.filter_mono (ae_mono hle))
      (isOpen_univ.prod isOpen_Ioo) (gwIso2_continuous_neckRep hA hξ j k).continuousOn
      continuousOn_const
    exact gwIsoK_neckRep_xi_ne hA e j hk (h3 (show ((1 / 2 : ℝ), (1 / 4 : ℝ)) ∈ openStrip from
      ⟨mem_univ _, by norm_num, by norm_num⟩))
  have hne : gwIso_Tlvl A S δ h0 hmono 0 v ≠ v := fun h => hv0 (by
    have h2 : -v = v := hT.symm.trans h
    have h3 : (2 : ℝ) • v = 0 := by
      rw [two_smul]; nth_rewrite 1 [← h2]; exact neg_add_cancel v
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero)
  have hfar : ∀ j' k, Van (Ioi 1) (valCLM _ _ (v.2 (j', k)).2) := fun j' k =>
    van_of_ae (hrep.2 j' k).2 fun x hx => gwIsoK_neckRep_xi_far hA e j' k (le_of_lt hx)
  refine ⟨v, hv0, hT, hne, fun a ha => ?_⟩
  have hK : (a, v) ∈ gwIsoK_K S j δ h0 hmono hβ := by
    by_cases ha0 : a = 0
    · subst ha0; exact (gwIsoK_K_zero S j hβ v).2 hv
    refine (gwIsoK_K_iff_anti S j hβ ha0 ha v).2 ⟨hv, fun k => ?_⟩
    rw [gwIsoK_pair_apply]
    exact gwIsoK_anti_far hβ _ (Neck.four_lt_glLength ha0 ha).le _ _ (hfar j k)
      (van_reflH (hfar (S.πn j) k) 0 0 fun s hs => by
        simp only [mem_Iio] at hs; simp only [mem_Ioi]; linarith)
  exact ⟨hK, gwIsoK_K_T S j hβ hK⟩

end Witness

end GWMemoir
