import GWMemoir.P1Ori23
import GWMemoir.P1OrSm3Cont

/-!
# The linearization at the unperturbed map is complex linear

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101), for `u = id` on `sphere3`, `J = jStd` the complex structure of `S²`.

The section space at `u = id` carries `η ↦ j η` (`(j η)(y) = j_y (η y)`), and the fibre of the
`(0,1)`-forms carries `ξ ↦ j ∘ ξ`.  On anti-linear forms `j ∘ ξ = -ξ ∘ j`, and `ξ ↦ ξ ∘ j` is
the operator `p1ordJF` of `GWMemoir.P1Ori14`; so `j ∘ ξ` is `-p1ordJF ξ`.  In the disc charts `j`
is a constant matrix, and `D f_id(0) η` is there `½ (L + j L j)`, `L` the derivative of the
reading of `η`; hence

  `D f_id(0) (j η) = j ∘ D f_id(0) η = -(D f_id(0) η) ∘ j`.

* `p1okJs`: `η ↦ j η` as an sc-operator of the section space; `p1okJs_isRep`, `p1okJs_sq`,
  `p1okJs_H0` (it preserves the sections vanishing at the marked points);
* **`p1ok_DF_ae`**: the linearization at `0` in the discs;
* **`p1okD_J`**: `D f_id(0) (j η) = -p1ordJF (D f_id(0) η)`.

The minus sign is that of `ξ ↦ ξ ∘ j` against `ξ ↦ j ∘ ξ`: the linearization is complex linear
for the pair (`η ↦ j η`, `ξ ↦ j ∘ ξ`), and anti-linear for (`η ↦ j η`, `ξ ↦ ξ ∘ j`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Sec

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-! ## 1. `η ↦ j η` on the section space -/

theorem p1ok_psi_j (y : S2) (v : E2) : s2Psi y (jStd.J y v) = J0C (s2Psi y v) := by
  rw [J0C_apply]; exact s2Psi_j y v

theorem p1ok_psiInv_j (y : S2) (v : E2) : s2PsiInv y (J0C (s2Psi y v)) = jStd.J y v := by
  rw [← p1ok_psi_j, s2PsiInv_s2Psi]

/-- **`η ↦ j η` on the section space at `u = id`** (`Ψ⁻¹ i Ψ`). -/
def p1okJs : ScOperator (s2SecSc hA δ h0 hmono) (s2SecSc hA δ h0 hmono) :=
  s2MOp hA δ h0 hmono (K := fun _ => J0C) (K' := fun _ => -J0C) contMDiff_const contMDiff_const
    (fun _ => by ext1 x; simp [J0C_apply, smul_smul])
    (fun _ => by ext1 x; simp [J0C_apply, smul_smul])

variable {hA δ h0 hmono}

/-- **`p1okJs` maps the representatives of `η` to those of `j η`.** -/
theorem p1okJs_isRep {η : Section E2 sphere3} {v : (s2SecSc hA δ h0 hmono) 0}
    (hr : IsRep η v.1) : IsRep (fun y => jStd.J y (η y)) (p1okJs hA δ h0 hmono 0 v).1 := by
  have h := s2MOp_isRep hA δ h0 hmono (K := fun _ => J0C) (K' := fun _ => -J0C) contMDiff_const
    contMDiff_const (fun _ => by ext1 x; simp [J0C_apply, smul_smul])
    (fun _ => by ext1 x; simp [J0C_apply, smul_smul]) hr
  have e : (fun y : sphere3.S => s2PsiInv y (J0C (s2Psi y (η y)))) =
      fun y => jStd.J y (η y) := funext fun y => p1ok_psiInv_j y (η y)
  rw [e] at h
  exact h

theorem p1ok_J_J (y : S2) (v : E2) : jStd.J y (jStd.J y v) = -v := by
  have := congrArg (fun L : E2 →L[ℝ] E2 => L v) (jStd.sq y)
  simpa using this

/-- **`j² = -1` on the section space.** -/
theorem p1okJs_sq (v : (s2SecSc hA δ h0 hmono) 0) :
    p1okJs hA δ h0 hmono 0 (p1okJs hA δ h0 hmono 0 v) = -v := by
  obtain ⟨η, -, hr⟩ := s2_exists_rep hA δ h0 hmono v
  have h := p1okJs_isRep (p1okJs_isRep hr)
  have e : (fun y : sphere3.S => jStd.J y (jStd.J y (η y))) = ((-1 : ℝ) • η : Section E2 sphere3) :=
    funext fun y => (p1ok_J_J y (η y)).trans (neg_one_smul ℝ (η y)).symm
  rw [e] at h
  refine Subtype.ext ((p1k_isRep_unique h (hr.smul (-1))).trans ?_)
  rw [neg_one_smul]; rfl

theorem p1ok_isCont_j {η : Section E2 sphere3} (hc : IsContSection ncMU η) :
    IsContSection ncMU fun y => jStd.J y (η y) := by
  have h1 : Continuous fun y : sphere3.S => s2Psi y (η y) :=
    continuous_of_isContSection (X := sphere3) (fun _ => rfl) (s2_isCont_T hc)
  have h2 : Continuous fun y : sphere3.S => J0C (s2Psi y (η y)) := J0C.continuous.comp h1
  have h3 := s2_isCont_S (ncJ_isContSection h2)
  have e : (fun y : sphere3.S => s2PsiInv y (J0C (s2Psi y (η y)))) =
      fun y => jStd.J y (η y) := funext fun y => p1ok_psiInv_j y (η y)
  rwa [e] at h3

/-- `j` preserves the sections vanishing at the marked points. -/
theorem p1okJs_H0 {v : (s2SecSc hA δ h0 hmono) 0} (hv : v ∈ p1H0Sub hA δ h0 hmono) :
    p1okJs hA δ h0 hmono 0 v ∈ p1H0Sub hA δ h0 hmono := by
  obtain ⟨η, hc, hr⟩ := s2_exists_rep hA δ h0 hmono v
  have h := (mem_p1H0Sub_iff hA δ h0 hmono hc hr).1 hv
  exact (mem_p1H0Sub_iff hA δ h0 hmono (p1ok_isCont_j hc) (p1okJs_isRep hr)).2 fun i => by
    rw [h i, map_zero]

/-! ## 2. The linearization at `0` in the discs -/

/-- The reading of `j η` in a chart is `M` applied to that of `η`, `M` the constant matrix of `j`
there. -/
theorem p1ok_s2C_j (z : S2) (η : Section E2 sphere3) (x : E2) :
    s2C z (fun y => jStd.J y (η y)) x = p1ordM z (s2C z η x) := by
  have hq : (extChartAt 𝓘(ℝ, E2) z).symm x ∈ (extChartAt 𝓘(ℝ, E2) z).source :=
    s2_symm_mem_source z x
  rw [← p1ord_qJMat_eq hq]
  simp only [qJMat, ContinuousLinearMap.comp_apply]
  rw [s2C_tcc]
  rfl

theorem p1ok_kR (i : Fin A.nd) (p : ℝ × ℝ) : p1kR (A := A) i p = p1ordM (A.center i) :=
  p1k_s2J_const _ _ _

/-- **`D f_id(0) v` in a disc block**: `χ · e_k*(½ (L + j L j) e_d)`, `L` the derivative of the
reading of the section represented by `v`. -/
theorem p1ok_DF_ae {v : (s2SecSc hA δ h0 hmono) 0} {η : Section E2 sphere3}
    (hc : IsContSection ncMU η) (hr : IsRep η v.1) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) :
    ∀ᵐ x ∂cyl, H.val ((s2DF jStd hA G δ h0 hmono v).1.1 (i, d, k)) x =
      discCut x * crd k (p1kT (p1ordM (A.center i)) (p1kL i η x) (EuclideanSpace.single d 1)) := by
  have hm := (s2DF jStd hA G δ h0 hmono v).2
  obtain ⟨ζ, -, hζ⟩ : (s2DF jStd hA G δ h0 hmono v).1 ∈ formsSub jStd A δ h0 hmono := by
    rw [← fibreSpace_eq_formsSub]; exact hm
  have h3 : ∀ᵐ x ∂cyl, ∀ t : Fin 2 × Fin (Module.finrank ℝ E2),
      H.val (s2ruL hA G δ h0 hmono 0 (i, t.1, t.2) v.1) x =
        discCut x * ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1)) :=
    ae_all_iff.2 fun t => by
      rw [val_s2ruL_zero]
      exact ruBlock_rep sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono hc hr i t.1 t.2
  filter_upwards [coeFn_s2DF_disc jStd hA G δ h0 hmono v (i, d, k), hζ.1 i d k, h3,
    ae_disc_or_ext] with x e1 e2 e3 hx
  rcases hx with ⟨-, hx | hx⟩
  · have hxc := discD_sub_closedDisc hx
    rw [e1 hxc]
    simp only [p1k_pG_s2gP (A.center i) (A.ε i) (s2BlkEps jStd A) (s2BlkEps_pos jStd A)
      (s2BlkEps_spec jStd A i) hxc, zero_mul, Finset.sum_const_zero, mul_zero, zero_add, e3]
    rw [← p1ok_kR i x, p1k_L_decomp hA δ h0 hmono hc hr i hx, p1kT_apply, ← p1k_coef_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  · have hcut := discCut_eq_zero (not_mem_closedDisc_of_extD hx)
    refine e2.trans ?_
    simp only [formDiscRep, hcut, zero_mul]

theorem p1ok_M_sq (z : S2) (w : E2) : p1ordM z (p1ordM z w) = -w := by
  exact congrArg (fun L : E2 →L[ℝ] E2 => L w) (s2J_sq jStd z 0)

/-- `½ (M L + M (M L) M) w = -½ (L + M L M) (M w)`. -/
theorem p1ok_T_alg (z : S2) (L : E2 →L[ℝ] E2) (w : E2) :
    p1kT (p1ordM z) ((p1ordM z).comp L) w = -p1kT (p1ordM z) L (p1ordM z w) := by
  rw [p1kT_apply, p1kT_apply]
  simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply, p1ok_M_sq,
    map_neg]
  module

/-- **The linearization at `0` is complex linear**: `D f_id(0) (j η) = j ∘ D f_id(0) η`, where
`j ∘ ξ = -ξ ∘ j` is `-p1ordJF ξ`. -/
theorem p1okD_J (v : (s2SecSc hA δ h0 hmono) 0) :
    s2DF jStd hA G δ h0 hmono (p1okJs hA δ h0 hmono 0 v) =
      -p1ordJF δ h0 hmono hA (s2DF jStd hA G δ h0 hmono v) := by
  obtain ⟨η, hc, hr⟩ := s2_exists_rep hA δ h0 hmono v
  refine Subtype.ext (Prod.ext (funext fun o => ?_) (funext fun j =>
    (isEmpty_neck_of_nodes_empty rfl A).elim j.1))
  obtain ⟨i, d, k⟩ := o
  set w := s2DF jStd hA G δ h0 hmono v with hw
  have hL : ∀ x ∈ discD, p1kL i (fun y => jStd.J y (η y)) x =
      (p1ordM (A.center i)).comp (p1kL i η x) := fun x hx => by
    have hd := (p1r_contDiffAt_s2C_place hA hc hr i hx).differentiableAt one_ne_zero
    have e : s2C (A.center i) (fun y => jStd.J y (η y)) =
        fun x => p1ordM (A.center i) (s2C (A.center i) η x) := funext fun x => p1ok_s2C_j _ η x
    change fderiv ℝ (s2C (A.center i) fun y => jStd.J y (η y)) _ = _
    rw [e]
    exact ((p1ordM (A.center i)).hasFDerivAt.comp _ hd.hasFDerivAt).fderiv
  have key : (-p1ordJF δ h0 hmono hA w).1.1 (i, d, k) =
      (-1 : ℝ) • (p1ordC A i d 0 • w.1.1 (i, 0, k) + p1ordC A i d 1 • w.1.1 (i, 1, k)) := by
    rw [neg_one_smul]; rfl
  rw [key]
  refine H_ext_ae ?_
  filter_upwards [p1ok_DF_ae G (p1ok_isCont_j hc) (p1okJs_isRep hr) i d k,
    p1ok_DF_ae G hc hr i 0 k, p1ok_DF_ae G hc hr i 1 k,
    val_smul_ae (-1) (p1ordC A i d 0 • w.1.1 (i, 0, k) + p1ordC A i d 1 • w.1.1 (i, 1, k)),
    val_add_ae (p1ordC A i d 0 • w.1.1 (i, 0, k)) (p1ordC A i d 1 • w.1.1 (i, 1, k)),
    val_smul_ae (p1ordC A i d 0) (w.1.1 (i, 0, k)), val_smul_ae (p1ordC A i d 1) (w.1.1 (i, 1, k)),
    ae_disc_or_ext] with x h1 h2 h3 h4 h5 h6 h7 hx
  have h8 := h5.trans (congrArg₂ (· + ·) (h6.trans (congrArg (p1ordC A i d 0 • ·) h2))
    (h7.trans (congrArg (p1ordC A i d 1 • ·) h3)))
  refine h1.trans (Eq.trans ?_ (h4.trans (congrArg ((-1 : ℝ) • ·) h8)).symm)
  simp only [smul_eq_mul]
  rcases hx with ⟨-, hx | hx⟩
  · have e1 := congrArg (fun T => discCut x * crd k (p1kT (p1ordM (A.center i)) T
      (EuclideanSpace.single d 1))) (hL x hx)
    refine e1.trans ?_
    have e2 := p1ok_T_alg (A.center i) (p1kL i η x) (EuclideanSpace.single d 1)
    have e3 := e2.trans (congrArg (fun u => -p1kT (p1ordM (A.center i)) (p1kL i η x) u)
      (p1ord_vec (p1ordM (A.center i) (EuclideanSpace.single d 1))))
    refine (congrArg (fun u => discCut x * crdL k u) e3).trans ?_
    simp only [map_add, map_smul, map_neg, smul_eq_mul]
    change _ = -1 * (p1ordC A i d 0 * (discCut x * crdL k _) +
      p1ordC A i d 1 * (discCut x * crdL k _))
    simp only [p1ordC]
    ring
  · simp only [discCut_eq_zero (not_mem_closedDisc_of_extD hx), zero_mul, mul_zero, add_zero]

end Sec

end GWMemoir
