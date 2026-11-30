import GWMemoir.LocAddBlkMap

/-!
# The block maps represent `τ` and `Γ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), on
`sphere3`, `Q = S²`, at `u = id`.  Let `v` represent a continuous section `η`.

* **`lb_isRep_SB`**: if on every closed disc the coefficient `g_{i,k}(χ p, c̃_i(place p))` is
  the `k`-th chart coordinate of `T_y(η y)`, `y = discPt p`, then `lbSB g 0 v` represents
  `y ↦ T_y(η y)`;
* **`lb_isFormRep_FB`**: if on every closed disc `c_{i,k,k'} = e_k*((M − 1) e_{k'})` for a matrix
  `M` with `Γ_{y → z} Γ̂_y = M Γ_{y → z}`, then `lbFB c 0 v` maps the representative of a form
  `ξ` to that of `Γ̂ ∘ ξ`;
* `lacGam_comm_J`: `Γ(q, v)` commutes with `J(q)` where `ex'(q, v)` lies in the hemisphere of `q`;
* `lbG_tcc`: on the good set, `lbG` reads `Γ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Pointwise facts -/

section Pt

/-- **`Γ(q, v)` commutes with `J(q)`** where `ex'(q, v)` lies in the hemisphere of `q`. -/
theorem lacGam_comm_J (L : LocalAddition E2 S2) {q : S2} {v : E2}
    (hv : L.ex ⟨q, v⟩ ∈ ncM_hemi q) :
    (jStd.J q).comp (lacGam L jStd q v) = (lacGam L jStd q v).comp (jStd.J q) := by
  have he := ex_lacTau hv
  have h1 := ncM_localAddition.transport_comp_J jStd q (lacTau L q v)
  have h2 := L.transport_comp_J jStd q v
  rw [he] at h1
  by_cases hu : IsUnit (L.transport jStd q v)
  · obtain ⟨U, hU⟩ := hu
    have hR : Ring.inverse (L.transport jStd q v) = ((U⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) := by
      rw [← hU, Ring.inverse_unit]
    have hc : (jStd.J q).comp ((U⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) =
        ((U⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2).comp (jStd.J (L.ex ⟨q, v⟩)) := by
      rw [← hU] at h2
      have e : ((U⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) * (U : E2 →L[ℝ] E2) * jStd.J q *
          ((U⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) =
          ((U⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) * jStd.J (L.ex ⟨q, v⟩) * (U : E2 →L[ℝ] E2) *
            ((U⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) := by
        change ((U⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) * ((U : E2 →L[ℝ] E2) ∘L jStd.J q) *
            ((U⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) =
          ((U⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) * (jStd.J (L.ex ⟨q, v⟩) ∘L (U : E2 →L[ℝ] E2)) *
            ((U⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2)
        rw [h2]
      simp only [mul_assoc, Units.inv_mul, Units.mul_inv, mul_one, one_mul] at e
      exact e
    rw [lacGam, hR]
    change jStd.J q ∘L (((U⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) ∘L _) = _
    rw [← ContinuousLinearMap.comp_assoc, hc, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc, ← h1]
  · rw [lacGam, Ring.inverse_non_unit _ hu, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]

/-- The inverse of a map commuting with `J` commutes with `J`. -/
lemma inverse_comm {M J : E2 →L[ℝ] E2} (h : J.comp M = M.comp J) :
    J.comp (Ring.inverse M) = (Ring.inverse M).comp J := by
  by_cases hu : IsUnit M
  · obtain ⟨U, rfl⟩ := hu
    rw [Ring.inverse_unit]
    have e : ((U⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) * (J * (U : E2 →L[ℝ] E2)) *
        ((U⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) =
        ((U⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) * ((U : E2 →L[ℝ] E2) * J) *
          ((U⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) := by
      change _ * (J ∘L _) * _ = _ * (_ ∘L J) * _
      rw [h]
    simp only [← mul_assoc, Units.inv_mul, one_mul] at e
    simp only [mul_assoc, Units.mul_inv, mul_one] at e
    exact e.symm
  · rw [Ring.inverse_non_unit _ hu, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

variable {l : ℝ} (hl : 0 < l) (z : S2)

/-- On the good set `ex'(q, v)` lies in the hemisphere of `q`. -/
lemma lb_hemi {xc : E2 × E2} (h : xc ∈ lbU hl z) :
    (mobL hl).ex ⟨lbq z xc.1, lbv z xc⟩ ∈ ncM_hemi (lbq z xc.1) := by
  refine hemi_of_inner_pos ?_
  rw [← lbY_eq hl, ← s2Inc_eq]; exact h.1

/-- **On the good set `lbG` reads `Γ`.** -/
theorem lbG_tcc {xc : E2 × E2} (h : xc ∈ lbU hl z) (w : E2) :
    lbG hl z xc (tangentCoordChange 𝓘(ℝ, E2) (lbq z xc.1) z (lbq z xc.1) w) =
      tangentCoordChange 𝓘(ℝ, E2) (lbq z xc.1) z (lbq z xc.1)
        (lacGam (mobL hl) jStd (lbq z xc.1) (lbv z xc) w) := by
  have hv := lb_hemi hl z h
  obtain ⟨-, h2, ⟨-, h3b, h3c, -, -⟩, -, -⟩ := h
  have hT := lbT_eq hl z xc hv
  have hE : s2Ex z (xc.1, lbT z l xc) =
      ncM_ex ⟨lbq z xc.1, lacTau (mobL hl) (lbq z xc.1) (lbv z xc)⟩ := by
    rw [s2Ex_eq]
    change ncM_ex ⟨lbq z xc.1, tangentCoordChange 𝓘(ℝ, E2) z (lbq z xc.1) (lbq z xc.1)
      (lbT z l xc)⟩ = _
    rw [hT, s2_tcc_inv z _ (s2_symm_mem_source z xc.1)]
  have he : ncM_ex ⟨lbq z xc.1, lacTau (mobL hl) (lbq z xc.1) (lbv z xc)⟩ ∈
      (extChartAt 𝓘(ℝ, E2) z).source := by rw [← hE]; exact h2.1
  have hq : (mobAut hl).φ (lbq z xc.1) ∈ (extChartAt 𝓘(ℝ, E2) ((mobAut hl).φ z)).source := by
    rw [extChartAt_source]; exact h3b
  have he' : (mobAut hl).φ (ncM_ex ⟨lbq z xc.1, lacTau (mobL hl) (lbq z xc.1) (lbv z xc)⟩) ∈
      (extChartAt 𝓘(ℝ, E2) ((mobAut hl).φ z)).source := by
    rw [extChartAt_source, ← hE]; exact h3c
  have hG := HolAutS2.lbGam_eq xc.1 xc.2 hv he hq he'
  have e : lbG hl z xc = (mobAut hl).lbGam z xc.1 xc.2 (tangentCoordChange 𝓘(ℝ, E2)
      (lbq z xc.1) z (lbq z xc.1) (lacTau (mobL hl) (lbq z xc.1) (lbv z xc))) := by
    rw [lbG, hT]
  rw [e, hG]
  simp only [ContinuousLinearMap.comp_apply]
  rw [s2_tcc_inv z _ (s2_symm_mem_source z xc.1)]

/-- The shrunk vector is the intrinsic shrinking. -/
lemma lbv_lbS (ε : ℝ) (xc : E2 × E2) :
    lbv z (xc.1, lbS ε z xc) =
      lbBump ε (incD (lbq z xc.1) (lbv z xc)) • lbv z xc := by
  have e := fderiv_s2Inc_apply z xc
  change tangentCoordChange 𝓘(ℝ, E2) z (lbq z xc.1) (lbq z xc.1)
    (lbBump ε (fderiv ℝ (s2Inc z) xc.1 xc.2) • xc.2) = _
  rw [map_smul, e]

end Pt

/-! ## 2. The block maps represent -/

section Rep

variable {A : SectionAtlas (E := E2) sphere3 ncMU} {hA : DiscsInCharts A} {G : GlueData A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The point `(χ p, c̃_i(place p))` on the closed disc. -/
lemma lb_yPt {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (i : Fin A.nd) : ∀ᵐ x ∂cyl, x ∈ closedDisc → s2yPt hA G δ h0 hmono 0 v i x =
      Sum.elim (fun m => s2aPt m x) fun l => cU A i l η x := by
  filter_upwards [ae_all_iff.2 fun l =>
    recOp_rep sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono hr i l] with x h2 hxc
  simp only [s2yPt, h2, chiP_eq_one hxc, one_mul]
  rfl

lemma lb_s2pt_cv (i : Fin A.nd) (η : Section E2 sphere3) {x : ℝ × ℝ} (hxc : x ∈ closedDisc) :
    s2pt (Sum.elim (fun m => s2aPt m x) fun l => cU A i l η x) = x ∧
      s2cv (Sum.elim (fun m => s2aPt m x) fun l => cU A i l η x) =
        s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) x) := by
  refine ⟨s2pt_aPt hxc _, ?_⟩
  rw [s2cv_elim]
  simp only [cU_eq_s2C]
  exact ncAny_vec_crd _

/-- **The section blocks represent `y ↦ T_y(η y)`.** -/
theorem lb_isRep_SB (g : LbCoef A (Fin (Module.finrank ℝ E2))) {η : Section E2 sphere3}
    (T : sphere3.S → E2 → E2) {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hg : ∀ i, ∀ p ∈ closedDisc, ∀ k,
      g.g i k (Sum.elim (fun m => s2aPt m p) fun l => cU A i l η p) =
        crd k (s2C (A.center i) (fun y => T y (η y)) (sphere3.place (A.center i) (A.ε i) p))) :
    IsRep (fun y => T y (η y)) (lbSB hA G δ h0 hmono g 0 v) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl A).elim j⟩
  filter_upwards [coeFn_lbSB hA G δ h0 hmono g 0 v (i, k), lb_yPt hr i] with x h1 h2
  change (H.val ((lbSB hA G δ h0 hmono g 0 v).1 (i, k)) : ℝ × ℝ → ℝ) x = _
  rw [h1]
  by_cases hxc : x ∈ closedDisc
  · rw [h2 hxc, hg i x hxc k]; rfl
  · simp only [discRep, discCut_eq_zero hxc, zero_mul]

/-- **The fibre blocks map the representative of `ξ` to that of `Γ̂ ∘ ξ`.** -/
theorem lb_isFormRep_FB (c : LbCoef A (Fin (Module.finrank ℝ E2) × Fin (Module.finrank ℝ E2)))
    {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (Mf : Fin A.nd → (Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) → E2 →L[ℝ] E2)
    (hc : ∀ i k k' y, c.g i (k, k') y = crd k ((Mf i y - 1) (Module.finBasis ℝ E2 k')))
    (Γh : sphere3.S → E2 →L[ℝ] E2)
    (hΓ : ∀ i, ∀ p ∈ closedDisc, ∀ w : E2,
      tangentCoordChange 𝓘(ℝ, E2) (sphere3.discPt (A.center i) (A.ε i) p) (A.center i)
        (sphere3.discPt (A.center i) (A.ε i) p) (Γh (sphere3.discPt (A.center i) (A.ε i) p) w) =
      Mf i (Sum.elim (fun m => s2aPt m p) fun l => cU A i l η p)
        (tangentCoordChange 𝓘(ℝ, E2) (sphere3.discPt (A.center i) (A.ε i) p) (A.center i)
          (sphere3.discPt (A.center i) (A.ε i) p) w))
    {ξ' : Form E2 sphere3} {ξ : (fibreBlocks A δ h0 hmono) 0} (hξ : IsFormRep ξ' ξ) :
    IsFormRep (fun y => (Γh y).comp (ξ' y)) (lbFB hA G δ h0 hmono c 0 v ξ) := by
  refine ⟨fun i d k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl A).elim j⟩
  filter_upwards [coeFn_lbFB hA G δ h0 hmono c 0 v ξ (i, d, k), lb_yPt hr i, hξ.1 i d k,
    ae_all_iff.2 fun k' => hξ.1 i d k'] with x h1 h2 h3 h4
  change (H.val (lbPrj δ h0 hmono 0 (i, d, k) (lbFB hA G δ h0 hmono c 0 v ξ)) :
    ℝ × ℝ → ℝ) x = _
  rw [h1]
  change (H.val (fDiscBlock ξ i d k) : ℝ × ℝ → ℝ) x + ∑ k', c.g i (k, k')
    (s2yPt hA G δ h0 hmono 0 v i x) * (H.val (fDiscBlock ξ i d k') : ℝ × ℝ → ℝ) x = _
  rw [h3]
  simp only [h4]
  by_cases hxc : x ∈ closedDisc
  · rw [h2 hxc]
    simp only [formDiscRep, hc]
    set y := sphere3.discPt (A.center i) (A.ε i) x
    set M := Mf i (Sum.elim (fun m => s2aPt m x) fun l => cU A i l η x)
    set F := formAt ncMU (A.center i) ξ' y (EuclideanSpace.single d 1)
    have hF : formAt ncMU (A.center i) (fun y => (Γh y).comp (ξ' y)) y
        (EuclideanSpace.single d 1) = M F := hΓ i x hxc _
    have e1 : (M - 1) F = ∑ k', crd k' F • (M - 1) (Module.finBasis ℝ E2 k') := by
      conv_lhs => rw [← crd_basis_sum F]
      rw [map_sum]; simp only [map_smul]
    have e : M F = F + (M - 1) F := by
      simp only [sub_apply, one_apply_eq_self]; abel
    rw [hF, e, e1, map_add, map_sum, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [map_smul, smul_eq_mul]; ring
  · simp only [formDiscRep, discCut_eq_zero hxc, zero_mul, mul_zero, Finset.sum_const_zero,
      add_zero]

end Rep

end GWMemoir
