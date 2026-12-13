import GWMemoir.NTForm
import GWMemoir.P1NCKKer

/-!
# The kernel of the linearized operator along the centre of a tree chart: holomorphy

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118)
and Theorem 1.12 (p. 9), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, at the centre `c` of a nodal
chart `C : NTChart T c` on a tree of round spheres; the generalization of
`GWMemoir.P1NCKKer` §§1–3 from `twoSpheres` to trees, for every normalized centre.

A section `η` along `c.fold` is *holomorphic at `y`* (`NTHolAt c η y`) if its reading in the
charts at `y` and `c(y)` is differentiable at `y` and its twisted derivative `L + J L j`
(`ntTwAt`) vanishes there.  The condition does not depend on the charts (`ntHolAt_iff`).

* On the disc cores the rows of `ntD C` are continuous, so they vanish at every point when they
  vanish almost everywhere (`nt_disc_twist_zero`), and the twisted derivative of the reading in
  the disc chart vanishes.
* On the neck cores the rows of `ntD C` are the neck rows of `½ (dζ + J₀ dζ j)`,
  `ζ = χ Γ⁻¹ η` (`ntOp_neck_rep`); by `p1nck_neck_holo` the section `ζ` is holomorphic there, and
  `χ = 1` near the necks, so `η` is holomorphic there (`nt_holAt_of_down`).

## Main results

* `NTHolAt`, **`ntHolAt_iff`**: holomorphy at a point in any pair of charts;
* `ntKEta C x`: the section of a point `x` of `E_c`, `ntKEta_spec`, `ntKEta_eq`;
* **`nt_holAt_of_ker`**: for `ntD C 0 x = 0`, `ntKEta C x` is holomorphic at every point which
  is not a nodal point;
* **`nt_ker_of_holAt`**: if `ntKEta C x` is holomorphic at every point, then `ntD C 0 x = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Holomorphy at a point -/

section HolAt

variable {m : ℕ} {T : SphTree m} (c : NTCentre T)

/-- **A section along `c.fold` holomorphic at `y`**: its reading in the charts at `y` and `c(y)`
is differentiable at `y` and its twisted derivative `L + J L j` vanishes there. -/
def NTHolAt (η : Section E2 T.X) (y : T.X.S) : Prop :=
  DifferentiableAt ℝ (ntRd c.fold (c.fold y) y η) (extChartAt 𝓘(ℝ, E2) y y) ∧
    ntTwAt c.fold (c.fold y) y η y = 0

/-- **Holomorphy at a point in any pair of charts.** -/
theorem ntHolAt_iff (η : Section E2 T.X) {q : S2} {z y : T.X.S}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hq : c.fold y ∈ (extChartAt 𝓘(ℝ, E2) q).source) :
    NTHolAt c η y ↔ DifferentiableAt ℝ (ntRd c.fold q z η) (extChartAt 𝓘(ℝ, E2) z y) ∧
      ntTwAt c.fold q z η y = 0 := by
  have hyy : y ∈ (extChartAt 𝓘(ℝ, E2) y).source := mem_extChartAt_source y
  have hqq : c.fold y ∈ (extChartAt 𝓘(ℝ, E2) (c.fold y)).source := mem_extChartAt_source _
  have hT := T.chartsOnto
  have hu := c.contMDiff_fold
  rw [ntTwAt_change hT hu η c.fold_holo hy hqq hq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨nt_rd_diff hT hu η hy hyy hqq hq h1, ?_⟩
    rw [h2]
    simp
  · rintro ⟨h1, h2⟩
    refine ⟨nt_rd_diff hT hu η hyy hy hq hqq h1, ?_⟩
    ext1 w
    have h3 := congrArg (fun L : E2 →L[ℝ] E2 => tangentCoordChange 𝓘(ℝ, E2) q (c.fold y)
      (c.fold y) (L (tangentCoordChange 𝓘(ℝ, E2) y z y w))) h2
    simp only [ContinuousLinearMap.comp_apply, zero_apply, map_zero] at h3
    rw [nt_tcc_inv hT hy, s2_tcc_inv q (c.fold y) hq] at h3
    exact h3

end HolAt

/-! ## 2. The disc rows -/

section Disc

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)
  {η : Section E2 T.X} {v : (blocks C.A C.δ C.h0 C.hmono) 0}

/-- The coordinates of a section of class `(3, δ₀)` are differentiable on `r² < 1/8`. -/
lemma nt_differentiableAt_cU (hc : IsContSection c.fold η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v)
    (i : Fin C.A.nd) (k : Fin (Module.finrank ℝ E2)) {p : ℝ × ℝ} (hp : p ∈ discD) :
    DifferentiableAt ℝ (cU C.ntAtlas i k η) p :=
  ((exists_discC1U T.chartsOnto c.contMDiff_fold (nt_discsInCharts C) C.δ C.h0 C.hmono hc hr
    i k).some.cU_deriv hp).1

/-- The partial derivatives of the coordinates are continuous on `r² < 1/8`. -/
lemma nt_continuousOn_dcU (hc : IsContSection c.fold η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v)
    (i : Fin C.A.nd) (k : Fin (Module.finrank ℝ E2)) (d : Fin 2) :
    ContinuousOn (fun p => fderiv ℝ (cU C.ntAtlas i k η) p (dir2 d)) discD := by
  set D := (exists_discC1U T.chartsOnto c.contMDiff_fold (nt_discsInCharts C) C.δ C.h0 C.hmono
    hc hr i k).some
  have h1 : ContinuousOn (fun p => (D.gd d p - dCut d p * cU C.ntAtlas i k η p) /
      discCut p) discD := by
    refine ContinuousOn.div ?_ continuous_discCut.continuousOn fun p hp => (discCut_pos hp).ne'
    refine (D.cont_gd d).continuousOn.sub ((contDiff_dCut d).continuous.continuousOn.mul ?_)
    exact fun p hp => (continuousAt_cU T.chartsOnto c.contMDiff_fold (nt_discsInCharts C) hc
      i k (discD_sub_KP hp)).continuousWithinAt
  refine h1.congr fun p hp => ?_
  have h := (D.cU_deriv hp).2 d
  have hne := (discCut_pos hp).ne'
  change fderiv ℝ (cU C.ntAtlas i k η) p (dir2 d) =
    (D.gd d p - dCut d p * cU C.ntAtlas i k η p) / discCut p
  rw [h]
  field_simp
  ring

/-- **The disc rows vanish pointwise**: if the expressions of the disc rows of `ntOp_disc_rep`
vanish almost everywhere, the twisted derivative of the reading of `η` in the disc chart
vanishes at every point of `r² < 1/8`. -/
theorem nt_disc_twist_zero (hc : IsContSection c.fold η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v)
    (i : Fin C.A.nd)
    (h : ∀ (d : Fin 2) (k : Fin (Module.finrank ℝ E2)), ∀ᵐ p ∂cyl,
      (1 / 2 : ℝ) * (discCut p * ((C.A.ε i)⁻¹ * fderiv ℝ (cU C.ntAtlas i k η) p (dir2 d)) +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), ntPCoef C (i, d, k) t p *
          (discCut p * ((C.A.ε i)⁻¹ * fderiv ℝ (cU C.ntAtlas i t.2 η) p (dir2 t.1)))) = 0)
    {p : ℝ × ℝ} (hp : p ∈ discD) :
    ntTwAt c.fold (c.fold (C.A.center i)) (C.A.center i) η
      (T.X.discPt (C.A.center i) (C.A.ε i) p) = 0 := by
  refine p1k_eq_zero_of_crd fun k d => ?_
  set f : ℝ × ℝ → ℝ := fun p => (1 / 2 : ℝ) * (discCut p * ((C.A.ε i)⁻¹ *
      fderiv ℝ (cU C.ntAtlas i k η) p (dir2 d)) +
    ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), ntPCoef C (i, d, k) t p *
      (discCut p * ((C.A.ε i)⁻¹ * fderiv ℝ (cU C.ntAtlas i t.2 η) p (dir2 t.1)))) with hf
  have hcont : ContinuousOn f discD := by
    refine continuousOn_const.mul ((continuous_discCut.continuousOn.mul (continuousOn_const.mul
      (nt_continuousOn_dcU C hc hr i k d))).add (continuousOn_finsetSum _ fun t _ => ?_))
    exact (contDiff_ntPCoef C (i, d, k) t).continuous.continuousOn.mul
      (continuous_discCut.continuousOn.mul (continuousOn_const.mul
        (nt_continuousOn_dcU C hc hr i t.2 t.1)))
  have hae := h d k
  rw [cyl_eq_vol_restrict, ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)] at hae
  have h0' : f =ᵐ[(volume : Measure (ℝ × ℝ)).restrict discD] fun _ => 0 := by
    rw [EventuallyEq, ae_restrict_iff' isOpen_discD.measurableSet]
    filter_upwards [hae] with x hx hxD
    exact hx ((discD_sub.trans openStrip_sub) hxD)
  have hz : f p = 0 :=
    Measure.eqOn_open_of_ae_eq h0' isOpen_discD hcont continuousOn_const hp
  have hrow := nt_row_eq C i d k η (discD_sub_closedDisc hp)
    (fun k => nt_differentiableAt_cU C hc hr i k hp)
  rw [← hrow]
  have hne := (discCut_pos hp).ne'
  have e : f p = (1 / 2 : ℝ) * discCut p * ((C.A.ε i)⁻¹ *
      fderiv ℝ (cU C.ntAtlas i k η) p (dir2 d) +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), ntPCoef C (i, d, k) t p *
          ((C.A.ε i)⁻¹ * fderiv ℝ (cU C.ntAtlas i t.2 η) p (dir2 t.1))) := by
    have hs : ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), ntPCoef C (i, d, k) t p *
        (discCut p * ((C.A.ε i)⁻¹ * fderiv ℝ (cU C.ntAtlas i t.2 η) p (dir2 t.1))) =
        discCut p * ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), ntPCoef C (i, d, k) t p *
          ((C.A.ε i)⁻¹ * fderiv ℝ (cU C.ntAtlas i t.2 η) p (dir2 t.1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    simp only [hf]
    rw [hs]
    ring
  rw [e] at hz
  exact (mul_eq_zero.1 hz).resolve_left (mul_ne_zero (by norm_num) hne)

end Disc

/-! ## 3. The necks -/

section Neck

variable {m : ℕ} {T : SphTree m} (c : NTCentre T)

/-- **Holomorphy from the reading at `e₂`**: if `χ = 1` near `y`, `c(y)` lies in the chart at
`e₂` and `ζ = χ Γ⁻¹ η` is differentiable at `y` with `dζ ∘ j = J₀ ∘ dζ`, then `η` is holomorphic
at `y`. -/
theorem nt_holAt_of_down {η : Section E2 T.X} {χ : T.X.S → ℝ} {y : T.X.S}
    (hχ : ∀ᶠ y' in 𝓝 y, χ y' = 1)
    (h2 : c.fold y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source)
    (hmd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ntDown c χ η) y)
    (hcr : ∀ w, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ntDown c χ η) y (T.X.j.J y w) =
      p1ncJ0 (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ntDown c χ η) y w)) :
    NTHolAt c η y := by
  set ζ := ntDown c χ η with hζ
  set g := ntRd c.fold (pt 2) y η with hg
  set ψ := extChartAt 𝓘(ℝ, E2) y with hψ
  have hyy : y ∈ ψ.source := mem_extChartAt_source y
  have hev : ζ =ᶠ[𝓝 y] g ∘ ψ := by
    filter_upwards [hχ, (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) y).mem_nhds hyy]
      with y' h1 h2'
    change χ y' • tangentCoordChange 𝓘(ℝ, E2) (c.fold y') (pt 2 : S2) (c.fold y') (η y') = _
    rw [h1, one_smul]
    simp only [Function.comp_apply, hg, ntRd, hψ, (extChartAt 𝓘(ℝ, E2) y).left_inv h2']
  have hsymm : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ.symm (ψ y) :=
    ((contMDiff_extChartAt_symm T.chartsOnto y) (ψ y)).mdifferentiableAt (by simp)
  have hsx : ψ.symm (ψ y) = y := ψ.left_inv hyy
  have hev' : g =ᶠ[𝓝 (ψ y)] ζ ∘ ψ.symm := by
    have h1 : ∀ᶠ x' in 𝓝 (ψ y), ζ (ψ.symm x') = (g ∘ ψ) (ψ.symm x') :=
      hsymm.continuousAt.tendsto.eventually (by rw [hsx]; exact hev)
    filter_upwards [h1] with x' hx'
    rw [Function.comp_apply, hx', Function.comp_apply,
      ψ.right_inv (mem_target T.chartsOnto y x')]
  have hgd : DifferentiableAt ℝ g (ψ y) := by
    have hf' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ζ (ψ.symm (ψ y)) := by rw [hsx]; exact hmd
    exact mdifferentiableAt_iff_differentiableAt.1
      ((hf'.comp (ψ y) hsymm).congr_of_eventuallyEq hev')
  have hd : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ζ y = fderiv ℝ g (ψ y) := by
    rw [nt_mfderiv_chart T.chartsOnto hyy hev]
    ext1 w
    change fderiv ℝ g (ψ y) (tangentCoordChange 𝓘(ℝ, E2) y y y w) = _
    rw [tangentCoordChange_self hyy]
  refine (ntHolAt_iff c η hyy h2).2 ⟨hgd, ?_⟩
  ext1 w
  change fderiv ℝ g (ψ y) w + p1ncJ0 (fderiv ℝ g (ψ y) (jMat y y w)) = 0
  have h3 : fderiv ℝ g (ψ y) (T.X.j.J y w) = p1ncJ0 (fderiv ℝ g (ψ y) w) := by
    have h4 := hcr w
    rwa [hd] at h4
  rw [nt_jMat_self, h3, p1ncJ0_sq, add_neg_cancel]

end Neck

/-! ## 4. The kernel and holomorphy -/

section Ker

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

local notation "χ₄" => ntSumCut T (21 / 25) (43 / 50)

/-- **The section of a point of `E_c`**: a continuous section along `c.fold` with matching
values, represented by `x`, vanishing at the stabilization points. -/
def ntKEta (x : (ntEuSc C) 0) : Section E2 T.X :=
  ((mem_ntEu_iff C).1 (x.2 : x.1 ∈ ntEu C)).choose

lemma ntKEta_spec (x : (ntEuSc C) 0) :
    IsContSection c.fold (ntKEta C x) ∧ IsMatchingSection T.X (ntKEta C x) ∧
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (ntKEta C x) x.1 ∧
      ∀ l, ntKEta C x (C.σ l) = 0 :=
  ((mem_ntEu_iff C).1 (x.2 : x.1 ∈ ntEu C)).choose_spec

/-- The section of `x` is the continuous section represented by `x`. -/
lemma ntKEta_eq {x : (ntEuSc C) 0} {η : Section E2 T.X} (hc : IsContSection c.fold η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1) :
    ntKEta C x = η :=
  p1n_rep_unique C.δ C.h0 C.hmono c.contMDiff_fold.continuous C.ntAtlas
    (ntKEta_spec C x).1 (ntKEta_spec C x).2.2.1 hc hr

/-- **The kernel elements are holomorphic off the nodal points**: for `ntD C 0 x = 0` the section
`ntKEta C x` is holomorphic at every point which is not a nodal point. -/
theorem nt_holAt_of_ker {x : (ntEuSc C) 0} (hx : ntD C 0 x = 0) {y : T.X.S}
    (hy : ∀ j, y ≠ C.A.node j) : NTHolAt c (ntKEta C x) y := by
  obtain ⟨hc, -, hr, -⟩ := ntKEta_spec C x
  set η := ntKEta C x with hη
  set N := ntLD C
  have hop : ntOp C N 0 x.1 = 0 := by
    rw [← ntDN_coe C N 0 x]
    exact congrArg Subtype.val hx
  rcases C.A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, hj | ⟨p, hp, rfl⟩⟩
  · -- a disc core
    have hpD : p ∈ discD := mem_discD_of_core hp
    have hd : ∀ k, DifferentiableAt ℝ (cU C.ntAtlas i k η) p := fun k =>
      nt_differentiableAt_cU C hc hr i k hpD
    have hrows : ∀ (d : Fin 2) (k : Fin (Module.finrank ℝ E2)), ∀ᵐ p ∂cyl,
        (1 / 2 : ℝ) * (discCut p * ((C.A.ε i)⁻¹ * fderiv ℝ (cU C.ntAtlas i k η) p (dir2 d)) +
          ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), ntPCoef C (i, d, k) t p *
            (discCut p * ((C.A.ε i)⁻¹ * fderiv ℝ (cU C.ntAtlas i t.2 η) p (dir2 t.1)))) = 0 := by
      intro d k
      have h1 := ntOp_disc_rep C N hc hr i d k
      have e : (ntOp C N 0 x.1).1 (i, d, k) = 0 := by rw [hop]; rfl
      rw [e] at h1
      filter_upwards [h1.symm.trans val_zero_ae] with p hp
      exact hp
    have hsrc := discPt_mem_source T.chartsOnto (C.A.center i) (C.A.ε i) p
    have hq := C.hdisc i p (by linarith)
    refine (ntHolAt_iff c η hsrc hq).2 ⟨?_, nt_disc_twist_zero C hc hr i hrows hpD⟩
    rw [nt_chart_discPt C i p]
    exact (nt_rd_hasFDerivAt C i η hd).1
  · exact absurd hj (hy j)
  · -- a neck core
    have hp' : C.A.s0 j < p.1 := by linarith
    have hrw : IsRep (A := C.A) (ntDown c χ₄ η) (ntThDown C (ntSum4_for C) 0 x.1) :=
      ntDown_isRep C (ntSum4_for C) hr
    have hcw : IsContSection (fun _ : T.X.S => (pt 2 : S2)) (ntDown c χ₄ η) :=
      nt_isCont_const (ntDown_cont (ntSum4_for C).supp (ntSum4_for C).smooth.continuous hc)
    have hneck : ∀ k, formNeckRep C.A j k (projF p1ncJ0 (dForm (ntDown c χ₄ η))) =ᵐ[cyl] 0 := by
      intro k
      have h1 := ntOp_neck_rep C N hc hr j k
      have e : (ntOp C N 0 x.1).2 (j, k) = 0 := by rw [hop]; rfl
      rw [e] at h1
      exact h1.symm.trans val_zero_ae
    obtain ⟨hmd, hcr⟩ := p1nck_neck_holo (T.neckSmooth_of_isStdNeck C.hA) hcw hrw p1ncJ0
      p1ncJ0_sq j hneck hp'
    exact nt_holAt_of_down c (nt_chi4_eventually_one C j hp'.le) (C.fold_polar j p hp'.le)
      hmd hcr

/-- **Sections holomorphic at every point are in the kernel.** -/
theorem nt_ker_of_holAt {x : (ntEuSc C) 0} (h : ∀ y, NTHolAt c (ntKEta C x) y) :
    ntD C 0 x = 0 := by
  obtain ⟨hc, -, hr, -⟩ := ntKEta_spec C x
  have h1 := ntDN_rep C (ntLD C) x hc hr
  have hz : ntForm c (ntKEta C x) = 0 := funext fun y => by
    change (1 / 2 : ℝ) • ntTwAt c.fold (c.fold y) y (ntKEta C x) y = 0
    rw [(h y).2, smul_zero]
  rw [hz] at h1
  exact Subtype.ext (h1.unique isFormRep_zero)

end Ker

end GWMemoir
