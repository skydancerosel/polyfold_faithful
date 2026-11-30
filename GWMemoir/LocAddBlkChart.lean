import GWMemoir.LocAddBlkPt

/-!
# The change of coordinates `τ` and its inverse read in a chart of `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), on `Q = S²`
at the Möbius centre `φ_l` with `ex' = φ_l^*ex`.  In the chart `ψ` of `S²` at `z`, with
`q = ψ⁻¹ x` and `T(x) = Γ_{z → q}`, the vectors `τ_q(T(x) c)` and `τ_q⁻¹(T(x) c)` are read as
`Γ_{q → z} τ_q(T(x) c)` and `Γ_{q → z} τ_q⁻¹(T(x) c)`.  In `ℝ³` (`ι` the inclusion, `F_l` the
projective map of `GWMemoir.mobF`, `N(w) = w/‖w‖`):

* `lbM z x = D(ψ ∘ N)(ι q)` reads a vector of `ι(T_q S²)` in the chart (`lbM_incD`), and is
  smooth in `x` (`contDiff_lbM`);
* `lbY z (x, c) = F_{1/l}(N(F_l(ι q) + DF_l(ι q) Dι(x) c))` is `ex'(q, T(x) c)`
  (`lbY_eq`); smooth (`contDiff_lbY`);
* `lbT z (x, c) = lbM z x (⟪ι q, Y⟫⁻¹ Y − ι q)` is the chart reading of `τ_q(T(x) c)`
  (**`lbT_eq`**), smooth where `⟪ι q, Y⟫ ≠ 0` (**`contDiffOn_lbT`**);
* `lbY2 z (x, c) = F_l(N(ι q + Dι(x) c))` is `φ_l(ex(q, T(x) c))` (`lbY2_eq`);
* `lbTI z (x, c) = lbM z x (DF_{1/l}(P)(⟪P, Y₂⟫⁻¹ Y₂ − P))`, `P = F_l(ι q)`, is the chart reading
  of `τ_q⁻¹(T(x) c)` (**`lbTI_eq`**), smooth where `⟪P, Y₂⟫ ≠ 0` (**`contDiffOn_lbTI`**).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. Reading a vector of `ℝ³` in a chart -/

section M

variable (z : S2)

/-- `w ↦ ψ(N(w))`, `ψ` the chart at `z`. -/
def lbF (w : E3) : E2 := extChartAt 𝓘(ℝ, E2) z (retr w)

lemma continuousOn_retr : ContinuousOn retr {w : E3 | w ≠ 0} := fun _ hw =>
  (ncM_contMDiffAt_retr hw).continuousAt.continuousWithinAt

/-- The open set where `lbF` is smooth. -/
def lbO : Set E3 := {w : E3 | w ≠ 0} ∩ retr ⁻¹' (extChartAt 𝓘(ℝ, E2) z).source

lemma isOpen_lbO : IsOpen (lbO z) :=
  continuousOn_retr.isOpen_inter_preimage isOpen_ne (isOpen_extChartAt_source z)

theorem contDiffOn_lbF : ContDiffOn ℝ ∞ (lbF z) (lbO z) := by
  have hr : ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, E2) ∞ retr (lbO z) := fun w hw =>
    (ncM_contMDiffAt_retr hw.1).contMDiffWithinAt
  have h := (contMDiffOn_extChartAt (I := 𝓘(ℝ, E2)) (n := ∞) (x := z)).comp hr
    fun w hw => by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hw.2
  exact contMDiffOn_iff_contDiffOn.1 h

lemma s2Inc_mem_lbO (x : E2) : s2Inc z x ∈ lbO z := by
  refine ⟨ne_zero_of_mem_unit_sphere ((extChartAt 𝓘(ℝ, E2) z).symm x), ?_⟩
  change retr (((extChartAt 𝓘(ℝ, E2) z).symm x : S2) : E3) ∈ (extChartAt 𝓘(ℝ, E2) z).source
  rw [retr_coe]; exact s2_symm_mem_source z x

/-- **The reading of `ℝ³` in the chart**, `D(ψ ∘ N)(ι q)`, `q = ψ⁻¹ x`. -/
def lbM (x : E2) : E3 →L[ℝ] E2 := fderiv ℝ (lbF z) (s2Inc z x)

theorem contDiff_lbM : ContDiff ℝ ∞ (lbM z) := by
  have h := (contDiffOn_lbF z).fderiv_of_isOpen (isOpen_lbO z) (m := ∞) (by simp)
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  exact (h.contDiffAt ((isOpen_lbO z).mem_nhds (s2Inc_mem_lbO z x))).comp x
    (contDiff_s2Inc z).contDiffAt

/-- **`lbM` reads tangent vectors**: `lbM z x (ι_q w) = Γ_{q → z} w`, `q = ψ⁻¹ x`. -/
theorem lbM_incD (x : E2) (w : E2) :
    lbM z x (incD ((extChartAt 𝓘(ℝ, E2) z).symm x) w) =
      tangentCoordChange 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) z).symm x) z
        ((extChartAt 𝓘(ℝ, E2) z).symm x) w := by
  set q := (extChartAt 𝓘(ℝ, E2) z).symm x
  have hq : q ∈ (extChartAt 𝓘(ℝ, E2) z).source := s2_symm_mem_source z x
  have hrq : retr (q : E3) = q := retr_coe q
  have hr : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr (q : E3) :=
    (contMDiffAt_retr q).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) z) (retr (q : E3)) := by
    rw [hrq]; exact s2_mdifferentiableAt_chart z q hq
  have h := mfderiv_comp (q : E3) hc hr
  have e : lbM z x = mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E2) (lbF z) (q : E3) := by
    rw [mfderiv_eq_fderiv]; rfl
  rw [e]
  change mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) z ∘ retr) (q : E3) _ = _
  rw [h]
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) z) (retr (q : E3)) (retrD q (incD q w)) = _
  rw [retrD_incD, hrq, s2_mfderiv_chart z q hq]
  rfl

end M

/-! ## 2. The Möbius map near `S²` -/

section Mob

variable {l : ℝ}

lemma contDiff_mobDen : ContDiff ℝ ∞ (mobDen l) :=
  contDiff_const.add (contDiff_const.mul (ContinuousLinearMap.contDiff _))

lemma isOpen_mobDen_ne : IsOpen {y : E3 | mobDen l y ≠ 0} :=
  isOpen_ne_fun contDiff_mobDen.continuous continuous_const

lemma contDiffOn_mobF : ContDiffOn ℝ ∞ (mobF l) {y : E3 | mobDen l y ≠ 0} := fun _ hy =>
  (contDiffAt_mobF hy).contDiffWithinAt

/-- `DF_l` is smooth near every point of `S²`. -/
lemma contDiffAt_fderiv_mobF (hl : 0 < l) (y : S2) :
    ContDiffAt ℝ ∞ (fderiv ℝ (mobF l)) (y : E3) :=
  ((contDiffOn_mobF.fderiv_of_isOpen isOpen_mobDen_ne (m := ∞) (by simp))).contDiffAt
    (isOpen_mobDen_ne.mem_nhds (mobDen_pos hl y).ne')

lemma contDiffAt_lbNrm {w : E3} (hw : w ≠ 0) : ContDiffAt ℝ ∞ lbNrm w :=
  ((contDiffAt_norm ℝ hw).inv (norm_ne_zero_iff.2 hw)).smul contDiffAt_id

end Mob

/-! ## 3. The change of coordinates and its inverse in the chart -/

section TauDef

variable (z : S2)

/-- `F_l(ι q) + DF_l(ι q) Dι(x) c`. -/
def lbW1 (l : ℝ) (xc : E2 × E2) : E3 :=
  mobF l (s2Inc z xc.1) + fderiv ℝ (mobF l) (s2Inc z xc.1) (fderiv ℝ (s2Inc z) xc.1 xc.2)

/-- `ex'(q, T(x) c)` in `ℝ³`. -/
def lbY (l : ℝ) (xc : E2 × E2) : E3 := mobF l⁻¹ (lbNrm (lbW1 z l xc))

/-- **`τ_q(T(x) c)` in the chart at `z`.** -/
def lbT (l : ℝ) (xc : E2 × E2) : E2 :=
  lbM z xc.1 ((inner ℝ (s2Inc z xc.1) (lbY z l xc))⁻¹ • lbY z l xc - s2Inc z xc.1)

/-- `φ_l(ex(q, T(x) c))` in `ℝ³`. -/
def lbY2 (l : ℝ) (xc : E2 × E2) : E3 :=
  mobF l (lbNrm (s2Inc z xc.1 + fderiv ℝ (s2Inc z) xc.1 xc.2))

/-- **`τ_q⁻¹(T(x) c)` in the chart at `z`.** -/
def lbTI (l : ℝ) (xc : E2 × E2) : E2 :=
  lbM z xc.1 (fderiv ℝ (mobF l⁻¹) (mobF l (s2Inc z xc.1))
    ((inner ℝ (mobF l (s2Inc z xc.1)) (lbY2 z l xc))⁻¹ • lbY2 z l xc - mobF l (s2Inc z xc.1)))

/-- The point `q = ψ⁻¹ x`. -/
abbrev lbq (x : E2) : S2 := (extChartAt 𝓘(ℝ, E2) z).symm x

/-- The vector `T(x) c`. -/
abbrev lbv (xc : E2 × E2) : E2 := tangentCoordChange 𝓘(ℝ, E2) z (lbq z xc.1) (lbq z xc.1) xc.2

lemma fderiv_s2Inc_apply (xc : E2 × E2) :
    fderiv ℝ (s2Inc z) xc.1 xc.2 = incD (lbq z xc.1) (lbv z xc) := by
  rw [fderiv_s2Inc]; rfl

lemma s2Inc_eq (x : E2) : s2Inc z x = (lbq z x : E3) := rfl

/-- The open set where `lbT` is smooth. -/
def lbDomT (l : ℝ) : Set (E2 × E2) := {xc | inner ℝ (s2Inc z xc.1) (lbY z l xc) ≠ 0}

/-- The open set where `lbTI` is smooth. -/
def lbDomTI (l : ℝ) : Set (E2 × E2) :=
  {xc | inner ℝ (mobF l (s2Inc z xc.1)) (lbY2 z l xc) ≠ 0}

lemma lbv_zero (x : E2) : lbv z (x, 0) = 0 := map_zero _

lemma hemi_of_inner_pos {q y : S2} (h : 0 < inner ℝ (q : E3) (y : E3)) : y ∈ ncM_hemi q := h

end TauDef

section Tau

variable {l : ℝ} (hl : 0 < l) (z : S2)
include hl

lemma lbW1_eq (xc : E2 × E2) :
    lbW1 z l xc = ((mobS hl (lbq z xc.1) : S2) : E3) +
      incD (mobS hl (lbq z xc.1)) (mobD hl (lbq z xc.1) (lbv z xc)) := by
  rw [lbW1, fderiv_s2Inc_apply, incD_mobD, s2Inc_eq]; rfl

lemma lbW1_ne_zero (xc : E2 × E2) : lbW1 z l xc ≠ 0 := by
  rw [lbW1_eq hl]; exact ncM_lift_ne_zero _ _

/-- **`lbY` is `ex'(q, T(x) c)`.** -/
theorem lbY_eq (xc : E2 × E2) :
    lbY z l xc = (((mobL hl).ex ⟨lbq z xc.1, lbv z xc⟩ : S2) : E3) := by
  rw [coe_mobL_ex, lbY, lbW1, fderiv_s2Inc_apply]; rfl

lemma lbNrm_lbW1 (xc : E2 × E2) : lbNrm (lbW1 z l xc) =
    ((ncM_ex ⟨mobS hl (lbq z xc.1), mobD hl (lbq z xc.1) (lbv z xc)⟩ : S2) : E3) := by
  rw [lbW1_eq hl, ncM_ex_coe]; rfl

theorem contDiff_lbY : ContDiff ℝ ∞ (lbY z l) := by
  refine contDiff_iff_contDiffAt.2 fun xc => ?_
  have hQ : ContDiff ℝ ∞ fun xc : E2 × E2 => s2Inc z xc.1 := (contDiff_s2Inc z).comp contDiff_fst
  have hD : ContDiff ℝ ∞ fun xc : E2 × E2 => fderiv ℝ (s2Inc z) xc.1 xc.2 :=
    (((contDiff_s2Inc z).fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply
      contDiff_snd
  have h1 : ContDiffAt ℝ ∞ (fun xc : E2 × E2 => mobF l (s2Inc z xc.1)) xc :=
    ContDiffAt.comp (g := mobF l) (f := fun xc : E2 × E2 => s2Inc z xc.1) xc
      (contDiffAt_mobF (mobDen_pos hl (lbq z xc.1)).ne') hQ.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun xc : E2 × E2 =>
      fderiv ℝ (mobF l) (s2Inc z xc.1) (fderiv ℝ (s2Inc z) xc.1 xc.2)) xc :=
    ((contDiffAt_fderiv_mobF hl (lbq z xc.1)).comp xc hQ.contDiffAt).clm_apply hD.contDiffAt
  have h3 : ContDiffAt ℝ ∞ (lbW1 z l) xc := h1.add h2
  have h4 := (contDiffAt_lbNrm (lbW1_ne_zero hl z xc)).comp xc h3
  have hd : mobDen l⁻¹ (lbNrm (lbW1 z l xc)) ≠ 0 := by
    rw [lbNrm_lbW1 hl]; exact (mobDen_pos (inv_pos.2 hl) _).ne'
  exact (contDiffAt_mobF hd).comp xc h4

/-- **`lbT` is the chart reading of `τ_q(T(x) c)`** where `ex'(q, T(x) c)` lies in the
hemisphere of `q`. -/
theorem lbT_eq (xc : E2 × E2)
    (hv : (mobL hl).ex ⟨lbq z xc.1, lbv z xc⟩ ∈ ncM_hemi (lbq z xc.1)) :
    lbT z l xc = tangentCoordChange 𝓘(ℝ, E2) (lbq z xc.1) z (lbq z xc.1)
      (lacTau (mobL hl) (lbq z xc.1) (lbv z xc)) := by
  rw [← lbM_incD, incD_lacTau hv, lbT, lbY_eq hl, s2Inc_eq]

lemma isOpen_lbDomT : IsOpen (lbDomT z l) :=
  isOpen_ne_fun ((((contDiff_s2Inc z).comp contDiff_fst).continuous).inner
    (contDiff_lbY hl z).continuous) continuous_const

theorem contDiffOn_lbT : ContDiffOn ℝ ∞ (lbT z l) (lbDomT z l) := by
  intro xc hxc
  have hQ : ContDiff ℝ ∞ fun xc : E2 × E2 => s2Inc z xc.1 := (contDiff_s2Inc z).comp contDiff_fst
  have hY := contDiff_lbY hl z (l := l)
  have hi : ContDiffAt ℝ ∞ (fun xc : E2 × E2 => (inner ℝ (s2Inc z xc.1) (lbY z l xc))⁻¹) xc :=
    (hQ.inner ℝ hY).contDiffAt.inv hxc
  exact ((((contDiff_lbM z).comp contDiff_fst).contDiffAt).clm_apply
    ((hi.smul hY.contDiffAt).sub hQ.contDiffAt)).contDiffWithinAt

/-- **`lbY2` is `φ_l(ex(q, T(x) c))`.** -/
theorem lbY2_eq (xc : E2 × E2) :
    lbY2 z l xc = (((mobAut hl).φ (ncM_ex ⟨lbq z xc.1, lbv z xc⟩) : S2) : E3) := by
  rw [coe_mob_ex, lbY2, fderiv_s2Inc_apply, s2Inc_eq]

theorem contDiff_lbY2 : ContDiff ℝ ∞ (lbY2 z l) := by
  refine contDiff_iff_contDiffAt.2 fun xc => ?_
  have hQ : ContDiff ℝ ∞ fun xc : E2 × E2 => s2Inc z xc.1 := (contDiff_s2Inc z).comp contDiff_fst
  have hD : ContDiff ℝ ∞ fun xc : E2 × E2 => fderiv ℝ (s2Inc z) xc.1 xc.2 :=
    (((contDiff_s2Inc z).fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply
      contDiff_snd
  have hne : s2Inc z xc.1 + fderiv ℝ (s2Inc z) xc.1 xc.2 ≠ 0 := by
    rw [fderiv_s2Inc_apply, s2Inc_eq]; exact ncM_lift_ne_zero _ _
  have h4 := (contDiffAt_lbNrm hne).comp xc (hQ.add hD).contDiffAt
  have hd : mobDen l (lbNrm (s2Inc z xc.1 + fderiv ℝ (s2Inc z) xc.1 xc.2)) ≠ 0 := by
    have e : lbNrm (s2Inc z xc.1 + fderiv ℝ (s2Inc z) xc.1 xc.2) =
        ((ncM_ex ⟨lbq z xc.1, lbv z xc⟩ : S2) : E3) := by
      rw [fderiv_s2Inc_apply, s2Inc_eq, ncM_ex_coe]; rfl
    rw [e]; exact (mobDen_pos hl _).ne'
  exact (contDiffAt_mobF hd).comp xc h4

/-- **`lbTI` is the chart reading of `τ_q⁻¹(T(x) c)`** where `φ_l(ex(q, T(x) c))` lies in the
hemisphere of `φ_l(q)`. -/
theorem lbTI_eq (xc : E2 × E2)
    (hw : (mobAut hl).φ (ncM_ex ⟨lbq z xc.1, lbv z xc⟩) ∈
      ncM_hemi ((mobAut hl).φ (lbq z xc.1))) :
    lbTI z l xc = tangentCoordChange 𝓘(ℝ, E2) (lbq z xc.1) z (lbq z xc.1)
      ((mobAut hl).lbTauI (lbq z xc.1) (lbv z xc)) := by
  rw [← lbM_incD, incD_lbTauI hl hw, lbTI, lbY2_eq hl, s2Inc_eq]

lemma contDiff_mobF_s2Inc : ContDiff ℝ ∞ fun xc : E2 × E2 => mobF l (s2Inc z xc.1) := by
  refine contDiff_iff_contDiffAt.2 fun xc => ?_
  exact ContDiffAt.comp (g := mobF l) (f := fun xc : E2 × E2 => s2Inc z xc.1) xc
    (contDiffAt_mobF (mobDen_pos hl (lbq z xc.1)).ne')
    ((contDiff_s2Inc z).comp contDiff_fst).contDiffAt

lemma isOpen_lbDomTI : IsOpen (lbDomTI z l) :=
  isOpen_ne_fun ((contDiff_mobF_s2Inc hl z).continuous.inner (contDiff_lbY2 hl z).continuous)
    continuous_const

theorem contDiffOn_lbTI : ContDiffOn ℝ ∞ (lbTI z l) (lbDomTI z l) := by
  intro xc hxc
  have hP := contDiff_mobF_s2Inc hl z
  have hY := contDiff_lbY2 hl z (l := l)
  have hi : ContDiffAt ℝ ∞ (fun xc : E2 × E2 =>
      (inner ℝ (mobF l (s2Inc z xc.1)) (lbY2 z l xc))⁻¹) xc :=
    (hP.inner ℝ hY).contDiffAt.inv hxc
  have hF : ContDiffAt ℝ ∞ (fun xc : E2 × E2 => fderiv ℝ (mobF l⁻¹) (mobF l (s2Inc z xc.1))) xc :=
    (contDiffAt_fderiv_mobF (inv_pos.2 hl) (mobS hl (lbq z xc.1))).comp xc hP.contDiffAt
  exact ((((contDiff_lbM z).comp contDiff_fst).contDiffAt).clm_apply
    (hF.clm_apply ((hi.smul hY.contDiffAt).sub hP.contDiffAt))).contDiffWithinAt

/-! ### At `c = 0` -/

lemma lbY_zero (x : E2) : lbY z l (x, 0) = s2Inc z x := by
  rw [lbY_eq hl, lbv_zero]
  have e : (mobL hl).ex ⟨lbq z x, (0 : E2)⟩ = lbq z x := (mobL hl).ex_zero _
  rw [e]; rfl

lemma inner_lbY_zero (x : E2) : inner ℝ (s2Inc z x) (lbY z l (x, 0)) = 1 := by
  rw [lbY_zero hl, s2Inc_eq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num

lemma lbY2_zero (x : E2) : lbY2 z l (x, 0) = mobF l (s2Inc z x) := by
  have e0 : ncM_ex ⟨lbq z x, (0 : E2)⟩ = lbq z x := ncM_ex_zero _
  rw [lbY2_eq hl, lbv_zero, e0]; rfl

lemma inner_lbY2_zero (x : E2) : inner ℝ (mobF l (s2Inc z x)) (lbY2 z l (x, 0)) = 1 := by
  rw [lbY2_zero hl, s2Inc_eq, ← mobS_coe hl, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
  norm_num

lemma zero_mem_lbDomT (x : E2) : (x, (0 : E2)) ∈ lbDomT z l := by
  change inner ℝ _ _ ≠ 0; rw [inner_lbY_zero hl]; norm_num

lemma zero_mem_lbDomTI (x : E2) : (x, (0 : E2)) ∈ lbDomTI z l := by
  change inner ℝ _ _ ≠ 0; rw [inner_lbY2_zero hl]; norm_num

theorem lbT_zero (x : E2) : lbT z l (x, 0) = 0 := by
  have hv : (mobL hl).ex ⟨lbq z (x, (0 : E2)).1, lbv z (x, 0)⟩ ∈
      ncM_hemi (lbq z (x, (0 : E2)).1) := by
    refine hemi_of_inner_pos ?_
    rw [← lbY_eq hl, ← s2Inc_eq, inner_lbY_zero hl]; norm_num
  rw [lbT_eq hl z _ hv, lbv_zero, lacTau_zero, map_zero]

theorem lbTI_zero (x : E2) : lbTI z l (x, 0) = 0 := by
  have hw : (mobAut hl).φ (ncM_ex ⟨lbq z (x, (0 : E2)).1, lbv z (x, 0)⟩) ∈
      ncM_hemi ((mobAut hl).φ (lbq z (x, (0 : E2)).1)) := by
    refine hemi_of_inner_pos ?_
    rw [← lbY2_eq hl, mobAut_φ_coe, ← s2Inc_eq, inner_lbY2_zero hl]; norm_num
  rw [lbTI_eq hl z _ hw, lbv_zero]
  have e0 : ncM_ex ⟨lbq z x, (0 : E2)⟩ = lbq z x := ncM_ex_zero _
  unfold HolAutS2.lbTauI
  rw [e0, ncM_exInv_self, map_zero, map_zero]

end Tau

end GWMemoir
