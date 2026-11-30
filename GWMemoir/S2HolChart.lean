import GWMemoir.LocAddBlkChange

/-!
# The change of coordinates at any holomorphic automorphism, read in a chart of `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), on
`Q = S²` with the radial local addition `ex`.  For a holomorphic automorphism `φ` of `S²`
(`GWMemoir.HolAutS2`, inverse `ψ`) and `ex' = φ^*ex`, the change of coordinates `τ`, its inverse
and the multiplier are read in the charts as in `GWMemoir.LocAddBlkChart`, with the projective
map of the Möbius case replaced by the extensions `F = ι ∘ φ ∘ N`, `F' = ι ∘ ψ ∘ N` of `φ`, `ψ`
to `ℝ³ ∖ 0` (`N(w) = w/‖w‖`), which are `C^∞` there (`contDiffOn_ambF`) and satisfy
`DF(ι y) ι_y = ι_{φ y} dφ_y` (`incD_ambF`).

The declarations are in the namespace `GWMemoir.S2Hol`, with the names of the Möbius case.

* `ambF`, `ambG`, `ambF_coe`, `incD_ambF`, `incD_ambG`;
* `coe_mobL_ex`, `coe_mob_ex`, `incD_lbTauI` (the formulas in `ℝ³`);
* `lbW1`, `lbY`, `lbT`, `lbY2`, `lbTI`; **`lbT_eq`**, **`lbTI_eq`**, **`contDiffOn_lbT`**,
  **`contDiffOn_lbTI`** and the values at `c = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

namespace S2Hol

/-! ## 1. The automorphism and its extension to `ℝ³ ∖ 0` -/

section Amb

variable (Φ : HolAutS2)

/-- The automorphism itself (the name of the Möbius case). -/
abbrev mobAut : HolAutS2 := Φ

/-- `ex' = φ^*ex`. -/
abbrev mobL : LocalAddition E2 S2 := Φ.pull ncM_localAddition

/-- `φ`. -/
abbrev mobS : S2 → S2 := Φ.φ

/-- `dφ`. -/
abbrev mobD (y : S2) : E2 →L[ℝ] E2 := Φ.d y

/-- `F = ι ∘ φ ∘ N` on `ℝ³`. -/
def ambF (w : E3) : E3 := ((Φ.φ (retr w) : S2) : E3)

/-- `F' = ι ∘ ψ ∘ N` on `ℝ³`. -/
def ambG (w : E3) : E3 := ((Φ.ψ (retr w) : S2) : E3)

lemma ambF_coe (y : S2) : ambF Φ (y : E3) = ((Φ.φ y : S2) : E3) := by
  rw [ambF, retr_coe]

lemma ambG_coe (y : S2) : ambG Φ (y : E3) = ((Φ.ψ y : S2) : E3) := by
  rw [ambG, retr_coe]

lemma mobAut_φ_coe (y : S2) : (((mobAut Φ).φ y : S2) : E3) = ambF Φ (y : E3) :=
  (ambF_coe Φ y).symm

lemma contDiffOn_ambF : ContDiffOn ℝ ∞ (ambF Φ) {w : E3 | w ≠ 0} := by
  have h : ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (ambF Φ) {w : E3 | w ≠ 0} := fun w hw =>
    (((contMDiff_coe_sphere (n := 2) (m := ∞)) _).comp w
      ((Φ.smooth_φ _).comp w (ncM_contMDiffAt_retr hw))).contMDiffWithinAt
  exact contMDiffOn_iff_contDiffOn.1 h

lemma contDiffOn_ambG : ContDiffOn ℝ ∞ (ambG Φ) {w : E3 | w ≠ 0} := by
  have h : ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (ambG Φ) {w : E3 | w ≠ 0} := fun w hw =>
    (((contMDiff_coe_sphere (n := 2) (m := ∞)) _).comp w
      ((Φ.smooth_ψ _).comp w (ncM_contMDiffAt_retr hw))).contMDiffWithinAt
  exact contMDiffOn_iff_contDiffOn.1 h

lemma contDiffAt_ambF {w : E3} (hw : w ≠ 0) : ContDiffAt ℝ ∞ (ambF Φ) w :=
  (contDiffOn_ambF Φ).contDiffAt (isOpen_ne.mem_nhds hw)

lemma contDiffAt_ambG {w : E3} (hw : w ≠ 0) : ContDiffAt ℝ ∞ (ambG Φ) w :=
  (contDiffOn_ambG Φ).contDiffAt (isOpen_ne.mem_nhds hw)

lemma contDiffAt_fderiv_ambF {w : E3} (hw : w ≠ 0) : ContDiffAt ℝ ∞ (fderiv ℝ (ambF Φ)) w :=
  ((contDiffOn_ambF Φ).fderiv_of_isOpen isOpen_ne (m := ∞) (by simp)).contDiffAt
    (isOpen_ne.mem_nhds hw)

lemma contDiffAt_fderiv_ambG {w : E3} (hw : w ≠ 0) : ContDiffAt ℝ ∞ (fderiv ℝ (ambG Φ)) w :=
  ((contDiffOn_ambG Φ).fderiv_of_isOpen isOpen_ne (m := ∞) (by simp)).contDiffAt
    (isOpen_ne.mem_nhds hw)

/-- The derivative of `ι ∘ f ∘ N` on tangent vectors, for a smooth `f : S² → S²`. -/
lemma incD_amb (f : S2 → S2) (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f) (y : S2) (v : E2) :
    fderiv ℝ (fun w : E3 => ((f (retr w) : S2) : E3)) (y : E3) (incD y v) =
      incD (f y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y v) := by
  have hr : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr (y : E3) :=
    (contMDiffAt_retr y).mdifferentiableAt (by simp)
  have hφ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f (retr (y : E3)) :=
    (hf _).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (f (retr (y : E3))) :=
    ((contMDiff_coe_sphere (n := 2) (m := ∞)) _).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp (y : E3) hφ hr
  have h2 := mfderiv_comp (y : E3) hc (hφ.comp (y : E3) hr)
  rw [← mfderiv_eq_fderiv]
  change mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (Subtype.val ∘ (f ∘ retr)) (y : E3) (incD y v) = _
  rw [h2, h1]
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) Subtype.val (f (retr (y : E3)))
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f (retr (y : E3)) (retrD y (incD y v))) = _
  rw [retrD_incD]
  have key : ∀ p : S2, p = y → mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) Subtype.val (f p)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f p v) = incD (f y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y v) := by
    rintro p rfl; rfl
  exact key _ (retr_coe y)

/-- **`DF(ι y) ι_y v = ι_{φ y} dφ_y v`.** -/
lemma incD_ambF (y : S2) (v : E2) :
    fderiv ℝ (ambF Φ) (y : E3) (incD y v) = incD (Φ.φ y) (Φ.d y v) :=
  incD_amb Φ.φ Φ.smooth_φ y v

/-- `DF'(ι φ y) ι_{φ y} u = ι_y dφ_y⁻¹ u`. -/
lemma incD_ambG (y : S2) (u : E2) :
    fderiv ℝ (ambG Φ) ((Φ.φ y : S2) : E3) (incD (Φ.φ y) u) = incD y (Φ.dinv y u) := by
  have h := incD_amb Φ.ψ Φ.smooth_ψ (Φ.φ y) u
  have key : ∀ p : S2, p = y → incD p (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.ψ (Φ.φ y) u) =
      incD y (Φ.dinv y u) := by
    rintro p rfl; rfl
  exact h.trans (key _ (Φ.left y))

/-! ## 2. The formulas in `ℝ³` -/

/-- **`ex'(q, v)` in `ℝ³`**: `F'(N(F(q) + DF(q) ι v))`. -/
theorem coe_mobL_ex (q : S2) (v : E2) :
    (((mobL Φ).ex ⟨q, v⟩ : S2) : E3) =
      ambG Φ (lbNrm (ambF Φ q + fderiv ℝ (ambF Φ) q (incD q v))) := by
  change ((Φ.ψ (ncM_ex ⟨Φ.φ q, Φ.d q v⟩) : S2) : E3) = _
  rw [← ambG_coe, ncM_ex_coe, ambF_coe, incD_ambF]
  rfl

/-- **`φ(ex(q, w))` in `ℝ³`**: `F(N(q + ι w))`. -/
theorem coe_mob_ex (q : S2) (w : E2) :
    (((mobAut Φ).φ (ncM_ex ⟨q, w⟩) : S2) : E3) = ambF Φ (lbNrm ((q : E3) + incD q w)) := by
  change ((Φ.φ (ncM_ex ⟨q, w⟩) : S2) : E3) = _
  rw [← ambF_coe, ncM_ex_coe]
  rfl

/-- **`ι τ_q⁻¹(w)` in `ℝ³`**: with `P = F(q)` and `Y = φ(ex(q, w))` in the hemisphere of `P`,
`ι τ_q⁻¹(w) = DF'(P)(⟪P, Y⟫⁻¹ Y − P)`. -/
theorem incD_lbTauI {q : S2} {w : E2}
    (hw : (mobAut Φ).φ (ncM_ex ⟨q, w⟩) ∈ ncM_hemi ((mobAut Φ).φ q)) :
    incD q ((mobAut Φ).lbTauI q w) =
      fderiv ℝ (ambG Φ) (ambF Φ q)
        ((inner ℝ (ambF Φ q) (((mobAut Φ).φ (ncM_ex ⟨q, w⟩) : S2) : E3))⁻¹ •
          (((mobAut Φ).φ (ncM_ex ⟨q, w⟩) : S2) : E3) - ambF Φ q) := by
  rw [ambF_coe]
  unfold HolAutS2.lbTauI
  rw [← incD_ambG, incD_exInv _ _ hw]

end Amb

/-! ## 3. The change of coordinates and its inverse in the chart -/

section TauDef

variable (z : S2)

/-- `F(ι q) + DF(ι q) Dι(x) c`. -/
def lbW1 (Φ : HolAutS2) (xc : E2 × E2) : E3 :=
  ambF Φ (s2Inc z xc.1) + fderiv ℝ (ambF Φ) (s2Inc z xc.1) (fderiv ℝ (s2Inc z) xc.1 xc.2)

/-- `ex'(q, T(x) c)` in `ℝ³`. -/
def lbY (Φ : HolAutS2) (xc : E2 × E2) : E3 := ambG Φ (lbNrm (lbW1 z Φ xc))

/-- **`τ_q(T(x) c)` in the chart at `z`.** -/
def lbT (Φ : HolAutS2) (xc : E2 × E2) : E2 :=
  lbM z xc.1 ((inner ℝ (s2Inc z xc.1) (lbY z Φ xc))⁻¹ • lbY z Φ xc - s2Inc z xc.1)

/-- `φ(ex(q, T(x) c))` in `ℝ³`. -/
def lbY2 (Φ : HolAutS2) (xc : E2 × E2) : E3 :=
  ambF Φ (lbNrm (s2Inc z xc.1 + fderiv ℝ (s2Inc z) xc.1 xc.2))

/-- **`τ_q⁻¹(T(x) c)` in the chart at `z`.** -/
def lbTI (Φ : HolAutS2) (xc : E2 × E2) : E2 :=
  lbM z xc.1 (fderiv ℝ (ambG Φ) (ambF Φ (s2Inc z xc.1))
    ((inner ℝ (ambF Φ (s2Inc z xc.1)) (lbY2 z Φ xc))⁻¹ • lbY2 z Φ xc - ambF Φ (s2Inc z xc.1)))

/-- The open set where `lbT` is smooth. -/
def lbDomT (Φ : HolAutS2) : Set (E2 × E2) := {xc | inner ℝ (s2Inc z xc.1) (lbY z Φ xc) ≠ 0}

/-- The open set where `lbTI` is smooth. -/
def lbDomTI (Φ : HolAutS2) : Set (E2 × E2) :=
  {xc | inner ℝ (ambF Φ (s2Inc z xc.1)) (lbY2 z Φ xc) ≠ 0}

end TauDef

section Tau

variable (Φ : HolAutS2) (z : S2)

lemma ambF_s2Inc_ne_zero (x : E2) : ambF Φ (s2Inc z x) ≠ 0 := by
  rw [s2Inc_eq, ambF_coe]; exact ne_zero_of_mem_unit_sphere _

lemma lbW1_eq (xc : E2 × E2) :
    lbW1 z Φ xc = ((Φ.φ (lbq z xc.1) : S2) : E3) +
      incD (Φ.φ (lbq z xc.1)) (Φ.d (lbq z xc.1) (lbv z xc)) := by
  rw [lbW1, fderiv_s2Inc_apply, s2Inc_eq, ambF_coe, incD_ambF]

lemma lbW1_ne_zero (xc : E2 × E2) : lbW1 z Φ xc ≠ 0 := by
  rw [lbW1_eq]; exact ncM_lift_ne_zero _ _

/-- **`lbY` is `ex'(q, T(x) c)`.** -/
theorem lbY_eq (xc : E2 × E2) :
    lbY z Φ xc = (((mobL Φ).ex ⟨lbq z xc.1, lbv z xc⟩ : S2) : E3) := by
  rw [coe_mobL_ex, lbY, lbW1, fderiv_s2Inc_apply]; rfl

lemma lbNrm_lbW1 (xc : E2 × E2) : lbNrm (lbW1 z Φ xc) =
    ((ncM_ex ⟨Φ.φ (lbq z xc.1), Φ.d (lbq z xc.1) (lbv z xc)⟩ : S2) : E3) := by
  rw [lbW1_eq, ncM_ex_coe]; rfl

theorem contDiff_lbY : ContDiff ℝ ∞ (lbY z Φ) := by
  refine contDiff_iff_contDiffAt.2 fun xc => ?_
  have hQ : ContDiff ℝ ∞ fun xc : E2 × E2 => s2Inc z xc.1 := (contDiff_s2Inc z).comp contDiff_fst
  have hD : ContDiff ℝ ∞ fun xc : E2 × E2 => fderiv ℝ (s2Inc z) xc.1 xc.2 :=
    (((contDiff_s2Inc z).fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply
      contDiff_snd
  have hne : s2Inc z xc.1 ≠ 0 := ne_zero_of_mem_unit_sphere _
  have h1 : ContDiffAt ℝ ∞ (fun xc : E2 × E2 => ambF Φ (s2Inc z xc.1)) xc :=
    ContDiffAt.comp (g := ambF Φ) (f := fun xc : E2 × E2 => s2Inc z xc.1) xc
      (contDiffAt_ambF Φ hne) hQ.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun xc : E2 × E2 =>
      fderiv ℝ (ambF Φ) (s2Inc z xc.1) (fderiv ℝ (s2Inc z) xc.1 xc.2)) xc :=
    ((contDiffAt_fderiv_ambF Φ hne).comp xc hQ.contDiffAt).clm_apply hD.contDiffAt
  have h3 : ContDiffAt ℝ ∞ (lbW1 z Φ) xc := h1.add h2
  have h4 := (contDiffAt_lbNrm (lbW1_ne_zero Φ z xc)).comp xc h3
  have hd : lbNrm (lbW1 z Φ xc) ≠ 0 := by
    rw [lbNrm_lbW1]; exact ne_zero_of_mem_unit_sphere _
  exact (contDiffAt_ambG Φ hd).comp xc h4

/-- **`lbT` is the chart reading of `τ_q(T(x) c)`** where `ex'(q, T(x) c)` lies in the
hemisphere of `q`. -/
theorem lbT_eq (xc : E2 × E2)
    (hv : (mobL Φ).ex ⟨lbq z xc.1, lbv z xc⟩ ∈ ncM_hemi (lbq z xc.1)) :
    lbT z Φ xc = tangentCoordChange 𝓘(ℝ, E2) (lbq z xc.1) z (lbq z xc.1)
      (lacTau (mobL Φ) (lbq z xc.1) (lbv z xc)) := by
  rw [← lbM_incD, incD_lacTau hv, lbT, lbY_eq, s2Inc_eq]

lemma isOpen_lbDomT : IsOpen (lbDomT z Φ) :=
  isOpen_ne_fun ((((contDiff_s2Inc z).comp contDiff_fst).continuous).inner
    (contDiff_lbY Φ z).continuous) continuous_const

theorem contDiffOn_lbT : ContDiffOn ℝ ∞ (lbT z Φ) (lbDomT z Φ) := by
  intro xc hxc
  have hQ : ContDiff ℝ ∞ fun xc : E2 × E2 => s2Inc z xc.1 := (contDiff_s2Inc z).comp contDiff_fst
  have hY := contDiff_lbY Φ z
  have hi : ContDiffAt ℝ ∞ (fun xc : E2 × E2 => (inner ℝ (s2Inc z xc.1) (lbY z Φ xc))⁻¹) xc :=
    (hQ.inner ℝ hY).contDiffAt.inv hxc
  exact ((((contDiff_lbM z).comp contDiff_fst).contDiffAt).clm_apply
    ((hi.smul hY.contDiffAt).sub hQ.contDiffAt)).contDiffWithinAt

/-- **`lbY2` is `φ(ex(q, T(x) c))`.** -/
theorem lbY2_eq (xc : E2 × E2) :
    lbY2 z Φ xc = (((mobAut Φ).φ (ncM_ex ⟨lbq z xc.1, lbv z xc⟩) : S2) : E3) := by
  rw [coe_mob_ex, lbY2, fderiv_s2Inc_apply, s2Inc_eq]

theorem contDiff_lbY2 : ContDiff ℝ ∞ (lbY2 z Φ) := by
  refine contDiff_iff_contDiffAt.2 fun xc => ?_
  have hQ : ContDiff ℝ ∞ fun xc : E2 × E2 => s2Inc z xc.1 := (contDiff_s2Inc z).comp contDiff_fst
  have hD : ContDiff ℝ ∞ fun xc : E2 × E2 => fderiv ℝ (s2Inc z) xc.1 xc.2 :=
    (((contDiff_s2Inc z).fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply
      contDiff_snd
  have hne : s2Inc z xc.1 + fderiv ℝ (s2Inc z) xc.1 xc.2 ≠ 0 := by
    rw [fderiv_s2Inc_apply, s2Inc_eq]; exact ncM_lift_ne_zero _ _
  have h4 := (contDiffAt_lbNrm hne).comp xc (hQ.add hD).contDiffAt
  have hd : lbNrm (s2Inc z xc.1 + fderiv ℝ (s2Inc z) xc.1 xc.2) ≠ 0 := by
    have e : lbNrm (s2Inc z xc.1 + fderiv ℝ (s2Inc z) xc.1 xc.2) =
        ((ncM_ex ⟨lbq z xc.1, lbv z xc⟩ : S2) : E3) := by
      rw [fderiv_s2Inc_apply, s2Inc_eq, ncM_ex_coe]; rfl
    rw [e]; exact ne_zero_of_mem_unit_sphere _
  exact (contDiffAt_ambF Φ hd).comp xc h4

/-- **`lbTI` is the chart reading of `τ_q⁻¹(T(x) c)`** where `φ(ex(q, T(x) c))` lies in the
hemisphere of `φ(q)`. -/
theorem lbTI_eq (xc : E2 × E2)
    (hw : (mobAut Φ).φ (ncM_ex ⟨lbq z xc.1, lbv z xc⟩) ∈
      ncM_hemi ((mobAut Φ).φ (lbq z xc.1))) :
    lbTI z Φ xc = tangentCoordChange 𝓘(ℝ, E2) (lbq z xc.1) z (lbq z xc.1)
      ((mobAut Φ).lbTauI (lbq z xc.1) (lbv z xc)) := by
  rw [← lbM_incD, incD_lbTauI Φ hw, lbTI, lbY2_eq, s2Inc_eq]

lemma contDiff_mobF_s2Inc : ContDiff ℝ ∞ fun xc : E2 × E2 => ambF Φ (s2Inc z xc.1) := by
  refine contDiff_iff_contDiffAt.2 fun xc => ?_
  exact ContDiffAt.comp (g := ambF Φ) (f := fun xc : E2 × E2 => s2Inc z xc.1) xc
    (contDiffAt_ambF Φ (ne_zero_of_mem_unit_sphere _))
    ((contDiff_s2Inc z).comp contDiff_fst).contDiffAt

lemma isOpen_lbDomTI : IsOpen (lbDomTI z Φ) :=
  isOpen_ne_fun ((contDiff_mobF_s2Inc Φ z).continuous.inner (contDiff_lbY2 Φ z).continuous)
    continuous_const

theorem contDiffOn_lbTI : ContDiffOn ℝ ∞ (lbTI z Φ) (lbDomTI z Φ) := by
  intro xc hxc
  have hP := contDiff_mobF_s2Inc Φ z
  have hY := contDiff_lbY2 Φ z
  have hi : ContDiffAt ℝ ∞ (fun xc : E2 × E2 =>
      (inner ℝ (ambF Φ (s2Inc z xc.1)) (lbY2 z Φ xc))⁻¹) xc :=
    (hP.inner ℝ hY).contDiffAt.inv hxc
  have hF : ContDiffAt ℝ ∞ (fun xc : E2 × E2 => fderiv ℝ (ambG Φ) (ambF Φ (s2Inc z xc.1))) xc :=
    (contDiffAt_fderiv_ambG Φ (ambF_s2Inc_ne_zero Φ z xc.1)).comp xc hP.contDiffAt
  exact ((((contDiff_lbM z).comp contDiff_fst).contDiffAt).clm_apply
    (hF.clm_apply ((hi.smul hY.contDiffAt).sub hP.contDiffAt))).contDiffWithinAt

/-! ### At `c = 0` -/

lemma lbY_zero (x : E2) : lbY z Φ (x, 0) = s2Inc z x := by
  rw [lbY_eq, lbv_zero]
  have e : (mobL Φ).ex ⟨lbq z x, (0 : E2)⟩ = lbq z x := (mobL Φ).ex_zero _
  rw [e]; rfl

lemma inner_lbY_zero (x : E2) : inner ℝ (s2Inc z x) (lbY z Φ (x, 0)) = 1 := by
  rw [lbY_zero, s2Inc_eq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num

lemma lbY2_zero (x : E2) : lbY2 z Φ (x, 0) = ambF Φ (s2Inc z x) := by
  have e0 : ncM_ex ⟨lbq z x, (0 : E2)⟩ = lbq z x := ncM_ex_zero _
  rw [lbY2_eq, lbv_zero, e0, s2Inc_eq, ambF_coe]

lemma inner_lbY2_zero (x : E2) : inner ℝ (ambF Φ (s2Inc z x)) (lbY2 z Φ (x, 0)) = 1 := by
  rw [lbY2_zero, s2Inc_eq, ambF_coe, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
  norm_num

lemma zero_mem_lbDomT (x : E2) : (x, (0 : E2)) ∈ lbDomT z Φ := by
  change inner ℝ _ _ ≠ 0; rw [inner_lbY_zero]; norm_num

lemma zero_mem_lbDomTI (x : E2) : (x, (0 : E2)) ∈ lbDomTI z Φ := by
  change inner ℝ _ _ ≠ 0; rw [inner_lbY2_zero]; norm_num

theorem lbT_zero (x : E2) : lbT z Φ (x, 0) = 0 := by
  have hv : (mobL Φ).ex ⟨lbq z (x, (0 : E2)).1, lbv z (x, 0)⟩ ∈
      ncM_hemi (lbq z (x, (0 : E2)).1) := by
    refine hemi_of_inner_pos ?_
    rw [← lbY_eq, ← s2Inc_eq, inner_lbY_zero]; norm_num
  rw [lbT_eq Φ z _ hv, lbv_zero, lacTau_zero, map_zero]

theorem lbTI_zero (x : E2) : lbTI z Φ (x, 0) = 0 := by
  have hw : (mobAut Φ).φ (ncM_ex ⟨lbq z (x, (0 : E2)).1, lbv z (x, 0)⟩) ∈
      ncM_hemi ((mobAut Φ).φ (lbq z (x, (0 : E2)).1)) := by
    refine hemi_of_inner_pos ?_
    rw [← lbY2_eq, mobAut_φ_coe, ← s2Inc_eq, inner_lbY2_zero]; norm_num
  rw [lbTI_eq Φ z _ hw, lbv_zero]
  have e0 : ncM_ex ⟨lbq z x, (0 : E2)⟩ = lbq z x := ncM_ex_zero _
  unfold HolAutS2.lbTauI
  rw [e0, ncM_exInv_self, map_zero, map_zero]

end Tau

end S2Hol

end GWMemoir
