import GWMemoir.General.GluedFormCharts
import GWMemoir.General.GluedSections

/-!
# Forms over the glued surface along the glued map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing `⊕̂_a`)
and §3.6, pp. 91–93: the complex anti-linear maps
`⊕̂_a(ξ)(z) : (T_zS_a, j(a, 0)) → (T_{⊕_a u(z)}Q, J)` along the glued map.

Let `𝒟` be a small disk structure on an arbitrary nodal surface, `a` a gluing parameter and
`w = ⊕_a u : S_a → Q` the glued map of a smooth map `u`, with complex structures `𝒥`, `𝒥_a` along
`u` and `w` which agree where `w = u` (for instance `J ∘ u`, `J ∘ w`).  The description of the forms
over `S_a` by a form over the core and by the values on `∂_s` on the necks (`HolAtlas.gluedForms`)
is identified with the `(0,1)`-forms along `w` over the noded surface `𝒟.glue a j`.

## Main results

* `contForms`: the continuous `(0,1)`-forms along a map.
* `SmallDiskStructure.FitsAlong`: the condition on `𝒥` and `𝒥_a`; `fitsAlong_of`.
* `SmallDiskStructure.descForm`, `SmallDiskStructure.readForm`: the form over `S_a` with given
  restrictions, and the restrictions of a form.
* **`SmallDiskStructure.gluedFormsEquiv`**: these are inverse linear bijections between the
  continuous `(0,1)`-forms along `w` and `gluedForms`.
* **`SmallDiskStructure.formClass_descForm_iff`**: the classes `H^k_loc` off the remaining nodal
  points and `(k, δ)` at them correspond.
* **`SmallDiskStructure.glueFormEquiv`**: `⊕̂_a` as a linear bijection from `{ξ | ρ_a ξ = ξ}` onto
  the `(0,1)`-forms along `w`; **`SmallDiskStructure.glueForm_core`**, `glueForm_neck`: its values;
  **`SmallDiskStructure.formClass_glueForm_iff`**: its levels.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff βa F3 glLength glTwist)
open P1soHolChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {k : ℕ} {δ : ℝ}

/-- **The continuous `(0,1)`-forms** along a smooth map. -/
def contForms (JJ : ComplexAlong (E := E) u) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) :
    Submodule ℝ (Form E X) where
  carrier := {ξ | IsForm JJ ξ}
  zero_mem' := isForm_zero
  add_mem' h h' := h.add hu h'
  smul_mem' c _ h := h.smul c

lemma cmat_neg_neg (c : ℂ) (K : E →L[ℝ] E) (v : E) : cmat (-c) K (-v) = cmat c K v := by
  simp only [cmat_apply, Complex.neg_re, Complex.neg_im, map_neg]; module

namespace SmallDiskStructure

open HolAtlas (rd rdInv rd_rdInv rdInv_rd)

variable {𝒟 : SmallDiskStructure X} {A : HolAtlas (E := E) X u} {β : ℝ → ℝ} {a : GluingPar X}
  {x : nodalPts X} {p q : X.S}

/-- **The complex structures along `u` and along the glued map agree** at the points of `S°` at
which the two maps agree. -/
def FitsAlong (JJ : ComplexAlong (E := E) u) (w : 𝒟.Glued a.toPlumbing → Q)
    (JW : ComplexAlong (E := E) (X := 𝒟.glue a X.j agreesOn_j) w) : Prop :=
  ∀ p ∈ 𝒟.dom a.toPlumbing, w (𝒟.proj a.toPlumbing p) = u p →
    JW.J (𝒟.proj a.toPlumbing p) = JJ.J p

/-- For an almost complex structure `J` on `Q` the structures `J ∘ u` and `J ∘ w` fit. -/
lemma fitsAlong_of (J : AlmostComplexStructure E Q) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    {w : 𝒟.Glued a.toPlumbing → Q} (hw : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ w) :
    FitsAlong (ComplexAlong.of J hu) w
      (ComplexAlong.of (X := 𝒟.glue a X.j agreesOn_j) J hw) := fun p _ h =>
  congrArg J.J h

variable {JJ : ComplexAlong (E := E) u}
  {JW : ComplexAlong (E := E) (X := 𝒟.glue a X.j agreesOn_j)
    (𝒟.gluedMap a.toPlumbing β A.neckQ u)}

/-! ## 1. The form over `S_a` with given restrictions -/

variable (JW) in
open Classical in
/-- The pull-back to `S°` of the form along the glued map with the restrictions `ζ`. -/
def preForm (ζ : Form E X × (nodalPts X → ℝ × ℝ → E)) : Form E X := fun p =>
  if h : ∃ x, a.toPlumbing.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1 then
    antiExt X (𝒟.chart h.choose) p (-2 * Real.pi * 𝒟.chart h.choose p)
      (JW.J (𝒟.proj a.toPlumbing p))
      (rdInv (A.neckQ h.choose) (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p))
        (ζ.2 h.choose (logE (𝒟.chart h.choose p))))
  else ζ.1 p

variable (JW) in
/-- **The form over `S_a`** along the glued map with the restriction `ζ.1` to the core and the
values `ζ.2` on `∂_s` on the necks. -/
def descForm (ζ : Form E X × (nodalPts X → ℝ × ℝ → E)) : 𝒟.Glued a.toPlumbing → E2 →L[ℝ] E :=
  fun z => (preForm JW ζ (GluingRel.rep (𝒟.plumb a.toPlumbing) z)).comp
    (GluingRel.dlocSymm (G := 𝒟.plumb a.toPlumbing) (GluingRel.rep_mem z) z)

section Desc

variable {ζ : Form E X × (nodalPts X → ℝ × ℝ → E)}

lemma preForm_of_mem (h0 : a.toPlumbing.at' x ≠ 0) (hp : p ∈ 𝒟.disk x 1) :
    preForm JW ζ p = antiExt X (𝒟.chart x) p (-2 * Real.pi * 𝒟.chart x p)
      (JW.J (𝒟.proj a.toPlumbing p))
      (rdInv (A.neckQ x) (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p))
        (ζ.2 x (logE (𝒟.chart x p)))) := by
  have h : ∃ x, a.toPlumbing.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1 := ⟨x, h0, hp⟩
  have hx : h.choose = x := eq_of_mem (disk_subset_cdisk _ _ h.choose_spec.2)
    (disk_subset_cdisk _ _ hp)
  rw [preForm, dif_pos h, hx]

variable (h : 𝒟.IsGluingData A) (hβ : IsCutoff β) (hζ : A.IsGluedForm JJ a.1 ζ)

include h in
lemma preForm_core (hp : p ∈ A.glueCore a.1) : preForm JW ζ p = ζ.1 p :=
  dif_neg fun ⟨x, h0, hx⟩ => (HolAtlas.mem_glueCore_iff_disk h).1 hp x h0 hx

include hζ in
/-- The pull-back is invariant under the transition maps. -/
lemma preForm_trans (hr : 𝒟.RelAt a.toPlumbing x p q) (v : E2) :
    preForm JW ζ q (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟.trans a.toPlumbing x) p v) =
      preForm JW ζ p v := by
  have hr' := hr.symm
  have h1 := hr.chart_ne_zero
  have h2 := hr'.chart_ne_zero
  have e1 := hζ.neck_eq (at_ne_zero_iff.1 hr.1) hr.logE_pos.le hr'.logE_pos.le
    (by rw [← at_eq_expPolar hr.1]; exact hr.2.2.2)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [preForm_of_mem hr.1 hr.2.1, preForm_of_mem hr'.1 hr'.2.1, antiExt_apply, antiExt_apply,
    areaMD_trans hr, neckQ_partner, ← hr.proj_eq, e1, map_neg, ← hr.2.2.2]
  have e2 : (-2 * Real.pi * 𝒟.chart (partner x) q : ℂ)⁻¹ *
      (-(𝒟.chart x p * 𝒟.chart (partner x) q) / 𝒟.chart x p ^ 2 * X.areaMD (𝒟.chart x) p v) =
        -((-2 * Real.pi * 𝒟.chart x p : ℂ)⁻¹ * X.areaMD (𝒟.chart x) p v) := by
    field_simp
  rw [e2, cmat_neg_neg]

include hζ in
/-- **The pull-back of the form over `S_a`.** -/
theorem pullForm_descForm (hp : p ∈ 𝒟.dom a.toPlumbing) :
    𝒟.pullForm a.toPlumbing (descForm JW ζ) p = preForm JW ζ p := by
  ext v
  set z := 𝒟.proj a.toPlumbing p with hz
  have hq := GluingRel.rep_mem (G := 𝒟.plumb a.toPlumbing) z
  have hqp : 𝒟.proj a.toPlumbing (GluingRel.rep (𝒟.plumb a.toPlumbing) z) = z :=
    GluingRel.proj_rep (G := 𝒟.plumb a.toPlumbing) z
  have key : ∀ v, GluingRel.dlocSymm (G := 𝒟.plumb a.toPlumbing) hq z
      ((𝒟.plumb a.toPlumbing).dproj (GluingRel.rep (𝒟.plumb a.toPlumbing) z) v) = v := fun v => by
    have := GluingRel.dlocSymm_dproj (G := 𝒟.plumb a.toPlumbing) hq
      (GluingRel.mem_loc_source (G := 𝒟.plumb a.toPlumbing) hq) v
    have e : GluingRel.proj (𝒟.plumb a.toPlumbing) (GluingRel.rep (𝒟.plumb a.toPlumbing) z) = z :=
      hqp
    rwa [e] at this
  change preForm JW ζ (GluingRel.rep (𝒟.plumb a.toPlumbing) z)
    (GluingRel.dlocSymm (G := 𝒟.plumb a.toPlumbing) hq z ((𝒟.plumb a.toPlumbing).dproj p v)) = _
  rcases (proj_eq_iff hp hq).1 hqp.symm with e | ⟨x, hr⟩
  · have h1 : ∀ q, q = p → ∀ (L : E2 →L[ℝ] E2),
        (∀ v, L ((𝒟.plumb a.toPlumbing).dproj q v) = v) →
          preForm JW ζ q (L ((𝒟.plumb a.toPlumbing).dproj p v)) = preForm JW ζ p v := by
      rintro q rfl L hL; rw [hL]
    exact h1 _ e.symm _ key
  · rw [← dproj_trans hr, key]
    exact preForm_trans hζ hr v

include h hβ hζ in
/-- **The values on `∂_s`** of the form over `S_a` on the necks. -/
lemma dsVal_descForm (h0 : a.toPlumbing.at' x ≠ 0) (hd : p ∈ 𝒟.dom a.toPlumbing)
    (hp : p ∈ 𝒟.disk x 1) :
    dsVal (X := X) (fun p => 𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p))
      (𝒟.chart x) (A.neckQ x) (𝒟.pullForm a.toPlumbing (descForm JW ζ)) p =
        ζ.2 x (logE (𝒟.chart x p)) := by
  have hr := relAt_of_mem_dom hd h0 hp
  have h4 := antiExt_Dsymm (𝒟.hol x) ((𝒟.chart x).map_source hp.1)
    (mul_ne_zero neg_two_pi_ne_zero hr.chart_ne_zero) (JW.J (𝒟.proj a.toPlumbing p))
    (rdInv (A.neckQ x) (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p))
      (ζ.2 x (logE (𝒟.chart x p))))
  rw [(𝒟.chart x).left_inv hp.1] at h4
  rw [dsVal, pullForm_descForm hζ hd, preForm_of_mem h0 hp]
  exact (congrArg (rd (A.neckQ x) _) h4).trans
    (rd_rdInv (A.neckQ_mem x) (gluedMap_mem_source h hβ h0 hd hp) _)

variable (hJ : FitsAlong JJ _ JW)

include h hβ hζ hJ in
/-- Off the middle parts of the necks the pull-back is the form along `u` over `S°`. -/
lemma pullForm_descForm_near (hd : p ∈ 𝒟.dom a.toPlumbing)
    (hn : ∀ x, a.toPlumbing.at' x ≠ 0 → p ∈ 𝒟.disk x 1 →
      (logE (𝒟.chart x p)).1 ≤ HolAtlas.lenAt a.1 x / 2 - 1) :
    𝒟.pullForm a.toPlumbing (descForm JW ζ) p = A.liftForm JJ a.1 ζ p := by
  rw [pullForm_descForm hζ hd]
  rcases core_or_disk (a := a) h p with hz | ⟨x, h0, hx⟩
  · rw [preForm_core h hz, HolAtlas.liftForm_core _ hz]
  · have e := gluedMap_near (β := β) h hβ hd hn
    rw [preForm_of_mem h0 hx, HolAtlas.liftForm_of_mem h.disjointNecks ζ (at_ne_zero_iff.1 h0)
      (by rwa [h.openDisc_eq]), HolAtlas.capForm, h.neck, hJ p hd e, e]

include h hζ hJ hβ in
lemma isAnti_descForm {z : 𝒟.Glued a.toPlumbing}
    (hz : z ∉ nodalPts (𝒟.glue a X.j agreesOn_j)) : JW.IsAnti (descForm JW ζ) z := by
  obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb a.toPlumbing) z
  have hn : p ∉ nodalPts X := fun h' => hz ((proj_mem_nodalPts_iff hp).2 h')
  refine (isAnti_proj_iff hp).2 fun v => ?_
  rw [pullForm_descForm hζ hp]
  rcases core_or_disk (a := a) h p with hc | ⟨x, h0, hx⟩
  · rw [preForm_core h hc, hJ p hp
      (gluedMap_core hβ h.glueCharts ((HolAtlas.mem_glueCore_iff_disk h).1 hc))]
    exact hζ.core_anti p hc hn v
  · rw [preForm_of_mem h0 hx]
    exact antiExt_anti (𝒟.hol x) hx.1 _ (JW.sq _) _ v

include h hβ hζ hJ in
/-- **The form over `S_a` is a continuous `(0,1)`-form.** -/
theorem isForm_descForm (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) : IsForm JW (descForm JW ζ) where
  anti _ hz := isAnti_descForm h hβ hζ hJ hz
  node z hz := by
    obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb a.toPlumbing) z
    have hn : p ∈ nodalPts X := (proj_mem_nodalPts_iff hp).1 hz
    have hc : p ∈ A.glueCore a.1 := (HolAtlas.mem_glueCore_iff_disk h).2 fun y hy hx =>
      nodal_notMem_disk hy hp hx hn
    ext v
    obtain ⟨v, rfl⟩ := (GluingRel.mfderiv_proj_bijective (G := 𝒟.plumb a.toPlumbing) hp).2 v
    have h1 := pullForm_descForm (JW := JW) hζ hp
    rw [preForm_core h hc, hζ.core_node p hn] at h1
    exact congrArg (fun L : E2 →L[ℝ] E => L v) h1
  cont z hz := by
    obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb a.toPlumbing) z
    have hn : p ∉ nodalPts X := fun h' => hz ((proj_mem_nodalPts_iff hp).2 h')
    have hw := contMDiff_gluedMap hβ h.glueCharts (longNecks_toPlumbing a) hu
    have hanti := fun z hz => isAnti_descForm h hβ hζ hJ (z := z) hz
    rcases core_or_disk (a := a) h p with hc | ⟨x, h0, hx⟩
    · have hev := eventually_near hp ((HolAtlas.mem_glueCore_iff_disk h).1 hc)
      refine (formCont_proj_iff hw hanti hp hn).2 ?_
      refine ((HolAtlas.isForm_hatUnglue h.disjointNecks a.2 hβ hζ hu.continuous).cont p
        hn).congr_both ?_ ?_
      · exact hev.mono fun q hq => (gluedMap_near h hβ hq.1 hq.2).symm
      · filter_upwards [hev] with q hq
        rw [pullForm_descForm_near h hβ hζ hJ hq.1 hq.2]
        conv_rhs => rw [← HolAtlas.hatTotalGlue_hatUnglue (JJ := JJ) h.disjointNecks a.2 hβ hζ]
        exact (HolAtlas.liftForm_hatTotalGlue_near h hβ
          (HolAtlas.isForm_hatUnglue h.disjointNecks a.2 hβ hζ hu.continuous).anti
          hq.1 hq.2).symm
    · have hr := relAt_of_mem_dom hp h0 hx
      obtain ⟨φ, hφ, hpφ, hd, hi, e1, -, e3⟩ := exists_small_chart (𝒟.hol x) hp hx.1
      refine formCont_of_dsVal (X := 𝒟.glue a X.j agreesOn_j) (JJ := JW) hw
        (pushChart_hol hd hi agreesOn_j (k := X.j) hφ) (A.neckQ_mem x)
        (by rw [pushChart_source]; exact ⟨p, hpφ, rfl⟩)
        (by rw [pushChart_proj hd hi hpφ, e1]; exact hr.chart_ne_zero)
        (gluedMap_mem_source h hβ h0 hp hx) (eventually_anti_proj hanti hp hn) ?_
      refine (GluingRel.continuousAt_iff_comp_proj (G := 𝒟.plumb a.toPlumbing) hp).2 ?_
      have h1 : ContinuousAt (fun w => ζ.2 x (logE w)) (𝒟.chart x p) :=
        continuousAt_comp_logE (hζ.periodic x) hr.chart_ne_zero fun t =>
          (hζ.neck_cont x (at_ne_zero_iff.1 h0)).continuousAt
            (prod_mem_nhds (Icc_mem_nhds hr.logE_pos hr.logE_lt) univ_mem)
      refine (ContinuousAt.comp (g := fun w => ζ.2 x (logE w)) h1
        ((𝒟.chart x).continuousAt hx.1)).congr ?_
      filter_upwards [isOpen_dom.mem_nhds hp, (isOpen_disk x 1).mem_nhds hx,
        φ.open_source.mem_nhds hpφ] with q h1 h2 h3
      refine ((dsVal_pushChart hd hi hφ _ _ _ h3).trans ?_).symm
      change _ = ζ.2 x (logE (𝒟.chart x q))
      rw [← dsVal_descForm (JW := JW) h hβ hζ h0 h1 h2]
      simp only [dsVal, e1, e3]

/-! ## 2. The classes -/

include h hβ hζ hJ in
/-- **The class of the form over `S_a`** at a point is the one of the form along `u` over `S°`. -/
theorem formClassAt_descForm_iff (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (hp : p ∈ 𝒟.dom a.toPlumbing) :
    FormClassAt (X := 𝒟.glue a X.j agreesOn_j) (𝒟.gluedMap a.toPlumbing β A.neckQ u) k δ
      (descForm JW ζ) (𝒟.proj a.toPlumbing p) ↔ FormClassAt u k δ (A.liftForm JJ a.1 ζ) p := by
  have hw := contMDiff_gluedMap hβ h.glueCharts (longNecks_toPlumbing a) hu
  have hanti := fun z hz => isAnti_descForm h hβ hζ hJ (z := z) hz
  rcases core_or_disk (a := a) h p with hc | ⟨x, h0, hx⟩
  · rw [formClassAt_proj_iff hw hanti hp]
    have hev := eventually_near hp ((HolAtlas.mem_glueCore_iff_disk h).1 hc)
    have e1 : (fun p => 𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p)) =ᶠ[𝓝 p] u :=
      hev.mono fun q hq => gluedMap_near h hβ hq.1 hq.2
    have e2 : 𝒟.pullForm a.toPlumbing (descForm JW ζ) =ᶠ[𝓝 p] A.liftForm JJ a.1 ζ :=
      hev.mono fun q hq => pullForm_descForm_near h hβ hζ hJ hq.1 hq.2
    exact ⟨fun h1 => h1.congr_both e1 e2, fun h1 => h1.congr_both e1.symm e2.symm⟩
  · have hr := relAt_of_mem_dom hp h0 hx
    have hn := nodal_notMem_disk h0 hp hx
    have hn' : 𝒟.proj a.toPlumbing p ∉ nodalPts (𝒟.glue a X.j agreesOn_j) := fun h' =>
      hn ((proj_mem_nodalPts_iff hp).1 h')
    have hxo : p ∈ A.openDisc x := by rwa [h.openDisc_eq]
    have key : FormReg (X := 𝒟.glue a X.j agreesOn_j) (𝒟.gluedMap a.toPlumbing β A.neckQ u) k
        (descForm JW ζ) (𝒟.proj a.toPlumbing p) ↔ FormReg u k (A.liftForm JJ a.1 ζ) p := by
      obtain ⟨φ, hφ, hpφ, hd, hi, e1, -, e3⟩ := exists_small_chart (𝒟.hol x) hp hx.1
      rw [formReg_iff_dsVal (X := 𝒟.glue a X.j agreesOn_j) (JJ := JW) hw
        (pushChart_hol hd hi agreesOn_j (k := X.j) hφ) (A.neckQ_mem x)
        (by rw [pushChart_source]; exact ⟨p, hpφ, rfl⟩)
        (by rw [pushChart_proj hd hi hpφ, e1]; exact hr.chart_ne_zero)
        (gluedMap_mem_source h hβ h0 hp hx) (eventually_anti_proj hanti hp hn),
        HolAtlas.formReg_iff_nval (JJ := JJ) hu hxo.1 (fun e => hn (e ▸ x.2))
          (eventually_anti (fun y hy =>
            HolAtlas.isAnti_liftForm h.disjointNecks hζ.core_anti hy) hn)]
      have e : (fun q => dsVal (X := 𝒟.glue a X.j agreesOn_j)
          (𝒟.gluedMap a.toPlumbing β A.neckQ u) (pushChart φ hd hi) (A.neckQ x)
            (descForm JW ζ) (𝒟.proj a.toPlumbing q)) =ᶠ[𝓝 p]
              A.nval (A.liftForm JJ a.1 ζ) x := by
        filter_upwards [isOpen_dom.mem_nhds hp, (isOpen_disk x 1).mem_nhds hx,
          φ.open_source.mem_nhds hpφ] with q h1 h2 h3
        refine (dsVal_pushChart hd hi hφ _ _ _ h3).trans ?_
        rw [HolAtlas.nval_liftForm h.disjointNecks ζ (at_ne_zero_iff.1 h0)
          (by rwa [h.openDisc_eq]) (fun e : q = x.1 => nodal_notMem_disk h0 h1 h2 (e ▸ x.2)),
          h.neck,
          ← dsVal_descForm (JW := JW) h hβ hζ h0 h1 h2]
        simp only [dsVal, e1, e3]
      exact (hloc_proj_iff hp).trans ⟨fun h1 => sobInvHloc_congr h1 e,
        fun h1 => sobInvHloc_congr h1 e.symm⟩
    exact ⟨fun h1 => ⟨fun _ => key.1 (h1.1 hn'), fun h2 => absurd h2 hn⟩,
      fun h1 => ⟨fun _ => key.2 (h1.1 hn), fun h2 => absurd h2 hn'⟩⟩

include h hβ hζ hJ in
/-- **The classes correspond**: the form over `S_a` is of class `H^k_loc` off the remaining nodal
points and `(k, δ)` at them if and only if its description is. -/
theorem formClass_descForm_iff (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) :
    FormClass (X := 𝒟.glue a X.j agreesOn_j) (𝒟.gluedMap a.toPlumbing β A.neckQ u) k δ
      (descForm JW ζ) ↔ A.GluedFormClass JJ 𝒟 a k δ ζ := by
  rw [formClass_iff_forall]
  constructor
  · exact fun hc p hp => (formClassAt_descForm_iff h hβ hζ hJ hu hp).1 (hc _)
  · intro hc z
    obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb a.toPlumbing) z
    exact (formClassAt_descForm_iff h hβ hζ hJ hu hp).2 (hc p hp)

end Desc

/-! ## 3. The restrictions of a form over `S_a` -/

variable (𝒟 A β a) in
/-- The value on `∂_s` in the coordinates `(s, t)` at `x` of a form over `S_a`. -/
def neckForm (Z : 𝒟.Glued a.toPlumbing → E2 →L[ℝ] E) (x : nodalPts X) (p : ℝ × ℝ) : E :=
  rd (A.neckQ x) (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.neckMap a.toPlumbing x (expPolar p)))
    (Z (𝒟.neckMap a.toPlumbing x (expPolar p))
      (𝒟.dneckMap a.toPlumbing x (expPolar p) (dPolar p)))

variable (𝒟 A β a) in
open Classical in
/-- **The restriction to the core and the values on `∂_s` on the necks** of a form over `S_a` along
the glued map. -/
def readForm : (𝒟.Glued a.toPlumbing → E2 →L[ℝ] E) →ₗ[ℝ]
    Form E X × (nodalPts X → ℝ × ℝ → E) where
  toFun Z := (fun z => if z ∈ A.glueCore a.1 then 𝒟.pullForm a.toPlumbing Z z else 0,
    fun x p => if a.1 (nodeOf x) ≠ 0 ∧ p.1 ∈ Icc 0 (HolAtlas.lenAt a.1 x) then
      𝒟.neckForm A β a Z x p else 0)
  map_add' Z Z' := by
    refine Prod.ext (funext fun z => ?_) (funext fun x => funext fun p => ?_)
    · simp only [Prod.fst_add, Pi.add_apply]
      split_ifs
      · ext v; simp [pullForm_apply]
      · simp
    · simp only [Prod.snd_add, Pi.add_apply]; split_ifs <;> simp [neckForm]
  map_smul' r Z := by
    refine Prod.ext (funext fun z => ?_) (funext fun x => funext fun p => ?_)
    · simp only [Prod.smul_fst, Pi.smul_apply, RingHom.id_apply]
      split_ifs
      · ext v; simp [pullForm_apply]
      · simp
    · simp only [Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp [neckForm]

section Read

variable {Z : 𝒟.Glued a.toPlumbing → E2 →L[ℝ] E}

lemma readForm_core {z : X.S} (hz : z ∈ A.glueCore a.1) :
    (𝒟.readForm A β a Z).1 z = 𝒟.pullForm a.toPlumbing Z z := if_pos hz

lemma readForm_neck (h0 : a.1 (nodeOf x) ≠ 0) {p : ℝ × ℝ}
    (hp : p.1 ∈ Icc 0 (HolAtlas.lenAt a.1 x)) :
    (𝒟.readForm A β a Z).2 x p = 𝒟.neckForm A β a Z x p := if_pos ⟨h0, hp⟩

lemma neckForm_periodic (x : nodalPts X) (s t : ℝ) :
    𝒟.neckForm A β a Z x (s, t + 1) = 𝒟.neckForm A β a Z x (s, t) := by
  simp only [neckForm, dPolar, expPolar_add_one]

/-- **The sign**: `∂_s` at the partner is `-∂_s`. -/
lemma neckForm_symm (h0 : a.1 (nodeOf x) ≠ 0) {p : ℝ × ℝ} (hp0 : 0 < p.1)
    (hp : p.1 ≤ HolAtlas.lenAt a.1 x) :
    𝒟.neckForm A β a Z (partner x) (HolAtlas.lenAt a.1 x - p.1,
      glTwist (a.1 (nodeOf x)) - p.2) = -𝒟.neckForm A β a Z x p := by
  have h0' := at_ne_zero_iff.2 h0
  have h1 := norm_expPolar_mem h0 ⟨hp0.le, hp⟩
  have h2 : ‖expPolar p‖ < 1 := by
    rw [norm_expPolar, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have e : a.toPlumbing.at' x / expPolar p = expPolar (HolAtlas.lenAt a.1 x - p.1,
      glTwist (a.1 (nodeOf x)) - p.2) := by
    rw [div_eq_iff (expPolar_ne_zero _), ← expPolar_add, at_eq_expPolar h0']
    congr 1; ext <;> simp
  have h3 := dneckMap_partner (𝒟 := 𝒟) h0' h1.1 h2 (-2 * Real.pi)
  rw [e] at h3
  rw [neckForm, neckForm, neckMap_reflect h0 ⟨hp0.le, hp⟩, neckQ_partner, dPolar, dPolar, h3]
  rw [map_neg, map_neg, map_neg, neg_neg]

/-- The values on `∂_s` in a pushed chart. -/
lemma neckForm_eq_polarRead {φ : OpenPartialHomeomorph X.S ℂ} (hd : φ.source ⊆ 𝒟.dom a.toPlumbing)
    (hi : InjOn (𝒟.proj a.toPlumbing) φ.source)
    (e : (φ.symm : ℂ → X.S) = (𝒟.chart x).symm) {p : ℝ × ℝ}
    (hp : ‖a.toPlumbing.at' x‖ < ‖expPolar p‖) :
    polarRead (X := 𝒟.glue a X.j agreesOn_j) (𝒟.gluedMap a.toPlumbing β A.neckQ u)
      (pushChart φ hd hi) (A.neckQ x) Z p = 𝒟.neckForm A β a Z x p := by
  have e1 : ((pushChart φ hd hi).symm : ℂ → 𝒟.Glued a.toPlumbing) =
      𝒟.proj a.toPlumbing ∘ 𝒟.pt x := by
    funext z; rw [pushChart_symm, e]; rfl
  have e2 : Dsymm (X := 𝒟.glue a X.j agreesOn_j) (pushChart φ hd hi) (expPolar p) =
      𝒟.dneckMap a.toPlumbing x (expPolar p) := by
    have h1 : ((pushChart φ hd hi).symm : ℂ → 𝒟.Glued a.toPlumbing) =ᶠ[𝓝 (expPolar p)]
        𝒟.neckMap a.toPlumbing x := by
      rw [e1]; exact (neckMap_eventuallyEq_left hp).symm
    exact h1.mfderiv_eq
  have e3 : (pushChart φ hd hi).symm (expPolar p) = 𝒟.neckMap a.toPlumbing x (expPolar p) := by
    rw [neckMap_of_lt hp, e1]; rfl
  simp only [polarRead, paramRead, neckForm]
  rw [e2, e3]

/-- The values on `∂_s` at the points of the disc. -/
lemma neckForm_eq_dsVal (h0 : a.toPlumbing.at' x ≠ 0) (hd : p ∈ 𝒟.dom a.toPlumbing)
    (hp : p ∈ 𝒟.disk x 1) : 𝒟.neckForm A β a Z x (logE (𝒟.chart x p)) =
      dsVal (X := X) (fun p => 𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p))
        (𝒟.chart x) (A.neckQ x) (𝒟.pullForm a.toPlumbing Z) p := by
  have hr := relAt_of_mem_dom hd h0 hp
  have e : expPolar (logE (𝒟.chart x p)) = 𝒟.chart x p := expPolar_logE hr.chart_ne_zero
  rw [neckForm, dPolar, e, neckMap_of_lt hr.lt_norm, dneckMap_of_lt hr.lt_norm hp.2.le,
    pt_chart hp.1]
  rfl

variable (h : 𝒟.IsGluingData A) (hβ : IsCutoff β) (hJ : FitsAlong JJ _ JW)

include h hβ in
/-- The values on the boundary circle of a neck. -/
lemma neckForm_zero (h0 : a.1 (nodeOf x) ≠ 0) (t : ℝ) :
    𝒟.neckForm A β a Z x (0, t) = A.formVal (𝒟.pullForm a.toPlumbing Z) x (0, t) := by
  obtain ⟨h1, h2, h3⟩ := neckMap_zero (β := β) h hβ h0 t
  have h4 : ‖expPolar (0, t)‖ = 1 := by rw [norm_expPolar]; simp
  rw [neckForm, h1, h3, dneckMap_of_lt (by rw [h4]; exact a.toPlumbing.norm_lt x) h4.le,
    ← h.neckPt_eq, HolAtlas.formVal_apply, h.neck]
  rfl

include h hβ in
/-- The values on `∂_s` are continuous on the neck without its far end. -/
lemma continuousAt_neckForm (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hZ : IsForm JW Z)
    (h0 : a.1 (nodeOf x) ≠ 0) {p : ℝ × ℝ} (hp0 : 0 ≤ p.1) (hp : p.1 < HolAtlas.lenAt a.1 x) :
    ContinuousAt (𝒟.neckForm A β a Z x) p := by
  have h0' := at_ne_zero_iff.2 h0
  have hw := contMDiff_gluedMap hβ h.glueCharts (longNecks_toPlumbing a) hu
  have h1 := (norm_expPolar_mem h0 ⟨hp0, hp.le⟩).2
  have h2 : ‖a.toPlumbing.at' x‖ < ‖expPolar p‖ := by
    rw [at_eq_expPolar h0']; exact norm_expPolar_lt_iff.2 hp
  have hd := pt_mem_dom (𝒟 := 𝒟) h2 h1
  have hs : 𝒟.pt x (expPolar p) ∈ (𝒟.chart x).source := (pt_mem_cdisk (𝒟 := 𝒟) h1 h1).1
  have hn : 𝒟.pt x (expPolar p) ∉ nodalPts X := fun hn => by
    have h3 := eq_of_nodal_mem (x := x) (y := ⟨_, hn⟩) (pt_mem_cdisk (𝒟 := 𝒟) h1 h1)
    have h4 : 𝒟.pt x (expPolar p) = x.1 := congrArg Subtype.val h3
    have h5 := chart_pt (𝒟 := 𝒟) (x := x) h1
    rw [h4, 𝒟.zero] at h5
    exact expPolar_ne_zero p h5.symm
  obtain ⟨φ, hφ, hpφ, hd', hi, e1, e2, -⟩ := exists_small_chart (𝒟.hol x) hd hs
  have ht : expPolar p ∈ φ.target := by
    have := φ.map_source hpφ
    rwa [e1, chart_pt h1] at this
  have e3 : (pushChart φ hd' hi).symm (expPolar p) =
      𝒟.proj a.toPlumbing (𝒟.pt x (expPolar p)) := by rw [pushChart_symm, e2]; rfl
  have hn' : (pushChart φ hd' hi).symm (expPolar p) ∉ nodalPts (𝒟.glue a X.j agreesOn_j) := by
    rw [e3]; exact fun h' => hn ((proj_mem_nodalPts_iff hd).1 h')
  have hsrc : 𝒟.gluedMap a.toPlumbing β A.neckQ u ((pushChart φ hd' hi).symm (expPolar p)) ∈
      (A.neckQ x).source := by
    rw [e3]
    rcases hp0.eq_or_lt with h3 | h3
    · obtain ⟨k1, -, k3⟩ := neckMap_zero (β := β) h hβ h0 p.2
      have e : p = (0, p.2) := Prod.ext h3.symm rfl
      rw [← h.neckPt_eq, e, k3]; exact A.neck_image x _ (A.neckPt_mem le_rfl)
    · have h4 : ‖expPolar p‖ < 1 := by
        rw [norm_expPolar, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
      exact gluedMap_mem_source h hβ h0' hd (pt_mem_disk h4.le h4)
  refine (FormCont.param (X := 𝒟.glue a X.j agreesOn_j) (JJ := JW) hw
    (pushChart_hol hd' hi agreesOn_j (k := X.j) hφ) (A.neckQ_mem x) contDiff_polarCoord
    contDiff_dPolar (by rw [pushChart_target]; exact ht) hsrc
    (eventually_anti (X := 𝒟.glue a X.j agreesOn_j) hZ.anti hn') (hZ.cont _ hn')).congr ?_
  filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with q hq
  exact neckForm_eq_polarRead hd' hi e2 (by
    rw [at_eq_expPolar h0']; exact norm_expPolar_lt_iff.2 hq)

include h hβ hJ in
/-- **The restrictions of a continuous `(0,1)`-form** over `S_a`. -/
theorem isGluedForm_readForm (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hZ : IsForm JW Z) :
    A.IsGluedForm JJ a.1 (𝒟.readForm A β a Z) where
  core_anti z hz hn v := by
    have hd := mem_dom_of_core h hz
    rw [readForm_core hz, ← hJ z hd
      (gluedMap_core hβ h.glueCharts ((HolAtlas.mem_glueCore_iff_disk h).1 hz))]
    exact (isAnti_proj_iff hd).1 (hZ.anti _ fun h' => hn ((proj_mem_nodalPts_iff hd).1 h')) v
  core_cont z hz hn φ hφ hzφ ψ hψ hs := by
    have hw := contMDiff_gluedMap hβ h.glueCharts (longNecks_toPlumbing a) hu
    have hd := mem_dom_of_core h hz
    have hev := eventually_near hd ((HolAtlas.mem_glueCore_iff_disk h).1 hz)
    have h1 := ((formCont_proj_iff hw hZ.anti hd hn).1
      (hZ.cont _ fun h' => hn ((proj_mem_nodalPts_iff hd).1 h'))).congr_both (u' := u)
        (hev.mono fun q hq => gluedMap_near h hβ hq.1 hq.2) EventuallyEq.rfl
    have h2 : ∀ᶠ y in 𝓝 z, JJ.IsAnti (𝒟.pullForm a.toPlumbing Z) y := by
      filter_upwards [hev, eventually_off hn] with y hy hyn v
      rw [← hJ y hy.1 (gluedMap_near h hβ hy.1 hy.2)]
      exact (isAnti_proj_iff hy.1).1
        (hZ.anti _ fun h' => hyn ((proj_mem_nodalPts_iff hy.1).1 h')) v
    exact (h1.all hu h2 hφ hzφ hψ hs).continuousWithinAt.congr
      (fun y hy => by rw [formRead, formRead, readForm_core hy])
      (by rw [formRead, formRead, readForm_core hz])
  core_node z hz := by
    by_cases hc : z ∈ A.glueCore a.1
    · rw [readForm_core hc]
      ext v
      rw [pullForm_apply, hZ.node _ ((proj_mem_nodalPts_iff (mem_dom_of_core h hc)).2 hz)]; rfl
    · exact if_neg hc
  periodic x s t := by
    by_cases h' : a.1 (nodeOf x) ≠ 0 ∧ s ∈ Icc 0 (HolAtlas.lenAt a.1 x)
    · rw [readForm_neck h'.1 (p := (s, t + 1)) h'.2, readForm_neck h'.1 (p := (s, t)) h'.2,
        neckForm_periodic]
    · exact (if_neg h').trans (if_neg h').symm
  neck_cont x h0 := by
    have hR := HolAtlas.four_lt_lenAt a.2 h0
    refine ContinuousOn.congr (f := 𝒟.neckForm A β a Z x) ?_ fun p hp => readForm_neck h0 hp.1
    rintro p ⟨hp, -⟩
    rcases hp.2.lt_or_eq with h1 | h1
    · exact (continuousAt_neckForm h hβ hu hZ h0 hp.1 h1).continuousWithinAt
    · have h2 := continuousAt_neckForm (x := partner x) h hβ hu hZ (by rwa [nodeOf_partner])
        (p := (HolAtlas.lenAt a.1 x - p.1, glTwist (a.1 (nodeOf x)) - p.2)) (sub_nonneg.2 hp.2)
        (by rw [HolAtlas.lenAt_partner]; simp only; linarith)
      have h3 : ContinuousAt (fun p : ℝ × ℝ => -𝒟.neckForm A β a Z (partner x)
          (HolAtlas.lenAt a.1 x - p.1, glTwist (a.1 (nodeOf x)) - p.2)) p :=
        (ContinuousAt.comp (g := 𝒟.neckForm A β a Z (partner x))
          (f := fun p : ℝ × ℝ => (HolAtlas.lenAt a.1 x - p.1, glTwist (a.1 (nodeOf x)) - p.2))
          h2 (by fun_prop)).neg
      have hp0 : 0 < p.1 := by linarith
      refine h3.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const continuous_fst).mem_nhds hp0)] with q hq hq0
        rw [neckForm_symm h0 hq0 hq.1.2, neg_neg]
      · rw [neckForm_symm h0 hp0 hp.2, neg_neg]
  symm x h0 p hp := by
    have hR := HolAtlas.four_lt_lenAt a.2 h0
    have h0' : a.1 (nodeOf (partner x)) ≠ 0 := by rwa [nodeOf_partner]
    have hp' : HolAtlas.lenAt a.1 x - p.1 ∈ Icc 0 (HolAtlas.lenAt a.1 (partner x)) := by
      rw [HolAtlas.lenAt_partner]; exact ⟨sub_nonneg.2 hp.2, sub_le_self _ hp.1⟩
    rw [readForm_neck h0 hp, readForm_neck h0'
      (p := (HolAtlas.lenAt a.1 x - p.1, glTwist (a.1 (nodeOf x)) - p.2)) hp']
    rcases hp.1.eq_or_lt with h1 | h1
    · have h2 := neckForm_symm (𝒟 := 𝒟) (A := A) (β := β) (Z := Z) h0'
        (p := (HolAtlas.lenAt a.1 x - p.1, glTwist (a.1 (nodeOf x)) - p.2))
        (by simp only; linarith) hp'.2
      simp only [HolAtlas.lenAt_partner, nodeOf_partner, partner_partner, sub_sub_cancel] at h2
      rw [h2, neg_neg]
    · exact neckForm_symm h0 h1 hp.2
  boundary x h0 t := by
    have hR := HolAtlas.four_lt_lenAt a.2 h0
    rw [readForm_neck h0 (p := (0, t)) ⟨le_rfl, by linarith⟩, neckForm_zero h hβ h0,
      HolAtlas.formVal_apply, HolAtlas.formVal_apply,
      readForm_core (HolAtlas.neckPt_zero_mem_glueCore h.disjointNecks x t)]
  core_supp z hz := if_neg hz
  neck_supp x p hp := if_neg hp

include h hβ hJ in
/-- **A form over `S_a` is determined by its restrictions.** -/
theorem descForm_readForm (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hZ : IsForm JW Z) :
    descForm JW (𝒟.readForm A β a Z) = Z := by
  have hζ := isGluedForm_readForm h hβ hJ hu hZ
  refine pullForm_injective fun p hp => ?_
  rw [pullForm_descForm hζ hp]
  rcases core_or_disk (a := a) h p with hz | ⟨x, h0, hx⟩
  · rw [preForm_core h hz, readForm_core hz]
  · have hr := relAt_of_mem_dom hp h0 hx
    have hn := nodal_notMem_disk h0 hp hx
    have h1 := (isAnti_proj_iff hp).1 (hZ.anti _ fun h' => hn ((proj_mem_nodalPts_iff hp).1 h'))
    rw [preForm_of_mem h0 hx, readForm_neck (at_ne_zero_iff.1 h0) hr.logE_mem,
      neckForm_eq_dsVal h0 hp hx, dsVal,
      rdInv_rd (A.neckQ_mem x) (gluedMap_mem_source h hβ h0 hp hx)]
    exact antiExt_self (𝒟.hol x) hx.1 (mul_ne_zero neg_two_pi_ne_zero hr.chart_ne_zero) h1

include h hβ in
/-- **The restrictions of the form with given restrictions.** -/
theorem readForm_descForm {ζ : Form E X × (nodalPts X → ℝ × ℝ → E)}
    (hζ : A.IsGluedForm JJ a.1 ζ) : 𝒟.readForm A β a (descForm JW ζ) = ζ := by
  refine Prod.ext (funext fun z => ?_) (funext fun x => funext fun p => ?_)
  · by_cases hz : z ∈ A.glueCore a.1
    · rw [readForm_core hz, pullForm_descForm hζ (mem_dom_of_core h hz), preForm_core h hz]
    · rw [hζ.core_supp z hz]; exact if_neg hz
  by_cases hp : a.1 (nodeOf x) ≠ 0 ∧ p.1 ∈ Icc 0 (HolAtlas.lenAt a.1 x)
  · obtain ⟨h0, hp⟩ := hp
    have hR := HolAtlas.four_lt_lenAt a.2 h0
    have key : ∀ (y : nodalPts X) (q : ℝ × ℝ), a.1 (nodeOf y) ≠ 0 → 0 ≤ q.1 →
        q.1 < HolAtlas.lenAt a.1 y → 𝒟.neckForm A β a (descForm JW ζ) y q = ζ.2 y q := by
      intro y q hy hq0 hq1
      have hy' := at_ne_zero_iff.2 hy
      rcases hq0.eq_or_lt with hq | hq
      · obtain ⟨-, h3, -⟩ := neckMap_zero (β := β) h hβ hy q.2
        have e : q = (0, q.2) := Prod.ext hq.symm rfl
        rw [e, neckForm_zero h hβ hy, hζ.boundary y hy, HolAtlas.formVal_apply,
          HolAtlas.formVal_apply, pullForm_descForm hζ (mem_dom_of_core h h3), preForm_core h h3]
      · have h2 : ‖a.toPlumbing.at' y‖ < ‖expPolar q‖ := by
          rw [at_eq_expPolar hy']; exact norm_expPolar_lt_iff.2 hq1
        have h3 : ‖expPolar q‖ < 1 := by
          rw [norm_expPolar, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
        have h4 := pt_mem_dom (𝒟 := 𝒟) h2 h3.le
        have h5 := pt_mem_disk (𝒟 := 𝒟) (x := y) h3.le h3
        have h6 := neckForm_eq_dsVal (A := A) (β := β) (Z := descForm JW ζ) hy' h4 h5
        rw [dsVal_descForm h hβ hζ hy' h4 h5, chart_pt h3.le, comp_logE_expPolar (hζ.periodic y),
          comp_logE_expPolar (neckForm_periodic y)] at h6
        exact h6
    rw [readForm_neck h0 hp]
    rcases hp.2.lt_or_eq with h2 | h2
    · exact key x p h0 hp.1 h2
    · have h3 := neckForm_symm (𝒟 := 𝒟) (A := A) (β := β) (Z := descForm JW ζ) h0
        (p := p) (by linarith) hp.2
      rw [key (partner x) _ (by rwa [nodeOf_partner]) (sub_nonneg.2 hp.2) (by
        rw [HolAtlas.lenAt_partner]; simp only; linarith), hζ.symm x h0 p hp] at h3
      exact (neg_injective h3).symm
  · rw [hζ.neck_supp x p hp]; exact if_neg hp

include h hβ in
/-- The glued map of a smooth map in the charts of the atlas is smooth. -/
theorem contMDiff_gluedMap_of (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (𝒟.gluedMap a.toPlumbing β A.neckQ u) :=
  contMDiff_gluedMap hβ h.glueCharts (longNecks_toPlumbing a) hu

/-- **The `(0,1)`-forms over the noded surface `S_a` along the glued map**, continuous off the
remaining nodal points, are the pairs of a form over the core and of values on `∂_s` on the necks
which fit together. -/
def gluedFormsEquiv (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) :
    contForms JW (contMDiff_gluedMap_of h hβ hu) ≃ₗ[ℝ] A.gluedForms JJ a.1 where
  toFun Z := ⟨𝒟.readForm A β a Z.1, isGluedForm_readForm h hβ hJ hu Z.2⟩
  map_add' Z Z' := Subtype.ext (map_add (𝒟.readForm A β a) Z.1 Z'.1)
  map_smul' c Z := Subtype.ext (map_smul (𝒟.readForm A β a) c Z.1)
  invFun ζ := ⟨descForm JW ζ.1, isForm_descForm h hβ ζ.2 hJ hu⟩
  left_inv Z := Subtype.ext (descForm_readForm h hβ hJ hu Z.2)
  right_inv ζ := Subtype.ext (readForm_descForm h hβ ζ.2)

end Read

/-! ## 4. The hat gluing onto the forms over `S_a` -/

section Glue

variable {σ : ℝ} {T : Set X.S} (h : 𝒟.IsGluingData A) (hβ : IsCutoff β) (hD : A.DeepNecks σ T)
  (hs : HolAtlas.SmallFor σ a.1) (hJ : FitsAlong JJ _ JW)
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hS : A.IsSeparated)

variable (JW) in
/-- **The hat glued form** `⊕̂_a ξ` along the glued map over `S_a`. -/
def glueForm (ξ : Form E X) : 𝒟.Glued a.toPlumbing → E2 →L[ℝ] E :=
  descForm JW (A.hatTotalGlue β a.1 ξ)

/-- **The hat gluing `⊕̂_a` as a linear bijection** from the continuous `(0,1)`-forms `ξ` along `u`
with `ρ_a ξ = ξ` onto the continuous `(0,1)`-forms along the glued map over the noded surface
`S_a`. -/
def glueFormEquiv : HolAtlas.fixedForms JJ h.disjointNecks hD hs hβ hu ≃ₗ[ℝ]
    contForms JW (contMDiff_gluedMap_of h hβ hu) :=
  (HolAtlas.hatTotalGlueEquiv JJ h.disjointNecks hD hs hβ hu hS).trans
    (gluedFormsEquiv h hβ hJ hu).symm

lemma glueFormEquiv_apply (ξ : HolAtlas.fixedForms JJ h.disjointNecks hD hs hβ hu) :
    (glueFormEquiv h hβ hD hs hJ hu hS ξ).1 = glueForm JW ξ.1 := rfl

variable {ξ : Form E X}

include h hβ hu hS in
/-- **On the core** `⊕̂_a ξ` is `ξ`. -/
theorem glueForm_core (hξ : IsForm JJ ξ) (hp : p ∈ A.glueCore a.1) (v : E2) :
    glueForm JW ξ (𝒟.proj a.toPlumbing p) ((𝒟.plumb a.toPlumbing).dproj p v) = ξ p v := by
  have h1 := pullForm_descForm (JW := JW)
    (HolAtlas.isGluedForm_hatTotalGlue hβ h.disjointNecks a.2 hu hS hξ) (mem_dom_of_core h hp)
  rw [preForm_core h hp, HolAtlas.hatTotalGlue_core hp] at h1
  exact congrArg (fun L : E2 →L[ℝ] E => L v) h1

include h hβ hu hS in
/-- **On a neck** the value of `⊕̂_a ξ` on `∂_s` is `β ξ(p)(∂_s) - (1 - β) ξ(q)(∂_s)` at the point
given by the identified points `p`, `q`, read in the chart of `Q` at the nodal value, with the
vectors `∂_s` in the positive polar coordinates at `x` and at its partner. -/
theorem glueForm_neck (hξ : IsForm JJ ξ) (hr : 𝒟.RelAt a.toPlumbing x p q) :
    𝒟.neckForm A β a (glueForm JW ξ) x (logE (𝒟.chart x p)) =
      weight β (a.toPlumbing.at' x) (𝒟.chart x p) • A.nval ξ x p +
        (1 - weight β (a.toPlumbing.at' x) (𝒟.chart x p)) • -A.nval ξ (partner x) q := by
  rw [neckForm_eq_dsVal hr.1 hr.mem_dom hr.2.1, glueForm, dsVal_descForm h hβ
    (HolAtlas.isGluedForm_hatTotalGlue hβ h.disjointNecks a.2 hu hS hξ) hr.1 hr.mem_dom hr.2.1,
    hr.hatTotalGlue_read h]

include h hβ hD hs hJ hu hS in
/-- **The levels**: for `ρ_a ξ = ξ` the form `⊕̂_a ξ` is of class `H^k_loc` off the remaining nodal
points of `S_a` and of class `(k, δ)` at them if and only if `ξ` is of class `(k, δ)`. -/
theorem formClass_glueForm_iff (hδ : 0 ≤ δ)
    (hξ : ξ ∈ HolAtlas.fixedForms JJ h.disjointNecks hD hs hβ hu) :
    FormClass (X := 𝒟.glue a X.j agreesOn_j) (𝒟.gluedMap a.toPlumbing β A.neckQ u) k δ
      (glueForm JW ξ) ↔ FormClass u k δ ξ := by
  rw [glueForm, formClass_descForm_iff h hβ (HolAtlas.isGluedForm_hatTotalGlue hβ h.disjointNecks
    a.2 hu hS hξ.1) hJ hu, ← HolAtlas.formClass_iff_glued h hβ hD hs hu hS hδ hξ]

end Glue

end SmallDiskStructure

end GWMemoir.General
