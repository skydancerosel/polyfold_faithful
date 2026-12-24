import GWMemoir.General.FilledCRSectionFiller

/-!
# The Cauchy–Riemann section in the lifted family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, (3.9), and §4.1, (4.1)–(4.4).

The lifted family of a good uniformizing family assigns to `(a, v, η, ξ)` the form
`Ξ(a, v, η, ξ) = Γ[⊕_a exp_u(η), ⊕_a u] ∘ ⊕̂_a(ξ) ∘ δ(a, v)` along the map `⊕_a exp_u(η)` over the noded surface
`(S_a, j(a, v))`.  The Cauchy–Riemann section assigns to this map the form
`∂̄_{J, j(a,v)}(⊕_a exp_u(η)) = ½ [T(⊕_a exp_u η) + J ∘ T(⊕_a exp_u η) ∘ j(a, v)]`.  The element `ξ = f(a, v, η)` with
`⊕̂_a f = Γ⁻¹ ∘ ∂̄_{J, j(a,v)}(⊕_a exp_u(η)) ∘ δ⁻¹` and `⊖̂_a f = 0` is its principal part in the coordinates of the
lifted family.

* `SmallDiskStructure.chart_gluedMap_neckPt`, `SmallDiskStructure.rd_glueSection_neckPt`: the readings
  of `⊕_a u` and `⊕_a η` on the necks are `HolAtlas.glueU` and `HolAtlas.glueH`;
* **`SmallDiskStructure.liftedForm_eq_dbarStr`**: if `⊕̂_a ξ` is the Cauchy–Riemann section over `S_a`, then
  `Ξ(a, v, η, ξ) = ∂̄_{J, j(a,v)}(⊕_a exp_u(η))` off the nodal points;
* `stableCR`: the form `∂̄_J u` of a stable map, `0` at the nodal points;
* **`GoodData.liftForm_fill`**: over the set `O` of the parameters of a good family
  `Ξ(a, v, η, f̂(a, v, η)) = ∂̄_J(α_{(a, v, η)})`; **`GoodData.eq_fill_of_liftForm`**: this and `ρ_a ξ = ξ`
  determine `ξ = f̂(a, v, η)`;
* **`GoodData.isFilledVersion_of_liftForm`**: `f̂` is a filled version of the principal part of `∂̄_J` in the
  coordinates of the lifted family.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff βa glTwist)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {X : NodalSurface n} {u : X.S → Q}

namespace SmallDiskStructure

open HolAtlas (rd rdInv rd_rdInv rdInv_rd)
open GWMemoir.P1soHolChart

variable {𝒟 : SmallDiskStructure X} {A : HolAtlas (E := E) X u} {β : ℝ → ℝ} {a : GluingPar X}
  {κ : AlmostComplexStructure E2 X.S} {J : AlmostComplexStructure E Q}
  {L : LocalAddition E Q} {η : Section E X} {ξ : Form E X} {p : X.S} {x : nodalPts X}
  (h : 𝒟.IsGluingData A) (hβ : IsCutoff β)

/-! ## 1. The readings on the necks -/

include h in
/-- The points of the neck at `x` in polar coordinates. -/
lemma neckPt_mem_neck (h0 : a.toPlumbing.at' x ≠ 0) {q : ℝ × ℝ} (h1 : 0 < q.1)
    (h2 : q.1 < HolAtlas.lenAt a.1 x) : A.neckPt x q ∈ 𝒟.disk x 1 ∧
      A.neckPt x q ∈ 𝒟.dom a.toPlumbing ∧ 𝒟.chart x (A.neckPt x q) = expPolar q := by
  have hn : ‖expPolar q‖ < 1 := by
    rw [norm_expPolar, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have hl : ‖a.toPlumbing.at' x‖ < ‖expPolar q‖ := by
    rw [at_eq_expPolar h0]; exact norm_expPolar_lt_iff.2 h2
  rw [h.neckPt_eq]
  exact ⟨pt_mem_disk hn.le hn, pt_mem_dom hl hn.le, chart_pt hn.le⟩

include h hβ in
/-- **`⊕_a u` on a neck**, read in the chart of `Q`. -/
theorem chart_gluedMap_neckPt (h0 : a.toPlumbing.at' x ≠ 0) {q : ℝ × ℝ} (h1 : 0 < q.1)
    (h2 : q.1 < HolAtlas.lenAt a.1 x) :
    A.neckQ x (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing (A.neckPt x q))) =
      A.glueU β a.1 x q := by
  obtain ⟨hd, hp, hc⟩ := neckPt_mem_neck h h0 h1 h2
  have hr := relAt_of_mem_dom hp h0 hd
  set p := A.neckPt x q
  rw [gluedMap_proj hβ h.glueCharts hp, preGlue_of_mem h0 hd,
    (A.neckQ x).right_inv (by rw [h.onto]; trivial)]
  have e1 : A.neckPt x (logE (𝒟.chart x p)) = p := by
    rw [h.neckPt_eq, expPolar_logE hr.chart_ne_zero, pt_chart hr.2.1.1]
  have e2 : A.neckPt (partner x) (HolAtlas.lenAt a.1 x - (logE (𝒟.chart x p)).1,
      glTwist (a.1 (nodeOf x)) - (logE (𝒟.chart x p)).2) = 𝒟.trans a.toPlumbing x p := by
    rw [h.neckPt_eq, hr.expPolar_reflect, pt_chart hr.2.2.1.1]
  have e3 : A.glueU β a.1 x (logE (𝒟.chart x p)) = A.glueU β a.1 x q := by
    rw [hc]; exact comp_logE_expPolar (HolAtlas.glueU_periodic x) q
  rw [← e3, HolAtlas.glueU, glueVal, weight_eq_βa β h0 hr.chart_ne_zero, HolAtlas.neckU,
    HolAtlas.neckU, e1, e2, neckQ_partner]

include h hβ in
/-- **`⊕_a η` on a neck**, read in the chart of `Q`. -/
theorem rd_glueSection_neckPt (hu : Continuous u) (hη : IsContSection u η)
    (hm : IsMatchingSection X η) (h0 : a.toPlumbing.at' x ≠ 0) {q : ℝ × ℝ} (h1 : 0 < q.1)
    (h2 : q.1 < HolAtlas.lenAt a.1 x) :
    rd (A.neckQ x) (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing (A.neckPt x q)))
      (𝒟.glueSection A β a η (𝒟.proj a.toPlumbing (A.neckPt x q))) = A.glueH β a.1 η x q := by
  obtain ⟨hd, hp, hc⟩ := neckPt_mem_neck h h0 h1 h2
  have hr := relAt_of_mem_dom hp h0 hd
  rw [glueSection, rd_descSec h hβ (HolAtlas.isGluedSection_totalGlue hβ h.disjointNecks a.2 hu hη
    hm) h0 hp hd, HolAtlas.totalGlue_neck (at_ne_zero_iff.1 h0) hr.logE_mem, hc]
  exact comp_logE_expPolar (HolAtlas.glueH_periodic η x) q

/-- The differential of `exp(U, H)` read in polar coordinates at a nodal point. -/
lemma dAt_neckPt {w : X.S → Q} {U H : ℝ × ℝ → E} {q : ℝ × ℝ} (hq : 0 ≤ q.1)
    (hw : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) w (A.neckPt x q))
    (hU : DifferentiableAt ℝ U q) (hH : DifferentiableAt ℝ H q)
    (hd : (U q, H q) ∈ exDom L (A.neckQ x))
    (he : ∀ᶠ q' in 𝓝 q, w (A.neckPt x q') = L.ex (tvec (A.neckQ x) (U q', H q'))) (v : ℝ × ℝ) :
    (dAt w (A.neckPt x q) : E2 →L[ℝ] E)
        (Dsymm (A.neck x) (expPolar q) ((expPolar q • areaPLin) v)) =
      dexAt L (A.neckQ x) (U q, H q) (fderiv ℝ U q v, fderiv ℝ H q v) := by
  have ht := A.mem_neck_target (x := x) hq
  have a1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) expPolar q :=
    (areaP_hasFDerivAt_expPolar q).differentiableAt.mdifferentiableAt
  have a2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (A.neck x).symm (expPolar q) :=
    (A.neck_hol x).mdiff_symm ht
  have a3 := dAt_comp (g := w) (f := fun q => (A.neck x).symm (expPolar q)) hw (a2.comp q a1)
  have a4 := dAt_comp (g := (A.neck x).symm) (f := expPolar) a2 a1
  have b1 : HasFDerivAt (fun q => (U q, H q)) ((fderiv ℝ U q).prod (fderiv ℝ H q)) q :=
    hU.hasFDerivAt.prodMk hH.hasFDerivAt
  have b2 := dAt_comp (g := fun p => L.ex (tvec (A.neckQ x) p)) (f := fun q => (U q, H q)) (x := q)
    ((contMDiffAt_exvec (A.neckQ_mem x) hd).mdifferentiableAt (by simp))
    b1.differentiableAt.mdifferentiableAt
  have c : (dAt (fun q => w (A.neckPt x q)) q : ℝ × ℝ →L[ℝ] E) =
      dAt (fun q => L.ex (tvec (A.neckQ x) (U q, H q))) q := dAt_congr he
  have c1 : (dAt (fun q => w (A.neckPt x q)) q : ℝ × ℝ →L[ℝ] E) =
      (dAt w (A.neckPt x q) : E2 →L[ℝ] E).comp
        ((dAt (A.neck x).symm (expPolar q) : ℂ →L[ℝ] E2).comp
          (dAt expPolar q : ℝ × ℝ →L[ℝ] ℂ)) := by rw [← a4]; exact a3
  have c2 : (dAt expPolar q : ℝ × ℝ →L[ℝ] ℂ) = expPolar q • areaPLin := by
    rw [dAt_eq_fderiv]; exact (areaP_hasFDerivAt_expPolar q).fderiv
  have c3 : (dAt (fun q => (U q, H q)) q : ℝ × ℝ →L[ℝ] E × E) =
      (fderiv ℝ U q).prod (fderiv ℝ H q) := by rw [dAt_eq_fderiv]; exact b1.fderiv
  rw [c1, b2, c2, c3] at c
  exact congrArg (fun T : ℝ × ℝ →L[ℝ] E => T v) c

/-- `Γ` applied to the reading of the section: `Γ (Tψ⁻¹ crTot) = ½ (T(exp)(P) + J T(exp)(P'))`. -/
lemma transport_crTot {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    {q : Q} (hq : q ∈ ψ.source) {v b : E} (hv : (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ transportUnits L J)
    (hb : rd ψ q v = b) (P P' : E × E) :
    L.transport J q v (rdInv ψ q (crTot J L ψ ((ψ q, b), P, P'))) =
      (1 / 2 : ℝ) • (dexAt L ψ (ψ q, b) P + J.J (L.ex ⟨q, v⟩) (dexAt L ψ (ψ q, b) P')) := by
  subst hb
  have ht : tvec ψ (ψ q, rd ψ q v) = (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) := tvec_read hψ hq v
  have hΓ : ∀ (t : TangentBundle 𝓘(ℝ, E) Q), t = ⟨q, v⟩ → ∀ b : E,
      Ring.inverse (L.transport J t.proj t.2) b = Ring.inverse (L.transport J q v) b := by
    rintro _ rfl b; rfl
  have hJ : ∀ (t : TangentBundle 𝓘(ℝ, E) Q), t = ⟨q, v⟩ → ∀ b : E,
      J.J (L.ex t) b = J.J (L.ex ⟨q, v⟩) b := by rintro _ rfl b; rfl
  have hs : ψ.symm (ψ q) = q := ψ.left_inv hq
  have h1 : crFst J L ψ (ψ q, rd ψ q v) P = (1 / 2 : ℝ) • rd ψ (ψ.symm (ψ q))
      (Ring.inverse (L.transport J (tvec ψ (ψ q, rd ψ q v)).proj (tvec ψ (ψ q, rd ψ q v)).2)
        (dexAt L ψ (ψ q, rd ψ q v) P)) := rfl
  have h2 : crSnd J L ψ (ψ q, rd ψ q v) P' = (1 / 2 : ℝ) • rd ψ (ψ.symm (ψ q))
      (Ring.inverse (L.transport J (tvec ψ (ψ q, rd ψ q v)).proj (tvec ψ (ψ q, rd ψ q v)).2)
        (J.J (L.ex (tvec ψ (ψ q, rd ψ q v))) (dexAt L ψ (ψ q, rd ψ q v) P'))) := rfl
  have hu : ∀ b, L.transport J q v (Ring.inverse (L.transport J q v) b) = b := fun b =>
    congrArg (fun T : E →L[ℝ] E => T b) (Ring.mul_inverse_cancel _ hv.2)
  rw [crTot, h1, h2, hΓ _ ht, hΓ _ ht, hJ _ ht, hs, ← smul_add, ← map_add, map_smul, rdInv_rd hψ hq,
    map_smul, map_add, hu, hu]

/-! ## 2. The form `Ξ` of the Cauchy–Riemann section -/

section Main

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hun : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
  {d : ℝ} (hd : 0 < d) (hd' : d < 2 * π) (hη : SecClass 3 d u η) (hm : IsMatchingSection X η)
  (hS : A.IsSeparated) (hκ : 𝒟.AgreesOn κ) (hL : 𝒟.SmallOnDisks L A.neckQ u η)
  (hO : InDomain L u η) (hadm : A.CRAdmissible J L β a.1 κ η)

include h hβ hu hd hd' hη hκ hL hO in
/-- `⊕_a exp_u(η)` is differentiable off the nodal points. -/
lemma mdifferentiableAt_gluedMap_expMap (hp : p ∈ 𝒟.dom a.toPlumbing) (hn : p ∉ nodalPts X) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (𝒟.gluedMap a.toPlumbing β A.neckQ (expMap L u η))
      (𝒟.proj a.toPlumbing p) := by
  have h1 : MapClass (E := E) 3 d (expMap L u η) :=
    mapClass_expMap le_rfl (MapClass.of_contMDiff hu le_rfl hd.le hd') hη hO
  have h2 := (mapClass_gluedMap hκ hβ (glueCharts_expMap hL) (longNecks_toPlumbing a) le_rfl
    h1).punctAdm le_rfl hd hd'.le
  refine (h2.contMDiffAt _ fun h' => ?_).mdifferentiableAt (by simp)
  obtain ⟨y, h0, hy⟩ := (mem_nodalPts_glueC hκ).1 (mem_nodalFinset.1 h')
  exact hn ((proj_nodal_eq_iff h0 hp).1 hy ▸ y.2)

include h hβ hu hd hd' hη hm hκ hL hO in
/-- **On `S°` the Cauchy–Riemann form over `(S_a, j(a, v))`** is that of the map `⊕_a exp_u(η)` read on `S°`. -/
lemma dbarStr_proj (hp : p ∈ 𝒟.dom a.toPlumbing) (hn : p ∉ nodalPts X) (v : E2) :
    dbarStr (X := 𝒟.glue a κ hκ) J (gluedJ hκ) (𝒟.gluedMap a.toPlumbing β A.neckQ (expMap L u η))
        (𝒟.proj a.toPlumbing p) ((𝒟.plumb a.toPlumbing).dproj p v) =
      dbarStr J κ (fun p => 𝒟.gluedMap a.toPlumbing β A.neckQ (expMap L u η)
        (𝒟.proj a.toPlumbing p)) p v := by
  set W := 𝒟.gluedMap a.toPlumbing β A.neckQ (expMap L u η)
  have h1 : ∀ v, (dAt W (𝒟.proj a.toPlumbing p) : E2 →L[ℝ] E) ((𝒟.plumb a.toPlumbing).dproj p v) =
      (dAt (fun p => W (𝒟.proj a.toPlumbing p)) p : E2 →L[ℝ] E) v := fun v =>
    (congrArg (fun T : E2 →L[ℝ] E => T v) (dAt_comp (g := W) (f := 𝒟.proj a.toPlumbing)
      (mdifferentiableAt_gluedMap_expMap h hβ hu hd hd' hη hκ hL hO hp hn)
      (GluingRel.mdifferentiableAt_proj (G := 𝒟.plumb a.toPlumbing) hp))).symm
  have e1 : dbarStr (X := 𝒟.glue a κ hκ) J (gluedJ hκ) W (𝒟.proj a.toPlumbing p)
      ((𝒟.plumb a.toPlumbing).dproj p v) = (1 / 2 : ℝ) •
        ((dAt W (𝒟.proj a.toPlumbing p) : E2 →L[ℝ] E) ((𝒟.plumb a.toPlumbing).dproj p v) +
          J.J (W (𝒟.proj a.toPlumbing p)) ((dAt W (𝒟.proj a.toPlumbing p) : E2 →L[ℝ] E)
            ((gluedJ hκ).J (𝒟.proj a.toPlumbing p) ((𝒟.plumb a.toPlumbing).dproj p v)))) := rfl
  rw [e1, ← proj_holo hκ hp, h1, h1]
  rfl

include h hβ hL in
/-- Near the points of the core `⊕_a exp_u(η)` is `exp_u(η)`. -/
lemma gluedMap_expMap_eventuallyEq (hc : p ∈ A.glueCore a.1) :
    (fun p => 𝒟.gluedMap a.toPlumbing β A.neckQ (expMap L u η) (𝒟.proj a.toPlumbing p)) =ᶠ[𝓝 p]
      expMap L u η := by
  filter_upwards [eventually_near (mem_dom_of_core h hc)
    ((HolAtlas.mem_glueCore_iff_disk h).1 hc)] with p' hp'
  rw [gluedMap_proj hβ (glueCharts_expMap hL) hp'.1]
  refine preGlue_eq_self hβ (glueCharts_expMap hL) fun x h0 hx => ?_
  rw [radius_at h0, radius_eq_logE (relAt_of_mem_dom hp'.1 h0 hx).chart_ne_zero]
  exact hp'.2 x h0 hx

/-- The values at `p` of the form `Ξ` read on `S°`. -/
lemma liftedForm_proj (hp : p ∈ 𝒟.dom a.toPlumbing) (v : E2) :
    liftedForm J L h hβ hu hκ η ξ (𝒟.proj a.toPlumbing p) ((𝒟.plumb a.toPlumbing).dproj p v) =
      L.transport J (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p))
        (𝒟.glueSection (E := E) A β a η (𝒟.proj a.toPlumbing p))
        (𝒟.pullForm a.toPlumbing (glueForm (ComplexAlong.of (X := 𝒟.glue a X.j agreesOn_j) J
          (contMDiff_gluedMap_of h hβ hu)) ξ) p (shiftJ X.j κ p v)) := by
  have h3 := liftedForm_apply (J := J) (L := L) (η := η) (ξ := ξ) h hβ hu hκ
    (𝒟.proj a.toPlumbing p) ((𝒟.plumb a.toPlumbing).dproj p v)
  rw [glueFormShift, shiftForm_apply, shiftJ_proj hκ hp] at h3
  exact h3

include hun hd hd' hη hm hS hL hO hadm in
/-- **The Cauchy–Riemann section in the lifted family**: if `⊕̂_a ξ` is the Cauchy–Riemann section over `S_a`
of `HolAtlas.gluedCR`, then `Ξ(a, v, η, ξ) = ∂̄_{J, j(a,v)}(⊕_a exp_u(η))` at the points off the nodal points. -/
theorem liftedForm_eq_dbarStr (hξ : A.hatTotalGlue β a.1 ξ = A.gluedCR J L β a.1 κ η)
    (hp : p ∈ 𝒟.dom a.toPlumbing) (hn : p ∉ nodalPts X) :
    liftedForm J L h hβ hu hκ η ξ (𝒟.proj a.toPlumbing p) =
      dbarStr (X := 𝒟.glue a κ hκ) J (gluedJ hκ)
        (𝒟.gluedMap a.toPlumbing β A.neckQ (expMap L u η)) (𝒟.proj a.toPlumbing p) := by
  have ha : ∀ n, ‖a.1 n‖ < 1 / 2 := a.2
  have hcs : IsContSection u η := hη.isContSection le_rfl hu.continuous
  have hg := HolAtlas.isGluedForm_gluedCR hu hun hd.le hd' hη hS h.disjointNecks hβ hβ.smooth ha
    hadm
  ext v
  obtain ⟨v, rfl⟩ := (GluingRel.mfderiv_proj_bijective (G := 𝒟.plumb a.toPlumbing) hp).2 v
  refine Eq.trans (liftedForm_proj h hβ hu hκ hp v)
    (Eq.trans ?_ (dbarStr_proj h hβ hu hd hd' hη hm hκ hL hO hp hn v).symm)
  have hpf : 𝒟.pullForm a.toPlumbing (glueForm (ComplexAlong.of (X := 𝒟.glue a X.j agreesOn_j) J
      (contMDiff_gluedMap_of h hβ hu)) ξ) p = preForm (ComplexAlong.of (X := 𝒟.glue a X.j agreesOn_j) J
      (contMDiff_gluedMap_of h hβ hu)) (A.gluedCR J L β a.1 κ η) p := by
    rw [glueForm, hξ]; exact pullForm_descForm hg hp
  rw [hpf]
  rcases core_or_disk (a := a) h p with hc | ⟨x, h0, hx⟩
  · -- on the core
    have hv := vec_glueSection_core h hβ hu hcs hm hc
    rw [transport_congr hv, preForm_core h hc]
    have e1 : (A.gluedCR J L β a.1 κ η).1 p = crSection u J L κ η p := if_pos hc
    have hd1 : shiftJ X.j κ p v = deltaMap X κ p v := rfl
    have hev := gluedMap_expMap_eventuallyEq h hβ hL hc
    have e2 : dbarStr J κ (fun p => 𝒟.gluedMap a.toPlumbing β A.neckQ (expMap L u η)
        (𝒟.proj a.toPlumbing p)) p = dbarStr J κ (expMap L u η) p := by
      have e3 : 𝒟.gluedMap a.toPlumbing β A.neckQ (expMap L u η) (𝒟.proj a.toPlumbing p) =
        expMap L u η p := hev.self_of_nhds
      rw [dbarStr, dbarStr, dAt_congr hev, e3]
    have hi1 : ∀ b, L.transport J (u p) (η p) (Ring.inverse (L.transport J (u p) (η p)) b) = b :=
      fun b => congrArg (fun T : E →L[ℝ] E => T b) (Ring.mul_inverse_cancel _ (hadm.transport p).2)
    have hi2 : ∀ b, Ring.inverse (deltaMap X κ p) (deltaMap X κ p b) = b := fun b =>
      congrArg (fun T : E2 →L[ℝ] E2 => T b) (Ring.inverse_mul_cancel _ (hadm.str p))
    rw [e1, hd1, crSection_off hn, e2]
    refine (hi1 _).trans ?_
    exact congrArg (dbarStr J κ (expMap L u η) p) (hi2 v)
  · -- on the necks
    have hr := relAt_of_mem_dom hp h0 hx
    have hne := hr.chart_ne_zero
    have h1 := hr.logE_pos
    have h2 := hr.logE_lt
    set q := logE (𝒟.chart x p) with hq
    have hpq : A.neckPt x q = p := by rw [h.neckPt_eq, expPolar_logE hne, pt_chart hx.1]
    have hqe : expPolar q = 𝒟.chart x p := expPolar_logE hne
    have hx0 : a.1 (nodeOf x) ≠ 0 := at_ne_zero_iff.1 h0
    have hκp : κ.J p = X.j.J p := hκ x p (disk_subset_cdisk _ _ hx)
    have hsrc := gluedMap_mem_source h hβ h0 hp hx
    set w : X.S → Q := fun p => 𝒟.gluedMap a.toPlumbing β A.neckQ (expMap L u η)
      (𝒟.proj a.toPlumbing p) with hw
    set y := 𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p) with hy
    set b : E := 𝒟.glueSection (E := E) A β a η (𝒟.proj a.toPlumbing p) with hb
    have hyU : A.neckQ x y = A.glueU β a.1 x q := by
      have := chart_gluedMap_neckPt (u := u) h hβ h0 h1 h2; rwa [hpq] at this
    have hbH : rd (A.neckQ x) y b = A.glueH β a.1 η x q := by
      have := rd_glueSection_neckPt h hβ hu.continuous hcs hm h0 h1 h2; rwa [hpq] at this
    have hwy : ∀ z, 𝒟.gluedMap a.toPlumbing β A.neckQ (expMap L u η) z =
        L.ex ⟨𝒟.gluedMap a.toPlumbing β A.neckQ u z, 𝒟.glueSection (E := E) A β a η z⟩ :=
      gluedMap_expMap_eq h hβ hu.continuous hcs hm hL
    have hwp : w p = L.ex ⟨y, b⟩ := hwy _
    obtain ⟨hdom, hcr⟩ := hadm.neck x hx0 q ⟨h1.le, h2.le⟩
    have hyb : (⟨y, b⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ transportUnits L J := by
      have := hcr.2
      rwa [← hyU, ← hbH, tvec_read (A.neckQ_mem x) hsrc] at this
    -- the differential of the glued map
    have hwd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) w (A.neckPt x q) := by
      rw [hpq]
      exact (mdifferentiableAt_gluedMap_expMap h hβ hu hd hd' hη hκ hL hO hp hn).comp p
        (GluingRel.mdifferentiableAt_proj (G := 𝒟.plumb a.toPlumbing) hp)
    have hD := dAt_neckPt (A := A) (L := L) (w := w) (U := A.glueU β a.1 x) (H := A.glueH β a.1 η x)
      h1.le hwd ((HolAtlas.contDiffAt_glueU hu hβ.smooth ⟨h1.le, h2.le⟩).differentiableAt (by simp))
      ((HolAtlas.contDiffAt_glueH hu hd.le hd' hη hS hβ.smooth ⟨h1.le, h2.le⟩).differentiableAt
        (by simp)) hdom (by
          filter_upwards [continuousAt_const.eventually_lt continuousAt_fst h1,
            continuousAt_fst.eventually_lt continuousAt_const h2] with q' h1' h2'
          have hs' := gluedMap_mem_source h hβ h0 (neckPt_mem_neck h h0 h1' h2').2.1
            (neckPt_mem_neck h h0 h1' h2').1
          have e1 := chart_gluedMap_neckPt (u := u) h hβ h0 h1' h2'
          have e2 := rd_glueSection_neckPt h hβ hu.continuous hcs hm h0 h1' h2'
          change 𝒟.gluedMap a.toPlumbing β A.neckQ (expMap L u η) _ = _
          rw [← e1, ← e2, tvec_read (A.neckQ_mem x) hs']
          exact hwy _)
    rw [hpq, hqe, h.neck] at hD
    -- the vector `∂_s`
    set c : ℂ := -2 * π * 𝒟.chart x p with hcdef
    have hc0 : c ≠ 0 := mul_ne_zero neg_two_pi_ne_zero hne
    set v₀ : E2 := Dsymm (𝒟.chart x) (𝒟.chart x p) c with hv₀
    have ht := (𝒟.chart x).map_source hx.1
    have hs : (𝒟.chart x).symm (𝒟.chart x p) = p := (𝒟.chart x).left_inv hx.1
    have hv₀' : Dsymm (𝒟.chart x) (𝒟.chart x p) (Complex.I * c) = X.j.J p v₀ := by
      have := (𝒟.hol x).Dsymm_I ht c; rwa [hs] at this
    have k1 : (𝒟.chart x p • areaPLin) (1, 0) = c := by
      simp [hcdef, areaPLin_apply]; ring
    have k2 : (𝒟.chart x p • areaPLin) (0, 1) = Complex.I * c := by
      simp [hcdef, areaPLin_apply]; ring
    have hD1 := hD (1, 0)
    have hD2 := hD (0, 1)
    rw [k1] at hD1
    rw [k2, hv₀'] at hD2
    -- the coordinate of `v`
    set ζ : ℂ := c⁻¹ * X.areaMD (𝒟.chart x) p v with hζ
    have hvζ : v = ζ.re • v₀ + ζ.im • X.j.J p v₀ := by
      have e1 := (𝒟.hol x).Dsymm_D ht v
      rw [hs] at e1
      have e2 : X.areaMD (𝒟.chart x) p v = ζ.re • c + ζ.im • (Complex.I * c) := by
        have : X.areaMD (𝒟.chart x) p v = ζ * c := by
          rw [hζ, mul_comm, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
        rw [this]
        conv_lhs => rw [← Complex.re_add_im ζ]
        simp only [Complex.real_smul]; ring
      rw [← hv₀', hv₀, ← map_smul, ← map_smul, ← map_add, ← e2]; exact e1.symm
    have hδ : shiftJ X.j κ p v = v := by
      have e1 : shiftJ X.j κ p v = deltaMap X κ p v := rfl
      rw [e1, deltaMap_eq_one hκp]; rfl
    set e : E := rdInv (A.neckQ x) y (A.crNeck J L β a.1 η x q) with he
    have hpre : preForm (ComplexAlong.of (X := 𝒟.glue a X.j agreesOn_j) J
        (contMDiff_gluedMap_of h hβ hu)) (A.gluedCR J L β a.1 κ η) p v =
        ζ.re • e - ζ.im • J.J y e := by
      rw [preForm_of_mem h0 hx, antiExt_apply, cmat_apply]
      have : (A.gluedCR J L β a.1 κ η).2 x (logE (𝒟.chart x p)) = A.crNeck J L β a.1 η x q :=
        if_pos ⟨hx0, h1.le, h2.le⟩
      rw [this]; rfl
    have hΓe : L.transport J y b e = dbarStr J κ w p v₀ := by
      have e1 : dbarStr J κ w p v₀ = (1 / 2 : ℝ) • ((dAt w p : E2 →L[ℝ] E) v₀ +
        J.J (w p) ((dAt w p : E2 →L[ℝ] E) (κ.J p v₀))) := rfl
      rw [e1, hκp, hD1, hD2, he, HolAtlas.crNeck_eq_crTot hadm hx0 ⟨h1.le, h2.le⟩, ← hyU,
        transport_crTot (A.neckQ_mem x) hsrc hyb hbH, hwp]
    have hΓJ : ∀ e, L.transport J y b (J.J y e) = J.J (w p) (L.transport J y b e) := fun e => by
      rw [hwp]; exact congrArg (fun T : E →L[ℝ] E => T e) (L.transport_comp_J J y b)
    rw [hδ, hpre, map_sub, map_smul, map_smul, hΓJ, hΓe]
    have h5 := dbarStr_anti J κ w p v₀
    rw [hκp] at h5
    conv_rhs => rw [hvζ, map_add, map_smul, map_smul, h5]
    rw [smul_neg, sub_eq_add_neg]

end Main

end SmallDiskStructure

/-! ## 3. The section `∂̄_J` in the coordinates of a good family -/

variable {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

open Classical in
/-- **The Cauchy–Riemann section** at a stable map `(S, j, M, D, w)`: the form
`∂̄_{J, j}(w) = ½ (Tw + J ∘ Tw ∘ j)`, with the value `0` at the nodal points. -/
def stableCR {k : ℕ} {d : ℝ} (J : AlmostComplexStructure E Q) (α : StableMap om m k d) : Form E α.dom :=
  fun z => if z ∈ nodalPts α.dom then 0 else dbarStr J α.dom.j α.u z

lemma stableCR_node {k : ℕ} {d : ℝ} (α : StableMap om m k d) {z : α.dom.S}
    (hz : z ∈ nodalPts α.dom) : stableCR J α z = 0 := if_pos hz

lemma stableCR_off {k : ℕ} {d : ℝ} (α : StableMap om m k d) {z : α.dom.S}
    (hz : z ∉ nodalPts α.dom) : stableCR J α z = dbarStr J α.dom.j α.u z := if_neg hz

/-- Off the nodal points it is the form `∂̄_J` of `StableMap.dbar`. -/
theorem stableCR_eq_dbar {k : ℕ} {d : ℝ} (α : StableMap om m k d) {z : α.dom.S}
    (hz : z ∉ nodalPts α.dom) : stableCR J α z = α.dbar J z := stableCR_off α hz

namespace GoodData

variable {α : StableMap om m 3 (δ 0)} {D : GoodData α}
  {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (hT : SmallDiskStructure.TorusConstituents α.dom) (hU : D.IsShort J)

/-- **The Cauchy–Riemann section in the lifted family** (3.9): over the set `O` of the parameters
`Ξ(a, v, η, f̂(a, v, η)) = ∂̄_{J, j(a,v)}(⊕_a exp_u(η))`. -/
theorem liftForm_fill (q : D.params o hβ) :
    liftForm hT q (fill hβ hU q.1) = stableCR J (fam hT q) := by
  obtain ⟨h1, -⟩ := (D.mem_params_iff_fillDom o hβ).1 q.2
  have hw : fill hβ hU q.1 ∈ hatFibre J q 0 := mem_hatFibre_zero.2 (fill_mem_hatTotal hU q.2)
  funext z
  by_cases hz : z ∈ nodalPts (fam hT q).dom
  · refine Eq.trans ?_ (stableCR_node (J := J) _ hz).symm
    exact (liftFibre hT hU q ⟨_, hw⟩).2.2.1 z hz
  · refine Eq.trans ?_ (stableCR_off (J := J) _ hz).symm
    obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := D.𝒟.plumb (gl q).toPlumbing) z
    have hn : p ∉ nodalPts α.dom := fun hn => hz
      ((SmallDiskStructure.mem_nodalPts_glueC (agreesOn_str q)).2 ⟨⟨p, hn⟩, (SmallDiskStructure.nodal_mem_dom_iff ⟨p, hn⟩).1 hp, rfl⟩)
    have hξ : D.A.hatTotalGlue β (gl q).1 (D.formOf J (fill hβ hU q.1)) =
        D.A.gluedCR J D.L β (gl q).1 (str q) (D.secOf q.1) := by
      rw [formOf_fill hβ hU h1]
      exact HolAtlas.hatTotalGlue_filledCR D.centre.smooth D.centre.matching (D.centre.nonneg 0)
        (D.centre.lt 0) (D.centre.secClass_sec _) D.centre.sep D.isGluingData.disjointNecks hβ
        hβ.smooth (gl q).2 (crAdmissible hβ hU h1).2
    have key := SmallDiskStructure.liftedForm_eq_dbarStr D.isGluingData hβ D.centre.smooth
      D.centre.matching D.centre.pos (D.centre.lt 0) (D.centre.secClass_sec _) (D.isMatching_sec _)
      D.centre.sep (agreesOn_str q) (D.ψ_eq ▸ small_secOf q) (inDomain_secOf q)
      (crAdmissible hβ hU h1).2 hξ hp hn
    refine key.trans ?_
    have hu : (fam hT q).u = D.𝒟.gluedMap (gl q).toPlumbing β D.A.neckQ
        (expMap D.L α.u (D.secOf q.1)) := by
      funext ζ; exact (fam_u hT q ζ).trans (by rw [D.ψ_eq])
    rw [hu]; rfl

/-- **The principal part is determined by the lifted family**: an element `ξ` of the fibre of `K̂` over
`(a, v, η)` with `Ξ(a, v, η, ξ) = ∂̄_J(α_{(a, v, η)})` is `f̂(a, v, η)`. -/
theorem eq_fill_of_liftForm (q : D.params o hβ) {w : D.Fu J 0} (hw : (q.1, w) ∈ D.hatTotal J o hβ)
    (h : liftForm hT q w = stableCR J (fam hT q)) : w = fill hβ hU q.1 := by
  have hw' : fill hβ hU q.1 ∈ hatFibre J q 0 := mem_hatFibre_zero.2 (fill_mem_hatTotal hU q.2)
  exact congrArg Subtype.val ((liftFibre hT hU q).injective (a₁ := ⟨w, mem_hatFibre_zero.2 hw⟩)
    (a₂ := ⟨_, hw'⟩) (Subtype.ext (h.trans (liftForm_fill hT hU q).symm)))

/-- **Proposition 4.12**: `f̂` is a filled version of the principal part `f` of the Cauchy–Riemann section in
the coordinates of the lifted family, `Ξ(a, v, η, f(a, v, η)) = ∂̄_J(α_{(a, v, η)})`, `ρ_a f(a, v, η) = f(a, v, η)`. -/
theorem isFilledVersion_of_liftForm {f : D.ParSp 0 → D.Fu J 0}
    (hf : ∀ q : D.params o hβ, (q.1, f q.1) ∈ D.hatTotal J o hβ ∧
      liftForm hT q (f q.1) = stableCR J (fam hT q)) :
    IsFilledVersion (fillOpen_relOpen o hβ) (fillRetr_isStrongBundleRetraction o hβ)
      (zero_mem_fillOpen J o hβ) f (fill hβ hU) :=
  isFilledVersion_fill o hβ hU fun p hp => by
    rw [eq_fill_of_liftForm hT hU ⟨p, hp⟩ (hf ⟨p, hp⟩).1 (hf ⟨p, hp⟩).2]
    exact formOf_fill_of_mem hU hp

end GoodData

end GWMemoir.General
