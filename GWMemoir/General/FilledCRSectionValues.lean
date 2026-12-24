import GWMemoir.General.FilledCRSectionNeck
import GWMemoir.General.FilledCRSectionDiscs

/-!
# The filled section is a continuous form with sc-smooth values on the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 4.3: equations (4.4), (4.5) and
Propositions 4.20, 4.21 on the necks.

* `HolAtlas.NeckRange`: for every nodal point `x` a convex compact set `K_x` of pairs (point, vector)
  in the chart of `Q` at `u(x)`, on which `exp` stays in the chart and `Γ` is invertible;
* `HolAtlas.FillAdmissible`: the conditions on `(a, j', η)`: the parameters `a` are small, `Γ(exp_u η, u)`
  and `δ` are invertible, `j' = j` on the coordinate discs, and on these discs `(u, η)` takes values
  in `K_x`; `FillAdmissible.cr`: they imply `CRAdmissible`;
* **`HolAtlas.isForm_filledCR`**: `f̂(a, v, η)` is a continuous `(0,1)`-form;
* `HolAtlas.filledCR_disc`: on the discs of the atlas it is the section over `S`;
* `HolAtlas.formVal_filledCR_eq_neckFill`: its value on a neck, also at `a = 0`;
* **`HolAtlas.isScCyl_filledCR_neck`**: the value on a neck is sc-smooth.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff βa F3 glLength glTwist)

noncomputable section

namespace GWMemoir.General

private lemma cbdd_smoothTransition : saQJVA_CBdd Real.smoothTransition where
  smooth := Real.smoothTransition.contDiff
  bdd i := by
    cases i with
    | zero =>
      refine ⟨1, fun s => ?_⟩
      rw [iteratedDeriv_zero, abs_of_nonneg (Real.smoothTransition.nonneg s)]
      exact Real.smoothTransition.le_one s
    | succ i =>
      have hd : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
        ((contDiff_infty_iff_deriv (𝕜 := ℝ)).1 Real.smoothTransition.contDiff).2
      have hc : HasCompactSupport (deriv Real.smoothTransition) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
          fun s hs => ?_
        by_contra hn
        refine hs ?_
        rw [mem_Icc, not_and_or, not_le, not_le] at hn
        rcases hn with hn | hn
        · have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 0 := by
            filter_upwards [Iio_mem_nhds hn] with r hr using
              Real.smoothTransition.zero_of_nonpos (le_of_lt hr)
          rw [this.deriv_eq, deriv_const]
        · have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 1 := by
            filter_upwards [Ioi_mem_nhds hn] with r hr using
              Real.smoothTransition.one_of_one_le (le_of_lt hr)
          rw [this.deriv_eq, deriv_const]
      obtain ⟨C, hC⟩ := (saQJVCZ_cbdd_of_hcs hd hc).bdd i
      exact ⟨C, fun s => by rw [iteratedDeriv_succ']; exact hC s⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

namespace HolAtlas

variable (A : HolAtlas (E := E) X u) (J : AlmostComplexStructure E Q) (L : LocalAddition E Q)

/-! ## 1. The conditions -/

/-- **The ranges of the pairs (point, vector) at the nodal points.** -/
structure NeckRange (K : nodalPts X → Set (E × E)) : Prop where
  convex : ∀ x, Convex ℝ (K x)
  compact : ∀ x, IsCompact (K x)
  pair : ∀ x, K (partner x) = K x
  sub : ∀ x, K x ⊆ General.exDom L (A.neckQ x) ∩ crDom J L (A.neckQ x)

/-- **The conditions on `(a, j', η)`** under which the filled section is given by the formulas. -/
structure FillAdmissible (K : nodalPts X → Set (E × E)) (σ : ℝ) (a : X.nodes → ℂ)
    (j' : AlmostComplexStructure E2 X.S) (η : Section E X) : Prop where
  small : SmallFor σ a
  transport : ∀ z, vecAt u η z ∈ transportUnits L J
  str : ∀ z, IsUnit (deltaMap X j' z)
  str_neck : ∀ x, ∀ z ∈ A.deep x 0, j'.J z = X.j.J z
  neck : ∀ x, ∀ p : ℝ × ℝ, 0 ≤ p.1 → A.neckPair η x p ∈ K x

variable {A J L} {K : nodalPts X → Set (E × E)} {σ : ℝ} {β : ℝ → ℝ} {a : X.nodes → ℂ}
  {j' : AlmostComplexStructure E2 X.S} {η : Section E X}

lemma glueVal_prod (R ϑ : ℝ) {f g f' g' : ℝ × ℝ → E} (p : ℝ × ℝ) :
    glueVal β R ϑ (fun p => (f p, f' p)) (fun p => (g p, g' p)) p =
      (glueVal β R ϑ f g p, glueVal β R ϑ f' g' p) := by
  simp [glueVal]

lemma FillAdmissible.cr (hK : A.NeckRange J L K) (hβ : IsCutoff β)
    (h : A.FillAdmissible J L K σ a j' η) : A.CRAdmissible J L β a j' η where
  transport := h.transport
  str := h.str
  str_neck := h.str_neck
  neck x hx p hp := by
    have h1 := h.neck x p hp.1
    have h2 := h.neck (partner x) (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2)
      (sub_nonneg.2 hp.2)
    rw [hK.pair] at h2
    have h0 : 0 ≤ βa β (lenAt a x) p.1 := (hβ.mem _).1
    have h3 : βa β (lenAt a x) p.1 ≤ 1 := (hβ.mem _).2
    have h4 := hK.convex x h1 h2 h0 (sub_nonneg.2 h3) (by ring)
    refine hK.sub x ?_
    have e : ((A.glueU β a x p, A.glueH β a η x p) : E × E) = _ :=
      (glueVal_prod (β := β) (lenAt a x) (glTwist (a (nodeOf x))) (f := A.neckU x)
        (g := A.neckU (partner x)) (f' := A.nv η x) (g' := A.nv η (partner x)) p).symm
    rw [e]; exact h4

/-! ## 2. The filled section is a continuous form -/

section Form

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hm : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
  {d : ℝ} (hd : 0 ≤ d) (hd' : d < 2 * Real.pi) (hη : SecClass 3 d u η) (hS : A.IsSeparated)
  (hA : A.DisjointNecks) (hβ : IsCutoff β)

lemma antiVal_eventuallyEq (hβ : IsCutoff β) {R ϑ : ℝ} {M : E} {f g : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hp : R / 2 + 1 < p.1) : antiVal β R ϑ M f g =ᶠ[𝓝 p] fun q => -(f q - M) := by
  have : ∀ᶠ q : ℝ × ℝ in 𝓝 p, R / 2 + 1 < q.1 :=
    continuousAt_const.eventually_lt continuousAt_fst hp
  filter_upwards [this] with q hq
  rw [antiVal, Neck.βa_zero hβ hq.le, zero_smul, sub_zero, one_smul, zero_sub]

lemma contDiffAt_antiVal (hβ : ContDiff ℝ ∞ β) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {R ϑ : ℝ} {M : V} {f g : ℝ × ℝ → V} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 1 f p) (hg : ContDiffAt ℝ 1 g (R - p.1, ϑ - p.2)) :
    ContDiffAt ℝ 1 (antiVal β R ϑ M f g) p := by
  have h1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => βa β R p.1) p := by
    have : ContDiff ℝ ∞ (fun p : ℝ × ℝ => βa β R p.1) := by
      unfold Neck.βa; exact hβ.comp (contDiff_fst.sub contDiff_const)
    exact (this.of_le (by exact_mod_cast le_top)).contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => g (R - p.1, ϑ - p.2)) p :=
    ContDiffAt.comp p (f := fun p : ℝ × ℝ => (R - p.1, ϑ - p.2)) hg
      ((contDiffAt_const.sub contDiffAt_fst).prodMk (contDiffAt_const.sub contDiffAt_snd))
  exact (h1.smul (h2.sub contDiffAt_const)).sub
    ((contDiffAt_const.sub h1).smul (hf.sub contDiffAt_const))

include hu hd hd' hη hS hβ in
/-- `⊖_a η` is `C¹` on the cylinder of `x`, for `s > 0`. -/
lemma contDiffAt_antiGlue (ha : ∀ n, ‖a n‖ < 1 / 2) {x : nodalPts X} (hx : a (nodeOf x) ≠ 0)
    {p : ℝ × ℝ} (hp : 0 < p.1) : ContDiffAt ℝ 1 (A.antiGlue β a η x) p := by
  have hR := four_lt_lenAt ha hx
  rcases le_or_gt p.1 (lenAt a x) with h | h
  · exact contDiffAt_antiVal hβ.smooth (hasFDerivAt_nv hu hd hd' hη hS x hp.le).1
      (hasFDerivAt_nv hu hd hd' hη hS (partner x) (lenAt_partner_sub ⟨hp.le, h⟩)).1
  · exact ((hasFDerivAt_nv hu hd hd' hη hS x hp.le).1.sub contDiffAt_const).neg.congr_of_eventuallyEq
      (antiVal_eventuallyEq hβ (by linarith))

include hu hd hd' hη hS hA hβ in
/-- **The form carrying the additional equation is continuous.** -/
theorem isForm_hatCap (ha : ∀ n, ‖a n‖ < 1 / 2) (JJ : ComplexAlong (E := E) u) :
    IsForm JJ (A.hatCap β a JJ (A.antiCR J β a η)) where
  anti z _ := isAnti_hatCap hA _ z
  node z hz := hatCap_node hA _ ⟨z, hz⟩
  cont z hn := by
    by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x
    · obtain ⟨x, hx, hz⟩ := h
      have hzx : z ≠ x.1 := fun e => hn (e ▸ x.2)
      refine ⟨A.neck x, A.neck_hol x, hz.1, A.neckQ x, A.neckQ_mem x, A.neck_image x z hz.1, ?_⟩
      set F : ℝ × ℝ → E := fun p => -(F4 (βa β (lenAt a x) p.1) • A.antiCR J β a η x p)
      have hFp : ∀ s t, F (s, t + 1) = F (s, t) := fun s t => by
        simp only [F, antiCR_periodic]
      have hs : 0 < (logE (A.neck x z)).1 := by
        obtain ⟨hw, h0, -⟩ := polar_of_mem_deep (openDisc_subset x hz) hzx
        refine lt_of_le_of_ne h0 fun e => ?_
        have h1 := norm_expPolar (logE (A.neck x z))
        rw [expPolar_logE hw, ← e] at h1
        have := hz.2
        rw [h1] at this
        simp at this
      have hFc : ∀ t, ContinuousAt F ((logE (A.neck x z)).1, t) := fun t => by
        have h1 := (contDiffAt_antiGlue hu hd hd' hη hS hβ ha hx
          (p := ((logE (A.neck x z)).1, t)) hs).continuousAt_fderiv (by simp)
        have h2 : Continuous fun p : ℝ × ℝ => F4 (βa β (lenAt a x) p.1) :=
          contDiff_F4'.continuous.comp
            (hβ.smooth.continuous.comp (continuous_fst.sub continuous_const))
        exact (h2.continuousAt.smul ((h1.clm_apply continuousAt_const).add
          ((readJ J (A.neckQ x) (A.neckQ x (u x.1))).continuous.continuousAt.comp
            (h1.clm_apply continuousAt_const)))).neg
      have h0 := (continuousAt_cmat_neck (JJ := JJ) hz.1 hzx).clm_apply
        (ContinuousAt.comp (g := fun w => F (logE w))
          (continuousAt_comp_logE hFp (neck_ne_zero hz.1 hzx) hFc) ((A.neck x).continuousAt hz.1))
      refine h0.congr ?_
      filter_upwards [(isOpen_openDisc x).mem_nhds hz, eventually_off hn] with y hy hyn
      have hyx : y ≠ x.1 := fun e => hyn (e ▸ x.2)
      rw [formRead_neck hy.1 hyx (isAnti_hatCap hA _ y),
        nval_of_cap (JJ := JJ) hy.1 hyx (hatCap_of_mem hA _ hx hy hyx)]
      rfl
    · simp only [not_exists, not_and] at h
      obtain ⟨κ, hκ, hzκ, -⟩ := p1so_exists_holChart X z
      refine ⟨κ, hκ, hzκ, chartAt E (u z), chartAt_mem (u z), mem_chart_source E (u z), ?_⟩
      have h1 : ∀ᶠ y in 𝓝 z, ∀ x, a (nodeOf x) ≠ 0 → y ∉ A.deep x 1 := by
        refine eventually_all.2 fun x => ?_
        by_cases hx : a (nodeOf x) = 0
        · exact Eventually.of_forall fun _ h' => absurd hx h'
        · have hz' : z ∉ A.deep x 1 := fun h' => h x hx ⟨h'.1, h'.2.trans_lt
            (Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos]))⟩
          filter_upwards [(isCompact_deep (A := A) (x := x)
            zero_le_one).isClosed.isOpen_compl.mem_nhds hz'] with y hy _ using hy
      refine ContinuousAt.congr (f := fun _ => 0) continuousAt_const ?_
      filter_upwards [h1] with y hy
      have e : A.hatCap β a JJ (A.antiCR J β a η) y = 0 := by
        by_cases hc : ∃ x, a (nodeOf x) ≠ 0 ∧ y ∈ A.openDisc x ∧ y ≠ x.1
        · obtain ⟨x, hx, hyx, hne⟩ := hc
          have hR := four_lt_lenAt ha hx
          obtain ⟨-, h0, hpt⟩ := polar_of_mem_deep (openDisc_subset x hyx) hne
          have hlt : (logE (A.neck x y)).1 < 1 := by
            by_contra hge
            exact hy x hx (by rw [← hpt]; exact (neckPt_mem_deep h0).2 (not_lt.1 hge))
          rw [hatCap_of_mem hA _ hx hyx hne]
          ext v
          simp [capForm, Neck.βa_one hβ (show (logE (A.neck x y)).1 ≤ lenAt a x / 2 - 1 by
            linarith), F4, antiExt_apply, cmat_apply]
        · exact dif_neg hc
      rw [formRead, e]
      simp

include hu hm hd hd' hη hS hA hβ in
/-- **The principal part of the filled section is a continuous `(0,1)`-form.** -/
theorem isForm_filledCR (ha : ∀ n, ‖a n‖ < 1 / 2) (h : A.CRAdmissible J L β a j' η) :
    IsForm (ComplexAlong.of J hu) (A.filledCR J L β a (ComplexAlong.of J hu) j' η) :=
  (isForm_localCR hu hm hd hd' hη hS hA hβ hβ.smooth ha h).add hu
    (isForm_hatCap hu hd hd' hη hS hA hβ ha _)

/-! ## 3. The values on the discs -/

variable {T : Set X.S}

include hu hm hd hd' hη hS hA hβ in
/-- **On the discs of the atlas the filled section is the section over `S`.** -/
theorem filledCR_disc (hD : A.DeepNecks σ T) (hs : SmallFor σ a) (h : A.CRAdmissible J L β a j' η)
    (i : A.ι) {p : ℝ × ℝ} (hp : discCut p ≠ 0) :
    A.filledCR J L β a (ComplexAlong.of J hu) j' η (A.discPt i p) =
      crSection u J L j' η (A.discPt i p) := by
  have ha : ∀ n, ‖a n‖ < 1 / 2 := fun n => (hs n).1
  by_cases hz : A.discPt i p ∈ A.glueCore a
  · exact filledCR_core hz
  simp only [glueCore, mem_ofPred_eq, not_forall, not_not] at hz
  obtain ⟨x, hx, hzx⟩ := hz
  have hne : A.discPt i p ≠ x.1 := fun e => hD.disc i p x hp (e ▸ self_mem_deep x σ)
  obtain ⟨hw, h0, hpt⟩ := polar_of_mem_deep (openDisc_subset x hzx) hne
  have hlt : (logE (A.neck x (A.discPt i p))).1 < σ := by
    by_contra hge
    exact hD.disc i p x hp (by rw [← hpt]; exact (neckPt_mem_deep h0).2 (not_lt.1 hge))
  have hs' := (hs (nodeOf x)).2 hx
  change σ + 1 ≤ lenAt a x / 2 at hs'
  have hs0 : 0 < (logE (A.neck x (A.discPt i p))).1 := by
    refine lt_of_le_of_ne h0 fun e => ?_
    have h1 := norm_expPolar (logE (A.neck x (A.discPt i p)))
    rw [expPolar_logE hw, ← e] at h1
    have := hzx.2
    rw [h1] at this
    simp at this
  have hzn : A.discPt i p ∉ nodalPts X := by
    rw [← hpt]; exact neckPt_off hS h0
  refine eq_of_nval (JJ := ComplexAlong.of J hu) hzx.1 hne (isAnti_filledCR hA hu hzn)
    (fun v => crSection_anti j' η _ v) ?_
  rw [nval_eq (openDisc_subset x hzx) hne, nval_eq (openDisc_subset x hzx) hne,
    formVal_filledCR hA ha hβ hx hs0, fillVal, Neck.βa_one hβ (by linarith),
    crNeck_eq_formVal hu hd hd' hη hS hβ h hx h0 (by linarith)]
  simp [F3, F4]

/-! ## 4. The values on the necks -/

include hu hd hd' hη hS in
lemma snd_midMean {R : ℝ} (hR : 0 < R) (x : nodalPts X) :
    (midMean R (A.neckPair η x) (A.neckPair η (partner x))).2 =
      vecMean R (A.nv η x) (A.nv η (partner x)) := by
  have hc : ∀ x, IntegrableOn (fun t : ℝ => A.neckPair η x (R / 2, t)) (Ioc 0 1) := fun x => by
    have : Continuous fun t : ℝ => A.neckPair η x (R / 2, t) :=
      continuous_iff_continuousAt.2 fun t =>
        ContinuousAt.comp (g := A.neckPair η x) (f := fun t : ℝ => (R / 2, t))
          (contDiffAt_neckPair hu hd hd' hη hS x
            (by have := A.margin_pos x; simp only; linarith)).continuousAt (by fun_prop)
    exact (this.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  have h1 : ∀ x, (∫ t in Ioc (0 : ℝ) 1, A.neckPair η x (R / 2, t)).2 =
      ∫ t in Ioc (0 : ℝ) 1, A.nv η x (R / 2, t) := fun x =>
    ((ContinuousLinearMap.snd ℝ E E).integral_comp_comm (hc x)).symm
  rw [midMean, vecMean, ← h1, ← h1]; rfl

include hu hd hd' hη hS hA hβ in
/-- **The value of the filled section on a neck**, for all `a`. -/
theorem formVal_filledCR_eq_neckFill (JJ : ComplexAlong (E := E) u) (ha : ∀ n, ‖a n‖ < 1 / 2)
    (h : A.CRAdmissible J L β a j' η) (x : nodalPts X) {p : ℝ × ℝ} (hp : 0 < p.1) :
    A.formVal (A.filledCR J L β a JJ j' η) x p =
      neckFill β (crFst J L (A.neckQ x)) (crSnd J L (A.neckQ x)) (ContinuousLinearMap.snd ℝ E E)
        ((readJ J (A.neckQ x) (A.neckQ x (u x.1))).comp (ContinuousLinearMap.snd ℝ E E))
        (a (nodeOf x)) (A.neckPair η x) (A.neckPair η (partner x)) p := by
  have hpair : ∀ {f g : ℝ × ℝ → E}, ContDiffAt ℝ 1 f p → ContDiffAt ℝ 1 g p → ∀ v,
      fderiv ℝ (fun q => (f q, g q)) p v = (fderiv ℝ f p v, fderiv ℝ g p v) := fun hf hg v => by
    rw [(hf.differentiableAt (by simp)).fderiv_prodMk (hg.differentiableAt (by simp))]; rfl
  by_cases hx : a (nodeOf x) = 0
  · have hc : A.neckPt x p ∈ A.glueCore a := fun x' hx' hz => hx' (by
      rw [← hA.eq_of_mem ((neckPt_mem_deep hp.le).2 hp.le) (openDisc_subset _ hz)]; exact hx)
    rw [neckFill, if_pos hx, formVal_apply, filledCR_core hc, ← formVal_apply,
      formVal_crSection hu hd hd' hη hS x hp.le (h.transport _).1
        (h.str_neck x _ ((neckPt_mem_deep hp.le).2 hp.le))]
    have e := hpair ((hasFDerivAt_neckU (A := A) hu x hp.le).1.of_le (by simp))
      (hasFDerivAt_nv hu hd hd' hη hS x hp.le).1
    change _ = crFst J L (A.neckQ x) (A.neckPair η x p)
      (fderiv ℝ (fun q => (A.neckU x q, A.nv η x q)) p (1, 0)) + crSnd J L (A.neckQ x)
      (A.neckPair η x p) (fderiv ℝ (fun q => (A.neckU x q, A.nv η x q)) p (0, 1))
    rw [e, e]; rfl
  · have hR := four_lt_lenAt ha hx
    rw [neckFill, if_neg hx, formVal_filledCR hA ha hβ hx hp, fillVal]
    refine congrArg₂ (· - ·) ?_ ?_
    · rcases le_or_gt p.1 (lenAt a x) with hp' | hp'
      · refine congrArg (F3 _ • ·) ?_
        have eG : glueVal β (glLength (a (nodeOf x))) (glTwist (a (nodeOf x))) (A.neckPair η x)
            (A.neckPair η (partner x)) = fun q => (A.glueU β a x q, A.glueH β a η x q) :=
          funext fun q => glueVal_prod _ _ q
        have e := hpair (contDiffAt_glueU (A := A) (a := a) (x := x) hu hβ.smooth ⟨hp.le, hp'⟩)
          (contDiffAt_glueH hu hd hd' hη hS hβ.smooth ⟨hp.le, hp'⟩)
        rw [crNeck_eq_crTot h hx ⟨hp.le, hp'⟩]
        simp only [eG]
        rw [e, e]; rfl
      · have e : βa β (lenAt a x) p.1 = 0 := Neck.βa_zero hβ (by linarith)
        have e' : βa β (glLength (a (nodeOf x))) p.1 = 0 := e
        rw [e, e', Neck.F3_zero, zero_smul, zero_smul]
    · refine congrArg (F4 _ • ·) ?_
      set M := midMean (glLength (a (nodeOf x))) (A.neckPair η x) (A.neckPair η (partner x))
      set G := antiVal β (glLength (a (nodeOf x))) (glTwist (a (nodeOf x))) M (A.neckPair η x)
        (A.neckPair η (partner x))
      have hM : M.2 = A.meanAt a η x := snd_midMean hu hd hd' hη hS
        (by change 0 < lenAt a x; linarith) x
      have eG : A.antiGlue β a η x = fun q => (G q).2 := funext fun q => by
        simp only [G, antiGlue, antiVal, ← hM]; rfl
      have hm1 := A.margin_pos x
      have hG : ContDiffAt ℝ 1 G p := by
        rcases le_or_gt p.1 (lenAt a x) with hp' | hp'
        · exact contDiffAt_antiVal hβ.smooth
            (contDiffAt_neckPair hu hd hd' hη hS x (by linarith))
            (contDiffAt_neckPair hu hd hd' hη hS (partner x) (by
              have := A.margin_pos (partner x)
              have h3 := lenAt_partner_sub (a := a) (x := x) ⟨hp.le, hp'⟩
              exact (neg_nonpos.2 this.le).trans h3))
        · refine ((contDiffAt_neckPair hu hd hd' hη hS x (by linarith)).sub
            (contDiffAt_const (c := M))).neg.congr_of_eventuallyEq ?_
          have : ∀ᶠ q : ℝ × ℝ in 𝓝 p, lenAt a x / 2 + 1 < q.1 :=
            continuousAt_const.eventually_lt continuousAt_fst (by linarith)
          filter_upwards [this] with q hq
          have e : βa β (glLength (a (nodeOf x))) q.1 = 0 := Neck.βa_zero hβ hq.le
          simp only [G, antiVal, e, zero_smul, sub_zero, one_smul, zero_sub]
      have eD : ∀ v, fderiv ℝ (A.antiGlue β a η x) p v = (fderiv ℝ G p v).2 := fun v => by
        rw [eG]
        exact congrArg (fun T : ℝ × ℝ →L[ℝ] E => T v)
          (((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp p
            (hG.differentiableAt (by simp)).hasFDerivAt).fderiv)
      rw [antiCR, eD, eD]; rfl

end Form

/-! ## 5. Sc-smoothness on the necks -/

section Smooth

variable {δ : ℕ → ℝ} (h : IsCentre A δ) {Y : ScBanach} {U : Set (Y 0)} (hU : IsScDomain Y U)

lemma neckPairConst_partner {η : Section E X} (hm : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
    (hη : IsMatchingSection X η) (x : nodalPts X) :
    A.neckPairConst η (partner x) = A.neckPairConst η x := by
  obtain ⟨h1, h2⟩ := neckQ_partner (A := A) hm x
  have h3 : (η (partner x).1 : E) = η x.1 := (hη _ _ (pair_mem x)).symm
  rw [neckPairConst, neckPairConst, h1, h2, h3]

include hU in
/-- **The value of the filled section on a neck is sc-smooth** in `(a, v, η)`, through `a = 0`. -/
theorem isScCyl_filledCR_neck (hβ : IsCutoff β) (hA : A.DisjointNecks) (hK : A.NeckRange J L K)
    (JJ : ComplexAlong (E := E) u)
    {a : Y 0 → X.nodes → ℂ} (ha : ∀ n, IsScSmooth (F := ScBanach.const ℂ) U fun y => a y n)
    {j' : Y 0 → AlmostComplexStructure E2 X.S} {q : Y 0 → h.sections 0} (hq : IsScSmooth U q)
    (hadm : ∀ y ∈ U, A.FillAdmissible J L K σ (a y) (j' y) (h.sec (q y))) (x : nodalPts X) :
    IsScCyl δ h.pos.le h.mono 2 U fun y p => Real.smoothTransition p.1 •
      A.formVal (A.filledCR J L β (a y) JJ (j' y) (h.sec (q y))) x p := by
  have hu := h.smooth
  have h0 := h.nonneg 0
  have h1 := h.lt 0
  have hcl : ∀ y, SecClass 3 (δ 0) u (h.sec (q y)) := fun y => h.secClass_sec _
  obtain ⟨Ψ₁, hΨ₁, N₁, -, hN₁, -, e₁⟩ := exists_smooth_eqOn_nhds_vec
    (isOpen_crDom (J := J) (L := L) (A.neckQ_mem x)) (hK.compact x)
    ((hK.sub x).trans inter_subset_right) (contDiffOn_crFst (A.neckQ_mem x))
  obtain ⟨Ψ₂, hΨ₂, N₂, -, hN₂, -, e₂⟩ := exists_smooth_eqOn_nhds_vec
    (isOpen_crDom (J := J) (L := L) (A.neckQ_mem x)) (hK.compact x)
    ((hK.sub x).trans inter_subset_right) (contDiffOn_crSnd (A.neckQ_mem x))
  have hC := fun y x => contDiff_neckPairRem hu h0 h1 (hcl y) h.sep x
  refine (isScCyl_neckFill hU hβ (ha (nodeOf x)) (fun y hy => ((hadm y hy).small _).1)
    (c := fun y => A.neckPairConst (h.sec (q y)) x) (isScSmooth_neckPairConst h hU hq x)
    (isScCyl_neckPairRem h hU hq x) (isScCyl_neckPairRem h hU hq (partner x))
    (fun y _ => neckPairRem_periodic x) (fun y _ => neckPairRem_periodic _)
    (fun y _ => (hC y x).continuous) (fun y _ => (hC y _).continuous)
    (fun y _ p _ => (hC y x).differentiable (by simp) p)
    (fun y _ p _ => (hC y _).differentiable (by simp) p)
    (Fx := fun y => A.neckPair (h.sec (q y)) x) (Fy := fun y => A.neckPair (h.sec (q y)) (partner x))
    (fun y _ p hp => neckPair_eq x hp.le)
    (fun y _ p hp => by
      rw [neckPair_eq _ hp.le, neckPairConst_partner h.matching (h.isMatching_sec _)])
    (hK.convex x) (fun y hy p hp => (hadm y hy).neck x p hp.le)
    (fun y hy p hp => hK.pair x ▸ (hadm y hy).neck (partner x) p hp.le)
    (Φ₁ := crFst J L (A.neckQ x)) (Φ₂ := crSnd J L (A.neckQ x))
    (fun z hz => (e₁ (hN₁ hz)).symm) (fun z hz => (e₂ (hN₂ hz)).symm) hΨ₁ hΨ₂
    (ContinuousLinearMap.snd ℝ E E)
    ((readJ J (A.neckQ x) (A.neckQ x (u x.1))).comp (ContinuousLinearMap.snd ℝ E E))
    cbdd_smoothTransition (fun s hs => Real.smoothTransition.zero_of_nonpos hs)).congr
    fun y hy => funext fun p => ?_
  rcases le_or_gt p.1 0 with hp | hp
  · rw [Real.smoothTransition.zero_of_nonpos hp, zero_smul, zero_smul]
  · exact congrArg _ (formVal_filledCR_eq_neckFill hu h0 h1 (hcl y) h.sep hA hβ JJ
      (fun n => ((hadm y hy).small n).1) ((hadm y hy).cr hK hβ) x hp).symm

end Smooth

end HolAtlas

end GWMemoir.General
