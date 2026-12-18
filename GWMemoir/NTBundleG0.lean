import GWMemoir.NTFillGCore
import GWMemoir.NodeFibInj
import GWMemoir.NTKerHol
import GWMemoir.P1NCR
import GWMemoir.P1NBridgeSplice
import GWMemoir.NTBundle


/-!
# The zeros of the filled section `f′` of a chart on a tree of spheres

For a chart `C` at a centre `c` of a tree of spheres, `f′ = ntFillG C hcap e` is the filled section
`f′(a, x) = ntN x + ntGl(a, e) − ntEAnti(a, e)`, and `η_x = ntKEta C x` is the section of `x`.

* **Forms along `c.fold`** (`ntbg_eq_zero_on_neck`, `ntbg_eq_zero_on_disc`, `ntbg_eq_zero_of_far`,
  `ntbg_eq_zero_of_rep_zero`): a continuous form, anti-linear for `(j, jStd(c(y)))`, vanishes at the
  points of a neck where the neck blocks of a representative vanish, on the disc cores where the
  disc blocks vanish, and everywhere (nodal points included) when the representative is `0`.
* **The section** (`ntbg_secF_mem`, `ntbg_secF_eq_zero_iff`, `ntbg_secF_zero_iff`): where the
  transport is invertible, `f_c(η)(y)` is anti-linear and vanishes iff `∂̄(exp_c η)(y) = 0`.
* **`NTZeroHyp C hcap x`**: `‖x‖ < ntRad`, the node caps for `η_x`, invertible transports and a
  continuous `f_c(η_x)`; `ntZeroHyp_zero` (at `x = 0`), `ntZeroHyp_sphTree2`, `ntZeroHyp_chain3`.
* **`a = 0`** (`nt_fillG_zero_iff_axis`): `f′(0, x) = 0 ↔ ∂̄(exp_c η_x) = 0` on the whole nodal
  surface; **`nt_fillG_zero_iff_sphTree2`**: on `sphTree2`, `f′(0, x) = 0` iff the map
  `M_c ∘ exp_{u₀}(η_x)` of the nodal domain is holomorphic.
* **`a ≠ 0`** (`ntbg_ntN_isFar`, `nt_fillG_zero_dbar_near`): at a zero of `f′`, `ntN x` is carried
  by the far part of the necks, and `∂̄(exp_c η_x)` vanishes on the disc cores and at `σ(s, t)` for
  `s₀ + 1 ≤ s < σ` whenever `σ + 2 < R(aⱼ)/2 + s₀`.
-/

set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section
namespace GWMemoir

lemma ntbg_eq_zero_of_ae_on {g : ℝ × ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {p₀ : ℝ × ℝ}
    (hp : p₀.1 ∈ I) (h1 : 0 < p₀.2) (h2 : p₀.2 < 1) (hg : ContinuousAt g p₀)
    (h : ∀ᵐ x ∂cyl, x.1 ∈ I → g x = 0) : g p₀ = 0 := by
  by_contra hne
  have hW : {p | g p ≠ 0} ∩ Prod.fst ⁻¹' I ∈ 𝓝 p₀ :=
    inter_mem (hg.eventually_ne hne) ((hI.preimage continuous_fst).mem_nhds hp)
  have h0 : cyl ({p | g p ≠ 0} ∩ Prod.fst ⁻¹' I) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with x hx hmem
    exact hmem.1 (hx hmem.2)
  exact (cyl_pos_of_mem_nhds h1 h2 hW).ne' h0

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

lemma ntbg_continuous_polar (j : Fin C.A.nn) : Continuous (T.X.polar (C.A.hol j)) :=
  (C.hG.smooth_symm j).continuous.comp continuous_expPolar

lemma ntbg_contMDiff_polar (j : Fin C.A.nn) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (T.X.polar (C.A.hol j)) :=
  have hE : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ expPolar := by
    have := contDiff_expPolar_sh 0 0
    simp only [add_zero] at this
    exact this.contMDiff
  (C.hG.smooth_symm j).comp hE

lemma ntbg_hol_polar (j : Fin C.A.nn) (p : ℝ × ℝ) :
    C.A.hol j (T.X.polar (C.A.hol j) p) = expPolar p :=
  (C.A.hol j).right_inv (by rw [C.hG.target j]; trivial)

lemma ntbg_polar_mem_source (j : Fin C.A.nn) (p : ℝ × ℝ) :
    T.X.polar (C.A.hol j) p ∈ (C.A.hol j).source :=
  T.X.polar_mem_source (by rw [C.hG.target j]; trivial)

/-- `∂_s σ ≠ 0` on the necks of a tree chart. -/
theorem ntbg_mfderiv_polar_ne_zero (j : Fin C.A.nn) (p : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (T.X.polar (C.A.hol j)) p (1, 0) ≠ 0 := by
  intro h0
  have hσ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (T.X.polar (C.A.hol j)) p :=
    (ntbg_contMDiff_polar C j p).mdifferentiableAt (by simp)
  have hφ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (C.A.hol j) (T.X.polar (C.A.hol j) p) :=
    (C.hG.smooth j _ (ntbg_polar_mem_source C j p)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp p hφ hσ
  have he : (C.A.hol j : T.X.S → ℂ) ∘ T.X.polar (C.A.hol j) = expPolar :=
    funext fun p => ntbg_hol_polar C j p
  rw [he, mfderiv_eq_fderiv, (nodeFib_hasFDerivAt_expPolar p).fderiv] at hc
  have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L (1, 0)) hc
  have h1 : ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (C.A.hol j) (T.X.polar (C.A.hol j) p)).comp
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (T.X.polar (C.A.hol j)) p)) (1, 0) = 0 := by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (C.A.hol j) (T.X.polar (C.A.hol j) p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (T.X.polar (C.A.hol j)) p (1, 0)) = 0
    rw [h0, map_zero]
  have h2 := this.trans h1
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [neg_mul, Complex.ofRealCLM_apply, smul_add, neg_smul, smul_neg, add_apply,
    neg_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    Complex.ofReal_one, smul_eq_mul, mul_one, ContinuousLinearMap.coe_snd', Complex.ofReal_zero,
    mul_zero, neg_zero, add_zero] at h2
  exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero two_ne_zero hπ) (neg_eq_zero.1 h2)

/-- **A continuous anti-linear form along `c.fold` whose neck representative vanishes for
`s ∈ I` vanishes at `σ(s, t)`**, `s ∈ I`, `s > s₀ + 1`, `0 < t < 1`. -/
theorem ntbg_eq_zero_on_neck {ξ : Form E2 T.X} (hc : IsContForm c.fold ξ)
    (ha : ∀ y, ξ y ∈ T.X.antiLinearForms jStd (c.fold y) y)
    {v : (fibreBlocks C.A C.δ C.h0 C.hmono) 0}
    (h : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ v)
    (j : Fin C.A.nn) {I : Set ℝ} (hI : IsOpen I)
    (hv : ∀ k, ∀ᵐ x ∂cyl, x.1 ∈ I → (H.val (v.2 (j, k)) : ℝ × ℝ → ℝ) x = 0)
    {p₀ : ℝ × ℝ} (hs : C.A.s0 j + 1 < p₀.1) (hpI : p₀.1 ∈ I) (ht0 : 0 < p₀.2)
    (ht1 : p₀.2 < 1) :
    ξ (T.X.polar (C.A.hol j) p₀) = 0 := by
  set σ := T.X.polar (C.A.hol j)
  set z := σ p₀
  set u := c.fold
  have hu : Continuous u := c.contMDiff_fold.continuous
  have hnode : u (C.A.node j) = pt 2 := C.fold_node j
  have hσc := ntbg_continuous_polar C j
  have hσs := ntbg_contMDiff_polar C j
  set N : Set (ℝ × ℝ) := σ ⁻¹' ((extChartAt 𝓘(ℝ, E2) z).source ∩
    u ⁻¹' ((extChartAt 𝓘(ℝ, E2) (u z)).source ∩ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source))
  have hNo : IsOpen N := ((isOpen_extChartAt_source z).inter (((isOpen_extChartAt_source _).inter
    (isOpen_extChartAt_source _)).preimage hu)).preimage hσc
  have huz : u z ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := C.fold_polar j p₀ (by linarith)
  have hp₀N : p₀ ∈ N := ⟨mem_extChartAt_source z, mem_extChartAt_source _, huz⟩
  have hcd : ContDiffOn ℝ ∞ (fun p => extChartAt 𝓘(ℝ, E2) z (σ p)) N := by
    intro p hp
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z) (σ p) :=
      contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hp.1)
    exact (contMDiffAt_iff_contDiffAt.1 (h1.comp p (hσs p))).contDiffWithinAt
  have hD : ContinuousAt (fun p => fderiv ℝ (fun p => extChartAt 𝓘(ℝ, E2) z (σ p)) p) p₀ :=
    (hcd.continuousOn_fderiv_of_isOpen hNo (by simp)).continuousAt (hNo.mem_nhds hp₀N)
  have hF : ContinuousAt (fun p => formAt u z ξ (σ p)) p₀ := by
    have hO : IsOpen ((extChartAt 𝓘(ℝ, E2) z).source ∩ u ⁻¹' (extChartAt 𝓘(ℝ, E2) (u z)).source) :=
      (isOpen_extChartAt_source z).inter ((isOpen_extChartAt_source _).preimage hu)
    have h2 : ContinuousAt (formAt u z ξ) (σ p₀) :=
      (hc z).continuousAt (hO.mem_nhds ⟨mem_extChartAt_source z, mem_extChartAt_source _⟩)
    exact h2.comp (f := σ) hσc.continuousAt
  set G : ℝ × ℝ → E2 := fun p => tangentCoordChange 𝓘(ℝ, E2) (u z) (pt 2 : S2) (u (σ p))
    (formAt u z ξ (σ p) (fderiv ℝ (fun p => extChartAt 𝓘(ℝ, E2) z (σ p)) p (1, 0)))
  have hT : ContinuousAt (fun p => tangentCoordChange 𝓘(ℝ, E2) (u z) (pt 2 : S2) (u (σ p))) p₀ :=
    ((continuousOn_tangentCoordChange (I := 𝓘(ℝ, E2)) (u z) (pt 2 : S2)).continuousAt
      (((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).mem_nhds
        ⟨mem_extChartAt_source _, huz⟩)).comp (f := fun p => u (σ p))
      (hu.comp hσc).continuousAt
  have hG : ContinuousAt G p₀ := hT.clm_apply (hF.clm_apply (hD.clm_apply continuousAt_const))
  -- the neck representative is `G` on `N`
  have hpol : ∀ p ∈ N, T.X.formInPolar u ξ (C.A.hol j) (C.A.node j) p = G p := by
    intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := hp
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) σ p := (hσs p).mdifferentiableAt (by simp)
    have e1 := tcc_mfderivN hmd z hp1 (1, 0)
    have e2 : tangentCoordChange 𝓘(ℝ, E2) z (σ p) (σ p)
        (fderiv ℝ (fun p => extChartAt 𝓘(ℝ, E2) z (σ p)) p (1, 0)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) σ p (1, 0) := by
      rw [← e1]
      exact (tangentCoordChange_comp (I := 𝓘(ℝ, E2)) (w := σ p) (x := z) (y := σ p) (z := σ p)
        ⟨⟨mem_extChartAt_source _, hp1⟩, mem_extChartAt_source _⟩).trans
        (tangentCoordChange_self (mem_extChartAt_source _))
    simp only [G, NodalSurface.formInPolar, formAt, ContinuousLinearMap.comp_apply, e2]
    rw [hnode]
    exact (tangentCoordChange_comp (I := 𝓘(ℝ, E2)) (w := u (σ p)) (x := u z) (y := pt 2)
      (z := u (σ p)) ⟨⟨mem_extChartAt_source _, hp2⟩, hp3⟩).symm
  have hGz : G p₀ = 0 := by
    refine (Module.finBasis ℝ E2).ext_elem fun k => ?_
    have hae : ∀ᵐ x ∂cyl, x.1 ∈ I → formNeckRep C.ntAtlas j k ξ x = 0 := by
      filter_upwards [hv k, h.2 j k] with x h1 h2 hx
      rw [← h2]; exact h1 hx
    have hcont : ContinuousAt (formNeckRep C.ntAtlas j k ξ) p₀ := by
      have hc' : ContinuousAt (fun p => Real.smoothTransition (p.1 - C.A.s0 j) * crd k (G p)) p₀ :=
        ContinuousAt.mul (by fun_prop)
          ((crd k).continuous_of_finiteDimensional.continuousAt.comp hG)
      refine hc'.congr ?_
      filter_upwards [hNo.mem_nhds hp₀N] with p hp
      change _ = Real.smoothTransition (p.1 - C.A.s0 j) *
        crd k (T.X.formInPolar u ξ (C.A.hol j) (C.A.node j) p)
      rw [hpol p hp]
    have := ntbg_eq_zero_of_ae_on hI hpI ht0 ht1 hcont hae
    change Real.smoothTransition (p₀.1 - C.A.s0 j) *
        crd k (T.X.formInPolar u ξ (C.A.hol j) (C.A.node j) p₀) = 0 at this
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul, hpol p₀ hp₀N] at this
    simpa using this
  -- `ξ(σ)(∂_s σ) = 0`
  have hzero : ξ z (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) σ p₀ (1, 0)) = 0 := by
    have e := hpol p₀ hp₀N
    rw [hGz] at e
    change tangentCoordChange 𝓘(ℝ, E2) (u z) (u (C.A.node j)) (u z)
      (ξ z (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) σ p₀ (1, 0))) = 0 at e
    rw [hnode] at e
    have e3 := congrArg (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (u z) (u z)) e
    rw [map_zero] at e3
    rw [← e3]
    exact ((tangentCoordChange_comp (I := 𝓘(ℝ, E2)) (w := u z) (x := pt 2) (y := u z) (z := u z)
      ⟨⟨mem_extChartAt_source _, huz⟩, mem_extChartAt_source _⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source _))).symm
  exact nodeFib_form_eq_zero jStd (ha z) (ntbg_mfderiv_polar_ne_zero C j p₀) hzero


section DiscGen

variable {X : NodalSurface m} {u : X.S → S2} {A : SectionAtlas (E := E2) X u}

/-- **A continuous form whose disc representatives in the chart `i` vanish is `0` on the disc
core of `i`.** -/
theorem ntbg_eq_zero_on_disc {ξ : Form E2 X} (hc : IsContForm u ξ) (i : Fin A.nd)
    (hd : ∀ d k, formDiscRep A i d k ξ =ᵐ[cyl] 0)
    {p₀ : ℝ × ℝ} (hp₀ : p₀.1 ^ 2 + (p₀.2 - 1 / 2) ^ 2 ≤ 1 / 16) :
    ξ (X.discPt (A.center i) (A.ε i) p₀) = 0 := by
  set z := A.center i
  set U : Set (ℝ × ℝ) := {p | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hp₀U : p₀ ∈ U := by
    change p₀.1 ^ 2 + (p₀.2 - 1 / 2) ^ 2 < 1 / 8
    linarith
  have hy : ∀ p ∈ U, ContinuousWithinAt (X.discPt z (A.ε i)) U p := fun p hp =>
    ((continuousAt_extChartAt_symm'' (A.disc_chart i p hp).1).comp
      (continuous_place (X := X) z (A.ε i)).continuousAt).continuousWithinAt
  have hmaps : MapsTo (X.discPt z (A.ε i)) U
      ((extChartAt 𝓘(ℝ, E2) z).source ∩ u ⁻¹' (extChartAt 𝓘(ℝ, E2) (u z)).source) :=
    fun p hp => ⟨(extChartAt 𝓘(ℝ, E2) z).map_target (A.disc_chart i p hp).1,
      (A.disc_chart i p hp).2⟩
  have hF : ContinuousAt (fun p => formAt u z ξ (X.discPt z (A.ε i) p)) p₀ :=
    (((hc z).continuousWithinAt (hmaps hp₀U)).comp (hy p₀ hp₀U) hmaps).continuousAt
      (hU.mem_nhds hp₀U)
  have hp2 : 1 / 4 ≤ p₀.2 ∧ p₀.2 ≤ 3 / 4 := by
    constructor <;> nlinarith [sq_nonneg p₀.1, sq_nonneg (p₀.2 - 1 / 4), sq_nonneg (p₀.2 - 3 / 4)]
  have hzero : formAt u z ξ (X.discPt z (A.ε i) p₀) = 0 := by
    refine E2_ext fun d => ?_
    refine (Module.finBasis ℝ E2).ext_elem fun k => ?_
    have hcont : ContinuousAt (formDiscRep A i d k ξ) p₀ := by
      unfold formDiscRep discCut
      refine ContinuousAt.mul (by fun_prop) ?_
      exact (crd k).continuous_of_finiteDimensional.continuousAt.comp
        ((ContinuousLinearMap.apply ℝ E2 (EuclideanSpace.single d 1)).continuous.continuousAt.comp
          hF)
    have := eq_zero_of_ae_of_continuousAt (by linarith) (by linarith) hcont (hd d k)
    rw [formDiscRep, discCut_eq_one hp₀, one_mul] at this
    simpa using this
  exact eq_zero_of_formAt (hmaps hp₀U).1 (hmaps hp₀U).2 hzero

end DiscGen

/-! ## Far tuples -/

section Far

variable {A' : SectionAtlas (E := E2) T.X (fun _ => (pt 2 : S2))} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
  {hmono : StrictMono δ}

lemma ntbg_isFar_add {σ : ℝ} {y z : (fibreBlocks A' δ h0 hmono) 0} (hy : ntIsFar σ y)
    (hz : ntIsFar σ z) : ntIsFar σ (y + z) := by
  refine ⟨?_, fun jk => ?_⟩
  · change y.1 + z.1 = 0
    rw [hy.1, hz.1, add_zero]
  · exact Neck.van_add (hy.2 jk) (hz.2 jk)

lemma ntbg_isFar_smul {σ : ℝ} {y : (fibreBlocks A' δ h0 hmono) 0} (hy : ntIsFar σ y) (a : ℝ) :
    ntIsFar σ (a • y) := by
  refine ⟨?_, fun jk => ?_⟩
  · change a • y.1 = 0
    rw [hy.1, smul_zero]
  · exact Neck.van_smul a (hy.2 jk)

lemma ntbg_isFar_neg {σ : ℝ} {y : (fibreBlocks A' δ h0 hmono) 0} (hy : ntIsFar σ y) :
    ntIsFar σ (-y) := by
  refine ⟨?_, fun jk => ?_⟩
  · change -y.1 = 0
    rw [hy.1, neg_zero]
  · exact Neck.van_neg (hy.2 jk)

lemma ntbg_isFar_sum {ι : Type*} (s : Finset ι) {σ : ℝ} {y : ι → (fibreBlocks A' δ h0 hmono) 0}
    (hy : ∀ i ∈ s, ntIsFar σ (y i)) : ntIsFar σ (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ntFi_isFar_zero σ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ntbg_isFar_add (hy i (Finset.mem_insert_self i s))
      (ih fun j hj => hy j (Finset.mem_insert_of_mem hj))

end Far

/-! ## Forms with a far representative -/

/-- **A continuous anti-linear form along `c.fold` with a representative carried by the far part
of the necks vanishes on the disc cores and on the necks below `σ`**: at `σ(s, t)` for
`s₀ + 1 ≤ s < σ`. -/
theorem ntbg_eq_zero_of_far {ξ : Form E2 T.X} (hc : IsContForm c.fold ξ)
    (ha : ∀ y, ξ y ∈ T.X.antiLinearForms jStd (c.fold y) y)
    {v : (fibreBlocks C.A C.δ C.h0 C.hmono) 0}
    (h : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ v)
    {σ : ℝ} (hv : ntIsFar σ v) :
    (∀ i (p : ℝ × ℝ), p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
      ξ (T.X.discPt (C.A.center i) (C.A.ε i) p) = 0) ∧
    ∀ j (p : ℝ × ℝ), C.A.s0 j + 1 ≤ p.1 → p.1 < σ → ξ (T.X.polar (C.A.hol j) p) = 0 := by
  refine ⟨fun i p hp => ?_, fun j p hp1 hp2 => ?_⟩
  · refine ntbg_eq_zero_on_disc (A := C.ntAtlas) hc i (fun d k => ?_) hp
    refine (h.1 i d k).symm.trans ?_
    have e : fDiscBlock (A := C.ntAtlas) v i d k = 0 := by
      change v.1 (i, d, k) = 0
      rw [hv.1]; rfl
    convert (val_zero_ae (k := 2) (hd := Neck.δ_nonneg C.δ C.h0 C.hmono 0)) using 3
    exact congrArg Subtype.val e
  · have hZ := nodeFib_isClosed_zero c.contMDiff_fold.continuous hc
    have hU : closure (T.X.polar (C.A.hol j) '' (Ioo (C.A.s0 j + 1) σ ×ˢ Ioo (0 : ℝ) 1)) ⊆
        {y | ξ y = 0} := closure_minimal (by
      rintro _ ⟨q, ⟨⟨hs, hsσ⟩, ht0, ht1⟩, rfl⟩
      exact ntbg_eq_zero_on_neck C hc ha h j isOpen_Iio (fun k => (hv.2 (j, k)).mono
        fun x hx hxI => hx (le_of_lt (mem_Iio.1 hxI))) hs hsσ ht0 ht1) hZ
    have he : T.X.polar (C.A.hol j) p = T.X.polar (C.A.hol j) (p.1, Int.fract p.2) := by
      rw [← polar_add_int (C.A.hol j) p.1 (Int.fract p.2) ⌊p.2⌋, Int.fract_add_floor]
    rw [he]
    refine hU (image_closure_subset_closure_image (ntbg_continuous_polar C j)
      ⟨_, ?_, rfl⟩)
    rw [closure_prod_eq, closure_Ioo (by linarith), closure_Ioo (by norm_num)]
    exact ⟨⟨hp1, hp2.le⟩, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- **A continuous anti-linear form along `c.fold` with representative `0` is `0`**, the nodal
points included. -/
theorem ntbg_eq_zero_of_rep_zero {ξ : Form E2 T.X} (hc : IsContForm c.fold ξ)
    (ha : ∀ y, ξ y ∈ T.X.antiLinearForms jStd (c.fold y) y)
    (h : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ 0) : ξ = 0 := by
  have hf : ∀ σ : ℝ, _ := fun σ => ntbg_eq_zero_of_far C hc ha h (ntFi_isFar_zero σ)
  have hZ := nodeFib_isClosed_zero c.contMDiff_fold.continuous hc
  funext y
  rcases C.A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · exact (hf 0).1 i p hp
  · have hU : closure (T.X.polar (C.A.hol j) '' Ici (C.A.s0 j + 1) ×ˢ {1 / 2}) ⊆
        {y | ξ y = 0} := closure_minimal (by
      rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
      exact (hf (q.1 + 1)).2 j q hq (by linarith)) hZ
    refine hU (mem_closure_of_tendsto (f := fun s : ℝ => T.X.polar (C.A.hol j) (s, 1 / 2))
      (b := atTop) ?_ ?_)
    · have ht : Tendsto (fun s : ℝ => (C.A.hol j).symm (expPolar (s, 1 / 2))) atTop
          (𝓝 ((C.A.hol j).symm 0)) :=
        ((C.hG.smooth_symm j).continuous.tendsto 0).comp nodeFib_tendsto_expPolar
      rw [nodeFib_polar_symm_zero (A := C.A) j] at ht
      exact ht
    · filter_upwards [eventually_ge_atTop (C.A.s0 j + 1)] with s hs
      exact ⟨(s, 1 / 2), ⟨hs, rfl⟩, rfl⟩
  · exact (hf (p.1 + 1)).2 j p hp (by linarith)


/-! ## The section of the chart -/

section SecF

variable (L : LocalAddition E2 S2)

/-- **`f_c(η)(y)` is anti-linear** for `(j, jStd(c(y)))` where the transport is invertible. -/
theorem ntbg_secF_mem (η : Section E2 T.X) (y : T.X.S)
    (h : IsUnit (L.transport jStd (c.fold y) (η y))) :
    ntSecF c L η y ∈ T.X.antiLinearForms jStd (c.fold y) y := by
  obtain ⟨U, hU⟩ := h
  have hd := (NodalSurface.mem_antiLinearForms jStd T.X).1
    (NodalSurface.dbar_mem_antiLinearForms jStd T.X (ntExp c L η) y)
  have hc := L.transport_comp_J jStd (c.fold y) (η y)
  rw [← hU] at hc
  have hinv : ∀ x, (↑U⁻¹ : E2 →L[ℝ] E2) ((U : E2 →L[ℝ] E2) x) = x := fun x => by
    change ((↑U⁻¹ * ↑U : E2 →L[ℝ] E2)) x = x
    rw [Units.inv_mul]; rfl
  have hinv' : ∀ x, (U : E2 →L[ℝ] E2) ((↑U⁻¹ : E2 →L[ℝ] E2) x) = x := fun x => by
    change ((↑U * ↑U⁻¹ : E2 →L[ℝ] E2)) x = x
    rw [Units.mul_inv]; rfl
  have hcomm : ∀ x, jStd.J (c.fold y) ((↑U⁻¹ : E2 →L[ℝ] E2) x) =
      (↑U⁻¹ : E2 →L[ℝ] E2) (jStd.J (ntExp c L η y) x) := fun x => by
    have h1 : (U : E2 →L[ℝ] E2) (jStd.J (c.fold y) ((↑U⁻¹ : E2 →L[ℝ] E2) x)) =
        jStd.J (ntExp c L η y) x := by
      have h1' := congrArg (fun T : E2 →L[ℝ] E2 => T ((↑U⁻¹ : E2 →L[ℝ] E2) x)) hc
      simp only [ContinuousLinearMap.comp_apply, hinv'] at h1'
      exact h1'
    have h2 := congrArg (↑U⁻¹ : E2 →L[ℝ] E2) h1
    rwa [hinv] at h2
  rw [NodalSurface.mem_antiLinearForms]
  intro v
  change jStd.J (c.fold y) (Ring.inverse (L.transport jStd (c.fold y) (η y))
      (T.X.dbar jStd (ntExp c L η) y v)) =
    -(Ring.inverse (L.transport jStd (c.fold y) (η y))
      (T.X.dbar jStd (ntExp c L η) y (T.X.j.J y v)))
  rw [← hU, Ring.inverse_unit, hcomm, hd v, map_neg]

/-- **`f_c(η)(y) = 0 ↔ ∂̄(exp_c η)(y) = 0`** where the transport is invertible. -/
theorem ntbg_secF_eq_zero_iff (η : Section E2 T.X) (y : T.X.S)
    (h : IsUnit (L.transport jStd (c.fold y) (η y))) :
    ntSecF c L η y = 0 ↔ T.X.dbar jStd (ntExp c L η) y = 0 := by
  obtain ⟨U, hU⟩ := h
  have e : ntSecF c L η y = (↑U⁻¹ : E2 →L[ℝ] E2).comp (T.X.dbar jStd (ntExp c L η) y) := by
    change Ring.inverse (L.transport jStd (c.fold y) (η y)) ∘L _ = _
    rw [← hU, Ring.inverse_unit]
  rw [e]
  constructor
  · intro h0
    have := congrArg (fun M : E2 →L[ℝ] E2 => (U : E2 →L[ℝ] E2).comp M) h0
    simpa [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def] using this
  · intro h0
    rw [h0, ContinuousLinearMap.comp_zero]

/-- **`f_c(η) = 0 ↔ ∂̄(exp_c η) = 0`** where the transport is invertible at every point. -/
theorem ntbg_secF_zero_iff (η : Section E2 T.X)
    (h : ∀ y, IsUnit (L.transport jStd (c.fold y) (η y))) :
    ntSecF c L η = 0 ↔ T.X.dbar jStd (ntExp c L η) = 0 := by
  constructor
  · intro h0; funext y; exact (ntbg_secF_eq_zero_iff L η y (h y)).1 (congrFun h0 y)
  · intro h0; funext y; exact (ntbg_secF_eq_zero_iff L η y (h y)).2 (congrFun h0 y)

end SecF


/-! ## The zeros of the filled section -/

section Zeros

variable (hcap : NTNodeDiscs c)

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "VV" => Fin T.k → ℂ

/-- **The hypotheses on a point `x` of `E_c`**: on the ball of `ntN`, the caps of the node
cut-offs lie in the affine region for the section `η_x` of `x`, the transport along `exp_c(η_x)`
is invertible at every point and `f_c(η_x)` is continuous. -/
structure NTZeroHyp (x : (ntEuSc C) 0) : Prop where
  ball : ‖x‖ < ntRad C hcap
  cap : NTNodeCap C (ntKEta C x)
  unit : ∀ y, IsUnit (C.L.transport jStd (c.fold y) (ntKEta C x y))
  cont : IsContForm c.fold (ntSecF c C.L (ntKEta C x))

variable {C hcap}

lemma NTZeroHyp.rep {x : (ntEuSc C) 0} (H : NTZeroHyp C hcap x) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (ntSecF c C.L (ntKEta C x)) (ntN C hcap x).1 :=
  ntN_rep C hcap H.ball (ntKEta_spec C x).1 (ntKEta_spec C x).2.2.1 H.cap

lemma NTZeroHyp.anti {x : (ntEuSc C) 0} (H : NTZeroHyp C hcap x) (y : T.X.S) :
    ntSecF c C.L (ntKEta C x) y ∈ T.X.antiLinearForms jStd (c.fold y) y :=
  ntbg_secF_mem C.L _ y (H.unit y)

variable (C hcap)

/-- **The zeros of `ntN`**: under `NTZeroHyp`, `ntN x = 0` iff `exp_c(η_x)` is holomorphic on
every component, nodal points included. -/
theorem ntbg_ntN_eq_zero_iff {x : (ntEuSc C) 0} (H : NTZeroHyp C hcap x) :
    ntN C hcap x = 0 ↔ T.X.dbar jStd (ntExp c C.L (ntKEta C x)) = 0 := by
  rw [← ntbg_secF_zero_iff C.L _ H.unit]
  constructor
  · intro h0
    have hr := H.rep
    rw [h0] at hr
    exact ntbg_eq_zero_of_rep_zero C H.cont H.anti hr
  · intro h0
    have hr := H.rep
    rw [h0] at hr
    exact Subtype.ext (hr.unique isFormRep_zero)

/-- **The zeros of the filled section over `a = 0`**: under `NTZeroHyp`, `f′(0, x) = 0` iff
`exp_c(η_x)` is holomorphic on every component of the nodal surface. -/
theorem nt_fillG_zero_iff_axis (e : Fin T.k → SC 0) {x : (ntEuSc C) 0}
    (H : NTZeroHyp C hcap x) :
    ntFillG C hcap e ((0 : VV), x) = 0 ↔ T.X.dbar jStd (ntExp c C.L (ntKEta C x)) = 0 := by
  rw [ntFillG_zero]
  exact ntbg_ntN_eq_zero_iff C hcap H

lemma ntbg_val_sum {ι : Type*} (s : Finset ι) (f : ι → (ntFib C) 0) :
    ((∑ i ∈ s, f i : (ntFib C) 0).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) =
      ∑ i ∈ s, ((f i).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rfl

/-- **At a zero of `f′`, `ntN x` is carried by the far part of the necks**: for `‖a‖ < ntA0 C`
and `σ + 2 < R(aⱼ)/2 + s₀` at every node `j` with `aⱼ ≠ 0`. -/
theorem ntbg_ntN_isFar (e : Fin T.k → SC 0) {p : (parDom VV (ntEuSc C)) 0}
    (hp : ‖p.1‖ < ntA0 C) {σ : ℝ}
    (hσ : ∀ j, p.1 j ≠ 0 → ∀ j', σ + 2 < Neck.glLength (p.1 j) / 2 + C.A.s0 j')
    (h0 : ntFillG C hcap e p = 0) :
    ntIsFar σ ((ntN C hcap p.2).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) := by
  have e1 : ntN C hcap p.2 = -ntGl C e p + ntEAnti C e p.1 := by
    have h1 : ntFillG C hcap e p = ntN C hcap p.2 + ntGl C e p - ntEAnti C e p.1 := rfl
    rw [h1] at h0
    rw [← sub_eq_zero, ← h0]; abel
  have hj : ∀ j, ‖p.1 j‖ < (ntFiMod C j).r := fun j =>
    ((norm_le_pi_norm p.1 j).trans_lt hp).trans_le (ntA0_le C j)
  rw [e1]
  change ntIsFar σ (-((ntGl C e p).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) +
    ((ntEAnti C e p.1).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0))
  refine ntbg_isFar_add (ntbg_isFar_neg ?_) ?_
  · unfold ntGl
    rw [ntbg_val_sum]
    exact ntbg_isFar_sum _ fun j _ => ntGlJ_isFar C e j (hj j) (hσ j)
  · unfold ntEAnti
    rw [ntbg_val_sum]
    exact ntbg_isFar_sum _ fun j _ => ntEAntiJ_isFar C e j (hj j) (hσ j)

/-- **Over `a ≠ 0`, a zero of `f′` is holomorphic off the middle of the necks**: under
`NTZeroHyp` for `x`, if `f′(a, x) = 0`, `‖a‖ < ntA0 C` and `σ + 2 < R(aⱼ)/2 + s₀` at every node
`j` with `aⱼ ≠ 0`, then `∂̄(exp_c η_x) = 0` on the disc cores and at `σ(s, t)` for
`s₀ + 1 ≤ s < σ`. -/
theorem nt_fillG_zero_dbar_near (e : Fin T.k → SC 0) {p : (parDom VV (ntEuSc C)) 0}
    (hp : ‖p.1‖ < ntA0 C) (H : NTZeroHyp C hcap p.2) {σ : ℝ}
    (hσ : ∀ j, p.1 j ≠ 0 → ∀ j', σ + 2 < Neck.glLength (p.1 j) / 2 + C.A.s0 j')
    (h0 : ntFillG C hcap e p = 0) :
    (∀ i (q : ℝ × ℝ), q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
      T.X.dbar jStd (ntExp c C.L (ntKEta C p.2)) (T.X.discPt (C.A.center i) (C.A.ε i) q) = 0) ∧
    ∀ j (q : ℝ × ℝ), C.A.s0 j + 1 ≤ q.1 → q.1 < σ →
      T.X.dbar jStd (ntExp c C.L (ntKEta C p.2)) (T.X.polar (C.A.hol j) q) = 0 := by
  obtain ⟨h1, h2⟩ := ntbg_eq_zero_of_far C H.cont H.anti H.rep (ntbg_ntN_isFar C hcap e hp hσ h0)
  exact ⟨fun i q hq => (ntbg_secF_eq_zero_iff C.L _ _ (H.unit _)).1 (h1 i q hq),
    fun j q hq1 hq2 => (ntbg_secF_eq_zero_iff C.L _ _ (H.unit _)).1 (h2 j q hq1 hq2)⟩

/-! ## The hypotheses at `x = 0` -/

/-- **The centre is holomorphic**: `∂̄ c.fold = 0`. -/
theorem ntbg_dbar_fold : T.X.dbar jStd c.fold = 0 := by
  funext x
  refine (NodalSurface.dbar_eq_zero_iff jStd T.X c.fold x).2 ?_
  ext1 w
  exact c.fold_holo x w

lemma ntbg_kEta_zero : ntKEta C 0 = 0 :=
  ntKEta_eq C isContSection_zero isRep_zero

/-- **`NTZeroHyp` holds at `x = 0`** when `NTCapBall` holds on the ball of `ntN`. -/
theorem ntZeroHyp_zero (hb : NTCapBall C (ntRad C hcap)) : NTZeroHyp C hcap 0 := by
  have hk := ntbg_kEta_zero C
  have hex : ntExp c C.L (0 : Section E2 T.X) = c.fold := funext fun y => C.L.ex_zero _
  have hsec : ntSecF c C.L (ntKEta C 0) = 0 := by
    rw [hk]
    funext y
    change Ring.inverse _ ∘L T.X.dbar jStd (ntExp c C.L 0) y = 0
    rw [hex, ntbg_dbar_fold]
    exact ContinuousLinearMap.comp_zero _
  refine ⟨by rw [norm_zero]; exact ntRad_pos C hcap, ?_, fun y => ?_, ?_⟩
  · exact hb 0 (by rw [norm_zero]; exact ntRad_pos C hcap) _ (ntKEta_spec C 0).1
      (ntKEta_spec C 0).2.2.1
  · rw [hk]
    change IsUnit (C.L.transport jStd (c.fold y) 0)
    rw [C.L.transport_zero]
    exact isUnit_one
  · rw [hsec]
    intro z
    refine (continuousOn_const (c := (0 : E2 →L[ℝ] E2))).congr fun y _ => ?_
    change formAt c.fold z 0 y = (0 : E2 →L[ℝ] E2)
    ext v; simp [formAt]

end Zeros


/-! ## `sphTree2` -/

section Two

variable (C2 : NTChart sphTree2 ntCentre2) (hcap2 : NTNodeDiscs ntCentre2)

local notation "SC2" => sectionSc C2.A C2.δ C2.h0 C2.hmono (ntPart_secDense C2)

/-- `exp_c(η)` for the centre `ntCentre2` is `exp_{u₀}(η)` of `twoSpheres`. -/
lemma ntbg_exp_two (η : Section E2 twoSpheres) : ntExp ntCentre2 C2.L η = p1NPre C2.L η := by
  funext y
  change C2.L.ex ⟨ntCentre2.fold y, η y⟩ = C2.L.ex ⟨p1NFold y, η y⟩
  rw [ntCentre2_fold]

/-- **The zeros of the filled section of `sphTree2` over `a = 0`**: under `NTZeroHyp`,
`f′(0, x) = 0` iff the map `M_c ∘ exp_{u₀}(η_x)` of the nodal domain is holomorphic on both
spheres, for every centre `c` of `(S²)³`. -/
theorem nt_fillG_zero_iff_sphTree2 (e : Fin sphTree2.k → SC2 0) {x : (ntEuSc C2) 0}
    (H : NTZeroHyp C2 hcap2 x) (c : p1Conf3) :
    ntFillG C2 hcap2 e ((0 : Fin sphTree2.k → ℂ), x) = 0 ↔
      twoSpheres.dbar jStd (p1NMap0 C2.L c (ntKEta C2 x)) = 0 := by
  rw [nt_fillG_zero_iff_axis C2 hcap2 e H]
  change _ ↔ twoSpheres.dbar jStd (p1Mob c ∘ p1NPre C2.L (ntKEta C2 x)) = 0
  rw [p1nc_dbar_zero_iff]
  have he := ntbg_exp_two C2 (ntKEta C2 x)
  exact Eq.to_iff (congrArg (fun w => twoSpheres.dbar jStd w = 0) he)

end Two

/-- **`NTZeroHyp` is satisfiable on `sphTree2`**: there is a chart at `ntCentre2` with the local
addition `p1NLoc` for which it holds at `x = 0`. -/
theorem ntZeroHyp_sphTree2 :
    ∃ (C : NTChart sphTree2 ntCentre2) (hcap : NTNodeDiscs ntCentre2), C.L = p1NLoc ∧
      NTZeroHyp C hcap 0 := by
  obtain ⟨C, -, hL, -, -, -⟩ := nt_exists_chart_sphTree2
  have hcap : NTNodeDiscs ntCentre2 := ntNodeDiscs_std (T := sphTree2) {0} _
  exact ⟨C, hcap, hL, ntZeroHyp_zero C hcap (ntCapBall_p1NLoc C hL _)⟩

/-- **`NTZeroHyp` is satisfiable on `chain3`.** -/
theorem ntZeroHyp_chain3 :
    ∃ (C : NTChart chain3 ntCentre3) (hcap : NTNodeDiscs ntCentre3), C.L = p1NLoc ∧
      NTZeroHyp C hcap 0 := by
  obtain ⟨C, -, hL, -, -, -⟩ := nt_exists_chart_chain3
  have hcap : NTNodeDiscs ntCentre3 := ntNodeDiscs_std (T := chain3) {0} _
  exact ⟨C, hcap, hL, ntZeroHyp_zero C hcap (ntCapBall_p1NLoc C hL _)⟩

end GWMemoir
