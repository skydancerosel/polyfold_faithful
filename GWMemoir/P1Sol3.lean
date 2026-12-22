import GWMemoir.P1Sol2
import GWMemoir.P1Cls7Reg

/-!
# Regularity of the holomorphic stable maps into `S²`

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Definitions 1.1, 1.4 and §1.3 (pp. 3–8).

A stable map is of class `H³_loc` off the nodal points and continuous at them.  A solution of
`∂̄ u = 0` is therefore `C¹` with complex linear differential off the nodal points, so it is
holomorphic in holomorphic charts there, and by removable singularities everywhere.

* `p1so_good_of_memH`, **`p1so_contMDiffAt_of_isHlocNear`**: `H^k_loc ⊂ C¹` for `k ≥ 3`, for
  continuous maps on a surface with arbitrary charts.
* `P1soHolChart.Dsymm_I`: the inverse of a holomorphic chart is holomorphic.
* `p1soDu`, `P1soHoloAt`: the differential, and `du ∘ j = j ∘ du` at a point; `p1soRead`: a map
  read in holomorphic charts; `p1so_read_differentiableAt`, `p1so_of_read`: complex
  differentiability of the reading and the converse.
* `P1soHol`: smooth holomorphic maps; `p1so_hol_of_finite`: removable singularities;
  **`p1so_hol_of_solution`**: a holomorphic stable map is smooth and holomorphic everywhere.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Complex (I)
open Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. `H³_loc ⊂ C¹` on an arbitrary surface -/

lemma p1so_disc_sub : areaHDisc ⊆ (univ : Set ℝ) ×ˢ Ioc (0 : ℝ) 1 :=
  areaHDisc_sub.trans (prod_mono le_rfl Ioo_subset_Ioc_self)

lemma p1so_integrableOn_smul {f φ : ℝ × ℝ → ℝ} (hf : LocallyIntegrableOn f areaHDisc)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ areaHDisc) :
    IntegrableOn (fun x => φ x • f x) areaHDisc := by
  have h1 := (hf.integrableOn_compact_subset hφs hφc).continuousOn_mul hφ.continuousOn hφc
  refine IntegrableOn.of_forall_sdiff_eq_zero h1 isOpen_areaHDisc.measurableSet fun x hx => ?_
  rw [image_eq_zero_of_notMem_tsupport hx.2, zero_smul]

/-- **A function of class `MemH k 0`, continuous on the disc**, agrees there with a function which
represents an element of `H^{k,0}(ℝ × S¹)`. -/
lemma p1so_good_of_memH {k : ℕ} {F : ℝ × ℝ → ℝ} (h : MemH k 0 F)
    (hc : ContinuousOn F areaHDisc) : ∃ G, SobInvGood k G ∧ EqOn G F areaHDisc := by
  obtain ⟨g, hg, hgL⟩ := h 0 0 (Nat.zero_le _)
  have hL : MemLp g 2 cyl := memLp_of_weighted le_rfl hgL
  have hFg : ∀ φ, IsTest φ → ∫ x, F x * φ x ∂cyl = ∫ x, g x * φ x ∂cyl := fun φ hφ => by
    have := hg φ hφ
    simpa [pD] using this
  have hgood : SobInvGood k g := sobInvGood_of hL fun a b hab => by
    obtain ⟨gab, h1, h2⟩ := h a b hab
    exact ⟨gab, fun φ hφ => by rw [← hFg _ (hφ.pD a b)]; exact h1 φ hφ, h2⟩
  have hDm : MeasurableSet areaHDisc := isOpen_areaHDisc.measurableSet
  -- `F = g` a.e. on the disc
  have hae : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∈ areaHDisc → F x - g x = 0 := by
    have hgl : LocallyIntegrableOn g areaHDisc volume := by
      have h1 : LocallyIntegrable g cyl := hL.locallyIntegrable (by norm_num)
      intro x hx
      obtain ⟨U, hU, hgU⟩ := h1 x
      refine ⟨U ∩ areaHDisc, inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin, ?_⟩
      rw [cyl_eq_restrict] at hgU
      have h2 : IntegrableOn g (U ∩ areaHDisc) (volume.restrict (univ ×ˢ Ioc (0 : ℝ) 1)) :=
        hgU.mono_set inter_subset_left
      rw [IntegrableOn, Measure.restrict_restrict_of_subset
        (inter_subset_right.trans p1so_disc_sub)] at h2
      exact h2
    refine isOpen_areaHDisc.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hc.locallyIntegrableOn hDm).sub hgl) fun φ hφ hφc hφs => ?_
    have hχ : ∀ x, sobInv_χ x * φ x = φ x := fun x => by
      by_cases hx : x ∈ areaHDisc
      · rw [sobInv_χ_eq_one (le_of_lt hx), one_mul]
      · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφs h), mul_zero]
    have hper : nodeSec_per φ =ᵐ[cyl] φ :=
      (nodeSec_per_ae_eq φ).trans (Eventually.of_forall fun x => hχ x)
    have key := hFg _ (nodeSec_isTest_per hφ)
    have e1 : ∀ f : ℝ × ℝ → ℝ, ∫ x, f x * nodeSec_per φ x ∂cyl = ∫ x in areaHDisc, φ x • f x := by
      intro f
      have h1 : ∫ x, f x * nodeSec_per φ x ∂cyl = ∫ x, φ x • f x ∂cyl :=
        integral_congr_ae (hper.mono fun x hx => by dsimp only; rw [hx, mul_comm, smul_eq_mul])
      rw [h1, cyl_eq_restrict]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (MeasurableSet.univ.prod
        measurableSet_Ioc) p1so_disc_sub fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport fun h => hx.2 (hφs h), zero_smul]
    rw [e1, e1] at key
    have h0 : ∫ x, φ x • (F x - g x) = ∫ x in areaHDisc, φ x • (F x - g x) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφs h), zero_smul]).symm
    have hi1 : IntegrableOn (fun x => φ x • F x) areaHDisc := by
      exact p1so_integrableOn_smul (hc.locallyIntegrableOn hDm) hφ.continuous hφc hφs
    have hi2 : IntegrableOn (fun x => φ x • g x) areaHDisc := by
      exact p1so_integrableOn_smul hgl hφ.continuous hφc hφs
    simp only [smul_sub] at h0 ⊢
    rw [h0, integral_sub hi1 hi2, key, sub_self]
  classical
  refine ⟨areaHDisc.piecewise F g, hgood.congr_ae ?_, fun x hx => piecewise_eq_of_mem _ _ _ hx⟩
  rw [cyl_eq_restrict]
  refine ae_restrict_of_ae ?_
  filter_upwards [hae] with x hx
  by_cases hxD : x ∈ areaHDisc
  · rw [piecewise_eq_of_mem _ _ _ hxD]; linarith [hx hxD]
  · rw [piecewise_eq_of_notMem _ _ _ hxD]

section Surface

variable {m : ℕ} (X : NodalSurface m)

/-- **`H^k_loc ⊂ C¹`, `k ≥ 3`, for continuous maps into `S²`**, on a surface with arbitrary
charts. -/
theorem p1so_contMDiffAt_of_isHlocNear {k : ℕ} (hk : 3 ≤ k) {u : X.S → S2} (hu : Continuous u)
    {x : X.S} (h : X.IsHlocNear (E := E2) k u x) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 u x := by
  obtain ⟨ε, hε, hmaps, hH⟩ := h
  set ψ := extChartAt 𝓘(ℝ, E2) x with hψ
  set φ := extChartAt 𝓘(ℝ, E2) (u x) with hφ
  have hpl : ∀ p, X.place x ε p = sobInv_pl sobInv_LE2 (ψ x) ε p := fun p => rfl
  set V : ℝ × ℝ → E2 := fun p => φ (u (ψ.symm (X.place x ε p))) with hV
  have hD : ∀ p ∈ areaHDisc, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8 := fun p hp => by
    have : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 16 := hp
    linarith
  have hplc : Continuous (X.place x ε) := (sobInv_contDiff_pl sobInv_LE2 (ψ x) ε).continuous
  have hVc : ContinuousOn V areaHDisc := fun p hp => by
    obtain ⟨h1, h2⟩ := hmaps p (hD p hp)
    exact (ContinuousAt.comp (g := φ) (f := fun p => u (ψ.symm (X.place x ε p)))
      (continuousAt_extChartAt' h2) (hu.continuousAt.comp
        (ContinuousAt.comp (g := ψ.symm) (f := X.place x ε)
          (continuousAt_extChartAt_symm'' h1) hplc.continuousAt))).continuousWithinAt
  have hV1 : ContDiffOn ℝ 1 V areaHDisc := by
    refine areaH_contDiffOn_of_forall_clm fun ℓ => ?_
    have hF := p1so_good_of_memH (hH ℓ)
      (((sobInv_contDiff_χ.continuous.continuousOn).mul (ℓ.continuous.comp_continuousOn hVc)))
    obtain ⟨G, hG, hGe⟩ := hF
    have hGc : ContinuousOn G areaHDisc :=
      ((sobInv_contDiff_χ.continuous.continuousOn).mul
        (ℓ.continuous.comp_continuousOn hVc)).congr hGe
    refine (areaH_contDiffOn_of_good (hG.mono hk) hGc).congr fun p hp => ?_
    rw [hGe hp]
    have : Real.smoothTransition (2 - 16 * (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2)) = 1 :=
      sobInv_χ_eq_one (le_of_lt hp)
    change ℓ (V p) = Real.smoothTransition (2 - 16 * (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2)) * ℓ (V p)
    rw [this, one_mul]
  -- the reading `φ ∘ u ∘ ψ⁻¹` is `C¹` at `ψ x`
  have hr : ContDiffAt ℝ 1 (fun y => φ (u (ψ.symm y))) (ψ x) := by
    have e : (fun y => φ (u (ψ.symm y))) = V ∘ sobInv_plInv sobInv_LE2 (ψ x) ε := by
      funext y
      simp only [hV, Function.comp_apply, hpl, sobInv_pl_plInv sobInv_LE2 (ψ x) hε.ne']
    have hz : sobInv_plInv sobInv_LE2 (ψ x) ε (ψ x) = ((0 : ℝ), (1 / 2 : ℝ)) := by
      simp [sobInv_plInv]
    rw [e]
    refine (hV1.contDiffAt (isOpen_areaHDisc.mem_nhds ?_)).comp _
      ((sobInv_contDiff_plInv sobInv_LE2 (ψ x) ε).contDiffAt.of_le (by simp))
    rw [hz]; exact areaHDisc_center
  rw [contMDiffAt_iff]
  refine ⟨hu.continuousAt, ?_⟩
  rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
  exact hr

/-! ## 2. Holomorphic charts and their inverses -/

variable {X}

namespace P1soHolChart

variable {φ : OpenPartialHomeomorph X.S ℂ} (h : P1soHolChart X φ) {z : ℂ}

/-- `Dφ⁻¹(z)`. -/
def Dsymm (φ : OpenPartialHomeomorph X.S ℂ) (z : ℂ) : ℂ →L[ℝ] E2 :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm z

include h

lemma mdiff {y : X.S} (hy : y ∈ φ.source) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ y :=
  (h.smooth y hy).mdifferentiableAt (by simp)

lemma mdiff_symm (hz : z ∈ φ.target) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm z :=
  (h.smooth_symm z hz).mdifferentiableAt (by simp)

lemma D_Dsymm (hz : z ∈ φ.target) (v : ℂ) : X.areaMD φ (φ.symm z) (Dsymm φ z v) = v := by
  have hd := h.mdiff (φ.map_target hz)
  have e : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (φ.symm z)).comp
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm z) = ContinuousLinearMap.id ℝ ℂ := by
    rw [← mfderiv_comp z hd (h.mdiff_symm hz)]
    have : (φ ∘ φ.symm) =ᶠ[𝓝 z] id := by
      filter_upwards [φ.open_target.mem_nhds hz] with w hw using φ.right_inv hw
    rw [this.mfderiv_eq, mfderiv_id]
    rfl
  exact congrArg (fun T : ℂ →L[ℝ] ℂ => T v) e

lemma Dsymm_D (hz : z ∈ φ.target) (v : E2) : Dsymm φ z (X.areaMD φ (φ.symm z) v) = v := by
  have hs := φ.map_target hz
  have hd := h.mdiff_symm (z := φ (φ.symm z)) (φ.map_source hs)
  have e : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (φ (φ.symm z))).comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (φ.symm z)) = ContinuousLinearMap.id ℝ E2 := by
    rw [← mfderiv_comp (φ.symm z) hd (h.mdiff hs)]
    have : (φ.symm ∘ φ) =ᶠ[𝓝 (φ.symm z)] id := by
      filter_upwards [φ.open_source.mem_nhds hs] with w hw using φ.left_inv hw
    rw [this.mfderiv_eq, mfderiv_id]
    rfl
  have e' := congrArg (fun T : E2 →L[ℝ] E2 => T v) e
  rw [φ.right_inv hz] at e'
  exact e'

/-- `φ⁻¹` is holomorphic. -/
lemma Dsymm_I (hz : z ∈ φ.target) (v : ℂ) :
    Dsymm φ z (I * v) = X.j.J (φ.symm z) (Dsymm φ z v) := by
  have h1 := h.holo _ (φ.map_target hz) (Dsymm φ z v)
  rw [h.D_Dsymm hz] at h1
  rw [← h1, h.Dsymm_D hz]

end P1soHolChart

/-! ## 3. Maps into `S²` read in holomorphic charts -/

/-- The differential `du(y)` in the standard coordinates of the tangent spaces. -/
def p1soDu (X : NodalSurface m) (u : X.S → S2) (y : X.S) : E2 →L[ℝ] E2 :=
  mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y

/-- `du ∘ j = j ∘ du` at the point `y`. -/
def P1soHoloAt (X : NodalSurface m) (u : X.S → S2) (y : X.S) : Prop :=
  ∀ v, p1soDu X u y (X.j.J y v) = jStdMap (u y) (p1soDu X u y v)

section Read

variable {φ : OpenPartialHomeomorph X.S ℂ} (h : P1soHolChart X φ) {s : ℝ} (hs : s ^ 2 = 1)
  {u : X.S → S2} {z : ℂ}

/-- The map `u` read in the charts `φ` and `σ_s`. -/
def p1soRead (φ : OpenPartialHomeomorph X.S ℂ) (hs : s ^ 2 = 1) (u : X.S → S2) (z : ℂ) : ℂ :=
  holChart s hs (u (φ.symm z))

include h

/-- The real differential of the reading. -/
lemma p1so_read_fderiv (hz : z ∈ φ.target)
    (hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u (φ.symm z))
    (hm : u (φ.symm z) ∈ (holChart s hs).source) :
    HasFDerivAt (p1soRead φ hs u) ((DsigS s hs (u (φ.symm z))).comp
      ((p1soDu X u (φ.symm z)).comp
        (P1soHolChart.Dsymm φ z))) z := by
  have hσ := (holChart_holo s hs _ hm).1
  have hτ := h.mdiff_symm hz
  have hcomp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (holChart s hs ∘ (u ∘ φ.symm)) z :=
    hσ.comp z (hd.comp z hτ)
  have hdiff : DifferentiableAt ℝ (p1soRead φ hs u) z :=
    mdifferentiableAt_iff_differentiableAt.1 hcomp
  have e : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (holChart s hs ∘ (u ∘ φ.symm)) z :
      ℂ →L[ℝ] ℂ) = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (holChart s hs) (u (φ.symm z))).comp
        ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u (φ.symm z)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm z)) := by
    rw [mfderiv_comp z hσ (hd.comp z hτ), mfderiv_comp z hd hτ]
    rfl
  rw [mfderiv_eq_fderiv] at e
  have := hdiff.hasFDerivAt
  rwa [show fderiv ℝ (p1soRead φ hs u) z = _ from e] at this

/-- **A holomorphic map read in holomorphic charts is complex differentiable.** -/
theorem p1so_read_differentiableAt (hz : z ∈ φ.target)
    (hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u (φ.symm z))
    (hm : u (φ.symm z) ∈ (holChart s hs).source) (hh : P1soHoloAt X u (φ.symm z)) :
    DifferentiableAt ℂ (p1soRead φ hs u) z := by
  have hf := p1so_read_fderiv h hs hz hd hm
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hf.differentiableAt, ?_⟩
  rw [hf.fderiv]
  have h1 := h.Dsymm_I hz 1
  rw [mul_one] at h1
  rw [smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, hh,
    DsigS_j s hs _ hm]
  rfl

/-- **Conversely**, a continuous map whose reading is complex differentiable near `φ(x)` is
smooth at `x`, with `du ∘ j = j ∘ du` there. -/
theorem p1so_of_read {x : X.S} (hx : x ∈ φ.source) (hu : ContinuousAt u x)
    (hm : u x ∈ (holChart s hs).source)
    (hg : ∀ᶠ z in 𝓝 (φ x), DifferentiableAt ℂ (p1soRead φ hs u) z) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u x ∧ P1soHoloAt X u x := by
  have hga : AnalyticAt ℂ (p1soRead φ hs u) (φ x) := by
    obtain ⟨V, hV, hVo, hxV⟩ := _root_.eventually_nhds_iff.1 hg
    exact DifferentiableOn.analyticAt (fun z hz => (hV z hz).differentiableWithinAt)
      (hVo.mem_nhds hxV)
  have hgs : ContDiffAt ℝ ∞ (p1soRead φ hs u) (φ x) :=
    (hga.contDiffAt (n := ∞)).restrict_scalars ℝ
  have heq : u =ᶠ[𝓝 x] (holChart s hs).symm ∘ (p1soRead φ hs u ∘ φ) := by
    filter_upwards [φ.open_source.mem_nhds hx,
      hu.preimage_mem_nhds ((holChart s hs).open_source.mem_nhds hm)] with y hy hym
    simp only [Function.comp_apply, p1soRead, φ.left_inv hy]
    exact ((holChart s hs).left_inv hym).symm
  have hτs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (holChart s hs).symm (p1soRead φ hs u (φ x)) :=
    (contMDiff_holChart_symm s hs).contMDiffAt
  have hsm : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u x :=
    (hτs.comp x (hgs.contMDiffAt.comp x (h.smooth x hx))).congr_of_eventuallyEq heq
  refine ⟨hsm, fun v => ?_⟩
  have hud := hsm.mdifferentiableAt (by simp)
  have hz : φ x ∈ φ.target := φ.map_source hx
  have hxx : φ.symm (φ x) = x := φ.left_inv hx
  have hf := p1so_read_fderiv h hs hz (by rw [hxx]; exact hud) (by rw [hxx]; exact hm)
  have hcr := (differentiableAt_complex_iff_differentiableAt_real.1 hga.differentiableAt).2
  have hL : ∀ w, fderiv ℝ (p1soRead φ hs u) (φ x) (I * w) =
      I * fderiv ℝ (p1soRead φ hs u) (φ x) w := fun w => by
    have h1 := (hga.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [h1]
    change fderiv ℂ (p1soRead φ hs u) (φ x) (I * w) = I * fderiv ℂ (p1soRead φ hs u) (φ x) w
    rw [← smul_eq_mul, map_smul, smul_eq_mul]
  rw [hf.fderiv, hxx] at hL
  have h2 := hL (X.areaMD φ x v)
  have hj : P1soHolChart.Dsymm φ (φ x) (I * X.areaMD φ x v) = X.j.J x v := by
    have := h.Dsymm_I hz (X.areaMD φ (φ.symm (φ x)) v)
    rw [h.Dsymm_D hz, hxx] at this
    exact this
  have hv : P1soHolChart.Dsymm φ (φ x) (X.areaMD φ x v) = v := by
    have := h.Dsymm_D hz v
    rwa [hxx] at this
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hj, hv,
    ← DsigS_j s hs _ hm] at h2
  have hi := injective_DsigS s hs (holChart s hs (u x))
  rw [(holChart s hs).left_inv hm] at hi
  exact hi h2

end Read

/-! ## 4. Holomorphic stable maps are smooth -/

/-- **Smooth holomorphic maps `S → S²`.** -/
structure P1soHol (X : NodalSurface m) (u : X.S → S2) : Prop where
  smooth : ∀ x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u x
  holo : ∀ x, P1soHoloAt X u x

/-- `∂̄_{jStd} u = 0` at `y` is `du ∘ j = j ∘ du` at `y`. -/
theorem p1so_holo_of_dbar {u : X.S → S2} {y : X.S} (hcr : X.dbar jStd u y = 0) :
    P1soHoloAt X u y := by
  intro v
  set T : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y with hT
  have h1 : X.dbar jStd u y v = 0 := by rw [hcr]; rfl
  change (1 / 2 : ℝ) • (T v + jStdMap (u y) (T (X.j.J y v))) = 0 at h1
  have h2 : T v + jStdMap (u y) (T (X.j.J y v)) = 0 :=
    (smul_eq_zero.1 h1).resolve_left (by norm_num)
  have hJJ : ∀ (q : S2) (w : E2), jStdMap q (jStdMap q w) = -w := fun q w => by
    have := congrArg (fun L => L w) (jStdMap_sq q)
    simpa using this
  have h3 := congrArg (jStdMap (u y)) h2
  rw [map_add, hJJ, map_zero] at h3
  rw [add_neg_eq_zero] at h3
  exact h3.symm

/-- **Removable singularities**: a continuous map which is differentiable and holomorphic off a
finite set is smooth and holomorphic everywhere. -/
theorem p1so_hol_of_finite {u : X.S → S2} (hu : Continuous u) {N : Set X.S} (hN : N.Finite)
    (hd : ∀ x ∉ N, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u x) (hh : ∀ x ∉ N, P1soHoloAt X u x) :
    P1soHol X u := by
  have key : ∀ x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u x ∧ P1soHoloAt X u x := by
    intro x
    obtain ⟨φ, hφ, hx, -⟩ := p1so_exists_holChart X x
    obtain ⟨s, hs, hm⟩ : ∃ (s : ℝ) (hs : s ^ 2 = 1), u x ∈ (holChart s hs).source := by
      rcases p1cls_mem_source_or (u x) with h | h
      exacts [⟨1, _, h⟩, ⟨-1, _, h⟩]
    refine p1so_of_read hφ hs hx hu.continuousAt hm ?_
    set W : Set X.S := (N \ {x})ᶜ ∩ (φ.source ∩ u ⁻¹' (holChart s hs).source) with hW
    have hWo : IsOpen W := (hN.subset sdiff_subset).isClosed.isOpen_compl.inter
      (φ.open_source.inter ((holChart s hs).open_source.preimage hu))
    set V : Set ℂ := φ.target ∩ φ.symm ⁻¹' W with hV
    have hVo : IsOpen V := φ.symm.isOpen_inter_preimage hWo
    have hxV : φ x ∈ V := ⟨φ.map_source hx, by
      rw [mem_preimage, φ.left_inv hx]; exact ⟨fun h => h.2 rfl, hx, hm⟩⟩
    have hdiff : ∀ z ∈ V, z ≠ φ x → DifferentiableAt ℂ (p1soRead φ hs u) z := by
      intro z hz hne
      have hn : φ.symm z ∉ N := fun hzN => by
        refine hz.2.1 ⟨hzN, fun h => hne ?_⟩
        rw [← mem_singleton_iff.1 h, φ.right_inv hz.1]
      exact p1so_read_differentiableAt hφ hs hz.1 (hd _ hn) hz.2.2.2 (hh _ hn)
    have hc : ContinuousAt (p1soRead φ hs u) (φ x) := by
      refine ContinuousAt.comp (g := holChart s hs) (f := fun z => u (φ.symm z))
        ((holChart s hs).continuousAt (by rw [φ.left_inv hx]; exact hm)) ?_
      exact hu.continuousAt.comp (φ.continuousAt_symm (φ.map_source hx))
    have hdx : DifferentiableAt ℂ (p1soRead φ hs u) (φ x) := by
      refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
        hc).differentiableAt
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hxV), self_mem_nhdsWithin]
        with z hz hne using hdiff z hz hne
    filter_upwards [hVo.mem_nhds hxV] with z hz
    rcases eq_or_ne z (φ x) with h | h
    · rw [h]; exact hdx
    · exact hdiff z hz h
  exact ⟨fun x => (key x).1, fun x => (key x).2⟩

/-- **A holomorphic stable map into `S²` is smooth and holomorphic at every point of its domain**,
the nodal points included. -/
theorem p1so_hol_of_solution {m k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (α : StableMap omS2 m k δ)
    (h : α.IsHolomorphic jStd) : P1soHol α.dom α.u := by
  refine p1so_hol_of_finite α.continuous α.dom.finite_nodalPts (fun x hx => ?_)
    fun x _ => p1so_holo_of_dbar (h x)
  exact (p1so_contMDiffAt_of_isHlocNear α.dom hk α.continuous
    (α.regular x fun p hp hxp => hx ⟨p, hp, hxp⟩)).mdifferentiableAt (by simp)

end Surface

end GWMemoir
