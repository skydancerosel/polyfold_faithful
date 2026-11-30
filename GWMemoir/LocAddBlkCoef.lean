import GWMemoir.LocAddBlkGam

/-!
# The coefficient functions of the change of coordinates at the Möbius centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), on
`sphere3`, `Q = S²`, at `u = id`, for `ex' = φ_l^*ex`.  For a disc centre `z`:

* `lbU z`: the open set of `(x, c)` where `ex'(q, T(x) c)` lies in the hemisphere of `q`, the
  radial transport along `τ` is invertible, `lbGam` is smooth (`LbGood`), `‖G − 1‖ < 1/2` for the
  chart reading `G = lbG` of `Γ`, and `φ_l(ex(q, T(x) c))` lies in the hemisphere of `φ_l q`
  (**`isOpen_lbU`**); it contains `(x, 0)` wherever `φ_l q` lies in the chart at `φ_l z`
  (`mem_lbU_zero`);
* `lbS ε z (x, c) = ρ(|Dι(x) c|) c`: the vector `c` shrunk to `|ι T(x) c| ≤ ε` by a cut-off of
  its length in `ℝ³`, so that `(x, lbS)` stays in `lbU` for every `c` (`norm_lbS_le`);
* the constants `lbE0` (a tube in `lbU` over the discs), `lbEN`, `lbE1`;
* the coefficient functions of the `2 + 2` variables `(p, c)`, vanishing at `0`:
  `lbgT`, `lbgTI` (for `τ`, `τ⁻¹`, cut off as in `GWMemoir.s2gP`) and `lbgN`, `lbgN'` (the entries
  of `M − 1` and `M⁻¹ − 1` for `M = 1 + χ(p)(G(place p, lbS c) − 1)`, invertible for all `(p, c)`),
  all `C^∞` (**`contDiff_lbgT`**, **`contDiff_lbgTI`**, **`contDiff_lbgN`**, **`contDiff_lbgN'`**).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

variable {l : ℝ} (hl : 0 < l)

/-! ## 1. The good set -/

section Good

variable (z : S2)
include hl

/-- The chart reading of `Γ` along `τ`. -/
def lbG (xc : E2 × E2) : E2 →L[ℝ] E2 := (mobAut hl).lbGam z xc.1 xc.2 (lbT z l xc)

/-- **The good set** of a disc centre `z`. -/
def lbU : Set (E2 × E2) := {xc | 0 < inner ℝ (s2Inc z xc.1) (lbY z l xc) ∧
  (xc.1, lbT z l xc) ∈ s2Good jStd z ∧ (mobAut hl).LbGood z xc (lbT z l xc) ∧
  ‖lbG hl z xc - 1‖ < 1 / 2 ∧ 0 < inner ℝ (mobF l (s2Inc z xc.1)) (lbY2 z l xc)}

lemma continuous_inner_lbY : Continuous fun xc : E2 × E2 => inner ℝ (s2Inc z xc.1) (lbY z l xc) :=
  ((contDiff_s2Inc z).comp contDiff_fst).continuous.inner (contDiff_lbY hl z).continuous

lemma continuous_inner_lbY2 :
    Continuous fun xc : E2 × E2 => inner ℝ (mobF l (s2Inc z xc.1)) (lbY2 z l xc) :=
  (contDiff_mobF_s2Inc hl z).continuous.inner (contDiff_lbY2 hl z).continuous

lemma contDiffAt_lbT {xc : E2 × E2} (h : 0 < inner ℝ (s2Inc z xc.1) (lbY z l xc)) :
    ContDiffAt ℝ ∞ (lbT z l) xc :=
  (contDiffOn_lbT hl z).contDiffAt ((isOpen_lbDomT hl z).mem_nhds (ne_of_gt h))

lemma contDiffAt_lbTI {xc : E2 × E2} (h : 0 < inner ℝ (mobF l (s2Inc z xc.1)) (lbY2 z l xc)) :
    ContDiffAt ℝ ∞ (lbTI z l) xc :=
  (contDiffOn_lbTI hl z).contDiffAt ((isOpen_lbDomTI hl z).mem_nhds (ne_of_gt h))

lemma contDiffAt_lbG {xc : E2 × E2} (h : xc ∈ lbU hl z) : ContDiffAt ℝ ∞ (lbG hl z) xc :=
  HolAutS2.contDiffAt_lbGam (contDiffAt_lbT hl z h.1) h.2.2.1

theorem isOpen_lbU : IsOpen (lbU hl z) := by
  refine isOpen_iff_mem_nhds.2 fun xc hxc => ?_
  obtain ⟨h1, h2, ⟨-, h3b, h3c, h3d, h3e⟩, h4, h5⟩ := hxc
  set Φ := mobAut hl
  have hT := contDiffAt_lbT hl z h1
  have hf : ContinuousAt (fun xc : E2 × E2 => (xc.1, lbT z l xc)) xc :=
    continuousAt_fst.prodMk hT.continuousAt
  have hq0 : lbq z xc.1 ∈ (chartAt E2 z).source := by
    rw [← extChartAt_source 𝓘(ℝ, E2)]; exact s2_symm_mem_source z xc.1
  have hφq : Continuous fun xc : E2 × E2 => Φ.φ (lbq z xc.1) :=
    Φ.smooth_φ.continuous.comp (HolAutS2.contMDiff_lbq_fst (z := z)).continuous
  have hφe : ContinuousAt (fun xc : E2 × E2 => Φ.φ (s2Ex z (xc.1, lbT z l xc))) xc :=
    (Φ.smooth_φ.continuous.comp (contMDiff_s2Ex z).continuous).continuousAt.comp hf
  have hP1 : ContinuousAt (fun xc : E2 × E2 => extChartAt 𝓘(ℝ, E2) (Φ.φ z) (Φ.φ (lbq z xc.1)))
      xc := (continuousAt_extChartAt' (by rwa [extChartAt_source])).comp hφq.continuousAt
  have hP2 : ContinuousAt (fun xc : E2 × E2 => tcMat Φ.φ z (lbq z xc.1) xc.2) xc := by
    have h := ((contMDiffAt_tcMat Φ.smooth_φ hq0 h3b).continuousAt.comp
      (contMDiff_s2_symm z).continuous.continuousAt).comp (continuousAt_fst (p := xc))
    exact h.clm_apply continuousAt_snd
  have hP := hP1.prodMk hP2
  have hG : ContinuousAt (fun xc : E2 × E2 => s2Gam jStd (Φ.φ z)
      (extChartAt 𝓘(ℝ, E2) (Φ.φ z) (Φ.φ (lbq z xc.1)), tcMat Φ.φ z (lbq z xc.1) xc.2)) xc := by
    have h := ((contDiffOn_s2Gam jStd (Φ.φ z)).continuousOn.continuousAt
      ((isOpen_s2Dom _).mem_nhds h3d)).comp_of_eq hP rfl
    unfold Function.comp at h
    exact h
  have hL := (contDiffAt_lbG hl z ⟨h1, h2, ⟨s2Good_sub jStd z h2, h3b, h3c, h3d, h3e⟩, h4, h5⟩)
    |>.continuousAt
  have hD : (xc.1, lbT z l xc) ∈ s2Good jStd z := h2
  filter_upwards [continuousAt_const.eventually_lt (continuous_inner_lbY hl z).continuousAt h1,
    hf.eventually_mem ((isOpen_s2Good (J := jStd) (z := z)).mem_nhds hD),
    hφq.continuousAt.eventually_mem ((chartAt E2 (Φ.φ z)).open_source.mem_nhds h3b),
    hφe.eventually_mem ((chartAt E2 (Φ.φ z)).open_source.mem_nhds h3c),
    hP.eventually_mem ((isOpen_s2Dom _).mem_nhds h3d),
    hG.eventually_mem (Units.isOpen.mem_nhds h3e),
    (hL.sub continuousAt_const).norm.eventually_lt continuousAt_const h4,
    continuousAt_const.eventually_lt (continuous_inner_lbY2 hl z).continuousAt h5]
    with xc' g1 g2 g3 g4 g5 g6 g7 g8
  exact ⟨g1, g2, ⟨s2Good_sub jStd z g2, g3, g4, g5, g6⟩, g7, g8⟩

/-- At `c = 0` the chart reading of `Γ` is the identity. -/
theorem lbG_zero (x : E2)
    (hq : (mobAut hl).φ (lbq z x) ∈ (extChartAt 𝓘(ℝ, E2) ((mobAut hl).φ z)).source) :
    lbG hl z (x, 0) = 1 := by
  have hv : (mobL hl).ex ⟨lbq z (x, (0 : E2)).1, lbv z (x, 0)⟩ ∈
      ncM_hemi (lbq z (x, (0 : E2)).1) := by
    refine hemi_of_inner_pos ?_
    rw [← lbY_eq hl, ← s2Inc_eq, inner_lbY_zero hl]; norm_num
  have h0 : lacTau (mobL hl) (lbq z x) (lbv z (x, 0)) = 0 := by
    rw [lbv_zero]; exact lacTau_zero (mobL hl) _
  have he0 : ncM_ex ⟨lbq z x, lacTau (mobL hl) (lbq z x) (lbv z (x, 0))⟩ = lbq z x := by
    rw [h0]; exact ncM_ex_zero _
  have hq0 := s2_symm_mem_source z x
  have h := HolAutS2.lbGam_eq x 0 hv (by rw [he0]; exact hq0) hq (by rw [he0]; exact hq)
  rw [lbG, lbT_eq hl z (x, 0) hv]
  erw [h]
  refine ContinuousLinearMap.ext fun w => ?_
  rw [lbv_zero, lacGam_zero]
  exact s2_tcc_inv' z _ hq0 w

/-- **`(x, 0)` lies in the good set** where `φ_l q` lies in the chart at `φ_l z`. -/
theorem mem_lbU_zero (x : E2)
    (hq : (mobAut hl).φ (lbq z x) ∈ (extChartAt 𝓘(ℝ, E2) ((mobAut hl).φ z)).source) :
    (x, (0 : E2)) ∈ lbU hl z := by
  have hT : lbT z l (x, 0) = 0 := lbT_zero hl z x
  have hq' : (mobAut hl).φ (lbq z x) ∈ (chartAt E2 ((mobAut hl).φ z)).source := by
    rwa [← extChartAt_source 𝓘(ℝ, E2)]
  have hE : s2Ex z (x, 0) = lbq z x := s2Ex_zero z x
  have hP : tcMat (mobAut hl).φ z (lbq z x) (0 : E2) = 0 := map_zero _
  refine ⟨by rw [inner_lbY_zero hl]; norm_num, ?_, ⟨?_, hq', ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hT]
    refine ⟨zero_mem_s2Dom z x, ?_⟩
    change IsUnit (s2Gam jStd z (x, 0)); rw [s2Gam_zero]; exact isUnit_one
  · rw [hT]; exact zero_mem_s2Dom z x
  · change (mobAut hl).φ (s2Ex z (x, lbT z l (x, 0))) ∈ _
    rw [hT, hE]; exact hq'
  · change (_, tcMat (mobAut hl).φ z (lbq z x) (0 : E2)) ∈ _
    rw [hP]; exact zero_mem_s2Dom _ _
  · change IsUnit (s2Gam jStd _ (_, tcMat (mobAut hl).φ z (lbq z x) (0 : E2)))
    rw [hP, s2Gam_zero]; exact isUnit_one
  · rw [lbG_zero hl z x hq, sub_self, norm_zero]; norm_num
  · rw [inner_lbY2_zero hl]; norm_num

end Good

/-! ## 2. Tubes and bounds over the discs -/

section Tube

lemma lb_tube {U : Set (E2 × E2)} (hU : IsOpen U) {K : Set E2} (hK : IsCompact K)
    (h : ∀ x ∈ K, (x, (0 : E2)) ∈ U) : ∃ ε > 0, ∀ x ∈ K, ∀ c : E2, ‖c‖ ≤ ε → (x, c) ∈ U := by
  have hKW : K ×ˢ ({0} : Set E2) ⊆ U := by
    rintro ⟨x, c⟩ ⟨hx, hc⟩
    rw [mem_singleton_iff] at hc
    subst hc
    exact h x hx
  obtain ⟨δ, hδ, hsub⟩ := (hK.prod isCompact_singleton).exists_cthickening_subset_open hU hKW
  refine ⟨δ, hδ, fun x hx c hc => hsub ?_⟩
  refine mem_cthickening_of_dist_le (x, c) (x, 0) δ _ ⟨hx, rfl⟩ ?_
  rw [Prod.dist_eq, dist_self, dist_zero_right]
  exact max_le hδ.le hc

variable (A : SectionAtlas (E := E2) sphere3 ncMU)

lemma lb_tube_all (U : Fin A.nd → Set (E2 × E2)) (hU : ∀ i, IsOpen (U i))
    (h : ∀ i, ∀ p ∈ KP, (sphere3.place (A.center i) (A.ε i) p, (0 : E2)) ∈ U i) :
    ∃ ε > 0, ∀ i, ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε →
      (sphere3.place (A.center i) (A.ε i) p, c) ∈ U i := by
  have hK : ∀ i, IsCompact (sphere3.place (A.center i) (A.ε i) '' KP) := fun i =>
    isCompact_KP.image (continuous_place (A.center i) (A.ε i))
  choose e he hs using fun i => lb_tube (hU i) (hK i) (by
    rintro _ ⟨p, hp, rfl⟩; exact h i p hp)
  rcases isEmpty_or_nonempty (Fin A.nd) with hn | hn
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min e
    exact ⟨e i₀, he i₀, fun i p hp c hc => hs i _ (mem_image_of_mem _ hp) c (hc.trans (hi₀ i))⟩

lemma lb_bound_all (F : Fin A.nd → E2 → ℝ) (hF : ∀ i, Continuous (F i)) :
    ∃ B, 0 ≤ B ∧ ∀ i, ∀ p ∈ KP, F i (sphere3.place (A.center i) (A.ε i) p) ≤ B := by
  choose C hC using fun i => isCompact_KP.exists_bound_of_continuousOn
    ((hF i).comp (continuous_place (A.center i) (A.ε i))).continuousOn
  refine ⟨∑ i, max (C i) 0, Finset.sum_nonneg fun i _ => le_max_right _ _, fun i p hp => ?_⟩
  have h1 := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hC i p hp))
  exact h1.trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun j _ => le_max_right (C j) 0) (Finset.mem_univ i)))

end Tube

/-! ## 3. Shrinking a vector to a given length in `ℝ³` -/

section Shrink

/-- A cut-off of the length in `ℝ³`: `1` for `‖w‖ ≤ ε/2`, `0` for `‖w‖² ≥ ε²/2`. -/
def lbBump (ε : ℝ) (w : E3) : ℝ := Real.smoothTransition (2 - 4 / ε ^ 2 * ‖w‖ ^ 2)

lemma contDiff_lbBump (ε : ℝ) : ContDiff ℝ ∞ (lbBump ε) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

lemma lbBump_eq_one {ε : ℝ} (hε : 0 < ε) {w : E3} (hw : ‖w‖ ≤ ε / 2) : lbBump ε w = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : ‖w‖ ^ 2 ≤ (ε / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have h2 : 4 / ε ^ 2 * ‖w‖ ^ 2 ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith
  linarith

lemma lbBump_eq_zero {ε : ℝ} (hε : 0 < ε) {w : E3} (hw : ε ^ 2 / 2 ≤ ‖w‖ ^ 2) :
    lbBump ε w = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h2 : 2 ≤ 4 / ε ^ 2 * ‖w‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

variable (ε : ℝ) (z : S2)

/-- `c ↦ ρ(|Dι(x) c|) c`, `ρ = lbBump ε`. -/
def lbS (xc : E2 × E2) : E2 := lbBump ε (fderiv ℝ (s2Inc z) xc.1 xc.2) • xc.2

lemma contDiff_fderiv_s2Inc_apply :
    ContDiff ℝ ∞ fun xc : E2 × E2 => fderiv ℝ (s2Inc z) xc.1 xc.2 :=
  (((contDiff_s2Inc z).fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply contDiff_snd

lemma contDiff_lbS : ContDiff ℝ ∞ (lbS ε z) :=
  ((contDiff_lbBump ε).comp (contDiff_fderiv_s2Inc_apply z)).smul contDiff_snd

lemma lbM_fderiv (x c : E2) : lbM z x (fderiv ℝ (s2Inc z) x c) = c := by
  rw [fderiv_s2Inc_apply z (x, c), lbM_incD]
  exact s2_tcc_inv' z _ (s2_symm_mem_source z x) c

variable {ε z}

lemma norm_lbS_le (hε : 0 < ε) (xc : E2 × E2) : ‖lbS ε z xc‖ ≤ ‖lbM z xc.1‖ * ε := by
  set D := fderiv ℝ (s2Inc z) xc.1 xc.2
  have hb0 := Real.smoothTransition.nonneg (2 - 4 / ε ^ 2 * ‖D‖ ^ 2)
  have hb1 := Real.smoothTransition.le_one (2 - 4 / ε ^ 2 * ‖D‖ ^ 2)
  have e : lbS ε z xc = lbM z xc.1 (lbBump ε D • D) := by
    rw [map_smul, lbM_fderiv]; rfl
  have hbD : lbBump ε D * ‖D‖ ≤ ε := by
    by_cases h : ε ^ 2 / 2 ≤ ‖D‖ ^ 2
    · rw [lbBump_eq_zero hε h, zero_mul]; exact hε.le
    · replace h := not_le.1 h
      have hD : ‖D‖ ≤ ε := by
        have : ‖D‖ ^ 2 ≤ ε ^ 2 := by nlinarith
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) hε.le (by norm_num)).1 this
      calc lbBump ε D * ‖D‖ ≤ 1 * ‖D‖ := mul_le_mul_of_nonneg_right hb1 (norm_nonneg _)
        _ ≤ ε := by rw [one_mul]; exact hD
  rw [e]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ lbBump ε D from hb0)]
  exact mul_le_mul_of_nonneg_left hbD (norm_nonneg _)

lemma lbS_eq (hε : 0 < ε) {xc : E2 × E2} (h : ‖fderiv ℝ (s2Inc z) xc.1 xc.2‖ ≤ ε / 2) :
    lbS ε z xc = xc.2 := by
  rw [lbS, lbBump_eq_one hε h, one_smul]

lemma lbS_zero (x : E2) : lbS ε z (x, 0) = 0 := smul_zero _

end Shrink

/-! ## 4. The sizes -/

section Sizes

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hD : DiscsInChartsAt (mobAut hl).φ A)

include hD in
lemma exists_lbE0 : ∃ ε > 0, ∀ i, ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε →
    (sphere3.place (A.center i) (A.ε i) p, c) ∈ lbU hl (A.center i) :=
  lb_tube_all A _ (fun _ => isOpen_lbU hl _) fun i p hp => mem_lbU_zero hl _ _ (hD i p hp)

/-- The size of the tube in the good sets. -/
def lbE0 : ℝ := (exists_lbE0 hl hD).choose

lemma lbE0_pos : 0 < lbE0 hl hD := (exists_lbE0 hl hD).choose_spec.1

lemma lbE0_spec {i : Fin A.nd} {p : ℝ × ℝ} (hp : p ∈ KP) {c : E2} (hc : ‖c‖ ≤ lbE0 hl hD) :
    (sphere3.place (A.center i) (A.ε i) p, c) ∈ lbU hl (A.center i) :=
  (exists_lbE0 hl hD).choose_spec.2 i p hp c hc

variable (A) in
/-- A bound of `‖lbM‖` over the discs. -/
def lbBd : ℝ := (lb_bound_all A (fun i x => ‖lbM (A.center i) x‖)
  fun _ => (contDiff_lbM _).continuous.norm).choose

lemma lbBd_nonneg : 0 ≤ lbBd A := (lb_bound_all A (fun i x => ‖lbM (A.center i) x‖)
  fun _ => (contDiff_lbM _).continuous.norm).choose_spec.1

lemma lbBd_spec (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ KP) :
    ‖lbM (A.center i) (sphere3.place (A.center i) (A.ε i) p)‖ ≤ lbBd A :=
  (lb_bound_all A (fun i x => ‖lbM (A.center i) x‖)
    fun _ => (contDiff_lbM _).continuous.norm).choose_spec.2 i p hp

/-- The length in `ℝ³` to which the multiplier shrinks the vectors. -/
def lbEN : ℝ := lbE0 hl hD / (lbBd A + 1)

lemma lbEN_pos : 0 < lbEN hl hD := div_pos (lbE0_pos hl hD) (by linarith [lbBd_nonneg (A := A)])

/-- **`(place p, lbS c)` lies in the good set for every `c`.** -/
lemma lbS_mem_lbU {i : Fin A.nd} {p : ℝ × ℝ} (hp : p ∈ KP) (c : E2) :
    (sphere3.place (A.center i) (A.ε i) p,
      lbS (lbEN hl hD) (A.center i) (sphere3.place (A.center i) (A.ε i) p, c)) ∈
        lbU hl (A.center i) := by
  refine lbE0_spec hl hD hp ((norm_lbS_le (lbEN_pos hl hD) _).trans ?_)
  have hB := lbBd_spec i hp
  have h1 : lbBd A * lbEN hl hD ≤ lbE0 hl hD := by
    rw [lbEN, mul_div_assoc']
    exact (div_le_iff₀ (by linarith [lbBd_nonneg (A := A)])).2
      (by nlinarith [lbE0_pos hl hD])
  exact (mul_le_mul_of_nonneg_right hB (lbEN_pos hl hD).le).trans h1

include hD in
lemma exists_lbE1 : ∃ ε > 0, ∀ i, ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε →
    ‖fderiv ℝ (s2Inc (A.center i)) (sphere3.place (A.center i) (A.ε i) p) c‖ < lbEN hl hD / 2 := by
  obtain ⟨ε, hε, h⟩ := lb_tube_all A
    (fun i => {xc : E2 × E2 | ‖fderiv ℝ (s2Inc (A.center i)) xc.1 xc.2‖ < lbEN hl hD / 2})
    (fun i => isOpen_lt (contDiff_fderiv_s2Inc_apply _).continuous.norm continuous_const)
    fun i p _ => by
      change ‖fderiv ℝ (s2Inc (A.center i)) _ (0 : E2)‖ < _
      rw [map_zero, norm_zero]; linarith [lbEN_pos hl hD]
  exact ⟨ε, hε, fun i p hp c hc => h i p hp c hc⟩

/-- The size below which the multiplier does not shrink. -/
def lbE1 : ℝ := (exists_lbE1 hl hD).choose

lemma lbE1_pos : 0 < lbE1 hl hD := (exists_lbE1 hl hD).choose_spec.1

lemma lbE1_spec {i : Fin A.nd} {p : ℝ × ℝ} (hp : p ∈ KP) {c : E2} (hc : ‖c‖ ≤ lbE1 hl hD) :
    ‖fderiv ℝ (s2Inc (A.center i)) (sphere3.place (A.center i) (A.ε i) p) c‖ < lbEN hl hD / 2 :=
  (exists_lbE1 hl hD).choose_spec.2 i p hp c hc

end Sizes

/-! ## 5. The coefficient functions -/

section Coef

variable (z : S2) (ε ε₀ : ℝ)

/-- The coefficient of `τ`: `χ(p) bump(c) e_k*(τ read in the chart)`. -/
def lbgT (k : Fin (Module.finrank ℝ E2)) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  s2cut ε₀ y * crd k (lbT z l (s2xc z ε y))

/-- The coefficient of `τ⁻¹`. -/
def lbgTI (k : Fin (Module.finrank ℝ E2)) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  s2cut ε₀ y * crd k (lbTI z l (s2xc z ε y))

/-- **The pointwise multiplier** `M = 1 + χ(p)(G(place p, lbS c) − 1)`. -/
def lbMt (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : E2 →L[ℝ] E2 :=
  1 + chiP (s2pt y) • (lbG hl z (sphere3.place z ε (s2pt y),
    lbS ε₀ z (sphere3.place z ε (s2pt y), s2cv y)) - 1)

/-- The entries of `M − 1`. -/
def lbgN (k k' : Fin (Module.finrank ℝ E2)) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  crd k ((lbMt hl z ε ε₀ y - 1) (Module.finBasis ℝ E2 k'))

/-- The entries of `M⁻¹ − 1`. -/
def lbgN' (k k' : Fin (Module.finrank ℝ E2)) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  crd k ((Ring.inverse (lbMt hl z ε ε₀ y) - 1) (Module.finBasis ℝ E2 k'))

lemma lbgT_zero (k) : lbgT z ε ε₀ k (l := l) 0 = 0 := by
  simp only [lbgT, s2cut, s2pt_zero, chiP_zero, zero_mul]

lemma lbgTI_zero (k) : lbgTI z ε ε₀ k (l := l) 0 = 0 := by
  simp only [lbgTI, s2cut, s2pt_zero, chiP_zero, zero_mul]

lemma lbMt_zero : lbMt hl z ε ε₀ 0 = 1 := by
  simp only [lbMt, s2pt_zero, chiP_zero, zero_smul, add_zero]

lemma lbgN_zero (k k') : lbgN hl z ε ε₀ k k' 0 = 0 := by
  simp only [lbgN, lbMt_zero, sub_self, zero_apply, map_zero]

lemma lbgN'_zero (k k') : lbgN' hl z ε ε₀ k k' 0 = 0 := by
  simp only [lbgN', lbMt_zero, Ring.inverse_one, sub_self, zero_apply,
    map_zero]

/-- A smooth cut-off vanishing off a closed set times a vector function smooth on an open
neighbourhood of it is smooth. -/
lemma lb_contDiff_smul_of_closed {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c : Y → ℝ} {f : Y → Z} {K U : Set Y} (hc : ContDiff ℝ ∞ c) (hcK : ∀ y ∉ K, c y = 0)
    (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ fun y => c y • f y := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ U
  · exact hc.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hy))
  · have hyK : y ∉ K := fun h => hy (hKU h)
    have hev : (fun _ => (0 : Z)) =ᶠ[𝓝 y] fun y => c y • f y := by
      filter_upwards [hK.isOpen_compl.mem_nhds hyK] with y' hy'
      rw [hcK y' hy', zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hev.symm

variable {z ε ε₀}

lemma lb_cut_support (hε₀ : 0 < ε₀) {U : Set (E2 × E2)}
    (hW : ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε₀ → (sphere3.place z ε p, c) ∈ U) :
    ∃ K : Set (Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ), IsClosed K ∧
      (∀ y ∉ K, s2cut ε₀ y = 0) ∧ K ⊆ s2xc z ε ⁻¹' U := by
  refine ⟨s2pt ⁻¹' KP ∩ {y | ‖s2cv y‖ ^ 2 ≤ ε₀ ^ 2 / 2},
    (isClosed_KP.preimage contDiff_s2pt.continuous).inter
      (isClosed_le (contDiff_s2cv.continuous.norm.pow 2) continuous_const), fun y hy => ?_,
    fun y hy => hW _ hy.1 _ ?_⟩
  · simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, not_and_or, not_le] at hy
    rcases hy with h | h
    · rw [s2cut, chiP_eq_zero h, zero_mul]
    · rw [s2cut, s2bump_eq_zero hε₀ h.le, mul_zero]
  · have h1 : ‖s2cv y‖ ^ 2 ≤ ε₀ ^ 2 := hy.2.trans (by nlinarith)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hε₀.le (by norm_num)).1 h1

theorem contDiff_lbgT (hε₀ : 0 < ε₀)
    (hW : ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε₀ → (sphere3.place z ε p, c) ∈ lbU hl z) (k) :
    ContDiff ℝ ∞ (lbgT z ε ε₀ k (l := l)) := by
  obtain ⟨K, hK, hcK, hKU⟩ := lb_cut_support hε₀ hW
  refine s2_contDiff_mul_of_closed (contDiff_s2cut ε₀) hcK hK
    ((isOpen_lbU hl z).preimage (contDiff_s2xc z ε).continuous) hKU ?_
  intro y hy
  exact ((crdL k).contDiff.contDiffAt.comp y ((contDiffAt_lbT hl z hy.1).comp y
    (contDiff_s2xc z ε).contDiffAt)).contDiffWithinAt

theorem contDiff_lbgTI (hε₀ : 0 < ε₀)
    (hW : ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε₀ → (sphere3.place z ε p, c) ∈ lbU hl z) (k) :
    ContDiff ℝ ∞ (lbgTI z ε ε₀ k (l := l)) := by
  obtain ⟨K, hK, hcK, hKU⟩ := lb_cut_support hε₀ hW
  refine s2_contDiff_mul_of_closed (contDiff_s2cut ε₀) hcK hK
    ((isOpen_lbU hl z).preimage (contDiff_s2xc z ε).continuous) hKU ?_
  intro y hy
  exact ((crdL k).contDiff.contDiffAt.comp y ((contDiffAt_lbTI hl z hy.2.2.2.2).comp y
    (contDiff_s2xc z ε).contDiffAt)).contDiffWithinAt

/-- The point `(place p, lbS c)`. -/
lemma contDiff_lbxS : ContDiff ℝ ∞ fun y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ =>
    (sphere3.place z ε (s2pt y), lbS ε₀ z (sphere3.place z ε (s2pt y), s2cv y)) :=
  (contDiff_fst.comp (contDiff_s2xc z ε)).prodMk ((contDiff_lbS ε₀ z).comp (contDiff_s2xc z ε))

variable (z ε ε₀) in
theorem contDiff_lbMt
    (hW : ∀ p ∈ KP, ∀ c : E2, (sphere3.place z ε p, lbS ε₀ z (sphere3.place z ε p, c)) ∈ lbU hl z) :
    ContDiff ℝ ∞ (lbMt hl z ε ε₀) := by
  have hK : ∀ y ∈ s2pt ⁻¹' KP, y ∈ (fun y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ =>
      (sphere3.place z ε (s2pt y), lbS ε₀ z (sphere3.place z ε (s2pt y), s2cv y))) ⁻¹'
        lbU hl z := fun y hy => mem_preimage.2 (hW (s2pt y) hy (s2cv y))
  have hf : ContDiffOn ℝ ∞ (fun y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ =>
      lbG hl z (sphere3.place z ε (s2pt y), lbS ε₀ z (sphere3.place z ε (s2pt y), s2cv y)) - 1)
      ((fun y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ =>
      (sphere3.place z ε (s2pt y), lbS ε₀ z (sphere3.place z ε (s2pt y), s2cv y))) ⁻¹'
        lbU hl z) := by
    intro y hy
    have h := (contDiffAt_lbG hl z (mem_preimage.1 hy)).comp y contDiff_lbxS.contDiffAt
    have h2 := h.sub (contDiffAt_const (c := (1 : E2 →L[ℝ] E2)))
    dsimp only [Function.comp_def] at h2
    exact h2.contDiffWithinAt
  have key := lb_contDiff_smul_of_closed (contDiff_chiP.comp contDiff_s2pt)
    (fun y hy => chiP_eq_zero (p := s2pt y) hy) (isClosed_KP.preimage contDiff_s2pt.continuous)
    ((isOpen_lbU hl z).preimage contDiff_lbxS.continuous) hK hf
  exact contDiff_const.add key

lemma norm_lbMt_sub_one_lt
    (hW : ∀ p ∈ KP, ∀ c : E2, (sphere3.place z ε p, lbS ε₀ z (sphere3.place z ε p, c)) ∈ lbU hl z)
    (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ‖lbMt hl z ε ε₀ y - 1‖ < 1 := by
  rw [lbMt, add_sub_cancel_left, norm_smul]
  by_cases hp : s2pt y ∈ KP
  · have h := (hW _ hp (s2cv y)).2.2.2.1
    have h0 : 0 ≤ chiP (s2pt y) := Real.smoothTransition.nonneg _
    have h1 : chiP (s2pt y) ≤ 1 := Real.smoothTransition.le_one _
    rw [Real.norm_of_nonneg h0]
    calc chiP (s2pt y) * _ ≤ 1 * (1 / 2) := mul_le_mul h1 h.le (norm_nonneg _) zero_le_one
      _ < 1 := by norm_num
  · rw [chiP_eq_zero hp, norm_zero, zero_mul]; norm_num

/-- **The pointwise multiplier is invertible** for every `(p, c)`. -/
lemma isUnit_lbMt
    (hW : ∀ p ∈ KP, ∀ c : E2, (sphere3.place z ε p, lbS ε₀ z (sphere3.place z ε p, c)) ∈ lbU hl z)
    (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : IsUnit (lbMt hl z ε ε₀ y) := by
  have h := norm_lbMt_sub_one_lt hl hW y
  have e : lbMt hl z ε ε₀ y = 1 - (1 - lbMt hl z ε ε₀ y) := by abel
  rw [e]
  refine (Units.oneSub (1 - lbMt hl z ε ε₀ y) ?_).isUnit
  rwa [norm_sub_rev]

theorem contDiff_lbgN
    (hW : ∀ p ∈ KP, ∀ c : E2, (sphere3.place z ε p, lbS ε₀ z (sphere3.place z ε p, c)) ∈ lbU hl z)
    (k k') : ContDiff ℝ ∞ (lbgN hl z ε ε₀ k k') :=
  (crdL k).contDiff.comp (((contDiff_lbMt hl z ε ε₀ hW).sub contDiff_const).clm_apply
    contDiff_const)

theorem contDiff_lbgN'
    (hW : ∀ p ∈ KP, ∀ c : E2, (sphere3.place z ε p, lbS ε₀ z (sphere3.place z ε p, c)) ∈ lbU hl z)
    (k k') : ContDiff ℝ ∞ (lbgN' hl z ε ε₀ k k') := by
  have hI : ContDiff ℝ ∞ fun y => Ring.inverse (lbMt hl z ε ε₀ y) :=
    contDiff_iff_contDiffAt.2 fun y =>
      HolAutS2.contDiffAt_inverse (contDiff_lbMt hl z ε ε₀ hW).contDiffAt (isUnit_lbMt hl hW y)
  exact (crdL k).contDiff.comp ((hI.sub contDiff_const).clm_apply contDiff_const)

end Coef

end GWMemoir
