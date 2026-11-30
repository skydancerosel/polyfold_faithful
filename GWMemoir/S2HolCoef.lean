import GWMemoir.S2HolChart

/-!
# The coefficient functions of the change of coordinates at a holomorphic automorphism

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), on
`sphere3`, `Q = S²`, at `u = id`, for `ex' = φ^*ex` with `φ` a holomorphic automorphism of `S²`
(`GWMemoir.HolAutS2`).  As in `GWMemoir.LocAddBlkCoef`, with the chart readings of
`GWMemoir.S2HolChart`:

* `lbU Φ z`: the good set of a disc centre `z` (**`isOpen_lbU`**), containing `(x, 0)` wherever
  `φ q` lies in the chart at `φ z` (`mem_lbU_zero`);
* the sizes `lbE0`, `lbEN`, `lbE1`;
* the coefficient functions `lbgT`, `lbgTI`, `lbgN`, `lbgN'`, all `C^∞` (**`contDiff_lbgT`**,
  **`contDiff_lbgTI`**, **`contDiff_lbgN`**, **`contDiff_lbgN'`**).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

namespace S2Hol

variable (Φ : HolAutS2)

/-! ## 1. The good set -/

section Good

variable (z : S2)
include Φ

/-- The chart reading of `Γ` along `τ`. -/
def lbG (xc : E2 × E2) : E2 →L[ℝ] E2 := Φ.lbGam z xc.1 xc.2 (lbT z Φ xc)

/-- **The good set** of a disc centre `z`. -/
def lbU : Set (E2 × E2) := {xc | 0 < inner ℝ (s2Inc z xc.1) (lbY z Φ xc) ∧
  (xc.1, lbT z Φ xc) ∈ s2Good jStd z ∧ Φ.LbGood z xc (lbT z Φ xc) ∧
  ‖lbG Φ z xc - 1‖ < 1 / 2 ∧ 0 < inner ℝ (ambF Φ (s2Inc z xc.1)) (lbY2 z Φ xc)}

lemma continuous_inner_lbY : Continuous fun xc : E2 × E2 => inner ℝ (s2Inc z xc.1) (lbY z Φ xc) :=
  ((contDiff_s2Inc z).comp contDiff_fst).continuous.inner (contDiff_lbY Φ z).continuous

lemma continuous_inner_lbY2 :
    Continuous fun xc : E2 × E2 => inner ℝ (ambF Φ (s2Inc z xc.1)) (lbY2 z Φ xc) :=
  (contDiff_mobF_s2Inc Φ z).continuous.inner (contDiff_lbY2 Φ z).continuous

lemma contDiffAt_lbT {xc : E2 × E2} (h : 0 < inner ℝ (s2Inc z xc.1) (lbY z Φ xc)) :
    ContDiffAt ℝ ∞ (lbT z Φ) xc :=
  (contDiffOn_lbT Φ z).contDiffAt ((isOpen_lbDomT Φ z).mem_nhds (ne_of_gt h))

lemma contDiffAt_lbTI {xc : E2 × E2} (h : 0 < inner ℝ (ambF Φ (s2Inc z xc.1)) (lbY2 z Φ xc)) :
    ContDiffAt ℝ ∞ (lbTI z Φ) xc :=
  (contDiffOn_lbTI Φ z).contDiffAt ((isOpen_lbDomTI Φ z).mem_nhds (ne_of_gt h))

lemma contDiffAt_lbG {xc : E2 × E2} (h : xc ∈ lbU Φ z) : ContDiffAt ℝ ∞ (lbG Φ z) xc :=
  HolAutS2.contDiffAt_lbGam (contDiffAt_lbT Φ z h.1) h.2.2.1

set_option maxRecDepth 20000 in
theorem isOpen_lbU : IsOpen (lbU Φ z) := by
  refine isOpen_iff_mem_nhds.2 fun xc hxc => ?_
  obtain ⟨h1, h2, ⟨-, h3b, h3c, h3d, h3e⟩, h4, h5⟩ := hxc
  set Φ := mobAut Φ
  have hT := contDiffAt_lbT Φ z h1
  have hf : ContinuousAt (fun xc : E2 × E2 => (xc.1, lbT z Φ xc)) xc :=
    continuousAt_fst.prodMk hT.continuousAt
  have hq0 : lbq z xc.1 ∈ (chartAt E2 z).source := by
    rw [← extChartAt_source 𝓘(ℝ, E2)]; exact s2_symm_mem_source z xc.1
  have hφq : Continuous fun xc : E2 × E2 => Φ.φ (lbq z xc.1) :=
    Φ.smooth_φ.continuous.comp (HolAutS2.contMDiff_lbq_fst (z := z)).continuous
  have hφe : ContinuousAt (fun xc : E2 × E2 => Φ.φ (s2Ex z (xc.1, lbT z Φ xc))) xc :=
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
  have hL := (contDiffAt_lbG Φ z ⟨h1, h2, ⟨s2Good_sub jStd z h2, h3b, h3c, h3d, h3e⟩, h4, h5⟩)
    |>.continuousAt
  have hD : (xc.1, lbT z Φ xc) ∈ s2Good jStd z := h2
  filter_upwards [continuousAt_const.eventually_lt (continuous_inner_lbY Φ z).continuousAt h1,
    hf.eventually_mem ((isOpen_s2Good (J := jStd) (z := z)).mem_nhds hD),
    hφq.continuousAt.eventually_mem ((chartAt E2 (Φ.φ z)).open_source.mem_nhds h3b),
    hφe.eventually_mem ((chartAt E2 (Φ.φ z)).open_source.mem_nhds h3c),
    hP.eventually_mem ((isOpen_s2Dom _).mem_nhds h3d),
    hG.eventually_mem (Units.isOpen.mem_nhds h3e),
    (hL.sub continuousAt_const).norm.eventually_lt continuousAt_const h4,
    continuousAt_const.eventually_lt (continuous_inner_lbY2 Φ z).continuousAt h5]
    with xc' g1 g2 g3 g4 g5 g6 g7 g8
  exact ⟨g1, g2, ⟨s2Good_sub jStd z g2, g3, g4, g5, g6⟩, g7, g8⟩

/-- At `c = 0` the chart reading of `Γ` is the identity. -/
theorem lbG_zero (x : E2)
    (hq : Φ.φ (lbq z x) ∈ (extChartAt 𝓘(ℝ, E2) (Φ.φ z)).source) :
    lbG Φ z (x, 0) = 1 := by
  have hv : (mobL Φ).ex ⟨lbq z (x, (0 : E2)).1, lbv z (x, 0)⟩ ∈
      ncM_hemi (lbq z (x, (0 : E2)).1) := by
    refine hemi_of_inner_pos ?_
    rw [← lbY_eq Φ, ← s2Inc_eq, inner_lbY_zero Φ]; norm_num
  have h0 : lacTau (mobL Φ) (lbq z x) (lbv z (x, 0)) = 0 := by
    rw [lbv_zero]; exact lacTau_zero (mobL Φ) _
  have he0 : ncM_ex ⟨lbq z x, lacTau (mobL Φ) (lbq z x) (lbv z (x, 0))⟩ = lbq z x := by
    rw [h0]; exact ncM_ex_zero _
  have hq0 := s2_symm_mem_source z x
  have h := HolAutS2.lbGam_eq x 0 hv (by rw [he0]; exact hq0) hq (by rw [he0]; exact hq)
  rw [lbG, lbT_eq Φ z (x, 0) hv]
  erw [h]
  refine ContinuousLinearMap.ext fun w => ?_
  rw [lbv_zero, lacGam_zero]
  exact s2_tcc_inv' z _ hq0 w

/-- **`(x, 0)` lies in the good set** where `φ q` lies in the chart at `φ z`. -/
theorem mem_lbU_zero (x : E2)
    (hq : Φ.φ (lbq z x) ∈ (extChartAt 𝓘(ℝ, E2) (Φ.φ z)).source) :
    (x, (0 : E2)) ∈ lbU Φ z := by
  have hT : lbT z Φ (x, 0) = 0 := lbT_zero Φ z x
  have hq' : Φ.φ (lbq z x) ∈ (chartAt E2 (Φ.φ z)).source := by
    rwa [← extChartAt_source 𝓘(ℝ, E2)]
  have hE : s2Ex z (x, 0) = lbq z x := s2Ex_zero z x
  have hP : tcMat Φ.φ z (lbq z x) (0 : E2) = 0 := map_zero _
  refine ⟨by rw [inner_lbY_zero Φ]; norm_num, ?_, ⟨?_, hq', ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hT]
    refine ⟨zero_mem_s2Dom z x, ?_⟩
    change IsUnit (s2Gam jStd z (x, 0)); rw [s2Gam_zero]; exact isUnit_one
  · rw [hT]; exact zero_mem_s2Dom z x
  · change Φ.φ (s2Ex z (x, lbT z Φ (x, 0))) ∈ _
    rw [hT, hE]; exact hq'
  · change (_, tcMat Φ.φ z (lbq z x) (0 : E2)) ∈ _
    rw [hP]; exact zero_mem_s2Dom _ _
  · change IsUnit (s2Gam jStd _ (_, tcMat Φ.φ z (lbq z x) (0 : E2)))
    rw [hP, s2Gam_zero]; exact isUnit_one
  · rw [lbG_zero Φ z x hq, sub_self, norm_zero]; norm_num
  · rw [inner_lbY2_zero Φ]; norm_num

end Good


/-! ## 4. The sizes -/

section Sizes

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hD : DiscsInChartsAt Φ.φ A)

include hD in
lemma exists_lbE0 : ∃ ε > 0, ∀ i, ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε →
    (sphere3.place (A.center i) (A.ε i) p, c) ∈ lbU Φ (A.center i) :=
  lb_tube_all A _ (fun _ => isOpen_lbU Φ _) fun i p hp => mem_lbU_zero Φ _ _ (hD i p hp)

/-- The size of the tube in the good sets. -/
def lbE0 : ℝ := (exists_lbE0 Φ hD).choose

lemma lbE0_pos : 0 < lbE0 Φ hD := (exists_lbE0 Φ hD).choose_spec.1

lemma lbE0_spec {i : Fin A.nd} {p : ℝ × ℝ} (hp : p ∈ KP) {c : E2} (hc : ‖c‖ ≤ lbE0 Φ hD) :
    (sphere3.place (A.center i) (A.ε i) p, c) ∈ lbU Φ (A.center i) :=
  (exists_lbE0 Φ hD).choose_spec.2 i p hp c hc

/-- The length in `ℝ³` to which the multiplier shrinks the vectors. -/
def lbEN : ℝ := lbE0 Φ hD / (lbBd A + 1)

lemma lbEN_pos : 0 < lbEN Φ hD := div_pos (lbE0_pos Φ hD) (by linarith [lbBd_nonneg (A := A)])

/-- **`(place p, lbS c)` lies in the good set for every `c`.** -/
lemma lbS_mem_lbU {i : Fin A.nd} {p : ℝ × ℝ} (hp : p ∈ KP) (c : E2) :
    (sphere3.place (A.center i) (A.ε i) p,
      lbS (lbEN Φ hD) (A.center i) (sphere3.place (A.center i) (A.ε i) p, c)) ∈
        lbU Φ (A.center i) := by
  refine lbE0_spec Φ hD hp ((norm_lbS_le (lbEN_pos Φ hD) _).trans ?_)
  have hB := lbBd_spec i hp
  have h1 : lbBd A * lbEN Φ hD ≤ lbE0 Φ hD := by
    rw [lbEN, mul_div_assoc']
    exact (div_le_iff₀ (by linarith [lbBd_nonneg (A := A)])).2
      (by nlinarith [lbE0_pos Φ hD])
  exact (mul_le_mul_of_nonneg_right hB (lbEN_pos Φ hD).le).trans h1

include hD in
lemma exists_lbE1 : ∃ ε > 0, ∀ i, ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε →
    ‖fderiv ℝ (s2Inc (A.center i)) (sphere3.place (A.center i) (A.ε i) p) c‖ < lbEN Φ hD / 2 := by
  obtain ⟨ε, hε, h⟩ := lb_tube_all A
    (fun i => {xc : E2 × E2 | ‖fderiv ℝ (s2Inc (A.center i)) xc.1 xc.2‖ < lbEN Φ hD / 2})
    (fun i => isOpen_lt (contDiff_fderiv_s2Inc_apply _).continuous.norm continuous_const)
    fun i p _ => by
      change ‖fderiv ℝ (s2Inc (A.center i)) _ (0 : E2)‖ < _
      rw [map_zero, norm_zero]; linarith [lbEN_pos Φ hD]
  exact ⟨ε, hε, fun i p hp c hc => h i p hp c hc⟩

/-- The size below which the multiplier does not shrink. -/
def lbE1 : ℝ := (exists_lbE1 Φ hD).choose

lemma lbE1_pos : 0 < lbE1 Φ hD := (exists_lbE1 Φ hD).choose_spec.1

lemma lbE1_spec {i : Fin A.nd} {p : ℝ × ℝ} (hp : p ∈ KP) {c : E2} (hc : ‖c‖ ≤ lbE1 Φ hD) :
    ‖fderiv ℝ (s2Inc (A.center i)) (sphere3.place (A.center i) (A.ε i) p) c‖ < lbEN Φ hD / 2 :=
  (exists_lbE1 Φ hD).choose_spec.2 i p hp c hc

end Sizes

/-! ## 5. The coefficient functions -/

section Coef

variable (z : S2) (ε ε₀ : ℝ)

/-- The coefficient of `τ`: `χ(p) bump(c) e_k*(τ read in the chart)`. -/
def lbgT (k : Fin (Module.finrank ℝ E2)) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  s2cut ε₀ y * crd k (lbT z Φ (s2xc z ε y))

/-- The coefficient of `τ⁻¹`. -/
def lbgTI (k : Fin (Module.finrank ℝ E2)) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  s2cut ε₀ y * crd k (lbTI z Φ (s2xc z ε y))

/-- **The pointwise multiplier** `M = 1 + χ(p)(G(place p, lbS c) − 1)`. -/
def lbMt (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : E2 →L[ℝ] E2 :=
  1 + chiP (s2pt y) • (lbG Φ z (sphere3.place z ε (s2pt y),
    lbS ε₀ z (sphere3.place z ε (s2pt y), s2cv y)) - 1)

/-- The entries of `M − 1`. -/
def lbgN (k k' : Fin (Module.finrank ℝ E2)) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  crd k ((lbMt Φ z ε ε₀ y - 1) (Module.finBasis ℝ E2 k'))

/-- The entries of `M⁻¹ − 1`. -/
def lbgN' (k k' : Fin (Module.finrank ℝ E2)) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  crd k ((Ring.inverse (lbMt Φ z ε ε₀ y) - 1) (Module.finBasis ℝ E2 k'))

lemma lbgT_zero (k) : lbgT z ε ε₀ k (Φ := Φ) 0 = 0 := by
  simp only [lbgT, s2cut, s2pt_zero, chiP_zero, zero_mul]

lemma lbgTI_zero (k) : lbgTI z ε ε₀ k (Φ := Φ) 0 = 0 := by
  simp only [lbgTI, s2cut, s2pt_zero, chiP_zero, zero_mul]

lemma lbMt_zero : lbMt Φ z ε ε₀ 0 = 1 := by
  simp only [lbMt, s2pt_zero, chiP_zero, zero_smul, add_zero]

lemma lbgN_zero (k k') : lbgN Φ z ε ε₀ k k' 0 = 0 := by
  simp only [lbgN, lbMt_zero, sub_self, zero_apply, map_zero]

lemma lbgN'_zero (k k') : lbgN' Φ z ε ε₀ k k' 0 = 0 := by
  simp only [lbgN', lbMt_zero, Ring.inverse_one, sub_self, zero_apply,
    map_zero]

variable {z ε ε₀}

theorem contDiff_lbgT (hε₀ : 0 < ε₀)
    (hW : ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε₀ → (sphere3.place z ε p, c) ∈ lbU Φ z) (k) :
    ContDiff ℝ ∞ (lbgT z ε ε₀ k (Φ := Φ)) := by
  obtain ⟨K, hK, hcK, hKU⟩ := lb_cut_support hε₀ hW
  refine s2_contDiff_mul_of_closed (contDiff_s2cut ε₀) hcK hK
    ((isOpen_lbU Φ z).preimage (contDiff_s2xc z ε).continuous) hKU ?_
  intro y hy
  exact ((crdL k).contDiff.contDiffAt.comp y ((contDiffAt_lbT Φ z hy.1).comp y
    (contDiff_s2xc z ε).contDiffAt)).contDiffWithinAt

theorem contDiff_lbgTI (hε₀ : 0 < ε₀)
    (hW : ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε₀ → (sphere3.place z ε p, c) ∈ lbU Φ z) (k) :
    ContDiff ℝ ∞ (lbgTI z ε ε₀ k (Φ := Φ)) := by
  obtain ⟨K, hK, hcK, hKU⟩ := lb_cut_support hε₀ hW
  refine s2_contDiff_mul_of_closed (contDiff_s2cut ε₀) hcK hK
    ((isOpen_lbU Φ z).preimage (contDiff_s2xc z ε).continuous) hKU ?_
  intro y hy
  exact ((crdL k).contDiff.contDiffAt.comp y ((contDiffAt_lbTI Φ z hy.2.2.2.2).comp y
    (contDiff_s2xc z ε).contDiffAt)).contDiffWithinAt

variable (z ε ε₀) in
theorem contDiff_lbMt
    (hW : ∀ p ∈ KP, ∀ c : E2, (sphere3.place z ε p, lbS ε₀ z (sphere3.place z ε p, c)) ∈ lbU Φ z) :
    ContDiff ℝ ∞ (lbMt Φ z ε ε₀) := by
  have hK : ∀ y ∈ s2pt ⁻¹' KP, y ∈ (fun y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ =>
      (sphere3.place z ε (s2pt y), lbS ε₀ z (sphere3.place z ε (s2pt y), s2cv y))) ⁻¹'
        lbU Φ z := fun y hy => mem_preimage.2 (hW (s2pt y) hy (s2cv y))
  have hf : ContDiffOn ℝ ∞ (fun y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ =>
      lbG Φ z (sphere3.place z ε (s2pt y), lbS ε₀ z (sphere3.place z ε (s2pt y), s2cv y)) - 1)
      ((fun y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ =>
      (sphere3.place z ε (s2pt y), lbS ε₀ z (sphere3.place z ε (s2pt y), s2cv y))) ⁻¹'
        lbU Φ z) := by
    intro y hy
    have h := (contDiffAt_lbG Φ z (mem_preimage.1 hy)).comp y contDiff_lbxS.contDiffAt
    have h2 := h.sub (contDiffAt_const (c := (1 : E2 →L[ℝ] E2)))
    dsimp only [Function.comp_def] at h2
    exact h2.contDiffWithinAt
  have key := lb_contDiff_smul_of_closed (contDiff_chiP.comp contDiff_s2pt)
    (fun y hy => chiP_eq_zero (p := s2pt y) hy) (isClosed_KP.preimage contDiff_s2pt.continuous)
    ((isOpen_lbU Φ z).preimage contDiff_lbxS.continuous) hK hf
  exact contDiff_const.add key

lemma norm_lbMt_sub_one_lt
    (hW : ∀ p ∈ KP, ∀ c : E2, (sphere3.place z ε p, lbS ε₀ z (sphere3.place z ε p, c)) ∈ lbU Φ z)
    (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ‖lbMt Φ z ε ε₀ y - 1‖ < 1 := by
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
    (hW : ∀ p ∈ KP, ∀ c : E2, (sphere3.place z ε p, lbS ε₀ z (sphere3.place z ε p, c)) ∈ lbU Φ z)
    (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : IsUnit (lbMt Φ z ε ε₀ y) := by
  have h := norm_lbMt_sub_one_lt Φ hW y
  have e : lbMt Φ z ε ε₀ y = 1 - (1 - lbMt Φ z ε ε₀ y) := by abel
  rw [e]
  refine (Units.oneSub (1 - lbMt Φ z ε ε₀ y) ?_).isUnit
  rwa [norm_sub_rev]

theorem contDiff_lbgN
    (hW : ∀ p ∈ KP, ∀ c : E2, (sphere3.place z ε p, lbS ε₀ z (sphere3.place z ε p, c)) ∈ lbU Φ z)
    (k k') : ContDiff ℝ ∞ (lbgN Φ z ε ε₀ k k') :=
  (crdL k).contDiff.comp (((contDiff_lbMt Φ z ε ε₀ hW).sub contDiff_const).clm_apply
    contDiff_const)

theorem contDiff_lbgN'
    (hW : ∀ p ∈ KP, ∀ c : E2, (sphere3.place z ε p, lbS ε₀ z (sphere3.place z ε p, c)) ∈ lbU Φ z)
    (k k') : ContDiff ℝ ∞ (lbgN' Φ z ε ε₀ k k') := by
  have hI : ContDiff ℝ ∞ fun y => Ring.inverse (lbMt Φ z ε ε₀ y) :=
    contDiff_iff_contDiffAt.2 fun y =>
      HolAutS2.contDiffAt_inverse (contDiff_lbMt Φ z ε ε₀ hW).contDiffAt (isUnit_lbMt Φ hW y)
  exact (crdL k).contDiff.comp ((hI.sub contDiff_const).clm_apply contDiff_const)

end Coef

end S2Hol

end GWMemoir
