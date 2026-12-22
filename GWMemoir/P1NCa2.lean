import GWMemoir.P1NCa1
import GWMemoir.P1CSmInv9
import GWMemoir.P1CCa9
import GWMemoir.P1NN34

/-!
# The glued section at the first node, read on the main sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the gluing `⊕_a`) and
Lemmas 3.14–3.17, for the corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a point with `a₁ ≠ 0`.

For a section `η` of the chain `A – B – C` and `a = a₁ ∈ t4kΛ`, the glued map `⊕_a(u_A, u_B)` of the
first node is a map of the sphere `A`, in whose coordinate the node with `C` lies at `e₂`.  Here it
is written as `y ↦ ex_y(F(y))` for a vector field `F = p1nc1F a η`, and `F` as the output of the
composition operator:

* `p1nc1Dv y = D(ι φ⁻¹)(φ y)`: `Γ_{e₂ → y}` followed by `T_y S² ⊂ ℝ³`;
* `p1nc1GlH`, **`contDiff_p1nc1GlH`**: the value function of `F`;
* `p1nc1Wf`: the reading of the glued map in the chart at `e₂`, the glued section of the first node
  for `ht(S_a⁻¹ y) ≤ 1/8` and `η_B ∘ r ∘ S_a⁻¹` for `ht(S_a⁻¹ y) ≥ 3/8`;
* **`p1nc1_ex_F`**: `ex_y(F(y)) = ⊕_a(u_A, u_B)(y)` for `ht(y) ≤ H`, `H` the height of the cut-off;
* **`p1nc1_exists_gFam`**: the family `ζ ↦ (y ↦ nodeSec_G a ζ y)` near every `a⁰ ∈ t4kΛ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The vectors at `y` read at `e₂` -/

section Dv

/-- **`D(ι φ⁻¹)(φ y)`**. -/
def p1nc1Dv (y : S2) : E2 →L[ℝ] E3 := fderiv ℝ (s2Inc (pt 2)) (φp y)

lemma p1nc1Dv_eq {y : S2} (hy : y ∈ (φp).source) (v : E2) :
    p1nc1Dv y v = incD y (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y v) := by
  have h := fderiv_s2Inc_apply (pt 2) (φp y, v)
  have e : lbq (pt 2) (φp y) = y := (φp).left_inv hy
  rw [p1nc1Dv]
  refine h.trans ?_
  change incD (lbq (pt 2) (φp y)) (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (lbq (pt 2) (φp y))
    (lbq (pt 2) (φp y)) v) = _
  rw [e]

lemma contMDiffAt_p1nc1Dv {y : S2} (hy : y ≠ -pt 2) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E3) ∞ p1nc1Dv y := by
  have hsrc : y ∈ (chartAt E2 (pt 2 : S2)).source := by
    rw [← extChartAt_source 𝓘(ℝ, E2)]
    exact p1ng_mem_source hy
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y : S2 => φp y) y := contMDiffAt_extChartAt' hsrc
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (s2Inc (pt 2))) :=
    (contDiff_s2Inc (pt 2)).fderiv_right (m := ∞) (by simp)
  exact h2.contMDiff.contMDiffAt.comp y h1

end Dv

/-! ## 2. The value function -/

section Val

/-- The cut-off `ω = cut(1/8, 3/8)`. -/
abbrev p1nc1Om : S2 → ℝ := p1nsCut (1 / 8) (3 / 8)

lemma p1nc1Om_zero {y : S2} (h : p1nsHt y ≤ 1 / 8) : p1nc1Om y = 0 :=
  p1nsCut_eq_zero (by norm_num) h

lemma p1nc1Om_one {y : S2} (h : 3 / 8 ≤ p1nsHt y) : p1nc1Om y = 1 :=
  p1nsCut_eq_one (by norm_num) h

lemma p1nc1Th_zero {y : S2} (h : p1nsHt y ≤ 3 / 5) : p1neTh y = 0 :=
  p1nsCut_eq_zero (by norm_num) h

lemma p1nc1Th_one {y : S2} (h : 4 / 5 ≤ p1nsHt y) : p1neTh y = 1 :=
  p1nsCut_eq_one (by norm_num) h

/-- The vector in `T_y S² ⊂ ℝ³` of the field `F` at `(a, y, w)`. -/
def p1nc1GlV (q : ℂ × S2 × (Fin 3 → E3)) : E3 :=
  (1 - p1neTh q.2.1) • q.2.2 0 + p1neTh q.2.1 • p1nc1Dv q.2.1
    ((1 - p1nc1Om (p1tsSif (q.1, q.2.1))) • p1nsP32 (q.2.2 1) +
      p1nc1Om (p1tsSif (q.1, q.2.1)) • p1nsP32 (q.2.2 2) - φp q.2.1 +
        nodeSec_b stdCutoff (glLength q.1) (nodeU_chart q.2.1) • φp q.2.1)

/-- **The value function of the glued section** in the disc of centre `z`. -/
def p1nc1GlH (ρ : ℂ → ℝ) (z : S2) (q : ℂ × E2 × (Fin 3 → E3)) : E2 :=
  ρ q.1 • lbM z q.2.1 (p1nc1GlV (q.1, lbq z q.2.1, q.2.2))

/-- The model of the points `(a, y, w)`. -/
abbrev p1nc1IV : ModelWithCorners ℝ (ℂ × E2 × (Fin 3 → E3))
    (ModelProd ℂ (ModelProd E2 (Fin 3 → E3))) :=
  𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, Fin 3 → E3))

set_option maxHeartbeats 1600000 in
/-- **The vector is `C^∞`** at `a ∈ t4kΛ`. -/
theorem contMDiffAt_p1nc1GlV {q : ℂ × S2 × (Fin 3 → E3)} (ha : q.1 ∈ t4kΛ) :
    ContMDiffAt p1nc1IV 𝓘(ℝ, E3) ∞ p1nc1GlV q := by
  have hy : ContMDiffAt p1nc1IV 𝓘(ℝ, E2) ∞ (fun q : ℂ × S2 × (Fin 3 → E3) => q.2.1) q :=
    contMDiffAt_fst.comp q contMDiffAt_snd
  have hw : ContMDiffAt p1nc1IV 𝓘(ℝ, Fin 3 → E3) ∞ (fun q : ℂ × S2 × (Fin 3 → E3) => q.2.2) q :=
    contMDiffAt_snd.comp q contMDiffAt_snd
  have hwr : ∀ r : Fin 3, ContMDiffAt p1nc1IV 𝓘(ℝ, E3) ∞
      (fun q : ℂ × S2 × (Fin 3 → E3) => q.2.2 r) q := fun r =>
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => E3) r).contDiff.contMDiff.contMDiffAt.comp q hw
  have hθ : ContMDiffAt p1nc1IV 𝓘(ℝ) ∞ (fun q : ℂ × S2 × (Fin 3 → E3) => p1neTh q.2.1) q :=
    (contMDiff_p1nsCut _ _).contMDiffAt.comp q hy
  have h0 : ContMDiffAt p1nc1IV 𝓘(ℝ, E3) ∞
      (fun q : ℂ × S2 × (Fin 3 → E3) => (1 - p1neTh q.2.1) • q.2.2 0) q :=
    (contMDiffAt_const.sub hθ).smul (hwr 0)
  by_cases hlow : p1nsHt q.2.1 < 3 / 5
  · refine h0.congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun q : ℂ × S2 × (Fin 3 → E3) => p1nsHt q.2.1) q :=
      contMDiff_p1nsHt.continuous.continuousAt.comp hy.continuousAt
    filter_upwards [hc.eventually (gt_mem_nhds hlow)] with q' hq'
    have e : p1neTh q'.2.1 = 0 := p1nsCut_eq_zero (by norm_num) (le_of_lt hq')
    rw [p1nc1GlV, e, zero_smul, add_zero]
  · have hy2 : q.2.1 ≠ -pt 2 := p1ns_ne_neg_of_ht (by linarith [not_lt.1 hlow])
    have hpr : ContMDiffAt p1nc1IV (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) ∞
        (fun q : ℂ × S2 × (Fin 3 → E3) => (q.1, q.2.1)) q := contMDiffAt_fst.prodMk hy
    have hS : ContMDiffAt p1nc1IV 𝓘(ℝ, E2) ∞
        (fun q : ℂ × S2 × (Fin 3 → E3) => p1tsSif (q.1, q.2.1)) q :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) (g := p1tsSif) q
        (contMDiffAt_p1tsSif ha _) hpr
    have hω : ContMDiffAt p1nc1IV 𝓘(ℝ) ∞
        (fun q : ℂ × S2 × (Fin 3 → E3) => p1nc1Om (p1tsSif (q.1, q.2.1))) q :=
      (contMDiff_p1nsCut (1 / 8) (3 / 8)).contMDiffAt.comp q hS
    have hP : ∀ r : Fin 3, ContMDiffAt p1nc1IV 𝓘(ℝ, E2) ∞
        (fun q : ℂ × S2 × (Fin 3 → E3) => p1nsP32 (q.2.2 r)) q := fun r =>
      p1nsP32.contDiff.contMDiff.contMDiffAt.comp q (hwr r)
    have hsrc : q.2.1 ∈ (chartAt E2 (pt 2 : S2)).source := by
      rw [← extChartAt_source 𝓘(ℝ, E2)]
      exact p1ng_mem_source hy2
    have hφ : ContMDiffAt p1nc1IV 𝓘(ℝ, E2) ∞ (fun q : ℂ × S2 × (Fin 3 → E3) => φp q.2.1) q :=
      (contMDiffAt_extChartAt' hsrc).comp q hy
    have hbφ : ContMDiffAt p1nc1IV 𝓘(ℝ, E2) ∞ (fun q : ℂ × S2 × (Fin 3 → E3) =>
        nodeSec_b stdCutoff (glLength q.1) (nodeU_chart q.2.1) • φp q.2.1) q :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) (g := fun p : ℂ × S2 =>
        nodeSec_b stdCutoff (glLength p.1) (nodeU_chart p.2) • φp p.2) q
        (contMDiffAt_p1ns_bphi isCutoff_stdCutoff ha.1 hy2) hpr
    have hin := ((((contMDiffAt_const (c := (1 : ℝ))).sub hω).smul (hP 1)).add
      (hω.smul (hP 2))).sub hφ |>.add hbφ
    have hD : ContMDiffAt p1nc1IV 𝓘(ℝ, E2 →L[ℝ] E3) ∞
        (fun q : ℂ × S2 × (Fin 3 → E3) => p1nc1Dv q.2.1) q :=
      ContMDiffAt.comp (g := p1nc1Dv) q (contMDiffAt_p1nc1Dv hy2) hy
    exact h0.add (hθ.smul (hD.clm_apply hin))

/-- **The value function is `C^∞`** for a smooth `ρ` supported in `t4kΛ`. -/
theorem contDiff_p1nc1GlH {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ t4kΛ) (z : S2) :
    ContDiff ℝ ∞ (p1nc1GlH ρ z) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  by_cases h1 : q.1 ∈ tsupport ρ
  swap
  · refine (contDiffAt_const (c := (0 : E2))).congr_of_eventuallyEq ?_
    have ho : IsOpen {q : ℂ × E2 × (Fin 3 → E3) | q.1 ∉ tsupport ρ} :=
      (isClosed_tsupport ρ).isOpen_compl.preimage continuous_fst
    filter_upwards [ho.mem_nhds h1] with q' hq'
    rw [p1nc1GlH, image_eq_zero_of_notMem_tsupport hq', zero_smul]
  have ha : q.1 ∈ t4kΛ := hρs h1
  have hx : ContDiff ℝ ∞ fun q : ℂ × E2 × (Fin 3 → E3) => q.2.1 := contDiff_fst.comp contDiff_snd
  have hpt : ContMDiffAt 𝓘(ℝ, ℂ × E2 × (Fin 3 → E3)) p1nc1IV ∞
      (fun q : ℂ × E2 × (Fin 3 → E3) => (q.1, lbq z q.2.1, q.2.2)) q :=
    contDiff_fst.contMDiff.contMDiffAt.prodMk
      (((contMDiff_s2_symm z).contMDiffAt.comp q hx.contMDiff.contMDiffAt).prodMk
        (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffAt)
  have hV : ContDiffAt ℝ ∞ (fun q : ℂ × E2 × (Fin 3 → E3) =>
      p1nc1GlV (q.1, lbq z q.2.1, q.2.2)) q :=
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := p1nc1IV) (g := p1nc1GlV) q
      (contMDiffAt_p1nc1GlV (q := (q.1, lbq z q.2.1, q.2.2)) ha) hpt)
  exact (hρ.contDiffAt.comp q contDiffAt_fst).smul
    (((contDiff_lbM z).comp hx).contDiffAt.clm_apply hV)

end Val

/-! ## 3. The field -/

section Field

variable (a : ℂ) (Φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (η : Section E2 chain3.X)

/-- The section `η_B ∘ r`, cut off near `e₂` by its value there. -/
def p1nc1Zc (y : S2) : E2 :=
  Φ y • p1csZ2 η (Sum.inl y) + (1 - Φ y) • p1csZ2 η (Sum.inl (pt 2))

/-- **The reading of the glued map in the chart at `e₂`.** -/
def p1nc1Wf (y : S2) : E2 :=
  (1 - p1nc1Om ((p1tsS a).symm y)) • nodeSec_G stdCutoff a (p1csZ1 η) y +
    p1nc1Om ((p1tsS a).symm y) • p1nc1Zc Φ η ((p1tsS a).symm y)

/-- **The vector field of the glued map** of the first node on the sphere `A`. -/
def p1nc1F (y : S2) : E2 :=
  (1 - p1neTh y) • η (NTSph.comp chain3.k 0 y) +
    p1neTh y • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y
      (p1nc1Wf a Φ η y - φp y + nodeSec_b stdCutoff (glLength a) (nodeU_chart y) • φp y)

/-- The three input sections. -/
def p1nc1In : Fin 3 → S2 → E3 :=
  ![p1csAf η, fun y => p1nsI23 (nodeSec_G stdCutoff a (p1csZ1 η) y),
    fun y => p1nsI23 (p1nc1Zc Φ η ((p1tsS a).symm y))]

variable {a}

/-- **The value function at the input sections is `F`.** -/
theorem p1nc1GlH_eq {ρ : ℂ → ℝ} (ha : a ∈ t4kΛ) (hρ1 : ρ a = 1) (z : S2) (x : E2) :
    p1nc1GlH ρ z (a, x, fun r => p1nc1In a Φ η r (lbq z x)) =
      tangentCoordChange 𝓘(ℝ, E2) (lbq z x) z (lbq z x) (p1nc1F a Φ η (lbq z x)) := by
  rw [← lbM_incD]
  change ρ a • lbM z x _ = _
  rw [hρ1, one_smul]
  congr 1
  set y := lbq z x
  change (1 - p1neTh y) • p1csAf η y + p1neTh y • p1nc1Dv y
    ((1 - p1nc1Om (p1tsSif (a, y))) • p1nsP32 (p1nsI23 (nodeSec_G stdCutoff a (p1csZ1 η) y)) +
      p1nc1Om (p1tsSif (a, y)) • p1nsP32 (p1nsI23 (p1nc1Zc Φ η ((p1tsS a).symm y))) - φp y +
        nodeSec_b stdCutoff (glLength a) (nodeU_chart y) • φp y) = incD y (p1nc1F a Φ η y)
  rw [p1nsP32_I23, p1nsP32_I23, ← p1tsS_symm_eq_f ha, p1nc1F, map_add (incD y), map_smul (incD y),
    map_smul (incD y)]
  congr 1
  · by_cases h : p1nsHt y ≤ 4 / 5
    · rw [p1csAf_far η h]
    · have e : p1neTh y = 1 := p1nsCut_eq_one (by norm_num) (le_of_lt (not_le.1 h))
      rw [e, sub_self, zero_smul, zero_smul]
  · by_cases h : p1nsHt y ≤ 3 / 5
    · have e : p1neTh y = 0 := p1nsCut_eq_zero (by norm_num) h
      rw [e, zero_smul, zero_smul]
    · rw [p1nc1Dv_eq (p1ns_mem_source_pt2 (by linarith [not_le.1 h]))]
      rfl

end Field

/-! ## 4. The map of the field -/

section Ex

variable {a : ℂ} (ha : a ∈ t4kΛ)

lemma p1nc1_chi_le {y : S2} (hy : 0 ≤ p1nsHt y) : ‖nodeU_chart y‖ ≤ 1 := by
  have hne : y ≠ -pt 2 := p1ns_ne_neg_of_ht (by linarith)
  have hs : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hne
  have e := p1nsHt_symm (nodeU_chart y)
  rw [nodeU_chart.left_inv hs] at e
  rw [e, le_div_iff₀ (by positivity)] at hy
  nlinarith [norm_nonneg (nodeU_chart y)]

lemma p1nc1_ht_of_chi {y : S2} (hne : y ≠ -pt 2) (h : 1 ≤ ‖nodeU_chart y‖) : p1nsHt y ≤ 0 := by
  have hs : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hne
  have e := p1nsHt_symm (nodeU_chart y)
  rw [nodeU_chart.left_inv hs] at e
  rw [e]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)

include ha in
/-- `S_a (S_a⁻¹ y) = y` with `S_a = M_{c(a)}`. -/
lemma p1nc1_Sc_symm (y : S2) : p1cgSc a ((p1tsS a).symm y) = y := by
  rw [p1cgSc_eq_S ha]; exact (p1tsS a).apply_symm_apply y

include ha in
lemma p1nc1_symm_ne {y : S2} (hy : y ≠ -pt 2) : ((p1tsS a).symm y : S2) ≠ -pt 2 := fun h =>
  hy (by rw [← p1nc1_Sc_symm ha y, h, p1cgSc_neg])

include ha in
/-- `χ(y) = c(a) χ(S_a⁻¹ y)`. -/
lemma p1nc1_chi_symm {y : S2} (hy : y ≠ -pt 2) :
    nodeU_chart y = nodeSa_c a * nodeU_chart ((p1tsS a).symm y) := by
  conv_lhs => rw [← p1nc1_Sc_symm ha y]
  exact p1cgSc_chi_apply a (p1nc1_symm_ne ha hy)

lemma p1nc1_norm_c_le (ha : a ∈ t4kΛ) : ‖nodeSa_c a‖ ≤ Real.exp (-2 * Real.pi) := by
  rw [nodeSa_norm_c]
  have hR := Neck.four_lt_glLength ha.1 ha.2
  exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

include ha in
/-- **`S_a⁻¹` does not raise the height.** -/
lemma p1nc1_ht_symm (y : S2) : p1nsHt ((p1tsS a).symm y) ≤ p1nsHt y := by
  by_cases hy : y = -pt 2
  · have e : ((p1tsS a).symm y : S2) = -pt 2 := by
      rw [hy]
      have : p1tsS a (-pt 2) = -pt 2 := by rw [← p1cgSc_eq_S ha, p1cgSc_neg]
      conv_lhs => rw [← this]
      exact (p1tsS a).symm_apply_apply _
    rw [e, hy]
  · have hz := p1nc1_symm_ne ha hy
    set z : S2 := (p1tsS a).symm y
    have e1 := p1nsHt_symm (nodeU_chart y)
    rw [nodeU_chart.left_inv ((nodeSa_mem_chi_source_iff y).2 hy)] at e1
    have e2 := p1nsHt_symm (nodeU_chart z)
    rw [nodeU_chart.left_inv ((nodeSa_mem_chi_source_iff z).2 hz)] at e2
    have hc := p1nc1_norm_c_le ha
    have hc1 : ‖nodeSa_c a‖ ≤ 1 := hc.trans (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))
    have hn : ‖nodeU_chart y‖ ≤ ‖nodeU_chart z‖ := by
      rw [p1nc1_chi_symm ha hy, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hc1
    have hn2 : ‖nodeU_chart y‖ ^ 2 ≤ ‖nodeU_chart z‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

include ha in
/-- At height `≤ 4/5` the point `S_a⁻¹ y` lies at height `≤ 0`. -/
lemma p1nc1_ht_symm_low {y : S2} (h : p1nsHt y ≤ 4 / 5) : p1nsHt ((p1tsS a).symm y) ≤ 0 := by
  by_cases hy : y = -pt 2
  · exact (p1nc1_ht_symm ha y).trans (by rw [hy, p1nsHt_neg_two]; norm_num)
  · refine p1nc1_ht_of_chi (p1nc1_symm_ne ha hy) ?_
    have h1 := p1ns_chi_ge hy h
    rw [p1nc1_chi_symm ha hy, norm_mul] at h1
    have hc := p1nc1_norm_c_le ha
    have he := p1ns_exp_lt
    by_contra hlt
    have := mul_le_mul hc (le_of_lt (not_le.1 hlt)) (norm_nonneg _) (Real.exp_pos _).le
    linarith

include ha in
/-- At a point with `ht(S_a⁻¹ y) ≥ 0` the cut-off `b_a` vanishes. -/
lemma p1nc1_b_zero {y : S2} (h : 0 ≤ p1nsHt ((p1tsS a).symm y)) :
    nodeSec_b stdCutoff (glLength a) (nodeU_chart y) = 0 := by
  have hy : y ≠ -pt 2 := fun e => by
    have := h.trans (p1nc1_ht_symm ha y)
    rw [e, p1nsHt_neg_two] at this
    norm_num at this
  refine nodeSec_b_eq_zero isCutoff_stdCutoff ?_
  rw [p1nc1_chi_symm ha hy, norm_mul]
  have h1 := p1nc1_chi_le h
  have hR := Neck.four_lt_glLength ha.1 ha.2
  calc ‖nodeSa_c a‖ * ‖nodeU_chart ((p1tsS a).symm y)‖ ≤ ‖nodeSa_c a‖ * 1 :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = Real.exp (-2 * Real.pi * (glLength a + 2)) := by rw [mul_one, nodeSa_norm_c]
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

include ha in
lemma p1nc1_theta (y : S2) : p1cgTheta a y = gwIso_R ((p1tsS a).symm y) := by
  conv_lhs => rw [← p1nc1_Sc_symm ha y]
  exact p1cgTheta_Sc a _

variable {Φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯} {η : Section E2 chain3.X}

include ha in
/-- **The reading of the glued map**: `W = nodeSec_G a (Γ η_A, η_B)` at height `≥ 0`, where the
cut-off is `1`. -/
theorem p1nc1Wf_eq {y : S2} (hy : 0 ≤ p1nsHt y) (hΦ : Φ ((p1tsS a).symm y) = 1) :
    p1nc1Wf a Φ η y = nodeSec_G stdCutoff a (p1cgZeta1 η) y := by
  have hne : y ≠ -pt 2 := p1ns_ne_neg_of_ht (by linarith)
  set z : S2 := (p1tsS a).symm y with hz
  have e1 : p1nsHt z ≤ 3 / 8 → nodeSec_G stdCutoff a (p1csZ1 η) y =
      nodeSec_G stdCutoff a (p1cgZeta1 η) y := fun h => by
    rw [p1cg_G_eq _ _ _ hne, p1cg_G_eq _ _ _ hne, p1csZ1_agree_inl η hy, p1nc1_theta ha,
      p1csZ1_agree_inr η (by rw [p1cc_R_ht]; linarith)]
  have e2 : 1 / 8 ≤ p1nsHt z → p1nc1Zc Φ η z = nodeSec_G stdCutoff a (p1cgZeta1 η) y := fun h => by
    rw [p1cg_G_eq _ _ _ hne, p1nc1_b_zero ha (by linarith), zero_smul, zero_add, sub_zero, one_smul,
      p1nc1_theta ha, p1nc1Zc, hΦ, one_smul, sub_self, zero_smul, add_zero,
      p1csZ2_agree_inl η (by linarith)]
    change η (NTSph.comp chain3.k 1 (rotS ntFlip z)) = η (NTSph.comp chain3.k 1 (gwIso_R z))
    rw [p1cg_R_eq_flip]
  rw [p1nc1Wf, ← hz]
  by_cases h1 : p1nsHt z ≤ 1 / 8
  · rw [p1nc1Om_zero h1, sub_zero, one_smul, zero_smul, add_zero,
      e1 (by linarith)]
  · by_cases h2 : 3 / 8 ≤ p1nsHt z
    · rw [p1nc1Om_one h2, sub_self, one_smul, zero_smul, zero_add,
        e2 (by linarith)]
    · rw [e1 (le_of_lt (not_le.1 h2)), e2 (le_of_lt (not_le.1 h1)), ← add_smul, sub_add_cancel,
        one_smul]

include ha in
/-- At height `≤ 4/5` the field is `η_A`. -/
lemma p1nc1F_low {y : S2} (h : p1nsHt y ≤ 4 / 5) (hΦ : Φ ((p1tsS a).symm y) = 1) :
    p1nc1F a Φ η y = η (NTSph.comp chain3.k 0 y) := by
  by_cases h3 : p1nsHt y ≤ 3 / 5
  · rw [p1nc1F, p1nc1Th_zero h3, sub_zero, one_smul, zero_smul, add_zero]
  have h3' := not_le.1 h3
  have hne : y ≠ -pt 2 := p1ns_ne_neg_of_ht (by linarith)
  have hs : y ∈ (φp).source := p1ns_mem_source_pt2 (by linarith)
  rw [p1nc1F, p1nc1Wf_eq ha (by linarith) hΦ, p1cg_G_eq _ _ _ hne, p1ne_b_one ha hne h, sub_self,
    zero_smul, one_smul, one_smul, add_zero]
  have e : p1cgZeta1 η (Sum.inl y) - φp y + φp y =
      tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (NTSph.comp chain3.k 0 y)) := by
    rw [sub_add_cancel]; rfl
  rw [e, tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hs⟩, mem_extChartAt_source y⟩,
    tangentCoordChange_self (mem_extChartAt_source y), ← add_smul, sub_add_cancel, one_smul]

include ha in
/-- **The map of the field is the glued map of the first node**, where the cut-off is `1`. -/
theorem p1nc1_ex_F {y : S2} (hΦ : Φ ((p1tsS a).symm y) = 1) :
    p1NLoc.ex ⟨y, p1nc1F a Φ η y⟩ =
      p1NGl stdCutoff a (p1cgW1 (ntExp ntCentre3 p1NLoc η)) y := by
  by_cases h : p1nsHt y ≤ 4 / 5
  · rw [p1nc1F_low ha h hΦ, p1ns_gl_far isCutoff_stdCutoff ha _ h]
    exact (p1cg_cmp_main p1NLoc η y).symm
  have h' := not_le.1 h
  have hne : y ≠ -pt 2 := p1ns_ne_neg_of_ht (by linarith)
  have hs : y ∈ (φp).source := p1ns_mem_source_pt2 (by linarith)
  have hc : p1lCen (y : E3) = ((pt 2 : S2) : E3) :=
    p1lCen_eq_pt (by change 1 / 2 ≤ p1nsHt y; linarith)
  have hW : p1cgW1 (ntExp ntCentre3 p1NLoc η) (Sum.inl y) = (φp).symm (φp y +
      tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (NTSph.comp chain3.k 0 y))) :=
    (p1cg_cmp_main p1NLoc η y).trans (p1NLoc_chart hs hc _)
  rw [p1cg_gl_eq_read (F := fun y => φp y) (ζ := p1cgZeta1 η) a hne, p1NLoc_chart hs hc]
  · congr 1
    rw [p1nc1F, p1nc1Th_one h'.le, sub_self, zero_smul, zero_add, one_smul,
      tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source y⟩, hs⟩, tangentCoordChange_self hs,
      p1nc1Wf_eq ha (by linarith) hΦ]
    abel
  · rw [hW]
    refine ⟨p1ng_symm_ne _, ?_⟩
    rw [p1ng_phi_symm]; rfl
  · change φp (p1cgCmp (ntExp ntCentre3 p1NLoc η) 1 (p1cgTheta a y)) =
      η (NTSph.comp chain3.k 1 (p1cgTheta a y))
    rw [p1cg_cmp_ghost p1NLoc η (by decide), p1cc_ex_pt2, p1ng_phi_symm]

end Ex

/-! ## 5. The family of the glued section -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  {c0 : E} (A : SectionAtlas (E := E) twoSpheres (fun _ => c0)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- **The glued section on the sphere `S²`**: near every `a⁰ ∈ t4kΛ`, a family from the blocks of an
atlas of `twoSpheres` to those of an atlas of `sphere3`, in the class `IsScFam n` for every `n`,
mapping the representatives of a continuous matching `ζ` to those of `y ↦ nodeSec_G a ζ y`. -/
theorem p1nc1_exists_gFam (hA : IsStdNeck A) (hG : GlueCharts A) {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
      ∃ Z : ℂ → ScOperator (blocks A δ h0 hmono) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n ℂ (blocks A δ h0 hmono) (blocks As δs h0s hmonos) B Z) ∧
        ∀ a ∈ B, ∀ (v : (blocks A δ h0 hmono) 0) (ζ : Section E twoSpheres), IsRep ζ v →
          Continuous ζ → IsMatchingSection twoSpheres ζ →
            IsRep (A := As) (fun y => nodeSec_G stdCutoff a ζ y) (Z a 0 v) := by
  obtain ⟨B₁, hB₁o, ha₁B₁, hB₁, F, hF, hFr⟩ :=
    t4k_fwdFam_core As δs h0s hmonos A δ h0 hmono (t4kk_transOut hA hG) ha₀.1 ha₀.2
      (le_refl (1 / 2 : ℝ))
  obtain ⟨B₂, hB₂o, ha₂B₂, hB₂Λ, U, hU, hUr⟩ :=
    t4r4_exists_blockFam (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) isOpen_t4kΛ
      (Nf := t4kMf) (N := t4kM) (fun _ ha y => t4kMf_contMDiffAt ha y)
      (fun _ ha y => t4kM_apply_f ha y) As δs h0s hmonos ha₀
  set hd := sphere3_sectionsDense q' As δs h0s hmonos
  refine ⟨B₁ ∩ B₂, hB₁o.inter hB₂o, ⟨ha₁B₁, ha₂B₂⟩, fun q hq => hB₂Λ hq.2,
    fun a => (U a).comp (hd.inclOp.comp ((F a).comp (ScOperator.id _))),
    fun n => IsScFam.comp (hB₁o.inter hB₂o) ((hU n).mono inter_subset_right)
      (((hF n).sandwich hd.inclOp (ScOperator.id _)).mono inter_subset_left),
    fun a hq v ζ hr hc hm => ?_⟩
  have hx := (torusEta_spec (F a 0 v)).2.1
  rw [hFr a hq.1 v ζ hr hc hm] at hx
  have hy := hUr a hq.2 _ _ hx
  have hΛ : a ∈ t4kΛ := hB₂Λ hq.2
  have e : ∀ y : S2, nodeSec_G stdCutoff a ζ (nodeSa_mobInv (nodeSa_c a) (t4kM a y)) =
      nodeSec_G stdCutoff a ζ y := fun y => by
    rw [t4kM_eq hΛ, nodeSa_mobInv_mob (nodeSa_c_ne_one hΛ.1 hΛ.2) (nodeSa_c_ne_I hΛ.1 hΛ.2)]
  exact p1ns_isRep_congr (funext e) hy

end Fam

end GWMemoir
