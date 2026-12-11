import GWMemoir.P1SmReg

/-!
# `M ∘ ex_id(ξ)` has area `≥ 0` on a ball of sections, uniformly in the holomorphic `M`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.4 (p. 4) and
§3.1 (p. 66), for `sphere3`, `Q = S²` (`omS2`, `jStd`) with the radial local addition, at the
centre `u = id` (`ncMU`), for a section atlas `A` whose discs lie in the charts of `S²`.  This is
the field `area_nonneg` of the stable maps `(sphere3, M_p ∘ ex_id(ξ))` of the smooth chart
`Ψ_sm`.

By `p1sm_area_nonneg` it suffices that `ω(du v, du (j v)) ≥ 0` at every point.

**Holomorphic post-composition.**  If `T : T_q S² → T_{q'} S²` commutes with `j`, then
`ω_q(a, b) ≥ 0` gives `ω_{q'}(T a, T b) ≥ 0` (`p1sa_holo_nonneg`): for `a ≠ 0`, `a` and `j a`
span the plane, `b = α a + β j a`, `ω_q(a, b) = β ω_q(a, j a)` with `ω_q(a, j a) > 0`, so
`β ≥ 0`, and `ω_{q'}(T a, T b) = β ω_{q'}(T a, j T a) ≥ 0`.  So for `u = M ∘ ex_id(ξ)` with `M`
holomorphic only `ex_id(ξ)` matters, and the radius does not depend on `M` (in particular not on
`p` for `M = M_p`).

**The perturbation.**  In the chart `ψ` at a disc centre `z`, `ex_id(ξ)` reads
`W(x) = s2E z (x, c̃(x))`, `DW = D₁ s2E (x, c̃) + D₂ s2E (x, c̃) ∘ Dc̃`, and
`ω(d ex v, d ex (j v))` is `p1saF z x c̃(x) Dc̃(x) a` (`p1saF`: `ω` and `j` read in the chart).
At `(c, Λ) = (0, 0)` this is `ω(a, j a) > 0` for `a ≠ 0` (`s2E (x, 0) = x`,
`D₁ s2E (x, 0) = id`).  On the compact set `x ∈ place_i(r² ≤ 1/8)`, `‖a‖ = 1`, positivity
persists for `‖c‖, ‖Λ‖ < ρ` (`p1sa_eventually`, the tube lemma
`IsCompact.eventually_forall_of_forall_eventually`).  The `C⁰` and `C¹` sizes of `c̃` on the disc
cores are bounded by `K ‖v‖` (`p1sa_s2C_bound`): the `C⁰` bound from `H³ ⊂ C⁰`
(`abs_le_of_ae_eq_three`), the `C¹` bound from `∂_d c = g_d - ∂_d β · c` on the core, where
`g_d` is the continuous representative of `∂_d v ∈ H²` (`DiscC1U`) and `|g_d| ≤ 3 ‖∂_d v‖_{H²}`
(`abs_le_of_ae_eq`).

* **`p1sa_omS2_pos`**: `ω_x(w, j w) > 0` for `w ≠ 0`;
* **`p1sa_holo_nonneg`**: holomorphic linear maps preserve `ω(a, b) ≥ 0`;
* `p1sa_chart_pos`, `p1sa_D1_zero`, `p1saF`, **`p1sa_eventually`**: positivity in the chart and
  its persistence;
* `p1sa_cU_bound`, **`p1sa_s2C_bound`**: the uniform `C¹` bound of the disc coordinates;
* `p1sa_pos_at`: the reading of `ω(d ex w, d ex (j w))` through the chart at a disc centre;
* **`p1sa_exists_rad`**: there is `r > 0` such that for every continuous section `ξ` represented
  by `v` with `‖v‖ < r`, `ex_id(ξ)` is differentiable and `ω(d ex v, d ex (j v)) ≥ 0`
  everywhere;
* **`p1sa_area_nonneg_comp`**: then `M ∘ ex_id(ξ)` has area `≥ 0` on every component, for every
  smooth holomorphic `M : S² → S²`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Linear algebra on `(S², ω, j)` -/

section Lin

/-- **`ω_x(w, j w) > 0`** for `w ≠ 0`. -/
theorem p1sa_omS2_pos (x : S2) {w : E2} (hw : w ≠ 0) : 0 < omS2Map x w (jStdMap x w) := by
  rw [omS2Map_apply, jStdMap]
  simp only [ContinuousLinearMap.comp_apply]
  rw [incD_retrD_of_perp x (inner_crossL_self _ _)]
  refine real_inner_self_pos.2 fun h0 => hw ?_
  have h1 := crossL_crossL (x : E3) (incD x w)
  rw [h0, map_zero, inner_incD, zero_smul, zero_sub, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere x, one_pow, one_smul] at h1
  have ha : incD x w = 0 := neg_eq_zero.1 h1.symm
  rw [← retrD_incD x w, ha, map_zero]

lemma p1sa_om_self (x : S2) (a : E2) : omS2Map x a a = 0 := by
  have := omS2Map_antisymm x a a
  linarith

/-- For `a ≠ 0`, the vectors `a` and `j a` span `T_x S²`. -/
lemma p1sa_span (x : S2) {a : E2} (ha : a ≠ 0) (b : E2) :
    ∃ α β : ℝ, b = α • a + β • jStdMap x a := by
  have hli : LinearIndependent ℝ ![a, jStdMap x a] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have h1 := congrArg (fun w => omS2Map x a w) hst
    simp only [map_add, map_smul, smul_eq_mul, map_zero, p1sa_om_self, mul_zero,
      zero_add] at h1
    have ht : t = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h (p1sa_omS2_pos x ha).ne'
    subst ht
    simp only [zero_smul, add_zero] at hst
    exact ⟨(smul_eq_zero.1 hst).resolve_right ha, rfl⟩
  have hsp := hli.span_eq_top_of_card_eq_finrank (by simp)
  have hb : b ∈ Submodule.span ℝ (Set.range ![a, jStdMap x a]) := by rw [hsp]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hb
  refine ⟨c 0, c 1, ?_⟩
  rw [← hc, Fin.sum_univ_two]
  rfl

/-- **Holomorphic linear maps preserve `ω(a, b) ≥ 0`**: if `T : T_q S² → T_{q'} S²` satisfies
`T ∘ j_q = j_{q'} ∘ T`, then `ω_q(a, b) ≥ 0` gives `ω_{q'}(T a, T b) ≥ 0`. -/
theorem p1sa_holo_nonneg {q q' : S2} (T : E2 →L[ℝ] E2)
    (hT : ∀ a, T (jStdMap q a) = jStdMap q' (T a)) {a b : E2} (h : 0 ≤ omS2Map q a b) :
    0 ≤ omS2Map q' (T a) (T b) := by
  by_cases ha : a = 0
  · subst ha; simp
  obtain ⟨α, β, rfl⟩ := p1sa_span q ha b
  have hq := p1sa_omS2_pos q ha
  simp only [map_add, map_smul, smul_eq_mul, p1sa_om_self, mul_zero, zero_add] at h ⊢
  have hβ : 0 ≤ β := by
    by_contra hneg
    push Not at hneg
    nlinarith
  rw [hT a]
  have := p1sm_omS2_tame q' (T a)
  exact mul_nonneg hβ this

end Lin

/-! ## 2. Positivity in the chart and its persistence -/

section Chart

/-- **`ω(a, j a) > 0` read in the chart at `z`**, for `a ≠ 0`. -/
lemma p1sa_chart_pos (z : S2) (x : E2) {a : E2} (ha : a ≠ 0) :
    0 < inChart omS2Map z x a (s2J jStd z x a) := by
  set q := (extChartAt 𝓘(ℝ, E2) z).symm x
  have hq : q ∈ (extChartAt 𝓘(ℝ, E2) z).source := s2_symm_mem_source z x
  have e1 : inChart omS2Map z x a (s2J jStd z x a) =
      omS2Map q (tangentCoordChange 𝓘(ℝ, E2) z q q a)
        (tangentCoordChange 𝓘(ℝ, E2) z q q (s2J jStd z x a)) := rfl
  have e2 : tangentCoordChange 𝓘(ℝ, E2) z q q (s2J jStd z x a) =
      jStdMap q (tangentCoordChange 𝓘(ℝ, E2) z q q a) := by
    change tangentCoordChange 𝓘(ℝ, E2) z q q (tangentCoordChange 𝓘(ℝ, E2) q z q
      (jStdMap q (tangentCoordChange 𝓘(ℝ, E2) z q q a))) = _
    exact s2_tcc_inv z q hq _
  rw [e1, e2]
  refine p1sa_omS2_pos q fun h0 => ha ?_
  rw [← s2_tcc_inv' z q hq a, h0, map_zero]

/-- `D₁ s2E (x, 0) = id`, since `s2E (x, 0) = x`. -/
lemma p1sa_D1_zero (z : S2) (x : E2) : s2D1 z (x, 0) = ContinuousLinearMap.id ℝ E2 := by
  have hd := differentiableAt_s2E z (zero_mem_s2Dom z x)
  have h1 : HasFDerivAt (s2E z ∘ fun x' : E2 => (x', (0 : E2)))
      ((fderiv ℝ (s2E z) (x, 0)).comp (ContinuousLinearMap.inl ℝ E2 E2)) x :=
    hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0 : E2))
  have h2 : HasFDerivAt (s2E z ∘ fun x' : E2 => (x', (0 : E2))) (ContinuousLinearMap.id ℝ E2)
      x := by
    have e : (s2E z ∘ fun x' : E2 => (x', (0 : E2))) = id := funext fun x' => s2E_zero z x'
    rw [e]; exact hasFDerivAt_id x
  exact h1.unique h2

/-- **`ω(DW a, DW (j a))` in the chart at `z`**, with `DW = D₁ s2E (x, c) + D₂ s2E (x, c) ∘ Λ`. -/
def p1saF (z : S2) (x c : E2) (Λ : E2 →L[ℝ] E2) (a : E2) : ℝ :=
  inChart omS2Map z (s2E z (x, c)) ((s2D1 z (x, c) + (s2D2 z (x, c)).comp Λ) a)
    ((s2D1 z (x, c) + (s2D2 z (x, c)).comp Λ) (s2J jStd z x a))

lemma p1saF_smul (z : S2) (x c : E2) (Λ : E2 →L[ℝ] E2) (t : ℝ) (a : E2) :
    p1saF z x c Λ (t • a) = t ^ 2 * p1saF z x c Λ a := by
  simp only [p1saF, map_smul, smul_eq_mul, _root_.smul_apply]
  ring

/-- **Positivity persists**: for `K` compact, for `(c, Λ)` near `0`, every `x ∈ K` has
`(x, c) ∈ s2Dom z` and `p1saF z x c Λ a ≥ 0` for all `a`. -/
theorem p1sa_eventually (z : S2) {K : Set E2} (hK : IsCompact K) :
    ∀ᶠ cΛ : E2 × (E2 →L[ℝ] E2) in 𝓝 0, ∀ x ∈ K,
      (x, cΛ.1) ∈ s2Dom z ∧ ∀ a, 0 ≤ p1saF z x cΛ.1 cΛ.2 a := by
  set S : Set E2 := Metric.sphere 0 1
  have hS : IsCompact S := isCompact_sphere 0 1
  set P : (E2 × (E2 →L[ℝ] E2)) → E2 × E2 → Prop := fun cΛ xa =>
    (xa.1, cΛ.1) ∈ s2Dom z ∧ 0 < p1saF z xa.1 cΛ.1 cΛ.2 xa.2 with hPdef
  have hopen : IsOpen {w : (E2 × (E2 →L[ℝ] E2)) × (E2 × E2) | P w.1 w.2} := by
    set G : (E2 × (E2 →L[ℝ] E2)) × (E2 × E2) → E2 × E2 := fun w => (w.2.1, w.1.1)
    have hG : Continuous G := (continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.comp continuous_fst)
    set V := G ⁻¹' s2Dom z
    have hV : IsOpen V := (isOpen_s2Dom z).preimage hG
    have hmaps : MapsTo G V (s2Dom z) := fun w hw => hw
    have hE : ContinuousOn (fun w => s2E z (G w)) V :=
      (contDiffOn_s2E z).continuousOn.comp hG.continuousOn hmaps
    have hD1 : ContinuousOn (fun w => s2D1 z (G w)) V :=
      (contDiffOn_s2D1 z).continuousOn.comp hG.continuousOn hmaps
    have hD2 : ContinuousOn (fun w => s2D2 z (G w)) V :=
      (contDiffOn_s2D2 z).continuousOn.comp hG.continuousOn hmaps
    have hΛ : ContinuousOn (fun w : (E2 × (E2 →L[ℝ] E2)) × (E2 × E2) => w.1.2) V :=
      (continuous_snd.comp continuous_fst).continuousOn
    have hL : ContinuousOn (fun w => s2D1 z (G w) + (s2D2 z (G w)).comp w.1.2) V :=
      hD1.add (hD2.clm_comp hΛ)
    have ha : ContinuousOn (fun w : (E2 × (E2 →L[ℝ] E2)) × (E2 × E2) => w.2.2) V :=
      (continuous_snd.comp continuous_snd).continuousOn
    have hJ : ContinuousOn (fun w : (E2 × (E2 →L[ℝ] E2)) × (E2 × E2) =>
        s2J jStd z w.2.1 w.2.2) V :=
      ((contDiff_s2J jStd z).continuous.comp
        (continuous_fst.comp continuous_snd)).continuousOn.clm_apply ha
    have hΩ : ContinuousOn (fun w => inChart omS2Map z (s2E z (G w))) V :=
      (contDiff_inChart_omS2Map z).continuous.comp_continuousOn hE
    have hF : ContinuousOn (fun w : (E2 × (E2 →L[ℝ] E2)) × (E2 × E2) =>
        p1saF z w.2.1 w.1.1 w.1.2 w.2.2) V :=
      (hΩ.clm_apply (hL.clm_apply ha)).clm_apply (hL.clm_apply hJ)
    exact hF.isOpen_inter_preimage hV isOpen_Ioi
  have hev : ∀ xa ∈ K ×ˢ S, ∀ᶠ w in 𝓝 ((0 : E2 × (E2 →L[ℝ] E2)), xa), P w.1 w.2 := by
    rintro ⟨x, a⟩ ⟨-, ha⟩
    refine hopen.mem_nhds ⟨zero_mem_s2Dom z x, ?_⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp [S] at ha
    change 0 < p1saF z x 0 0 a
    simp only [p1saF, ContinuousLinearMap.comp_zero, add_zero, p1sa_D1_zero, s2E_zero,
      ContinuousLinearMap.id_apply]
    exact p1sa_chart_pos z x ha0
  have h := (hK.prod hS).eventually_forall_of_forall_eventually hev
  filter_upwards [h] with cΛ hcΛ x hx
  have ha₀ : (EuclideanSpace.single 0 1 : E2) ∈ S := by simp [S]
  refine ⟨(hcΛ (x, _) ⟨hx, ha₀⟩).1, fun a => ?_⟩
  by_cases ha : a = 0
  · subst ha; simp [p1saF]
  · have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
    have hu : ‖a‖⁻¹ • a ∈ S := by
      simp only [S, mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hn.ne'
    have h1 := (hcΛ (x, _) ⟨hx, hu⟩).2
    have e : a = ‖a‖ • (‖a‖⁻¹ • a) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    rw [e, p1saF_smul]
    exact mul_nonneg (sq_nonneg _) h1.le

end Chart

/-! ## 3. The uniform `C¹` bound of the disc coordinates -/

section Bound

/-- `‖L‖ ≤ ‖L e₀‖ + ‖L e₁‖` on `ℝ²`. -/
lemma p1sa_norm_clm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E2 →L[ℝ] F) :
    ‖L‖ ≤ ‖L (EuclideanSpace.single 0 1)‖ + ‖L (EuclideanSpace.single 1 1)‖ := by
  refine L.opNorm_le_bound (by positivity) fun w => ?_
  calc ‖L w‖ = ‖w 0 • L (EuclideanSpace.single 0 1) + w 1 • L (EuclideanSpace.single 1 1)‖ := by
        conv_lhs => rw [p1sm_E2_decomp w]
        rw [map_add, map_smul, map_smul]
    _ ≤ ‖w 0‖ * ‖L (EuclideanSpace.single 0 1)‖ + ‖w 1‖ * ‖L (EuclideanSpace.single 1 1)‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul, norm_smul])
    _ ≤ ‖w‖ * ‖L (EuclideanSpace.single 0 1)‖ + ‖w‖ * ‖L (EuclideanSpace.single 1 1)‖ := by
        gcongr <;> exact PiLp.norm_apply_le w _
    _ = _ := by ring

/-- The derivatives of the cut-off are bounded on the disc `r² ≤ 1/8`. -/
lemma p1sa_exists_dCut_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ d : Fin 2, ∀ p ∈ closedDisc, |dCut d p| ≤ B := by
  have hc : ∀ d : Fin 2, Continuous (dCut d) := fun d =>
    (contDiff_discCut.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := fun d : Fin 2 => isCompact_closedDisc.exists_bound_of_continuousOn (hc d).continuousOn
  choose C hC using h
  refine ⟨∑ d, |C d|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun d p hp => ?_⟩
  have h1 := hC d p hp
  rw [Real.norm_eq_abs] at h1
  exact h1.trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun d => |C d|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ d)))

lemma p1sa_core_sub {p : ℝ × ℝ} (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16) : p ∈ closedDisc := by
  change p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8
  linarith

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hA in
/-- **The disc coordinates and their derivatives on the core**: `|c_{i,k}| ≤ 3 ‖v‖` and
`|∂_d c_{i,k}| ≤ K ‖v‖` on `r² ≤ 1/16`, with `K` independent of the section. -/
lemma p1sa_cU_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ (η : Section E2 sphere3)
    (v : (blocks A δ h0 hmono) 0), IsContSection ncMU η → IsRep η v → ∀ i k,
      ∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
        |cU A i k η p| ≤ 3 * ‖v‖ ∧ DifferentiableAt ℝ (cU A i k η) p ∧
          ∀ d, |fderiv ℝ (cU A i k η) p (dir2 d)| ≤ K * ‖v‖ := by
  obtain ⟨B, hB0, hB⟩ := p1sa_exists_dCut_bound
  set N := ‖dH δ h0 hmono 0‖ + ‖dH δ h0 hmono 1‖
  have hN : 0 ≤ N := by positivity
  refine ⟨3 * N + 3 * B, by positivity, fun η v hc hr i k p hp => ?_⟩
  have hpD : p ∈ discD := mem_discD_of_core hp
  have hvb : ‖discBlock v i k‖ ≤ ‖v‖ := (norm_le_pi_norm (v.1) (i, k)).trans (norm_fst_le v)
  have hcU : |cU A i k η p| ≤ 3 * ‖v‖ := by
    have h1 := abs_le_of_ae_eq_three (discBlock v i k) isOpen_discD discD_sub
      (continuousOn_discRep A contMDiff_ncMU.continuous hc i k) (hr.1 i k) p hpD
    have e : discRep A i k η p = cU A i k η p := by
      rw [discRep_eq_cU]
      show discCut p * cU A i k η p = _
      rw [discCut_eq_one hp, one_mul]
    rw [e] at h1
    exact h1.trans (by gcongr)
  have D := (exists_discC1U sphere3_chartsOnto contMDiff_ncMU hA δ h0 hmono hc hr i k).some
  obtain ⟨hdiff, hder⟩ := D.cU_deriv hpD
  refine ⟨hcU, hdiff, fun d => ?_⟩
  have e := hder d
  rw [discCut_eq_one hp, one_mul] at e
  have hgd : |D.gd d p| ≤ 3 * ‖dH δ h0 hmono d (v.1 (i, k))‖ :=
    abs_le_of_ae_eq _ isOpen_openStrip subset_rfl (D.cont_gd d).continuousOn (D.ae_gd d) p
      (discD_sub hpD)
  have hdH : ‖dH δ h0 hmono d (v.1 (i, k))‖ ≤ N * ‖v‖ := by
    refine ((dH δ h0 hmono d).le_opNorm _).trans ?_
    have : ‖dH δ h0 hmono d‖ ≤ N := by
      fin_cases d
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _)
    exact mul_le_mul this hvb (norm_nonneg _) hN
  have hBd : |dCut d p| ≤ B := hB d p (p1sa_core_sub hp)
  have e' : fderiv ℝ (cU A i k η) p (dir2 d) = D.gd d p - dCut d p * cU A i k η p := by
    linarith
  rw [e']
  calc |D.gd d p - dCut d p * cU A i k η p| ≤ |D.gd d p| + |dCut d p| * |cU A i k η p| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ 3 * (N * ‖v‖) + B * (3 * ‖v‖) := by
        gcongr
        · exact hgd.trans (by gcongr)
    _ = (3 * N + 3 * B) * ‖v‖ := by ring

include hA in
/-- **The uniform `C¹` bound**: there is `K` such that for every continuous section `ξ`
represented by `v`, on every disc core, `c̃_i = s2C z_i ξ` is differentiable with
`‖c̃_i‖ ≤ K ‖v‖` and `‖Dc̃_i‖ ≤ K ‖v‖`. -/
theorem p1sa_s2C_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ (η : Section E2 sphere3)
    (v : (blocks A δ h0 hmono) 0), IsContSection ncMU η → IsRep η v → ∀ i,
      ∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
        DifferentiableAt ℝ (s2C (A.center i) η) (sphere3.place (A.center i) (A.ε i) p) ∧
        ‖s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ K * ‖v‖ ∧
        ‖fderiv ℝ (s2C (A.center i) η) (sphere3.place (A.center i) (A.ε i) p)‖ ≤ K * ‖v‖ := by
  obtain ⟨K₀, hK₀, hK⟩ := p1sa_cU_bound hA δ h0 hmono
  set Kb := ∑ k, ‖Module.finBasis ℝ E2 k‖ with hKb
  set Ke := ∑ i, (A.ε i)⁻¹ with hKe
  have hKb0 : 0 ≤ Kb := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hKe0 : 0 ≤ Ke := Finset.sum_nonneg fun i _ => (inv_pos.2 (A.ε_pos i)).le
  refine ⟨3 * Kb + 2 * (Ke * (K₀ * Kb)), by positivity, fun η v hc hr i p hp => ?_⟩
  have hε := (A.ε_pos i).ne'
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
  obtain ⟨hdiff, hder⟩ := s2C_hasFDerivAt A i η hε (fun k => (hK η v hc hr i k p hp).2.1)
  have hval : s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p) =
      ∑ k, cU A i k η p • Module.finBasis ℝ E2 k := by
    rw [s2C_eq_sum A i η hε, placeInv_place _ hε]
  have hsum : ‖∑ k, cU A i k η p • Module.finBasis ℝ E2 k‖ ≤ 3 * ‖v‖ * Kb := by
    refine (norm_sum_le _ _).trans ?_
    rw [hKb, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hK η v hc hr i k p hp).1 (norm_nonneg _)
  have hεi : (A.ε i)⁻¹ ≤ Ke := Finset.single_le_sum (f := fun i => (A.ε i)⁻¹)
    (fun j _ => (inv_pos.2 (A.ε_pos j)).le) (Finset.mem_univ i)
  have hd : ∀ d : Fin 2, ‖fderiv ℝ (s2C (A.center i) η) (sphere3.place (A.center i) (A.ε i) p)
      (EuclideanSpace.single d 1)‖ ≤ Ke * (K₀ * ‖v‖ * Kb) := by
    intro d
    rw [hder d, norm_smul, Real.norm_of_nonneg (inv_pos.2 (A.ε_pos i)).le]
    refine mul_le_mul hεi ?_ (norm_nonneg _) hKe0
    refine (norm_sum_le _ _).trans ?_
    rw [hKb, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hK η v hc hr i k p hp).2.2 d) (norm_nonneg _)
  refine ⟨hdiff, ?_, ?_⟩
  · rw [hval]
    refine hsum.trans ?_
    nlinarith [mul_nonneg (mul_nonneg hKe0 (mul_nonneg hK₀ hKb0)) hv0]
  · refine (p1sa_norm_clm_le _).trans ?_
    have h0' := hd 0
    have h1' := hd 1
    nlinarith [mul_nonneg hKb0 hv0]

end Bound

/-! ## 4. The radius -/

section Rad

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Positivity at a point of a chart**: if `(x, c̃(x)) ∈ s2Dom z`, `c̃ = s2C z ξ` is
differentiable at `x` and `p1saF z x c̃(x) Dc̃(x) a ≥ 0` for all `a`, then `ex_id(ξ)` is
differentiable at `q = ψ⁻¹ x` and `ω(d ex w, d ex (j w)) ≥ 0` there. -/
theorem p1sa_pos_at (z : S2) (η : Section E2 sphere3) (x : E2)
    (hdom : (x, s2C z η x) ∈ s2Dom z) (hdiff : DifferentiableAt ℝ (s2C z η) x)
    (hF : ∀ a, 0 ≤ p1saF z x (s2C z η x) (fderiv ℝ (s2C z η) x) a) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1SmEx η) ((extChartAt 𝓘(ℝ, E2) z).symm x) ∧
      ∀ w : E2, 0 ≤ omS2Map (p1SmEx η ((extChartAt 𝓘(ℝ, E2) z).symm x))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1SmEx η) ((extChartAt 𝓘(ℝ, E2) z).symm x) w)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1SmEx η) ((extChartAt 𝓘(ℝ, E2) z).symm x)
          (jStdMap ((extChartAt 𝓘(ℝ, E2) z).symm x) w)) := by
  set ψ := extChartAt 𝓘(ℝ, E2) z
  obtain ⟨hWd, hDW⟩ := fderiv_s2W z η hdom hdiff
  obtain ⟨hmd, hD⟩ := s2_mfderiv_of_chart z (f := p1SmEx η) hWd
    (s2W_eventually z η hdom hdiff.continuousAt)
  set q : S2 := ψ.symm x with hqdef
  refine ⟨hmd, fun w => ?_⟩
  have hq : q ∈ ψ.source := s2_symm_mem_source z x
  set f : S2 → S2 := p1SmEx η with hfdef
  have hfq : f q = s2Ex z (x, s2C z η x) := p1sr_ex_chart z x
  have hfqs : f q ∈ ψ.source := by rw [hfq]; exact hdom
  set a := tangentCoordChange 𝓘(ℝ, E2) q z q w with hadef
  have hwa : tangentCoordChange 𝓘(ℝ, E2) z q q a = w := s2_tcc_inv z q hq w
  have hD' : ∀ b, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f q (tangentCoordChange 𝓘(ℝ, E2) z q q b) =
      tangentCoordChange 𝓘(ℝ, E2) z (f q) (f q) (fderiv ℝ (s2W z η) x b) := by
    intro b
    have h1 := congrArg (fun L : E2 →L[ℝ] E2 => L b) hD
    change tangentCoordChange 𝓘(ℝ, E2) (f q) z (f q)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f q (tangentCoordChange 𝓘(ℝ, E2) z q q b)) = _ at h1
    rw [← h1]
    exact (s2_tcc_inv z (f q) hfqs _).symm
  have hJ : jStdMap q w = tangentCoordChange 𝓘(ℝ, E2) z q q (s2J jStd z x a) := by
    change jStdMap q w = tangentCoordChange 𝓘(ℝ, E2) z q q (tangentCoordChange 𝓘(ℝ, E2) q z q
      (jStdMap q (tangentCoordChange 𝓘(ℝ, E2) z q q a)))
    rw [s2_tcc_inv z q hq, hwa]
  have hΩ : ∀ b₁ b₂, omS2Map (f q) (tangentCoordChange 𝓘(ℝ, E2) z (f q) (f q) b₁)
      (tangentCoordChange 𝓘(ℝ, E2) z (f q) (f q) b₂) =
        inChart omS2Map z (s2E z (x, s2C z η x)) b₁ b₂ := by
    intro b₁ b₂
    have e : ψ.symm (s2E z (x, s2C z η x)) = f q := by rw [s2E_symm z hdom, hfq]
    simp only [inChart, ContinuousLinearMap.bilinearComp_apply]
    rw [e]
  have e1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f q w =
      tangentCoordChange 𝓘(ℝ, E2) z (f q) (f q) (fderiv ℝ (s2W z η) x a) := by
    rw [← hD' a, hwa]
  have e2 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f q (jStdMap q w) =
      tangentCoordChange 𝓘(ℝ, E2) z (f q) (f q) (fderiv ℝ (s2W z η) x (s2J jStd z x a)) := by
    rw [hJ, hD']
  rw [e1, e2, hΩ, hDW]
  exact hF a

include hA in
/-- **The radius of positivity**: there is `r > 0` such that for every continuous section `ξ`
represented by a block tuple `v` with `‖v‖ < r`, `ex_id(ξ)` is differentiable at every point and
`ω(d ex_id(ξ) w, d ex_id(ξ) (j w)) ≥ 0` for all tangent vectors `w`. -/
theorem p1sa_exists_rad : ∃ r > 0, ∀ (η : Section E2 sphere3) (v : (blocks A δ h0 hmono) 0),
    IsContSection ncMU η → IsRep η v → ‖v‖ < r → ∀ y : S2,
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1SmEx η) y ∧ ∀ w : E2,
        0 ≤ omS2Map (p1SmEx η y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1SmEx η) y w)
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1SmEx η) y (jStdMap y w)) := by
  obtain ⟨K, hK0, hK⟩ := p1sa_s2C_bound hA δ h0 hmono
  have hev : ∀ᶠ cΛ : E2 × (E2 →L[ℝ] E2) in 𝓝 0, ∀ i : Fin A.nd,
      ∀ x ∈ sphere3.place (A.center i) (A.ε i) '' closedDisc,
        (x, cΛ.1) ∈ s2Dom (A.center i) ∧ ∀ a, 0 ≤ p1saF (A.center i) x cΛ.1 cΛ.2 a :=
    Filter.eventually_all.2 fun i => p1sa_eventually (A.center i)
      (isCompact_closedDisc.image (continuous_place _ _))
  obtain ⟨ρ, hρ, hρP⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ρ / (K + 1), by positivity, fun η v hc hr hv y => ?_⟩
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, -⟩
  swap
  · exact (isEmpty_neck_of_nodes_empty rfl A).elim j
  obtain ⟨hdiff, hc0, hc1⟩ := hK η v hc hr i p hp
  have hKv : K * ‖v‖ < ρ := by
    have h1 : K * ‖v‖ ≤ (K + 1) * ‖v‖ := by nlinarith [norm_nonneg v]
    have h2 : (K + 1) * ‖v‖ < (K + 1) * (ρ / (K + 1)) :=
      mul_lt_mul_of_pos_left hv (by linarith)
    rw [mul_div_cancel₀ _ (by linarith : K + 1 ≠ 0)] at h2
    linarith
  have hdist : dist ((s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p),
      fderiv ℝ (s2C (A.center i) η) (sphere3.place (A.center i) (A.ε i) p)) :
        E2 × (E2 →L[ℝ] E2)) 0 < ρ := by
    rw [dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨lt_of_le_of_lt hc0 hKv, lt_of_le_of_lt hc1 hKv⟩
  obtain ⟨hdom, hF⟩ := hρP hdist i _ ⟨p, p1sa_core_sub hp, rfl⟩
  exact p1sa_pos_at (A.center i) η _ hdom hdiff hF

/-- **Area `≥ 0` for `M ∘ ex_id(ξ)`**, `M` smooth and holomorphic, when `ex_id(ξ)` is
differentiable and `ω(d ex v, d ex (j v)) ≥ 0` everywhere. -/
theorem p1sa_area_nonneg_comp {M : S2 → S2} (hM : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M)
    (hMh : ∀ y v, jStdMap (M y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M y v) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M y (jStdMap y v))
    {η : Section E2 sphere3} (hd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1SmEx η) y)
    (hpos : ∀ y w, 0 ≤ omS2Map (p1SmEx η y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1SmEx η) y w)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1SmEx η) y (jStdMap y w))) (x : sphere3.S) :
    0 ≤ sphere3.area omS2 (fun y => M (p1SmEx η y)) x := by
  refine p1sm_area_nonneg sphere3 omS2 _ (fun (y : S2) v => ?_) x
  have hc : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (M ∘ p1SmEx η) y =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M (p1SmEx η y)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1SmEx η) y) :=
    mfderiv_comp y ((hM _).mdifferentiableAt (by simp)) (hd y)
  change 0 ≤ omS2Map (M (p1SmEx η y)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (M ∘ p1SmEx η) y v)
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (M ∘ p1SmEx η) y (jStdMap y v))
  rw [hc]
  exact p1sa_holo_nonneg _ (fun a => (hMh _ a).symm) (hpos y v)

end Rad

end GWMemoir
