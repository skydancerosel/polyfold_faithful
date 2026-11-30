import GWMemoir.GwIsoFormCmpThm

/-!
# The readings in `ker ⊖̂_a`: support near the nodal points and the neck blocks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat anti-gluing
`⊖̂_a`, Theorem 2.50, pp. 49–52) and §3.1 (the fibre `H^{2,δ₀}(S, Λ^{0,1} ⊗ u*TQ)` of p. 66), at
the self-node of `sphereNode` along `u ≡ 0`, for `0 < |a| < 1/2`.

A reading `f ∈ gwIsoFHG_dom β a 2` (`f = ξ(∂_s)`, `0` at `±e₂`, locally `H²` off `±e₂`,
`⊖̂_a f = 0`) is carried by `|s| ≤ φ(|a|)/2 + 2` in the polar coordinate of `χ`:

* **`gwIsoCmpB_near_pt2`**, **`gwIsoCmpB_near_neg`**: `f` vanishes on a neighbourhood of `e₂`
  and of `-e₂` (from `gwIsoFHG_F_far`);
* **`gwIsoCmpB_hloc`**: so `f` is locally `H²` at every point of `S²`, the nodal points included;
* **`gwIsoCmpB_neck`**: the neck representatives `formNeckRep` of the form `gwIsoCmp_form J f`
  (`ξ(∂_s) = f`, `ξ(∂_t) = -J(0) f`) lie in `H^{2,δ}(ℝ × S¹)` for every `δ ≥ 0`, on an atlas
  with stereographic neck charts: they are `β⁺(s) e_k*(G(σ(s, t)))` with `G = f` or
  `G = -(f ∘ R)` (`gwIsoCmp_neckRep`), `1`-periodic in `t` and `0` off `0 ≤ s ≤ φ(|a|)/2 + 2`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. A reading in `ker ⊖̂_a` vanishes near the nodal points -/

section Far

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {β : ℝ → ℝ} {a : ℂ} (hβ : IsCutoff β) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

/-- `Re(-log w / 2π) = -log |w| / 2π`. -/
lemma gwIsoCmpB_re_log (w : ℂ) :
    (-(Complex.log w) / (2 * Real.pi)).re = -Real.log ‖w‖ / (2 * Real.pi) := by
  have e : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.div_ofReal_re, Complex.neg_re, Complex.log_re]

include hβ ha0 ha in
/-- **A reading in `ker ⊖̂_a` vanishes near `e₂`.** -/
theorem gwIsoCmpB_near_pt2 {f : S2 → E} (hf : f ∈ gwIsoFHG_dom β a 2) :
    ∀ᶠ y in 𝓝 (pt 2), f y = 0 := by
  set r : ℝ := Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) with hr_def
  have hr : 0 < r := Real.exp_pos _
  have hsrc : pt 2 ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff _).2 gwIsoCmp_pt2_ne
  have hc : ContinuousAt nodeU_chart (pt 2) :=
    (contMDiffAt_holChart (-1) (by norm_num) hsrc).continuousAt
  have h0 : nodeU_chart (pt 2) = 0 := (nodeSa_chi_eq_zero_iff gwIsoCmp_pt2_ne).2 rfl
  have hev : ∀ᶠ y in 𝓝 (pt 2), ‖nodeU_chart y‖ < r := by
    have := hc.eventually (Metric.ball_mem_nhds _ hr)
    filter_upwards [this] with y hy
    rwa [h0, dist_zero_right] at hy
  have hne : ∀ᶠ y in 𝓝 (pt 2), y ≠ -pt 2 := isOpen_ne.mem_nhds gwIsoCmp_pt2_ne
  filter_upwards [hev, hne] with y hy hn
  by_cases h2 : y = pt 2
  · rw [h2]; exact hf.1
  have hχ : nodeU_chart y ≠ 0 := fun e => h2 ((nodeSa_chi_eq_zero_iff hn).1 e)
  rw [← gwIsoFHG_F_log (f := f) h2 hn]
  refine gwIsoFHG_F_far hβ ha0 ha hf.2.2.2 (Or.inl ?_)
  rw [gwIsoCmpB_re_log]
  have hpos : 0 < ‖nodeU_chart y‖ := norm_pos_iff.2 hχ
  have hlog : Real.log ‖nodeU_chart y‖ < -2 * Real.pi * (glLength a / 2 + 2) := by
    have := Real.log_lt_log hpos hy
    rwa [hr_def, Real.log_exp] at this
  have hpi := Real.pi_pos
  rw [le_div_iff₀ (by positivity)]
  linarith

include hβ ha0 ha in
/-- **A reading in `ker ⊖̂_a` vanishes near `-e₂`** (through `-(f ∘ R)`, also in `ker ⊖̂_a`). -/
theorem gwIsoCmpB_near_neg {f : S2 → E} (hf : f ∈ gwIsoFHG_dom β a 2) :
    ∀ᶠ y in 𝓝 (-pt 2), f y = 0 := by
  have h := gwIsoCmpB_near_pt2 hβ ha0 ha (gwIsoFHG_act_mem hβ ha0 ha hf)
  have hR : Tendsto gwIso_R (𝓝 (-pt 2)) (𝓝 (pt 2)) := by
    have := gwIso_R.continuous.tendsto (-pt 2)
    rwa [gwIso_R_neg_pt2] at this
  filter_upwards [hR.eventually h] with y hy
  simpa [gwIsoFHG_act, gwIso_R_R] using hy

include hβ ha0 ha in
/-- **A reading in `ker ⊖̂_a` is locally `H²` at every point of `S²`.** -/
theorem gwIsoCmpB_hloc {f : S2 → E} (hf : f ∈ gwIsoFHG_dom β a 2) (y : S2) :
    SobInvHloc 2 f y := by
  by_cases h2 : y = pt 2
  · subst h2
    exact gwIsoMixL_sobInvHloc_const (q := 0) (gwIsoCmpB_near_pt2 hβ ha0 ha hf)
  by_cases hn : y = -pt 2
  · subst hn
    exact gwIsoMixL_sobInvHloc_const (q := 0) (gwIsoCmpB_near_neg hβ ha0 ha hf)
  exact hf.2.2.1 y h2 hn

include hβ ha0 ha in
/-- `f` vanishes near the nodal points: `f = 0` near `y` when `y = ±e₂`. -/
theorem gwIsoCmpB_near_nd {f : S2 → E} (hf : f ∈ gwIsoFHG_dom β a 2) {y : S2}
    (hy : gwIsoCmp_nd y) : ∀ᶠ z in 𝓝 y, f z = 0 := by
  rcases hy with rfl | rfl
  · exact gwIsoCmpB_near_pt2 hβ ha0 ha hf
  · exact gwIsoCmpB_near_neg hβ ha0 ha hf

end Far

/-! ## 2. The neck blocks -/

section Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {β : ℝ → ℝ} {a : ℂ} (hβ : IsCutoff β) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

include hβ ha0 ha in
/-- **The cut-off reading of a map in `ker ⊖̂_a` lies in `H^{2,δ}`**:
`β⁺(s) e_k*(G(σ(s, t)))`. -/
theorem gwIsoCmpB_neck_of_dom {G : S2 → E} (hG : G ∈ gwIsoFHG_dom β a 2)
    (k : Fin (Module.finrank ℝ E)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ u : H 2 hδ, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => Real.smoothTransition p.1 * crd k (gwIsoCmp_Fp G p) := by
  have hP : ∀ p, SobInvAt saGL 2 (gwIsoCmp_Fp G) p := fun p => by
    have h := gwIsoIR_sobInvAt_expPolar
      (gwIsoFHG_chi (f := G) hG.2.2.1 (expPolar_ne_zero p))
    exact h.congr (Eventually.of_forall fun q => rfl)
  have hF : ∀ p, SobInvAt saGL 2
      (fun p => Real.smoothTransition p.1 * crd k (gwIsoCmp_Fp G p)) p := fun p =>
    (gwIsoIR_sobInvAt_clm (hP p) (crdL k)).smul (h := fun p : ℝ × ℝ => Real.smoothTransition p.1)
      (Eventually.of_forall fun _ => (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffAt)
  refine gwIsoIL_good_per (a := 0) (b := glLength a / 2 + 2) (fun s t n => ?_) (fun x hx => ?_)
    hF hδ
  · simp only [gwIsoCmp_Fp_int]
  · rcases lt_or_ge x.1 0 with h | h
    · simp [Real.smoothTransition.zero_of_nonpos h.le]
    have hx1 : glLength a / 2 + 2 < x.1 := by
      by_contra hcon; exact hx ⟨h, not_lt.1 hcon⟩
    have e := gwIsoFHG_F_far hβ ha0 ha hG.2.2.2 (ζ := ⟨x.1, x.2⟩) (Or.inl hx1.le)
    rw [gwIsoCmp_F_Fp] at e
    change gwIsoCmp_Fp G (x.1, x.2) = 0 at e
    simp [e]

variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}

include hβ ha0 ha in
/-- **The neck representatives of the form of a reading in `ker ⊖̂_a` lie in `H^{2,δ}`.** -/
theorem gwIsoCmpB_neck (J : AlmostComplexStructure E E) (hS : gwIso2_IsStd A) {f : S2 → E}
    (hf : f ∈ gwIsoFHG_dom β a 2) (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    ∃ u : H 2 hδ, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] formNeckRep A j k (gwIsoCmp_form J f) := by
  have hr : gwIsoCmp_read (gwIsoCmp_form J f) = f := gwIsoCmp_read_form J ⟨hf.1, hf.2.1⟩
  have hG : gwIsoCmp_Gn (A.node j) f ∈ gwIsoFHG_dom β a 2 := by
    rcases gwIsoIR_node j with h | h <;> rw [h]
    · rw [gwIsoCmp_Gn_pt2]; exact hf
    · rw [gwIsoCmp_Gn_neg2]; exact gwIsoFHG_act_mem hβ ha0 ha hf
  obtain ⟨u, hu⟩ := gwIsoCmpB_neck_of_dom hβ ha0 ha hG k hδ
  refine ⟨u, hu.trans (Eventually.of_forall fun p => ?_)⟩
  rw [gwIsoCmp_neckRep hS j k, hr]

end Neck

end GWMemoir
