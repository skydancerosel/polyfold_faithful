import GWMemoir.G1ZA1
import GWMemoir.GwIsoQOutSc

/-!
# Readings with compact support on the cylinder, and sc-operators into the fibre of the forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7) and §3.1
(p. 66), at the self-node of `sphereNode` along `u ≡ 0` into `Q = E`.

* `g1za_cdom R r`: the maps `f : S² → E`, `0` at `±e₂`, locally `H^r` off `±e₂`, whose reading
  `F_f(ζ) = f(χ⁻¹(e^{-2πζ}))` is `0` for `|Re ζ| ≥ R`.  The readings of the forms in `ker ⊖̂_a` are
  of this kind (`g1za_dom_le`).
* `g1za_disc`, `g1za_neck`, **`g1za_exists_rep`**: the form with the reading `f ∈ g1za_cdom R (2+m)`
  is represented by a tuple of level `m`: its blocks lie in `H^{2+m,δ_m}`.  This is
  `gwIsoCmpB_exists_rep` with `2 + m` in place of `2`.
* `g1za_spl G`: the map with the reading `G`, for `G : ℂ → E` which is `i`-periodic;
  `g1za_spl_mem`: it lies in `g1za_cdom R r` when `G` is locally `H^r` and `0` for `|Re ζ| ≥ R`.
* **`g1za_exists_op`**: a linear map `y ↦ L y` from an sc-Banach space into `g1za_cdom R 2`,
  which maps level `m` into `g1za_cdom R (2 + m)` and for which every `y ↦ (L y)(x)` is
  continuous, is the reading of an sc-operator into the fibre `fibreSc` (closed graph on every
  level; no estimate enters).
* **`g1za_exists_opZ`**: the same for operators into the scale `H^{2+m,δ'_m}(ℝ × S¹)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength δ_nonneg Zs val_toBaseOff)

/-! ## 1. Readings with compact support on the cylinder -/

section Cdom

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The maps `S² → E`, `0` at `±e₂`, locally `H^r` off `±e₂`, with reading `0` for
`|Re ζ| ≥ R`.** -/
def g1za_cdom (R : ℝ) (r : ℕ) : Submodule ℝ (S2 → E) where
  carrier := {f | f (pt 2) = 0 ∧ f (-pt 2) = 0 ∧
    (∀ y, y ≠ pt 2 → y ≠ -pt 2 → SobInvHloc r f y) ∧
    ∀ ζ : ℂ, R ≤ |ζ.re| → gwIsoFHG_F f ζ = 0}
  zero_mem' := ⟨rfl, rfl, fun _ _ _ => sobInvAt_const sobInv_LE2 (0 : E) _, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨h1, h2, h3, h4⟩ ⟨h1', h2', h3', h4'⟩
    refine ⟨by simp [h1, h1'], by simp [h2, h2'], fun y hy hn => (h3 y hy hn).add (h3' y hy hn),
      fun ζ hζ => ?_⟩
    have e1 := h4 ζ hζ
    have e2 := h4' ζ hζ
    simp only [gwIsoFHG_F, Pi.add_apply] at e1 e2 ⊢
    rw [e1, e2, add_zero]
  smul_mem' := by
    rintro c f ⟨h1, h2, h3, h4⟩
    refine ⟨by simp [h1], by simp [h2], fun y hy hn => (h3 y hy hn).smul (h := fun _ => c)
      (Eventually.of_forall fun _ => contDiffAt_const), fun ζ hζ => ?_⟩
    have e1 := h4 ζ hζ
    simp only [gwIsoFHG_F, Pi.smul_apply] at e1 ⊢
    rw [e1, smul_zero]

variable {R : ℝ} {r : ℕ}

/-- Locally `H^{r'}` gives locally `H^r` for `r ≤ r'`. -/
lemma g1za_hloc_mono {r r' : ℕ} (h : r ≤ r') {f : S2 → E} {y : S2} (hf : SobInvHloc r' f y) :
    SobInvHloc r f y :=
  ⟨hf.1, hf.2.mono fun _ hε ℓ => (hε ℓ).imp' (inclH le_rfl le_rfl h le_rfl) fun _ hu => hu⟩

/-- The readings of the forms in `ker ⊖̂_a` have compact support on the cylinder. -/
lemma g1za_dom_le {β : ℝ → ℝ} {a : ℂ} (hβ : IsCutoff β) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (r : ℕ) : gwIsoFHG_dom (E := E) β a r ≤ g1za_cdom (glLength a / 2 + 2) r := by
  rintro f ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, fun ζ hζ => gwIsoFHG_F_far hβ ha0 ha h4 ?_⟩
  rcases le_abs.1 hζ with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

lemma g1za_near_pt2 {f : S2 → E} (hf : f ∈ g1za_cdom R r) : ∀ᶠ y in 𝓝 (pt 2), f y = 0 := by
  set ρ : ℝ := Real.exp (-2 * Real.pi * R) with hr_def
  have hr : 0 < ρ := Real.exp_pos _
  have hsrc : pt 2 ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff _).2 gwIsoCmp_pt2_ne
  have hc : ContinuousAt nodeU_chart (pt 2) :=
    (contMDiffAt_holChart (-1) (by norm_num) hsrc).continuousAt
  have h0 : nodeU_chart (pt 2) = 0 := (nodeSa_chi_eq_zero_iff gwIsoCmp_pt2_ne).2 rfl
  have hev : ∀ᶠ y in 𝓝 (pt 2), ‖nodeU_chart y‖ < ρ := by
    have := hc.eventually (Metric.ball_mem_nhds _ hr)
    filter_upwards [this] with y hy
    rwa [h0, dist_zero_right] at hy
  have hne : ∀ᶠ y in 𝓝 (pt 2), y ≠ -pt 2 := isOpen_ne.mem_nhds gwIsoCmp_pt2_ne
  filter_upwards [hev, hne] with y hy hn
  by_cases h2 : y = pt 2
  · rw [h2]; exact hf.1
  have hχ : nodeU_chart y ≠ 0 := fun e => h2 ((nodeSa_chi_eq_zero_iff hn).1 e)
  rw [← gwIsoFHG_F_log (f := f) h2 hn]
  refine hf.2.2.2 _ (le_abs.2 (Or.inl ?_))
  rw [gwIsoCmpB_re_log]
  have hpos : 0 < ‖nodeU_chart y‖ := norm_pos_iff.2 hχ
  have hlog : Real.log ‖nodeU_chart y‖ < -2 * Real.pi * R := by
    have := Real.log_lt_log hpos hy
    rwa [hr_def, Real.log_exp] at this
  have hpi := Real.pi_pos
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- `f ↦ -(f ∘ R)` keeps `g1za_cdom`. -/
lemma g1za_act_mem {f : S2 → E} (hf : f ∈ g1za_cdom R r) : gwIsoFHG_act f ∈ g1za_cdom R r := by
  refine ⟨?_, ?_, fun y h2 hn => ?_, fun ζ hζ => ?_⟩
  · simp only [gwIsoFHG_act, gwIso_R_pt2, hf.2.1, neg_zero]
  · simp only [gwIsoFHG_act, gwIso_R_neg_pt2, hf.1, neg_zero]
  · have h := gwIsoFHG_hloc_R hn (hf.2.2.1 _ (gwIsoFHG_R_ne_pt2 hn) (gwIsoFHG_R_ne_neg h2))
    exact gwIsoFHS_hloc_clm h (-ContinuousLinearMap.id ℝ E)
  · rw [gwIsoFHG_F_act, hf.2.2.2 (-ζ) (by rwa [Complex.neg_re, abs_neg]), neg_zero]

lemma g1za_near_neg {f : S2 → E} (hf : f ∈ g1za_cdom R r) : ∀ᶠ y in 𝓝 (-pt 2), f y = 0 := by
  have h := g1za_near_pt2 (g1za_act_mem hf)
  have hR : Tendsto gwIso_R (𝓝 (-pt 2)) (𝓝 (pt 2)) := by
    have := gwIso_R.continuous.tendsto (-pt 2)
    rwa [gwIso_R_neg_pt2] at this
  filter_upwards [hR.eventually h] with y hy
  simpa [gwIsoFHG_act, gwIso_R_R] using hy

lemma g1za_near_nd {f : S2 → E} (hf : f ∈ g1za_cdom R r) {y : S2} (hy : gwIsoCmp_nd y) :
    ∀ᶠ z in 𝓝 y, f z = 0 := by
  rcases hy with rfl | rfl
  · exact g1za_near_pt2 hf
  · exact g1za_near_neg hf

/-- A map in `g1za_cdom R r` is locally `H^r` at every point of `S²`. -/
lemma g1za_cdom_hloc {f : S2 → E} (hf : f ∈ g1za_cdom R r) (y : S2) : SobInvHloc r f y := by
  by_cases h2 : y = pt 2
  · subst h2; exact gwIsoMixL_sobInvHloc_const (q := 0) (g1za_near_pt2 hf)
  by_cases hn : y = -pt 2
  · subst hn; exact gwIsoMixL_sobInvHloc_const (q := 0) (g1za_near_neg hf)
  exact hf.2.2.1 y h2 hn

end Cdom

/-! ## 2. The blocks of the form with a given reading -/

section Blk

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} {R : ℝ} {r : ℕ}

/-- **The disc representatives of the form of a reading in `g1za_cdom R r` lie in `H^{r,δ}`.** -/
theorem g1za_disc {f : S2 → E} (hf : f ∈ g1za_cdom R r) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ u : H r hδ, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] formDiscRep A i d k (gwIsoCmp_form J f) := by
  have hη : ∀ y, SobInvHloc r f y := g1za_cdom_hloc hf
  set c : S2 := A.center i
  set ε := A.ε i
  set e := extChartAt 𝓘(ℝ, E2) c
  set z := e c
  have hε : ε ≠ 0 := (A.ε_pos i).ne'
  have hφ : ∀ x ∈ (chartAt E2 c).source,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c) x := fun x hx =>
    (contMDiffOn_chart (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_source.mem_nhds hx)
  have hφs : ∀ w ∈ (chartAt E2 c).target,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c).symm w := fun w hw =>
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_target.mem_nhds hw)
  have hG : ∀ p, SobInvAt saGL r (fun p => f (sphereNode.discPt c ε p)) p := by
    intro p
    set v := sobInv_pl sobInv_LE2 z ε p
    have hv : v ∈ e.target := gwIsoCmpB_mem_target c v
    have hy : e.symm v ∈ (chartAt E2 c).source := by
      rw [← extChartAt_source (I := 𝓘(ℝ, E2))]; exact e.map_target hv
    have h1 := (sobInvHloc_iff_chart sobInv_LE2 (chartAt E2 c) hφ hφs hy f).1 (hη _)
    rw [gwIsoU_chart_coe, gwIsoU_chart_symm_coe, e.right_inv hv] at h1
    exact h1.comp (ψ := sobInv_pl sobInv_LE2 z ε) (φ := sobInv_plInv sobInv_LE2 z ε) rfl
      (Eventually.of_forall fun q => ⟨(sobInv_contDiff_pl sobInv_LE2 z ε).contDiffAt,
        sobInv_plInv_pl sobInv_LE2 z hε q,
        (sobInv_contDiff_plInv sobInv_LE2 z ε).differentiable (by simp) _⟩)
  set C := gwIsoCmpB_coef c ε d
  set Φ : ℝ × ℝ → ℝ := fun p => discCut p * crd k
    ((C p).re • f (sphereNode.discPt c ε p) - (C p).im • J.J 0 (f (sphereNode.discPt c ε p)))
    with hΦ_def
  have hcont := gwIsoCmpB_continuous_discPt c ε
  have hΦ : ∀ p, SobInvAt saGL r Φ p := by
    intro p
    by_cases hp : gwIsoCmp_nd (sphereNode.discPt c ε p)
    · have h0 : ∀ᶠ q in 𝓝 p, f (sphereNode.discPt c ε q) = 0 :=
        hcont.continuousAt.eventually (g1za_near_nd hf hp)
      refine (sobInvAt_const saGL (0 : ℝ) p).congr ?_
      filter_upwards [h0] with q hq
      simp [hΦ_def, hq]
    · have hU : ∀ᶠ q in 𝓝 p, ¬ gwIsoCmp_nd (sphereNode.discPt c ε q) := by
        have ho : IsOpen {y : S2 | ¬ gwIsoCmp_nd y} := by
          have : {y : S2 | ¬ gwIsoCmp_nd y} = {y | y ≠ pt 2} ∩ {y | y ≠ -pt 2} := by
            ext y; simp [gwIsoCmp_not_nd]
          rw [this]; exact isOpen_ne.inter isOpen_ne
        exact hcont.continuousAt.eventually (ho.mem_nhds hp)
      have hev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ C q :=
        hU.mono fun q hq => gwIsoCmpB_contDiffAt_coef c ε d hq
      have h1 := (hG p).smul (h := fun q => (C q).re)
        (hev.mono fun q hq => Complex.reCLM.contDiff.contDiffAt.comp q hq)
      have h2 := (gwIsoIR_sobInvAt_clm (hG p) (J.J 0)).smul (h := fun q => -(C q).im)
        (hev.mono fun q hq => (Complex.imCLM.contDiff.contDiffAt.comp q hq).neg)
      have h3 := (gwIsoIR_sobInvAt_clm (h1.add h2) (crdL k)).smul (h := discCut)
        (Eventually.of_forall fun _ => contDiff_discCut.contDiffAt)
      refine h3.congr (Eventually.of_forall fun q => ?_)
      simp only [hΦ_def, Pi.add_apply, crdL_apply, smul_eq_mul, sub_eq_add_neg, neg_smul]
  obtain ⟨u, hu⟩ := gwIsoIL_good (k := r) isCompact_closedDisc closedDisc_sub
    (fun x hx => by simp [hΦ_def, discCut_eq_zero hx]) (fun z _ => hΦ z) hδ
  refine ⟨u, hu.trans (Eventually.of_forall fun p => ?_)⟩
  exact (gwIsoCmpB_formDiscRep J hf.1 hf.2.1 i d k p).symm

/-- The cut-off reading of a map in `g1za_cdom R r` lies in `H^{r,δ}`. -/
theorem g1za_neck_of_dom {G : S2 → E} (hG : G ∈ g1za_cdom R r)
    (k : Fin (Module.finrank ℝ E)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ u : H r hδ, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => Real.smoothTransition p.1 * crd k (gwIsoCmp_Fp G p) := by
  have hP : ∀ p, SobInvAt saGL r (gwIsoCmp_Fp G) p := fun p => by
    have h := gwIsoIR_sobInvAt_expPolar
      (gwIsoFHG_chi (f := G) hG.2.2.1 (expPolar_ne_zero p))
    exact h.congr (Eventually.of_forall fun q => rfl)
  have hF : ∀ p, SobInvAt saGL r
      (fun p => Real.smoothTransition p.1 * crd k (gwIsoCmp_Fp G p)) p := fun p =>
    (gwIsoIR_sobInvAt_clm (hP p) (crdL k)).smul (h := fun p : ℝ × ℝ => Real.smoothTransition p.1)
      (Eventually.of_forall fun _ => (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffAt)
  refine gwIsoIL_good_per (a := 0) (b := R) (fun s t n => ?_) (fun x hx => ?_) hF hδ
  · simp only [gwIsoCmp_Fp_int]
  · rcases lt_or_ge x.1 0 with h | h
    · simp [Real.smoothTransition.zero_of_nonpos h.le]
    have hx1 : R < x.1 := by
      by_contra hcon; exact hx ⟨h, not_lt.1 hcon⟩
    have e := hG.2.2.2 ⟨x.1, x.2⟩ (hx1.le.trans (le_abs_self x.1))
    rw [gwIsoCmp_F_Fp] at e
    change gwIsoCmp_Fp G (x.1, x.2) = 0 at e
    simp [e]

/-- **The neck representatives of the form of a reading in `g1za_cdom R r` lie in `H^{r,δ}`.** -/
theorem g1za_neck (hS : gwIso2_IsStd A) {f : S2 → E} (hf : f ∈ g1za_cdom R r) (j : Fin A.nn)
    (k : Fin (Module.finrank ℝ E)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ u : H r hδ, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] formNeckRep A j k (gwIsoCmp_form J f) := by
  have hr : gwIsoCmp_read (gwIsoCmp_form J f) = f := gwIsoCmp_read_form J ⟨hf.1, hf.2.1⟩
  have hG : gwIsoCmp_Gn (A.node j) f ∈ g1za_cdom R r := by
    rcases gwIsoIR_node j with h | h <;> rw [h]
    · rw [gwIsoCmp_Gn_pt2]; exact hf
    · rw [gwIsoCmp_Gn_neg2]; exact g1za_act_mem hf
  obtain ⟨u, hu⟩ := g1za_neck_of_dom hG k hδ
  refine ⟨u, hu.trans (Eventually.of_forall fun p => ?_)⟩
  rw [gwIsoCmp_neckRep hS j k, hr]

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The form of a reading in `g1za_cdom R (2 + m)` is represented by a tuple of level `m`.** -/
theorem g1za_exists_rep (hS : gwIso2_IsStd A) {m : ℕ} {f : S2 → E}
    (hf : f ∈ g1za_cdom R (2 + m)) :
    ∃ v : (fibreBlocks A δ h0 hmono) m,
      IsFormRep (gwIsoCmp_form J f) ((fibreBlocks A δ h0 hmono).toBase m v) := by
  choose ud hud using fun o : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E) =>
    g1za_disc J hf o.1 o.2.1 o.2.2 (δ_nonneg δ h0 hmono m)
  choose un hun using fun o : Fin A.nn × Fin (Module.finrank ℝ E) =>
    g1za_neck J hS hf o.1 o.2 (δ_nonneg δ h0 hmono m)
  refine ⟨(ud, un), fun i d k => ?_, fun j k => ?_⟩
  · exact (g1za_ae_of_eq (val_fibre_toBase m _ (i, d, k))).trans (hud (i, d, k))
  · exact (g1za_ae_of_eq (val_fibreNeck_toBase δ h0 hmono m _ (j, k))).trans (hun (j, k))

variable (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)

include hS hF in
/-- **Every map in `g1za_cdom R 2` is the reading of a vector of the fibre**, of level `m` when it
lies in `g1za_cdom R (2 + m)`. -/
theorem g1za_exists_vec {m : ℕ} {f : S2 → E} (hf : f ∈ g1za_cdom R (2 + m)) :
    ∃ v : (fibreBlocks A δ h0 hmono) m,
      (fibreBlocks A δ h0 hmono).toBase m v ∈ fibreSpace J A δ h0 hmono ∧
        g1za_rd J F ((fibreBlocks A δ h0 hmono).toBase m v) = f := by
  obtain ⟨v, hv⟩ := g1za_exists_rep J hS hf (δ := δ) (h0 := h0) (hmono := hmono)
  have hr : gwIsoCmp_read (gwIsoCmp_form J f) = f := gwIsoCmp_read_form J ⟨hf.1, hf.2.1⟩
  have hreg : gwIsoCmp_form J f ∈ gwIsoCmp_reg J A δ h0 hmono := by
    refine ⟨gwIsoCmp_form_mem J f, fun y _ => ?_, fun y h2 hn => ?_, _, hv⟩
    · rw [hr]; exact (g1za_cdom_hloc hf y).continuousAt
    · rw [hr]; exact g1za_hloc_mono (Nat.le_add_right 2 m) (hf.2.2.1 y h2 hn)
  exact ⟨v, gwIsoCmp_mem_fibreSpace hreg hv, (g1za_rd_eq F hS hF hreg hv).trans hr⟩

end Blk

/-! ## 3. Sc-operators into the fibre -/

section Op

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)

/-- The fibre `X` of the forms, as an sc-Banach space. -/
abbrev G1zaX (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hS : gwIso2_IsStd A)
    (hF : gwIsoKI_Far A) : ScBanach :=
  fibreSc J A δ h0 hmono (gwIsoFD_formsDense J hF hS δ h0 hmono)

/-- **The reading of a vector of `X`.** -/
def g1za_f (x : (G1zaX J δ h0 hmono hS hF) 0) : S2 → E := g1za_rd J F x.1

lemma g1za_mem_space (x : (G1zaX J δ h0 hmono hS hF) 0) : x.1 ∈ fibreSpace J A δ h0 hmono := x.2

/-- The reading as a linear map. -/
def g1za_fL : (G1zaX J δ h0 hmono hS hF) 0 →ₗ[ℝ] (S2 → E) where
  toFun := g1za_f J F hS hF
  map_add' x y := g1za_rd_add F hS hF (g1za_mem_space J hS hF x) (g1za_mem_space J hS hF y)
  map_smul' c x := g1za_rd_smul F hS hF c (g1za_mem_space J hS hF x)

lemma g1za_fL_apply (x : (G1zaX J δ h0 hmono hS hF) 0) :
    g1za_fL J F hS hF x = g1za_f J F hS hF x := rfl

lemma g1za_f_inj {x y : (G1zaX J δ h0 hmono hS hF) 0}
    (h : g1za_f J F hS hF x = g1za_f J F hS hF y) : x = y :=
  Subtype.ext (g1za_rd_inj F hS hF (g1za_mem_space J hS hF x) (g1za_mem_space J hS hF y) h)

/-- The value of the reading at a point is a bounded linear map on level `0`. -/
def g1za_ev (y : S2) : (G1zaX J δ h0 hmono hS hF) 0 →L[ℝ] E :=
  ⟨(LinearMap.proj y).comp (g1za_fL J F hS hF),
    (g1za_rd_continuous J F y).comp continuous_subtype_val⟩

lemma g1za_ev_apply (y : S2) (x : (G1zaX J δ h0 hmono hS hF) 0) :
    g1za_ev J F hS hF y x = g1za_f J F hS hF x y := rfl

lemma g1za_toBase_val (m : ℕ) (x : (G1zaX J δ h0 hmono hS hF) m) :
    ((G1zaX J δ h0 hmono hS hF).toBase m x).1 = (fibreBlocks A δ h0 hmono).toBase m x.1 :=
  ScBanach.ofSubspaceScale_coe_toBase _ (isClosed_fibreSpace J A δ h0 hmono) m x

/-- On level `m` the reading is locally `H^{2+m}` off `±e₂`. -/
theorem g1za_f_hloc (m : ℕ) (x : (G1zaX J δ h0 hmono hS hF) m) {y : S2} (h2 : y ≠ pt 2)
    (hn : y ≠ -pt 2) :
    SobInvHloc (2 + m) (g1za_f J F hS hF ((G1zaX J δ h0 hmono hS hF).toBase m x)) y := by
  rw [g1za_f, g1za_toBase_val]
  exact g1za_rd_hloc F hS hF m x.1 h2 hn

/-- A map in `g1za_cdom R (2 + m)` is the reading of a vector of level `m`. -/
theorem g1za_f_exists {R : ℝ} {m : ℕ} {f : S2 → E} (hf : f ∈ g1za_cdom R (2 + m)) :
    ∃ x : (G1zaX J δ h0 hmono hS hF) m,
      g1za_f J F hS hF ((G1zaX J δ h0 hmono hS hF).toBase m x) = f := by
  obtain ⟨v, hv, hr⟩ := g1za_exists_vec J F hS hF hf (δ := δ) (h0 := h0) (hmono := hmono)
  let x : (G1zaX J δ h0 hmono hS hF) m := ⟨v, (ScBanach.mem_levelSub _).2 hv⟩
  exact ⟨x, (congrArg (g1za_rd J F) (g1za_toBase_val J hS hF m x)).trans hr⟩

variable {Y : ScBanach}

/-- **Sc-operators into the fibre from their readings**: a linear map `L` from `Y₀` to maps
`S² → E` with values in `g1za_cdom R (2 + m)` on level `m`, for which the values at the points of
`S²` are continuous on `Y₀`, is the reading of an sc-operator `Y → X`. -/
theorem g1za_exists_op {R : ℝ} (L : Y 0 →ₗ[ℝ] (S2 → E))
    (hL : ∀ m (y : Y m), L (Y.toBase m y) ∈ g1za_cdom R (2 + m))
    (hc : ∀ x, Continuous fun y => L y x) :
    ∃ T : ScOperator Y (G1zaX J δ h0 hmono hS hF), ∀ y, g1za_f J F hS hF (T 0 y) = L y := by
  have h00 : ∀ y : Y 0, ∃ x : (G1zaX J δ h0 hmono hS hF) 0, g1za_f J F hS hF x = L y := fun y => by
    obtain ⟨x, hx⟩ := g1za_f_exists J F hS hF (hL 0 y) (δ := δ) (h0 := h0) (hmono := hmono)
    exact ⟨x, hx⟩
  choose t ht using h00
  let T₀ : Y 0 →ₗ[ℝ] (G1zaX J δ h0 hmono hS hF) 0 :=
    { toFun := t
      map_add' := fun y y' => g1za_f_inj J F hS hF (by
        rw [ht, map_add, ← ht, ← ht]
        exact ((g1za_fL J F hS hF).map_add _ _).symm)
      map_smul' := fun c y => g1za_f_inj J F hS hF (by
        rw [ht, map_smul, ← ht]
        exact ((g1za_fL J F hS hF).map_smul _ _).symm) }
  have hcont : Continuous T₀ := gwIsoQ_continuous_of_sep (g1za_ev J F hS hF)
    (fun x x' h => g1za_f_inj J F hS hF (funext h)) T₀ fun x => by
      have e : (fun y => g1za_ev J F hS hF x (T₀ y)) = fun y => L y x :=
        funext fun y => congrFun (ht y) x
      rw [e]; exact hc x
  let T₁ : Y 0 →L[ℝ] (G1zaX J δ h0 hmono hS hF) 0 := ⟨T₀, hcont⟩
  have hlvl : ∀ m (y : Y m), ∃ x : (G1zaX J δ h0 hmono hS hF) m,
      (G1zaX J δ h0 hmono hS hF).toBase m x = T₁ (Y.toBase m y) := fun m y => by
    obtain ⟨x, hx⟩ := g1za_f_exists J F hS hF (hL m y) (δ := δ) (h0 := h0) (hmono := hmono)
    exact ⟨x, g1za_f_inj J F hS hF (hx.trans (ht _).symm)⟩
  refine ⟨(gwIsoQOS_isScOperator_of_lvl T₁ hlvl).toScOperator, fun y => ?_⟩
  rw [IsScOperator.toScOperator_zero]
  exact ht y

/-- **Sc-operators into `H^{2+m,δ'_m}(ℝ × S¹)` from their values almost everywhere.** -/
theorem g1za_exists_opZ (δs : ℕ → ℝ) (h0' : 0 ≤ δs 0) (hmono' : StrictMono δs)
    (L : Y 0 → ℝ × ℝ → ℝ) (hadd : ∀ y y' x, L (y + y') x = L y x + L y' x)
    (hsmul : ∀ (c : ℝ) y x, L (c • y) x = c * L y x)
    (hL : ∀ m (y : Y m), ∃ u : H (2 + m) (δ_nonneg δs h0' hmono' m),
      (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] L (Y.toBase m y))
    (hc : ∀ x, Continuous fun y => L y x) :
    ∃ T : ScOperator Y (Zs δs h0' hmono' 2), ∀ y,
      (valCLM 2 (δ_nonneg δs h0' hmono' 0) (T 0 y) : ℝ × ℝ → ℝ) =ᵐ[cyl] L y := by
  have h00 : ∀ y : Y 0, ∃ u : H 2 (δ_nonneg δs h0' hmono' 0),
      (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] L y := fun y => hL 0 y
  choose t ht using h00
  have huniq : ∀ {u u' : H 2 (δ_nonneg δs h0' hmono' 0)},
      (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] H.val u' → u = u' := fun h =>
    valCLM_injective (Lp.ext h)
  let T₀ : Y 0 →ₗ[ℝ] H 2 (δ_nonneg δs h0' hmono' 0) :=
    { toFun := t
      map_add' := fun y y' => huniq (by
        refine (ht _).trans ?_
        filter_upwards [val_add_ae (t y) (t y'), ht y, ht y'] with x h1 h2 h3
        rw [h1, h2, h3, hadd])
      map_smul' := fun c y => huniq (by
        refine (ht _).trans ?_
        filter_upwards [val_smul_ae c (t y), ht y] with x h1 h2
        rw [RingHom.id_apply, h1, h2, hsmul, smul_eq_mul]) }
  let T₁ : Y 0 →L[ℝ] (Zs δs h0' hmono' 2) 0 := gwIsoQ_clmOfAe T₀ L ht hc
  have hlvl : ∀ m (y : Y m), ∃ x : (Zs δs h0' hmono' 2) m,
      (Zs δs h0' hmono' 2).toBase m x = T₁ (Y.toBase m y) := fun m y => by
    obtain ⟨u, hu⟩ := hL m y
    refine ⟨u, huniq ?_⟩
    exact (g1za_ae_of_eq (val_toBaseOff 2 δs h0' hmono' m u)).trans (hu.trans (ht _).symm)
  refine ⟨(gwIsoQOS_isScOperator_of_lvl T₁ hlvl).toScOperator, fun y => ?_⟩
  rw [IsScOperator.toScOperator_zero]
  exact ht y

end Op

/-! ## 4. The map with a given reading -/

section Spl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
/-- **The map `S² → E` with the reading `G`**: `0` at `±e₂` and `G(-log χ(y)/2π)` otherwise. -/
def g1za_spl (G : ℂ → E) (y : S2) : E :=
  if y = pt 2 ∨ y = -pt 2 then 0 else G (-(Complex.log (nodeU_chart y)) / (2 * Real.pi))

variable {G : ℂ → E} (hper : ∀ (ζ : ℂ) (n : ℤ), G (ζ + n * Complex.I) = G ζ)

include hper in
/-- The reading of `g1za_spl G` is `G`. -/
lemma g1za_F_spl (ζ : ℂ) : gwIsoFHG_F (g1za_spl G) ζ = G ζ := by
  have hu := Complex.exp_ne_zero (-2 * Real.pi * ζ)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  unfold gwIsoFHG_F g1za_spl
  rw [if_neg (not_or.2 ⟨sobInv_chi_symm_ne_pt2 hu, nodeSa_chi_symm_ne _⟩), nodeSa_chi_chi_symm]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (Complex.exp_log (Complex.exp_ne_zero (-2 * Real.pi * ζ)))
  have e : -(Complex.log (Complex.exp (-2 * Real.pi * ζ))) / (2 * Real.pi) =
      ζ + ((-n : ℤ) : ℂ) * Complex.I := by
    rw [hn]; push_cast; field_simp; ring
  rw [e, hper]

/-- A map which is `0` at `±e₂` is determined by its reading. -/
lemma g1za_eq_of_F {f g : S2 → E} (hf : f (pt 2) = g (pt 2)) (hf' : f (-pt 2) = g (-pt 2))
    (h : ∀ ζ, gwIsoFHG_F f ζ = gwIsoFHG_F g ζ) : f = g := by
  funext y
  by_cases h2 : y = pt 2
  · rw [h2, hf]
  by_cases hn : y = -pt 2
  · rw [hn, hf']
  rw [← gwIsoFHG_F_log (f := f) h2 hn, ← gwIsoFHG_F_log (f := g) h2 hn, h]

include hper in
/-- `g1za_spl G` is locally `H^r` off `±e₂` when `G` is locally `H^r`. -/
theorem g1za_spl_hloc {r : ℕ} (hG : ∀ ζ, SobInvAt sobInv_Lℂ r G ζ) {y : S2} (h2 : y ≠ pt 2)
    (hn : y ≠ -pt 2) : SobInvHloc r (g1za_spl G) y := by
  rw [sobInvHloc_iff_hol (-1) (by norm_num) ((nodeSa_mem_chi_source_iff y).2 hn)]
  set u₀ := nodeU_chart y
  have hu0 : u₀ ≠ 0 := fun e => h2 ((nodeSa_chi_eq_zero_iff hn).1 e)
  set ζ₀ : ℂ := -(Complex.log u₀) / (2 * Real.pi)
  set p₀ : ℝ × ℝ := (ζ₀.re, ζ₀.im)
  have hLp : ∀ p : ℝ × ℝ, sobInv_Lℂ p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := fun p => by
    rw [sobInv_Lℂ, Complex.equivRealProdCLM_symm_apply]
  have hexp : expPolar p₀ = u₀ := by
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [expPolar, show ((p₀.1 : ℂ) + (p₀.2 : ℂ) * Complex.I) = ζ₀ from Complex.re_add_im ζ₀]
    rw [show -2 * (Real.pi : ℂ) * ζ₀ = Complex.log u₀ by simp only [ζ₀]; field_simp,
      Complex.exp_log hu0]
  have hc : SobInvAt saGL r ((g1za_spl G ∘ nodeU_chart.symm) ∘ expPolar) p₀ := by
    have := (hG (sobInv_Lℂ p₀)).comp (L₁ := saGL)
      (ψ := fun p => sobInv_Lℂ p) (φ := fun ζ => sobInv_Lℂ.symm ζ) (w := p₀) rfl
      (Eventually.of_forall fun p => ⟨sobInv_Lℂ.contDiff.contDiffAt, by simp,
        (sobInv_Lℂ.symm : ℂ →L[ℝ] ℝ × ℝ).differentiableAt⟩)
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [comp_apply, hLp]
    exact (g1za_F_spl hper _).symm
  have := saG_sobInvAt_expPolar hc
  rw [hexp] at this
  exact this

include hper in
/-- **`g1za_spl G ∈ g1za_cdom R r`** for `G` locally `H^r` and `0` for `|Re ζ| ≥ R`. -/
theorem g1za_spl_mem {r : ℕ} {R : ℝ} (hG : ∀ ζ, SobInvAt sobInv_Lℂ r G ζ)
    (hR : ∀ ζ : ℂ, R ≤ |ζ.re| → G ζ = 0) : g1za_spl G ∈ g1za_cdom R r :=
  ⟨if_pos (Or.inl rfl), if_pos (Or.inr rfl), fun _ h2 hn => g1za_spl_hloc hper hG h2 hn,
    fun ζ hζ => (g1za_F_spl hper ζ).trans (hR ζ hζ)⟩

end Spl

end GWMemoir
