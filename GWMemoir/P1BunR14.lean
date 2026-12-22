import GWMemoir.P1BunR13

/-!
# The radii for the fibre maps near one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §4 (pp. 101–121) and Theorem 1.12.

* `p1brc14_gl_close`, `p1brc14_gl_close₀`: for a neck of length `R(a) ≥ 8` the map glued from a pair within `1/40` of
  `(id, e₂)` is within `3/4` of the identity;
* `p1brc14_exists_atlas`: an atlas of `S²` with small discs: a point within `1` of a disc lies in the
  chart at its centre;
* **`p1brc14_radC`**: for such an atlas the condition `P1brcRadC` holds for all gluing parameters
  `a₁` of a corner chart, for sections small in `C⁰`;
* `p1brc14_C0`: sections of small norm are small in `C⁰`;
* `p1brc14_PB`: the pair at the second node of a corner chart is within `3/4` of the identity on the
  first sphere, and near `e₂` close to the node;
* **`p1brc14_rad`**: the base data `P1bwtRad` for pairs as in `p1brc14_gl_close`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Long necks -/

/-- `2 e^{-πR} < 1/40` for `R ≥ 8`. -/
lemma p1brc14_exp {R : ℝ} (hR : 8 ≤ R) : 2 * Real.exp (-Real.pi * R) < 1 / 40 := by
  have hpi := Real.pi_gt_three
  have h1 := Real.add_one_le_exp (12 : ℝ)
  have h2 : Real.exp (24 : ℝ) = Real.exp 12 * Real.exp 12 := by
    rw [← Real.exp_add]; norm_num
  have h3 : Real.exp (24 : ℝ) ≤ Real.exp (Real.pi * R) := Real.exp_le_exp.2 (by nlinarith)
  have h4 : (80 : ℝ) < Real.exp (Real.pi * R) := by nlinarith
  have he := Real.exp_pos (Real.pi * R)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ he]
  linarith

/-- Points within `1/20` of `e₂` in the chart at `e₂`. -/
lemma p1brc14_in {z : S2} (h : dist z (pt 2) < 1 / 20) :
    z ∈ (φp).source ∧ φp z ∈ Metric.ball (φp (pt 2)) (3 / 8) := by
  have hz : ‖(z : E3)‖ = 1 := norm_eq_of_mem_sphere z
  have h2 : ‖((pt 2 : S2) : E3)‖ = 1 := norm_eq_of_mem_sphere _
  have hd : ‖(z : E3) - ((pt 2 : S2) : E3)‖ < 1 / 20 := by
    rwa [← dist_eq_norm, ← Subtype.dist_eq]
  have hsq := norm_sub_sq_real (z : E3) ((pt 2 : S2) : E3)
  rw [hz, h2] at hsq
  have hht : 199 / 200 ≤ p1nsHt z := by
    change _ ≤ inner ℝ (z : E3) ((pt 2 : S2) : E3)
    nlinarith [norm_nonneg ((z : E3) - ((pt 2 : S2) : E3))]
  have hht2 : 199 / 200 ≤ p1nsHt (pt 2 : S2) := by
    change _ ≤ inner ℝ ((pt 2 : S2) : E3) ((pt 2 : S2) : E3)
    rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have hne : z ≠ -pt 2 := by
    intro h; rw [h, p1nsHt_neg_two] at hht; norm_num at hht
  refine ⟨?_, ?_⟩
  · rw [extChartAt_source]
    change z ∈ (stereographic' 2 (-(pt 2 : S2))).source
    rw [stereographic'_source]; exact hne
  · rw [Metric.mem_ball, dist_eq_norm]
    have := norm_sub_le (φp z) (φp (pt 2))
    linarith [p1cc_norm_phi hht, p1cc_norm_phi hht2]

/-- Points of the ball in the chart are within `1/2` of `e₂`. -/
lemma p1brc14_out {z : S2} (hs : z ∈ (φp).source)
    (h : φp z ∈ Metric.ball (φp (pt 2)) (3 / 8)) : dist z (pt 2) < 1 / 2 := by
  have h2 : ‖((pt 2 : S2) : E3)‖ = 1 := norm_eq_of_mem_sphere _
  have hht2 : 199 / 200 ≤ p1nsHt (pt 2 : S2) := by
    change _ ≤ inner ℝ ((pt 2 : S2) : E3) ((pt 2 : S2) : E3)
    rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have hne : z ≠ -pt 2 := by
    rw [extChartAt_source] at hs
    change z ∈ (stereographic' 2 (-(pt 2 : S2))).source at hs
    rw [stereographic'_source] at hs; exact hs
  rw [Metric.mem_ball, dist_eq_norm] at h
  have h1 := norm_le_norm_add_norm_sub' (φp z) (φp (pt 2))
  rw [Subtype.dist_eq, dist_eq_norm]
  linarith [nb_norm_sub_le_phi hne, p1cc_norm_phi hht2]

/-- **For a neck of length `R(a) ≥ 8` the glued map is within `3/4` of the identity.** -/
theorem p1brc14_gl_close {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha : 8 ≤ glLength a)
    {W : twoSpheres.S → S2} (h1 : ∀ y, dist (W (Sum.inl y)) y < 3 / 4)
    (h1' : ∀ y, y ≠ -pt 2 → ‖φp y‖ < 1 / 40 → dist (W (Sum.inl y)) (pt 2) < 1 / 20)
    (h2 : ∀ z, dist (W (Sum.inr z)) (pt 2) < 1 / 20) (y : S2) :
    dist (p1NGl β a W y) y < 3 / 4 := by
  have ht := p1brc14_exp ha
  by_cases hf : y = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φp y‖
  · rw [p1NGl_of_far hβ a W hf]
    exact h1 y
  · have hy : y ≠ -pt 2 := fun e => hf (Or.inl e)
    have hφ : ‖φp y‖ ≤ 2 * Real.exp (-Real.pi * glLength a) := not_lt.1 fun h => hf (Or.inr h)
    have hFy : dist y (pt 2) < 1 / 40 := p1c8_id_neck y hy (hφ.trans_lt ht)
    obtain ⟨hs, hb⟩ := p1c8_gl_ball_at hβ a hy (p1brc14_in (h1' y hy (hφ.trans_lt ht)))
      fun z => p1brc14_in (h2 z)
    have hG := p1brc14_out hs hb
    linarith [dist_triangle_right (p1NGl β a W y) y (pt 2)]

/-- The case of pairs within `1/40` of `(id, e₂)`. -/
theorem p1brc14_gl_close₀ {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha : 8 ≤ glLength a)
    {W : twoSpheres.S → S2} (h1 : ∀ y, dist (W (Sum.inl y)) y < 1 / 40)
    (h2 : ∀ z, dist (W (Sum.inr z)) (pt 2) < 1 / 40) (y : S2) :
    dist (p1NGl β a W y) y < 3 / 4 :=
  p1brc14_gl_close hβ ha (fun y => (h1 y).trans (by norm_num)) (fun y hy h => by
    linarith [dist_triangle (W (Sum.inl y)) y (pt 2), h1 y, p1c8_id_neck y hy h])
    (fun z => (h2 z).trans (by norm_num)) y

/-- The length of the neck at the parameters of a corner chart. -/
lemma p1brc14_len (C : NTChart chain3 ntCentre3) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < ntSpA1 C) :
    8 ≤ glLength a := by
  linarith [ntSpA1_len C ha0 ha, ntSpSig_one C]

/-! ## 2. An atlas with small discs -/

/-- Points within `1` of a point near `z` are in the chart at `z`. -/
lemma p1brc14_key (z W p : S2) (hp : dist p z < 1 / 2) (hW : dist W p < 1) :
    W ∈ (extChartAt 𝓘(ℝ, E2) z).source := by
  rw [extChartAt_source]
  change W ∈ (stereographic' 2 (-z)).source
  rw [stereographic'_source]
  rintro rfl
  have h1 : dist (-z) z = 2 := by
    rw [Subtype.dist_eq, dist_eq_norm]
    change ‖-(z : E3) - (z : E3)‖ = 2
    rw [← neg_add', norm_neg, ← two_smul ℝ, norm_smul, norm_eq_of_mem_sphere z]; norm_num
  linarith [dist_triangle (-z) p z]

/-- **`S²` has an atlas with small discs**: each disc is within `1/2` of its centre. -/
theorem p1brc14_exists_atlas₀ : ∃ As : SectionAtlas (E := E2) sphere3 ncMU, ∀ i, ∀ p ∈ KP,
    dist (ncMU (sphere3.discPt (As.center i) (As.ε i) p)) (ncMU (As.center i)) < 1 / 2 := by
  have hu : Continuous ncMU := contMDiff_ncMU.continuous
  have hW : ∀ z : sphere3.S, ∃ ε > 0, ∀ w ∈ Metric.ball (extChartAt 𝓘(ℝ, E2) z z) ε,
      w ∈ (extChartAt 𝓘(ℝ, E2) z).target ∧
        dist (ncMU ((extChartAt 𝓘(ℝ, E2) z).symm w)) (ncMU z) < 1 / 2 := by
    intro z
    have h1 : (extChartAt 𝓘(ℝ, E2) z).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z) :=
      extChartAt_target_mem_nhds z
    have h2 : (fun w => ncMU ((extChartAt 𝓘(ℝ, E2) z).symm w)) ⁻¹'
        Metric.ball (ncMU z) (1 / 2) ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z) := by
      have hc : ContinuousAt (fun w => ncMU ((extChartAt 𝓘(ℝ, E2) z).symm w))
          (extChartAt 𝓘(ℝ, E2) z z) :=
        hu.continuousAt.comp (continuousAt_extChartAt_symm z)
      refine hc.preimage_mem_nhds ?_
      rw [extChartAt_to_inv]
      exact Metric.ball_mem_nhds _ (by norm_num)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem h1 h2)
    exact ⟨ε, hε, fun w hw => hball hw⟩
  choose ε hε hball using hW
  set U : sphere3.S → Set sphere3.S := fun z => (extChartAt 𝓘(ℝ, E2) z).source ∩
    (extChartAt 𝓘(ℝ, E2) z) ⁻¹' Metric.ball (extChartAt 𝓘(ℝ, E2) z z) (ε z / 4) with hU
  have hUo : ∀ z, IsOpen (U z) := fun z =>
    (continuousOn_extChartAt z).isOpen_inter_preimage (isOpen_extChartAt_source z)
      Metric.isOpen_ball
  have hUz : ∀ z, z ∈ U z := fun z =>
    ⟨mem_extChartAt_source z, Metric.mem_ball_self (by linarith [hε z])⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun y _ => mem_iUnion.2 ⟨y, hUz y⟩)
  have hplace : ∀ z (p : ℝ × ℝ), p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 →
      sphere3.place z (ε z) p ∈ Metric.ball (extChartAt 𝓘(ℝ, E2) z z) (ε z) := by
    intro z p hp
    rw [Metric.mem_ball, NodalSurface.place, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hε z).le]
    have hn :
        ‖EuclideanSpace.single (0 : Fin 2) p.1 + EuclideanSpace.single 1 (p.2 - 1 / 2)‖ < 1 := by
      have := norm_sq_single_add_single p.1 (p.2 - 1 / 2)
      nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) p.1 +
        EuclideanSpace.single 1 (p.2 - 1 / 2))]
    have := hε z
    nlinarith
  have hKP : ∀ p ∈ KP, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 := fun p hp => by
    simp only [KP, mem_ofPred_eq] at hp; linarith
  have h0 : ∀ y : S2, dist y y < 1 := fun y => (dist_self y).trans_lt one_pos
  refine ⟨{
    nd := t.card
    center := fun i => (t.equivFin.symm i).1
    ε := fun i => ε (t.equivFin.symm i).1
    ε_pos := fun i => hε _
    disc_chart := fun i p hp => ⟨(hball _ _ (hplace _ p (by linarith))).1,
      p1brc14_key _ _ _ (hball _ _ (hplace _ p (by linarith))).2 (h0 _)⟩
    disc_avoid := fun i p _ q hq => absurd hq (notMem_empty q)
    nn := 0
    node := Fin.elim0
    hol := Fin.elim0
    s0 := Fin.elim0
    isHol := fun j => j.elim0
    neck_chart := fun j => j.elim0
    node_nodal := fun j => j.elim0
    nodal_node := fun q hq => absurd hq (notMem_empty q)
    cover := fun y => Or.inl ?_ }, fun i p hp => (hball _ _ (hplace _ p (hKP p hp))).2⟩
  obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  obtain ⟨hys, hyb⟩ := hyz
  refine ⟨t.equivFin ⟨z, hzt⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  set w : E2 := (ε z)⁻¹ • (extChartAt 𝓘(ℝ, E2) z y - extChartAt 𝓘(ℝ, E2) z z) with hw
  have hεz := hε z
  have hwn : ‖w‖ < 1 / 4 := by
    rw [hw, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hεz.le), ← dist_eq_norm]
    rw [mem_preimage, Metric.mem_ball] at hyb
    rw [inv_mul_lt_iff₀ hεz]; linarith
  refine ⟨(w 0, w 1 + 1 / 2), ?_, ?_⟩
  · have h := norm_sq_single_add_single (w 0) (w 1)
    rw [single_add_single_eq] at h
    simp only [add_sub_cancel_right]
    nlinarith [norm_nonneg w]
  · have hpl : sphere3.place z (ε z) (w 0, w 1 + 1 / 2) = extChartAt 𝓘(ℝ, E2) z y := by
      rw [NodalSurface.place]
      simp only [add_sub_cancel_right]
      rw [single_add_single_eq, hw, smul_smul, mul_inv_cancel₀ hεz.ne', one_smul,
        add_sub_cancel]
    rw [NodalSurface.discPt, hpl, (extChartAt 𝓘(ℝ, E2) z).left_inv hys]

/-- **An atlas with small discs**: a point within `1` of a disc is in the chart at its centre. -/
theorem p1brc14_exists_atlas : ∃ As : SectionAtlas (E := E2) sphere3 ncMU, DiscsInCharts As ∧
    ∀ i, ∀ q ∈ KP, ∀ W : S2, dist W ((extChartAt 𝓘(ℝ, E2) (As.center i)).symm
      (sphere3.place (As.center i) (As.ε i) q)) < 1 →
        W ∈ (extChartAt 𝓘(ℝ, E2) (As.center i)).source := by
  obtain ⟨As, h⟩ := p1brc14_exists_atlas₀
  exact ⟨As, fun i p hp => p1brc14_key _ _ _ (h i p hp) ((dist_self _).trans_lt one_pos),
    fun i q hq W hW => p1brc14_key _ _ _ (h i q hq) hW⟩

/-! ## 3. Corner charts -/

section RadC

variable (C : NTChart chain3 ntCentre3) {As : SectionAtlas (E := E2) sphere3 ncMU}

/-- **`P1brcRadC` for all gluing parameters `a₁` of the chart** and sections small in `C⁰`. -/
theorem p1brc14_radC (hd : ∀ i, ∀ q ∈ KP, ∀ W : S2, dist W ((extChartAt 𝓘(ℝ, E2)
      (As.center i)).symm (sphere3.place (As.center i) (As.ε i) q)) < 1 →
        W ∈ (extChartAt 𝓘(ℝ, E2) (As.center i)).source) :
    ∃ ε > 0, ∃ r > 0, ∀ a₁ ∈ t4kΛ, ‖a₁‖ < ntSpA1 C → ∀ x : (ntEuSc C) 0,
      P1brcC0 C x ε → P1brcRadC C As a₁ x r := by
  obtain ⟨ε₂, hε₂, r₂, hr₂, H₂⟩ := p1c8_gl_closeF (ε := 1 / 40) (by norm_num)
  refine ⟨min (1 / 40) ε₂, lt_min (by norm_num) hε₂, r₂, hr₂, fun a₁ ha₁ ha x hx c hc hcr => ?_⟩
  have hcl : ∀ y, dist (p1cgGl11 (p1byU (ntKEta C x)) stdCutoff a₁ c y) (p1byS2 a₁ y) < 1 :=
      fun y => by
    rw [← p1bvc_gl _ ha₁ hc]
    refine lt_trans (b := 3 / 4) ?_ (by norm_num)
    refine p1brc14_gl_close₀ isCutoff_stdCutoff (p1brc14_len C ha₁.1 ha)
      (W := p1NPre p1NLoc (p1bvcEta c (ntKEta C x))) (fun y => ?_) (fun w => ?_) _
    · rw [p1bvc_pre_inl]; exact (hx.1 y).trans_le (min_le_left _ _)
    · rw [p1bvc_pre_inr, p1cgGl01_inr]
      refine H₂ isCutoff_stdCutoff c hc.1 hcr (fun _ => pt 2) _
        (fun _ _ _ => by rw [dist_self]; exact hε₂) (fun y => ?_) (fun z => ?_) _
      · exact (hx.2 1 (by decide) _).trans_le (min_le_right _ _)
      · exact (hx.2 2 (by decide) _).trans_le (min_le_right _ _)
  refine ⟨fun y => lt_of_lt_of_le (by norm_num) (p1bx6_inner (hcl y).le).1,
    fun i q hq => hd i q hq _ ?_⟩
  have h : ∀ z : S2, dist (p1cgGl11 (p1byU (ntKEta C x)) stdCutoff a₁ c ((p1byS2 a₁).symm z)) z <
      1 := fun z => by
    have h := hcl ((p1byS2 a₁).symm z)
    rwa [(p1byS2 a₁).apply_symm_apply] at h
  exact h _

/-- **Sections of small norm are small in `C⁰`.** -/
theorem p1brc14_C0 (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < ρ → P1brcC0 C x ε := by
  obtain ⟨t, ht, hex⟩ : ∃ t > 0, ∀ b : E2, ‖b‖ < t → dist (p1NLoc.ex ⟨pt 2, b⟩) (pt 2) < ε := by
    have hc : ContinuousAt (fun b : E2 => (φp).symm (φp (pt 2 : S2) + b)) 0 := by
      refine ContinuousAt.comp (g := (φp).symm) ?_ (by fun_prop)
      rw [add_zero]
      exact continuousAt_extChartAt_symm (I := 𝓘(ℝ, E2)) (pt 2 : S2)
    obtain ⟨t, ht, h⟩ := Metric.continuousAt_iff.1 hc ε hε
    refine ⟨t, ht, fun b hb => ?_⟩
    have h1 := h (x := b) (by rwa [dist_zero_right])
    rw [add_zero, extChartAt_to_inv] at h1
    rwa [(p1by_add_ghost b).2, p1by_tcc_self]
  obtain ⟨r₁, hr₁, h₁⟩ := p1bwt_C0_of_norm (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C) hε
  obtain ⟨r₃, hr₃, h₃⟩ := p1cc_exists_ghost C ht
  have hOc : Continuous fun x : (ntEuSc C) 0 => p1ccOA hσ 0 x := (p1ccOA hσ 0).continuous
  obtain ⟨r₄, hr₄, h₄⟩ := Metric.eventually_nhds_iff.1 ((hOc.norm.continuousAt (x := 0)).eventually
    (gt_mem_nhds (by rw [map_zero, norm_zero]; exact hr₁ :
      ‖p1ccOA hσ 0 (0 : (ntEuSc C) 0)‖ < r₁)))
  refine ⟨min r₃ r₄, lt_min hr₃ hr₄, fun x hx => ?_⟩
  have k1 := (h₁ _ (h₄ (by rw [dist_zero_right]; exact hx.trans_le (min_le_right _ _)))).1
  rw [P1brcC0, p1buc9_U]
  refine ⟨fun y => ?_, fun v hv w => ?_⟩
  · have h := k1 y
    rwa [p1ccUx_OA_inl] at h
  · have e : p1cgCmp (p1ccUx x) v w = p1NLoc.ex ⟨pt 2, ntocEta C x (NTSph.comp chain3.k v w)⟩ :=
      p1cg_cmp_ghost p1NLoc _ hv w
    rw [e]
    exact hex _ (h₃ x (hx.trans_le (min_le_left _ _)) v hv w)

end RadC

/-! ## 4. The base data near a pair -/

section Rad

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1) {As : SectionAtlas (E := E2) sphere3 ncMU}

local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **The pair of a section is near `(id, e₂)`**, with a weaker condition away from the node. -/
def P1brcNr (x : (p1NEuSc hA δ h0 hmono hD) 0) : Prop :=
  (∀ y, dist (p1NPre p1NLoc (ηe x) (Sum.inl y)) y < 3 / 4) ∧
    (∀ y, y ≠ -pt 2 → ‖φp y‖ < 1 / 40 → dist (p1NPre p1NLoc (ηe x) (Sum.inl y)) (pt 2) < 1 / 20) ∧
    ∀ z, dist (p1NPre p1NLoc (ηe x) (Sum.inr z)) (pt 2) < 1 / 20

include hG hs1 in
/-- **The base data near such a section**, over an atlas with small discs. -/
theorem p1brc14_rad (hd : ∀ i, ∀ q ∈ KP, ∀ W : S2, dist W ((extChartAt 𝓘(ℝ, E2)
      (As.center i)).symm (sphere3.place (As.center i) (As.ε i) q)) < 1 →
        W ∈ (extChartAt 𝓘(ℝ, E2) (As.center i)).source)
    {x₀ : (p1NEuSc hA δ h0 hmono hD) 0} (hx₀ : P1brcNr hA δ h0 hmono hD x₀) {r : ℝ}
    (hr : r ≤ glSmall 8) : P1bwtRad hA δ h0 hmono hD As x₀ r := by
  intro a ha0 ha
  have hΛ : a ∈ t4kΛ := ⟨ha0, ha.trans_le (hr.trans (min_le_left _ _))⟩
  have hcl₀ := p1brc14_gl_close isCutoff_stdCutoff (lt_glLength ha0 (ha.trans_le hr)).le
    (W := p1NPre p1NLoc (ηe x₀)) hx₀.1 hx₀.2.1 hx₀.2.2
  filter_upwards [p1bwt_G_near hA δ h0 hmono hD hG hs1 As hΛ x₀ (ε := 1 / 4) (by norm_num)]
    with x hx
  have hcl : ∀ y, dist (p1bu1G a (ηe x) y) y < 1 := fun y => by
    have h1 := hcl₀ y
    have h2 := dist_triangle (p1bu1G a (ηe x) y) (p1bu1G a (ηe x₀) y) y
    have h3 := hx y
    change dist (p1bu1G a (ηe x₀) y) y < 3 / 4 at h1
    linarith
  have hin : ∀ y : S2, 1 / 2 ≤ inner ℝ ((y : S2) : E3) ((p1bu1G a (ηe x) y : S2) : E3) :=
    fun y => (p1bx6_inner (hcl y).le).1
  have hhemi : ∀ y, p1bu1G a (ηe x) y ∈ ncM_hemi (ncMU y) := fun y =>
    lt_of_lt_of_le (by norm_num) (hin y)
  exact ⟨fun y => by have := hin y; linarith, ⟨hΛ, p1bu1_hU _,
    fun y => p1bvg_isUnit_transport _ _, p1bxIdD_holo, fun y => (p1g6_ex_eta hhemi y).symm⟩,
    p1bvg_good (w := p1bu1G a (ηe x)) (fun y => p1g6_ex_eta hhemi y)
      fun i q hq => hd i q hq _ (hcl _)⟩

/-- Sections of small norm are near `(id, e₂)`. -/
theorem p1brc14_nr_N : ∃ ρ > 0, ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < ρ →
    P1brcNr hA δ h0 hmono hD x := by
  obtain ⟨ρ, hρ, h⟩ := p1bwt_C0_of_norm hA δ h0 hmono hD (ε := 1 / 40) (by norm_num)
  refine ⟨ρ, hρ, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := h x hx
  exact ⟨fun y => (h1 y).trans (by norm_num), fun y hy hφ => by
    linarith [dist_triangle (p1NPre p1NLoc (ηe x) (Sum.inl y)) y (pt 2), h1 y,
      p1c8_id_neck y hy hφ], fun z => (h2 z).trans (by norm_num)⟩

end Rad

section PB

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1)

/-- The point `φ⁻¹(v)` for small `v`. -/
lemma p1brc14_symm (v : E2) : dist ((φp).symm v) (pt 2) ≤ ‖v‖ := by
  have hne : (φp).symm v ≠ -pt 2 := by
    have hs := s2_symm_mem_source (pt 2 : S2) v
    rw [extChartAt_source] at hs
    change _ ∈ (stereographic' 2 (-(pt 2 : S2))).source at hs
    rw [stereographic'_source] at hs; exact hs
  have h := nb_norm_sub_le_phi hne
  rw [p1ng_phi_symm] at h
  rw [Subtype.dist_eq, dist_eq_norm]; exact h

/-- Points with small chart value are high. -/
lemma p1brc14_ht {y : S2} (hy : y ≠ -pt 2) (h : ‖φp y‖ < 1 / 40) : 399 / 400 ≤ p1nsHt y := by
  rw [p1ng_norm_phi hy] at h
  have hsrc : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
  have e := p1nsHt_symm (nodeU_chart y)
  rw [nodeU_chart.left_inv hsrc] at e
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg (nodeU_chart y)]

/-- **The pair at the second node of a corner chart** is near `(id, e₂)` for sections of small
norm. -/
theorem p1brc14_PB : ∃ ρ > 0, ∀ ξ : (ntEuSc C) 0, ‖ξ‖ < ρ →
    P1brcNr (p1csA2_isStdNeck C) C.δ C.h0 C.hmono (p1ccD2 C) (p1ccPB h1 ξ) := by
  obtain ⟨r₁, hr₁, h₁⟩ := p1bwt_C0_of_norm (p1csA2_isStdNeck C) C.δ C.h0 C.hmono (p1ccD2 C)
    (ε := 1 / 40) (by norm_num)
  obtain ⟨r₃, hr₃, h₃⟩ := p1cc_exists_ghost C (ε := 1 / 40) (by norm_num)
  have hOc : Continuous fun x : (ntEuSc C) 0 => p1ccOB h1 0 x := (p1ccOB h1 0).continuous
  obtain ⟨r₄, hr₄, h₄⟩ := Metric.eventually_nhds_iff.1 ((hOc.norm.continuousAt (x := 0)).eventually
    (gt_mem_nhds (by rw [map_zero, norm_zero]; exact hr₁ :
      ‖p1ccOB h1 0 (0 : (ntEuSc C) 0)‖ < r₁)))
  refine ⟨min r₃ r₄, lt_min hr₃ hr₄, fun ξ hξ => ?_⟩
  have k1 := (h₁ _ (h₄ (by rw [dist_zero_right]; exact hξ.trans_le (min_le_right _ _)))).1
  have k3 := h₃ ξ (hξ.trans_le (min_le_left _ _))
  refine ⟨fun y => ?_, fun y hy hφ => ?_, fun z => ?_⟩
  · by_cases hy : p1nsHt y ≤ 199 / 200
    · have h := k1 y
      have e : p1NPre p1NLoc (p1ccEt2 C (p1ccPB h1 ξ)) (Sum.inl y) =
          p1NPre p1NLoc (p1ccEt2 C (p1ccOB h1 0 ξ)) (Sum.inl y) := by
        have e1 : p1ccEt2 C (p1ccPB h1 ξ) (Sum.inl y) = p1ccEt2 C (p1ccOB h1 0 ξ) (Sum.inl y) := by
          rw [p1ccPB_eta, p1ccOB_eta]
          change p1ccZB (ntocEta C ξ) (Sum.inl y) + p1ccCf y = _
          rw [p1ccCf, p1ccCc_zero hy, zero_smul, add_zero]
        exact congrArg (fun v : E2 => p1NLoc.ex ⟨y, v⟩) e1
      exact (congrArg (fun p => dist p y) e).trans_lt (h.trans (by norm_num))
    · have hy' : 199 / 200 ≤ p1nsHt y := (not_le.1 hy).le
      have hs : y ∈ (φp).source := p1ns_mem_source_pt2 (by linarith)
      have hne : y ≠ -pt 2 := fun h => by rw [h, p1nsHt_neg_two] at hy'; norm_num at hy'
      have hh : 1 / 2 ≤ p1nsHt y := by linarith
      set b : E2 := ntocEta C ξ (NTSph.comp chain3.k 1 (gwIso_R y)) with hb
      have hbn : ‖b‖ < 1 / 40 := k3 1 (by decide) _
      have e : p1NPre p1NLoc (p1ccEt2 C (p1ccPB h1 ξ)) (Sum.inl y) =
          (φp).symm (φp y + ((p1ccTh y * p1csTh1 y) • b + -(p1ccCc y • φp y))) := by
        rw [p1ccPB_eta]
        change p1NLoc.ex ⟨y, p1ccZB (ntocEta C ξ) (Sum.inl y) + p1ccCf y⟩ = _
        rw [p1NLoc_chart hs (p1lCen_eq_pt hh), map_add, p1ccCf_read hne, p1ccZB_inl, map_smul,
          tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source y⟩, hs⟩, tangentCoordChange_self hs,
          smul_smul]
      have hφ := p1cc_norm_phi hy'
      have hc := p1ccCc_mem y
      have ht1 : 0 ≤ p1ccTh y * p1csTh1 y ∧ p1ccTh y * p1csTh1 y ≤ 1 := by
        have b1 : 0 ≤ p1ccTh y ∧ p1ccTh y ≤ 1 :=
          ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
        have b2 : 0 ≤ p1csTh1 y ∧ p1csTh1 y ≤ 1 :=
          ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
        exact ⟨mul_nonneg b1.1 b2.1, mul_le_one₀ b1.2 b2.1 b2.2⟩
      have hn : ‖φp y + ((p1ccTh y * p1csTh1 y) • b + -(p1ccCc y • φp y))‖ ≤ 1 / 4 := by
        have e2 : φp y + ((p1ccTh y * p1csTh1 y) • b + -(p1ccCc y • φp y)) =
            (1 - p1ccCc y) • φp y + (p1ccTh y * p1csTh1 y) • b := by
          rw [sub_smul, one_smul]; abel
        rw [e2]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hc.2]),
          Real.norm_of_nonneg ht1.1]
        nlinarith [norm_nonneg (φp y), norm_nonneg b, hc.1, hc.2, ht1.1, ht1.2]
      have h5 := (p1brc14_symm _).trans hn
      rw [← e] at h5
      have h6 : dist y (pt 2) ≤ 1 / 8 := by
        rw [Subtype.dist_eq, dist_eq_norm]
        exact (nb_norm_sub_le_phi hne).trans hφ
      refine lt_of_le_of_lt (dist_triangle_right _ _ (pt 2)) ?_
      have h7 : dist (p1NPre p1NLoc (p1ccEt2 C (p1ccPB h1 ξ)) (Sum.inl y)) (pt 2) + dist y (pt 2) ≤
        1 / 4 + 1 / 8 := add_le_add h5 h6
      exact h7.trans_lt (by norm_num)
  · have e := p1ccUx_PB_inl h1 ξ (p1brc14_ht hy hφ)
    rw [p1ccUx_gh _ (by decide)] at e
    have h5 := (p1brc14_symm _).trans_lt (k3 1 (by decide) (gwIso_R y))
    exact (congrArg (fun p => dist p (pt 2 : S2)) e).trans_lt (h5.trans (by norm_num))
  · have e := p1ccUx_PB_inr h1 ξ z
    rw [p1ccUx_gh _ (by decide)] at e
    have h5 := (p1brc14_symm _).trans_lt (k3 2 (by decide) z)
    exact (congrArg (fun p => dist p (pt 2 : S2)) e).trans_lt (h5.trans (by norm_num))

end PB

end GWMemoir
