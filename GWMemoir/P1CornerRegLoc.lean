import GWMemoir.P1CornerGlue

/-!
# The local form of the glued maps of the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.1 (p. 3),
Theorem 2.49 (p. 50) and §3.1 (Definition 3.9, p. 70), for the glued maps of the corner charts
of `M̄₀,₃(ℙ¹, 1)` (`GWMemoir.P1CornerGlue`).  A map `f : S² → S²` has the local form at `y`
(`P1NGluLocal f y`) if near `y` it is `T ∘ g` with `g` of class `H³_loc` at `y` and `T` smooth.

## Main results

* `p1cr_loc_congr`, `p1cr_loc_comp_diffeo`, `p1cr_loc_comp_left`: the local form is local, and
  stable under diffeomorphisms of the source and smooth maps of the target;
* `p1cr_loc_of_hloc`, **`p1cr_loc_chart`**: the local form from, and to, the reading in a chart
  of `S²`;
* `p1cr_isHlocNear_inl`, `p1cr_isHlocNear_inr`, `p1cr_isHlocNear_sph`: the class `H³_loc` of
  the library on `S² ⊔ S²` and on a marked sphere;
* `p1crTheta`: the partner map `Θ_a` of `GWMemoir.P1CornerGlueOne` as a diffeomorphism;
* **`p1cr_gl_local`**: the one-node gluing `⊕_a W` has the local form at `y` if `W` has it
  at `inl y` and, for `y ≠ -e₂`, at `inr Θ_a(y)`; **`p1cr_gl_local_pt2`**: at `e₂` it has the
  local form if `W` has it at `inr (-e₂)`.  No regularity of `W` at other points is used: the
  glued map is local in `W`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "φe" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The local form -/

section Local

variable {f g : S2 → S2} {y : S2}

/-- The local form depends only on the germ of the map. -/
theorem p1cr_loc_congr (h : P1NGluLocal f y) (he : f =ᶠ[𝓝 y] g) : P1NGluLocal g y := by
  obtain ⟨G, T, U, O, hU, hGU, hT, hO, hyO, hGc, hs, heq⟩ := h
  obtain ⟨V, hVsub, hVo, hyV⟩ := _root_.mem_nhds_iff.1 he
  exact ⟨G, T, U, O ∩ V, hU, hGU, hT, hO.inter hVo, ⟨hyO, hyV⟩, hGc.mono inter_subset_left, hs,
    fun x hx => (show f x = g x from hVsub hx.2).symm.trans (heq x hx.1)⟩

/-- The local form under a diffeomorphism of the source. -/
theorem p1cr_loc_comp_diffeo (Φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    (h : P1NGluLocal f (Φ y)) : P1NGluLocal (fun x => f (Φ x)) y := by
  obtain ⟨G, T, U, O, hU, hGU, hT, hO, hyO, hGc, hs, heq⟩ := h
  exact ⟨fun x => G (Φ x), T, U, Φ ⁻¹' O, hU, hGU, hT, hO.preimage Φ.continuous, hyO,
    hGc.comp Φ.continuous.continuousOn (fun _ h => h), p1ng_sobInvHloc_comp_diffeo Φ hs,
    fun x hx => heq _ hx⟩

/-- The local form under a smooth map of the target. -/
theorem p1cr_loc_comp_left {M : S2 → S2} (hM : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M)
    (h : P1NGluLocal f y) : P1NGluLocal (fun x => M (f x)) y := by
  obtain ⟨G, T, U, O, hU, hGU, hT, hO, hyO, hGc, hs, heq⟩ := h
  exact ⟨G, fun v => M (T v), U, O, hU, hGU, hM.comp_contMDiffOn hT, hO, hyO, hGc, hs,
    fun x hx => show M (f x) = M (T (G x)) by rw [heq x hx]⟩

lemma p1cr_continuous_symm (q : S2) : Continuous (extChartAt 𝓘(ℝ, E2) q).symm := by
  have := continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) q
  rw [S2_target] at this
  exact continuousOn_univ.1 this

lemma p1cr_contMDiffOn_symm (q : S2) :
    ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun v : E2 => (extChartAt 𝓘(ℝ, E2) q).symm v) univ := by
  have h1 := contMDiffOn_extChartAt_symm (n := ∞) (I := 𝓘(ℝ, E2)) q
  rw [S2_target] at h1
  exact h1

/-- **The local form from the reading in the chart at the value**, for a continuous map. -/
theorem p1cr_loc_of_hloc (hf : Continuous f)
    (h : SobInvHloc 3 (fun y' => extChartAt 𝓘(ℝ, E2) (f y) (f y')) y) : P1NGluLocal f y :=
  ⟨fun y' => extChartAt 𝓘(ℝ, E2) (f y) (f y'), fun v => (extChartAt 𝓘(ℝ, E2) (f y)).symm v,
    univ, f ⁻¹' (extChartAt 𝓘(ℝ, E2) (f y)).source, isOpen_univ, trivial,
    p1cr_contMDiffOn_symm _, (isOpen_extChartAt_source _).preimage hf, mem_extChartAt_source _,
    (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) (f y)).comp hf.continuousOn fun _ h => h, h,
    fun _ hy' => ((extChartAt 𝓘(ℝ, E2) (f y)).left_inv hy').symm⟩

/-- **The reading of a map of local form in a chart of `S²`** containing its value is of class
`H³_loc`. -/
theorem p1cr_loc_chart (h : P1NGluLocal f y) {q : S2}
    (hq : f y ∈ (extChartAt 𝓘(ℝ, E2) q).source) :
    SobInvHloc 3 (fun y' => extChartAt 𝓘(ℝ, E2) q (f y')) y := by
  obtain ⟨g, T, U, O, hU, hgU, hT, hO, hxO, -, hs, he⟩ := h
  set κ := extChartAt 𝓘(ℝ, E2) y with hκ
  set ψ := extChartAt 𝓘(ℝ, E2) q with hψ
  have hκx : κ.symm (κ y) = y := κ.left_inv (mem_extChartAt_source y)
  have hU' : IsOpen (U ∩ T ⁻¹' ψ.source) :=
    hT.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source _)
  have hgz : (g ∘ κ.symm) (κ y) ∈ U ∩ T ⁻¹' ψ.source := by
    simp only [Function.comp_apply, hκx]
    refine ⟨hgU, ?_⟩
    change T (g y) ∈ ψ.source
    rw [← he y hxO]
    exact hq
  have hT' : ∀ v ∈ U ∩ T ⁻¹' ψ.source, ContDiffAt ℝ ∞ (fun v => ψ (T v)) v := fun v hv => by
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ψ (T v) :=
      contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hv.2)
    exact (h1.comp v ((hT v hv.1).contMDiffAt (hU.mem_nhds hv.1))).contDiffAt
  have hc := nodeQH_sobInvAt_comp (le_refl 3) hs hU' hgz hT'
  refine hc.congr ?_
  have hev : ∀ᶠ v in 𝓝 (κ y), κ.symm v ∈ O :=
    (p1cr_continuous_symm y).continuousAt.preimage_mem_nhds
      (hO.mem_nhds (by rw [hκx]; exact hxO))
  filter_upwards [hev] with v hv
  simp only [Function.comp_apply]
  rw [he _ hv]

/-- The local form gives the class `H³_loc` of the library at the points of the first sphere
of `S² ⊔ S²`. -/
theorem p1cr_isHlocNear_inl {u : twoSpheres.S → S2} (hu : Continuous u) {y : S2}
    (h : P1NGluLocal (fun z => u (Sum.inl z)) y) :
    twoSpheres.IsHlocNear (E := E2) 3 u (Sum.inl y) :=
  p1sr_isHlocNear_of twoSpheres twoSpheres_target hu.continuousAt
    ((sobInvHloc_inl_iff _ y).2 (p1cr_loc_chart h (mem_extChartAt_source _)))

/-- The local form gives the class `H³_loc` of the library at the points of the second sphere
of `S² ⊔ S²`. -/
theorem p1cr_isHlocNear_inr {u : twoSpheres.S → S2} (hu : Continuous u) {y : S2}
    (h : P1NGluLocal (fun z => u (Sum.inr z)) y) :
    twoSpheres.IsHlocNear (E := E2) 3 u (Sum.inr y) :=
  p1sr_isHlocNear_of twoSpheres twoSpheres_target hu.continuousAt
    ((sobInvHloc_inr_iff _ y).2 (p1cr_loc_chart h (mem_extChartAt_source _)))

/-- The local form gives the class `H³_loc` of the library on a marked sphere. -/
theorem p1cr_isHlocNear_sph {n : ℕ} (w : Fin n → S2) (hw : Injective w) {u : S2 → S2}
    (hu : Continuous u) {y : S2} (h : P1NGluLocal u y) :
    (p1nmSph w hw).IsHlocNear (E := E2) 3 u y :=
  p1sr_isHlocNear_of (p1nmSph w hw) S2_target hu.continuousAt
    (p1cr_loc_chart h (mem_extChartAt_source _))

end Local

/-! ## 2. Smooth multipliers -/

section Mult

/-- A function smooth on an open set is smooth in the chart at a point of it. -/
lemma p1cr_eventually_contDiffAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : S2 → F} {y : S2} {O : Set S2} (hO : IsOpen O) (hy : y ∈ O)
    (hB : ∀ z ∈ O, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ B z) :
    ∀ᶠ v in 𝓝 (extChartAt 𝓘(ℝ, E2) y y),
      ContDiffAt ℝ ∞ (B ∘ (extChartAt 𝓘(ℝ, E2) y).symm) v := by
  have hκx : (extChartAt 𝓘(ℝ, E2) y).symm (extChartAt 𝓘(ℝ, E2) y y) = y :=
    (extChartAt 𝓘(ℝ, E2) y).left_inv (mem_extChartAt_source y)
  have hev : ∀ᶠ v in 𝓝 (extChartAt 𝓘(ℝ, E2) y y), (extChartAt 𝓘(ℝ, E2) y).symm v ∈ O :=
    (p1cr_continuous_symm y).continuousAt.preimage_mem_nhds (hO.mem_nhds (by rw [hκx]; exact hy))
  filter_upwards [hev] with v hv
  have ht : v ∈ (extChartAt 𝓘(ℝ, E2) y).target := by rw [S2_target]; trivial
  exact contMDiffAt_iff_contDiffAt.1 ((hB _ hv).comp v
    (((contMDiffOn_extChartAt_symm y) v ht).contMDiffAt
      ((isOpen_extChartAt_target y).mem_nhds ht)))

/-- **A smooth multiplier** keeps the class `H³_loc`. -/
lemma p1cr_sobInvHloc_smul {B : S2 → ℝ} {F : S2 → E2} {y : S2} {O : Set S2} (hO : IsOpen O)
    (hy : y ∈ O) (hB : ∀ z ∈ O, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ B z) (hF : SobInvHloc 3 F y) :
    SobInvHloc 3 (fun z => B z • F z) y :=
  SobInvAt.smul hF (p1cr_eventually_contDiffAt hO hy hB)

lemma p1cr_sobInvHloc_add {F G : S2 → E2} {y : S2} (hF : SobInvHloc 3 F y)
    (hG : SobInvHloc 3 G y) : SobInvHloc 3 (fun z => F z + G z) y :=
  SobInvAt.add hF hG

/-- The cut-off `b(χ(y))` of the neck is smooth on `S² ∖ {-e₂}`. -/
lemma p1cr_contMDiffAt_b {β : ℝ → ℝ} (hβ : IsCutoff β) (R : ℝ) {y : S2} (hy : y ≠ -pt 2) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun y : S2 => nodeSec_b β R (nodeU_chart y)) y := by
  have hχ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ nodeU_chart y :=
    contMDiffAt_holChart (-1) (by norm_num) ((nodeSa_mem_chi_source_iff y).2 hy)
  have hb : ContDiffAt ℝ ∞ (nodeSec_b β R) (nodeU_chart y) := by
    by_cases h0 : nodeU_chart y = 0
    · rw [h0]
      have hc : ContDiffAt ℝ ∞ (fun _ : ℂ => (0 : ℝ)) 0 := contDiffAt_const
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ)
        (Real.exp_pos (-2 * Real.pi * (R / 2 + 2)))] with w hw
      exact nodeSec_b_eq_zero hβ (mem_ball_zero_iff.1 hw).le
    · exact nodeSec_contDiffAt_b hβ h0
  exact hb.contMDiffAt.comp y hχ

end Mult

/-! ## 3. The one-node gluing -/

/-- **The partner map `Θ_a = M_{c(a)} ∘ R`** as a diffeomorphism of `S²`. -/
def p1crTheta (a : ℂ) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  gwIso_R.trans (sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a))

lemma p1crTheta_apply (a : ℂ) (y : S2) : p1crTheta a y = p1cgTheta a y := rfl

lemma p1cr_theta_ne_neg (a : ℂ) {y : S2} (hy : y ≠ pt 2) : p1cgTheta a y ≠ -pt 2 := by
  intro h
  apply hy
  have h1 : gwIso_R y = -pt 2 := by
    have := congrArg (sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a)).symm h
    rw [p1cgTheta, Diffeomorph.symm_apply_apply] at this
    rw [this]
    have h2 := (sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a)).symm_apply_apply (-pt 2)
    rw [nodeTwo_scale_neg] at h2
    exact h2
  rw [← gwIso_R_R y, h1, gwIso_R_neg_pt2]

section Glue

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (a : ℂ) {W : twoSpheres.S → S2} (hW : Continuous W)
  {ρ : ℝ} (hρ : 2 * Real.exp (-Real.pi * glLength a) < ρ)
  (hl : ∀ y : S2, y ≠ -pt 2 → ‖φe y‖ < ρ → W (Sum.inl y) ≠ -pt 2)
  (hr : ∀ z : S2, W (Sum.inr z) ≠ -pt 2)

/-- The glued map in the chart at `e₂` on the disc `‖φ‖ < ρ`, through the partner point. -/
lemma p1cr_gl_eq (hl : ∀ y : S2, y ≠ -pt 2 → ‖φe y‖ < ρ → W (Sum.inl y) ≠ -pt 2) {y : S2}
    (hy : y ≠ -pt 2) (hyρ : ‖φe y‖ < ρ) :
    p1NGl β a W y = (φe).symm
      (nodeSec_b β (glLength a) (nodeU_chart y) • φe (W (Sum.inl y)) +
        (1 - nodeSec_b β (glLength a) (nodeU_chart y)) • φe (W (Sum.inr (p1cgTheta a y)))) := by
  rw [p1cg_gl_eq_chart a hy (hl y hy hyρ), p1cg_G_eq β a _ hy]

include hβ hW hρ hl hr in
/-- **The local form of the glued map**: if `W` has the local form at `inl y` and,
for `y ≠ -e₂`, at `inr Θ_a(y)`, then `⊕_a W` has it at `y`. -/
theorem p1cr_gl_local {y : S2}
    (hLl : P1NGluLocal (fun z => W (Sum.inl z)) y)
    (hLr : y ≠ -pt 2 → P1NGluLocal (fun z => W (Sum.inr z)) (p1cgTheta a y)) :
    P1NGluLocal (p1NGl β a W) y := by
  set Kd : Set S2 := {y | y ≠ -pt 2 ∧ ‖φe y‖ ≤ 2 * Real.exp (-Real.pi * glLength a)} with hKd
  have hKc : IsClosed Kd := p1ng_isClosed_disc _
  by_cases hyK : y ∈ Kd
  · -- the neck
    have hy : y ≠ -pt 2 := hyK.1
    set O : Set S2 := {y | y ≠ -pt 2 ∧ ‖φe y‖ < ρ} with hOdef
    have hO : IsOpen O := p1ng_isOpen_disc ρ
    have hyO : y ∈ O := ⟨hy, lt_of_le_of_lt hyK.2 hρ⟩
    set b : S2 → ℝ := fun y => nodeSec_b β (glLength a) (nodeU_chart y) with hb
    set G : S2 → E2 := fun y' => b y' • φe (W (Sum.inl y')) +
      (1 - b y') • φe (W (Sum.inr (p1cgTheta a y'))) with hG
    have hbs : ∀ z ∈ O, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ b z := fun z hz =>
      p1cr_contMDiffAt_b hβ _ hz.1
    have hbs' : ∀ z ∈ O, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun z => 1 - b z) z := fun z hz =>
      contMDiffAt_const.sub (hbs z hz)
    have h1 : SobInvHloc 3 (fun z => φe (W (Sum.inl z))) y :=
      p1cr_loc_chart hLl (p1ng_mem_source (hl y hy hyO.2))
    have h2 : SobInvHloc 3 (fun z => φe (W (Sum.inr (p1cgTheta a z)))) y := by
      have h := p1cr_loc_chart (hLr hy) (q := pt 2) (p1ng_mem_source (hr _))
      exact p1ng_sobInvHloc_comp_diffeo (p1crTheta a) h
    have hGs : SobInvHloc 3 G y :=
      p1cr_sobInvHloc_add (p1cr_sobInvHloc_smul hO hyO hbs h1)
        (p1cr_sobInvHloc_smul hO hyO hbs' h2)
    have hGc : ContinuousOn G O := by
      intro z hz
      have hbc : ContinuousAt b z := (hbs z hz).continuousAt
      have hc1 : ContinuousAt (fun z => φe (W (Sum.inl z))) z :=
        (continuousAt_extChartAt' (p1ng_mem_source (hl z hz.1 hz.2))).comp
          (f := fun z : S2 => W (Sum.inl z)) (hW.comp continuous_inl).continuousAt
      have hc2 : ContinuousAt (fun z => φe (W (Sum.inr (p1cgTheta a z)))) z :=
        (continuousAt_extChartAt' (p1ng_mem_source (hr _))).comp
          (f := fun z : S2 => W (Sum.inr (p1cgTheta a z)))
          (hW.comp (continuous_inr.comp (continuous_p1cgTheta a))).continuousAt
      exact ((hbc.smul hc1).add ((continuousAt_const.sub hbc).smul hc2)).continuousWithinAt
    exact ⟨G, fun v => (φe).symm v, univ, O, isOpen_univ, trivial, p1cr_contMDiffOn_symm _, hO,
      hyO, hGc, hGs, fun z hz => p1cr_gl_eq a hl hz.1 hz.2⟩
  · -- away from the neck
    refine p1cr_loc_congr hLl ?_
    filter_upwards [hKc.isOpen_compl.mem_nhds hyK] with z hz
    refine (p1NGl_of_far hβ a W ?_).symm
    by_cases h : z = -pt 2
    · exact Or.inl h
    · exact Or.inr (not_le.1 fun h' => hz ⟨h, h'⟩)

include hβ hr in
/-- **The local form of the glued map at `e₂`**: there it is `W ∘ inr ∘ Θ_a`, and
`Θ_a(e₂) = -e₂`. -/
theorem p1cr_gl_local_pt2 (hLr : P1NGluLocal (fun z => W (Sum.inr z)) (-pt 2)) :
    P1NGluLocal (p1NGl β a W) (pt 2) := by
  have h : P1NGluLocal (fun z => W (Sum.inr (p1crTheta a z))) (pt 2) :=
    p1cr_loc_comp_diffeo (p1crTheta a) (by rw [p1crTheta_apply, p1cgTheta_pt2]; exact hLr)
  refine p1cr_loc_congr h ?_
  set r₀ := Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) with hr₀
  have hO : IsOpen {y : S2 | y ≠ -pt 2 ∧ ‖φe y‖ < 2 * r₀} := p1ng_isOpen_disc _
  have hm : pt 2 ∈ {y : S2 | y ≠ -pt 2 ∧ ‖φe y‖ < 2 * r₀} :=
    ⟨pt_ne_neg 2, by rw [p1ng_phi_pt2, norm_zero]; positivity⟩
  filter_upwards [hO.mem_nhds hm] with z hz
  have hn : ‖nodeU_chart z‖ ≤ r₀ := by
    have := hz.2
    rw [p1ng_norm_phi hz.1] at this
    linarith
  exact (p1cg_gl_inner hβ a W hz.1 hn (hr _)).symm

end Glue

end GWMemoir
