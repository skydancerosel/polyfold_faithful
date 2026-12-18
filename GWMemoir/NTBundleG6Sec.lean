import GWMemoir.NTBundleG6Cut

/-!
# A section on `sphTree2` with the identity as glued map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) and Propositions 4.7,
4.23 (the zeros of the filled section of a chart on a tree of spheres), for Theorem 1.12 on
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

For `R`, `c ≠ 0` and a cut-off `β`, with `b = nodeSec_b β R` (the cut-off of the glued map) and
the weights `Q`, `P` of `GWMemoir.NTBundleG6Cut`, the section `ζ = g6Zeta β R c` along the
constant map `e₂` of `sphTree2` is, in the chart `φ` at `e₂`,

* `Q(b(χ y)) φ(y)` at the point `y` of the main sphere (`0` at `-e₂`);
* `P(b(c σ(v))) φ(χ⁻¹(c σ(v)))` at the point `v` of the ghost sphere (`0` at `e₂`), `σ = 1/χ`.

It is smooth (`contMDiff_g6Zeta`) and vanishes at both nodal points.  With `c = c(a)`,
`R = R(a)` and `β` the cut-off of the glued map:

* **`g6_gl_id`**: the glued map of `exp_{u₀}(Γ ζ)` (`Γ` the transfer `ntLift` to the centre
  `ntCentre2`) is the identity of `S²`, for `0 < |a| < 1/2`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

variable {β : ℝ → ℝ}

/-! ## 1. The two readings on `S²` -/

variable (β) in
/-- The main reading `y ↦ Q(b(χ y)) φ(y)`, `0` at `-e₂`. -/
def g6Kp (R : ℝ) (y : S2) : E2 := if y = -pt 2 then 0 else g6HQ β R (nodeU_chart y)

variable (β) in
/-- The ghost reading `v ↦ P(b(c σ(v))) φ(χ⁻¹(c σ(v)))`, `0` at `e₂`. -/
def g6Km (R : ℝ) (c : ℂ) (v : S2) : E2 := if v = pt 2 then 0 else g6HP β R (c * sig v)

lemma g6Kp_chi (R : ℝ) (w : ℂ) : g6Kp β R (nodeU_chart.symm w) = g6HQ β R w := by
  rw [g6Kp, if_neg (nodeSa_chi_symm_ne w), nodeSa_chi_chi_symm]

lemma g6Km_chi (R : ℝ) (c : ℂ) {w : ℂ} (hw : w ≠ 0) :
    g6Km β R c (nodeU_chart.symm w) = g6HP β R (c / w) := by
  rw [g6Km, if_neg (p1ce_chi_symm_ne hw), p1ce_sig_chi_symm hw, div_eq_mul_inv]

lemma g6Kp_pt2 (R : ℝ) : g6Kp β R (pt 2) = 0 := by
  rw [g6Kp, if_neg p1ce_pt2_ne, p1ce_chi_pt2, g6HQ_zero]

lemma g6Km_pt2 (R : ℝ) (c : ℂ) : g6Km β R c (pt 2) = 0 := if_pos rfl

lemma g6Km_neg (R : ℝ) (c : ℂ) : g6Km β R c (-pt 2) = 0 := by
  rw [g6Km, if_neg (Ne.symm p1ce_pt2_ne), nodeSa_sig_neg_pt2, mul_zero, g6HP_zero]

/-- The main reading vanishes off the region `‖φ‖ ≤ 2 e^{-πR}`. -/
lemma g6Kp_far (hβ : IsCutoff β) {R : ℝ} {y : S2}
    (hy : y = -pt 2 ∨ 2 * Real.exp (-Real.pi * R) < ‖φp y‖) : g6Kp β R y = 0 := by
  rcases hy with rfl | hy
  · exact if_pos rfl
  by_cases hy' : y = -pt 2
  · exact if_pos hy'
  rw [g6Kp, if_neg hy']
  refine g6HQ_far hβ ?_
  rw [g3_norm_chi hy']
  linarith

/-- **The main reading is smooth.** -/
theorem contMDiff_g6Kp (hβ : IsCutoff β) (R : ℝ) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (g6Kp β R) := by
  intro y
  by_cases hy : y = -pt 2
  · subst hy
    refine (contMDiffAt_const (c := (0 : E2))).congr_of_eventuallyEq ?_
    filter_upwards [(g3_isOpen_far (2 * Real.exp (-Real.pi * R))).mem_nhds
      (Or.inl rfl : (-pt 2 : S2) = -pt 2 ∨ _)] with y hy
    exact g6Kp_far hβ hy
  · have hsrc : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y => g6HQ β R (nodeU_chart y)) y :=
      (contDiff_g6HQ hβ R).contMDiff.contMDiffAt.comp y
        (contMDiffAt_holChart (-1) (by norm_num) hsrc)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [nodeU_chart.open_source.mem_nhds hsrc] with y' hy'
    exact if_neg ((nodeSa_mem_chi_source_iff y').1 hy')

/-- The ghost reading vanishes near `e₂`. -/
lemma g6Km_zero_near (hβ : IsCutoff β) (R : ℝ) {c : ℂ} (hc : c ≠ 0) :
    ∀ᶠ v in 𝓝 (pt 2 : S2), g6Km β R c v = 0 := by
  have hρ : 0 < ‖c‖ * Real.exp (Real.pi * R) := by positivity
  have h1 := (nodeU_chart.continuousAt p1ce_pt2_mem).eventually (Metric.ball_mem_nhds _ hρ)
  rw [p1ce_chi_pt2] at h1
  filter_upwards [h1, nodeU_chart.open_source.mem_nhds p1ce_pt2_mem] with v hv hvs
  by_cases hv2 : v = pt 2
  · rw [hv2]; exact g6Km_pt2 R c
  rw [g6Km, if_neg hv2]
  have hv' : v ≠ -pt 2 := (nodeSa_mem_chi_source_iff _).1 hvs
  have hχ0 : nodeU_chart v ≠ 0 := fun h => hv2 ((nodeSa_chi_eq_zero_iff hv').1 h)
  rw [nodeSa_sig_eq_inv hv' hv2]
  refine g6HP_far hβ ?_
  rw [dist_zero_right] at hv
  have hpos : 0 < ‖nodeU_chart v‖ := norm_pos_iff.2 hχ0
  rw [norm_mul, norm_inv, ← div_eq_mul_inv, le_div_iff₀ hpos]
  have e : Real.exp (-Real.pi * R) * Real.exp (Real.pi * R) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp (-Real.pi * R) * ‖nodeU_chart v‖
      ≤ Real.exp (-Real.pi * R) * (‖c‖ * Real.exp (Real.pi * R)) :=
        mul_le_mul_of_nonneg_left hv.le (Real.exp_pos _).le
    _ = ‖c‖ := by rw [mul_left_comm, e, mul_one]

/-- **The ghost reading is smooth.** -/
theorem contMDiff_g6Km (hβ : IsCutoff β) (R : ℝ) {c : ℂ} (hc : c ≠ 0) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (g6Km β R c) := by
  intro v
  by_cases hv : v = pt 2
  · subst hv
    exact (contMDiffAt_const (c := (0 : E2))).congr_of_eventuallyEq
      ((g6Km_zero_near hβ R hc).mono fun v hv => hv)
  · have hsrc : v ∈ sig.source := (mem_sig_source_iff v).2 hv
    have hs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun v => c * sig v) v :=
      ((contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun z : ℂ => c * z).contMDiff.contMDiffAt).comp
        v (contMDiffAt_holChart 1 (by norm_num) hsrc)
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun v => g6HP β R (c * sig v)) v :=
      (contDiff_g6HP hβ R).contMDiff.contMDiffAt.comp v hs
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [sig.open_source.mem_nhds hsrc] with v' hv'
    exact if_neg ((mem_sig_source_iff v').1 hv')

/-! ## 2. The section along the constant map -/

variable (β) in
/-- **The section `ζ` along the constant map `e₂` of `sphTree2`**: the main reading on the main
sphere, the ghost reading on the ghost sphere. -/
def g6Zeta (R : ℝ) (c : ℂ) : Section E2 sphTree2.X :=
  (Sum.elim (g6Kp β R) (g6Km β R c) : S2 ⊕ S2 → E2)

@[simp] lemma g6Zeta_inl (R : ℝ) (c : ℂ) (y : S2) :
    g6Zeta β R c (Sum.inl y : sphTree2.X.S) = g6Kp β R y := rfl

@[simp] lemma g6Zeta_inr (R : ℝ) (c : ℂ) (v : S2) :
    g6Zeta β R c (Sum.inr v : sphTree2.X.S) = g6Km β R c v := rfl

theorem contMDiff_g6Zeta (hβ : IsCutoff β) (R : ℝ) {c : ℂ} (hc : c ≠ 0) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (g6Zeta β R c) :=
  (contMDiff_g6Kp hβ R).sumElim (contMDiff_g6Km hβ R hc)

lemma g6Zeta_nodal (R : ℝ) (c : ℂ) {x : sphTree2.X.S} (hx : x ∈ sphTree2.X.nodalPts) :
    g6Zeta β R c x = 0 := by
  rw [p1nb_nodalPts] at hx
  rcases twoSpheres_nodal_cases hx with h | h
  · rw [h]; exact g6Kp_pt2 R
  · rw [h]; exact g6Km_pt2 R c

theorem isMatchingSection_g6Zeta (R : ℝ) (c : ℂ) :
    IsMatchingSection sphTree2.X (g6Zeta β R c) := fun x y hxy => by
  rw [g6Zeta_nodal R c ⟨_, hxy, Sym2.mem_mk_left x y⟩,
    g6Zeta_nodal R c ⟨_, hxy, Sym2.mem_mk_right x y⟩]

/-! ## 3. The glued map -/

variable (β) in
/-- **The section `Γ ζ` along the centre `ntCentre2`** at the gluing parameter `a`. -/
def g6Eta (a : ℂ) : Section E2 sphTree2.X :=
  ntLift ntCentre2 (g6Zeta β (glLength a) (nodeSa_c a))

lemma g6Eta_inl (a : ℂ) (y : S2) :
    g6Eta β a (Sum.inl y : sphTree2.X.S) =
      tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y (g6Kp β (glLength a) y) := by
  show tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (ntCentre2.fold (Sum.inl y : sphTree2.X.S))
    (ntCentre2.fold (Sum.inl y : sphTree2.X.S)) (g6Kp β (glLength a) y) = _
  rw [ntg4_fold_inl]

lemma g6Eta_inr (a : ℂ) (v : S2) :
    g6Eta β a (Sum.inr v : sphTree2.X.S) = g6Km β (glLength a) (nodeSa_c a) v := by
  exact ntGam_of_eq ntCentre2 (ntg4_fold_inr v) _

variable (β) in
/-- `Γ ζ` read as a section of `twoSpheres`. -/
def g6EtaT (a : ℂ) : Section E2 twoSpheres :=
  Sum.elim (fun y => tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y (g6Kp β (glLength a) y))
    (g6Km β (glLength a) (nodeSa_c a))

lemma g6Eta_eq (a : ℂ) : (g6Eta β a : Section E2 twoSpheres) = g6EtaT β a := by
  funext x
  rcases x with y | y
  · exact g6Eta_inl a y
  · exact g6Eta_inr a y

/-- The main value of `exp(Γ ζ)` in the chart at `e₂`. -/
lemma g6_main_val {a : ℂ} {y : S2} (hy : y ≠ -pt 2) (h1 : ‖φp y‖ < 1)
    (h2 : ‖g6Kp β (glLength a) y‖ < 1) :
    φp (p1NPre p1NLoc (g6EtaT β a) (Sum.inl y)) = φp y + g6Kp β (glLength a) y := by
  have hsrc : y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
    p1n_mem_source_pt2 ((nodeSa_mem_chi_source_iff y).2 hy)
  have hv : tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y
      (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y (g6Kp β (glLength a) y)) =
      g6Kp β (glLength a) y := by
    rw [tangentCoordChange_comp ⟨⟨hsrc, mem_extChartAt_source _⟩, hsrc⟩]
    exact tangentCoordChange_self hsrc
  have h := p1NLoc_affine.2 y (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y
    (g6Kp β (glLength a) y)) hsrc h1 (by rw [hv]; exact h2)
  simp only [p1NPre, p1NFold_inl, g6EtaT, Sum.elim_inl]
  rw [h.2.2, hv]

/-- The ghost value of `exp(Γ ζ)` in the chart at `e₂`. -/
lemma g6_ghost_val {a : ℂ} {v : S2} (h2 : ‖g6Km β (glLength a) (nodeSa_c a) v‖ < 1) :
    φp (p1NPre p1NLoc (g6EtaT β a) (Sum.inr v)) = g6Km β (glLength a) (nodeSa_c a) v := by
  have hsrc : (pt 2 : S2) ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := mem_extChartAt_source _
  have hself : ∀ w : E2, tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) w = w :=
    fun w => tangentCoordChange_self hsrc
  have h := p1NLoc_affine.2 (pt 2) (g6Km β (glLength a) (nodeSa_c a) v) hsrc
    (by rw [p1ng_phi_pt2, norm_zero]; norm_num) (by rw [hself]; exact h2)
  simp only [p1NPre, p1NFold_inr, g6EtaT, Sum.elim_inr]
  rw [h.2.2, p1ng_phi_pt2, zero_add, hself]

/-- **The glued map of `exp_{u₀}(Γ ζ)` is the identity** for `0 < |a| < 1/2`. -/
theorem g6_gl_idT (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    p1NGl β a (p1NPre p1NLoc (g6EtaT β a)) = id := by
  set R := glLength a with hR
  set c := nodeSa_c a with hcdef
  have hc : c ≠ 0 := nodeSa_c_ne_zero a
  funext y
  have hmain0 : g6Kp β R y = 0 → p1NPre p1NLoc (g6EtaT β a) (Sum.inl y) = y := fun h => by
    simp only [p1NPre, p1NFold_inl, g6EtaT, Sum.elim_inl]
    rw [← hR, h, map_zero]
    exact p1NLoc.ex_zero y
  unfold p1NGl
  split_ifs with h
  · refine hmain0 ?_
    rcases h with h | h
    · exact if_pos h
    · by_cases hy : y = -pt 2
      · exact if_pos hy
      rw [g6Kp, if_neg hy, g6HQ, h, g6Q_one, zero_smul]
  push Not at h
  obtain ⟨hy, hb⟩ := h
  have hsrc : y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
    p1n_mem_source_pt2 ((nodeSa_mem_chi_source_iff y).2 hy)
  have hG : nodeSec_G β a (fun x => φp (p1NPre p1NLoc (g6EtaT β a) x)) y = φp y := by
    unfold nodeSec_G
    rw [if_neg hy]
    split_ifs with hw0
    · have hy2 : y = pt 2 := by
        rw [← nodeSa_chi_symm_chi hy, hw0, nodeSa_chi_symm_zero]
      simp only [p1NPre, p1NFold_inr, g6EtaT, Sum.elim_inr]
      rw [g6Km_neg, hy2]
      exact congrArg _ (p1NLoc.ex_zero _)
    · have hw := g5_small_of_b_ne hβ ha0 ha hb
      have hφy : ‖φp y‖ < 1 := by rw [p1ng_norm_phi hy]; linarith
      have hgy : g6g (nodeU_chart y) = φp y := by rw [g6g, nodeSa_chi_symm_chi hy]
      have hKp : g6Kp β R y = g6HQ β R (nodeU_chart y) := if_neg hy
      have hKm : g6Km β R c (nodeU_chart.symm (c / nodeU_chart y)) =
          g6HP β R (nodeU_chart y) := by
        rw [g6Km_chi R c (div_ne_zero hc hw0), div_div_cancel₀ hc]
      have h1 : ‖g6Kp β R y‖ < 1 := by
        rw [hKp]; exact (norm_g6HQ_le hβ R _).trans_lt hw
      have h2 : ‖g6Km β R c (nodeU_chart.symm (c / nodeU_chart y))‖ < 1 := by
        rw [hKm]; exact (norm_g6HP_le R _).trans_lt hw
      beta_reduce
      rw [g6_main_val hy hφy h1, g6_ghost_val h2, hKp, hKm, g6HQ, g6HP, hgy]
      set b := nodeSec_b β (glLength a) (nodeU_chart y)
      have e := g6_glue_id b
      calc b • (φp y + g6Q b • φp y) + (1 - b) • g6P b • φp y
          = (b + b * g6Q b + (1 - b) * g6P b) • φp y := by module
        _ = φp y := by rw [e, one_smul]
  rw [hG]
  exact (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).left_inv hsrc

/-- **The glued map of `exp_{u₀}(Γ ζ)` is the identity** for `0 < |a| < 1/2`. -/
theorem g6_gl_id (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    p1NGl β a (p1NPre p1NLoc (g6Eta β a)) = id := by
  rw [g6Eta_eq]; exact g6_gl_idT hβ ha0 ha

end GWMemoir
