import GWMemoir.P1Zf14

/-!
# The smooth charts at every smooth map `S² → S²` of the class `[ℙ¹]`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1, 1.4, 1.5
(pp. 3–5), Definitions 3.6, 3.9 and Proposition 3.12 (pp. 66–70), for genus `0`, three marked
points and `Q = ℙ¹ = S²` with the radial local addition.

The domain `sphere3 = (S², j, (e₀, e₁, e₂))` is stable, so no point is added to the domain and no
transversal constraint is needed: the good uniformizing family centred at the stable map
`(sphere3, u)`, `u : S² → S²` smooth of the class `[ℙ¹]`, is

  `Ψ_u(η) = (sphere3, ex(u, η))`,  `η ∈ H^{3,δ₀}(S², u*TS²)`, `‖η‖ < R`,

with the marked points fixed at `e₀, e₁, e₂`, the trivial group, and all sections `η`; the
positions `u(eᵢ)` of the marked points in the target and the Möbius part move with `η`.  (The smooth
chart `Ψ_sm(p, ξ) = M_p ∘ ex_id(ξ)` of `GWMemoir.P1SmUnif` has the same fixed marked points, but
its target Möbius part `p` is a separate parameter and `ξ` vanishes at `e₀, e₁, e₂`.)  In this
form the parameter space of `Ψ_u` is the ball model at the centre `u` of `GWMemoir.P1GlGl4`.

**No smallness is needed**: the radius `R > 0` is arbitrary.  Since `ex(u(y), v)` lies in the open
hemisphere of `u(y)`, the map `ex(u, η)` is never antipodal to `u`, so it has the area of `u`
(`GWMemoir.p1zf_area_comp_eq_C1`).

* `P1hsCen`: a centre, i.e. a smooth map of the class `[ℙ¹]` with an atlas and weights;
  `p1hsAt`: a centre at every smooth map of the class `[ℙ¹]`;
* `p1hsU C x = ex(u, η_x)`; `p1hsU_continuous`, **`p1hsU_isHlocNear`** (class `H³_loc`),
  **`p1hsU_area`** (`∫ ex(u, η)*ω = ∫ u*ω`), **`p1hsU_class`**;
* **`p1hsStable`**: `(sphere3, ex(u, η))` as a stable map of class `(3, d)`, for every `η`;
  `p1hsStable_cls`: genus `0` and class `[ℙ¹]`; `p1hsStable_iso_iff`, `p1hs_haut`;
* `p1hsCat`, **`p1hsUnif`**: the uniformizer `{1} ⋉ B_R → p1hsCat`, `η ↦ Ψ_u(η)`, fully faithful,
  injective on objects, onto (Proposition 3.12).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The map `ex(u, η)` at a smooth centre -/

section Reg

variable (C : P1ggCentre)

/-- **The map `ex(u, η_x)`**, `x ∈ H^{3,δ₀}(S², u*TS²)` read through its continuous
representative. -/
def p1hsU (x : C.W 0) : sphere3.S → S2 := fun y =>
  ncM_localAddition.ex ⟨C.u y, p1g20Sec C x y⟩

lemma p1hsU_eq {x : C.W 0} {η : Section E2 sphere3} (hc : IsContSection C.u η)
    (hr : IsRep η x.1) (y : S2) : p1hsU C x y = ncM_localAddition.ex ⟨C.u y, η y⟩ := by
  unfold p1hsU; rw [p1g20Sec_eq hc hr]

lemma p1hsU_zero : p1hsU C 0 = C.u := by
  funext y
  unfold p1hsU
  rw [p1g20Sec_zero]
  exact p1sm_ex_zero _

theorem p1hsU_continuous (x : C.W 0) : Continuous (p1hsU C x) :=
  p1g10_continuous_ex C.hu.continuous (p1g20Sec_spec C x).1

/-- `ex(u, η)(y)` lies in the open hemisphere of `u(y)`. -/
lemma p1hsU_hemi (x : C.W 0) (y : S2) : p1hsU C x y ∈ ncM_hemi (C.u y) :=
  ncM_ex_mem_hemi _ _

/-- **`ex(u, η)` is of class `H³_loc` at every point.** -/
theorem p1hsU_isHlocNear (x : C.W 0) (y₀ : sphere3.S) :
    sphere3.IsHlocNear (E := E2) 3 (p1hsU C x) y₀ := by
  obtain ⟨hc, hr⟩ := p1g20Sec_spec C x
  set η := p1g20Sec C x with hη
  have hcont := p1hsU_continuous C x
  refine p1sr_isHlocNear_of sphere3 sphere3_chartsOnto hcont.continuousAt ?_
  rcases C.A.cover y₀ with ⟨i, p₁, hp₁, rfl⟩ | ⟨j, -⟩
  swap
  · exact (isEmpty_neck_of_nodes_empty rfl C.A).elim j
  set z := C.A.center i
  set ψ := extChartAt 𝓘(ℝ, E2) z
  set y₀ := sphere3.discPt z (C.A.ε i) p₁
  set x₀ := sphere3.place z (C.A.ε i) p₁ with hx₀
  set ψ' := extChartAt 𝓘(ℝ, E2) (p1hsU C x y₀)
  have hy : y₀ ∈ ψ.source := discPt_mem_source sphere3_chartsOnto _ _ _
  have hψy : ψ y₀ = x₀ := extChartAt_discPt sphere3_chartsOnto _ _ _
  have hy₀ : ψ.symm x₀ = y₀ := by rw [← hψy]; exact ψ.left_inv hy
  have hs : SobInvAt sobInv_LE2 3 (S2DegLin.s2C C.u z η) x₀ :=
    p1nz_disc_sobInvAt sphere3_chartsOnto C.hu C.hA C.δ C.h0 C.hmono hc hr i hp₁
  have hg := p1sr_sobInvAt_pair hs
  have hdom : x₀ ∈ S2DegLin.s2UDom C.u z :=
    S2DegLin.place_mem_s2UDom C.hA i (discD_sub_KP (mem_discD_of_core hp₁))
  -- the smooth map `T`
  set T : E2 × E2 → E2 := fun xc => ψ' (s2Ex (C.u z) (S2DegLin.s2U C.u z xc.1, xc.2)) with hT
  have hQ : ContMDiffOn 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2) ∞
      (fun xc : E2 × E2 => s2Ex (C.u z) (S2DegLin.s2U C.u z xc.1, xc.2))
      (S2DegLin.s2UDom C.u z ×ˢ univ) := fun xc hxc => by
    have h1 : ContDiffAt ℝ ∞ (fun xc : E2 × E2 => (S2DegLin.s2U C.u z xc.1, xc.2)) xc :=
      (ContDiffAt.comp (g := S2DegLin.s2U C.u z) xc ((S2DegLin.contDiffOn_s2U C.hu z).contDiffAt
        ((S2DegLin.isOpen_s2UDom C.hu.continuous z).mem_nhds hxc.1)) contDiffAt_fst).prodMk
        contDiffAt_snd
    exact (ContMDiffAt.comp (g := s2Ex (C.u z)) xc (contMDiff_s2Ex (C.u z) _)
      h1.contMDiffAt).contMDiffWithinAt
  have hOo : IsOpen (S2DegLin.s2UDom C.u z ×ˢ (univ : Set E2)) :=
    (S2DegLin.isOpen_s2UDom C.hu.continuous z).prod isOpen_univ
  set U : Set (E2 × E2) := (S2DegLin.s2UDom C.u z ×ˢ univ) ∩
    (fun xc => s2Ex (C.u z) (S2DegLin.s2U C.u z xc.1, xc.2)) ⁻¹' ψ'.source with hU
  have hUo : IsOpen U :=
    hQ.continuousOn.isOpen_inter_preimage hOo (isOpen_extChartAt_source _)
  have hgU : (x₀, S2DegLin.s2C C.u z η x₀) ∈ U := by
    refine ⟨⟨hdom, mem_univ _⟩, ?_⟩
    change s2Ex (C.u z) (S2DegLin.s2U C.u z x₀, S2DegLin.s2C C.u z η x₀) ∈ ψ'.source
    have e : s2Ex (C.u z) (S2DegLin.s2U C.u z x₀, S2DegLin.s2C C.u z η x₀) = p1hsU C x y₀ :=
      (S2DegLin.s2Ex_s2C η hdom).trans (congrArg (p1hsU C x) hy₀)
    rw [e]
    exact mem_extChartAt_source _
  have hTs : ∀ xc ∈ U, ContDiffAt ℝ ∞ T xc := fun xc hxc => by
    have h1 := (hQ xc hxc.1).contMDiffAt (hOo.mem_nhds hxc.1)
    exact contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E2)) (n := ∞)
      (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hxc.2)).comp xc h1)
  have hcomp := nodeQH_sobInvAt_comp (by norm_num) hg hUo hgU hTs
  -- back to the chart at `y₀`
  have hφ : ∀ x ∈ (chartAt E2 z).source,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 z) x := fun x hx =>
    (contMDiffOn_chart (I := 𝓘(ℝ, E2)) (x := z)).contMDiffAt
      ((chartAt E2 z).open_source.mem_nhds hx)
  have hφs : ∀ w ∈ (chartAt E2 z).target,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 z).symm w := fun w hw =>
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (x := z)).contMDiffAt
      ((chartAt E2 z).open_target.mem_nhds hw)
  have hys : y₀ ∈ (chartAt E2 z).source := by rwa [← extChartAt_source (I := 𝓘(ℝ, E2))]
  refine (sobInvHloc_iff_chart sobInv_LE2 (chartAt E2 z) hφ hφs hys _).2 ?_
  have e1 : (⇑(chartAt E2 z) : S2 → E2) = ⇑ψ := by simp [ψ]
  have e2 : (⇑(chartAt E2 z).symm : E2 → S2) = ⇑ψ.symm := by simp [ψ]
  rw [e1, e2, hψy]
  refine hcomp.congr ?_
  filter_upwards [(S2DegLin.isOpen_s2UDom C.hu.continuous z).mem_nhds hdom] with v hv
  exact congrArg ψ' (S2DegLin.s2Ex_s2C η hv)

/-- `ex(u, η)` is of class `C¹`. -/
theorem p1hsU_contMDiffAt (x : C.W 0) (y : sphere3.S) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (p1hsU C x) y :=
  p1so_contMDiffAt_of_isHlocNear sphere3 le_rfl (p1hsU_continuous C x) (p1hsU_isHlocNear C x y)

/-- A point of the open hemisphere of `b` is not `-b`. -/
lemma p1hs_hemi_ne {a b : S2} (h : a ∈ ncM_hemi b) : a ≠ -b := fun e => by
  have h1 : 0 < inner ℝ (b : E3) (a : E3) := h
  rw [e, coe_neg_sphere, inner_neg_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere] at h1
  norm_num at h1

/-- **`C¹` maps with `w(y)` in the open hemisphere of `h(y)` have the same area.** -/
theorem p1hs_area_hemi {w h : sphere3.S → S2} (hw : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 w)
    (hh : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 h) (hne : ∀ y, w y ∈ ncM_hemi (h y)) (y : sphere3.S) :
    sphere3.area omS2 w y = sphere3.area omS2 h y :=
  p1zf_area_comp_eq_C1 (X := sphere3) (M := id) contMDiff_id injective_id y (fun z _ => hw z)
    (fun z _ => hh z) fun z _ => p1hs_hemi_ne (hne z)

/-- **`C¹` maps with `w(y)` in the open hemisphere of `h(y)` have the same class.** -/
theorem p1hs_class_hemi {w h : sphere3.S → S2} (hw : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 w)
    (hh : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 h) (hne : ∀ y, w y ∈ ncM_hemi (h y)) :
    P1soClass sphere3 w ↔ P1soClass sphere3 h := by
  unfold P1soClass
  simp only [p1hs_area_hemi hw hh hne]

/-- **The area of `ex(u, η)` is that of `u`**, for every section `η`. -/
theorem p1hsU_area (x : C.W 0) (y : sphere3.S) :
    sphere3.area omS2 (p1hsU C x) y = sphere3.area omS2 C.u y :=
  p1hs_area_hemi (p1hsU_contMDiffAt C x) (C.hu.of_le (by simp)) (p1hsU_hemi C x) y

/-- **The class of `ex(u, η)` is that of `u`**, for every section `η`. -/
theorem p1hsU_class (x : C.W 0) : P1soClass sphere3 (p1hsU C x) ↔ P1soClass sphere3 C.u :=
  p1hs_class_hemi (p1hsU_contMDiffAt C x) (C.hu.of_le (by simp)) (p1hsU_hemi C x)

/-- `x ↦ ex(u, η_x)` is injective. -/
theorem p1hsU_injective : Injective (p1hsU C) := fun x x' h => by
  have hη : p1g20Sec C x = p1g20Sec C x' := funext fun y => p1sm_ex_inj _ (congrFun h y)
  have hr := (p1g20Sec_spec C x).2
  rw [hη] at hr
  exact Subtype.ext (secRep_unique hr (p1g20Sec_spec C x').2)

end Reg

/-! ## 2. The centres and the stable maps -/

/-- All points of `sphere3` lie in one component. -/
lemma p1hs_conn (a b : sphere3.S) : connectedComponent a = connectedComponent b := by
  have : PreconnectedSpace sphere3.S := inferInstanceAs (PreconnectedSpace S2)
  rw [PreconnectedSpace.connectedComponent_eq_univ, PreconnectedSpace.connectedComponent_eq_univ]

/-- **The class `[ℙ¹]` on `sphere3`**: the area is that of `S²`. -/
lemma p1hs_class_iff {u : sphere3.S → S2} (y : sphere3.S) :
    P1soClass sphere3 u ↔ sphere3.area omS2 u y = p1soA := by
  have : Subsingleton (ConnectedComponents sphere3.S) := ⟨fun a b => by
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
    exact ConnectedComponents.coe_eq_coe.2 (p1hs_conn a b)⟩
  have e : ∑ᶠ D : ConnectedComponents sphere3.S, sphere3.area omS2 u D.out =
      sphere3.area omS2 u y := by
    rw [finsum_eq_single _ (ConnectedComponents.mk y)
      fun D hD => absurd (Subsingleton.elim _ _) hD]
    exact p1so_area_congr_comp (p1hs_conn _ _)
  unfold P1soClass
  rw [e]

lemma p1hs_class_id : P1soClass sphere3 ncMU := (p1hs_class_iff (pt 0)).2 rfl

/-- A map of the class `[ℙ¹]` on `sphere3` has the area of `S²`. -/
lemma p1hs_area_of_class {u : sphere3.S → S2} (h : P1soClass sphere3 u) (y : sphere3.S) :
    sphere3.area omS2 u y = p1soA := (p1hs_class_iff y).1 h

/-- **Atlases with discs of small image**: for neighbourhoods `N z` of `u(z)`, a continuous `u` has
an atlas whose discs `r² ≤ 3/16` are mapped by `u` into the charts and into `N (centre)`. -/
theorem p1hs_exists_atlas (u : sphere3.S → S2) (hu : Continuous u) (N : S2 → Set S2)
    (hN : ∀ z, N z ∈ 𝓝 (u z)) : ∃ A : SectionAtlas (E := E2) sphere3 u, DiscsInCharts A ∧
      ∀ i, ∀ p ∈ KP, u (sphere3.discPt (A.center i) (A.ε i) p) ∈ N (A.center i) := by
  have hW : ∀ z : sphere3.S, ∃ ε > 0, ∀ w ∈ Metric.ball (extChartAt 𝓘(ℝ, E2) z z) ε,
      w ∈ (extChartAt 𝓘(ℝ, E2) z).target ∧
        u ((extChartAt 𝓘(ℝ, E2) z).symm w) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source ∩ N z := by
    intro z
    have h1 : (extChartAt 𝓘(ℝ, E2) z).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z) :=
      extChartAt_target_mem_nhds z
    have h2 : (fun w => u ((extChartAt 𝓘(ℝ, E2) z).symm w)) ⁻¹'
        ((extChartAt 𝓘(ℝ, E2) (u z)).source ∩ N z)
        ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z) := by
      have hc : ContinuousAt (fun w => u ((extChartAt 𝓘(ℝ, E2) z).symm w))
          (extChartAt 𝓘(ℝ, E2) z z) :=
        hu.continuousAt.comp (continuousAt_extChartAt_symm z)
      refine hc.preimage_mem_nhds ?_
      rw [extChartAt_to_inv]
      exact inter_mem (extChartAt_source_mem_nhds (u z)) (hN z)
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
  refine ⟨{
    nd := t.card
    center := fun i => (t.equivFin.symm i).1
    ε := fun i => ε (t.equivFin.symm i).1
    ε_pos := fun i => hε _
    disc_chart := fun i p hp => ⟨(hball _ _ (hplace _ p (by linarith))).1,
      (hball _ _ (hplace _ p (by linarith))).2.1⟩
    disc_avoid := fun i p _ q hq => by exact absurd hq (notMem_empty q)
    nn := 0
    node := Fin.elim0
    hol := Fin.elim0
    s0 := Fin.elim0
    isHol := fun j => j.elim0
    neck_chart := fun j => j.elim0
    node_nodal := fun j => j.elim0
    nodal_node := fun q hq => by exact absurd hq (notMem_empty q)
    cover := fun y => Or.inl ?_ }, fun i p hp => (hball _ _ (hplace _ p (by
      simp only [KP, mem_ofPred_eq] at hp; linarith))).2.1, fun i p hp => (hball _ _ (hplace _ p (by
      simp only [KP, mem_ofPred_eq] at hp; linarith))).2.2⟩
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

/-- **A centre of the smooth stratum**: a smooth map `u : S² → S²` of the class `[ℙ¹]`, with weights
and an atlas of `u` whose discs `r² ≤ 3/16` are mapped by `u` into the charts, and into the open
hemispheres of the images of their centres. -/
structure P1hsCen where
  C : P1ggCentre
  cls : P1soClass sphere3 C.u
  hem : ∀ i, ∀ p ∈ KP, C.u (sphere3.discPt (C.A.center i) (C.A.ε i) p) ∈
    ncM_hemi (C.u (C.A.center i))

lemma p1hs_exists_hem {u : sphere3.S → S2} (hu : Continuous u) :
    ∃ A : SectionAtlas (E := E2) sphere3 u, DiscsInCharts A ∧
      ∀ i, ∀ p ∈ KP, u (sphere3.discPt (A.center i) (A.ε i) p) ∈ ncM_hemi (u (A.center i)) :=
  p1hs_exists_atlas u hu (fun z => ncM_hemi (u z)) fun z => by
    refine (isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)).mem_nhds ?_
    change 0 < inner ℝ (u z : E3) (u z : E3)
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    norm_num

/-- **A centre at every smooth map of the class `[ℙ¹]`.** -/
def p1hsAt {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hcl : P1soClass sphere3 u) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) : P1hsCen where
  C :=
    { u := u
      hu := hu
      A := (p1hs_exists_hem hu.continuous).choose
      hA := (p1hs_exists_hem hu.continuous).choose_spec.1
      δ := δ
      h0 := h0
      hmono := hmono }
  cls := hcl
  hem := (p1hs_exists_hem hu.continuous).choose_spec.2

section Stable

variable (K : P1hsCen) (d : ℝ)

/-- **`(sphere3, ex(u, η))` as a stable map of class `(3, d)`**, for every section `η` of class
`(3, δ₀)`, of any size. -/
def p1hsStable (x : K.C.W 0) : StableMap omS2 3 3 d where
  dom := sphere3
  u := p1hsU K.C x
  continuous := p1hsU_continuous K.C x
  nodal q hq := absurd hq (Set.notMem_empty q)
  regular y _ := p1hsU_isHlocNear K.C x y
  matching _ _ h := absurd h (Set.notMem_empty _)
  area_nonneg y := by
    rw [p1hsU_area, p1hs_area_of_class K.cls]; exact p1soA_pos.le
  stable y h := absurd h (sphere3_not_unstable y)

/-- **The maps of the chart have genus `0` and the class `[ℙ¹]`.** -/
theorem p1hsStable_cls (x : K.C.W 0) :
    (p1hsStable K d x).dom.arithGenus = 0 ∧ P1soClass (p1hsStable K d x).dom (p1hsStable K d x).u :=
  ⟨p1zf_genus_one pt pt_injective, (p1hsU_class K.C x).2 K.cls⟩

variable {K d}

/-- **Two maps on `sphere3` are isomorphic iff they are equal**, for two centres. -/
theorem p1hsStable_iso_iff {K' : P1hsCen} {x : K.C.W 0} {x' : K'.C.W 0} :
    Nonempty (StableMap.Iso (p1hsStable K d x) (p1hsStable K' d x')) ↔
      p1hsU K.C x = p1hsU K'.C x' := by
  constructor
  · rintro ⟨f⟩
    funext y
    have h := f.comm y
    rw [show f.φ.φ y = y from p1sm_sphere3_iso_apply f.φ y] at h
    exact h.symm
  · intro h
    exact ⟨⟨NodalSurface.Iso.refl sphere3, fun y => (congrFun h y).symm⟩⟩

/-- Two isomorphisms of maps on `sphere3` are equal. -/
theorem p1hsStable_iso_eq {K' : P1hsCen} {x : K.C.W 0} {x' : K'.C.W 0}
    (f g : (p1hsStable K d x).Iso (p1hsStable K' d x')) : f = g :=
  StableMap.Iso.ext fun z =>
    (p1sm_sphere3_iso_apply f.φ (@id S2 z)).trans (p1sm_sphere3_iso_apply g.φ (@id S2 z)).symm

theorem p1hsStable_of_iso {x x' : K.C.W 0}
    (f : (p1hsStable K d x).Iso (p1hsStable K d x')) : x = x' :=
  p1hsU_injective K.C (p1hsStable_iso_iff.1 ⟨f⟩)

/-- **The object is represented in the model at its centre** (`GWMemoir.p1ggcRep`). -/
theorem p1hs_rep {R : ℝ} (z : p1ggcO K.C.W R) : p1ggcRep K.C R (p1hsStable K d z.down.1) z :=
  ⟨⟨_, p1g20Sec_spec K.C z.down.1⟩, NodalSurface.Iso.refl sphere3, fun _ hc hr y =>
    (p1hsU_eq K.C hc hr y).symm⟩

/-- **A stable map represented in the model at a centre is isomorphic to the object there.** -/
theorem p1hs_iso_of_rep {R : ℝ} {α : StableMap omS2 3 3 d} {z : p1ggcO K.C.W R}
    (h : p1ggcRep K.C R α z) : Nonempty (StableMap.Iso α (p1hsStable K d z.down.1)) :=
  p1ggc_rep_iso R α _ z h (p1hs_rep z)

end Stable

/-! ## 3. The category and the uniformizer -/

section Cat

variable (K : P1hsCen) (R d : ℝ)

/-- **`Ψ_u(η) = (sphere3, ex(u, η))`** on `‖η‖ < R`. -/
def p1hsMap (z : p1ggcO K.C.W R) : StableMap omS2 3 3 d := p1hsStable K d z.down.1

/-- The stable maps `Ψ_u(η)`, `‖η‖ < R`. -/
def p1hsOb : Set (StableMap omS2 3 3 d) := range (p1hsMap K R d)

/-- **Every map of the chart has only the identity as automorphism.** -/
theorem p1hs_haut : ∀ α ∈ p1hsOb K R d, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := by
  rintro _ ⟨z, rfl⟩ g
  exact p1hsStable_iso_eq _ _

lemma p1hsOb_fin : ∀ α ∈ p1hsOb K R d, ∀ β ∈ p1hsOb K R d, Finite (StableMap.Iso α β) := by
  rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩
  have : Subsingleton ((p1hsMap K R d z).Iso (p1hsMap K R d z')) := ⟨p1hsStable_iso_eq⟩
  exact Finite.of_subsingleton

/-- **The full subcategory of the stable maps `Ψ_u(η)`**, `‖η‖ < R`. -/
abbrev p1hsCat : GroupoidalCategory.{1} := gwSub (p1hsOb K R d) (p1hsOb_fin K R d)

/-- The object `Ψ_u(η)`. -/
def p1hsObj (z : p1ggcO K.C.W R) : (p1hsCat K R d).Obj := ⟨p1hsMap K R d z, z, rfl⟩

variable {K R d}

theorem p1hsObj_injective : Injective (p1hsObj K R d) := by
  intro z z' h
  have h1 : p1hsMap K R d z = p1hsMap K R d z' := congrArg Subtype.val h
  have f : (p1hsMap K R d z).Iso (p1hsMap K R d z') := h1 ▸ StableMap.Iso.refl _
  exact ULift.ext _ _ (Subtype.ext (p1hsStable_of_iso f))

/-- **Every morphism of `p1hsCat` is a unit.** -/
theorem p1hsCat_mor_eq_unit (φ : (p1hsCat K R d).Mor) :
    φ = (p1hsCat K R d).toGroupoidStr.unit ((p1hsCat K R d).toGroupoidStr.src φ) := by
  obtain ⟨⟨α, β, f⟩, hα, hβ⟩ := φ
  obtain ⟨z, hz⟩ := hα
  obtain ⟨z', hz'⟩ := hβ
  change p1hsMap K R d z = α at hz
  change p1hsMap K R d z' = β at hz'
  subst hz
  have hb : β = p1hsMap K R d z := by
    subst hz'
    have hzz : z' = z := (ULift.ext _ _ (Subtype.ext (p1hsStable_of_iso f))).symm
    rw [hzz]
  subst hb
  have hf : f = StableMap.Iso.refl _ := p1hsStable_iso_eq _ _
  subst hf
  rfl

theorem p1hsCat_src_eq_tgt (φ : (p1hsCat K R d).Mor) :
    (p1hsCat K R d).toGroupoidStr.src φ = (p1hsCat K R d).toGroupoidStr.tgt φ := by
  conv_rhs => rw [p1hsCat_mor_eq_unit φ]
  exact ((p1hsCat K R d).toGroupoidStr.tgt_unit _).symm

end Cat

section Unif

variable (K : P1hsCen) {R : ℝ} (hR : 0 < R) (d : ℝ)

/-- The trivial action of `{1}` on `B_R`. -/
@[instance_reducible] def p1hsAct : MulAction PUnit.{2} (p1ggcO K.C.W R) where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

local notation "𝒞" => p1hsCat K R d

/-- The functor `{1} ⋉ B_R → p1hsCat`, `η ↦ Ψ_u(η)`, every morphism to a unit. -/
def p1hsFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} (p1ggcO K.C.W R) _ (p1hsAct K))
    (𝒞).toGroupoidStr :=
  letI := p1hsAct K (R := R)
  { obj := fun z => p1hsObj K R d z
    mor := fun p => (𝒞).toGroupoidStr.unit (p1hsObj K R d p.2)
    src_mor := fun _ => (𝒞).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (𝒞).toGroupoidStr.tgt_unit _
    mor_comp := fun x y h => by
      have h' : x.2 = y.2 := h
      change (𝒞).toGroupoidStr.unit (p1hsObj K R d y.2) =
        (𝒞).toGroupoidStr.comp ((𝒞).toGroupoidStr.unit (p1hsObj K R d x.2))
          ((𝒞).toGroupoidStr.unit (p1hsObj K R d y.2))
      rw [h']
      exact ((𝒞).toGroupoidStr.unit_comp_of_eq ((𝒞).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

/-- **The good uniformizing family at a smooth map `u : S² → S²` of the class `[ℙ¹]`**
(Definitions 3.6, 3.9, Proposition 3.12): `O = {η ∈ H^{3,δ₀}(S², u*TS²) : ‖η‖ < R}`, `G = {1}`,
`Ψ_u(η) = (sphere3, ex(u, η))`; fully faithful and injective on objects.  Every `R > 0` is
allowed. -/
def p1hsUnif : (𝒞).Uniformizer where
  O := p1ggcO K.C.W R
  P := p1ggcPoly K.C.W hR
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := p1hsAct K
  smooth_smul _ := (p1ggcPoly K.C.W hR).isScSmoothMap_id
  functor := p1hsFunctor K d
  injective_obj z z' h := p1hsObj_injective h
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun z z' φ hs ht => ?_
    have hz : z = z' := p1hsObj_injective (hs.symm.trans ((p1hsCat_src_eq_tgt φ).trans ht))
    subst hz
    refine ⟨(PUnit.unit, z), rfl, rfl, ?_⟩
    change (𝒞).toGroupoidStr.unit (p1hsObj K R d z) = φ
    rw [p1hsCat_mor_eq_unit φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem p1hsUnif_obj (z : p1ggcO K.C.W R) :
    ((p1hsUnif K hR d).obj z).1 = p1hsStable K d z.down.1 := rfl

/-- At `η = 0` the object is the centre `(sphere3, u)`. -/
theorem p1hsUnif_centre :
    ((p1hsUnif K hR d).obj (ULift.up ⟨0, mem_ball_self hR⟩ : p1ggcO K.C.W R)).1.u = K.C.u :=
  p1hsU_zero K.C

/-- **Every object of `p1hsCat` is in the image of `p1hsUnif`.** -/
theorem p1hsUnif_surjective (a : (𝒞).Obj) :
    ∃ z : (p1hsUnif K hR d).O, (p1hsUnif K hR d).obj z = a := by
  obtain ⟨_, z, rfl⟩ := a
  exact ⟨z, rfl⟩

instance p1hsUnif_subsingleton : Subsingleton (p1hsUnif K hR d).G :=
  inferInstanceAs (Subsingleton PUnit)

end Unif

/-- **Witness**: `u = id` is a smooth map of the class `[ℙ¹]`. -/
def p1hsStd (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) : P1hsCen :=
  p1hsAt contMDiff_ncMU p1hs_class_id δ h0 hmono

end GWMemoir
