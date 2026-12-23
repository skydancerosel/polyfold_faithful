import GWMemoir.P1WId15

/-!
# The class of forms and isomorphisms of noded surfaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.1–1.2 (pp. 3–8).

* `p1wi_formHloc_iff`: for a form which is continuous near `x`, the class `H²_loc` of the library
  is the class `SobInvHloc` of its reading in charts;
* `p1wi_formAt_iso`: the reading of the pull-back `ξ ∘ Tf` in charts;
* `p1wi_formNear_iso`: the class `(2, δ)` at a nodal point is invariant under isomorphisms;
* **`P1WiClass.pull`**: `ξ ↦ ξ ∘ Tf` preserves the forms of class `(2, δ)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-- The transition function `β`. -/
local notation "β" => Real.smoothTransition

variable {m : ℕ} {X Y : NodalSurface m}

/-! ## 1. The class in charts -/

/-- The chart at `x` as a parametrization. -/
lemma p1wi_par_chartG (x : X.S) : P1WiPar (extChartAt 𝓘(ℝ, E2) x).symm (extChartAt 𝓘(ℝ, E2) x)
    (extChartAt 𝓘(ℝ, E2) x x) := by
  have ht : ∀ᶠ v in 𝓝 (extChartAt 𝓘(ℝ, E2) x x), v ∈ (extChartAt 𝓘(ℝ, E2) x).target :=
    (isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)
  have hs : ∀ᶠ y in 𝓝 ((extChartAt 𝓘(ℝ, E2) x).symm (extChartAt 𝓘(ℝ, E2) x x)),
      y ∈ (extChartAt 𝓘(ℝ, E2) x).source := by
    rw [extChartAt_to_inv]; exact extChartAt_source_mem_nhds x
  refine ⟨ht.mono fun v hv => ?_, hs.mono fun y hy => ?_, ht.mono fun v hv => ?_,
    hs.mono fun y hy => (extChartAt 𝓘(ℝ, E2) x).left_inv hy⟩
  · exact (contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds hv)
  · rw [extChartAt_source] at hy
    exact contMDiffAt_extChartAt' hy
  · exact (extChartAt 𝓘(ℝ, E2) x).right_inv hv

variable {u : X.S → S2} {ξ : Form E2 X}

/-- **The class `H²_loc` of a continuous form** in charts. -/
theorem p1wi_formHloc_iff {x : X.S} (hu : ContinuousAt u x)
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt (formAt u x ξ) y) :
    X.IsFormHlocNear 2 u ξ x ↔ SobInvHloc 2 (formAt u x ξ) x := by
  set ψ := extChartAt 𝓘(ℝ, E2) x with hψ
  have hsy : ψ.symm (ψ x) = x := ψ.left_inv (mem_extChartAt_source x)
  have hcs : Tendsto ψ.symm (𝓝 (ψ x)) (𝓝 x) := by
    have := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E2)) x).tendsto
    rwa [hsy] at this
  have hsrc : ∀ᶠ y in 𝓝 x, u y ∈ (extChartAt 𝓘(ℝ, E2) (u x)).source :=
    hu.preimage_mem_nhds (extChartAt_source_mem_nhds (u x))
  have htg : ∀ᶠ v in 𝓝 (ψ x), v ∈ ψ.target :=
    (isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)
  constructor
  · rintro ⟨ε, hε, -, hH⟩
    have hcc : ∀ᶠ v in 𝓝 (ψ x), ContinuousAt (formAt u x ξ ∘ ψ.symm) v := by
      filter_upwards [hcs.eventually hc, htg] with v h1 h2
      exact ContinuousAt.comp h1 (continuousAt_extChartAt_symm'' h2)
    have h2 : ∀ i : Fin 2, SobInvAt sobInv_LE2 2
        (fun v => (formAt u x ξ ∘ ψ.symm) v (EuclideanSpace.single i 1)) (ψ x) := fun i =>
      p1wi_of_memH' (hcc.mono fun v hv => hv.clm_apply continuousAt_const) hε fun ℓ => hH i ℓ
    have h3 := (gwIsoIR_sobInvAt_clm (h2 0)
      (ContinuousLinearMap.smulRightL ℝ E2 E2 (EuclideanSpace.proj 0))).add
      (gwIsoIR_sobInvAt_clm (h2 1) (ContinuousLinearMap.smulRightL ℝ E2 E2 (EuclideanSpace.proj 1)))
    refine h3.congr (Eventually.of_forall fun v => ContinuousLinearMap.ext fun w => ?_)
    conv_rhs => rw [← single_add_single_eq w, single_eq_smul 0 (w 0), single_eq_smul 1 (w 1),
      map_add, map_smul, map_smul]
    rfl
  · intro h
    have hpl : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8 →
        X.place x ε p ∈ ψ.target ∧ u (ψ.symm (X.place x ε p)) ∈
          (extChartAt 𝓘(ℝ, E2) (u x)).source := by
      obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff.1 (htg.and (hcs.eventually hsrc))
      have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < r / 4 :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
      filter_upwards [this, self_mem_nhdsWithin] with ε hε hε0 p hp
      have hε0 : 0 < ε := hε0
      refine hrs ?_
      obtain ⟨h1, h2⟩ := sobInv_K_bdd (p := p) (show _ ≤ (1 / 8 : ℝ) from hp.le)
      rw [dist_eq_norm]
      change ‖ψ x + ε • (EuclideanSpace.single 0 p.1 + EuclideanSpace.single 1 (p.2 - 1/2)) -
        ψ x‖ < r
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
      have h3 : ‖(EuclideanSpace.single 0 p.1 + EuclideanSpace.single 1 (p.2 - 1/2) : E2)‖ ≤
          |p.1| + |p.2 - 1/2| := by
        refine (norm_add_le _ _).trans ?_
        simp
      nlinarith [norm_nonneg
        (EuclideanSpace.single 0 p.1 + EuclideanSpace.single 1 (p.2 - 1/2) : E2)]
    obtain ⟨ε, ⟨hg, hpl⟩, hε⟩ := ((h.2.and hpl).and self_mem_nhdsWithin).exists
    exact ⟨ε, hε, hpl, fun i ℓ =>
      (hg (ℓ.comp (ContinuousLinearMap.apply ℝ E2 (EuclideanSpace.single i 1)))).memH⟩

/-- The reading of a form with another centre. -/
lemma p1wi_formAt_center {x y y' : X.S} (h1 : y' ∈ (extChartAt 𝓘(ℝ, E2) x).source)
    (h2 : y' ∈ (extChartAt 𝓘(ℝ, E2) y).source) (h3 : u y' ∈ (extChartAt 𝓘(ℝ, E2) (u x)).source)
    (h4 : u y' ∈ (extChartAt 𝓘(ℝ, E2) (u y)).source) :
    formAt u x ξ y' = (tangentCoordChange 𝓘(ℝ, E2) (u y) (u x) (u y')).comp
      ((formAt u y ξ y').comp (tangentCoordChange 𝓘(ℝ, E2) x y y')) := by
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [formAt, ContinuousLinearMap.comp_apply]
  rw [tangentCoordChange_comp ⟨⟨h1, h2⟩, mem_extChartAt_source _⟩,
    tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, h4⟩, h3⟩]

/-- **Continuity does not depend on the centre.** -/
lemma p1wi_formAt_cont {x y : X.S} (hu : ContinuousAt u y)
    (h1 : y ∈ (extChartAt 𝓘(ℝ, E2) x).source) (h3 : u y ∈ (extChartAt 𝓘(ℝ, E2) (u x)).source)
    (hc : ContinuousAt (formAt u y ξ) y) : ContinuousAt (formAt u x ξ) y := by
  have e1 : ∀ᶠ y' in 𝓝 y, y' ∈ (extChartAt 𝓘(ℝ, E2) x).source :=
    (isOpen_extChartAt_source x).mem_nhds h1
  have e2 : ∀ᶠ y' in 𝓝 y, y' ∈ (extChartAt 𝓘(ℝ, E2) y).source := extChartAt_source_mem_nhds y
  have e3 : ∀ᶠ y' in 𝓝 y, u y' ∈ (extChartAt 𝓘(ℝ, E2) (u x)).source :=
    hu.preimage_mem_nhds ((isOpen_extChartAt_source (u x)).mem_nhds h3)
  have e4 : ∀ᶠ y' in 𝓝 y, u y' ∈ (extChartAt 𝓘(ℝ, E2) (u y)).source :=
    hu.preimage_mem_nhds (extChartAt_source_mem_nhds (u y))
  have k1 : ContinuousAt (tangentCoordChange 𝓘(ℝ, E2) x y) y :=
    (continuousOn_tangentCoordChange x y).continuousAt (inter_mem e1 e2)
  have k2 : ContinuousAt (tangentCoordChange 𝓘(ℝ, E2) (u y) (u x)) (u y) :=
    (continuousOn_tangentCoordChange (u y) (u x)).continuousAt
      (inter_mem (extChartAt_source_mem_nhds (u y)) ((isOpen_extChartAt_source (u x)).mem_nhds h3))
  refine ContinuousAt.congr ((ContinuousAt.comp (g := tangentCoordChange 𝓘(ℝ, E2) (u y) (u x))
    k2 hu).clm_comp (hc.clm_comp k1)) ?_
  filter_upwards [e1, e2, e3, e4] with y' h5 h6 h7 h8
  exact (p1wi_formAt_center h5 h6 h7 h8).symm

/-- Continuity near a point, from continuity at each point. -/
lemma p1wi_formAt_near (hu : Continuous u) {x : X.S}
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt (formAt u y ξ) y) :
    ∀ᶠ y in 𝓝 x, ContinuousAt (formAt u x ξ) y := by
  filter_upwards [hc, extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) x,
    hu.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) (u x))]
    with y h1 h2 h3
  exact p1wi_formAt_cont hu.continuousAt h2 h3 h1

/-! ## 2. Isomorphisms -/

variable (f : X.Iso Y) {v : Y.S → S2} {ζ : Form E2 Y}

lemma p1wi_nodal_iso (x : X.S) : f.φ x ∈ Y.nodalPts ↔ x ∈ X.nodalPts := by
  constructor
  · rintro ⟨q, hq, hx⟩
    rw [← f.nodes] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨a, ha, hfa⟩ := Sym2.mem_map.1 hx
    exact ⟨p, hp, f.φ.injective hfa ▸ ha⟩
  · rintro ⟨p, hp, hx⟩
    exact ⟨Sym2.map f.φ p, by rw [← f.nodes]; exact mem_image_of_mem _ hp,
      Sym2.mem_map.2 ⟨x, hx, rfl⟩⟩

/-- The isomorphism in charts. -/
def p1wiFc (x : X.S) (a : E2) : E2 :=
  extChartAt 𝓘(ℝ, E2) (f.φ x) (f.φ ((extChartAt 𝓘(ℝ, E2) x).symm a))

/-- **The pull-back in charts.** -/
lemma p1wi_formAt_iso {x : X.S} {a : E2} (ha : a ∈ (extChartAt 𝓘(ℝ, E2) x).target)
    (hf : f.φ ((extChartAt 𝓘(ℝ, E2) x).symm a) ∈ (extChartAt 𝓘(ℝ, E2) (f.φ x)).source) :
    formAt (v ∘ f.φ) x (f.pullbackForm ζ) ((extChartAt 𝓘(ℝ, E2) x).symm a) =
      (formAt v (f.φ x) ζ (f.φ ((extChartAt 𝓘(ℝ, E2) x).symm a))).comp
        (fderiv ℝ (p1wiFc f x) a) := by
  set ψ := extChartAt 𝓘(ℝ, E2) x with hψ
  set y := ψ.symm a with hy
  have hys : y ∈ ψ.source := ψ.map_target ha
  have hs : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ.symm a :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds ha)).mdifferentiableAt (by simp)
  have hya : ψ y = a := ψ.right_inv ha
  refine ContinuousLinearMap.ext fun w => ?_
  -- the derivative of the inverse chart
  have h1 : tangentCoordChange 𝓘(ℝ, E2) x y y w = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ.symm a w := by
    have h2 := tcc_mfderivN hs y (mem_extChartAt_source y) w
    have h2 := (tangentCoordChange_self (I := 𝓘(ℝ, E2)) (mem_extChartAt_source y)).symm.trans h2
    rw [tangentCoordChange_def, ← hψ, hya, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    exact h2.symm
  have h3 := mfderiv_comp a (f.mdifferentiableAt y) hs
  have h4 := tcc_mfderivN ((f.mdifferentiableAt y).comp a hs) (f.φ x) hf w
  have h5 : tangentCoordChange 𝓘(ℝ, E2) (f.φ x) (f.φ y) (f.φ y) (fderiv ℝ (p1wiFc f x) a w) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ y (tangentCoordChange 𝓘(ℝ, E2) x y y w) := by
    rw [show fderiv ℝ (p1wiFc f x) a w = _ from h4.symm]
    refine (tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hf⟩,
      mem_extChartAt_source _⟩).trans ?_
    refine (tangentCoordChange_self (mem_extChartAt_source _)).trans ?_
    rw [h1]
    exact congrArg (fun T : E2 →L[ℝ] E2 => T w) h3
  change tangentCoordChange 𝓘(ℝ, E2) (v (f.φ y)) (v (f.φ x)) (v (f.φ y))
      (ζ (f.φ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ y (tangentCoordChange 𝓘(ℝ, E2) x y y w))) =
    tangentCoordChange 𝓘(ℝ, E2) (v (f.φ y)) (v (f.φ x)) (v (f.φ y))
      (ζ (f.φ y) (tangentCoordChange 𝓘(ℝ, E2) (f.φ x) (f.φ y) (f.φ y) (fderiv ℝ (p1wiFc f x) a w)))
  rw [h5]

/-- The isomorphism in charts is smooth. -/
lemma p1wi_fc_smooth (x : X.S) : ∀ᶠ a in 𝓝 (extChartAt 𝓘(ℝ, E2) x x),
    a ∈ (extChartAt 𝓘(ℝ, E2) x).target ∧
    f.φ ((extChartAt 𝓘(ℝ, E2) x).symm a) ∈ (extChartAt 𝓘(ℝ, E2) (f.φ x)).source ∧
      ContDiffAt ℝ ∞ (p1wiFc f x) a := by
  have P := p1wi_par_chartG x
  have h1 : ContinuousAt (fun a => f.φ ((extChartAt 𝓘(ℝ, E2) x).symm a))
      (extChartAt 𝓘(ℝ, E2) x x) := f.φ.continuous.continuousAt.comp P.cont
  have h2 : ∀ᶠ a in 𝓝 (extChartAt 𝓘(ℝ, E2) x x),
      f.φ ((extChartAt 𝓘(ℝ, E2) x).symm a) ∈ (extChartAt 𝓘(ℝ, E2) (f.φ x)).source :=
    h1.preimage_mem_nhds (by rw [extChartAt_to_inv]; exact extChartAt_source_mem_nhds _)
  filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target (I := 𝓘(ℝ, E2)) x),
    h2, P.smooth] with a h3 h4 h5
  refine ⟨h3, h4, contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp a (contMDiffAt_extChartAt' ?_)
    (f.φ.contMDiff.contMDiffAt.comp a h5))⟩
  rwa [extChartAt_source] at h4

/-- **The class `H²_loc` of the pull-back.** -/
theorem p1wi_formHloc_iso {x : X.S} (h : SobInvHloc 2 (formAt v (f.φ x) ζ) (f.φ x)) :
    SobInvHloc 2 (formAt (v ∘ f.φ) x (f.pullbackForm ζ)) x := by
  have P := p1wi_par_chartG x
  have P' : P1WiPar (fun a => f.φ ((extChartAt 𝓘(ℝ, E2) x).symm a))
      (fun y => extChartAt 𝓘(ℝ, E2) x (f.φ.symm y)) (extChartAt 𝓘(ℝ, E2) x x) := by
    have hc : Tendsto f.φ.symm (𝓝 (f.φ ((extChartAt 𝓘(ℝ, E2) x).symm (extChartAt 𝓘(ℝ, E2) x x))))
        (𝓝 ((extChartAt 𝓘(ℝ, E2) x).symm (extChartAt 𝓘(ℝ, E2) x x))) := by
      have := f.φ.symm.continuous.tendsto
        (f.φ ((extChartAt 𝓘(ℝ, E2) x).symm (extChartAt 𝓘(ℝ, E2) x x)))
      rwa [f.φ.symm_apply_apply] at this
    refine ⟨P.smooth.mono fun a ha => f.φ.contMDiff.contMDiffAt.comp a ha,
      (hc.eventually P.smooth_inv).mono fun y hy => hy.comp y f.φ.symm.contMDiff.contMDiffAt,
      P.left.mono fun a ha => ?_, (hc.eventually P.right).mono fun y hy => ?_⟩
    · exact (congrArg (extChartAt 𝓘(ℝ, E2) x) (f.φ.symm_apply_apply _)).trans ha
    · exact (congrArg f.φ hy).trans (f.φ.apply_symm_apply y)
  have h1 := p1wi_fun_change (L := sobInv_LE2) (L' := sobInv_LE2) (p1wi_par_chartG (f.φ x)) P'
    (by rw [extChartAt_to_inv, extChartAt_to_inv]) (f := formAt v (f.φ x) ζ) h
  have h2 : SobInvAt sobInv_LE2 3 (fderiv ℝ (p1wiFc f x)) (extChartAt 𝓘(ℝ, E2) x x) :=
    p1wi_smooth ((p1wi_fc_smooth f x).mono fun a ha =>
      ha.2.2.fderiv_right (m := ∞) (n := ∞) (by simp))
  refine SobInvAt.congr (p1wi_clm23 h1 h2) ((p1wi_fc_smooth f x).mono fun a ha => ?_)
  exact (p1wi_formAt_iso f ha.1 ha.2.1).symm

/-- **The class `(2, δ)` at a nodal point is invariant under isomorphisms.** -/
theorem p1wi_formNear_iso {δ : ℝ} {k : ℕ} {x : X.S} (h : Y.IsFormClassNear k δ v ζ (f.φ x)) :
    X.IsFormClassNear k δ (v ∘ f.φ) (f.pullbackForm ζ) x := by
  obtain ⟨φ, hφ, s₀, h1, h2⟩ := h
  have hs := p1wi_holChart hφ
  set φ' : OpenPartialHomeomorph X.S ℂ := f.φ.toHomeomorph.toOpenPartialHomeomorph.trans φ
  have ha : ∀ y, φ' y = φ (f.φ y) := fun y => rfl
  have hsrc : ∀ y, y ∈ φ'.source ↔ f.φ y ∈ φ.source := fun y => by
    rw [OpenPartialHomeomorph.trans_source]
    simp only [Homeomorph.toOpenPartialHomeomorph_source, univ_inter, mem_preimage]
    rfl
  have htg : ∀ w, w ∈ φ'.target ↔ w ∈ φ.target := fun w => by
    rw [OpenPartialHomeomorph.trans_target]; simp
  have hpol : ∀ p, X.polar φ' p = f.φ.symm (Y.polar φ p) := fun p => rfl
  have hfp : ∀ p, f.φ (X.polar φ' p) = Y.polar φ p := fun p => by
    rw [hpol, f.φ.apply_symm_apply]
  refine ⟨φ', ⟨(hsrc x).2 hφ.1, hφ.2.1, fun y hy => ?_⟩, s₀, fun p hp =>
    ⟨(htg _).2 (h1 p hp).1, ?_⟩, fun ℓ => memH_congr (h2 ℓ) (Eventually.of_forall fun p => ?_)⟩
  · obtain ⟨h3, h4⟩ := hφ.2.2 _ ((hsrc y).1 hy)
    refine ⟨h3.comp y (f.mdifferentiableAt y), fun w => ?_⟩
    have h5 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ' y = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (f.φ y)).comp (f.T y) :=
      mfderiv_comp y h3 (f.mdifferentiableAt y)
    have h6 : ∀ w : E2, (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ' y w) =
        (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (f.φ y) (f.T y w)) := fun w =>
      congrArg (fun T : E2 →L[ℝ] ℂ => T w) h5
    rw [h6, h6, f.T_j, h4]
  · change v (f.φ (X.polar φ' p)) ∈ _
    rw [hfp]; exact (h1 p hp).2
  · by_cases hp : s₀ ≤ p.1
    · refine congrArg (fun a => β (p.1 - s₀) * ℓ a) ?_
      have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (Y.polar φ) p :=
        ((hs.smooth_symm _ (h1 p hp).1).mdifferentiableAt (by simp)).comp p
          (p1wi_contDiff_expPolar.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      have hd' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar φ') p :=
        (f.symm.mdifferentiableAt (Y.polar φ p)).comp p hd
      have h5 := mfderiv_comp p (f.mdifferentiableAt (X.polar φ' p)) hd'
      have h6 : f.φ ∘ X.polar φ' = Y.polar φ := funext hfp
      have h7 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (Y.polar φ) p (1, 0) =
          f.T (X.polar φ' p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar φ') p (1, 0)) := by
        rw [← h6]
        exact congrArg (fun T : ℝ × ℝ →L[ℝ] E2 => T (1, 0)) h5
      change tangentCoordChange 𝓘(ℝ, E2) (v (Y.polar φ p)) (v (f.φ x)) (v (Y.polar φ p))
          (ζ (Y.polar φ p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (Y.polar φ) p (1, 0))) =
        tangentCoordChange 𝓘(ℝ, E2) (v (f.φ (X.polar φ' p))) (v (f.φ x)) (v (f.φ (X.polar φ' p)))
          (ζ (f.φ (X.polar φ' p)) (f.T (X.polar φ' p)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar φ') p (1, 0))))
      rw [h7, hfp]
    · push Not at hp
      simp only [Real.smoothTransition.zero_of_nonpos (show p.1 - s₀ ≤ 0 by linarith), zero_mul]

/-- **The pull-back `ξ ∘ Tf` of a form of class `(2, δ)`** is of class `(2, δ)`. -/
theorem P1WiClass.pull (hv : Continuous v) {δ : ℝ} (h : P1WiClass Y v δ ζ) :
    P1WiClass X (v ∘ f.φ) δ (f.pullbackForm ζ) := by
  have hn : ∀ x ∉ X.nodalPts, f.φ x ∉ Y.nodalPts := fun x hx h => hx ((p1wi_nodal_iso f x).1 h)
  have hvf : Continuous (v ∘ f.φ) := hv.comp f.φ.continuous
  have hS : ∀ x ∉ X.nodalPts, SobInvHloc 2 (formAt (v ∘ f.φ) x (f.pullbackForm ζ)) x := by
    intro x hx
    refine p1wi_formHloc_iso f ((p1wi_formHloc_iff hv.continuousAt ?_).1 (h.reg _ (hn x hx)))
    refine p1wi_formAt_near hv ?_
    filter_upwards [Y.finite_nodalPts.isClosed.isOpen_compl.mem_nhds (hn x hx)] with y hy
    exact h.cont y hy
  have hcont : ∀ x ∉ X.nodalPts, ContinuousAt (formAt (v ∘ f.φ) x (f.pullbackForm ζ)) x :=
    fun x hx => (hS x hx).continuousAt
  refine ⟨fun x hx => f.pullbackForm_mem jStd (h.anti _ (hn x hx)), fun x hx => ?_, hcont,
    fun x hx => p1wi_formNear_iso f (h.node _ ((p1wi_nodal_iso f x).2 hx)), fun x hx => ?_⟩
  · refine (p1wi_formHloc_iff hvf.continuousAt ?_).2 (hS x hx)
    refine p1wi_formAt_near hvf ?_
    filter_upwards [X.finite_nodalPts.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hcont y hy
  · change (ζ (f.φ x)).comp (f.T x) = 0
    rw [h.zero _ ((p1wi_nodal_iso f x).2 hx), ContinuousLinearMap.zero_comp]

/-- Isomorphisms of stable maps preserve the forms of class `(2, δ)`. -/
theorem P1WiClass.iso {k : ℕ} {d δ : ℝ} {α α' : StableMap omS2 m k d} (f : α.Iso α')
    {ζ : Form E2 α.dom} (h : P1WiClass α.dom α.u δ ζ) :
    P1WiClass α'.dom α'.u δ (f.symm.φ.pullbackForm ζ) := by
  have h1 := h.pull f.symm.φ α.continuous
  have h2 : α.u ∘ f.symm.φ.φ = α'.u := funext fun y => f.symm.comm y
  rwa [h2] at h1

end GWMemoir
