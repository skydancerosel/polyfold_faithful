import GWMemoir.LinearCRNodesDenseGeo

/-!
# Continuous forms are determined by their representatives, nodes included

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7, the fibre of
`W` over a stable map) and §2.4 (p. 51, the polar coordinates at a nodal point).

`GWMemoir.Fibres` proves that on a surface without nodes a continuous form with representative
`0` vanishes (`IsFormRep.eq_zero`).  Here the neck blocks are added.

## What is formalized

* `NodeFibRepDet J A δs h0 hmono`: on the atlas `A`, a continuous form anti-linear off the nodes
  whose representative is `0` is the zero form.  `nodeFibRepDet_of_noNodes`: it holds for every
  atlas of a surface without nodes.
* `nodeFib_isClosed_zero`: the zero set of a continuous form is closed.
* `nodeFib_polar_not_nodal`, `nodeFib_mfderiv_polar_ne_zero`: on an atlas with `GlueCharts`, the
  polar coordinates `σ(s, t)` never meet a nodal point, and `∂_s σ ≠ 0`.
* `nodeFib_form_eq_zero`: an anti-linear map `ξ : T_yS → T_qQ` with `ξ(v) = 0` for some `v ≠ 0`
  is `0`.
* `nodeFib_eq_zero_on_neck`: a continuous anti-linear form with vanishing neck representatives
  vanishes at `σ(s, t)` for `s > s₀ + 1`, `0 < t < 1` (the representative is continuous there and
  `0` almost everywhere).
* **`nodeFibRepDet_of_glueCharts`**: `NodeFibRepDet` holds on every atlas of a constant map with
  `GlueCharts` (the neck charts onto `ℂ`, smooth with smooth inverses, disjoint sources), the
  atlases of `GWMemoir.GlueNodalProps`.  **`nodeFib_twoSpheres_repDet`**: such an atlas exists
  for every constant map from `twoSpheres`.

## Readings

* At the nodal point itself the forms of the fibre are not asked to be anti-linear, and no block
  reads them there; the value at the nodal point is recovered by continuity.
* On an arbitrary atlas the neck charts are only differentiable with complex-linear derivative;
  the continuity of `∂_s σ` is then not available, which is why the statement is made on the
  atlases with `GlueCharts`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The property -/

section Def

variable (J : AlmostComplexStructure E Q) {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-- **Continuous forms are determined by their representatives on the atlas `A`**: a continuous
form, anti-linear off the nodes, whose representative is `0`, is the zero form. -/
def NodeFibRepDet (A : SectionAtlas (E := E) X u) (δs : ℕ → ℝ) (h0 : 0 ≤ δs 0)
    (hmono : StrictMono δs) : Prop :=
  ∀ ξ : Form E X, IsContForm u ξ → IsAntiOff J X u ξ →
    IsFormRep (A := A) (δ := δs) (h0 := h0) (hmono := hmono) ξ 0 → ξ = 0

/-- **Without nodes, every atlas has the property** (`IsFormRep.eq_zero`). -/
theorem nodeFibRepDet_of_noNodes (hX : X.nodes = ∅) (A : SectionAtlas (E := E) X u)
    (δs : ℕ → ℝ) (h0 : 0 ≤ δs 0) (hmono : StrictMono δs) : NodeFibRepDet J A δs h0 hmono :=
  fun _ hc _ h => IsFormRep.eq_zero hX hc h

end Def

/-! ## 2. The zero set of a continuous form is closed -/

section Closed

variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

lemma nodeFib_formAt_of_eq_zero {ξ : Form E X} {z y : X.S} (h : ξ y = 0) :
    formAt u z ξ y = 0 := by
  ext v; simp [formAt, h]

/-- **The zero set of a continuous form along a continuous map is closed.** -/
theorem nodeFib_isClosed_zero (hu : Continuous u) {ξ : Form E X} (hc : IsContForm u ξ) :
    IsClosed {y | ξ y = 0} := by
  refine isClosed_of_closure_subset fun y hy => ?_
  set N := (extChartAt 𝓘(ℝ, E2) y).source ∩ u ⁻¹' (extChartAt 𝓘(ℝ, E) (u y)).source
  have hN : N ∈ 𝓝 y := inter_mem (extChartAt_source_mem_nhds y)
    (hu.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (u y)))
  have hf : ContinuousAt (formAt u y ξ) y := (hc y).continuousAt hN
  have hfr : ∃ᶠ x in 𝓝 y, ξ x = 0 := mem_closure_iff_frequently.1 hy
  have h0 : formAt u y ξ y = 0 := by
    by_contra hne
    obtain ⟨x, hx, hx'⟩ := (hfr.and_eventually (hf.eventually_ne hne)).exists
    exact hx' (nodeFib_formAt_of_eq_zero hx)
  exact eq_zero_of_formAt (mem_extChartAt_source y) (mem_extChartAt_source (u y)) h0

end Closed

/-! ## 3. Anti-linear maps vanishing on one vector -/

section Algebra

variable (J : AlmostComplexStructure E Q) {m : ℕ} {X : NodalSurface m}

/-- **An anti-linear map `ξ : T_yS → T_qQ` vanishing on one nonzero vector is `0`**: `v` and
`j v` form a basis of `T_yS`. -/
theorem nodeFib_form_eq_zero {q : Q} {y : X.S} {L : E2 →L[ℝ] E}
    (hL : L ∈ X.antiLinearForms J q y) {v : E2} (hv : v ≠ 0) (h : L v = 0) : L = 0 := by
  have hj : ∀ w : E2, X.j.J y (X.j.J y w) = -w := fun w => by
    have := congrArg (fun T : E2 →L[ℝ] E2 => T w) (X.j.sq y)
    simpa using this
  have hjv : L (X.j.J y v) = 0 := by
    have h1 := (NodalSurface.mem_antiLinearForms J X).1 hL v
    rw [h, map_zero] at h1
    exact neg_eq_zero.1 h1.symm
  have hli : LinearIndependent ℝ ![v, X.j.J y v] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h2 : s • X.j.J y v - t • v = 0 := by
      have := congrArg (X.j.J y) hst
      rw [map_add, map_smul, map_smul, hj, map_zero] at this
      rw [← this]; simp [sub_eq_add_neg, add_comm]
    have h3 : (s ^ 2 + t ^ 2) • v = 0 := by
      have : (s ^ 2 + t ^ 2) • v = s • (s • v + t • X.j.J y v) - t • (s • X.j.J y v - t • v) := by
        simp only [smul_add, smul_sub, smul_smul, add_smul, sq]
        rw [mul_comm t s]; abel
      rw [this, hst, h2, smul_zero, smul_zero, sub_zero]
    have h4 : s ^ 2 + t ^ 2 = 0 := (smul_eq_zero.1 h3).resolve_right hv
    constructor <;> nlinarith [sq_nonneg s, sq_nonneg t]
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ E2 := by simp
  set b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb : ∀ i, (L : E2 →ₗ[ℝ] E) (b i) = (0 : E2 →ₗ[ℝ] E) (b i) := by
    intro i
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    fin_cases i
    · simpa using h
    · simpa using hjv
  exact ContinuousLinearMap.coe_injective (b.ext hb)

end Algebra

/-! ## 4. The polar coordinates of an atlas with `GlueCharts` -/

section Polar

variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}
  (H : GlueCharts A)
include H

lemma nodeFib_continuous_polar (j : Fin A.nn) : Continuous (X.polar (A.hol j)) :=
  (H.smooth_symm j).continuous.comp continuous_expPolar

lemma nodeFib_contMDiff_polar (j : Fin A.nn) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (X.polar (A.hol j)) :=
  have hE : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ expPolar := by
    have := contDiff_expPolar_sh 0 0
    simp only [add_zero] at this
    exact this.contMDiff
  (H.smooth_symm j).comp hE

lemma nodeFib_hol_polar (j : Fin A.nn) (p : ℝ × ℝ) :
    A.hol j (X.polar (A.hol j) p) = expPolar p :=
  (A.hol j).right_inv (by rw [H.target j]; trivial)

lemma nodeFib_polar_mem_source (j : Fin A.nn) (p : ℝ × ℝ) :
    X.polar (A.hol j) p ∈ (A.hol j).source :=
  X.polar_mem_source (by rw [H.target j]; trivial)

/-- **The polar coordinates never meet a nodal point.** -/
theorem nodeFib_polar_not_nodal (j : Fin A.nn) (p : ℝ × ℝ) :
    ∀ n ∈ X.nodes, X.polar (A.hol j) p ∉ n := by
  intro n hn hp
  obtain ⟨j', hj'⟩ := A.nodal_node n hn _ hp
  by_cases hjj : j' = j
  · subst hjj
    have h1 := nodeFib_hol_polar H j' p
    rw [← hj', (A.isHol j').2.1] at h1
    exact expPolar_ne_zero p h1.symm
  · refine Set.disjoint_left.1 (H.disjoint j' j hjj) (A.isHol j').1 ?_
    rw [hj']
    exact nodeFib_polar_mem_source H j p

omit H in
lemma nodeFib_polar_symm_zero (j : Fin A.nn) : (A.hol j).symm 0 = A.node j := by
  rw [← (A.isHol j).2.1, (A.hol j).left_inv (A.isHol j).1]

omit H in
lemma nodeFib_hasFDerivAt_expPolar (p : ℝ × ℝ) :
    HasFDerivAt expPolar (Complex.exp ((-2 * Real.pi : ℂ) *
      (Complex.ofRealCLM p.1 + Complex.ofRealCLM p.2 * Complex.I)) •
      ((-2 * Real.pi : ℂ) • ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
        Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))))) p := by
  have hf : HasFDerivAt (fun p : ℝ × ℝ => (-2 * Real.pi : ℂ) *
      (Complex.ofRealCLM p.1 + Complex.ofRealCLM p.2 * Complex.I))
      ((-2 * Real.pi : ℂ) • ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
        Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)))) p :=
    (((Complex.ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ))).add
      ((Complex.ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ))).mul_const
        Complex.I)).const_mul (-2 * Real.pi : ℂ))
  exact hf.cexp.congr_of_eventuallyEq (Eventually.of_forall fun p => by simp [expPolar])

/-- **`∂_s σ ≠ 0`**: `dφ(∂_s σ) = -2π e^{-2π(s+it)}`. -/
theorem nodeFib_mfderiv_polar_ne_zero (j : Fin A.nn) (p : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) p (1, 0) ≠ 0 := by
  intro h0
  have hσ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) p :=
    (nodeFib_contMDiff_polar H j p).mdifferentiableAt (by simp)
  have hφ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (A.hol j) (X.polar (A.hol j) p) :=
    (H.smooth j _ (nodeFib_polar_mem_source H j p)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp p hφ hσ
  have he : (A.hol j : X.S → ℂ) ∘ X.polar (A.hol j) = expPolar :=
    funext fun p => nodeFib_hol_polar H j p
  rw [he, mfderiv_eq_fderiv, (nodeFib_hasFDerivAt_expPolar p).fderiv] at hc
  have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L (1, 0)) hc
  have h1 : ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (A.hol j) (X.polar (A.hol j) p)).comp
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) p)) (1, 0) = 0 := by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (A.hol j) (X.polar (A.hol j) p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) p (1, 0)) = 0
    rw [h0, map_zero]
  have h2 := this.trans h1
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [neg_mul, Complex.ofRealCLM_apply, smul_add, neg_smul, smul_neg, add_apply,
    neg_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    Complex.ofReal_one, smul_eq_mul, mul_one, ContinuousLinearMap.coe_snd', Complex.ofReal_zero,
    mul_zero, neg_zero, add_zero] at h2
  exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero two_ne_zero hπ) (neg_eq_zero.1 h2)

end Polar

/-! ## 5. The neck blocks -/

section Neck

variable (J : AlmostComplexStructure E Q) {m : ℕ} {X : NodalSurface m} {q : Q}
  {A : SectionAtlas (E := E) X (fun _ => q)} (H : GlueCharts A)
  {δs : ℕ → ℝ} {h0 : 0 ≤ δs 0} {hmono : StrictMono δs}
include H

/-- **A continuous anti-linear form with vanishing neck representatives vanishes on the open
neck region** `s > s₀ + 1`, `0 < t < 1`. -/
theorem nodeFib_eq_zero_on_neck {ξ : Form E X} (hc : IsContForm (fun _ => q) ξ)
    (ha : IsAntiOff J X (fun _ => q) ξ)
    (h : IsFormRep (A := A) (δ := δs) (h0 := h0) (hmono := hmono) ξ 0) (j : Fin A.nn)
    {p₀ : ℝ × ℝ} (hs : A.s0 j + 1 < p₀.1) (ht0 : 0 < p₀.2) (ht1 : p₀.2 < 1) :
    ξ (X.polar (A.hol j) p₀) = 0 := by
  set σ := X.polar (A.hol j)
  set z := σ p₀
  have hσc := nodeFib_continuous_polar H j
  have hσs := nodeFib_contMDiff_polar H j
  set N : Set (ℝ × ℝ) := σ ⁻¹' (extChartAt 𝓘(ℝ, E2) z).source
  have hNo : IsOpen N := (isOpen_extChartAt_source z).preimage hσc
  have hp₀N : p₀ ∈ N := mem_extChartAt_source z
  -- the derivative of `chart_z ∘ σ` is continuous on `N`
  have hcd : ContDiffOn ℝ ∞ (fun p => extChartAt 𝓘(ℝ, E2) z (σ p)) N := by
    intro p hp
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z) (σ p) :=
      contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E2)])
    exact (contMDiffAt_iff_contDiffAt.1 (h1.comp p (hσs p))).contDiffWithinAt
  have hD : ContinuousAt (fun p => fderiv ℝ (fun p => extChartAt 𝓘(ℝ, E2) z (σ p)) p) p₀ :=
    (hcd.continuousOn_fderiv_of_isOpen hNo (by simp)).continuousAt (hNo.mem_nhds hp₀N)
  -- `formAt` along `σ` is continuous at `p₀`
  have hset : (extChartAt 𝓘(ℝ, E2) z).source ∩
      (fun _ : X.S => q) ⁻¹' (extChartAt 𝓘(ℝ, E) q).source = (extChartAt 𝓘(ℝ, E2) z).source := by
    rw [preimage_const_of_mem (mem_extChartAt_source q), inter_univ]
  have hF : ContinuousAt (fun p => formAt (fun _ : X.S => q) z ξ (σ p)) p₀ := by
    have := hc z
    rw [hset] at this
    have h2 : ContinuousAt (formAt (fun _ : X.S => q) z ξ) (σ p₀) :=
      this.continuousAt ((isOpen_extChartAt_source z).mem_nhds (mem_extChartAt_source z))
    exact h2.comp (f := σ) hσc.continuousAt
  set G : ℝ × ℝ → E := fun p => formAt (fun _ : X.S => q) z ξ (σ p)
    (fderiv ℝ (fun p => extChartAt 𝓘(ℝ, E2) z (σ p)) p (1, 0))
  have hG : ContinuousAt G p₀ := hF.clm_apply (hD.clm_apply continuousAt_const)
  -- the neck representative is `ξ(σ)(∂_s σ)` read in the chart at `z`
  have hpol : ∀ p, X.formInPolar (fun _ => q) ξ (A.hol j) (A.node j) p =
      ξ (σ p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) σ p (1, 0)) := fun p =>
    tangentCoordChange_self (mem_extChartAt_source q)
  have hev : ∀ p ∈ N, ξ (σ p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) σ p (1, 0)) = G p := fun p hp =>
    form_mfderiv (q := q) ξ ((hσs p).mdifferentiableAt (by simp)) z hp (1, 0)
  have hzero : ξ (σ p₀) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) σ p₀ (1, 0)) = 0 := by
    refine (Module.finBasis ℝ E).ext_elem fun k => ?_
    have hae : formNeckRep A j k ξ =ᵐ[cyl] 0 :=
      (h.2 j k).symm.trans (val_zero_ae (k := 2) (hd := Neck.δ_nonneg δs h0 hmono 0))
    have hcont : ContinuousAt (formNeckRep A j k ξ) p₀ := by
      have hc' : ContinuousAt (fun p => Real.smoothTransition (p.1 - A.s0 j) * crd k (G p)) p₀ :=
        ContinuousAt.mul (by fun_prop)
          ((crd k).continuous_of_finiteDimensional.continuousAt.comp hG)
      refine hc'.congr ?_
      filter_upwards [hNo.mem_nhds hp₀N] with p hp
      simp only [formNeckRep, hpol, hev p hp]
    have := eq_zero_of_ae_of_continuousAt ht0 ht1 hcont hae
    rw [formNeckRep, Real.smoothTransition.one_of_one_le (by linarith), one_mul, hpol] at this
    simpa using this
  exact nodeFib_form_eq_zero J (ha _ (nodeFib_polar_not_nodal H j p₀))
    (nodeFib_mfderiv_polar_ne_zero H j p₀) hzero

omit H in
lemma nodeFib_tendsto_expPolar :
    Tendsto (fun s : ℝ => expPolar (s, 1 / 2)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_expPolar]
  refine Real.tendsto_exp_atBot.comp ?_
  exact tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos])

/-- **On an atlas with `GlueCharts`, continuous forms are determined by their
representatives**, the nodal points included. -/
theorem nodeFibRepDet_of_glueCharts (δs : ℕ → ℝ) (h0 : 0 ≤ δs 0) (hmono : StrictMono δs) :
    NodeFibRepDet J A δs h0 hmono := by
  intro ξ hc ha h
  have hZ := nodeFib_isClosed_zero continuous_const hc
  -- the open neck region is in the zero set, hence its closure
  have hU : ∀ j, closure (X.polar (A.hol j) '' (Ioi (A.s0 j + 1) ×ˢ Ioo (0 : ℝ) 1)) ⊆
      {y | ξ y = 0} := fun j => closure_minimal (by
    rintro _ ⟨p, ⟨hs, ht0, ht1⟩, rfl⟩
    exact nodeFib_eq_zero_on_neck J H hc ha h j hs ht0 ht1) hZ
  funext y
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · exact h.eq_zero_on_disc hc i hp
  · -- the nodal point: the limit of `σ(s, 1/2)`
    refine hU j (mem_closure_of_tendsto (f := fun s : ℝ => X.polar (A.hol j) (s, 1 / 2))
      (b := atTop) ?_ ?_)
    · have ht : Tendsto (fun s : ℝ => (A.hol j).symm (expPolar (s, 1 / 2))) atTop
          (𝓝 ((A.hol j).symm 0)) :=
        ((H.smooth_symm j).continuous.tendsto 0).comp nodeFib_tendsto_expPolar
      rw [nodeFib_polar_symm_zero (A := A) j] at ht
      exact ht
    · filter_upwards [eventually_gt_atTop (A.s0 j + 1)] with s hs
      exact ⟨(s, 1 / 2), ⟨hs, by norm_num, by norm_num⟩, rfl⟩
  · -- a point of the closed neck region: shift `t` into `[0, 1)`
    have he : X.polar (A.hol j) p = X.polar (A.hol j) (p.1, Int.fract p.2) := by
      rw [← polar_add_int (A.hol j) p.1 (Int.fract p.2) ⌊p.2⌋, Int.fract_add_floor]
    rw [he]
    refine hU j (image_closure_subset_closure_image (nodeFib_continuous_polar H j)
      ⟨_, ?_, rfl⟩)
    rw [closure_prod_eq, closure_Ioi, closure_Ioo (by norm_num)]
    exact ⟨hp, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

end Neck

/-! ## 6. The atlases at the nodal constant map -/

section TwoSpheres

variable (J : AlmostComplexStructure E Q)

/-- **At every constant map from `twoSpheres` there is an atlas on which continuous forms are
determined by their representatives**: one with the standard neck charts and `GlueCharts`. -/
theorem nodeFib_twoSpheres_repDet (q : Q) (δs : ℕ → ℝ) (h0 : 0 ≤ δs 0)
    (hmono : StrictMono δs) :
    ∃ A : SectionAtlas (E := E) twoSpheres (fun _ => q), IsStdNeck A ∧ GlueCharts A ∧
      NodeFibRepDet J A δs h0 hmono := by
  obtain ⟨A, hA, hinj, hav⟩ := exists_sectionAtlas_glue (E := E) twoSpheres (fun _ => q)
    continuous_const nodeChart isHolChart_nodeChart
  have H := glueCharts_of_isStdNeck hA hinj hav
  exact ⟨A, hA, H, nodeFibRepDet_of_glueCharts J H δs h0 hmono⟩

end TwoSpheres

end GWMemoir
