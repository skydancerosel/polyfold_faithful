import GWMemoir.General.CoreSmoothGerms
import GWMemoir.General.DeformationLieForm
import GWMemoir.General.DeformationOpenness
import GWMemoir.General.CRSectionLocalCharts
import GWMemoir.General.NearbySections
import GWMemoir.General.CoreJoinEstimates
import GWMemoir.General.OrientationLinearizationField
import GWMemoir.General.OrientationTangentSlices
import GWMemoir.General.SolutionSetHolomorphic

/-!
# The derivative of the transition maps for surfaces without nodes

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017),
Theorem 3.13 and Appendix 5.11 ((5.63)–(5.65)).

Let `q ↦ (F(q), φ_q)` be a germ of transitions between two good uniformizing families, for noded surfaces `S`, `S'`
without nodes, and let `q₀ = (v, η)` be smooth, `F(q₀) = (v', η')`, `g = φ_{q₀}`.  If `DF(q₀)(δv, δη) = (δv', δη')`, there
is a vector field `ξ` on `S`, zero at the marked points, with

  `Dj'(v') δv' = g_*(Dj(v) δv + 2i ∂̄ξ)`,   `D₂exp(η') δη' ∘ g = D₂exp(η) δη + dw ξ`,   `w = exp_u(η)`.

Here `ξ` is the derivative of `φ_{q_t}⁻¹ ∘ g` at `t = 0` for `q_t = q₀ + t (δv, δη)`.

## Main results

* `velocity`, `smoothVectorField_velocity`: the vector field of a family of maps;
* **`KSfield_variation`**: the derivative of the complex structures along a family of holomorphic maps;
* `IsCentre.isSmoothSection_sec`, `GoodData.exists_diffeo_of_iso`: good families for surfaces without nodes;
* **`IsTransitionGerm.exists_velocity`**: the derivative of the transition map;
  **`IsTransitionGerm.exists_isInfinitesimalIso`**: the same in terms of the infinitesimal isomorphisms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Polyfold
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure

/-! ## 1. The vector field of a family of maps -/

section Velocity

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
  [TopologicalSpace M'] [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) ∞ M']
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The velocity** of the family of maps `b_t : M → M'` at `t = 0`, `b_0 = g`, as a vector field on `M`: the vector
`(T_y g)⁻¹ (d/dt b_t(y))`. -/
def velocity (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M' ∞) (b : ℝ → M → M') (y : M) : E2 :=
  dg g.symm (g y) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => b t y) 0 (1 : ℝ))

/-- **Families of maps which are smooth in finitely many parameters** `θ(t)`, near `t = 0`: near every point `b_t(y)` is
`G(θ(t), y)` with a smooth map `G`. -/
def IsSmoothPath (θ : ℝ → W) (b : ℝ → M → M') : Prop :=
  ∀ x, ∃ G : W × M → M', ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ G (θ 0, x) ∧
    ∀ᶠ z : ℝ × M in 𝓝 (0, x), b z.1 z.2 = G (θ z.1, z.2)

variable {g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M' ∞} {b : ℝ → M → M'} {θ : ℝ → W} {θd : W}

/-- The chart `ψ ∘ g`. -/
def pullChart {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M' ∞)
    (ψ : OpenPartialHomeomorph M' F) : OpenPartialHomeomorph M F := g.toHomeomorph.toOpenPartialHomeomorph.trans ψ

section Chart

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : OpenPartialHomeomorph M' F}

lemma mem_pullChart {y : M} : y ∈ (pullChart g ψ).source ↔ g y ∈ ψ.source := by simp [pullChart]

lemma pullChart_apply (y : M) : pullChart g ψ y = ψ (g y) := rfl

lemma smoothChart_pullChart (hψ : SmoothChart ψ) : SmoothChart (pullChart g ψ) where
  smooth y hy := by
    exact ContMDiffAt.comp y (g := ψ) (hψ.smooth _ (mem_pullChart.1 hy)) g.contMDiffAt
  smooth_symm z hz := by
    have hz' : z ∈ ψ.target := by simpa [pullChart] using hz
    exact ContMDiffAt.comp z (g := g.symm) g.symm.contMDiffAt (hψ.smooth_symm z hz')

lemma dc_pullChart (hψ : SmoothChart ψ) {y : M} (hy : g y ∈ ψ.source) (v : E2) :
    dc (pullChart g ψ) y v = dc ψ (g y) (dg g y v) :=
  congrArg (fun L => L v) (mfderiv_comp y ((hψ.smooth _ hy).mdifferentiableAt (by simp))
    (g.contMDiffAt.mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y))

/-- **The family in charts.** -/
lemma exists_chartFamily (hψ : SmoothChart ψ) (hb : IsSmoothPath θ b) (hθ : HasDerivAt θ θd 0) (h0 : ∀ y, b 0 y = g y)
    {x : M} (hx : g x ∈ ψ.source) : ∃ G : W × F → F, ContDiffAt ℝ ∞ G (θ 0, ψ (g x)) ∧
      ∀ᶠ y in 𝓝 x, g y ∈ ψ.source ∧ G (θ 0, ψ (g y)) = ψ (g y) ∧ ContDiffAt ℝ 2 G (θ 0, ψ (g y)) ∧
        readV (pullChart g ψ) (velocity g b) (ψ (g y)) = fderiv ℝ G (θ 0, ψ (g y)) (θd, 0) ∧
        ∀ᶠ z : ℝ × M in 𝓝 (0, y), b z.1 z.2 ∈ ψ.source ∧ ψ (b z.1 z.2) = G (θ z.1, ψ (g z.2)) := by
  obtain ⟨G₀, hG₀, hG₀e⟩ := hb x
  set φ := pullChart g ψ with hφ
  have hφs := smoothChart_pullChart (g := g) hψ
  have hxφ : x ∈ φ.source := mem_pullChart.2 hx
  have hφx : φ.symm (ψ (g x)) = x := φ.left_inv hxφ
  have hG0x : G₀ (θ 0, x) = g x := by rw [← h0]; exact hG₀e.self_of_nhds.symm
  let G : W × F → F := fun z => ψ (G₀ (z.1, φ.symm z.2))
  have hθc : ContinuousAt θ 0 := hθ.continuousAt
  have hG : ContDiffAt ℝ ∞ G (θ 0, ψ (g x)) := by
    rw [← contMDiffAt_iff_contDiffAt]
    have h1 : ContMDiffAt 𝓘(ℝ, W × F) (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) ∞ (fun z : W × F => (z.1, φ.symm z.2))
        (θ 0, ψ (g x)) := contDiff_fst.contMDiff.contMDiffAt.prodMk
      (ContMDiffAt.comp (I' := 𝓘(ℝ, F)) (θ 0, ψ (g x)) (hφs.smooth_symm _ (φ.map_source hxφ))
        contDiff_snd.contMDiff.contMDiffAt)
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (θ 0, ψ (g x)) (g := ψ) (f := fun z : W × F => G₀ (z.1, φ.symm z.2)) ?_ ?_
    · refine hψ.smooth _ ?_
      change G₀ (θ 0, φ.symm (ψ (g x))) ∈ _
      rw [hφx, hG0x]; exact hx
    · refine ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (θ 0, ψ (g x)) (g := G₀) ?_ h1
      change ContMDiffAt _ _ _ G₀ (θ 0, φ.symm (ψ (g x)))
      rw [hφx]; exact hG₀
  refine ⟨G, hG, ?_⟩
  -- the family near `(0, x)`
  have hcS : ContinuousAt (fun z : ℝ × M => G₀ (θ z.1, z.2)) (0, x) :=
    ContinuousAt.comp (g := G₀) (f := fun z : ℝ × M => (θ z.1, z.2)) hG₀.continuousAt
      ((ContinuousAt.comp (g := θ) (f := Prod.fst) hθc continuousAt_fst).prodMk continuousAt_snd)
  have hA : ∀ᶠ z : ℝ × M in 𝓝 (0, x), b z.1 z.2 ∈ ψ.source ∧ ψ (b z.1 z.2) = G (θ z.1, ψ (g z.2)) := by
    have h1 : ∀ᶠ z : ℝ × M in 𝓝 (0, x), G₀ (θ z.1, z.2) ∈ ψ.source :=
      hcS.eventually (ψ.open_source.mem_nhds (by change G₀ (θ 0, x) ∈ _; rw [hG0x]; exact hx))
    have h2 : ∀ᶠ z : ℝ × M in 𝓝 (0, x), z.2 ∈ φ.source :=
      (continuousAt_snd (p := ((0 : ℝ), x))).eventually (φ.open_source.mem_nhds hxφ)
    filter_upwards [hG₀e, h1, h2] with z a1 a2 a3
    refine ⟨a1 ▸ a2, ?_⟩
    change _ = ψ (G₀ (θ z.1, φ.symm (φ z.2)))
    rw [φ.left_inv a3, a1]
  have hA' : ∀ᶠ y in 𝓝 x, ∀ᶠ z : ℝ × M in 𝓝 (0, y), b z.1 z.2 ∈ ψ.source ∧ ψ (b z.1 z.2) = G (θ z.1, ψ (g z.2)) :=
    (Continuous.prodMk_right (0 : ℝ)).continuousAt.eventually hA.eventually_nhds
  have hcG : ContinuousAt (fun y => ((θ 0, ψ (g y)) : W × F)) x :=
    continuousAt_const.prodMk (ContinuousAt.comp (g := ψ) (ψ.continuousAt hx) g.continuous.continuousAt)
  have hG2 := hcG.eventually ((hG.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).eventually (by simp))
  filter_upwards [hA', hG2, g.continuous.continuousAt.eventually (ψ.open_source.mem_nhds hx)] with y a1 a2 a3
  have e0 := a1.self_of_nhds.2
  simp only [h0] at e0
  refine ⟨a3, e0.symm, a2, ?_, a1⟩
  -- the derivative in `t`
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), b t y ∈ ψ.source ∧ ψ (b t y) = G (θ t, ψ (g y)) :=
    (by fun_prop : Continuous fun t : ℝ => (t, y)).continuousAt.eventually a1
  have h2 : HasDerivAt (fun t => G (θ t, ψ (g y))) (fderiv ℝ G (θ 0, ψ (g y)) (θd, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun t => (θ t, ψ (g y)))
      ((a2.differentiableAt (by simp)).hasFDerivAt) (hθ.prodMk (hasDerivAt_const _ _))
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => b t y) 0
      ((dci ψ (g y)).comp (ContinuousLinearMap.toSpanSingleton ℝ (fderiv ℝ G (θ 0, ψ (g y)) (θd, 0)))) := by
    let T : F →L[ℝ] E2 := dci ψ (g y)
    have k0 : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, E2) ψ.symm (G (θ 0, ψ (g y))) T := by
      rw [← e0]; exact hψ.hasMFDerivAt_symm a3
    have k1 := HasMFDerivAt.comp (0 : ℝ) (g := ψ.symm) (f := fun t => G (θ t, ψ (g y))) k0
      h2.hasFDerivAt.hasMFDerivAt
    refine k1.congr_of_eventuallyEq ?_
    filter_upwards [h1] with t ht
    rw [comp_apply, ← ht.2, ψ.left_inv ht.1]
  have hyφ : y ∈ φ.source := mem_pullChart.2 a3
  change readV φ _ (φ y) = _
  rw [readV_apply hyφ, dc_pullChart hψ a3, velocity, h3.mfderiv]
  have := dg_dg_symm g (g y) (dci ψ (g y) (fderiv ℝ G (θ 0, ψ (g y)) (θd, 0)))
  rw [g.symm_apply_apply] at this
  change dc ψ (g y) (dg g y (dg g.symm (g y) (dci ψ (g y) ((1 : ℝ) • _)))) = _
  rw [one_smul, this, hψ.dc_dci a3]

end Chart

/-- **The velocity is a smooth vector field.** -/
theorem smoothVectorField_velocity (hb : IsSmoothPath θ b) (hθ : HasDerivAt θ θd 0) (h0 : ∀ y, b 0 y = g y) :
    SmoothVectorField (velocity g b) := by
  refine smoothVectorField_iff_chartAt.2 fun x => ?_
  set ψ := chartAt E2 (g x)
  have hψ := smoothChart_chartAt (g x)
  have hx : g x ∈ ψ.source := mem_chart_source E2 (g x)
  obtain ⟨G, hG, hGe⟩ := exists_chartFamily hψ hb hθ h0 hx
  have hxφ : x ∈ (pullChart g ψ).source := mem_pullChart.2 hx
  refine contDiffAt_readV_change (smoothChart_pullChart hψ) (smoothChart_chartAt x) hxφ (mem_chart_source E2 x) ?_
  have h1 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ G (θ 0, z) (θd, 0)) (pullChart g ψ x) :=
    (ContDiffAt.comp (pullChart g ψ x) (g := fderiv ℝ G) (hG.fderiv_right (m := ∞) (by simp))
      (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [SmoothChart.eventually_symm hxφ hGe] with z hz
  have := hz.2.2.2.2.1
  change readV _ _ (pullChart g ψ ((pullChart g ψ).symm z)) = fderiv ℝ G (θ 0, pullChart g ψ ((pullChart g ψ).symm z)) _
    at this
  rwa [(pullChart g ψ).right_inv hz.1] at this

end Velocity

/-! ## 2. The derivative of the complex structures -/

section Variation

variable {m n : ℕ} {X : NodalSurface m} {Y : NodalSurface n}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S Y.S ∞} {b : ℝ → X.S → Y.S} {θ : ℝ → W} {θd : W}
  {j : V → AlmostComplexStructure E2 X.S} {j' : V' → AlmostComplexStructure E2 Y.S}
  {v : ℝ → V} {v' : ℝ → V'} {vd : V} {vd' : V'}

/-- **The derivative of the complex structures along a family of holomorphic maps**
`b_t : (X, j(v(t))) → (Y, j'(v'(t)))` with `b_0 = g` and the velocity `ξ`:
`Dj'(v'(0)) v'˙ = g_*(Dj(v(0)) v˙ - 2i ∂̄ξ)`. -/
theorem KSfield_variation (h : SmoothJ j (v 0)) (h' : SmoothJ j' (v' 0)) (hv : HasDerivAt v vd 0)
    (hv' : HasDerivAt v' vd' 0) (hg : IsHolDiffeo g (j (v 0)) (j' (v' 0))) (hb : IsSmoothPath θ b)
    (hθ : HasDerivAt θ θd 0) (h0 : ∀ y, b 0 y = g y)
    (hhol : ∀ y, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ w : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (b t) y : E2 →L[ℝ] E2) ((j (v t)).J y w) =
      (j' (v' t)).J (b t y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (b t) y : E2 →L[ℝ] E2) w))
    {A : Omega01 (j (v 0))} (hA : IsDbar (j (v 0)) (velocity g b) A.val) :
    KSfield j' h' vd' = Omega01.push hg (KSfield j h vd - (2 * Complex.I) • A) := by
  -- it is enough to compare the values at `g x`
  suffices key : ∀ (x : X.S) (w : E2), (KSfield j' h' vd').val (g x) (dg g x w) =
      dg g x ((KSfield j h vd - (2 * Complex.I) • A).val x w) by
    refine Omega01.ext fun y w => ?_
    have := key (g.symm y) (dg g.symm y w)
    rw [dg_dg_symm, g.apply_symm_apply] at this
    rw [this]; rfl
  intro x w
  obtain ⟨ψ, hψh, hx⟩ := exists_holChart Y (j' (v' 0)) (g x)
  have hψ := hψh.smoothChart
  have hφh : HolChart (j (v 0)) (pullChart g ψ) := hψh.compDiffeo hg
  set φ := pullChart g ψ with hφdef
  have hφ := hφh.smoothChart
  have hxφ : x ∈ φ.source := mem_pullChart.2 hx
  set z₀ : ℂ := ψ (g x) with hz₀
  have hφx : φ x = z₀ := rfl
  have hφz : φ.symm z₀ = x := φ.left_inv hxφ
  have hψz : ψ.symm z₀ = g x := ψ.left_inv hx
  have hzφ : z₀ ∈ φ.target := φ.map_source hxφ
  have hzψ : z₀ ∈ ψ.target := ψ.map_source hx
  obtain ⟨G, hG, hGe⟩ := exists_chartFamily hψ hb hθ h0 hx
  obtain ⟨-, hG0, hG2, hGv, hGt⟩ := hGe.self_of_nhds
  -- the readings near `z₀`
  have hGz : ∀ᶠ z in 𝓝 z₀, G (θ 0, z) = z ∧ readV φ (velocity g b) z = fderiv ℝ G (θ 0, z) (θd, 0) := by
    filter_upwards [SmoothChart.eventually_symm hxφ hGe] with z hz
    have e : ψ (g (φ.symm z)) = z := φ.right_inv hz.1
    have h1 := hz.2.2.1
    have h2 := hz.2.2.2.2.1
    rw [e] at h1 h2
    exact ⟨h1, h2⟩
  let ι : ℂ →L[ℝ] W × ℂ := ContinuousLinearMap.inr ℝ W ℂ
  let B : ℝ → ℂ →L[ℝ] ℂ := fun t => (fderiv ℝ G (θ t, z₀)).comp ι
  have hpair : HasDerivAt (fun t => (θ t, z₀)) (θd, (0 : ℂ)) 0 := hθ.prodMk (hasDerivAt_const _ _)
  have hD2 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (θ 0, z₀)) (θ 0, z₀) :=
    ((hG.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hB : HasDerivAt B ((fderiv ℝ (fderiv ℝ G) (θ 0, z₀) (θd, 0)).comp ι) 0 := by
    have h1 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun t => (θ t, z₀)) hD2 hpair
    have h2 := h1.clm_comp (hasDerivAt_const (0 : ℝ) ι)
    simpa using h2
  have hsnd : ∀ z, HasFDerivAt (fun z : ℂ => (θ 0, z)) ι z := fun z => hasFDerivAt_prodMk_right (θ 0) z
  have hB0 : B 0 = ContinuousLinearMap.id ℝ ℂ := by
    have h1 : HasFDerivAt (fun z => G (θ 0, z)) (B 0) z₀ :=
      HasFDerivAt.comp z₀ (hG2.differentiableAt (by simp)).hasFDerivAt (hsnd z₀)
    exact h1.unique ((hasFDerivAt_id z₀).congr_of_eventuallyEq (hGz.mono fun z hz => hz.1))
  -- the reading of the velocity
  have hBd : ∀ w, fderiv ℝ (fderiv ℝ G) (θ 0, z₀) (θd, 0) (ι w) = fderiv ℝ (readV φ (velocity g b)) z₀ w := fun w => by
    have h1 : HasFDerivAt (fun z => fderiv ℝ G (θ 0, z) (θd, 0))
        ((ContinuousLinearMap.apply ℝ ℂ ((θd, 0) : W × ℂ)).comp ((fderiv ℝ (fderiv ℝ G) (θ 0, z₀)).comp ι)) z₀ :=
      (ContinuousLinearMap.apply ℝ ℂ ((θd, 0) : W × ℂ)).hasFDerivAt.comp z₀ (HasFDerivAt.comp z₀ hD2 (hsnd z₀))
    rw [(h1.congr_of_eventuallyEq (hGz.mono fun z hz => hz.2)).fderiv]
    have hs := hG.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
    exact hs.eq _ _
  -- the complex structures
  let K : ℝ → ℂ →L[ℝ] ℂ := fun t => readE φ (j (v t)).J z₀
  let K' : ℝ → ℂ →L[ℝ] ℂ := fun t => readE ψ (j' (v' t)).J (G (θ t, z₀))
  have hK0 : K 0 = mulI := readE_j hφh hzφ
  have hK0' : K' 0 = mulI := by
    change readE ψ (j' (v' 0)).J (G (θ 0, z₀)) = _
    rw [hG0]; exact readE_j hψh hzψ
  have hK : HasDerivAt K (readE φ (KSfield j h vd).val z₀) 0 := by
    have h1 : HasDerivAt (fun t => (j (v t)).J (φ.symm z₀)) ((KSfield j h vd).val (φ.symm z₀)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := v)
        ((SmoothFamilyAt.contDiffAt h (φ.symm z₀)).differentiableAt (by simp)).hasFDerivAt hv
    have h2 := (hasDerivAt_const (0 : ℝ) (dc φ (φ.symm z₀))).clm_comp
      (h1.clm_comp (hasDerivAt_const (0 : ℝ) (dci φ (φ.symm z₀))))
    simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, zero_add, add_zero] at h2
    exact h2
  have hK' : HasDerivAt K' (readE ψ (KSfield j' h' vd').val z₀) 0 := by
    let K₂ : V' × ℂ → ℂ →L[ℝ] ℂ := fun p => readE ψ (j' p.1).J p.2
    have h1 : ContDiffAt ℝ ∞ K₂ (v' 0, z₀) :=
      SmoothFamilyAt.read (X := withJ Y (j' (v' 0))) h' hψh.toP1so hx
    have h2 : HasFDerivAt K₂ (fderiv ℝ K₂ (v' 0, z₀)) (v' 0, z₀) := (h1.differentiableAt (by simp)).hasFDerivAt
    have h3 : HasDerivAt (fun t => G (θ t, z₀)) (fderiv ℝ G (θ 0, z₀) (θd, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun t => (θ t, z₀)) (hG2.differentiableAt (by simp)).hasFDerivAt hpair
    have h4 : HasDerivAt K' (fderiv ℝ K₂ (v' 0, z₀) (vd', fderiv ℝ G (θ 0, z₀) (θd, 0))) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := K₂) (f := fun t => (v' t, G (θ t, z₀)))
        (by change HasFDerivAt K₂ _ (v' 0, G (θ 0, z₀)); rw [hG0]; exact h2) (hv'.prodMk h3)
    have h5 : ∀ c : ℂ, fderiv ℝ K₂ (v' 0, z₀) (0, c) = 0 := fun c => by
      have k1 : HasFDerivAt (fun z => K₂ (v' 0, z)) ((fderiv ℝ K₂ (v' 0, z₀)).comp (ContinuousLinearMap.inr ℝ V' ℂ)) z₀ :=
        HasFDerivAt.comp z₀ h2 (hasFDerivAt_prodMk_right (v' 0) z₀)
      have k2 : (fun z => K₂ (v' 0, z)) =ᶠ[𝓝 z₀] fun _ => mulI := by
        filter_upwards [ψ.open_target.mem_nhds hzψ] with z hz
        exact readE_j hψh hz
      have k3 := k1.unique ((hasFDerivAt_const mulI z₀).congr_of_eventuallyEq k2)
      exact congrArg (fun L => L c) k3
    have h6 : fderiv ℝ K₂ (v' 0, z₀) (vd', 0) = readE ψ (KSfield j' h' vd').val z₀ := by
      have k1 : HasFDerivAt (fun q => K₂ (q, z₀)) ((fderiv ℝ K₂ (v' 0, z₀)).comp (ContinuousLinearMap.inl ℝ V' ℂ)) (v' 0) :=
        HasFDerivAt.comp (g := K₂) (v' 0) h2 (hasFDerivAt_prodMk_left (v' 0) z₀)
      have k2 := k1.comp_hasDerivAt (0 : ℝ) hv'
      have k3 : HasDerivAt (fun t => (j' (v' t)).J (ψ.symm z₀)) ((KSfield j' h' vd').val (ψ.symm z₀)) 0 :=
        HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := v')
          ((SmoothFamilyAt.contDiffAt h' (ψ.symm z₀)).differentiableAt (by simp)).hasFDerivAt hv'
      have k4 := (hasDerivAt_const (0 : ℝ) (dc ψ (ψ.symm z₀))).clm_comp
        (k3.clm_comp (hasDerivAt_const (0 : ℝ) (dci ψ (ψ.symm z₀))))
      have k5 := k2.unique (k4 : HasDerivAt (fun t => K₂ (v' t, z₀)) _ 0)
      simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, zero_add, add_zero] at k5
      exact k5
    have h7 : ((vd', fderiv ℝ G (θ 0, z₀) (θd, 0)) : V' × ℂ) = (vd', 0) + (0, fderiv ℝ G (θ 0, z₀) (θd, 0)) := by simp
    rw [h7, map_add, h5, add_zero, h6] at h4
    exact h4
  -- the maps are holomorphic
  have hCR : ∀ᶠ t in 𝓝 (0 : ℝ), (B t).comp (K t) = (K' t).comp (B t) := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ z : ℝ × X.S in 𝓝 (t, x), b z.1 z.2 ∈ ψ.source ∧ ψ (b z.1 z.2) = G (θ z.1, ψ (g z.2)) :=
      (Continuous.prodMk_left x).continuousAt.eventually hGt.eventually_nhds
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 G (θ t, z₀) :=
      hpair.continuousAt.eventually (hG2.eventually (by simp))
    filter_upwards [h1, h2, hhol x] with t a1 a2 a3
    have a4 := a1.self_of_nhds
    have a5 : ∀ᶠ y in 𝓝 x, b t y ∈ ψ.source ∧ ψ (b t y) = G (θ t, φ y) :=
      (Continuous.prodMk_right t).continuousAt.eventually a1
    have a6 : HasFDerivAt (fun z => G (θ t, z)) (B t) z₀ :=
      HasFDerivAt.comp z₀ (a2.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right (θ t) z₀)
    have a7 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (b t) x ((dci ψ (b t x)).comp ((B t).comp (dc φ x))) := by
      have k1 := HasMFDerivAt.comp x (g := fun z => G (θ t, z)) (f := φ) a6.hasMFDerivAt (hφ.hasMFDerivAt hxφ)
      have k2 := HasMFDerivAt.comp x (g := ψ.symm) (f := fun y => G (θ t, φ y))
        (by change HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ψ.symm (G (θ t, ψ (g x))) _; rw [← a4.2]; exact hψ.hasMFDerivAt_symm a4.1) k1
      refine k2.congr_of_eventuallyEq ?_
      filter_upwards [a5] with y hy
      rw [comp_apply, ← hy.2, ψ.left_inv hy.1]
    rw [a7.mfderiv] at a3
    refine ContinuousLinearMap.ext fun c => ?_
    have k1 := congrArg (dc ψ (b t x)) (a3 (dci φ x c))
    change dc ψ (b t x) (dci ψ (b t x) (B t (dc φ x ((j (v t)).J x (dci φ x c))))) =
      dc ψ (b t x) ((j' (v' t)).J (b t x) (dci ψ (b t x) (B t (dc φ x (dci φ x c))))) at k1
    rw [hψ.dc_dci a4.1, hφ.dc_dci hxφ] at k1
    change B t (readE φ (j (v t)).J (φ x) c) = readE ψ (j' (v' t)).J (G (θ t, ψ (g x))) (B t c)
    rw [readE_apply hxφ, k1, ← a4.2, readE_apply a4.1]
  -- comparison of the derivatives
  have hcmp := (hB.clm_comp hK).unique ((hK'.clm_comp hB).congr_of_eventuallyEq hCR)
  rw [hB0, hK0, hK0'] at hcmp
  -- the form `∂̄ξ` in the chart
  have hsv := smoothVectorField_velocity hb hθ h0
  have hdb := isDbar_read hsv hA hφ hzφ
  have hKc : fderiv ℝ (readE φ (j (v 0)).J) z₀ = 0 := by
    have k2 : readE φ (j (v 0)).J =ᶠ[𝓝 z₀] fun _ => mulI := by
      filter_upwards [φ.open_target.mem_nhds hzφ] with z hz
      exact readE_j hφh hz
    rw [k2.fderiv_eq]; exact (hasFDerivAt_const _ _).fderiv
  set c := dc φ x w with hc
  have hcw : c = dc ψ (g x) (dg g x w) := dc_pullChart hψ hx w
  have hciψ : dci ψ (g x) c = dg g x w := by rw [hcw, hψ.dci_dc hx]
  have hciφ : dci φ x c = w := hφ.dci_dc hxφ w
  have e1 : readE ψ (KSfield j' h' vd').val z₀ c = dc ψ (g x) ((KSfield j' h' vd').val (g x) (dg g x w)) := by
    rw [hz₀, readE_apply hx, hciψ]
  have e2 : readE φ (KSfield j h vd).val z₀ c = dc φ x ((KSfield j h vd).val x w) := by
    rw [← hφx, readE_apply hxφ, hciφ]
  have e3 : readE φ A.val z₀ c = dc φ x (A.val x w) := by rw [← hφx, readE_apply hxφ, hciφ]
  have e4 : dc φ x ((j (v 0)).J x (A.val x w)) = Complex.I * dc φ x (A.val x w) := hφh.holo x hxφ _
  have hcmp' := congrArg (fun L : ℂ →L[ℝ] ℂ => L c) hcmp
  have hdb' := hdb c
  rw [hKc, readE_j hφh hzφ] at hdb'
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    zero_apply, map_zero, sub_zero, mulI_apply, hBd, e1, e2, e3] at hcmp' hdb'
  have hinj : ∀ a a' : E2, dc ψ (g x) a = dc ψ (g x) a' → a = a' := fun a a' haa => by
    rw [← hψ.dci_dc hx a, haa, hψ.dci_dc hx]
  refine hinj _ _ ?_
  rw [← dc_pullChart hψ hx]
  have e5 : (KSfield j h vd - (2 * Complex.I) • A).val x w =
      (KSfield j h vd).val x w - (2 : ℝ) • (j (v 0)).J x (A.val x w) := by
    have : (KSfield j h vd - (2 * Complex.I) • A).val x w =
      (KSfield j h vd).val x w - ((2 * Complex.I) • A).val x w := rfl
    rw [this, Omega01.smul_apply]; simp
  rw [e5, map_sub, map_smul, e4]
  change _ = dc φ x _ - _
  rw [Complex.real_smul] at hdb' ⊢
  push_cast at hdb' ⊢
  linear_combination -hcmp' + Complex.I * hdb' +
    (fderiv ℝ (readV φ (velocity g b)) z₀) (Complex.I * c) * Complex.I_sq

end Variation

/-! ## 3. Good families for surfaces without nodes -/

section NodeFree

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- Without nodes, **the sections at the smooth points are smooth**. -/
theorem IsCentre.isSmoothSection_sec {m : ℕ} {X : NodalSurface m} [IsEmpty X.nodes] {u : X.S → Q}
    {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} (h : IsCentre A δ) {v : h.sections 0} (hv : v ∈ h.sections.smooth) :
    IsSmoothSection u (h.sec v) := fun y => by
  set ψ := chartAt E (u y)
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := HolAtlas.chartAt_mem (u y)
  have hy : u y ∈ ψ.source := mem_chart_source E (u y)
  refine ⟨ψ, hψ, hy, contMDiffAt_of_sobInvHloc ?_ fun k => ⟨3 + k, by omega, ?_⟩⟩
  · filter_upwards [h.smooth.continuous.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hy)] with z hz
    exact ((h.secClass_sec v).read le_rfl (h.regular.cls 0) hψ hz).continuousAt le_rfl
  · exact ((h.mem_sections_level.1 (h.sections.mem_smooth_iff.1 hv k)).read (by omega) (h.regular.cls k) hψ hy).off
      (notMem_nodalPts_of_isEmpty y)

/-- Without nodes nothing is glued: **the projection `S → S_c` is a diffeomorphism**. -/
def SmallDiskStructure.nodeFree {m : ℕ} {X : NodalSurface m} [IsEmpty X.nodes] (𝒟 : SmallDiskStructure X)
    (c : PlumbingPar X) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S (𝒟.Glued c) ∞ :=
  (𝒟.plumb c).projDiffeo (eq_univ_of_forall fun _ x => (notMem_nodalPts_of_isEmpty x.1 x.2).elim)
    fun _ _ ⟨x, _⟩ => notMem_nodalPts_of_isEmpty x.1 x.2

lemma SmallDiskStructure.mem_dom_of_isEmpty {m : ℕ} {X : NodalSurface m} [IsEmpty X.nodes] (𝒟 : SmallDiskStructure X)
    (c : PlumbingPar X) (p : X.S) : p ∈ 𝒟.dom c := mem_dom_of_not_mem fun x => (notMem_nodalPts_of_isEmpty x.1 x.2).elim

lemma SmallDiskStructure.nodeFree_apply {m : ℕ} {X : NodalSurface m} [IsEmpty X.nodes] (𝒟 : SmallDiskStructure X)
    (c : PlumbingPar X) (p : X.S) : 𝒟.nodeFree c p = 𝒟.proj c p := rfl

lemma SmallDiskStructure.isHolDiffeo_nodeFree {m : ℕ} {X : NodalSurface m} [IsEmpty X.nodes] (𝒟 : SmallDiskStructure X)
    (c : PlumbingPar X) {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k) :
    IsHolDiffeo (𝒟.nodeFree c) k (gluedJ hk) := fun p =>
  ContinuousLinearMap.ext fun v => SmallDiskStructure.proj_holo hk (𝒟.mem_dom_of_isEmpty c p) v

variable {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α α' : StableMap om m 3 (δ 0)}

namespace GoodData

variable {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom} {o' : NodeOrder α'.dom}
  {β β' : ℝ → ℝ} {hβ : IsCutoff β} {hβ' : IsCutoff β'} {hT : TorusConstituents α.dom} {hT' : TorusConstituents α'.dom}

/-- Without nodes the set of the parameters is open: `π_a = id`. -/
theorem mem_params_iff_of_isEmpty [IsEmpty α.dom.nodes] {p : D.ParSp 0} : p ∈ D.params o hβ ↔ p ∈ D.parOpen := by
  rw [mem_params_iff]
  refine ⟨fun h => ⟨h.1, h.2.2.1⟩, fun h => ⟨h.1, ?_, h.2, ?_⟩⟩
  · rw [Subsingleton.elim (p.1 : α.dom.nodes → ℂ) 0, norm_zero]
    exact HolAtlas.neckRadius_pos _
  · funext z
    rw [HolAtlas.projSec, dif_neg]
    rintro ⟨x, -⟩
    exact notMem_nodalPts_of_isEmpty x.1 x.2

/-- Without nodes the map of `α_q` is `exp_u(η)`. -/
lemma fam_u_nodeFree [IsEmpty α.dom.nodes] (q : D.params o hβ) (y : α.dom.S) :
    (fam hT q).u (D.𝒟.proj (gl q).toPlumbing y) = expMap D.L α.u (D.secOf q.1) y :=
  SmallDiskStructure.gluedMap_expMap_core hβ (small_secOf q) fun x => (notMem_nodalPts_of_isEmpty x.1 x.2).elim

/-- **An isomorphism between members of two families, read on the surfaces `S`, `S'` without nodes.** -/
theorem exists_diffeo_of_iso [IsEmpty α.dom.nodes] [IsEmpty α'.dom.nodes] {q : D.params o hβ} {q' : D'.params o' hβ'}
    (Φ : StableMap.Iso (fam hT q) (fam hT' q')) :
    ∃ g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) α.dom.S α'.dom.S ∞, IsHolDiffeo g (str q) (str q') ∧
      (∀ i, g (α.dom.marked i) = α'.dom.marked i) ∧
      (∀ y, expMap D'.L α'.u (D'.secOf q'.1) (g y) = expMap D.L α.u (D.secOf q.1) y) ∧
      ∀ y, D'.𝒟.proj (gl q').toPlumbing (g y) = Φ.φ.φ (D.𝒟.proj (gl q).toPlumbing y) := by
  let ρ := D.𝒟.nodeFree (gl q).toPlumbing
  let ρ' := D'.𝒟.nodeFree (gl q').toPlumbing
  let Φ₀ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D.𝒟.Glued (gl q).toPlumbing) (D'.𝒟.Glued (gl q').toPlumbing) ∞ := Φ.φ.φ
  have h0 : IsHolDiffeo Φ₀ (gluedJ (agreesOn_str q)) (gluedJ (agreesOn_str q')) := Φ.φ.holo
  have key : ∀ y, ρ' ((ρ.trans (Φ₀.trans ρ'.symm)) y) = Φ₀ (ρ y) := fun y => ρ'.apply_symm_apply _
  refine ⟨ρ.trans (Φ₀.trans ρ'.symm), (D.𝒟.isHolDiffeo_nodeFree _ (agreesOn_str q)).trans
    (h0.trans (D'.𝒟.isHolDiffeo_nodeFree _ (agreesOn_str q')).symm), fun i => ?_, fun y => ?_, key⟩
  · refine ρ'.injective ((key _).trans ?_)
    exact Φ.φ.marked i
  · rw [← fam_u_nodeFree (hT := hT') q', ← fam_u_nodeFree (hT := hT) q]
    exact (congrArg (fam hT' q').u (key y)).trans (Φ.comm _)

end GoodData

/-! ## 4. The derivative of `exp_u(η)` -/

/-- `(t, y) ↦ exp_u(η + t ζ)(y)` is smooth near `(0, y₀)`. -/
lemma contMDiffAt_expMap_line {m : ℕ} {X : NodalSurface m} {L : LocalAddition E Q} {u : X.S → Q}
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {η ζ : Section E X} (hη : IsSmoothSection u η) (hζ : IsSmoothSection u ζ)
    (hO : InDomain L u η) (y : X.S) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E) ∞ (fun z : ℝ × X.S => expMap L u (η + z.1 • ζ) z.2) (0, y) := by
  set ψ := chartAt E (u y)
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := HolAtlas.chartAt_mem (u y)
  have hy : u y ∈ ψ.source := mem_chart_source E (u y)
  have a0 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E) ∞ (fun z : ℝ × X.S => ψ (u z.2)) (0, y) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (0, y) (g := fun z => ψ (u z)) (f := Prod.snd)
      (ContMDiffAt.comp (g := ψ) y (contMDiffAt_of_mem_maximalAtlas hψ hy) hu.contMDiffAt) contMDiffAt_snd
  have a1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E) ∞
      (fun z : ℝ × X.S => HolAtlas.rd ψ (u z.2) (η z.2) + z.1 • HolAtlas.rd ψ (u z.2) (ζ z.2)) (0, y) :=
    (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (0, y) (g := fun z => HolAtlas.rd ψ (u z) (η z)) (f := Prod.snd)
      (hη.read hu hψ hy) contMDiffAt_snd).add (contMDiffAt_fst.smul
        (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (0, y) (g := fun z => HolAtlas.rd ψ (u z) (ζ z)) (f := Prod.snd)
          (hζ.read hu hψ hy) contMDiffAt_snd))
  have e : ∀ z : ℝ × X.S, HolAtlas.rd ψ (u z.2) (η z.2) + z.1 • HolAtlas.rd ψ (u z.2) (ζ z.2) =
      HolAtlas.rd ψ (u z.2) ((η + z.1 • ζ) z.2) := fun z => by
    change _ = HolAtlas.rd ψ (u z.2) (η z.2 + z.1 • ζ z.2)
    rw [map_add, map_smul]
  simp only [e] at a1
  have e0 : η + (0 : ℝ) • ζ = η := by rw [zero_smul, add_zero]
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E) ∞
      (fun z : ℝ × X.S => L.ex (vecOf ψ (ψ (u z.2), HolAtlas.rd ψ (u z.2) ((η + z.1 • ζ) z.2)))) (0, y) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E).tangent) (0, y) (g := L.ex) (L.smooth.contMDiffAt (L.isOpen.mem_nhds (by
      rw [vecOf_read hψ hy]; simp only [e0]; exact hO y)))
      (ContMDiffAt.comp (I' := 𝓘(ℝ, E × E)) (0, y) (g := vecOf ψ) ((contMDiffOn_vecOf hψ).contMDiffAt
        ((ψ.open_target.prod isOpen_univ).mem_nhds ⟨ψ.map_source hy, mem_univ _⟩)) (a0.prodMk_space a1))
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [(hu.continuous.comp continuous_snd).continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hy)]
    with z hz
  rw [vecOf_read hψ hz]; rfl

/-- `exp` is differentiable on the fibres. -/
lemma mdifferentiableAt_ex {L : LocalAddition E Q} {q : Q} {v : E} (hv : (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ L.O) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w : E => L.ex ⟨q, w⟩) v :=
  (ContMDiffAt.comp (I' := 𝓘(ℝ, E).tangent) (g := L.ex) v (L.smooth.contMDiffAt (L.isOpen.mem_nhds hv))
    (contMDiff_fibreIncl q).contMDiffAt).mdifferentiableAt (by simp)

/-- The derivative of `t ↦ exp(q, e(t))`. -/
lemma hasMFDerivAt_ex_curve {L : LocalAddition E Q} {q : Q} {e : ℝ → E} {ed : E} (he : HasDerivAt e ed 0)
    (hv : (⟨q, e 0⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ L.O) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => L.ex ⟨q, e t⟩) 0
      ((L.dex q (e 0)).comp (ContinuousLinearMap.toSpanSingleton ℝ ed)) :=
  HasMFDerivAt.comp (0 : ℝ) (g := fun w : E => L.ex ⟨q, w⟩) (f := e) (mdifferentiableAt_ex hv).hasMFDerivAt
    he.hasFDerivAt.hasMFDerivAt

/-- **The derivative of `t ↦ exp_u(η + t ζ)(b(t))`** is `D₂exp(η) ζ + dw(b˙)`, `w = exp_u(η)`. -/
lemma mfderiv_expMap_curve {m : ℕ} {X : NodalSurface m} {L : LocalAddition E Q} {u : X.S → Q}
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {η ζ : Section E X} (hη : IsSmoothSection u η) (hζ : IsSmoothSection u ζ)
    (hO : InDomain L u η) {b : ℝ → X.S} {y : X.S} (hb0 : b 0 = y) (hb : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) b 0) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => expMap L u (η + t • ζ) (b t)) 0 ∧
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => expMap L u (η + t • ζ) (b t)) 0 : ℝ →L[ℝ] E) 1 =
        L.dex (u y) (η y) (ζ y) + (dAt (expMap L u η) y : E2 →L[ℝ] E)
          ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) b 0 : ℝ →L[ℝ] E2) 1) := by
  subst hb0
  let H : ℝ × X.S → Q := fun z => expMap L u (η + z.1 • ζ) z.2
  have hH : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E) H (0, b 0) :=
    (contMDiffAt_expMap_line hu hη hζ hO (b 0)).mdifferentiableAt (by simp)
  have h1 := HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) (0 : ℝ) (g := H) (f := fun t => (t, b t)) hH.hasMFDerivAt
    ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (0 : ℝ)).prodMk hb.hasMFDerivAt)
  refine ⟨h1.mdifferentiableAt, ?_⟩
  have h2 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => expMap L u (η + t • ζ) (b t)) 0 : ℝ →L[ℝ] E) 1 =
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E) H (0, b 0) : ℝ × E2 →L[ℝ] E)
        (1, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) b 0 : ℝ →L[ℝ] E2) 1) := congrArg (fun T : ℝ →L[ℝ] E => T 1) h1.mfderiv
  have h3 := mfderiv_prod_eq_add_apply
    (v := (show ℝ × E2 from (1, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) b 0 : ℝ →L[ℝ] E2) 1))) hH
  have e0 : η + (0 : ℝ) • ζ = η := by rw [zero_smul, add_zero]
  have hc : HasDerivAt (fun t : ℝ => η (b 0) + t • ζ (b 0) : ℝ → E) (ζ (b 0)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ζ (b 0) : E)).const_add (η (b 0) : E)
  have ec : (η (b 0) + (0 : ℝ) • ζ (b 0) : E) = η (b 0) := by rw [zero_smul, add_zero]
  have h4 := hasMFDerivAt_ex_curve (L := L) (q := u (b 0)) hc (by simp only [ec]; exact hO (b 0))
  simp only [ec] at h4
  refine h2.trans (h3.trans ?_)
  refine congrArg₂ (fun a a' : E => a + a') ?_ ?_
  · refine (congrArg (fun T : ℝ →L[ℝ] E => T 1) h4.mfderiv).trans ?_
    change L.dex (u (b 0)) (η (b 0)) ((1 : ℝ) • ζ (b 0)) = _
    rw [one_smul]
  · change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun z => expMap L u (η + (0 : ℝ) • ζ) z) (b 0) : E2 →L[ℝ] E) _ = _
    rw [e0]; rfl

/-! ## 5. The derivative of the transition map -/

/-- The derivative of an sc-smooth map along the line `x + t y`. -/
lemma hasDerivAt_scDeriv_line {A B : ScBanach} {U : Set (A 0)} (hU : IsOpen U) {f : A 0 → B 0} (hf : IsScSmooth U f)
    {z : A 1} (hz : A.toBase 1 z ∈ U) {x : A 0} (hx : x ∈ A.smooth) :
    HasDerivAt (fun t : ℝ => f (A.toBase 1 z + t • x)) (scDeriv U f z x) 0 := by
  obtain ⟨x₁, rfl⟩ := A.mem_smooth_iff.1 hx 1
  have h1 := hasDerivAt_line (p1ncd_hasFDerivAt hU hf.isSc1 hz) x₁
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change _ = f (A.toBase 1 (z + t • x₁))
  rw [map_add, map_smul]

/-- The value of the section `η` of `(a, v, η)` at a point, as a continuous linear map. -/
def GoodData.secAt (D : GoodData α) (y : α.dom.S) : D.ParSp 0 →L[ℝ] E :=
  ⟨(LinearMap.proj y : Section E α.dom →ₗ[ℝ] _) ∘ₗ D.centre.sec ∘ₗ
      (D.incE : D.Eu 0 →ₗ[ℝ] D.centre.sections 0) ∘ₗ LinearMap.snd ℝ D.family.𝔡.E (D.Eu 0) ∘ₗ
        LinearMap.snd ℝ (α.dom.nodes → ℂ) (D.family.𝔡.E × D.Eu 0),
    (D.centre.continuous_sec y).comp (D.incE.continuous.comp (continuous_snd.comp continuous_snd))⟩

lemma GoodData.secAt_apply (D : GoodData α) (y : α.dom.S) (p : D.ParSp 0) : D.secAt y p = D.secOf p y := rfl

/-- The parameter `v` of `(a, v, η)`, as a continuous linear map. -/
def GoodData.defPart (D : GoodData α) : D.ParSp 0 →L[ℝ] D.family.𝔡.E :=
  (ContinuousLinearMap.fst ℝ D.family.𝔡.E (D.Eu 0)).comp
    (ContinuousLinearMap.snd ℝ (α.dom.nodes → ℂ) (D.family.𝔡.E × D.Eu 0))

lemma GoodData.isSmoothSection_secOf [IsEmpty α.dom.nodes] (D : GoodData α) {p : D.ParSp 0} (hp : p ∈ D.ParSp.smooth) :
    IsSmoothSection α.u (D.secOf p) := by
  have h1 := D.centre.isSmoothSection_sec (v := D.secPart 0 p) (D.centre.sections.mem_smooth_iff.2 fun n => by
    obtain ⟨w, rfl⟩ := D.ParSp.mem_smooth_iff.1 hp n
    exact ⟨D.secPart n w, D.toBase_secPart n w⟩)
  have e : D.secPart 0 p = D.incE p.2.2 := by change D.incOp 0 p.2.2 = _; rw [incOp_zero]
  rw [e] at h1; exact h1

/-- The complex structures of a good family depend smoothly on `v`. -/
lemma GoodData.smoothJ_par {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β} (q : D.params o hβ) :
    SmoothJ D.family.𝔡.j q.1.2.1 := D.family.𝔡.smooth _ (D.family.subset (par_mem q)).2

variable [T2Space Q] {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom} {o' : NodeOrder α'.dom}
  {β β' : ℝ → ℝ} {hβ : IsCutoff β} {hβ' : IsCutoff β'} {hT : TorusConstituents α.dom} {hT' : TorusConstituents α'.dom}

open GoodData

/-- The relation of the complex structures for the inverse map. -/
private lemma eq_push_add {m n : ℕ} {X : NodalSurface m} {Y : NodalSurface n}
    {g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S Y.S ∞} {k : AlmostComplexStructure E2 X.S} {k' : AlmostComplexStructure E2 Y.S}
    (hg : IsHolDiffeo g k k') (K A : Omega01 k) (K' : Omega01 k')
    (h : K = Omega01.push hg.symm (K' - (2 * Complex.I) • Omega01.push hg A)) :
    K' = Omega01.push hg (K + (2 * Complex.I) • A) := by
  have e : ∀ B : Omega01 k', Omega01.push hg (Omega01.push hg.symm B) = B := fun B => by
    refine Omega01.ext fun y w => ?_
    change dg g (g.symm y) (dg g.symm (g (g.symm y)) (B.val (g (g.symm y)) (dg g (g.symm y) (dg g.symm y w)))) = _
    rw [dg_dg_symm, g.apply_symm_apply, dg_dg_symm]
  rw [map_add, map_smul, h, e, sub_add_cancel]

/-- `KSfield_variation` with the base points as variables. -/
private lemma KSfield_variation' {m n : ℕ} {X : NodalSurface m} {Y : NodalSurface n}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S Y.S ∞} {b : ℝ → X.S → Y.S} {θ : ℝ → W} {θd : W}
    {j : V → AlmostComplexStructure E2 X.S} {j' : V' → AlmostComplexStructure E2 Y.S}
    {v : ℝ → V} {v' : ℝ → V'} {vd : V} {vd' : V'} {v₀ : V} {v₀' : V'} (e : v 0 = v₀) (e' : v' 0 = v₀')
    (h : SmoothJ j v₀) (h' : SmoothJ j' v₀') (hv : HasDerivAt v vd 0)
    (hv' : HasDerivAt v' vd' 0) (hg : IsHolDiffeo g (j v₀) (j' v₀')) (hb : IsSmoothPath θ b)
    (hθ : HasDerivAt θ θd 0) (h0 : ∀ y, b 0 y = g y)
    (hhol : ∀ y, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ w : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (b t) y : E2 →L[ℝ] E2) ((j (v t)).J y w) =
      (j' (v' t)).J (b t y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (b t) y : E2 →L[ℝ] E2) w))
    {A : Omega01 (j v₀)} (hA : IsDbar (j v₀) (velocity g b) A.val) :
    KSfield j' h' vd' = Omega01.push hg (KSfield j h vd - (2 * Complex.I) • A) := by
  subst e e'
  exact KSfield_variation h h' hv hv' hg hb hθ h0 hhol hA

/-- **The derivative of the transition map between two good families for surfaces without nodes** (Theorem 3.13, (5.63)–(5.65)).
Let `(F, φ)` be a germ of transitions at a smooth point `q₀ = (v, η)`, and let `g : S → S'` be `φ_{q₀}` read on the surfaces.
For every smooth direction `x = (δv, δη)` with `DF(q₀) x = (δv', δη')` there is a vector field `ξ` on `S`, zero at the marked
points, with `Dj'(v') δv' = g_*(Dj(v) δv + 2i ∂̄ξ)` and `D₂exp(η') δη' ∘ g = D₂exp(η) δη + d(exp_u η) ξ`. -/
theorem IsTransitionGerm.exists_velocity [IsEmpty α.dom.nodes] [IsEmpty α'.dom.nodes]
    {f : D.params o hβ → D'.params o' hβ'}
    {φ : ∀ q, D.𝒟.Glued (gl q).toPlumbing → D'.𝒟.Glued (gl (f q)).toPlumbing} {q₀ : D.params o hβ}
    (h : IsTransitionGerm hT hT' f φ q₀) (hs : q₀.1 ∈ D.ParSp.smooth) {W : Set (D.ParSp 0)} (hW : IsOpen W)
    (hqW : q₀.1 ∈ W) {F : D.ParSp 0 → D'.ParSp 0} (hF : IsScSmooth W F)
    (hfF : ∀ q : D.params o hβ, q.1 ∈ W → (f q).1 = F q.1) {z : D.ParSp 1} (hz : D.ParSp.toBase 1 z = q₀.1) :
    ∃ (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) α.dom.S α'.dom.S ∞)
      (hg : IsHolDiffeo g (D.strAt q₀.1) (D'.strAt (f q₀).1)), (∀ i, g (α.dom.marked i) = α'.dom.marked i) ∧
      (∀ y, expMap D'.L α'.u (D'.secOf (f q₀).1) (g y) = expMap D.L α.u (D.secOf q₀.1) y) ∧
      ∀ x ∈ D.ParSp.smooth, ∃ ξ : vfSub α.dom, (∀ i, ξ.1 (α.dom.marked i) = 0) ∧
        KSfield D'.family.𝔡.j (smoothJ_par (f q₀)) (scDeriv W F z x).2.1 =
          Omega01.push hg (KSfield D.family.𝔡.j (smoothJ_par q₀) x.2.1 +
            (2 * Complex.I) • dbarL (D.family.𝔡.j q₀.1.2.1) ξ) ∧
        ∀ y, D'.L.dex (α'.u (g y)) (D'.secOf (f q₀).1 (g y)) (D'.secOf (scDeriv W F z x) (g y)) =
          D.L.dex (α.u y) (D.secOf q₀.1 y) (D.secOf x y) +
            (dAt (expMap D.L α.u (D.secOf q₀.1)) y : E2 →L[ℝ] E) (ξ.1 y) := by
  classical
  obtain ⟨B, _, _, _, θ, W₂, hW₂, hqW₂, hθ, hcore⟩ := h.core
  obtain ⟨sθ, sθ', cs⟩ := hcore q₀ hqW₂
  have : CompleteSpace B := FiniteDimensional.complete ℝ B
  let IsoAt : D.params o hβ → Prop := fun q => ∃ Φ : StableMap.Iso (fam hT q) (fam hT' (f q)), ∀ ζ, Φ.φ.φ ζ = φ q ζ
  -- the diffeomorphisms `φ_q`, read on `S`, `S'`
  have hR : ∀ q, ∃ g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) α.dom.S α'.dom.S ∞, IsoAt q →
      IsHolDiffeo g (str q) (str (f q)) ∧ (∀ i, g (α.dom.marked i) = α'.dom.marked i) ∧
      (∀ y, expMap D'.L α'.u (D'.secOf (f q).1) (g y) = expMap D.L α.u (D.secOf q.1) y) ∧
      ∀ y, D'.𝒟.proj (gl (f q)).toPlumbing (g y) = φ q (D.𝒟.proj (gl q).toPlumbing y) := fun q => by
    by_cases hq : IsoAt q
    · obtain ⟨Φ, hΦ⟩ := hq
      obtain ⟨g, h1, h2, h3, h4⟩ := exists_diffeo_of_iso Φ
      exact ⟨g, fun _ => ⟨h1, h2, h3, fun y => (h4 y).trans (hΦ _)⟩⟩
    · obtain ⟨Φ, -⟩ := h.iso.self_of_nhds
      exact ⟨(exists_diffeo_of_iso Φ).choose, fun h => (hq h).elim⟩
  choose R hR using hR
  obtain ⟨g1, g2, g3, g4⟩ := hR q₀ h.iso.self_of_nhds
  refine ⟨R q₀, g1, g2, g3, fun x hx => ?_⟩
  set g := R q₀ with hgdef
  -- the path `q_t = q₀ + t x`
  let c : ℝ → D.ParSp 0 := fun t => q₀.1 + t • x
  have hc : Continuous c := continuous_const.add (continuous_id.smul continuous_const)
  have hc0 : c 0 = q₀.1 := by change q₀.1 + (0 : ℝ) • x = _; rw [zero_smul, add_zero]
  have hcz : ∀ t, D.ParSp.toBase 1 z + t • x = c t := fun t => by rw [hz]
  let q : ℝ → D.params o hβ := fun t => if ht : c t ∈ D.params o hβ then ⟨c t, ht⟩ else q₀
  have hq : ∀ᶠ t in 𝓝 (0 : ℝ), (q t).1 = c t := by
    have h1 : D.parOpen ∈ 𝓝 (c 0) := by
      rw [hc0]; exact D.isOpen_parOpen.mem_nhds (mem_params_iff_of_isEmpty.1 q₀.2)
    filter_upwards [hc.continuousAt.preimage_mem_nhds h1] with t ht
    change (if ht : c t ∈ D.params o hβ then (⟨c t, ht⟩ : D.params o hβ) else q₀).1 = _
    rw [dif_pos (mem_params_iff_of_isEmpty.2 ht)]
  have hq0 : q 0 = q₀ := Subtype.ext (hq.self_of_nhds.trans hc0)
  have hqc : ContinuousAt q 0 := by
    refine (Topology.IsInducing.subtypeVal.continuousAt_iff).2 ?_
    exact hc.continuousAt.congr (hq.mono fun t ht => ht.symm)
  have hqt : Tendsto q (𝓝 0) (𝓝 q₀) := by have := hqc.tendsto; rwa [hq0] at this
  have hiso : ∀ᶠ t in 𝓝 (0 : ℝ), IsoAt (q t) := hqt.eventually h.iso
  let b : ℝ → α'.dom.S → α.dom.S := fun t => (R (q t)).symm
  have hb0 : ∀ y, b 0 y = g.symm y := fun y => by change (R (q 0)).symm y = _; rw [hq0]
  -- the inverse family is smooth
  have hzW₂ : D.ParSp.toBase 1 z ∈ W₂ := by rw [hz]; exact hqW₂
  have hzW : D.ParSp.toBase 1 z ∈ W := by rw [hz]; exact hqW
  have hθd : HasDerivAt (fun t => θ (q t).1) (scDeriv (F := ScBanach.const B) W₂ θ z x) 0 := by
    refine (hasDerivAt_scDeriv_line hW₂ hθ hzW₂ hx).congr_of_eventuallyEq ?_
    filter_upwards [hq] with t ht
    rw [ht, hcz]
  have hsp : IsSmoothPath (fun t => θ (q t).1) b := by
    obtain ⟨Φ₀, hΦ₀⟩ := h.iso.self_of_nhds
    have hθc : ContinuousAt (fun q : D.params o hβ => θ q.1) q₀ :=
      ContinuousAt.comp (g := θ) (hθ.isSc1.isSc0.continuousOn_base.continuousAt (hW₂.mem_nhds hqW₂)) continuousAt_subtype_val
    let ψ : ∀ q : D.params o hβ, D'.𝒟.Glued (gl (f q)).toPlumbing → D.𝒟.Glued (gl q).toPlumbing := fun q ζ =>
      D.𝒟.nodeFree (gl q).toPlumbing ((R q).symm ((D'.𝒟.nodeFree (gl (f q)).toPlumbing).symm ζ))
    have hψ : ∀ᶠ q in 𝓝 q₀, ∀ ζ, ψ q (φ q ζ) = ζ := by
      filter_upwards [h.iso] with q hq ζ
      obtain ⟨y, rfl⟩ := (D.𝒟.nodeFree (gl q).toPlumbing).surjective ζ
      have h1 : φ q (D.𝒟.nodeFree (gl q).toPlumbing y) = D'.𝒟.nodeFree (gl (f q)).toPlumbing (R q y) :=
        ((hR q hq).2.2.2 y).symm
      change D.𝒟.nodeFree (gl q).toPlumbing ((R q).symm ((D'.𝒟.nodeFree (gl (f q)).toPlumbing).symm
        (φ q (D.𝒟.nodeFree (gl q).toPlumbing y)))) = D.𝒟.nodeFree (gl q).toPlumbing y
      rw [h1, Diffeomorph.symm_apply_apply, Diffeomorph.symm_apply_apply]
    have hinv := CoreSmoothAt.inv cs hθc (sθ.continuousAt hθc) sθ' Φ₀.φ.φ (fun ζ => (hΦ₀ ζ).symm)
      (fun p _ hp => (notMem_nodalPts_of_isEmpty p hp).elim) hψ
    intro y
    obtain ⟨G, hG, -, hGe⟩ := hinv y (D'.𝒟.mem_dom_of_isEmpty _ y) (notMem_nodalPts_of_isEmpty y)
    refine ⟨G, by simp only [hq0]; exact hG, ?_⟩
    have ht : Tendsto (fun w : ℝ × α'.dom.S => (q w.1, w.2)) (𝓝 (0, y)) (𝓝 (q₀, y)) := by
      rw [nhds_prod_eq, nhds_prod_eq]; exact hqt.prodMap tendsto_id
    filter_upwards [ht.eventually hGe] with w hw
    refine (D.𝒟.nodeFree (gl (q w.1)).toPlumbing).injective (Eq.trans ?_ hw.2.symm)
    change _ = D.𝒟.nodeFree (gl (q w.1)).toPlumbing ((R (q w.1)).symm
      ((D'.𝒟.nodeFree (gl (f (q w.1))).toPlumbing).symm (D'.𝒟.nodeFree (gl (f (q w.1))).toPlumbing w.2)))
    rw [Diffeomorph.symm_apply_apply]; rfl
  -- the vector field
  have hY := smoothVectorField_velocity hsp hθd hb0
  let ξ : vfSub α.dom := ⟨pushVF g.symm (velocity g.symm b), hY.push g.symm⟩
  have hξ : ∀ y, ξ.1 y = (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => b t (g y)) 0 : ℝ →L[ℝ] E2) 1 := fun y => by
    change dg g.symm (g y) (dg g (g.symm (g y)) _) = _
    rw [g.symm_apply_apply]; exact dg_symm_dg g y _
  have hpξ : pushVF g ξ.1 = velocity g.symm b := by
    funext y'
    change dg g (g.symm y') (dg g.symm (g (g.symm y')) (velocity g.symm b (g (g.symm y')))) = _
    rw [g.apply_symm_apply, dg_dg_symm]
  -- the derivative of `F`
  have hFd : HasDerivAt (fun t => F (c t)) (scDeriv W F z x) 0 :=
    (hasDerivAt_scDeriv_line hW hF hzW hx).congr_of_eventuallyEq (Eventually.of_forall fun t => by simp only [hcz])
  have hfq : ∀ᶠ t in 𝓝 (0 : ℝ), (f (q t)).1 = F (c t) := by
    have h1 : W ∈ 𝓝 (c 0) := by rw [hc0]; exact hW.mem_nhds hqW
    filter_upwards [hq, hc.continuousAt.preimage_mem_nhds h1] with t ht ht'
    rw [hfF _ (by rw [ht]; exact ht'), ht]
  have hcd : HasDerivAt c x 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add q₀.1
    rw [one_smul] at h1; exact h1
  have hfd : HasDerivAt (fun t => (f (q t)).1) (scDeriv W F z x) 0 := hFd.congr_of_eventuallyEq hfq
  have hqd : HasDerivAt (fun t => (q t).1) x 0 := hcd.congr_of_eventuallyEq hq
  refine ⟨ξ, fun i => ?_, ?_, fun y => ?_⟩
  · -- the marked points are fixed
    have h1 : (fun t => b t (g (α.dom.marked i))) =ᶠ[𝓝 0] fun _ => α.dom.marked i := by
      filter_upwards [hiso] with t ht
      rw [g2 i, ← (hR _ ht).2.1 i]
      exact (R (q t)).symm_apply_apply _
    rw [hξ, h1.mfderiv_eq, mfderiv_const]; rfl
  · -- the complex structures
    have hA : IsDbar (D'.strAt (f q₀).1) (velocity g.symm b) (Omega01.push g1 (dbarL (D.strAt q₀.1) ξ)).val := by
      rw [← hpξ]; exact IsDbar.push g1 ξ.2 (isDbar_dbarL _ ξ)
    have key := KSfield_variation' (j := D'.family.𝔡.j) (j' := D.family.𝔡.j) (v := fun t => (f (q t)).1.2.1)
      (v' := fun t => (q t).1.2.1) (v₀ := (f q₀).1.2.1) (v₀' := q₀.1.2.1) (by simp only [hq0]) (by simp only [hq0])
      (smoothJ_par (f q₀)) (smoothJ_par q₀) (D'.defPart.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd)
      (D.defPart.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hqd) g1.symm hsp hθd hb0 (fun y => by
        filter_upwards [hiso] with t ht w
        exact (hR _ ht).1.symm.apply y w) hA
    exact eq_push_add g1 _ _ _ key
  · -- the maps
    have hbd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => b t (g y)) 0 := by
      obtain ⟨G, hG, hGe⟩ := hsp (g y)
      have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, B).prod 𝓘(ℝ, E2)) (fun t => (θ (q t).1, g y)) 0 :=
        hθd.differentiableAt.mdifferentiableAt.prodMk mdifferentiableAt_const
      have h2 := MDifferentiableAt.comp (I' := 𝓘(ℝ, B).prod 𝓘(ℝ, E2)) (0 : ℝ) (g := G)
        (hG.mdifferentiableAt (by simp)) h1
      refine h2.congr_of_eventuallyEq ?_
      exact (by fun_prop : Continuous fun t : ℝ => (t, g y)).continuousAt.eventually hGe
    have hO : InDomain D.L α.u (D.secOf q₀.1) := inDomain_secOf q₀
    have hO' : InDomain D'.L α'.u (D'.secOf (f q₀).1) := inDomain_secOf (f q₀)
    obtain ⟨-, h2⟩ := mfderiv_expMap_curve (L := D.L) D.centre.smooth (D.isSmoothSection_secOf hs) (D.isSmoothSection_secOf hx) hO
      (b := fun t => b t (g y)) (y := y) (by simp only [hb0]; exact g.symm_apply_apply y) hbd
    have h3 : HasDerivAt (fun t => D'.secAt (g y) (f (q t)).1) (D'.secAt (g y) (scDeriv W F z x)) 0 :=
      (D'.secAt (g y)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd
    have h4 := hasMFDerivAt_ex_curve (L := D'.L) (q := α'.u (g y)) h3 (by simp only [hq0]; exact hO' (g y))
    simp only [hq0] at h4
    have h5 : (fun t => D'.L.ex ⟨α'.u (g y), D'.secAt (g y) (f (q t)).1⟩) =ᶠ[𝓝 0]
        fun t => expMap D.L α.u (D.secOf q₀.1 + t • D.secOf x) (b t (g y)) := by
      filter_upwards [hiso, hq] with t ht ht'
      have k1 := (hR _ ht).2.2.1 (b t (g y))
      have k2 : R (q t) (b t (g y)) = g y := (R (q t)).apply_symm_apply _
      rw [k2] at k1
      refine k1.trans ?_
      have k3 : D.secOf (q t).1 = D.secOf q₀.1 + t • D.secOf x := by
        rw [ht']
        funext y'
        change D.secAt y' (q₀.1 + t • x) = D.secAt y' q₀.1 + t • D.secAt y' x
        rw [map_add, map_smul]
      rw [k3]
    have h6 := congrArg (fun T : ℝ →L[ℝ] E => T 1) (h5.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)))
    have h7 := congrArg (fun T : ℝ →L[ℝ] E => T 1) h4.mfderiv
    have h8 : D'.L.dex (α'.u (g y)) (D'.secOf (f q₀).1 (g y)) ((1 : ℝ) • D'.secOf (scDeriv W F z x) (g y)) = _ :=
      h7.symm.trans (h6.trans h2)
    rw [one_smul] at h8
    rw [hξ]; exact h8

/-- **The derivative of the transition map consists of infinitesimal isomorphisms** (`GoodData.IsInfinitesimalIso`). -/
theorem IsTransitionGerm.exists_isInfinitesimalIso [IsEmpty α.dom.nodes] [IsEmpty α'.dom.nodes]
    {f : D.params o hβ → D'.params o' hβ'}
    {φ : ∀ q, D.𝒟.Glued (gl q).toPlumbing → D'.𝒟.Glued (gl (f q)).toPlumbing} {q₀ : D.params o hβ}
    (h : IsTransitionGerm hT hT' f φ q₀) (hs : q₀.1 ∈ D.ParSp.smooth) {W : Set (D.ParSp 0)} (hW : IsOpen W)
    (hqW : q₀.1 ∈ W) {F : D.ParSp 0 → D'.ParSp 0} (hF : IsScSmooth W F)
    (hfF : ∀ q : D.params o hβ, q.1 ∈ W → (f q).1 = F q.1) {z : D.ParSp 1} (hz : D.ParSp.toBase 1 z = q₀.1)
    (hp : q₀.1 ∈ D.fillDom) (hp' : F q₀.1 ∈ D'.fillDom) :
    ∃ (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) α.dom.S α'.dom.S ∞)
      (hg : IsHolDiffeo g (D.strAt q₀.1) (D'.strAt (F q₀.1))), (∀ i, g (α.dom.marked i) = α'.dom.marked i) ∧
      (∀ y, D'.mapOf (F q₀.1) (g y) = D.mapOf q₀.1 y) ∧
      ∀ x ∈ D.ParSp.smooth, IsInfinitesimalIso hp hp' hg x (scDeriv W F z x) := by
  have key := h.exists_velocity hs hW hqW hF hfF hz
  have e := hfF q₀ hqW
  generalize smoothJ_par (f q₀) = hJ at key
  revert hJ
  rw [e]
  intro hJ key
  exact key

end NodeFree

end GWMemoir.General
