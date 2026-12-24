import GWMemoir.General.SphereDegreeOneTransversal
import GWMemoir.General.SphereDegreeOneSolutions
import GWMemoir.General.SphereProductIntegral
import GWMemoir.General.OrientationTransitionDerivative
import GWMemoir.General.OrientationComplexChange
import GWMemoir.General.ConstantIntegralEvaluation

/-!
# The orientation of the solution set at the spheres of degree one

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), Theorem 1.12 and the
orientation of the Cauchy–Riemann section in its proof, for `Q = S²`, genus `0`, the class of the identity and three marked points.

Let `y` be a solution whose values `w = ev(y)` at the three marked points are different.  Its surface has no nodes and its map `u` is biholomorphic.
The kernel of the linearization consists of holomorphic vector fields along `u`, and the values at the marked points give an isomorphism onto
`T_w(S²)³`.  The complex structure of the tangent space which enters the orientation of the section does not in general commute with the
linearization at `y`; it is compared with a second structure `J'`, for which the linearization and the values are complex linear and which agrees
with the first one on the infinite-dimensional part and modulo it.  So the orientation of the kernel is the complex one of `T_w(S²)³`.

* `GoodData.transport_formOf_scDeriv_fill`: the linearization as the operator `∂̄` on the vector fields along `u`;
* **`GoodData.exists_complexStructure_of_biholomorphic`**: the linearization is onto, the values at the marked points are an isomorphism on its kernel, and `J'`;
* **`ComplexField.tangentOr_eq_of_agree`**: the orientation of the kernel by the structure `J'`;
* `linearization_properties`: index, regularity and transversality in a chart whose model is an open set;
* **`exists_kernelEquiv_of_biholomorphic`**: the kernel in the chart of a family centred at a map without nodes;
* `imageVec_componentObj`: the components of the tangent map of a map into a power;
* `exists_diffeo_of_degree_one`, `GoodData.exists_diffeo_mapOf`: the maps of degree one on surfaces without nodes;
* **`hasKernelFrame_sphere`**, `hasKernelFrame_gwOrientation_sphere`: the kernel is `T_w(S²)³` with its complex orientation;
* `bijOn_imageVec_sphere`: the tangent space of the solution set;
* **`isPos_orTangent_sphere_iff`**: the canonical orientation of the solution set is the product orientation of `(S²)³` under `d ev`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Module TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction StrongRetr
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

/-! ## 1. The derivative of the Cauchy–Riemann section along a line -/

section Line

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [IsManifold 𝓘(ℝ, E2) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {L : LocalAddition E2 Q} {u : X.S → Q} {J : AlmostComplexStructure E2 Q}
  {η ζ : Section E2 X} {c : OpenPartialHomeomorph Q ℂ}

/-- The reading of the derivative `D₂exp(η) ζ` of `t ↦ exp_u(η + tζ)` in the chart `c`. -/
def lineRead (L : LocalAddition E2 Q) (u : X.S → Q) (c : OpenPartialHomeomorph Q ℂ) (η ζ : Section E2 X) (z : X.S) : ℂ :=
  dC c (expMap L u η z) (L.dex (u z) (η z) (ζ z) : E2)

/-- **The derivative in `t` of the differential of `c ∘ exp_u(η + tζ)`** is the differential of `y ↦ Dc (D₂exp(η) ζ)`. -/
theorem hasDerivAt_dC_expMap (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hη : IsSmoothSection u η) (hζ : IsSmoothSection u ζ)
    (hO : InDomain L u η) (hc : HolChart J c) {y : X.S} (hy : expMap L u η y ∈ c.source) :
    HasDerivAt (fun t : ℝ => (dC c (expMap L u (η + t • ζ) y)).comp (dAt (expMap L u (η + t • ζ)) y : E2 →L[ℝ] E2))
      (dC (lineRead L u c η ζ) y) 0 := by
  obtain ⟨φ, hφh, hyφ⟩ := exists_holChart X X.j y
  have hφ := hφh.smoothChart
  have e0 : ∀ z, expMap L u (η + (0 : ℝ) • ζ) z = expMap L u η z := fun z => by rw [zero_smul, add_zero]
  let B : ℝ × X.S → Q := fun z => expMap L u (η + z.1 • ζ) z.2
  have hB : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ B (0, y) := contMDiffAt_expMap_line hu hη hζ hO y
  have hBy : B (0, y) ∈ c.source := by change expMap L u (η + (0 : ℝ) • ζ) y ∈ _; rw [e0]; exact hy
  let H : ℝ × ℂ → ℂ := fun z => c (B (z.1, φ.symm z.2))
  set z₀ := φ y with hz₀
  have hφz : φ.symm z₀ = y := φ.left_inv hyφ
  have hH : ContDiffAt ℝ ∞ H (0, z₀) := by
    rw [← contMDiffAt_iff_contDiffAt]
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) ∞ (fun z : ℝ × ℂ => (z.1, φ.symm z.2)) (0, z₀) :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (0, z₀)
        (hφ.smooth_symm _ (φ.map_source hyφ)) contDiff_snd.contMDiff.contMDiffAt)
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (0, z₀) (g := c) (f := fun z : ℝ × ℂ => B (z.1, φ.symm z.2)) ?_ ?_
    · refine hc.smooth _ ?_
      change B (0, φ.symm z₀) ∈ _
      rw [hφz]; exact hBy
    · refine ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) (0, z₀) (g := B) ?_ h1
      change ContMDiffAt _ _ _ B (0, φ.symm z₀)
      rw [hφz]; exact hB
  have hBn : ∀ᶠ z : ℝ × X.S in 𝓝 (0, y), B z ∈ c.source ∧ ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) 1 B z ∧
      z.2 ∈ φ.source :=
    ((hB.continuousAt.eventually (c.open_source.mem_nhds hBy)).and
      ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hB.of_le (n := ∞) (m := 1) (by exact_mod_cast le_top)))).and
      ((continuousAt_snd (p := ((0 : ℝ), y))).eventually (φ.open_source.mem_nhds hyφ)) |>.mono fun z h => ⟨h.1.1, h.1.2, h.2⟩
  have hHn : ∀ᶠ p : ℝ × ℂ in 𝓝 (0, z₀), ContDiffAt ℝ 2 H p :=
    (hH.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).eventually (by simp)
  let ι : ℂ →L[ℝ] ℝ × ℂ := ContinuousLinearMap.inr ℝ ℝ ℂ
  -- the differential at the time `t`
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), (dC c (expMap L u (η + t • ζ) y)).comp (dAt (expMap L u (η + t • ζ)) y : E2 →L[ℝ] E2) =
      ((fderiv ℝ H (t, z₀)).comp ι).comp (dc φ y) := by
    have a1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ z : ℝ × X.S in 𝓝 (t, y), B z ∈ c.source ∧
        ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) 1 B z ∧ z.2 ∈ φ.source :=
      (Continuous.prodMk_left y).continuousAt.eventually hBn.eventually_nhds
    have a2 : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 H (t, z₀) :=
      (Continuous.prodMk_left z₀).continuousAt.eventually hHn
    filter_upwards [a1, a2] with t b1 b2
    obtain ⟨b3, b4, -⟩ := b1.self_of_nhds
    have k1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (expMap L u (η + t • ζ)) y :=
      ContMDiffAt.mdifferentiableAt (n := 1) (ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) y (g := B) (f := fun z => (t, z))
        b4 (contMDiffAt_const.prodMk contMDiffAt_id)) (by simp)
    have k2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) c (expMap L u (η + t • ζ) y) := (hc.smooth _ b3).mdifferentiableAt (by simp)
    refine (mfderiv_comp y k2 k1).symm.trans ?_
    have k3 : HasFDerivAt (fun z => H (t, z)) ((fderiv ℝ H (t, z₀)).comp ι) z₀ :=
      HasFDerivAt.comp z₀ (b2.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right t z₀)
    have k4 := HasMFDerivAt.comp y (g := fun z => H (t, z)) (f := φ) k3.hasMFDerivAt (hφ.hasMFDerivAt hyφ)
    refine (k4.congr_of_eventuallyEq ?_).mfderiv
    filter_upwards [φ.open_source.mem_nhds hyφ] with z hz
    change c (B (t, z)) = c (B (t, φ.symm (φ z)))
    rw [φ.left_inv hz]
  -- the derivative in `t`
  have hD2 : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) (0, z₀)) (0, z₀) :=
    ((hH.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hpair : HasDerivAt (fun t : ℝ => (t, z₀)) ((1 : ℝ), (0 : ℂ)) 0 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have h2 : HasDerivAt (fun t => ((fderiv ℝ H (t, z₀)).comp ι).comp (dc φ y))
      (((fderiv ℝ (fderiv ℝ H) (0, z₀) (1, 0)).comp ι).comp (dc φ y)) 0 := by
    have k1 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun t => (t, z₀)) hD2 hpair
    simpa using (k1.clm_comp (hasDerivAt_const (0 : ℝ) ι)).clm_comp (hasDerivAt_const (0 : ℝ) (dc φ y))
  refine (h2.congr_of_eventuallyEq h1).congr_deriv ?_
  -- the reading of the velocity
  have h3 : lineRead L u c η ζ =ᶠ[𝓝 y] fun z => fderiv ℝ H (0, φ z) (1, 0) := by
    have a1 : ∀ᶠ z in 𝓝 y, B (0, z) ∈ c.source ∧ ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) 1 B (0, z) ∧ z ∈ φ.source :=
      (Continuous.prodMk_right (0 : ℝ)).continuousAt.eventually hBn
    have a2 : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 H (0, φ z) :=
      (continuousAt_const.prodMk (φ.continuousAt hyφ) : ContinuousAt (fun z => ((0 : ℝ), φ z)) y).eventually hHn
    filter_upwards [a1, a2] with z b1 b2
    have k1 := mfderiv_expMap_curve hu hη hζ hO (b := fun _ => z) rfl mdifferentiableAt_const
    have k2 : HasDerivAt (fun t : ℝ => H (t, φ z)) (fderiv ℝ H (0, φ z) (1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := H) (f := fun t : ℝ => (t, φ z)) (b2.differentiableAt (by simp)).hasFDerivAt
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (φ z)))
    have b1' : expMap L u (η + (0 : ℝ) • ζ) z ∈ c.source := b1.1
    have k3 := HasMFDerivAt.comp (0 : ℝ) (g := c) (f := fun t : ℝ => expMap L u (η + t • ζ) z)
      ((hc.smooth _ b1').mdifferentiableAt (by simp)).hasMFDerivAt k1.1.hasMFDerivAt
    have k4 := hasMFDerivAt_unique k3 (k2.hasFDerivAt.hasMFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun t => by
        change c (B (t, z)) = c (B (t, φ.symm (φ z)))
        rw [φ.left_inv b1.2.2]))
    have k5 := congrArg (fun T : ℝ →L[ℝ] ℂ => T 1) k4
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at k5
    rw [← k5]
    change dC c (expMap L u η z) _ = dC c (expMap L u (η + (0 : ℝ) • ζ) z)
      ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t : ℝ => expMap L u (η + t • ζ) z) 0 : ℝ →L[ℝ] E2) 1)
    rw [k1.2]
    have k6 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun _ : ℝ => z) 0 : ℝ →L[ℝ] E2) = 0 := mfderiv_const
    have k7 : (dAt (expMap L u η) z : E2 →L[ℝ] E2) (0 : E2) = 0 := map_zero _
    rw [k6, zero_apply]
    change _ = dC c (expMap L u (η + (0 : ℝ) • ζ) z) ((L.dex (u z) (η z) (ζ z) : E2) + (dAt (expMap L u η) z : E2 →L[ℝ] E2) (0 : E2))
    rw [k7, add_zero, e0]
  have h4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun z => fderiv ℝ H (0, φ z) (1, 0)) y
      (((ContinuousLinearMap.apply ℝ ℂ (((1 : ℝ), (0 : ℂ)))).comp ((fderiv ℝ (fderiv ℝ H) (0, z₀)).comp ι)).comp (dc φ y)) := by
    have k1 : HasFDerivAt (fun z => fderiv ℝ H (0, z) (1, 0))
        ((ContinuousLinearMap.apply ℝ ℂ (((1 : ℝ), (0 : ℂ)))).comp ((fderiv ℝ (fderiv ℝ H) (0, z₀)).comp ι)) z₀ :=
      (ContinuousLinearMap.apply ℝ ℂ (((1 : ℝ), (0 : ℂ)))).hasFDerivAt.comp z₀
        (HasFDerivAt.comp z₀ hD2 (hasFDerivAt_prodMk_right (0 : ℝ) z₀))
    exact HasMFDerivAt.comp y (g := fun z => fderiv ℝ H (0, z) (1, 0)) (f := φ) k1.hasMFDerivAt (hφ.hasMFDerivAt hyφ)
  have h5 : dC (lineRead L u c η ζ) y = _ := (h4.congr_of_eventuallyEq h3).mfderiv
  rw [h5]
  refine ContinuousLinearMap.ext fun v => ?_
  exact (hH.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)).eq _ _

end Line

section LineCR

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [IsManifold 𝓘(ℝ, E2) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {L : LocalAddition E2 Q} {u : X.S → Q} {J : AlmostComplexStructure E2 Q}
  {η ζ : Section E2 X} {c : OpenPartialHomeomorph Q ℂ}

/-- A product of a continuous path of operators and a differentiable path which is `0` at `t = 0`. -/
private lemma hasDerivAt_comp_of_zero {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] {S : ℝ → A →L[ℝ] B} {S' : A →L[ℝ] B} {K : ℝ → B →L[ℝ] C} (hS : HasDerivAt S S' 0)
    (h0 : S 0 = 0) (hK : ContinuousAt K 0) : HasDerivAt (fun t => (K t).comp (S t)) ((K 0).comp S') 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hS ⊢
  have h1 : Tendsto K (𝓝[≠] (0 : ℝ)) (𝓝 (K 0)) := hK.tendsto.mono_left nhdsWithin_le_nhds
  have h2 := (((ContinuousLinearMap.compL ℝ A B C).isBoundedBilinearMap.continuous.tendsto (K 0, S')).comp (h1.prodMk_nhds hS))
  refine h2.congr fun t => ?_
  simp only [zero_add, h0, sub_zero, ContinuousLinearMap.comp_zero]
  exact (ContinuousLinearMap.comp_smul _ _ _)

/-- `Dc ∘ Γ(exp_q(a), q)` is continuous along a line in the fibre. -/
private lemma continuousAt_dC_transport (hc : HolChart J c) {q : Q} {a b : E2} (hO : (⟨q, a⟩ : TangentBundle 𝓘(ℝ, E2) Q) ∈ L.O)
    (hq : L.ex ⟨q, a⟩ ∈ c.source) :
    ContinuousAt (fun t : ℝ => (dC c (L.ex ⟨q, a + t • b⟩)).comp (L.transport J q (a + t • b) : E2 →L[ℝ] E2)) 0 := by
  let g : E2 → ℂ := fun w => c (L.ex ⟨q, w⟩)
  have hg : ContDiffAt ℝ ∞ g a := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := c) a (hc.smooth _ hq) (ContMDiffAt.comp (I' := 𝓘(ℝ, E2).tangent) (g := L.ex) a
      (L.smooth.contMDiffAt (L.isOpen.mem_nhds hO)) (contMDiff_fibreIncl q).contMDiffAt)
  have hl : ContinuousAt (fun t : ℝ => a + t • b) 0 := by fun_prop
  have hl0 : a + (0 : ℝ) • b = a := by simp
  have h1 : ContinuousAt (fun t : ℝ => fderiv ℝ g (a + t • b)) 0 :=
    ContinuousAt.comp (g := fderiv ℝ g) (by rw [hl0]; exact (hg.fderiv_right (m := ∞) (by simp)).continuousAt) hl
  have h2 : ContinuousAt (fun t : ℝ => (1 / 2 : ℝ) • (fderiv ℝ g (a + t • b) - (mulI : ℂ →L[ℝ] ℂ).comp ((fderiv ℝ g (a + t • b)).comp (J.J q)))) 0 :=
    (h1.sub ((continuousAt_const (y := (mulI : ℂ →L[ℝ] ℂ))).clm_comp
      (h1.clm_comp (continuousAt_const (y := (J.J q : E2 →L[ℝ] E2)))))).const_smul (1 / 2 : ℝ)
  refine h2.congr ?_
  have hO' : ∀ᶠ t in 𝓝 (0 : ℝ), (⟨q, a + t • b⟩ : TangentBundle 𝓘(ℝ, E2) Q) ∈ L.O :=
    (ContinuousAt.comp (g := fun w : E2 => (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E2) Q)) (contMDiff_fibreIncl q).continuous.continuousAt hl).eventually
      (L.isOpen.mem_nhds (by change (⟨q, a + (0 : ℝ) • b⟩ : TangentBundle 𝓘(ℝ, E2) Q) ∈ _; rw [hl0]; exact hO))
  have hq' : ∀ᶠ t in 𝓝 (0 : ℝ), L.ex ⟨q, a + t • b⟩ ∈ c.source := by
    have k1 : ContinuousAt (fun w : E2 => L.ex ⟨q, w⟩) a := (mdifferentiableAt_ex hO).continuousAt
    exact (ContinuousAt.comp (g := fun w : E2 => L.ex ⟨q, w⟩) (by rw [hl0]; exact k1) hl).eventually
      (c.open_source.mem_nhds (by change L.ex ⟨q, a + (0 : ℝ) • b⟩ ∈ _; rw [hl0]; exact hq))
  filter_upwards [hO', hq'] with t h3 h4
  have h5 : fderiv ℝ g (a + t • b) = (dC c (L.ex ⟨q, a + t • b⟩)).comp (L.dex q (a + t • b) : E2 →L[ℝ] E2) :=
    mfderiv_eq_fderiv.symm.trans (HasMFDerivAt.comp (I' := 𝓘(ℝ, E2)) (a + t • b) (g := c) (f := fun w : E2 => L.ex ⟨q, w⟩)
      ((hc.smooth _ h4).mdifferentiableAt (by simp)).hasMFDerivAt (mdifferentiableAt_ex h3).hasMFDerivAt).mfderiv
  rw [h5]
  refine ContinuousLinearMap.ext fun v => ?_
  have h6 : (L.transport J q (a + t • b) : E2 →L[ℝ] E2) v = (1 / 2 : ℝ) • ((L.dex q (a + t • b) v : E2) -
    J.J (L.ex ⟨q, a + t • b⟩) (L.dex q (a + t • b) (J.J q v))) := rfl
  change (1 / 2 : ℝ) • (dC c (L.ex ⟨q, a + t • b⟩) (L.dex q (a + t • b) v) - Complex.I * dC c (L.ex ⟨q, a + t • b⟩) (L.dex q (a + t • b) (J.J q v))) =
    dC c (L.ex ⟨q, a + t • b⟩) ((L.transport J q (a + t • b) : E2 →L[ℝ] E2) v)
  rw [h6, map_smul, map_sub]
  exact congrArg (fun z : ℂ => (1 / 2 : ℝ) • (dC c (L.ex ⟨q, a + t • b⟩) (L.dex q (a + t • b) v) - z)) (hc.holo _ h4 _).symm

/-- **The derivative of the Cauchy–Riemann section along a line** `(κ(t), η + tζ)`, read in a holomorphic chart `c`, at a point where
`w = exp_u(η)` is holomorphic for `κ(0)`: with `r = Dc (D₂exp(η) ζ)`,
`2 Dc Γ S˙ δ = dr + i dr ∘ κ(0) + i Dc ∘ dw ∘ κ˙`. -/
theorem dC_derivative_crSection (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hη : IsSmoothSection u η) (hζ : IsSmoothSection u ζ)
    (hO : InDomain L u η) (hc : HolChart J c) {y : X.S} (hy : expMap L u η y ∈ c.source) (hn : y ∉ nodalPts X)
    {κ : ℝ → AlmostComplexStructure E2 X.S} {A : E2 →L[ℝ] E2} (hκ : HasDerivAt (fun t => (κ t).J y) A 0)
    (hhol : dbarStr J (κ 0) (expMap L u η) y = 0)
    (hT : ∀ᶠ t : ℝ in 𝓝 0, IsUnit (L.transport J (u y) ((η + t • ζ) y))) (hδ : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (deltaMap X (κ t) y))
    {S' : E2 →L[ℝ] E2} (hS : HasDerivAt (fun t : ℝ => crSection u J L (κ t) (η + t • ζ) y) S' 0) (v : E2) :
    2 * dC c (expMap L u η y) ((L.transport J (u y) (η y) : E2 →L[ℝ] E2) (S' (deltaMap X (κ 0) y v))) =
      dC (lineRead L u c η ζ) y v + Complex.I * dC (lineRead L u c η ζ) y ((κ 0).J y v) +
        Complex.I * dC c (expMap L u η y) ((dAt (expMap L u η) y : E2 →L[ℝ] E2) (A v)) := by
  have e0 : η + (0 : ℝ) • ζ = η := by rw [zero_smul, add_zero]
  -- the left hand side
  let K : ℝ → E2 →L[ℝ] ℂ := fun t => (dC c (expMap L u (η + t • ζ) y)).comp (L.transport J (u y) ((η + t • ζ) y) : E2 →L[ℝ] E2)
  have hK : ContinuousAt K 0 := continuousAt_dC_transport (a := η y) (b := ζ y) hc (hO y) hy
  have hS0 : crSection u J L (κ 0) (η + (0 : ℝ) • ζ) y = 0 := by
    rw [crSection_off hn, e0, hhol, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]
  have hδ' : HasDerivAt (fun t => deltaMap X (κ t) y) (-((1 / 2 : ℝ) • (X.j.J y).comp A)) 0 := by
    have h5 := (ContinuousLinearMap.compL ℝ E2 E2 E2 (X.j.J y)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hκ
    have h6 := (h5.const_sub (1 : E2 →L[ℝ] E2)).const_smul (1 / 2 : ℝ)
    rw [smul_neg] at h6
    exact h6
  have h1 := (hasDerivAt_comp_of_zero hS hS0 hK).clm_comp hδ'
  simp only [hS0, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero] at h1
  -- the right hand side
  let F : ℝ → E2 →L[ℝ] ℂ := fun t => (dC c (expMap L u (η + t • ζ) y)).comp (dAt (expMap L u (η + t • ζ)) y : E2 →L[ℝ] E2)
  have hF : HasDerivAt F (dC (lineRead L u c η ζ) y) 0 := hasDerivAt_dC_expMap hu hη hζ hO hc hy
  have h2 := (hF.add ((hasDerivAt_const (0 : ℝ) (mulI : ℂ →L[ℝ] ℂ)).clm_comp (hF.clm_comp hκ))).const_smul (1 / 2 : ℝ)
  have hsrc : ∀ᶠ t : ℝ in 𝓝 0, expMap L u (η + t • ζ) y ∈ c.source := by
    have k1 : ContinuousAt (fun t : ℝ => expMap L u (η + t • ζ) y) 0 :=
      (mfderiv_expMap_curve hu hη hζ hO (b := fun _ => y) rfl mdifferentiableAt_const).1.continuousAt
    exact k1.eventually (c.open_source.mem_nhds (by simp only [e0]; exact hy))
  have h3 := (h1.congr_of_eventuallyEq (f₁ := fun t => (1 / 2 : ℝ) • (F t + (mulI : ℂ →L[ℝ] ℂ).comp ((F t).comp ((κ t).J y)))) (by
    filter_upwards [hT, hδ, hsrc] with t a1 a2 a3
    refine ContinuousLinearMap.ext fun v => ?_
    have b1 : ∀ b, (L.transport J (u y) ((η + t • ζ) y) : E2 →L[ℝ] E2) (Ring.inverse (L.transport J (u y) ((η + t • ζ) y)) b) = b :=
      fun b => congrArg (fun T : E2 →L[ℝ] E2 => T b) (Ring.mul_inverse_cancel _ a1)
    have b2 : ∀ b, Ring.inverse (deltaMap X (κ t) y) (deltaMap X (κ t) y b) = b :=
      fun b => congrArg (fun T : E2 →L[ℝ] E2 => T b) (Ring.inverse_mul_cancel _ a2)
    symm
    change dC c (expMap L u (η + t • ζ) y) ((L.transport J (u y) ((η + t • ζ) y) : E2 →L[ℝ] E2)
      (crSection u J L (κ t) (η + t • ζ) y (deltaMap X (κ t) y v))) = _
    rw [crSection_off hn]
    change dC c (expMap L u (η + t • ζ) y) ((L.transport J (u y) ((η + t • ζ) y) : E2 →L[ℝ] E2)
      (Ring.inverse (L.transport J (u y) ((η + t • ζ) y)) (dbarStr J (κ t) (expMap L u (η + t • ζ)) y
        (Ring.inverse (deltaMap X (κ t) y) (deltaMap X (κ t) y v))))) = _
    rw [b1, b2]
    change dC c (expMap L u (η + t • ζ) y) ((1 / 2 : ℝ) • ((dAt (expMap L u (η + t • ζ)) y : E2 →L[ℝ] E2) v +
      J.J (expMap L u (η + t • ζ) y) ((dAt (expMap L u (η + t • ζ)) y : E2 →L[ℝ] E2) ((κ t).J y v)))) = _
    rw [map_smul, map_add, hc.holo _ a3]
    rfl)).unique h2
  have h4 := congrArg (fun T : E2 →L[ℝ] ℂ => T v) h3
  have eK : K 0 = (dC c (expMap L u η y)).comp (L.transport J (u y) (η y) : E2 →L[ℝ] E2) := by simp only [K, e0]
  have eF : F 0 = (dC c (expMap L u η y)).comp (dAt (expMap L u η) y : E2 →L[ℝ] E2) := by simp only [F, e0]
  rw [eK, eF] at h4
  simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply, ContinuousLinearMap.zero_comp, zero_add, mulI_apply, map_add] at h4
  rw [h4, Complex.real_smul]
  push_cast
  ring

end LineCR

/-! ## 2. The linearized operator at a biholomorphic map -/

namespace GoodData

section Biholomorphic

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [IsManifold 𝓘(ℝ, E2) ∞ Q]
  {om : SymplecticForm E2 Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} [IsEmpty α.dom.nodes]
  (D : GoodData α) {J : AlmostComplexStructure E2 Q} {β : ℝ → ℝ} (hβ : IsCutoff β) (hU : D.IsShort J) (hR : D.IsWithinExpRadius)
  {g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) α.dom.S Q ∞} {p : D.ParSp 0}

include hU in
private lemma inDomain_of_fillDom (hp : p ∈ D.fillDom) : InDomain D.L α.u (D.secOf p) := fun y => by
  obtain ⟨ε, h1, h2⟩ := id hU
  exact (h1 _ (h2 _ hp.1.2 y)).1

private lemma secOf_line (p x : D.ParSp 0) (t : ℝ) : D.secOf (p + t • x) = D.secOf p + t • D.secOf x := by
  change D.centre.sec (D.incE (p.2.2 + t • x.2.2)) = _
  rw [map_add, map_smul, map_add, map_smul]; rfl

include hU in
/-- The derivatives `D₂exp(η) η˙` at a biholomorphic map `w = exp_u(η)` are images `dw(X)` of smooth vector fields. -/
theorem exists_field_of_valOf (hg : ∀ y, g y = D.mapOf p y) (hp : p ∈ D.fillDom) (hps : p ∈ D.ParSp.smooth) {x : D.ParSp 0}
    (hx : x ∈ D.ParSp.smooth) : ∃ ξ : vfSub α.dom, ∀ y, dg g y (ξ.1 y) = D.valOf p x y := by
  have hη := D.isSmoothSection_secOf hps
  have hζ := D.isSmoothSection_secOf hx
  have hO := D.inDomain_of_fillDom hU hp
  let b : ℝ → α.dom.S → Q := fun t y => expMap D.L α.u (D.secOf p + t • D.secOf x) y
  have h0 : ∀ y, b 0 y = g y := fun y => by
    change expMap D.L α.u (D.secOf p + (0 : ℝ) • D.secOf x) y = _
    rw [zero_smul, add_zero, hg]; rfl
  have hb : IsSmoothPath (fun t : ℝ => t) b := fun y =>
    ⟨fun z => b z.1 z.2, contMDiffAt_expMap_line D.centre.smooth hη hζ hO y, Eventually.of_forall fun _ => rfl⟩
  refine ⟨⟨velocity g b, smoothVectorField_velocity hb (hasDerivAt_id _) h0⟩, fun y => ?_⟩
  have h1 := (mfderiv_expMap_curve D.centre.smooth hη hζ hO (b := fun _ => y) rfl mdifferentiableAt_const).2
  have h2 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun _ : ℝ => y) 0 : ℝ →L[ℝ] E2) = 0 := mfderiv_const
  have h3 : (dAt (expMap D.L α.u (D.secOf p)) y : E2 →L[ℝ] E2) (0 : E2) = 0 := map_zero _
  have h4 := dg_dg_symm g (g y) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => b t y) 0 (1 : ℝ))
  rw [g.symm_apply_apply] at h4
  refine h4.trans (h1.trans ?_)
  rw [h2]
  change (D.L.dex (α.u y) (D.secOf p y) (D.secOf x y) : E2) + (dAt (expMap D.L α.u (D.secOf p)) y : E2 →L[ℝ] E2) (0 : E2) = _
  rw [h3, add_zero]; rfl

include hR in
/-- **The linearized operator at a biholomorphic map** `w = exp_u(η) : (S, j(v)) → (Q, J)`: for a tangent vector `(v˙, η˙)` with
`D₂exp(η) η˙ = dw(ξ)` it is `dw ∘ (∂̄ξ + (i/2) Dj(v) v˙)`, up to the isomorphisms `Γ` and `δ` of the definition of the section. -/
theorem transport_formOf_scDeriv_fill (hg : ∀ y, g y = D.mapOf p y) (hhol : IsHolDiffeo g (D.strAt p) J) (hp : p ∈ D.fillDom)
    (hps : p ∈ D.ParSp.smooth) {z : D.ParSp 1} (hz : D.ParSp.toBase 1 z = p) {x : D.ParSp 0} (hx : x ∈ D.ParSp.smooth)
    {ξ : vfSub α.dom} (hξ : ∀ y, dg g y (ξ.1 y) = D.valOf p x y) (y : α.dom.S) (v : E2) :
    (D.L.transport J (α.u y) (D.secOf p y) : E2 →L[ℝ] E2)
        (D.formOf J (scDeriv D.fillDom (fill hβ hU) z x) y (deltaMap α.dom (D.strAt p) y v)) =
      dg g y ((dbarL (D.strAt p) ξ - D.defForm hp x.2.1).val y v) := by
  subst hz
  set p := D.ParSp.toBase 1 z
  have hη := D.isSmoothSection_secOf hps
  have hζ := D.isSmoothSection_secOf hx
  have hO := D.inDomain_of_fillDom hU hp
  have hgw : (g : α.dom.S → Q) = expMap D.L α.u (D.secOf p) := funext hg
  obtain ⟨c, hc, hcy⟩ : ∃ c : OpenPartialHomeomorph Q ℂ, HolChart J c ∧ g y ∈ c.source := by
    obtain ⟨ψ, hψ, hy⟩ := exists_holChart α.dom (D.strAt p) y
    refine ⟨_, hψ.compDiffeo hhol.symm, ?_⟩
    simpa using hy
  have hn : y ∉ nodalPts α.dom := notMem_nodalPts_of_isEmpty y
  have hsm := D.family.𝔡.smooth _ (D.v_mem_of_fillDom hp)
  let κ : ℝ → AlmostComplexStructure E2 α.dom.S := fun t => D.family.𝔡.j (p.2.1 + t • x.2.1)
  have hκ0 : κ 0 = D.strAt p := congrArg D.family.𝔡.j (by rw [zero_smul, add_zero])
  have hκ : HasDerivAt (fun t => (κ t).J y) ((D.ksAt hp x.2.1).val y) 0 :=
    hasDerivAt_line ((SmoothFamilyAt.contDiffAt hsm y).differentiableAt (by simp)).hasFDerivAt x.2.1
  have hline : Continuous fun t : ℝ => p + t • x := by fun_prop
  have hdom : ∀ᶠ t : ℝ in 𝓝 0, p + t • x ∈ D.fillDom :=
    hline.continuousAt.preimage_mem_nhds (by rw [zero_smul, add_zero]; exact D.isOpen_fillDom.mem_nhds hp)
  -- the section along the line
  have h1 := hasDerivAt_scDeriv_line D.isOpen_fillDom (isScSmooth_fill hβ hU) hp hx
  let ev : D.Fu J 0 →L[ℝ] (E2 →L[ℝ] E2) :=
    ⟨(LinearMap.proj y : Form E2 α.dom →ₗ[ℝ] _).comp (D.formOf J), D.centre.continuous_form y⟩
  have h2 : HasDerivAt (fun t : ℝ => crSection α.u J D.L (κ t) (D.secOf p + t • D.secOf x) y)
      (D.formOf J (scDeriv D.fillDom (fill hβ hU) z x) y) 0 := by
    refine (ev.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).congr_of_eventuallyEq ?_
    filter_upwards [hdom] with t ht
    have h3 : y ∈ D.A.glueCore (p + t • x).1 := fun q => (notMem_nodalPts_of_isEmpty _ q.2).elim
    change _ = D.formOf J (fill hβ hU (p + t • x)) y
    rw [formOf_fill hβ hU ht, HolAtlas.filledCR_core h3, D.secOf_line]
    rfl
  have h4 : dbarStr J (κ 0) (expMap D.L α.u (D.secOf p)) y = 0 := by
    rw [hκ0, ← hgw]
    refine ContinuousLinearMap.ext fun w => ?_
    have k1 : dg g y ((D.strAt p).J y w) = J.J (g y) (dg g y w) := hhol.apply y w
    change (1 / 2 : ℝ) • (dg g y w + J.J (g y) (dg g y ((D.strAt p).J y w))) = 0
    rw [k1]
    have k2 : J.J (g y) (J.J (g y) (dg g y w)) = -(dg g y w) := congrArg (fun T : E2 →L[ℝ] E2 => T (dg g y w)) (J.sq (g y))
    rw [k2, add_neg_cancel, smul_zero]
  have h5 := dC_derivative_crSection (c := c) D.centre.smooth hη hζ hO hc (by rw [← hgw]; exact hcy) hn hκ h4
    (by filter_upwards [hdom] with t ht
        have k1 := (D.units_secOf hU hR ht y ⟨zero_le_one, le_rfl⟩).1.2
        rw [one_smul, D.secOf_line] at k1
        exact k1)
    (by filter_upwards [hdom] with t ht; exact D.isUnit_deltaMap (D.v_mem_of_fillDom ht) y) h2 v
  rw [hκ0] at h5
  -- the vector field in the chart
  have hφ := hc.compDiffeo hhol
  set φ := g.toHomeomorph.toOpenPartialHomeomorph.trans c with hφd
  have hyφ : y ∈ φ.source := by simpa [hφd] using hcy
  have k1 : ∀ q ∈ φ.source, ∀ w, dC φ q w = dC c (g q) (dg g q w) := fun q hq w => by
    have hq' : g q ∈ c.source := by simpa [hφd] using hq
    exact congrArg (fun T => T w) (mfderiv_comp q ((hc.smooth _ hq').mdifferentiableAt (by simp))
      (g.contMDiffAt.mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g q))
  have k2 : lineRead D.L α.u c (D.secOf p) (D.secOf x) =ᶠ[𝓝 y] readVF φ ξ.1 := by
    filter_upwards [φ.open_source.mem_nhds hyφ] with q hq
    rw [readVF, k1 q hq, hξ, lineRead, ← hgw]; rfl
  have k3 : dC (lineRead D.L α.u c (D.secOf p) (D.secOf x)) y = dC (readVF φ ξ.1) y := k2.mfderiv_eq
  have k4 := isDbar_dbarL (D.strAt p) ξ φ hφ y hyφ v
  have hinj : ∀ a b : E2, dC c (g y) a = dC c (g y) b → a = b := fun a b hab => by
    have := congrArg (dci c (g y)) hab
    exact (hc.smoothChart.dci_dc hcy a).symm.trans (this.trans (hc.smoothChart.dci_dc hcy b))
  refine hinj _ _ ?_
  have k5 : (dbarL (D.strAt p) ξ - D.defForm hp x.2.1).val y v =
      (dbarL (D.strAt p) ξ).val y v + (1 / 2 : ℝ) • (D.strAt p).J y ((D.ksAt hp x.2.1).val y v) := by
    have e1 : (dbarL (D.strAt p) ξ - D.defForm hp x.2.1).val y v =
      (dbarL (D.strAt p) ξ).val y v - (D.defForm hp x.2.1).val y v := rfl
    rw [e1, defForm_apply, Omega01.smul_apply]
    simp [sub_neg_eq_add]
  rw [k5, map_add, map_add, map_smul, map_smul, ← k1 y hyφ, hhol.apply, hc.holo _ hcy]
  rw [k3, ← k4, ← hgw] at h5
  have k6 : (dAt (g : α.dom.S → Q) y : E2 →L[ℝ] E2) ((D.ksAt hp x.2.1).val y v) = dg g y ((D.ksAt hp x.2.1).val y v) := rfl
  rw [k6] at h5
  rw [Complex.real_smul]
  push_cast
  linear_combination (1 / 2) * h5

end Biholomorphic

end GoodData

/-! ## 3. The kernel at a biholomorphic map -/

namespace GoodData

section Kernel

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [IsManifold 𝓘(ℝ, E2) ∞ Q]
  {om : SymplecticForm E2 Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}
  (D : GoodData α) {J : AlmostComplexStructure E2 Q} (hJ : IsTame om J) {β : ℝ → ℝ} (hβ : IsCutoff β) (hU : D.IsShort J)
  (hR : D.IsWithinExpRadius) (hcx : D.family.𝔡.IsComplex)
  {g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) α.dom.S Q ∞} {p : D.ParSp 0}

include hJ in
/-- **The constraints are `0`** if the target has dimension `2`. -/
theorem subsingleton_constr (hp : p ∈ D.orientedSet hJ) (i : Fin D.constr.ns) : Subsingleton (D.constr.H i) := by
  obtain ⟨N, -, -⟩ := D.exists_constrIso hJ hp i
  have h1 := N.finrank_eq
  rw [Module.finrank_prod] at h1
  exact (finrank_zero_iff (R := ℝ)).1 (by omega)

include hJ in
/-- The finite-dimensional part consists of the deformations. -/
theorem finitePart_eq_zero_iff_of_biholomorphic [IsEmpty α.dom.nodes] (hp : p ∈ D.orientedSet hJ) {x : D.ParSp 0} :
    D.finitePart x = 0 ↔ x.2.1 = 0 := by
  refine ⟨fun h => congrArg (fun q => q.2.1) h, fun h => ?_⟩
  exact Prod.ext (Subsingleton.elim _ _) (Prod.ext h (funext fun i => (D.subsingleton_constr hJ hp i).elim _ _))

variable [IsEmpty α.dom.nodes]

include hJ in
/-- A field `ξ` with `dw(ξ) = D₂exp(η) η˙` vanishes at the constraints. -/
private lemma field_eq_zero (hp : p ∈ D.orientedSet hJ) {x : D.ParSp 0} (hx : ∀ l, D.valOf p x (α.dom.marked l) = 0)
    {ξ : vfSub α.dom} (hξ : ∀ y, dg g y (ξ.1 y) = D.valOf p x y) : ∀ y ∈ range α.dom.marked ∪ range D.constr.pt, ξ.1 y = 0 := by
  have key : ∀ y, D.valOf p x y = 0 → ξ.1 y = 0 := fun y hy => by
    rw [← dg_symm_dg g y (ξ.1 y), hξ, hy]; exact map_zero _
  rintro _ (⟨l, rfl⟩ | ⟨i, rfl⟩)
  · exact key _ (hx l)
  · refine key _ ?_
    have h1 : (D.secOf x (D.constr.pt i) : E2) = 0 := by
      rw [← D.finitePart_value]
      exact congrArg Subtype.val ((D.subsingleton_constr hJ hp i).elim ((D.finitePart x).2.2 i) 0)
    rw [valOf_apply, h1]; exact map_zero _

include hcx in
/-- The classes of the forms `Dj(v) v˙` determine `v˙`, and `v˙ ↦ [Dj(v) v˙]` is complex linear. -/
private lemma eq_I_smul_of_dbarL (hp : p ∈ D.orientedSet hJ) {v v' : D.family.𝔡.E} {ξ : vfSub α.dom}
    (h0 : ∀ y ∈ range α.dom.marked ∪ range D.constr.pt, ξ.1 y = 0)
    (h : D.defForm (D.orientedSet_subset hJ hp) v' = Complex.I • D.defForm (D.orientedSet_subset hJ hp) v + dbarL (D.strAt p) ξ) :
    v' = Complex.I • v := by
  let s := D.sliceAt hJ hcx hp
  refine s.bij.1 ?_
  have h1 := s.cx v
  refine Eq.trans ?_ h1.symm
  change mkH1 (D.strAt p) _ (D.defForm _ v') = Complex.I • mkH1 (D.strAt p) _ (D.defForm _ v)
  have h2 : mkH1 (D.strAt p) (range α.dom.marked ∪ range s.pt) (dbarL (D.strAt p) ξ) = 0 := mk_dbarL_eq_zero h0
  rw [h, map_add, mkH1_I_smul, h2, add_zero]

include hR in
/-- **`Df̂(p) x' = J Df̂(p) x`** in terms of the vector fields: `∂̄ξ' + (i/2) Dj v˙' = i (∂̄ξ + (i/2) Dj v˙)`. -/
theorem scDeriv_eq_jForm_iff (hg : ∀ y, g y = D.mapOf p y) (hhol : IsHolDiffeo g (D.strAt p) J) (hp : p ∈ D.fillDom)
    (hps : p ∈ D.ParSp.smooth) {z : D.ParSp 1} (hz : D.ParSp.toBase 1 z = p) {x x' : D.ParSp 0} (hx : x ∈ D.ParSp.smooth)
    (hx' : x' ∈ D.ParSp.smooth) {ξ ξ' : vfSub α.dom} (hξ : ∀ y, dg g y (ξ.1 y) = D.valOf p x y)
    (hξ' : ∀ y, dg g y (ξ'.1 y) = D.valOf p x' y) :
    scDeriv D.fillDom (fill hβ hU) z x' = D.centre.jForm (D.isMatched_JJ J) 0 (scDeriv D.fillDom (fill hβ hU) z x) ↔
      dbarL (D.strAt p) ξ' - D.defForm hp x'.2.1 = Complex.I • (dbarL (D.strAt p) ξ - D.defForm hp x.2.1) := by
  have k := D.transport_formOf_scDeriv_fill hβ hU hR hg hhol hp hps hz hx hξ
  have k' := D.transport_formOf_scDeriv_fill hβ hU hR hg hhol hp hps hz hx' hξ'
  set A := dbarL (D.strAt p) ξ - D.defForm hp x.2.1
  set A' := dbarL (D.strAt p) ξ' - D.defForm hp x'.2.1
  -- the forms at a point
  have h1 : ∀ y v, (D.L.transport J (α.u y) (D.secOf p y) : E2 →L[ℝ] E2)
      (D.formOf J (D.centre.jForm (D.isMatched_JJ J) 0 (scDeriv D.fillDom (fill hβ hU) z x)) y (deltaMap α.dom (D.strAt p) y v)) =
        dg g y ((Complex.I • A).val y v) := fun y v => by
    have e1 : D.formOf J (D.centre.jForm (D.isMatched_JJ J) 0 (scDeriv D.fillDom (fill hβ hU) z x)) y =
        (J.J (α.u y)).comp (D.formOf J (scDeriv D.fillDom (fill hβ hU) z x) y) := D.centre.form_jForm _ _ y
    have e2 : ∀ a, (D.L.transport J (α.u y) (D.secOf p y) : E2 →L[ℝ] E2) (J.J (α.u y) a) =
        J.J (g y) ((D.L.transport J (α.u y) (D.secOf p y) : E2 →L[ℝ] E2) a) := fun a =>
      (congrArg (fun T : E2 →L[ℝ] E2 => T a) (D.L.transport_comp_J J (α.u y) (D.secOf p y))).trans
        (congrArg (fun q => J.J q ((D.L.transport J (α.u y) (D.secOf p y) : E2 →L[ℝ] E2) a)) (hg y).symm)
    rw [e1, ContinuousLinearMap.comp_apply, e2, k, ← hhol.apply, Omega01.smul_apply]
    simp
  have hT : ∀ y, Injective (D.L.transport J (α.u y) (D.secOf p y) : E2 →L[ℝ] E2) := fun y a b hab => by
    have h := (D.units_secOf hU hR hp y ⟨zero_le_one, le_rfl⟩).1.2
    rw [one_smul] at h
    have e : ∀ a, Ring.inverse (D.L.transport J (α.u y) (D.secOf p y)) ((D.L.transport J (α.u y) (D.secOf p y) : E2 →L[ℝ] E2) a) = a :=
      fun a => congrArg (fun T : E2 →L[ℝ] E2 => T a) (Ring.inverse_mul_cancel _ h)
    exact (e a).symm.trans ((congrArg _ hab).trans (e b))
  constructor
  · intro h
    refine Omega01.ext fun y v => ?_
    rw [← dg_symm_dg g y (A'.val y v), ← k', h, h1, dg_symm_dg]
  · intro h
    refine D.centre.form_injective (JJ := D.JJ J) (funext fun y => ContinuousLinearMap.ext fun w => ?_)
    obtain ⟨v, rfl⟩ : ∃ v, deltaMap α.dom (D.strAt p) y v = w :=
      ⟨Ring.inverse (deltaMap α.dom (D.strAt p) y) w,
        congrArg (fun T : E2 →L[ℝ] E2 => T w) (Ring.mul_inverse_cancel _ (D.isUnit_deltaMap (D.v_mem_of_fillDom hp) y))⟩
    refine hT y ((k' y v).trans (Eq.trans ?_ (h1 y v).symm))
    rw [h]

include hR hcx in
/-- **A smooth vector of the kernel which vanishes at the marked points is `0`.** -/
theorem eq_zero_of_scDeriv_eq_zero (hg : ∀ y, g y = D.mapOf p y) (hhol : IsHolDiffeo g (D.strAt p) J) (hp : p ∈ D.orientedSet hJ)
    (hps : p ∈ D.ParSp.smooth) {z : D.ParSp 1} (hz : D.ParSp.toBase 1 z = p) {x : D.ParSp 0} (hx : x ∈ D.ParSp.smooth)
    (h0 : scDeriv D.fillDom (fill hβ hU) z x = 0) (hm : ∀ l, D.valOf p x (α.dom.marked l) = 0) : x = 0 := by
  have hd := D.orientedSet_subset hJ hp
  obtain ⟨ξ, hξ⟩ := D.exists_field_of_valOf hU hg hd hps hx
  have h1 := D.field_eq_zero hJ hp hm hξ
  have e0 : ∀ y, dg g y ((0 : vfSub α.dom).1 y) = D.valOf p 0 y := fun y => by
    rw [map_zero]; exact map_zero _
  have h2 := (D.scDeriv_eq_jForm_iff hβ hU hR hg hhol hd hps hz (Submodule.zero_mem _) hx e0 hξ).1 (by rw [h0, map_zero, map_zero])
  have h3 : dbarL (D.strAt p) ξ = D.defForm hd x.2.1 := by
    have e1 : (0 : D.ParSp 0).2.1 = 0 := rfl
    rw [e1, map_zero, map_zero, sub_zero, smul_zero] at h2
    exact sub_eq_zero.1 h2
  have h4 : x.2.1 = 0 := by
    have := D.eq_I_smul_of_dbarL hJ hcx hp (v := 0) (v' := x.2.1) h1 (by rw [map_zero, smul_zero, zero_add, h3])
    rwa [smul_zero] at this
  rw [h4, map_zero] at h3
  have h5 := D.dbarL_injective p ξ h1 h3
  refine (D.tangentSp hJ hU hR hcx hp hps).eq_zero x (congrArg Prod.snd ((D.finitePart_eq_zero_iff_of_biholomorphic hJ hp).2 h4)) fun y => ?_
  refine (hξ y).symm.trans ?_
  rw [h5]; exact map_zero _

include hR hcx in
/-- **The complex linear continuation of a tangent vector.**  If `Df̂(p) x' = J Df̂(p) x` and the values of `x'` at the marked points are those of
`x` multiplied by `J`, the deformation of `x'` is `i` times that of `x`; and `x' = J_p x` if `x` has no deformation. -/
theorem eq_tangentJ_of_scDeriv (hg : ∀ y, g y = D.mapOf p y) (hhol : IsHolDiffeo g (D.strAt p) J) (hp : p ∈ D.orientedSet hJ)
    (hps : p ∈ D.ParSp.smooth) {z : D.ParSp 1} (hz : D.ParSp.toBase 1 z = p) {x x' : D.ParSp 0} (hx : x ∈ D.ParSp.smooth)
    (hx' : x' ∈ D.ParSp.smooth)
    (h0 : scDeriv D.fillDom (fill hβ hU) z x' = D.centre.jForm (D.isMatched_JJ J) 0 (scDeriv D.fillDom (fill hβ hU) z x))
    (hm : ∀ l, D.valOf p x' (α.dom.marked l) = J.J (g (α.dom.marked l)) (D.valOf p x (α.dom.marked l))) :
    D.finitePart (x' - D.tangentJ hJ p x) = 0 ∧ (D.finitePart x = 0 → x' = D.tangentJ hJ p x) := by
  have hd := D.orientedSet_subset hJ hp
  let t := D.tangentSp hJ hU hR hcx hp hps
  obtain ⟨ξ, hξ⟩ := D.exists_field_of_valOf hU hg hd hps hx
  obtain ⟨ξ', hξ'⟩ := D.exists_field_of_valOf hU hg hd hps hx'
  have hrot : ∀ y, dg g y ((rotVF (D.strAt p) ξ).1 y) = J.J (g y) (D.valOf p x y) := fun y =>
    (hhol.apply y _).trans (congrArg (J.J (g y)) (hξ y))
  have hTs : D.tangentJ hJ p x ∈ D.ParSp.smooth := t.JT_smooth x hx
  have hfp : D.finitePart (D.tangentJ hJ p x) = D.partJ (D.constrJ hJ) (D.finitePart x) := D.finitePart_tangentField hU _ hR hd x
  constructor
  · have h1 := (D.scDeriv_eq_jForm_iff hβ hU hR hg hhol hd hps hz hx hx' hξ hξ').1 h0
    -- the difference of the fields
    have h2 : ∀ y ∈ range α.dom.marked ∪ range D.constr.pt, (ξ' - rotVF (D.strAt p) ξ).1 y = 0 := by
      have key : ∀ y, D.valOf p x' y = J.J (g y) (D.valOf p x y) → (ξ' - rotVF (D.strAt p) ξ).1 y = 0 := fun y hy => by
        have e : dg g y (ξ'.1 y) = dg g y ((rotVF (D.strAt p) ξ).1 y) := (hξ' y).trans (hy.trans (hrot y).symm)
        have e' := (dg_symm_dg g y _).symm.trans ((congrArg (dg g.symm (g y)) e).trans (dg_symm_dg g y _))
        exact sub_eq_zero.2 e'
      rintro _ (⟨l, rfl⟩ | ⟨i, rfl⟩)
      · exact key _ (hm l)
      · refine key _ ?_
        have k1 : ∀ w : D.ParSp 0, D.valOf p w (D.constr.pt i) = 0 := fun w => by
          have h1 : (D.secOf w (D.constr.pt i) : E2) = 0 := by
            rw [← D.finitePart_value]
            exact congrArg Subtype.val ((D.subsingleton_constr hJ hp i).elim ((D.finitePart w).2.2 i) 0)
          rw [valOf_apply, h1]; exact map_zero _
        rw [k1, k1]; exact (map_zero _).symm
    have h3 : D.defForm hd x'.2.1 = Complex.I • D.defForm hd x.2.1 + dbarL (D.strAt p) (ξ' - rotVF (D.strAt p) ξ) := by
      rw [map_sub, dbarL_rotVF]
      rw [smul_sub] at h1
      have := congrArg (fun a => dbarL (D.strAt p) ξ' - a) h1
      simp only [sub_sub_cancel] at this
      rw [this]; abel
    have h4 := D.eq_I_smul_of_dbarL hJ hcx hp h2 h3
    refine (D.finitePart_eq_zero_iff_of_biholomorphic hJ hp).2 ?_
    have h5 : (D.tangentJ hJ p x).2.1 = Complex.I • x.2.1 := congrArg (fun q => q.2.1) hfp
    change x'.2.1 - (D.tangentJ hJ p x).2.1 = 0
    rw [h4, h5, sub_self]
  · intro h1
    have hval : ∀ y, D.valOf p (D.tangentJ hJ p x) y = J.J (g y) (D.valOf p x y) := fun y =>
      (t.val_JT x (congrArg Prod.snd h1) y).trans (congrArg (fun q => J.J q (D.valOf p x y)) (hg y).symm)
    have hξT : ∀ y, dg g y ((rotVF (D.strAt p) ξ).1 y) = D.valOf p (D.tangentJ hJ p x) y := fun y => (hrot y).trans (hval y).symm
    have h2 : (D.tangentJ hJ p x).2.1 = 0 := by
      have := congrArg (fun q => q.2.1) hfp
      rw [h1, map_zero] at this
      exact this
    have h3 := (D.scDeriv_eq_jForm_iff hβ hU hR hg hhol hd hps hz hx hTs hξ hξT).2 (by
      rw [h2, (D.finitePart_eq_zero_iff_of_biholomorphic hJ hp).1 h1, map_zero, sub_zero, sub_zero, dbarL_rotVF])
    refine sub_eq_zero.1 (D.eq_zero_of_scDeriv_eq_zero hJ hβ hU hR hcx hg hhol hp hps hz (Submodule.sub_mem _ hx' hTs) ?_ fun l => ?_)
    · rw [map_sub, h0, h3, sub_self]
    · rw [map_sub, Pi.sub_apply, hm, hval, sub_self]

end Kernel

end GoodData

/-! ## 4. A complex structure for which the linearized operator and the evaluation are complex linear -/

/-- Let `T : A → F` be onto and `e : A → V` a map which is bijective on `ker T`.  Complex structures of `F` and `V` determine one of `A` for which
`T` and `e` are complex linear. -/
private lemma exists_common_structure {A F V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (T : A →L[ℝ] F) (e : A →L[ℝ] V)
    (hT : Surjective T) (he : Bijective ((e : A →ₗ[ℝ] V).domRestrict (LinearMap.ker (T : A →ₗ[ℝ] F)))) (I : F →L[ℝ] F) (K : V →L[ℝ] V)
    (hI : ∀ v, I (I v) = -v) (hK : ∀ v, K (K v) = -v) :
    ∃ J' : A →L[ℝ] A, (∀ x, J' (J' x) = -x) ∧ (∀ x, T (J' x) = I (T x)) ∧ ∀ x, e (J' x) = K (e x) := by
  let Φ : A →L[ℝ] F × V := T.prod e
  have hΦi : LinearMap.ker (Φ : A →ₗ[ℝ] F × V) = ⊥ := LinearMap.ker_eq_bot'.2 fun x hx => by
    have h1 : T x = 0 := congrArg Prod.fst hx
    have h2 : e x = 0 := congrArg Prod.snd hx
    exact congrArg Subtype.val (he.1 (a₁ := ⟨x, h1⟩) (a₂ := 0) (h2.trans (map_zero _).symm))
  have hΦs : LinearMap.range (Φ : A →ₗ[ℝ] F × V) = ⊤ := LinearMap.range_eq_top.2 fun ⟨a, b⟩ => by
    obtain ⟨x, hx⟩ := hT a
    obtain ⟨⟨k, hk⟩, hk'⟩ := he.2 (b - e x)
    have hk0 : T k = 0 := hk
    have hk1 : e k = b - e x := hk'
    refine ⟨x + k, Prod.ext ?_ ?_⟩
    · change T (x + k) = a
      rw [map_add, hk0, add_zero, hx]
    · change e (x + k) = b
      rw [map_add, hk1]; abel
  let E := ContinuousLinearEquiv.ofBijective Φ hΦi hΦs
  let J' : A →L[ℝ] A := (E.symm : F × V →L[ℝ] A).comp ((I.prodMap K).comp Φ)
  have hE : ∀ x, Φ (J' x) = (I (T x), K (e x)) := fun x => E.apply_symm_apply _
  have a1 : ∀ x, T (J' x) = I (T x) := fun x => congrArg Prod.fst (hE x)
  have a2 : ∀ x, e (J' x) = K (e x) := fun x => congrArg Prod.snd (hE x)
  refine ⟨J', fun x => E.injective ?_, a1, a2⟩
  change Φ (J' (J' x)) = Φ (-x)
  rw [hE, a1, a2, hI, hK, map_neg]; rfl

namespace GoodData

section Structure

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [IsManifold 𝓘(ℝ, E2) ∞ Q]
  {om : SymplecticForm E2 Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}
  (D : GoodData α) {J : AlmostComplexStructure E2 Q} (hJ : IsTame om J) {β : ℝ → ℝ} (hβ : IsCutoff β) (hU : D.IsShort J)
  (hR : D.IsWithinExpRadius) (hcx : D.family.𝔡.IsComplex)
  {g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) α.dom.S Q ∞} {p : D.ParSp 0} [IsEmpty α.dom.nodes]

/-- The derivatives of the maps `p ↦ w_p(y_l)` at the marked points `y_l`. -/
def markVal (p : D.ParSp 0) : D.ParSp 0 →L[ℝ] (Fin m → E2) :=
  ContinuousLinearMap.pi fun l => ⟨LinearMap.proj (α.dom.marked l) ∘ₗ D.valOf p, D.continuous_valOf p (α.dom.marked l)⟩

lemma markVal_apply (p x : D.ParSp 0) (l : Fin m) : D.markVal p x l = D.valOf p x (α.dom.marked l) := rfl

include hR hcx in
/-- **At a holomorphic map which is a diffeomorphism**: if `Df̂(p)` has the index `2m`, `m` the number of the marked points, it is onto, the
evaluation maps its kernel bijectively to the sum of the tangent spaces, and there is a complex structure `J'` of the tangent space at `p` for which
both are complex linear.  It is equal to `J_p` on the vectors without deformation, and it induces the multiplication by `i` on the deformations. -/
theorem exists_complexStructure_of_biholomorphic (hg : ∀ y, g y = D.mapOf p y) (hhol : IsHolDiffeo g (D.strAt p) J) (hp : p ∈ D.orientedSet hJ)
    (hps : p ∈ D.ParSp.smooth) {z : D.ParSp 1} (hz : D.ParSp.toBase 1 z = p)
    (hreg : ∀ x, scDeriv D.fillDom (fill hβ hU) z x ∈ (D.Fu J).smooth → x ∈ D.ParSp.smooth)
    (hfin : HasFiniteIndex (scDeriv D.fillDom (fill hβ hU) z : D.ParSp 0 →ₗ[ℝ] D.Fu J 0))
    (hidx : linIndex (scDeriv D.fillDom (fill hβ hU) z : D.ParSp 0 →ₗ[ℝ] D.Fu J 0) = 2 * m) :
    Surjective (scDeriv D.fillDom (fill hβ hU) z) ∧
    Bijective ((D.markVal p : D.ParSp 0 →ₗ[ℝ] (Fin m → E2)).domRestrict
      (LinearMap.ker (scDeriv D.fillDom (fill hβ hU) z : D.ParSp 0 →ₗ[ℝ] D.Fu J 0))) ∧
    ∃ J' : D.ParSp 0 →L[ℝ] D.ParSp 0, (∀ x, J' (J' x) = -x) ∧
      (∀ x, scDeriv D.fillDom (fill hβ hU) z (J' x) = D.centre.jForm (D.isMatched_JJ J) 0 (scDeriv D.fillDom (fill hβ hU) z x)) ∧
      (∀ x l, D.markVal p (J' x) l = J.J (g (α.dom.marked l)) (D.markVal p x l)) ∧
      (∀ x ∈ D.ParSp.smooth, J' x ∈ D.ParSp.smooth) ∧ (∀ x, D.finitePart x = 0 → J' x = D.tangentJ hJ p x) ∧
      ∀ x, D.finitePart (J' x) = D.finitePart (D.tangentJ hJ p x) := by
  set T := scDeriv D.fillDom (fill hβ hU) z
  have hker : ∀ x, T x = 0 → D.markVal p x = 0 → x = 0 := fun x h1 h2 =>
    D.eq_zero_of_scDeriv_eq_zero hJ hβ hU hR hcx hg hhol hp hps hz (hreg x (by
      rw [h1]; exact Submodule.zero_mem _)) h1 fun l => congrFun h2 l
  let W : (Fin m → E2) ≃ₗ[ℝ] PiLp 2 fun _ : Fin m => E2 := (WithLp.linearEquiv 2 ℝ (Fin m → E2)).symm
  obtain ⟨hsurj, h2⟩ := surjective_and_bijective_of_index hfin (E := PiLp 2 fun _ : Fin m => E2) (by
      rw [hidx, ← W.finrank_eq, Module.finrank_pi_fintype]; simp [mul_comm])
    (W.toLinearMap ∘ₗ (D.markVal p : D.ParSp 0 →ₗ[ℝ] (Fin m → E2))) fun v hv hv' => hker v hv (W.map_eq_zero_iff.1 hv')
  have hbij : Bijective ((D.markVal p : D.ParSp 0 →ₗ[ℝ] (Fin m → E2)).domRestrict (LinearMap.ker (T : D.ParSp 0 →ₗ[ℝ] D.Fu J 0))) :=
    (W.bijective.of_comp_iff' _).1 h2
  refine ⟨hsurj, hbij, ?_⟩
  let I := D.centre.jForm (D.isMatched_JJ J)
  let Jw : (Fin m → E2) →L[ℝ] (Fin m → E2) :=
    ContinuousLinearMap.pi fun l => (J.J (g (α.dom.marked l)) : E2 →L[ℝ] E2).comp (ContinuousLinearMap.proj l)
  obtain ⟨J', a0, a1, a2⟩ := exists_common_structure T (D.markVal p) hsurj hbij (I 0) Jw (D.centre.jForm_sq (D.isMatched_JJ J)) fun v =>
    funext fun l => congrArg (fun S : E2 →L[ℝ] E2 => S (v l)) (J.sq (g (α.dom.marked l)))
  have hop : IsScOperator T := (isScSmooth_fill hβ hU).isSc1.isSc1With_scDeriv.scOperator_deriv
    (show D.ParSp.toBase 1 z ∈ D.fillDom by rw [hz]; exact D.orientedSet_subset hJ hp) (show D.ParSp.toBase 1 z ∈ D.ParSp.smooth by rw [hz]; exact hps)
  have a3 : ∀ x ∈ D.ParSp.smooth, J' x ∈ D.ParSp.smooth := fun x hx => hreg _ (by
    rw [a1]
    have hTx : T x ∈ (D.Fu J).smooth := by
      refine (D.Fu J).mem_smooth_iff.2 fun k => ?_
      obtain ⟨y, hy⟩ := D.ParSp.mem_smooth_iff.1 hx k
      obtain ⟨K, hK⟩ := hop k
      exact ⟨K y, (hK y).trans (congrArg T hy)⟩
    exact I.map_smooth hTx)
  have hσ := D.exists_rightInverse_finitePart.choose_spec
  set σ := D.exists_rightInverse_finitePart.choose
  have hTJ : ∀ x ∈ D.ParSp.smooth, D.tangentJ hJ p x ∈ D.ParSp.smooth := (D.tangentSp hJ hU hR hcx hp hps).JT_smooth
  have a4 : ∀ x ∈ D.ParSp.smooth, D.finitePart (J' x - D.tangentJ hJ p x) = 0 ∧ (D.finitePart x = 0 → J' x = D.tangentJ hJ p x) :=
    fun x hx => D.eq_tangentJ_of_scDeriv hJ hβ hU hR hcx hg hhol hp hps hz hx (a3 x hx) (a1 x) fun l => congrFun (a2 x) l
  have hdense := D.ParSp.dense_smooth 0
  refine ⟨J', a0, a1, fun x l => congrFun (a2 x) l, a3, fun x hx => ?_, fun x => ?_⟩
  · have h3 : (fun x => J' (x - σ (D.finitePart x))) = fun x => D.tangentJ hJ p (x - σ (D.finitePart x)) :=
      Continuous.ext_on hdense (by fun_prop) (by fun_prop) fun x hx =>
        (a4 _ (Submodule.sub_mem _ hx (hσ.2 _))).2 (by rw [map_sub, hσ.1, sub_self])
    have h4 := congrFun h3 x
    have h5 : x - σ (D.finitePart x) = x := by rw [hx, map_zero, sub_zero]
    rwa [h5] at h4
  · refine congrFun (Continuous.ext_on (f := fun x => D.finitePart (J' x)) (g := fun x => D.finitePart (D.tangentJ hJ p x)) hdense
      (by fun_prop) (by fun_prop) fun x hx => ?_) x
    have := (a4 x hx).1
    rwa [map_sub, sub_eq_zero] at this

end Structure

end GoodData

/-! ## 5. The orientation of the kernel, for a second complex structure -/

section Orientation

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P} {f : X → Y}
  {c : StrongBundleChart PX P} {S : Set (c.φ.model.E 0)}

private lemma p1orcRay_congr' {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {J₁ J₂ : Module.End ℝ V}
    (h₁ : J₁ * J₁ = -1) (h₂ : J₂ * J₂ = -1) (h : J₁ = J₂) : p1orcRay J₁ h₁ = p1orcRay J₂ h₂ := by subst h; rfl

/-- **The orientation of the kernel at a zero whose linearization is complex linear for a second structure `J'`** of the tangent space: if `J'` agrees
with the structure `J` of the field on a subspace `Z` with a finite-dimensional complement of smooth vectors, and also on the quotient by `Z`, the
complex orientation of the field is that of `J'`, and the kernel is oriented by `J'`. -/
theorem ComplexField.tangentOr_eq_of_agree (D : ComplexField c f S) (hc : B.IsChart c) {y : X} (hy : y ∈ c.φ.source) (hs : y ∈ PX.smoothSet)
    (hyS : c.φ y ∈ S) (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough) {o : ∀ x (hx : x ∈ PX.smoothSet), Orx f hf x hx}
    (ho : D.IsComplexAt hc hy hs hf hsec hyS o) (hx0 : IsZeroAt P f y) (hL : B.IsLinSurjAt f y)
    {J' : c.φ.model.E 0 →L[ℝ] c.φ.model.E 0} (hJ' : ∀ v, J' (J' v) = -v)
    (hlin : ∀ v, scDeriv c.U (c.principal f ∘ StrongRetr.r c.R) (p1okZ c hy hs) (J' v) =
      D.I (p1okZ c hy hs) (scDeriv c.U (c.principal f ∘ StrongRetr.r c.R) (p1okZ c hy hs) v))
    {Z R : Submodule ℝ (c.φ.model.E 0)} [FiniteDimensional ℝ R] (hRs : R ≤ c.φ.model.E.smooth) (hR : R ⊔ Z = ⊤)
    (hZ : ∀ v ∈ Z, D.J (p1okZ c hy hs) v ∈ Z) (hZJ : ∀ v ∈ Z, J' v = D.J (p1okZ c hy hs) v)
    (hq : ∀ v, J' v - D.J (p1okZ c hy hs) v ∈ Z) (hsm : ∀ v ∈ c.φ.model.E.smooth, D.J (p1okZ c hy hs) v ∈ c.φ.model.E.smooth)
    (hsm' : ∀ v ∈ c.φ.model.E.smooth, J' v ∈ c.φ.model.E.smooth)
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {JV : Module.End ℝ V} (hJV : JV * JV = -1)
    (e : V ≃ₗ[ℝ] c.linKer f (chartPtOf c hc hy hs).z) (he : ∀ v, (e (JV v) : c.φ.model.E 0) = J' (e v)) :
    (chartPtOf c hc hy hs).tangentOr hf hx0 hL (toChartOr hf hs c hc hy (o y hs)) =
      Module.Ray.map (maxPowEquiv e) (p1orcRay JV hJV) := by
  let p := chartPtOf c hc hy hs
  have hfull : ∀ v, v ∈ p.T := p1ol_full_pT p D.full
  let J₂ : ↥p.T →L[ℝ] ↥p.T := p1okRT p hfull J'
  have hJ₂ : ∀ v, J₂ (J₂ v) = -v := p1okRT_sq p hfull hJ'
  have hD := p.linZero_mem_linSet hf hx0
  have hDJ : ∀ v, p.linZero hf hx0 (J₂ v) = D.JK hc hy hs (p.linZero hf hx0 v) := fun v => Subtype.ext (hlin v.1)
  -- the two complex orientations
  let Z₁ : Submodule ℝ ↥p.T := Z.comap p.T.subtype
  let R₁ : Submodule ℝ ↥p.T := R.comap p.T.subtype
  have : FiniteDimensional ℝ R₁ := FiniteDimensional.of_injective
    (LinearMap.codRestrict R (p.T.subtype ∘ₗ R₁.subtype) fun v => v.2) fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun r : R => (r : c.φ.model.E 0)) h))
  have hR₁ : R₁ ⊔ Z₁ = ⊤ := eq_top_iff.2 fun v _ => by
    let w : c.φ.model.E 0 := v.1
    have h0 : w ∈ R ⊔ Z := by rw [hR]; exact Submodule.mem_top
    obtain ⟨r, hr, z, hz, h⟩ := Submodule.mem_sup.1 h0
    exact Submodule.mem_sup.2 ⟨⟨r, hfull r⟩, hr, ⟨z, hfull z⟩, hz, Subtype.ext h⟩
  have : FiniteDimensional ℝ (↥p.T ⧸ Z₁) := Module.Finite.of_surjective (Z₁.mkQ ∘ₗ R₁.subtype) fun q => by
    obtain ⟨v, rfl⟩ := Z₁.mkQ_surjective q
    obtain ⟨r, hr, z, hz, h⟩ := Submodule.mem_sup.1 (hR₁ ▸ Submodule.mem_top (x := v))
    refine ⟨⟨r, hr⟩, ?_⟩
    have hz0 : Z₁.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero Z₁).2 hz
    rw [← h, map_add, hz0, add_zero]; rfl
  have hZ₁ : ∀ v ∈ Z₁, D.JT hc hy hs v ∈ Z₁ := fun v hv => hZ v.1 hv
  have hZ₂ : ∀ v ∈ Z₁, J₂ v ∈ Z₁ := fun v hv => by
    change J' v.1 ∈ Z
    rw [hZJ v.1 hv]; exact hZ v.1 hv
  have hor : p1ohOr p hf (D.JT_sq hc hy hs hyS) (D.JK_sq hc hy hs hyS) (D.ex hc hy hs hf hsec hyS) =
      p1ohOr p hf hJ₂ (D.JK_sq hc hy hs hyS) ⟨_, hD, hDJ⟩ :=
    p1ohOr_eq_of_quotient p hf (D.JT_sq hc hy hs hyS) hJ₂ (D.JK_sq hc hy hs hyS) hs hZ₁ hZ₂
      (fun v hv => Subtype.ext (hZJ v.1 hv).symm) (fun v hv => hsm v.1 hv) (fun v hv => hsm' v.1 hv) R₁ (fun v hv => hRs hv) hR₁
      (p1orcRay_congr' _ _ (LinearMap.ext fun q => by
        obtain ⟨v, rfl⟩ := Z₁.mkQ_surjective q
        refine ((Submodule.Quotient.eq Z₁).2 ?_).symm
        exact hq v.1)) _ _
  obtain ⟨hTs, hN, h1⟩ := p1ok_tangentOr p hf hx0 hL (toChartOr hf hs c hc hy (o y hs)) hD rfl
  have h2 := (congrArg (fun a : p.Or f hf => a ⟨_, hD⟩) (ho.trans hor)).trans
    (p1ohOr_apply p hf hJ₂ (D.JK_sq hc hy hs hyS) ⟨_, hD, hDJ⟩ hD hDJ)
  refine h1.trans ((congrArg (surjRay hTs _ Subtype.val_injective hN) h2).trans ?_)
  exact surjRay_complex hJ₂ (D.JK_sq hc hy hs hyS) (p.isFredholm_of_mem_linSet hf _ hD) hDJ hTs
    _ Subtype.val_injective hN hJV e fun v w hw => (he v).trans (congrArg J' hw)

end Orientation

/-! ## 6. The linearization in a chart whose model is an open set -/

section Full

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P} {f : X → Y} {y : X}

private lemma hasFiniteIndex_equiv {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] (e : V ≃ₗ[ℝ] W) :
    HasFiniteIndex (e : V →ₗ[ℝ] W) := by
  refine ⟨?_, ?_⟩
  · rw [LinearEquiv.ker]; infer_instance
  · rw [LinearEquiv.range]; infer_instance

/-- The linearization at a zero, as a map of the model spaces, has the index of the section. -/
private lemma linIndex_scDeriv (p : ChartPoint B y) (hT : ∀ v, v ∈ p.T) (hK : ∀ v, v ∈ p.K) (hf : B.IsScFredholmSection f)
    (hx0 : IsZeroAt P f y) {n : ℤ} (hi : B.IsLinOfIndex f y n) :
    HasFiniteIndex (scDeriv p.c.U (p.c.principal f ∘ StrongRetr.r p.c.R) p.z : p.c.φ.model.E 0 →ₗ[ℝ] p.c.F 0) ∧
      linIndex (scDeriv p.c.U (p.c.principal f ∘ StrongRetr.r p.c.R) p.z : p.c.φ.model.E 0 →ₗ[ℝ] p.c.F 0) = n := by
  obtain ⟨hFr, hind⟩ := hi p.c p.isChart p.mem_source p.z p.toBase_z p.mem_U (p.linZero hf hx0) fun v => rfl
  have h1 := Polyfold.IsFredholm.hasFiniteIndex hFr
  let eT : p.c.φ.model.E 0 ≃ₗ[ℝ] ↥p.T := (LinearEquiv.ofTop p.T (eq_top_iff.2 fun v _ => hT v)).symm
  let eK : ↥p.K ≃ₗ[ℝ] p.c.F 0 := LinearEquiv.ofTop p.K (eq_top_iff.2 fun v _ => hK v)
  obtain ⟨h2, h3⟩ := (hasFiniteIndex_equiv eT).comp_and_linIndex h1
  obtain ⟨h4, h5⟩ := h2.comp_and_linIndex (hasFiniteIndex_equiv eK)
  have e : (eK : ↥p.K →ₗ[ℝ] p.c.F 0) ∘ₗ ((p.linZero hf hx0 : ↥p.T →ₗ[ℝ] ↥p.K) ∘ₗ (eT : p.c.φ.model.E 0 →ₗ[ℝ] ↥p.T)) =
      (scDeriv p.c.U (p.c.principal f ∘ StrongRetr.r p.c.R) p.z : p.c.φ.model.E 0 →ₗ[ℝ] p.c.F 0) := LinearMap.ext fun v => rfl
  rw [e] at h4 h5
  refine ⟨h4, h5.trans ?_⟩
  rw [h3, linIndex_equiv, linIndex_equiv]
  have h6 : linIndex (p.linZero hf hx0 : ↥p.T →ₗ[ℝ] ↥p.K) = n := hind
  omega

/-- The regularity of the solutions of the linearized equation. -/
private lemma mem_smooth_of_scDeriv (p : ChartPoint B y) (hT : ∀ v, v ∈ p.T) (hf : B.IsScFredholmSection f)
    (hx0 : IsZeroAt P f y) {v : p.c.φ.model.E 0}
    (hv : scDeriv p.c.U (p.c.principal f ∘ StrongRetr.r p.c.R) p.z v ∈ p.c.F.smooth) : v ∈ p.c.φ.model.E.smooth := by
  obtain ⟨h1, h2, S, h3, h4, -⟩ := p.exists_isScFredholm_of_mem_linSet hf (p.linZero_mem_linSet hf hx0)
  refine p.c.φ.model.E.mem_smooth_iff.2 fun m => ?_
  let v' : (p.c.φ.model.E.ofSubspace h1) 0 := ⟨v, hT v⟩
  have h5 : S 0 v' ∈ range ((p.c.F.ofSubspace h2).toBase m) := by
    refine (ScBanach.ofSubspace_mem_range_toBase_iff h2).2 ?_
    rw [h3 v']
    exact p.c.F.mem_smooth_iff.1 hv m
  exact (ScBanach.ofSubspace_mem_range_toBase_iff h1).1 (h4.isRegularizing m v' h5)

/-- **The linearization at a zero `y` in a chart whose model is an open set**, for a map `T` equal to the derivative of the principal part: `T` has
the index of the section, solutions of `T v = h` with `h` smooth are smooth, and if `T` is onto the section is transversal at `y`. -/
theorem linearization_properties {c : StrongBundleChart PX P} (hfull : P1olFull c) (hc : B.IsChart c) (hy : y ∈ c.φ.source) (hs : y ∈ PX.smoothSet)
    (hf : B.IsScFredholmSection f) (hx0 : IsZeroAt P f y) {n : ℤ} (hi : B.IsLinOfIndex f y n) {T : c.φ.model.E 0 →L[ℝ] c.F 0}
    (hT : scDeriv c.U (c.principal f ∘ StrongRetr.r c.R) (p1okZ c hy hs) = T) :
    HasFiniteIndex (T : c.φ.model.E 0 →ₗ[ℝ] c.F 0) ∧ linIndex (T : c.φ.model.E 0 →ₗ[ℝ] c.F 0) = n ∧
      (∀ v, T v ∈ c.F.smooth → v ∈ c.φ.model.E.smooth) ∧ (Surjective T → B.IsLinSurjAt f y) := by
  let p := chartPtOf c hc hy hs
  have h1 := linIndex_scDeriv p (p1ol_full_pT p hfull) (p1ol_full_pK p hfull) hf hx0 hi
  have h2 := fun v => mem_smooth_of_scDeriv p (p1ol_full_pT p hfull) hf hx0 (v := v)
  subst hT
  refine ⟨h1.1, h1.2, h2, fun h => isLinSurjAt_of_linZero p hf hx0 fun k => ?_⟩
  obtain ⟨v, hv⟩ := h k.1
  exact ⟨⟨v, p1ol_full_pT p hfull v⟩, Subtype.ext hv⟩

end Full

open GWMemoir GoodData GoodData.UniformizingDomain LiftedChart

/-! ## 7. The kernel at a zero in the model -/

namespace GoodData

section Slices

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [IsManifold 𝓘(ℝ, E2) ∞ Q]
  {om : SymplecticForm E2 Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} (D : GoodData α)

/-- The smooth vectors with prescribed finite-dimensional part. -/
private lemma exists_smooth_complement : ∃ R : Submodule ℝ (D.ParSp 0), FiniteDimensional ℝ R ∧ R ≤ D.ParSp.smooth ∧ R ⊔ D.finiteKer = ⊤ := by
  obtain ⟨σ, h1, h2⟩ := D.exists_rightInverse_finitePart
  refine ⟨LinearMap.range σ.toLinearMap, inferInstance, ?_, eq_top_iff.2 fun v _ => ?_⟩
  · rintro _ ⟨w, rfl⟩; exact h2 w
  · refine Submodule.mem_sup.2 ⟨σ (D.finitePart v), ⟨_, rfl⟩, v - σ (D.finitePart v), ?_, by abel⟩
    rw [mem_finiteKer, map_sub, h1, sub_self]

/-- The structure of the field and a structure `J'` which has the same finite-dimensional part and agrees with it on the infinite-dimensional part. -/
private lemma tangentJ_facts {J : AlmostComplexStructure E2 Q} (hJ : IsTame om J) [IsEmpty α.dom.nodes] (hU : D.IsShort J)
    (hR : D.IsWithinExpRadius) (hcx : D.family.𝔡.IsComplex) {p : D.ParSp 0} (hp : p ∈ D.orientedSet hJ) (hps : p ∈ D.ParSp.smooth)
    {J' : D.ParSp 0 →L[ℝ] D.ParSp 0} (b5 : ∀ x, D.finitePart x = 0 → J' x = D.tangentJ hJ p x)
    (b6 : ∀ x, D.finitePart (J' x) = D.finitePart (D.tangentJ hJ p x)) :
    (∀ v ∈ D.finiteKer, D.tangentJ hJ p v ∈ D.finiteKer) ∧ (∀ v ∈ D.finiteKer, J' v = D.tangentJ hJ p v) ∧
      (∀ v, J' v - D.tangentJ hJ p v ∈ D.finiteKer) ∧ ∀ v ∈ D.ParSp.smooth, D.tangentJ hJ p v ∈ D.ParSp.smooth := by
  refine ⟨fun v hv => ?_, fun v hv => b5 v ((D.mem_finiteKer v).1 hv), fun v => ?_, fun v hv => (D.tangentSp hJ hU hR hcx hp hps).JT_smooth v hv⟩
  · refine (D.mem_finiteKer _).2 ((D.finitePart_tangentField hU _ hR (D.orientedSet_subset hJ hp) v).trans ?_)
    rw [(D.mem_finiteKer v).1 hv, map_zero]
  · refine (D.mem_finiteKer _).2 ?_
    rw [map_sub, b6, sub_self]

end Slices

end GoodData

section Frame

variable {om : SymplecticForm E2 S2} {δ : ℕ → ℝ} {J : AlmostComplexStructure E2 S2}
  (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E2 S2))
  {TD : (goodUniformizers om 3 δ).TransitionData} {hB : (goodUniformizers om 3 δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om 3 δ).OrbitSpace ((basicOf (goodUniformizers om 3 δ) TD).natTop hB))
  {κ : Type} (A : κ → LiftedChart om 3 δ J)
  (hcov : ∀ γ : StableMap om 3 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)
  (i : TypeIndex h0 h1 g c hm A) [IsEmpty (A i.1).α.dom.nodes]

local notation "𝕄" => typeModel h0 h1 g c hm A hcov hs
local notation "𝔽" => typeDbar h0 h1 g c hm A hcov hs
local notation "ℂh" => typeModelChart h0 h1 g c hm A hcov hs i
local notation "hFr" => isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest

include hest in
set_option maxHeartbeats 1000000 in -- the model is unfolded several times
/-- **The kernel at a zero `x` whose map is a biholomorphic map to the sphere**, in the chart: the linearization is onto, the derivatives of the
values at the three marked points map the kernel isomorphically to the sum of the tangent spaces, and the orientation of the kernel is the complex
orientation of this sum. -/
theorem exists_kernelEquiv_of_biholomorphic (hJ : IsTame om J) (hcx : (A i.1).D.family.𝔡.IsComplex)
    {o : ∀ x (hx : x ∈ (𝕄).X.PObj.smoothSet), Orx (𝔽) (hFr).2 x hx} {x : (𝕄).Obj} (hx : x ∈ (ℂh).φ.source)
    (hxs : x ∈ (𝕄).X.PObj.smoothSet) (hx0 : IsZeroAt (𝕄).P (𝔽) x) (hS : (ℂh).φ x ∈ typeOrientedSet h0 h1 g c hm A i hJ)
    {φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (A i.1).α.dom.S S2 ∞} (hφ : ∀ y, φ y = (A i.1).D.mapOf ((ℂh).φ x) y)
    (hhol : IsHolDiffeo φ ((A i.1).D.strAt ((ℂh).φ x)) J) {w : Fin 3 → S2}
    (hw : (fun l => φ ((A i.1).α.dom.marked l)) = w) (hi : (𝕄).B.IsLinOfIndex (𝔽) x 6)
    (ho : (typeComplexField h0 h1 g c hm A hcov hs i hJ (hFr).2.isScSmooth).IsComplexAt (isChart_typeModelChart h0 h1 g c hm A hcov hs i) hx hxs
      (hFr).2 (admitsBump_typeModel h0 h1 g c hm A hcov hs).hasScPlusSectionsThrough hS o) :
    ∃ (hL : (𝕄).B.IsLinSurjAt (𝔽) x) (e : (Fin 3 → E2) ≃ₗ[ℝ] (ℂh).linKer (𝔽) (p1okZ (ℂh) hx hxs)),
      (∀ v : (ℂh).linKer (𝔽) (p1okZ (ℂh) hx hxs), e ((A i.1).D.markVal ((ℂh).φ x) v.1) = v) ∧
      (chartPtOf (ℂh) (isChart_typeModelChart h0 h1 g c hm A hcov hs i) hx hxs).tangentOr (hFr).2 hx0 hL
          (toChartOr (hFr).2 hxs (ℂh) (isChart_typeModelChart h0 h1 g c hm A hcov hs i) hx (o x hxs)) =
        Module.Ray.map (maxPowEquiv e)
          (p1orcRay (sphereProductComplex J w) (sphereProductComplex_sq _)) := by
  subst hw
  have hc := isChart_typeModelChart h0 h1 g c hm A hcov hs i
  have hfull := p1olFull_typeModelChart h0 h1 g c hm A hcov hs i
  have hzx : (A i.1).D.ParSp.toBase 1 (p1okZ (ℂh) hx hxs) = (ℂh).φ x := p1okZ_spec (ℂh) hx hxs
  have hsm : (ℂh).φ x ∈ (A i.1).D.ParSp.smooth := (MPolyfold.mem_smoothSet_iff (ℂh).isChart hx).1 hxs
  have hsc := scDeriv_typeModelChart h0 h1 g c hm A hcov hs i (hFr).2.isScSmooth (chartPtOf (ℂh) hc hx hxs).mem_U
  have H := fun T hT => linearization_properties (T := T) hfull hc hx hxs (hFr).2 hx0 hi hT
  let T₀ : (A i.1).D.ParSp 0 →L[ℝ] (A i.1).D.Fu J 0 := scDeriv (A i.1).D.fillDom (fill (A i.1).hβ (A i.1).short) (p1okZ (ℂh) hx hxs)
  have hsc' : scDeriv (ℂh).U ((ℂh).principal (𝔽) ∘ StrongRetr.r (ℂh).R) (p1okZ (ℂh) hx hxs) = T₀ := hsc
  have H1 := H T₀ hsc'
  obtain ⟨hfin, hind, hreg, hLs⟩ := H1
  let p₀ : (A i.1).D.ParSp 0 := (ℂh).φ x
  let z₀ : (A i.1).D.ParSp 1 := p1okZ (ℂh) hx hxs
  have a1 : HasFiniteIndex (scDeriv (A i.1).D.fillDom (fill (A i.1).hβ (A i.1).short) z₀ : (A i.1).D.ParSp 0 →ₗ[ℝ] (A i.1).D.Fu J 0) := hfin
  have a2 : linIndex (scDeriv (A i.1).D.fillDom (fill (A i.1).hβ (A i.1).short) z₀ : (A i.1).D.ParSp 0 →ₗ[ℝ] (A i.1).D.Fu J 0) = 2 * (3 : ℕ) :=
    hind.trans (by norm_num)
  have a3 : ∀ v, scDeriv (A i.1).D.fillDom (fill (A i.1).hβ (A i.1).short) z₀ v ∈ ((A i.1).D.Fu J).smooth → v ∈ (A i.1).D.ParSp.smooth := hreg
  have a4 : (A i.1).D.ParSp.toBase 1 z₀ = p₀ := hzx
  have a5 : ∀ y, φ y = (A i.1).D.mapOf p₀ y := hφ
  have a6 : IsHolDiffeo φ ((A i.1).D.strAt p₀) J := hhol
  have a7 : p₀ ∈ (A i.1).D.orientedSet hJ := hS.2
  have hcs := (A i.1).D.exists_complexStructure_of_biholomorphic hJ (A i.1).hβ (A i.1).short (A i.1).within hcx a5 a6 a7 hsm a4 a3 a1 a2
  obtain ⟨hsurj, hbij, J', b1, b2, b3, b4, b5, b6⟩ := hcs
  have hmem := mem_linKer_typeModelChart h0 h1 g c hm A hcov hs hest i hx hxs hx0
  have hL : (𝕄).B.IsLinSurjAt (𝔽) x := hLs hsurj
  -- the isomorphism
  let e₁ := LinearEquiv.ofBijective _ hbij
  let k : LinearMap.ker (scDeriv (A i.1).D.fillDom (fill (A i.1).hβ (A i.1).short) (p1okZ (ℂh) hx hxs) :
      (A i.1).D.ParSp 0 →ₗ[ℝ] (A i.1).D.Fu J 0) ≃ₗ[ℝ] (ℂh).linKer (𝔽) (p1okZ (ℂh) hx hxs) :=
    LinearEquiv.ofEq _ _ (Submodule.ext fun v => (hmem v).symm)
  let e : (Fin 3 → E2) ≃ₗ[ℝ] (ℂh).linKer (𝔽) (p1okZ (ℂh) hx hxs) := e₁.symm.trans k
  have he : ∀ w, (A i.1).D.markVal ((ℂh).φ x) (e w).1 = w := fun w => e₁.apply_symm_apply w
  have he' : ∀ v : (ℂh).linKer (𝔽) (p1okZ (ℂh) hx hxs), e ((A i.1).D.markVal ((ℂh).φ x) v.1) = v := fun v => by
    obtain ⟨w, rfl⟩ := e.surjective v
    exact congrArg e (he w)
  refine ⟨hL, e, he', ?_⟩
  have hsl := (A i.1).D.exists_smooth_complement
  obtain ⟨R, hR1, hR2, hR3⟩ := hsl
  have hfac := (A i.1).D.tangentJ_facts hJ (A i.1).short (A i.1).within hcx a7 hsm b5 b6
  obtain ⟨c1, c2, c3, c4⟩ := hfac
  have hJz : (typeComplexField h0 h1 g c hm A hcov hs i hJ (hFr).2.isScSmooth).J (p1okZ (ℂh) hx hxs) = (A i.1).D.tangentJ hJ p₀ :=
    congrArg (fun a => (A i.1).D.tangentJ hJ a) hzx
  have d1 : ∀ v, scDeriv (ℂh).U ((ℂh).principal (𝔽) ∘ StrongRetr.r (ℂh).R) (p1okZ (ℂh) hx hxs) (J' v) =
      (typeComplexField h0 h1 g c hm A hcov hs i hJ (hFr).2.isScSmooth).I (p1okZ (ℂh) hx hxs)
        (scDeriv (ℂh).U ((ℂh).principal (𝔽) ∘ StrongRetr.r (ℂh).R) (p1okZ (ℂh) hx hxs) v) := by
    rw [hsc']; exact b2
  have d2 : ∀ v ∈ (A i.1).D.finiteKer, (typeComplexField h0 h1 g c hm A hcov hs i hJ (hFr).2.isScSmooth).J (p1okZ (ℂh) hx hxs) v ∈
      (A i.1).D.finiteKer := by rw [hJz]; exact c1
  have d3 : ∀ v ∈ (A i.1).D.finiteKer, J' v = (typeComplexField h0 h1 g c hm A hcov hs i hJ (hFr).2.isScSmooth).J (p1okZ (ℂh) hx hxs) v := by
    rw [hJz]; exact c2
  let J₁ : (ℂh).φ.model.E 0 →L[ℝ] (ℂh).φ.model.E 0 := J'
  have d4 : ∀ v, J₁ v -
      (typeComplexField h0 h1 g c hm A hcov hs i hJ (hFr).2.isScSmooth).J (p1okZ (ℂh) hx hxs) v ∈
        ((A i.1).D.finiteKer : Submodule ℝ ((ℂh).φ.model.E 0)) := by
    rw [hJz]; exact c3
  have d5 : ∀ v ∈ (ℂh).φ.model.E.smooth, (typeComplexField h0 h1 g c hm A hcov hs i hJ (hFr).2.isScSmooth).J (p1okZ (ℂh) hx hxs) v ∈
      (ℂh).φ.model.E.smooth := by rw [hJz]; exact c4
  have d6 : ∀ w, (e (sphereProductComplex J (fun l => φ ((A i.1).α.dom.marked l)) w) : (ℂh).φ.model.E 0) = J₁ (e w) := fun w => by
    have h4 : scDeriv (A i.1).D.fillDom (fill (A i.1).hβ (A i.1).short) z₀ (e w).1 = 0 := (hmem _).1 (e w).2
    have h5 : J' (e w).1 ∈ (ℂh).linKer (𝔽) (p1okZ (ℂh) hx hxs) := by
      refine (hmem _).2 ((b2 (e w).1).trans ?_)
      exact (congrArg ((A i.1).D.centre.jForm ((A i.1).D.isMatched_JJ J) 0) h4).trans (map_zero _)
    have h6 : (A i.1).D.markVal p₀ (J' (e w).1) = sphereProductComplex J (fun l => φ ((A i.1).α.dom.marked l)) w := funext fun l =>
      (b3 _ l).trans (congrArg (fun a : Fin 3 → E2 => J.J (φ ((A i.1).α.dom.marked l)) (a l)) (he w))
    exact congrArg Subtype.val ((congrArg e h6.symm).trans (he' ⟨_, h5⟩))
  let R₁ : Submodule ℝ ((ℂh).φ.model.E 0) := R
  have : FiniteDimensional ℝ R₁ := hR1
  exact ComplexField.tangentOr_eq_of_agree (typeComplexField h0 h1 g c hm A hcov hs i hJ (hFr).2.isScSmooth) hc hx hxs hS (hFr).2
    (admitsBump_typeModel h0 h1 g c hm A hcov hs).hasScPlusSectionsThrough ho hx0 hL (J' := J₁) b1 d1 (R := R₁) hR2 hR3 d2 d3 d4 d5 b4 (sphereProductComplex_sq _) e d6

end Frame

/-! ## 8. The tangent map of a map into a power -/

section Components

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {m : ℕ}
  {X : Type 1} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ (Fin m → M))
  {Y : Type 1} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] (h' : Y ≃ₜ M)
  {O : Type 1} [TopologicalSpace O] [T2Space O] [ParacompactSpace O] {P : MPolyfold O} {f : O → X}

/-- **The components of `Tf(v)`** for a map `f = (f₁, …, f_m)` into `M^m`: `(Tf(v))_i = Tf_i(v)`. -/
theorem imageVec_componentObj (hf : P.IsScSmoothMap (manifoldMPolyfold (ModelWithCorners.pi fun _ : Fin m => I) (Fin m → M) h) f) (i : Fin m)
    (v : P.TangentSpace) : imageVec h' (isScSmoothMap_componentObj h h' hf i) v = imageVec h hf v i := by
  set y := P.levelVal 1 (P.tangentProj v) with hy
  have hpr := isScSmoothMap_projection (I := I) h h' i
  have hcomp : MPolyfold.tangentMap (isScSmoothMap_componentObj h h' hf i) v = MPolyfold.tangentMap hpr (MPolyfold.tangentMap hf v) := congrFun (MPolyfold.tangentMap_comp hpr hf) v
  have hc := isChart_manifoldChart (I := ModelWithCorners.pi fun _ : Fin m => I) h
    (IsManifold.chart_mem_maximalAtlas (I := ModelWithCorners.pi fun _ : Fin m => I) (n := ∞) (h (f y)))
  have hb : (componentObj h h' f i) y = h'.symm (h (f y) i) := rfl
  have hc' := isChart_manifoldChart (I := I) h' (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) (h' (componentObj h h' f i y)))
  have hα : (manifoldMPolyfold (ModelWithCorners.pi fun _ : Fin m => I) (Fin m → M) h).levelVal 1
      ((manifoldMPolyfold (ModelWithCorners.pi fun _ : Fin m => I) (Fin m → M) h).tangentProj (MPolyfold.tangentMap hf v)) = f y :=
    MPolyfold.levelVal_tangentProj_tangentMap hf v
  have hw : h' (componentObj h h' f i y) = h (f y) i := h'.apply_symm_apply _
  have hO : IsOpen ((chartAt (ModelPi fun _ : Fin m => H) (h (f y))).extend (ModelWithCorners.pi fun _ : Fin m => I)).target :=
    (chartAt (ModelPi fun _ : Fin m => H) (h (f y))).isOpen_extend_target
  have hD : HasFDerivAt ((manifoldChart I h' (chartAt H (h' (componentObj h h' f i y)))) ∘ (fun x : X => h'.symm (h x i)) ∘
      (manifoldChart (ModelWithCorners.pi fun _ : Fin m => I) h (chartAt (ModelPi fun _ : Fin m => H) (h (f y)))).symm)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => F) i)
      (manifoldChart (ModelWithCorners.pi fun _ : Fin m => I) h (chartAt (ModelPi fun _ : Fin m => H) (h (f y))) (f y)) := by
    refine (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => F) i).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds (((chartAt (ModelPi fun _ : Fin m => H) (h (f y))).extend (ModelWithCorners.pi fun _ : Fin m => I)).map_source
      (by rw [OpenPartialHomeomorph.extend_source]; exact mem_chart_source _ _))] with u hu
    have h1 := ((chartAt (ModelPi fun _ : Fin m => H) (h (f y))).extend (ModelWithCorners.pi fun _ : Fin m => I)).right_inv hu
    change (chartAt H (h' (componentObj h h' f i y))).extend I (h' (h'.symm (h (h.symm
      (((chartAt (ModelPi fun _ : Fin m => H) (h (f y))).extend (ModelWithCorners.pi fun _ : Fin m => I)).symm u)) i))) = u i
    rw [h'.apply_symm_apply, h.apply_symm_apply, hw]
    exact congrFun h1 i
  refine (imageVec_eq h' (isScSmoothMap_componentObj h h' hf i) (y := y) hy.symm).trans ?_
  refine Eq.trans (congrArg (fun a => (MPolyfold.tangentChartMap hc' a).2) hcomp) ?_
  let T : (manifoldChart (ModelWithCorners.pi fun _ : Fin m => I) h (chartAt (ModelPi fun _ : Fin m => H) (h (f y)))).model.E 0 →L[ℝ]
      (manifoldChart I h' (chartAt H (h' (componentObj h h' f i y)))).model.E 0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => F) i
  have key := t4zl_tangentChartMap_of_hasFDerivAt hpr hc hO
    (isRelOpen_manifoldChart (I := ModelWithCorners.pi fun _ : Fin m => I) h _) hc' hα
    (show h (f y) ∈ (chartAt (ModelPi fun _ : Fin m => H) (h (f y))).source from mem_chart_source _ _)
    (show h' (componentObj h h' f i y) ∈ (chartAt H (h' (componentObj h h' f i y))).source from mem_chart_source _ _) (D := T) hD
  exact key.trans (congrArg (fun a : Fin m → F => a i) (imageVec_eq h hf (y := y) hy.symm).symm)

end Components

/-! ## 9. The holomorphic maps of degree one -/

section DegreeOne

/-- **A holomorphic map of the class `[ℙ¹]` on a surface without nodes is a biholomorphic map to the sphere.** -/
theorem exists_diffeo_of_degree_one {m : ℕ} {X : NodalSurface m} [IsEmpty X.nodes] {u : X.S → S2} (hu : P1soHol X u) (hcl : P1soClass X u) :
    ∃ φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S S2 ∞, (∀ x, φ x = u x) ∧ IsHolDiffeo φ X.j jStd := by
  have := preconnectedSpace_of_isEmpty X
  obtain ⟨x₀, g, hg, hug, -⟩ := p1so_degree_one hu hcl
  have hr : ∀ x, g (u x) = x := fun x => by
    have h : x ∈ range g := by
      rw [hg.range_eq, PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ x
    obtain ⟨q, rfl⟩ := h
    rw [hug]
  exact ⟨⟨⟨u, g, hr, hug⟩, fun x => hu.smooth x, hg.smooth⟩, fun _ => rfl, fun p => ContinuousLinearMap.ext fun v => hu.holo p v⟩

namespace GoodData

variable {δ : ℕ → ℝ} {α : StableMap omS2 3 3 (δ 0)} {D : GoodData α} [IsEmpty α.dom.nodes] {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (hT : SmallDiskStructure.TorusConstituents α.dom)

/-- The map `w_q = exp_u(η)` of a member of the family which is a solution without nodes is biholomorphic to the sphere. -/
theorem exists_diffeo_mapOf (q : D.params o hβ) (h : P1soSol (fam hT q)) (hn : (fam hT q).dom.nodes = ∅) :
    ∃ φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) α.dom.S S2 ∞, (∀ y, φ y = D.mapOf q.1 y) ∧ IsHolDiffeo φ (D.strAt q.1) jStd := by
  have : IsEmpty (fam hT q).dom.nodes := isEmpty_coe_sort.2 hn
  obtain ⟨φ, h1, h2⟩ := exists_diffeo_of_degree_one (p1so_hol_of_solution le_rfl _ h.holo) h.cls
  let ρ := D.𝒟.nodeFree (gl q).toPlumbing
  let φ' : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D.𝒟.Glued (gl q).toPlumbing) S2 ∞ := φ
  have h3 : IsHolDiffeo φ' (SmallDiskStructure.gluedJ (agreesOn_str q)) jStd := h2
  exact ⟨ρ.trans φ', fun y => (h1 _).trans (fam_u_nodeFree (hT := hT) q y), (D.𝒟.isHolDiffeo_nodeFree _ (agreesOn_str q)).trans h3⟩

end GoodData

end DegreeOne

/-! ## 10. The kernel at the zeros with three different marked values -/

section Zeros

variable {δ : ℕ → ℝ} (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi)
  {J : AlmostComplexStructure E2 S2} (hJ : IsCompatible omS2 J) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E2 S2))
  (hJs : J = jStd) (hg0 : g = 0) (hc0 : c = sphereClass)
  {TD : (goodUniformizers omS2 3 δ).TransitionData} {hB : (goodUniformizers omS2 3 δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps omS2 3 δ).OrbitSpace ((basicOf (goodUniformizers omS2 3 δ) TD).natTop hB))
  {κ : Type} (A : κ → LiftedChart omS2 3 δ J)
  (hcov : ∀ γ : StableMap omS2 3 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A)

local notation "𝕄" => typeModel h0 h1 g c hm A hcov hs
local notation "𝔽" => typeDbar h0 h1 g c hm A hcov hs
local notation "𝔼" => typeModelEv h0 h1 g c hm A hcov hs

/-- **The evaluation `ev = (ev₁, ev₂, ev₃)` on the objects of the model is sc-smooth.** -/
theorem isScSmoothMap_typeModelEv_pow : (𝕄).X.PObj.IsScSmoothMap (powMPolyfold E2 S2 3) fun x => ULift.up (𝔼 x) :=
  (MPolyfold.isScSmoothMap_sigma_iff _).2 fun j => type_unif (h0 := h0) (h1 := h1) (g := g) (c := c) (TD := TD) (hB := hB) hm
    (p := fun Ψ => Ψ.P.IsScSmoothMap (powMPolyfold E2 S2 3) fun x => ULift.up (evObj (stableMapsLabel omS2 3 δ) (Ψ.obj x)))
    (fun V => GoodData.isScSmoothMap_ev V) ((typeCover h0 h1 g c hm A hcov hs).base.Ψ j)

include hJs hg0 hc0 hJ in
/-- The stable map of a zero with three different marked values is a solution without nodes. -/
theorem solution_of_isZeroAt (i : TypeIndex h0 h1 g c hm A) (q : (A i.1).V.Space)
    (hy : IsZeroAt (𝕄).P (𝔽) (typeModelObj h0 h1 g c hm A hcov hs i q))
    (hi : Injective (𝔼 (typeModelObj h0 h1 g c hm A hcov hs i q))) :
    P1soSol (fam (A i.1).hT (par q)) ∧ (fam (A i.1).hT (par q)).dom.nodes = ∅ := by
  subst hJs hg0 hc0
  obtain ⟨h2, h3⟩ := isHolomorphic_of_isZeroAt h0 h1 _ _ hm A hcov hs hJ i q hy
  have h := p1soSol_of_hasInvariants h0 h1 h2 h3
  exact ⟨h, h.nodes_eq_empty le_rfl hi⟩

include hJs hg0 hc0 hJ in
/-- These zeros lie over surfaces without nodes. -/
theorem mem_typeSmoothPart_of_injective {y : (𝕄).Obj} (hy : IsZeroAt (𝕄).P (𝔽) y) (hi : Injective (𝔼 y)) :
    y ∈ typeSmoothPart h0 h1 g c hm A hcov hs := by
  obtain ⟨i, q, rfl⟩ : ∃ i q, y = typeModelObj h0 h1 g c hm A hcov hs i q := ⟨y.1.down, y.2, rfl⟩
  exact typeModelObj_mem_typeSmoothPart h0 h1 g c hm A hcov hs i
    (GoodData.isSmoothPar_of_isEmpty_nodes (hT := (A i.1).hT) (par q) (isEmpty_coe_sort.2 (solution_of_isZeroAt h0 h1 hJ g c hJs hg0 hc0 hm A hcov hs i q hy hi).2))

include hJs hg0 hc0 in
set_option maxHeartbeats 1600000 in -- the model is unfolded several times
/-- **The kernel of the linearization at a zero `y` with three different marked values is `T_w(S²)³`, `w = ev(y)`, with its complex orientation**,
for an orientation `o` of the section which is preserved by the morphisms and complex at the maps on surfaces without nodes, if the index is `6`. -/
theorem hasKernelFrame_sphere (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)
    (hA : CoversSmoothPart hJ.isTame A) (hidx : ∀ x ∈ (𝕄).X.PObj.smoothSet, (𝕄).B.IsIndexAt (𝔽) x 6)
    {o : ∀ x (hx : x ∈ (𝕄).X.PObj.smoothSet), Orx (𝔽) (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 x hx}
    (hinv : (𝕄).E.IsOrInvariant (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest)
      (admitsBump_typeModel h0 h1 g c hm A hcov hs).hasScPlusSectionsThrough o)
    (hc : IsTypeComplex h0 h1 g c hm A hcov hs hJ.isTame hest o)
    {y : (𝕄).Obj} (hys : y ∈ (𝕄).X.PObj.smoothSet) (hy : IsZeroAt (𝕄).P (𝔽) y) (hi : Injective (𝔼 y)) :
    HasKernelFrame (A := (𝕄)) (f := (𝔽)) (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest) o hys
      (imageVec Homeomorph.ulift.{1} (isScSmoothMap_typeModelEv_pow h0 h1 g c hm A hcov hs))
      (p1orcRay (sphereProductComplex J (𝔼 y)) (sphereProductComplex_sq _)) := by
  have hF := isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest
  have hmor := exists_mor_of_coversSmoothPart h0 h1 g c hm A hcov hs hJ.isTame hA
    (mem_typeSmoothPart_of_injective h0 h1 hJ g c hJs hg0 hc0 hm A hcov hs hy hi) hys
  obtain ⟨i, hn, hcx, x, σ, hsx, hty, hx, hS⟩ := hmor
  have hx0 : IsZeroAt (𝕄).P (𝔽) x :=
    isZeroAt_of_mor (A := (𝕄)) hF ((𝕄).X.inv σ) (((𝕄).X.src_inv σ).trans hty) (((𝕄).X.tgt_inv σ).trans hsx) hy
  have hxs : x ∈ (𝕄).X.PObj.smoothSet := hF.2.mem_smoothSet_of_isZeroAt hx0
  have hev : 𝔼 x = 𝔼 y := (congrArg (𝔼) hsx.symm).trans ((typeModelEv_mor h0 h1 g c hm A hcov hs σ).trans (congrArg (𝔼) hty))
  have hex : ∃ φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (A i.1).α.dom.S S2 ∞,
      (∀ z, φ z = (A i.1).D.mapOf ((typeModelChart h0 h1 g c hm A hcov hs i).φ x) z) ∧
      IsHolDiffeo φ ((A i.1).D.strAt ((typeModelChart h0 h1 g c hm A hcov hs i).φ x)) J ∧
      ∀ l, φ ((A i.1).α.dom.marked l) = 𝔼 x l := by
    obtain ⟨p, hp⟩ := exists_of_mem_source_typeModelChart h0 h1 g c hm A hcov hs hx
    subst hp
    have hsol := solution_of_isZeroAt h0 h1 hJ g c hJs hg0 hc0 hm A hcov hs i p hx0 (hev ▸ hi)
    obtain ⟨φ, h2, h3⟩ := GoodData.exists_diffeo_mapOf (A i.1).hT (par p) hsol.1 hsol.2
    rw [typeModelChart_apply h0 h1 g c hm A hcov hs i p]
    exact ⟨φ, h2, hJs ▸ h3, fun l => (h2 _).trans (GoodData.fam_u_eq_mapOf (A i.1).hT (par p) _).symm⟩
  obtain ⟨φ, hφ, hhol, hmk⟩ := hex
  have hw : (fun l => φ ((A i.1).α.dom.marked l)) = 𝔼 y := (funext hmk).trans hev
  have hkey := exists_kernelEquiv_of_biholomorphic h0 h1 g c hm A hcov hs hest i hJ.isTame hcx hx hxs hx0 hS hφ hhol hw
    ((hidx x hxs).isLinOfIndex_of_isZeroAt hF.2 hx0) (hc ⟨i, hn, hcx⟩ x hx hxs hS)
  obtain ⟨hL, e, he1, he2⟩ := hkey
  refine HasKernelFrame.of_mor (admitsBump_typeModel h0 h1 g c hm A hcov hs).hasScPlusSectionsThrough hinv σ hsx hty hxs hx0 hL
    (chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i) (isChart_typeModelChart h0 h1 g c hm A hcov hs i) hx hxs) e ?_ he2
  intro α hα hk
  have h3 := funext fun l => (imageVec_componentObj Homeomorph.ulift.{1} Homeomorph.ulift.{1}
    (isScSmoothMap_typeModelEv_pow h0 h1 g c hm A hcov hs) l α).symm.trans
      (imageVec_typeModelEv h0 h1 g c hm A hcov hs i σ hsx hty hx hxs l hα)
  exact congrArg Subtype.val ((congrArg e h3).trans (he1 ⟨_, hk⟩))

end Zeros

/-! ## 11. The orientation of the solution set -/

section Position

variable {δ : ℕ → ℝ} (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
  {J : AlmostComplexStructure E2 S2} (hJ : IsCompatible omS2 J) {g : ℤ} {c : Module.Dual ℝ (DeRhamH2 E2 S2)}
  (hJs : J = jStd) (hg0 : g = 0) (hc0 : c = sphereClass)
  (D : PolyfoldData (goodUniformizers omS2 3 δ) (goodCS omS2 3 δ)) {κ : Type} (A : κ → LiftedChart omS2 3 δ J)
  (hcov : ∀ γ : StableMap omS2 3 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A)

local notation "𝕄" => typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)
local notation "𝔽" => typeDbar h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)
local notation "𝔼" => typeModelEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)

include hmono hlt hJs hg0 hc0 in
/-- **The kernel at a zero with three different marked values**, for the orientation of the Gromov–Witten section. -/
theorem hasKernelFrame_gwOrientation_sphere {y : (𝕄).Obj} (hys : y ∈ (𝕄).X.PObj.smoothSet) (hy : IsZeroAt (𝕄).P (𝔽) y) (hi : Injective (𝔼 y)) :
    HasKernelFrame (A := (𝕄)) (f := (𝔽)) (isFredholmFunctor_typeDbar h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest)
      (gwOrientation hJ h0 h1 g c D A hcov hest hA).o hys (imageVec Homeomorph.ulift.{1} (isScSmoothMap_modelEvaluation h0 h1 g c D A hcov))
      (p1orcRay (sphereProductComplex J (𝔼 y)) (sphereProductComplex_sq _)) :=
  hasKernelFrame_sphere h0 h1 hJ g c hJs hg0 hc0 D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest hA
    (isIndexAt_gwSection (theorem_2_13 Unit) h0 h1 hmono hlt g c D A hcov hest (by subst hJs hg0 hc0; exact isExpectedIndex_sphereClass) (O := (gwOrientation hJ h0 h1 g c D A hcov hest hA)) rfl)
    (gwOrientation hJ h0 h1 g c D A hcov hest hA).isOrientation.2
    (typeOrientation_isComplexAt h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hJ.isTame
      (fun _ _ h => let ⟨V, _, hV⟩ := D.T_germ h; ⟨V, hV⟩) hA hest) hys hy hi

variable {x y : (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.S.A.Obj} (K : KernelBranching (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.S.A (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.F (zeroMultisection (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.S.A) x) {i : K.ι}

include hmono hlt hJs hg0 hc0 in
/-- **The tangent space of the solution set at `y` is mapped bijectively to `T_w(S²)³`**, `w = ev(y)`, by `d ev`. -/
theorem bijOn_imageVec_sphere (hy : y ∈ K.M i) (hi : Injective (𝔼 y)) :
    BijOn (imageVec Homeomorph.ulift.{1} (isScSmoothMap_modelEvaluation h0 h1 g c D A hcov)) ((𝕄).X.PObj.submanifoldTangent (K.M i) y) univ :=
  have hy0 := isZeroAt_of_mem_sheet hJ h0 h1 D A hcov hest hA K hy
  (hasKernelFrame_gwOrientation_sphere h0 h1 hmono hlt hJ hJs hg0 hc0 D A hcov hest hA ((isFredholmFunctor_typeDbar h0 h1 g c D.metrizable_natTop A hcov
    (D.liftedTransitionsSmooth A) hest).2.mem_smoothSet_of_isZeroAt hy0) hy0 hi).bijOn K hy

include hmono hlt hJs hg0 hc0 in
/-- **The canonical orientation of the solution set is the product orientation of `(S²)³` under `d ev`**, at the solutions with three different
marked values: a frame `v` of the tangent space at `y` is positive if and only if `d ev(v)` is a positive basis of `T_w(S²)³`, `w = ev(y)`. -/
theorem isPos_orTangent_sphere_iff (hy : y ∈ K.M i) (hi : Injective (𝔼 y)) {v : Fin (5 + 1) → (𝕄).X.PObj.TangentSpace}
    (hv : ∀ j, v j ∈ (𝕄).X.PObj.submanifoldTangent (K.M i) y) :
    (K.orTangent (gwOrientation hJ h0 h1 g c D A hcov hest hA).hF.2 (gwOrientation hJ h0 h1 g c D A hcov hest hA).hsec (gwOrientation hJ h0 h1 g c D A hcov hest hA).o i y).IsPos v ↔ IsPositiveBasis (tangentOrToModel (sphereProductOrientation (𝔼 y)))
      fun j => imageVec Homeomorph.ulift.{1} (isScSmoothMap_modelEvaluation h0 h1 g c D A hcov) (v j) := by
  have hy0 := isZeroAt_of_mem_sheet hJ h0 h1 D A hcov hest hA K hy
  have h := (hasKernelFrame_gwOrientation_sphere h0 h1 hmono hlt hJ hJs hg0 hc0 D A hcov hest hA ((isFredholmFunctor_typeDbar h0 h1 g c
    D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).2.mem_smoothSet_of_isZeroAt hy0) hy0 hi).isPos_iff (gwOrientation hJ h0 h1 g c D A hcov hest hA).hsec K hy v
  refine h.trans (Iff.trans ?_ (isPositiveBasis_sphereProductOrientation_iff hJ (𝔼 y) (sphereProductComplex_sq _) six_eq_finrank _).symm)
  exact ⟨fun h => ⟨h.2.2.choose, h.2.2.choose_spec⟩, fun h => ⟨hv, six_eq_finrank, h.choose, h.choose_spec⟩⟩

end Position

end GWMemoir.General
