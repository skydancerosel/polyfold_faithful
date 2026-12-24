import SFT.Orbit.StandardMaps
import SFT.Orbit.CircleDegree
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Examples of weighted periodic orbits

Explicit objects which satisfy the assumptions of Fish–Hofer, *Notes on Polyfold Constructions II*, Section 3: Definitions 3.2,
3.27 and 3.37.  The period `T > 0`, the covering number `k ≥ 1` (for instance `k = 2`) and the weights `0 < δ₀ < δ₁ < ⋯` are
arbitrary.

## Main definitions and results

* `isCircleEmbedding_iff_isLoopEmbedding`: the two descriptions of embedded loops agree.
* **`EmbeddedOrbit.nonempty_averagingCoordinate`**: every `γ ∈ [γ]` of a periodic orbit in a finite-dimensional vector space has
  a good averaging coordinate; `EmbeddedOrbit.mapEmb`: the image of a periodic orbit in `Q` under a proper embedding.
* `circleRN hN`: the unit circle in the first two coordinates of `ℝᴺ`, `N ≥ 2`; **`circleCoordinate hN`**: the averaging
  coordinate `Φ(y) = arg(y₀ + i y₁)/2π` on `U = {(y₀, y₁) ≠ 0}`; **`exampleOrbitRN`**: the weighted periodic orbit.
* `Tube F = S¹ × F`, `F` a finite-dimensional vector space: a manifold, not compact for `F ≠ 0`, with the proper embedding
  `tubeEmb : S¹ × F → ℂ × F` (`isProperEmbedding_tubeEmb`); **`exampleOrbitTube`**: the weighted periodic orbit
  `t ↦ (t, 0)` in it.
* `exampleWeights m = 1 - 1/(m + 2)`: weights in `(0, 1)`.
* **`exists_weightedOrbit_RN`**, **`exists_weightedOrbit_tube`**: the summary.
-/

set_option autoImplicit false

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SFT

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => UnitAddCircle

/-! ## 1. Embedded loops -/

section Loops

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {γ : S¹ → M}

/-- The two descriptions of embedded loops, with derivatives on `S¹` and on `ℝ`, agree. -/
theorem isCircleEmbedding_iff_isLoopEmbedding : IsCircleEmbedding I γ ↔ IsLoopEmbedding I γ := by
  refine ⟨fun h => ⟨h.contMDiff.comp contMDiff_coeCircle, h.injective, fun t h0 => ?_⟩,
    fun h => isCircleEmbedding_of_mfderiv_ne_zero h.smooth h.inj h.immersion⟩
  rw [mfderiv_comp_coeCircle (h.contMDiff.contMDiffAt.mdifferentiableAt (by simp))] at h0
  obtain ⟨T, hT⟩ : ∃ T : ℝ →L[ℝ] E, T = mfderiv 𝓘(ℝ, ℝ) I γ (t : S¹) := ⟨_, rfl⟩
  have h1 : Injective T := by rw [hT]; exact h.injective_mfderiv (t : S¹)
  have h2 : T = 0 := hT.trans h0
  exact one_ne_zero (h1 (by rw [h2]; rfl : T 1 = T 0))

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M']

/-- The image of an embedded loop under an injective immersion. -/
theorem IsCircleEmbedding.comp (h : IsCircleEmbedding I γ) {f : M → M'} (h1 : ContMDiff I I' ∞ f) (h2 : Injective f)
    (h3 : ∀ x, Injective (mfderiv I I' f x)) : IsCircleEmbedding I' (f ∘ γ) := by
  refine ⟨h1.comp h.contMDiff, h2.comp h.injective, fun t => ?_⟩
  have h4 := (h1.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    (h.contMDiff.contMDiffAt.mdifferentiableAt (x := t) (by simp)).hasMFDerivAt
  rw [h4.mfderiv]
  exact (h3 (γ t)).comp (h.injective_mfderiv t)

/-- The image under an injective linear map. -/
theorem IsCircleEmbedding.clm_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {γ : S¹ → V} (h : IsCircleEmbedding 𝓘(ℝ, V) γ) (T : V →L[ℝ] W) (hT : Injective T) :
    IsCircleEmbedding 𝓘(ℝ, W) (T ∘ γ) :=
  h.comp T.contDiff.contMDiff hT fun x => by
    rw [(T.hasFDerivAt (x := x)).hasMFDerivAt.mfderiv]; exact hT

end Loops

namespace EmbeddedOrbit

/-- **Every periodic orbit in a vector space has a good averaging coordinate**, for each of its parametrizations. -/
theorem nonempty_averagingCoordinate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (o : EmbeddedOrbit 𝓘(ℝ, V) V) {γ : S¹ → V} (h : γ ∈ o.cls) : Nonempty (AveragingCoordinate γ) :=
  exists_averagingCoordinate (isCircleEmbedding_iff_isLoopEmbedding.2 (o.isLoopEmbedding h))

/-- The image of a periodic orbit in `Q` under a proper embedding `φ : Q → V` (Definition 3.27). -/
def mapEmb {E Q V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Q] [ChartedSpace E Q]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (o : EmbeddedOrbit 𝓘(ℝ, E) Q) {φ : Q → V} (hφ : IsProperEmbedding E φ) :
    EmbeddedOrbit 𝓘(ℝ, V) V :=
  o.map 𝓘(ℝ, V) φ fun _ hγ => isCircleEmbedding_iff_isLoopEmbedding.1
    ((isCircleEmbedding_iff_isLoopEmbedding.2 (o.isLoopEmbedding hγ)).comp hφ.contMDiff hφ.injective hφ.injective_mfderiv)

end EmbeddedOrbit

/-! ## 2. The angle in the plane -/

/-- The angle `arg(z)/2π ∈ ℝ/ℤ`. -/
def planeAngle (z : ℂ) : S¹ := ((Complex.arg z / (2 * Real.pi) : ℝ) : S¹)

/-- **The angle is smooth on `ℂ \ 0`.** -/
theorem contMDiffOn_planeAngle : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ planeAngle {0}ᶜ := fun z₀ hz₀ => by
  have hz₀' : z₀ ≠ 0 := hz₀
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => (Complex.log (z / z₀)).im) z₀ := by
    have h2 : ContDiffAt ℝ ∞ Complex.log (z₀ / z₀) := by
      rw [div_self hz₀']
      exact (Complex.contDiffAt_log (n := ∞) Complex.one_mem_slitPlane).restrict_scalars ℝ
    exact Complex.imCLM.contDiff.contDiffAt.comp z₀
      (ContDiffAt.comp z₀ (g := Complex.log) (f := fun z => z / z₀) h2 (contDiffAt_id.div_const z₀))
  refine ContMDiffAt.contMDiffWithinAt (contMDiffAt_circle_iff.2
    ⟨fun z => (Complex.log (z / z₀)).im / (2 * Real.pi) + Complex.arg z₀ / (2 * Real.pi),
      ((h1.div_const _).add contDiffAt_const).contMDiffAt, ?_⟩)
  filter_upwards [isOpen_compl_singleton.mem_nhds hz₀] with z hz
  have hz' : z ≠ 0 := hz
  have h3 := Complex.arg_div_coe_angle hz' hz₀'
  rw [← Real.Angle.coe_sub, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h3
  obtain ⟨n, hn⟩ := h3
  refine coeCircle_eq_iff.2 ⟨-n, ?_⟩
  rw [Complex.log_im]
  have hpi := Real.pi_ne_zero
  push_cast
  field_simp
  linarith

theorem planeAngle_unitLoop (t : S¹) : planeAngle (unitLoop t) = t := by
  obtain ⟨t, rfl⟩ := surjective_coeCircle t
  have hpi := Real.pi_ne_zero
  have h1 : unitLoop (t : S¹) = Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
    rw [unitLoop_coe]; push_cast; rfl
  have h2 := Complex.arg_exp_mul_I (2 * Real.pi * t)
  rw [planeAngle, h1, h2]
  refine coeCircle_eq_iff.2 ⟨-toIocDiv Real.two_pi_pos (-Real.pi) (2 * Real.pi * t), ?_⟩
  rw [toIocMod, zsmul_eq_mul]
  push_cast
  field_simp
  ring

/-! ## 3. A circle in `ℝᴺ` -/

section RN

variable {N : ℕ} (hN : 2 ≤ N)

/-- The plane of the first two coordinates of `ℝᴺ`. -/
def planeIncl : ℂ →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (Complex.reCLM.smulRight (EuclideanSpace.single (⟨0, by omega⟩ : Fin N) (1 : ℝ))) +
    Complex.imCLM.smulRight (EuclideanSpace.single (⟨1, by omega⟩ : Fin N) (1 : ℝ))

/-- The projection `y ↦ y₀ + i y₁`. -/
def planeProj : EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj (⟨0, by omega⟩ : Fin N))) +
    (EuclideanSpace.proj (⟨1, by omega⟩ : Fin N) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).smulRight Complex.I

theorem planeProj_planeIncl (z : ℂ) : planeProj hN (planeIncl hN z) = z := by
  apply Complex.ext <;> simp [planeProj, planeIncl]

/-- **The unit circle in the first two coordinates**, `t ↦ (cos 2πt, sin 2πt, 0, …, 0)`. -/
def circleRN : C(S¹, EuclideanSpace ℝ (Fin N)) := ⟨planeIncl hN ∘ unitLoop, by fun_prop⟩

theorem circleRN_apply (t : ℝ) : circleRN hN (t : S¹) =
    Real.cos (2 * Real.pi * t) • EuclideanSpace.single (⟨0, by omega⟩ : Fin N) (1 : ℝ) +
      Real.sin (2 * Real.pi * t) • EuclideanSpace.single (⟨1, by omega⟩ : Fin N) (1 : ℝ) := by
  have h : unitLoop (t : S¹) = Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
    rw [unitLoop_coe]; push_cast; rfl
  change planeIncl hN (unitLoop (t : S¹)) = _
  rw [h, planeIncl]
  simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem isCircleEmbedding_circleRN : IsCircleEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (circleRN hN) :=
  isCircleEmbedding_unitLoop.clm_comp (planeIncl hN) (LeftInverse.injective (planeProj_planeIncl hN))

/-- **An explicit averaging coordinate**: `Φ(y) = arg(y₀ + i y₁)/2π` on the set where `(y₀, y₁) ≠ 0`. -/
def circleCoordinate : AveragingCoordinate (circleRN hN) where
  domain := {y | planeProj hN y ≠ 0}
  isOpen_domain := isOpen_ne_fun (planeProj hN).continuous continuous_const
  toFun y := planeAngle (planeProj hN y)
  contMDiffOn := contMDiffOn_planeAngle.comp (planeProj hN).contDiff.contMDiff.contMDiffOn fun _ hy => hy
  mem_domain t := by
    change planeProj hN (planeIncl hN (unitLoop t)) ≠ 0
    rw [planeProj_planeIncl]
    exact Circle.coe_ne_zero _
  apply_loop t := by
    change planeAngle (planeProj hN (planeIncl hN (unitLoop t))) = t
    rw [planeProj_planeIncl, planeAngle_unitLoop]

/-- **The weighted periodic orbit** `([γ], T, k, δ)` in `ℝᴺ`, `N ≥ 2`, over the unit circle. -/
def exampleOrbitRN {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hδ : StrictMono δ) :
    WeightedOrbit 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)) where
  toEmbeddedOrbit := .mk' (isCircleEmbedding_iff_isLoopEmbedding.1 (isCircleEmbedding_circleRN hN)) hT hk
  δ := δ
  δ_pos := h0
  δ_mono := hδ

theorem circleRN_mem {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hδ : StrictMono δ) :
    ⇑(circleRN hN) ∈ (exampleOrbitRN hN hT hk h0 hδ).cls := ⟨0, shiftLoop_zero _⟩

end RN

/-! ## 4. A circle in a manifold -/

section Tube

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The manifold `S¹ × F`. -/
def Tube : Type _ := S¹ × F

instance : TopologicalSpace (Tube F) := inferInstanceAs (TopologicalSpace (S¹ × F))
instance : T2Space (Tube F) := inferInstanceAs (T2Space (S¹ × F))
instance : ConnectedSpace (Tube F) := inferInstanceAs (ConnectedSpace (S¹ × F))
instance : ChartedSpace (ℝ × F) (Tube F) := inferInstanceAs (ChartedSpace (ModelProd ℝ F) (S¹ × F))

instance : IsManifold 𝓘(ℝ, ℝ × F) ∞ (Tube F) := by
  rw [modelWithCornersSelf_prod]
  exact inferInstanceAs (IsManifold (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) ∞ (S¹ × F))

/-- `S¹ × F` is not compact if `F ≠ 0`. -/
theorem not_compactSpace_tube [Nontrivial F] : ¬ CompactSpace (Tube F) := fun h => by
  have h1 : CompactSpace (S¹ × F) := h
  have h2 : CompactSpace F := ⟨by
    rw [← image_univ_of_surjective (Prod.snd_surjective (α := S¹) (β := F))]
    exact isCompact_univ.image continuous_snd⟩
  exact NormedSpace.noncompactSpace ℝ F |>.noncompact_univ isCompact_univ

/-- The embedding `(t, y) ↦ (e^{2πit}, y)` of `S¹ × F` into `ℂ × F`. -/
def tubeEmb : Tube F → ℂ × F := Prod.map unitLoop id

variable {F} in
private theorem injective_mfderiv_prodMap_id {f : S¹ → ℂ} {x : S¹ × F} (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) f x.1)
    (h : Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) f x.1)) :
    Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (Prod.map f id) x) := by
  rw [mfderiv_prodMap hf mdifferentiableAt_id, mfderiv_id]
  exact h.prodMap injective_id

/-- **`tubeEmb` is a proper embedding.** -/
theorem isProperEmbedding_tubeEmb : IsProperEmbedding (ℝ × F) (tubeEmb F) where
  contMDiff := by
    rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact isCircleEmbedding_unitLoop.contMDiff.prodMap contMDiff_id
  injective := isCircleEmbedding_unitLoop.injective.prodMap injective_id
  injective_mfderiv x := by
    rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact injective_mfderiv_prodMap_id (F := F) (f := unitLoop) (x := x)
      (isCircleEmbedding_unitLoop.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (isCircleEmbedding_unitLoop.injective_mfderiv _)
  isProperMap := (unitLoop.continuous.isClosedEmbedding isCircleEmbedding_unitLoop.injective).isProperMap.prodMap
    isProperMap_id

/-- The loop `t ↦ (t, 0)`. -/
def tubeLoop : S¹ → Tube F := fun t => (t, (0 : F))

theorem isCircleEmbedding_tubeLoop : IsCircleEmbedding 𝓘(ℝ, ℝ × F) (tubeLoop F) where
  contMDiff := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const
  injective := fun _ _ h => congrArg Prod.fst h
  injective_mfderiv t := by
    have h : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) (fun t : S¹ => (t, (0 : F))) t
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] F)) := (hasMFDerivAt_id t).prodMk (hasMFDerivAt_const (0 : F) t)
    rw [modelWithCornersSelf_prod]
    have h2 := h.mfderiv
    change Injective (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) (fun t : S¹ => (t, (0 : F))) t)
    rw [h2]
    exact fun _ _ h => congrArg Prod.fst h

/-- **The weighted periodic orbit** `t ↦ (t, 0)` in `S¹ × F`, with arbitrary `T`, `k`, `δ`. -/
def exampleOrbitTube {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hδ : StrictMono δ) :
    WeightedOrbit 𝓘(ℝ, ℝ × F) (Tube F) where
  toEmbeddedOrbit := .mk' (isCircleEmbedding_iff_isLoopEmbedding.1 (isCircleEmbedding_tubeLoop F)) hT hk
  δ := δ
  δ_pos := h0
  δ_mono := hδ

end Tube

/-! ## 5. Summary -/

/-- The weights `δ_m = 1 - 1/(m + 2)`, `1/2 ≤ δ_m < 1`. -/
def exampleWeights (m : ℕ) : ℝ := 1 - 1 / (m + 2)

theorem exampleWeights_pos : 0 < exampleWeights 0 := by norm_num [exampleWeights]

theorem exampleWeights_lt_one (m : ℕ) : exampleWeights m < 1 := by
  have : (0 : ℝ) < 1 / (m + 2) := by positivity
  rw [exampleWeights]; linarith

theorem strictMono_exampleWeights : StrictMono exampleWeights := strictMono_nat_of_lt_succ fun m => by
  have h : (1 : ℝ) / ((m + 1 : ℕ) + 2) < 1 / (m + 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
  rw [exampleWeights, exampleWeights]; linarith

/-- **Weighted periodic orbits in `ℝᴺ`** exist for all `N ≥ 2`, `T > 0`, `k ≥ 1` and all weights, with a good averaging coordinate
for every parametrization. -/
theorem exists_weightedOrbit_RN {N : ℕ} (hN : 2 ≤ N) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) {δ : ℕ → ℝ} (h0 : 0 < δ 0)
    (hδ : StrictMono δ) : ∃ o : WeightedOrbit 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)),
      o.T = T ∧ o.k = k ∧ o.δ = δ ∧ ∀ γ ∈ o.cls, Nonempty (AveragingCoordinate γ) :=
  ⟨exampleOrbitRN hN hT hk h0 hδ, rfl, rfl, rfl, fun _ hγ => EmbeddedOrbit.nonempty_averagingCoordinate _ hγ⟩

/-- **Weighted periodic orbits in the manifold `S¹ × F`**, properly embedded in `ℂ × F`, exist for all `T > 0`, `k ≥ 1` and all
weights; their images in `ℂ × F` have good averaging coordinates. -/
theorem exists_weightedOrbit_tube (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {T : ℝ}
    (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hδ : StrictMono δ) :
    ∃ o : WeightedOrbit 𝓘(ℝ, ℝ × F) (Tube F), o.T = T ∧ o.k = k ∧ o.δ = δ ∧
      ∀ γ ∈ (o.mapEmb (isProperEmbedding_tubeEmb F)).cls, Nonempty (AveragingCoordinate γ) :=
  ⟨exampleOrbitTube F hT hk h0 hδ, rfl, rfl, rfl, fun _ hγ => EmbeddedOrbit.nonempty_averagingCoordinate _ hγ⟩

/-- The doubly covered unit circle in `ℝ²` with period `1` and the weights `1 - 1/(m + 2)`. -/
def doubleCircle : WeightedOrbit 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  exampleOrbitRN le_rfl one_pos one_le_two exampleWeights_pos strictMono_exampleWeights

theorem doubleCircle_k : doubleCircle.k = 2 := rfl

end SFT
