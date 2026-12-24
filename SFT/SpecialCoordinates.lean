import SFT.PeriodicOrbit
import SFT.Symplectization
import SFT.LoopOperator
import GWMemoir.TorusTarget

/-!
# Special coordinates near a periodic orbit

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §18.3.1 and Lemma 18.14.

The model is `Q₀ = S¹ × ℝ^{2n-2}` with `γ₀(t) = (t, 0)`.  Maps from `S¹ × F` are lifted to `ℝ × F`.

## Main definitions

* **`SpecialCoord J J₀`** (Definition 18.12): a diffeomorphism `φ` of an open set of `Q` onto an open
  neighbourhood of `S¹ × {0}` in `S¹ × F`, mapping `ξ` along the loop `φ.loop = φ⁻¹ ∘ γ₀` to `{0} × F`,
  complex linearly and isometrically.
* `SpecialCoord.field τ`: the vector field `τ Tφ ∘ R ∘ φ⁻¹` on `ℝ × F`.
* `SpecialCoord.Bhat τ t`: its derivative at `γ₀(t)`; **`SpecialCoord.B τ t`**: the part `F → F`.
* `SpecialCoord.rotate`: the coordinates `(· - c) ∘ φ`.
* `lemma_18_13 J P J₀`: the statement of Lemma 18.13; by `lemma_18_13_of` one representative suffices.
  It is proved in `SFT.SpecialCoordinatesExist`.

## Main results

* **`SpecialCoord.Bhat_apply`** (Lemma 18.14 (1)): `B̂(t)(h₁, Δ) = (0, B(t) Δ)`.
* **`SpecialCoord.B_symm`** (Lemma 18.14 (2)): `J₀ B(t)` is symmetric.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped Manifold RealInnerProductSpace

/-- Smoothness `C^∞`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ### Forms pulled back to a normed space -/

section PullV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The pull-back of a form on `Q` by a map `Ψ : V → Q` of a normed space. -/
def pullV {k : ℕ} (Ψ : V → Q) (η : Form E Q k) : V → V [⋀^Fin k]→L[ℝ] ℝ :=
  pull 𝓘(ℝ, V) 𝓘(ℝ, E) Ψ η

theorem chartForm_self {k : ℕ} (η : V → V [⋀^Fin k]→L[ℝ] ℝ) (x : V) :
    Polyfold.ManifoldForm.chartForm 𝓘(ℝ, V) (M := V) (chartAt V x) η = η := by
  funext y
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h := chartForm_at (E := V) (Q := V) (k := k) η (q := x) (p := y)
    (by rw [chartAt_self_eq]; exact mem_univ _) v
  have e : ∀ u : V, frameAt (E := V) x y u = u := fun u =>
    congrArg (fun L : V →L[ℝ] V => L u) (TangentBundle.coordChange_model_space (𝕜 := ℝ) x y y)
  simp only [e] at h
  exact h

theorem contDiffAt_pullV {k : ℕ} {Ψ : V → Q} {η : Form E Q k} (hη : IsSmoothForm η) {x : V}
    (hΨ : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ Ψ x) : ContDiffAt ℝ ∞ (pullV Ψ η) x := by
  have hd : ∀ᶠ z in 𝓝 x, MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) Ψ z :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1
      (hΨ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by norm_cast))).mono fun z hz =>
        hz.mdifferentiableAt (by simp)
  have h1 := chartForm_pull_eventuallyEq (J := 𝓘(ℝ, V)) (I := 𝓘(ℝ, E)) (f := Ψ) (k := k) η
    (mem_chart_source V x) (mem_chart_source E (Ψ x)) hd
  have h2 := contDiffAt_writtenInExtChartAt (J := 𝓘(ℝ, V)) (I := 𝓘(ℝ, E)) (mem_chart_source V x)
    (mem_chart_source E (Ψ x)) hΨ
  have hF : writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, E) x Ψ (extChartAt 𝓘(ℝ, V) x x) =
      extChartAt 𝓘(ℝ, E) (Ψ x) (Ψ x) := by simp [writtenInExtChartAt]
  rw [show Polyfold.ManifoldForm.chartForm 𝓘(ℝ, V) (chartAt V x) (pull 𝓘(ℝ, V) 𝓘(ℝ, E) Ψ η) =
    pullV Ψ η from chartForm_self _ x] at h1
  have hx : extChartAt 𝓘(ℝ, V) x x = x := rfl
  rw [hx] at h1 h2 hF
  refine ContDiffAt.congr_of_eventuallyEq ?_ h1
  rw [← contDiffWithinAt_univ]
  refine Polyfold.ContDiffWithinAt.formPullback' (r := ∞) ?_ ?_
  · rw [contDiffWithinAt_univ]
    have h0 : ContDiffAt ℝ ∞ (Polyfold.ManifoldForm.chartForm 𝓘(ℝ, E) (chartAt E (Ψ x)) η)
        (writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, E) x Ψ x) :=
      hF ▸ hη.contDiffAt _ (mem_extChartAt_target _)
    exact h0.comp _ h2
  · rw [contDiffWithinAt_univ]; exact h2.fderiv_right (by simp)

theorem extDeriv_pullV {k : ℕ} {Ψ : V → Q} {η : Form E Q k} (hη : IsSmoothForm η) {x : V}
    (hΨ : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ Ψ x) :
    _root_.extDeriv (pullV Ψ η) x = pullV Ψ (dForm η) x := by
  have h1 := extDeriv_pull (J := 𝓘(ℝ, V)) (I := 𝓘(ℝ, E)) (f := Ψ) (ω := η)
    (Polyfold.ManifoldForm.ContMDiffForm.of_le (I := 𝓘(ℝ, E)) (M := Q) hη (by norm_cast)) hΨ
  have h2 := extDeriv_eq_chart (I := 𝓘(ℝ, V)) (M := V) (pullV Ψ η) x
  rw [chartForm_self, show extChartAt 𝓘(ℝ, V) x x = x from rfl] at h2
  exact h2.symm.trans h1

theorem pullV_one (Ψ : V → Q) (l : Form E Q 1) (x v : V) :
    pullV Ψ l x ![v] = l (Ψ x) ![(mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) Ψ x v : E)] := by
  refine congrArg (l (Ψ x)) ?_
  funext i; fin_cases i; rfl

theorem pullV_two (Ψ : V → Q) (w : Form E Q 2) (x u v : V) :
    pullV Ψ w x ![u, v] = w (Ψ x) ![(mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) Ψ x u : E),
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) Ψ x v : E)] := by
  refine congrArg (w (Ψ x)) ?_
  funext i; fin_cases i <;> rfl

end PullV

/-! ### Loops from periodic functions -/

/-- The continuous map on `S¹` of a `1`-periodic continuous function. -/
def loopLift {X : Type*} [TopologicalSpace X] (f : ℝ → X) (hp : Periodic f 1) (hc : Continuous f) :
    C(S¹, X) := ⟨hp.lift, continuous_coinduced_dom.2 hc⟩

@[simp]
theorem loopLift_coe {X : Type*} [TopologicalSpace X] (f : ℝ → X) (hp : Periodic f 1)
    (hc : Continuous f) (t : ℝ) : loopLift f hp hc (t : S¹) = f t := rfl

/-! ### Special coordinates -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The covering `ℝ × F → S¹ × F`. -/
def covMap (y : ℝ × F) : S¹ × F := ((y.1 : S¹), y.2)

theorem continuous_covMap : Continuous (covMap : ℝ × F → S¹ × F) :=
  ((AddCircle.continuous_mk' 1).comp continuous_fst).prodMk continuous_snd

/-- The map `φ⁻¹` lifted to `ℝ × F`. -/
def liftMap (φ : OpenPartialHomeomorph Q (S¹ × F)) (y : ℝ × F) : Q := φ.symm (covMap y)

/-- The tangent map of the lift of `φ⁻¹`. -/
def liftD (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E Q]
    (φ : OpenPartialHomeomorph Q (S¹ × F)) (y : ℝ × F) : ℝ × F →L[ℝ] E :=
  mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) (liftMap φ) y

/-- **Definition 18.12**: a special coordinate transformation `φ`, defined on an open subset of `Q`,
onto an open neighbourhood of `γ₀(S¹) = S¹ × {0}` in `S¹ × F`.  It is a diffeomorphism (`φ⁻¹` is smooth with
invertible tangent maps).  Condition (1) defines the loop `γ^φ = φ⁻¹ ∘ γ₀` (`SpecialCoord.loop`).
Condition (2): `Tφ⁻¹(γ₀(t))` maps `{0} × F` to `ξ`, is complex linear, and isometric for the inner products
`ω(·, J ·)` on `ξ` and `⟨·, ·⟩` on `F`. -/
structure SpecialCoord (J : H.CompatibleJ) (J₀ : ComplexStr F) where
  /-- the map `φ` -/
  φ : OpenPartialHomeomorph Q (S¹ × F)
  axis : ∀ t : S¹, (t, (0 : F)) ∈ φ.target
  smooth : ∀ y : ℝ × F, covMap y ∈ φ.target → ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) ∞ (liftMap φ) y
  bij : ∀ y : ℝ × F, covMap y ∈ φ.target → Bijective (liftD E φ y)
  xi : ∀ (t : ℝ) (v : F), liftD E φ (t, 0) (0, v) ∈ H.xi (φ.symm ((t : S¹), 0))
  complex : ∀ (t : ℝ) (v : F),
    J.J (φ.symm ((t : S¹), 0)) (liftD E φ (t, 0) (0, v)) = liftD E φ (t, 0) (0, J₀.J v)
  isom : ∀ (t : ℝ) (v w : F), H.om (φ.symm ((t : S¹), 0))
    ![liftD E φ (t, 0) (0, v), J.J (φ.symm ((t : S¹), 0)) (liftD E φ (t, 0) (0, w))] = ⟪v, w⟫

namespace SpecialCoord

variable {J : H.CompatibleJ} {J₀ : ComplexStr F} (φ : SpecialCoord J J₀)

/-- The representative `γ^φ`, `φ ∘ γ^φ = γ₀`. -/
def loop (t : S¹) : Q := φ.φ.symm (t, 0)

/-- `φ(γ^φ(t)) = γ₀(t)` (Definition 18.12 (1)). -/
theorem apply_loop (t : S¹) : φ.φ (φ.loop t) = (t, 0) := φ.φ.right_inv (φ.axis t)

/-- The domain in `ℝ × F`. -/
def dom : Set (ℝ × F) := covMap ⁻¹' φ.φ.target

theorem isOpen_dom : IsOpen φ.dom := φ.φ.open_target.preimage continuous_covMap

theorem axis_mem (t : ℝ) : (t, (0 : F)) ∈ φ.dom := φ.axis t

/-- The lift of `φ⁻¹`. -/
def lift : ℝ × F → Q := liftMap φ.φ

/-- The tangent map of the lift of `φ⁻¹`. -/
def D (y : ℝ × F) : ℝ × F →L[ℝ] E := liftD E φ.φ y

theorem lift_axis (t : ℝ) : φ.lift (t, 0) = φ.loop t := rfl

theorem lift_smooth {y : ℝ × F} (hy : y ∈ φ.dom) : ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) ∞ φ.lift y :=
  φ.smooth y hy

theorem hasMFDerivAt {y : ℝ × F} (hy : y ∈ φ.dom) :
    HasMFDerivAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) φ.lift y (φ.D y) :=
  ((φ.smooth y hy).mdifferentiableAt (by simp)).hasMFDerivAt

/-- The tangent map as an isomorphism. -/
def Dequiv {y : ℝ × F} (hy : y ∈ φ.dom) : (ℝ × F) ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofBijective (φ.D y) (LinearMap.ker_eq_bot.2 (φ.bij y hy).1)
    (LinearMap.range_eq_top.2 (φ.bij y hy).2)

theorem Dequiv_coe {y : ℝ × F} (hy : y ∈ φ.dom) : (φ.Dequiv hy : ℝ × F →L[ℝ] E) = φ.D y :=
  ContinuousLinearMap.ext fun _ => rfl

theorem inverse_D {y : ℝ × F} (hy : y ∈ φ.dom) : (φ.D y).inverse = (φ.Dequiv hy).symm := by
  rw [← φ.Dequiv_coe hy, ContinuousLinearMap.inverse_equiv]

theorem D_inverse {y : ℝ × F} (hy : y ∈ φ.dom) (v : E) : φ.D y ((φ.D y).inverse v) = v := by
  rw [φ.inverse_D hy]; exact (φ.Dequiv hy).apply_symm_apply v

theorem inverse_D_apply {y : ℝ × F} (hy : y ∈ φ.dom) (v : ℝ × F) :
    (φ.D y).inverse (φ.D y v) = v := by
  rw [φ.inverse_D hy]; exact (φ.Dequiv hy).symm_apply_apply v

/-! ### Periodicity -/

theorem lift_add_one (y : ℝ × F) : φ.lift (y + (1, 0)) = φ.lift y := by
  change φ.φ.symm _ = φ.φ.symm _
  congr 1
  refine Prod.ext ?_ (add_zero _)
  change ((y.1 + 1 : ℝ) : S¹) = (y.1 : S¹)
  exact AddCircle.coe_add_period 1 y.1

theorem dom_add_one {y : ℝ × F} (hy : y ∈ φ.dom) : y + (1, 0) ∈ φ.dom := by
  change covMap _ ∈ φ.φ.target
  have : covMap (y + (1, 0)) = covMap y := by
    refine Prod.ext ?_ (add_zero _)
    exact AddCircle.coe_add_period 1 y.1
  rw [this]; exact hy

theorem D_add_one {y : ℝ × F} (hy : y ∈ φ.dom) : φ.D (y + (1, 0)) = φ.D y := by
  have h1 := φ.hasMFDerivAt (φ.dom_add_one hy)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) (fun z : ℝ × F => z + (1, 0)) y
      (ContinuousLinearMap.id ℝ (ℝ × F)) :=
    ((hasFDerivAt_id y).add_const ((1 : ℝ), (0 : F))).hasMFDerivAt
  have h3 := HasMFDerivAt.comp y h1 h2
  have h4 : φ.lift ∘ (fun z : ℝ × F => z + (1, 0)) = φ.lift := funext φ.lift_add_one
  rw [h4] at h3
  exact hasMFDerivAt_unique h3 (φ.hasMFDerivAt hy)

/-! ### The vector field -/

/-- The vector field `τ Tφ ∘ R ∘ φ⁻¹` on `ℝ × F`. -/
def field (τ : ℝ) (y : ℝ × F) : ℝ × F := τ • (φ.D y).inverse (H.reeb (φ.lift y))

theorem D_field (τ : ℝ) {y : ℝ × F} (hy : y ∈ φ.dom) :
    φ.D y (φ.field τ y) = τ • H.reeb (φ.lift y) := by
  rw [field, map_smul, φ.D_inverse hy]

theorem field_add_one (τ : ℝ) {y : ℝ × F} (hy : y ∈ φ.dom) :
    φ.field τ (y + (1, 0)) = φ.field τ y := by
  rw [field, field, φ.D_add_one hy, φ.lift_add_one]

theorem contDiffAt_field (τ : ℝ) {y : ℝ × F} (hy : y ∈ φ.dom) : ContDiffAt ℝ ∞ (φ.field τ) y := by
  have hV : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨q, H.reeb q⟩ : TangentBundle 𝓘(ℝ, E) Q)) (φ.lift y) :=
    H.isSmoothField_reeb.section _
  have hinv : (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) φ.lift y).IsInvertible := ⟨φ.Dequiv hy, φ.Dequiv_coe hy⟩
  have h1 := ContMDiffAt.mpullback_vectorField_preimage (I := 𝓘(ℝ, ℝ × F)) (I' := 𝓘(ℝ, E)) (n := ∞) (m := ∞)
    (V := H.reeb) hV (φ.smooth y hy) hinv (by simp)
  have h2 := contMDiffAt_vectorSpace_iff_contDiffAt.1 h1
  exact h2.const_smul τ

/-- `B̂^φ(t)`: the derivative of `y ↦ τ Tφ(R(φ⁻¹(y)))` at `γ₀(t)`. -/
def Bhat (τ t : ℝ) : ℝ × F →L[ℝ] ℝ × F := fderiv ℝ (φ.field τ) (t, 0)

theorem hasFDerivAt_field (τ t : ℝ) : HasFDerivAt (φ.field τ) (φ.Bhat τ t) (t, 0) :=
  ((φ.contDiffAt_field τ (φ.axis_mem t)).differentiableAt (by simp)).hasFDerivAt

theorem Bhat_add_one (τ t : ℝ) : φ.Bhat τ (t + 1) = φ.Bhat τ t := by
  have h1 := φ.hasFDerivAt_field τ (t + 1)
  have e : ((t + 1 : ℝ), (0 : F)) = (t, 0) + (1, 0) := by simp
  rw [e] at h1
  have h2 := HasFDerivAt.comp (t, (0 : F)) h1
    ((hasFDerivAt_id (t, (0 : F))).add_const ((1 : ℝ), (0 : F)))
  have h3 : (φ.field τ ∘ fun z : ℝ × F => z + (1, 0)) =ᶠ[𝓝 (t, 0)] φ.field τ := by
    filter_upwards [φ.isOpen_dom.mem_nhds (φ.axis_mem t)] with z hz
    exact φ.field_add_one τ hz
  exact (h2.congr_of_eventuallyEq h3.symm).unique (φ.hasFDerivAt_field τ t)

theorem continuous_Bhat (τ : ℝ) : Continuous (φ.Bhat τ) := by
  rw [continuous_iff_continuousAt]
  intro t
  have h1 : ContinuousAt (fderiv ℝ (φ.field τ)) (t, 0) :=
    ((φ.contDiffAt_field τ (φ.axis_mem t)).fderiv_right (m := 0) (by simp)).continuousAt
  exact ContinuousAt.comp (f := fun t : ℝ => (t, (0 : F))) h1 (by fun_prop)

/-- **`B^φ(t) : F → F`**, the part of `B̂^φ(t)` along `F`, as a loop. -/
def B (τ : ℝ) : C(S¹, F →L[ℝ] F) :=
  loopLift (fun t => (ContinuousLinearMap.snd ℝ ℝ F).comp ((φ.Bhat τ t).comp
    (ContinuousLinearMap.inr ℝ ℝ F))) (fun t => by simp only [φ.Bhat_add_one])
    (continuous_const.clm_comp ((φ.continuous_Bhat τ).clm_comp continuous_const))

theorem B_coe (τ t : ℝ) (v : F) : φ.B τ (t : S¹) v = (φ.Bhat τ t (0, v)).2 := rfl

/-! ### The structure along the axis -/

variable {φ} {τ : ℝ}

/-- `Tφ⁻¹(1, 0) = dγ/dt = τ R`. -/
theorem D_one (hγ : SolvesReeb H φ.loop τ) (t : ℝ) :
    φ.D (t, 0) (1, 0) = τ • H.reeb (φ.loop t) := by
  have h1 := φ.hasMFDerivAt (φ.axis_mem t)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × F) (fun s : ℝ => (s, (0 : F))) t
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
    ((hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : F) t)).hasMFDerivAt
  have h3 := HasMFDerivAt.comp t h1 h2
  have h4 := (hγ t (mem_univ _)).hasMFDerivAt univ_mem
  have h5 := hasMFDerivAt_unique h3 h4
  have h6 := congrArg (fun L : ℝ →L[ℝ] E => L 1) h5
  refine Eq.trans ?_ (h6.trans ?_)
  · rfl
  · change (1 : ℝ) • τ • H.reeb (φ.loop t) = _
    rw [one_smul]

theorem D_apply (hγ : SolvesReeb H φ.loop τ) (t h : ℝ) (Δ : F) :
    φ.D (t, 0) (h, Δ) = (h * τ) • H.reeb (φ.loop t) + φ.D (t, 0) (0, Δ) := by
  have e : (h, Δ) = h • ((1 : ℝ), (0 : F)) + (0, Δ) := by simp
  rw [e, map_add, map_smul, D_one hγ, smul_smul]

/-- The field is `(1, 0)` along the axis. -/
theorem field_axis (hγ : SolvesReeb H φ.loop τ) (t : ℝ) : φ.field τ (t, 0) = (1, 0) := by
  refine (φ.bij _ (φ.axis_mem t)).1 ?_
  exact (φ.D_field τ (φ.axis_mem t)).trans (D_one hγ t).symm

variable (φ) in
theorem om_D (t : ℝ) (v w : F) :
    H.om (φ.loop t) ![φ.D (t, 0) (0, v), φ.D (t, 0) (0, w)] = ⟪J₀.J v, w⟫ := by
  have h1 := φ.isom t v (J₀.J w)
  have h2 := φ.complex t (J₀.J w)
  rw [h2, J₀.sq] at h1
  have h3 : liftD E φ.φ (t, 0) (0, -w) = -φ.D (t, 0) (0, w) := by
    have : ((0 : ℝ), -w) = -((0 : ℝ), w) := by simp
    rw [this, map_neg]; rfl
  rw [h3, ← twoL_apply, map_neg, twoL_apply] at h1
  rw [J₀.skew, ← h1, neg_neg]; rfl

/-- `λ` read in the coordinates along the axis. -/
theorem lam_axis (hγ : SolvesReeb H φ.loop τ) (t : ℝ) (v : ℝ × F) :
    pullV φ.lift H.lam (t, 0) ![v] = v.1 * τ := by
  rw [pullV_one]
  change H.lam (φ.loop t) ![φ.D (t, 0) (v.1, v.2)] = _
  rw [D_apply hγ, H.lam_add, H.lam_smul, H.lam_reeb,
    show H.lam (φ.loop t) ![φ.D (t, 0) (0, v.2)] = 0 from H.mem_xi.1 (φ.xi t v.2)]
  ring

/-- `ω` read in the coordinates along the axis. -/
theorem om_axis (hγ : SolvesReeb H φ.loop τ) (t : ℝ) (u v : ℝ × F) :
    pullV φ.lift H.om (t, 0) ![u, v] = ⟪J₀.J u.2, v.2⟫ := by
  rw [pullV_two]
  change H.om (φ.loop t) ![φ.D (t, 0) (u.1, u.2), φ.D (t, 0) (v.1, v.2)] = _
  rw [D_apply hγ, D_apply hγ t v.1, ← φ.om_D t, ← twoL_apply, map_add, map_smul, twoL_apply,
    H.om_reeb', smul_zero, zero_add, map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    twoL_apply, twoL_apply, H.om_reeb, smul_zero, zero_add]

/-- A map constant along the axis has derivative zero in the direction of the axis. -/
theorem fderiv_axis {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : ℝ × F → W} {t : ℝ}
    (hg : DifferentiableAt ℝ g (t, 0)) (hc : ∀ s : ℝ, g (s, 0) = g (t, 0)) :
    fderiv ℝ g (t, 0) (1, 0) = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => (s, (0 : F))) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : F))
  have h2 := hg.hasFDerivAt.comp_hasDerivAt t h1
  have h3 : g ∘ (fun s : ℝ => (s, (0 : F))) = fun _ => g (t, 0) := funext hc
  rw [h3] at h2
  exact h2.unique (hasDerivAt_const t _)

theorem Bhat_one (hγ : SolvesReeb H φ.loop τ) (t : ℝ) : φ.Bhat τ t (1, 0) = 0 :=
  fderiv_axis (φ.hasFDerivAt_field τ t).differentiableAt fun s => by
    rw [field_axis hγ, field_axis hγ]

theorem Bhat_fst (hγ : SolvesReeb H φ.loop τ) (hτ : τ ≠ 0) (t : ℝ) (v : ℝ × F) :
    (φ.Bhat τ t v).1 = 0 := by
  have hy := φ.axis_mem t
  have hl : DifferentiableAt ℝ (pullV φ.lift H.lam) (t, 0) :=
    (contDiffAt_pullV H.smooth_lam (φ.lift_smooth hy)).differentiableAt (by simp)
  have h1 := lie_one (X := φ.field τ) (c := τ) hl (φ.hasFDerivAt_field τ t).differentiableAt
    (by
      filter_upwards [φ.isOpen_dom.mem_nhds hy] with z hz
      rw [pullV_one]
      change H.lam (φ.lift z) ![φ.D z (φ.field τ z)] = τ
      rw [φ.D_field τ hz, H.lam_smul, H.lam_reeb, mul_one])
    (fun u => by
      rw [extDeriv_pullV H.smooth_lam (φ.lift_smooth hy), pullV_two]
      change dForm H.lam (φ.lift (t, 0)) ![φ.D (t, 0) (φ.field τ (t, 0)), φ.D (t, 0) u] = 0
      rw [φ.D_field τ hy, ← twoL_apply, map_smul, _root_.smul_apply, twoL_apply, H.dlam_reeb,
        smul_zero]) v
  rw [field_axis hγ, fderiv_axis hl fun s => ContinuousAlternatingMap.ext fun u => by
    have hu : u = ![u 0] := by funext i; fin_cases i; rfl
    rw [hu, lam_axis hγ, lam_axis hγ]] at h1
  have h2 : (0 : (ℝ × F) [⋀^Fin 1]→L[ℝ] ℝ) ![v] = 0 := rfl
  rw [h2, zero_add, lam_axis hγ] at h1
  exact (mul_eq_zero.1 h1).resolve_right hτ

/-- **Lemma 18.14 (1)**: `B̂(t)(h₁, Δ) = (0, B(t) Δ)`. -/
theorem Bhat_apply (hγ : SolvesReeb H φ.loop τ) (hτ : τ ≠ 0) (t h : ℝ) (Δ : F) :
    φ.Bhat τ t (h, Δ) = (0, φ.B τ (t : S¹) Δ) := by
  have e : (h, Δ) = h • ((1 : ℝ), (0 : F)) + (0, Δ) := by simp
  rw [e, map_add, map_smul, Bhat_one hγ, smul_zero, zero_add]
  exact Prod.ext (Bhat_fst hγ hτ t _) rfl

/-- **Lemma 18.14 (2)**: `J₀ B(t)` is symmetric. -/
theorem B_symm (hγ : SolvesReeb H φ.loop τ) : IsSymmLoop J₀ (φ.B τ) := by
  intro x u v
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hy := φ.axis_mem t
  have hw : DifferentiableAt ℝ (pullV φ.lift H.om) (t, 0) :=
    (contDiffAt_pullV H.smooth_om (φ.lift_smooth hy)).differentiableAt (by simp)
  have h1 := lie_two (X := φ.field τ) hw (φ.hasFDerivAt_field τ t).differentiableAt
    (by
      filter_upwards [φ.isOpen_dom.mem_nhds hy] with z hz u
      rw [pullV_two]
      change H.om (φ.lift z) ![φ.D z (φ.field τ z), φ.D z u] = 0
      rw [φ.D_field τ hz, ← twoL_apply, map_smul, _root_.smul_apply, twoL_apply, H.om_reeb,
        smul_zero])
    (by
      rw [extDeriv_pullV H.smooth_om (φ.lift_smooth hy)]
      have : dForm H.om = 0 := H.closed
      rw [this]; ext u; rfl) (0, u) (0, v)
  rw [field_axis hγ, fderiv_axis hw fun s => ContinuousAlternatingMap.ext fun u => by
    have hu : u = ![u 0, u 1] := by funext i; fin_cases i <;> rfl
    rw [hu, om_axis hγ, om_axis hγ]] at h1
  have h2 : (0 : (ℝ × F) [⋀^Fin 2]→L[ℝ] ℝ) ![(0, u), (0, v)] = 0 := rfl
  rw [h2, zero_add, om_axis hγ, om_axis hγ] at h1
  change ⟪J₀.J (φ.B τ (t : S¹) u), v⟫ + ⟪J₀.J u, φ.B τ (t : S¹) v⟫ = 0 at h1
  rw [J₀.skew u] at h1
  change ⟪J₀.J (φ.B τ (t : S¹) u), v⟫ = ⟪u, J₀.J (φ.B τ (t : S¹) v)⟫
  linarith

end SpecialCoord

/-! ### Rotation of the coordinates -/

section Rotate

variable {J : H.CompatibleJ} {J₀ : ComplexStr F} (φ : SpecialCoord J J₀) (c : ℝ)

/-- The homeomorphism `(t, z) ↦ (t - c, z)` of `S¹ × F`. -/
def rotCylHomeo (F : Type*) [TopologicalSpace F] (c : ℝ) : S¹ × F ≃ₜ S¹ × F :=
  (Homeomorph.addRight (-(c : S¹))).prodCongr (Homeomorph.refl F)

theorem rotCylHomeo_symm_covMap (y : ℝ × F) : (rotCylHomeo F c).symm (covMap y) = covMap (y + (c, 0)) := by
  rw [Homeomorph.symm_apply_eq]
  refine Prod.ext ?_ (add_zero _).symm
  change (y.1 : S¹) = ((y.1 + c : ℝ) : S¹) + -(c : S¹)
  rw [AddCircle.coe_add, add_neg_cancel_right]

/-- The map `(· - c) ∘ φ`. -/
def rotMap : OpenPartialHomeomorph Q (S¹ × F) := φ.φ.transHomeomorph (rotCylHomeo F c)

theorem mem_rotMap_target {y : ℝ × F} :
    covMap y ∈ (rotMap φ c).target ↔ covMap (y + (c, 0)) ∈ φ.φ.target := by
  rw [← rotCylHomeo_symm_covMap]; rfl

theorem liftMap_rotMap (y : ℝ × F) : liftMap (rotMap φ c) y = liftMap φ.φ (y + (c, 0)) :=
  congrArg φ.φ.symm (rotCylHomeo_symm_covMap c y)

theorem liftD_rotMap {y : ℝ × F} (hy : covMap (y + (c, 0)) ∈ φ.φ.target) :
    liftD E (rotMap φ c) y = liftD E φ.φ (y + (c, 0)) := by
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) (fun z : ℝ × F => z + (c, 0)) y
      (ContinuousLinearMap.id ℝ (ℝ × F)) :=
    ((hasFDerivAt_id y).add_const (c, (0 : F))).hasMFDerivAt
  have h3 := HasMFDerivAt.comp y
    ((φ.smooth (y + (c, 0)) hy).mdifferentiableAt (by simp)).hasMFDerivAt h2
  have h4 : liftMap (rotMap φ c) = liftMap φ.φ ∘ (fun z : ℝ × F => z + (c, 0)) :=
    funext (liftMap_rotMap φ c)
  rw [liftD, h4]
  exact h3.mfderiv

theorem rot_axis (t : ℝ) : (t, (0 : F)) + (c, 0) = (t + c, 0) := by simp

theorem rotMap_symm (t : ℝ) :
    (rotMap φ c).symm ((t : S¹), 0) = φ.φ.symm (((t + c : ℝ) : S¹), 0) := by
  have h := liftMap_rotMap φ c (t, 0)
  rwa [rot_axis] at h

/-- **Special coordinates can be rotated**: `(· - c) ∘ φ`. -/
def SpecialCoord.rotate : SpecialCoord J J₀ where
  φ := rotMap φ c
  axis t := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
    refine (mem_rotMap_target φ c (y := (t, 0))).2 ?_
    rw [rot_axis]; exact φ.axis _
  smooth y hy := by
    have h1 := ContMDiffAt.comp y (φ.smooth (y + (c, 0)) ((mem_rotMap_target φ c).1 hy))
      (contDiff_id.add contDiff_const).contMDiff.contMDiffAt
    exact h1.congr_of_eventuallyEq (Eventually.of_forall (liftMap_rotMap φ c))
  bij y hy := by
    rw [liftD_rotMap φ c ((mem_rotMap_target φ c).1 hy)]
    exact φ.bij _ ((mem_rotMap_target φ c).1 hy)
  xi t v := by
    rw [liftD_rotMap φ c (by rw [rot_axis]; exact φ.axis _), rotMap_symm, rot_axis]
    exact φ.xi _ v
  complex t v := by
    rw [liftD_rotMap φ c (by rw [rot_axis]; exact φ.axis _), rotMap_symm, rot_axis]
    exact φ.complex _ v
  isom t v w := by
    rw [liftD_rotMap φ c (by rw [rot_axis]; exact φ.axis _), rotMap_symm, rot_axis]
    exact φ.isom _ v w

theorem SpecialCoord.rotate_loop (t : S¹) : (φ.rotate c).loop t = φ.loop (t + (c : S¹)) := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  exact rotMap_symm φ c t

end Rotate

/-- The coordinates `φ` belong to the periodic orbit `P`: `γ^φ ∈ [γ]`. -/
def SpecialCoord.IsFor {J : H.CompatibleJ} {J₀ : ComplexStr F} (φ : SpecialCoord J J₀)
    (P : PeriodicOrbit E Q) : Prop := ∃ γ ∈ P.reps, φ.loop = γ.1

theorem SpecialCoord.IsFor.solves {J : H.CompatibleJ} {J₀ : ComplexStr F} {φ : SpecialCoord J J₀}
    {P : PeriodicOrbit E Q} (hφ : φ.IsFor P) (h : IsReebOrbit H P) :
    SolvesReeb H φ.loop P.minPeriod := by
  obtain ⟨γ, hγ, e⟩ := hφ
  rw [e]; exact h γ hγ

/-- **The statement of Lemma 18.13** for `([γ], T, k)`: every representative `γ` has special coordinates
`φ` with `φ ∘ γ = γ₀`. -/
def lemma_18_13 (J : H.CompatibleJ) (P : PeriodicOrbit E Q) (J₀ : ComplexStr F) : Prop :=
  ∀ γ ∈ P.reps, ∃ φ : SpecialCoord J J₀, φ.loop = γ.1

/-- If one representative has special coordinates, then every representative has. -/
theorem lemma_18_13_of {J : H.CompatibleJ} {P : PeriodicOrbit E Q} {J₀ : ComplexStr F}
    {φ : SpecialCoord J J₀} (hφ : φ.IsFor P) : lemma_18_13 J P J₀ := fun γ' hγ' => by
  obtain ⟨γ, hγ, e⟩ := hφ
  obtain ⟨c, hc⟩ := (P.mem_reps_iff hγ).1 hγ'
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
  exact ⟨φ.rotate c, funext fun t => by rw [φ.rotate_loop, e, hc]⟩

/-- The standard structure `J₀` of `ℝ^{2m}`. -/
def stdCS (m : ℕ) : ComplexStr (GWMemoir.StdE m) where
  J := GWMemoir.stdJ m
  sq v := congrArg (fun L : GWMemoir.StdE m →L[ℝ] GWMemoir.StdE m => L v) (GWMemoir.stdJ_sq m)
  skew u v := GWMemoir.stdJ_skew m u v

end SFT
