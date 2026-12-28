import SFT.MarkedInvariance.UnionCutMaps
import SFT.MarkedInvariance.UnionSheets
import SFT.MarkedInvariance.SphereSplit
import SFT.MarkedInvariance.BlockLocalProduct

/-!
# Coordinates on the solutions `b ⊔ c`: the value of the constant sphere, and the rest

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.3, 9.5 and 15.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14 and 18.

* `IsOneSol y`: the object `y` lies over a solution with one floor.
* `valueSet V`, `normalSet q₀ K`: the classes of the buildings for which the sphere has a value in `V`; those which belong to `K` after the value of the sphere is replaced by `q₀`.
* **`SphereCoords`**: near an object over a solution with one floor, a map into `ℝᵏ × G` whose first part is the value of the sphere in a chart of `Q` and whose second part does not depend on this value.
* `ShiftInvariant`: the sheets of a family are invariant under small changes of the value of the sphere, with their orientations.
* **`UnionCuts`**: the maps `x ↦ (x₁ ⊔ c, x₂ ⊔ c)` near an object over a union `x₁ ⊔ x₂ ⊔ c`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ}

variable (R 𝒰 Λ) in
/-- The object `y` lies over a solution with one floor. -/
def IsOneSol (y : R.S.A.Obj) : Prop := ∃ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ ∧ γ.data.top = 0 ∧ IsSolutionFor 𝒰 Λ γ

variable (δ) in
/-- The classes of buildings for which the marked sphere is mapped to one point of `V`. -/
def valueSet (V : Set Q) : Set (BldSpace δ) := {z | ∃ (γ : Building H 3 (δ.δ 0).δ) (q : Q), z = buildingClass δ γ ∧ γ.IsMarked ∧ γ.HasMarkValue q ∧ q ∈ V}

/-- The classes which belong to `K` after the value of the marked sphere is replaced by `q₀`. -/
def normalSet (q₀ : Q) (K : Set (BldSpace δ)) : Set (BldSpace δ) := {z | setSphereClass z q₀ ∈ K}

/-- The chart of `Q` at `q₁`, with values in `ℝᵏ`. -/
def valueChart (e : E ≃L[ℝ] Par k) (q₁ : Q) (q : Q) : Par k := e (extChartAt 𝓘(ℝ, E) q₁ q)

variable (R 𝒰 Λ) in
/-- **Coordinates (value of the sphere, rest) near the object `x₀`.** The map is a differentiable map `h` in a chart `ψ`. -/
structure SphereCoords (e : E ≃L[ℝ] Par k) (q₁ q₀ : Q) (x₀ : R.S.A.X.PObj.Level 1) where
  /-- the space for the second part -/
  G : Type
  [normed : NormedAddCommGroup G]
  [space : NormedSpace ℝ G]
  /-- the chart -/
  ψ : MChart R.S.A.Obj
  isChart : R.S.A.X.PObj.IsChart ψ
  /-- the domain of the map in the chart -/
  O : Set (ψ.model.E 0)
  isOpen_O : IsOpen O
  mem_source : R.S.A.X.PObj.levelVal 1 x₀ ∈ ψ.source
  mem_O : ψ (R.S.A.X.PObj.levelVal 1 x₀) ∈ O
  /-- the map in the chart -/
  h : ψ.model.E 0 → Par k × G
  contDiffOn : ContDiffOn ℝ 1 h O
  /-- the first part is the value of the sphere -/
  value : ∀ y ∈ ψ.source, ψ y ∈ O → ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → γ.data.top = 0 → IsSolutionFor 𝒰 Λ γ → ∀ q, γ.HasMarkValue q → q ∈ (chartAt E q₁).source ∧ (h (ψ y)).1 = valueChart e q₁ q
  /-- the map is injective on the solutions -/
  inj : ∀ y ∈ ψ.source, ψ y ∈ O → ∀ y' ∈ ψ.source, ψ y' ∈ O → IsOneSol R 𝒰 Λ y → IsOneSol R 𝒰 Λ y' → h (ψ y) = h (ψ y') → y = y'
  /-- the derivative is injective on the kernels -/
  ker : ∀ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y ∈ ψ.source → ψ (R.S.A.X.PObj.levelVal 1 y) ∈ O → IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 y) →
    ∀ L ∈ (linearization R.F (pullΛ R Λ) y).support, ∀ α : R.S.A.X.PObj.tangentFiber y, L α = 0 → fderiv ℝ h (ψ (R.S.A.X.PObj.levelVal 1 y)) (chartVec isChart α.1) = 0 → α = 0
  /-- the value of the sphere may be changed a little, and the new solution is near `x₀` -/
  shift : ∀ W' ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x₀), ∃ W ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x₀), ∃ W₁ ∈ 𝓝 (h (ψ (R.S.A.X.PObj.levelVal 1 x₀))).1, ∀ y ∈ W, IsOneSol R 𝒰 Λ y → ∀ t ∈ W₁,
    ∃ y' ∈ W', y' ∈ ψ.source ∧ ψ y' ∈ O ∧ IsOneSol R 𝒰 Λ y' ∧ h (ψ y') = (t, (h (ψ y)).2)
  /-- the Borel set in which the second part lies, and the class of the building with the value `q₀` as a function of the second part -/
  D : Set G
  measurable_D : @MeasurableSet G (borel G) D
  cls : G → BldSpace δ
  continuousOn_cls : ContinuousOn cls D
  cls_eq : ∀ y ∈ ψ.source, ψ y ∈ O → IsOneSol R 𝒰 Λ y → (h (ψ y)).2 ∈ D ∧ cls (h (ψ y)).2 = setSphereClass (R.g y) q₀
  /-- the map which replaces the value of the sphere by `qN`; it and its derivative depend on the second part only -/
  qN : Q
  N : R.S.A.Obj → R.S.A.Obj
  smooth_N : R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj N (ψ.source ∩ ψ ⁻¹' O)
  g_N : ∀ y ∈ ψ.source, ψ y ∈ O → IsOneSol R 𝒰 Λ y → R.g (N y) = setSphereClass (R.g y) qN
  n : G → R.S.A.X.PObj.Level 1
  Tn : ∀ g, G →ₗ[ℝ] R.S.A.X.PObj.tangentFiber (n g)
  N_eq : ∀ y ∈ ψ.source, ψ y ∈ O → IsOneSol R 𝒰 Λ y → N y = R.S.A.X.PObj.levelVal 1 (n (h (ψ y)).2)
  TN_eq : ∀ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y ∈ ψ.source → ψ (R.S.A.X.PObj.levelVal 1 y) ∈ O → IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 y) →
    ∀ α : R.S.A.X.PObj.tangentFiber y, tangentMapOn smooth_N α.1 = (Tn (h (ψ (R.S.A.X.PObj.levelVal 1 y))).2 (fderiv ℝ h (ψ (R.S.A.X.PObj.levelVal 1 y)) (chartVec isChart α.1)).2).1

namespace SphereCoords

variable {e : E ≃L[ℝ] Par k} {q₁ q₀ : Q} {x₀ : R.S.A.X.PObj.Level 1}

instance (K : SphereCoords R 𝒰 Λ e q₁ q₀ x₀) : NormedAddCommGroup K.G := K.normed
instance (K : SphereCoords R 𝒰 Λ e q₁ q₀ x₀) : NormedSpace ℝ K.G := K.space

variable (K : SphereCoords R 𝒰 Λ e q₁ q₀ x₀)

/-- The domain of the coordinates. -/
def V : Set R.S.A.Obj := K.ψ.source ∩ K.ψ ⁻¹' K.O

/-- The coordinates of an object. -/
def F (y : R.S.A.Obj) : Par k × K.G := K.h (K.ψ y)

/-- The derivative of the coordinates, on tangent vectors. -/
def T (α : R.S.A.X.PObj.TangentSpace) : Par k × K.G := fderiv ℝ K.h (K.ψ (R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.tangentProj α))) (chartVec K.isChart α)

/-- **The sheets of a family are invariant under small changes of the value of the sphere**, with their oriented tangent spaces, near `x₀`. -/
def ShiftInvariant {ι : Type*} {m : ℕ} {N : ι → Set R.S.A.Obj} {c : ∀ i, R.S.A.X.PObj.GraphChart m (N i)} (hc : ∀ i, IsSheetMap (c i) K.F K.T) (o : ∀ i, R.S.A.X.PObj.SubmanifoldOrientation (N i) m) : Prop :=
  ∃ W₁ ∈ 𝓝 (K.F (R.S.A.X.PObj.levelVal 1 x₀)).1, ∃ W₂ ∈ 𝓝 (K.F (R.S.A.X.PObj.levelVal 1 x₀)).2, ∀ i, ∀ t ∈ W₁, ∀ t' ∈ W₁, ∀ v ∈ W₂,
    ((t, v) ∈ ((hc i).imageSheet (o i).tangent).carrier ↔ (t', v) ∈ ((hc i).imageSheet (o i).tangent).carrier) ∧
      ((hc i).imageSheet (o i).tangent).posFrames (t, v) = ((hc i).imageSheet (o i).tangent).posFrames (t', v)

end SphereCoords

/-! ## The statements -/

section Statements

variable (R 𝒰 Λ) in
/-- **Existence of the coordinates.** -/
def HasSphereCoords (e : E ≃L[ℝ] Par k) : Prop :=
  ∀ (α : Building H 3 (δ.δ 0).δ), IsSolutionFor 𝒰 Λ α → α.data.top = 0 → ∀ (q q₁ q₀ : Q), α.HasMarkValue q → q ∈ (chartAt E q₁).source →
    ∀ x₀ : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 x₀ ∈ R.S.A.X.PObj.smoothSet → R.g (R.S.A.X.PObj.levelVal 1 x₀) = buildingClass δ α → Nonempty (SphereCoords R 𝒰 Λ e q₁ q₀ x₀)

variable (R 𝒰 Λ) in
/-- **The invariance of the sheets under changes of the value of the sphere.** -/
def HasShiftInvariance (e : E ≃L[ℝ] Par k) : Prop :=
  ∀ (q₁ q₀ : Q) (x₀ : R.S.A.X.PObj.Level 1) (K : SphereCoords R 𝒰 Λ e q₁ q₀ x₀) (a : BClass H) (p : ℕ), IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 x₀) →
    ∀ (C : R.S.A.X.OrientedTameStructure p ((indexClassPart R 𝒰 a p).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x₀)) (V' : Set R.S.A.Obj) (hV' : IsOpen V'), R.S.A.X.PObj.levelVal 1 x₀ ∈ V' → V' ⊆ C.U ∩ K.V →
      ∀ (c : ∀ i, R.S.A.X.PObj.GraphChart p (C.M i ∩ V')) (hc : ∀ i, IsSheetMap (c i) K.F K.T), K.ShiftInvariant hc fun i => (C.orient i).restrict hV'

variable {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1)) (η : ManifoldForm 𝓘(ℝ, E) Q k)

variable (R 𝒰 Λ) in
/-- **The forms in the coordinates.** For each value `q₁` there is one form `ϑ` on `ℝᵏ`, and for each system of coordinates there are forms `A w` in the second part, such that `τ ∧ Ω_w = ϑ ∧ A w` on the kernels; and near a union `τ ∧ Ω_w = ∑_S ± ϑ ∧ B(w|Sᶜ) ∧ A(w|S)`, with `A` for the part `cutAt 0`, `B` for the part `cutAt 1`. For the empty word `A` is `1` at the solutions which have no marked points outside the sphere. -/
def HasFormSplit (e : E ≃L[ℝ] Par k) : Prop :=
  ∀ (q₁ q₀ : Q), ∃ (ϑ : Par k → (Par k) [⋀^Fin k]→ₗ[ℝ] ℝ) (A : ∀ (x₀ : R.S.A.X.PObj.Level 1) (K : SphereCoords R 𝒰 Λ e q₁ q₀ x₀) (w : List τ), K.G → K.G [⋀^Fin (wordDeg d w)]→ₗ[ℝ] ℝ),
    (∀ (x₀ : R.S.A.X.PObj.Level 1) (K : SphereCoords R 𝒰 Λ e q₁ q₀ x₀) (w : List τ), ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x₀), ∀ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y = a → IsOneSol R 𝒰 Λ a → ∀ L ∈ (linearization R.F (pullΛ R Λ) y).support,
      ∀ v : Fin (k + wordDeg d w) → R.S.A.X.PObj.tangentFiber y, (∀ i, L (v i) = 0) → sphereBlockForm R hρ Θ β η w y v = extProd rfl (fun t => ϑ t) (A x₀ K w) (K.F a) fun i => K.T (v i).1) ∧
    (∀ (x₀ : R.S.A.X.PObj.Level 1) (K : SphereCoords R 𝒰 Λ e q₁ q₀ x₀), ∀ a ∈ K.V, IsOneSol R 𝒰 Λ a → ∀ γ : Building H 3 (δ.δ 0).δ, R.g a = buildingClass δ γ → γ.data.mark.ncard = 3 → ∀ v : Fin (wordDeg d []) → K.G, A x₀ K [] (K.F a).2 v = 1) ∧
    ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (W₁ W₂ : Set α.dom.S) (hW : α.IsSplit h W₁ W₂) (_ : IsSolutionFor 𝒰 Λ α) (x : R.S.A.X.PObj.Level 1) (f : UnionCuts R hW x) (K₀ : SphereCoords R 𝒰 Λ e q₁ q₀ (f.xb 0)) (K₁ : SphereCoords R 𝒰 Λ e q₁ q₀ (f.xb 1)) (w : List τ),
      ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∀ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y = a → IsOneSol R 𝒰 Λ a → ∀ L ∈ (linearization R.F (pullΛ R Λ) y).support, ∀ v : Fin (k + wordDeg d w) → R.S.A.X.PObj.tangentFiber y, (∀ i, L (v i) = 0) →
        sphereBlockForm R hρ Θ β η w y v = ∑ S : Finset (Fin w.length), (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) *
          (if hS : k + wordDeg d (Weyl.restrictWord w Sᶜ) + wordDeg d (Weyl.restrictWord w S) = k + wordDeg d w then
            extProd hS (extProd rfl ϑ (A _ K₁ (Weyl.restrictWord w Sᶜ))) (A _ K₀ (Weyl.restrictWord w S)) (((K₁.F (f.cutAt 1 a)).1, (K₁.F (f.cutAt 1 a)).2), (K₀.F (f.cutAt 0 a)).2)
              fun i => (K₁.T (tangentMapOn (f.smooth 1) (v i).1), (K₀.T (tangentMapOn (f.smooth 0) (v i).1)).2) else 0)

end Statements

end SFT
