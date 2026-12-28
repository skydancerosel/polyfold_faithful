import SFT.Compactness.NeckForm
import SFT.Compactness.AreaMeasure
import SFT.Compactness.LevelOrder

/-!
# The floors of a limit: the statement

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.4.  The components of the limit are ordered by levels, and trivial cylinders are inserted at the nodal points, and at the free punctures, where a level is jumped over.

* `MarkedDiscs`: discs at the marked points on which the structures do not vary.
* `MarkedFormsStd`: the forms at the marked points in the coordinates of these discs.
* `IsLimitCyl`: a component of the limit which is a trivial cylinder.
* `UnstableHasEnd`: every unstable component on which `u₀` is constant has an end over an orbit.
* **`IsFloored`**: the properties of the floors after the insertion.
* **`FloorsExist`**: the statement that floors exist after passing to a subsequence and to another presentation of the same surfaces. It is a definition; it follows from `floorsExist_of` (`FloorInduction.lean`) with `levelsExist`, `translatesExist` and `insertsExist`, for closed `Q`, a proper embedding `Φ`, and positive rates which are the same at the two sides of an orbit.
* `TranslatesExist`: a statement which is used for it: the shifts of the trivial cylinders can be changed. It is proved in `CylinderTranslate.lean` (`translatesExist`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

namespace SFT.Compactness

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {k : ℕ} {H : StableHamiltonian E Q k} {N M : ℕ}

/-- **Discs at the marked points** on which the structures `k_n` do not vary.  `GluedSeq.exists_prepared` gives a presentation with such discs. -/
structure MarkedDiscs {Y : ℕ → NodalSurface M} (D : GluedSeq Y) (χ : Fin M → OpenPartialHomeomorph D.X.S ℂ) : Prop where
  disc : ∀ i, AttachDisk D.𝒟 (D.X.marked i) (χ i)
  disjoint : ∀ i i', i ≠ i' → Disjoint ((χ i).symm '' closedBall 0 1) ((χ i').symm '' closedBall 0 1)
  struct : ∀ i n, ∀ q ∈ (χ i).symm '' closedBall 0 1, (D.k n).J q = D.X.j.J q

/-- **The forms at the marked points in the coordinates `χ i`**: these are `MarkedForms` with `ζ_n = χ⁻¹`, for presentations with the property `MarkedDiscs`. -/
structure MarkedFormsStd {Y : ℕ → NodalSurface M} (D : GluedSeq Y) (B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))) (Φ : Q → RN N) (σ : ℕ → D.X.S → ℝ) (a₀ : D.X.S → ℝ) (u₀ : D.X.S → Q) (rate : EndKind H → ℝ) (χ : Fin M → OpenPartialHomeomorph D.X.S ℂ)
    (κ : Fin M → EndKind H) (c₀ m₀ : Fin M → ℝ) (q₀ : Fin M → Q) : Prop where
  form : ∀ i, ∃ (S C : ℝ) (c m : ℕ → ℝ) (q : ℕ → Q), SpecialForm D Φ (fun n => (B n).a) (fun n => (B n).u) σ a₀ u₀ (D.X.marked i) (χ i) (fun _ => (χ i).symm) (κ i) S C (rate (κ i)) c m q (c₀ i) (m₀ i) (q₀ i)
  smooth : ∀ i, κ i = none → ∀ᶠ n in atTop, (Y n).marked i ∉ (B n).punct
  punct : ∀ i P b, κ i = some (P, b) → ∀ᶠ n in atTop, (B n).orbit ((Y n).marked i) = some P ∧ (if b then (Y n).marked i ∈ (B n).pos else (Y n).marked i ∈ (B n).neg)

variable (H) in
/-- **The component of `x` is a trivial cylinder** for the maps `a₀`, `u₀`: a sphere whose nodal and marked points are two points `z`, `z'`, and `(a₀, u₀) (s, t) = (T s + c, γ (k t))` in coordinates `e^{-2π(s+it)}`, for a representative `γ` of an orbit. -/
def IsLimitCyl (X : NodalSurface M) (a₀ : X.S → ℝ) (u₀ : X.S → Q) (x : X.S) : Prop :=
  SimplyConnectedSpace (connectedComponent x) ∧ ∃ z z', (nodalPts X ∪ range X.marked) ∩ connectedComponent x = {z, z'} ∧ ∃ φ φ', (NodedSurface.ofNodal X).IsCylCoord z z' φ φ' ∧
    ∃ P : orbits H, ∃ γ ∈ P.1.reps, ∃ c : ℝ, ∀ r : ℝ × ℝ, a₀ ((NodedSurface.ofNodal X).polar φ r) = P.1.T * r.1 + c ∧ u₀ ((NodedSurface.ofNodal X).polar φ r) = γ.1 ((P.1.k * r.2 : ℝ) : AddCircle (1 : ℝ))

/-- **Every unstable component on which `u₀` is constant has an end over an orbit.** -/
def UnstableHasEnd (X : NodalSurface M) (u₀ : X.S → Q) (κ : nodalPts X → EndKind H) (κm : Fin M → EndKind H) : Prop :=
  ∀ x, X.IsUnstableComponent x → (∃ q, ∀ p ∈ connectedComponent x, p ∉ X.special → u₀ p = q) → (∃ y : nodalPts X, y.1 ∈ connectedComponent x ∧ κ y ≠ none) ∨ ∃ i, X.marked i ∈ connectedComponent x ∧ κm i ≠ none

/-- **The floors `lev` of the limit**, for the kinds `κ` at the nodal points and `κm` at the marked points.  `g` is the map from the floors `0, …, top` to the floors of the buildings `B_n`. -/
structure IsFloored {Y : ℕ → NodalSurface M} (D : GluedSeq Y) (B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))) (σ : ℕ → D.X.S → ℝ) (a₀ : D.X.S → ℝ) (u₀ : D.X.S → Q) (κ : nodalPts D.X → EndKind H) (κm : Fin M → EndKind H) (top : ℕ) (lev : D.X.S → ℕ) (g : ℕ → ℕ) : Prop where
  const : IsLocallyConstant lev
  le : ∀ x, lev x ≤ top
  /-- an inner node lies on one floor -/
  node : ∀ y, κ y = none → lev (partner y).1 = lev y.1
  /-- at a positive puncture the other side is on the next floor -/
  iface : ∀ y P, κ y = some (P, true) → lev (partner y).1 = lev y.1 + 1
  /-- the free punctures are on the highest and on the lowest floor -/
  pos : ∀ i P, κm i = some (P, true) → lev (D.X.marked i) = top
  neg : ∀ i P, κm i = some (P, false) → lev (D.X.marked i) = 0
  /-- each floor has a component which is not a trivial cylinder -/
  stable : ∀ i ≤ top, ∃ x, lev x = i ∧ ¬ IsLimitCyl H D.X a₀ u₀ x
  /-- the floors of `B_n` -/
  mono : Monotone g
  zero : g 0 = 0
  top_eq : ∀ᶠ n in atTop, (B n).top = g top
  succ : ∀ i, g (i + 1) ≤ g i + 1
  floor : ∀ x ∉ nodalPts D.X, ∀ᶠ n in atTop, (B n).floor (D.toY n x) = g (lev x)
  /-- the shifts on one floor differ by convergent sequences -/
  conv : ∀ x y, lev x = lev y → ∃ c, Tendsto (fun n => σ n y - σ n x) atTop (𝓝 c)
  /-- on different floors over one floor of `B_n` the differences tend to `∞` -/
  diverge : ∀ x y, lev x < lev y → g (lev x) = g (lev y) → Tendsto (fun n => σ n y - σ n x) atTop atTop

/-- **The floors exist after passing to a subsequence and to another presentation.**  Given are limit data with the forms at the nodal points and the marked points, for holomorphic buildings `B_n` whose floors have components which are not trivial cylinders; each component of the limit which is a trivial cylinder is one of all `B_n`, and no neck ends at it.
Then the same surfaces `Y_n`, for a subsequence, have a presentation with limit data and forms which has floors. -/
def FloorsExist (J : H.CompatibleJ) (Φ : Q → RN N) (rate : EndKind H → ℝ) : Prop :=
  ∀ {M : ℕ} {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S] [∀ n, BorelSpace (Y n).S] (B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))) (ν : ∀ n, Measure (Y n).S), (∀ n, (B n).IsCurveBuilding J) → (∀ n y, ν n {y} = 0) →
    (∀ n x, (B n).IsVertCyl x → ν n (connectedComponent x) = 0) → (∀ n, ∀ i ≤ (B n).top, ∃ x, (B n).floor x = i ∧ ¬ (B n).IsVertCyl x) →
    ∀ (D : GluedSeq Y) (σ : ℕ → D.X.S → ℝ) (a₀ : D.X.S → ℝ) (u₀ : D.X.S → Q) (κ : nodalPts D.X → EndKind H) (c₀ m₀ ϑ₀ : nodalPts D.X → ℝ) (q₀ : nodalPts D.X → Q) (χ : Fin M → OpenPartialHomeomorph D.X.S ℂ) (κm : Fin M → EndKind H) (cm mm : Fin M → ℝ) (qm : Fin M → Q),
      LimitData (E := E) D (fun n => (B n).a) (fun n => (B n).u) ν σ a₀ u₀ → NodeForms D B Φ σ a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀ → MarkedFormsStd D B Φ σ a₀ u₀ rate χ κm cm mm qm → MarkedDiscs D χ →
      (∀ x ∉ nodalPts D.X, IsLimitCyl H D.X a₀ u₀ x → (∀ n, (B n).IsVertCyl (D.toY n x)) ∧ ∀ y : nodalPts D.X, y.1 ∈ connectedComponent x → ∀ n, (D.c n).at' y = 0) → UnstableHasEnd D.X u₀ κ κm →
      ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (D' : GluedSeq fun n => Y (φ n)) (σ' : ℕ → D'.X.S → ℝ) (a₁ : D'.X.S → ℝ) (u₁ : D'.X.S → Q) (κ' : nodalPts D'.X → EndKind H) (c₁ m₁ ϑ₁ : nodalPts D'.X → ℝ) (q₁ : nodalPts D'.X → Q) (χ' : Fin M → OpenPartialHomeomorph D'.X.S ℂ) (cm' mm' : Fin M → ℝ) (qm' : Fin M → Q),
        LimitData (E := E) D' (fun n => (B (φ n)).a) (fun n => (B (φ n)).u) (fun n => ν (φ n)) σ' a₁ u₁ ∧ NodeForms D' (fun n => B (φ n)) Φ σ' a₁ u₁ rate κ' c₁ m₁ ϑ₁ q₁ ∧ MarkedFormsStd D' (fun n => B (φ n)) Φ σ' a₁ u₁ rate χ' κm cm' mm' qm' ∧ MarkedDiscs D' χ' ∧ UnstableHasEnd D'.X u₁ κ' κm ∧
        ∃ (top : ℕ) (lev : D'.X.S → ℕ) (g : ℕ → ℕ), IsFloored D' (fun n => B (φ n)) σ' a₁ u₁ κ' κm top lev g

/-- The presentation of the surfaces `Y_n`, followed by automorphisms of `Y_n`. -/
def _root_.GWMemoir.General.GluedSeq.transAut {Y : ℕ → NodalSurface M} (D : GluedSeq Y) (A : ∀ n, (Y n).Iso (Y n)) : GluedSeq Y := { D with iso := fun n => (D.iso n).trans (A n) }

/-- **The shifts of the trivial cylinders can be changed.**  The setting is the one of `FloorsExist`.  Let `s_n` be constant on the components of the limit, and `0` on the components which are not trivial cylinders.  Then there are automorphisms `A_n` of `Y_n`, translations of the trivial cylinders of `B_n`, such that the presentation followed by `A_n` has the shifts `σ_n + s_n`,
with the same limits and the same constants in the forms, and `A_n` preserves the floors and the trivial cylinders of `B_n`. -/
def TranslatesExist (J : H.CompatibleJ) (Φ : Q → RN N) (rate : EndKind H → ℝ) : Prop :=
  ∀ {M : ℕ} {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S] [∀ n, BorelSpace (Y n).S] (B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))) (ν : ∀ n, Measure (Y n).S), (∀ n, (B n).IsCurveBuilding J) → (∀ n y, ν n {y} = 0) →
    (∀ n x, (B n).IsVertCyl x → ν n (connectedComponent x) = 0) →
    ∀ (D : GluedSeq Y) (σ : ℕ → D.X.S → ℝ) (a₀ : D.X.S → ℝ) (u₀ : D.X.S → Q) (κ : nodalPts D.X → EndKind H) (c₀ m₀ ϑ₀ : nodalPts D.X → ℝ) (q₀ : nodalPts D.X → Q) (χ : Fin M → OpenPartialHomeomorph D.X.S ℂ) (κm : Fin M → EndKind H) (cm mm : Fin M → ℝ) (qm : Fin M → Q),
      LimitData (E := E) D (fun n => (B n).a) (fun n => (B n).u) ν σ a₀ u₀ → NodeForms D B Φ σ a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀ → MarkedFormsStd D B Φ σ a₀ u₀ rate χ κm cm mm qm → MarkedDiscs D χ →
      (∀ x ∉ nodalPts D.X, IsLimitCyl H D.X a₀ u₀ x → (∀ n, (B n).IsVertCyl (D.toY n x)) ∧ ∀ y : nodalPts D.X, y.1 ∈ connectedComponent x → ∀ n, (D.c n).at' y = 0) →
      ∀ s : ℕ → D.X.S → ℝ, (∀ n, IsLocallyConstant (s n)) → (∀ n x, ¬ IsLimitCyl H D.X a₀ u₀ x → s n x = 0) →
      ∃ A : ∀ n, (Y n).Iso (Y n), (∀ n x, (B n).floor ((A n).φ x) = (B n).floor x) ∧ (∀ n x, (B n).IsVertCyl ((A n).φ x) ↔ (B n).IsVertCyl x) ∧
        LimitData (E := E) (D.transAut A) (fun n => (B n).a) (fun n => (B n).u) ν (fun n x => σ n x + s n x) a₀ u₀ ∧
        NodeForms (D.transAut A) B Φ (fun n x => σ n x + s n x) a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀ ∧ MarkedFormsStd (D.transAut A) B Φ (fun n x => σ n x + s n x) a₀ u₀ rate χ κm cm mm qm

end SFT.Compactness
