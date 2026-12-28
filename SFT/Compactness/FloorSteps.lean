import SFT.Compactness.FloorForms

/-!
# The floors of a limit: the steps of the proof

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.4.  Three statements from which `FloorsExist` follows.  They are definitions; the proofs are `levelsExist` (`LevelsProof.lean`), `translatesExist` (`CylinderTranslate.lean`) and `insertsExist` (`InsertExists.lean`).

* `IsPreFloored`: the properties of the floors before the insertion of trivial cylinders: at a node over an orbit the other side is on a higher floor, not always on the next one, and the free punctures may be on any floor.
* **`LevelsExist`**: the floors come from the shifts of the components which are not trivial cylinders, and the trivial cylinders are moved to them.
* **`InsertsExist`**: a sphere can be inserted at a nodal point or at a free puncture over an orbit, with prescribed shifts between those of the two sides.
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

/-- **The floors `lev` before the insertion of trivial cylinders.**  The fields are those of `IsFloored`, but at a positive puncture the other side is on some higher floor, and there is no condition at the free punctures; and the two sides of a neck lie over one floor of `B_n`. -/
structure IsPreFloored {Y : ℕ → NodalSurface M} (D : GluedSeq Y) (B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))) (σ : ℕ → D.X.S → ℝ) (a₀ : D.X.S → ℝ) (u₀ : D.X.S → Q) (κ : nodalPts D.X → EndKind H) (top : ℕ) (lev : D.X.S → ℕ) (g : ℕ → ℕ) : Prop where
  const : IsLocallyConstant lev
  le : ∀ x, lev x ≤ top
  node : ∀ y, κ y = none → lev (partner y).1 = lev y.1
  iface : ∀ y P, κ y = some (P, true) → lev y.1 < lev (partner y).1
  /-- the two sides of a neck lie over one floor of `B_n` -/
  glued : ∀ y, (∀ n, (D.c n).at' y ≠ 0) → g (lev (partner y).1) = g (lev y.1)
  stable : ∀ i ≤ top, ∃ x, lev x = i ∧ ¬ IsLimitCyl H D.X a₀ u₀ x
  mono : Monotone g
  zero : g 0 = 0
  top_eq : ∀ᶠ n in atTop, (B n).top = g top
  succ : ∀ i, g (i + 1) ≤ g i + 1
  floor : ∀ x ∉ nodalPts D.X, ∀ᶠ n in atTop, (B n).floor (D.toY n x) = g (lev x)
  conv : ∀ x y, lev x = lev y → ∃ c, Tendsto (fun n => σ n y - σ n x) atTop (𝓝 c)
  diverge : ∀ x y, lev x < lev y → g (lev x) = g (lev y) → Tendsto (fun n => σ n y - σ n x) atTop atTop

/-- **The levels exist.**  In the setting of `FloorsExist` there are, for a subsequence, floors as in `IsPreFloored` for the shifts `σ_n + s_n`, where `s_n` is `0` on the components which are not trivial cylinders. -/
def LevelsExist (J : H.CompatibleJ) (Φ : Q → RN N) (rate : EndKind H → ℝ) : Prop :=
  ∀ {M : ℕ} {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S] [∀ n, BorelSpace (Y n).S] (B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))) (ν : ∀ n, Measure (Y n).S), (∀ n, (B n).IsCurveBuilding J) → (∀ n y, ν n {y} = 0) →
    (∀ n x, (B n).IsVertCyl x → ν n (connectedComponent x) = 0) → (∀ n, ∀ i ≤ (B n).top, ∃ x, (B n).floor x = i ∧ ¬ (B n).IsVertCyl x) →
    ∀ (D : GluedSeq Y) (σ : ℕ → D.X.S → ℝ) (a₀ : D.X.S → ℝ) (u₀ : D.X.S → Q) (κ : nodalPts D.X → EndKind H) (c₀ m₀ ϑ₀ : nodalPts D.X → ℝ) (q₀ : nodalPts D.X → Q) (χ : Fin M → OpenPartialHomeomorph D.X.S ℂ) (κm : Fin M → EndKind H) (cm mm : Fin M → ℝ) (qm : Fin M → Q),
      LimitData (E := E) D (fun n => (B n).a) (fun n => (B n).u) ν σ a₀ u₀ → NodeForms D B Φ σ a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀ → MarkedFormsStd D B Φ σ a₀ u₀ rate χ κm cm mm qm → MarkedDiscs D χ →
      (∀ x ∉ nodalPts D.X, IsLimitCyl H D.X a₀ u₀ x → (∀ n, (B n).IsVertCyl (D.toY n x)) ∧ ∀ y : nodalPts D.X, y.1 ∈ connectedComponent x → ∀ n, (D.c n).at' y = 0) → UnstableHasEnd D.X u₀ κ κm →
      ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (top : ℕ) (lev : D.X.S → ℕ) (g : ℕ → ℕ) (s : ℕ → D.X.S → ℝ), (∀ n, IsLocallyConstant (s n)) ∧ (∀ n x, ¬ IsLimitCyl H D.X a₀ u₀ x → s n x = 0) ∧
        IsPreFloored (D.comp hφ) (fun n => B (φ n)) (fun n x => σ (φ n) x + s n x) a₀ u₀ κ top lev g

/-- **The sign of a kind over an orbit** as a number: `1` at a positive and `-1` at a negative puncture. -/
def bsgn (b : Bool) : ℝ := if b then 1 else -1

/-- **A sphere can be inserted.**  Given are limit data with forms at the nodal points and at the marked points, a point `x` of kind `(P, b)`, nodal or marked, and shifts `τ_n` which lie between those of the component of `x` and, if `x` belongs to a neck, those of the other side, with distances tending to `∞`.
Then the surfaces `Y_n`, for a subsequence, have a presentation as glued surfaces of the surface with a sphere attached at `x`, with limit data and forms, the shift `τ_n` on the sphere, and the same kinds; the new pair is glued, and the sphere lies on the floor of `B_n` of the component of `x`. -/
def InsertsExist (J : H.CompatibleJ) (Φ : Q → RN N) (rate : EndKind H → ℝ) : Prop :=
  ∀ {M : ℕ} {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S] [∀ n, BorelSpace (Y n).S] (B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))) (ν : ∀ n, Measure (Y n).S), (∀ n, (B n).IsCurveBuilding J) → (∀ n y, ν n {y} = 0) →
    ∀ (D : GluedSeq Y) (σ : ℕ → D.X.S → ℝ) (a₀ : D.X.S → ℝ) (u₀ : D.X.S → Q) (κ : nodalPts D.X → EndKind H) (c₀ m₀ ϑ₀ : nodalPts D.X → ℝ) (q₀ : nodalPts D.X → Q) (χ : Fin M → OpenPartialHomeomorph D.X.S ℂ) (κm : Fin M → EndKind H) (cm mm : Fin M → ℝ) (qm : Fin M → Q),
      LimitData (E := E) D (fun n => (B n).a) (fun n => (B n).u) ν σ a₀ u₀ → NodeForms D B Φ σ a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀ → MarkedFormsStd D B Φ σ a₀ u₀ rate χ κm cm mm qm → MarkedDiscs D χ →
      ∀ (x : D.X.S) (P : orbits H) (b : Bool) (τ : ℕ → ℝ), ((∃ y : nodalPts D.X, y.1 = x ∧ κ y = some (P, b)) ∨ ∃ i, D.X.marked i = x ∧ κm i = some (P, b)) →
      Tendsto (fun n => bsgn b * (τ n - σ n x)) atTop atTop → (∀ y : nodalPts D.X, y.1 = x → (∀ n, (D.c n).at' y ≠ 0) → Tendsto (fun n => bsgn b * (σ n (partner y).1 - τ n)) atTop atTop) →
      ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (G : GluedPresentation (attach D.X x) fun n => Y (φ n)) (b₁ : S2 → ℝ) (w₁ : S2 → Q) (κ' : nodalPts (attach D.X x) → EndKind H) (c₁ m₁ ϑ₁ : nodalPts (attach D.X x) → ℝ) (q₁ : nodalPts (attach D.X x) → Q)
        (χ' : Fin M → OpenPartialHomeomorph (attach D.X x).S ℂ) (cm' mm' : Fin M → ℝ) (qm' : Fin M → Q),
        LimitData (E := E) G.toGluedSeq (fun n => (B (φ n)).a) (fun n => (B (φ n)).u) (fun n => ν (φ n)) (fun n => (Sum.elim (σ (φ n)) fun _ => τ (φ n) : D.X.S ⊕ S2 → ℝ)) (Sum.elim a₀ b₁ : D.X.S ⊕ S2 → ℝ) (Sum.elim u₀ w₁ : D.X.S ⊕ S2 → Q) ∧
        NodeForms G.toGluedSeq (fun n => B (φ n)) Φ (fun n => (Sum.elim (σ (φ n)) fun _ => τ (φ n) : D.X.S ⊕ S2 → ℝ)) (Sum.elim a₀ b₁ : D.X.S ⊕ S2 → ℝ) (Sum.elim u₀ w₁ : D.X.S ⊕ S2 → Q) rate κ' c₁ m₁ ϑ₁ q₁ ∧
        MarkedFormsStd G.toGluedSeq (fun n => B (φ n)) Φ (fun n => (Sum.elim (σ (φ n)) fun _ => τ (φ n) : D.X.S ⊕ S2 → ℝ)) (Sum.elim a₀ b₁ : D.X.S ⊕ S2 → ℝ) (Sum.elim u₀ w₁ : D.X.S ⊕ S2 → Q) rate χ' κm cm' mm' qm' ∧ MarkedDiscs G.toGluedSeq χ' ∧
        κ' (nodeBase D.X x) = some (P, b) ∧ (∀ y, κ' (nodeOld x y) = κ y) ∧ (∀ n, (G.c n).at' (nodeBase D.X x) ≠ 0) ∧ (∀ y, (∀ n, (D.c n).at' y ≠ 0) → ∀ n, (G.c n).at' (nodeOld x y) ≠ 0) ∧ (∀ y, (∀ n, (D.c n).at' y = 0) → ∀ n, (G.c n).at' (nodeOld x y) = 0) ∧
        (∀ q ∉ nodalPts D.X, q ≠ x → ∀ᶠ n in atTop, (B (φ n)).floor (G.toY n (Sum.inl q : D.X.S ⊕ S2)) = (B (φ n)).floor (D.toY (φ n) q)) ∧
        ∀ s : S2, (Sum.inr s : D.X.S ⊕ S2) ∉ nodalPts (attach D.X x) → ∀ q ∈ connectedComponent x, q ∉ nodalPts D.X → ∀ᶠ n in atTop, (B (φ n)).floor (G.toY n (Sum.inr s : D.X.S ⊕ S2)) = (B (φ n)).floor (D.toY (φ n) q)

end SFT.Compactness
