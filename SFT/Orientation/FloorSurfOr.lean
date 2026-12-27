import SFT.Orientation.FloorCompare
import SFT.Orientation.MapOr

/-!
# The orientation of the operator of a floor from the trivializations of the orbits

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4 and Lecture 11.1.

`mapOr` is the orientation of the linearized operator `D` on the sections which decay at the punctures: it is glued from the complex orientation of a closed surface and the orientations of the ends, for an order of the punctures. `floorSecOr` adds the
constants, the variations of `j`, the constraints at the additional points and the levels. Both together give the orientation of the operator of a floor.

* `floorSurfOr`: the orientation of the operator of a floor, on `{e = 0, ℓ = 0}`.
* **`floorSurfOr_eq`**: it is obtained from every orientation of `D` which has the property `IsSurfOr`, for all frames with the limits given by the trivializations and all cut-off functions.
* **`floorSurfOr_compare`**: it does not depend on the points with constraints.
* `floorSurfOr_perm`, `floorSurfOr_sg`, `floorSurfOr_turn`: another order of the punctures changes it by the Koszul sign for the parities of the orbits, other orientations of the orbits by the product of the signs, and a rotation of the markers by the
  sign at the bad orbits.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open EndSystem EndSystem.EndBundle Orientation SFT.Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  {Z : Set X.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar X.j Z V) {I : Type} [Fintype I] [DecidableEq I] {𝓁 : FloorLevels W I} {P : Type} [Fintype P]
  {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] (𝒦 : PointCon 𝓁 ι P N) (hW : W.pts ⊆ Z) (ht : 𝒦.IsTransversal Φ a u)
  {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁) (τ : Or (Orientation.zK (I → ℝ)))

/-- The signs pass through the construction. -/
theorem floorSecOr_sgn (ho : HasOrbitEnds W J a u) (o : Or (floorSec 𝒜 h ho hℓ m)) (k : ℕ) :
    floorSecOr 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW ht c τ (sgn k o) = sgn k (floorSecOr 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW ht c τ o) := by
  rw [floorSecOr, floorConstOr_sgn, floorLevelOr, floorOr, constrOr_sgn, levelOr_sgn]; rfl

theorem floorSecOr_sgZ (ho : HasOrbitEnds W J a u) (o : Or (floorSec 𝒜 h ho hℓ m)) (z : ZMod 2) :
    floorSecOr 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW ht c τ (sgZ z o) = sgZ z (floorSecOr 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW ht c τ o) := floorSecOr_sgn 𝒜 h D₀ hℓ m 𝒱 𝒦 hW ht c τ ho o z.val

variable [DecidableEq W.Γ] {𝒪 : OrbitData W J a u} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hU : 𝒪.Uses 𝔉 m) {l l' : List W.Γ} (hl : l.Nodup) (hl' : ∀ x, x ∈ l)

/-- **The orientation of the operator of a floor**, for the order `l` of the punctures and an orientation `τ` of the space of the levels. -/
def floorSurfOr : Or (floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c).op := floorSecOr 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW ht c τ (mapOr 𝒜 h hℓ hU hl hl')

/-- **It is obtained from every orientation of `D` which is glued from the ends** (`IsSurfOr`), for all frames with the limits given by the trivializations and all cut-off functions. -/
theorem floorSurfOr_eq (L : LimFrames 𝒜 h 𝒪) (𝒞 : Cuts L.pf (isMatched_mapBundle 𝒜 h) hℓ m) {r : Or (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m)}
    (hr : IsSurfOr 𝒞 (isCxMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) (L.ends hU (hℓ.trans (Nat.le_add_right ℓ m))) l.reverse r) :
    floorSecOr 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW ht c τ r = floorSurfOr 𝒜 h D₀ hℓ m 𝒱 𝒦 hW ht c τ hU hl hl' := by
  rw [eq_mapOr 𝒜 h hℓ hU hl hl' L 𝒞 hr, floorSurfOr]

/-- **Another order of the punctures**: the Koszul sign for the parities of the periodic orbits. -/
theorem floorSurfOr_perm (hp : l.Perm l') : floorSurfOr 𝒜 h D₀ hℓ m 𝒱 𝒦 hW ht c τ hU (hp.nodup_iff.1 hl) (fun x => hp.mem_iff.1 (hl' x)) =
    sgZ (Weyl.koszulExp (ptPr 𝒪 𝔉) l.reverse l'.reverse) (floorSurfOr 𝒜 h D₀ hℓ m 𝒱 𝒦 hW ht c τ hU hl hl') := by
  rw [floorSurfOr, mapOr_perm 𝒜 h hℓ hU hl hl' hp, floorSecOr_sgZ, floorSurfOr]

/-- **Other orientations of the orbits**: the product of the signs at the punctures. -/
theorem floorSurfOr_sg (j : orbits H → ℕ) : floorSurfOr 𝒜 h D₀ hℓ m 𝒱 𝒦 hW ht c τ (hU.sg j) hl hl' = sgZ (∑ x, (j (𝒪.at_ x) : ZMod 2)) (floorSurfOr 𝒜 h D₀ hℓ m 𝒱 𝒦 hW ht c τ hU hl hl') := by
  rw [floorSurfOr, mapOr_sg 𝒜 h hℓ hU hl hl' j, floorSecOr_sgZ, floorSurfOr]

open Classical in
/-- **Rotated markers**: the sign changes at the bad orbits. -/
theorem floorSurfOr_turn (s : W.Γ → ℝ) (j : W.Γ → ℕ) :
    floorSurfOr 𝒜 h D₀ hℓ m 𝒱 𝒦 hW ht c τ (hU.turn s j) hl hl' = sgZ (∑ x, (j x : ZMod 2) * if IsBad H (𝒪.P x) then 1 else 0) (floorSurfOr 𝒜 h D₀ hℓ m 𝒱 𝒦 hW ht c τ hU hl hl') := by
  rw [floorSurfOr, mapOr_turn 𝒜 h hℓ hU hl hl' s j]
  exact floorSecOr_sgZ 𝒜 h D₀ hℓ m 𝒱 𝒦 hW ht c τ 𝒪.hasOrbitEnds _ _

/-- **It does not depend on the points with constraints.** `Θ` is the only isomorphism for which `Θ x` is obtained from `x` by moving points and by a shift of the floors. -/
theorem floorSurfOr_compare [Nonempty X.S] {Z₀ Z₂ : Set X.S} {V₂ : Type} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [CompleteSpace V₂] (𝒱₂ : DomainVar X.j Z₂ V₂) {P₂ : Type} [Fintype P₂] {N₂ : P₂ → Type} [∀ p, NormedAddCommGroup (N₂ p)]
    [∀ p, NormedSpace ℝ (N₂ p)] [∀ p, FiniteDimensional ℝ (N₂ p)] [∀ p, CompleteSpace (N₂ p)] (𝒦₂ : PointCon 𝓁 ι P₂ N₂) {X₂ : Type} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] (hZ₀ : Z₀.Finite) (hW₀ : W.pts ⊆ Z₀)
    (hZ : Z = Z₀ ∪ range 𝒦.pt) (hZ₂ : Z₂ = Z₀ ∪ range 𝒦₂.pt) (hP : ∀ p, 𝒦.pt p ∉ Z₀) (hP₂ : ∀ p, 𝒦₂.pt p ∉ Z₀) (hol : holFields X.j Z = ⊥) (hol₂ : holFields X.j Z₂ = ⊥) (ht₂ : 𝒦₂.IsTransversal Φ a u) (hW₂ : W.pts ⊆ Z₂)
    (c₂ : ConstraintCut (𝒦₂.conV 𝒜 h D₀ hℓ m V₂) X₂) :
    ∃ (Θ : LinearMap.ker (cutLevel c (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ) ≃L[ℝ] LinearMap.ker (cutLevel c₂ (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₂ →ₗ[ℝ] I → ℝ))
      (hΘ : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ _) (floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c).op (floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱₂ 𝒦₂ hW₂ c₂).op),
      (IsHolAmb W 𝒜 a u → ∀ x, (floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱₂ 𝒦₂ hW₂ c₂).op.1 (Θ x) = ContinuousLinearEquiv.refl ℝ _ ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c).op.1 x)) ∧
      (∀ x y, (∃ r : I → ℝ, IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱₂ 𝒱 Z₀ (c.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c).incl x))
        (c₂.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱₂ 𝒦₂ hW₂ c₂).incl y) + (0, floorShiftMap 𝒜 h D₀ hℓ m 𝓁 r))) ↔ y = Θ x) ∧
      glue hΘ (floorSurfOr 𝒜 h D₀ hℓ m 𝒱 𝒦 hW ht c τ hU hl hl') = floorSurfOr 𝒜 h D₀ hℓ m 𝒱₂ 𝒦₂ hW₂ ht₂ c₂ τ hU hl hl' := by
  obtain ⟨Θ, hΘ, h0, h1, h2⟩ := floorLevelOr_compare 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒦 𝒦₂ 𝒱 𝒱₂ hZ₀ hW₀ hZ hZ₂ hP hP₂ hol hol₂ ht ht₂ hW hW₂ c c₂
  exact ⟨Θ, hΘ, h0, h1, h2 τ _⟩

end SFT
