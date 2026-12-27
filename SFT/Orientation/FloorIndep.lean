import SFT.Orientation.FloorAnchor

/-!
# The orientation of a floor does not depend on any of the choices

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4 and Lecture 11.1.

The orientation `floorSurfOr` of the operator of a floor is defined with: points with constraints, a family of variations of `j`, anchors, and coordinates, loops and cut-off functions at the punctures. This file compares two sets of such choices.

* **`IsRelatedBy t r`**: `w₂ = (v₂, x₂)` is related to `w₁ = (v₁, x₁)` if there is a vector field `Y` with `Y = 0` on `Z₀` and `∂̄ Y = ½ i (A_{v₁} - A_{v₂})`, such that `x₂ = x₁ + T(a,u) Y + r ∂_a`, where the shift on the trivial cylinders is `(1 - t) r`.
  For `t = 0` this is the relation between the derivatives of a family of maps in two charts. It does not involve the constraints, the anchors or the coordinates. `IsRelated t`: for some `r`.
* **`floorSecOr_indep`**, **`floorSurfOr_indep`**: there is an isomorphism `Θ` between the spaces for the two sets of choices, for which `Θ x` is related to `x`, with `t = 1`; it intertwines the operators up to a compact operator, and takes one orientation to the other.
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

open EndSystem EndSystem.EndBundle Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (ho : HasOrbitEnds W J a u) (D₀ D₁ D₂ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  {I : Type} [Fintype I] [DecidableEq I]

/-! ## 1. The relation -/

section Rel

variable (Z₀ : Set X.S) {Z₁ Z₂ Z₃ : Set X.S} {V₁ V₂ V₃ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
  [FiniteDimensional ℝ V₃] (𝒱₁ : DomainVar X.j Z₁ V₁) (𝒱₂ : DomainVar X.j Z₂ V₂) (𝒱₃ : DomainVar X.j Z₃ V₃) (𝓁 : FloorLevels W I)
  (w₁ : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) (w₂ : V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) (w₃ : V₃ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ)

/-- **`w₂` is related to `w₁`**: `x₂ = x₁ + T(a,u) Y + r ∂_a`, with the shift `(1 - t) r` on the trivial cylinders, and with a vector field `Y` which vanishes on `Z₀` and for which `∂̄ Y = ½ i (A_{v₁} - A_{v₂})`. The coordinates at the punctures are those of `D₀` for `w₁`
and those of `D₁` for `w₂`. -/
def IsRelatedBy (t : ℝ) (r : I → ℝ) : Prop :=
  ∃ Y : X.S → E2, SmoothVectorField Y ∧ (∀ x ∈ Z₀, Y x = 0) ∧ IsDbar X.j Y ((Complex.I / 2) • (𝒱₁.A w₁.1 - 𝒱₂.A w₂.1)).val ∧
    ∀ y ∉ W.pts, fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y w₂.2 =
      fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w₁.2 + (tanField Φ a u Y y + (𝓁.shiftF ι r y - t • 𝓁.cylF ι r y))

/-- `IsRelatedBy` for some shift. -/
def IsRelated (t : ℝ) : Prop := ∃ r, IsRelatedBy 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 w₁ w₂ t r

variable {𝒜 h D₀ D₁ D₂ hℓ m 𝒱₁ 𝒱₂ 𝒱₃ 𝓁 Z₀ w₁ w₂ w₃}

variable {t : ℝ} {r r' : I → ℝ}

/-- Only the floors and the trivial cylinders matter, not the anchors. -/
theorem IsRelated.congr {𝓁' : FloorLevels W I} (hfl : 𝓁'.fl = 𝓁.fl) (hcyl : 𝓁'.cyl = 𝓁.cyl) (h1 : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁' w₁ w₂ t) : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 w₁ w₂ t := by
  obtain ⟨r, Y, a1, a2, a3, a4⟩ := h1
  exact ⟨r, Y, a1, a2, a3, by rwa [← FloorLevels.shiftF_congr hfl, ← FloorLevels.cylF_congr hfl hcyl]⟩

theorem IsRelatedBy.trans (h1 : IsRelatedBy 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 w₁ w₂ t r) (h2 : IsRelatedBy 𝒜 h D₁ D₂ hℓ m Z₀ 𝒱₂ 𝒱₃ 𝓁 w₂ w₃ t r') : IsRelatedBy 𝒜 h D₀ D₂ hℓ m Z₀ 𝒱₁ 𝒱₃ 𝓁 w₁ w₃ t (r + r') := by
  obtain ⟨Y, a1, a2, a3, a4⟩ := h1
  obtain ⟨Y', b1, b2, b3, b4⟩ := h2
  refine ⟨fun x => Y x + Y' x, a1.add b1, fun x hx => by change Y x + Y' x = 0; rw [a2 x hx, b2 x hx, add_zero], ?_, fun y hy => ?_⟩
  · refine (congrArg (IsDbar X.j fun x => Y x + Y' x) (funext fun x => ?_)).mp (IsDbar.add a1 b1 a3 b3)
    have e1 : (Complex.I / 2) • (𝒱₁.A w₁.1 - 𝒱₃.A w₃.1) = (Complex.I / 2) • (𝒱₁.A w₁.1 - 𝒱₂.A w₂.1) + (Complex.I / 2) • (𝒱₂.A w₂.1 - 𝒱₃.A w₃.1) := by
      rw [← smul_add]; congr 1; abel
    rw [e1]; rfl
  · have e : tanField Φ a u (fun x => Y x + Y' x) y = tanField Φ a u Y y + tanField Φ a u Y' y := map_add (X.d (ambMap Φ a u) y) _ _
    rw [b4 y hy, a4 y hy, e, map_add, map_add, Pi.add_apply, Pi.add_apply, smul_add]; abel

theorem IsRelated.trans (h1 : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 w₁ w₂ t) (h2 : IsRelated 𝒜 h D₁ D₂ hℓ m Z₀ 𝒱₂ 𝒱₃ 𝓁 w₂ w₃ t) : IsRelated 𝒜 h D₀ D₂ hℓ m Z₀ 𝒱₁ 𝒱₃ 𝓁 w₁ w₃ t := by
  obtain ⟨r, h1⟩ := h1
  obtain ⟨r', h2⟩ := h2
  exact ⟨r + r', h1.trans h2⟩

/-- **The relation is linear.** -/
theorem IsRelatedBy.add_smul {w₁' : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w₂' : V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} (h1 : IsRelatedBy 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 w₁ w₂ t r)
    (c : ℝ) (h2 : IsRelatedBy 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 w₁' w₂' t r') : IsRelatedBy 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 (w₁ + c • w₁') (w₂ + c • w₂') t (r + c • r') := by
  obtain ⟨Y, a1, a2, a3, a4⟩ := h1
  obtain ⟨Y', b1, b2, b3, b4⟩ := h2
  have b3' := IsDbar.smul b1 b3 (c : ℂ)
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero] at b3'
  refine ⟨fun x => Y x + c • Y' x, a1.add (b1.smul c), fun x hx => by change Y x + c • Y' x = 0; rw [a2 x hx, b2 x hx, smul_zero, add_zero], ?_, fun y hy => ?_⟩
  · refine (congrArg (IsDbar X.j fun x => Y x + c • Y' x) (funext fun x => ?_)).mp (IsDbar.add a1 (b1.smul c) a3 b3')
    have e1 : (Complex.I / 2) • (𝒱₁.A (w₁ + c • w₁').1 - 𝒱₂.A (w₂ + c • w₂').1) = (Complex.I / 2) • (𝒱₁.A w₁.1 - 𝒱₂.A w₂.1) + c • ((Complex.I / 2) • (𝒱₁.A w₁'.1 - 𝒱₂.A w₂'.1)) := by
      change (Complex.I / 2) • (𝒱₁.A (w₁.1 + c • w₁'.1) - 𝒱₂.A (w₂.1 + c • w₂'.1)) = _
      rw [map_add, map_add, map_smul, map_smul, smul_comm c (Complex.I / 2), ← smul_add]; congr 1; rw [smul_sub]; abel
    rw [e1]
    exact congrArg (_ + ·) (congrFun (DomainVar.val_smul c _) x).symm
  · have e : tanField Φ a u (fun x => Y x + c • Y' x) y = tanField Φ a u Y y + c • tanField Φ a u Y' y := (map_add (X.d (ambMap Φ a u) y) _ _).trans (congrArg (_ + ·) (map_smul (X.d (ambMap Φ a u) y) c _))
    change fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y (w₂.2 + c • w₂'.2) = fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y (w₁.2 + c • w₁'.2) + _
    rw [map_add, map_add, map_smul, map_smul, b4 y hy, a4 y hy, e, map_add, map_add, map_smul, map_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_add, smul_add, smul_add, smul_sub, smul_comm t c]; abel

/-- The same variation of `j`, and the same values up to shifts. -/
theorem isRelatedBy_of_values (hA : (𝒱₁.A w₁.1 : Omega01 X.j) = 𝒱₂.A w₂.1)
    (hv : ∀ y ∉ W.pts, fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y w₂.2 = fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w₁.2 + (𝓁.shiftF ι r y - t • 𝓁.cylF ι r y)) :
    IsRelatedBy 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 w₁ w₂ t r := by
  refine ⟨fun _ => 0, smoothVectorField_zero, fun _ _ => rfl, ?_, fun y hy => ?_⟩
  · rw [hA, sub_self, smul_zero]; exact isDbar_zero
  · have e : tanField Φ a u (fun _ => 0) y = 0 := map_zero (X.d (ambMap Φ a u) y)
    rw [hv y hy, e, zero_add]

/-- **Moving points** gives related elements, for elements with the levels `0`, after a shift of the floors. -/
theorem IsMoved.isRelated {s : I → ℝ} (l1 : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 = 0) (l2 : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₂.2 = 0)
    (h1 : IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱₂ 𝒱₁ Z₀ w₁ (w₂ + (0, floorShiftMap 𝒜 h D₀ hℓ m 𝓁 s))) : IsRelated 𝒜 h D₀ D₀ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 w₁ w₂ 1 := by
  obtain ⟨Y, a1, a2, a3, a4⟩ := h1
  have e1 : (w₂ + (0, floorShiftMap 𝒜 h D₀ hℓ m 𝓁 s)).2 = w₂.2 + floorShiftMap 𝒜 h D₀ hℓ m 𝓁 s := rfl
  -- the shift is the level of `T(a,u) Y`
  have hs : 𝓁.lvl (tanField Φ a u Y) = s := funext fun i => by
    have c1 := a4.lev (𝓁 := 𝓁) i
    rw [e1, map_sub, map_add, l1, l2, lev_floorShift, zero_add, sub_zero, 𝓁.lvl_add, 𝓁.lvl_cylF, add_zero] at c1
    exact c1.symm
  refine ⟨-s, Y, a1, a2, ?_, fun y hy => ?_⟩
  · have e : (w₂ + (0, floorShiftMap 𝒜 h D₀ hℓ m 𝓁 s)).1 = w₂.1 := add_zero _
    rwa [e] at a3
  · have e := a4 y hy
    rw [e1, map_sub, map_add, reps_floorShift 𝒜 h D₀ hℓ m 𝓁 s y hy, sub_eq_iff_eq_add, hs] at e
    rw [eq_sub_of_add_eq e, Pi.add_apply, map_neg, map_neg, Pi.neg_apply, Pi.neg_apply, one_smul]; abel

/-- **Other anchors** give related elements. -/
theorem isRelated_anchor {𝓁' : FloorLevels W I} (hfl : 𝓁'.fl = 𝓁.fl) (hcyl : 𝓁'.cyl = 𝓁.cyl) {w w' : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {s : I → ℝ}
    (l1 : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w.2 = 0) (l2 : 𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w'.2 = 0)
    (hw : w' + (0, floorShiftMap 𝒜 h D₀ hℓ m 𝓁' s) = (w.1, anchorE 𝒜 h D₀ hℓ m hfl hcyl w.2)) : IsRelated 𝒜 h D₀ D₀ hℓ m Z₀ 𝒱₁ 𝒱₁ 𝓁 w w' 1 := by
  have e1 : w'.1 + 0 = w.1 := congrArg Prod.fst hw
  have e2 : w'.2 + floorShiftMap 𝒜 h D₀ hℓ m 𝓁' s = anchorE 𝒜 h D₀ hℓ m hfl hcyl w.2 := congrArg Prod.snd hw
  have hs : 𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w.2 = s := by
    rw [← lev_anchorE 𝒜 h D₀ hℓ m hfl hcyl w.2, ← e2, map_add, l2, lev_floorShift, zero_add]
  refine ⟨-s, isRelatedBy_of_values (congrArg 𝒱₁.A ((add_zero _).symm.trans e1).symm) fun y hy => ?_⟩
  have e3 := congrArg (fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y) e2
  rw [map_add, fullEv_anchorE 𝒜 h D₀ hℓ m hfl hcyl _ hy, hs, l1, sub_zero] at e3
  rw [eq_sub_of_add_eq e3, reps_floorShift 𝒜 h D₀ hℓ m 𝓁' s y hy, FloorLevels.shiftF_congr hfl, map_neg, map_neg, Pi.neg_apply, Pi.neg_apply, one_smul]
  abel

/-- **Other coordinates at the punctures** give related elements. -/
theorem isRelated_coord (ho : HasOrbitEnds W J a u) {w w' : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} (hw : w' = (w.1, coordE 𝒜 h ho D₀ D₁ hℓ m w.2)) : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₁ 𝓁 w w' t := by
  subst hw
  refine ⟨0, isRelatedBy_of_values rfl fun y hy => ?_⟩
  rw [map_zero, map_zero]
  exact (fullEv_coordE 𝒜 h ho D₀ D₁ hℓ m _ hy).trans (by simp only [Pi.zero_apply, smul_zero, sub_zero, add_zero])

end Rel

/-! ## 2. The comparison -/

/-- The elements of `{e = 0, ℓ = 0}` have the levels `0`. -/
theorem lev_floorSplit {𝓁 : FloorLevels W I} {Z : Set X.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar X.j Z V) {P : Type} [Fintype P]
    {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] (𝒦 : PointCon 𝓁 ι P N) (hW : W.pts ⊆ Z) {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁) (x) : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (c.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).incl x)).2 = 0 :=
  congrArg Prod.fst ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).toE_incl x)

variable {D₀ D₁}
variable {𝓁 𝓁' : FloorLevels W I} (hfl : 𝓁'.fl = 𝓁.fl) (hcyl : 𝓁'.cyl = 𝓁.cyl) {Z₀ Z₁ Z₂ : Set X.S} {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  [FiniteDimensional ℝ V₂] [CompleteSpace V₂] (𝒱₁ : DomainVar X.j Z₁ V₁) (𝒱₂ : DomainVar X.j Z₂ V₂) {P₁ P₂ : Type} [Fintype P₁] [Fintype P₂] {N₁ : P₁ → Type} [∀ p, NormedAddCommGroup (N₁ p)] [∀ p, NormedSpace ℝ (N₁ p)] [∀ p, FiniteDimensional ℝ (N₁ p)]
  [∀ p, CompleteSpace (N₁ p)] {N₂ : P₂ → Type} [∀ p, NormedAddCommGroup (N₂ p)] [∀ p, NormedSpace ℝ (N₂ p)] [∀ p, FiniteDimensional ℝ (N₂ p)] [∀ p, CompleteSpace (N₂ p)] {𝒦₁ : PointCon 𝓁 ι P₁ N₁} {𝒦₂ : PointCon 𝓁' ι P₂ N₂}
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] (hW₁ : W.pts ⊆ Z₁) (hW₂ : W.pts ⊆ Z₂) (ht₁ : 𝒦₁.IsTransversal Φ a u) (ht₂ : 𝒦₂.IsTransversal Φ a u)
  (c₁ : ConstraintCut (𝒦₁.conV 𝒜 h D₀ hℓ m V₁) X₁) (c₂ : ConstraintCut (𝒦₂.conV 𝒜 h D₁ hℓ m V₂) X₂) (τ : Or (Orientation.zK (I → ℝ)))

set_option maxHeartbeats 800000 in
include hfl hcyl in
/-- **The orientation of a floor does not depend on any of the choices**: the points with constraints, the family of variations of `j`, the anchors, and the coordinates, loops and cut-off functions at the punctures. -/
theorem floorSecOr_indep [Nonempty X.S] (hZ₀ : Z₀.Finite) (hW : W.pts ⊆ Z₀) (hZ₁ : Z₁ = Z₀ ∪ range 𝒦₁.pt) (hZ₂ : Z₂ = Z₀ ∪ range 𝒦₂.pt) (hP₁ : ∀ p, 𝒦₁.pt p ∉ Z₀) (hP₂ : ∀ p, 𝒦₂.pt p ∉ Z₀) (hol₁ : holFields X.j Z₁ = ⊥) (hol₂ : holFields X.j Z₂ = ⊥) :
    ∃ (Θ : LinearMap.ker (cutLevel c₁ (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ) ≃L[ℝ] LinearMap.ker (cutLevel c₂ (𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ) : X₂ →ₗ[ℝ] I → ℝ))
      (hΘ : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ _) (floorSplit 𝒜 h ho D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ c₁).op (floorSplit 𝒜 h ho D₁ hℓ m 𝒱₂ 𝒦₂ hW₂ c₂).op),
      (∀ x, IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 (c₁.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ c₁).incl x)) (c₂.incl ((floorSplit 𝒜 h ho D₁ hℓ m 𝒱₂ 𝒦₂ hW₂ c₂).incl (Θ x))) 1) ∧
      ∀ o : Or (floorSec 𝒜 h ho hℓ m), glue hΘ (floorSecOr 𝒜 h ho D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ ht₁ c₁ τ o) = floorSecOr 𝒜 h ho D₁ hℓ m 𝒱₂ 𝒦₂ hW₂ ht₂ c₂ τ o := by
  -- a third set of points, off the anchors of both
  obtain ⟨𝒦₃, g1, hol₃, ht₃⟩ := 𝒦₁.exists_near 𝒜 h hZ₀ (hZ₁ ▸ hol₁) ht₁ (hZ₀.union (finite_iUnion fun i => (𝓁'.Υ i).finite_toSet))
  have hP₃ : ∀ p, 𝒦₃.pt p ∉ Z₀ := fun p hp => g1 p (Or.inl hp)
  have hΥ : ∀ p i, 𝒦₃.pt p ∉ 𝓁'.Υ i := fun p i hp => g1 p (Or.inr (mem_iUnion.2 ⟨i, hp⟩))
  have hW₃ : W.pts ⊆ Z₀ ∪ range 𝒦₃.pt := hW.trans subset_union_left
  let 𝒦₃' := 𝒦₃.relevel 𝓁' hcyl hΥ
  have ht₃' : 𝒦₃'.IsTransversal Φ a u := ht₃
  obtain ⟨d, ⟨𝒱₃⟩⟩ := exists_domainVar (X := X) (hZ₀.union (finite_range 𝒦₃.pt))
  obtain ⟨c₃, -⟩ := ConstraintCut.exists_ofKer (𝒦₃.conV_surjective (V := EuclideanSpace ℝ (Fin d)) 𝒜 h D₀ hℓ m ht₃)
  obtain ⟨c₄, -⟩ := ConstraintCut.exists_ofKer (𝒦₃'.conV_surjective (V := EuclideanSpace ℝ (Fin d)) 𝒜 h D₀ hℓ m ht₃')
  obtain ⟨c₅, -⟩ := ConstraintCut.exists_ofKer (𝒦₃'.conV_surjective (V := EuclideanSpace ℝ (Fin d)) 𝒜 h D₁ hℓ m ht₃')
  obtain ⟨Θ₁, n₁, -, m₁, r₁⟩ := floorLevelOr_compare 𝒜 h ho D₀ hℓ m 𝒦₁ 𝒦₃ 𝒱₁ 𝒱₃ hZ₀ hW hZ₁ rfl hP₁ hP₃ hol₁ hol₃ ht₁ ht₃ hW₁ hW₃ c₁ c₃
  obtain ⟨Θ₂, x₂, m₂, r₂⟩ := floorSecOr_anchor 𝒜 h ho D₀ hℓ m hfl hcyl 𝒱₃ 𝒦₃ hΥ hW₃ ht₃ c₃ c₄ τ
  obtain ⟨Θ₃, x₃, m₃, r₃⟩ := floorSecOr_coord 𝒜 h ho D₀ D₁ hℓ m 𝒱₃ 𝒦₃' hW₃ ht₃' c₄ c₅ τ
  obtain ⟨Θ₄, n₄, -, m₄, r₄⟩ := floorLevelOr_compare 𝒜 h ho D₁ hℓ m 𝒦₃' 𝒦₂ 𝒱₃ 𝒱₂ hZ₀ hW rfl hZ₂ hP₃ hP₂ hol₃ hol₂ ht₃' ht₂ hW₃ hW₂ c₅ c₂
  have n₂ := near_of_eq x₂
  have n₃ := near_of_eq x₃
  refine ⟨((Θ₁.trans Θ₂).trans Θ₃).trans Θ₄, near_comp (near_comp (near_comp n₁ n₂) n₃) n₄, fun x => ?_, fun o => ?_⟩
  · obtain ⟨s₁, q₁⟩ := (m₁ x _).2 rfl
    obtain ⟨s₂, q₂⟩ := m₂ (Θ₁ x)
    have q₃ := m₃ (Θ₂ (Θ₁ x))
    obtain ⟨s₄, q₄⟩ := (m₄ (Θ₃ (Θ₂ (Θ₁ x))) _).2 rfl
    exact (((IsMoved.isRelated (lev_floorSplit ..) (lev_floorSplit ..) q₁).trans (isRelated_anchor hfl hcyl (lev_floorSplit ..) (lev_floorSplit ..) q₂)).trans (isRelated_coord ho q₃)).trans
      (IsRelated.congr hfl hcyl (IsMoved.isRelated (lev_floorSplit ..) (lev_floorSplit ..) q₄))
  · rw [glue_comp (near_comp (near_comp n₁ n₂) n₃) n₄, glue_comp (near_comp n₁ n₂) n₃, glue_comp n₁ n₂]
    have e1 : glue n₁ (floorSecOr 𝒜 h ho D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ ht₁ c₁ τ o) = floorSecOr 𝒜 h ho D₀ hℓ m 𝒱₃ 𝒦₃ hW₃ ht₃ c₃ τ o := r₁ τ _
    rw [e1, glue_eq_conjOr n₂ x₂, r₂, glue_eq_conjOr n₃ x₃]
    exact (congrArg (glue n₄) (r₃ o)).trans (r₄ τ _)

include hfl hcyl in
/-- **The same for the orientation from the trivializations of the orbits**, for every order `l` of the punctures. -/
theorem floorSurfOr_indep [Nonempty X.S] [DecidableEq W.Γ] {𝒪 : OrbitData W J a u} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hU : 𝒪.Uses 𝔉 m) {l : List W.Γ} (hl : l.Nodup) (hl' : ∀ x, x ∈ l) (hZ₀ : Z₀.Finite) (hW : W.pts ⊆ Z₀)
    (hZ₁ : Z₁ = Z₀ ∪ range 𝒦₁.pt) (hZ₂ : Z₂ = Z₀ ∪ range 𝒦₂.pt) (hP₁ : ∀ p, 𝒦₁.pt p ∉ Z₀) (hP₂ : ∀ p, 𝒦₂.pt p ∉ Z₀) (hol₁ : holFields X.j Z₁ = ⊥) (hol₂ : holFields X.j Z₂ = ⊥) :
    ∃ (Θ : LinearMap.ker (cutLevel c₁ (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ) ≃L[ℝ] LinearMap.ker (cutLevel c₂ (𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ) : X₂ →ₗ[ℝ] I → ℝ))
      (hΘ : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ _) (floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ c₁).op (floorSplit 𝒜 h 𝒪.hasOrbitEnds D₁ hℓ m 𝒱₂ 𝒦₂ hW₂ c₂).op),
      (∀ x, IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 (c₁.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ c₁).incl x)) (c₂.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₁ hℓ m 𝒱₂ 𝒦₂ hW₂ c₂).incl (Θ x))) 1) ∧
      glue hΘ (floorSurfOr 𝒜 h D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ ht₁ c₁ τ hU hl hl') = floorSurfOr 𝒜 h D₁ hℓ m 𝒱₂ 𝒦₂ hW₂ ht₂ c₂ τ hU hl hl' := by
  obtain ⟨Θ, hΘ, h1, h2⟩ := floorSecOr_indep 𝒜 h 𝒪.hasOrbitEnds hℓ m hfl hcyl 𝒱₁ 𝒱₂ hW₁ hW₂ ht₁ ht₂ c₁ c₂ τ hZ₀ hW hZ₁ hZ₂ hP₁ hP₂ hol₁ hol₂
  exact ⟨Θ, hΘ, h1, h2 _⟩

end SFT
