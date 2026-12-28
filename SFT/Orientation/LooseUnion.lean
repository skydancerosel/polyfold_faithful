import SFT.Orientation.LooseFloor
import SFT.Orientation.CurveFactor
import SFT.Orientation.CurveCentre

/-!
# The part of a disjoint union without anchors, in two unions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §13.6 and §18.3–18.4.

In `UnionFloorOr.lean` a floor is a disjoint union of a part `true`, which contains the anchors, and of a part `false`. The orientation `partOr` of the part `false` is defined by the data of the whole floor. Here it is shown that it depends only on the part.

* `FloorLevels.oneAnchor`: one floor without trivial cylinders with one anchor.
* `PointCon.loose`: the constraints on the part `false`, as constraints for an anchor on this part; `conV_loose`: the linear conditions are the same.
* `partOr_eq_floorOr`: `partOr` is the orientation `floorOr` for these constraints.
* **`exists_glue_partOr`**: if the parts `false` of two floors are isomorphic, then there is an isomorphism of the variables, which maps every element to a strictly related one, and it preserves the orientations `partOr`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition SFT.Orientation SFT.Glue

/-- **One floor without trivial cylinders**, with one anchor. -/
def FloorLevels.oneAnchor {X : NodedSurface} (W : EndSystem X) {y : X.S} (hy : y ∉ W.pts) : FloorLevels W Unit where
  fl _ := ()
  clopen _ := by simpa using isClopen_univ
  pair _ _ _ := rfl
  Υ _ := {y}
  nonempty _ := Finset.singleton_nonempty y
  floor _ _ _ := rfl
  off _ x hx := by rw [Finset.mem_singleton.1 hx]; exact hy
  cyl := ∅
  cyl_clopen := isClopen_empty
  cyl_pair _ _ _ := Iff.rfl
  cyl_anchor _ _ _ := notMem_empty _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)
  {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)}

section One

variable {X : NodedSurface} {W : EndSystem X} [Fintype W.Γ] {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) {𝒪 : OrbitData W J a u} (D₀ : PunctChoice W J a u)
  (𝒰 : W.Partition Bool) [∀ i, Fintype (𝒰.sys i).Γ] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {V' : Bool → Type} [∀ i, NormedAddCommGroup (V' i)] [∀ i, NormedSpace ℝ (V' i)] [∀ i, FiniteDimensional ℝ (V' i)] [∀ i, CompleteSpace (V' i)]
  {Z : Set X.S} (p : ∀ i, (𝒰.surf i).S) (𝒱 : DomainVar X.j Z V) (κ : (∀ i, V' i) ≃L[ℝ] V) (hκ : ∀ v i (y : (𝒰.surf i).S), (𝒱.A (κ v)).val (𝒰.val i y) = (𝒱.A (κ (Pi.single i (v i)))).val (𝒰.val i y)) (hW : W.pts ⊆ Z)
  {K : Type} [Fintype K] {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] {𝓁 : FloorLevels W K} (𝒦 : PointCon 𝓁 ι P N)

attribute [local instance] Classical.propDecidable

variable {𝒰} in
/-- **The constraints on the part `false`**, for an anchor `y` on this part. -/
def PointCon.loose (hcyl : ∀ q, 𝒦.pt q ∈ 𝒰.U false → 𝒦.pt q ∉ 𝓁.cyl) {y : (𝒰.surf false).S} (hy : y ∉ (𝒰.sys false).pts) (hy' : ∀ q, 𝒦.ptAt 𝒰 false q ≠ y) :
    PointCon (FloorLevels.oneAnchor (𝒰.sys false) hy) ι {q // 𝒦.pt q ∈ 𝒰.U false} fun q => N q.1 where
  pt := 𝒦.ptAt 𝒰 false
  inj q q' e := Subtype.ext (𝒦.inj ((𝒦.val_ptAt false q).symm.trans ((congrArg (𝒰.val false) e).trans (𝒦.val_ptAt false q'))))
  off := 𝒦.ptAt_off false
  anchor q _ h' := hy' q (Finset.mem_singleton.1 h')
  L q := 𝒦.L q.1
  inv q _ := 𝒦.inv q.1 (hcyl q.1 q.2)

variable {𝒰 𝒦} (hcyl : ∀ q, 𝒦.pt q ∈ 𝒰.U false → 𝒦.pt q ∉ 𝓁.cyl) {y : (𝒰.surf false).S} (hy : y ∉ (𝒰.sys false).pts) (hy' : ∀ q, 𝒦.ptAt 𝒰 false q ≠ y)

/-- **The conditions are the same.** The linear maps vanish on the direction `∂_a`. -/
theorem conV_loose (w : V' false × Dom ((𝒰.sys false).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h false)) hℓ) :
    (𝒦.loose hcyl hy hy').conV 𝒜 (𝒰.restr_map h false) (𝒰.choice D₀ false) hℓ m (V' false) w = cylConV 𝒜 h D₀ hℓ m 𝒰 V' 𝒦 w := funext fun q => by
  have e : ∀ s : ℝ, 𝒦.L q.1 (s, 0) = 0 := fun s => by
    have : ((s, 0) : ℝ × (ι → ℝ)) = s • ((1, 0) : ℝ × (ι → ℝ)) := Prod.ext (mul_one _).symm (smul_zero _).symm
    rw [this, map_smul, 𝒦.inv q.1 (hcyl q.1 q.2), smul_zero]
  exact (map_sub (𝒦.L q.1) _ _).trans ((congrArg (_ - ·) (e _)).trans (sub_zero _))

/-- The coordinates on `{e = 0}` for the constraints `PointCon.loose`. -/
def looseCut {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] (c₁ : ConstraintCut (cylConV 𝒜 h D₀ hℓ m 𝒰 V' 𝒦) X₁) : ConstraintCut ((𝒦.loose hcyl hy hy').conV 𝒜 (𝒰.restr_map h false) (𝒰.choice D₀ false) hℓ m (V' false)) X₁ where
  toE := c₁.toE
  fst_eq w := (c₁.fst_eq w).trans (conV_loose 𝒜 hℓ m h D₀ hcyl hy hy' w).symm

variable [DecidableEq W.Γ] [∀ i, DecidableEq (𝒰.sys i).Γ]

set_option maxHeartbeats 1600000 in
/-- **`partOr` as an orientation `floorOr`.** -/
theorem partOr_eq_floorOr (ht : 𝒦.IsTransversal Φ a u) {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c₁ : ConstraintCut (cylConV 𝒜 h D₀ hℓ m 𝒰 V' 𝒦) X₁) (o : Or (floorSec 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds hℓ m)) :
    partOr (𝒪 := 𝒪) 𝒜 h D₀ hℓ m 𝒰 p 𝒱 κ hκ hW 𝒦 ht c₁ o =
      floorOr 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ false) (𝒦.loose hcyl hy hy') (pts_part 𝒰 hW false) (𝒦.isPtTransversal_ptAt 𝒜 h 𝒰 ht false) (looseCut 𝒜 hℓ m h D₀ hcyl hy hy' c₁)
        (floorConstOr 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) hℓ m o) := rfl

end One

/-! ## 2. Two unions -/

section Two

attribute [local instance] Classical.propDecidable

variable {X : NodedSurface} {W : EndSystem X} [Fintype W.Γ] {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) {𝒪 : OrbitData W J a u} (D₀ : PunctChoice W J a u) (hU : 𝒪.Uses 𝔉 m)
  (𝒰 : W.Partition Bool) [∀ i, Fintype (𝒰.sys i).Γ] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {V' : Bool → Type} [∀ i, NormedAddCommGroup (V' i)] [∀ i, NormedSpace ℝ (V' i)] [∀ i, FiniteDimensional ℝ (V' i)] [∀ i, CompleteSpace (V' i)]
  {Z₀ Z : Set X.S} (p : ∀ i, (𝒰.surf i).S) (𝒱 : DomainVar X.j Z V) (κ : (∀ i, V' i) ≃L[ℝ] V) (hκ : ∀ v i (y : (𝒰.surf i).S), (𝒱.A (κ v)).val (𝒰.val i y) = (𝒱.A (κ (Pi.single i (v i)))).val (𝒰.val i y)) (hW : W.pts ⊆ Z)
  {K : Type} [Fintype K] {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] {𝓁 : FloorLevels W K} (𝒦 : PointCon 𝓁 ι P N)
  -- the second union
  {Y : NodedSurface} {W₁ : EndSystem Y} [Fintype W₁.Γ] {a₁ : Y.S → ℝ} {u₁ : Y.S → Q} (h₁ : W₁.IsSmoothCylMap J.Jtilde a₁ u₁) {𝒪₁ : OrbitData W₁ J a₁ u₁} (D₁ : PunctChoice W₁ J a₁ u₁) (hU₁ : 𝒪₁.Uses 𝔉 m)
  (𝒰₁ : W₁.Partition Bool) [∀ i, Fintype (𝒰₁.sys i).Γ] {V₁ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] {V₁' : Bool → Type} [∀ i, NormedAddCommGroup (V₁' i)] [∀ i, NormedSpace ℝ (V₁' i)] [∀ i, FiniteDimensional ℝ (V₁' i)] [∀ i, CompleteSpace (V₁' i)]
  {Z₀' Z' : Set Y.S} (p₁ : ∀ i, (𝒰₁.surf i).S) (𝒱₁ : DomainVar Y.j Z' V₁) (κ₁ : (∀ i, V₁' i) ≃L[ℝ] V₁) (hκ₁ : ∀ v i (y : (𝒰₁.surf i).S), (𝒱₁.A (κ₁ v)).val (𝒰₁.val i y) = (𝒱₁.A (κ₁ (Pi.single i (v i)))).val (𝒰₁.val i y)) (hW₁ : W₁.pts ⊆ Z')
  {K₁ : Type} [Fintype K₁] {P₁ : Type} [Fintype P₁] {N₁ : P₁ → Type} [∀ p, NormedAddCommGroup (N₁ p)] [∀ p, NormedSpace ℝ (N₁ p)] [∀ p, FiniteDimensional ℝ (N₁ p)] [∀ p, CompleteSpace (N₁ p)] {𝓁₁ : FloorLevels W₁ K₁} (𝒦₁ : PointCon 𝓁₁ ι P₁ N₁)
  -- the isomorphism of the parts
  (e : (𝒰.surf false).Iso (𝒰₁.surf false)) (hc : CompatOn e (𝒰.sys false) (𝒰₁.sys false)) {c : (𝒰.surf false).S → ℝ} (hl : IsLocallyConstant c) (ha : ∀ y ∉ (𝒰.sys false).pts, a (𝒰.val false y) = a₁ (𝒰₁.val false (e.φ y)) + c y) (hu : ∀ y ∉ (𝒰.sys false).pts, u (𝒰.val false y) = u₁ (𝒰₁.val false (e.φ y)))
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] (c₁ : ConstraintCut (cylConV 𝒜 h D₀ hℓ m 𝒰 V' 𝒦) X₁) (c₂ : ConstraintCut (cylConV 𝒜 h₁ D₁ hℓ m 𝒰₁ V₁' 𝒦₁) X₂)

include p in
/-- The points with zeros on the part. -/
theorem part_points (hZ : Z = Z₀ ∪ range 𝒦.pt) : 𝒰.val false ⁻¹' Z = 𝒰.val false ⁻¹' Z₀ ∪ range (𝒦.ptAt 𝒰 false) := by
  rw [hZ, preimage_union]
  refine congrArg _ (Set.ext fun y => ⟨?_, ?_⟩)
  · rintro ⟨q, hq⟩
    exact ⟨⟨q, hq ▸ pval_mem y⟩, pval_injective ((𝒦.val_ptAt false _).trans hq)⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q.1, (𝒦.val_ptAt false q).symm⟩

include p in
/-- An anchor on the part `false`, away from the punctures and the points with constraints. -/
theorem exists_loose_anchor (hZ₀ : Z₀.Finite) (hWZ : W.pts ⊆ Z₀) : ∃ y : (𝒰.surf false).S, y ∉ (𝒰.sys false).pts ∧ ∀ q, 𝒦.ptAt 𝒰 false q ≠ y := by
  obtain ⟨y, -, hy⟩ := exists_mem_notMem (X := 𝒰.surf false) (x := p false) univ_mem (((hZ₀.preimage pval_injective.injOn).union (finite_range (𝒦.ptAt 𝒰 false))))
  exact ⟨y, fun h => hy (Or.inl (hWZ ((pts_restr (𝒰.sat false)).1 h))), fun q h => hy (Or.inr ⟨q, h⟩)⟩

set_option maxHeartbeats 1600000 in
include hu ha hl in
/-- **The orientation of the part without anchors depends only on this part.** -/
theorem exists_glue_partOr (ht : 𝒦.IsTransversal Φ a u) (ht₁ : 𝒦₁.IsTransversal Φ a₁ u₁) (hcyl : ∀ q, 𝒦.pt q ∈ 𝒰.U false → 𝒦.pt q ∉ 𝓁.cyl) (hcyl₁ : ∀ q, 𝒦₁.pt q ∈ 𝒰₁.U false → 𝒦₁.pt q ∉ 𝓁₁.cyl)
    (hZ₀ : Z₀.Finite) (hZ₀' : Z₀'.Finite) (hWZ : W.pts ⊆ Z₀) (hWZ' : W₁.pts ⊆ Z₀') (hZZ : ∀ y, 𝒰₁.val false (e.φ y) ∈ Z₀' ↔ 𝒰.val false y ∈ Z₀)
    (hZ : Z = Z₀ ∪ range 𝒦.pt) (hZ' : Z' = Z₀' ∪ range 𝒦₁.pt) (hP : ∀ p, 𝒦.pt p ∉ Z₀) (hP' : ∀ p, 𝒦₁.pt p ∉ Z₀') (hol : holFields X.j Z = ⊥) (hol' : holFields Y.j Z' = ⊥)
    {l : List (𝒰.sys false).Γ} (hn : l.Nodup) (hn' : ∀ x, x ∈ l) {l' : List (𝒰₁.sys false).Γ} (e₁ : l' = l.map (along_map hc 𝒜 hl ha hu (𝒰.restr_map h false) (𝒰₁.restr_map h₁ false)).pt) (hm : l'.Nodup) (hm' : ∀ x, x ∈ l')
    (hϑ : ∀ x, Angle ((𝒰.orbits 𝒪 false).φ x) (e.chart ((𝒰₁.orbits 𝒪₁ false).φ ((along_map hc 𝒜 hl ha hu (𝒰.restr_map h false) (𝒰₁.restr_map h₁ false)).pt x))) 0) :
    ∃ (Θ : X₁ ≃L[ℝ] X₂) (T : (mapBundle 𝒜 (𝒰.restr_map h false)).sp ℓ hℓ m ≃L[ℝ] (mapBundle 𝒜 (𝒰₁.restr_map h₁ false)).sp ℓ hℓ m)
      (hN : Orientation.Near Θ T (c₁.op (varCol 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ false) (pts_part 𝒰 hW false)) (floorMapOp 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) hℓ m))
        (c₂.op (varCol 𝒜 (𝒰₁.restr_map h₁ false) (𝒰₁.orbits 𝒪₁ false).hasOrbitEnds (𝒰₁.choice D₁ false) hℓ m (DomainVar.restr 𝒰₁ p₁ 𝒱₁ κ₁ hκ₁ false) (pts_part 𝒰₁ hW₁ false)) (floorMapOp 𝒜 (𝒰₁.restr_map h₁ false) (𝒰₁.orbits 𝒪₁ false).hasOrbitEnds (𝒰₁.choice D₁ false) hℓ m))),
      (∀ x, IsRelatedStrict 𝒜 𝒜 e (𝒰.restr_map h false) (𝒰₁.restr_map h₁ false) (𝒰.choice D₀ false) (𝒰₁.choice D₁ false) hℓ m (𝒰.val false ⁻¹' Z₀) (DomainVar.restr 𝒰 p 𝒱 κ hκ false) (DomainVar.restr 𝒰₁ p₁ 𝒱₁ κ₁ hκ₁ false) (c₁.incl x) (c₂.incl (Θ x))) ∧ (∀ ζ, ∀ y ∉ (𝒰.sys false).pts, ∀ v, (mapBundle 𝒜 (𝒰₁.restr_map h₁ false)).ev hℓ m (e.φ y) (T ζ) (e.D y v) = tanG e 𝒜 𝒜 (fun y => u₁ (𝒰₁.val false y)) y ((mapBundle 𝒜 (𝒰.restr_map h false)).ev hℓ m y ζ v)) ∧
        glue hN (partOr (𝒪 := 𝒪) 𝒜 h D₀ hℓ m 𝒰 p 𝒱 κ hκ hW 𝒦 ht c₁ (mapOr 𝒜 (𝒰.restr_map h false) hℓ (hU.part false) hn hn')) = partOr (𝒪 := 𝒪₁) 𝒜 h₁ D₁ hℓ m 𝒰₁ p₁ 𝒱₁ κ₁ hκ₁ hW₁ 𝒦₁ ht₁ c₂ (mapOr 𝒜 (𝒰₁.restr_map h₁ false) hℓ (hU₁.part false) hm hm') := by
  have : Nonempty (𝒰.surf false).S := ⟨p false⟩
  have : Nonempty (𝒰₁.surf false).S := ⟨p₁ false⟩
  obtain ⟨y, hy, hy'⟩ := exists_loose_anchor 𝒰 p 𝒦 hZ₀ hWZ
  obtain ⟨y₁, hy₁, hy₁'⟩ := exists_loose_anchor 𝒰₁ p₁ 𝒦₁ hZ₀' hWZ'
  have w1 : (𝒰.sys false).pts ⊆ 𝒰.val false ⁻¹' Z₀ := fun x hx => hWZ ((pts_restr (𝒰.sat false)).1 hx)
  have w2 : ∀ q, 𝒦.ptAt 𝒰 false q ∉ 𝒰.val false ⁻¹' Z₀ := fun q hq => hP q.1 (by have := 𝒦.val_ptAt false q; exact this ▸ hq)
  have w3 : ∀ q, 𝒦₁.ptAt 𝒰₁ false q ∉ 𝒰₁.val false ⁻¹' Z₀' := fun q hq => hP' q.1 (by have := 𝒦₁.val_ptAt false q; exact this ▸ hq)
  obtain ⟨S, hS⟩ := exists_loose_map (𝒱 := DomainVar.restr 𝒰 p 𝒱 κ hκ false) (𝒱' := DomainVar.restr 𝒰₁ p₁ 𝒱₁ κ₁ hκ₁ false) (𝓁 := FloorLevels.oneAnchor (𝒰.sys false) hy) (𝓁' := FloorLevels.oneAnchor (𝒰₁.sys false) hy₁) (Z₀ := 𝒰.val false ⁻¹' Z₀) (Z₀' := 𝒰₁.val false ⁻¹' Z₀') hc hl ha hu (𝒦.loose hcyl hy hy') (𝒦₁.loose hcyl₁ hy₁ hy₁') (pts_part 𝒰 hW false) (pts_part 𝒰₁ hW₁ false)
    (𝒦.isPtTransversal_ptAt 𝒜 h 𝒰 ht false) (𝒦₁.isPtTransversal_ptAt 𝒜 h₁ 𝒰₁ ht₁ false) (looseCut 𝒜 hℓ m h D₀ hcyl hy hy' c₁) (looseCut 𝒜 hℓ m h₁ D₁ hcyl₁ hy₁ hy₁' c₂) (hU.part false) (hU₁.part false) (oneNameOr Unit) rfl rfl (fun _ => rfl)
    (hZ₀.preimage pval_injective.injOn) w1 (Set.ext fun y => hZZ y) (part_points 𝒰 p 𝒦 hZ) (part_points 𝒰₁ p₁ 𝒦₁ hZ')
    w2 w3 (holFields_part 𝒰 p false hol) (holFields_part 𝒰₁ p₁ false hol') hn hn' e₁ hm hm'
  obtain ⟨Θ, T, hN, h1, h2, h3⟩ := exists_glue_loose (𝒱 := DomainVar.restr 𝒰 p 𝒱 κ hκ false) (𝒱' := DomainVar.restr 𝒰₁ p₁ 𝒱₁ κ₁ hκ₁ false) (𝓁 := FloorLevels.oneAnchor (𝒰.sys false) hy) (𝓁' := FloorLevels.oneAnchor (𝒰₁.sys false) hy₁) (Z₀ := 𝒰.val false ⁻¹' Z₀) (Z₀' := 𝒰₁.val false ⁻¹' Z₀') hc hl ha hu (𝒦.loose hcyl hy hy') (𝒦₁.loose hcyl₁ hy₁ hy₁') (pts_part 𝒰 hW false) (pts_part 𝒰₁ hW₁ false)
    (𝒦.isPtTransversal_ptAt 𝒜 h 𝒰 ht false) (𝒦₁.isPtTransversal_ptAt 𝒜 h₁ 𝒰₁ ht₁ false) (looseCut 𝒜 hℓ m h D₀ hcyl hy hy' c₁) (looseCut 𝒜 hℓ m h₁ D₁ hcyl₁ hy₁ hy₁' c₂) (hU.part false) (hU₁.part false) (oneNameOr Unit) rfl rfl (fun _ => rfl)
    (hZ₀.preimage pval_injective.injOn) w1 (Set.ext fun y => hZZ y) (part_points 𝒰 p 𝒦 hZ) (part_points 𝒰₁ p₁ 𝒦₁ hZ')
    w2 w3 (holFields_part 𝒰 p false hol) (holFields_part 𝒰₁ p₁ false hol') hn hn' e₁ hm hm' hϑ (S : X₁ →L[ℝ] X₂) hS
  exact ⟨Θ, T, hN, fun x => by rw [h1]; exact hS x, h2, h3⟩

end Two

end SFT
