import SFT.Orientation.UnionRead
import SFT.Orientation.FourOperators

/-!
# Coordinates at a building which split off a part

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14.1 and §18.3–18.4.

A building with one floor, without nodes and trivial cylinders, is divided into a part `true` and a part `false`. The anchor is on the part `true`.

* `UnionData`: the choices on the surface: points with constraints, a divided family of variations, coordinates for the constraints. **`UnionData.exists`**: they exist.
* **`CentreSetup.exists_split`**: the tangent space and the fibre at the building are products of the spaces of the part `true` and of those of the part `false`, and the orientation is, up to the sign for the order of the punctures, the sum of the orientations of the two parts.
* `VarRel.eq_of_floor`: an element of a floor is determined by its values and its variation, up to vector fields and shifts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks CylEnd NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition ChartData SFT.Orientation Filler SecCoord RetractBundle Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}

section Data

attribute [local instance] Classical.propDecidable

variable {X : NodedSurface} {W : EndSystem X} [Fintype W.Γ] {a : X.S → ℝ} {u : X.S → Q} (𝒜 : Ambient J Φ) (h : W.IsSmoothCylMap J.Jtilde a u) (D₀ : PunctChoice W J a u) (𝒰 : W.Partition Bool) [∀ i, Fintype (𝒰.sys i).Γ] (Z₀ : Set X.S)

theorem oneAnchor_mem {W : EndSystem X} {𝒰 : W.Partition Bool} {y : X.S} (hy : y ∉ W.pts) (hyU : y ∈ 𝒰.U true) : ∀ k, ∀ x ∈ (FloorLevels.oneAnchor W hy).Υ k, x ∈ 𝒰.U true := fun _ x hx => by
  obtain rfl : x = y := Finset.mem_singleton.1 hx
  exact hyU

/-- **The choices on a surface with two parts**: an anchor `y` on the part `true`, points with constraints outside `Z₀`, a family of variations which is divided into the two parts, and coordinates for the constraints. -/
structure UnionData : Type 1 where
  p : ∀ i, (𝒰.surf i).S
  V : Type
  [nV : NormedAddCommGroup V]
  [sV : NormedSpace ℝ V]
  [fV : FiniteDimensional ℝ V]
  [cV : CompleteSpace V]
  P : Type
  [fP : Fintype P]
  N : P → Type
  [nN : ∀ q, NormedAddCommGroup (N q)]
  [sN : ∀ q, NormedSpace ℝ (N q)]
  [fN : ∀ q, FiniteDimensional ℝ (N q)]
  [cN : ∀ q, CompleteSpace (N q)]
  y : X.S
  hy : y ∉ W.pts
  hyU : y ∈ 𝒰.U true
  𝒦 : PointCon (FloorLevels.oneAnchor W hy) ι P N
  notMem : ∀ q, 𝒦.pt q ∉ Z₀
  hol : holFields X.j (Z₀ ∪ range 𝒦.pt) = ⊥
  ht : 𝒦.IsTransversal Φ a u
  𝒱 : DomainVar X.j (Z₀ ∪ range 𝒦.pt) V
  hd : 𝒱.IsDivided 𝒰
  X₀ : Type
  [n₀ : NormedAddCommGroup X₀]
  [s₀ : NormedSpace ℝ X₀]
  [c₀ : CompleteSpace X₀]
  c : ConstraintCut (𝒦.conV 𝒜 h D₀ (le_refl 2) 0 V) X₀
  X₂ : Type
  [n₂ : NormedAddCommGroup X₂]
  [s₂ : NormedSpace ℝ X₂]
  [c₂' : CompleteSpace X₂]
  c₂ : ConstraintCut ((𝒦.onPart (𝒰 := 𝒰) (oneAnchor_mem hy hyU)).conV 𝒜 (𝒰.restr_map h true) (𝒰.choice D₀ true) (le_refl 2) 0 (𝒱.partV 𝒰 true)) X₂
  X₁ : Type
  [n₁ : NormedAddCommGroup X₁]
  [s₁ : NormedSpace ℝ X₁]
  [c₁' : CompleteSpace X₁]
  c₁ : ConstraintCut (cylConV 𝒜 h D₀ (le_refl 2) 0 𝒰 (fun i => 𝒱.partV 𝒰 i) 𝒦) X₁

attribute [instance] UnionData.nV UnionData.sV UnionData.fV UnionData.cV UnionData.fP UnionData.nN UnionData.sN UnionData.fN UnionData.cN UnionData.n₀ UnionData.s₀ UnionData.c₀ UnionData.n₂ UnionData.s₂ UnionData.c₂' UnionData.n₁ UnionData.s₁ UnionData.c₁'

variable {𝒜 h D₀ 𝒰 Z₀}

/-- **Such choices exist**, if there are points with constraints on a floor without trivial cylinders. -/
theorem UnionData.exists (ho : HasOrbitEnds W J a u) (p : ∀ i, (𝒰.surf i).S) (hZ₀ : Z₀.Finite) (hW : W.pts ⊆ Z₀) {𝓁 : FloorLevels W Unit} (hcyl : 𝓁.cyl = ∅) {P : Type} [Fintype P] {N : P → Type} [∀ q, NormedAddCommGroup (N q)] [∀ q, NormedSpace ℝ (N q)] [∀ q, FiniteDimensional ℝ (N q)] [∀ q, CompleteSpace (N q)]
    (𝒦 : PointCon 𝓁 ι P N) (hol : holFields X.j (Z₀ ∪ range 𝒦.pt) = ⊥) (ht : 𝒦.IsTransversal Φ a u) : Nonempty (UnionData 𝒜 h D₀ 𝒰 Z₀) := by
  have : Nonempty X.S := ⟨𝒰.val true (p true)⟩
  obtain ⟨y, hyU, hy⟩ := exists_mem_notMem (X := X) (x := 𝒰.val true (p true)) ((𝒰.U true).isOpen.mem_nhds (pval_mem (hU := 𝒰.closed true) (p true))) hZ₀
  have hy' : y ∉ W.pts := fun h => hy (hW h)
  obtain ⟨𝒦₃, g1, hol₃, ht₃⟩ := 𝒦.exists_near 𝒜 h hZ₀ hol ht (hZ₀.union (finite_singleton y))
  let 𝒦' := 𝒦₃.relevel (FloorLevels.oneAnchor W hy') hcyl.symm fun q _ hq => g1 q (Or.inr (Finset.mem_singleton.1 hq))
  have ht' : 𝒦'.IsTransversal Φ a u := ht₃
  have hΥ := oneAnchor_mem (𝒰 := 𝒰) hy' hyU
  obtain ⟨d, ⟨𝒱₀⟩⟩ := exists_domainVar (X := X) (hZ₀.union (finite_range 𝒦'.pt))
  obtain ⟨𝒱, hd, -⟩ := 𝒱₀.exists_divided 𝒰
  obtain ⟨X₀, _, _, _, ⟨c⟩⟩ := exists_cut (𝒦'.conV 𝒜 h D₀ (le_refl 2) 0 (EuclideanSpace ℝ (Fin d))) (𝒦'.conV_surjective 𝒜 h D₀ (le_refl 2) 0 ht')
  obtain ⟨X₂, _, _, _, ⟨c₂⟩⟩ := exists_cut ((𝒦'.onPart hΥ).conV 𝒜 (𝒰.restr_map h true) (𝒰.choice D₀ true) (le_refl 2) 0 (𝒱.partV 𝒰 true)) ((𝒦'.onPart hΥ).conV_surjective 𝒜 (𝒰.restr_map h true) (𝒰.choice D₀ true) (le_refl 2) 0 (𝒦'.isTransversal_onPart 𝒰 𝒜 h hΥ ht'))
  obtain ⟨X₁, _, _, _, ⟨c₁⟩⟩ := exists_cut (cylConV 𝒜 h D₀ (le_refl 2) 0 𝒰 (fun i => 𝒱.partV 𝒰 i) 𝒦') (cylConV_surjective 𝒜 h ho D₀ (le_refl 2) 0 𝒰 (DomainVar.partE hd) 𝒦' ht')
  exact ⟨{ p := p, V := _, P := P, N := N, y := y, hy := hy', hyU := hyU, 𝒦 := 𝒦', notMem := fun q hq => g1 q (Or.inl hq), hol := hol₃, ht := ht', 𝒱 := 𝒱, hd := hd, X₀ := X₀, c := c, X₂ := X₂, c₂ := c₂, X₁ := X₁, c₁ := c₁ }⟩

/-! ## 1. The operators of the two parts -/

namespace UnionData

variable (U : UnionData 𝒜 h D₀ 𝒰 Z₀)

/-- The space of variations is the product of the spaces of the two parts. -/
abbrev κ : (∀ i, U.𝒱.partV 𝒰 i) ≃L[ℝ] U.V := DomainVar.partE U.hd

theorem hκ : ∀ v i (y : (𝒰.surf i).S), (U.𝒱.A (U.κ v)).val (𝒰.val i y) = (U.𝒱.A (U.κ (Pi.single i (v i)))).val (𝒰.val i y) := DomainVar.partE_val U.hd

theorem hΥ : ∀ k, ∀ x ∈ (FloorLevels.oneAnchor W U.hy).Υ k, x ∈ 𝒰.U true := oneAnchor_mem U.hy U.hyU

/-- The variations of a part. -/
abbrev part (i : Bool) : DomainVar (𝒰.surf i).j (𝒰.val i ⁻¹' (Z₀ ∪ range U.𝒦.pt)) (U.𝒱.partV 𝒰 i) := DomainVar.restr 𝒰 U.p U.𝒱 U.κ U.hκ i

/-- The space of the part `true`: `{e = 0, ℓ = 0}`. -/
abbrev LT : Type := LinearMap.ker (cutLevel U.c₂ (((FloorLevels.oneAnchor W U.hy).onPart U.hΥ).lev 0 (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) ((𝒰.choice D₀ true).fields 𝒜 (𝒰.restr_map h true)) (le_refl 2)) : U.X₂ →ₗ[ℝ] Unit → ℝ)

variable (𝒪 : OrbitData W J a u) (hW : W.pts ⊆ Z₀)

include hW in
theorem pts_subset : W.pts ⊆ Z₀ ∪ range U.𝒦.pt := hW.trans subset_union_left

/-- The operator of the part `true` on `{e = 0, ℓ = 0}`. -/
abbrev splitT := floorSplit 𝒜 (𝒰.restr_map h true) (𝒰.orbits 𝒪 true).hasOrbitEnds (𝒰.choice D₀ true) (le_refl 2) 0 (U.part true) (U.𝒦.onPart U.hΥ) (pts_part 𝒰 (U.pts_subset hW) true) U.c₂

/-- The variables of an element of the part `true`. -/
def qT (w : U.LT) : U.𝒱.partV 𝒰 true × Dom ((𝒰.sys true).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) (le_refl 2) := U.c₂.incl ((U.splitT 𝒪 hW).incl w)

/-- The operator of the part `false` on `{e = 0}`. -/
abbrev opF : FredholmOp U.X₁ ((mapBundle 𝒜 (𝒰.restr_map h false)).sp 2 (le_refl 2) 0) :=
  U.c₁.op (varCol 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) (le_refl 2) 0 (U.part false) (pts_part 𝒰 (U.pts_subset hW) false)) (floorMapOp 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) (le_refl 2) 0)

/-- The space `{e = 0, ℓ = 0}` of the floor. -/
abbrev LX : Type := LinearMap.ker (cutLevel U.c ((FloorLevels.oneAnchor W U.hy).lev 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2)) : U.X₀ →ₗ[ℝ] Unit → ℝ)

/-- The operator of the floor on `{e = 0, ℓ = 0}`. -/
abbrev splitX := floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ (le_refl 2) 0 U.𝒱 U.𝒦 (U.pts_subset hW) U.c

/-- The variables of an element of the floor. -/
def qX (w : U.LX) : U.V × Dom (W.Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 h) (le_refl 2) := U.c.incl ((U.splitX 𝒪 hW).incl w)

/-- The space of the floor is the product of the spaces of the parts. -/
def iso : U.LX ≃L[ℝ] U.LT × U.X₁ := (jointPair_floor 𝒜 h 𝒪.hasOrbitEnds D₀ (le_refl 2) 0 𝒰 U.p U.𝒱 U.κ U.hκ (U.pts_subset hW) U.𝒦 U.hΥ).iso U.c U.c₂ U.c₁


/-- The values of the variables on a part. -/
def vals (i : Bool) (q : U.𝒱.partV 𝒰 i × Dom ((𝒰.sys i).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) (le_refl 2)) (y : (𝒰.surf i).S) : ℝ × (ι → ℝ) :=
  fullEv 0 (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) ((𝒰.choice D₀ i).fields 𝒜 (𝒰.restr_map h i)) (le_refl 2) y q.2

/-- The variables on the two parts of a pair of elements. -/
def qP (v : U.LT × U.X₁) (i : Bool) : U.𝒱.partV 𝒰 i × Dom ((𝒰.sys i).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) (le_refl 2) :=
  pairAt (V' := fun i => U.𝒱.partV 𝒰 i) 𝒜 h (le_refl 2) 0 𝒰 (U.qT 𝒪 hW v.1, U.c₁.incl v.2) i

set_option maxHeartbeats 1600000 in
/-- **The pair of the variables.** An element of the floor is the pair of its restrictions. -/
theorem vals_iso (w : U.LX) (i : Bool) :
    (∀ y ∉ (𝒰.sys i).pts, fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) (𝒰.val i y) (U.qX 𝒪 hW w).2 =
      U.vals i (U.qP 𝒪 hW (U.iso 𝒪 hW w) i) y) ∧
    (𝒰.emb U.p i).pullΩ (U.𝒱.A (U.qX 𝒪 hW w).1) =
      (U.part i).A (U.qP 𝒪 hW (U.iso 𝒪 hW w) i).1 := by
  let jp := jointPair_floor 𝒜 h 𝒪.hasOrbitEnds D₀ (le_refl 2) 0 𝒰 U.p U.𝒱 U.κ U.hκ (U.pts_subset hW) U.𝒦 U.hΥ
  let s := floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ (le_refl 2) 0 U.𝒱 U.𝒦 (U.pts_subset hW) U.c
  have i1 : ∀ y, s.incl y = (y : U.X₀) := fun y => (congrArg (· + (y : U.X₀)) (map_zero (cutShift U.c (floorShiftMap 𝒜 h D₀ (le_refl 2) 0 (FloorLevels.oneAnchor W U.hy))))).trans (zero_add _)
  have i2 : ∀ y, (U.splitT 𝒪 hW).incl y = (y : U.X₂) := fun y => (congrArg (· + (y : U.X₂)) (map_zero (cutShift U.c₂ (floorShiftMap 𝒜 (𝒰.restr_map h true) (𝒰.choice D₀ true) (le_refl 2) 0 ((FloorLevels.oneAnchor W U.hy).onPart U.hΥ))))).trans (zero_add _)
  have key : U.qX 𝒪 hW w = pairS 𝒜 h 𝒪.hasOrbitEnds D₀ (le_refl 2) 0 𝒰 U.κ (U.qT 𝒪 hW (U.iso 𝒪 hW w).1, U.c₁.incl (U.iso 𝒪 hW w).2) := by
    rw [qX, qT, i1, i2]; exact (jp.incl_iso U.c U.c₂ U.c₁ w).symm
  constructor
  · intro y hy
    exact (congrArg (fun q => fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) (𝒰.val i y) q.2) key).trans (pairS_apply 𝒜 h 𝒪.hasOrbitEnds D₀ (le_refl 2) 0 𝒰 U.κ _ i hy)
  · refine Omega01.ext fun z v => congrArg (fun T : E2 →L[ℝ] E2 => T v) ?_
    refine (𝒰.pull_val U.p _ i z).trans (Eq.trans ?_ (DomainVar.restr_val 𝒰 U.p U.𝒱 U.κ U.hκ (fun i => (U.qP 𝒪 hW (U.iso 𝒪 hW w) i).1) i z).symm)
    exact congrArg (fun v => (U.𝒱.A v).val (𝒰.val i z)) ((congrArg Prod.fst key).trans (pairS_fst 𝒜 h 𝒪.hasOrbitEnds D₀ (le_refl 2) 0 𝒰 U.κ _))

end UnionData

end Data

/-! ## 2. The tangent space and the fibre at a building with two parts -/

theorem Orientation.exists_glue_from {A₁ A₂ A₃ F₁ F₂ F₃ : Type*} [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [CompleteSpace A₁] [NormedAddCommGroup A₂] [NormedSpace ℝ A₂] [CompleteSpace A₂] [NormedAddCommGroup A₃] [NormedSpace ℝ A₃] [CompleteSpace A₃]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [CompleteSpace F₃] {T₁ : FredholmOp A₁ F₁} {T₂ : FredholmOp A₂ F₂} {T₃ : FredholmOp A₃ F₃}
    {r₁ : Or T₁} {r₂ : Or T₂} {r₃ : Or T₃} {α : A₁ ≃L[ℝ] A₂} {γ : F₁ ≃L[ℝ] F₂} (nc : Orientation.Near α γ T₁ T₂) (h₁ : glue nc r₁ = r₂) {I : A₁ ≃L[ℝ] A₃} {K : F₁ ≃L[ℝ] F₃} (n : Orientation.Near I K T₁ T₃) (h₂ : glue n r₁ = r₃) :
    ∃ (A : A₂ ≃L[ℝ] A₃) (Γ : F₂ ≃L[ℝ] F₃) (n' : Orientation.Near A Γ T₂ T₃), (∀ t, A t = I (α.symm t)) ∧ (∀ k, Γ k = K (γ.symm k)) ∧ glue n' r₂ = r₃ :=
  ⟨α.symm.trans I, γ.symm.trans K, nc.symm.trans n, fun _ => rfl, fun _ => rfl, by rw [← glue_glue nc.symm n (nc.symm.trans n), ← h₁, glue_symm_glue, h₂]⟩

section Unique

variable {X : NodedSurface} {W : EndSystem X} [Fintype W.Γ] {a : X.S → ℝ} {u : X.S → Q} {𝒜 : Ambient J Φ} {h : W.IsSmoothCylMap J.Jtilde a u} {D₀ : PunctChoice W J a u} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Nonempty X.S] {Z₀ Z : Set X.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {𝒱 : DomainVar X.j Z V} {𝓁 : FloorLevels W I} {P : Type} [Fintype P]
  {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] {𝒦 : PointCon 𝓁 ι P N}

/-- The difference of two descriptions of the same variation is a description of `0`. -/
theorem VarRel.sub_zero {P : Set X.S} {φ φ' : X.S → ℝ × (ι → ℝ)} {A A' : Omega01 X.j} {r : ℝ} (h1 : VarRel Φ P a u Z₀ φ A φ' A' r) : VarRel Φ P a u Z₀ 0 0 (φ' - φ) (A' - A) r := by
  obtain ⟨η, k1, k2, k3, k4⟩ := h1
  refine ⟨η, k1, k2, ?_, fun y hy => ?_⟩
  · rw [zero_sub, neg_sub]; exact k3
  · rw [Pi.sub_apply, k4 y hy, Pi.zero_apply, zero_add, add_sub_cancel_left]

/-- **An element of a floor is determined by its values and its variation**, up to vector fields and shifts. -/
theorem VarRel.eq_of_floor (ho : HasOrbitEnds W J a u) (hcyl : 𝓁.cyl = ∅) (hW : W.pts ⊆ Z) (hZ : Z = Z₀ ∪ range 𝒦.pt) (hol : holFields X.j Z = ⊥) (ht : 𝒦.IsTransversal Φ a u) {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] {c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁}
    {x₁ x₂ : LinearMap.ker (cutLevel c (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ)} {r : ℝ}
    (hr : VarRel Φ W.pts a u Z₀ (fun y => fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y (c.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).incl x₁)).2) (𝒱.A (c.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).incl x₁)).1)
      (fun y => fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y (c.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).incl x₂)).2) (𝒱.A (c.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).incl x₂)).1) r) : x₁ = x₂ ∧ r = 0 := by
  let s := floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c
  have i1 : ∀ y, s.incl y = (y : X₁) := fun y => (congrArg (· + (y : X₁)) (map_zero (cutShift c (floorShiftMap 𝒜 h D₀ hℓ m 𝓁)))).trans (zero_add _)
  have e0 : c.incl ((x₂ - x₁ : _) : X₁) = c.incl (s.incl x₂) - c.incl (s.incl x₁) := by rw [i1, i1, ← map_sub]; rfl
  have k := VarRel.eq_zero (w := c.incl ((x₂ - x₁ : _) : X₁)) (𝒱 := 𝒱) (r := r) ho hcyl hZ hol ht (c.e_incl _) (x₂ - x₁).2 (by
    rw [e0]
    refine (congrArg (fun B => VarRel Φ W.pts a u Z₀ 0 0 _ B r) (map_sub 𝒱.A _ _).symm).mp (hr.sub_zero.congr (fun _ _ => rfl) fun y _ => ?_)
    exact map_sub (fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y) _ _)
  refine ⟨?_, k.2⟩
  have h1 : ((x₂ - x₁ : _) : X₁) = 0 := (LinearMap.ker_eq_bot'.1 (LinearMap.ker_eq_bot.2 c.incl_injective)) _ k.1
  exact (sub_eq_zero.1 (Subtype.ext h1)).symm

end Unique

section Split

attribute [local instance 10] Classical.propDecidable
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {δ : WeightSequence J} {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hys)
  {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)}
  {X₀ : NodedSurface} {W₀ : EndSystem X₀} (𝒜 : Ambient J Φ) {u₀ : X₀.S → Q} {e : X₀.Iso S.T.i.X.Srf} [Fintype W₀.Γ] [DecidableEq W₀.Γ]
  {a₀ : X₀.S → ℝ} (h₀ : W₀.IsSmoothCylMap J.Jtilde a₀ u₀) (hc : CompatOn e W₀ (endSystem δ S.T.i.X.hB)) {r : X₀.S → ℝ} (hlc : IsLocallyConstant r) (hx : ∀ z ∉ W₀.pts, a₀ z = S.T.i.X.B.a (e.φ z) + r z) (hu : ∀ z ∉ W₀.pts, u₀ z = S.T.i.X.B.u (e.φ z))

set_option maxHeartbeats 4000000 in
/-- **The tangent space and the fibre at a building without nodes which splits into two parts.** `A` maps the tangent space onto the product of the spaces of the two parts, `Γ` the fibre onto the forms on the two parts. The pair `A t` has on both parts the values and the variation of `t`, up to vector fields and with the same shift `r` on both parts. The orientation at the building goes to the sum of those of the parts, up to the sign of the order of the punctures. -/
theorem CentreSetup.exists_split (hcy : ∀ z, ¬ S.T.i.X.B.IsTrivialCyl z) (hd : ⟦R⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) {T : ↥p.T →L[ℝ] ↥p.K} (hT : T ∈ p.linSet R.F)
    {D₀ : PunctChoice W₀ J a₀ u₀} {𝒰 : W₀.Partition Bool} [∀ i, Fintype (𝒰.sys i).Γ] [∀ i, DecidableEq (𝒰.sys i).Γ] (U : UnionData 𝒜 h₀ D₀ 𝒰 (e.φ ⁻¹' S.T.i.X.B.special)) (hW : W₀.pts ⊆ e.φ ⁻¹' S.T.i.X.B.special)
    {𝒪 : OrbitData W₀ J a₀ u₀} (hU : 𝒪.Uses 𝔉 0) {l₀ : List W₀.Γ} (hl : l₀.Nodup) (hl' : ∀ x, x ∈ l₀) (e₁ : S.l = l₀.map (along_map hc 𝒜 hlc hx hu h₀ S.h).pt) (hϑ : ∀ x, Angle (𝒪.φ x) (e.chart (S.𝒪.φ ((along_map hc 𝒜 hlc hx hu h₀ S.h).pt x))) 0)
    {lA : List (𝒰.sys true).Γ} (hA : lA.Nodup) (hA' : ∀ x, x ∈ lA) {lB : List (𝒰.sys false).Γ} (hB : lB.Nodup) (hB' : ∀ x, x ∈ lB) (hp : (lA.map (Partition.IsSplit.pt 𝒰 true) ++ lB.map (Partition.IsSplit.pt 𝒰 false)).Perm l₀) :
    (∀ t : ↥p.T, ∃ φ A', S.Reads W₀ 𝒜 u₀ e t φ A') ∧ ∃ (A : ↥p.T ≃L[ℝ] U.LT × U.X₁) (Γ : ↥p.K ≃L[ℝ] ((mapBundle 𝒜 (𝒰.restr_map h₀ true)).sp 2 (le_refl 2)) 0 × ((mapBundle 𝒜 (𝒰.restr_map h₀ false)).sp 2 (le_refl 2)) 0) (n : Orientation.Near A Γ (ptOpr hF.2 p hT) (Orientation.prodOp (U.splitT 𝒪 hW).op (U.opF 𝒪 hW))),
      (∀ (t : ↥p.T) φ A', S.Reads W₀ 𝒜 u₀ e t φ A' → ∃ r, ∀ i, VarRel Φ (𝒰.sys i).pts (fun y => a₀ (𝒰.val i y)) (fun y => u₀ (𝒰.val i y)) (𝒰.val i ⁻¹' (e.φ ⁻¹' S.T.i.X.B.special)) (U.vals i (U.qP 𝒪 hW (A t) i)) ((U.part i).A (U.qP 𝒪 hW (A t) i).1) (fun y => φ (𝒰.val i y)) ((𝒰.emb U.p i).pullΩ A') r) ∧
      (∀ k, S.IsReadK 𝒜 h₀ e p k ((isSplit_map 𝒜 h₀ 𝒰).formU (le_refl 2) 0 (Γ k))) ∧
      glue n (readOr hF.2 hys (S.or hd hF hsec) hT) = sgZ (Weyl.koszulExp (ptPr 𝒪 𝔉) l₀ (lA.map (Partition.IsSplit.pt 𝒰 true) ++ lB.map (Partition.IsSplit.pt 𝒰 false)))
        (sumRay (floorSurfOr 𝒜 (𝒰.restr_map h₀ true) (𝒰.choice D₀ true) (le_refl 2) 0 (U.part true) (U.𝒦.onPart U.hΥ) (pts_part 𝒰 (U.pts_subset hW) true) (U.𝒦.isTransversal_onPart 𝒰 𝒜 h₀ U.hΥ U.ht) U.c₂ (oneNameOr Unit) (hU.part true) hA hA')
          (partOr (𝒪 := 𝒪) 𝒜 h₀ D₀ (le_refl 2) 0 𝒰 U.p U.𝒱 U.κ U.hκ (U.pts_subset hW) U.𝒦 U.ht U.c₁ (mapOr 𝒜 (𝒰.restr_map h₀ false) (le_refl 2) (hU.part false) hB hB'))) := by
  have : Nonempty X₀.S := ⟨U.y⟩
  refine Exists.elim (S.exists_glue_any (K := Unit) h₀ hc hlc hx hu hcy hd hF hsec hT D₀ U.𝒱 rfl U.𝒦 (U.pts_subset hW) U.ht U.c rfl U.notMem U.hol hU hl hl' e₁ hϑ) fun α G => Exists.elim G fun γ G => Exists.elim G fun nc G => ?_
  refine Exists.elim (Orientation.exists_glue_from nc G.2.2.2 (near_curveCylinders 𝒜 h₀ 𝒪.hasOrbitEnds D₀ (le_refl 2) 0 𝒰 U.p U.𝒱 U.κ U.hκ (U.pts_subset hW) U.𝒦 U.hΥ U.c U.c₂ U.c₁)
    (glue_floorLevelOr_union 𝒜 h₀ D₀ (le_refl 2) 0 hU 𝒰 U.p U.𝒱 U.κ U.hκ (U.pts_subset hW) U.𝒦 U.hΥ hA hA' hB hB' hl hl' hp U.ht U.c U.c₂ U.c₁ (oneNameOr Unit))) fun A B => Exists.elim B fun Γ B => Exists.elim B fun n B => ?_
  refine ⟨G.1, A, Γ, n, fun t φ A' ht => (G.2.1 t φ A' ht).imp fun r hr i => ?_, fun k => ?_, B.2.2⟩
  · have v := U.vals_iso 𝒪 hW (α.symm t) i
    have e1 : A t = U.iso 𝒪 hW (α.symm t) := B.1 t
    rw [e1]
    exact (congrArg (fun B => VarRel Φ (𝒰.sys i).pts (fun y => a₀ (𝒰.val i y)) (fun y => u₀ (𝒰.val i y)) (𝒰.val i ⁻¹' (e.φ ⁻¹' S.T.i.X.B.special)) (U.vals i (U.qP 𝒪 hW (U.iso 𝒪 hW (α.symm t)) i)) B (fun y => φ (𝒰.val i y)) ((𝒰.emb U.p i).pullΩ A') r) v.2).mp
      ((hr.part 𝒜 h₀ 𝒰 U.p i).congr (fun y hy => (v.1 y hy).symm) fun _ _ => rfl)
  · rw [B.2.1 k]
    exact (congrArg (S.IsReadK 𝒜 h₀ e p k) (((isSplit_map 𝒜 h₀ 𝒰).formU (le_refl 2) 0).apply_symm_apply _)).mpr (G.2.2.1 k)

end Split

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["exists_split", "eq_of_floor", "vals_iso", "exists_glue_from"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
