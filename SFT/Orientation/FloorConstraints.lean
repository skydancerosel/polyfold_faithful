import SFT.Orientation.FloorFlow
import SFT.Orientation.ComplexSum
import SFT.Orientation.ConstraintShift

/-!
# The constraints and the levels of a floor

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4 and Lecture 11.1.

The domain of the linearized operator of a floor is `C × sec`; an element stands for a section `ξ` with asymptotic constants. A chart near a building uses

* the *levels* `ℓ_i (ξ)`: the average of the `ℝ`-component over a finite set `Υ_i` of anchors on the floor `i`;
* the *constraints* `e_z (ξ) = L_z (ξ (z) - ℓ (ξ) (1, 0))` at finitely many points `z`, with values in the normal space `N_z`. Here `L_z (1, 0) = 0` for the points which are not on trivial cylinders; the anchors are not on trivial cylinders.

Results.

* `exists_lift_reps`: a linear family of sections which have representatives in `C × sec` has a linear family of representatives.
* `Reps.con`, `Reps.lev`: the constraints and the levels of a representative.
* **`PointCon.con_surjective`**: if the map is transversal to the constraints, then `ξ ↦ (e_z (ξ))_z` is onto `∏ N_z`.
* **`FloorLevels.exists_shift`**: the shift `w ↦ (y ↦ (w_{i (y)}, 0))` is in the kernel of the operator and of the constraints, and has the levels `w`.
* `FloorLevels.exists_cylShift`: the shifts of the trivial cylinders alone.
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

open EndSystem.EndBundle

/-! ## 1. Linear families of representatives -/

section Lift

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] {ℓ m : ℕ} {hB : B.IsMatched} {Z : B.EndFields A C} {hℓ : 2 ≤ ℓ}

theorem reps_sum {κ : Type*} (s : Finset κ) {q : κ → C × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {ξ : κ → X.S → F} (h : ∀ i, Reps m hB Z hℓ (q i) (ξ i)) : Reps m hB Z hℓ (∑ i ∈ s, q i) (∑ i ∈ s, ξ i) := fun y hy => by
  rw [map_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => h i y hy

/-- **A linear family of sections with representatives has a linear family of representatives.** -/
theorem exists_lift_reps {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] (ξ : U →ₗ[ℝ] X.S → F) {κ : Type*} [Finite κ] (b : Basis κ ℝ U) (h : ∀ i, ∃ q, Reps m hB Z hℓ q (ξ (b i))) :
    ∃ s : U →L[ℝ] C × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, ∀ u, Reps m hB Z hℓ (s u) (ξ u) := by
  have := Fintype.ofFinite κ
  choose q hq using h
  refine ⟨LinearMap.toContinuousLinearMap (b.constr ℝ q), fun u => ?_⟩
  have e1 : (LinearMap.toContinuousLinearMap (b.constr ℝ q)) u = ∑ i, b.repr u i • q i := b.constr_apply_fintype ℝ q u
  have e2 : ξ u = ∑ i, b.repr u i • ξ (b i) := by
    conv_lhs => rw [← b.sum_repr u]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul ξ _ _
  rw [e1, e2]
  exact reps_sum _ fun i => (hq i).smul _

end Lift

/-! ## 2. Levels and constraints -/

variable {X : NodedSurface} {W : EndSystem X} {ι : Type} [Fintype ι] {I : Type} [Fintype I]

variable (W I) in
/-- **Floors, anchors, and the trivial cylinders** of a surface. -/
structure FloorLevels where
  /-- the floor of a point -/
  fl : X.S → I
  clopen : ∀ i, IsClopen (fl ⁻¹' {i})
  pair : ∀ x y, s(x, y) ∈ W.D → fl x = fl y
  /-- the anchors -/
  Υ : I → Finset X.S
  nonempty : ∀ i, (Υ i).Nonempty
  floor : ∀ i, ∀ x ∈ Υ i, fl x = i
  off : ∀ i, ∀ x ∈ Υ i, x ∉ W.pts
  /-- the union of the trivial cylinders -/
  cyl : Set X.S
  cyl_clopen : IsClopen cyl
  cyl_pair : ∀ x y, s(x, y) ∈ W.D → (x ∈ cyl ↔ y ∈ cyl)
  cyl_anchor : ∀ i, ∀ x ∈ Υ i, x ∉ cyl

namespace FloorLevels

variable (𝓁 : FloorLevels W I)

/-- **The levels of a section**: `ℓ_i (ξ)` is the average of the `ℝ`-component over `Υ_i`. -/
def lvl (ξ : X.S → ℝ × (ι → ℝ)) (i : I) : ℝ := ((𝓁.Υ i).card : ℝ)⁻¹ * ∑ x ∈ 𝓁.Υ i, (ξ x).1

theorem lvl_congr {ξ ξ' : X.S → ℝ × (ι → ℝ)} {i : I} (h : ∀ x ∈ 𝓁.Υ i, ξ x = ξ' x) : 𝓁.lvl ξ i = 𝓁.lvl ξ' i := by
  rw [lvl, lvl, Finset.sum_congr rfl fun x hx => congrArg Prod.fst (h x hx)]

theorem lvl_const {ξ : X.S → ℝ × (ι → ℝ)} {i : I} {r : ℝ} (h : ∀ x ∈ 𝓁.Υ i, (ξ x).1 = r) : 𝓁.lvl ξ i = r := by
  have h0 : ((𝓁.Υ i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (𝓁.nonempty i))
  rw [lvl, Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ h0]

theorem lvl_add (ξ ξ' : X.S → ℝ × (ι → ℝ)) (i : I) : 𝓁.lvl (ξ + ξ') i = 𝓁.lvl ξ i + 𝓁.lvl ξ' i := by
  rw [lvl, lvl, lvl, ← mul_add, ← Finset.sum_add_distrib]; rfl

theorem lvl_smul (r : ℝ) (ξ : X.S → ℝ × (ι → ℝ)) (i : I) : 𝓁.lvl (r • ξ) i = r * 𝓁.lvl ξ i := by
  rw [lvl, lvl, mul_left_comm, Finset.mul_sum (𝓁.Υ i) _ r]; rfl

/-- The section `(w_{i (y)}, 0)`. -/
def shiftF (ι : Type) : (I → ℝ) →ₗ[ℝ] X.S → ℝ × (ι → ℝ) where
  toFun w y := (w (𝓁.fl y), 0)
  map_add' w w' := funext fun y => Prod.ext rfl (add_zero _).symm
  map_smul' r w := funext fun y => Prod.ext rfl (smul_zero r).symm

open Classical in
/-- The section `(w_{i (y)}, 0)` on the trivial cylinders, `0` on the other components. -/
def cylF (ι : Type) : (I → ℝ) →ₗ[ℝ] X.S → ℝ × (ι → ℝ) where
  toFun w y := if y ∈ 𝓁.cyl then (w (𝓁.fl y), 0) else 0
  map_add' w w' := funext fun y => by
    change (if y ∈ 𝓁.cyl then (w (𝓁.fl y) + w' (𝓁.fl y), (0 : ι → ℝ)) else 0) = (if y ∈ 𝓁.cyl then (w (𝓁.fl y), (0 : ι → ℝ)) else 0) + if y ∈ 𝓁.cyl then (w' (𝓁.fl y), (0 : ι → ℝ)) else 0
    by_cases hy : y ∈ 𝓁.cyl
    · rw [if_pos hy, if_pos hy, if_pos hy, Prod.mk_add_mk, add_zero]
    · rw [if_neg hy, if_neg hy, if_neg hy, add_zero]
  map_smul' r w := funext fun y => by
    change (if y ∈ 𝓁.cyl then (r * w (𝓁.fl y), (0 : ι → ℝ)) else 0) = r • if y ∈ 𝓁.cyl then (w (𝓁.fl y), (0 : ι → ℝ)) else 0
    by_cases hy : y ∈ 𝓁.cyl
    · rw [if_pos hy, if_pos hy, Prod.smul_mk, smul_zero, smul_eq_mul]
    · rw [if_neg hy, if_neg hy, smul_zero]

theorem cylF_mem (w : I → ℝ) {y : X.S} (hy : y ∈ 𝓁.cyl) : 𝓁.cylF ι w y = (w (𝓁.fl y), 0) := if_pos hy
theorem cylF_notMem (w : I → ℝ) {y : X.S} (hy : y ∉ 𝓁.cyl) : 𝓁.cylF ι w y = 0 := if_neg hy

theorem lvl_shiftF (w : I → ℝ) (i : I) : 𝓁.lvl (𝓁.shiftF ι w) i = w i := 𝓁.lvl_const fun x hx => congrArg w (𝓁.floor i x hx)

theorem lvl_cylF (w : I → ℝ) (i : I) : 𝓁.lvl (𝓁.cylF ι w) i = 0 := 𝓁.lvl_const fun x hx => by rw [𝓁.cylF_notMem w (𝓁.cyl_anchor i x hx)]; rfl

variable [DecidableEq I] [DecidableEq ι]

theorem shiftF_single (i : I) : 𝓁.shiftF ι (Pi.basisFun ℝ I i) = shiftOn ι (𝓁.fl ⁻¹' {i}) := funext fun y => by
  rw [Pi.basisFun_apply]
  change ((Pi.single i 1 : I → ℝ) (𝓁.fl y), (0 : ι → ℝ)) = _
  by_cases h : 𝓁.fl y = i
  · rw [shiftOn_mem (show y ∈ 𝓁.fl ⁻¹' {i} from h), h, Pi.single_eq_same]
  · rw [shiftOn_notMem (show y ∉ 𝓁.fl ⁻¹' {i} from h), Pi.single_eq_of_ne h]; rfl

theorem cylF_single (i : I) : 𝓁.cylF ι (Pi.basisFun ℝ I i) = shiftOn ι (𝓁.fl ⁻¹' {i} ∩ 𝓁.cyl) := funext fun y => by
  by_cases hy : y ∈ 𝓁.cyl
  · rw [𝓁.cylF_mem _ hy, Pi.basisFun_apply]
    by_cases h : 𝓁.fl y = i
    · rw [shiftOn_mem (show y ∈ 𝓁.fl ⁻¹' {i} ∩ 𝓁.cyl from ⟨h, hy⟩), h, Pi.single_eq_same]
    · rw [shiftOn_notMem (show y ∉ 𝓁.fl ⁻¹' {i} ∩ 𝓁.cyl from fun h' => h h'.1), Pi.single_eq_of_ne h]; rfl
  · rw [𝓁.cylF_notMem _ hy, shiftOn_notMem fun h' => hy h'.2]

end FloorLevels

/-- **Constraints at the points `z_p`**, with values in `N_p`: the linear maps `L_p`, which vanish on the shift unless `z_p` is on a trivial cylinder. -/
structure PointCon (𝓁 : FloorLevels W I) (ι : Type) [Fintype ι] (P : Type) (N : P → Type) [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] where
  pt : P → X.S
  inj : Injective pt
  off : ∀ p, pt p ∉ W.pts
  anchor : ∀ p i, pt p ∉ 𝓁.Υ i
  L : ∀ p, (ℝ × (ι → ℝ)) →L[ℝ] N p
  inv : ∀ p, pt p ∉ 𝓁.cyl → L p (1, 0) = 0

namespace PointCon

variable {𝓁 : FloorLevels W I} {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] (𝒦 : PointCon 𝓁 ι P N)

/-- **The constraints of a section**: `L_p (ξ (z_p) - ℓ (ξ) (1, 0))`. -/
def conF (ξ : X.S → ℝ × (ι → ℝ)) (p : P) : N p := 𝒦.L p (ξ (𝒦.pt p) - (𝓁.lvl ξ (𝓁.fl (𝒦.pt p)), 0))

theorem conF_shiftF (w : I → ℝ) (p : P) : 𝒦.conF (𝓁.shiftF ι w) p = 0 := by
  rw [conF, 𝓁.lvl_shiftF]
  exact (congrArg (𝒦.L p) (sub_self _)).trans (map_zero _)

/-- **The correction on the trivial cylinders**: for `ξ' = ξ + ℓ (ξ) ∂_a` on the trivial cylinders the constraint is `L_p (ξ (z_p))`. -/
theorem conF_correct (ξ : X.S → ℝ × (ι → ℝ)) (p : P) : 𝒦.conF (ξ + 𝓁.cylF ι (𝓁.lvl ξ)) p = 𝒦.L p (ξ (𝒦.pt p)) := by
  rw [conF, 𝓁.lvl_add, 𝓁.lvl_cylF, add_zero, Pi.add_apply]
  by_cases h : 𝒦.pt p ∈ 𝓁.cyl
  · rw [𝓁.cylF_mem _ h, add_sub_cancel_right]
  · have e : ((𝓁.lvl ξ (𝓁.fl (𝒦.pt p)), 0) : ℝ × (ι → ℝ)) = 𝓁.lvl ξ (𝓁.fl (𝒦.pt p)) • ((1, 0) : ℝ × (ι → ℝ)) := Prod.ext (mul_one _).symm (smul_zero _).symm
    rw [𝓁.cylF_notMem _ h, add_zero, map_sub, e, map_smul, 𝒦.inv p h, smul_zero, sub_zero]

end PointCon

/-! ## 3. On the domain of the operator -/

section Domain

variable {B : W.EndBundle (ℝ × (ι → ℝ))} {A : X.S → ℝ × (ι → ℝ) →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)} {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] {ℓ : ℕ}
variable (m : ℕ) (hB : B.IsMatched) (Z : B.EndFields A C) (hℓ : 2 ≤ ℓ)

variable (C) in
/-- The domain `C × sec`. -/
abbrev Dom : Type := C × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m

/-- **The levels** on `C × sec`. -/
def FloorLevels.lev (𝓁 : FloorLevels W I) : Dom C m hB hℓ →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun i => ((𝓁.Υ i).card : ℝ)⁻¹ • ∑ x ∈ 𝓁.Υ i, .fst ℝ ℝ (ι → ℝ) ∘L fullEv m hB Z hℓ x

variable {m hB Z hℓ}

theorem FloorLevels.lev_apply (𝓁 : FloorLevels W I) (q : Dom C m hB hℓ) (i : I) : 𝓁.lev m hB Z hℓ q i = 𝓁.lvl (fun y => fullEv m hB Z hℓ y q) i := by
  change (((𝓁.Υ i).card : ℝ)⁻¹ • ∑ x ∈ 𝓁.Υ i, .fst ℝ ℝ (ι → ℝ) ∘L fullEv m hB Z hℓ x) q = _
  rw [_root_.smul_apply, ContinuousLinearMap.sum_apply]; rfl

theorem EndSystem.EndBundle.Reps.lev {𝓁 : FloorLevels W I} {q : Dom C m hB hℓ} {ξ : X.S → ℝ × (ι → ℝ)} (h : Reps m hB Z hℓ q ξ) (i : I) : 𝓁.lev m hB Z hℓ q i = 𝓁.lvl ξ i := by
  rw [𝓁.lev_apply]; exact 𝓁.lvl_congr fun x hx => h x (𝓁.off i x hx)

variable {𝓁 : FloorLevels W I} {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] (𝒦 : PointCon 𝓁 ι P N)

variable (m hB Z hℓ) in
/-- **The constraints** on `C × sec`. -/
def PointCon.con : Dom C m hB hℓ →L[ℝ] (∀ p, N p) := ContinuousLinearMap.pi fun p => 𝒦.L p ∘L (fullEv m hB Z hℓ (𝒦.pt p) - .inl ℝ ℝ (ι → ℝ) ∘L .proj (𝓁.fl (𝒦.pt p)) ∘L 𝓁.lev m hB Z hℓ)

theorem PointCon.con_apply (q : Dom C m hB hℓ) (p : P) : 𝒦.con m hB Z hℓ q p = 𝒦.L p (fullEv m hB Z hℓ (𝒦.pt p) q - (𝓁.lev m hB Z hℓ q (𝓁.fl (𝒦.pt p)), 0)) := rfl

theorem EndSystem.EndBundle.Reps.con {q : Dom C m hB hℓ} {ξ : X.S → ℝ × (ι → ℝ)} (h : Reps m hB Z hℓ q ξ) : 𝒦.con m hB Z hℓ q = 𝒦.conF ξ := funext fun p => by
  rw [𝒦.con_apply, h _ (𝒦.off p), h.lev]; rfl

/-- **The constraints are onto**, if every `L_p` is onto on the fibre of the bundle at `z_p`. -/
theorem PointCon.con_surjective_of (h : ∀ p n, ∃ w, B.P (𝒦.pt p) w = w ∧ 𝒦.L p w = n) : Surjective (𝒦.con m hB Z hℓ) := fun n => by
  classical
  choose w hw hw' using fun p => h p (n p)
  let S : P → Set X.S := fun p => (𝒦.pt '' {p' | p' ≠ p}) ∪ ⋃ i, (𝓁.Υ i : Set X.S)
  have hS : ∀ p, (S p)ᶜ ∈ 𝓝 (𝒦.pt p) := fun p => by
    refine (((toFinite _).image _).union (finite_iUnion fun i => (𝓁.Υ i).finite_toSet)).isClosed.isOpen_compl.mem_nhds ?_
    rintro (⟨p', h1, h2⟩ | h1)
    · exact h1 (𝒦.inj h2)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h1; exact 𝒦.anchor p i hi
  choose q hq hq' using fun p => exists_bump hB Z hℓ m (𝒦.off p) (hS p) (hw p)
  have e1 : ∀ p, fullEv m hB Z hℓ (𝒦.pt p) (∑ p', q p') = w p := fun p => by
    rw [map_sum, Finset.sum_eq_single p (fun p' _ h' => hq' p' _ fun h2 => h2 (Or.inl ⟨p, h'.symm, rfl⟩)) fun h' => absurd (Finset.mem_univ _) h', hq]
  have e2 : ∀ i, 𝓁.lev m hB Z hℓ (∑ p', q p') i = 0 := fun i => by
    rw [𝓁.lev_apply]
    refine 𝓁.lvl_const fun x hx => ?_
    rw [map_sum, Finset.sum_eq_zero fun p' _ => hq' p' x fun h2 => h2 (Or.inr (mem_iUnion.2 ⟨i, hx⟩))]; rfl
  refine ⟨∑ p, q p, funext fun p => ?_⟩
  rw [𝒦.con_apply, e1, e2]
  exact (congrArg (𝒦.L p) (sub_zero _)).trans (hw' p)

end Domain

/-! ## 4. The bundle of a map -/

section MapBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : Ambient J Φ} {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u)
  {𝓁 : FloorLevels W I} {P : Type} {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] (𝒦 : PointCon 𝓁 ι P N) {ℓ m : ℕ}

variable (Φ a u) in
/-- `T_{z_p}S → N_p`. -/
def PointCon.tan (p : P) : E2 →L[ℝ] N p := 𝒦.L p ∘L (X.d (ambMap Φ a u) (𝒦.pt p) : E2 →L[ℝ] ℝ × (ι → ℝ))

variable (Φ a u) in
/-- **The map is transversal to the constraints**: `T_{z_p}S → N_p` is an isomorphism for every `p`. -/
def PointCon.IsTransversal : Prop := ∀ p, Bijective (𝒦.tan Φ a u p)

variable [Fintype W.Γ]

include h in
/-- **The constraints are onto** `∏ N_p`, for a map which is transversal to them. -/
theorem PointCon.con_surjective [Fintype P] (ht : 𝒦.IsTransversal Φ a u) (Z : (mapBundle 𝒜 h).EndFields (mapTerm 𝒜 a u) (W.Γ → ℝ × ℝ)) (hℓ : 2 ≤ ℓ) : Surjective (𝒦.con m (isMatched_mapBundle 𝒜 h) Z hℓ) :=
  𝒦.con_surjective_of fun p n => by
    obtain ⟨v, hv⟩ := (ht p).2 n
    refine ⟨X.d (ambMap Φ a u) (𝒦.pt p) v, ?_, hv⟩
    have h1 := h.smooth _ (𝒦.off p)
    exact aP_d_ambMap 𝒜 (h1.1.mdifferentiableAt (by simp)) (h1.2.mdifferentiableAt (by simp)) v

variable [DecidableEq I] (hJ : IsHolAmb W 𝒜 a u) (D : PunctChoice W J a u) (hℓ : 2 ≤ ℓ)

include hJ in
/-- An open and closed family of components: representatives of the shifts, in the kernel of the operator. -/
theorem exists_shift_aux (S : I → Set X.S) (hS : ∀ i, IsClopen (S i)) (hp : ∀ i x y, s(x, y) ∈ W.D → (x ∈ S i ↔ y ∈ S i)) (ξ : (I → ℝ) →ₗ[ℝ] X.S → ℝ × (ι → ℝ)) (hξ : ∀ i, ξ (Pi.basisFun ℝ I i) = shiftOn ι (S i)) :
    ∃ s : (I → ℝ) →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ, (∀ w, Reps m (isMatched_mapBundle 𝒜 h) (D.fields 𝒜 h) hℓ (s w) (ξ w)) ∧
      ∀ w, (D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m (s w) = 0 := by
  obtain ⟨s, hs⟩ := exists_lift_reps (hB := isMatched_mapBundle 𝒜 h) (Z := D.fields 𝒜 h) (hℓ := hℓ) (m := m) ξ (Pi.basisFun ℝ I) fun i => by
    obtain ⟨q, -, hq⟩ := exists_reps_map 𝒜 h D (hasLimits_shiftOn 𝒜 h D (hS i) (hp i)) hℓ m
    exact ⟨q, by rw [hξ]; exact hq⟩
  refine ⟨s, hs, fun w => ?_⟩
  let T : (I → ℝ) →ₗ[ℝ] (mapBundle 𝒜 h).sp ℓ hℓ m := ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m ∘L s : (I → ℝ) →L[ℝ] _)
  have hT : T = 0 := (Pi.basisFun ℝ I).ext fun i => EndSystem.EndBundle.ev_inj (B := mapBundle 𝒜 h) fun y => by
    have h1 := (hs (Pi.basisFun ℝ I i)).crFull (isZeroOrder_mapTerm 𝒜 h) y
    rw [hξ, cr_shiftOn 𝒜 h hJ (hS i)] at h1
    exact h1.trans (by rw [LinearMap.zero_apply, map_zero]; rfl)
  exact congrArg (fun T : (I → ℝ) →ₗ[ℝ] (mapBundle 𝒜 h).sp ℓ hℓ m => T w) hT

include hJ in
variable (𝓁) (m) in
/-- **The shifts of the floors** are elements of the kernel of the operator. -/
theorem FloorLevels.exists_shift : ∃ s : (I → ℝ) →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ, (∀ w, Reps m (isMatched_mapBundle 𝒜 h) (D.fields 𝒜 h) hℓ (s w) (𝓁.shiftF ι w)) ∧
      ∀ w, (D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m (s w) = 0 :=
  exists_shift_aux h hJ D hℓ _ 𝓁.clopen (fun i x y hxy => by rw [mem_preimage, mem_preimage, 𝓁.pair x y hxy]) _ 𝓁.shiftF_single

include hJ in
variable (𝓁) (m) in
/-- **The shifts of the trivial cylinders** alone. -/
theorem FloorLevels.exists_cylShift : ∃ s : (I → ℝ) →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ, (∀ w, Reps m (isMatched_mapBundle 𝒜 h) (D.fields 𝒜 h) hℓ (s w) (𝓁.cylF ι w)) ∧
      ∀ w, (D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m (s w) = 0 :=
  exists_shift_aux h hJ D hℓ _ (fun i => (𝓁.clopen i).inter 𝓁.cyl_clopen) (fun i x y hxy => by rw [mem_inter_iff, mem_inter_iff, mem_preimage, mem_preimage, 𝓁.pair x y hxy, 𝓁.cyl_pair x y hxy]) _ 𝓁.cylF_single

end MapBundle

end SFT
