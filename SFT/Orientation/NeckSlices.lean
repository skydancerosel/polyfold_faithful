import SFT.Orientation.NeckFloorExact
import SFT.Orientation.CondOnto
import SFT.Orientation.GluedConstraintOr

/-!
# The hypotheses on the two floors for the value of the gluing map

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The operator of a floor in the form for the gluing, `floorSurfOr_csts`, has the variables `(v, c, w, k)`: a variation of the domain, the constants at the free ends, a decaying section and the constants `k ∈ K` at the interface. The constraints and the levels are those of the floor, read in these variables.
Here the first two hypotheses of `IsGluing.map_stack_near` are proved for a chart centred at a building with two floors.

* `PointCon.exists_levels_con`: on the decaying sections of a floor the levels and the constraints are onto.
* `floorCut`: the constraints in the variables `(v, c, w, k)`, as in `floorSurfOr_csts`.
* **`ChartData.floorOp_common`**: on the elements of the slices with equal constants at the interface the operators of the two floors have the values of the linearization at the centre of the chart, without a compact term.
* **`ChartData.exists_neckSplit`**: the splittings `SliceSplit` by the common subspace exist, with the levels of the two floors and their constraints as complement.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT.Orientation

open SFT.Fredholm

section Abstract

variable {E₂ E₁ K F₂ F₁ V₂ V₁ N₂ N₁ X₂ X₁ L₂ L₁ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
variable {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {e₂ : (V₂ × (E₂ × K)) →L[ℝ] N₂} {e₁ : (V₁ × (E₁ × K)) →L[ℝ] N₁} {c₂ : ConstraintCut e₂ X₂} {c₁ : ConstraintCut e₁ X₁} {B₂ : V₂ →L[ℝ] F₂} {B₁ : V₁ →L[ℝ] F₁}
  (s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂) (s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁)

/-- The levels of a pair of sections are those of the two floors. -/
theorem levE_eq_of {f₂ : E₂ × K → ℝ} {f₁ : E₁ × K → ℝ} (h₂ : ∀ w, e₂ (0, w) = 0 → (s₂.toE (c₂.toE (0, w)).2).1 = f₂ w) (h₁ : ∀ w, e₁ (0, w) = 0 → (s₁.toE (c₁.toE (0, w)).2).1 = f₁ w) (m : (E₁ × E₂) × K) (hm : conE e₂ e₁ m = 0) :
    levE s₂ s₁ m = (f₂ (m.1.2, m.2), f₁ (m.1.1, m.2)) := Prod.ext (h₂ _ (congrArg Prod.fst hm)) (h₁ _ (congrArg Prod.snd hm))

variable {s₂ s₁} in
/-- The elements of the slices with equal constants, as elements of the floors. -/
theorem IsCommon.incl_eq {y : L₂ × L₁} (hy : IsCommon s₂ s₁ 0 0 y) : c₂.incl (s₂.incl y.1) = (0, ((twoSec s₂ s₁ 0 0 y).1.2, (twoSec s₂ s₁ 0 0 y).2)) ∧ c₁.incl (s₁.incl y.2) = (0, ((twoSec s₂ s₁ 0 0 y).1.1, (twoSec s₂ s₁ 0 0 y).2)) :=
  ⟨(upE_zero s₂ y).symm.trans hy.eqs.1.symm, (loE_zero s₁ y).symm.trans hy.eqs.2.symm⟩

end Abstract

end SFT.Orientation

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. One floor -/

section Floor

set_option maxHeartbeats 1600000

variable {X : NodedSurface} {W : EndSystem X} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (ho : HasOrbitEnds W J a u) (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  (p : W.Γ → Prop) [DecidablePred p]
  {I : Type} [Fintype I] {𝓁 : FloorLevels W I} {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] (𝒦 : PointCon 𝓁 ι P N)

/-- A decaying section, with the constants `0`. -/
theorem reps_zero_const (v : (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) : Reps m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (0, v) fun y => sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y v := fun y _ => by
  rw [fullEv_apply, map_zero]; exact add_zero _

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]

/-- **The levels and the constraints are onto on the decaying sections of a floor.** -/
theorem PointCon.exists_levels_con (ht : 𝒦.IsTransversal Φ a u) (r : I → ℝ) (c : ∀ p, N p) : ∃ v : (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m,
    𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (0, v) = r ∧ 𝒦.conV 𝒜 h D₀ hℓ m V (0, (0, v)) = c := by
  classical
  have h0 : ∀ z : P, ∃ w, (mapBundle 𝒜 h).P (𝒦.pt z) w = w ∧ 𝒦.L z w = c z := fun z => by
    obtain ⟨v, hv⟩ := (ht z).2 (c z)
    have h1 := h.smooth _ (𝒦.off z)
    exact ⟨X.d (ambMap Φ a u) (𝒦.pt z) v, aP_d_ambMap 𝒜 (h1.1.mdifferentiableAt (by simp)) (h1.2.mdifferentiableAt (by simp)) v, hv⟩
  choose w hw hwc using h0
  have h1 : ∀ (y : X.S) (s : ℝ), (mapBundle 𝒜 h).P y ((s, 0) : ℝ × (ι → ℝ)) = (s, 0) := fun y s => aP_one 𝒜 _ s
  let f : X.S → ℝ × (ι → ℝ) := fun y => if hy : ∃ z, 𝒦.pt z = y then w hy.choose + (r (𝓁.fl y), 0) else (r (𝓁.fl y), 0)
  have f1 : ∀ z, f (𝒦.pt z) = w z + (r (𝓁.fl (𝒦.pt z)), 0) := fun z => by
    have hy : ∃ z', 𝒦.pt z' = 𝒦.pt z := ⟨z, rfl⟩
    have e : f (𝒦.pt z) = w hy.choose + (r (𝓁.fl (𝒦.pt z)), 0) := dif_pos hy
    rw [e, 𝒦.inj hy.choose_spec]
  have f2 : ∀ i, ∀ x ∈ 𝓁.Υ i, f x = (r i, 0) := fun i x hx => by
    have e : f x = (r (𝓁.fl x), 0) := dif_neg fun ⟨z, hz⟩ => 𝒦.anchor z i (hz ▸ hx)
    rw [e, 𝓁.floor i x hx]
  have hf : ∀ y, (mapBundle 𝒜 h).P y (f y) = f y := fun y => by
    by_cases hy : ∃ z, 𝒦.pt z = y
    · obtain ⟨z, rfl⟩ := hy
      rw [f1, map_add, h1, hw]
    · have e : f y = (r (𝓁.fl y), 0) := dif_neg hy
      rw [e, h1]
  let C : Set X.S := range 𝒦.pt ∪ ⋃ i, (𝓁.Υ i : Set X.S)
  have : Finite C := ((finite_range 𝒦.pt).union (finite_iUnion fun i => (𝓁.Υ i).finite_toSet)).to_subtype
  obtain ⟨v, hv⟩ := exists_sec_values (B := mapBundle 𝒜 h) (mapTerm 𝒜 a u) (isMatched_mapBundle 𝒜 h) hℓ m (y := fun x : C => x.1) Subtype.val_injective (fun x => by
    rcases x.2 with ⟨z, hz⟩ | hx
    · rw [← hz]; exact 𝒦.off z
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx; exact 𝓁.off i _ hi) (w := fun x => f x.1) fun x => hf _
  have hr := reps_zero_const 𝒜 h D₀ hℓ m v
  have hl : 𝓁.lvl (fun y => sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y v) = r := funext fun i => 𝓁.lvl_const fun x hx => by
    rw [hv ⟨x, Or.inr (mem_iUnion.2 ⟨i, hx⟩)⟩, f2 i x hx]
  refine ⟨v, funext fun i => (hr.lev i).trans (congrFun hl i), (hr.con 𝒦).trans (funext fun z => ?_)⟩
  change 𝒦.L z (sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m (𝒦.pt z) v - (𝓁.lvl _ (𝓁.fl (𝒦.pt z)), 0)) = c z
  rw [hl, hv ⟨𝒦.pt z, Or.inl ⟨z, rfl⟩⟩, f1, add_sub_cancel_right, hwc]

variable {V} [DecidableEq I] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
  (T : (((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × ({y // p y} → ℝ × ℝ)) ≃L[ℝ] (((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × K))
  {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁)

/-- The constraints in the variables `(v, c, w, k)`. -/
def floorCon : ((V × ({x // ¬p x} → ℝ × ℝ)) × (((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × K)) →L[ℝ] (∀ p, N p) :=
  endCon (V := V) 𝒜 h D₀ hℓ m p 𝒦 ∘L (((ContinuousLinearEquiv.refl ℝ (V × ({x // ¬p x} → ℝ × ℝ))).prodCongr T).symm : _ →L[ℝ] _)

/-- **The space `{e = 0}` in the variables `(v, c, w, k)`**, as in `floorSurfOr_csts`. -/
def floorCut : ConstraintCut (floorCon (V := V) 𝒜 h D₀ hℓ m p 𝒦 T) X₁ :=
  (c.regroup (endSort 𝒜 h hℓ m p V) (endCon_sort 𝒜 h D₀ hℓ m p 𝒦)).regroup ((ContinuousLinearEquiv.refl ℝ (V × ({x // ¬p x} → ℝ × ℝ))).prodCongr T) (fun w => comp_symm_apply_self (endCon (V := V) 𝒜 h D₀ hℓ m p 𝒦) ((ContinuousLinearEquiv.refl ℝ (V × ({x // ¬p x} → ℝ × ℝ))).prodCongr T) w)

/-- The element of the floor for `(w, k)`, with the constants `0` at the free ends. -/
def floorElt (w : ((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × K) : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ := ((endSplit p).symm (0, (T.symm w).2), (T.symm w).1)

/-- The same as a linear map. -/
def floorEltL : (((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × K) →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ :=
  let t : (((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × K) →L[ℝ] (((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × ({y // p y} → ℝ × ℝ)) := T.symm
  let e : (({x // ¬p x} → ℝ × ℝ) × ({x // p x} → ℝ × ℝ)) →L[ℝ] (W.Γ → ℝ × ℝ) := (endSplit p).symm
  (e ∘L .inr ℝ ({x // ¬p x} → ℝ × ℝ) ({x // p x} → ℝ × ℝ) ∘L .snd ℝ _ _ ∘L t).prod (.fst ℝ _ _ ∘L t)

theorem floorEltL_apply (w : ((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × K) : floorEltL 𝒜 h hℓ m p T w = floorElt 𝒜 h hℓ m p T w := rfl

theorem floorCon_zero (w : ((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × K) : floorCon (V := V) 𝒜 h D₀ hℓ m p 𝒦 T (0, w) = 𝒦.conV 𝒜 h D₀ hℓ m V (0, floorElt 𝒜 h hℓ m p T w) := rfl

/-- An element of the floor without variations and with the constants `0` at the free ends. -/
theorem incl_of_floorCut {x : X₁} {w : ((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × K} (hx : (floorCut 𝒜 h D₀ hℓ m p 𝒦 T c).incl x = (0, w)) : c.incl x = (0, floorElt 𝒜 h hℓ m p T w) := by
  have h1 : endSort 𝒜 h hℓ m p V (c.incl x) = (0, T.symm w) := by
    refine (((ContinuousLinearEquiv.refl ℝ (V × ({x // ¬p x} → ℝ × ℝ))).prodCongr T).eq_symm_apply.2 hx).trans ?_
    exact Prod.ext rfl rfl
  exact ((endSort 𝒜 h hℓ m p V).eq_symm_apply.2 h1).trans rfl

variable {Z : Set X.S} {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V'] (𝒱 : DomainVar X.j Z V') (hW : W.pts ⊆ Z) (c' : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V') X₁)

/-- The first coordinate of the splitting is the level. -/
theorem floorSplit_fst (x : X₁) : ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c').toE x).1 = 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (c'.incl x).2 := rfl

/-- The elements of the slice are the elements with the levels `0`. -/
theorem floorSplit_toE_coe (y : LinearMap.ker (cutLevel c' (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ)) : (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c').toE y = (0, y) := by
  have h1 : (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c').incl y = y := by
    delta floorSplit cutSplit
    rw [ShiftSplit.ofLevel_incl]
  have h2 := (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c').toE_incl y
  rwa [h1] at h2

/-- **The level of a section which satisfies the constraints.** -/
theorem floorSplit_level {w : ((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × K} (hw : floorCon (V := V') 𝒜 h D₀ hℓ m p 𝒦 T (0, w) = 0) :
    ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c').toE ((floorCut 𝒜 h D₀ hℓ m p 𝒦 T c').toE (0, w)).2).1 = 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (floorElt 𝒜 h hℓ m p T w) := by
  have h1 := incl_of_floorCut 𝒜 h D₀ hℓ m p 𝒦 T c' ((floorCut 𝒜 h D₀ hℓ m p 𝒦 T c').incl_snd_toE hw)
  rw [floorSplit_fst, h1]

end Floor

attribute [local instance] fintypeFreeX

/-! ## 2. Two floors -/

namespace ChartData

set_option maxHeartbeats 1600000

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} [Fintype (endSystem δ X.hB).Γ] [∀ i, Fintype (X.floorPart.sys i).Γ] {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u}
  {ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u} {p : ∀ i, (X.floorPart.surf i).S}
  {𝒱 : DomainVar X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar} {hs : 𝒱.IsDivided X.floorPart}
  {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] {c : ConstraintCut ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₁}
  {X₂ X₃ : Type} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [CompleteSpace X₃] {c₂ : ConstraintCut (partConV 𝒜 h D₀ 𝒱 true) X₂} {c₁ : ConstraintCut (partConV 𝒜 h D₀ 𝒱 false) X₃}
  {pF : ∀ i, (X.floorPart.sys i).Γ → Prop} [∀ i, DecidablePred (pF i)] {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [∀ i, Unique {k // X.isUpper k = i}] [IsEmpty (FloorNode X.B)]
  -- the sections of the parts with the constants in `K`, and the operators in these variables
  {T : ∀ i, (PartSec 𝒜 h i × ({y // pF i y} → ℝ × ℝ)) ≃L[ℝ] (PartSec 𝒜 h i × K)} {R : ∀ i, FredholmOp (PartSec 𝒜 h i × K) (PartForm 𝒜 h i)}

variable (𝒱 D₀) in
/-- The space of the elements of a part with the constraints and the levels `0`. -/
abbrev PartKer (i : Bool) {X' : Type} [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] (c' : ConstraintCut (partConV 𝒜 h D₀ 𝒱 i) X') : Type :=
  CutPair.Ker c' ((X.floorLev.restr (𝒰 := X.floorPart) (ϖ := X.isUpper) X.mem_floorPart i).lev 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2))

variable (𝒱 D₀ T) in
/-- The constraints of a part in the variables `(v, c, w, k)`. -/
def partE (i : Bool) := floorCon (V := 𝒱.partV X.floorPart i) 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (pF i) (X.partCon 𝒜 i) (T i)

variable (T) in
/-- The space `{e = 0}` of a part in these variables. -/
def partCut (i : Bool) {X' : Type} [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] (c' : ConstraintCut (partConV 𝒜 h D₀ 𝒱 i) X') : ConstraintCut (partE D₀ 𝒱 T i) X' :=
  floorCut 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (pF i) (X.partCon 𝒜 i) (T i) c'

variable (D₀ T) in
/-- The level of a part, for a section with the constants `k` at the interface. -/
def partLevK (i : Bool) : (PartSec 𝒜 h i × K) →L[ℝ] ℝ := .proj default ∘L (X.floorLev.restr (𝒰 := X.floorPart) (ϖ := X.isUpper) X.mem_floorPart i).lev 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2) ∘L
  floorEltL 𝒜 (X.floorPart.restr_map h i) (le_refl 2) 0 (pF i) (T i)

theorem partLevK_apply (i : Bool) (w : PartSec 𝒜 h i × K) : partLevK D₀ T i w =
    (X.floorLev.restr (𝒰 := X.floorPart) (ϖ := X.isUpper) X.mem_floorPart i).lev 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2) (partElt (fun i => (T i).symm) i w) default := rfl

theorem partE_zero (i : Bool) (w : PartSec 𝒜 h i × K) : partE D₀ 𝒱 T i (0, w) = partConV 𝒜 h D₀ 𝒱 i (0, partElt (fun i => (T i).symm) i w) := rfl

/-- An element of a part without variations and with the constants `0` at the free ends. -/
theorem incl_of_partCut (i : Bool) {X' : Type} [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] (c' : ConstraintCut (partConV 𝒜 h D₀ 𝒱 i) X') {x : X'} {w : PartSec 𝒜 h i × K} (hx : (partCut T i c').incl x = (0, w)) : c'.incl x = (0, partElt (fun i => (T i).symm) i w) :=
  incl_of_floorCut 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (pF i) (X.partCon 𝒜 i) (T i) c' hx

/-- The level of a section on a part which satisfies the constraints. -/
theorem partSplit_level (i : Bool) {X' : Type} [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] (c' : ConstraintCut (partConV 𝒜 h D₀ 𝒱 i) X') {w : PartSec 𝒜 h i × K} (hw : partE D₀ 𝒱 T i (0, w) = 0) :
    ((partSplit ho p hs i c').toE ((partCut T i c').toE (0, w)).2).1 default = partLevK D₀ T i w :=
  congrFun (floorSplit_level 𝒜 (X.floorPart.restr_map h i) (X.floorPart.restr_ends ho i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (pF i) (X.partCon 𝒜 i) (T i) (partVar p hs i) (pts_part X.floorPart pts_subset_markedB i) c' hw) default

theorem partSplit_toE_coe (i : Bool) {X' : Type} [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] (c' : ConstraintCut (partConV 𝒜 h D₀ 𝒱 i) X') (y : PartKer D₀ 𝒱 i c') : (partSplit ho p hs i c').toE (y : X') = (0, y) :=
  floorSplit_toE_coe 𝒜 (X.floorPart.restr_map h i) (X.floorPart.restr_ends ho i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (X.partCon 𝒜 i) (partVar p hs i) (pts_part X.floorPart pts_subset_markedB i) c' y

/-- **The levels and the constraints of a part are onto**, on the decaying sections. -/
theorem exists_part_values (hT0 : ∀ i v, (T i).symm (v, 0) = (v, 0)) (i : Bool) (r : ℝ) (n) : ∃ v : PartSec 𝒜 h i, partLevK D₀ T i (v, 0) = r ∧ partE D₀ 𝒱 T i (0, (v, 0)) = n := by
  have ht : (X.partCon 𝒜 i).IsTransversal (emC X.L) (fun y => X.B.a (X.floorPart.val i y)) fun y => X.B.u (X.floorPart.val i y) := (X.pointCon 𝒜).isTransversal_restr 𝒜 h X.floorPart X.mem_floorPart (X.pointCon_isTransversal 𝒜 h) i
  obtain ⟨v, a, b⟩ := PointCon.exists_levels_con 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (X.partCon 𝒜 i) (𝒱.partV X.floorPart i) ht (fun _ => r) n
  have e : partElt (fun i => (T i).symm) i (v, (0 : K)) = (0, v) := by
    rw [partElt, hT0]; exact Prod.ext (map_zero (endSplit (pF i)).symm) rfl
  exact ⟨v, by rw [partLevK_apply, e, a], by rw [partE_zero, e]; exact b⟩

section Split

variable (T) in
/-- The levels of the two floors, of sections with the same constants at the interface. -/
def neckLevels : ((PartSec 𝒜 h false × PartSec 𝒜 h true) × K) →L[ℝ] (ℝ × ℝ) :=
  (partLevK D₀ T true ∘L (.snd ℝ (PartSec 𝒜 h false) (PartSec 𝒜 h true) ∘L .fst ℝ _ K).prod (.snd ℝ _ K)).prod (partLevK D₀ T false ∘L (.fst ℝ (PartSec 𝒜 h false) (PartSec 𝒜 h true) ∘L .fst ℝ _ K).prod (.snd ℝ _ K))

theorem neckLevels_apply (m : (PartSec 𝒜 h false × PartSec 𝒜 h true) × K) : neckLevels (D₀ := D₀) T m = (partLevK D₀ T true (m.1.2, m.2), partLevK D₀ T false (m.1.1, m.2)) := rfl

/-- **The levels and the constraints of the two floors are onto**, on the pairs of decaying sections. -/
theorem surjective_neckLevels (hT0 : ∀ i v, (T i).symm (v, 0) = (v, 0)) : Surjective ((neckLevels (D₀ := D₀) T).prod (conE (partE D₀ 𝒱 T true) (partE D₀ 𝒱 T false))) := by
  rintro ⟨⟨r₂, r₁⟩, ⟨n₂, n₁⟩⟩
  obtain ⟨v₂, a₂, b₂⟩ := exists_part_values (D₀ := D₀) (𝒱 := 𝒱) hT0 true r₂ n₂
  obtain ⟨v₁, a₁, b₁⟩ := exists_part_values (D₀ := D₀) (𝒱 := 𝒱) hT0 false r₁ n₁
  exact ⟨((v₁, v₂), 0), Prod.ext (Prod.ext a₂ a₁) (Prod.ext b₂ b₁)⟩

end Split

variable {B₂ : (𝒱.partV X.floorPart true × ({x // ¬pF true x} → ℝ × ℝ)) →L[ℝ] PartForm 𝒜 h true} {B₁ : (𝒱.partV X.floorPart false × ({x // ¬pF false x} → ℝ × ℝ)) →L[ℝ] PartForm 𝒜 h false}
  (s₂ : ShiftSplit ((partCut T true c₂).op B₂ (R true)) ℝ (PartKer D₀ 𝒱 true c₂)) (s₁ : ShiftSplit ((partCut T false c₁).op B₁ (R false)) ℝ (PartKer D₀ 𝒱 false c₁))
  (hs₂ : ∀ x, s₂.toE x = (((partSplit ho p hs true c₂).toE x).1 default, ((partSplit ho p hs true c₂).toE x).2)) (hs₁ : ∀ x, s₁.toE x = (((partSplit ho p hs false c₁).toE x).1 default, ((partSplit ho p hs false c₁).toE x).2))

include hs₂ hs₁ in
/-- The slices of the floors, included in the spaces with the constraints. -/
theorem neck_incl : (∀ y, s₂.incl y = (y : X₂)) ∧ ∀ y, s₁.incl y = (y : X₃) := by
  refine ⟨fun y => ?_, fun y => ?_⟩
  · have e := partSplit_toE_coe (ho := ho) (p := p) (hs := hs) true c₂ y
    refine (s₂.toE.symm_apply_eq).2 ((hs₂ y).trans ?_).symm
    exact congrArg (fun z => (z.1 default, z.2)) e
  · have e := partSplit_toE_coe (ho := ho) (p := p) (hs := hs) false c₁ y
    refine (s₁.toE.symm_apply_eq).2 ((hs₁ y).trans ?_).symm
    exact congrArg (fun z => (z.1 default, z.2)) e

include hs₂ hs₁ in
/-- **The levels of a pair of sections which satisfies the constraints.** -/
theorem neckLevels_eq (m : (PartSec 𝒜 h false × PartSec 𝒜 h true) × K) (hm : conE (partE D₀ 𝒱 T true) (partE D₀ 𝒱 T false) m = 0) : neckLevels (D₀ := D₀) T m = levE s₂ s₁ m :=
  (neckLevels_apply m).trans (levE_eq_of s₂ s₁ (f₂ := partLevK D₀ T true) (f₁ := partLevK D₀ T false) (fun _ hw => (congrArg Prod.fst (hs₂ _)).trans (partSplit_level (ho := ho) (p := p) (hs := hs) true c₂ hw)) (fun _ hw => (congrArg Prod.fst (hs₁ _)).trans (partSplit_level (ho := ho) (p := p) (hs := hs) false c₁ hw)) m hm).symm

include hs₂ hs₁ in
/-- **The splittings by the common subspace exist** at a building with two floors, for every isomorphism `s` of the variables of the chart. The complement in the sections of the floors is given by the levels and the constraints. -/
theorem exists_neckSplit (hT0 : ∀ i v, (T i).symm (v, 0) = (v, 0)) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] (s : E' ≃L[ℝ] (ℝ × (PartKer D₀ 𝒱 true c₂ × PartKer D₀ 𝒱 false c₁))) :
    ∃ (d : ℕ) (𝔰 : SliceSplit s₂ s₁ s (LinearMap.ker ((neckLevels (D₀ := D₀) T).prod (conE (partE D₀ 𝒱 T true) (partE D₀ 𝒱 T false))).toLinearMap) (Fin d → ℝ)), ∀ m, (𝔰.e' m).2 = (neckLevels (D₀ := D₀) T m, conE (partE D₀ 𝒱 T true) (partE D₀ 𝒱 T false) m) :=
  exists_sliceSplit s₂ s₁ s (neckLevels (D₀ := D₀) T) (neckLevels_eq s₂ s₁ hs₂ hs₁) (surjective_neckLevels hT0)

/-! ## 3. The common elements -/

include hs₂ hs₁ in
/-- **The elements of the floors for a pair of sections with equal constants at the interface.** -/
theorem elts_of_common {y : PartKer D₀ 𝒱 true c₂ × PartKer D₀ 𝒱 false c₁} (hy : IsCommon s₂ s₁ 0 0 y) :
    c₂.incl (y.1 : X₂) = (0, partElt (fun i => (T i).symm) true ((twoSec s₂ s₁ 0 0 y).1.2, (twoSec s₂ s₁ 0 0 y).2)) ∧ c₁.incl (y.2 : X₃) = (0, partElt (fun i => (T i).symm) false ((twoSec s₂ s₁ 0 0 y).1.1, (twoSec s₂ s₁ 0 0 y).2)) := by
  obtain ⟨i₂, i₁⟩ := neck_incl s₂ s₁ hs₂ hs₁
  have k := hy.incl_eq
  exact ⟨incl_of_partCut true c₂ ((congrArg (partCut T true c₂).incl (i₂ y.1)).symm.trans k.1), incl_of_partCut false c₁ ((congrArg (partCut T false c₁).incl (i₁ y.2)).symm.trans k.2)⟩

section Value

variable {hD : CutVanishes D₀ X.condPts} {ht : X.B.top = 1} {N : (KSrc X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0} {hN : ∀ q, N (N q) = 0} (hNp : ∀ q, (N q).1.1 = 0 ∧ (N q).2 = 0 ∧ SecSp.par (secO (N q)) = 0)
  {C : SecCoord X 𝒜 h} (hNd : ∀ q, ∀ y ∉ (endSystem δ X.hB).pts, dTot C (kcen X 𝒜 h) y q = fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y (X.lamOp 𝒜 h (q + N q)).2)
  (hR : ∀ i v, (floorExt 𝒜 (X.floorPart.restr_map h i) (X.floorPart.restr_ends ho i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (pF i)).1 ((T i).symm v) = (R i).1 v)
  (hpF : ∀ i (y : (X.floorPart.sys i).Γ), pF i y ↔ X.floorPart.val i y.1 ∉ X.B.neg ∪ X.B.pos) (ζK : K ≃L[ℝ] (IfacePair X.B → ℝ × ℝ))
  (hζ₂ : ∀ v z (y : {y // pF true y}), X.floorPart.val true y.1.1 = z.1.2 → ζK v.2 z = ((((T true).symm v).2 y).1, (((T true).symm v).2 y).2 * (X.floorPart.choice D₀ true y.1).A))
  (hζ₁ : ∀ v z (y : {y // pF false y}), X.floorPart.val false y.1.1 = z.1.1 → ζK v.2 z = ((((T false).symm v).2 y).1, (((T false).symm v).2 y).2 * (X.floorPart.choice D₀ false y.1).A))

/-- The pair of sections on the two parts. -/
def twoPart (w : (PartSec 𝒜 h false × PartSec 𝒜 h true) × K) : ∀ i, PartSec 𝒜 h i × K
  | true => (w.1.2, w.2)
  | false => (w.1.1, w.2)

include hs₂ hs₁ hNp hpF hζ₂ hζ₁ in
/-- **The direction at the building which belongs to a pair of sections with equal constants** has equal constants at the interface and changes neither the gluing parameter nor the domain. -/
theorem isEq_common {y : PartKer D₀ 𝒱 true c₂ × PartKer D₀ 𝒱 false c₁} (hy : IsCommon s₂ s₁ 0 0 y) : IsEq (((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)).symm (0, y)) :=
  isEq_of_common (fun i => (T i).symm) (((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)).apply_symm_apply (0, y)) (w := twoPart (twoSec s₂ s₁ 0 0 y)) (elts_of_common s₂ s₁ hs₂ hs₁ hy).1 (elts_of_common s₂ s₁ hs₂ hs₁ hy).2 hNp hpF ζK rfl hζ₂ hζ₁

include hs₂ hs₁ hNp hNd in
/-- **The field of this direction** on a part is the field of the section on this part. -/
theorem dTot_common {y : PartKer D₀ 𝒱 true c₂ × PartKer D₀ 𝒱 false c₁} (hy : IsCommon s₂ s₁ 0 0 y) (i : Bool) {z : (X.floorPart.surf i).S} (hz : z ∉ (X.floorPart.sys i).pts) :
    dTot C (kcen X 𝒜 h) (X.floorPart.val i z) (((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)).symm (0, y)) = fullEv 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2) z (partElt (fun i => (T i).symm) i (twoPart (twoSec s₂ s₁ 0 0 y) i)) :=
  dTot_of_common (fun i => (T i).symm) (((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)).apply_symm_apply (0, y)) (w := twoPart (twoSec s₂ s₁ 0 0 y)) (elts_of_common s₂ s₁ hs₂ hs₁ hy).1 (elts_of_common s₂ s₁ hs₂ hs₁ hy).2 hNp hNd i hz

include hs₂ hs₁ hNp hNd hR hpF hζ₂ hζ₁ in
/-- **At the building the operators agree on the common subspace**: the hypothesis `hT` of `IsGluing.map_stack_near`. -/
theorem floorOp_common {Fc : FibreChange C} {D : X.CRData} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰) {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (D₁ : X.FormData)
    (hf : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trU Fch.r) fun q => f (kcen X 𝒜 h + q)) (hfs : ∀ p ∈ Fch.r.retract, f p = Fc.A (C.fwd (inclK p)) (D.s (C.fwd (inclK p)))) {y : PartKer D₀ 𝒱 true c₂ × PartKer D₀ 𝒱 false c₁} (hy : IsCommon s₂ s₁ 0 0 y) :
    (matchOp (R false) (R true)).1 (twoSec s₂ s₁ 0 0 y) = valE (twoFloorsF 𝒜 h) (Fch.floorOp (cxData D₁ 𝒜) f 0 (((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)).symm (0, y))) :=
  (floorOp_of_common (fun i => (T i).symm) (((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)).apply_symm_apply (0, y)) (w := twoPart (twoSec s₂ s₁ 0 0 y)) (elts_of_common s₂ s₁ hs₂ hs₁ hy).1 (elts_of_common s₂ s₁ hs₂ hs₁ hy).2 hNp (T := R) hR hpF ζK rfl hζ₂ hζ₁ hNd Fch D₁ hf hfs).symm

end Value

end ChartData

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["floorCon", "floorCut", "floorElt", "floorEltL", "floorEltL_apply", "floorCon_zero", "incl_of_floorCut", "floorSplit_fst", "floorSplit_toE_coe", "floorSplit_level", "PartKer", "partE", "partCut", "partLevK", "partLevK_apply", "partE_zero", "incl_of_partCut", "partSplit_level", "partSplit_toE_coe", "exists_part_values", "levE_eq_of", "incl_eq", "neckLevels", "neckLevels_apply", "surjective_neckLevels", "neck_incl", "neckLevels_eq", "exists_neckSplit", "elts_of_common", "twoPart", "isEq_common", "dTot_common", "floorOp_common"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
