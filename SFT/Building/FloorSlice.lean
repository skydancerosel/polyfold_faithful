import SFT.Orbit.PolyfoldTools
import SFT.Orbit.OrbitProfile
import Polyfold.Chapter2.FibredProduct

/-!
# The division by `ℝ` on one floor, and the change of anchors at the corners

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 7 and 8 (anchor sets, the
space `Z³_{σ,Υ}` and Definition 8.4).  The source divides floor by floor by means of anchor sets.  Here is the general
statement: an M-polyfold `X` with an sc-smooth action of `ℝ` and an sc-smooth function `ℓ : X → ℝ` with `ℓ(c ∗ x) = ℓ(x) + c`.

## 1. Slices

* `IsHeight P ℓ`: `ℓ` is sc-smooth and `ℓ(c ∗ x) = ℓ(x) + c`; `IsScAction P`: the action is sc-smooth.
* `floorSlice ℓ = ℓ⁻¹(0)`, `toSlice ℓ x = (-ℓ(x)) ∗ x`.
* **`isSubMPolyfold_slice`**, `slicePolyfold`: the slice is a closed sub-M-polyfold, with the global retraction `toSlice`.
* **`isScDiffeoOn_sliceProd`**: `ℝ × ℓ⁻¹(0) → X`, `(c, x) ↦ c ∗ x`, is an sc-diffeomorphism; `sliceEquiv`: the slice is in
  bijection with the orbits of `ℝ`; `slicePolyfold_degIndex`: the degeneracy index of the slice is the one of `X`.
* **`isScDiffeoOn_slice_change`**: for two functions `ℓ`, `ℓ'` the slices are sc-diffeomorphic by `toSlice ℓ'`, with the
  inverse `toSlice ℓ`: the structure on `X/ℝ` does not depend on `ℓ`.
* `slice_equivariant`: a symmetry which commutes with `ℝ` and preserves `ℓ` acts on the slice.

## 2. The change of anchors at the corners

* `changeParam d r i`: the new parameter `r'_i`, with `r'_i = 0` for `r_i = 0` and `φ(r'_i) = φ(r_i) + d_i - d_{i-1}` for
  `r_i > 0`; `φ` is the exponential gluing profile.
* `changeParam_zero`, `expProfile_changeParam`, `changeParam_unique`; **`contDiffOn_changeParam`**: it is `C^∞` up to and
  including `r = 0`; `changeParam_changeParam`: the inverse has the same form, with `-d`.
* `floorShift r i j = φ(r_{i+1}) + ⋯ + φ(r_j)`; **`floorShift_changeParam`**: `s'_j = s_j + d_j - d_i`, so the shifted maps
  `s'_j ∗ ((-d_j) ∗ u_j) = (-d_i) ∗ (s_j ∗ u_j)` differ by one shift on the whole floor (`shift_changeParam`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped Manifold ContDiff
open Polyfold Polyfold.MPolyfold
open GWMemoir.Neck (expProfile)

noncomputable section

namespace SFT

/-- `ℝ` as an M-polyfold. -/
abbrev realPolyfold : MPolyfold ((ScBanach.const ℝ) 0) := scPolyfold (ScBanach.const ℝ)

instance : ParacompactSpace ((ScBanach.const ℝ) 0) := inferInstanceAs (ParacompactSpace ℝ)
instance : T2Space ((ScBanach.const ℝ) 0) := inferInstanceAs (T2Space ℝ)

/-! ## 1. Slices -/

section Slice

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [AddAction ℝ X] (P : MPolyfold X)

/-- The action `(c, x) ↦ c ∗ x` is sc-smooth. -/
def IsScAction : Prop :=
  haveI := realPolyfold.paracompactSpace_prod P
  (realPolyfold.prod P).IsScSmoothMap P (fun p : (ScBanach.const ℝ) 0 × X => (show ℝ from p.1) +ᵥ p.2)

/-- `ℓ` is an sc-smooth function with `ℓ(c ∗ x) = ℓ(x) + c`. -/
structure IsHeight (ℓ : X → ℝ) : Prop where
  smooth : P.IsScSmoothMap realPolyfold ℓ
  vadd : ∀ (c : ℝ) (x : X), ℓ (c +ᵥ x) = ℓ x + c

/-- The slice `ℓ = 0`. -/
def floorSlice (ℓ : X → ℝ) : Set X := {x | ℓ x = 0}

/-- `(-ℓ(x)) ∗ x`. -/
def toSlice (ℓ : X → ℝ) (x : X) : X := (-ℓ x) +ᵥ x

variable {P} {ℓ ℓ' : X → ℝ}

theorem IsHeight.toSlice_mem (h : IsHeight P ℓ) (x : X) : toSlice ℓ x ∈ floorSlice ℓ := by
  change ℓ (_ +ᵥ x) = 0
  rw [h.vadd, add_neg_cancel]

omit [TopologicalSpace X] [T2Space X] [ParacompactSpace X] in
theorem toSlice_of_mem {x : X} (hx : x ∈ floorSlice ℓ) : toSlice ℓ x = x := by
  rw [toSlice, show ℓ x = 0 from hx, neg_zero, zero_vadd]

theorem IsHeight.toSlice_vadd (h : IsHeight P ℓ) (c : ℝ) (x : X) : toSlice ℓ (c +ᵥ x) = toSlice ℓ x := by
  rw [toSlice, toSlice, h.vadd, vadd_vadd]
  congr 1
  ring

theorem toSlice_toSlice (h : IsHeight P ℓ) (ℓ' : X → ℝ) (x : X) : toSlice ℓ (toSlice ℓ' x) = toSlice ℓ x :=
  h.toSlice_vadd _ x

private theorem isScDomain_of_isOpen (E : ScBanach) {U : Set (E 0)} (hU : IsOpen U) : IsScDomain E U :=
  IsRelOpenInQuadrant.isScDomain (C := univ) ⟨isPartialQuadrant_univ E, U, hU, (inter_univ U).symm⟩

theorem isScSmoothMap_neg : realPolyfold.IsScSmoothMap realPolyfold (fun x : (ScBanach.const ℝ) 0 => (-x : ℝ)) :=
  isScSmoothOn_sc isOpen_univ (.of_contDiffOn_finiteDimensional (isScDomain_of_isOpen (ScBanach.const ℝ) isOpen_univ) contDiff_neg.contDiffOn)

/-- **`toSlice` is sc-smooth.** -/
theorem IsHeight.isScSmooth_toSlice (hA : IsScAction P) (h : IsHeight P ℓ) : P.IsScSmoothMap P (toSlice ℓ) :=
  haveI := realPolyfold.paracompactSpace_prod P
  IsScSmoothOn.comp hA (IsScSmoothOn.prodMk (IsScSmoothMap.comp isScSmoothMap_neg h.smooth) isScSmoothMap_id)
    (mapsTo_univ _ _)

/-- **The slice is a sub-M-polyfold**, with the retraction `x ↦ (-ℓ(x)) ∗ x` on all of `X`. -/
theorem isSubMPolyfold_slice (hA : IsScAction P) (h : IsHeight P ℓ) : P.IsSubMPolyfold (floorSlice ℓ) := fun a _ =>
  ⟨univ, isOpen_univ, mem_univ a, toSlice ℓ, mapsTo_univ _ _, h.isScSmooth_toSlice hA,
    fun x _ => toSlice_of_mem (h.toSlice_mem x), by
      rw [inter_univ, image_univ]
      exact Subset.antisymm (range_subset_iff.2 h.toSlice_mem) fun x hx => ⟨x, toSlice_of_mem hx⟩⟩

theorem IsHeight.isClosed_slice (h : IsHeight P ℓ) : IsClosed (floorSlice ℓ) :=
  isClosed_singleton.preimage (continuousOn_univ.1 h.smooth.continuousOn : Continuous (X := X) (Y := ℝ) ℓ)

theorem IsHeight.paracompactSpace_slice (h : IsHeight P ℓ) : ParacompactSpace (floorSlice ℓ) :=
  h.isClosed_slice.isClosedEmbedding_subtypeVal.paracompactSpace

/-- **The M-polyfold `ℓ⁻¹(0)`.** -/
def slicePolyfold (hA : IsScAction P) (h : IsHeight P ℓ) [ParacompactSpace (floorSlice ℓ)] : MPolyfold (floorSlice ℓ) :=
  subPolyfold (isSubMPolyfold_slice hA h)

theorem isScSmoothMap_slice_val (hA : IsScAction P) (h : IsHeight P ℓ) [ParacompactSpace (floorSlice ℓ)] :
    (slicePolyfold hA h).IsScSmoothMap P Subtype.val := subPolyfold_inclusion_isScSmooth (isSubMPolyfold_slice hA h)

/-- A map into the slice is sc-smooth if it is so as a map into `X`. -/
theorem isScSmoothOn_slice {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {S : MPolyfold Z}
    (hA : IsScAction P) (h : IsHeight P ℓ) [ParacompactSpace (floorSlice ℓ)] {f : Z → floorSlice ℓ} {U : Set Z}
    (hf : S.IsScSmoothOn P (fun z => (f z : X)) U) : S.IsScSmoothOn (slicePolyfold hA h) f U :=
  isScSmoothOn_subPolyfold_of_val (isSubMPolyfold_slice hA h) hf

/-- `x ↦ (-ℓ(x)) ∗ x` as a map into the slice. -/
def IsHeight.proj (h : IsHeight P ℓ) (x : X) : floorSlice ℓ := ⟨toSlice ℓ x, h.toSlice_mem x⟩

/-- **`ℝ × ℓ⁻¹(0) → X`, `(c, x) ↦ c ∗ x`, is an sc-diffeomorphism**, with the inverse `x ↦ (ℓ(x), (-ℓ(x)) ∗ x)`. -/
theorem isScDiffeoOn_sliceProd (hA : IsScAction P) (h : IsHeight P ℓ) [ParacompactSpace (floorSlice ℓ)]
    [ParacompactSpace ((ScBanach.const ℝ) 0 × floorSlice ℓ)] :
    (realPolyfold.prod (slicePolyfold hA h)).IsScDiffeoOn P
      (fun p : (ScBanach.const ℝ) 0 × floorSlice ℓ => (show ℝ from p.1) +ᵥ (p.2 : X))
      (fun x => ((ℓ x : ℝ), h.proj x)) univ univ where
  isScSmoothOn :=
    haveI := realPolyfold.paracompactSpace_prod P
    IsScSmoothOn.comp hA (IsScSmoothOn.prodMk (isScSmoothMap_fst _ _)
      (IsScSmoothMap.comp (isScSmoothMap_slice_val hA h) (isScSmoothMap_snd _ _))) (mapsTo_univ _ _)
  isScSmoothOn_inv := IsScSmoothOn.prodMk h.smooth (isScSmoothOn_slice hA h (h.isScSmooth_toSlice hA))
  mapsTo := mapsTo_univ _ _
  mapsTo_inv := mapsTo_univ _ _
  left_inv := by
    rintro ⟨c, x, hx⟩ -
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change ℓ ((show ℝ from c) +ᵥ x) = c
      rw [h.vadd, show ℓ x = 0 from hx, zero_add]
    · change toSlice ℓ ((show ℝ from c) +ᵥ x) = x
      rw [h.toSlice_vadd, toSlice_of_mem hx]
  right_inv x _ := by
    change ℓ x +ᵥ ((-ℓ x) +ᵥ x) = x
    rw [vadd_vadd, add_neg_cancel, zero_vadd]

/-- **The slice is in bijection with the orbits of `ℝ`.** -/
def sliceEquiv (h : IsHeight P ℓ) : floorSlice ℓ ≃ AddAction.orbitRel.Quotient ℝ X where
  toFun x := Quotient.mk _ x.1
  invFun := Quotient.lift h.proj (by
    rintro x y ⟨c, rfl⟩
    exact Subtype.ext (h.toSlice_vadd c y))
  left_inv x := Subtype.ext (toSlice_of_mem x.2)
  right_inv q := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact Quotient.sound ⟨-ℓ x, rfl⟩

/-- **Independence of the function `ℓ`**: `x ↦ (-ℓ'(x)) ∗ x` is an sc-diffeomorphism `ℓ⁻¹(0) → ℓ'⁻¹(0)`, with the inverse
`x ↦ (-ℓ(x)) ∗ x`. -/
theorem isScDiffeoOn_slice_change (hA : IsScAction P) (h : IsHeight P ℓ) (h' : IsHeight P ℓ') [ParacompactSpace (floorSlice ℓ)]
    [ParacompactSpace (floorSlice ℓ')] :
    (slicePolyfold hA h).IsScDiffeoOn (slicePolyfold hA h') (fun x => h'.proj x) (fun x => h.proj x) univ univ where
  isScSmoothOn := isScSmoothOn_slice hA h' (IsScSmoothMap.comp (g := toSlice ℓ') (f := Subtype.val)
    (h'.isScSmooth_toSlice hA) (isScSmoothMap_slice_val hA h))
  isScSmoothOn_inv :=
    isScSmoothOn_slice hA h (IsScSmoothMap.comp (g := toSlice ℓ) (f := Subtype.val)
      (h.isScSmooth_toSlice hA) (isScSmoothMap_slice_val hA h'))
  mapsTo := mapsTo_univ _ _
  mapsTo_inv := mapsTo_univ _ _
  left_inv x _ := Subtype.ext ((toSlice_toSlice h ℓ' x.1).trans (toSlice_of_mem x.2))
  right_inv x _ := Subtype.ext ((toSlice_toSlice h' ℓ x.1).trans (toSlice_of_mem x.2))

/-- The change of the slice commutes with the projection to the orbits. -/
theorem sliceEquiv_change (h : IsHeight P ℓ) (h' : IsHeight P ℓ') (x : floorSlice ℓ) :
    sliceEquiv h' (h'.proj x) = sliceEquiv h x := Quotient.sound ⟨-ℓ' x, rfl⟩

omit [TopologicalSpace X] [T2Space X] [ParacompactSpace X] in
/-- A symmetry which commutes with the action and preserves `ℓ` acts on the slice. -/
theorem slice_equivariant {g : X → X} (hg : ∀ (c : ℝ) x, g (c +ᵥ x) = c +ᵥ g x) (hℓ : ∀ x, ℓ (g x) = ℓ x) :
    MapsTo g (floorSlice ℓ) (floorSlice ℓ) ∧ ∀ x, g (toSlice ℓ x) = toSlice ℓ (g x) :=
  ⟨fun x hx => (hℓ x).trans hx, fun x => by rw [toSlice, toSlice, hg, hℓ]⟩

theorem realPolyfold_degIndex (c : (ScBanach.const ℝ) 0) : realPolyfold.degIndex c = 0 := by
  let T : ScIso (ScBanach.const ℝ) ((ScBanach.const (Fin 0 → ℝ)).prod (ScBanach.const ℝ)) :=
    { lvl := fun m => (ContinuousLinearEquiv.uniqueProd ℝ ((ScBanach.const ℝ) m) (Fin 0 → ℝ)).symm
      incl_comm := fun _ _ => Prod.ext (funext fun i => i.elim0) rfl }
  refine Nat.le_zero.1 ((realPolyfold.degIndex_le (isChart_scChart (ScBanach.const ℝ)) (mem_univ c)).trans (le_of_eq ?_))
  change degIndex (ScBanach.const ℝ) univ c = 0
  rw [degIndex_eq T (by ext x; simp [quadrant]) (mem_univ c)]
  simp [degIndexWith, quadrantDeg]

/-- **The degeneracy index of the slice is the one of `X`.** -/
theorem slicePolyfold_degIndex (hA : IsScAction P) (h : IsHeight P ℓ) [ParacompactSpace (floorSlice ℓ)] (x : floorSlice ℓ) :
    (slicePolyfold hA h).degIndex x = P.degIndex x := by
  refine le_antisymm (lemma_2_4_6 (isSubMPolyfold_slice hA h) x) ?_
  have : ParacompactSpace ((ScBanach.const ℝ) 0 × floorSlice ℓ) := realPolyfold.paracompactSpace_prod (slicePolyfold hA h)
  have h1 := proposition_2_4_4 (isScDiffeoOn_sliceProd hA h) (mem_univ (((0 : ℝ) : (ScBanach.const ℝ) 0), x))
  have h2 := degIndex_prod_le (P := realPolyfold) (Q := slicePolyfold hA h) ((0 : ℝ) : (ScBanach.const ℝ) 0) x
  rw [h1, realPolyfold_degIndex, zero_add] at h2
  have e : (show ℝ from ((0 : ℝ) : (ScBanach.const ℝ) 0)) +ᵥ (x : X) = x := zero_vadd ℝ (x : X)
  rwa [e] at h2

end Slice

/-! ## 2. The change of anchors at the corners -/

section Corner

variable {n : ℕ}

/-- The parameters after a change of the anchors: `r'_i = 0` if `r_i = 0`, and `φ(r'_i) = φ(r_i) + d_i - d_{i-1}` if `r_i > 0`. -/
def changeParam (d : Fin (n + 1) → ℝ) (r : Fin n → ℝ) (i : Fin n) : ℝ := orbitRho 1 (r i) (d i.succ - d i.castSucc)

/-- The open set of `(d, r)` on which the new parameters are defined; it contains all `(d, 0)`. -/
def changeDomain (n : ℕ) : Set ((Fin (n + 1) → ℝ) × (Fin n → ℝ)) :=
  {p | ∀ i, (p.2 i, p.1 i.succ - p.1 i.castSucc) ∈ rhoDomain 1}

theorem zero_mem_changeDomain (d : Fin (n + 1) → ℝ) : (d, 0) ∈ changeDomain n := fun _ => zero_mem_rhoDomain one_pos _

theorem isOpen_changeDomain (n : ℕ) : IsOpen (changeDomain n) := by
  rw [changeDomain, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => (isOpen_rhoDomain 1).preimage (by fun_prop)

theorem changeParam_zero (d : Fin (n + 1) → ℝ) {r : Fin n → ℝ} {i : Fin n} (h : r i = 0) : changeParam d r i = 0 := by
  rw [changeParam, h, orbitRho, zero_div]

variable {d : Fin (n + 1) → ℝ} {r : Fin n → ℝ}

theorem changeParam_pos (h : (d, r) ∈ changeDomain n) {i : Fin n} (hr : 0 < r i) : 0 < changeParam d r i :=
  orbitRho_pos hr (h i)

theorem changeParam_nonneg (h : (d, r) ∈ changeDomain n) {i : Fin n} (hr : 0 ≤ r i) : 0 ≤ changeParam d r i :=
  orbitRho_nonneg hr (h i)

theorem changeParam_eq_zero_iff (h : (d, r) ∈ changeDomain n) {i : Fin n} : changeParam d r i = 0 ↔ r i = 0 :=
  orbitRho_eq_zero_iff (h i)

/-- `φ(r'_i) = φ(r_i) + d_i - d_{i-1}`. -/
theorem expProfile_changeParam (h : (d, r) ∈ changeDomain n) {i : Fin n} (hr : 0 < r i) :
    expProfile (changeParam d r i) = expProfile (r i) + (d i.succ - d i.castSucc) := by
  rw [← orbitRho_spec one_pos hr (h i), one_mul, changeParam]

/-- The equation determines the new parameter. -/
theorem changeParam_unique {i : Fin n} (hr : 0 < r i) {s : ℝ} (hs : 0 < s)
    (h : expProfile s = expProfile (r i) + (d i.succ - d i.castSucc)) : s = changeParam d r i :=
  (eq_orbitRho one_pos hr hs (by rw [one_mul, h])).2

/-- **The change of the parameters is `C^∞`, in `(d, r)` jointly, up to and including `r = 0`.** -/
theorem contDiffOn_changeParam (n : ℕ) :
    ContDiffOn ℝ ∞ (fun p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) => changeParam p.1 p.2) (changeDomain n) := by
  rw [contDiffOn_pi]
  intro i
  have h : ContDiff ℝ ∞ fun p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) => (p.2 i, p.1 i.succ - p.1 i.castSucc) := by fun_prop
  exact (contDiffOn_orbitRho 1).comp h.contDiffOn fun p hp => hp i

/-- **The inverse has the same form**, with `-d`. -/
theorem changeParam_changeParam (h : (d, r) ∈ changeDomain n) (hr : ∀ i, 0 ≤ r i) :
    (-d, changeParam d r) ∈ changeDomain n ∧ changeParam (-d) (changeParam d r) = r := by
  have key : ∀ i, (changeParam d r i, (-d) i.succ - (-d) i.castSucc) ∈ rhoDomain 1 ∧
      changeParam (-d) (changeParam d r) i = r i := by
    intro i
    rcases (hr i).eq_or_lt with h0 | h0
    · rw [changeParam_zero _ (changeParam_zero d h0.symm), changeParam_zero d h0.symm, ← h0]
      exact ⟨zero_mem_rhoDomain one_pos _, rfl⟩
    · have h1 := orbitRho_inv one_pos h0 (h i)
      rw [one_div_one, div_one] at h1
      have e : (-d) i.succ - (-d) i.castSucc = -(d i.succ - d i.castSucc) := by simp only [Pi.neg_apply]; ring
      rw [e]
      refine ⟨h1.1, ?_⟩
      rw [changeParam, e]
      exact h1.2
  exact ⟨fun i => (key i).1, funext fun i => (key i).2⟩

/-- The shift `s_j = φ(r_{i+1}) + ⋯ + φ(r_j)` of the level `j` relative to the level `i`, `i ≤ j`. -/
def floorShift (r : Fin n → ℝ) (i j : Fin (n + 1)) : ℝ :=
  ∑ m : Fin n with i ≤ m.castSucc ∧ m.succ ≤ j, expProfile (r m)

/-- A telescoping sum. -/
theorem sum_succ_sub {i j : Fin (n + 1)} (hij : i ≤ j) (d : Fin (n + 1) → ℝ) :
    ∑ m : Fin n with i ≤ m.castSucc ∧ m.succ ≤ j, (d m.succ - d m.castSucc) = d j - d i := by
  induction j using Fin.induction with
  | zero =>
    obtain rfl : i = 0 := le_antisymm hij (Fin.zero_le i)
    rw [sub_self]
    refine Finset.sum_eq_zero fun m hm => ?_
    have := (Finset.mem_filter.1 hm).2.2
    exact absurd this (Fin.succ_pos m).not_ge
  | succ j ih =>
    rcases hij.eq_or_lt with rfl | h
    · rw [sub_self]
      refine Finset.sum_eq_zero fun m hm => ?_
      have := (Finset.mem_filter.1 hm).2
      exact absurd (this.1.trans_lt (Fin.castSucc_lt_succ)) (not_lt.2 this.2)
    · have h1 : i ≤ j.castSucc := Fin.le_castSucc_iff.2 h
      have h2 : (Finset.univ.filter fun m : Fin n => i ≤ m.castSucc ∧ m.succ ≤ j.succ) =
          insert j (Finset.univ.filter fun m : Fin n => i ≤ m.castSucc ∧ m.succ ≤ j.castSucc) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def, Fin.val_succ,
          Fin.val_castSucc, Fin.ext_iff] at h1 ⊢
        omega
      have h3 : j ∉ Finset.univ.filter fun m : Fin n => i ≤ m.castSucc ∧ m.succ ≤ j.castSucc := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
        omega
      rw [h2, Finset.sum_insert h3, ih h1]
      ring

/-- **On one floor of the glued building the shifts change by `d_j - d_i`**: `s'_j = s_j + d_j - d_i`, if all parameters
between the levels `i` and `j` are positive. -/
theorem floorShift_changeParam (h : (d, r) ∈ changeDomain n) {i j : Fin (n + 1)} (hij : i ≤ j)
    (hr : ∀ m : Fin n, i ≤ m.castSucc → m.succ ≤ j → 0 < r m) :
    floorShift (changeParam d r) i j = floorShift r i j + (d j - d i) := by
  rw [floorShift, floorShift, ← sum_succ_sub hij d, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hm
  exact expProfile_changeParam h (hr m h1 h2)

/-- `s'_j ∗ ((-d_j) ∗ u) = (-d_i) ∗ (s_j ∗ u)`: the shifted maps for the two anchor sets differ by one shift, which is the same
on the whole floor. -/
theorem shift_changeParam {X : Type*} [AddAction ℝ X] (h : (d, r) ∈ changeDomain n) {i j : Fin (n + 1)} (hij : i ≤ j)
    (hr : ∀ m : Fin n, i ≤ m.castSucc → m.succ ≤ j → 0 < r m) (u : X) :
    floorShift (changeParam d r) i j +ᵥ ((-d j) +ᵥ u) = (-d i) +ᵥ (floorShift r i j +ᵥ u) := by
  rw [floorShift_changeParam h hij hr, vadd_vadd, vadd_vadd]
  congr 1
  ring

/-- The change of the parameters along sc-smooth functions. -/
theorem isScSmoothOn_changeParam {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}
    {U : Set X} {q : X → (Fin (n + 1) → ℝ) × (Fin n → ℝ)}
    (hq : P.IsScSmoothOn (scPolyfold (ScBanach.const ((Fin (n + 1) → ℝ) × (Fin n → ℝ)))) q U)
    (hU : MapsTo q U (changeDomain n)) :
    P.IsScSmoothOn (scPolyfold (ScBanach.const (Fin n → ℝ))) (fun x => changeParam (q x).1 (q x).2) U :=
  IsScSmoothOn.comp (g := fun p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) => changeParam p.1 p.2)
    (isScSmoothOn_sc (isOpen_changeDomain n)
      (.of_contDiffOn_finiteDimensional (isScDomain_of_isOpen (ScBanach.const _) (isOpen_changeDomain n)) (contDiffOn_changeParam n))) hq hU

end Corner

end SFT
