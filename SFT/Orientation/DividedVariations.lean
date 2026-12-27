import SFT.Orientation.MapUnion
import SFT.Orientation.ColumnChange
import SFT.Orientation.FloorKodaira
import SFT.Building.SplitDeformation

/-!
# Variations of the domain with support in the parts of a surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let the surface be divided into open and closed parts `U_i`, and let `v ↦ A_v` be a space of variations of the domain, that is `V ≅ H¹(S, j, Z)`.

* `EndSystem.Partition.cutΩ`: the multiplication of forms with the characteristic function of a part; it is defined on `H¹`.
* `DomainVar.IsDivided`: every variation can be cut off to a part. **`DomainVar.partE`**: then `V` is the product of the spaces `V_i` of the variations with support in the parts.
* **`DomainVar.exists_divided`**: for any `A` there is a space of variations with the same parameters `V` and the same classes in `H¹` which is divided. So only the forms are changed, by `∂̄` of vector fields, and the operators with variations change by a compact operator.
* `DomainVar.even_finrank`: the dimension of `V` is even.
* `Orientation.near_slice`: the operators on the slices of the shifts for two choices of the forms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

variable {X : NodedSurface} {W : EndSystem X} {I : Type} [Fintype I] (𝒰 : W.Partition I) {Z : Set X.S}

/-! ## 1. Forms on a part -/

namespace EndSystem.Partition

open Classical in
/-- **The multiplication with the characteristic function of the part `i`.** -/
def cutΩ (i : I) : Omega01 X.j →ₗ[ℝ] Omega01 X.j where
  toFun A := Omega01.mk (fun x => if x ∈ 𝒰.U i then A.val x else (0 : Omega01 X.j).val x)
    (fun x => by
      by_cases hx : x ∈ 𝒰.U i
      · exact smoothField_congr A.smooth (Filter.mem_of_superset ((𝒰.U i).isOpen.mem_nhds hx) fun y hy => if_pos hy)
      · exact smoothField_congr (0 : Omega01 X.j).smooth (Filter.mem_of_superset ((𝒰.closed i).isOpen_compl.mem_nhds hx) fun y hy => if_neg hy))
    fun x v => by
      by_cases hx : x ∈ 𝒰.U i
      · simp only [if_pos hx]; exact A.anti x v
      · simp only [if_neg hx]; exact (0 : Omega01 X.j).anti x v
  map_add' A B := Omega01.ext fun x v => by
    rw [Omega01.add_apply]
    change (if x ∈ 𝒰.U i then (A + B).val x else (0 : Omega01 X.j).val x) v = (if x ∈ 𝒰.U i then A.val x else (0 : Omega01 X.j).val x) v + (if x ∈ 𝒰.U i then B.val x else (0 : Omega01 X.j).val x) v
    split_ifs
    · exact Omega01.add_apply A B x v
    · exact (add_zero _).symm
  map_smul' r A := Omega01.ext fun x v => by
    refine Eq.trans ?_ (congrArg (fun f : X.S → E2 →L[ℝ] E2 => f x v) (DomainVar.val_smul r _)).symm
    change (if x ∈ 𝒰.U i then (r • A).val x else (0 : Omega01 X.j).val x) v = (r • (if x ∈ 𝒰.U i then A.val x else (0 : Omega01 X.j).val x)) v
    split_ifs
    · rw [DomainVar.val_smul]; rfl
    · exact (smul_zero r).symm

theorem cutΩ_of_mem {i : I} (A : Omega01 X.j) {x : X.S} (hx : x ∈ 𝒰.U i) : (𝒰.cutΩ i A).val x = A.val x := by
  classical exact if_pos hx

theorem cutΩ_of_notMem {i : I} (A : Omega01 X.j) {x : X.S} (hx : x ∉ 𝒰.U i) : (𝒰.cutΩ i A).val x = 0 := by
  classical exact if_neg hx

/-- **It is defined on `H¹`.** -/
theorem cutΩ_mem (i : I) {A : Omega01 X.j} (hA : A ∈ imDbar X.j Z) : 𝒰.cutΩ i A ∈ imDbar X.j Z := by
  classical
  obtain ⟨ξ, hξ, h⟩ := hA
  have h1 : ∀ {x}, x ∈ 𝒰.U i → (fun x => if x ∈ 𝒰.U i then ξ x else 0) =ᶠ[𝓝 x] ξ := fun hx => Filter.mem_of_superset ((𝒰.U i).isOpen.mem_nhds hx) fun y hy => if_pos hy
  have h2 : ∀ {x}, x ∉ 𝒰.U i → (fun x => if x ∈ 𝒰.U i then ξ x else 0) =ᶠ[𝓝 x] fun _ => 0 := fun hx => Filter.mem_of_superset ((𝒰.closed i).isOpen_compl.mem_nhds hx) fun y hy => if_neg hy
  refine ⟨fun x => if x ∈ 𝒰.U i then ξ x else 0, ⟨fun x => ?_, fun x hx => ?_⟩, fun φ hφ x hx v => ?_⟩
  · by_cases hx : x ∈ 𝒰.U i
    · exact (hξ.1 x).congr_of_eventuallyEq ((h1 hx).mono fun y hy => by simp only [hy])
    · exact (smoothVectorField_zero x).congr_of_eventuallyEq ((h2 hx).mono fun y hy => by simp only [hy])
  · change (if x ∈ 𝒰.U i then ξ x else 0) = 0
    rw [hξ.2 x hx, ite_self]
  · by_cases hxU : x ∈ 𝒰.U i
    · have h3 : readVF φ (fun x => if x ∈ 𝒰.U i then ξ x else 0) =ᶠ[𝓝 x] readVF φ ξ := (h1 hxU).mono fun y hy => congrArg (dC φ y) hy
      rw [dC_congr h3, 𝒰.cutΩ_of_mem A hxU]
      exact h φ hφ x hx v
    · have h3 : readVF φ (fun x => if x ∈ 𝒰.U i then ξ x else 0) =ᶠ[𝓝 x] readVF φ fun _ => 0 := (h2 hxU).mono fun y hy => congrArg (dC φ y) hy
      rw [dC_congr h3, 𝒰.cutΩ_of_notMem A hxU]
      exact isDbar_zero φ hφ x hx v

theorem ext_val {A B : Omega01 X.j} (h : ∀ x, A.val x = B.val x) : A = B := Omega01.ext fun x v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (h x)

theorem cutΩ_self (i : I) (A : Omega01 X.j) : 𝒰.cutΩ i (𝒰.cutΩ i A) = 𝒰.cutΩ i A := ext_val fun x => by
  by_cases hx : x ∈ 𝒰.U i
  · rw [𝒰.cutΩ_of_mem _ hx]
  · rw [𝒰.cutΩ_of_notMem _ hx, 𝒰.cutΩ_of_notMem _ hx]

theorem cutΩ_ne {i j : I} (hij : j ≠ i) (A : Omega01 X.j) : 𝒰.cutΩ j (𝒰.cutΩ i A) = 0 := ext_val fun x => by
  by_cases hx : x ∈ 𝒰.U j
  · rw [𝒰.cutΩ_of_mem _ hx, 𝒰.cutΩ_of_notMem _ fun h => hij ((𝒰.cover x).unique hx h)]; rfl
  · rw [𝒰.cutΩ_of_notMem _ hx]; rfl

end EndSystem.Partition

/-! ## 2. Divided spaces of variations -/

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (𝒱 : DomainVar X.j Z V)

/-- The value of a form at a point. -/
def valΩ (x : X.S) : Omega01 X.j →ₗ[ℝ] (E2 →L[ℝ] E2) where
  toFun A := A.val x
  map_add' A B := ContinuousLinearMap.ext fun v => Omega01.add_apply A B x v
  map_smul' r A := by rw [DomainVar.val_smul]; rfl

theorem valΩ_apply (x : X.S) (A : Omega01 X.j) : valΩ x A = A.val x := rfl

theorem mk_eq_iff {A B : Omega01 X.j} : General.H1.mk X.j Z A = General.H1.mk X.j Z B ↔ A - B ∈ imDbar X.j Z := Submodule.Quotient.eq _

/-- A sum of forms cut off to the parts. -/
theorem val_sum_cutΩ (A : I → Omega01 X.j) {i : I} {x : X.S} (hx : x ∈ 𝒰.U i) : (∑ j, 𝒰.cutΩ j (A j)).val x = (A i).val x := by
  classical
  rw [← valΩ_apply, map_sum, Finset.sum_eq_single i]
  · exact 𝒰.cutΩ_of_mem _ hx
  · intro j _ hj
    exact 𝒰.cutΩ_of_notMem _ fun h => hj ((𝒰.cover x).unique h hx)
  · exact fun h => absurd (Finset.mem_univ i) h

namespace DomainVar

include 𝒱 in
omit [Fintype I] in
/-- The space of the variations has even dimension. -/
theorem even_finrank : Even (finrank ℝ V) := by
  rw [𝒱.finrank_eq, finrank_real_of_complex]; exact even_two_mul _

theorem eq_of_val {v w : V} (h : ∀ x, (𝒱.A v).val x = (𝒱.A w).val x) : v = w :=
  𝒱.bij.1 (congrArg (General.H1.mk X.j Z) (EndSystem.Partition.ext_val h))

/-- **The variations which vanish off the part `i`.** -/
def partV (i : I) : Submodule ℝ V := ⨅ x : {x // x ∉ 𝒰.U i}, LinearMap.ker (valΩ x.1 ∘ₗ 𝒱.A)

theorem mem_partV {i : I} {v : V} : v ∈ 𝒱.partV 𝒰 i ↔ ∀ x ∉ 𝒰.U i, (𝒱.A v).val x = 0 := by
  simp only [partV, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]; rfl

/-- **Every variation can be cut off to a part.** -/
def IsDivided : Prop := ∀ v i, ∃ w ∈ 𝒱.partV 𝒰 i, ∀ x ∈ 𝒰.U i, (𝒱.A w).val x = (𝒱.A v).val x

/-- The sum of variations with support in the parts. -/
def partSum : (∀ i, 𝒱.partV 𝒰 i) →ₗ[ℝ] V := ∑ i, (𝒱.partV 𝒰 i).subtype ∘ₗ LinearMap.proj i

theorem partSum_val (v : ∀ i, 𝒱.partV 𝒰 i) (i : I) {x : X.S} (hx : x ∈ 𝒰.U i) : (𝒱.A (𝒱.partSum 𝒰 v)).val x = (𝒱.A (v i : V)).val x := by
  classical
  have e : 𝒱.partSum 𝒰 v = ∑ j, (v j : V) := by rw [partSum, LinearMap.sum_apply]; rfl
  rw [← valΩ_apply, e, map_sum, map_sum, Finset.sum_eq_single i]
  · rfl
  · intro j _ hj
    exact (𝒱.mem_partV 𝒰).1 (v j).2 x fun h => hj ((𝒰.cover x).unique h hx)
  · exact fun h => absurd (Finset.mem_univ i) h

variable {𝒰 𝒱}

theorem IsDivided.bijective (hd : 𝒱.IsDivided 𝒰) : Bijective (𝒱.partSum 𝒰) := by
  constructor
  · intro v w h
    refine funext fun i => Subtype.ext (𝒱.eq_of_val fun x => ?_)
    by_cases hx : x ∈ 𝒰.U i
    · rw [← 𝒱.partSum_val 𝒰 v i hx, ← 𝒱.partSum_val 𝒰 w i hx, h]
    · rw [(𝒱.mem_partV 𝒰).1 (v i).2 x hx, (𝒱.mem_partV 𝒰).1 (w i).2 x hx]
  · intro v
    choose w hw hw' using fun i => hd v i
    refine ⟨fun i => ⟨w i, hw i⟩, 𝒱.eq_of_val fun x => ?_⟩
    obtain ⟨i, hi, -⟩ := 𝒰.cover x
    exact (𝒱.partSum_val 𝒰 _ i hi).trans (hw' i x hi)

/-- **The variations are the product of the variations with support in the parts.** -/
def partE (hd : 𝒱.IsDivided 𝒰) : (∀ i, 𝒱.partV 𝒰 i) ≃L[ℝ] V := (LinearEquiv.ofBijective (𝒱.partSum 𝒰) hd.bijective).toContinuousLinearEquiv

theorem partE_val [DecidableEq I] (hd : 𝒱.IsDivided 𝒰) (v : ∀ i, 𝒱.partV 𝒰 i) (i : I) (y : (𝒰.surf i).S) : (𝒱.A (partE hd v)).val (𝒰.val i y) = (𝒱.A (partE hd (Pi.single i (v i)))).val (𝒰.val i y) := by
  refine (𝒱.partSum_val 𝒰 v i (NodedSurface.pval_mem y)).trans (Eq.symm ((𝒱.partSum_val 𝒰 (Pi.single i (v i)) i (NodedSurface.pval_mem y)).trans ?_))
  rw [Pi.single_eq_same]

variable (𝒰 𝒱)

/-- The parameter `P_i v` whose class is the one of `A_v` cut off to the part `i`. -/
def cutV (i : I) : V →ₗ[ℝ] V := (𝒱.cls.symm : General.H1 X.j Z →ₗ[ℝ] V) ∘ₗ ((imDbar X.j Z).mkQ.restrictScalars ℝ) ∘ₗ 𝒰.cutΩ i ∘ₗ 𝒱.A

theorem mk_cutV (i : I) (v : V) : General.H1.mk X.j Z (𝒱.A (𝒱.cutV 𝒰 i v)) = General.H1.mk X.j Z (𝒰.cutΩ i (𝒱.A v)) := 𝒱.cls.apply_symm_apply _

/-- The class of `A_{P_i v}` cut off to a part. -/
theorem mk_cutΩ_cutV (i j : I) (v : V) : General.H1.mk X.j Z (𝒰.cutΩ j (𝒱.A (𝒱.cutV 𝒰 i v))) = General.H1.mk X.j Z (𝒰.cutΩ j (𝒰.cutΩ i (𝒱.A v))) := by
  rw [mk_eq_iff, ← map_sub]; exact 𝒰.cutΩ_mem j (mk_eq_iff.1 (𝒱.mk_cutV 𝒰 i v))

theorem cutV_self (i : I) (v : V) : 𝒱.cutV 𝒰 i (𝒱.cutV 𝒰 i v) = 𝒱.cutV 𝒰 i v := 𝒱.bij.1 (by
  change General.H1.mk X.j Z _ = General.H1.mk X.j Z _
  rw [mk_cutV, mk_cutΩ_cutV, 𝒰.cutΩ_self, mk_cutV])

theorem cutV_ne {i j : I} (hij : j ≠ i) (v : V) : 𝒱.cutV 𝒰 j (𝒱.cutV 𝒰 i v) = 0 := 𝒱.bij.1 (by
  change General.H1.mk X.j Z _ = General.H1.mk X.j Z _
  rw [mk_cutV, mk_cutΩ_cutV, 𝒰.cutΩ_ne hij, map_zero])

/-- **A divided space of variations with the same parameters and the same classes in `H¹`**: `Ã_v = ∑ 1_{U_i} A_{P_i v}`. -/
theorem exists_divided : ∃ 𝒱' : DomainVar X.j Z V, 𝒱'.IsDivided 𝒰 ∧ ∀ v, General.H1.mk X.j Z (𝒱'.A v) = General.H1.mk X.j Z (𝒱.A v) := by
  let A' : V →ₗ[ℝ] Omega01 X.j := ∑ i, 𝒰.cutΩ i ∘ₗ 𝒱.A ∘ₗ 𝒱.cutV 𝒰 i
  have hA : ∀ v, A' v = ∑ i, 𝒰.cutΩ i (𝒱.A (𝒱.cutV 𝒰 i v)) := fun v => by
    simp only [A', LinearMap.sum_apply]; rfl
  have hval : ∀ v {i x}, x ∈ 𝒰.U i → (A' v).val x = (𝒱.A (𝒱.cutV 𝒰 i v)).val x := fun v i x hx => by
    rw [hA]; exact val_sum_cutΩ 𝒰 (fun i => 𝒱.A (𝒱.cutV 𝒰 i v)) hx
  have hcl : ∀ v, General.H1.mk X.j Z (A' v) = General.H1.mk X.j Z (𝒱.A v) := fun v => by
    have e : A' v - 𝒱.A v = ∑ i, 𝒰.cutΩ i (𝒱.A (𝒱.cutV 𝒰 i v) - 𝒰.cutΩ i (𝒱.A v)) := EndSystem.Partition.ext_val fun x => by
      obtain ⟨i, hi, -⟩ := 𝒰.cover x
      rw [val_sum_cutΩ 𝒰 (fun i => 𝒱.A (𝒱.cutV 𝒰 i v) - 𝒰.cutΩ i (𝒱.A v)) hi, ← valΩ_apply, ← valΩ_apply, map_sub, map_sub, valΩ_apply, valΩ_apply, valΩ_apply, valΩ_apply, hval v hi, 𝒰.cutΩ_of_mem _ hi]
    rw [mk_eq_iff, e]
    exact Submodule.sum_mem _ fun i _ => 𝒰.cutΩ_mem i (mk_eq_iff.1 (𝒱.mk_cutV 𝒰 i v))
  refine ⟨{ A := A', off := fun v x hx => ?_, bij := (funext hcl : (fun v => General.H1.mk X.j Z (A' v)) = fun v => General.H1.mk X.j Z (𝒱.A v)) ▸ 𝒱.bij }, fun v i => ⟨𝒱.cutV 𝒰 i v, ?_, fun x hx => ?_⟩, hcl⟩
  · obtain ⟨i, hi, -⟩ := 𝒰.cover x
    filter_upwards [𝒱.off (𝒱.cutV 𝒰 i v) x hx, (𝒰.U i).isOpen.mem_nhds hi] with y hy hyU
    rw [hval v hyU, hy]
  · refine (mem_partV 𝒰 _).2 fun x hx => ?_
    obtain ⟨j, hj, -⟩ := 𝒰.cover x
    refine (hval _ hj).trans ?_
    rw [𝒱.cutV_ne 𝒰 (fun h : j = i => hx (h ▸ hj)), map_zero]; rfl
  · exact (hval _ hx).trans (by rw [𝒱.cutV_self 𝒰, ← hval v hx])

end DomainVar

/-! ## 3. The operators -/

namespace Orientation

open Polyfold

variable {F' X' L' K' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [NormedAddCommGroup K'] [NormedSpace ℝ K'] [FiniteDimensional ℝ K']

/-- **The slices of the shifts**: if two operators agree up to a compact operator and the two splittings have the same inclusion, then the operators on the slices agree up to a compact operator. -/
theorem near_slice {T T' : FredholmOp X' F'} (h : Cpt T T') (d : ShiftSplit T K' L') (d' : ShiftSplit T' K' L') (e : ∀ y, d'.incl y = d.incl y) : Near (ContinuousLinearEquiv.refl ℝ L') (ContinuousLinearEquiv.refl ℝ F') d.op d'.op := by
  refine near_refl ?_
  change IsCompactOperator (d'.op.1 - d.op.1)
  have e1 : d'.op.1 - d.op.1 = (T'.1 - T.1) ∘L d.incl := ContinuousLinearMap.ext fun y => by
    change T'.1 (d'.incl y) - T.1 (d.incl y) = T'.1 (d.incl y) - T.1 (d.incl y)
    rw [e]
  rw [e1]; exact IsCompactOperator.comp_clm h d.incl

end Orientation

end SFT
