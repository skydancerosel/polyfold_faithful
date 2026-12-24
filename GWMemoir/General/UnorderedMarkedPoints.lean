import GWMemoir.P1NMark
import GWMemoir.Groupoid

/-!
# Noded Riemann surfaces with an unordered set of marked points

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Definitions 1.2, 1.3 (p. 3) and 3.1 (p. 61).  In the definition of a stabilization the
marked points `M` of `(S, j, M, D)` are replaced by the unordered finite set `M* = M ∪ Σ`, and the
automorphism group `G*` of `(S, j, M*, D)` permutes the points of `M*`.

## Main results

* `NodalSurface.unmarked X`: `(S, j, ∅, D)`; the group structure on the automorphisms of a noded
  surface (`isoGroup`), `g * h = g ∘ h`; `autMap f`: the map of `S` underlying an automorphism of
  `(S, j, D)`.
* **`markedAut X P`**: the group `G*` of `(S, j, P, D)`, `P` unordered, a subgroup of the
  automorphisms of `(S, j, D)`.
* `IsUnstableOn X P C`, `IsUnstableWith X P x`: the component `C` through `x` with its marked points
  in `P` and its nodal points is not stable, `2 g(C) + #(C ∩ (P ∪ |D|)) ≤ 2`, in the reading of
  `NodalSurface.IsUnstableComponent`; **`HasStableComponents X P`**: no component is unstable.
* **`FiniteAutOfStableComponents`**: the classical fact that a noded surface without unstable
  components has a finite automorphism group (genus `≥ 2`: Hurwitz; genus `1` with a marked point;
  genus `0` with three marked points), as a named proposition.
* **`finite_markedAut`**: with it, `G*` is finite for every finite unordered `P` off the nodal
  points for which all components are stable.
* `exists_hasStableComponents`: the induction in the proof of Lemma 3.2: if to an unstable
  component one can always add a point, within a class of finite sets, then the class contains a
  set for which all components are stable.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir.General

variable {m : ℕ}

/-! ## 1. Automorphism groups -/

/-- `(S, j, ∅, D)`: the marked points are forgotten. -/
def _root_.GWMemoir.NodalSurface.unmarked (X : NodalSurface m) : NodalSurface 0 :=
  X.setMarked Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)

/-- The automorphisms of a noded Riemann surface form a group, `g * h = g ∘ h`. -/
instance isoGroup (X : NodalSurface m) : Group (X.Iso X) where
  mul f g := g.trans f
  one := NodalSurface.Iso.refl X
  inv f := f.symm
  mul_assoc _ _ _ := NodalSurface.Iso.ext fun _ => rfl
  one_mul _ := NodalSurface.Iso.ext fun _ => rfl
  mul_one _ := NodalSurface.Iso.ext fun _ => rfl
  inv_mul_cancel f := NodalSurface.Iso.ext fun x => f.symm_apply_apply x

theorem iso_mul_apply {X : NodalSurface m} (f g : X.Iso X) (x : X.S) :
    (f * g).φ x = f.φ (g.φ x) := rfl

theorem iso_one_apply {X : NodalSurface m} (x : X.S) : (1 : X.Iso X).φ x = x := rfl

theorem iso_inv_apply_self {X : NodalSurface m} (f : X.Iso X) (x : X.S) : f⁻¹.φ (f.φ x) = x :=
  f.symm_apply_apply x

theorem iso_apply_inv_self {X : NodalSurface m} (f : X.Iso X) (x : X.S) : f.φ (f⁻¹.φ x) = x :=
  f.apply_symm_apply x

/-- The map of `S` underlying an automorphism of `(S, j, D)`. -/
def autMap {X : NodalSurface m} (f : X.unmarked.Iso X.unmarked) : X.S → X.S := f.φ

section AutMap

variable {X : NodalSurface m}

theorem autMap_mul (f g : X.unmarked.Iso X.unmarked) (x : X.S) :
    autMap (f * g) x = autMap f (autMap g x) := rfl

theorem autMap_one (x : X.S) : autMap (1 : X.unmarked.Iso X.unmarked) x = x := rfl

theorem autMap_inv_autMap (f : X.unmarked.Iso X.unmarked) (x : X.S) :
    autMap f⁻¹ (autMap f x) = x := f.symm_apply_apply x

theorem autMap_autMap_inv (f : X.unmarked.Iso X.unmarked) (x : X.S) :
    autMap f (autMap f⁻¹ x) = x := f.apply_symm_apply x

theorem autMap_ext {f g : X.unmarked.Iso X.unmarked} (h : ∀ x, autMap f x = autMap g x) : f = g :=
  NodalSurface.Iso.ext h

theorem autMap_injective (f : X.unmarked.Iso X.unmarked) : Injective (autMap f) :=
  LeftInverse.injective (autMap_inv_autMap f)

end AutMap

/-- **The automorphism group `G*` of `(S, j, P, D)`** with the unordered set `P` of marked points:
the automorphisms of `(S, j, D)` which map `P` onto itself. -/
def markedAut (X : NodalSurface m) (P : Set X.S) : Subgroup (X.unmarked.Iso X.unmarked) where
  carrier := {f | autMap f '' P = P}
  one_mem' := image_id' P
  mul_mem' := by
    intro f g (hf : autMap f '' P = P) (hg : autMap g '' P = P)
    change autMap (f * g) '' P = P
    simp only [funext (autMap_mul f g)]
    rw [← image_image (autMap f) (autMap g), hg, hf]
  inv_mem' := by
    intro f (hf : autMap f '' P = P)
    change autMap f⁻¹ '' P = P
    conv_lhs => rw [← hf]
    rw [image_image]
    simp only [autMap_inv_autMap, image_id']

theorem mem_markedAut {X : NodalSurface m} {P : Set X.S} {f : X.unmarked.Iso X.unmarked} :
    f ∈ markedAut X P ↔ autMap f '' P = P := Iff.rfl

/-! ## 2. Stability by components -/

/-- The component `C` with its marked points in `P` and its nodal points is **not stable**,
`2 g(C) + #(C ∩ (P ∪ |D|)) ≤ 2`: a sphere with at most two such points, or a torus with none. -/
def IsUnstableOn (X : NodalSurface m) (P C : Set X.S) : Prop :=
  (SimplyConnectedSpace C ∧ ((P ∪ X.nodalPts) ∩ C).ncard ≤ 2) ∨
    ((∀ (y : C) (a b : FundamentalGroup C y), a * b = b * a) ∧ (P ∪ X.nodalPts) ∩ C = ∅)

/-- The component through `x` is not stable for the unordered marked points `P`. -/
def IsUnstableWith (X : NodalSurface m) (P : Set X.S) (x : X.S) : Prop :=
  IsUnstableOn X P (connectedComponent x)

/-- **Stability of `(S, j, P, D)`, by components.** -/
def HasStableComponents (X : NodalSurface m) (P : Set X.S) : Prop := ∀ x, ¬ IsUnstableWith X P x

/-- For the marked points of `X` this is `NodalSurface.IsUnstableComponent`. -/
theorem isUnstableWith_range_marked (X : NodalSurface m) (x : X.S) :
    IsUnstableWith X (range X.marked) x ↔ X.IsUnstableComponent x := Iff.rfl

/-- Adding marked points keeps a stable component stable. -/
theorem IsUnstableOn.anti {X : NodalSurface m} {P P' C : Set X.S} (h : IsUnstableOn X P' C)
    (hP : P ⊆ P') (hf : P'.Finite) : IsUnstableOn X P C := by
  have hsub : (P ∪ X.nodalPts) ∩ C ⊆ (P' ∪ X.nodalPts) ∩ C :=
    inter_subset_inter_left _ (union_subset_union_left _ hP)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, (ncard_le_ncard hsub
      ((hf.union X.finite_nodalPts).subset inter_subset_left)).trans h2⟩
  · exact Or.inr ⟨h1, subset_empty_iff.1 (h2 ▸ hsub)⟩

/-- An unstable component carries at most two special points. -/
theorem IsUnstableOn.ncard_le {X : NodalSurface m} {P C : Set X.S} (h : IsUnstableOn X P C) :
    ((P ∪ X.nodalPts) ∩ C).ncard ≤ 2 := by
  rcases h with ⟨-, h2⟩ | ⟨-, h2⟩
  · exact h2
  · rw [h2, ncard_empty]; exact Nat.zero_le _

/-- **The classical finiteness theorem**: a noded Riemann surface all of whose components are
stable (`2 g(C) + #(C ∩ (M ∪ |D|)) ≥ 3`) is stable in the sense of Memoir Definition 1.3, that is,
its automorphism group is finite.  The memoir uses it as known. -/
def FiniteAutOfStableComponents : Prop :=
  ∀ (n : ℕ) (X : NodalSurface n), (∀ x, ¬ X.IsUnstableComponent x) → X.IsStable

/-- **`G*` is finite**: if `P` is finite, off the nodal points, and all components are stable for
`P`, then the automorphism group of `(S, j, P, D)`, `P` unordered, is finite. -/
theorem finite_markedAut (hcl : FiniteAutOfStableComponents) (X : NodalSurface m) {P : Set X.S}
    (hP : P.Finite) (hPD : Disjoint P X.nodalPts) (hst : HasStableComponents X P) :
    Finite (markedAut X P) := by
  classical
  have := hP.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin P
  set z : Fin n → X.S := fun i => (e.symm i : X.S) with hz
  have hzi : Injective z := Subtype.val_injective.comp e.symm.injective
  have hzr : range z = P := by
    rw [hz, range_comp' Subtype.val e.symm, e.symm.range_eq_univ, image_univ, Subtype.range_coe]
  have hzn : ∀ i, ∀ p ∈ X.nodes, z i ∉ p := fun i p hp hzp =>
    disjoint_left.1 hPD (e.symm i).2 ⟨p, hp, hzp⟩
  have hfin : Finite ((X.setMarked z hzi hzn).Iso (X.setMarked z hzi hzn)) := by
    refine hcl n _ fun x hx => hst x ?_
    have : IsUnstableOn X (range z) (connectedComponent x) := hx
    rwa [hzr] at this
  -- the restriction to `P`, whose fibres are finite
  have hmem : ∀ f : markedAut X P, ∀ x : P, autMap f.1 x.1 ∈ P := fun f x => by
    have h := mem_markedAut.1 f.2
    have h1 := mem_image_of_mem (autMap f.1) x.2
    rwa [h] at h1
  set R : markedAut X P → (P → P) := fun f x => ⟨autMap f.1 x.1, hmem f x⟩ with hR
  refine finite_univ_iff.1 (Finite.of_finite_fibers R (toFinite _) ?_)
  rintro _ ⟨f₀, -, rfl⟩
  have hfix : ∀ f : (univ ∩ R ⁻¹' {R f₀} : Set (markedAut X P)), ∀ i,
      autMap (f₀.1⁻¹ * f.1.1) (z i) = z i := fun f i => by
    have h1 : R f.1 = R f₀ := f.2.2
    have h2 : autMap f.1.1 (z i) = autMap f₀.1 (z i) :=
      congrArg Subtype.val (congrFun h1 (e.symm i))
    rw [autMap_mul, h2, autMap_inv_autMap]
  refine finite_coe_iff.1 (Finite.of_injective
    (β := (X.setMarked z hzi hzn).Iso (X.setMarked z hzi hzn))
    (fun f => ⟨(f₀.1⁻¹ * f.1.1).φ, (f₀.1⁻¹ * f.1.1).holo, hfix f, (f₀.1⁻¹ * f.1.1).nodes⟩) ?_)
  intro f g hfg
  have h1 : f₀.1⁻¹ * f.1.1 = f₀.1⁻¹ * g.1.1 := autMap_ext fun x =>
    congrArg (fun q : (X.setMarked z hzi hzn).Iso (X.setMarked z hzi hzn) => (q.φ x : X.S)) hfg
  exact Subtype.ext (Subtype.ext (mul_left_cancel h1))

/-! ## 3. The induction of Lemma 3.2 -/

/-- **The induction in the proof of Memoir Lemma 3.2.**  Let `Good` be a class of finite sets such
that whenever a component `C` is unstable for `P ∪ A`, `A` good, there is a good `A' ⊇ A` with a
new point on `C`.  Then some good set makes all components stable: at most three points are added
to each component, and there are finitely many components. -/
theorem exists_hasStableComponents (X : NodalSurface m) {P : Set X.S} (hP : P.Finite)
    {Good : Set X.S → Prop} (hfin : ∀ A, Good A → A.Finite) {A₀ : Set X.S} (h0 : Good A₀)
    (hstep : ∀ A, Good A → ∀ x, IsUnstableWith X (P ∪ A) x →
      ∃ A', Good A' ∧ A ⊆ A' ∧ ∃ z ∈ A', z ∈ connectedComponent x ∧ z ∉ P ∪ A ∪ X.nodalPts) :
    ∃ A, Good A ∧ HasStableComponents X (P ∪ A) := by
  classical
  have hloc : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  -- one component
  have hone : ∀ (x : X.S) (A : Set X.S), Good A →
      ∃ A', Good A' ∧ A ⊆ A' ∧ ¬ IsUnstableWith X (P ∪ A') x := by
    intro x A hA
    by_contra hcon
    push Not at hcon
    have key : ∀ n : ℕ, ∃ A', Good A' ∧ A ⊆ A' ∧
        n ≤ ((P ∪ A' ∪ X.nodalPts) ∩ connectedComponent x).ncard := by
      intro n
      induction n with
      | zero => exact ⟨A, hA, Subset.rfl, Nat.zero_le _⟩
      | succ n ih =>
        obtain ⟨A', hA', hAA', hn⟩ := ih
        obtain ⟨A'', hA'', hsub, z, hz, hzC, hznot⟩ := hstep A' hA' x (hcon A' hA' hAA')
        refine ⟨A'', hA'', hAA'.trans hsub, hn.trans_lt (ncard_lt_ncard ?_ ?_)⟩
        · refine ⟨inter_subset_inter_left _ (union_subset_union_left _
            (union_subset_union_right _ hsub)), fun h => hznot (h ⟨Or.inl (Or.inr hz), hzC⟩).1⟩
        · exact ((hP.union (hfin _ hA'')).union X.finite_nodalPts).subset inter_subset_left
    obtain ⟨A', hA', hAA', hn⟩ := key 3
    have := (hcon A' hA' hAA').ncard_le
    omega
  -- finitely many components
  have hall : ∀ s : Finset (ConnectedComponents X.S), ∃ A, Good A ∧
      ∀ x : X.S, (x : ConnectedComponents X.S) ∈ s → ¬ IsUnstableWith X (P ∪ A) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨A₀, h0, fun x hx => absurd hx (Finset.notMem_empty _)⟩
    | insert C s _ ih =>
      obtain ⟨A, hA, hAs⟩ := ih
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe C
      obtain ⟨A', hA', hsub, hy⟩ := hone y A hA
      refine ⟨A', hA', fun x hx hun => ?_⟩
      rcases Finset.mem_insert.1 hx with h | h
      · refine hy ?_
        rw [IsUnstableWith, ← ConnectedComponents.coe_eq_coe.1 h]; exact hun
      · exact hAs x h (hun.anti (union_subset_union_right _ hsub) (hP.union (hfin _ hA')))
  let _ := Fintype.ofFinite (ConnectedComponents X.S)
  obtain ⟨A, hA, h⟩ := hall Finset.univ
  exact ⟨A, hA, fun x => h x (Finset.mem_univ _)⟩

end GWMemoir.General
