import SFT.Building.FiltrationInvariants
import Mathlib.Data.Multiset.Interval

/-!
# Finitely many patterns

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 12.3. In a sequence of buildings of one class the orbits of the trivial cylinders form a part of a fixed finite family of labels; so along an ultrafilter their number and their orbits are constant.

* **`exists_const_labels`**: finite sets `T_i` with labels in `O`, whose families of labels lie in a fixed multiset, can be indexed for most `i` by one finite set, compatibly with the labels.
-/

set_option autoImplicit false

open Filter Function

namespace SFT

/-- The labels of a part. -/
theorem labels_le {X L : Type*} {A A' : Set X} (hA : A.Finite) (h : A' ⊆ A) (f : X → L) : labels A' f ≤ labels A f := by
  rw [labels, labels, dif_pos hA, dif_pos (hA.subset h)]
  exact Multiset.map_le_map (Finset.val_le_iff.2 (Set.Finite.toFinset_mono h))

/-- **One index set for most `i`.** -/
theorem exists_const_labels {ι O : Type*} (𝒰 : Ultrafilter ι) {X : ι → Type} {A : ∀ i, Set (X i)} (hA : ∀ i, (A i).Finite) {f : ∀ i, X i → O} {M : Multiset O} (h : ∀ i, labels (A i) (f i) ≤ M) :
    ∃ (S : Type) (_ : Finite S) (col : S → O), ∀ᶠ i in (𝒰 : Filter ι), ∃ e : S ≃ A i, ∀ s, f i (e s).1 = col s := by
  classical
  have h1 : (⋃ m ∈ Set.Icc (0 : Multiset O) M, {i | labels (A i) (f i) = m}) ∈ 𝒰 :=
    Filter.mem_of_superset Filter.univ_mem fun i _ => Set.mem_iUnion₂.2 ⟨labels (A i) (f i), Set.mem_Icc.2 ⟨Multiset.zero_le _, h i⟩, rfl⟩
  obtain ⟨m, -, h2⟩ := (Ultrafilter.finite_biUnion_mem_iff (Set.finite_Icc _ _)).1 h1
  obtain ⟨i₀, h3⟩ := 𝒰.nonempty_of_mem h2
  refine ⟨A i₀, (hA i₀).to_subtype, fun x => f i₀ x.1, ?_⟩
  filter_upwards [h2] with i h4
  obtain ⟨e, he⟩ := exists_equiv_of_labels (hA i₀) (hA i) (h3.trans h4.symm)
  exact ⟨e, fun s => (he s).symm⟩

end SFT
