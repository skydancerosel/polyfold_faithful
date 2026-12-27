import SFT.Lift.OpenSupport
import SFT.Lift.PerturbationPart
import SFT.Hamiltonian.IndexSolutions
import Polyfold.Chapter15.CanonicalOrientationOrientedSection
import Polyfold.Chapter6.SmoothPathComponents

/-!
# The part of the space where the index is a given number

HWZ, *Polyfold and Fredholm Theory* (2021), Definition 6.2.1, Proposition 6.2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 15, 16.

The index of a section `f` is defined at the smooth points. It is constant along sc-smooth paths (Proposition 6.2.2), and near every point the smooth points are joined by such paths. So the space is the disjoint union of the open sets `X_i` of the points
near which the index is `i`.

* **`indexPart A f i`**: the points which have a neighbourhood at whose smooth points `f` has the index `i`.
* `isOpen_indexPart`, `isSaturated_indexPart`, `eq_of_mem_indexPart`, **`iUnion_indexPart`**: these sets are open, saturated, disjoint, and cover the objects; **`isClopen_indexPart`**; `mem_indexPart_iff`: a smooth point is in `X_i` if and only if the index is `i`.
* For a consistent perturbation of `∂̄_J̃` (`SFT.indexClassPart`): the part `V` of the class `a` where the index is `i` is open and saturated, and its complement in the part of the class is open (**`ConsistentPerturbation.isOpen_classPart_diff`**); so `|V ∩ supp Θ|` is compact.
  These are the conditions on `V` in Stokes' theorem `ConsistentPerturbation.stokes_part`; there the index is `1`.

The index here is the one of the section over the space of stable buildings; the index of a building with one floor before the division by the translations is larger by one (`HasInd`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology

noncomputable section

namespace Polyfold.SBLocalization

open StrongBundle MPolyfold EpGroupoid

universe u

variable (A : SEP.{u}) (f : A.Obj → A.W)

/-- **The part of index `i`**: the points with a neighbourhood at whose smooth points the index of `f` is `i`. -/
def indexPart (i : ℤ) : Set A.Obj := {x | ∃ N : Set A.Obj, IsOpen N ∧ x ∈ N ∧ ∀ y ∈ N, y ∈ A.X.PObj.smoothSet → A.B.IsIndexAt f y i}

variable {A f}

theorem isOpen_indexPart (i : ℤ) : IsOpen (indexPart A f i) :=
  isOpen_iff_forall_mem_open.2 fun _ ⟨N, hN, hx, h⟩ => ⟨N, fun _ hy => ⟨N, hN, hy, h⟩, hN, hx⟩

theorem isIndexAt_of_mem_indexPart {i : ℤ} {x : A.Obj} (hx : x ∈ indexPart A f i) (hs : x ∈ A.X.PObj.smoothSet) : A.B.IsIndexAt f x i :=
  let ⟨_, _, h1, h2⟩ := hx
  h2 x h1 hs

/-- The part of index `i` is saturated: the index is the same at the two ends of a morphism. -/
theorem isSaturated_indexPart (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) (i : ℤ) : A.X.IsSaturated (indexPart A f i) := by
  refine A.X.isSaturated_iff.2 fun φ hx => ?_
  obtain ⟨N, hN, h1, h2⟩ := hx
  refine ⟨A.X.π ⁻¹' (A.X.π '' N), (A.X.proposition_7_1_8 _ hN).preimage A.X.continuous_π, ⟨_, h1, A.X.π_eq_π_iff.2 ⟨φ, rfl, rfl⟩⟩, ?_⟩
  rintro y ⟨z, hz, hzy⟩ hy
  obtain ⟨ψ, h3, h4⟩ := A.X.π_eq_π_iff.1 hzy
  have hs : z ∈ A.X.PObj.smoothSet := by
    rw [← h3]
    exact (A.X.mem_smoothSet_src_iff ψ).2 ((A.X.mem_smoothSet_tgt_iff ψ).1 (h4 ▸ hy))
  exact isIndexAt_of_mor hF hsec ψ h3 h4 hs hy (h2 z hz hs)

/-- The parts of two different indices are disjoint. -/
theorem eq_of_mem_indexPart (hf : A.B.IsScFredholmSection f) {i j : ℤ} {x : A.Obj} (hi : x ∈ indexPart A f i) (hj : x ∈ indexPart A f j) : i = j := by
  obtain ⟨y, hy, hs⟩ := A.X.PObj.dense_smoothSet.inter_open_nonempty _ ((isOpen_indexPart i).inter (isOpen_indexPart j)) ⟨x, hi, hj⟩
  exact (isIndexAt_of_mem_indexPart hy.1 hs).unique hf (isIndexAt_of_mem_indexPart hy.2 hs)

/-- **The index is locally constant**: every point lies in the part of some index. -/
theorem exists_mem_indexPart (hbump : A.X.PObj.AdmitsBumpFunctions) (hft : A.B.IsScFredholmSectionTame f) (x : A.Obj) : ∃ i, x ∈ indexPart A f i := by
  obtain ⟨N, hN, hx, -, h⟩ := A.X.PObj.exists_nhds_scJoinedIn isOpen_univ (mem_univ x)
  obtain ⟨y, hy, hs⟩ := A.X.PObj.dense_smoothSet.inter_open_nonempty _ hN ⟨x, hx⟩
  obtain ⟨i, hi⟩ := StrongBundle.exists_isIndexAt hbump hft.toIsScFredholmSection hs
  refine ⟨i, N, hN, hx, fun z hz hzs => ?_⟩
  obtain ⟨γ, h1, h2, h3, -⟩ := h y hy z hz hs hzs
  have h4 := isIndexAt_of_scPath hbump hft h1 (i := i) (by change A.B.IsIndexAt f (γ (pt1 0)) i; rwa [h2])
  change A.B.IsIndexAt f (γ (pt1 1)) i at h4
  rwa [h3] at h4

theorem iUnion_indexPart (hbump : A.X.PObj.AdmitsBumpFunctions) (hft : A.B.IsScFredholmSectionTame f) : ⋃ i, indexPart A f i = univ :=
  eq_univ_of_forall fun x => mem_iUnion.2 (exists_mem_indexPart hbump hft x)

/-- **The part of index `i` is open and closed.** -/
theorem isClopen_indexPart (hbump : A.X.PObj.AdmitsBumpFunctions) (hft : A.B.IsScFredholmSectionTame f) (i : ℤ) : IsClopen (indexPart A f i) := by
  refine ⟨⟨?_⟩, isOpen_indexPart i⟩
  have : (indexPart A f i)ᶜ = ⋃ j : {j : ℤ // j ≠ i}, indexPart A f j := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, Subtype.exists, exists_prop]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨j, hj⟩ := exists_mem_indexPart hbump hft x
      exact ⟨j, fun e => h (e ▸ hj), hj⟩
    · rintro ⟨j, hj, h1⟩ h2
      exact hj (eq_of_mem_indexPart hft.toIsScFredholmSection h1 h2)
  rw [this]
  exact isOpen_iUnion fun j => isOpen_indexPart _

/-- A smooth point lies in the part of index `i` if and only if the index is `i` at this point. -/
theorem mem_indexPart_iff (hbump : A.X.PObj.AdmitsBumpFunctions) (hft : A.B.IsScFredholmSectionTame f) {i : ℤ} {x : A.Obj} (hs : x ∈ A.X.PObj.smoothSet) : x ∈ indexPart A f i ↔ A.B.IsIndexAt f x i := by
  refine ⟨fun h => isIndexAt_of_mem_indexPart h hs, fun h => ?_⟩
  obtain ⟨j, hj⟩ := exists_mem_indexPart hbump hft x
  rwa [h.unique hft.toIsScFredholmSection (isIndexAt_of_mem_indexPart hj hs)]

end Polyfold.SBLocalization

/-! ## The part of a class -/

open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

namespace SFT

open EpGroupoid StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

variable (R : CRRep δ) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (a : BClass H)

/-- **The part of the class `a` where the index is `i`.** -/
def indexClassPart (i : ℤ) : Set R.S.A.Obj := classPart R 𝒰 a ∩ indexPart R.S.A R.F i

variable {R 𝒰 Λ a}

theorem indexClassPart_subset (i : ℤ) : indexClassPart R 𝒰 a i ⊆ classPart R 𝒰 a := inter_subset_left

theorem isSaturated_indexClassPart (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (i : ℤ) : R.S.A.X.IsSaturated (indexClassPart R 𝒰 a i) :=
  R.S.A.X.isSaturated_iff.2 fun φ hφ => ⟨R.S.A.X.isSaturated_iff.1 isSaturated_classPart φ hφ.1, R.S.A.X.isSaturated_iff.1 (isSaturated_indexPart hF (hasScPlusSectionsThrough_rep R) i) φ hφ.2⟩

/-- At the smooth points over a building `α`, being in the part of index `i` means `ind D_α = i + 1`. -/
theorem mem_indexClassPart_iff (hft : R.S.A.B.IsScFredholmSectionTame R.F) {i : ℤ} {x : R.S.A.Obj} (hs : x ∈ R.S.A.X.PObj.smoothSet) :
    x ∈ indexClassPart R 𝒰 a i ↔ x ∈ classPart R 𝒰 a ∧ R.S.A.B.IsIndexAt R.F x i :=
  and_congr_right fun _ => mem_indexPart_iff (admitsBumpFunctions_rep R) hft hs

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ)
include h

theorem isOpen_indexClassPart (i : ℤ) : IsOpen (indexClassPart R 𝒰 a i) := h.isOpen_classPart.inter (isOpen_indexPart i)

/-- **The part of index `i` is closed in the part of the class.** -/
theorem isOpen_classPart_diff (hft : R.S.A.B.IsScFredholmSectionTame R.F) (i : ℤ) : IsOpen (classPart R 𝒰 a \ indexClassPart R 𝒰 a i) := by
  rw [indexClassPart, sdiff_self_inter]
  exact h.isOpen_classPart.sdiff (isClopen_indexPart (admitsBumpFunctions_rep R) hft i).1

/-- `|V ∩ supp Θ|` is compact for the part `V` of index `i` of a class. -/
theorem isCompact_support_index (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (i : ℤ) :
    IsCompact (R.S.A.X.π '' (indexClassPart R 𝒰 a i ∩ EpGroupoid.supp (modelTheta R Λ))) :=
  h.isCompact_support_of_clopen hR (indexClassPart_subset i) (isSaturated_indexClassPart hF i) (h.isOpen_classPart_diff hft i)

end ConsistentPerturbation

end SFT
