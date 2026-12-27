import SFT.Lift.ReducedKernel
import SFT.Lift.IsotropyCount
import SFT.Lift.DecoratedOrientation
import SFT.Hamiltonian.OrientationSigns

/-!
# The boundary points of the solutions of index one, counted with signs

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 18; HWZ, *Polyfold and Fredholm Theory* (2021), Theorems 9.5.1 and 15.4.1.

Let `Λ` be a consistent perturbation of `∂̄_J̃` over `𝒰`, `a` a class of buildings and `o` an orientation of `∂̄_J̃` over the part of index one of the class (`ind D = 2` before the division by the translations). Stokes' theorem for the constant function `1` says that the sum over the boundary points is zero.
Here this sum is written in terms of the buildings and of the operators of the linearization.

* `EpGroupoid.mem_supp_boundaryTheta_iff`: which points of the support are boundary points;
* `ConsistentPerturbation.mem_boundary_iff_top`: a solution of index one is a boundary point if and only if it has one interface; more interfaces do not occur;
* **`ConsistentPerturbation.finite_boundaryClasses`**: a class contains finitely many isomorphism classes of solutions with `ind D = 2` and one interface;
* **`ConsistentPerturbation.sum_outSign_eq_zero`**: `∑ (1/#Aut α) ∑_L q(L) outSign(o, L) = 0`, where `α` runs over these isomorphism classes and `L` over the operators of the linearization at an object over `α`, with the weights `q(L)`;
* **`isBoundarySumZero_of_orientations`**: the condition `IsBoundarySumZero` for signs given by orientations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter

noncomputable section

universe u v

namespace Polyfold.EpGroupoid

open MPolyfold

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {Θ : Obj → ℚ} {T : Obj → X.PObj.OrTangent →₀ ℚ}

/-- A point of the support lies in the support of `∂Θ` if the terms of `T y` have reduced codimension one, and otherwise it does not. -/
theorem mem_supp_boundaryTheta_iff {x : Obj} (C : X.OrientedTameStructure (0 + 1) Θ x) (hCT : C.Represents T) {y : Obj} (hyU : y ∈ C.U) (hy : y ∈ supp Θ) (hys : y ∈ X.PObj.smoothSet) {p : Prop}
    (hp : ∀ g ∈ (T y).support, X.PObj.HasReducedCodim y 1 g ↔ p) : y ∈ supp (X.boundaryTheta Θ) ↔ p := by
  classical
  have hT : T y = ∑ i with y ∈ C.M i, Finsupp.single ((C.orient i).tangent y) (C.σ i) := hCT y hyU hys
  have h1 : ∀ i, y ∈ C.M i → (y ∈ C.boundarySheet i ↔ p) := fun i hi => by
    rw [← hp ((C.orient i).tangent y) ?_]
    · exact ((C.orient i).hasReducedCodim_iff_mem_boundaryStratum hi).symm
    · rw [Finsupp.mem_support_iff, hT, Finsupp.finsetSum_apply]
      refine (Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, ?_⟩).ne'
      · rw [Finsupp.single_apply]
        split_ifs
        exacts [(C.σ_pos j).le, le_rfl]
      · rw [Finsupp.single_eq_same]
        exact C.σ_pos i
  obtain ⟨i, hi⟩ := (C.toLocalBranchingStructure.mem_supp_iff hyU).1 hy
  constructor
  · intro h
    obtain ⟨j, hj⟩ := C.exists_mem_boundarySheet hyU h
    exact (h1 j (C.boundarySheet_subset j hj)).1 hj
  · intro h
    have h2 := (h1 i hi).2 h
    have h3 : y ∈ X.PObj.submanifoldBoundary (C.M i) := ⟨C.isSmoothSubmanifold i, hi, ((mem_boundaryStratum_iff_subDegIndex (C.isSmoothSubmanifold i) (C.hasTameInducedStructure i) hi).1 h2).ge⟩
    change 0 < X.boundaryTheta Θ y
    rw [X.boundaryTheta_eq (hasIndependentTangentSums Θ) C.toLocalBranchingStructure hyU]
    exact Finset.sum_pos' (fun j _ => (C.σ_pos j).le) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩, C.σ_pos i⟩

end Polyfold.EpGroupoid

namespace SFT

open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle Building SFT.Perturbation Linearization15

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {a : BClass H}

/-- **The degeneracy index of an object is the number of the interfaces of the building.** -/
theorem degIndex_eq_top {x : R.S.A.Obj} {α : Building H 3 (δ.δ 0).δ} (hx : R.g x = buildingClass δ α) : R.S.A.X.PObj.degIndex x = α.data.top := by
  obtain ⟨T⟩ := ChartTriv.nonempty R x
  obtain ⟨e⟩ := buildingClass_eq.1 ((buildingClass_bld T T.mem).trans hx)
  exact (T.degIndex_eq T.mem).trans ((ChartData.degIndex_eq _).trans e.top.symm)

namespace ConsistentPerturbation

variable (𝒰 Λ R a) in
/-- **The boundary points of the class `a`**: the isomorphism classes of the solutions with `ind D = 2` and one interface. -/
def boundaryClasses : Set (Cl H 3 (δ.δ 0).δ) := {z | z.out.cls = a ∧ IsSolutionFor 𝒰 Λ z.out ∧ HasInd R z.out 2 ∧ z.out.data.top = 1}

variable (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
  {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hft : R.S.A.B.IsScFredholmSectionTame R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough}
  {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F hF.2 y hy}
include h

/-- The points of the support in a class have a local branching structure described by kernels. -/
theorem nonempty_kernelBranching (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) {x : R.S.A.Obj} (hx : x ∈ classPart R 𝒰 a) (hpos : 0 < pullΛ R Λ (R.F x)) :
    Nonempty (KernelBranching R.S.A R.F (pullΛ R Λ) x) :=
  exists_kernelBranching hF hft (isGoodPositionAt_of_hasRepNear hF hft (h.hasRepNear_classPart hx) hpos (h.generalPos_classPart hx hpos))

/-- **A solution of index one is a boundary point if and only if it has one interface.** -/
theorem mem_boundary_iff_degIndex {x : R.S.A.X.PObj.Level 1} (hx : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 a 1) (hpos : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x))) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hft : R.S.A.B.IsScFredholmSectionTame R.F)
    {C : R.S.A.X.OrientedTameStructure (0 + 1) ((indexClassPart R 𝒰 a 1).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x)}
    (hC : C.Represents (extT (indexClassPart R 𝒰 a 1) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) hF.2 hsec o))) :
    R.S.A.X.PObj.levelVal 1 x ∈ EpGroupoid.supp (R.S.A.X.boundaryTheta ((indexClassPart R 𝒰 a 1).indicator (modelTheta R Λ))) ↔ R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) = 1 := by
  have h0 : (0 : ℚ) < modelTheta R Λ (R.S.A.X.PObj.levelVal 1 x) := by exact_mod_cast hpos
  obtain ⟨K⟩ := h.nonempty_kernelBranching hF hft hx.1 hpos
  refine mem_supp_boundaryTheta_iff C hC C.mem_U (by rw [supp_indicator]; exact ⟨hx, h0⟩) hys fun g hg => ?_
  rw [extT, indicator_of_mem (s := indexClassPart R 𝒰 a 1 ∩ EpGroupoid.supp (modelTheta R Λ)) ⟨hx, h0⟩] at hg
  obtain ⟨L, hL, rfl⟩ := exists_linOr_of_mem_support hF hsec o K K.mem_U hys hg
  obtain ⟨p, S, hS, hLS⟩ := exists_reads_of_mem_support hF hsec K K.mem_U hys hL
  obtain ⟨h1, h2⟩ := h.generalPos_classPart hx.1 hpos
  rw [show R.S.A.X.PObj.levelMk 1 (R.S.A.X.PObj.levelVal 1 x) h1 = x from R.S.A.X.PObj.levelVal_injective 1 (R.S.A.X.PObj.levelVal_levelMk 1 _ h1)] at h2
  exact hasReducedCodim_linOr_iff (isTame_rep R) hF.2 hys _ hS hLS (h2 L hL) 1

/-- **The number of oriented boundary points at a solution is the signed count of the branches.** -/
theorem boundaryCount_eq_branchSum {x : R.S.A.X.PObj.Level 1} (hx : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 a 1) (hpos : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x))) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hft : R.S.A.B.IsScFredholmSectionTame R.F)
    {C : R.S.A.X.OrientedTameStructure (0 + 1) ((indexClassPart R 𝒰 a 1).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x)}
    (hC : C.Represents (extT (indexClassPart R 𝒰 a 1) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) hF.2 hsec o))) :
    R.S.A.X.boundaryCount (extT (indexClassPart R 𝒰 a 1) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) hF.2 hsec o)) (R.S.A.X.PObj.levelVal 1 x) = (branchSum R Λ (outSign hF.2 hys (o _ hys)) : ℝ) := by
  have h0 : (0 : ℚ) < modelTheta R Λ (R.S.A.X.PObj.levelVal 1 x) := by exact_mod_cast hpos
  obtain ⟨K⟩ := h.nonempty_kernelBranching hF hft hx.1 hpos
  rw [boundaryCount_eq_sum_bdSign C hC C.mem_U hys, extT, indicator_of_mem (s := indexClassPart R 𝒰 a 1 ∩ EpGroupoid.supp (modelTheta R Λ)) ⟨hx, h0⟩, canonicalOrientation_sum_eq hF hsec o K K.mem_U hys]
  rfl

include hR in
/-- An object over a boundary point of the class. -/
theorem mem_of_boundaryClasses (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) {z : Cl H 3 (δ.δ 0).δ} (hz : z ∈ boundaryClasses R 𝒰 Λ a) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ z.out) :
    x ∈ R.S.A.X.PObj.smoothSet ∧ x ∈ indexClassPart R 𝒰 a 1 ∧ 0 < pullΛ R Λ (R.F x) ∧ R.S.A.X.PObj.degIndex x = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  obtain ⟨-, -, h5, h6, -⟩ := h.exists_level hR hF h2 hx
  refine ⟨h5, (mem_indexClassPart_iff hft h5).2 ⟨⟨show R.g x ∈ 𝒰 from hx ▸ h2.1, (z.out, none), hx.symm, h1⟩, ?_⟩, h6, (degIndex_eq_top hx).trans h4⟩
  have := h.isIndexAt_of_hasInd hR hF h2 h3 hx
  norm_num at this
  exact this

set_option maxHeartbeats 1600000 in
include hR in
/-- The two statements about the boundary points together: the classes are finitely many, and the signed sum is zero. -/
theorem finite_and_sum (ho : IsOrientationOver (isTame_rep R) hF hft hsec (indexClassPart R 𝒰 a 1) o) :
    (boundaryClasses R 𝒰 Λ a).Finite ∧ ∀ X : boundaryClasses R 𝒰 Λ a → R.S.A.X.PObj.Level 1, (∀ z, R.g (R.S.A.X.PObj.levelVal 1 (X z)) = buildingClass δ z.1.out) → ∀ hys : ∀ z, R.S.A.X.PObj.levelVal 1 (X z) ∈ R.S.A.X.PObj.smoothSet,
      ∑ᶠ z, wt z.1.out * branchSum R Λ (outSign hF.2 (hys z) (o _ (hys z))) = 0 := by
  classical
  obtain ⟨k1, k2, k3, k4, k5⟩ := h.stokes_of_orientation hR ho
  set V := indexClassPart R 𝒰 a 1 with hV
  have hfin := finite_orbitSupp_boundaryTheta k1 k2 k4
  have hmem : ∀ x : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 x ∈ V → 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x)) → R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet →
      (R.S.A.X.PObj.levelVal 1 x ∈ EpGroupoid.supp (R.S.A.X.boundaryTheta (V.indicator (modelTheta R Λ))) ↔ R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) = 1) := fun x h1 h2 h3 => by
    obtain ⟨C, hC⟩ := k4 _ (by rw [supp_indicator]; exact ⟨h1, by change (0 : ℚ) < modelTheta R Λ _; exact_mod_cast h2⟩)
    exact h.mem_boundary_iff_degIndex (hF := hF) h1 h2 h3 hft hC
  -- a choice of objects over the classes
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : boundaryClasses R 𝒰 Λ a → R.S.A.X.PObj.Level 1, ∀ z, R.g (R.S.A.X.PObj.levelVal 1 (X₀ z)) = buildingClass δ z.1.out := by
    refine ⟨fun z => (h.exists_level hR hF z.2.2.1 (surjective_g R (buildingClass δ z.1.out)).choose_spec).choose, fun z => ?_⟩
    rw [(h.exists_level hR hF z.2.2.1 (surjective_g R (buildingClass δ z.1.out)).choose_spec).choose_spec.1]
    exact (surjective_g R (buildingClass δ z.1.out)).choose_spec
  -- the map to the boundary orbits is a bijection
  have hbij : ∀ X : boundaryClasses R 𝒰 Λ a → R.S.A.X.PObj.Level 1, (∀ z, R.g (R.S.A.X.PObj.levelVal 1 (X z)) = buildingClass δ z.1.out) →
      ∃ e : boundaryClasses R 𝒰 Λ a ≃ R.S.A.X.orbitSupp (R.S.A.X.boundaryTheta (V.indicator (modelTheta R Λ))), ∀ z, (e z).1 = R.S.A.X.π (R.S.A.X.PObj.levelVal 1 (X z)) := fun X hX => by
    have h1 : ∀ z, R.S.A.X.PObj.levelVal 1 (X z) ∈ EpGroupoid.supp (R.S.A.X.boundaryTheta (V.indicator (modelTheta R Λ))) := fun z => by
      obtain ⟨a1, a2, a3, a4⟩ := h.mem_of_boundaryClasses hR hF hft z.2 (hX z)
      exact (hmem _ a2 a3 a1).2 a4
    refine ⟨Equiv.ofBijective (fun z => ⟨R.S.A.X.π (R.S.A.X.PObj.levelVal 1 (X z)), _, h1 z, rfl⟩) ⟨fun z w hzw => Subtype.ext ?_, ?_⟩, fun z => rfl⟩
    · have h2 := (g_eq_iff R).2 (congrArg Subtype.val hzw)
      rw [hX, hX] at h2
      have h5 := toCl_eq_iff.2 (buildingClass_eq.1 h2)
      rwa [toCl_out, toCl_out] at h5
    · rintro ⟨_, x, hx, rfl⟩
      have h2 := (supp_boundaryTheta_subset _ hx).2
      rw [supp_indicator] at h2
      obtain ⟨⟨⟨h3, α, h4, h5⟩, h6⟩, h7⟩ := h2
      have h8 : 0 < pullΛ R Λ (R.F x) := by
        have : (0 : ℚ) < pullΛ R Λ (R.F x) := h7
        exact_mod_cast this
      have h9 : buildingClass δ α.1 = R.g x := ((buildingClass_eq_iff (α' := α.1) α.2).2 ⟨Building.Iso.refl _⟩).trans h4
      let z : Cl H 3 (δ.δ 0).δ := toCl α.1
      obtain ⟨f⟩ : Nonempty (Building.Iso α.1 z.out) := toCl_eq_iff.1 (toCl_out z).symm
      have h10 : R.g x = buildingClass δ z.out := h9.symm.trans (buildingClass_eq.2 ⟨f⟩)
      have h11 : IsSolutionFor 𝒰 Λ z.out := ⟨h10 ▸ h3, by rw [← pullΛ_section hR hF.1.1.1 Λ h10]; exact h8⟩
      obtain ⟨y, hy, h12, -⟩ := h.exists_level hR hF h11 h10
      have h13 := isIndexAt_of_mem_indexPart h6 h12
      have hz : z ∈ boundaryClasses R 𝒰 Λ a := by
        refine ⟨(cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt).trans h5, h11, ⟨x, h10, by norm_num; exact h13⟩, ?_⟩
        rw [← degIndex_eq_top h10]
        subst hy
        exact (hmem y ⟨⟨h3, α, h4, h5⟩, h6⟩ h8 h12).1 hx
      exact ⟨⟨z, hz⟩, Subtype.ext ((g_eq_iff R).1 ((hX ⟨z, hz⟩).trans h10.symm))⟩
  obtain ⟨e₀, -⟩ := hbij X₀ hX₀
  have hf : Finite (R.S.A.X.orbitSupp (R.S.A.X.boundaryTheta (V.indicator (modelTheta R Λ)))) := hfin
  refine ⟨Set.finite_coe_iff.1 (Finite.of_equiv _ e₀.symm), fun X hX hys => ?_⟩
  obtain ⟨e, he⟩ := hbij X hX
  have h1 := EP.boundaryBranchedMeasureDim1_one_eq_sum R.S.A.baseEP k1 k2 k3 k4 (fun w => R.S.A.X.PObj.levelVal 1 (X (e.symm w))) fun w => by rw [← he, e.apply_symm_apply]
  rw [k5] at h1
  have h2 : ∀ z, ((Nat.card (R.S.A.X.Isotropy (R.S.A.X.PObj.levelVal 1 (X (e.symm (e z))))) : ℝ)⁻¹ * R.S.A.X.boundaryCount (extT V (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) hF.2 hsec o)) (R.S.A.X.PObj.levelVal 1 (X (e.symm (e z)))))
      = ((wt z.1.out * branchSum R Λ (outSign hF.2 (hys z) (o _ (hys z))) : ℚ) : ℝ) := fun z => by
    obtain ⟨a1, a2, a3, a4⟩ := h.mem_of_boundaryClasses hR hF hft z.2 (hX z)
    obtain ⟨C, hC⟩ := k4 _ (by rw [supp_indicator]; exact ⟨a2, by change (0 : ℚ) < modelTheta R Λ _; exact_mod_cast a3⟩)
    rw [e.symm_apply_apply, h.boundaryCount_eq_branchSum (hF := hF) a2 a3 (hys z) hft hC, card_isotropy (hX z), wt]
    push_cast
    rfl
  rw [← finsum_comp_equiv e, finsum_congr h2] at h1
  have := Finite.of_equiv _ e.symm
  have := Fintype.ofFinite (boundaryClasses R 𝒰 Λ a)
  rw [finsum_eq_sum_of_fintype, ← Rat.cast_sum] at h1
  rw [finsum_eq_sum_of_fintype]
  exact_mod_cast h1.symm

include hR in
/-- **A class contains finitely many boundary points**: finitely many isomorphism classes of solutions with `ind D = 2` and one interface, if there is an orientation over the part of index one of the class. -/
theorem finite_boundaryClasses (ho : IsOrientationOver (isTame_rep R) hF hft hsec (indexClassPart R 𝒰 a 1) o) : (boundaryClasses R 𝒰 Λ a).Finite := (h.finite_and_sum hR ho).1

include hR in
/-- **The boundary points of the solutions of index one in a class, counted with signs, have the sum zero.** The sum runs over the isomorphism classes `[α]` of the solutions in the class `a` with `ind D = 2` and one interface. The term of `[α]` is `1/#Aut α` times the signed count of the operators `L` of the linearization of `(∂̄_J̃, Λ)` at an object `x`
over `α`, with their weights. The sign of `L` is `+1` if the outward vectors of the line `ker L` are positive for the orientation `o(L)`, and `-1` otherwise. -/
theorem sum_outSign_eq_zero (ho : IsOrientationOver (isTame_rep R) hF hft hsec (indexClassPart R 𝒰 a 1) o) (X : boundaryClasses R 𝒰 Λ a → R.S.A.X.PObj.Level 1)
    (hX : ∀ z, R.g (R.S.A.X.PObj.levelVal 1 (X z)) = buildingClass δ z.1.out) (hys : ∀ z, R.S.A.X.PObj.levelVal 1 (X z) ∈ R.S.A.X.PObj.smoothSet) :
    ∑ᶠ z, wt z.1.out * branchSum R Λ (outSign hF.2 (hys z) (o _ (hys z))) = 0 := (h.finite_and_sum hR ho).2 X hX hys

include hR in
/-- **The same for an orientation with values in sets `D x`** (for example the decorations with a fixed order of the orbits). -/
theorem sum_outSign_of_decorated {D : R.S.A.Obj → Type v} {o' : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), D y → Orx R.F hF.2 y hy} (ho : IsDecoratedOrientation (isTame_rep R) hF hft hsec (indexClassPart R 𝒰 a 1) D o')
    (X : boundaryClasses R 𝒰 Λ a → R.S.A.X.PObj.Level 1) (hX : ∀ z, R.g (R.S.A.X.PObj.levelVal 1 (X z)) = buildingClass δ z.1.out) (hys : ∀ z, R.S.A.X.PObj.levelVal 1 (X z) ∈ R.S.A.X.PObj.smoothSet) (d : ∀ z, D (R.S.A.X.PObj.levelVal 1 (X z))) :
    ∑ᶠ z, wt z.1.out * branchSum R Λ (outSign hF.2 (hys z) (o' _ (hys z) (d z))) = 0 := by
  obtain ⟨o₁, h1, h2⟩ := ho.exists_isOrientationOver
  rw [← h.sum_outSign_eq_zero hR h1 X hX hys]
  refine finsum_congr fun z => ?_
  rw [h2 _ (h.mem_of_boundaryClasses hR hF hft z.2 (hX z)).2.1 (hys z) (d z)]

end ConsistentPerturbation

/-! ## The boundary sum for signs of decorated operators -/

variable {par : orbits H → ZMod 2} {bp : orbits H → Q}

/-- **The boundary sum is zero for signs given by orientations.** Suppose that for every admissible class `a` without marked points and all lists `LN`, `LP` of orbits there is an orientation `o` of `∂̄_J̃` over the part of index one of the class, such that the sign `s(x, T, d, L)`, at the buildings with two floors in the class and
for the decorations `d` with these lists, is `outSign(o, L)`. Then `s` satisfies `IsBoundarySumZero`. -/
theorem isBoundarySumZero_of_orientations (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F)
    (hsec : R.S.A.B.HasScPlusSectionsThrough) (s : SignFn R bp)
    (hs : ∀ a : BClass H, a.IsAdmissible par → a.1.2.1 = 0 → ∀ LN LP : List (OrbitsStar H), ∃ o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F hF.2 y hy, IsOrientationOver (isTame_rep R) hF hft hsec (indexClassPart R 𝒰 a 1) o ∧
      ∀ (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet), IsFace R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x)) →
        (T.bld (R.S.A.X.PObj.levelVal 1 x)).cls = a → d.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = LN → d.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = LP →
          ∀ L ∈ branchOps R Λ x, s x T d L = outSign hF.2 hys (o _ hys) L) : IsBoundarySumZero 𝒰 Λ par s := by
  intro a ha ha0 LN LP x T e hx
  obtain ⟨o, h1, h2⟩ := hs a ha ha0 LN LP
  have hset : ∀ z : Cl H 3 (δ.δ 0).δ, (z.out.cls = a ∧ IsFace R 𝒰 Λ z.out) ↔ z ∈ ConsistentPerturbation.boundaryClasses R 𝒰 Λ a := fun z =>
    ⟨fun ⟨h3, ⟨h4, h5, h6⟩, _, _⟩ => ⟨h3, h4, h5, h6⟩, fun ⟨h3, h4, h5, h6⟩ => ⟨h3, ⟨h4, h5, h6⟩, h3 ▸ ha.1, (ncard_eq_zero z.out.isBuilding.finite_mark).1 (show z.out.cls.1.2.1 = 0 from h3 ▸ ha0)⟩⟩
  let ε : {z : Cl H 3 (δ.δ 0).δ // z.out.cls = a ∧ IsFace R 𝒰 Λ z.out} ≃ ConsistentPerturbation.boundaryClasses R 𝒰 Λ a := Equiv.subtypeEquivRight hset
  have hX : ∀ w, R.g (R.S.A.X.PObj.levelVal 1 (x (ε.symm w))) = buildingClass δ w.1.out := fun w => by
    obtain ⟨⟨f⟩, -, -⟩ := hx (ε.symm w)
    exact (buildingClass_bld _ (T (ε.symm w)).mem).symm.trans (buildingClass_eq.2 ⟨f⟩).symm
  have hys : ∀ w, R.S.A.X.PObj.levelVal 1 (x (ε.symm w)) ∈ R.S.A.X.PObj.smoothSet := fun w => (h.mem_of_boundaryClasses hR hF hft w.2 (hX w)).1
  rw [← h.sum_outSign_eq_zero hR h1 (fun w => x (ε.symm w)) hX hys, ← finsum_comp_equiv ε.symm]
  refine finsum_congr fun w => ?_
  congr 1
  obtain ⟨⟨f⟩, h3, h4⟩ := hx (ε.symm w)
  exact Finset.sum_congr rfl fun L hL => congrArg (_ * ·) (h2 _ _ _ (hys w) ((ε.symm w).2.2.iso f) ((cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt).trans (ε.symm w).2.1) h3 h4 L hL)

end SFT
