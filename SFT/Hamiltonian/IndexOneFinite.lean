import SFT.Hamiltonian.IndexSolutions
import SFT.Hamiltonian.RigidCount
import SFT.Lift.PerturbationOriented
import Polyfold.Chapter9.SheetMeasure
import Polyfold.Chapter15.CylinderPointEnds

/-!
# The rigid curves of a class are finitely many

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definition 9.1.2; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2.

* `EpGroupoid.finite_orbitSupp_of_dim_zero`: a compact tame branched ep⁺-subgroupoid of dimension zero consists of finitely many orbits;
* **`ConsistentPerturbation.finite_index_one`**: for a consistent perturbation of `∂̄_J̃`, every class contains finitely many isomorphism classes of solutions with `ind D = 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology

noncomputable section

namespace Polyfold.EpGroupoid

universe u

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor} {Θ : Obj → ℚ}

/-- **A compact tame branched ep⁺-subgroupoid of dimension zero consists of finitely many orbits.** Near a point of the support, the support is a finite union of submanifolds of dimension zero, which are discrete. -/
theorem finite_orbitSupp_of_dim_zero (hf : X.IsFunctorial Θ) (ht : X.IsTameBranched Θ) (hd : X.IsNDimensional Θ 0) (hc : X.IsCompactBranched Θ) : (X.orbitSupp Θ).Finite := by
  classical
  have key : ∀ x ∈ supp Θ, ∃ V : Set Obj, IsOpen V ∧ x ∈ V ∧ supp Θ ∩ V ⊆ {x} := fun x hx => by
    obtain ⟨B⟩ := ht x hx
    have hB := LocalBranchingStructure.isOfDim_of_isNDimensional hd B.toLocalBranchingStructure
    choose V hV hxV hs using fun i => MPolyfold.exists_isOpen_inter_subset_singleton_of_dim_zero (hB i) (B.hasTameInducedStructure i) (B.mem_M i)
    refine ⟨B.U ∩ ⋂ i, V i, B.isOpen_U.inter (isOpen_iInter_of_finite hV), ⟨B.mem_U, mem_iInter.2 hxV⟩, fun y ⟨hy, hyU, hyV⟩ => ?_⟩
    obtain ⟨i, hi⟩ := (B.mem_supp_iff hyU).1 hy
    exact hs i ⟨hi, mem_iInter.1 hyV i⟩
  choose! V hV hxV hs using key
  obtain ⟨t, hsup, htf, hsub⟩ := IsCompact.elim_finite_subcover_image (s := X.orbitSupp Θ) hc (b := supp Θ) (c := fun x => X.π '' V x) (fun x hx => X.proposition_7_1_8 _ (hV x hx)) (by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion₂.2 ⟨x, hx, x, hxV x hx, rfl⟩)
  refine (htf.image X.π).subset ?_
  intro z hz
  obtain ⟨x, hxt, y, hy, rfl⟩ := mem_iUnion₂.1 (hsub hz)
  have hz' : y ∈ supp Θ := by rw [← X.preimage_π_orbitSupp hf]; exact hz
  exact ⟨x, hxt, congrArg X.π (hs x (hsup hxt) ⟨hz', hy⟩).symm⟩

end Polyfold.EpGroupoid

namespace SFT

open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle Building SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

/-- **The rigid curves of a class are finitely many**: in every class there are finitely many isomorphism classes of solutions with `ind D = 1`. They are the solutions where the section `∂̄_J̃` on the space of stable buildings has index zero. -/
theorem ConsistentPerturbation.finite_index_one (h : ConsistentPerturbation R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (a : BClass H) :
    {z : Cl H 3 (δ.δ 0).δ | z.out.cls = a ∧ IsSolutionFor 𝒰 Λ z.out ∧ HasInd R z.out 1}.Finite := by
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  obtain ⟨h0, h1, h2, h3⟩ := h.isTameBranched_index hn hR a 0
  have h4 := (finite_orbitSupp_of_dim_zero h0.isFunctorial h1 h2 h3).image R.S.γ
  refine Finite.of_finite_image (f := fun z : Cl H 3 (δ.δ 0).δ => buildingClass δ z.out) (h4.subset ?_) fun z _ w _ hzw => ?_
  · rintro _ ⟨z, ⟨h5, h6, h7⟩, rfl⟩
    obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ z.out)
    obtain ⟨-, -, h8, h9, -⟩ := h.exists_level hR hF h6 hx
    have h10 : x ∈ indexClassPart R 𝒰 a ((0 : ℕ) : ℤ) := (mem_indexClassPart_iff hft h8).2 ⟨⟨show R.g x ∈ 𝒰 from hx ▸ h6.1, (z.out, none), hx.symm, h5⟩, by
      have := h.isIndexAt_of_hasInd hR hF h6 h7 hx
      simpa using this⟩
    refine ⟨R.S.A.X.π x, ⟨x, ?_, rfl⟩, hx⟩
    change (0 : ℚ) < indicator _ _ x
    rw [indicator_of_mem h10]
    exact_mod_cast h9
  · have h5 := toCl_eq_iff.2 (buildingClass_eq.1 hzw)
    rwa [toCl_out, toCl_out] at h5

end SFT
