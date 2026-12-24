import GWMemoir.General.TopologyAssembly
import GWMemoir.General.GenusFamily

/-!
# The open and closed subsets `Z_{g,m,A}`, and countable covers from countably many strata

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 1.7, Lemma 3.34.

* **`isClopen_typeClasses_family`**: the subsets `Z_{g,m,A}` of the space of stable maps are open and closed, for the
  topology of any uniformizer construction by good families with Theorem 3.13; no result on the Deligne–Mumford
  spaces is used, since the genus of the good families is constant (`GoodData.hasInvariants_of_family`).
* `CountableStrata L`: countably many deformations `v ↦ (S, j(v), M, D)`, the strata `a = 0` of uniformizing families,
  contain every stable noded surface up to isomorphism.  It follows from the second countability of the space of
  stable noded surfaces (`countableStrata_of_secondCountable`).
* **`countableGoodCover_of_strata`**: Lemma 3.34 from `CountableStrata Unit`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir.General

section Strata

variable {L : Type}

variable (L) in
/-- **Countably many deformations `v ↦ (S, j(v), M, D)`**, the strata `a = 0` of uniformizing families, contain
every stable noded surface up to isomorphism. -/
def CountableStrata : Prop :=
    ∃ 𝒮 : Set (Σ α : MarkedSurface L, LocalFamily α), 𝒮.Countable ∧
      (∀ s ∈ 𝒮, s.1.Admissible ∧ s.1.IsStable ∧ IsUniformizing .exponential s.2 ∧ s.2.𝔡.IsStronglyComplex) ∧
      ∀ β : MarkedSurface L, β.Admissible → β.IsStable → ∃ s ∈ 𝒮, ∃ o : s.2.O, o.1.1 = 0 ∧
        Nonempty (MarkedSurface.Iso β (s.1.withJ (s.2.𝔡.j o.1.2)))

/-- The strata are countably many if the space of stable noded surfaces is second countable. -/
theorem countableStrata_of_secondCountable [SecondCountableTopology (Moduli L)] (h213 : Theorem_2_13 L .exponential) :
    CountableStrata L := by
  -- a family about every class
  have h1 : ∀ q : Moduli L, ∃ s : Σ α : MarkedSurface L, LocalFamily α, ∃ (ha : s.1.Admissible)
      (hs : s.1.IsStable), q = Moduli.mk s.1 ha hs ∧ IsUniformizing .exponential s.2 ∧
        s.2.𝔡.IsStronglyComplex := fun q => by
    obtain ⟨γ, ha, hs, rfl⟩ := q.exists_rep
    obtain ⟨𝔡, hd⟩ := prop_2_7 L γ ha hs
    obtain ⟨G, hG, -⟩ := exists_gluingData ha hs 𝔡 isOpen_univ (subset_univ _)
    obtain ⟨F, hF, hun⟩ := h213 γ ha hs G
    exact ⟨⟨γ, F⟩, ha, hs, rfl, hun, by
      change F.toGluingData.𝔡.IsStronglyComplex; rw [hF, hG]; exact hd⟩
  choose s ha hs hq hun hsc using h1
  let U : Moduli L → Set (Moduli L) := fun q => range ((s q).2.cls .exponential (hun q).adm (hun q).stable)
  have hU : ∀ q, U q ∈ 𝓝 q := fun q => by
    refine (hun q).isOpenMap.isOpen_range.mem_nhds ⟨0, ?_⟩
    exact (Moduli.mk_eq_iff.2 ⟨((s q).2.isoZero .exponential).symm⟩).trans (hq q).symm
  -- the classes with `n` nodal pairs
  let N : ℕ → Set (Moduli L) := fun n => {q | (s q).1.X.nodes.ncard = n}
  have h2 : ∀ n, ∃ t ⊆ N n, t.Countable ∧ N n ⊆ ⋃ q ∈ t, U q := fun n =>
    TopologicalSpace.countable_cover_nhdsWithin fun q _ => mem_nhdsWithin_of_mem_nhds (hU q)
  choose t htN htc htU using h2
  refine ⟨s '' ⋃ n, t n, (countable_iUnion htc).image s, ?_, fun β hβ hβ' => ?_⟩
  · rintro _ ⟨q, -, rfl⟩
    exact ⟨ha q, hs q, hun q, hsc q⟩
  · obtain ⟨g⟩ := Moduli.mk_eq_iff.1 (hq (Moduli.mk β hβ hβ'))
    obtain ⟨q, hqt, o, ho⟩ := mem_iUnion₂.1 (htU β.X.nodes.ncard
      (show Moduli.mk β hβ hβ' ∈ N β.X.nodes.ncard from g.ncard_nodes))
    obtain ⟨f⟩ := Moduli.mk_eq_iff.1 ho
    have h0 : o.1.1 = 0 := (s q).2.eq_zero_of_ncard .exponential o
      (f.ncard_nodes.symm.trans (htN _ hqt).symm)
    exact ⟨s q, mem_image_of_mem s (mem_iUnion.2 ⟨_, hqt⟩), o, h0,
      ⟨f.symm.trans ((s q).2.isoStratum .exponential o h0).symm⟩⟩

end Strata

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ}

/-- **Countably many good uniformizing families cover the space `Z` of stable maps** (Lemma 3.34), for a closed
symplectic manifold `Q` and `0 < δ₀ < δ₁ < ⋯ < 2π`, if countably many strata contain every stable noded surface. -/
theorem countableGoodCover_of_strata (hS : CountableStrata Unit) (h213 : Theorem_2_13 Unit .exponential) (h0 : 0 < δ 0)
    [CompactSpace Q] (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    (hT : ∀ γ : StableMap om m 3 (δ 0), SmallDiskStructure.TorusConstituents γ.dom) :
    CountableGoodCover m om δ := by
  classical
  obtain ⟨𝒮, h𝒮c, h𝒮, hcov⟩ := hS
  obtain ⟨𝓛, h𝓛c, h𝓛⟩ := exists_countable_labels E Q
  obtain ⟨T⟩ := exists_targetCoordinates (E := E) (Q := Q)
  have hCS : ∀ s : 𝒮, Nonempty (ClassSpace s.1.1.X (δ 0) (T.I → E × ℝ)) := fun s =>
    nonempty_classSpace s.1.1.X h0 hmono hlt _
  let CS : ∀ s : 𝒮, ClassSpace s.1.1.X (δ 0) (T.I → E × ℝ) := fun s => (hCS s).some
  have hfin : ∀ s : 𝒮, (s.1.1.P ()).Finite := fun s =>
    (h𝒮 _ s.2).1.finite.subset (subset_iUnion (fun l => s.1.1.P l) ())
  choose 𝒞 h1 h2 using fun s : 𝒮 => exists_countable_unif_stratum (om := om) h213 h0 hmono hlt hT (hfin s)
    s.1.2.𝔡 (h𝒮 _ s.2).2.2.2 T (CS s) h𝓛c
  have := h𝒮c.to_subtype
  refine ⟨⋃ s, 𝒞 s, countable_iUnion h1, fun z => ?_⟩
  obtain ⟨⟨γ, n⟩, rfl⟩ := (stableMaps om m δ).toGroupoidStr.surjective_π z
  obtain ⟨A, hA, hAℓ⟩ := exists_isStabilization_labels le_rfl γ h𝓛
  obtain ⟨s, hs, o, ho, ⟨G⟩⟩ := hcov (stabSurface γ A) (admissible_stabSurface hA.toIsPartialStabilization)
    (isStable_stabSurface hA)
  obtain ⟨μ, hμ, hμn, ℓ, η, u, hf⟩ := exists_framed h0 hmono hlt T γ hA hAℓ (CS ⟨s, hs⟩) s.2.𝔡
    (s.2.v_mem o) ((h𝒮 s hs).2.2.1.autExtends o ho) G
  obtain ⟨Ψ, hΨ, q, hq⟩ := h2 ⟨s, hs⟩ μ hμ hμn ℓ _ η γ u hf
  exact ⟨Ψ, mem_iUnion.2 ⟨_, hΨ⟩, q, hq.trans ((namedCategory_π_eq_iff le_rfl _ _).2 ⟨StableMap.Iso.refl γ⟩)⟩

/-- Along a good uniformizing family the invariants are constant. -/
theorem hasInvariants_unif_iff_family {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} {g : ℤ}
    {A : Module.Dual ℝ (DeRhamH2 E Q)} (Ψ : (goodUniformizers om m δ).Unif) (q q' : Ψ.1.O) :
    HasInvariants h0 h1 g A (Ψ.1.obj q).1 ↔ HasInvariants h0 h1 g A (Ψ.1.obj q').1 := by
  obtain ⟨_, a, -, α, D, -, o, β, hβ, hT, V, rfl⟩ := Ψ
  exact (GoodData.hasInvariants_of_family hT _).trans (GoodData.hasInvariants_of_family hT _).symm

/-- **`Z_{g,m,A}` is open and closed in `Z`.** -/
theorem isClopen_typeClasses_family {CS : CSPred (goodUniformizers om m δ)}
    (hB : (goodUniformizers om m δ).HasClassUniformizers) (H : Thm313 (goodUniformizers om m δ) CS)
    (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (A : Module.Dual ℝ (DeRhamH2 E Q)) :
    @IsClopen _ (orbitTop H hB) (typeClasses m om h0 h1 g A) := by
  let _inst := orbitTop H hB
  -- a set which contains with a member of a family the whole family is open
  have key : ∀ S : Set (stableMaps om m δ).OrbitSpace,
      (∀ (Ψ : (goodUniformizers om m δ).Unif) (q q' : Ψ.1.O),
        (stableMaps om m δ).π (Ψ.1.obj q) ∈ S → (stableMaps om m δ).π (Ψ.1.obj q') ∈ S) → IsOpen S := by
    intro S hS
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    obtain ⟨Ψ, q, rfl⟩ := exists_unif_eq hB z
    refine mem_of_superset ((isOpen_image_orbitTop H hB Ψ isOpen_univ).mem_nhds ⟨q, mem_univ _, rfl⟩) ?_
    rintro _ ⟨q', -, rfl⟩
    exact hS Ψ q q' hz
  refine ⟨⟨key _ fun Ψ q q' hq hq' => hq ?_⟩, key _ fun Ψ q q' hq => ?_⟩
  · exact mem_typeClasses.2 ((hasInvariants_unif_iff_family Ψ q' q).1 (mem_typeClasses.1 hq'))
  · exact mem_typeClasses.2 ((hasInvariants_unif_iff_family Ψ q q').1 (mem_typeClasses.1 hq))

end GWMemoir.General
