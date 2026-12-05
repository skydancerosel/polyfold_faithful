import GWMemoir.TorusIntegralDomain

/-!
# Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})`: the groupoid of the model and the sheets of `Θ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); in the
book, Definition 9.5.6 (2021 p. 439) and Theorem 9.5.4 (p. 438).

* `measure_univ_eq_of_local` (generic): a signed measure on a compact space whose values on the
  Borel subsets of the members of an open cover are given by a finitely additive `ν` has total
  mass `ν(univ)` (a finite subcover, and the pieces `K ∩ Oⱼ`).
* `torusSEP_src_eq_tgt`, `torusSEP_mor_eq`: every morphism of the model `X_Ψ` is a unit, so the
  isotropy groups are trivial (`card_isotropy_torusSEP`) and `π : X_Ψ → |X_Ψ|` is injective
  (`torusSEP_π_injective`).
* `LocalBranchingStructure.M_eq_of_indicator`: for `Θ` the indicator of a set `Z`, the sheets of
  every local branching structure at `x ∈ Z` are `Z ∩ U(x)`, and their weights sum to `1`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace MeasureTheory

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ### A signed measure from local values -/

section Glue

variable {S : Type*} [TopologicalSpace S] [m : MeasurableSpace S]

/-- **A signed measure from its values near every point** (the gluing in the proof of Theorem
9.5.4, 2021 p. 438): if `S` is compact, Borel sets are measurable, `ν` is additive on disjoint
Borel sets, and near every point `μ` agrees with `ν` on the Borel subsets of an open set, then
`μ(S) = ν(S)`. -/
theorem measure_univ_eq_of_local [CompactSpace S] (hb : ∀ K, MeasurableSet[borel S] K →
      MeasurableSet K) (μ : SignedMeasure S) (ν : Set S → ℝ) (hν0 : ν ∅ = 0)
    (hνadd : ∀ K₁ K₂, MeasurableSet[borel S] K₁ → MeasurableSet[borel S] K₂ →
      Disjoint K₁ K₂ → ν (K₁ ∪ K₂) = ν K₁ + ν K₂)
    (hloc : ∀ s : S, ∃ O : Set S, IsOpen O ∧ s ∈ O ∧
      ∀ K, MeasurableSet[borel S] K → K ⊆ O → μ K = ν K) :
    μ univ = ν univ := by
  classical
  choose O hO hsO hμO using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO
    (fun s _ => mem_iUnion.2 ⟨s, hsO s⟩)
  have key : ∀ t' : Finset S, ∀ K, MeasurableSet[borel S] K → K ⊆ ⋃ s ∈ t', O s →
      μ K = ν K := by
    intro t'
    induction t' using Finset.induction_on with
    | empty =>
      intro K _ hK
      have : K = ∅ := by
        refine eq_empty_of_subset_empty (hK.trans ?_)
        simp
      subst this
      rw [hν0]; exact μ.empty
    | insert a t' ha ih =>
      intro K hKm hK
      have hOa : MeasurableSet[borel S] (O a) := MeasurableSpace.measurableSet_generateFrom (hO a)
      have h1 : MeasurableSet[borel S] (K ∩ O a) := hKm.inter hOa
      have h2 : MeasurableSet[borel S] (K \ O a) := hKm.diff hOa
      have hdis : Disjoint (K ∩ O a) (K \ O a) :=
        disjoint_left.2 fun _ h h' => h'.2 h.2
      have hKeq : K = (K ∩ O a) ∪ (K \ O a) := (inter_union_sdiff K (O a)).symm
      have hsub : K \ O a ⊆ ⋃ s ∈ t', O s := fun y hy => by
        have := hK hy.1
        simp only [Finset.mem_insert, mem_iUnion, exists_prop] at this
        obtain ⟨s, hs, hys⟩ := this
        rcases hs with rfl | hs
        · exact absurd hys hy.2
        · exact mem_biUnion hs hys
      rw [hKeq, VectorMeasure.of_union hdis (hb _ h1) (hb _ h2), hνadd _ _ h1 h2 hdis,
        hμO a _ h1 inter_subset_right, ih _ h2 hsub]
  exact key t _ MeasurableSet.univ ht

end Glue

/-! ### The groupoid of the model `X_Ψ` -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q : TorusQ L} (A : SectionAtlas (E := E) sphere3 (fun _ => q))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ)

local notation "SEPT" => torusSEP L hsq hskew A δ h0 hmono d

/-- **A morphism of the model `X_Ψ` has equal source and target**: the morphisms of the stable
maps `π ∘ ξ` are units and `Ψ` is injective on objects. -/
theorem torusSEP_src_eq_tgt (φ : (SEPT).Mor) : (SEPT).X.src φ = (SEPT).X.tgt φ := by
  obtain ⟨⟨⟨⟩, ⟨⟩⟩, tr⟩ := φ
  have h4 := tr.src_mor.symm.trans ((torusCat_src_eq_tgt tr.mor).trans tr.tgt_mor)
  have h5 := (Subtype.val ((ofProposition_3_39
    (torusFb L hsq hskew (torusJ L J₀ hsq) A δ h0 hmono d)
    (torusFb_proposition_3_39 L hsq hskew (torusJ L J₀ hsq) A δ h0 hmono d)).modelBase
      (torusCover L hsq hskew (torusJ L J₀ hsq) A δ h0 hmono d).Ψ PUnit.unit)).injective_obj h4
  change (⟨PUnit.unit, tr.src⟩ : (SEPT).Obj) = ⟨PUnit.unit, tr.tgt⟩
  rw [h5]

/-- **A morphism of the model `X_Ψ` is determined by its source.** -/
theorem torusSEP_mor_eq (φ ψ : (SEPT).Mor) (h : (SEPT).X.src φ = (SEPT).X.src ψ) : φ = ψ := by
  obtain ⟨⟨⟨⟩, ⟨⟩⟩, tr⟩ := φ
  obtain ⟨⟨⟨⟩, ⟨⟩⟩, tr'⟩ := ψ
  have hs : tr.src = tr'.src := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  have ht : tr.tgt = tr'.tgt := by
    have e1 := torusSEP_src_eq_tgt L hsq hskew A δ h0 hmono d ⟨(PUnit.unit, PUnit.unit), tr⟩
    have e2 := torusSEP_src_eq_tgt L hsq hskew A δ h0 hmono d ⟨(PUnit.unit, PUnit.unit), tr'⟩
    have := e1.symm.trans (h.trans e2)
    exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
  have hm : tr.mor = tr'.mor := by
    rw [torusCat_mor_eq_unit tr.mor, torusCat_mor_eq_unit tr'.mor]
    congr 1
    exact tr.src_mor.trans ((congrArg _ hs).trans tr'.src_mor.symm)
  have : tr = tr' := GroupoidStr.TransitionSet.ext hs hm ht
  subst this
  rfl

/-- **The isotropy groups of the model `X_Ψ` are trivial.** -/
theorem card_isotropy_torusSEP (x : (SEPT).Obj) : Nat.card ((SEPT).X.Isotropy x) = 1 := by
  have : Subsingleton ((SEPT).X.Isotropy x) := ⟨fun g h => GroupoidStr.Isotropy.ext
    (torusSEP_mor_eq L hsq hskew A δ h0 hmono d _ _ (g.src_val.trans h.src_val.symm))⟩
  have : Nonempty ((SEPT).X.Isotropy x) := ⟨1⟩
  exact Nat.card_unique

/-- **`π : X_Ψ → |X_Ψ|` is injective.** -/
theorem torusSEP_π_injective : Injective (SEPT).X.π := fun x y h => by
  obtain ⟨φ, rfl, rfl⟩ := ((SEPT).X.π_eq_π_iff).1 h
  exact torusSEP_src_eq_tgt L hsq hskew A δ h0 hmono d φ

/-! ### The sheets of an indicator function -/

namespace EpLocal

open Polyfold.EpGroupoid

universe u

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}

open scoped Classical in
/-- **The sheets of a local branching structure of an indicator function**: for `Θ = 1_Z` and
`x ∈ Z`, every sheet is `Z ∩ U(x)` and the weights sum to `1`. -/
theorem M_eq_of_indicator {Z : Set Obj} {Θ : Obj → ℚ} (hΘ : Θ = Z.indicator 1) {x : Obj}
    (C : X.LocalBranchingStructure Θ x) (hx : x ∈ Z) :
    (∀ i, C.M i = Z ∩ C.U) ∧ ∑ i, C.σ i = 1 := by
  have hsum : ∑ i, C.σ i = 1 := by
    have h := C.eq_sum x C.mem_U
    rw [congrFun hΘ x, indicator_of_mem hx, Finset.filter_true_of_mem fun i _ => C.mem_M i] at h
    exact h.symm
  refine ⟨fun i => ?_, hsum⟩
  ext y
  constructor
  · intro hy
    refine ⟨?_, C.subset_U i hy⟩
    by_contra hZ
    have h := C.eq_sum y (C.subset_U i hy)
    rw [congrFun hΘ y, indicator_of_notMem hZ] at h
    have hpos : 0 < ∑ j with y ∈ C.M j, C.σ j :=
      Finset.sum_pos (fun j _ => C.σ_pos j) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩⟩
    exact absurd h.symm (ne_of_gt hpos)
  · rintro ⟨hyZ, hyU⟩
    by_contra hy
    have h := C.eq_sum y hyU
    rw [congrFun hΘ y, indicator_of_mem hyZ] at h
    have hle : ∑ j with y ∈ C.M j, C.σ j < ∑ j, C.σ j := by
      refine Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _) (i := i) (Finset.mem_univ _)
        (fun h' => hy (Finset.mem_filter.1 h').2) (C.σ_pos i) fun j _ _ => (C.σ_pos j).le
    rw [hsum] at hle
    exact absurd h.symm (ne_of_lt hle)

end EpLocal

end GWMemoir
