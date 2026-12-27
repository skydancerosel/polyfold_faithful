import SFT.Lift.CoveringPolyfold
import SFT.Lift.TotalPolyfold

/-!
# Smaller families of uniformizers and centred uniformizers

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (2021), Definitions 17.1.6, 17.1.8 and 17.8.13, Theorem 17.1.26. In Definition 17.8.13 the uniformizers at `β` are centred at `β`, so a uniformizer
construction which also has other uniformizers in `F(β)` has to be restricted to the centred ones. Here it is shown that this does not change the polyfold class, for `C` and for the category of elements `∫D`.

* `restrictF_polyfoldClass`, `restrictF_isZhou_iff`: let `F'(α) ⊆ F(α)` be smaller sets of uniformizers whose footprints cover `|C|`. The polyfold structures `(F, M)` and `(F', M)` satisfy the Zhou condition
  simultaneously and define the same polyfold class on `|C|`.
* `LocalSystem.restrictF`: a local system over `(F, M)` as one over `(F', M)`. **`LocalSystem.total_restrictF`**: the topology of `|∫D|` is the same.
* `centredF`: `F'(α) = {Ψ ∈ F(α) | Ψ is centred at α}`. **`LocalSystem.centredFunctor`**: if every class of `C` has a centred uniformizer and no `D(α)` is empty, then `∫D → C` is a proper polyfold covering functor
  over the polyfold structure given by the centred uniformizers. It is not required that every object has a uniformizer.
* **`LocalSystem.totalPolyfold_restrictF_class`**: the polyfold class of `∫D` is the same for `F` and for `F'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Topology TopologicalSpace
open Polyfold Polyfold.EpGroupoid.Examples

noncomputable section

universe u

namespace SFT

variable {C : GCT.{u}} {S : C.PolyfoldConstruction}

/-! ## 1. The polyfold class for smaller families -/

section Class

variable {F' : C.Obj → Set C.LocalUniformizer} (hF' : ∀ α, F' α ⊆ S.F α)

/-- A covering family of `(F', M)` as one of `(F, M)`. -/
def famOfRestrict (c : (S.restrictF F' hF').CoveringFamily) : S.CoveringFamily := ⟨c.ι, fun i => S.unifOfSubset hF' (c.Ψ i), c.cover⟩

theorem modelEP_restrictF {ι : Type u} (Ψ : ι → (S.restrictF F' hF').Unif) : (S.restrictF F' hF').modelEP Ψ = S.modelEP fun i => S.unifOfSubset hF' (Ψ i) := rfl

/-- **`(F, M)` and `(F', M)` satisfy the Zhou condition simultaneously.** -/
theorem restrictF_isZhou_iff (hcov : (S.restrictF F' hF').HasCoveringUniformizers) : (S.restrictF F' hF').IsZhou ↔ S.IsZhou := by
  obtain ⟨c⟩ := (GCT.PolyfoldConstruction.toUniformizerConstruction _).exists_coveringFamily_iff.2 hcov
  exact ⟨fun h => ⟨famOfRestrict hF' c, h.model c⟩, fun h => ⟨c, h.model (famOfRestrict hF' c)⟩⟩

/-- **`(F, M)` and `(F', M)` define the same polyfold class on `|C|`.** -/
theorem restrictF_polyfoldClass (h' : (S.restrictF F' hF').IsZhou) (h : S.IsZhou) : (S.restrictF F' hF').polyfoldClass h' = S.polyfoldClass h := by
  obtain ⟨c, -⟩ := id h'
  exact ((S.restrictF F' hF').polyfoldClass_eq h' c).symm.trans (S.polyfoldClass_eq h (famOfRestrict hF' c))

end Class

/-- The uniformizers in `F(α)` which are centred at `α`. -/
def centredF (S : C.PolyfoldConstruction) (α : C.Obj) : Set C.LocalUniformizer := {Ψ | Ψ ∈ S.F α ∧ Ψ.toUniformizer.IsCentredAt α}

theorem centredF_subset (α : C.Obj) : centredF S α ⊆ S.F α := fun _ h => h.1

/-- The polyfold structure given by the centred uniformizers. -/
abbrev centredStructure (S : C.PolyfoldConstruction) : C.PolyfoldConstruction := S.restrictF (centredF S) centredF_subset

variable (S) in
/-- Every class of `C` contains an object `β` with a uniformizer in `F(β)` which is centred at `β`. -/
def HasCentredClasses : Prop := ∀ z : C.OrbitSpace, ∃ β, C.toGroupoidStr.π β = z ∧ (centredF S β).Nonempty

theorem HasCentredClasses.hasCentredUniformizers (h : HasCentredClasses S) : LocalSystem.HasCentredUniformizers (centredStructure S) := fun z => by
  obtain ⟨β, rfl, Ψ, hΨ⟩ := h z
  obtain ⟨o, ho, hf⟩ := hΨ.2
  exact ⟨⟨Ψ, β, hΨ⟩, o, hf, congrArg C.toGroupoidStr.π ho⟩

/-- The footprints of the centred uniformizers cover `|C|` if every class has one. -/
theorem HasCentredClasses.hcov (h : HasCentredClasses S) : (centredStructure S).HasCoveringUniformizers := eq_univ_of_forall fun z => by
  obtain ⟨Ψ, o, -, rfl⟩ := h.hasCentredUniformizers z
  exact mem_iUnion.2 ⟨Ψ, Ψ.1.π_obj_mem_footprint o⟩

namespace LocalSystem

variable {D : FiberFunctor C.toGroupoidalCategory} (L : LocalSystem S D)

/-! ## 2. Local systems over smaller families -/

section Restrict

variable {F' : C.Obj → Set C.LocalUniformizer} (hF' : ∀ α, F' α ⊆ S.F α)

/-- **A local system over `(F, M)` is one over `(F', M)`.** -/
def restrictF : LocalSystem (S.restrictF F' hF') D where
  Sh Ψ := L.Sh (S.unifOfSubset hF' Ψ)
  act Ψ := L.act (S.unifOfSubset hF' Ψ)
  fin Ψ := L.fin (S.unifOfSubset hF' Ψ)
  T Ψ := L.T (S.unifOfSubset hF' Ψ)
  equivariant Ψ := L.equivariant (S.unifOfSubset hF' Ψ)
  locallyConstant Ψ Ψ' := L.locallyConstant (S.unifOfSubset hF' Ψ) (S.unifOfSubset hF' Ψ')

/-- **The topology of `|∫D|` is the same for `F` and for `F'`** if the footprints of `F'` cover `|C|`. -/
theorem topE_restrictF (hcov : (S.restrictF F' hF').HasCoveringUniformizers) : (L.restrictF hF').topE = L.topE := by
  refine TopologicalSpace.ext_iff.2 fun W => ⟨fun h => L.isOpen_topE_iff.2 fun Ψ d => ?_, fun h => (L.restrictF hF').isOpen_topE_iff.2 fun Ψ d => (L.isOpen_topE_iff.1 h) (S.unifOfSubset hF' Ψ) d⟩
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨Ψ', hΨ'⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ (C.toGroupoidStr.π (Ψ.1.obj x)))
  obtain ⟨x', h1⟩ := Ψ'.1.mem_footprint_iff.1 hΨ'
  obtain ⟨φ, h2, h3⟩ := (C.toGroupoidStr.π_eq_π_iff).1 h1.symm
  let Φ := S.unifOfSubset hF' Ψ'
  let a : S.Tr Ψ Φ := S.toTr ⟨x, φ, x', h2, h3⟩
  have h4 : IsOpen (L.q Φ (L.tr a d) ⁻¹' W) := (L.restrictF hF').isOpen_topE_iff.1 h Ψ' (L.tr a d)
  have h5 : {b : S.Tr Ψ Φ | b.src ∈ L.q Ψ d ⁻¹' W} ∈ 𝓝 a := by
    have h6 : L.q Φ (L.tr a d) x' ∈ W := by
      rw [← L.q_eq_iff.2 ⟨a, rfl, rfl, rfl⟩]
      exact hx
    filter_upwards [L.eventually_tr a d, (h4.preimage (S.continuous_trTgt Ψ Φ)).mem_nhds h6] with b hb hb'
    have h7 : L.q Ψ d b.src = L.q Φ (L.tr a d) b.tgt := L.q_eq_iff.2 ⟨b, rfl, rfl, hb⟩
    change L.q Ψ d b.src ∈ W
    rw [h7]
    exact hb'
  have h8 := (S.isLocalScDiffeo_trSrc Ψ Φ).isOpenMap.image_mem_nhds h5
  refine Filter.mem_of_superset h8 ?_
  rintro _ ⟨b, hb, rfl⟩
  exact hb

theorem gct_ext {A : GroupoidalCategory.{u}} {t t' : TopologicalSpace A.toGroupoidStr.OrbitSpace} (h : t = t') (m : @MetrizableSpace _ t) (m' : @MetrizableSpace _ t') :
    (@GCT.mk A t m) = @GCT.mk A t' m' := by subst h; rfl

/-- **`∫D` is the same groupoidal category with topology for `F` and for `F'`.** -/
theorem total_restrictF (hcov : (S.restrictF F' hF').HasCoveringUniformizers) (hcov' : S.HasCoveringUniformizers) : (L.restrictF hF').total hcov = L.total hcov' :=
  gct_ext (L.topE_restrictF hF' hcov) _ _

/-- The uniformizers `Ψ_d` of `∫D` with `Ψ ∈ F'`. -/
def restrictTotalF (hcov' : S.HasCoveringUniformizers) (e : D.EObj) : Set (L.total hcov').LocalUniformizer :=
  {Φ | ∃ i : L.Idx, i.1.1 ∈ F' e.1 ∧ (∃ x, L.pt i.1 i.2 x = e) ∧ Φ = L.sheet hcov' i.1 i.2}

include hF' in
theorem restrictTotalF_subset (hcov' : S.HasCoveringUniformizers) (e : D.EObj) : L.restrictTotalF (F' := F') hcov' e ⊆ (L.totalPolyfold hcov').F e :=
  fun _ ⟨i, h1, h2, h3⟩ => ⟨i, hF' _ h1, h2, h3⟩

/-- The footprints of the `Ψ_d` with `Ψ ∈ F'` cover `|∫D|`. -/
theorem restrictTotalF_hcov (hcov : (S.restrictF F' hF').HasCoveringUniformizers) (hcov' : S.HasCoveringUniformizers) :
    ((L.totalPolyfold hcov').restrictF (L.restrictTotalF (F' := F') hcov') (L.restrictTotalF_subset hF' hcov')).HasCoveringUniformizers := by
  refine eq_univ_of_forall fun z => ?_
  induction z using Quotient.inductionOn with | h e => ?_
  obtain ⟨Ψ, hΨ⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ (C.toGroupoidStr.π e.1))
  obtain ⟨x, hx⟩ := Ψ.1.mem_footprint_iff.1 hΨ
  obtain ⟨φ, h1, h2⟩ := (C.toGroupoidStr.π_eq_π_iff).1 hx.symm
  let Φ := S.unifOfSubset hF' Ψ
  obtain ⟨d, hd⟩ := exists_pt (L := L) (Ψ := Φ) (x := x) (e := D.act φ e h1.symm) h2
  obtain ⟨α, hα⟩ := Ψ.2
  obtain ⟨y, rfl⟩ := S.isAt α Ψ.1 (hF' α hα)
  refine mem_iUnion.2 ⟨⟨L.sheet hcov' Φ d, L.pt Φ d y, ⟨Φ, d⟩, hα, ⟨y, rfl⟩, rfl⟩, ?_⟩
  refine (L.sheet hcov' Φ d).mem_footprint_iff.2 ⟨x, ?_⟩
  exact (D.groupoid.π_eq_π_iff.2 (FiberFunctor.isomorphic_iff.2 ⟨φ, h1.symm, hd.symm⟩)).symm

/-- **The polyfold class of `∫D` is the same for all uniformizers `Ψ_d` and for those with `Ψ ∈ F'`.** -/
theorem totalPolyfold_restrictF_class (hcov : (S.restrictF F' hF').HasCoveringUniformizers) (hcov' : S.HasCoveringUniformizers) (h : (L.totalPolyfold hcov').IsZhou) :
    ∃ h' : ((L.totalPolyfold hcov').restrictF (L.restrictTotalF (F' := F') hcov') (L.restrictTotalF_subset hF' hcov')).IsZhou,
      ((L.totalPolyfold hcov').restrictF (L.restrictTotalF (F' := F') hcov') (L.restrictTotalF_subset hF' hcov')).polyfoldClass h' = (L.totalPolyfold hcov').polyfoldClass h :=
  ⟨(restrictF_isZhou_iff _ (L.restrictTotalF_hcov hF' hcov hcov')).2 h, restrictF_polyfoldClass _ _ h⟩

end Restrict

/-! ## 3. The proper covering functor over the centred uniformizers -/

/-- Transport of a proper polyfold covering functor along an equality of the topologies of the source. -/
def castFunctor {A : GroupoidalCategory.{u}} {t t' : TopologicalSpace A.toGroupoidStr.OrbitSpace} (h : t = t') (m : @MetrizableSpace _ t) (m' : @MetrizableSpace _ t')
    (P : ProperPolyfoldCoveringFunctor (@GCT.mk A t m) C) : ProperPolyfoldCoveringFunctor (@GCT.mk A t' m') C := gct_ext h m m' ▸ P

theorem castFunctor_spec {A : GroupoidalCategory.{u}} {t t' : TopologicalSpace A.toGroupoidStr.OrbitSpace} (h : t = t') (m : @MetrizableSpace _ t) (m' : @MetrizableSpace _ t')
    (P : ProperPolyfoldCoveringFunctor (@GCT.mk A t m) C) : (castFunctor h m m' P).P = P.P ∧ (castFunctor h m m' P).S.SB = P.S.SB := by subst h; exact ⟨rfl, rfl⟩

variable [∀ α, Nonempty (D.V α)] (h : HasCentredClasses S)

/-- The covering functor over the centred uniformizers, on `∫D` with the topology defined by them. -/
def centredFunctorAux : ProperPolyfoldCoveringFunctor ((L.restrictF centredF_subset).total h.hcov) C where
  P := (L.restrictF centredF_subset).totalProj _
  isProperCovering := (L.restrictF centredF_subset).isProperCoveringGCT _ h.hasCentredUniformizers
  S := (L.restrictF centredF_subset).coveringStructure _ fun _ _ hΨ => hΨ.2

/-- **`∫D → C` is a proper polyfold covering functor** (Definition 17.8.13), over the polyfold structure of `C` given by the centred uniformizers of `S`. Hypotheses: every class of `C` has a centred
uniformizer, and no `D(α)` is empty. The topology of `|∫D|` is the one defined by all uniformizers of `S`. -/
def centredFunctor (hcov : S.HasCoveringUniformizers) : ProperPolyfoldCoveringFunctor (L.total hcov) C :=
  castFunctor (L.topE_restrictF centredF_subset h.hcov) _ _ (L.centredFunctorAux h)

/-- The functor is the projection `(α, d) ↦ α`, and the polyfold structure of `C` is that of the centred uniformizers. -/
theorem centredFunctor_spec (hcov : S.HasCoveringUniformizers) : (L.centredFunctor h hcov).P = L.totalProj hcov ∧ (L.centredFunctor h hcov).S.SB = centredStructure S :=
  castFunctor_spec (L.topE_restrictF centredF_subset h.hcov) _ _ (L.centredFunctorAux h)

end LocalSystem

end SFT
