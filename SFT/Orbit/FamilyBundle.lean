import SFT.Orbit.StrongImprinting
import SFT.Orbit.FamilyTools
import Polyfold.Chapter4.LocalStrongBundle

/-!
# Strong bundles defined by families of projections

Fish–Hofer, *Polyfold and SFT Notes I* (arXiv 1806.07025), Definition 5.8 and Theorem 5.9, in the situation of
*Notes II* (arXiv 1808.04939), Theorem 2.12: the base is an open set `B` of a finite-dimensional space `W`, and `π = id`.

* `isStrongBundleMapOn_fam`: a family `a ↦ T(a) : F → F'` of sc-operators in the class `IsScFam n` for all `n` defines the strong
  bundle map `(a, ξ) ↦ (a, T(a) ξ)` of `B ◁ F` to `B ◁ F'`.
* `sigProj G : (Σ a, G a) → B`, for a family of vector spaces `G a`, `a ∈ B`, with its fibre structure.
* `FamSplit T G`: linear maps `plus a : F₀ → G a` and `co a : G a → F₀` with `plus a ∘ co a = id` and `co a ∘ plus a = T(a)`.
* **`FamSplit.isSBImprinting`**: `(a, ξ) ↦ (a, plus a ξ)` is an SB-imprinting onto `Σ a, G a`, with the global coretraction
  `(a, ζ) ↦ (a, co a ζ)`; the quotient topology is metrizable (`FamSplit.isEmbedding_coMap`).
* `FamSplit.bundle`, `FamSplit.isSBImprintedStructure`, `FamSplit.bundle_unique`: the strong bundle over `B`.
* `FamSplit.mem_levelSet_zero_iff`, `FamSplit.mem_levelSet_one_iff`: `(a, ζ)` is on level `m` of the filtration `i = 0, 1` if and
  only if `co a ζ ∈ F_{m+i}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open Polyfold GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {B : Set W}

/-- An open set of a finite-dimensional space as a base. -/
theorem relOpen_const (hB : IsOpen B) : IsRelOpenInQuadrant (ScBanach.const W) univ B :=
  ⟨isPartialQuadrant_univ _, B, hB, (inter_univ _).symm⟩

/-- The total space `B × F₀`. -/
def TrivTot (B : Set W) (F : ScBanach) : Type := B × F 0

instance (F : ScBanach) : TopologicalSpace (TrivTot B F) := inferInstanceAs (TopologicalSpace (B × F 0))

instance (F : ScBanach) : TopologicalSpace.MetrizableSpace (TrivTot B F) :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace (B × F 0))

instance (F : ScBanach) : T2Space (TrivTot B F) := inferInstanceAs (T2Space (B × F 0))

instance (F : ScBanach) : ParacompactSpace (TrivTot B F) := inferInstanceAs (ParacompactSpace (B × F 0))

/-- The projection `B × F₀ → B`. -/
def trivProj (B : Set W) (F : ScBanach) : TrivTot B F → B := LocalBundle.proj (E := ScBanach.const W) (F := F)

@[simp] theorem trivProj_mk (F : ScBanach) (a : B) (ξ : F 0) : trivProj B F (a, ξ) = a := rfl

instance (F : ScBanach) (x : B) : AddCommGroup (trivProj B F ⁻¹' {x}) :=
  (LocalBundle.fibEquiv (E := ScBanach.const W) (F := F) x).addCommGroup

instance (F : ScBanach) (x : B) : Module ℝ (trivProj B F ⁻¹' {x}) :=
  (LocalBundle.fibEquiv (E := ScBanach.const W) (F := F) x).module ℝ

/-- The fibre `F₀`. -/
def trivFib (F : ScBanach) (x : B) : (trivProj B F ⁻¹' {x}) ≃ₗ[ℝ] F 0 :=
  (LocalBundle.fibEquiv (E := ScBanach.const W) (F := F) x).linearEquiv ℝ

theorem coe_trivFib_symm (F : ScBanach) (x : B) (v : F 0) : ((trivFib F x).symm v : TrivTot B F) = (x, v) := rfl

theorem trivFib_apply (F : ScBanach) (x : B) (y : trivProj B F ⁻¹' {x}) : trivFib F x y = (y : TrivTot B F).2 := rfl

/-- The base as an M-polyfold: an open set of `W`, with the constant sc-structure. -/
abbrev openBase (hB : IsOpen B) (b₀ : B) : MPolyfold B := LocalBundle.basePolyfold (relOpen_const hB) b₀

/-- The trivial strong bundle `B ◁ F → B`. -/
def trivB (hB : IsOpen B) (b₀ : B) (F : ScBanach) : StrongBundle (openBase hB b₀) (trivProj B F) :=
  LocalBundle.bundle F (relOpen_const hB) b₀

/-- Its chart. -/
def trivChart (hB : IsOpen B) (b₀ : B) (F : ScBanach) : StrongBundleChart (openBase hB b₀) (trivProj B F) :=
  LocalBundle.chart (relOpen_const hB) b₀

theorem trivChart_mem (hB : IsOpen B) (b₀ : B) (F : ScBanach) : trivChart hB b₀ F ∈ (trivB hB b₀ F).atlas.charts :=
  mem_singleton _

section Maps

variable {F F' : ScBanach}

/-- `(a, ξ) ↦ (a, T(a) ξ)`. -/
def famTot (T : W → ScOperator F F') (y : TrivTot B F) : TrivTot B F' := (y.1, T y.1 0 y.2)

/-- **A smooth family of sc-operators is a strong bundle map** `B ◁ F → B ◁ F'`. -/
theorem isStrongBundleMapOn_fam (hB : IsOpen B) (b₀ : B) {T : W → ScOperator F F'}
    (hT : ∀ n, IsScFam n W F F' B T) :
    IsStrongBundleMapOn (trivB hB b₀ F) (trivB hB b₀ F') (id : B → B) (famTot T) univ := by
  classical
  have hU := relOpen_const hB
  have hsymm : ∀ p : W × F 0, p.1 ∈ B → (((trivChart hB b₀ F).toPartialEquiv.symm p).1 : W) = p.1 ∧
      ((trivChart hB b₀ F).toPartialEquiv.symm p).2 = p.2 := fun p hp => by
    constructor
    · change ((if h : p.1 ∈ B then (⟨p.1, h⟩ : B) else b₀ : B) : W) = p.1
      rw [dif_pos hp]
    · rfl
  have hrep : ∀ p : W × F 0, p.1 ∈ B → ((trivChart hB b₀ F').toPartialEquiv ∘ famTot T ∘
      (trivChart hB b₀ F).toPartialEquiv.symm) p = (p.1, T p.1 0 p.2) := fun p hp => by
    obtain ⟨h1, h2⟩ := hsymm p hp
    change ((((trivChart hB b₀ F).toPartialEquiv.symm p).1 : W), T _ 0 _) = _
    rw [h1, h2]
  have himg : (trivChart hB b₀ F).toPartialEquiv '' (trivProj B F ⁻¹' (univ : Set B)) =
      B ×ˢ (univ : Set (F 0)) := by
    ext p
    constructor
    · rintro ⟨y, -, rfl⟩; exact ⟨y.1.2, mem_univ _⟩
    · rintro ⟨h, -⟩; exact ⟨(⟨p.1, h⟩, p.2), mem_univ _, rfl⟩
  have hK : (trivChart hB b₀ F').K = B ×ˢ (univ : Set (F' 0)) := image_id _
  refine isStrongBundleMapOn_of_rep isOpen_univ (fun x _ => ?_) fun x _ => ⟨trivChart hB b₀ F, trivChart_mem hB b₀ F,
    trivChart hB b₀ F', trivChart_mem hB b₀ F', univ, isOpen_univ, mem_univ _, fun _ _ => mem_univ _, subset_rfl,
    fun _ _ => mem_univ _, ?_⟩
  · refine ⟨((trivFib F' x).symm.toLinearMap.comp (T x 0).toLinearMap).comp (trivFib F x).toLinearMap, ?_⟩
    rintro ⟨⟨a, v⟩, h⟩
    have h : a = x := h
    subst h; rfl
  · have h0 := (isScSmooth_famMap hB hT)
    have h1 : IsScSmooth (famDom F.shift B) (famMap fun a => (T a).shift) :=
      isScSmooth_famMap hB fun n => (hT n).shift
    have hd0 : famDom F B = B ×ˢ (univ : Set (F 0)) := by ext p; simp [famDom]
    have hd1 : famDom F.shift B = B ×ˢ (univ : Set (F.shift 0)) := by ext p; simp [famDom]
    refine ⟨?_, ?_, ?_⟩
    · rw [himg, hK]
      have hP := hU.prod_univ F
      refine (isScSmoothRetractMap_iff_exists hP.isScRetract).2
        ⟨fun p hp => ?_, ScRetraction.id hP, image_id _, ?_⟩
      · rw [hrep p hp.1]; exact ⟨hp.1, mem_univ _⟩
      · rw [hd0] at h0
        exact (IsScSmooth.scPair hP.isScDomain ((fstSc (ScBanach.const W) F).isScSmooth hP.isScDomain) h0).congr
          hP.isScDomain fun p hp => (hrep p hp.1).symm
    · rw [himg, hK]
      have hP := hU.prod_univ F.shift
      have hrep1 : ∀ p : W × F 1, p.1 ∈ B → shiftFiber (E := ScBanach.const W) (F := F) (E' := ScBanach.const W) (F' := F')
          ((trivChart hB b₀ F').toPartialEquiv ∘ famTot T ∘
            (trivChart hB b₀ F).toPartialEquiv.symm) p = (p.1, T p.1 1 p.2) := fun p hp => by
        have h2 := hrep (p.1, F.toBase 1 p.2) hp
        refine Prod.ext (congrArg (fun q : W × F' 0 => q.1) h2) ?_
        refine (congrArg (fun q : W × F' 0 => invFun (F'.toBase 1) q.2) h2).trans ?_
        change invFun (F'.toBase 1) (T p.1 0 (F.toBase 1 p.2)) = _
        rw [← (T p.1).toBase_comm]
        exact leftInverse_invFun (F'.toBase_injective 1) _
      refine (isScSmoothRetractMap_iff_exists hP.isScRetract).2
        ⟨fun p hp => ?_, ScRetraction.id hP, image_id _, ?_⟩
      · have h2 := hrep1 p hp.1
        exact ⟨(congrArg Prod.fst h2).symm ▸ hp.1, mem_univ _⟩
      · rw [hd1] at h1
        exact (IsScSmooth.scPair hP.isScDomain ((fstSc (ScBanach.const W) F.shift).isScSmooth hP.isScDomain)
          h1).congr hP.isScDomain fun p hp => (hrep1 p hp.1).symm
    · rintro ⟨a, v⟩ - ⟨w, hw⟩
      exact ⟨T a 1 w, ((T a).toBase_comm 1 w).trans (congrArg (T a 0) hw)⟩

end Maps

/-! ## 2. Families of vector spaces -/

section Split

variable (G : B → Type) [∀ a, AddCommGroup (G a)] [∀ a, Module ℝ (G a)]

/-- The projection `(a, ζ) ↦ a` of the disjoint union of the vector spaces `G a`. -/
def sigProj : (Σ a : B, G a) → B := Sigma.fst

variable {G}

@[simp] theorem sigProj_mk (a : B) (ζ : G a) : sigProj G ⟨a, ζ⟩ = a := rfl

/-- The fibre over `a` is `G a`. -/
def famSigEquiv (a : B) : (sigProj G ⁻¹' {a}) ≃ G a where
  toFun y := (show y.1.1 = a from y.2) ▸ y.1.2
  invFun ζ := ⟨⟨a, ζ⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨b, ζ⟩, h⟩
    have h : b = a := h
    subst h; rfl
  right_inv _ := rfl

instance (a : B) : AddCommGroup (sigProj G ⁻¹' {a}) := (famSigEquiv a).addCommGroup

instance (a : B) : Module ℝ (sigProj G ⁻¹' {a}) := (famSigEquiv a).module ℝ

/-- The fibre over `a` is the vector space `G a`. -/
def sigFib (a : B) : (sigProj G ⁻¹' {a}) ≃ₗ[ℝ] G a := (famSigEquiv a).linearEquiv ℝ

@[simp] theorem coe_sigFib_symm (a : B) (ζ : G a) : ((sigFib a).symm ζ : Σ a : B, G a) = ⟨a, ζ⟩ := rfl

theorem sigFib_mk (a : B) (ζ : G a) : sigFib a ⟨⟨a, ζ⟩, rfl⟩ = ζ := rfl

variable {F : ScBanach}

variable (G) in
/-- **A splitting** of the family of projections `T(a)` of `F₀`, `a ∈ B`, through the vector spaces `G a`. -/
structure FamSplit (T : W → ScOperator F F) where
  /-- the map `F₀ → G a` -/
  plus : ∀ a : B, F 0 →ₗ[ℝ] G a
  /-- the coretraction `G a → F₀` -/
  co : ∀ a : B, G a →ₗ[ℝ] F 0
  plus_co : ∀ a ζ, plus a (co a ζ) = ζ
  co_plus : ∀ a ξ, co a (plus a ξ) = T a 0 ξ
  isOpen : IsOpen B
  smooth : ∀ n, IsScFam n W F F B T

namespace FamSplit

variable {T : W → ScOperator F F} (S : FamSplit G T)

/-- **The total space** `Σ a, G a`, with the quotient topology of `(a, ξ) ↦ (a, plus a ξ)`. -/
def Total (_ : FamSplit G T) : Type := Σ a : B, G a

/-- The projection to `B`. -/
def proj : S.Total → B := sigProj G

instance (a : B) : AddCommGroup (S.proj ⁻¹' {a}) := inferInstanceAs (AddCommGroup (sigProj G ⁻¹' {a}))

instance (a : B) : Module ℝ (S.proj ⁻¹' {a}) := inferInstanceAs (Module ℝ (sigProj G ⁻¹' {a}))

/-- The point `(a, ζ)`. -/
def pt (a : B) (ζ : G a) : S.Total := ⟨a, ζ⟩

theorem exists_pt (e : S.Total) : ∃ a ζ, S.pt a ζ = e := ⟨e.1, e.2, rfl⟩

@[simp] theorem proj_pt (a : B) (ζ : G a) : S.proj (S.pt a ζ) = a := rfl

/-- **The fibre over `a` is the vector space `G a`.** -/
def fib (a : B) : (S.proj ⁻¹' {a}) ≃ₗ[ℝ] G a := sigFib a

@[simp] theorem coe_fib_symm (a : B) (ζ : G a) : ((S.fib a).symm ζ : S.Total) = S.pt a ζ := rfl

/-- `(a, ξ) ↦ (a, plus a ξ)`. -/
def plusMap (y : TrivTot B F) : S.Total := S.pt y.1 (S.plus y.1 y.2)

/-- **The global coretraction** `(a, ζ) ↦ (a, co a ζ)`. -/
def coMap (e : S.Total) : TrivTot B F := (e.1, S.co e.1 e.2)

@[simp] theorem plusMap_mk (a : B) (ξ : F 0) : S.plusMap (a, ξ) = S.pt a (S.plus a ξ) := rfl

@[simp] theorem coMap_mk (a : B) (ζ : G a) : S.coMap (S.pt a ζ) = (a, S.co a ζ) := rfl

theorem plusMap_coMap (e : S.Total) : S.plusMap (S.coMap e) = e := by
  obtain ⟨a, ζ, rfl⟩ := S.exists_pt e
  rw [coMap_mk, plusMap_mk, S.plus_co]

theorem coMap_plusMap (y : TrivTot B F) : S.coMap (S.plusMap y) = famTot T y := by
  obtain ⟨a, ξ⟩ := y
  rw [plusMap_mk, coMap_mk, S.co_plus]; rfl

theorem plusMap_surjective : Surjective S.plusMap := fun e => ⟨_, S.plusMap_coMap e⟩

include S in
theorem continuous_famTot : Continuous (famTot (B := B) T) := by
  have h0 : ContinuousOn (famMap T) (famDom F B) :=
    (isScSmooth_famMap S.isOpen S.smooth).isSc1.isSc0.continuousOn_base
  have h1 : Continuous fun y : TrivTot B F => famMap T ((y.1 : W), y.2) :=
    h0.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) fun y => y.1.2
  exact continuous_fst.prodMk h1

/-- The quotient topology. -/
instance : TopologicalSpace S.Total := TopologicalSpace.coinduced S.plusMap inferInstance

/-- **The coretraction is an embedding** for the quotient topology. -/
theorem isEmbedding_coMap : IsEmbedding S.coMap := by
  have h1 : Continuous S.coMap := continuous_coinduced_dom.2 (by
    have e : S.coMap ∘ S.plusMap = famTot T := funext S.coMap_plusMap
    rw [e]; exact S.continuous_famTot)
  exact IsEmbedding.of_leftInverse S.plusMap_coMap continuous_coinduced_rng h1

/-- **The quotient topology is metrizable.** -/
instance : TopologicalSpace.MetrizableSpace S.Total := S.isEmbedding_coMap.metrizableSpace

instance : ParacompactSpace S.Total := by
  let _ := TopologicalSpace.metrizableSpaceMetric S.Total
  infer_instance

/-- `(a, ξ) ↦ (a, plus a ξ)` is linear on the fibres. -/
theorem plusMap_linear (x : B) : ∃ L : trivProj B F ⁻¹' {x} →ₗ[ℝ] S.proj ⁻¹' {x}, ∀ v, (L v : S.Total) = S.plusMap v :=
  ⟨((S.fib x).symm.toLinearMap.comp (S.plus x)).comp (trivFib F x).toLinearMap, by
    rintro ⟨⟨a, v⟩, h⟩
    have h : a = x := h
    subst h; rfl⟩

/-- **`(a, ξ) ↦ (a, plus a ξ)` is an SB-imprinting** (Notes I, Definition 5.8) over the identity of `B`, with a global
coretraction. -/
theorem isSBImprinting (b₀ : B) : IsSBImprinting (trivB S.isOpen b₀ F) S.proj (id : B → B) S.plusMap := by
  have h := isSBImprinting_coinduced (trivB S.isOpen b₀ F) (q := S.proj) (π := id) S.plusMap_surjective
    (inferInstance : TopologicalSpace.MetrizableSpace S.Total) S.plusMap_linear
    (fun _ => ⟨univ, id, S.coMap, mem_univ _, fun e _ => S.plusMap_coMap e,
      (isStrongBundleMapOn_fam S.isOpen b₀ S.smooth).congr (fun _ _ => rfl) fun y _ => (S.coMap_plusMap y).symm⟩)
  rwa [coinduced_id] at h

/-- **The strong bundle `Σ a, G a → B`** (Notes I, Theorem 5.9). -/
def bundle (b₀ : B) : StrongBundle (openBase S.isOpen b₀) S.proj :=
  (S.isSBImprinting b₀).toStrongBundle isImprintedStructure_id

/-- **`(a, ξ) ↦ (a, plus a ξ)` imprints this structure.**  With `IsSBImprintedStructure.isStrongBundleMapOn_iff` and
`IsSBImprintedStructure.isStrongBundleMapOn_into_iff` this describes the strong bundle maps from and to the bundle. -/
theorem isSBImprintedStructure (b₀ : B) :
    IsSBImprintedStructure (trivB S.isOpen b₀ F) (id : B → B) S.plusMap (S.bundle b₀) :=
  (S.isSBImprinting b₀).isSBImprintedStructure isImprintedStructure_id

/-- The structure is unique. -/
theorem bundle_unique (b₀ : B) {B' : StrongBundle (openBase S.isOpen b₀) S.proj}
    (h : IsSBImprintedStructure (trivB S.isOpen b₀ F) (id : B → B) S.plusMap B') :
    (S.bundle b₀).atlas.Equiv B'.atlas :=
  (S.isSBImprintedStructure b₀).atlas_equiv h

/-- `(a, ξ) ↦ (a, plus a ξ)` is a strong bundle map. -/
theorem isStrongBundleMapOn_plus (b₀ : B) :
    IsStrongBundleMapOn (trivB S.isOpen b₀ F) (S.bundle b₀) (id : B → B) S.plusMap univ :=
  (S.isSBImprintedStructure b₀).isStrongBundleMapOn

/-- **The coretraction is a strong bundle map**, over the whole base. -/
theorem isStrongBundleMapOn_co (b₀ : B) :
    IsStrongBundleMapOn (S.bundle b₀) (trivB S.isOpen b₀ F) (id : B → B) S.coMap univ :=
  ((S.isSBImprintedStructure b₀).isStrongBundleMapOn_iff isOpen_univ).2
    ((isStrongBundleMapOn_fam S.isOpen b₀ S.smooth).congr (fun _ _ => rfl) fun y _ => (S.coMap_plusMap y).symm)

/-! ### The levels -/

theorem mem_oneSet_iff (b₀ : B) (e : S.Total) :
    e ∈ (S.bundle b₀).oneSet ↔ (S.coMap e).2 ∈ range (F.toBase 1) := by
  constructor
  · intro h
    obtain ⟨Φ, h1, -⟩ := (S.isStrongBundleMapOn_co b₀).exists_one
    have h2 : (trivB S.isOpen b₀ F).oneVal (Φ ((S.bundle b₀).oneMk e h)) = S.coMap e := h1 _ (mem_univ _)
    have h3 := (trivB S.isOpen b₀ F).oneVal_mem (Φ ((S.bundle b₀).oneMk e h))
    rw [h2] at h3
    exact ((trivB S.isOpen b₀ F).mem_oneSet_iff (trivChart_mem S.isOpen b₀ F) (mem_univ _)).1 h3
  · intro h
    obtain ⟨Φ, h1, -⟩ := (S.isStrongBundleMapOn_plus b₀).exists_one
    have h0 : S.coMap e ∈ (trivB S.isOpen b₀ F).oneSet :=
      ((trivB S.isOpen b₀ F).mem_oneSet_iff (trivChart_mem S.isOpen b₀ F) (mem_univ _)).2 h
    have h2 : (S.bundle b₀).oneVal (Φ ((trivB S.isOpen b₀ F).oneMk _ h0)) = S.plusMap (S.coMap e) := h1 _ (mem_univ _)
    have h3 := (S.bundle b₀).oneVal_mem (Φ ((trivB S.isOpen b₀ F).oneMk _ h0))
    rwa [h2, S.plusMap_coMap] at h3

/-- **The levels of the filtration `i = 0`**: `(a, ζ)` is on level `m` if and only if `co a ζ ∈ F_m`. -/
theorem mem_levelSet_zero_iff (b₀ : B) (m : ℕ) (e : S.Total) :
    e ∈ (S.bundle b₀).toMPolyfold0.levelSet m ↔ (S.coMap e).2 ∈ range (F.toBase m) := by
  have h0 : ∀ y : TrivTot B F, y ∈ (trivB S.isOpen b₀ F).toMPolyfold0.levelSet m ↔ y.2 ∈ range (F.toBase m) := fun y => by
    rw [MPolyfold.mem_levelSet_iff _ ((trivB S.isOpen b₀ F).isChart_toMChart (trivChart_mem S.isOpen b₀ F)) (mem_univ y)]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w.2, (congrArg Prod.snd (ScBanach.prod_toBase (ScBanach.const W) F m w)).symm.trans
        (congrArg (fun q : W × F 0 => q.2) hw)⟩
    · rintro ⟨w, hw⟩
      refine ⟨((y.1 : W), w), (ScBanach.prod_toBase (ScBanach.const W) F m _).trans ?_⟩
      exact Prod.ext (ScBanach.const_toBase W m _) hw
  rw [← h0]
  constructor
  · intro h
    exact (S.isStrongBundleMapOn_co b₀).isScSmoothOn.mapsTo_levelSet m ⟨mem_univ _, h⟩
  · intro h
    have h1 := (S.isStrongBundleMapOn_plus b₀).isScSmoothOn.mapsTo_levelSet m ⟨mem_univ _, h⟩
    rwa [S.plusMap_coMap] at h1

/-- **The levels of the filtration `i = 1`**: `(a, ζ)` is on level `m` if and only if `co a ζ ∈ F_{m+1}`. -/
theorem mem_levelSet_one_iff (b₀ : B) (m : ℕ) (e : (S.bundle b₀).One) :
    e ∈ (S.bundle b₀).toMPolyfold1.levelSet m ↔ (S.coMap ((S.bundle b₀).oneVal e)).2 ∈ range (F.toBase (m + 1)) := by
  set B₀ := trivB S.isOpen b₀ F
  have hc := trivChart_mem S.isOpen b₀ F
  have h0 : ∀ y : B₀.One, y ∈ B₀.toMPolyfold1.levelSet m ↔ (B₀.oneVal y).2 ∈ range (F.toBase (m + 1)) := fun y => by
    rw [MPolyfold.mem_levelSet_iff _ (B₀.isChart_oneChart hc y) (mem_univ (B₀.oneVal y))]
    obtain ⟨v, hv⟩ : (B₀.oneVal y).2 ∈ range (F.toBase 1) := (B₀.mem_oneSet_iff hc (mem_univ _)).1 (B₀.oneVal_mem y)
    have e1 : (StrongBundle.oneChart hc y y : W × F 1) = (((B₀.oneVal y).1 : W), v) := by
      refine Prod.ext rfl ?_
      change invFun (F.toBase 1) (B₀.oneVal y).2 = v
      rw [← hv]; exact leftInverse_invFun (F.toBase_injective 1) v
    have e2 : ∀ w : F (m + 1), F.toBase 1 (F.shift.toBase m w) = F.toBase (m + 1) w := fun w =>
      (ScBanach.shift_toBase F m w).symm
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w.2, (e2 w.2).symm.trans ?_⟩
      rw [← hv]
      refine congrArg (F.toBase 1) ((congrArg Prod.snd (ScBanach.prod_toBase (ScBanach.const W) F.shift m w)).symm.trans ?_)
      exact congrArg (fun q : W × F 1 => q.2) (hw.trans e1)
    · rintro ⟨w, hw⟩
      refine ⟨(((B₀.oneVal y).1 : W), w), (ScBanach.prod_toBase (ScBanach.const W) F.shift m _).trans
        (Eq.trans ?_ e1.symm)⟩
      refine Prod.ext (ScBanach.const_toBase W m _) (F.toBase_injective 1 ?_)
      exact (e2 w).trans (hw.trans hv.symm)
  constructor
  · intro h
    obtain ⟨Φ, h1, h2⟩ := (S.isStrongBundleMapOn_co b₀).exists_one
    have h3 := (h0 _).1 (h2.mapsTo_levelSet m ⟨mem_univ _, h⟩)
    rwa [h1 e (mem_univ _)] at h3
  · intro h
    obtain ⟨Φ, h1, h2⟩ := (S.isStrongBundleMapOn_plus b₀).exists_one
    have h4 : S.coMap ((S.bundle b₀).oneVal e) ∈ B₀.oneSet :=
      (B₀.mem_oneSet_iff hc (mem_univ _)).2 (StrongBundle.range_toBase_mono F (Nat.le_add_left 1 m) h)
    have h3 := h2.mapsTo_levelSet m ⟨mem_univ (B₀.oneMk _ h4), (h0 _).2 h⟩
    have h5 : (S.bundle b₀).oneVal (Φ (B₀.oneMk _ h4)) = (S.bundle b₀).oneVal e :=
      (h1 _ (mem_univ _)).trans (S.plusMap_coMap _)
    rwa [Subtype.ext h5] at h3

end FamSplit

end Split

end SFT
