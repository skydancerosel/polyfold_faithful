import GWMemoir.General.Theorem112RestrictedBundle
import GWMemoir.General.FredholmCRSection
import GWMemoir.General.EvaluationMaps
import GWMemoir.General.GenusFamily
import GWMemoir.General.TopologyFaithful
import GWMemoir.G2E1

/-!
# The Cauchy–Riemann section over `Z_{g,m,A}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2–1.4: the space `Z` of stable maps is the
disjoint union of the open sets `Z_{g,m,A}` of the maps of arithmetic genus `g` and class `A`; the Cauchy–Riemann
section is studied on each of them, since its index and the compactness of its solution set depend on `(g, A)`.

The strong bundle `W → Z` and the section `∂̄_J` of `GWMemoir.General.lifted_theorem_4_6` are restricted to the full
subcategory of the stable maps of genus `g` and class `A`, with the lifted families of its members.

* `typeObj g A`: the stable maps of type `(g, A)`; `isOpen_typeObj`: their classes form an open set of `Z`.
* `typeGCT`, `typeConstruction`: the category with its polyfold construction; **`isZhou_type`**, **`isEffective_type`**.
* `typeBundle`, `typeRep`, **`type_crProps`**, `typePolyfoldBundle`, **`typeCRSection`**: the strong polyfold bundle over
  `Z_{g,m,A}` and the sc-Fredholm section `∂̄_J`.
* **`solutionSet_typeCRSection`**: the solution set.
* **`type_boundary`**, **`type_bump`**: `Z_{g,m,A}` has no boundary, and has sc-smooth bump functions.
* `typeEv`: the evaluation at the marked points as an sc-smooth map `Z_{g,m,A} → Q^m`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle
open GCT.VectorBundle.StrongPolyfoldBundleConstruction
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

open GoodData GoodData.UniformizingDomain LiftedChart

/-! ## 1. The stable maps of genus `g` and class `A` -/

variable (om m) in
/-- **The stable maps of arithmetic genus `g` and class `c ∈ H₂(Q; ℝ)`**, the objects over `Z_{g,m,A}`. -/
def typeObj (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q)) :
    Set (stableMaps om m δ).Obj := {a | HasInvariants h0 h1 g c a.1}

variable {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} {g : ℤ} {c : Module.Dual ℝ (DeRhamH2 E Q)}

/-- The type is invariant under isomorphisms. -/
theorem typeObj_saturated : (stableMaps om m δ).toGroupoidStr.IsSaturated (typeObj om m h0 h1 g c) :=
  (stableMaps om m δ).toGroupoidStr.isSaturated_iff.2 fun φ => (hasInvariants_iso (h0 := h0) (h1 := h1) (morIso φ rfl rfl)).1

/-- **The members of a good uniformizing family have the same type.** -/
theorem typeObj_unif {a : (stableMaps om m δ).Obj} {Ψ : (stableMaps om m δ).Uniformizer}
    (h : Ψ ∈ (goodUniformizers om m δ).F a) (q q' : Ψ.O) (hq : Ψ.obj q ∈ typeObj om m h0 h1 g c) :
    Ψ.obj q' ∈ typeObj om m h0 h1 g c := by
  obtain ⟨-, α, D, -, o, β, hβ, hT, V, rfl⟩ := h
  exact (hasInvariants_of_family hT (par q')).2 ((hasInvariants_of_family hT (par q)).1 hq)

variable {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))

/-- Stable maps with the same class in `Z` have the same type. -/
theorem mem_typeObj_of_π {a b : (stableMaps om m δ).Obj}
    (h : (stableMaps om m δ).toGroupoidStr.π a = (stableMaps om m δ).toGroupoidStr.π b) :
    a ∈ typeObj om m h0 h1 g c ↔ b ∈ typeObj om m h0 h1 g c := by
  have h2 := typeObj_saturated (om := om) (m := m) (h0 := h0) (h1 := h1) (g := g) (c := c)
  rw [← h2]
  exact iff_of_eq (congrArg (· ∈ (stableMaps om m δ).toGroupoidStr.π '' typeObj om m h0 h1 g c) h)

/-- Every class meets a good uniformizing family. -/
theorem exists_unif_at (hB : (goodUniformizers om m δ).HasClassUniformizers) (a : (stableMaps om m δ).Obj) :
    ∃ b, ∃ Ψ ∈ (goodUniformizers om m δ).F b, ∃ q : Ψ.O,
      (stableMaps om m δ).toGroupoidStr.π (Ψ.obj q) = (stableMaps om m δ).toGroupoidStr.π a := by
  obtain ⟨b, hb, Ψ, hΨ⟩ := hB ((stableMaps om m δ).toGroupoidStr.π a)
  obtain ⟨q, hq⟩ := (goodUniformizers om m δ).isAt b Ψ hΨ
  exact ⟨b, Ψ, hΨ, q, (congrArg _ hq).trans hb⟩

/-- **The set `Z_{g,m,A}` is open** in the natural topology of `Z`. -/
theorem isOpen_typeObj : IsOpen ((liftedGCT hm).toGroupoidStr.π '' typeObj om m h0 h1 g c) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨b, Ψ, hΨ, q, hq⟩ := exists_unif_at hB a
  let Ψ' : (liftedGCT hm).LocalUniformizer := BasicConstruction.toLocalUniformizer hm hΨ
  refine mem_of_superset (Ψ'.isOpen_footprint.mem_nhds (Ψ'.mem_footprint_iff.2 ⟨q, hq⟩)) ?_
  intro z hz
  obtain ⟨p, rfl⟩ := Ψ'.mem_footprint_iff.1 hz
  exact ⟨_, typeObj_unif hΨ q p ((mem_typeObj_of_π hq).2 ha), rfl⟩

/-- The category of the stable maps of type `(g, A)`, with the topology of `Z_{g,m,A}`. -/
abbrev typeGCT (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q)) : GCT.{1} :=
  (liftedGCT hm).sub (typeObj om m h0 h1 g c)

/-- **The polyfold construction of `Z_{g,m,A}`**: the good uniformizing families of its members. -/
abbrev typeConstruction (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q)) :
    (typeGCT hm h0 h1 g c).PolyfoldConstruction :=
  SubGCT.construction (isOpen_typeObj hm) (liftedConstruction hm)

theorem type_covering : Nonempty (typeConstruction hm h0 h1 g c).CoveringFamily :=
  SubGCT.exists_covering _ _ fun a ha => by
    obtain ⟨b, Ψ, hΨ, q, hq⟩ := exists_unif_at hB a
    refine ⟨⟨BasicConstruction.toLocalUniformizer hm hΨ, b, hΨ⟩,
      fun p => typeObj_unif hΨ q p ((mem_typeObj_of_π hq).2 ha), ?_⟩
    exact (GCT.LocalUniformizer.mem_footprint_iff _).2 ⟨q, hq⟩

/-- **(ZHOU)** for `Z_{g,m,A}`. -/
theorem isZhou_type [Nontrivial E] : (typeConstruction hm h0 h1 g c).IsZhou :=
  SubGCT.isZhou_construction (type_covering hm).some
    (fun Ψ => BasicConstruction.continuous_hat hm Ψ)
    fun Ψ y => isTangentFaithfulAt_goodUniformizers (om := om) (m := m) (δ := δ) ⟨Ψ.1.toUniformizer, Ψ.2⟩ y

/-- **Effectiveness** of `Z_{g,m,A}`. -/
theorem isEffective_type [Nontrivial E] : (typeConstruction hm h0 h1 g c).IsEffective :=
  SubGCT.isEffective_construction (type_covering hm).some
    (fun Ψ => BasicConstruction.continuous_hat hm Ψ)
    fun Ψ => g1yc_locallyFaithful fun y => isTangentFaithfulAt_goodUniformizers (om := om) (m := m) (δ := δ) ⟨Ψ.1.toUniformizer, Ψ.2⟩ y

/-- A property of the good uniformizing families holds for the uniformizers of `Z_{g,m,A}`. -/
theorem type_unif {p : ∀ (Ψ : (stableMaps om m δ).Uniformizer), Prop}
    (hp : ∀ {α : StableMap om m 3 (δ 0)} {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
      {hT : SmallDiskStructure.TorusConstituents α.dom} (V : D.UniformizingDomain o hβ hT), p (uniformizer V))
    (Ψ : (typeConstruction hm h0 h1 g c).Unif) : p (SubGCT.extendU Ψ.1.toUniformizer) := by
  obtain ⟨Ψ, a, h⟩ := Ψ
  obtain ⟨-, α, D, -, o, β, hβ, hT, V, e⟩ := h
  change p (SubGCT.extend (isOpen_typeObj hm) Ψ).toUniformizer
  rw [show (SubGCT.extend (isOpen_typeObj hm) Ψ).toUniformizer = _ from e]
  exact hp V

/-! ## 2. The bundle and the section -/

section Main

variable {κ : Type} (A : κ → LiftedChart om m δ J)

variable (h0 h1 g c) in
/-- The lifted families of type `(g, A)`. -/
abbrev TypeIndex : Type :=
  SubGCT.IndexOn (C := liftedGCT hm) (typeObj om m h0 h1 g c) (liftedLU hm A)

variable (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A)

/-- The lifted families as local uniformizers of `Z_{g,m,A}`. -/
abbrev typeLU (i : TypeIndex h0 h1 g c hm A) : (typeGCT hm h0 h1 g c).LocalUniformizer :=
  SubGCT.famOn (Φ := liftedLU hm A) (isOpen_typeObj hm) i

theorem typeLU_mem (i : TypeIndex h0 h1 g c hm A) :
    ∃ a, typeLU hm A i ∈ (typeConstruction hm h0 h1 g c).F a :=
  SubGCT.famOn_mem (isOpen_typeObj hm) (liftedLU_mem hm A) i

/-- The bundle data over them. -/
abbrev typeData (i : TypeIndex h0 h1 g c hm A) : GwIsoBunData (typeLU hm A i).toUniformizer (A i.1).F :=
  SubGCT.famData (liftedData hm A) (isOpen_typeObj hm) i

/-- The cocycle over them. -/
abbrev typeT : G2cCocycle (Φ := fun i => (typeLU (h0 := h0) (h1 := h1) (g := g) (c := c) hm A i).toUniformizer)
    (typeData hm A) :=
  SubGCT.cocycleOn (isOpen_typeObj hm) (liftedT hm A)

include hcov in
theorem type_cov : G1ycCov fun i => (typeLU (h0 := h0) (h1 := h1) (g := g) (c := c) hm A i).toUniformizer :=
  SubGCT.covOn _ (lifted_cov hm A hcov)
    (fun i q q' h => typeObj_unif ((A i).unif_mem (centrePt (A i).V)) q q' h) typeObj_saturated

include hs in
theorem type_trans : G2cTrans (typeT hm A) (typeConstruction hm h0 h1 g c) (typeLU_mem hm A) :=
  g2c_trans_of_local fun i j a => SubGCT.localDataOn _ _ (liftedLocalData hm A hs) i j a

variable (om m δ) in
/-- The label of the category of stable maps of type `(g, A)`. -/
abbrev typeLabel : StableMapLabel om m 3 (δ 0) (typeGCT hm h0 h1 g c).toGroupoidalCategory :=
  SubGCT.labelOn (C := liftedGCT hm) (typeObj om m h0 h1 g c) (stableMapsLabel om m δ)

/-- The section over the local uniformizers. -/
theorem typeSec : G2cSec (Φ := fun i => (typeLU (h0 := h0) (h1 := h1) (g := g) (c := c) hm A i).toUniformizer)
    (typeLabel om m δ hm) J (typeT hm A) fun i : TypeIndex h0 h1 g c hm A => (A i.1).crVal :=
  SubGCT.secOn _ (liftedSecLU hm A)

variable (h0 h1 g c)

/-- **The bundle `W → Z_{g,m,A}`.** -/
abbrev typeBundle : (typeGCT hm h0 h1 g c).VectorBundle :=
  g2cV (type_cov hm A hcov) (typeT hm A) (typeConstruction hm h0 h1 g c) (typeLU_mem hm A) (type_trans hm A hs)

/-- The strong bundle uniformizers of `W → Z_{g,m,A}`. -/
abbrev typeBundleUniformizers :
    (typeBundle h0 h1 g c hm A hcov hs).StrongBundleUniformizerConstruction (typeConstruction hm h0 h1 g c) :=
  g2cFb (type_cov hm A hcov) (typeT hm A) (typeConstruction hm h0 h1 g c) (typeLU_mem hm A) (type_trans hm A hs)

/-- **Proposition 3.39** over `Z_{g,m,A}`. -/
theorem type_proposition_3_39 : Proposition_3_39 (typeBundleUniformizers h0 h1 g c hm A hcov hs) :=
  g2c_proposition_3_39 _ _ _ _ (type_trans hm A hs)

/-- The representation of the forms `∂̄_J w` in the fibres of `W`. -/
abbrev typeRep : FibreRepresentation om m 3 (δ 0) (typeLabel om m δ hm)
    (typeBundle h0 h1 g c hm A hcov hs).toBanachFunctor J 2 (δ 0) :=
  g2cFibRep (type_cov hm A hcov) (typeT hm A) (typeConstruction hm h0 h1 g c) (typeLU_mem hm A)
    (type_trans hm A hs) (typeSec hm A) 2 (δ 0)

theorem typeRep_dbarInDom : DbarInDom (typeRep h0 h1 g c hm A hcov hs) :=
  g2cFibRep_dbarInDom (type_cov hm A hcov) (typeT hm A) (typeConstruction hm h0 h1 g c) (typeLU_mem hm A)
    (type_trans hm A hs) (typeSec hm A) 2 (δ 0)

/-- The covering family of the strong bundle uniformizers of the lifted families of type `(g, A)`. -/
abbrev typeCover : (ofProposition_3_39 (typeBundleUniformizers h0 h1 g c hm A hcov hs)
    (type_proposition_3_39 h0 h1 g c hm A hcov hs)).BundleCoveringFamily :=
  g2cCover (type_cov hm A hcov) (typeT hm A) (typeConstruction hm h0 h1 g c) (typeLU_mem hm A)
    (type_trans hm A hs)

variable (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)

include hest in
/-- **Propositions 4.7, 4.23 and 4.25** for the Cauchy–Riemann section over `Z_{g,m,A}`. -/
theorem type_crProps : G2cCRProps (typeBundleUniformizers h0 h1 g c hm A hcov hs)
    (type_proposition_3_39 h0 h1 g c hm A hcov hs) (typeRep h0 h1 g c hm A hcov hs)
    (typeRep_dbarInDom h0 h1 g c hm A hcov hs) (typeCover h0 h1 g c hm A hcov hs) :=
  g2c_crProps (type_cov hm A hcov) (typeT hm A) (typeConstruction hm h0 h1 g c) (typeLU_mem hm A)
    (type_trans hm A hs) (typeSec hm A) 2 (δ 0) (fun i => prop_4_7_section (hest i.1))
    fun i _ hx => GoodData.UniformizingDomain.chartProps (hest i.1) hx

variable [Nontrivial E]

/-- **Theorem 1.10 for `Z_{g,m,A}`**: the strong polyfold bundle `W → Z_{g,m,A}`. -/
abbrev typePolyfoldBundle : StrongPolyfoldBundle (typeBundle h0 h1 g c hm A hcov hs).proj.orbitMap :=
  g2cBundle (isZhou_type hm) (isEffective_type hm) (typeBundleUniformizers h0 h1 g c hm A hcov hs)
    (type_proposition_3_39 h0 h1 g c hm A hcov hs) (typeCover h0 h1 g c hm A hcov hs)

/-- **The Cauchy–Riemann section `∂̄_J` of `W → Z_{g,m,A}`** (Theorem 1.11), an sc-Fredholm section. -/
abbrev typeCRSection : FredholmSection (typePolyfoldBundle h0 h1 g c hm A hcov hs) :=
  g2cSection (isZhou_type hm) (isEffective_type hm) _ _ (typeRep h0 h1 g c hm A hcov hs)
    (typeRep_dbarInDom h0 h1 g c hm A hcov hs) _ (type_crProps h0 h1 g c hm A hcov hs hest)

/-- The representative of `∂̄_J` over the lifted families. -/
abbrev typeCRRep : SectionRep (typePolyfoldBundle h0 h1 g c hm A hcov hs) :=
  g2cRep (isZhou_type hm) (isEffective_type hm) _ _ _ _ _ (type_crProps h0 h1 g c hm A hcov hs hest)

/-- **The zeros of the section** are the stable maps with `∂̄_J w = 0` off the nodal points. -/
theorem typeCR_eq_zero_iff (a : (typeGCT hm h0 h1 g c).Obj) :
    g2cF (type_cov hm A hcov) (D := typeData hm A) (fun i : TypeIndex h0 h1 g c hm A => (A i.1).crVal) a = 0 ↔
      stableCR J ((typeLabel om m δ hm).obj a) = 0 := by
  let i := g2cH (type_cov hm A hcov) a
  let q := g2cQ (type_cov hm A hcov) a
  refine (crVal_eq_zero_iff (A := A i.1) q).trans ?_
  let ψ := g2cPsi (type_cov hm A hcov) a
  exact stableCR_eq_zero_iff_of_iso (morIso (show (stableMaps om m δ).toGroupoidStr.morOn _ from ψ).1
    (x := (show typeObj om m h0 h1 g c from a).1) (y := (A i.1).unif.obj q)
    (congrArg Subtype.val (g2cPsi_src (type_cov hm A hcov) a))
    (congrArg Subtype.val (g2cPsi_tgt (type_cov hm A hcov) a)))

/-- **The solution set of `∂̄_J` in `Z_{g,m,A}`** (Theorem 4.6) consists of the classes of the stable maps with
`∂̄_J w = 0` off the nodal points. -/
theorem solutionSet_typeCRSection :
    (typeCRSection h0 h1 g c hm A hcov hs hest).1.solutionSet =
      (typeGCT hm h0 h1 g c).toGroupoidStr.π '' {a | stableCR J ((typeLabel om m δ hm).obj a) = 0} := by
  refine (solutionSet_fredholmSectionOfFunctor (g2cStructure (isZhou_type hm) (isEffective_type hm) _ _ _) rfl _
    (g2cDbar_mem_fredholm (type_crProps h0 h1 g c hm A hcov hs hest))).trans ?_
  have key : ∀ x, g2cDbar (typeBundleUniformizers h0 h1 g c hm A hcov hs)
      (type_proposition_3_39 h0 h1 g c hm A hcov hs) (typeRep h0 h1 g c hm A hcov hs)
      (typeRep_dbarInDom h0 h1 g c hm A hcov hs) (typeCover h0 h1 g c hm A hcov hs) x = fiberZero _ x ↔
      stableCR J ((typeLabel om m δ hm).obj (((typeConstruction hm h0 h1 g c).modelFunctor
        ((ofProposition_3_39 (typeBundleUniformizers h0 h1 g c hm A hcov hs)
          (type_proposition_3_39 h0 h1 g c hm A hcov hs)).modelBase
            (typeCover h0 h1 g c hm A hcov hs).Ψ)).obj x)) = 0 := fun x => by
    refine (modelSection_eq_fiberZero_iff _ _ _ x).trans ?_
    refine (iff_of_eq (congrArg (· = 0) ?_)).trans (typeCR_eq_zero_iff h0 h1 g c hm A hcov _)
    exact g2cFibRep_dbar (type_cov hm A hcov) (typeT hm A) (typeConstruction hm h0 h1 g c) (typeLU_mem hm A)
      (type_trans hm A hs) (typeSec hm A) 2 (δ 0) _
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (key x).1 hx, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, q, hq⟩ := type_cov (h0 := h0) (h1 := h1) (g := g) (c := c) hm A hcov a
    have hq' := (typeGCT hm h0 h1 g c).toGroupoidStr.π_eq_π_iff.2 hq
    refine ⟨⟨ULift.up i, q⟩, (key _).2 ?_, hq'.symm⟩
    obtain ⟨φ, hs', ht⟩ := hq
    exact (stableCR_eq_zero_iff_of_iso (morIso (show (stableMaps om m δ).toGroupoidStr.morOn _ from φ).1
      (x := (show typeObj om m h0 h1 g c from a).1) (y := (A i.1).unif.obj q)
      (congrArg Subtype.val hs') (congrArg Subtype.val ht))).2 ha

/-- **Compactness of the solution set** from compactness in the space `Z` of all stable maps. -/
theorem type_compact_of_isCompact
    (h : IsCompact (X := (liftedGCT hm).toGroupoidStr.OrbitSpace) ((liftedGCT hm).toGroupoidStr.π ''
      {a : (stableMaps om m δ).Obj | HasInvariants h0 h1 g c a.1 ∧ stableCR J a.1 = 0})) :
    (typeCRSection h0 h1 g c hm A hcov hs hest).1.HasCompactSolutionSet := by
  have hemb := SubGCT.isOpenEmbedding_subOrbitMap (isOpen_typeObj (h0 := h0) (h1 := h1) (g := g) (c := c) hm)
  change IsCompact _
  rw [solutionSet_typeCRSection, hemb.isInducing.isCompact_iff]
  convert h using 1
  ext z
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, ⟨(show typeObj om m h0 h1 g c from a).2, ha⟩, rfl⟩
  · rintro ⟨a, ⟨h2, ha⟩, rfl⟩
    exact ⟨_, ⟨(⟨a, h2⟩ : typeObj om m h0 h1 g c), ha, rfl⟩, rfl⟩

/-! ## 3. Boundary, bump functions and the evaluation map -/

/-- The space of the blocks of the sections of `u^*TQ` is a Hilbert space on level `0`. -/
theorem quadDominated_holBlocks {X : NodalSurface m} {u : X.S → Q} (B : HolAtlas (E := E) X u) (h : 0 ≤ δ 0)
    (hmono : StrictMono δ) : QuadDominated ((B.blocks δ h hmono) 0) :=
  QuadDominated.prod (QuadDominated.pi fun _ => quadDominated_H _ _)
    (QuadDominated.pi fun _ => QuadDominated.prod quadDominated_real (quadDominated_H _ _))

/-- The charts of the good uniformizing families have no corners, and Hilbert spaces as models. -/
theorem chartGood_type (Ψ : (typeConstruction hm h0 h1 g c).Unif) : P1ChartGood Ψ.1.P :=
  type_unif (h0 := h0) (h1 := h1) (g := g) (c := c) hm (p := fun Ψ => P1ChartGood Ψ.P)
    (fun {_ D _ _ _ _} V => p1_chartGood_retract V.isScRetract univ_prod_univ
      (quadDominated_parDom _ (QuadDominated.prod (quadDominated_of_finiteDimensional _)
        (quadDominated_ofSubspace (quadDominated_holBlocks D.A D.centre.pos.le D.centre.mono) D.constr_dense))) _) Ψ

/-- **`Z_{g,m,A}` has no boundary.** -/
theorem type_boundary : (typePolyfoldBundle h0 h1 g c hm A hcov hs).polyfold.boundary = ∅ :=
  g2e_boundary _ _ _ _ (chartGood_type h0 h1 g c hm) _

/-- **`Z_{g,m,A}` has sc-smooth bump functions.** -/
theorem type_bump : (typePolyfoldBundle h0 h1 g c hm A hcov hs).polyfold.AdmitsBumpFunctions :=
  g2e_bump _ _ _ _ (chartGood_type h0 h1 g c hm) _

variable [CompactSpace Q]

/-- **The evaluation maps `ev = (ev₁, …, ev_m) : Z_{g,m,A} → Q^m`** (Theorem 1.8), as an sc-smooth map of polyfolds. -/
def typeEv : PolyfoldClass.ScMap (typePolyfoldBundle h0 h1 g c hm A hcov hs).polyfold (powClass E Q m) :=
  g2e_ev _ _ _ _ (powMPolyfold E Q m) (fun a => ULift.up (evObj (typeLabel om m δ hm) a))
    (fun φ => congrArg ULift.up (evObj_src_eq_tgt (typeLabel om m δ hm) φ))
    (fun Ψ => type_unif (h0 := h0) (h1 := h1) (g := g) (c := c) hm
      (p := fun Ψ => Ψ.P.IsScSmoothMap (powMPolyfold E Q m)
        fun x => ULift.up (evObj (stableMapsLabel om m δ) (Ψ.obj x)))
      (fun V => GoodData.isScSmoothMap_ev V) Ψ) _

/-- **The value of `ev`** at the class of `(S, j, M, D, u)` is `(u(z₁), …, u(z_m))`. -/
theorem toFun_typeEv (a : (typeGCT hm h0 h1 g c).Obj) (i : Fin m) :
    ((typeEv h0 h1 g c hm A hcov hs).toFun ((typeGCT hm h0 h1 g c).toGroupoidStr.π a)).down i =
      ((typeLabel om m δ hm).obj a).u (((typeLabel om m δ hm).obj a).dom.marked i) := rfl

end Main

end GWMemoir.General
