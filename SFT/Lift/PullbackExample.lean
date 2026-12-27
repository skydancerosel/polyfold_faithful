import SFT.Lift.PullbackFredholm
import SFT.Lift.CoveringExamples
import Polyfold.Examples.Classical.Structure
import Polyfold.Chapter16.CircleSectionCobordism

/-!
# An example of the pull-back of a strong bundle and of a section to the category of elements

A finite group `G` acts linearly and faithfully on `ℝⁿ`, and by `σ` linearly on the fibre `ℝⁿ`; `φ : ℝⁿ → ℝⁿ` is a smooth map with `φ(g x) = σ(g) φ(x)`; `F` is a finite `G`-set. All hypotheses of
`LocalSystem.pullBundle` and `LocalSystem.pullSection` are proved for the category `C = G ⋉ ℝⁿ`, the functor `μ(x) = ℝⁿ` with `μ(g, x) = σ(g)`, the family `σ(x) = φ(x)` and the functor `D(x) = F` of
`translationFiber`. The types are lifted to the universe in which the functors into Banach spaces are used.

* `base`, `baseMu`, **`baseChart`**: the category, the functor and the chart of the bundle over the tautological uniformizer; the total space is the pull-back of `ℝⁿ × ℝⁿ → ℝⁿ`.
* **`hasBundleTransitions_base`**, `isZhou_base`, `isEffective_base`, `isScFredholmSectionTame_base`: the hypotheses.
* **`exBundle`**, **`exSection`**, `isTameFredholm_exSection`, `mem_solutionSet_exSection`: the pull-back and its section.
* `hasScPlusSectionsThrough_exBundle`: sc⁺-sections through given vectors; `indexIs_base`, `indexIs_ex`: the index is `0` over `C` and over `∫D`.
* **`reflectionBundle`**: `ℤ/2` acts by `-1` on the base `ℝ`, on the fibre `ℝ` and on `F = {1, -1}`; `φ = id`. `reflection_solutionSet`: the zero set is one point, the class of `(0, 1)`, which is the class of `(0, -1)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.GCT.PolyfoldConstruction
open Polyfold.Examples.Classical Polyfold.TrivialBundle GWMemoir
open scoped ContDiff

noncomputable section

namespace SFT

namespace PullbackExample

open LocalSystem

variable {G : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G] {n : ℕ} [DistribMulAction G (Fin n → ℝ)] [SMulCommClass G ℝ (Fin n → ℝ)]

/-! ## 1. The category -/

/-- `ℝⁿ` in the next universe. -/
abbrev VU (n : ℕ) : Type 1 := ULift.{1} (Fin n → ℝ)

/-- The homeomorphism `ℝⁿ → ℝⁿ` between the two universes. -/
def upHomeo (n : ℕ) : (Fin n → ℝ) ≃ₜ VU n := Homeomorph.ulift.symm

/-- The M-polyfold structure of `ℝⁿ`. -/
def PU (n : ℕ) : MPolyfold (VU n) := (rnPolyfold n).transport (upHomeo n)

theorem isScDiffeoOn_down : (PU n).IsScDiffeoOn (rnPolyfold n) (ULift.down : VU n → Fin n → ℝ) ULift.up univ univ := ((rnPolyfold n).isScDiffeoOn_transport (upHomeo n)).symm

theorem isLocalScDiffeo_down : (PU n).IsLocalScDiffeo (rnPolyfold n) (ULift.down : VU n → Fin n → ℝ) := fun _ => ⟨univ, univ, _, mem_univ _, isScDiffeoOn_down⟩

theorem isScSmoothMap_down : (PU n).IsScSmoothMap (rnPolyfold n) (ULift.down : VU n → Fin n → ℝ) := isScDiffeoOn_down.isScSmoothOn

theorem isScSmoothMap_smulU (g : ULift.{1} G) : (PU n).IsScSmoothMap (PU n) fun x : VU n => g • x :=
  isScDiffeoOn_down.isScSmoothOn_inv.comp ((Polyfold.Examples.Classical.isScSmoothMap_smul g.down).comp isScSmoothMap_down) (mapsTo_univ _ _)

variable (G n) in
/-- **The category `G ⋉ ℝⁿ`.** -/
abbrev base : GCT.{1} := GCT.translation (ULift.{1} G) (VU n) isScSmoothMap_smulU

variable (G n) in
/-- Its polyfold structure. -/
abbrev baseS : (base G n).PolyfoldConstruction := tautStructure (isScSmoothMap_smulU (G := G) (n := n))

/-- The functor to the ep-groupoid `G ⋉ ℝⁿ` in the first universe. -/
def downFunctor : EpFunctor (EpGroupoid.Examples.actionEpGroupoid (isScSmoothMap_smulU (G := G) (n := n))) (XG G n) where
  obj x := x.down
  mor φ := (φ.1.down, φ.2.down)
  src_mor _ := rfl
  tgt_mor _ := rfl
  mor_unit _ := rfl
  mor_comp _ _ _ := rfl
  isScSmoothMap_obj := isScSmoothMap_down
  isScSmoothMap_mor := by
    refine MPolyfold.IsScSmoothOn.prodMk ?_ (isScSmoothMap_down.comp (MPolyfold.isScSmoothMap_snd _ _))
    refine MPolyfold.IsScSmoothOn.of_locally isOpen_univ fun φ _ => ⟨Prod.fst ⁻¹' {φ.1}, (isOpen_discrete _).preimage continuous_fst, rfl, subset_univ _, ?_⟩
    exact ((isScSmoothMap_const_discrete φ.1.down).mono ((isOpen_discrete _).preimage continuous_fst) (subset_univ _)).congr fun ψ hψ => congrArg ULift.down (hψ : ψ.1 = φ.1).symm

theorem isZhou_base : (baseS G n).IsZhou :=
  (tautConstruction_hasModelProperty_iff isScSmoothMap_smulU isGenIsoInvariant_isZhou (0 : VU n)).2 (isZhou_of_isLocalScDiffeo (F := downFunctor) isLocalScDiffeo_down isZhou_XG)

theorem isEffective_base [FaithfulSMul G (Fin n → ℝ)] : (baseS G n).IsEffective := by
  refine (tautConstruction_hasModelProperty_iff isScSmoothMap_smulU isGenIsoInvariant_isEffective (0 : VU n)).2 (isEffective_of_injective (F := downFunctor) isLocalScDiffeo_down ?_ isEffective_XG)
  intro x g g' h
  have h1 : (g.val.1.down, g.val.2.down) = (g'.val.1.down, g'.val.2.down) := congrArg GroupoidStr.Isotropy.val h
  exact GroupoidStr.Isotropy.ext (Prod.ext (congrArg ULift.up (congrArg Prod.fst h1)) (congrArg ULift.up (congrArg Prod.snd h1)))

/-! ## 2. The functor into Banach spaces and the chart of the bundle -/

variable (σ : G →* ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))

/-- `σ(g)` as an isomorphism. -/
def sigmaE (g : G) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.equivOfInverse (σ g) (σ g⁻¹) (σ_inv_apply σ g) (σ_apply_inv σ g)

/-- `σ(g)` in the next universe. -/
def sigmaU (g : G) : VU n ≃L[ℝ] VU n := (ContinuousLinearEquiv.ulift.trans (sigmaE σ g)).trans ContinuousLinearEquiv.ulift.symm

theorem sigmaU_apply (g : G) (v : VU n) : sigmaU σ g v = ⟨σ g v.down⟩ := rfl

theorem sigmaAct_sigmaU (φ : ULift.{1} G × VU n) (e : Σ _ : VU n, VU n) (h : e.1 = φ.2) :
    GroupoidalCategory.sigmaAct (V := fun _ : VU n => VU n) (GroupoidStr.translation (ULift.{1} G) (VU n)).src (GroupoidStr.translation (ULift.{1} G) (VU n)).tgt (fun φ => sigmaU σ φ.1.down) φ e h =
      ⟨φ.1 • φ.2, ⟨σ φ.1.down e.2.down⟩⟩ := rfl

/-- **The functor `μ(x) = ℝⁿ`, `μ(g, x) = σ(g)`.** -/
def baseMu : BanachFunctor (base G n).toGroupoidalCategory where
  V _ := VU n
  map φ := sigmaU σ φ.1.down
  act_unit e h := by
    refine (sigmaAct_sigmaU σ _ e h).trans ?_
    obtain ⟨x, d⟩ := e
    change (⟨(1 : ULift.{1} G) • x, ⟨σ (1 : G) d.down⟩⟩ : Σ _ : VU n, VU n) = _
    rw [one_smul, map_one]; rfl
  act_comp φ ψ hφψ e h := by
    have h1 : φ.2 = ψ.1 • ψ.2 := hφψ
    refine (sigmaAct_sigmaU σ _ e _).trans ?_
    change (⟨(φ.1 * ψ.1) • ψ.2, ⟨σ (φ.1.down * ψ.1.down) e.2.down⟩⟩ : Σ _ : VU n, VU n) = ⟨φ.1 • φ.2, ⟨σ φ.1.down (σ ψ.1.down e.2.down)⟩⟩
    rw [mul_smul, map_mul, h1]; rfl

/-- The total space of the bundle: the pull-back of `ℝⁿ × ℝⁿ → ℝⁿ`. -/
abbrev KU (n : ℕ) : Type 1 := pullbackSpace (proj n n) (ULift.down : VU n → Fin n → ℝ)

instance : ParacompactSpace (KU n) := (bundle n n).paracompactSpace_pullback (PU n) _

/-- The strong bundle `ℝⁿ × ℝⁿ → ℝⁿ`. -/
abbrev BU (n : ℕ) : StrongBundle (PU n) (pullbackProj (proj n n) (ULift.down : VU n → Fin n → ℝ)) := (bundle n n).pullback isScSmoothMap_down

/-- The action of `g` on the total space. -/
def actU (g : ULift.{1} G) : KU n → KU n := pullbackMap (proj n n) ULift.down (proj n n) ULift.down (isStrongBundleMap_actW σ g.down).covers fun _ => rfl

theorem isStrongBundleMap_actU (g : ULift.{1} G) : (BU n).IsStrongBundleMap (BU n) (fun x => g • x) (actU σ g) :=
  isStrongBundleMap_pullbackMap _ _ (isStrongBundleMap_actW σ g.down) (isScSmoothMap_smulU g) _

/-- The action of `G` on the total space, `g (x, w) = (g x, σ(g) w)`. -/
@[reducible] def mulActionU : MulAction (ULift.{1} G) (KU n) where
  smul := actU σ
  one_smul k := Subtype.ext (Prod.ext (one_smul (ULift.{1} G) k.1.1) (actW_one σ k.1.2))
  mul_smul g h k := Subtype.ext (Prod.ext (mul_smul g h k.1.1) (actW_mul σ g.down h.down k.1.2))

/-- The fibre of `ℝⁿ × ℝⁿ → ℝⁿ`. -/
def projFiberCLE (x : Fin n → ℝ) : (proj n n ⁻¹' {x}) ≃L[ℝ] (Fin n → ℝ) where
  toFun v := v.1.2
  invFun w := ⟨(x, w), rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by obtain ⟨⟨y, w⟩, h⟩ := v; obtain rfl : y = x := h; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

/-- **The chart of the bundle over the tautological uniformizer.** -/
def baseChart : BundleChartOver (baseMu σ) (LocalUniformizer.tautological (PU n) (isScSmoothMap_smulU (G := G))) :=
  { K := KU n
    p := pullbackProj (proj n n) ULift.down
    B := BU n
    actK := (mulActionU σ : MulAction (ULift.{1} G) (KU n))
    p_smul := fun _ _ => rfl
    isStrongBundleMap_smul := isStrongBundleMap_actU σ
    fiber := fun q => ((pullbackFiberCLE (P := proj n n) (f := (ULift.down : VU n → Fin n → ℝ)) q).trans (projFiberCLE q.down)).trans ContinuousLinearEquiv.ulift.symm
    obj_smul := fun _ _ => rfl }

/-! ## 3. The hypotheses of the pull-back -/

variable (G n) in
/-- The tautological uniformizer, as a family with one member. -/
def baseU (_ : Unit) : (baseS G n).Unif := ⟨LocalUniformizer.tautological (PU n) isScSmoothMap_smulU, (0 : VU n), rfl⟩

theorem baseU_surjective : Surjective (baseU G n) := fun Ψ => ⟨(), Subtype.ext (tautF_eq isScSmoothMap_smulU Ψ).symm⟩

/-- The family of charts with one member. -/
def charts (i : Unit) : BundleChartOver (baseMu σ) (baseU G n i).1 := baseChart σ

theorem isStrongBundleIsoOn_actU (g : ULift.{1} G) : (BU n).IsStrongBundleIsoOn (BU n) (isStrongBundleMap_actU σ g) univ univ :=
  letI := mulActionU (n := n) σ
  isStrongBundleIsoOn_univ_of_inverse (isStrongBundleMap_actU σ g) (isStrongBundleMap_actU σ g⁻¹) (isScSmoothMap_smulU g) (isScSmoothMap_smulU g⁻¹) (fun x => inv_smul_smul g x) (fun x => smul_inv_smul g x)
    (fun k : KU n => inv_smul_smul g k) (fun k : KU n => smul_inv_smul g k)

/-- The action of `g` on the base. -/
abbrev smU (g : ULift.{1} G) (x : VU n) : VU n := g • x

theorem tgt_eq (b : TautTrans (isScSmoothMap_smulU (G := G) (n := n))) : (b.tgt : VU n) = (b.mor.1 : ULift.{1} G) • (b.src : VU n) := by
  have h1 : b.mor.1 • b.mor.2 = b.tgt := b.tgt_mor
  have h2 : b.mor.2 = b.src := b.src_mor
  rw [← h1, h2]

/-- A transition `(x, (g, x), g x)` acts on the fibre by `g`. -/
theorem actU_eq_trans (b : TautTrans (isScSmoothMap_smulU (G := G) (n := n))) (k : KU n) (hk : (baseChart σ).p k = b.src) : actU σ b.mor.1 k = BundleChartOver.trans (baseChart σ) (baseChart σ) b k hk := by
  refine (baseChart σ).obj_injective ?_
  refine Eq.trans ?_ (BundleChartOver.obj_trans (D := baseChart σ) (D' := baseChart σ) b k hk).symm
  obtain ⟨q, ⟨g, x⟩, q', h1, h2⟩ := b
  obtain rfl : x = q := h1
  obtain rfl : g • x = q' := h2
  obtain ⟨⟨y, w⟩, hw⟩ := k
  obtain rfl : y = x := hk
  rfl

/-- **The transitions act on the bundle by local strong bundle isomorphisms**, since the group element is locally constant. -/
theorem hasBundleTransitions_base : HasBundleTransitions (S := baseS G n) (Ψ := baseU G n) (charts σ) := by
  intro i j a₀
  have hg : Continuous fun a : TwistTrans (isScSmoothMap_smulU (G := G) (n := n)) (TranslationTwist.refl _ _) => a.mor.1 := continuous_fst.comp (twistHomeomorph _ (TranslationTwist.refl _ _)).symm.continuous
  refine ⟨{b | b.mor.1 = a₀.mor.1}, univ, univ, smU a₀.mor.1, actU σ a₀.mor.1, (isOpen_discrete {a₀.mor.1}).preimage hg, rfl, MBLocIso.of_isoOn (isStrongBundleIsoOn_actU σ a₀.mor.1), fun b hb => ?_⟩
  have hb1 : b.mor.1 = a₀.mor.1 := hb
  exact ⟨mem_univ _, (tgt_eq b).trans (congrArg (fun g => smU (n := n) g b.src) hb1), fun k hk => (congrArg (fun g => actU σ g k) hb1.symm).trans (actU_eq_trans σ b k hk)⟩

theorem isCovering_base : IsCovering (S := baseS G n) (baseU G n) := fun x => ⟨(), x, rfl⟩

theorem mem_F_base (i : Unit) (q : (baseU G n i).1.O) : (baseU G n i).1 ∈ (baseS G n).F ((baseU G n i).1.obj q) := rfl

theorem hcov_base : (baseS G n).HasCoveringUniformizers := (baseS G n).hasCoveringUniformizers_of_hasUniformizers (twistConstruction_hasUniformizers _ _)

/-! ## 4. The section -/

section Section

variable {σ} {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : ContDiff ℝ ∞ φ) (heq : ∀ (g : G) x, φ (g • x) = σ g (φ x))

variable (σ φ) in
/-- The family `x ↦ φ(x) ∈ μ(x)`. -/
def famU (x : (base G n).Obj) : (baseMu σ).V x := (⟨φ (ULift.down (x : VU n))⟩ : VU n)

include heq in
theorem natural_famU (ψ : (base G n).Mor) : (baseMu σ).map ψ (famU σ φ ((base G n).toGroupoidStr.src ψ)) = famU σ φ ((base G n).toGroupoidStr.tgt ψ) :=
  congrArg (ULift.up : (Fin n → ℝ) → VU n) (heq ψ.1.down ψ.2.down).symm

variable (φ) in
/-- The section in the chart. -/
def secU (x : VU n) : KU n := ⟨(x, fSec φ x.down), rfl⟩

variable (σ) in
theorem secU_eq (i : Unit) : secU φ = (charts (G := G) σ i).secOf (famU σ φ) := (charts (G := G) σ i).eq_secOf fun _ => rfl

include hφ in
theorem isScFredholmSectionTame_secU : (BU n).IsScFredholmSectionTame (secU φ) := by
  have h0 := isScFredholmSectionTame_fSec (1 : Unit →* ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) hφ
  have hs : (BU n).IsScSmoothSection (secU φ) := ⟨fun _ => rfl, (bundle n n).isScSmoothMap_pullbackPair isScSmoothMap_down (P := proj n n) (f := (ULift.down : VU n → Fin n → ℝ)) (a := id) (b := fSec φ ∘ ULift.down) MPolyfold.isScSmoothMap_id
    (h0.isScSmooth.2.comp isScSmoothMap_down) fun _ => rfl⟩
  refine isScFredholmSectionTame_of_forall (B' := bundle n n) hs fun x => ?_
  have hi : (BU n).IsStrongBundleIsoOn (bundle n n) _ univ univ := (bundle n n).isStrongBundleIsoOn_pullbackProj' isScSmoothMap_down isScDiffeoOn_down x
  exact ⟨univ, univ, hi.toLocalIso, fSec φ, mem_univ _, fun y _ => (hi.toLocalIso.zero.left_inv (secU φ y) (mem_univ _)).symm, h0⟩

include hφ in
variable (σ) in
/-- **The section is tame sc-Fredholm in the charts.** -/
theorem isScFredholmSectionTame_base (i : Unit) : (charts (G := G) σ i).B.IsScFredholmSectionTame ((charts (G := G) σ i).secOf (famU σ φ)) := secU_eq (G := G) (φ := φ) σ i ▸ isScFredholmSectionTame_secU hφ

variable [FaithfulSMul G (Fin n → ℝ)] (F : Type 1) [MulAction (ULift.{1} G) F] [Finite F]

variable (G n) in
/-- The functor `D(x) = F` with its local triviality. -/
abbrev exSystem : LocalSystem (baseS G n) (translationFiber isScSmoothMap_smulU F) := translationSystem isScSmoothMap_smulU F

variable (σ) in
/-- **The pull-back of the strong bundle `ℝⁿ × ℝⁿ → ℝⁿ` over `G ⋉ ℝⁿ` to `∫D`**, for the polyfold structure `totalPolyfold`. -/
def exBundle := pullBundle (c := (exSystem G n F).defaultChoice hcov_base) (charts σ) (hasBundleTransitions_base σ) (prefers_of_surjective _ baseU_surjective) isCovering_base isZhou_base isEffective_base mem_F_base

/-- **The section `[(x, d)] ↦ [((x, d), φ(x))]`.** -/
def exSection : StrongPolyfoldBundle.ScSection (exBundle σ F) :=
  pullSection (c := (exSystem G n F).defaultChoice hcov_base) (charts σ) (hasBundleTransitions_base σ) (prefers_of_surjective _ baseU_surjective) isCovering_base isZhou_base isEffective_base mem_F_base
    (natural_famU heq) fun i => (isScFredholmSectionTame_base σ hφ i).isScSmooth

theorem isTameFredholm_exSection : (exSection hφ heq F).IsTameFredholm := isTameFredholm_pullSection _ _ _ _ _ _ _ _ _ (isScFredholmSectionTame_base σ hφ)

theorem mem_solutionSet_exSection (x : VU n) (d : F) : (translationFiber (isScSmoothMap_smulU (G := G) (n := n)) F).groupoid.π ⟨x, d⟩ ∈ (exSection hφ heq F).solutionSet ↔ φ x.down = 0 :=
  (mem_solutionSet_pullSection _ _ _ _ _ _ _ _ _ _).trans ⟨fun h => congrArg ULift.down (h : (⟨φ x.down⟩ : VU n) = 0), fun h => congrArg (ULift.up : (Fin n → ℝ) → VU n) h⟩

end Section

/-! ## 5. The sc⁺-sections through given vectors, and the index -/

section Plus

theorem admitsBumpFunctions_PU : (PU n).AdmitsBumpFunctions := by
  intro x U hU hx
  obtain ⟨f, hf, hfx, hs⟩ := admitsBumpFunctions_AG (1 : Unit →* ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) x.down ((upHomeo n) ⁻¹' U) (hU.preimage (upHomeo n).continuous) hx
  exact ⟨f ∘ ULift.down, hf.comp isScSmoothMap_down, hfx, fun y hy => hs (tsupport_comp_subset_preimage f continuous_uliftDown hy)⟩

theorem hasScPlusSectionsThrough_BU : (BU n).HasScPlusSectionsThrough := MPolyfold.AdmitsBumpFunctions.hasScPlusSectionsThrough admitsBumpFunctions_PU

theorem admitsModelBumpFunctions_base : (baseS G n).AdmitsModelBumpFunctions :=
  admitsModelBumpFunctions_of_unif hcov_base fun Ψ => by
    obtain ⟨i, rfl⟩ := baseU_surjective Ψ
    exact admitsBumpFunctions_PU

variable {σ} [FaithfulSMul G (Fin n → ℝ)] (F : Type 1) [MulAction (ULift.{1} G) F] [Finite F]

/-- **Every strong bundle structure in the class `exBundle` has sc⁺-sections through all smooth vectors over smooth points.** -/
theorem hasScPlusSectionsThrough_exBundle (R : StrongPolyfoldBundleStructure (pullGCT (c := (exSystem G n F).defaultChoice hcov_base) (charts σ) (hasBundleTransitions_base σ) (prefers_of_surjective _ baseU_surjective) isCovering_base).proj.orbitMap)
    (hR : ⟦R⟧ = exBundle σ F) : R.A.B.HasScPlusSectionsThrough := hasScPlusSectionsThrough_of_bump _ _ _ _ _ _ _ admitsModelBumpFunctions_base R hR

variable {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : ContDiff ℝ ∞ φ)

/-- The isomorphism of `BU n` with `ℝⁿ × ℝⁿ → ℝⁿ`. -/
def isoBU (x : VU n) : LocalIso (BU n) (bundle n n) univ univ :=
  IsStrongBundleIsoOn.toLocalIso (B := BU n) (B' := bundle n n) ((bundle n n).isStrongBundleIsoOn_pullbackProj' isScSmoothMap_down isScDiffeoOn_down x)

/-- The chart point over `x` which corresponds to the translation chart centred at `x`. -/
def chartPointU (x : VU n) : ChartPoint (BU n) x where
  c := (isoBU x).transportChart (centredChartPoint (k := n) x.down).c (subset_univ _)
  isChart := (isoBU x).isChart_transportChart _ (subset_univ _) (centredChartPoint (k := n) x.down).isChart
  mem_source := ⟨mem_univ _, mem_univ _⟩
  z := (centredChartPoint (k := n) x.down).z
  toBase_z := (centredChartPoint (k := n) x.down).toBase_z

include hφ in
/-- **The section has index `0` at every point.** -/
theorem isIndexAt_secU (x : VU n) : (BU n).IsIndexAt (secU φ) x 0 := by
  have hf := (isScFredholmSectionTame_secU hφ).toIsScFredholmSection
  obtain ⟨L, hL⟩ := (chartPointU x).linSet_nonempty hf (by
    refine (isLocalScDiffeo_down.mem_smoothSet_iff x).1 ?_
    rw [rnPolyfold_smoothSet]; exact mem_univ _) hasScPlusSectionsThrough_BU
  have h := ((chartPointU x).isFredholm_isIndexAt_of_mem_linSet hf hL).2
  have : FiniteDimensional ℝ ↥(chartPointU x).T := (inferInstance : FiniteDimensional ℝ ↥(centredChartPoint (k := n) x.down).T)
  have : FiniteDimensional ℝ ↥(chartPointU x).K := (inferInstance : FiniteDimensional ℝ ↥(centredChartPoint (k := n) x.down).K)
  have h1 : Module.finrank ℝ ↥(chartPointU x).T = n := finrank_T_centredChartPoint x.down
  have h2 : Module.finrank ℝ ↥(chartPointU x).K = n := finrank_K_centredChartPoint x.down
  rwa [fredholmIndex_of_finiteDimensional, h1, h2, sub_self] at h

variable (σ) in
include hφ in
/-- The index at the objects of `C` is `0`. -/
theorem indexIs_base (x : (base G n).Obj) : IndexIs (S := baseS G n) (Ψ := baseU G n) (charts σ) (famU σ φ) x 0 := fun i q _ => secU_eq (G := G) (φ := φ) σ i ▸ isIndexAt_secU hφ q

include hφ in
/-- **The index of the pulled-back section is `0` at every `(x, d)`.** -/
theorem indexIs_ex (e : (translationFiber (isScSmoothMap_smulU (G := G) (n := n)) F).EObj) :
    IndexIs (S := ((exSystem G n F).defaultChoice hcov_base).polyfold) (Ψ := ((exSystem G n F).defaultChoice hcov_base).pUnif (baseU G n)) (((exSystem G n F).defaultChoice hcov_base).pullCharts (charts σ)) (fun e => famU σ φ e.1) e 0 :=
  indexIs_pull (E := charts σ) (indexIs_base σ hφ e.1)

end Plus

/-! ## 6. The reflection -/

/-- The action of `G` on the base, as a representation. -/
def rhoHom : G →* ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) where
  toFun := rhoL
  map_one' := rhoL_one
  map_mul' := rhoL_mul

instance : FaithfulSMul ℤˣ (Fin 1 → ℝ) := ⟨fun {g g'} h => by
  have h1 : (g : ℤ) • (1 : ℝ) = (g' : ℤ) • (1 : ℝ) := congrFun (h fun _ => 1) 0
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_one] at h1
  exact Units.ext (Int.cast_injective h1)⟩

/-- **The pull-back for the reflection**: `-1` acts by `-1` on the base `ℝ` and on the fibre `ℝ`, and by multiplication on `F = {1, -1}`. -/
def reflectionBundle := exBundle (G := ℤˣ) (n := 1) rhoHom (ULift.{1} ℤˣ)

/-- The section given by `φ = id`. -/
def reflectionSection : StrongPolyfoldBundle.ScSection reflectionBundle := exSection (G := ℤˣ) (n := 1) (σ := rhoHom) contDiff_id (fun _ _ => rfl) (ULift.{1} ℤˣ)

theorem isTameFredholm_reflectionSection : reflectionSection.IsTameFredholm := isTameFredholm_exSection _ _ _

/-- The group acts non-trivially on the base, on the fibre and on `F`. -/
theorem reflection_nondegenerate : (∃ (g : ℤˣ) (x : Fin 1 → ℝ), g • x ≠ x) ∧ (∃ (g : ℤˣ) (w : Fin 1 → ℝ), rhoHom g w ≠ w) ∧ ∃ g d : ULift.{1} ℤˣ, g • d ≠ d := by
  have h : ∃ (g : ℤˣ) (x : Fin 1 → ℝ), g • x ≠ x := by
    by_contra h
    push Not at h
    exact absurd (FaithfulSMul.eq_of_smul_eq_smul (α := Fin 1 → ℝ) (m₁ := (-1 : ℤˣ)) (m₂ := 1) fun x => (h _ x).trans (h _ x).symm) (by decide)
  exact ⟨h, h, ⟨-1⟩, 1, fun h => absurd (congrArg ULift.down h) (by decide)⟩

/-- **The zero set is one point**, the class of `(0, 1)`, which is also the class of `(0, -1)`. -/
theorem reflection_solutionSet : reflectionSection.solutionSet = {(translationFiber (isScSmoothMap_smulU (G := ℤˣ) (n := 1)) (ULift.{1} ℤˣ)).groupoid.π ⟨(0 : VU 1), (1 : ULift.{1} ℤˣ)⟩} := by
  ext z
  induction z using Quotient.inductionOn with | h e => ?_
  obtain ⟨x, d⟩ := e
  change VU 1 at x
  change ULift.{1} ℤˣ at d
  refine (mem_solutionSet_exSection (G := ℤˣ) (n := 1) (σ := rhoHom) contDiff_id (fun _ _ => rfl) (ULift.{1} ℤˣ) x d).trans ⟨fun h => ?_, fun h => ?_⟩
  · obtain rfl : x = 0 := ULift.ext _ _ h
    refine (GroupoidStr.π_eq_π_iff _).2 (FiberFunctor.isomorphic_iff.2 ⟨(d⁻¹, (0 : VU 1)), rfl, ?_⟩)
    exact Sigma.ext (smul_zero (d⁻¹).down |> congrArg ULift.up) (heq_of_eq (inv_mul_cancel d))
  · obtain ⟨⟨g, y⟩, h1, h2⟩ := FiberFunctor.isomorphic_iff.1 ((GroupoidStr.π_eq_π_iff _).1 h)
    obtain rfl : (y : VU 1) = x := (h1 : x = y).symm
    have h3 : g.down • y.down = 0 := congrArg (fun e : Σ _ : VU 1, ULift.{1} ℤˣ => e.1.down) h2
    exact (smul_eq_zero_iff_eq g.down).1 h3

end PullbackExample

end SFT
