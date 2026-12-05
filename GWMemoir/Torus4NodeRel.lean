import GWMemoir.SaQUnif

/-!
# Relabelling the marked points of the nodal family on `O_q`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.2–1.4 and
Definition 3.9, Proposition 3.10 (pp. 68–69), Proposition 3.12; read against the 2021 book,
Definitions 19.1.2–19.1.3.  The boundary of `M̄_{0,4}` has three points, one for each splitting
of `{1, 2, 3, 4}` into two pairs.  The family `saQUnif` of `GWMemoir.SaQUnif` carries the marked
points `z₁, z₂` on the first sphere of `twoSpheres` and `z₃, z₄` on the second.  For a
permutation `σ` of `{1, 2, 3, 4}` the same family with the marked points read as
`(z_{σ(1)}, …, z_{σ(4)})` gives the chart at the splitting `σ⁻¹{1,2} | σ⁻¹{3,4}`.

## What is formalized

* `NodalSurface.relabelMarked X σ`: the marked points `i ↦ z_{σ(i)}`; `special_relabelMarked`,
  `isUnstableComponent_relabelMarked`: special points and stability do not change.
* `StableMap.relabelMarked α σ`; `StableMap.Iso.unrelabel`: an isomorphism of the relabelled maps
  is one of the original maps, with the same diffeomorphism.
* `t4nObj σ p = (saQObj p).relabelMarked σ`; **`t4n_proposition_3_12`** (Proposition 3.12 for the
  relabelled family, from `saQ_proposition_3_12`).
* The full subcategory `t4nCat σ`, the uniformizer `t4nUnif σ` on `O_q` (`G = {1}`), the
  construction `t4nU σ` with `F(α) = {Ψ}`, **`t4nU_hasClassUniformizers`** (Proposition 3.10).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck

/-! ## 1. Relabelling -/

namespace NodalSurface

variable {m : ℕ}

/-- **The marked points relabelled by `σ`**: `(S, j, (z_{σ(i)})_i, D)`. -/
def relabelMarked (X : NodalSurface m) (σ : Equiv.Perm (Fin m)) : NodalSurface m where
  S := X.S
  j := X.j
  marked := σ.toEmbedding.trans X.marked
  nodes := X.nodes
  finite_nodes := X.finite_nodes
  not_diag := X.not_diag
  disjoint := X.disjoint
  marked_not_nodal i := X.marked_not_nodal (σ i)
  connected := X.connected

theorem special_relabelMarked (X : NodalSurface m) (σ : Equiv.Perm (Fin m)) :
    (X.relabelMarked σ).special = X.special := by
  unfold special
  congr 1
  exact σ.surjective.range_comp X.marked

theorem isUnstableComponent_relabelMarked (X : NodalSurface m) (σ : Equiv.Perm (Fin m))
    (x : X.S) : (X.relabelMarked σ).IsUnstableComponent x ↔ X.IsUnstableComponent x := by
  unfold IsUnstableComponent
  rw [special_relabelMarked]
  rfl

end NodalSurface

section StableRel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ}

/-- **The stable map with the marked points relabelled by `σ`.** -/
def StableMap.relabelMarked (α : StableMap om m k δ) (σ : Equiv.Perm (Fin m)) :
    StableMap om m k δ where
  dom := α.dom.relabelMarked σ
  u := α.u
  continuous := α.continuous
  nodal := α.nodal
  regular := α.regular
  matching := α.matching
  area_nonneg := α.area_nonneg
  stable x h := α.stable x ((α.dom.isUnstableComponent_relabelMarked σ x).1 h)

/-- An isomorphism of the relabelled maps is an isomorphism of the maps, with the same
diffeomorphism. -/
def StableMap.Iso.unrelabel {σ : Equiv.Perm (Fin m)} {α β : StableMap om m k δ}
    (f : (α.relabelMarked σ).Iso (β.relabelMarked σ)) : α.Iso β :=
  ⟨⟨f.φ.φ, f.φ.holo, fun i => by
      have h : f.φ.φ (α.dom.marked (σ (σ.symm i))) = β.dom.marked (σ (σ.symm i)) :=
        f.φ.marked (σ.symm i)
      rwa [Equiv.apply_symm_apply] at h, f.φ.nodes⟩, f.comm⟩

theorem StableMap.Iso.unrelabel_apply {σ : Equiv.Perm (Fin m)} {α β : StableMap om m k δ}
    (f : (α.relabelMarked σ).Iso (β.relabelMarked σ)) (x : α.dom.S) :
    f.unrelabel.φ.φ x = f.φ.φ x := rfl

end StableRel

/-! ## 2. The relabelled family and Proposition 3.12 -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

section Obj

variable (om : SymplecticForm E Q) {q : Q} {J : AlmostComplexStructure E E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} {hsm : NeckSmooth A}
  {G : GlueDataN A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} (σ : Equiv.Perm (Fin 4))

/-- **The relabelled objects**: `saQObj p` with the marked points `i ↦ z_{σ(i)}`. -/
def t4nObj (p : saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) : StableMap om 4 3 (δ 0) :=
  (saQObj om p).relabelMarked σ

/-- **Proposition 3.12 for the relabelled family** (Memoir p. 69): an isomorphism
`t4nObj σ p → t4nObj σ p'` forces `p = p'`, and every automorphism is the identity. -/
theorem t4n_proposition_3_12 (h1 : ∀ j, A.s0 j = 1)
    {p p' : saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ} :
    (Nonempty ((t4nObj om σ p).Iso (t4nObj om σ p')) → p = p') ∧
      ∀ g : (t4nObj om σ p).Iso (t4nObj om σ p), g = StableMap.Iso.refl _ :=
  ⟨fun ⟨f⟩ => (saQ_proposition_3_12 om h1).1 ⟨f.unrelabel⟩, fun g => StableMap.Iso.ext fun x =>
    congrArg (fun h => h.φ.φ x) ((saQ_proposition_3_12 om h1 (p' := p)).2 g.unrelabel)⟩

end Obj

/-! ## 3. The category and the uniformizer -/

section Unif

variable (om : SymplecticForm E Q) (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (h1 : ∀ j, A.s0 j = 1) (σ : Equiv.Perm (Fin 4))

local notation "OQ" => saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ

/-- The relabelled objects of `O_q`. -/
def t4nOb : Set (StableMap om 4 3 (δ 0)) := range fun p : OQ => t4nObj om σ p

variable {om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ σ}

include h1 in
lemma t4n_subsingleton_iso {p p' : OQ} : Subsingleton ((t4nObj om σ p).Iso (t4nObj om σ p')) := by
  refine ⟨fun f g => ?_⟩
  obtain rfl := (t4n_proposition_3_12 om σ h1).1 ⟨f⟩
  exact ((t4n_proposition_3_12 om σ h1 (p' := p)).2 f).trans
    ((t4n_proposition_3_12 om σ h1 (p' := p)).2 g).symm

include h1 in
lemma t4nOb_finite : ∀ α ∈ t4nOb om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ σ,
    ∀ α' ∈ t4nOb om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ σ, Finite (StableMap.Iso α α') := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  have := t4n_subsingleton_iso (om := om) (σ := σ) h1 (p := x) (p' := y)
  exact Finite.of_subsingleton

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ σ) in
/-- **The full subcategory of the relabelled glued maps of `O_q`.** -/
abbrev t4nCat : GroupoidalCategory.{1} :=
  gwSub (t4nOb om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ σ) (t4nOb_finite h1)

local notation "CQ" => t4nCat om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 σ

/-- The object `t4nObj σ p` of the category. -/
def t4nObjC (p : OQ) : (CQ).Obj := ⟨t4nObj om σ p, p, rfl⟩

theorem t4nObjC_injective {p p' : OQ} (h : t4nObjC (om := om) (σ := σ) h1 p = t4nObjC h1 p') :
    p = p' := by
  have f : (t4nObj om σ p).Iso (t4nObj om σ p') := by
    rw [show t4nObj om σ p = t4nObj om σ p' from congrArg Subtype.val h]
    exact StableMap.Iso.refl _
  exact (t4n_proposition_3_12 om σ h1).1 ⟨f⟩

theorem exists_t4nObjC (α : (CQ).Obj) : ∃ p : OQ, t4nObjC h1 p = α := by
  obtain ⟨_, p, rfl⟩ := α
  exact ⟨p, rfl⟩

/-- **Every morphism of `t4nCat σ` is a unit** (Proposition 3.12 with `G = {1}`). -/
theorem t4nCat_mor_eq_unit (φ : (CQ).Mor) :
    φ = (CQ).toGroupoidStr.unit ((CQ).toGroupoidStr.src φ) := by
  obtain ⟨⟨α, α', f⟩, hα, hα'⟩ := φ
  obtain ⟨x, hx⟩ := hα
  obtain ⟨y, hy⟩ := hα'
  change t4nObj om σ x = α at hx
  change t4nObj om σ y = α' at hy
  subst hx hy
  obtain rfl := (t4n_proposition_3_12 om σ h1).1 ⟨f⟩
  have hf := (t4n_proposition_3_12 om σ h1 (p' := x)).2 f
  subst hf
  rfl

theorem t4nCat_src_eq_tgt (φ : (CQ).Mor) :
    (CQ).toGroupoidStr.src φ = (CQ).toGroupoidStr.tgt φ := by
  conv_rhs => rw [t4nCat_mor_eq_unit h1 φ]
  exact ((CQ).toGroupoidStr.tgt_unit _).symm

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ σ) in
/-- The functor `{1} ⋉ O_q → C`, `p ↦ t4nObj σ p`. -/
def t4nFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} (ULift.{1} OQ) _ trivAct) (CQ).toGroupoidStr :=
  letI := trivAct (Q := OQ)
  { obj := fun x => t4nObjC h1 x.down
    mor := fun p => (CQ).toGroupoidStr.unit (t4nObjC h1 p.2.down)
    src_mor := fun _ => (CQ).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (CQ).toGroupoidStr.tgt_unit _
    mor_comp := fun x y h => by
      have h' : x.2 = y.2 := h
      change (CQ).toGroupoidStr.unit (t4nObjC h1 y.2.down) =
        (CQ).toGroupoidStr.comp ((CQ).toGroupoidStr.unit (t4nObjC h1 x.2.down))
          ((CQ).toGroupoidStr.unit (t4nObjC h1 y.2.down))
      rw [h']
      exact ((CQ).toGroupoidStr.unit_comp_of_eq ((CQ).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ σ) in
/-- **The uniformizer on `O_q` for the relabelled family** (Definition 3.9, 2021 Definition
19.1.2): `O_q` an M-polyfold, `G = {1}`, `Ψ(a, v) = t4nObj σ (a, v)`; fully faithful and
injective on objects. -/
def t4nUnif : (CQ).Uniformizer where
  O := ULift.{1} OQ
  P := saQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := trivAct
  smooth_smul _ := (saQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ).isScSmoothMap_id
  functor := t4nFunctor om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 σ
  injective_obj x x' h := ULift.ext _ _ (t4nObjC_injective h1 h)
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' φ hs ht => ?_
    have hx : x = x' := ULift.ext _ _ (t4nObjC_injective h1
      (hs.symm.trans ((t4nCat_src_eq_tgt h1 φ).trans ht)))
    subst hx
    refine ⟨(PUnit.unit, x), rfl, rfl, ?_⟩
    change (CQ).toGroupoidStr.unit (t4nObjC h1 x.down) = φ
    rw [t4nCat_mor_eq_unit h1 φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem t4nUnif_obj (x : (t4nUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 σ).O) :
    (t4nUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 σ).obj x = t4nObjC h1 x.down := rfl

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ σ) in
/-- **The uniformizer construction** `F(α) = {Ψ}` (2021 Definition 19.1.3). -/
def t4nU : (CQ).UniformizerConstruction where
  F _ := {t4nUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 σ}
  isAt α Ψ h := by
    rw [mem_singleton_iff.1 h]
    obtain ⟨x, rfl⟩ := exists_t4nObjC h1 α
    exact ⟨ULift.up x, rfl⟩

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ σ) in
/-- **Memoir Proposition 3.10 for the relabelled family**: every class meets the uniformizer. -/
theorem t4nU_hasClassUniformizers :
    (t4nU om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 σ).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers fun _ => ⟨_, rfl⟩

theorem t4nUnif_surjective (α : (CQ).Obj) :
    ∃ x : (t4nUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 σ).O,
      (t4nUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 σ).obj x = α := by
  obtain ⟨x, rfl⟩ := exists_t4nObjC h1 α
  exact ⟨ULift.up x, rfl⟩

end Unif

end GWMemoir
