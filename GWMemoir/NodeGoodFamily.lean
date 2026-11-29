import GWMemoir.ConstantBase
import GWMemoir.NodeSaProp312

/-!
# The good uniformizing family at the nodal constant map, constant sections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (Definitions 3.6, 3.9,
3.11, Propositions 3.10, 3.12, Theorem 3.13, pp. 65–70), at the constant map `u ≡ q` from two
spheres joined at a node (`twoSpheres`), read against the 2021 book, Definitions 19.1.2–19.1.3.

The good uniformizing family centred at the nodal constant map is
`(a, η) ↦ α_{(a,η)} = (S_a, j(a), M_a, D_a, ⊕_a exp_u(η))` (`GWMemoir.NodeUnif`,
`GWMemoir.NodeSaProp312`).  On the constant sections `η ≡ v` it is the constant map
`exp_q(v)` on `S_a` (`nodeGood_represents` in `GWMemoir.NodeGoodInstance`).  This file builds the
category and the uniformizer of these stable maps, in the library's form.

## What is formalized

* `nodeGoodObj a p`: the constant stable map `u ≡ p` with four marked points on `S_a`,
  `a ∈ B_{1/2}` (`nodeGoodBall`): on `nodeSa_surf a` for `a ≠ 0` and on `twoSpheres` for `a = 0`
  (the domains `nodeSa_family`).
* **`nodeGood_iso`** (Proposition 3.12 on this family): an isomorphism
  `nodeGoodObj a p → nodeGoodObj a' p'` forces `(a', p') = (a, p)` and is the identity.
* `nodeGoodCat`: the full subcategory of these stable maps; every morphism is a unit
  (`nodeGoodCat_mor_eq_unit`).
* `nodeGoodUnif`: the uniformizer `{1} ⋉ (B_{1/2} × Q) → C`, `(a, p) ↦ nodeGoodObj a p`, with
  `B_{1/2} × Q` a manifold as M-polyfold of the constant scale; `nodeGoodU`: the uniformizer
  construction `F(α) = {Ψ}`.
* `nodeGoodCS`: core-smoothness (memoir pp. 27–28): the domain isomorphisms of a germ, read on the
  core `S \ (D_x ∪ D_y)` of the small disk structure `nodeU_stdDisks` (the core of `S` is the core
  of every `S_a`, through `nodeSa_Psi`), form an sc-smooth family on `V × core`.
  `nodeGoodCS_iff`: it holds exactly on the open sets.

## Readings

* The parameter space is the slice `η ≡ v` of the memoir's `O` (3.1), together with the gluing
  parameter `a`; the non-constant sections are not in it, so the statements test how the
  Deligne–Mumford parameter and the node are wired to the book, not the analysis behind
  Theorem 3.13.  The memoir's family for non-constant `η` needs `⊕_a exp_u(η)` to be of class
  `(3, δ₀)` on `S_a`, which is not formalized.
* The stabilization is empty (`memoir_stabilization_node`), the automorphism group is trivial
  (`memoir_automorphism_group_node`), so Definition 3.6 (9) asks nothing and Definition 3.6 (10)
  is `memoir_definition_2_12_three_node`; the action of Definition 3.11 is trivial.
* `O` and `G` live in the universe of `C`: `O = ULift (B_{1/2} × Q)`, `G = PUnit`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck

/-! ## 1. The gluing parameters and the domains -/

/-- The disc `B_{1/2} ⊂ ℂ` of gluing parameters, as an open set (a manifold). -/
def nodeGoodBall : TopologicalSpace.Opens ℂ := ⟨Metric.ball 0 (1 / 2), Metric.isOpen_ball⟩

lemma nodeGood_norm_lt (a : nodeGoodBall) : ‖(a : ℂ)‖ < 1 / 2 :=
  mem_ball_zero_iff.1 a.2

/-- The centre `a = 0`. -/
def nodeGoodBall0 : nodeGoodBall := ⟨0, Metric.mem_ball_self (by norm_num)⟩

/-- The domain `S_a` of the family: `twoSpheres` for `a = 0`, `nodeSa_surf a` otherwise. -/
abbrev nodeGoodDom (a : nodeGoodBall) : NodalSurface 4 := nodeSa_family a (nodeGood_norm_lt a)

lemma nodeGoodDom_zero {a : nodeGoodBall} (h : (a : ℂ) = 0) : nodeGoodDom a = twoSpheres :=
  dif_pos h

lemma nodeGoodDom_ne {a : nodeGoodBall} (h : (a : ℂ) ≠ 0) :
    nodeGoodDom a = nodeSa_surf a h (nodeGood_norm_lt a) :=
  dif_neg h

lemma nodeGoodDom_cases (a : nodeGoodBall) :
    nodeGoodDom a = twoSpheres ∨ ∃ h : (a : ℂ) ≠ 0, nodeGoodDom a = nodeSa_surf a h
      (nodeGood_norm_lt a) := by
  by_cases h : (a : ℂ) = 0
  · exact Or.inl (nodeGoodDom_zero h)
  · exact Or.inr ⟨h, nodeGoodDom_ne h⟩

/-- **The domains determine the gluing parameter** (Definition 2.12, third condition). -/
theorem nodeGoodDom_injective {a a' : nodeGoodBall} (h : nodeGoodDom a = nodeGoodDom a') :
    a = a' :=
  Subtype.ext ((memoir_definition_2_12_three_node (nodeGood_norm_lt a)
    (nodeGood_norm_lt a')).1 (by
      have h' : nodeSa_family a (nodeGood_norm_lt a) = nodeSa_family a' (nodeGood_norm_lt a') := h
      rw [← h']
      exact ⟨NodalSurface.Iso.refl _⟩))

/-! ## 2. The constant stable maps on `S_a` -/

section Obj

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

variable (om : SymplecticForm E Q) (k : ℕ) (δ : ℝ)

/-- **The constant stable map `u ≡ p` on `S_a`**, four marked points, `a ∈ B_{1/2}`: for `a = 0`
the map `twoSpheresStableMap`, for `a ≠ 0` the map `nodeSa_constStableMap`. -/
def nodeGoodObj (a : nodeGoodBall) (p : Q) : StableMap om 4 k δ where
  dom := nodeGoodDom a
  u _ := p
  continuous := continuous_const
  nodal := by
    rcases nodeGoodDom_cases a with h | ⟨h0, h⟩ <;> rw [h]
    · exact (twoSpheresStableMap om p k δ).nodal
    · exact (nodeSa_constStableMap a h0 (nodeGood_norm_lt a) om p k δ).nodal
  regular := by
    rcases nodeGoodDom_cases a with h | ⟨h0, h⟩ <;> rw [h]
    · exact (twoSpheresStableMap om p k δ).regular
    · exact (nodeSa_constStableMap a h0 (nodeGood_norm_lt a) om p k δ).regular
  matching _ _ _ := rfl
  area_nonneg := by
    rcases nodeGoodDom_cases a with h | ⟨h0, h⟩ <;> rw [h]
    · exact (twoSpheresStableMap om p k δ).area_nonneg
    · exact (nodeSa_constStableMap a h0 (nodeGood_norm_lt a) om p k δ).area_nonneg
  stable := by
    rcases nodeGoodDom_cases a with h | ⟨h0, h⟩ <;> rw [h]
    · exact (twoSpheresStableMap om p k δ).stable
    · exact (nodeSa_constStableMap a h0 (nodeGood_norm_lt a) om p k δ).stable

variable {om k δ}

/-- **Proposition 3.12 on the family `(a, p) ↦ nodeGoodObj a p`**: an isomorphism
`nodeGoodObj a p → nodeGoodObj a' p'` forces `a' = a` (the cross-ratio of the four marked points,
`memoir_definition_2_12_three_node`), `p' = p`, and its domain map is the identity. -/
theorem nodeGood_iso {a a' : nodeGoodBall} {p p' : Q}
    (f : (nodeGoodObj om k δ a p).Iso (nodeGoodObj om k δ a' p')) :
    a = a' ∧ p' = p := by
  refine ⟨Subtype.ext ((memoir_definition_2_12_three_node (nodeGood_norm_lt a)
    (nodeGood_norm_lt a')).1 ⟨f.φ⟩), ?_⟩
  exact f.comm ((nodeGoodDom a).marked 0)

/-- Every automorphism of `nodeGoodObj a p` is the identity. -/
theorem nodeGood_aut_eq_refl {a : nodeGoodBall} {p : Q}
    (f : (nodeGoodObj om k δ a p).Iso (nodeGoodObj om k δ a p)) : f = StableMap.Iso.refl _ := by
  have h := (memoir_definition_2_12_three_node (nodeGood_norm_lt a) (nodeGood_norm_lt a)).2 f.φ
  exact StableMap.Iso.ext fun x => by rw [h]; rfl

theorem nodeGoodObj_injective {a a' : nodeGoodBall} {p p' : Q}
    (h : nodeGoodObj om k δ a p = nodeGoodObj om k δ a' p') : a = a' ∧ p = p' := by
  have f : (nodeGoodObj om k δ a p).Iso (nodeGoodObj om k δ a' p') := by
    rw [← h]; exact StableMap.Iso.refl _
  obtain ⟨h1, h2⟩ := nodeGood_iso f
  exact ⟨h1, h2.symm⟩

instance nodeGood_subsingleton_iso {a a' : nodeGoodBall} {p p' : Q} :
    Subsingleton ((nodeGoodObj om k δ a p).Iso (nodeGoodObj om k δ a' p')) := by
  refine ⟨fun f g => ?_⟩
  obtain ⟨rfl, rfl⟩ := nodeGood_iso f
  exact (nodeGood_aut_eq_refl f).trans (nodeGood_aut_eq_refl g).symm

variable (om k δ) in
/-- The objects: the constant stable maps on `S_a`, `a ∈ B_{1/2}`. -/
def nodeGoodOb : Set (StableMap om 4 k δ) :=
  range fun x : nodeGoodBall × Q => nodeGoodObj om k δ x.1 x.2

lemma nodeGoodOb_finite :
    ∀ α ∈ nodeGoodOb om k δ, ∀ β ∈ nodeGoodOb om k δ, Finite (StableMap.Iso α β) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact Finite.of_subsingleton

end Obj

/-! ## 3. The category -/

section Cat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

variable (om : SymplecticForm E Q) (k : ℕ) (δ : ℝ)

/-- **The full subcategory of the constant stable maps on `S_a`, `a ∈ B_{1/2}`.** -/
abbrev nodeGoodCat : GroupoidalCategory.{1} := gwSub (nodeGoodOb om k δ) nodeGoodOb_finite

variable {om k δ}

/-- The object `nodeGoodObj a p` of the category. -/
def nodeGoodObjC (a : nodeGoodBall) (p : Q) : (nodeGoodCat om k δ).Obj :=
  ⟨nodeGoodObj om k δ a p, (a, p), rfl⟩

theorem nodeGoodObjC_injective {x y : nodeGoodBall × Q}
    (h : nodeGoodObjC (om := om) (k := k) (δ := δ) x.1 x.2 = nodeGoodObjC y.1 y.2) : x = y := by
  obtain ⟨h1, h2⟩ := nodeGoodObj_injective (congrArg Subtype.val h)
  exact Prod.ext h1 h2

theorem exists_nodeGoodObjC (α : (nodeGoodCat om k δ).Obj) :
    ∃ x : nodeGoodBall × Q, nodeGoodObjC x.1 x.2 = α := by
  obtain ⟨_, x, rfl⟩ := α
  exact ⟨x, rfl⟩

/-- **Every morphism of `nodeGoodCat` is a unit** (Proposition 3.12 with `G = {1}`). -/
theorem nodeGoodCat_mor_eq_unit (φ : (nodeGoodCat om k δ).Mor) :
    φ = (nodeGoodCat om k δ).toGroupoidStr.unit ((nodeGoodCat om k δ).toGroupoidStr.src φ) := by
  obtain ⟨⟨α, β, f⟩, hα, hβ⟩ := φ
  obtain ⟨x, hx⟩ := hα
  obtain ⟨y, hy⟩ := hβ
  change nodeGoodObj om k δ x.1 x.2 = α at hx
  change nodeGoodObj om k δ y.1 y.2 = β at hy
  subst hx hy
  obtain ⟨h1, h2⟩ := nodeGood_iso f
  obtain ⟨a, p⟩ := x
  obtain ⟨a', p'⟩ := y
  dsimp only at h1 h2 f
  subst h1 h2
  have hf := nodeGood_aut_eq_refl f
  subst hf
  rfl

theorem nodeGoodCat_src_eq_tgt (φ : (nodeGoodCat om k δ).Mor) :
    (nodeGoodCat om k δ).toGroupoidStr.src φ = (nodeGoodCat om k δ).toGroupoidStr.tgt φ := by
  conv_rhs => rw [nodeGoodCat_mor_eq_unit φ]
  exact ((nodeGoodCat om k δ).toGroupoidStr.tgt_unit _).symm

/-- **Transitions are determined by their source**. -/
theorem nodeGood_trans_eq_of_src {Ψ Ψ' : (nodeGoodCat om k δ).Uniformizer} {a b : Ψ.Trans Ψ'}
    (h : a.src = b.src) : a = b := by
  have hm : ∀ c : Ψ.Trans Ψ', c.mor = (nodeGoodCat om k δ).toGroupoidStr.unit (Ψ.obj c.src) :=
    fun c => (nodeGoodCat_mor_eq_unit c.mor).trans (congrArg _ c.src_mor)
  have ht : ∀ c : Ψ.Trans Ψ', Ψ'.obj c.tgt = Ψ.obj c.src := fun c =>
    c.tgt_mor.symm.trans ((nodeGoodCat_src_eq_tgt c.mor).symm.trans c.src_mor)
  refine GroupoidStr.TransitionSet.ext h ?_ ?_
  · rw [hm a, hm b, h]
  · exact Ψ'.injective_obj ((ht a).trans (h ▸ (ht b).symm))

end Cat

/-! ## 4. The uniformizer and the uniformizer construction -/

section Unif

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  [T2Space Q] [ParacompactSpace Q] [SecondCountableTopology Q]

/-- `B_{1/2} × Q` is paracompact: `Q` is metrizable (paracompact, Hausdorff, second countable). -/
instance nodeGood_paracompactSpace {Q : Type} [TopologicalSpace Q] [T2Space Q] [ParacompactSpace Q]
    [SecondCountableTopology Q] : ParacompactSpace (nodeGoodBall × Q) := by
  have : TopologicalSpace.MetrizableSpace Q := inferInstance
  let _ := TopologicalSpace.metrizableSpaceMetric Q
  infer_instance

variable (E Q) in
/-- `B_{1/2} × Q` as an M-polyfold of the constant scale, on `ULift (B_{1/2} × Q)`. -/
abbrev nodeGoodPoly : MPolyfold (ULift.{1} (nodeGoodBall × Q)) :=
  manifoldMPolyfold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) (nodeGoodBall × Q) Homeomorph.ulift

variable (om : SymplecticForm E Q) (k : ℕ) (δ : ℝ)

/-- The functor `{1} ⋉ (B_{1/2} × Q) → C`, `(a, p) ↦ nodeGoodObj a p`, every morphism to a
unit. -/
def nodeGoodFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} (ULift.{1} (nodeGoodBall × Q)) _ trivAct)
    (nodeGoodCat om k δ).toGroupoidStr :=
  letI := trivAct (Q := nodeGoodBall × Q)
  { obj := fun x => nodeGoodObjC x.down.1 x.down.2
    mor := fun p => (nodeGoodCat om k δ).toGroupoidStr.unit (nodeGoodObjC p.2.down.1 p.2.down.2)
    src_mor := fun _ => (nodeGoodCat om k δ).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (nodeGoodCat om k δ).toGroupoidStr.tgt_unit _
    mor_comp := fun x y h => by
      have h' : x.2 = y.2 := h
      change (nodeGoodCat om k δ).toGroupoidStr.unit (nodeGoodObjC y.2.down.1 y.2.down.2) =
        (nodeGoodCat om k δ).toGroupoidStr.comp ((nodeGoodCat om k δ).toGroupoidStr.unit
          (nodeGoodObjC x.2.down.1 x.2.down.2))
          ((nodeGoodCat om k δ).toGroupoidStr.unit (nodeGoodObjC y.2.down.1 y.2.down.2))
      rw [h']
      exact ((nodeGoodCat om k δ).toGroupoidStr.unit_comp_of_eq
        ((nodeGoodCat om k δ).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

/-- **The uniformizer of the family** (2021 Definition 19.1.2): `O = B_{1/2} × Q` (constant
scale), `G = {1}`, `Ψ(a, p) = nodeGoodObj a p`; fully faithful and injective on objects
(Proposition 3.12, `nodeGood_iso`). -/
def nodeGoodUnif : (nodeGoodCat om k δ).Uniformizer where
  O := ULift.{1} (nodeGoodBall × Q)
  P := nodeGoodPoly E Q
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := trivAct
  smooth_smul _ := (nodeGoodPoly E Q).isScSmoothMap_id
  functor := nodeGoodFunctor om k δ
  injective_obj x x' h := ULift.ext _ _ (nodeGoodObjC_injective h)
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' φ hs ht => ?_
    have hx : x = x' := ULift.ext _ _ (nodeGoodObjC_injective
      (hs.symm.trans ((nodeGoodCat_src_eq_tgt φ).trans ht)))
    subst hx
    refine ⟨(PUnit.unit, x), rfl, rfl, ?_⟩
    change (nodeGoodCat om k δ).toGroupoidStr.unit (nodeGoodObjC x.down.1 x.down.2) = φ
    rw [nodeGoodCat_mor_eq_unit φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem nodeGoodUnif_obj (x : (nodeGoodUnif om k δ).O) :
    (nodeGoodUnif om k δ).obj x = nodeGoodObjC x.down.1 x.down.2 := rfl

/-- **The uniformizer construction** `F(α) = {Ψ}` (2021 Definition 19.1.3). -/
def nodeGoodU : (nodeGoodCat om k δ).UniformizerConstruction where
  F _ := {nodeGoodUnif om k δ}
  isAt α Ψ h := by
    rw [mem_singleton_iff.1 h]
    obtain ⟨x, rfl⟩ := exists_nodeGoodObjC α
    exact ⟨ULift.up x, rfl⟩

variable {om k δ}

theorem nodeGoodU_unif_eq (Ψ : (nodeGoodU om k δ).Unif) : Ψ.1 = nodeGoodUnif om k δ :=
  let ⟨_, _, h⟩ := Ψ
  mem_singleton_iff.1 h

variable (om k δ) in
/-- **Memoir Proposition 3.10 on this family**: every class meets the uniformizer. -/
theorem nodeGoodU_hasClassUniformizers : (nodeGoodU om k δ).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers fun _ => ⟨_, rfl⟩

theorem nodeGoodUnif_surjective (α : (nodeGoodCat om k δ).Obj) :
    ∃ x : (nodeGoodUnif om k δ).O, (nodeGoodUnif om k δ).obj x = α := by
  obtain ⟨x, rfl⟩ := exists_nodeGoodObjC α
  exact ⟨ULift.up x, rfl⟩

end Unif

/-! ## 5. The core and core-smoothness -/

section Core

/-- The core `S \ (D_x ∪ D_y)` of the small disk structure `nodeU_stdDisks`, as a subset of `S`. -/
def nodeGoodCore : Set S22 := {z | z ∉ nodeU_stdDisks.Dx ∧ z ∉ nodeU_stdDisks.Dy}

lemma nodeGood_disc_eq :
    {p : S2 | nodeSa_disc p} =
      nodeU_chart.symm '' Metric.closedBall 0 (Real.exp (-2 * Real.pi)) := by
  ext p
  constructor
  · intro hp
    exact ⟨nodeU_chart p, mem_closedBall_zero_iff.2 hp.2, nodeSa_chi_symm_chi hp.1⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨nodeSa_chi_symm_ne z, by rw [nodeSa_chi_chi_symm]; exact mem_closedBall_zero_iff.1 hz⟩

lemma nodeGood_isCompact_disc : IsCompact {p : S2 | nodeSa_disc p} := by
  rw [nodeGood_disc_eq]
  exact (isCompact_closedBall _ _).image nodeU_continuous_chart_symm

lemma nodeGood_isClosed_Dx : IsClosed nodeU_stdDisks.Dx := by
  have e : nodeU_stdDisks.Dx = (Sum.inl '' {p : S2 | nodeSa_disc p} : Set S22) := by
    ext z
    rcases z with p | p
    · refine (nodeSa_mem_Dx p).trans ?_
      exact ⟨fun h => ⟨p, h, rfl⟩, fun ⟨p', h, e⟩ => Sum.inl_injective e ▸ h⟩
    · exact ⟨fun h => absurd h (nodeSa_inr_not_mem_Dx p), fun ⟨_, _, e⟩ => Sum.inl_ne_inr e |>.elim⟩
  rw [e]
  exact (nodeGood_isCompact_disc.image continuous_inl).isClosed

lemma nodeGood_isClosed_Dy : IsClosed nodeU_stdDisks.Dy := by
  have e : nodeU_stdDisks.Dy = (Sum.inr '' {p : S2 | nodeSa_disc p} : Set S22) := by
    ext z
    rcases z with p | p
    · exact ⟨fun h => absurd h (nodeSa_inl_not_mem_Dy p), fun ⟨_, _, e⟩ => Sum.inr_ne_inl e |>.elim⟩
    · refine (nodeSa_mem_Dy p).trans ?_
      exact ⟨fun h => ⟨p, h, rfl⟩, fun ⟨p', h, e⟩ => Sum.inr_injective e ▸ h⟩
  rw [e]
  exact (nodeGood_isCompact_disc.image continuous_inr).isClosed

/-- The core is open. -/
theorem nodeGood_isOpen_core : IsOpen nodeGoodCore := by
  have e : nodeGoodCore = (nodeU_stdDisks.Dx ∪ nodeU_stdDisks.Dy)ᶜ := by
    rw [compl_union]; rfl
  rw [e]
  exact (nodeGood_isClosed_Dx.union nodeGood_isClosed_Dy).isOpen_compl

/-- A point of the core: `-e₂` on the first sphere. -/
theorem nodeGood_mem_core : (Sum.inl (-pt 2) : S22) ∈ nodeGoodCore :=
  ⟨(nodeSa_mem_Dx (-pt 2)).not.2 nodeSa_not_disc_neg, nodeSa_inl_not_mem_Dy (-pt 2)⟩

open scoped Classical in
/-- **The core of `S` in `S_a`**: the identity for `a = 0`, and `z ↦ Ψ_a(z)` (`nodeSa_Psi`) on the
core part of `S_a = (S \ (D_x ∪ D_y)) ∪ Z_a` for `a ≠ 0` (off the core, an arbitrary point). -/
def nodeGoodCoreIn (a : nodeGoodBall) (z : S22) : (nodeGoodDom a).S :=
  if h : (a : ℂ) = 0 then cast (congrArg NodalSurface.S (nodeGoodDom_zero h).symm) z
  else cast (congrArg NodalSurface.S (nodeGoodDom_ne h).symm)
    (if hz : z ∈ nodeGoodCore then nodeSa_Psi a (Sum.inl ⟨z, hz⟩) else pt 0)

open scoped Classical in
theorem nodeGoodCoreIn_injOn (a : nodeGoodBall) : InjOn (nodeGoodCoreIn a) nodeGoodCore := by
  intro z hz z' hz' h
  unfold nodeGoodCoreIn at h
  by_cases h0 : (a : ℂ) = 0
  · rw [dif_pos h0, dif_pos h0] at h
    exact cast_inj _ |>.1 h
  · rw [dif_neg h0, dif_neg h0] at h
    have h1 := (cast_inj _).1 h
    have e1 : (if hz : z ∈ nodeGoodCore then nodeSa_Psi (a : ℂ) (Sum.inl ⟨z, hz⟩) else pt 0) =
        nodeSa_Psi (a : ℂ) (Sum.inl ⟨z, hz⟩) := dif_pos hz
    have e2 : (if hz : z' ∈ nodeGoodCore then nodeSa_Psi (a : ℂ) (Sum.inl ⟨z', hz⟩) else pt 0) =
        nodeSa_Psi (a : ℂ) (Sum.inl ⟨z', hz'⟩) := dif_pos hz'
    have h3 : nodeSa_Psi (a : ℂ) (Sum.inl ⟨z, hz⟩) = nodeSa_Psi (a : ℂ) (Sum.inl ⟨z', hz'⟩) :=
      e1.symm.trans (h1.trans e2)
    have h2 := (nodeSa_Psi_bijective (a := a) h0 (nodeGood_norm_lt a)).1 h3
    exact congrArg Subtype.val (Sum.inl_injective h2)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ}

/-- `x ∈ S_α` is the core point `z`: the domain of `α` is some `S_a` and `x` is `z` in it. -/
def NodeGoodIsCorePt {α : StableMap om 4 k δ} (x : α.dom.S) (z : S22) : Prop :=
  z ∈ nodeGoodCore ∧ ∃ (a : nodeGoodBall) (h : α.dom = nodeGoodDom a),
    cast (congrArg NodalSurface.S h) x = nodeGoodCoreIn a z

theorem nodeGoodIsCorePt_unique {α : StableMap om 4 k δ} {x : α.dom.S} {z z' : S22}
    (h : NodeGoodIsCorePt x z) (h' : NodeGoodIsCorePt x z') : z = z' := by
  obtain ⟨hz, a, ha, hx⟩ := h
  obtain ⟨hz', a', ha', hx'⟩ := h'
  obtain rfl := nodeGoodDom_injective (ha.symm.trans ha')
  exact nodeGoodCoreIn_injOn a hz hz' (hx.symm.trans hx')

theorem nodeGoodIsCorePt_obj (a : nodeGoodBall) (p : Q) {z : S22} (hz : z ∈ nodeGoodCore) :
    NodeGoodIsCorePt (α := nodeGoodObj om k δ a p) (nodeGoodCoreIn a z) z :=
  ⟨hz, a, rfl, rfl⟩

/-- **The domain isomorphism of a morphism, read on the core** (memoir pp. 27–28): for
`φ : α → β`, `z ↦ z'` with `φ(z) = z'` for the core points `z ∈ S_α`, `z' ∈ S_β`; off the core,
the identity. -/
def nodeGoodCoreMap (φ : (nodeGoodCat om k δ).Mor) (z : S22) : S22 := by
  classical
  exact if z ∈ nodeGoodCore then Classical.epsilon fun z' =>
      ∃ x, NodeGoodIsCorePt (α := φ.1.1) x z ∧ NodeGoodIsCorePt (α := φ.1.2.1) (φ.1.2.2.φ.φ x) z'
    else z

/-- Every domain isomorphism of `nodeGoodCat` is the identity on the core. -/
theorem nodeGoodCoreMap_eq (φ : (nodeGoodCat om k δ).Mor) : nodeGoodCoreMap φ = id := by
  funext z
  obtain ⟨⟨α, β, f⟩, hα, hβ⟩ := φ
  obtain ⟨x, hx⟩ := hα
  obtain ⟨y, hy⟩ := hβ
  change nodeGoodObj om k δ x.1 x.2 = α at hx
  change nodeGoodObj om k δ y.1 y.2 = β at hy
  subst hx hy
  obtain ⟨h1, h2⟩ := nodeGood_iso f
  obtain ⟨a, p⟩ := x
  obtain ⟨a', p'⟩ := y
  dsimp only at h1 h2 f
  subst h1 h2
  have hf := nodeGood_aut_eq_refl f
  subst hf
  unfold nodeGoodCoreMap
  split_ifs with hz
  · have hex : ∃ z', ∃ x, NodeGoodIsCorePt (α := nodeGoodObj om k δ a p') x z ∧
        NodeGoodIsCorePt (α := nodeGoodObj om k δ a p') x z' :=
      ⟨z, _, nodeGoodIsCorePt_obj a p' hz, nodeGoodIsCorePt_obj a p' hz⟩
    obtain ⟨x, h, h'⟩ := Classical.epsilon_spec hex
    exact (nodeGoodIsCorePt_unique h h').symm
  · rfl

/-- `S² ⊔ S²` as an M-polyfold (constant scale). -/
abbrev nodeGoodS22Poly : MPolyfold S22 := manifoldMPolyfold 𝓘(ℝ, E2) S22 (Homeomorph.refl S22)

variable [T2Space Q] [ParacompactSpace Q] [SecondCountableTopology Q]

variable (om k δ) in
/-- **Core-smoothness** (memoir pp. 27–28): the family `(q, z) ↦ φ_q(z)` of the domain
isomorphisms of the germ `q ↦ Φ(q)`, read on the core (`nodeGoodCoreMap`), is sc-smooth on
`V × (S \ (D_x ∪ D_y))`; for the constant scales this is smoothness. -/
def nodeGoodCS : CSPred (nodeGoodU om k δ) := fun Ψ _ Φ V =>
  letI := MPolyfold.paracompactSpace_prod Ψ.1.P nodeGoodS22Poly
  (Ψ.1.P.prod nodeGoodS22Poly).IsScSmoothOn nodeGoodS22Poly
    (fun x => nodeGoodCoreMap (Φ x.1).mor x.2) (V ×ˢ nodeGoodCore)

/-- Core-smoothness holds exactly on the open sets: the domain isomorphisms are the identity on
the core. -/
theorem nodeGoodCS_iff {Ψ Ψ' : (nodeGoodU om k δ).Unif} {Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1}
    {V : Set Ψ.1.O} : nodeGoodCS om k δ Ψ Ψ' Φ V ↔ IsOpen V := by
  let _ := MPolyfold.paracompactSpace_prod Ψ.1.P nodeGoodS22Poly
  constructor
  · intro h
    have ho : IsOpen (V ×ˢ nodeGoodCore) := h.isOpen
    have hc : Continuous fun q : Ψ.1.O => (q, (Sum.inl (-pt 2) : S22)) :=
      continuous_id.prodMk continuous_const
    have := ho.preimage hc
    rwa [show (fun q : Ψ.1.O => (q, (Sum.inl (-pt 2) : S22))) ⁻¹' (V ×ˢ nodeGoodCore) = V by
      ext q; simp [nodeGood_mem_core]] at this
  · intro hV
    have he : (fun x : Ψ.1.O × S22 => nodeGoodCoreMap (Φ x.1).mor x.2) = Prod.snd :=
      funext fun x => congrFun (nodeGoodCoreMap_eq _) x.2
    change (Ψ.1.P.prod nodeGoodS22Poly).IsScSmoothOn nodeGoodS22Poly
      (fun x => nodeGoodCoreMap (Φ x.1).mor x.2) _
    rw [he]
    exact (MPolyfold.isScSmoothMap_snd Ψ.1.P nodeGoodS22Poly).mono
      (hV.prod nodeGood_isOpen_core) (subset_univ _)

end Core

end GWMemoir
