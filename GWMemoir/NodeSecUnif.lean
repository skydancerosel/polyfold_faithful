import GWMemoir.NodeSecFamily

/-!
# The uniformizer of the slice of non-constant sections at the nodal constant map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (Definitions 3.6, 3.9,
3.11, Propositions 3.10, 3.12, Theorem 3.13, pp. 65–70), Theorems 3.22, 1.6 and 1.10, read
against the 2021 book, Definitions 19.1.2–19.1.3, the Properties (19.3), Definition 19.4.1 and
Theorems 19.2.2, 19.5.3; at the constant map `u ≡ q` from two spheres joined at a node, with
target `E`.

The base is `B_{1/2} × E × ℝ^N`: the gluing parameter `a` and the sections
`η_{(c,θ)} = c + (∑ θ_i g_i) v` of `GWMemoir.NodeSecFamily`, which lie in the splicing core `K`
and are not constant for `θ ≠ 0`.  The objects are the glued maps `⊕_a exp_u(η_{(c,θ)})`
(`nodeSecObj`), stable maps of the class `(k, δ₀)` (`memoir_glued_regular_node`).  This
extends `GWMemoir.NodeGoodFamily` (the constant sections, `θ = 0`) to a finite-dimensional
slice of `K`.

## What is formalized

* `nodeSecCat`, `nodeSecUnif`, `nodeSecU`: the full subcategory of the glued maps of the slice,
  the uniformizer `{1} ⋉ (B_{1/2} × E × ℝ^N) → C` and the construction `F(α) = {Ψ}`; fully
  faithful by Proposition 3.12 on the slice (`nodeSec_proposition_3_12`).
* `nodeSecCS`: core-smoothness (memoir pp. 27–28), the domain isomorphisms read on the core
  `S \ (D_x ∪ D_y)`; `nodeSecCS_iff`: it holds exactly on the open sets.
* Proved, with no named proposition: Proposition 3.10, Theorem 3.13 for `nodeSecCS`,
  `CSClosed`, `PointFinite`, Theorems 3.22 and 1.6 (second countability), faithfulness of the
  actions; **`memoir_polyfold_structure_nodeSec`** (`memoir_polyfold_structure` applies) and
  **`memoir_theorem_1_10_nodeSec`**.

## Readings

* The slice is finite-dimensional: `F(α) = {Ψ}` is one family, the transitions are units, and
  the sc-smoothness of the transition germs between two general good families (Lemma 3.17,
  smoothness part) is not covered.
* The sections of the slice are smooth; the memoir's `O` (3.1) has all sections of class
  `H^{3,δ₀}` in `K`.
* The glued maps take values on the line `q + c + ℝ v`, so their area vanishes and
  `area_nonneg` holds; for general `η` it needs Stokes' theorem for `∫ u*ω`, not formalized.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The objects and the category -/

section Cat

variable (om : SymplecticForm E E) (k : ℕ) {δ : ℝ} (hδ : δ < 2 * Real.pi) (d : NodeSecData E)

/-- The objects: the glued maps of the slice on `S_a`, `a ∈ B_{1/2}`. -/
def nodeSecOb : Set (StableMap om 4 k δ) :=
  range fun x : nodeGoodBall × d.Par => nodeSecObj om k hδ d x.1 x.2

variable {om k hδ d}

instance nodeSec_subsingleton_iso {a a' : nodeGoodBall} {x x' : d.Par} :
    Subsingleton ((nodeSecObj om k hδ d a x).Iso (nodeSecObj om k hδ d a' x')) := by
  refine ⟨fun f g => ?_⟩
  obtain ⟨rfl, rfl⟩ := nodeSec_iso f
  exact (nodeSec_aut_eq_refl f).trans (nodeSec_aut_eq_refl g).symm

lemma nodeSecOb_finite :
    ∀ α ∈ nodeSecOb om k hδ d, ∀ β ∈ nodeSecOb om k hδ d, Finite (StableMap.Iso α β) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact Finite.of_subsingleton

variable (om k hδ d) in
/-- **The full subcategory of the glued maps of the slice.** -/
abbrev nodeSecCat : GroupoidalCategory.{1} := gwSub (nodeSecOb om k hδ d) nodeSecOb_finite

/-- The object `nodeSecObj a x` of the category. -/
def nodeSecObjC (a : nodeGoodBall) (x : d.Par) : (nodeSecCat om k hδ d).Obj :=
  ⟨nodeSecObj om k hδ d a x, (a, x), rfl⟩

theorem nodeSecObjC_injective {x y : nodeGoodBall × d.Par}
    (h : nodeSecObjC (om := om) (k := k) (hδ := hδ) x.1 x.2 = nodeSecObjC y.1 y.2) : x = y := by
  obtain ⟨h1, h2⟩ := nodeSecObj_injective (congrArg Subtype.val h)
  exact Prod.ext h1 h2

theorem exists_nodeSecObjC (α : (nodeSecCat om k hδ d).Obj) :
    ∃ x : nodeGoodBall × d.Par, nodeSecObjC x.1 x.2 = α := by
  obtain ⟨_, x, rfl⟩ := α
  exact ⟨x, rfl⟩

/-- **Every morphism of `nodeSecCat` is a unit** (Proposition 3.12 with `G = {1}`). -/
theorem nodeSecCat_mor_eq_unit (φ : (nodeSecCat om k hδ d).Mor) :
    φ = (nodeSecCat om k hδ d).toGroupoidStr.unit
      ((nodeSecCat om k hδ d).toGroupoidStr.src φ) := by
  obtain ⟨⟨α, β, f⟩, hα, hβ⟩ := φ
  obtain ⟨x, hx⟩ := hα
  obtain ⟨y, hy⟩ := hβ
  change nodeSecObj om k hδ d x.1 x.2 = α at hx
  change nodeSecObj om k hδ d y.1 y.2 = β at hy
  subst hx hy
  obtain ⟨h1, h2⟩ := nodeSec_iso f
  obtain ⟨a, p⟩ := x
  obtain ⟨a', p'⟩ := y
  dsimp only at h1 h2 f
  subst h1 h2
  have hf := nodeSec_aut_eq_refl f
  subst hf
  rfl

theorem nodeSecCat_src_eq_tgt (φ : (nodeSecCat om k hδ d).Mor) :
    (nodeSecCat om k hδ d).toGroupoidStr.src φ = (nodeSecCat om k hδ d).toGroupoidStr.tgt φ := by
  conv_rhs => rw [nodeSecCat_mor_eq_unit φ]
  exact ((nodeSecCat om k hδ d).toGroupoidStr.tgt_unit _).symm

/-- Transitions are determined by their source. -/
theorem nodeSec_trans_eq_of_src {Ψ Ψ' : (nodeSecCat om k hδ d).Uniformizer} {a b : Ψ.Trans Ψ'}
    (h : a.src = b.src) : a = b := by
  have hm : ∀ c : Ψ.Trans Ψ',
      c.mor = (nodeSecCat om k hδ d).toGroupoidStr.unit (Ψ.obj c.src) :=
    fun c => (nodeSecCat_mor_eq_unit c.mor).trans (congrArg _ c.src_mor)
  have ht : ∀ c : Ψ.Trans Ψ', Ψ'.obj c.tgt = Ψ.obj c.src := fun c =>
    c.tgt_mor.symm.trans ((nodeSecCat_src_eq_tgt c.mor).symm.trans c.src_mor)
  refine GroupoidStr.TransitionSet.ext h ?_ ?_
  · rw [hm a, hm b, h]
  · exact Ψ'.injective_obj ((ht a).trans (h ▸ (ht b).symm))

end Cat

/-! ## 2. The uniformizer -/

section Unif

variable (E) in
/-- The model of the base: `ℂ × (E × ℝ^N)`. -/
abbrev nodeSecModel (N : ℕ) := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E × EuclideanSpace ℝ (Fin N))

/-- `B_{1/2} × E × ℝ^N` as an M-polyfold of the constant scale, on `ULift`. -/
abbrev nodeSecPoly (d : NodeSecData E) : MPolyfold (ULift.{1} (nodeGoodBall × d.Par)) :=
  manifoldMPolyfold (nodeSecModel E d.N) (nodeGoodBall × d.Par) Homeomorph.ulift

variable (om : SymplecticForm E E) (k : ℕ) {δ : ℝ} (hδ : δ < 2 * Real.pi) (d : NodeSecData E)

/-- The functor `{1} ⋉ (B_{1/2} × E × ℝ^N) → C`, `(a, x) ↦ nodeSecObj a x`. -/
def nodeSecFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} (ULift.{1} (nodeGoodBall × d.Par)) _ trivAct)
    (nodeSecCat om k hδ d).toGroupoidStr :=
  letI := trivAct (Q := nodeGoodBall × d.Par)
  { obj := fun x => nodeSecObjC x.down.1 x.down.2
    mor := fun p => (nodeSecCat om k hδ d).toGroupoidStr.unit
      (nodeSecObjC p.2.down.1 p.2.down.2)
    src_mor := fun _ => (nodeSecCat om k hδ d).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (nodeSecCat om k hδ d).toGroupoidStr.tgt_unit _
    mor_comp := fun x y h => by
      have h' : x.2 = y.2 := h
      change (nodeSecCat om k hδ d).toGroupoidStr.unit (nodeSecObjC y.2.down.1 y.2.down.2) =
        (nodeSecCat om k hδ d).toGroupoidStr.comp ((nodeSecCat om k hδ d).toGroupoidStr.unit
          (nodeSecObjC x.2.down.1 x.2.down.2))
          ((nodeSecCat om k hδ d).toGroupoidStr.unit (nodeSecObjC y.2.down.1 y.2.down.2))
      rw [h']
      exact ((nodeSecCat om k hδ d).toGroupoidStr.unit_comp_of_eq
        ((nodeSecCat om k hδ d).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

/-- **The uniformizer of the slice** (2021 Definition 19.1.2): `O = B_{1/2} × E × ℝ^N`
(constant scale), `G = {1}`, `Ψ(a, c, θ) = ⊕_a exp_u(η_{(c,θ)})`; fully faithful and injective
on objects (Proposition 3.12 on the slice). -/
def nodeSecUnif : (nodeSecCat om k hδ d).Uniformizer where
  O := ULift.{1} (nodeGoodBall × d.Par)
  P := nodeSecPoly d
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := trivAct
  smooth_smul _ := (nodeSecPoly d).isScSmoothMap_id
  functor := nodeSecFunctor om k hδ d
  injective_obj x x' h := ULift.ext _ _ (nodeSecObjC_injective h)
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' φ hs ht => ?_
    have hx : x = x' := ULift.ext _ _ (nodeSecObjC_injective
      (hs.symm.trans ((nodeSecCat_src_eq_tgt φ).trans ht)))
    subst hx
    refine ⟨(PUnit.unit, x), rfl, rfl, ?_⟩
    change (nodeSecCat om k hδ d).toGroupoidStr.unit (nodeSecObjC x.down.1 x.down.2) = φ
    rw [nodeSecCat_mor_eq_unit φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem nodeSecUnif_obj (x : (nodeSecUnif om k hδ d).O) :
    (nodeSecUnif om k hδ d).obj x = nodeSecObjC x.down.1 x.down.2 := rfl

/-- **The uniformizer construction** `F(α) = {Ψ}` (2021 Definition 19.1.3). -/
def nodeSecU : (nodeSecCat om k hδ d).UniformizerConstruction where
  F _ := {nodeSecUnif om k hδ d}
  isAt α Ψ h := by
    rw [mem_singleton_iff.1 h]
    obtain ⟨x, rfl⟩ := exists_nodeSecObjC α
    exact ⟨ULift.up x, rfl⟩

variable {om k hδ d}

theorem nodeSecU_unif_eq (Ψ : (nodeSecU om k hδ d).Unif) : Ψ.1 = nodeSecUnif om k hδ d :=
  let ⟨_, _, h⟩ := Ψ
  mem_singleton_iff.1 h

variable (om k hδ d) in
/-- **Memoir Proposition 3.10 on the slice**: every class meets the uniformizer. -/
theorem nodeSecU_hasClassUniformizers : (nodeSecU om k hδ d).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers fun _ => ⟨_, rfl⟩

theorem nodeSecUnif_surjective (α : (nodeSecCat om k hδ d).Obj) :
    ∃ x : (nodeSecUnif om k hδ d).O, (nodeSecUnif om k hδ d).obj x = α := by
  obtain ⟨x, rfl⟩ := exists_nodeSecObjC α
  exact ⟨ULift.up x, rfl⟩

end Unif

/-! ## 3. Core-smoothness -/

section Core

variable {om : SymplecticForm E E} {k : ℕ} {δ : ℝ} {hδ : δ < 2 * Real.pi} {d : NodeSecData E}

theorem nodeSecIsCorePt_obj (a : nodeGoodBall) (x : d.Par) {z : S22} (hz : z ∈ nodeGoodCore) :
    NodeGoodIsCorePt (α := nodeSecObj om k hδ d a x)
      (cast (congrArg NodalSurface.S (nodeSecObj_dom a x).symm) (nodeGoodCoreIn a z)) z :=
  ⟨hz, a, nodeSecObj_dom a x, by rw [cast_cast, cast_eq]⟩

/-- **The domain isomorphism of a morphism, read on the core** (memoir pp. 27–28). -/
def nodeSecCoreMap (φ : (nodeSecCat om k hδ d).Mor) (z : S22) : S22 := by
  classical
  exact if z ∈ nodeGoodCore then Classical.epsilon fun z' =>
      ∃ x, NodeGoodIsCorePt (α := φ.1.1) x z ∧ NodeGoodIsCorePt (α := φ.1.2.1) (φ.1.2.2.φ.φ x) z'
    else z

/-- Every domain isomorphism of `nodeSecCat` is the identity on the core. -/
theorem nodeSecCoreMap_eq (φ : (nodeSecCat om k hδ d).Mor) : nodeSecCoreMap φ = id := by
  funext z
  obtain ⟨⟨α, β, f⟩, hα, hβ⟩ := φ
  obtain ⟨x, hx⟩ := hα
  obtain ⟨y, hy⟩ := hβ
  change nodeSecObj om k hδ d x.1 x.2 = α at hx
  change nodeSecObj om k hδ d y.1 y.2 = β at hy
  subst hx hy
  obtain ⟨h1, h2⟩ := nodeSec_iso f
  obtain ⟨a, p⟩ := x
  obtain ⟨a', p'⟩ := y
  dsimp only at h1 h2 f
  subst h1 h2
  have hf := nodeSec_aut_eq_refl f
  subst hf
  unfold nodeSecCoreMap
  split_ifs with hz
  · have hex : ∃ z', ∃ x, NodeGoodIsCorePt (α := nodeSecObj om k hδ d a p) x z ∧
        NodeGoodIsCorePt (α := nodeSecObj om k hδ d a p) x z' :=
      ⟨z, _, nodeSecIsCorePt_obj a p hz, nodeSecIsCorePt_obj a p hz⟩
    obtain ⟨x, h, h'⟩ := Classical.epsilon_spec hex
    exact (nodeGoodIsCorePt_unique h h').symm
  · rfl

variable (om k hδ d) in
/-- **Core-smoothness** (memoir pp. 27–28): the domain isomorphisms of a germ, read on the core,
form an sc-smooth family on `V × (S \ (D_x ∪ D_y))`. -/
def nodeSecCS : CSPred (nodeSecU om k hδ d) := fun Ψ _ Φ V =>
  letI := MPolyfold.paracompactSpace_prod Ψ.1.P nodeGoodS22Poly
  (Ψ.1.P.prod nodeGoodS22Poly).IsScSmoothOn nodeGoodS22Poly
    (fun x => nodeSecCoreMap (Φ x.1).mor x.2) (V ×ˢ nodeGoodCore)

/-- Core-smoothness holds exactly on the open sets. -/
theorem nodeSecCS_iff {Ψ Ψ' : (nodeSecU om k hδ d).Unif} {Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1}
    {V : Set Ψ.1.O} : nodeSecCS om k hδ d Ψ Ψ' Φ V ↔ IsOpen V := by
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
    have he : (fun x : Ψ.1.O × S22 => nodeSecCoreMap (Φ x.1).mor x.2) = Prod.snd :=
      funext fun x => congrFun (nodeSecCoreMap_eq _) x.2
    change (Ψ.1.P.prod nodeGoodS22Poly).IsScSmoothOn nodeGoodS22Poly
      (fun x => nodeSecCoreMap (Φ x.1).mor x.2) _
    rw [he]
    exact (MPolyfold.isScSmoothMap_snd Ψ.1.P nodeGoodS22Poly).mono
      (hV.prod nodeGood_isOpen_core) (subset_univ _)

theorem nodeSecU_csClosed : CSClosed (nodeSecU om k hδ d) (nodeSecCS om k hδ d) where
  hat _ _ := nodeSecCS_iff.2 isOpen_univ
  transl _ _ _ _ _ h := nodeSecCS_iff.2 (nodeSecCS_iff.1 h)
  inv _ _ _ _ _ _ _ _ hd := nodeSecCS_iff.2 hd.isOpen_target
  comp _ _ _ _ _ _ _ _ _ _ h1 h1' _ _ hc := nodeSecCS_iff.2 (hc.isOpen_inter_preimage h1 h1')

/-- **Memoir Theorem 3.13 on the slice** (p. 70): every `h ∈ M(Ψ, Ψ')` extends to a
core-smooth transition germ, unique near `s(h)`. -/
theorem nodeSecU_theorem_3_13 : Theorem_3_13 (nodeSecU om k hδ d) (nodeSecCS om k hδ d) := by
  intro Ψ Ψ' h
  have e : Ψ' = Ψ := Subtype.ext ((nodeSecU_unif_eq Ψ').trans (nodeSecU_unif_eq Ψ).symm)
  subst e
  refine ⟨⟨univ, fun q => Ψ'.1.hat (1, q), ?_⟩, fun V₁ Φ₁ V₂ Φ₂ g₁ g₂ => ?_⟩
  · have hh : Ψ'.1.hat (1, h.src) = h := nodeSec_trans_eq_of_src rfl
    have := hatGerm nodeSecU_csClosed Ψ' 1 h.src
    rw [hh] at this
    exact this
  · exact ⟨V₁ ∩ V₂, g₁.1.inter g₂.1, ⟨g₁.2.1, g₂.2.1⟩, subset_rfl, fun q hq =>
      nodeSec_trans_eq_of_src ((g₁.2.2.2.1 q hq.1).trans (g₂.2.2.2.1 q hq.2).symm)⟩

theorem nodeSecU_pointFinite : PointFinite (nodeSecU om k hδ d) := fun Ψ _ =>
  (Set.finite_singleton Ψ).subset fun Ψ' _ => mem_singleton_iff.2
    (Subtype.ext ((nodeSecU_unif_eq Ψ').trans (nodeSecU_unif_eq Ψ).symm))

end Core

/-! ## 4. Theorems 3.22, 1.6 and the polyfold structure -/

section Structure

variable {om : SymplecticForm E E} {k : ℕ} {δ : ℝ} {hδ : δ < 2 * Real.pi} {d : NodeSecData E}
variable (T : (nodeSecU om k hδ d).TransitionData)

abbrev nodeSecTop : TopologicalSpace (nodeSecCat om k hδ d).OrbitSpace :=
  (basicOf (nodeSecU om k hδ d) T).natTop (nodeSecU_hasClassUniformizers om k hδ d)

theorem continuous_nodeSecπ :
    Continuous[_, nodeSecTop T] fun x : (nodeSecUnif om k hδ d).O =>
      (nodeSecCat om k hδ d).π ((nodeSecUnif om k hδ d).obj x) :=
  (basicOf (nodeSecU om k hδ d) T).continuous_π_obj (nodeSecU_hasClassUniformizers om k hδ d)
    (α := nodeSecObjC nodeGoodBall0 0) (mem_singleton _)

theorem surjective_nodeSecπ :
    Surjective fun x : (nodeSecUnif om k hδ d).O =>
      (nodeSecCat om k hδ d).π ((nodeSecUnif om k hδ d).obj x) := by
  intro z
  obtain ⟨a, rfl⟩ := (nodeSecCat om k hδ d).toGroupoidStr.surjective_π z
  obtain ⟨x, hx⟩ := nodeSecUnif_surjective a
  exact ⟨x, congrArg (nodeSecCat om k hδ d).π hx⟩

theorem injective_nodeSecπ :
    Injective fun x : (nodeSecUnif om k hδ d).O =>
      (nodeSecCat om k hδ d).π ((nodeSecUnif om k hδ d).obj x) := by
  intro o o' h
  obtain ⟨φ, hs, ht⟩ := (GroupoidStr.π_eq_π_iff _).1 h
  have h1 := nodeSecCat_src_eq_tgt φ
  rw [hs, ht] at h1
  exact ULift.ext _ _ (nodeSecObjC_injective h1)

/-- **With the natural topology, `Z ≃ₜ B_{1/2} × E × ℝ^N`** (Theorem 19.2.2 (2)). -/
def nodeSecOrbitHomeomorph :
    @Homeomorph (nodeGoodBall × d.Par) (nodeSecCat om k hδ d).OrbitSpace _ (nodeSecTop T) :=
  let _ := nodeSecTop T
  Homeomorph.ulift.symm.trans
    ((Equiv.ofBijective _ ⟨injective_nodeSecπ, surjective_nodeSecπ⟩).toHomeomorphOfContinuousOpen
      (continuous_nodeSecπ T) fun _ hV =>
        (basicOf (nodeSecU om k hδ d) T).theorem_19_2_2_two
          (nodeSecU_hasClassUniformizers om k hδ d)
          (α := nodeSecObjC nodeGoodBall0 0) (mem_singleton _) hV)

theorem nodeSecOrbitHomeomorph_apply (x : nodeGoodBall × d.Par) :
    nodeSecOrbitHomeomorph T x = (nodeSecCat om k hδ d).π (nodeSecObjC x.1 x.2) := rfl

theorem nodeSecU_metrizable : @TopologicalSpace.MetrizableSpace _ (nodeSecTop T) :=
  (basicOf (nodeSecU om k hδ d) T).metrizableSpace_natTop_of_surjective
    (nodeSecU_hasClassUniformizers om k hδ d)
    (α := nodeSecObjC nodeGoodBall0 0)
    (Ψ := nodeSecUnif om k hδ d) (mem_singleton _) surjective_nodeSecπ

/-- **Memoir Theorem 3.22 on the slice** (properness (v1) of Definition 19.4.1), for every
transition data. -/
theorem nodeSecU_theorem_3_22 : Theorem_3_22 (nodeSecU om k hδ d) T :=
  ((basicOf (nodeSecU om k hδ d) T).proposition_19_4_2_one_iff_two
      (nodeSecU_hasClassUniformizers om k hδ d)).2
    (((basicOf (nodeSecU om k hδ d) T).proposition_19_4_7
      (nodeSecU_hasClassUniformizers om k hδ d)).1 (nodeSecU_metrizable T)).1

/-- **Memoir Theorem 1.6, second countability, on the slice**, for every transition data. -/
theorem nodeSecU_theorem_1_6_sc :
    Theorem_1_6_sc (nodeSecU om k hδ d) T (nodeSecU_hasClassUniformizers om k hδ d) := by
  let _ := nodeSecTop T
  have := nodeSecU_metrizable T
  have : TopologicalSpace.SeparableSpace (nodeSecUnif om k hδ d).O :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (ULift.{1} (nodeGoodBall × d.Par)))
  have : TopologicalSpace.SeparableSpace (nodeSecCat om k hδ d).OrbitSpace :=
    surjective_nodeSecπ.denseRange.separableSpace (continuous_nodeSecπ T)
  let _ := TopologicalSpace.pseudoMetrizableSpaceUniformity (nodeSecCat om k hδ d).OrbitSpace
  have := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated
    (nodeSecCat om k hδ d).OrbitSpace
  exact UniformSpace.secondCountable_of_separable _

theorem nodeSecU_tangentFaithful : ∀ (α : (nodeSecCat om k hδ d).Obj),
    ∀ Ψ ∈ (nodeSecU om k hδ d).F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y := by
  intro α Ψ hΨ y g _ _
  obtain rfl := mem_singleton_iff.1 hΨ
  exact Subsingleton.elim (α := PUnit.{2}) _ _

theorem nodeSecU_locallyFaithful : ∀ (α : (nodeSecCat om k hδ d).Obj),
    ∀ Ψ ∈ (nodeSecU om k hδ d).F α, IsLocallyFaithful Ψ := by
  intro α Ψ hΨ g _ _
  obtain rfl := mem_singleton_iff.1 hΨ
  exact Subsingleton.elim (α := PUnit.{2}) _ _

variable (om k hδ d) in
/-- The transition data of Theorem 3.13 on the slice. -/
abbrev nodeSecT : (nodeSecU om k hδ d).TransitionData :=
  gwTransitionData nodeSecU_theorem_3_13 nodeSecU_csClosed nodeSecU_pointFinite

variable (om k hδ d) in
/-- **The polyfold structure of `Z` on the glued maps of the slice of non-constant sections**,
with no named proposition (memoir Theorem 1.6 through `memoir_polyfold_structure`):
Proposition 3.10, Theorem 3.13 for `nodeSecCS`, `CSClosed`, `PointFinite`, Theorems 3.22 and
1.6 (second countability) and the faithfulness of the actions hold; `Z` is metrizable, with
(ZHOU), effective, with its polyfold class. -/
theorem memoir_polyfold_structure_nodeSec :
    ∃ (hm : @TopologicalSpace.MetrizableSpace (nodeSecCat om k hδ d).OrbitSpace
        ((basicOf (nodeSecU om k hδ d) (nodeSecT om k hδ d)).natTop
          (nodeSecU_hasClassUniformizers om k hδ d))),
      (basicOf (nodeSecU om k hδ d) (nodeSecT om k hδ d)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
        Nonempty (PolyfoldClass ((basicOf (nodeSecU om k hδ d)
          (nodeSecT om k hδ d)).toGCTOfMetrizable
            (nodeSecU_hasClassUniformizers om k hδ d) hm).toGroupoidStr.OrbitSpace) :=
  memoir_polyfold_structure (nodeSecU_hasClassUniformizers om k hδ d) nodeSecU_theorem_3_13
    nodeSecU_csClosed nodeSecU_pointFinite (nodeSecU_theorem_3_22 _)
    (nodeSecU_theorem_1_6_sc _) nodeSecU_tangentFaithful nodeSecU_locallyFaithful

end Structure

/-! ## 5. Theorem 1.10 -/

section Bundle

open Polyfold.GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable (om : SymplecticForm E E) (k : ℕ) {δ : ℝ} (hδ : δ < 2 * Real.pi) (d : NodeSecData E)

/-- The GCT `Z` of the slice (Theorem 19.5.3 (1)). -/
abbrev nodeSecGCT : GCT.{1} :=
  gwGCT (nodeSecU_hasClassUniformizers om k hδ d) nodeSecU_theorem_3_13 nodeSecU_csClosed
    nodeSecU_pointFinite (nodeSecU_theorem_3_22 _) (nodeSecU_theorem_1_6_sc _)

/-- The polyfold construction of `Z` on the slice (Theorem 19.5.3 (2)). -/
abbrev nodeSecPC : (nodeSecGCT om k hδ d).PolyfoldConstruction :=
  gwPolyfoldConstruction (nodeSecU_hasClassUniformizers om k hδ d) nodeSecU_theorem_3_13
    nodeSecU_csClosed nodeSecU_pointFinite (nodeSecU_theorem_3_22 _)
    (nodeSecU_theorem_1_6_sc _)

variable {om k hδ d}

/-- **Memoir Theorem 1.10 on the glued maps of the slice** (p. 7): for every vector bundle GCT
`V` over `Z` with strong bundle uniformizers satisfying Proposition 3.39 and
`HasBundleUniformizers`, there is the strong polyfold bundle `W → Z` of the book, the same for
every covering family. -/
theorem memoir_theorem_1_10_nodeSec {V : (nodeSecGCT om k hδ d).VectorBundle}
    (Fb : V.StrongBundleUniformizerConstruction (nodeSecPC om k hδ d))
    (h339 : Proposition_3_39 Fb) (hF : HasBundleUniformizers Fb) :
    ∃ (hZ : (nodeSecPC om k hδ d).IsZhou) (W : StrongPolyfoldBundle V.proj.orbitMap),
      W.polyfold = (nodeSecPC om k hδ d).polyfoldClass hZ ∧
      ∀ c : (ofProposition_3_39 Fb h339).BundleCoveringFamily,
        W = bundleOf hZ (isEffective_toPolyfoldConstruction _ nodeSecU_locallyFaithful) _ c :=
  memoir_theorem_1_10 nodeSecU_tangentFaithful nodeSecU_locallyFaithful Fb h339 hF.onClasses

end Bundle

end GWMemoir
