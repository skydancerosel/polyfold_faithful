import GWMemoir.NodeQFamily

/-!
# The uniformizer of the slice at the nodal constant map into a general target `Q`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (Definitions 3.6, 3.9,
3.11, Propositions 3.10, 3.12, Theorem 3.13, pp. 65–70), Theorems 3.22, 1.6 and 1.10, read
against the 2021 book, Definitions 19.1.2–19.1.3, the Properties (19.3), Definition 19.4.1 and
Theorems 19.2.2, 19.5.3; at the constant map `u ≡ q` from two spheres joined at a node into a
finite-dimensional manifold `Q`, read in the chart at `q` (`GWMemoir.NodeQFamily`).

The base is `B_{1/2} × P`, `P ⊂ E × ℝ^N` the open set of the parameters `(c, θ)` of the small
sections `η_{(c,θ)} = c + (∑ θ_i g_i) v` (`NodeQData.small`).  The objects are the glued maps
`⊕_a exp_u(η_{(c,θ)})` into `Q` (`nodeQObj`), stable maps of the class `(k, δ₀)`
(`memoir_glued_regular_nodeQ`).  The construction is that of `GWMemoir.NodeSecUnif` (target
`E`), with Proposition 3.12 on the slice into `Q` (`nodeQ_proposition_3_12`).

## What is formalized

* `nodeQCat`, `nodeQUnif`, `nodeQU`: the full subcategory of the glued maps of the slice, the
  uniformizer `{1} ⋉ (B_{1/2} × P) → C` and the construction `F(α) = {Ψ}`; fully faithful by
  Proposition 3.12 on the slice.
* `nodeQCS`: core-smoothness (memoir pp. 27–28); `nodeQCS_iff`: it holds exactly on the open sets.
* Proved, with no named proposition: Proposition 3.10, Theorem 3.13 for `nodeQCS`, `CSClosed`,
  `PointFinite`, Theorems 3.22 and 1.6 (second countability), faithfulness of the actions;
  **`memoir_polyfold_structure_nodeQ`** and **`memoir_theorem_1_10_nodeQ`**.

## Readings

* The slice is finite-dimensional: `F(α) = {Ψ}` is one family and the transitions are units.
* The sections of the slice are smooth and small (their values lie in the chart at `q`); the
  memoir's `O` (3.1) has all sections of class `H^{3,δ₀}` in `K`.
* The glued maps run along the curve `r ↦ φ_q⁻¹(φ_q(q) + c + r v)`, so their area vanishes and
  `area_nonneg` holds.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The objects and the category -/

section Cat

variable (om : SymplecticForm E Q) (k : ℕ) {δ : ℝ} (hδ : δ < 2 * Real.pi) (d : NodeQData E Q)

/-- The objects: the glued maps of the slice on `S_a`, `a ∈ B_{1/2}`. -/
def nodeQOb : Set (StableMap om 4 k δ) :=
  range fun x : nodeGoodBall × d.Par => nodeQObj om k hδ d x.1 x.2

variable {om k hδ d}

instance nodeQ_subsingleton_iso {a a' : nodeGoodBall} {x x' : d.Par} :
    Subsingleton ((nodeQObj om k hδ d a x).Iso (nodeQObj om k hδ d a' x')) := by
  refine ⟨fun f g => ?_⟩
  obtain ⟨rfl, rfl⟩ := nodeQ_iso f
  exact (nodeQ_aut_eq_refl f).trans (nodeQ_aut_eq_refl g).symm

lemma nodeQOb_finite :
    ∀ α ∈ nodeQOb om k hδ d, ∀ β ∈ nodeQOb om k hδ d, Finite (StableMap.Iso α β) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact Finite.of_subsingleton

variable (om k hδ d) in
/-- **The full subcategory of the glued maps of the slice.** -/
abbrev nodeQCat : GroupoidalCategory.{1} := gwSub (nodeQOb om k hδ d) nodeQOb_finite

/-- The object `nodeQObj a x` of the category. -/
def nodeQObjC (a : nodeGoodBall) (x : d.Par) : (nodeQCat om k hδ d).Obj :=
  ⟨nodeQObj om k hδ d a x, (a, x), rfl⟩

theorem nodeQObjC_injective {x y : nodeGoodBall × d.Par}
    (h : nodeQObjC (om := om) (k := k) (hδ := hδ) x.1 x.2 = nodeQObjC y.1 y.2) : x = y := by
  obtain ⟨h1, h2⟩ := nodeQObj_injective (congrArg Subtype.val h)
  exact Prod.ext h1 h2

theorem exists_nodeQObjC (α : (nodeQCat om k hδ d).Obj) :
    ∃ x : nodeGoodBall × d.Par, nodeQObjC x.1 x.2 = α := by
  obtain ⟨_, x, rfl⟩ := α
  exact ⟨x, rfl⟩

/-- **Every morphism of `nodeQCat` is a unit** (Proposition 3.12 with `G = {1}`). -/
theorem nodeQCat_mor_eq_unit (φ : (nodeQCat om k hδ d).Mor) :
    φ = (nodeQCat om k hδ d).toGroupoidStr.unit
      ((nodeQCat om k hδ d).toGroupoidStr.src φ) := by
  obtain ⟨⟨α, β, f⟩, hα, hβ⟩ := φ
  obtain ⟨x, hx⟩ := hα
  obtain ⟨y, hy⟩ := hβ
  change nodeQObj om k hδ d x.1 x.2 = α at hx
  change nodeQObj om k hδ d y.1 y.2 = β at hy
  subst hx hy
  obtain ⟨h1, h2⟩ := nodeQ_iso f
  obtain ⟨a, p⟩ := x
  obtain ⟨a', p'⟩ := y
  dsimp only at h1 h2 f
  subst h1 h2
  have hf := nodeQ_aut_eq_refl f
  subst hf
  rfl

theorem nodeQCat_src_eq_tgt (φ : (nodeQCat om k hδ d).Mor) :
    (nodeQCat om k hδ d).toGroupoidStr.src φ = (nodeQCat om k hδ d).toGroupoidStr.tgt φ := by
  conv_rhs => rw [nodeQCat_mor_eq_unit φ]
  exact ((nodeQCat om k hδ d).toGroupoidStr.tgt_unit _).symm

/-- Transitions are determined by their source. -/
theorem nodeQ_trans_eq_of_src {Ψ Ψ' : (nodeQCat om k hδ d).Uniformizer} {a b : Ψ.Trans Ψ'}
    (h : a.src = b.src) : a = b := by
  have hm : ∀ c : Ψ.Trans Ψ',
      c.mor = (nodeQCat om k hδ d).toGroupoidStr.unit (Ψ.obj c.src) :=
    fun c => (nodeQCat_mor_eq_unit c.mor).trans (congrArg _ c.src_mor)
  have ht : ∀ c : Ψ.Trans Ψ', Ψ'.obj c.tgt = Ψ.obj c.src := fun c =>
    c.tgt_mor.symm.trans ((nodeQCat_src_eq_tgt c.mor).symm.trans c.src_mor)
  refine GroupoidStr.TransitionSet.ext h ?_ ?_
  · rw [hm a, hm b, h]
  · exact Ψ'.injective_obj ((ht a).trans (h ▸ (ht b).symm))

end Cat

/-! ## 2. The uniformizer -/

section Unif

variable (E) in
/-- The model of the base: `ℂ × (E × ℝ^N)`, `P ⊂ E × ℝ^N` open. -/
abbrev nodeQModel (N : ℕ) := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E × EuclideanSpace ℝ (Fin N))

/-- `B_{1/2} × P` as an M-polyfold of the constant scale, on `ULift`. -/
abbrev nodeQPoly (d : NodeQData E Q) : MPolyfold (ULift.{1} (nodeGoodBall × d.Par)) :=
  manifoldMPolyfold (nodeQModel E d.N) (nodeGoodBall × d.Par) Homeomorph.ulift

variable (om : SymplecticForm E Q) (k : ℕ) {δ : ℝ} (hδ : δ < 2 * Real.pi) (d : NodeQData E Q)

/-- The functor `{1} ⋉ (B_{1/2} × P) → C`, `(a, x) ↦ nodeQObj a x`. -/
def nodeQFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} (ULift.{1} (nodeGoodBall × d.Par)) _ trivAct)
    (nodeQCat om k hδ d).toGroupoidStr :=
  letI := trivAct (Q := nodeGoodBall × d.Par)
  { obj := fun x => nodeQObjC x.down.1 x.down.2
    mor := fun p => (nodeQCat om k hδ d).toGroupoidStr.unit
      (nodeQObjC p.2.down.1 p.2.down.2)
    src_mor := fun _ => (nodeQCat om k hδ d).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (nodeQCat om k hδ d).toGroupoidStr.tgt_unit _
    mor_comp := fun x y h => by
      have h' : x.2 = y.2 := h
      change (nodeQCat om k hδ d).toGroupoidStr.unit (nodeQObjC y.2.down.1 y.2.down.2) =
        (nodeQCat om k hδ d).toGroupoidStr.comp ((nodeQCat om k hδ d).toGroupoidStr.unit
          (nodeQObjC x.2.down.1 x.2.down.2))
          ((nodeQCat om k hδ d).toGroupoidStr.unit (nodeQObjC y.2.down.1 y.2.down.2))
      rw [h']
      exact ((nodeQCat om k hδ d).toGroupoidStr.unit_comp_of_eq
        ((nodeQCat om k hδ d).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

/-- **The uniformizer of the slice** (2021 Definition 19.1.2): `O = B_{1/2} × P`
(constant scale), `G = {1}`, `Ψ(a, c, θ) = ⊕_a exp_u(η_{(c,θ)})`; fully faithful and injective
on objects (Proposition 3.12 on the slice). -/
def nodeQUnif : (nodeQCat om k hδ d).Uniformizer where
  O := ULift.{1} (nodeGoodBall × d.Par)
  P := nodeQPoly d
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := trivAct
  smooth_smul _ := (nodeQPoly d).isScSmoothMap_id
  functor := nodeQFunctor om k hδ d
  injective_obj x x' h := ULift.ext _ _ (nodeQObjC_injective h)
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' φ hs ht => ?_
    have hx : x = x' := ULift.ext _ _ (nodeQObjC_injective
      (hs.symm.trans ((nodeQCat_src_eq_tgt φ).trans ht)))
    subst hx
    refine ⟨(PUnit.unit, x), rfl, rfl, ?_⟩
    change (nodeQCat om k hδ d).toGroupoidStr.unit (nodeQObjC x.down.1 x.down.2) = φ
    rw [nodeQCat_mor_eq_unit φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem nodeQUnif_obj (x : (nodeQUnif om k hδ d).O) :
    (nodeQUnif om k hδ d).obj x = nodeQObjC x.down.1 x.down.2 := rfl

/-- **The uniformizer construction** `F(α) = {Ψ}` (2021 Definition 19.1.3). -/
def nodeQU : (nodeQCat om k hδ d).UniformizerConstruction where
  F _ := {nodeQUnif om k hδ d}
  isAt α Ψ h := by
    rw [mem_singleton_iff.1 h]
    obtain ⟨x, rfl⟩ := exists_nodeQObjC α
    exact ⟨ULift.up x, rfl⟩

variable {om k hδ d}

theorem nodeQU_unif_eq (Ψ : (nodeQU om k hδ d).Unif) : Ψ.1 = nodeQUnif om k hδ d :=
  let ⟨_, _, h⟩ := Ψ
  mem_singleton_iff.1 h

variable (om k hδ d) in
/-- **Memoir Proposition 3.10 on the slice**: every class meets the uniformizer. -/
theorem nodeQU_hasClassUniformizers : (nodeQU om k hδ d).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers fun _ => ⟨_, rfl⟩

theorem nodeQUnif_surjective (α : (nodeQCat om k hδ d).Obj) :
    ∃ x : (nodeQUnif om k hδ d).O, (nodeQUnif om k hδ d).obj x = α := by
  obtain ⟨x, rfl⟩ := exists_nodeQObjC α
  exact ⟨ULift.up x, rfl⟩

end Unif

/-! ## 3. Core-smoothness -/

section Core

variable {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ} {hδ : δ < 2 * Real.pi} {d : NodeQData E Q}

theorem nodeQIsCorePt_obj (a : nodeGoodBall) (x : d.Par) {z : S22} (hz : z ∈ nodeGoodCore) :
    NodeGoodIsCorePt (α := nodeQObj om k hδ d a x)
      (cast (congrArg NodalSurface.S (nodeQObj_dom a x).symm) (nodeGoodCoreIn a z)) z :=
  ⟨hz, a, nodeQObj_dom a x, by rw [cast_cast, cast_eq]⟩

/-- **The domain isomorphism of a morphism, read on the core** (memoir pp. 27–28). -/
def nodeQCoreMap (φ : (nodeQCat om k hδ d).Mor) (z : S22) : S22 := by
  classical
  exact if z ∈ nodeGoodCore then Classical.epsilon fun z' =>
      ∃ x, NodeGoodIsCorePt (α := φ.1.1) x z ∧ NodeGoodIsCorePt (α := φ.1.2.1) (φ.1.2.2.φ.φ x) z'
    else z

/-- Every domain isomorphism of `nodeQCat` is the identity on the core. -/
theorem nodeQCoreMap_eq (φ : (nodeQCat om k hδ d).Mor) : nodeQCoreMap φ = id := by
  funext z
  obtain ⟨⟨α, β, f⟩, hα, hβ⟩ := φ
  obtain ⟨x, hx⟩ := hα
  obtain ⟨y, hy⟩ := hβ
  change nodeQObj om k hδ d x.1 x.2 = α at hx
  change nodeQObj om k hδ d y.1 y.2 = β at hy
  subst hx hy
  obtain ⟨h1, h2⟩ := nodeQ_iso f
  obtain ⟨a, p⟩ := x
  obtain ⟨a', p'⟩ := y
  dsimp only at h1 h2 f
  subst h1 h2
  have hf := nodeQ_aut_eq_refl f
  subst hf
  unfold nodeQCoreMap
  split_ifs with hz
  · have hex : ∃ z', ∃ x, NodeGoodIsCorePt (α := nodeQObj om k hδ d a p) x z ∧
        NodeGoodIsCorePt (α := nodeQObj om k hδ d a p) x z' :=
      ⟨z, _, nodeQIsCorePt_obj a p hz, nodeQIsCorePt_obj a p hz⟩
    obtain ⟨x, h, h'⟩ := Classical.epsilon_spec hex
    exact (nodeGoodIsCorePt_unique h h').symm
  · rfl

variable (om k hδ d) in
/-- **Core-smoothness** (memoir pp. 27–28): the domain isomorphisms of a germ, read on the core,
form an sc-smooth family on `V × (S \ (D_x ∪ D_y))`. -/
def nodeQCS : CSPred (nodeQU om k hδ d) := fun Ψ _ Φ V =>
  letI := MPolyfold.paracompactSpace_prod Ψ.1.P nodeGoodS22Poly
  (Ψ.1.P.prod nodeGoodS22Poly).IsScSmoothOn nodeGoodS22Poly
    (fun x => nodeQCoreMap (Φ x.1).mor x.2) (V ×ˢ nodeGoodCore)

/-- Core-smoothness holds exactly on the open sets. -/
theorem nodeQCS_iff {Ψ Ψ' : (nodeQU om k hδ d).Unif} {Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1}
    {V : Set Ψ.1.O} : nodeQCS om k hδ d Ψ Ψ' Φ V ↔ IsOpen V := by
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
    have he : (fun x : Ψ.1.O × S22 => nodeQCoreMap (Φ x.1).mor x.2) = Prod.snd :=
      funext fun x => congrFun (nodeQCoreMap_eq _) x.2
    change (Ψ.1.P.prod nodeGoodS22Poly).IsScSmoothOn nodeGoodS22Poly
      (fun x => nodeQCoreMap (Φ x.1).mor x.2) _
    rw [he]
    exact (MPolyfold.isScSmoothMap_snd Ψ.1.P nodeGoodS22Poly).mono
      (hV.prod nodeGood_isOpen_core) (subset_univ _)

theorem nodeQU_csClosed : CSClosed (nodeQU om k hδ d) (nodeQCS om k hδ d) where
  hat _ _ := nodeQCS_iff.2 isOpen_univ
  transl _ _ _ _ _ h := nodeQCS_iff.2 (nodeQCS_iff.1 h)
  inv _ _ _ _ _ _ _ _ hd := nodeQCS_iff.2 hd.isOpen_target
  comp _ _ _ _ _ _ _ _ _ _ h1 h1' _ _ hc := nodeQCS_iff.2 (hc.isOpen_inter_preimage h1 h1')

/-- **Memoir Theorem 3.13 on the slice** (p. 70): every `h ∈ M(Ψ, Ψ')` extends to a
core-smooth transition germ, unique near `s(h)`. -/
theorem nodeQU_theorem_3_13 : Theorem_3_13 (nodeQU om k hδ d) (nodeQCS om k hδ d) := by
  intro Ψ Ψ' h
  have e : Ψ' = Ψ := Subtype.ext ((nodeQU_unif_eq Ψ').trans (nodeQU_unif_eq Ψ).symm)
  subst e
  refine ⟨⟨univ, fun q => Ψ'.1.hat (1, q), ?_⟩, fun V₁ Φ₁ V₂ Φ₂ g₁ g₂ => ?_⟩
  · have hh : Ψ'.1.hat (1, h.src) = h := nodeQ_trans_eq_of_src rfl
    have := hatGerm nodeQU_csClosed Ψ' 1 h.src
    rw [hh] at this
    exact this
  · exact ⟨V₁ ∩ V₂, g₁.1.inter g₂.1, ⟨g₁.2.1, g₂.2.1⟩, subset_rfl, fun q hq =>
      nodeQ_trans_eq_of_src ((g₁.2.2.2.1 q hq.1).trans (g₂.2.2.2.1 q hq.2).symm)⟩

theorem nodeQU_pointFinite : PointFinite (nodeQU om k hδ d) := fun Ψ _ =>
  (Set.finite_singleton Ψ).subset fun Ψ' _ => mem_singleton_iff.2
    (Subtype.ext ((nodeQU_unif_eq Ψ').trans (nodeQU_unif_eq Ψ).symm))

end Core

/-! ## 4. Theorems 3.22, 1.6 and the polyfold structure -/

section Structure

variable {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ} {hδ : δ < 2 * Real.pi} {d : NodeQData E Q}
variable (T : (nodeQU om k hδ d).TransitionData)

abbrev nodeQTop : TopologicalSpace (nodeQCat om k hδ d).OrbitSpace :=
  (basicOf (nodeQU om k hδ d) T).natTop (nodeQU_hasClassUniformizers om k hδ d)

theorem continuous_nodeQπ :
    Continuous[_, nodeQTop T] fun x : (nodeQUnif om k hδ d).O =>
      (nodeQCat om k hδ d).π ((nodeQUnif om k hδ d).obj x) :=
  (basicOf (nodeQU om k hδ d) T).continuous_π_obj (nodeQU_hasClassUniformizers om k hδ d)
    (α := nodeQObjC nodeGoodBall0 d.par0) (mem_singleton _)

theorem surjective_nodeQπ :
    Surjective fun x : (nodeQUnif om k hδ d).O =>
      (nodeQCat om k hδ d).π ((nodeQUnif om k hδ d).obj x) := by
  intro z
  obtain ⟨a, rfl⟩ := (nodeQCat om k hδ d).toGroupoidStr.surjective_π z
  obtain ⟨x, hx⟩ := nodeQUnif_surjective a
  exact ⟨x, congrArg (nodeQCat om k hδ d).π hx⟩

theorem injective_nodeQπ :
    Injective fun x : (nodeQUnif om k hδ d).O =>
      (nodeQCat om k hδ d).π ((nodeQUnif om k hδ d).obj x) := by
  intro o o' h
  obtain ⟨φ, hs, ht⟩ := (GroupoidStr.π_eq_π_iff _).1 h
  have h1 := nodeQCat_src_eq_tgt φ
  rw [hs, ht] at h1
  exact ULift.ext _ _ (nodeQObjC_injective h1)

/-- **With the natural topology, `Z ≃ₜ B_{1/2} × P`** (Theorem 19.2.2 (2)). -/
def nodeQOrbitHomeomorph :
    @Homeomorph (nodeGoodBall × d.Par) (nodeQCat om k hδ d).OrbitSpace _ (nodeQTop T) :=
  let _ := nodeQTop T
  Homeomorph.ulift.symm.trans
    ((Equiv.ofBijective _ ⟨injective_nodeQπ, surjective_nodeQπ⟩).toHomeomorphOfContinuousOpen
      (continuous_nodeQπ T) fun _ hV =>
        (basicOf (nodeQU om k hδ d) T).theorem_19_2_2_two
          (nodeQU_hasClassUniformizers om k hδ d)
          (α := nodeQObjC nodeGoodBall0 d.par0) (mem_singleton _) hV)

theorem nodeQOrbitHomeomorph_apply (x : nodeGoodBall × d.Par) :
    nodeQOrbitHomeomorph T x = (nodeQCat om k hδ d).π (nodeQObjC x.1 x.2) := rfl

theorem nodeQU_metrizable : @TopologicalSpace.MetrizableSpace _ (nodeQTop T) :=
  (basicOf (nodeQU om k hδ d) T).metrizableSpace_natTop_of_surjective
    (nodeQU_hasClassUniformizers om k hδ d)
    (α := nodeQObjC nodeGoodBall0 d.par0)
    (Ψ := nodeQUnif om k hδ d) (mem_singleton _) surjective_nodeQπ

/-- **Memoir Theorem 3.22 on the slice** (properness (v1) of Definition 19.4.1), for every
transition data. -/
theorem nodeQU_theorem_3_22 : Theorem_3_22 (nodeQU om k hδ d) T :=
  ((basicOf (nodeQU om k hδ d) T).proposition_19_4_2_one_iff_two
      (nodeQU_hasClassUniformizers om k hδ d)).2
    (((basicOf (nodeQU om k hδ d) T).proposition_19_4_7
      (nodeQU_hasClassUniformizers om k hδ d)).1 (nodeQU_metrizable T)).1

/-- **Memoir Theorem 1.6, second countability, on the slice**, for every transition data. -/
theorem nodeQU_theorem_1_6_sc :
    Theorem_1_6_sc (nodeQU om k hδ d) T (nodeQU_hasClassUniformizers om k hδ d) := by
  let _ := nodeQTop T
  have := nodeQU_metrizable T
  have : TopologicalSpace.SeparableSpace (nodeQUnif om k hδ d).O :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (ULift.{1} (nodeGoodBall × d.Par)))
  have : TopologicalSpace.SeparableSpace (nodeQCat om k hδ d).OrbitSpace :=
    surjective_nodeQπ.denseRange.separableSpace (continuous_nodeQπ T)
  let _ := TopologicalSpace.pseudoMetrizableSpaceUniformity (nodeQCat om k hδ d).OrbitSpace
  have := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated
    (nodeQCat om k hδ d).OrbitSpace
  exact UniformSpace.secondCountable_of_separable _

theorem nodeQU_tangentFaithful : ∀ (α : (nodeQCat om k hδ d).Obj),
    ∀ Ψ ∈ (nodeQU om k hδ d).F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y := by
  intro α Ψ hΨ y g _ _
  obtain rfl := mem_singleton_iff.1 hΨ
  exact Subsingleton.elim (α := PUnit.{2}) _ _

theorem nodeQU_locallyFaithful : ∀ (α : (nodeQCat om k hδ d).Obj),
    ∀ Ψ ∈ (nodeQU om k hδ d).F α, IsLocallyFaithful Ψ := by
  intro α Ψ hΨ g _ _
  obtain rfl := mem_singleton_iff.1 hΨ
  exact Subsingleton.elim (α := PUnit.{2}) _ _

variable (om k hδ d) in
/-- The transition data of Theorem 3.13 on the slice. -/
abbrev nodeQT : (nodeQU om k hδ d).TransitionData :=
  gwTransitionData nodeQU_theorem_3_13 nodeQU_csClosed nodeQU_pointFinite

variable (om k hδ d) in
/-- **The polyfold structure of `Z` on the glued maps of the slice of non-constant sections**,
with no named proposition (memoir Theorem 1.6 through `memoir_polyfold_structure`):
Proposition 3.10, Theorem 3.13 for `nodeQCS`, `CSClosed`, `PointFinite`, Theorems 3.22 and
1.6 (second countability) and the faithfulness of the actions hold; `Z` is metrizable, with
(ZHOU), effective, with its polyfold class. -/
theorem memoir_polyfold_structure_nodeQ :
    ∃ (hm : @TopologicalSpace.MetrizableSpace (nodeQCat om k hδ d).OrbitSpace
        ((basicOf (nodeQU om k hδ d) (nodeQT om k hδ d)).natTop
          (nodeQU_hasClassUniformizers om k hδ d))),
      (basicOf (nodeQU om k hδ d) (nodeQT om k hδ d)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
        Nonempty (PolyfoldClass ((basicOf (nodeQU om k hδ d)
          (nodeQT om k hδ d)).toGCTOfMetrizable
            (nodeQU_hasClassUniformizers om k hδ d) hm).toGroupoidStr.OrbitSpace) :=
  memoir_polyfold_structure (nodeQU_hasClassUniformizers om k hδ d) nodeQU_theorem_3_13
    nodeQU_csClosed nodeQU_pointFinite (nodeQU_theorem_3_22 _)
    (nodeQU_theorem_1_6_sc _) nodeQU_tangentFaithful nodeQU_locallyFaithful

end Structure

/-! ## 5. Theorem 1.10 -/

section Bundle

open Polyfold.GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable (om : SymplecticForm E Q) (k : ℕ) {δ : ℝ} (hδ : δ < 2 * Real.pi) (d : NodeQData E Q)

/-- The GCT `Z` of the slice (Theorem 19.5.3 (1)). -/
abbrev nodeQGCT : GCT.{1} :=
  gwGCT (nodeQU_hasClassUniformizers om k hδ d) nodeQU_theorem_3_13 nodeQU_csClosed
    nodeQU_pointFinite (nodeQU_theorem_3_22 _) (nodeQU_theorem_1_6_sc _)

/-- The polyfold construction of `Z` on the slice (Theorem 19.5.3 (2)). -/
abbrev nodeQPC : (nodeQGCT om k hδ d).PolyfoldConstruction :=
  gwPolyfoldConstruction (nodeQU_hasClassUniformizers om k hδ d) nodeQU_theorem_3_13
    nodeQU_csClosed nodeQU_pointFinite (nodeQU_theorem_3_22 _)
    (nodeQU_theorem_1_6_sc _)

variable {om k hδ d}

/-- **Memoir Theorem 1.10 on the glued maps of the slice** (p. 7): for every vector bundle GCT
`V` over `Z` with strong bundle uniformizers satisfying Proposition 3.39 and
`HasBundleUniformizers`, there is the strong polyfold bundle `W → Z` of the book, the same for
every covering family. -/
theorem memoir_theorem_1_10_nodeQ {V : (nodeQGCT om k hδ d).VectorBundle}
    (Fb : V.StrongBundleUniformizerConstruction (nodeQPC om k hδ d))
    (h339 : Proposition_3_39 Fb) (hF : HasBundleUniformizers Fb) :
    ∃ (hZ : (nodeQPC om k hδ d).IsZhou) (W : StrongPolyfoldBundle V.proj.orbitMap),
      W.polyfold = (nodeQPC om k hδ d).polyfoldClass hZ ∧
      ∀ c : (ofProposition_3_39 Fb h339).BundleCoveringFamily,
        W = bundleOf hZ (isEffective_toPolyfoldConstruction _ nodeQU_locallyFaithful) _ c :=
  memoir_theorem_1_10 nodeQU_tangentFaithful nodeQU_locallyFaithful Fb h339 hF.onClasses

end Bundle

end GWMemoir
