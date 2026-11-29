import GWMemoir.NodeFibInj
import GWMemoir.NodeGoodFamily

/-!
# The fibre functor and the fibre representation with nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7: the fibre of
`W` over a stable map, nodes included) and §4.1 (p. 101: `F(α) = (α, ∂̄_J(α))`), on the category
`nodeGoodCat` of the constant stable maps on the glued surfaces `S_a`, `a ∈ B_{1/2}`
(`GWMemoir.NodeGoodFamily`), whose object at `a = 0` is the constant map from `twoSpheres`.

The fibre functor `fibreFunctor` of `GWMemoir.FibreInstance` takes an arbitrary choice of atlases
and does not ask the objects to be without nodes; only the atlas choice `noNodeAtlas` and the
injectivity in `fibreRepresentation` do.  Both are generalized here.

## What is formalized

* **`nodeFibRepresentation`**: the fibre representation on a full subcategory of stable maps,
  given `AllPullbackBounded` and, at every object, an atlas on which continuous forms are
  determined by their representatives (`NodeFibRepDet`, `GWMemoir.NodeFibInj`).
  **`fibreRepresentation_eq_nodeFib`**: the representation `fibreRepresentation` of the stable
  maps without nodes is the special case (every atlas has the property there).
* `nodeFibAtlas`: an atlas with `NodeFibRepDet` where one exists, any atlas otherwise;
  `nodeFib_exists_repDet`: one exists at every object of `nodeGoodCat` (at `a = 0` an atlas with
  `GlueCharts`, for `a ≠ 0` any atlas, `S_a` having no node).
* **`nodeFib_pullbackBounded`**: the change of coordinates holds on `nodeGoodCat`, every
  morphism being a unit; `nodeFibFunctor`: the functor `μ : nodeGoodCat → Ban`,
  `μ(α) = ` the fibre of `α` over `nodeFibAtlas α`.
* **`nodeFibRep`**: the fibre representation of the GW data on `nodeGoodCat`, with no named
  proposition; `nodeFibRep_dbarInDom`, `nodeFib_dbarRegularC`, `nodeFibRep_dbar`
  (`∂̄_J = 0` on the constant maps).
* `nodeFibAtlas_nn_pos`: at the nodal object the atlas has neck blocks, so the fibre there is
  read in polar coordinates at the node.
* **`memoir_theorem_1_11_fibre_node_nonvacuous`**, **`memoir_theorem_1_11_fibre_node`**: the
  fibre hypotheses of `memoir_theorem_1_11` hold on `nodeGoodCat`, a category containing the
  nodal constant map.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The fibre representation on full subcategories, nodes allowed -/

section General

variable {J : AlmostComplexStructure E Q} {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ}
  {δs : ℕ → ℝ} {h0 : 0 ≤ δs 0} {hmono : StrictMono δs}
  {Ob : Set (StableMap om m k δ)} {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}
  {At : ∀ a : Ob, SectionAtlas (E := E) a.1.dom a.1.u}
  (hPB : AllPullbackBounded J δs h0 hmono hfin At)

/-- **The fibre representation of the GW data on a full subcategory of stable maps** (memoir
p. 7), nodes allowed: given the change of coordinates `PullbackBounded` and atlases on which
continuous forms are determined by their representatives, `dom a` the forms with representatives
in the atlas `At a`, `ι_a(ξ)` the representative. -/
def nodeFibRepresentation (hdet : ∀ a : Ob, NodeFibRepDet J (At a) δs h0 hmono) (k' : ℕ)
    (δ' : ℝ) : FibreRepresentation om m k δ (subLabel Ob hfin) (fibreFunctor hPB) J k' δ' where
  dom a := formsDom J (At a) δs h0 hmono
  ι a := (ContinuousLinearEquiv.ulift (R₁ := ℝ)
    (M₁ := fibreSpace J (At a) δs h0 hmono)).symm.toLinearEquiv.toLinearMap.comp
      (formRepL J (At a) δs h0 hmono)
  pullback_mem φ ξ' h := pullbackForm_mem_dom hPB φ ⟨ξ', h⟩
  natural φ ξ' := by
    apply ULift.ext
    exact pushOp_rep' hPB φ _ ξ' (pullbackForm_symm_trans φ.1.2.2 ξ'.1).symm
  injOn a ξ hξ η hη h := by
    have h1 : formRep ξ = formRep η := congrArg ULift.down h
    have hr := isFormRep_formRep ξ
    rw [h1] at hr
    have hs := hr.sub (isFormRep_formRep η)
    rw [sub_self] at hs
    exact Subtype.ext (sub_eq_zero.1 (hdet a _ (hξ.2.sub hη.2)
      (fun x hx => Submodule.sub_mem _ (ξ.2.1 x hx) (η.2.1 x hx)) hs))

/-- **The representation without nodes is a special case**: on a full subcategory of stable
maps without nodes, `fibreRepresentation` is `nodeFibRepresentation` (every atlas determines
continuous forms there, `nodeFibRepDet_of_noNodes`). -/
theorem fibreRepresentation_eq_nodeFib (hOb : ∀ α ∈ Ob, α.dom.nodes = ∅) (k' : ℕ) (δ' : ℝ) :
    fibreRepresentation hPB hOb k' δ' = nodeFibRepresentation hPB
      (fun a => nodeFibRepDet_of_noNodes J (hOb a.1 a.2) (At a) δs h0 hmono) k' δ' :=
  rfl

end General

/-! ## 2. The atlases -/

section Atlas

variable (J : AlmostComplexStructure E Q) {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ}
  (δs : ℕ → ℝ) (h0 : 0 ≤ δs 0) (hmono : StrictMono δs)

open scoped Classical in
/-- An atlas of `α` on which continuous forms are determined by their representatives, where
one exists; any atlas otherwise. -/
def nodeFibAtlas (α : StableMap om m k δ) : SectionAtlas (E := E) α.dom α.u :=
  if h : ∃ A : SectionAtlas (E := E) α.dom α.u, NodeFibRepDet J A δs h0 hmono then h.choose
  else α.exists_sectionAtlas.some

theorem nodeFibAtlas_repDet {α : StableMap om m k δ}
    (h : ∃ A : SectionAtlas (E := E) α.dom α.u, NodeFibRepDet J A δs h0 hmono) :
    NodeFibRepDet J (nodeFibAtlas J δs h0 hmono α) δs h0 hmono := by
  classical
  unfold nodeFibAtlas
  rw [dif_pos h]
  exact h.choose_spec

/-- Every atlas of a surface with a node has a neck block. -/
theorem SectionAtlas.nn_pos_of_nodes {X : NodalSurface m} {u : X.S → Q}
    (A : SectionAtlas (E := E) X u) (hX : X.nodes.Nonempty) : 0 < A.nn := by
  obtain ⟨n, hn⟩ := hX
  induction n using Sym2.ind with
  | _ x y =>
    obtain ⟨j, -⟩ := A.nodal_node _ hn x (Sym2.mem_mk_left x y)
    exact Fin.pos j

variable {J δs h0 hmono}

lemma nodeFib_twoSpheres_repDet' (p : Q) (X : NodalSurface 4) (hX : X = twoSpheres) :
    ∃ A : SectionAtlas (E := E) X (fun _ => p), NodeFibRepDet J A δs h0 hmono := by
  subst hX
  obtain ⟨A, -, -, hA⟩ := nodeFib_twoSpheres_repDet J p δs h0 hmono
  exact ⟨A, hA⟩

variable (J δs h0 hmono) in
/-- **At every object of `nodeGoodCat` there is an atlas on which continuous forms are
determined by their representatives**: at `a = 0` (`twoSpheres`) an atlas with `GlueCharts`,
for `a ≠ 0` any atlas (`S_a` has no node). -/
theorem nodeFib_exists_repDet (a : nodeGoodBall) (p : Q) :
    ∃ A : SectionAtlas (E := E) (nodeGoodObj om k δ a p).dom (nodeGoodObj om k δ a p).u,
      NodeFibRepDet J A δs h0 hmono := by
  rcases nodeGoodDom_cases a with h | ⟨ha, h⟩
  · exact nodeFib_twoSpheres_repDet' p (nodeGoodDom a) h
  · refine ⟨(nodeGoodObj om k δ a p).exists_sectionAtlas.some,
      nodeFibRepDet_of_noNodes J ?_ _ δs h0 hmono⟩
    change (nodeGoodDom a).nodes = ∅
    rw [h]
    rfl

end Atlas

/-! ## 3. The fibre functor and the fibre representation on `nodeGoodCat` -/

section Node

variable (J : AlmostComplexStructure E Q) {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ}
  (δs : ℕ → ℝ) (h0 : 0 ≤ δs 0) (hmono : StrictMono δs)

/-- The atlases of the objects of `nodeGoodCat`. -/
abbrev nodeFibAt : ∀ a : nodeGoodOb om k δ, SectionAtlas (E := E) a.1.dom a.1.u :=
  fun a => nodeFibAtlas J δs h0 hmono a.1

theorem nodeFibAt_repDet : ∀ a : nodeGoodOb om k δ,
    NodeFibRepDet J (nodeFibAt J δs h0 hmono a) δs h0 hmono := by
  rintro ⟨_, x, rfl⟩
  exact nodeFibAtlas_repDet J δs h0 hmono (nodeFib_exists_repDet J δs h0 hmono x.1 x.2)

/-- **The change of coordinates holds on `nodeGoodCat`** (no named proposition): every
isomorphism between the constant maps on the `S_a` is an identity (`nodeGood_iso`,
`nodeGood_aut_eq_refl`). -/
theorem nodeFib_pullbackBounded :
    AllPullbackBounded J δs h0 hmono (nodeGoodOb_finite (om := om) (k := k) (δ := δ))
      (nodeFibAt J δs h0 hmono) := by
  rintro ⟨⟨α, β, f⟩, hφ⟩
  have hφ' : α ∈ nodeGoodOb om k δ ∧ β ∈ nodeGoodOb om k δ := hφ
  obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := hφ'
  obtain ⟨h1, h2⟩ := nodeGood_iso f
  obtain ⟨a, p⟩ := x
  obtain ⟨a', p'⟩ := y
  dsimp only at h1 h2 f
  subst h1 h2
  have hf := nodeGood_aut_eq_refl f
  subst hf
  exact pullbackBounded_of_id J δs h0 hmono _ _ (fun _ => rfl)

/-- **The fibre functor `μ : nodeGoodCat → Ban`** (2021 p. 824): `μ(α)` the fibre of `W` over
`α`, over the atlas `nodeFibAtlas α`, `μ(φ) = (φ^*)⁻¹`. -/
abbrev nodeFibFunctor : GroupoidalCategory.BanachFunctor (nodeGoodCat om k δ) :=
  fibreFunctor (nodeFib_pullbackBounded J δs h0 hmono)

/-- **The fibre representation of the GW data on `nodeGoodCat`**, nodes included, with no
named proposition. -/
def nodeFibRep (k' : ℕ) (δ' : ℝ) :
    FibreRepresentation om 4 k δ (subLabel (nodeGoodOb om k δ) nodeGoodOb_finite)
      (nodeFibFunctor J δs h0 hmono) J k' δ' :=
  nodeFibRepresentation (nodeFib_pullbackBounded J δs h0 hmono) (nodeFibAt_repDet J δs h0 hmono)
    k' δ'

/-- On the constant maps on the `S_a`, `∂̄_J` lies in the domain of the representation. -/
theorem nodeFibRep_dbarInDom (k' : ℕ) (δ' : ℝ) :
    DbarInDom (nodeFibRep J δs h0 hmono (om := om) (k := k) (δ := δ) k' δ') := by
  rintro ⟨_, ⟨x, rfl⟩⟩
  change (nodeGoodObj om k δ x.1 x.2).dom.dbar J (fun _ => x.2) ∈ formsDom J _ δs h0 hmono
  rw [dbar_const_eq_zero]
  exact Submodule.zero_mem _

/-- On the constant maps on the `S_a`, `∂̄_J` is a continuous fibre element. -/
theorem nodeFib_dbarRegularC (k' : ℕ) (δ' : ℝ) :
    DbarRegularC (subLabel (nodeGoodOb om k δ) nodeGoodOb_finite) J k' δ' := by
  rintro ⟨_, ⟨x, rfl⟩⟩
  change IsFibreElement J _ k' δ' ((nodeGoodObj om k δ x.1 x.2).dom.dbar J (fun _ => x.2)) ∧
    IsContForm _ ((nodeGoodObj om k δ x.1 x.2).dom.dbar J (fun _ => x.2))
  rw [dbar_const_eq_zero]
  exact ⟨isFibreElement_zero J _ k' δ', isContForm_zero _⟩

/-- **`∂̄_J` of a constant map on `S_a` is `0` in the fibre**, and every object is
`J`-holomorphic, consistently with `dbar_eq_zero_iff`. -/
theorem nodeFibRep_dbar (k' : ℕ) (δ' : ℝ) (a : (nodeGoodCat om k δ).Obj) :
    (nodeFibRep J δs h0 hmono k' δ').dbar (nodeFibRep_dbarInDom J δs h0 hmono k' δ') a = 0 := by
  rw [FibreRepresentation.dbar_eq_zero_iff _ _ (nodeFib_dbarRegularC J k' δ')]
  obtain ⟨_, ⟨x, rfl⟩⟩ := a
  exact fun z => congrFun (dbar_const_eq_zero (X := (nodeGoodObj om k δ x.1 x.2).dom) J x.2) z

/-- **At the nodal object the atlas has neck blocks**: the fibre over the constant map from
`twoSpheres` is read in polar coordinates at the node. -/
theorem nodeFibAtlas_nn_pos (p : Q) :
    0 < (nodeFibAtlas J δs h0 hmono (nodeGoodObj om k δ nodeGoodBall0 p)).nn := by
  refine SectionAtlas.nn_pos_of_nodes _ ?_
  change (nodeGoodDom nodeGoodBall0).nodes.Nonempty
  rw [nodeGoodDom_zero rfl]
  exact twoSpheres_nodes_nonempty

end Node

/-! ## 4. The fibre hypotheses of Theorem 1.11 on `nodeGoodCat` -/

section NonVacuity

open GroupoidalCategory GroupoidalCategory.BasicConstruction

variable (J : AlmostComplexStructure E Q)

/-- **The fibre hypotheses of Memoir Theorem 1.11 hold together at the nodal constant map**
(non-degenerate witness): for every target `Q` with a point and every class `(k', δ')`, on the
category `nodeGoodCat`, which contains the constant map from `twoSpheres` with its node, there
are a label, a Banach functor (the fibres of `W`, read in neck blocks at the node) and a fibre
representation with `∂̄_J` in its domain (`DbarInDom`) and a continuous fibre element
(`DbarRegularC`); `∂̄_J` is natural and every object is `J`-holomorphic.  No named proposition
is assumed. -/
theorem memoir_theorem_1_11_fibre_node_nonvacuous [Nonempty Q] (om : SymplecticForm E Q)
    (k : ℕ) (δ : ℝ) (k' : ℕ) (δ' : ℝ) :
    ∃ (L : StableMapLabel om 4 k δ (nodeGoodCat om k δ))
      (μ : BanachFunctor (nodeGoodCat om k δ))
      (ι : FibreRepresentation om 4 k δ L μ J k' δ') (hd : DbarInDom ι)
      (α : (nodeGoodCat om k δ).Obj),
      (L.obj α).dom = twoSpheres ∧ DbarRegularC L J k' δ' ∧
      (∀ φ : (nodeGoodCat om k δ).Mor, μ.map φ (ι.dbar hd ((nodeGoodCat om k δ).toGroupoidStr.src
        φ)) = ι.dbar hd ((nodeGoodCat om k δ).toGroupoidStr.tgt φ)) ∧
      ∀ a, ι.dbar hd a = 0 ∧ (L.obj a).IsHolomorphic J := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  have h0 : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) := le_of_eq Nat.cast_zero.symm
  have hmono : StrictMono fun n : ℕ => (n : ℝ) := Nat.strictMono_cast
  refine ⟨_, _, _, nodeFibRep_dbarInDom J _ h0 hmono k' δ', nodeGoodObjC nodeGoodBall0 q,
    nodeGoodDom_zero rfl, nodeFib_dbarRegularC J k' δ', FibreRepresentation.dbar_natural _ _,
    fun a => ⟨nodeFibRep_dbar J _ h0 hmono k' δ' a, ?_⟩⟩
  obtain ⟨_, ⟨x, rfl⟩⟩ := a
  exact fun z => congrFun (dbar_const_eq_zero (X := (nodeGoodObj om k δ x.1 x.2).dom) J x.2) z

variable {J} {δs : ℕ → ℝ} {h0 : 0 ≤ δs 0} {hmono : StrictMono δs}

/-- **The fibre hypotheses of Memoir Theorem 1.11 on a GW base over `nodeGoodCat`**: for every
base `Z` built on `nodeGoodCat` (the data and named propositions of `memoir_theorem_1_10`) and
every vector bundle GCT over it whose Banach functor is `nodeFibFunctor`, the hypotheses of
`memoir_theorem_1_11` on the fibre have an instance: a fibre representation `ιV` of `V` with
`DbarInDom ιV` and `DbarRegularC`. -/
theorem memoir_theorem_1_11_fibre_node {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ} {k' : ℕ}
    {δ' : ℝ} {U : (nodeGoodCat om k δ).UniformizerConstruction}
    {CS : CSPred U} {h310 : U.HasClassUniformizers} {H : Theorem_3_13 U CS}
    {hCS : CSClosed U CS} {hPF : PointFinite U}
    {h322 : Theorem_3_22 U (gwTransitionData H hCS hPF)}
    {h16 : Theorem_1_6_sc U (gwTransitionData H hCS hPF) h310}
    (V : (gwGCT h310 H hCS hPF h322 h16).VectorBundle)
    (hV : V.toBanachFunctor = nodeFibFunctor J δs h0 hmono) :
    ∃ (ιV : FibreRepresentation om 4 k δ (subLabel (nodeGoodOb om k δ) nodeGoodOb_finite)
      V.toBanachFunctor J k' δ') (_ : DbarInDom ιV),
      DbarRegularC (subLabel (nodeGoodOb om k δ) nodeGoodOb_finite) J k' δ' := by
  have key : ∀ μ : BanachFunctor (nodeGoodCat om k δ), μ = nodeFibFunctor J δs h0 hmono →
      ∃ (ιV : FibreRepresentation om 4 k δ (subLabel (nodeGoodOb om k δ) nodeGoodOb_finite) μ
        J k' δ') (_ : DbarInDom ιV),
        DbarRegularC (subLabel (nodeGoodOb om k δ) nodeGoodOb_finite) J k' δ' := by
    rintro μ rfl
    exact ⟨_, nodeFibRep_dbarInDom J δs h0 hmono k' δ', nodeFib_dbarRegularC J k' δ'⟩
  exact key V.toBanachFunctor hV

end NonVacuity

end GWMemoir
