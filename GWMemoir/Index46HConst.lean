import GWMemoir.Index46HForms
import GWMemoir.Index46GConst

/-!
# `CRProps` has no instance on the constant maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, Theorem 4.6 (p. 101) and
Proposition 4.23 (1), on the Gromov–Witten data of `GWMemoir.ConstantInstance` (the constant
maps from `sphere3`, `O = Q`) and of `GWMemoir.NodeFibInstance` (the constant maps on the glued
surfaces `S_a`, `O = B_{1/2} × Q`), for a target of positive dimension.

`GWMemoir.Index46GConst` shows that `CRProps` forces the fibre `V(Γ_Ψ x)` at a smooth point of
the model to be finite-dimensional (the base is finite-dimensional).  When the Banach functor of
`V` is the fibre functor of the memoir (forms of class `(2, δ₀)`, `fibreFunctor`,
`nodeFibFunctor`), these fibres are infinite-dimensional (`GWMemoir.Index46HForms`): at every
constant map from `sphere3`, and at the constant maps on `S_a`, `a ≠ 0`, which have no nodes.
Every covering family has such a smooth point.  So `CRProps` has no instance on these bases as
we read it; the memoir's own base at a constant map is the space `O` of all maps of class
`(3, δ₀)` near it, not `Q`.

## What is formalized (namespace `GWMemoir`)

* `index46H_fibreFunctor_infinite`: the fibre of `fibreFunctor` is that of `fibreSpace`.
* `index46H_const_fibre_infinite`, `index46H_node_fibre_infinite`: the fibres of the two fibre
  functors (for the nodal one, at the objects without nodes).
* `index46H_const_exists_smooth`, `index46H_node_exists_smooth`: a smooth point of the model of
  any covering family (for the nodal one, over an `a ≠ 0`).
* `index46G_const_not_cRProps_uncond`, `index46G_node_not_cRProps_uncond`: `CRProps` has no
  instance.
-/

set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.GroupoidalCategory.BasicConstruction
  Polyfold.GCT.VectorBundle.StrongPolyfoldBundleConstruction

section Functor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {J : AlmostComplexStructure E Q} {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ}
  {δs : ℕ → ℝ} {h0 : 0 ≤ δs 0} {hmono : StrictMono δs}
  {Ob : Set (StableMap om m k δ)} {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}
  {At : ∀ a : Ob, SectionAtlas (E := E) a.1.dom a.1.u}

/-- The fibre of `fibreFunctor` at `a` is `fibreSpace` over the atlas `At a` (`ULift`). -/
theorem index46H_fibreFunctor_infinite (hPB : AllPullbackBounded J δs h0 hmono hfin At)
    (a : (gwSub Ob hfin).Obj) (h : ¬ FiniteDimensional ℝ (fibreSpace J (At a) δs h0 hmono)) :
    ¬ FiniteDimensional ℝ ((fibreFunctor hPB).V a) := fun hf => by
  have h1 : Module.Finite ℝ (ULift.{1} (fibreSpace J (At a) δs h0 hmono)) := hf
  exact h (Module.Finite.equiv (ContinuousLinearEquiv.ulift (R₁ := ℝ)
    (M₁ := fibreSpace J (At a) δs h0 hmono)).toLinearEquiv)

end Functor

section Const

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  [T2Space Q] [ParacompactSpace Q] [SecondCountableTopology Q] [Nonempty Q]
  {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ}

/-- **Every fibre of the fibre functor of the constant maps is infinite-dimensional.** -/
theorem index46H_const_fibre_infinite [Nontrivial E] (J : AlmostComplexStructure E Q)
    (δs : ℕ → ℝ) (h0 : 0 ≤ δs 0) (hmono : StrictMono δs)
    (a : (gwSub (constOb om k δ) constOb_finite).Obj) :
    ¬ FiniteDimensional ℝ ((fibreFunctor (constOb_pullbackBounded J δs h0 hmono)).V a) := by
  obtain ⟨_, q, rfl⟩ := a
  exact index46H_fibreFunctor_infinite _ _
    (index46H_sphere3_fibreSpace_infinite J q _ δs h0 hmono)

variable {V : (constGCT om k δ).VectorBundle}
  (Fb : V.StrongBundleUniformizerConstruction (constPC om k δ)) (h339 : Proposition_3_39 Fb)
  (c : (ofProposition_3_39 Fb h339).BundleCoveringFamily)

/-- **The model of every covering family has a smooth point** (`O = Q`, constant scale). -/
theorem index46H_const_exists_smooth :
    ∃ x : ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).Obj,
      x ∈ ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj.smoothSet := by
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  obtain ⟨i, -⟩ := Set.iUnion_eq_univ_iff.1 c.cover
    ((constCat om k δ).toGroupoidStr.π (constObj q₀))
  have h : ∀ (α : (constCat om k δ).Obj) (Ψ : (constCat om k δ).Uniformizer),
      Ψ ∈ (constU om k δ).F α → ∃ p : Ψ.O, p ∈ Ψ.P.smoothSet := by
    intro α Ψ hΨ
    obtain rfl := mem_singleton_iff.1 hΨ
    refine ⟨ULift.up q₀, ?_⟩
    change ULift.up q₀ ∈ (qPoly E Q).smoothSet
    rw [manifoldMPolyfold_smoothSet]; trivial
  obtain ⟨α, hα⟩ := ((ofProposition_3_39 Fb h339).modelBase c.Ψ i).2
  obtain ⟨p, hp⟩ := h α _ hα
  exact ⟨⟨i, p⟩, (MPolyfold.mem_smoothSet_sigma_iff
    (fun i => ((ofProposition_3_39 Fb h339).modelBase c.Ψ i).1.P) p).2 hp⟩

variable (J : AlmostComplexStructure E Q) (δs : ℕ → ℝ) (h0 : 0 ≤ δs 0) (hmono : StrictMono δs)
  {k' : ℕ} {δ' : ℝ}
  (ιV : FibreRepresentation om 3 k δ (subLabel (constOb om k δ) constOb_finite)
    V.toBanachFunctor J k' δ') (hd : DbarInDom ιV)

/-- **`CRProps` has no instance on the constant maps from `sphere3`** as we read it, for a target
of positive dimension: when the Banach functor of `V` is the fibre functor of the memoir (as in
`memoir_theorem_1_11_const`), the fibres are infinite-dimensional, while `CRProps` over the
finite-dimensional base `O = Q` makes them finite-dimensional (`index46G_const_not_cRProps`).
The memoir's own base at a constant map is the space `O` of maps of class `(3, δ₀)` near it. -/
theorem index46G_const_not_cRProps_uncond [Nontrivial E]
    (hV : V.toBanachFunctor = fibreFunctor (constOb_pullbackBounded J δs h0 hmono)) :
    ¬ CRProps Fb h339 ιV hd c := by
  obtain ⟨x, hx⟩ := index46H_const_exists_smooth Fb h339 c
  refine index46G_const_not_cRProps Fb h339 c J hd x hx ?_
  have key : ∀ (Bf : BanachFunctor (gwSub (constOb om k δ) constOb_finite)),
      Bf = fibreFunctor (constOb_pullbackBounded J δs h0 hmono) → ∀ a,
        ¬ FiniteDimensional ℝ (Bf.V a) := by
    rintro Bf rfl a
    exact index46H_const_fibre_infinite J δs h0 hmono a
  exact key V.toBanachFunctor hV _

end Const

section Node

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  [T2Space Q] [ParacompactSpace Q] [SecondCountableTopology Q] [Nonempty Q]
  {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ}

/-- **The fibres of the nodal fibre functor at the objects without nodes are
infinite-dimensional** (the constant maps on `S_a`, `a ≠ 0`). -/
theorem index46H_node_fibre_infinite [Nontrivial E] (J : AlmostComplexStructure E Q)
    (δs : ℕ → ℝ) (h0 : 0 ≤ δs 0) (hmono : StrictMono δs) (a : (nodeGoodCat om k δ).Obj)
    (ha : a.1.dom.nodes = ∅) :
    ¬ FiniteDimensional ℝ ((nodeFibFunctor (om := om) (k := k) (δ := δ) J δs h0 hmono).V a) := by
  obtain ⟨_, ⟨b, p⟩, rfl⟩ := a
  have hT : ChartsOnto (nodeGoodDom b) := by
    rcases nodeGoodDom_cases b with h | ⟨_, h⟩ <;> rw [h]
    exacts [twoSpheres_target, S2_target]
  have : Nonempty (nodeGoodDom b).S := ⟨((nodeGoodDom b).marked : Fin 4 ↪ _) 0⟩
  exact index46H_fibreFunctor_infinite _ _
    (index46H_fibreSpace_infinite (X := nodeGoodDom b) ha hT (fun _ => rfl) J _ δs h0 hmono)

variable {V : (nodeGoodGCT om k δ).VectorBundle}
  (Fb : V.StrongBundleUniformizerConstruction (nodeGoodPC om k δ)) (h339 : Proposition_3_39 Fb)
  (c : (ofProposition_3_39 Fb h339).BundleCoveringFamily)

/-- **The model of every covering family has a smooth point over an `a ≠ 0`** (`O = B_{1/2} × Q`,
constant scale; the point `(1/4, q₀)`): its object has no nodes. -/
theorem index46H_node_exists_smooth :
    ∃ x : ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).Obj,
      x ∈ ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj.smoothSet ∧
        (((nodeGoodPC om k δ).modelFunctor
          ((ofProposition_3_39 Fb h339).modelBase c.Ψ)).obj x).1.dom.nodes = ∅ := by
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  obtain ⟨i, -⟩ := Set.iUnion_eq_univ_iff.1 c.cover
    ((nodeGoodCat om k δ).toGroupoidStr.π (nodeGoodObjC nodeGoodBall0 q₀))
  let b₁ : nodeGoodBall := ⟨1 / 4, by simp [nodeGoodBall]; norm_num⟩
  have hb₁ : (b₁ : ℂ) ≠ 0 := by norm_num [b₁]
  have h : ∀ (α : (nodeGoodCat om k δ).Obj) (Ψ : (nodeGoodCat om k δ).Uniformizer),
      Ψ ∈ (nodeGoodU om k δ).F α → ∃ p : Ψ.O, p ∈ Ψ.P.smoothSet ∧ (Ψ.obj p).1.dom.nodes = ∅ := by
    intro α Ψ hΨ
    obtain rfl := mem_singleton_iff.1 hΨ
    refine ⟨ULift.up (b₁, q₀), ?_, ?_⟩
    · change ULift.up (b₁, q₀) ∈ (nodeGoodPoly E Q).smoothSet
      rw [manifoldMPolyfold_smoothSet]; trivial
    · change (nodeGoodDom b₁).nodes = ∅
      rw [nodeGoodDom_ne hb₁]; rfl
  obtain ⟨α, hα⟩ := ((ofProposition_3_39 Fb h339).modelBase c.Ψ i).2
  obtain ⟨p, hp, hn⟩ := h α _ hα
  exact ⟨⟨i, p⟩, (MPolyfold.mem_smoothSet_sigma_iff
    (fun i => ((ofProposition_3_39 Fb h339).modelBase c.Ψ i).1.P) p).2 hp, hn⟩

variable (J : AlmostComplexStructure E Q) (δs : ℕ → ℝ) (h0 : 0 ≤ δs 0) (hmono : StrictMono δs)
  {k' : ℕ} {δ' : ℝ}
  (ιV : FibreRepresentation om 4 k δ (subLabel (nodeGoodOb om k δ) nodeGoodOb_finite)
    V.toBanachFunctor J k' δ') (hd : DbarInDom ιV)

/-- **`CRProps` has no instance on the constant maps on the glued surfaces `S_a`** as we read
it, for a target of positive dimension: when the Banach functor of `V` is `nodeFibFunctor` (as in
`memoir_theorem_1_11_node`), the fibre at a smooth point over an `a ≠ 0` is infinite-dimensional,
while `CRProps` over the finite-dimensional base `O = B_{1/2} × Q` makes it finite-dimensional
(`index46G_node_not_cRProps`).  The memoir's own base is the space `O` of maps of class `(3, δ₀)`
near the nodal map. -/
theorem index46G_node_not_cRProps_uncond [Nontrivial E]
    (hV : V.toBanachFunctor = nodeFibFunctor J δs h0 hmono) :
    ¬ CRProps Fb h339 ιV hd c := by
  obtain ⟨x, hx, hn⟩ := index46H_node_exists_smooth Fb h339 c
  refine index46G_node_not_cRProps Fb h339 c J hd x hx ?_
  have key : ∀ (Bf : BanachFunctor (nodeGoodCat om k δ)),
      Bf = nodeFibFunctor J δs h0 hmono → ∀ a : (nodeGoodCat om k δ).Obj, a.1.dom.nodes = ∅ →
        ¬ FiniteDimensional ℝ (Bf.V a) := by
    rintro Bf rfl a ha
    exact index46H_node_fibre_infinite J δs h0 hmono a ha
  exact key V.toBanachFunctor hV _ hn

end Node

end GWMemoir
