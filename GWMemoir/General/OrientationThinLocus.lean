import GWMemoir.P1Ori17
import GWMemoir.P1Zb18
import GWMemoir.General.GoodUniformizer
import GWMemoir.TorusOrientRep

/-!
# The stable maps on smooth surfaces in a good uniformizing family

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), §3.1 (3.1), §4.7, Theorem 1.12 and Appendix 5.11; 2021 book, Theorem 6.6.17,
Definitions 6.6.16 and 12.5.4.

The parameters of a good uniformizing family are triples `(a, v, η)` with `π_a η = η`.  The stable maps on
surfaces without nodes are those with `a_x ≠ 0` for all nodal pairs `x`.  Their complement is thin: near
every point they form a connected dense open set.  Therefore an orientation of the linearized
Cauchy–Riemann operators over the maps on smooth surfaces, continuous there, extends in exactly one way
over the maps on noded surfaces, for every number of nodes and every set of nodes with `a_x = 0`; and it is
enough to know the invariance under the morphisms between maps on smooth surfaces.

* `isThin_of_local`, `isThin_core`: thin complements in splicing cores over an open set of parameters;
* `isThin_nonzero`: `{a | ∀ x, a_x ≠ 0}` in the space of gluing parameters;
* **`GoodData.isThin_smooth_params`**, **`GoodData.UniformizingDomain.isThin_smooth`**: the parameters of
  the maps on smooth surfaces have thin complement in the set `O` of (3.1);
* **`exists_unique_extension`**: the extension of an orientation over a set with thin complement;

The resulting orientation in the sense of Definition 12.5.4 is `ComplexData.exists_orientationRep` of
`GWMemoir.General.OrientationSection`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology Manifold ContDiff
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open GWMemoir Polyfold
open GWMemoir.Neck (IsCutoff)

/-! ## 1. Thin complements in splicing cores -/

section Thin

variable {Z : Type*} [TopologicalSpace Z]

/-- Thinness of the complement of `R` in a subset `S` is a local property of `S`. -/
theorem isThin_of_local {S R : Set Z} (hR : IsOpen {q : S | q.1 ∈ R})
    (h : ∀ x ∈ S, ∃ (S' G : Set Z), x ∈ S' ∧ x ∈ G ∧ IsOpen G ∧ S ∩ G = S' ∩ G ∧
      P1ohThin {q : S' | q.1 ∈ R}) : P1ohThin {q : S | q.1 ∈ R} where
  isOpen := hR
  conn := by
    rintro ⟨x, hx⟩ W hW hxW
    obtain ⟨S', G, hxS', hxG, hG, hSG, ht⟩ := h x hx
    obtain ⟨W₀, hW₀, rfl⟩ := isOpen_induced_iff.1 hW
    obtain ⟨V, hV, hxV, hVW, hc⟩ := ht.conn ⟨x, hxS'⟩ (Subtype.val ⁻¹' (W₀ ∩ G))
      ((hW₀.inter hG).preimage continuous_subtype_val) ⟨hxW, hxG⟩
    obtain ⟨V₀, hV₀, rfl⟩ := isOpen_induced_iff.1 hV
    have e : (Subtype.val : S → Z) '' ((Subtype.val ⁻¹' (V₀ ∩ G)) ∩ {q : S | q.1 ∈ R}) =
        (Subtype.val : S' → Z) '' ((Subtype.val ⁻¹' V₀) ∩ {q : S' | q.1 ∈ R}) := by
      ext z
      constructor
      · rintro ⟨⟨z, hz⟩, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
        exact ⟨⟨z, (hSG.subset ⟨hz, h2⟩).1⟩, ⟨h1, h3⟩, rfl⟩
      · rintro ⟨⟨z, hz⟩, ⟨h1, h3⟩, rfl⟩
        have h2 : z ∈ G := (hVW (show (⟨z, hz⟩ : S') ∈ Subtype.val ⁻¹' V₀ from h1)).2
        exact ⟨⟨z, (hSG.symm.subset ⟨hz, h2⟩).1⟩, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    refine ⟨Subtype.val ⁻¹' (V₀ ∩ G), (hV₀.inter hG).preimage continuous_subtype_val, ⟨hxV, hxG⟩,
      ?_, ?_⟩
    · rintro ⟨z, hz⟩ ⟨h1, h2⟩
      exact (hVW (show (⟨z, (hSG.subset ⟨hz, h2⟩).1⟩ : S') ∈ Subtype.val ⁻¹' V₀ from h1)).1
    · have h1 : IsConnected ((Subtype.val : S → Z) ''
          ((Subtype.val ⁻¹' (V₀ ∩ G)) ∩ {q : S | q.1 ∈ R})) :=
        e ▸ hc.image _ continuous_subtype_val.continuousOn
      exact ⟨h1.nonempty.of_image, Topology.IsInducing.subtypeVal.isPreconnected_image.1 h1.isPreconnected⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Thin complements in splicing cores.**  Let `π_a`, `a ∈ A`, be projections such that `a ↦ π_a η` is
continuous for every `η`, `U` an open set and `R` a set of parameters with thin complement.  The points
over `R` of `O = {(a, η) ∈ U | a ∈ A, π_a η = η}` have thin complement in `O`. -/
theorem isThin_core {O U : Set (V × F)} (hU : IsOpen U) {A : Set V} (hA : IsOpen A)
    (π : V → F →L[ℝ] F) (hO : ∀ q : V × F, q ∈ O ↔ (q.1 ∈ A ∧ π q.1 q.2 = q.2) ∧ q ∈ U)
    (hid : ∀ a ∈ A, ∀ x, π a (π a x) = π a x) (hc : ∀ x, ContinuousOn (fun a => π a x) A)
    {R : Set V} (hR : P1ohThin R) : P1ohThin {q : O | q.1.1 ∈ R} := by
  refine isThin_of_local (R := {q : V × F | q.1 ∈ R})
    (hR.isOpen.preimage (continuous_fst.comp continuous_subtype_val)) fun q hq => ?_
  have h := (hO q).1 hq
  refine ⟨{p | p.1 ∈ A ∧ π p.1 p.2 = p.2 ∧ ‖p.2‖ < ‖q.2‖ + 1}, U ∩ {p | ‖p.2‖ < ‖q.2‖ + 1},
    ⟨h.1.1, h.1.2, lt_add_one _⟩, ⟨h.2, lt_add_one ‖q.2‖⟩,
    hU.inter (isOpen_lt (by fun_prop) continuous_const), ?_,
    p1ohThin_core hA π (fun _ => Iff.rfl) hid hc hR⟩
  ext p
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨((hO p).1 h1).1.1, ((hO p).1 h1).1.2, h3⟩, h2, h3⟩
  · rintro ⟨⟨h1, h2, -⟩, h3, h4⟩
    exact ⟨(hO p).2 ⟨⟨h1, h2⟩, h3⟩, h3, h4⟩

/-- **The gluing parameters without zeros** have thin complement in `ℂ^{#D}`. -/
theorem isThin_nonzero (ι : Type) [Finite ι] : P1ohThin {a : ι → ℂ | ∀ i, a i ≠ 0} := by
  have h := P1ohThin.pi (ι := ι) fun _ => p1ohThin_ne_zero
  convert h using 1
  ext a
  simp

/-- **Thin complements in the core of an sc-smooth splicing** with parameters in a normed space: the
points over `R` of an open subset `O = K ∩ U` of the core. -/
theorem isThin_splicingCore [FiniteDimensional ℝ V] {E : ScBanach} (S : ScSplicing (ScBanach.const V) E univ)
    {U : Set (((ScBanach.const V).prod E) 0)} (hU : IsOpen U) {R : Set V} (hR : P1ohThin R) :
    P1ohThin {q : ↥(S.core ∩ U) | (q.1.1 : V) ∈ R} := by
  have hA : IsOpen S.V := by
    obtain ⟨G, hG, e⟩ := S.relOpen.relOpen
    rw [e, inter_univ]; exact hG
  exact isThin_core (V := V) (F := E 0) hU hA S.proj (fun _ => Iff.rfl)
    (fun a ha x => S.proj_proj ha x)
    (fun x => (S.isScSmooth 0).continuousOn_base.comp (f := fun a : V => (a, x)) (by fun_prop)
      fun a ha => ⟨ha, mem_univ _⟩) hR

end Thin

/-! ## 2. The good uniformizing families -/

section Good

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} [T2Space Q]
  {α : StableMap om m 3 (δ 0)} {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- The parameters `(a, v, η)` with `a_x ≠ 0` for all nodal pairs `x`: the stable maps on surfaces
without nodes. -/
def GoodData.IsSmoothPar (D : GoodData α) (p : D.ParSp 0) : Prop :=
  ∀ x : α.dom.nodes, (p.1 : α.dom.nodes → ℂ) x ≠ 0

/-- **The maps on smooth surfaces have thin complement** in every open subset of the set `O` of
(3.1). -/
theorem GoodData.isThin_smooth_params {W : Set (D.ParSp 0)} (hW : IsOpen W) :
    P1ohThin {q : ↥(D.params o hβ ∩ W) | D.IsSmoothPar q.1} := by
  have h := isThin_splicingCore (HolAtlas.coreSplicing o hβ D.centre.pos α.continuous α.matching
    D.constr_dense D.deep D.constr_pt_mem D.Vsp) (D.isOpen_parOpen.inter hW)
    (isThin_nonzero α.dom.nodes)
  have hc : Continuous fun p : D.ParSp 0 => (p.1 : α.dom.nodes → ℂ) := continuous_fst
  exact isThin_of_local (R := {p | D.IsSmoothPar p})
    ((isThin_nonzero α.dom.nodes).isOpen.preimage (hc.comp continuous_subtype_val)) fun q hq => by
      refine ⟨_, univ, ?_, trivial, isOpen_univ, ?_, h⟩
      · exact ⟨hq.1.1, hq.1.2, hq.2⟩
      · exact congrArg (· ∩ univ) (inter_assoc _ _ _)

variable {hT : SmallDiskStructure.TorusConstituents α.dom} (V : D.UniformizingDomain o hβ hT)

/-- The points of a uniformizer at which the surface has no nodes. -/
def GoodData.UniformizingDomain.smoothPart : Set V.Space := {x | D.IsSmoothPar x.down.1}

/-- **The maps on smooth surfaces have thin complement in the object space of a good uniformizing
family.** -/
theorem GoodData.UniformizingDomain.isThin_smooth : P1ohThin V.smoothPart :=
  (GoodData.isThin_smooth_params V.isOpen).homeo Homeomorph.ulift

/-- The surface of `α_q` has no nodes for `q` in the smooth part. -/
theorem GoodData.UniformizingDomain.mem_smoothPart {x : V.Space} :
    x ∈ V.smoothPart ↔ ∀ z : α.dom.nodes, (x.down.1.1 : α.dom.nodes → ℂ) z ≠ 0 := Iff.rfl

/-- The smooth part is invariant under the group `G`. -/
theorem GoodData.UniformizingDomain.smul_mem_smoothPart (g : V.Grp) {x : V.Space}
    (hx : x ∈ V.smoothPart) : g • x ∈ V.smoothPart := by
  intro z
  obtain ⟨y, rfl⟩ := exists_nodeOf z
  obtain ⟨p, rfl⟩ := nodalMap_surjective g.down.φ y
  change mapN g.down.φ D.𝒟 D.𝒟 (x.down.1.1 : α.dom.nodes → ℂ) (nodeOf (nodalMap g.down.φ p)) ≠ 0
  rw [← norm_ne_zero_iff, (D.mapsDisks g.down).norm_mapN, norm_ne_zero_iff]
  exact hx (nodeOf p)

end Good

/-! ## 3. Orientations over a set with thin complement -/

section Extension

universe u v

open Polyfold.StrongBundle

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-- **The extension over the noded surfaces.**  An orientation of the linearizations of `f` which is
continuous over a set `R` with thin complement extends in exactly one way to a continuous orientation
over the whole space. -/
theorem exists_unique_extension (hX : PX.IsTame) (hb : PX.AdmitsBumpFunctions)
    (hf : B.IsScFredholmSectionTame f) {R : Set X} (hR : P1ohThin R)
    {oR : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf.toIsScFredholmSection y hy}
    (hoR : IsContOrOn (p1onL hX hb hf) R oR) :
    ∃! o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf.toIsScFredholmSection y hy,
      P1onIsSectionOr hf o ∧ ∀ y ∈ R, ∀ hy : y ∈ PX.smoothSet, o y hy = oR y hy := by
  obtain ⟨o, ho, h⟩ := p1oh_extend (p1onL hX hb hf) hR (p1on_twoPointed hb hf) hoR
  refine ⟨o, ⟨(p1on_isSectionOr_iff hX hb hf o).2 ho, h⟩, fun o' ho' => ?_⟩
  exact p1zb_or_eq_of_thin hX hb hf hR ho'.1 ((p1on_isSectionOr_iff hX hb hf o).2 ho)
    fun y hy hs => (ho'.2 y hy hs).trans (h y hy hs).symm

end Extension

end GWMemoir.General
