import GWMemoir.General.GoodUniformizer
import GWMemoir.General.LiftedFamily

/-!
# The lifted family over a uniformizing domain

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, pp. 91–94, and
Theorem 1.9; J. Fish, H. Hofer, *Lectures on Polyfolds and Symplectic Field Theory*,
Definition 17.7.2.

Let `D` be good data centred at `α` with automorphism group `G`, `O` a uniformizing domain
(`GoodData.UniformizingDomain`: every isomorphism `α_q → α_{q'}`, `q, q' ∈ O`, is canonical), and
`K̂|O` the part of the strong bundle `K̂` over `O`.

* `UniformizingDomain.hatDom`: the set `K̂|O`; it is open in `K̂` and invariant under `G`.
* **`UniformizingDomain.lift_eq_iff_smul`**: two points of `K̂|O` have the same image in `W` if and
  only if they are related by an element of `G`.
* **`UniformizingDomain.existsUnique_of_tuple_iso`**: an isomorphism of the tuples of two points of
  `K̂|O` is the canonical isomorphism `g_a` of exactly one `g ∈ G`, and `x' = g ∗ x`: the functor
  `G ⋉ K̂|O → E` is full and faithful.
* **`UniformizingDomain.liftOrbitEquiv`**: the induced map from the orbit space of `K̂|O` to `W` is a
  bijection onto the preimage under `W → Z` of the set of the classes of the `α_q`, `q ∈ O`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

namespace GoodData

variable {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {hT : SmallDiskStructure.TorusConstituents α.dom} {J : AlmostComplexStructure E Q}

namespace UniformizingDomain

variable (V : D.UniformizingDomain o hβ hT)

variable (J) in
/-- **The part `K̂|O` of the strong bundle over `O`.** -/
def hatDom : Set (D.hatTotal J o hβ) := {x | (GoodData.par x).1 ∈ V.W}

theorem isOpen_hatDom : IsOpen (V.hatDom J) :=
  V.isOpen.preimage (continuous_fst.comp continuous_subtype_val)

/-- `K̂|O` is invariant under `G`. -/
theorem smul_mem_hatDom (g : StableMap.Iso α α) {x : D.hatTotal J o hβ} (hx : x ∈ V.hatDom J) :
    g • x ∈ V.hatDom J := V.invariant g _ (GoodData.par x).2 hx

/-- **An isomorphism of the tuples of two points of `K̂|O` comes from exactly one element of `G`.** -/
theorem existsUnique_of_tuple_iso (hU : D.IsShort J) {x x' : D.hatTotal J o hβ}
    (hx : x ∈ V.hatDom J) (hx' : x' ∈ V.hatDom J)
    (Φ : StableMap.Iso (fam hT (GoodData.par x)) (fam hT (GoodData.par x')))
    (hξ : Φ.φ.pullbackForm (liftForm hT (GoodData.par x') x'.1.2) =
      liftForm hT (GoodData.par x) x.1.2) :
    ∃! g : StableMap.Iso α α, x' = g • x ∧
      ∃ h : GoodData.par x' = g • GoodData.par x, ∀ ζ, Φ.φ.φ ζ = (famIso hT g h).φ.φ ζ := by
  obtain ⟨g, h, hF⟩ := V.canonical (GoodData.par x) (GoodData.par x') hx hx' Φ
  refine ⟨g, ⟨?_, h, hF⟩, fun g' ⟨_, h', hF'⟩ =>
    famIso_injective hT h' h fun ζ => (hF' ζ).symm.trans (hF ζ)⟩
  have h2 : Φ.φ = (famIso hT g h).φ := NodalSurface.Iso.ext hF
  have h3 := pullbackForm_liftForm hT g h x.1.2
  rw [← h2, ← hξ] at h3
  have h4 := Φ.φ.pullbackForm_injective h3
  have hw : D.actF J g 0 x.1.2 ∈ hatFibre J (GoodData.par x') 0 := by
    rw [h]; exact mem_hatFibre_zero.2 (g • x).2
  have h5 : (⟨_, hw⟩ : hatFibre J (GoodData.par x') 0) = vec x' :=
    (liftFibre hT hU (GoodData.par x')).injective (Subtype.ext h4)
  exact Subtype.ext (Prod.ext (congrArg Subtype.val h) (congrArg Subtype.val h5).symm)

/-- **Two points of `K̂|O` have the same image in `W` if and only if they are related by `G`.** -/
theorem lift_eq_iff_smul (hU : D.IsShort J) {x x' : D.hatTotal J o hβ}
    (hx : x ∈ V.hatDom J) (hx' : x' ∈ V.hatDom J) :
    lift hT hU x = lift hT hU x' ↔ ∃ g : StableMap.Iso α α, x' = g • x := by
  constructor
  · intro h
    obtain ⟨Φ, hΦ⟩ := (lift_eq_iff hT hU).1 h
    obtain ⟨g, ⟨hg, -⟩, -⟩ := V.existsUnique_of_tuple_iso hU hx hx' Φ hΦ
    exact ⟨g, hg⟩
  · rintro ⟨g, rfl⟩
    exact (lift_smul hT hU g x).symm

/-- The classes of the stable maps `α_q`, `q ∈ O`. -/
def footprint : Set (SpaceZ om m (δ 0)) :=
  {z | ∃ q : D.params o hβ, q.1 ∈ V.W ∧ z = Quotient.mk (isoSetoid om m (δ 0)) (fam hT q)}

variable (J) in
/-- The points of `K̂|O` in the same orbit of `G`. -/
def orbitSetoid : Setoid (V.hatDom J) where
  r x x' := ∃ g : StableMap.Iso α α, x'.1 = g • x.1
  iseqv :=
    { refl := fun x => ⟨1, (one_smul _ x.1).symm⟩
      symm := by
        rintro x x' ⟨g, h⟩
        exact ⟨g⁻¹, by rw [h, inv_smul_smul]⟩
      trans := by
        rintro x y z ⟨g, h⟩ ⟨g', h'⟩
        exact ⟨g' * g, by rw [h', h, mul_smul]⟩ }

/-- **The lifted family on the orbit space**: `G \ K̂|O` is mapped bijectively onto the part of `W`
over the set of the classes of the `α_q`, `q ∈ O`. -/
def liftOrbitEquiv (hU : D.IsShort J) : Quotient (V.orbitSetoid J) ≃
    {y : BundleW om m J D.centre.pos.le // y.proj ∈ V.footprint} :=
  Equiv.ofBijective
    (Quotient.lift (fun x : V.hatDom J => (⟨lift hT hU x.1, GoodData.par x.1, x.2,
      proj_lift hT hU x.1⟩ :
      {y : BundleW om m J D.centre.pos.le // y.proj ∈ V.footprint})) fun x x' h =>
        Subtype.ext ((V.lift_eq_iff_smul hU x.2 x'.2).2 h)) (by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with | _ x
      induction b using Quotient.inductionOn with | _ x'
      intro h
      exact Quotient.sound ((V.lift_eq_iff_smul hU x.2 x'.2).1 (congrArg Subtype.val h))
    · rintro ⟨y, q, hq, hy⟩
      obtain ⟨x, hx, rfl⟩ := exists_lift_eq hT hU q hy
      exact ⟨Quotient.mk _ ⟨x, by change (GoodData.par x).1 ∈ V.W; rw [hx]; exact hq⟩, rfl⟩)

theorem liftOrbitEquiv_mk (hU : D.IsShort J) (x : V.hatDom J) :
    (V.liftOrbitEquiv hU (Quotient.mk _ x)).1 = lift hT hU x.1 := rfl

end UniformizingDomain

end GoodData

end GWMemoir.General
