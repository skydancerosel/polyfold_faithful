import GWMemoir.General.FiniteAutStableMap
import GWMemoir.FibreRepresentation

/-!
# The category of stable maps, with names of its objects

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.1 (Definition 1.4) and
Definition 3.9; J. Fish, H. Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Definitions
17.1.1, 17.1.3.

The objects of the category of the memoir are the stable maps, and a uniformizer is a functor
`G ⋉ O → C` which is injective on objects: the glued surfaces `S_a`, `a ∈ O`, are different sets.  For
the surfaces as types this has no meaning which could be used, since equality of the types `S_a`
and `S_{a'}` is not a statement about `a` and `a'`.  The objects are therefore taken with a name: an
object is a pair `(α, n)` of a stable map and an element `n` of a set `N` of names, and the morphisms
`(α, n) → (α', n')` are the isomorphisms `α → α'`.

* **`namedCategory`**: this category, for the maps of class `(k, δ)`, `k ≥ 3`; its morphism sets are
  finite.  `namedLabel`: the underlying stable maps and isomorphisms.
* `namedCategory_isomorphic_iff`, `namedCategory_π_eq_iff`; **`namedOrbitEquiv`**: its orbit space is
  that of the category of stable maps, the set of isomorphism classes of stable maps.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function
open Polyfold

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ}

/-- Isomorphisms of stable maps are determined by their maps. -/
theorem stableMapIso_ext {α α' : StableMap om m k δ} {f g : StableMap.Iso α α'}
    (h : ∀ x, f.φ.φ x = g.φ.φ x) : f = g := by
  have h1 : f.φ = g.φ := NodalSurface.Iso.ext h
  cases f; cases g; cases h1; rfl

variable (om m k δ) in
/-- The groupoid of stable maps with names. -/
def namedGroupoid (N : Type 1) : GroupoidStr (StableMap om m k δ × N) (GWMor om m k δ × N × N) where
  src φ := ((gwGroupoid om m k δ).src φ.1, φ.2.1)
  tgt φ := ((gwGroupoid om m k δ).tgt φ.1, φ.2.2)
  comp φ ψ := ((gwGroupoid om m k δ).comp φ.1 ψ.1, ψ.2.1, φ.2.2)
  unit x := ((gwGroupoid om m k δ).unit x.1, x.2, x.2)
  inv φ := ((gwGroupoid om m k δ).inv φ.1, φ.2.2, φ.2.1)
  src_comp φ ψ h := Prod.ext ((gwGroupoid om m k δ).src_comp _ _ (congrArg Prod.fst h)) rfl
  tgt_comp φ ψ h := Prod.ext ((gwGroupoid om m k δ).tgt_comp _ _ (congrArg Prod.fst h)) rfl
  comp_assoc φ ψ χ h h' := Prod.ext ((gwGroupoid om m k δ).comp_assoc _ _ _ (congrArg Prod.fst h)
    (congrArg Prod.fst h')) rfl
  src_unit _ := rfl
  tgt_unit _ := rfl
  comp_unit φ := Prod.ext ((gwGroupoid om m k δ).comp_unit _) rfl
  unit_comp φ := Prod.ext ((gwGroupoid om m k δ).unit_comp _) rfl
  src_inv _ := rfl
  tgt_inv _ := rfl
  comp_inv φ := Prod.ext ((gwGroupoid om m k δ).comp_inv _) rfl
  inv_comp φ := Prod.ext ((gwGroupoid om m k δ).inv_comp _) rfl

section Category

variable [T2Space Q] (hk : 3 ≤ k) (N : Type 1)

variable (om m δ) in
/-- **The category of stable maps with names.** -/
def namedCategory : GroupoidalCategory.{1} where
  Obj := StableMap om m k δ × N
  Mor := GWMor om m k δ × N × N
  toGroupoidStr := namedGroupoid om m k δ N
  finite_mor a b := by
    have hf : ((gwGroupoid om m k δ).mor a.1 b.1).Finite := by
      rw [gwGroupoid_mor]
      have := finiteIsos_stableMap (om := om) (m := m) (δ := δ) hk a.1 b.1
      exact finite_range _
    refine (hf.image fun φ => (φ, a.2, b.2)).subset ?_
    rintro ⟨φ, n, n'⟩ ⟨h1, h2⟩
    exact ⟨φ, ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩,
      Prod.ext rfl (Prod.ext (congrArg Prod.snd h1).symm (congrArg Prod.snd h2).symm)⟩

variable {N}

/-- The morphism of an isomorphism. -/
def namedMor {α α' : StableMap om m k δ} (f : StableMap.Iso α α') (n n' : N) :
    (namedCategory om m δ hk N).Mor := (⟨α, α', f⟩, n, n')

/-- The underlying stable maps and isomorphisms. -/
def namedLabel : StableMapLabel om m k δ (namedCategory om m δ hk N) where
  obj a := a.1
  iso φ := φ.1.2.2

theorem namedCategory_isomorphic_iff (a b : (namedCategory om m δ hk N).Obj) :
    (namedCategory om m δ hk N).toGroupoidStr.Isomorphic a b ↔ Nonempty (StableMap.Iso a.1 b.1) := by
  constructor
  · rintro ⟨φ, rfl, rfl⟩
    exact ⟨φ.1.2.2⟩
  · rintro ⟨f⟩
    exact ⟨namedMor hk f a.2 b.2, rfl, rfl⟩

theorem namedCategory_π_eq_iff (a b : (namedCategory om m δ hk N).Obj) :
    (namedCategory om m δ hk N).π a = (namedCategory om m δ hk N).π b ↔
      Nonempty (StableMap.Iso a.1 b.1) :=
  ((namedCategory om m δ hk N).π_eq_π_iff).trans (namedCategory_isomorphic_iff hk a b)

/-- **The names do not change the orbit space**: it is the set `Z` of the isomorphism classes of stable
maps. -/
def namedOrbitEquiv [Nonempty N] : (namedCategory om m δ hk N).OrbitSpace ≃
    (gwCategory (om := om) (m := m) (δ := δ) (finiteIsos_stableMap hk)).OrbitSpace where
  toFun := Quotient.lift (fun a : StableMap om m k δ × N => (gwCategory (finiteIsos_stableMap hk)).π a.1)
    fun a b h => (gwCategory_π_eq_iff _ _ _ _ _ _ _).2 ((namedCategory_isomorphic_iff hk a b).1 h)
  invFun := Quotient.lift (fun α : StableMap om m k δ => (namedCategory om m δ hk N).π
      (α, Classical.arbitrary N))
    fun a b h => (namedCategory_π_eq_iff hk _ _).2 ((gwGroupoid_isomorphic_iff om m k δ a b).1 h)
  left_inv z := Quotient.inductionOn z fun a => (namedCategory_π_eq_iff hk _ _).2
    ⟨StableMap.Iso.refl _⟩
  right_inv z := Quotient.inductionOn z fun _ => rfl

end Category

end GWMemoir.General
