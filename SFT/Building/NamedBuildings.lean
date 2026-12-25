import SFT.Building.BuildingAut
import Polyfold.Chapter17.LocalUniformizer

/-!
# The category of stable buildings, with names of its objects

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.3 and 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.4 and
3.9; blueprint for the stable buildings, 9.4.

A uniformizer is a functor `G ⋉ O → C` which is injective on objects. For the glued buildings `Ψ(p)`, `p ∈ O`, an equality of the types of the glued surfaces is not a statement about the
parameters `p`. The objects are therefore pairs `(α, n)` of a building and an element `n` of a set `N` of names, and the morphisms `(α, n) → (α', n')` are the isomorphisms `α → α'`.

* **`namedBuildings`**: this category; its morphism sets are finite. `bldMor`: the morphism of an isomorphism.
* `namedBuildings_isomorphic_iff`, **`namedBuildings_π_eq_iff`**: two objects have the same class if and only if the buildings are isomorphic, so the names do not change the orbit space.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function
open Polyfold GWMemoir

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {k : ℕ} {δ : OrbitsStar H → ℝ}

variable (H k δ) in
/-- An isomorphism of buildings together with its source and target, and names of both. -/
abbrev BldMor (N : Type 1) : Type 1 := (Σ (α : Building H k δ) (β : Building H k δ), Building.Iso α β) × N × N

namespace BldMor

/-- The composition `φ ∘ ψ`; if the source of `φ` is not the target of `ψ`, it is `ψ`. -/
def comp {N : Type 1} (φ ψ : BldMor H k δ N) : BldMor H k δ N :=
  open Classical in if h : ψ.1.2.1 = φ.1.1 then (⟨ψ.1.1, φ.1.2.1, ψ.1.2.2.trans (Eq.rec (motive := fun β _ => Building.Iso β φ.1.2.1) φ.1.2.2 h.symm)⟩, ψ.2.1, φ.2.2) else (ψ.1, ψ.2.1, φ.2.2)

theorem comp_mk {N : Type 1} {α β γ : Building H k δ} (g : Building.Iso β γ) (f : Building.Iso α β) (n n' m m' : N) :
    comp (⟨β, γ, g⟩, m, m') (⟨α, β, f⟩, n, n') = (⟨α, γ, f.trans g⟩, n, m') := by
  rw [comp, dif_pos rfl]

end BldMor

variable (H k δ) in
/-- The groupoid of stable buildings with names. -/
def namedGroupoid (N : Type 1) : GroupoidStr (Building H k δ × N) (BldMor H k δ N) where
  src φ := (φ.1.1, φ.2.1)
  tgt φ := (φ.1.2.1, φ.2.2)
  comp := BldMor.comp
  unit x := (⟨x.1, x.1, Building.Iso.refl _⟩, x.2, x.2)
  inv φ := (⟨φ.1.2.1, φ.1.1, φ.1.2.2.symm⟩, φ.2.2, φ.2.1)
  src_comp := by
    rintro ⟨⟨β, γ, g⟩, m, m'⟩ ⟨⟨α, β', f⟩, n, n'⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    rw [BldMor.comp_mk]
  tgt_comp := by
    rintro ⟨⟨β, γ, g⟩, m, m'⟩ ⟨⟨α, β', f⟩, n, n'⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    rw [BldMor.comp_mk]
  comp_assoc := by
    rintro ⟨⟨β, γ, g⟩, m, m'⟩ ⟨⟨α, β', f⟩, n, n'⟩ ⟨⟨α', α'', e⟩, l, l'⟩ h h'
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
    simp only [BldMor.comp_mk]
    rfl
  src_unit _ := rfl
  tgt_unit _ := rfl
  comp_unit := by
    rintro ⟨⟨β, γ, g⟩, m, m'⟩
    exact (BldMor.comp_mk _ _ _ _ _ _).trans (congrArg (fun f => ((⟨β, γ, f⟩, m, m') : BldMor H k δ N)) (Building.Iso.ext (by ext x; rfl)))
  unit_comp := by
    rintro ⟨⟨β, γ, g⟩, m, m'⟩
    exact (BldMor.comp_mk _ _ _ _ _ _).trans (congrArg (fun f => ((⟨β, γ, f⟩, m, m') : BldMor H k δ N)) (Building.Iso.ext (by ext x; rfl)))
  src_inv _ := rfl
  tgt_inv _ := rfl
  comp_inv := by
    rintro ⟨⟨β, γ, g⟩, m, m'⟩
    exact (BldMor.comp_mk _ _ _ _ _ _).trans (congrArg (fun f => ((⟨γ, γ, f⟩, m', m') : BldMor H k δ N)) (Building.Iso.ext (by ext x; exact NodedSurface.Iso.φ_symm_apply g.φ x)))
  inv_comp := by
    rintro ⟨⟨β, γ, g⟩, m, m'⟩
    exact (BldMor.comp_mk _ _ _ _ _ _).trans (congrArg (fun f => ((⟨β, β, f⟩, m, m) : BldMor H k δ N)) (Building.Iso.ext (by ext x; exact NodedSurface.Iso.symm_φ_apply g.φ x)))

variable [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 ≤ δ o) (hδ' : ∀ o, δ o < 2 * Real.pi)

/-- **The category of stable buildings with names.** -/
def namedBuildings (N : Type 1) : GroupoidalCategory.{1} where
  Obj := Building H k δ × N
  Mor := BldMor H k δ N
  toGroupoidStr := namedGroupoid H k δ N
  finite_mor a b := by
    have : Finite (Building.Iso a.1 b.1) := Building.finite_hom hk hδ hδ' a.1 b.1
    refine (finite_range fun f : Building.Iso a.1 b.1 => ((⟨a.1, b.1, f⟩, a.2, b.2) : BldMor H k δ N)).subset ?_
    rintro ⟨⟨α, β, f⟩, m, m'⟩ ⟨h1, h2⟩
    obtain rfl : (α, m) = a := h1
    obtain rfl : (β, m') = b := h2
    exact ⟨f, rfl⟩

variable {N : Type 1}

/-- The morphism of an isomorphism. -/
def bldMor {α α' : Building H k δ} (f : Building.Iso α α') (m m' : N) : (namedBuildings hk hδ hδ' N).Mor := (⟨α, α', f⟩, m, m')

theorem namedBuildings_isomorphic_iff (a b : (namedBuildings (H := H) hk hδ hδ' N).Obj) :
    (namedBuildings (H := H) hk hδ hδ' N).toGroupoidStr.Isomorphic a b ↔ Nonempty (Building.Iso a.1 b.1) := by
  constructor
  · rintro ⟨φ, rfl, rfl⟩
    exact ⟨φ.1.2.2⟩
  · rintro ⟨f⟩
    exact ⟨bldMor hk hδ hδ' f a.2 b.2, rfl, rfl⟩

/-- **Two objects have the same class if and only if the buildings are isomorphic.** -/
theorem namedBuildings_π_eq_iff (a b : (namedBuildings (H := H) hk hδ hδ' N).Obj) :
    (namedBuildings (H := H) hk hδ hδ' N).π a = (namedBuildings (H := H) hk hδ hδ' N).π b ↔ Nonempty (Building.Iso a.1 b.1) :=
  ((namedBuildings (H := H) hk hδ hδ' N).π_eq_π_iff).trans (namedBuildings_isomorphic_iff hk hδ hδ' a b)

end SFT
