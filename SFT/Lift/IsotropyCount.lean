import SFT.Hamiltonian.IndexSolutions
import SFT.Building.StackCount

/-!
# The isotropy groups in the models of the space of stable buildings

HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 16.1.1 and 16.1.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Section 13.

* `Polyfold.PolyfoldStructure.Equiv.card_isotropy`: equivalent polyfold structures `(X, α)`, `(Y, β)` of a space `Z` have isotropy groups with the same number of elements over the same point of `Z`;
* **`SFT.card_isotropy`**: in every representative of the bundle `ℰ_J → 𝒮` the isotropy group of an object over the building `α` has as many elements as `Aut α`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Topology

noncomputable section

universe u

namespace Polyfold

open EPLocalization

/-- An equivalence preserves the orders of the isotropy groups. -/
theorem EpFunctor.IsEquivalence.card_isotropy {X Y : EP.{u}} {F : EpFunctor X.X Y.X} (hF : F.IsEquivalence) (x : X.Obj) : Nat.card (Y.X.Isotropy (F.obj x)) = Nat.card (X.X.Isotropy x) :=
  (Nat.card_congr (Equiv.ofBijective _ (hF.bijective_isotropyHom x))).symm

/-- **Equivalent polyfold structures have the same orders of the isotropy groups.** -/
theorem PolyfoldStructure.Equiv.card_isotropy {Z : Type u} [TopologicalSpace Z] {p q : PolyfoldStructure Z} (h : PolyfoldStructure.Equiv p q) {x : p.X.Obj} {y : q.X.Obj} (hxy : p.β (p.X.X.π x) = q.β (q.X.X.π y)) :
    Nat.card (p.X.X.Isotropy x) = Nat.card (q.X.X.Isotropy y) := by
  obtain ⟨f, hf, hβ⟩ := h
  obtain ⟨d, rfl, hΦ⟩ := EPLoc.exists_diagram_of_isGeneralizedIso hf
  obtain ⟨r, hr⟩ := d.isEquivalence_F.isHomeomorph_orbitMap.surjective (p.X.X.π x)
  obtain ⟨a, rfl⟩ := Quotient.exists_rep r
  have h1 : p.X.X.π (d.F.obj a) = p.X.X.π x := hr
  have h2 : q.X.X.π (d.Φ.obj a) = q.X.X.π y := by
    refine q.β.injective ?_
    rw [← hxy, hβ, ← h1]
    exact congrArg q.β (d.orbitMap_orbitMap_F (d.A.X.π a)).symm
  rw [← p.X.X.nat_card_isotropy_eq (p.X.X.π_eq_π_iff.1 h1), ← q.X.X.nat_card_isotropy_eq (q.X.X.π_eq_π_iff.1 h2), d.isEquivalence_F.card_isotropy, hΦ.card_isotropy]

end Polyfold

namespace SFT

open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle Building SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- The isotropy group of an object of the category of stable buildings is the group of the automorphisms of the building. -/
theorem card_isotropy_buildings (a : (buildings δ).Obj) : Nat.card ((buildings δ).toGroupoidStr.Isotropy a) = Nat.card (Iso a.1 a.1) := by
  obtain ⟨α, m⟩ := a
  refine (Nat.card_congr (Equiv.ofBijective (fun f : Iso α α => (⟨((⟨α, α, f⟩, m, m) : BldMor H 3 (δ.δ 0).δ (BuildingName δ)), rfl, rfl⟩ : (buildings δ).toGroupoidStr.Isotropy (α, m))) ⟨fun f g h => ?_, ?_⟩)).symm
  · have h1 := congrArg GroupoidStr.Isotropy.val h
    have h2 := congrArg Prod.fst h1
    exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h2).2)).2
  · rintro ⟨⟨⟨β, γ, f⟩, m₁, m₂⟩, h1, h2⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (show (β, m₁) = (α, m) from h1)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (show (γ, m₂) = (β, m₁) from h2)
    exact ⟨f, rfl⟩

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ}

/-- **The isotropy group of an object over the building `α` has as many elements as `Aut α`.** -/
theorem card_isotropy {x : R.S.A.Obj} {α : Building H 3 (δ.δ 0).δ} (hx : R.g x = buildingClass δ α) : Nat.card (R.S.A.X.Isotropy x) = Nat.card (Iso α α) := by
  have h0 := polyfold_crBundle (buildingsData δ) holdsForSmall_true fibreTransitions
  have hz := (buildingsData δ).isZhou_isEffective.2.1
  let q := (buildingsData δ).construction.modelPolyfoldStructure hz.choose hz.choose_spec
  have h1 : PolyfoldStructure.Equiv R.S.toPolyfoldStructure q := Quotient.exact ((congrArg StrongPolyfoldBundle.polyfold R.hS).trans h0)
  obtain ⟨w, hw⟩ := q.β.surjective (R.g x)
  obtain ⟨y, rfl⟩ := Quotient.exists_rep w
  refine (h1.card_isotropy (x := x) (y := y) hw.symm).trans ?_
  obtain ⟨e⟩ := (buildings_theorem (δ := δ)).2.2.2.2.1.2.2.2.1 _ hz.choose.Ψ y
  refine (Nat.card_congr (@MulEquiv.toEquiv _ _ (_) (_) e)).trans ((card_isotropy_buildings _).trans ?_)
  obtain ⟨g⟩ := (buildingClass_eq_iff _).1 (hx.symm.trans hw.symm)
  exact (card_iso_eq g.symm).symm.trans ((card_iso_symm _ _).trans (card_iso_eq g))

end SFT
