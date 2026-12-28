import SFT.MarkedInvariance.UnionClassJoin
import SFT.MarkedInvariance.GlobalProportional
import SFT.MarkedInvariance.UnionNearPair

/-!
# The union of two given solutions

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3.

* **`exists_union_solution`**: two solutions `a ⊔ c`, `b' ⊔ c` with one floor and the same constant sphere, where `a` is connected, are the two parts of a solution `a ⊔ b' ⊔ c`. Its class is `BClass.join` of the two classes.
* `exists_union_of_normal`: the same for two normal forms and any value `q` of the sphere.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions}

variable (hs : 𝒰 ⊆ markedSet δ) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) (hP : UnionPerturbation 𝒰 Λ)

/-- If a class has one component beside the sphere, then its buildings have two pieces. -/
theorem exists_component {β : Building H 3 (δ.δ 0).δ} (hm : β.IsMarked) (h1 : β.cls.partsOff = 1) : ∃ i : β.dom.PieceIdx, i ≠ sphereIdx hm ∧ ∀ j, j = i ∨ j = sphereIdx hm := by
  have h2 : Nat.card β.dom.PieceIdx = 2 := by
    have h3 : β.cls.numParts - 1 = 1 := h1
    rw [numParts_cls, card_type_eq] at h3
    omega
  obtain ⟨i, hi, hu⟩ := (Nat.card_eq_two_iff' (sphereIdx hm)).1 h2
  exact ⟨i, hi, fun j => (em (j = sphereIdx hm)).symm.imp (hu j) id⟩

include hs hz hP in
/-- **The union of two solutions** with the same value of the sphere. -/
theorem exists_union_solution {β β' : Building H 3 (δ.δ 0).δ} (ht : β.data.top = 0) (ht' : β'.data.top = 0) (hβ : IsSolutionFor 𝒰 Λ β) (hβ' : IsSolutionFor 𝒰 Λ β') (h1 : β'.cls.partsOff = 1) {q : Q} (hq : β.HasMarkValue q) (hq' : β'.HasMarkValue q) :
    ∃ (γ : Building H 3 (δ.δ 0).δ) (hγ : γ.IsMarked) (hγt : γ.data.top = 0) (i : γ.dom.PieceIdx) (hi : i ≠ sphereIdx hγ), IsSolutionFor 𝒰 Λ γ ∧ γ.HasMarkValue q ∧ γ.cls = BClass.join β'.cls β.cls ∧
      (buildingClass δ (comp hγ hγt i) : BldSpace δ) = buildingClass δ β' ∧ (buildingClass δ (rest hγ hγt i hi) : BldSpace δ) = buildingClass δ β := by
  have hm := mem_markedSet.1 (hs hβ.1)
  have hm' := mem_markedSet.1 (hs hβ'.1)
  obtain ⟨i₁, hi₁, hone⟩ := exists_component hm' h1
  obtain ⟨l, hl⟩ := exists_hasLevel hm ht (hz β hβ)
  obtain ⟨l', hl'⟩ := exists_hasLevel hm' ht' (hz β' hβ')
  -- the two spheres
  have sph_sol : ∀ {β : Building H 3 (δ.δ 0).δ} (hm : β.IsMarked) (ht : β.data.top = 0), IsSolutionFor 𝒰 Λ β → β.HasMarkValue q → IsSolutionFor 𝒰 Λ (Building.sph hm ht) ∧ (Building.sph hm ht).HasMarkValue q := fun {β} hm ht hβ hq => by
    have hu : β.data.IsPart univ 0 0 := hm.isPart_of_isClopen ht isClopen_univ (fun _ _ _ _ => trivial) ((hm.exists_sphere le_rfl (δ.δ 0).pos).imp fun _ _ => trivial)
    have hW : β.IsSplit hm (β.connSet (sphereIdx hm)) univ := ⟨isPart_connSet hm ht _, hu, union_univ _, inter_univ _⟩
    exact ⟨((hP.parts ht hW).1 hβ).1, hasMarkValue_part hW.left hq⟩
  obtain ⟨g1, v1⟩ := sph_sol hm ht hβ hq
  obtain ⟨g2, v2⟩ := sph_sol hm' ht' hβ' hq'
  have m1 := mem_markedSet.1 (hs g1.1)
  have m2 := mem_markedSet.1 (hs g2.1)
  have he : Nonempty (Building.Iso (Building.sph hm ht) (Building.sph hm' ht')) := buildingClass_eq.1 (((setSphereClass_self m1 (hz _ g1) v1).symm.trans (normal_sphere hz hP q g1 g2 m1 m2 (inv_sph hm ht) (inv_sph hm' ht'))).trans (setSphereClass_self m2 (hz _ g2) v2))
  obtain ⟨γ, hγ, hγt, i, hi, -, e1, e2⟩ := exists_union hm ht hm' ht' hi₁ hone hl hl' he
  have hW := isSplit_comp hγ hγt i hi
  obtain ⟨f1⟩ := e1
  obtain ⟨f2⟩ := e2
  have hγs : IsSolutionFor 𝒰 Λ γ := (hP.parts hγt hW).2 ⟨hβ'.iso ⟨f1.symm⟩, hβ.iso ⟨f2.symm⟩⟩
  obtain ⟨q', hq''⟩ := exists_markValue hs hz hγs
  have c2 : (buildingClass δ (rest hγ hγt i hi) : BldSpace δ) = buildingClass δ β := buildingClass_eq.2 ⟨f2⟩
  obtain ⟨-, s2, sv⟩ := parts_solution hs hz hP hγ hγt hγs i hi
  have e : q' = q := by
    have a1 := setSphereClass_self (mem_markedSet.1 (hs s2.1)) (hz _ s2) (sv q' hq'').2
    have a2 := setSphereClass_self hm (hz β hβ) hq
    rw [c2] at a1
    exact fix_unique (hs hβ.1) a1 a2
  subst e
  refine ⟨γ, hγ, hγt, i, hi, hγs, hq'', ?_, buildingClass_eq.2 ⟨f1⟩, c2⟩
  rw [cls_eq_join hγ hγt i hi, cls_eq_of_iso f1.symm, cls_eq_of_iso f2.symm]

include hs hz hP in
/-- **The union of two normal forms**, for any value of the sphere. -/
theorem exists_union_of_normal {a b' : BClass H} (h1 : a.partsOff = 1) {q₀ : Q} {x y : BldSpace δ} (hx : x ∈ interiorSet 𝒰 Λ a) (hxq : x ∈ fixSet δ {q₀}) (hy : y ∈ interiorSet 𝒰 Λ b') (hyq : y ∈ fixSet δ {q₀}) (q : Q) :
    ∃ (γ : Building H 3 (δ.δ 0).δ) (hγ : γ.IsMarked) (hγt : γ.data.top = 0) (i : γ.dom.PieceIdx) (hi : i ≠ sphereIdx hγ), IsSolutionFor 𝒰 Λ γ ∧ γ.HasMarkValue q ∧ γ.cls = BClass.join a b' ∧ (comp hγ hγt i).cls = a ∧ (rest hγ hγt i hi).cls = b' ∧
      (setSphereClass (buildingClass δ (comp hγ hγt i)) q₀ : BldSpace δ) = x ∧ (setSphereClass (buildingClass δ (rest hγ hγt i hi)) q₀ : BldSpace δ) = y := by
  obtain ⟨α, rfl, ht, rfl, hα⟩ := hx
  obtain ⟨β, rfl, ht', rfl, hβ⟩ := hy
  have hm := mem_markedSet.1 (hs hα.1)
  have hm' := mem_markedSet.1 (hs hβ.1)
  have key : ∀ {α : Building H 3 (δ.δ 0).δ} (hm : α.IsMarked), (buildingClass δ α : BldSpace δ) ∈ fixSet δ ({q₀} : Set Q) → (setSphereClass (buildingClass δ (α.setSphere hm q)) q₀ : BldSpace δ) = buildingClass δ α := fun {α} hm h => by
    obtain ⟨-, q', hq', h2⟩ := h
    rw [mem_singleton_iff.1 hq'] at h2
    have h3 := congrArg (fun z : BldSpace δ => setSphereClass z q₀) (setSphereClass_buildingClass hm q)
    exact h3.symm.trans ((setSphereClass_setSphereClass _ _ _).trans h2)
  obtain ⟨γ, hγ, hγt, i, hi, g1, g2, g3, g4, g5⟩ := exists_union_solution hs hz hP (β := β.setSphere hm' q) (β' := α.setSphere hm q) ht' ht (hP.free hm' hβ q).1 (hP.free hm hα q).1 (by rw [cls_setSphere]; exact h1) (setSphere_hasMarkValue hm') (setSphere_hasMarkValue hm)
  rw [cls_setSphere, cls_setSphere] at g3
  obtain ⟨f1⟩ := buildingClass_eq.1 g4
  obtain ⟨f2⟩ := buildingClass_eq.1 g5
  exact ⟨γ, hγ, hγt, i, hi, g1, g2, g3, (cls_eq_of_iso f1.symm).trans (cls_setSphere hm q), (cls_eq_of_iso f2.symm).trans (cls_setSphere hm' q),
    (congrArg (fun z : BldSpace δ => setSphereClass z q₀) g4).trans (key hm hxq), (congrArg (fun z : BldSpace δ => setSphereClass z q₀) g5).trans (key hm' hyq)⟩

end SFT
