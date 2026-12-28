import SFT.MarkedInvariance.UnionComponentCuts
import SFT.MarkedInvariance.UnionGermIndex
import SFT.Invariance.BlockExp

/-!
# The pairs of the parts of a block determine the block

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3.

Let `γ = b ⊔ c` be a building with one floor and a constant marked sphere `c`, and let `b_i` be the components of `b`.

* `exists_hasLevel`: the `ℝ`-component is constant at the marked points.
* **`buildingClass_eq_of_mem_partPairs`**: if `γ` and `γ'` have a common pair `([b_i ⊔ c], [(b ∖ b_i) ⊔ c])`, then `[γ] = [γ']`.
* **`card_pairs_mul`**: `#{j | the pairs of i and j are equal} · #Aut(b_i ⊔ c) · #Aut((b ∖ b_i) ⊔ c) = #Aut γ · #Aut c`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {γ γ' : Building H 3 (δ.δ 0).δ}

/-- The `ℝ`-component is constant at the marked points, if the marked sphere is constant. -/
theorem exists_hasLevel (h : γ.IsMarked) (ht : γ.data.top = 0) (hz : SphereZero γ.cr) : ∃ l, γ.HasLevel l := by
  obtain ⟨P, hP⟩ := exists_ncard_three
  have h1 : SphereZero (Building.sph h ht).cr := by
    have hc := (sphereZero_resPart (isPart_connSet h ht (sphereIdx h)) (mark_subset_sphereIdx h) γ.cr).2 hz
    rwa [resPart_cr] at hc
  obtain ⟨q, e⟩ := exists_iso_sphere (inv_sph h ht) h1 hP
  have hm : (constSphere (H := H) q hP (δ.δ 0).δ).data.sphereMark.Nonempty := nonempty_of_ncard_ne_zero (by rw [(isMarked_of_inv (inv_constSphere (H := H) (δ' := (δ.δ 0).δ) q hP) le_rfl (δ.δ 0).pos).marks]; norm_num)
  exact hasLevel_of_iso (l := 0) rfl ⟨hm, fun _ _ => rfl⟩ h ht e

variable (h : γ.IsMarked) (ht : γ.data.top = 0) (h' : γ'.IsMarked) (ht' : γ'.data.top = 0)

/-- **A building is determined by one of its pairs.** -/
theorem buildingClass_eq_of_pair {l l' : ℝ} (hl : γ.HasLevel l) (hl' : γ'.HasLevel l') {i : γ.dom.PieceIdx} (hi : i ≠ sphereIdx h) {i' : γ'.dom.PieceIdx} (hi' : i' ≠ sphereIdx h')
    (e0 : (buildingClass δ (comp h ht i) : BldSpace δ) = buildingClass δ (comp h' ht' i')) (e1 : (buildingClass δ (rest h ht i hi) : BldSpace δ) = buildingClass δ (rest h' ht' i' hi')) :
    (buildingClass δ γ : BldSpace δ) = buildingClass δ γ' ∧ Nonempty (IsoAt (β := γ) (β' := γ') i i') := by
  obtain ⟨f⟩ := buildingClass_eq.1 e0
  obtain ⟨g⟩ := buildingClass_eq.1 e1
  obtain ⟨u⟩ := exists_isoAt h ht h' ht' i i' hi hi' hl hl' f g
  exact ⟨buildingClass_eq.2 ⟨u.1⟩, ⟨u⟩⟩

theorem mem_partPairs_iff {p : BldSpace δ × BldSpace δ} : p ∈ γ.partPairs ↔ ∃ i, ∃ hi : i ≠ sphereIdx h, p = ((buildingClass δ (comp h ht i) : BldSpace δ), (buildingClass δ (rest h ht i hi) : BldSpace δ)) := by
  have e := partPairs_eq h ht
  constructor
  · intro hp
    obtain ⟨i, -, h1⟩ := Multiset.mem_map.1 ((congrArg (p ∈ ·) e).mp hp)
    exact ⟨i.1, (mem_nonSpheres_iff h).1 i.2, h1.symm⟩
  · rintro ⟨i, hi, h1⟩
    exact (congrArg (p ∈ ·) e).mpr (Multiset.mem_map.2 ⟨⟨i, (mem_nonSpheres_iff h).2 hi⟩, Finset.mem_attach _ _, h1.symm⟩)

include h ht h' ht' in
/-- **Buildings with a common pair are isomorphic.** -/
theorem buildingClass_eq_of_mem_partPairs (hz : SphereZero γ.cr) (hz' : SphereZero γ'.cr) {p : BldSpace δ × BldSpace δ} (hp : p ∈ γ.partPairs) (hp' : p ∈ γ'.partPairs) : (buildingClass δ γ : BldSpace δ) = buildingClass δ γ' := by
  obtain ⟨l, hl⟩ := exists_hasLevel h ht hz
  obtain ⟨l', hl'⟩ := exists_hasLevel h' ht' hz'
  obtain ⟨i, hi, e⟩ := (mem_partPairs_iff h ht).1 hp
  obtain ⟨j, hj, e'⟩ := (mem_partPairs_iff h' ht').1 hp'
  exact (buildingClass_eq_of_pair h ht h' ht' hl hl' hi hj (congrArg Prod.fst (e.symm.trans e')) (congrArg Prod.snd (e.symm.trans e'))).1

/-- **Orbit and stabilizer for the pairs.** -/
theorem card_pairs_mul (hz : SphereZero γ.cr) {i : γ.dom.PieceIdx} (hi : i ≠ sphereIdx h) :
    Nat.card {j // ∃ hj : j ≠ sphereIdx h, (buildingClass δ (comp h ht j) : BldSpace δ) = buildingClass δ (comp h ht i) ∧ (buildingClass δ (rest h ht j hj) : BldSpace δ) = buildingClass δ (rest h ht i hi)} *
        (Nat.card (Iso (comp h ht i) (comp h ht i)) * Nat.card (Iso (rest h ht i hi) (rest h ht i hi))) = Nat.card (Iso γ γ) * Nat.card (Iso (Building.sph h ht) (Building.sph h ht)) := by
  obtain ⟨l, hl⟩ := exists_hasLevel h ht hz
  have e : Nat.card {j // ∃ hj : j ≠ sphereIdx h, (buildingClass δ (comp h ht j) : BldSpace δ) = buildingClass δ (comp h ht i) ∧ (buildingClass δ (rest h ht j hj) : BldSpace δ) = buildingClass δ (rest h ht i hi)} = Nat.card {j // Nonempty (IsoAt (β := γ) (β' := γ) i j)} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun j => ⟨fun ⟨hj, e0, e1⟩ => (buildingClass_eq_of_pair h ht h ht hl hl hi hj e0.symm e1.symm).2, fun ⟨g⟩ => ?_⟩)
    have hj : j ≠ sphereIdx h := by
      obtain ⟨x, hx⟩ := γ.exists_pieceOf i
      have h1 : γ.dom.pieceOf (g.1.φ.φ x) = j := g.2.subset ⟨x, hx, rfl⟩
      exact fun h2 => hi (hx.symm.trans ((pieceOf_iso_eq_sphereIdx h h g.1 x).1 (h1.trans h2)))
    obtain ⟨⟨f0⟩, ⟨f1⟩⟩ := IsoAt.nonempty h ht h ht hi hj g
    exact ⟨hj, buildingClass_eq.2 ⟨f0.symm⟩, buildingClass_eq.2 ⟨f1.symm⟩⟩
  rw [e, ← card_isoAt_mul h ht h ht i i hi hi hl hl, ← mul_assoc, card_orbit]

/-- The same for the weights `1/#Aut`. -/
theorem card_pairs_mul_wt (hz : SphereZero γ.cr) {i : γ.dom.PieceIdx} (hi : i ≠ sphereIdx h) :
    (Nat.card {j // ∃ hj : j ≠ sphereIdx h, (buildingClass δ (comp h ht j) : BldSpace δ) = buildingClass δ (comp h ht i) ∧ (buildingClass δ (rest h ht j hj) : BldSpace δ) = buildingClass δ (rest h ht i hi)} : ℚ) * wt γ * wt (Building.sph h ht) = wt (comp h ht i) * wt (rest h ht i hi) := by
  have h1 := card_pairs_mul h ht hz hi
  rw [← mul_assoc] at h1
  have pos : ∀ α : Building H 3 (δ.δ 0).δ, (Nat.card (Iso α α) : ℚ) ≠ 0 := fun α => Nat.cast_ne_zero.2 (card_aut_pos le_rfl (δ.δ 0).pos (δ.δ 0).lt α).ne'
  have h2 := pos γ
  have h3 := pos (Building.sph h ht)
  have h4 := pos (comp h ht i)
  have h5 := pos (rest h ht i hi)
  unfold wt
  field_simp
  exact_mod_cast h1

end SFT
