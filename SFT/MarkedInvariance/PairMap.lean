import SFT.MarkedInvariance.LocalStruct
import SFT.MarkedInvariance.MultiMap

/-!
# The map from the unions to the values and the pairs of parts

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3.

Let `a` be a class. For a solution `z = b ⊔ c` in the class `a` with one floor let `q(z)` be the value of the constant sphere `c`, and `z°` the building with the constant value `q₀` on `c`.

* `PerturbationOver.measurableSet_interiorSet`: the set of these solutions is a Borel set.
* `markValue`: the value `q(z)`. `continuous_markValue`: it is continuous on this set.
* **`pairMap`**: `z ↦ {(q(z), [b_i ⊔ c]°, [(b ∖ b_i) ⊔ c]°)}_i`, and the empty family outside this set.
* **`measurable_countIn_pairMap`**: the number of the values in a measurable set is a measurable function of `z`.
* `countIn_pairMap_prod`, `card_pairMap`: this number for a product of sets, and the number of all values.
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

/-! ## 1. The solutions with one floor -/

/-- **The solutions with one floor in one class are a Borel set.** -/
theorem PerturbationOver.measurableSet_interiorSet (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (a : BClass H) : MeasurableSet[borel (BldSpace δ)] (interiorSet 𝒰 Λ a) := by
  let _ : MeasurableSpace (BldSpace δ) := borel _
  have e : interiorSet 𝒰 Λ a = ⋃ m : ℕ, interiorIndex R 𝒰 Λ a m := by
    refine Subset.antisymm ?_ (iUnion_subset fun m => interiorIndex_subset hn hR)
    rintro _ ⟨α, rfl, ht, rfl, hα⟩
    obtain ⟨p, hp⟩ := h.exists_dim hn hR hα
    obtain ⟨x, hx⟩ := h.exists_level_obj hn hR hα
    refine mem_iUnion.2 ⟨p, ⟨_, ⟨_, ⟨h.mem_indexClassPart_of_solution hn hR hα hp hx, h.modelTheta_pos hn hR hα hx⟩, rfl⟩, hx⟩, ?_⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, hy'⟩
    have h1 : R.S.A.X.PObj.degIndex y = α.data.top := degIndex_eq_top hy'
    have h2 : 1 ≤ R.S.A.X.PObj.degIndex y := hy
    omega
  rw [e]
  exact MeasurableSet.iUnion fun m => h.measurableSet_interiorIndex hn hR

/-! ## 2. The value of the sphere -/

open Classical in
/-- The value of the marked sphere, if it is constant. -/
def markValue (q₀ : Q) (z : BldSpace δ) : Q := if h : ∃ q, setSphereClass z q = z then h.choose else q₀

theorem setSphereClass_markValue (q₀ : Q) {z : BldSpace δ} {q : Q} (h : setSphereClass z q = z) : setSphereClass z (markValue q₀ z) = z := by
  have h1 : ∃ q, setSphereClass z q = z := ⟨q, h⟩
  unfold markValue
  rw [dif_pos h1]; exact h1.choose_spec

theorem markValue_eq (q₀ : Q) {z : BldSpace δ} (hz : z ∈ markedSet δ) {q : Q} (h : setSphereClass z q = z) : markValue q₀ z = q := fix_unique hz (setSphereClass_markValue q₀ h) h

theorem mem_fixSet_iff_markValue (q₀ : Q) {z : BldSpace δ} (hz : z ∈ fixSet δ univ) (V : Set Q) : z ∈ fixSet δ V ↔ markValue q₀ z ∈ V := by
  obtain ⟨h1, q, -, h2⟩ := hz
  constructor
  · rintro ⟨-, q', h3, h4⟩
    rwa [markValue_eq q₀ h1 h4]
  · exact fun h3 => ⟨h1, _, h3, setSphereClass_markValue q₀ h2⟩

variable (hs : 𝒰 ⊆ markedSet δ) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr)

include hs hz in
theorem interiorSet_subset_fixSet (a : BClass H) : interiorSet 𝒰 Λ a ⊆ fixSet δ univ := by
  rintro _ ⟨α, rfl, -, -, hα⟩
  obtain ⟨q, hq⟩ := exists_markValue hs hz hα
  exact ⟨hs hα.1, q, mem_univ _, setSphereClass_self (mem_markedSet.1 (hs hα.1)) (hz α hα) hq⟩

include hs hz in
/-- **The value of the sphere is continuous on the solutions.** -/
theorem continuous_markValue (q₀ : Q) (a : BClass H) : Continuous fun z : interiorSet 𝒰 Λ a => markValue q₀ z.1 := by
  refine continuous_iff_isClosed.2 fun V hV => ?_
  have e : (fun z : interiorSet 𝒰 Λ a => markValue q₀ z.1) ⁻¹' V = Subtype.val ⁻¹' fixSet δ V := ext fun z => (mem_fixSet_iff_markValue q₀ (interiorSet_subset_fixSet hs hz a z.2) V).symm
  rw [e]
  exact (isClosed_fixSet hV).preimage continuous_subtype_val

/-! ## 3. The pairs -/

/-- The value and the two parts, for one pair. -/
def pairVal (q₀ : Q) (z : BldSpace δ) (p : BldSpace δ × BldSpace δ) : Q × BldSpace δ × BldSpace δ := (markValue q₀ z, setSphereClass p.1 q₀, setSphereClass p.2 q₀)

open Classical in
/-- **The values and the pairs of parts** `(q(z), [b_i ⊔ c]°, [(b ∖ b_i) ⊔ c]°)` of the solutions with one floor in the class `a`. -/
def pairMap (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (a : BClass H) (q₀ : Q) (z : BldSpace δ) : Multiset (Q × BldSpace δ × BldSpace δ) :=
  if z ∈ interiorSet 𝒰 Λ a then (classPairs z).map (pairVal q₀ z) else 0

theorem pairMap_of_mem {a : BClass H} (q₀ : Q) {z : BldSpace δ} (h : z ∈ interiorSet 𝒰 Λ a) : pairMap 𝒰 Λ a q₀ z = (classPairs z).map (pairVal q₀ z) := if_pos h

theorem pairMap_of_notMem {a : BClass H} (q₀ : Q) {z : BldSpace δ} (h : z ∉ interiorSet 𝒰 Λ a) : pairMap 𝒰 Λ a q₀ z = 0 := if_neg h

/-- A function which vanishes outside a Borel set has a measurable number of values if this holds on the set. -/
theorem measurable_countIn_of_subtype {X Y : Type*} [MeasurableSpace X] {m : X → Multiset Y} {X₁ : Set X} (hX : MeasurableSet X₁) (h0 : ∀ x ∉ X₁, m x = 0) (Z : Set Y) (h : Measurable (countIn (fun x : X₁ => m x.1) Z)) : Measurable (countIn m Z) := by
  classical
  have e : countIn m Z = fun x => if hx : x ∈ X₁ then countIn (fun x : X₁ => m x.1) Z ⟨x, hx⟩ else 0 := funext fun x => by
    by_cases hx : x ∈ X₁
    · rw [dif_pos hx]; rfl
    · rw [dif_neg hx]; unfold countIn; rw [h0 x hx]; rfl
  rw [e]
  exact Measurable.dite (f := fun x : X₁ => countIn (fun x : X₁ => m x.1) Z x) (g := fun _ : (X₁ᶜ : Set X) => 0) h measurable_const hX

variable (h : PerturbationOver R 𝒰 Λ) (hn) (hR)

include hs in
/-- The parts are buildings with a marked sphere. -/
theorem mem_markedSet_of_mem_partPairs {γ : Building H 3 (δ.δ 0).δ} (hm : γ.IsMarked) (ht : γ.data.top = 0) {p : BldSpace δ × BldSpace δ} (hp : p ∈ γ.partPairs) : p.1 ∈ markedSet δ ∧ p.2 ∈ markedSet δ := by
  obtain ⟨i, hi, rfl⟩ := (mem_partPairs_iff hm ht).1 hp
  exact ⟨mem_markedSet.2 (comp_isMarked hm ht i), mem_markedSet.2 (rest_isMarked hm ht i hi)⟩

include h hn hR hs hz in
/-- **The map is continuous on the solutions**, as a map with several values. -/
theorem isContMultiAt_pairMap (q₀ : Q) (a : BClass H) (z : interiorSet 𝒰 Λ a) : IsContMultiAt (fun z : interiorSet 𝒰 Λ a => pairMap 𝒰 Λ a q₀ z.1) z := by
  have e : (fun z : interiorSet 𝒰 Λ a => pairMap 𝒰 Λ a q₀ z.1) = fun z : interiorSet 𝒰 Λ a => (classPairs z.1).map (pairVal q₀ z.1) := funext fun z => pairMap_of_mem q₀ z.2
  rw [e]
  obtain ⟨_, α, rfl, ht, rfl, hα⟩ := z
  have hm := mem_markedSet.1 (hs hα.1)
  obtain ⟨x, hx⟩ := h.exists_level_obj hn hR hα
  have hxs := (h.exists_level hR (isTameFredholm_rep hn hR).1 hα hx).choose_spec.2.1
  have h1 : IsContMultiAt (fun z : interiorSet 𝒰 Λ α.cls => classPairs z.1) ⟨buildingClass δ α, α, rfl, ht, rfl, hα⟩ :=
    IsContMultiAt.comp (g := fun z : interiorSet 𝒰 Λ α.cls => z.1) (isContMultiAt_partPairs hxs hx ht (hm.not_isTrivialCyl le_rfl (δ.δ 0).pos ht) (spheres_nonempty hm)) continuous_subtype_val.continuousAt
  refine h1.map (G := fun z => pairVal q₀ z.1) fun p hp => ?_
  have h2 : p ∈ α.partPairs := (congrArg (p ∈ ·) (classPairs_buildingClass α)).mp hp
  obtain ⟨m1, m2⟩ := mem_markedSet_of_mem_partPairs hs hm ht h2
  have c1 : Continuous fun y : interiorSet 𝒰 Λ α.cls × (BldSpace δ × BldSpace δ) => markValue q₀ y.1.1 := (continuous_markValue hs hz q₀ α.cls).comp continuous_fst
  refine ContinuousAt.prodMk c1.continuousAt (ContinuousAt.prodMk ?_ ?_)
  · exact ContinuousAt.comp (x := ((⟨buildingClass δ α, α, rfl, ht, rfl, hα⟩ : interiorSet 𝒰 Λ α.cls), p)) (g := fun y : BldSpace δ => setSphereClass y q₀) (f := fun y : interiorSet 𝒰 Λ α.cls × (BldSpace δ × BldSpace δ) => y.2.1) (continuousAt_setSphereClass_left m1 q₀) (continuous_fst.comp continuous_snd).continuousAt
  · exact ContinuousAt.comp (x := ((⟨buildingClass δ α, α, rfl, ht, rfl, hα⟩ : interiorSet 𝒰 Λ α.cls), p)) (g := fun y : BldSpace δ => setSphereClass y q₀) (f := fun y : interiorSet 𝒰 Λ α.cls × (BldSpace δ × BldSpace δ) => y.2.2) (continuousAt_setSphereClass_left m2 q₀) (continuous_snd.comp continuous_snd).continuousAt

include h hn hR hs hz in
/-- **The number of the values in a measurable set is measurable.** -/
theorem measurable_countIn_pairMap (q₀ : Q) (a : BClass H) {Z : Set (Q × BldSpace δ × BldSpace δ)} (hZ : @MeasurableSet _ (@Prod.instMeasurableSpace _ _ (borel Q) (@Prod.instMeasurableSpace _ _ (borel (BldSpace δ)) (borel (BldSpace δ)))) Z) :
    @Measurable _ _ (borel (BldSpace δ)) _ (countIn (pairMap 𝒰 Λ a q₀) Z) := by
  let _ : MeasurableSpace (BldSpace δ) := borel _
  have : BorelSpace (BldSpace δ) := ⟨rfl⟩
  let _ : MeasurableSpace Q := borel _
  have : BorelSpace Q := ⟨rfl⟩
  refine measurable_countIn_of_subtype (h.measurableSet_interiorSet hn hR a) (fun z hz => pairMap_of_notMem q₀ hz) Z ?_
  exact measurable_countIn (X₀ := univ) (fun x hx => absurd (mem_univ x) hx) (fun x _ => isContMultiAt_pairMap hn hR hs hz h q₀ a x) hZ

theorem countIn_map {ι Y : Type*} (s : Multiset ι) (f : ι → Y) (Z : Set Y) : @Multiset.countP _ (· ∈ Z) (fun _ => Classical.propDecidable _) (s.map f) = @Multiset.countP _ (fun a => f a ∈ Z) (fun _ => Classical.propDecidable _) s :=
  (@Multiset.countP_map _ _ f s (· ∈ Z) (fun _ => Classical.propDecidable _)).trans (@Multiset.countP_eq_card_filter _ (fun a => f a ∈ Z) (fun _ => Classical.propDecidable _) s).symm

/-- The number of the pairs of `z` with `[b_i ⊔ c]° ∈ K` and `[(b ∖ b_i) ⊔ c]° ∈ K'`. -/
def pairNum (q₀ : Q) (K K' : Set (BldSpace δ)) (z : BldSpace δ) : ℕ := @Multiset.countP _ (fun p : BldSpace δ × BldSpace δ => setSphereClass p.1 q₀ ∈ K ∧ setSphereClass p.2 q₀ ∈ K') (fun _ => Classical.propDecidable _) (classPairs z)

/-- The number for a product of sets. -/
theorem countIn_pairMap_prod {a : BClass H} (q₀ : Q) {z : BldSpace δ} (h : z ∈ interiorSet 𝒰 Λ a) (V : Set Q) (K K' : Set (BldSpace δ)) :
    countIn (pairMap 𝒰 Λ a q₀) (V ×ˢ K ×ˢ K') z = open Classical in if markValue q₀ z ∈ V then pairNum q₀ K K' z else 0 := by
  unfold countIn
  rw [pairMap_of_mem q₀ h, countIn_map]
  split_ifs with hV
  · exact @Multiset.countP_congr _ _ _ rfl _ _ (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _) fun p _ => propext ⟨fun h1 => h1.2, fun h1 => ⟨hV, h1⟩⟩
  · exact (@Multiset.countP_eq_zero _ _ (fun _ => Classical.propDecidable _) _).2 fun p _ h1 => hV h1.1

include hs in
/-- The number of all values is the number of the components of `b`. -/
theorem card_pairMap {a : BClass H} (q₀ : Q) {z : BldSpace δ} (h : z ∈ interiorSet 𝒰 Λ a) : (pairMap 𝒰 Λ a q₀ z).card = a.partsOff := by
  rw [pairMap_of_mem q₀ h, Multiset.card_map]
  obtain ⟨α, rfl, ht, rfl, hα⟩ := h
  have hm := mem_markedSet.1 (hs hα.1)
  rw [classPairs_buildingClass, partPairs, Multiset.card_map]
  change α.nonSpheres.card = _
  classical
  let _ : Fintype α.dom.PieceIdx := Fintype.ofFinite _
  have e : α.nonSpheres = Finset.univ.erase (sphereIdx hm) := Finset.ext fun i => by rw [mem_nonSpheres_iff hm, Finset.mem_erase]; simp
  rw [e, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  unfold BClass.partsOff
  rw [← card_pieceIdx, Nat.card_eq_fintype_card]

end SFT
