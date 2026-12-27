import SFT.Hamiltonian.RigidCount
import SFT.Building.StackCut
import SFT.Perturbation.InductionClasses
import SFT.Building.BuildingConvergeFamily

/-!
# The part of the admissible classes

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12, 15, 16.

The orientation of `∂̄` at a building depends on a numbering of the punctures and on the markers. It does not depend on them (up to the order of the word of the ends) if the building is connected, if all orbits at the free punctures are good, and if no odd orbit is
repeated at one sign. This file describes the part of the space of buildings where this holds.

* `OddOnce par s`: no odd orbit occurs twice in `s`. **`AdmissibleType par τ`**, `Building.IsAdmissible`: the condition on the type; `isAdmissible_iso`: it is invariant under isomorphisms.
* **`admissiblePart δ par`**: the points of the orbit space with an admissible type. **`isClopen_admissiblePart`**: it is open and closed, for every polyfold structure on the buildings; `unif_mem_admissiblePart`: a uniformizer lies in it or does not meet it.
* `isClopen_classes`: the same for the points with a class (type and area) in a given set; `classSet_subset_admissiblePart`, `admissiblePart_eq`: the part is the union of the sets of the admissible classes.

Neither the category of buildings nor the bundle is restricted to this part. A perturbation is restricted by the factor `1_V`, `V` the preimage of the part in a model (`OpenSupport.lean`).

**At an interface.** Let `α` be admissible with at least two floors, cut at the interface `m`.
* `labels_neg_lower`, `labels_pos_upper`: the free negative ends of the lower part and the free positive ends of the upper part are those of `α`; `labels_iface`: the other ends of the two parts are the ends at the interface, with the same orbits.
* **`IsAdmissible.parts`**: so these free ends are good and no odd orbit is repeated among them. **Nothing follows for the orbits at the interface**: they may be bad, or odd and repeated. `isAdmissible_parts_iff`: if the parts are connected, they are admissible exactly if the orbits at the interface satisfy the conditions.
* **`IsAdmissible.join`**, **`isAdmissible_low_iff`**, **`isAdmissible_upp_iff`**: the same for the building `join M` of two curves `v`, `u` along a partial matching `M`: the free ends which remain are admissible, and `v` and `u` are admissible exactly if the orbits in `M` satisfy the conditions.

The contributions of the buildings with bad or repeated orbits at the interface to the boundary of a one-dimensional space of solutions add up to zero; this is a statement on the signed count (rotation of the marker, exchange of the punctures), and not on this part of the space.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. The condition on the type -/

open Classical in
/-- No odd orbit occurs twice. -/
def OddOnce (par : orbits H → ZMod 2) (s : Multiset (OrbitsStar H)) : Prop := ∀ P : orbits H, par P = 1 → s.count (some P) ≤ 1

/-- The condition on the free ends of one sign: the orbits are good and no odd orbit is repeated. -/
def GoodEnds (par : orbits H → ZMod 2) (s : Multiset (OrbitsStar H)) : Prop := AllGood s ∧ OddOnce par s

theorem GoodEnds.mono {par : orbits H → ZMod 2} {s t : Multiset (OrbitsStar H)} (h : GoodEnds par t) (hs : s ≤ t) : GoodEnds par s := by
  classical
  exact ⟨fun o ho => h.1 o (Multiset.mem_of_le hs ho), fun P hP => (Multiset.count_le_of_le _ hs).trans (h.2 P hP)⟩

/-- **The admissible types**: one genus (the building is connected), and at each sign the orbits at the free punctures are good and no odd orbit is repeated. -/
def AdmissibleType (par : orbits H → ZMod 2) (τ : Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H)) : Prop :=
  Multiset.card τ.1 = 1 ∧ GoodEnds par τ.2.2.1 ∧ GoodEnds par τ.2.2.2

namespace Building

variable {k : ℕ} {δ : OrbitsStar H → ℝ} (par : orbits H → ZMod 2)

/-- A building is admissible if its type is admissible. -/
def IsAdmissible (α : Building H k δ) : Prop := AdmissibleType par α.type

variable {par}

theorem IsAdmissible.isConn {α : Building H k δ} (h : α.IsAdmissible par) : α.cls.IsConn := h.1

theorem isAdmissible_iso [T2Space Q] {α β : Building H k δ} (f : Iso α β) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) : β.IsAdmissible par ↔ α.IsAdmissible par := by
  rw [IsAdmissible, IsAdmissible, type_iso f hk hδ hδ']

/-! ## 2. At an interface -/

section Cut

variable [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) {m : ℕ} (α : WithIface H k δ m)
include hδ'

theorem inv_eq_cut : α.1.inv = (lower hk hδ α).inv.comp (upper hk hδ α).inv := (inv_iso (stackCutIso hk hδ α) hk hδ hδ').trans (inv_stack hk hδ _)

/-- **The free negative ends of the lower part are those of the building.** -/
theorem labels_neg_lower : (lower hk hδ α).type.2.2.1 = α.1.type.2.2.1 := (congrArg (fun t => t.2.1) (inv_eq_cut hk hδ hδ' α)).symm

/-- **The free positive ends of the upper part are those of the building.** -/
theorem labels_pos_upper : (upper hk hδ α).type.2.2.2 = α.1.type.2.2.2 := (congrArg (fun t => t.2.2) (inv_eq_cut hk hδ hδ' α)).symm

omit hδ' in
/-- **The ends at the interface** have the same orbits on both sides. -/
theorem labels_iface : (lower hk hδ α).type.2.2.2 = (upper hk hδ α).type.2.2.1 := by
  have M := cutMatching hk hδ α
  change labels _ _ = labels _ _
  have h1 := labels_univ_comp (g := fun z : (lower hk hδ α).data.pos => z.1) Subtype.val_injective (lower hk hδ α).data.orbit
  have h2 := labels_univ_comp (g := fun z : (lower hk hδ α).data.pos => (M.e z).1) (fun z z' h => M.e.injective (Subtype.ext h)) (upper hk hδ α).data.orbit
  rw [show range (fun z : (lower hk hδ α).data.pos => z.1) = (lower hk hδ α).data.pos from Subtype.range_val] at h1
  rw [show range (fun z : (lower hk hδ α).data.pos => (M.e z).1) = (upper hk hδ α).data.neg from (M.e.surjective.range_comp Subtype.val).trans Subtype.range_val] at h2
  exact h1.symm.trans ((congrArg (labels univ) (funext fun z => M.orbit z)).trans h2)

/-- **The two parts of an admissible building have admissible free ends**: the negative ends of the lower part and the positive ends of the upper part. Nothing is said on the orbits at the interface. -/
theorem IsAdmissible.parts (h : α.1.IsAdmissible par) : GoodEnds par (lower hk hδ α).type.2.2.1 ∧ GoodEnds par (upper hk hδ α).type.2.2.2 := by
  rw [labels_neg_lower hk hδ hδ' α, labels_pos_upper hk hδ hδ' α]
  exact h.2

/-- **When the parts are admissible**: if both parts are connected, this is a condition on the orbits at the interface only. -/
theorem IsAdmissible.isAdmissible_parts_iff (h : α.1.IsAdmissible par) (h1 : (lower hk hδ α).cls.IsConn) (h2 : (upper hk hδ α).cls.IsConn) :
    (lower hk hδ α).IsAdmissible par ∧ (upper hk hδ α).IsAdmissible par ↔ GoodEnds par (lower hk hδ α).type.2.2.2 := by
  obtain ⟨h3, h4⟩ := h.parts hk hδ hδ' α
  exact ⟨fun h5 => h5.1.2.2, fun h5 => ⟨⟨h1, h3, h5⟩, h2, by rw [← labels_iface hk hδ α]; exact h5, h4⟩⟩

end Cut

section Join

variable [T2Space Q] [CompactSpace Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) {v u : Building H k δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u)

/-- **The free ends of `v` and `u` which are not matched are admissible if `join M` is admissible.** -/
theorem IsAdmissible.join (h : (join hk hδ hδ' hv hu M).IsAdmissible par) :
    GoodEnds par v.type.2.2.1 ∧ GoodEnds par M.lowOrbits ∧ GoodEnds par u.type.2.2.2 ∧ GoodEnds par M.uppOrbits := by
  obtain ⟨-, h1, h2⟩ := h
  have e := inv_join hk hδ hδ' hv hu M
  have e1 : (Building.join hk hδ hδ' hv hu M).type.2.2.1 = v.type.2.2.1 + M.lowOrbits := congrArg (fun t => t.2.1) e
  have e2 : (Building.join hk hδ hδ' hv hu M).type.2.2.2 = u.type.2.2.2 + M.uppOrbits := congrArg (fun t => t.2.2) e
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1.mono (Multiset.le_add_right _ _), h1.mono (Multiset.le_add_left _ _), h2.mono (Multiset.le_add_right _ _), h2.mono (Multiset.le_add_left _ _)⟩

/-- **When the lower curve is admissible**: `join M` admissible, `v` connected; then `v` is admissible if and only if the orbits at its positive ends, the matched ones included, satisfy the condition. -/
theorem IsAdmissible.isAdmissible_low_iff (h : (Building.join hk hδ hδ' hv hu M).IsAdmissible par) (cv : v.cls.IsConn) : v.IsAdmissible par ↔ GoodEnds par (M.orbits + M.uppOrbits) := by
  rw [← show v.type.2.2.2 = _ from M.labels_pos]
  exact ⟨fun h1 => h1.2.2, fun h1 => ⟨cv, (h.join hk hδ hδ' hv hu M).1, h1⟩⟩

/-- **When the upper curve is admissible.** -/
theorem IsAdmissible.isAdmissible_upp_iff (h : (Building.join hk hδ hδ' hv hu M).IsAdmissible par) (cu : u.cls.IsConn) : u.IsAdmissible par ↔ GoodEnds par (M.orbits + M.lowOrbits) := by
  rw [← show u.type.2.2.1 = _ from M.labels_neg]
  exact ⟨fun h1 => h1.2.1, fun h1 => ⟨cu, h1, (h.join hk hδ hδ' hv hu M).2.2.1⟩⟩

end Join

end Building

/-! ## 3. The part of the orbit space -/

variable [T2Space Q] {J : H.CompatibleJ} {δ : WeightSequence J}

variable (δ) in
/-- **The part `S_a` of the admissible buildings.** -/
def admissiblePart (par : orbits H → ZMod 2) : Set (buildings δ).toGroupoidStr.OrbitSpace := {z | AdmissibleType par (buildingType δ z)}

variable {par : orbits H → ZMod 2}

theorem π_mem_admissiblePart (a : (buildings δ).Obj) : (buildings δ).toGroupoidStr.π a ∈ admissiblePart δ par ↔ a.1.IsAdmissible par := Iff.rfl

theorem buildingClass_mem_admissiblePart (α : Building H 3 (δ.δ 0).δ) : buildingClass δ α ∈ admissiblePart δ par ↔ α.IsAdmissible par := Iff.rfl

/-- The condition is invariant under isomorphisms: a morphism does not leave the part. -/
theorem isAdmissible_of_mor {a b : (buildings δ).Obj} (h : (buildings δ).toGroupoidStr.π a = (buildings δ).toGroupoidStr.π b) : a.1.IsAdmissible par ↔ b.1.IsAdmissible par := by
  rw [← π_mem_admissiblePart, h, π_mem_admissiblePart]

section Topology

variable {𝒞 : ChartData δ → Prop} {CS : CSPred (buildingUniformizers δ 𝒞)} (D : PolyfoldData (buildingUniformizers δ 𝒞) CS)

/-- **`S_a` is open and closed** in the space of stable buildings. -/
theorem isClopen_admissiblePart (par : orbits H → ZMod 2) : @IsClopen _ (orbitTop D.compatible D.cover) (admissiblePart δ par) := by
  let := orbitTop D.compatible D.cover
  have h := isLocallyConstant_buildingType D
  exact ⟨⟨h {τ | AdmissibleType par τ}ᶜ⟩, h {τ | AdmissibleType par τ}⟩

/-- **A uniformizer lies in `S_a` or does not meet it.** -/
theorem unif_mem_admissiblePart (Ψ : (buildingUniformizers δ 𝒞).Unif) (q q' : Ψ.1.O) : (buildings δ).π (Ψ.1.obj q) ∈ admissiblePart δ par ↔ (buildings δ).π (Ψ.1.obj q') ∈ admissiblePart δ par := by
  change AdmissibleType par _ ↔ AdmissibleType par _
  rw [buildingType_eq Ψ q q']

end Topology

/-! ## 4. The classes -/

section Classes

variable [CompactSpace Q]

/-- **The points with a class in the set `A` form an open and closed set.** A class is a type and an area. -/
theorem isClopen_classes (A : Set (BClass H)) : IsClopen (⋃ a ∈ A, classSet δ a) := by
  refine ⟨⟨?_⟩, isOpen_classSet_mem A⟩
  convert isOpen_classSet_mem (δ := δ) Aᶜ using 1
  ext z
  obtain ⟨α, rfl⟩ := Quotient.exists_rep z
  have key : ∀ b : BClass H, Quotient.mk _ α ∈ classSet δ b ↔ α.1.cls = b := fun b => π_mem_classSet (a := b) α
  simp only [mem_compl_iff, mem_iUnion₂, key, exists_prop, exists_eq_right']

/-- A class is admissible if its type is admissible. -/
def BClass.IsAdmissible (par : orbits H → ZMod 2) (a : BClass H) : Prop := AdmissibleType par a.1

/-- **The set of a class lies in `S_a` if the class is admissible**, and does not meet it otherwise. -/
theorem classSet_subset_admissiblePart {a : BClass H} (h : a.IsAdmissible par) : classSet δ a ⊆ admissiblePart δ par := by
  rintro _ ⟨α, rfl, rfl⟩
  exact h

theorem disjoint_classSet_admissiblePart {a : BClass H} (h : ¬ a.IsAdmissible par) : Disjoint (classSet δ a) (admissiblePart δ par) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨α, rfl, rfl⟩ h1
  exact h h1

/-- `S_a` is the union of the sets of the admissible classes. -/
theorem admissiblePart_eq : admissiblePart δ par = ⋃ a ∈ {a : BClass H | a.IsAdmissible par}, classSet δ a := by
  ext z
  obtain ⟨α, rfl⟩ := Quotient.exists_rep z
  refine ⟨fun h => mem_iUnion₂.2 ⟨α.1.cls, h, α, rfl, rfl⟩, fun h => ?_⟩
  obtain ⟨a, ha, hz⟩ := mem_iUnion₂.1 h
  exact classSet_subset_admissiblePart ha hz

end Classes

end SFT
