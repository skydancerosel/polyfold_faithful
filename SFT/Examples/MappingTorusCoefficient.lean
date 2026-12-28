import SFT.Examples.MappingTorusHomology
import SFT.Examples.MappingTorusIndexNumber
import SFT.Invariance.ThreePointClass
import SFT.Invariance.ZeroClassCount

/-!
# Coefficients of the Hamiltonian for the mapping torus of a hyperbolic matrix

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 to 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 to 18.

Let `Q_A` be the mapping torus of a hyperbolic matrix `A ∈ SL(2, ℤ)` with trace `> 2`. The statements have the hypothesis `UnstableAreaGE δ 1`: in the holomorphic buildings the unstable components which are not trivial cylinders have area `≥ 1`.

* **`EigenBasis.hamiltonian_eq`**: the coefficients of the Hamiltonians of two perturbations agree at each monomial with `ν = 1` (more generally `ν ≤ 1`) and area `< 1`.
* `threeEnds`: the classes of connected curves of genus `0` with three ends, without marked points, with area in `(0, 1)`. **`EigenBasis.exists_perturbationData_zero`**: there is a perturbation which is zero on all these classes.
* **`EigenBasis.hamiltonian_apply_eq_or`**: let `α` be a holomorphic building of a class in `threeEnds` such that the lower ends lie over different orbits, and also the upper ends, and such that each holomorphic building of this class is isomorphic to `α`. Then for every perturbation the coefficient of the Hamiltonian at the monomial of `α` is `1 / #Aut α` or `-1 / #Aut α`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff NNRat NNReal MatrixGroups
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation SFT.Orientation StrongPolyfoldBundle

/-- **The classes of connected curves of genus `0` with three ends**, without marked points, with area in `(0, 1)`. -/
def threeEnds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} (H : StableHamiltonian E Q n) : Set (BClass H) :=
  {a | a.1.1 = {0} ∧ a.1.2.1 = 0 ∧ Multiset.card a.1.2.2.1 + Multiset.card a.1.2.2.2 = 3 ∧ 0 < a.2 ∧ a.2 < 1}

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {a : BClass H}

theorem isConn_of_mem_threeEnds (ha : a ∈ threeEnds H) : a.IsConn := by rw [BClass.IsConn, ha.1]; exact Multiset.card_singleton _

theorem euler_of_mem_threeEnds (ha : a ∈ threeEnds H) : a.inv.1.2.1 = -1 := by
  obtain ⟨h1, -, h3, -⟩ := ha
  change (a.1.1.map fun g => 2 - 2 * g).sum - (Multiset.card a.1.2.2.1 : ℤ) - Multiset.card a.1.2.2.2 = -1
  rw [h1, Multiset.map_singleton, Multiset.sum_singleton]
  omega

/-- The exponents of a multiset of different orbits are at most `1`. -/
theorem le_one_of_nodup_ends {q : Good H →₀ ℕ} (h : (ends q).Nodup) (g : Good H) : q g ≤ 1 := by
  classical
  have h1 : (Finsupp.toMultiset q).Nodup := Multiset.Nodup.of_map _ h
  rw [← Finsupp.count_toMultiset]
  exact Multiset.nodup_iff_count_le_one.1 h1 g

variable [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J} {α : Building H 3 (δ.δ 0).δ}

/-- The monomial of a building does not contain a variable twice, if the lower ends lie over different orbits, and also the upper ends. -/
theorem isReduced_of_nodup (hN : α.inv.2.1.Nodup) (hP : α.inv.2.2.Nodup) {m : Weyl.Mon (Good H)} (hm : monInv m = α.inv) (V : Weyl.Vars (Good H)) : m.IsReduced V := by
  have h1 : ends m.q = α.inv.2.1 := congrArg (fun t : Invariants H => t.2.1) hm
  have h2 : ends m.p = α.inv.2.2 := congrArg (fun t : Invariants H => t.2.2) hm
  exact fun g _ => ⟨le_one_of_nodup_ends (h1 ▸ hN) g, le_one_of_nodup_ends (h2 ▸ hP) g⟩

/-- The holomorphic buildings of these classes are spheres with three punctures. -/
theorem isThreePointSphere_of_mem_threeEnds (hC : UnstableAreaGE δ 1) (hα : α.IsHolomorphic) (ha : α.cls ∈ threeEnds H) : α.IsThreePointSphere ∧ α.data.mark = ∅ ∧ α.data.top = 0 ∧ ∀ x, α.data.area x ≠ 0 := by
  have h1 := euler_of_mem_threeEnds ha
  have hc := isConn_of_mem_threeEnds ha
  obtain ⟨-, h2, h3, h4, h5⟩ := ha
  rw [α.inv_cls] at h1
  have hB := α.isBuilding
  have hm : α.data.mark.ncard = 0 := h2
  have hmi : α.inv.1.2.2 = 0 := (congrArg ncard (inter_univ _)).trans hm
  have hN : Multiset.card α.cls.1.2.2.1 = α.data.neg.ncard := card_labels hB.finite_neg _
  have hP : Multiset.card α.cls.1.2.2.2 = α.data.pos.ncard := card_labels hB.finite_pos _
  have h6 : α.IsThreePointSphere := hC.isThreePointSphere hα h5 (by rw [h1, hmi]; norm_num) hc (by omega)
  refine ⟨h6, (ncard_eq_zero hB.finite_mark).1 hm, hC.top_eq_zero hα h5 (by rw [h1, hmi]; norm_num), fun x => ?_⟩
  have := h6.conn
  change α.data.partArea (connectedComponent x) ≠ 0
  rw [PreconnectedSpace.connectedComponent_eq_univ x]
  exact h4.ne'

end General

variable {A : SL(2, ℤ)}

namespace EigenBasis

variable (e : EigenBasis A) {δ : WeightSequence e.mappingTorusJ}

/-- **The terms with `ν ≤ 1` and area `< 1` of the Hamiltonian for `Q_A` do not depend on the perturbation**: `hamiltonian_eq_of_nu_le_one` for the mapping torus. -/
theorem hamiltonian_eq (hC : UnstableAreaGE δ 1) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
    (𝒟₀ 𝒟₁ : BClass (mappingTorusSH A) → ClassData δ) (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building (mappingTorusSH A) 3 (δ.δ 0).δ, Deco 𝔉.basePoint α)
    (S₀ : CountSigns R (unionU 𝒟₀) (unionΛ 𝒟₀) (czParity e.mappingTorusJ) 𝔉.basePoint) (S₁ : CountSigns R (unionU 𝒟₁) (unionΛ 𝒟₁) (czParity e.mappingTorusJ) 𝔉.basePoint) (e₀ : S₀.sgn = signOf (repOr le_rfl hR 𝔉)) (e₁ : S₁.sgn = signOf (repOr le_rfl hR 𝔉))
    {m : Weyl.Mon (Good (mappingTorusSH A))} (hν : m.nu ≤ 1) (hA : m.A < 1) :
    ((S₀.rigidCount (h₀.consistent le_rfl hR) le_rfl hR (isTameFredholm_rep le_rfl hR).1 (moduliCompact le_rfl δ) e.isNondegenerate (indOdd_czParity le_rfl hR)).hamiltonian e.isNondegenerate dec).1 m =
      ((S₁.rigidCount (h₁.consistent le_rfl hR) le_rfl hR (isTameFredholm_rep le_rfl hR).1 (moduliCompact le_rfl δ) e.isNondegenerate (indOdd_czParity le_rfl hR)).hamiltonian e.isNondegenerate dec).1 m :=
  hamiltonian_eq_of_nu_le_one le_rfl e.isNondegenerate hC R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 dec S₀ S₁ e₀ e₁ hν hA

set_option maxHeartbeats 1000000 in
/-- **There is a perturbation which is zero on the classes `threeEnds`**, the connected classes of genus `0` with three ends and area in `(0, 1)`. -/
theorem exists_perturbationData_zero (hC : UnstableAreaGE δ 1) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) :
    ∃ 𝒟 : BClass (mappingTorusSH A) → ClassData δ, PerturbationData R 𝒟 ∧ ∀ a ∈ threeEnds (mappingTorusSH A), a ∉ emptyClasses δ → (𝒟 a).Up = classSet δ a ∧ (𝒟 a).Λ = zeroForms δ := by
  have hF := (isTameFredholm_rep le_rfl hR).1
  refine SFT.exists_perturbationData_zero le_rfl (moduliCompact le_rfl δ) R hR (threeEnds _) (fun a ha => isConn_of_mem_threeEnds ha) (fun a ha => BClass.height_le_one hC ha.2.2.2.2 ?_) fun x hx a ha hxa => ?_
  · rw [euler_of_mem_threeEnds ha, ha.2.1]; norm_num
  · refine isInGeneralPositionAt_of_level hR hF (fun α hh hcls y hy => ?_) hx hxa
    obtain ⟨h3, hm, ht, harea⟩ := isThreePointSphere_of_mem_threeEnds hC hh (hcls ▸ ha)
    obtain ⟨x₀⟩ := h3.conn.toNonempty
    exact e.isInGeneralPositionAt_threePunctures hR h3 hm ht (hh.isLevel hR hF) hh (harea x₀) hy

/-- The index of the holomorphic buildings of these classes is `1`. -/
theorem hasInd_one (hC : UnstableAreaGE δ 1) {R : CRRep δ} (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {α : Building (mappingTorusSH A) 3 (δ.δ 0).δ} (hα : α.IsHolomorphic) (ha : α.cls ∈ threeEnds (mappingTorusSH A)) : HasInd R α 1 := by
  have hl := hα.isLevel hR (isTameFredholm_rep le_rfl hR).1
  have h3 := isThreePointSphere_of_mem_threeEnds hC hα ha
  exact (index_formula le_rfl hR).2 ⟨hl, e.hasIndexNumber_one h3.1 h3.2.1 hl⟩

/-- All ends lie over good orbits. -/
theorem endsGood (α : Building (mappingTorusSH A) 3 (δ.δ 0).δ) : EndsGood α := fun x hx => by
  obtain ⟨P, hP⟩ := α.isBuilding.exists_orbit (z := x) (hx.imp Or.inl Or.inl)
  exact ⟨⟨P, e.not_isBad P.2⟩, hP⟩

/-- A connected building without marked points has a monomial. -/
theorem exists_monInv_eq {bp : orbits (mappingTorusSH A) → MappingTorus A} (dec : ∀ α : Building (mappingTorusSH A) 3 (δ.δ 0).δ, Deco bp α) {α : Building (mappingTorusSH A) 3 (δ.δ 0).δ} (hm : α.data.mark = ∅) (hc : α.cls.IsConn) :
    ∃ m : Weyl.Mon (Good (mappingTorusSH A)), monInv m = α.inv := ⟨_, monInv_cnt hm hc (e.endsGood α) (dec α)⟩

set_option maxHeartbeats 1000000 in
/-- **The coefficient at the monomial of a sphere with three punctures.** Let `α` be a holomorphic building of a class in `threeEnds`, such that the lower ends lie over different orbits, and also the upper ends, and let each holomorphic building of this class be isomorphic to `α`. Then for every perturbation which comes from the induction, with the signs of the orientations `repOr`, the coefficient of the Hamiltonian at the monomial `m` of `α` is `1 / #Aut α` or `-1 / #Aut α`. -/
theorem hamiltonian_apply_eq_or (hC : UnstableAreaGE δ 1) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
    (𝒟 : BClass (mappingTorusSH A) → ClassData δ) (h : PerturbationData R 𝒟) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building (mappingTorusSH A) 3 (δ.δ 0).δ, Deco 𝔉.basePoint α)
    (S : CountSigns R (unionU 𝒟) (unionΛ 𝒟) (czParity e.mappingTorusJ) 𝔉.basePoint) (hS : S.sgn = signOf (repOr le_rfl hR 𝔉))
    {α : Building (mappingTorusSH A) 3 (δ.δ 0).δ} (hα : α.IsHolomorphic) (ha : α.cls ∈ threeEnds (mappingTorusSH A)) (hN : α.inv.2.1.Nodup) (hP : α.inv.2.2.Nodup)
    (hu : ∀ β : Building (mappingTorusSH A) 3 (δ.δ 0).δ, β.IsHolomorphic → β.cls = α.cls → Nonempty (Building.Iso α β)) {m : Weyl.Mon (Good (mappingTorusSH A))} (hm : monInv m = α.inv) :
    ((S.rigidCount (h.consistent le_rfl hR) le_rfl hR (isTameFredholm_rep le_rfl hR).1 (moduliCompact le_rfl δ) e.isNondegenerate (indOdd_czParity le_rfl hR)).hamiltonian e.isNondegenerate dec).1 m = wt α ∨
      ((S.rigidCount (h.consistent le_rfl hR) le_rfl hR (isTameFredholm_rep le_rfl hR).1 (moduliCompact le_rfl δ) e.isNondegenerate (indOdd_czParity le_rfl hR)).hamiltonian e.isNondegenerate dec).1 m = -wt α := by
  obtain ⟨𝒟₀, h₀, hz⟩ := e.exists_perturbationData_zero hC R hR
  exact SFT.hamiltonian_apply_eq_or hC le_rfl e.isNondegenerate hR h₀ h 𝔉 dec S hS hα (e.hasInd_one hC hR hα ha) (isThreePointSphere_of_mem_threeEnds hC hα ha).2.1 (isConn_of_mem_threeEnds ha) (e.endsGood α) (hz _ ha hα.cls_notMem).2 hu
    ((congrArg (fun t : Invariants (mappingTorusSH A) => t.1.2.1) α.inv_cls).symm.trans (euler_of_mem_threeEnds ha)) ha.2.2.2.2 hm (isReduced_of_nodup hN hP hm _)

end EigenBasis

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["hamiltonian_eq", "hamiltonian_apply_eq_or"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
