import SFT.Invariance.JoinSplitting
import SFT.Invariance.FloorBranches

/-!
# Perturbations over an open set of buildings, and buildings which split at their floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.5, 2.2 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 15, 16 and 18; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 9.1.2, 9.3.2, 9.3.6 and Theorem 15.4.1.

The solutions of a consistent perturbation, and the solutions of a perturbation with a marked sphere, are studied near a building with two floors by the same arguments. Two properties enter.

* **`PerturbationOver R 𝒰 Λ`**: `Λ` is an sc⁺-multisection over the open set `𝒰`, the solutions are in general position, and the solutions in every class are a compact set. A `ConsistentPerturbation` and a `MarkedPerturbation` have this property (`ConsistentPerturbation.over`, `MarkedPerturbation.over`).
  The solutions in a class with a given index are then a compact oriented branched suborbifold with boundary and corners; the statements which are used are proved here.
* **`SplitsAtFloors 𝒰 Λ α`**: for the buildings `γ` near `α` with the same number of floors, `γ` is a solution if and only if its trivial cylinders are holomorphic and its floors are solutions, and `Λ(γ, e)` is the product of the weights at the floors. The floors need not be connected, and the property is asserted at one building `α` only.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. Perturbations over an open set -/

/-- **A perturbation over the open set `𝒰` of buildings**: the conditions on `Λ` from which the solutions in a class are a compact branched suborbifold with boundary and corners. No condition relates the values of `Λ` at different buildings. -/
structure PerturbationOver (R : CRRep δ) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) : Prop where
  isOpen : IsOpen 𝒰
  /-- `Λ` is an sc⁺-multisection over `𝒰` -/
  multi : (scPlusGermClass R.S.A).IsOver (R.over 𝒰) (pullΛ R Λ)
  /-- in every class the set of solutions is compact -/
  compact : ∀ a : BClass H, IsCompact {z : BldSpace δ | ∃ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = z ∧ α.cls = a ∧ z ∈ 𝒰 ∧ 0 < Λ (formClass α α.cr)}
  /-- general position at the solutions -/
  generalPos : ∀ x, R.g x ∈ 𝒰 → 0 < pullΛ R Λ (R.F x) → IsInGeneralPositionAt R.F (pullΛ R Λ) x

theorem ConsistentPerturbation.over {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (h : ConsistentPerturbation R 𝒰 Λ) : PerturbationOver R 𝒰 Λ := ⟨h.isOpen, h.multi, h.compact, h.generalPos⟩

theorem MarkedPerturbation.over {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) : PerturbationOver R 𝒰 Λ where
  isOpen := h.isOpen
  multi := h.multi
  compact a := by
    convert h.compact a using 1
    ext z
    exact ⟨fun ⟨α, h1, h2, h3, h4⟩ => ⟨α, h1, h2, h1.symm ▸ h3, h4⟩, fun ⟨α, h1, h2, h3, h4⟩ => ⟨α, h1, h2, h1 ▸ h3, h4⟩⟩
  generalPos := h.generalPos

namespace PerturbationOver

variable {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {a : BClass H} (h : PerturbationOver R 𝒰 Λ)

section Part

include h

theorem isOpen_classPart : IsOpen (classPart R 𝒰 a) := R.isOpen_over (h.isOpen.inter (isClopen_classSet a).2)

/-- **`Λ` is an sc⁺-multisection over the part of the class.** -/
theorem isOver_classPart : (scPlusGermClass R.S.A).IsOver (classPart R 𝒰 a) (pullΛ R Λ) := h.multi.mono (preimage_mono inter_subset_left)

/-- **`|V ∩ supp Θ|` is compact.** -/
theorem isCompact_support (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) : IsCompact (R.S.A.X.π '' (classPart R 𝒰 a ∩ EpGroupoid.supp (modelTheta R Λ))) := by
  rw [← R.S.γ.isCompact_image]
  convert h.compact a using 1
  have key : ∀ (x : R.S.A.Obj) (α : Building H 3 (δ.δ 0).δ), buildingClass δ α = R.g x → (0 < modelTheta R Λ x ↔ 0 < Λ (formClass α α.cr)) := fun x α hα => by
    have h1 := exists_form_iff hR Λ hα 1
    simp only [one_smul] at h1
    have h2 : R.S.A.P (R.F x) = x := R.hF.1.1 x
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · obtain ⟨e, h4, h5⟩ := h1.1 ⟨⟨R.F x, h2⟩, by exact_mod_cast h3, rfl⟩
      rw [h5]; exact h4
    · obtain ⟨e, h4, h5⟩ := h1.2 ⟨α.cr, h3, rfl⟩
      change (0 : ℚ) < pullΛ R Λ (R.F x)
      rw [h5]; exact_mod_cast h4
  ext z
  constructor
  · rintro ⟨_, ⟨x, ⟨⟨hx1, α, hα, hx2⟩, hx3⟩, rfl⟩, rfl⟩
    have h1 : buildingClass δ α.1 = R.g x := (buildingClass_eq_iff (α' := α.1) α.2).2 ⟨Building.Iso.refl _⟩ |>.trans hα
    exact ⟨α.1, h1, hx2, hx1, (key x α.1 h1).1 hx3⟩
  · rintro ⟨α, rfl, hα, h1, h2⟩
    obtain ⟨w, hw⟩ := R.S.γ.surjective (buildingClass δ α)
    obtain ⟨x, rfl⟩ := Quotient.exists_rep w
    exact ⟨_, ⟨x, ⟨⟨by change R.g x ∈ 𝒰; rw [show R.g x = _ from hw]; exact h1, by rw [show R.g x = _ from hw]; exact ⟨(α, none), rfl, hα⟩⟩, (key x α hw.symm).2 h2⟩, rfl⟩, hw⟩

/-- A part of the support of the class which is open and closed in it has a compact orbit set too, for example the points where the index of `F` is a given number. -/
theorem isCompact_support_of_clopen (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {V : Set R.S.A.Obj} (hV : V ⊆ classPart R 𝒰 a) (hs : R.S.A.X.IsSaturated V)
    (hc : IsOpen (classPart R 𝒰 a \ V)) : IsCompact (R.S.A.X.π '' (V ∩ EpGroupoid.supp (modelTheta R Λ))) := by
  have h1 : R.S.A.X.π '' (V ∩ EpGroupoid.supp (modelTheta R Λ)) = R.S.A.X.π '' (classPart R 𝒰 a ∩ EpGroupoid.supp (modelTheta R Λ)) \ R.S.A.X.π '' (classPart R 𝒰 a \ V) := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx, h2⟩, rfl⟩
      refine ⟨⟨x, ⟨hV hx, h2⟩, rfl⟩, ?_⟩
      rintro ⟨y, hy, h3⟩
      exact hy.2 (hs.subset ⟨x, hx, h3.symm⟩)
    · rintro ⟨⟨x, ⟨hx, h2⟩, rfl⟩, h3⟩
      exact ⟨x, ⟨by_contra fun h4 => h3 ⟨x, ⟨hx, h4⟩, rfl⟩, h2⟩, rfl⟩
  rw [h1]
  exact (h.isCompact_support hR).diff (R.S.A.X.proposition_7_1_8 _ hc)

theorem isOpen_indexClassPart (i : ℤ) : IsOpen (indexClassPart R 𝒰 a i) := h.isOpen_classPart.inter (isOpen_indexPart i)

/-- **The part of index `i` is closed in the part of the class.** -/
theorem isOpen_classPart_diff (hft : R.S.A.B.IsScFredholmSectionTame R.F) (i : ℤ) : IsOpen (classPart R 𝒰 a \ indexClassPart R 𝒰 a i) := by
  rw [indexClassPart, sdiff_self_inter]
  exact h.isOpen_classPart.sdiff (isClopen_indexPart (admitsBumpFunctions_rep R) hft i).1

/-- `|V ∩ supp Θ|` is compact for the part `V` of index `i` of a class. -/
theorem isCompact_support_index (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (i : ℤ) :
    IsCompact (R.S.A.X.π '' (indexClassPart R 𝒰 a i ∩ EpGroupoid.supp (modelTheta R Λ))) :=
  h.isCompact_support_of_clopen hR (indexClassPart_subset i) (isSaturated_indexClassPart hF i) (h.isOpen_classPart_diff hft i)

theorem hasRepNear_classPart {x : R.S.A.Obj} (hx : x ∈ classPart R 𝒰 a) : HasRepNear (pullΛ R Λ) x := (scPlusGermClass R.S.A).hasRepNear (h.isOver_classPart.2 x hx)

theorem generalPos_classPart {x : R.S.A.Obj} (hx : x ∈ classPart R 𝒰 a) (hpos : 0 < pullΛ R Λ (R.F x)) : IsInGeneralPositionAt R.F (pullΛ R Λ) x := h.generalPos x hx.1 hpos

/-- At the points of the support in the part of index `d` the index of `∂̄_J̃` is `d`. -/
theorem isIndexAt_of_mem (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) {i : ℤ} {x : R.S.A.Obj} (hx : x ∈ indexClassPart R 𝒰 a i) (hpos : 0 < pullΛ R Λ (R.F x)) : R.S.A.B.IsIndexAt R.F x i := by
  obtain ⟨K⟩ := exists_kernelBranching hF hft (isGoodPositionAt_of_hasRepNear hF hft (h.hasRepNear_classPart hx.1) hpos (h.generalPos_classPart hx.1 hpos))
  obtain ⟨j, hj⟩ := (LocalBranchingStructure.mem_supp_iff K.toLocalBranchingStructure K.mem_U).1 (show (0 : ℚ) < pullΛ R Λ (R.F x) by exact_mod_cast hpos)
  exact isIndexAt_of_mem_indexPart hx.2 (K.smooth j x hj)

/-- **From an orientation of `∂̄_J̃` over an open part to the orientation of the solutions** (Theorem 15.4.1 over the part): the canonical lift satisfies the two conditions of `stokes_part`. -/
theorem tameOrientedOver_of_orientation {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hft : R.S.A.B.IsScFredholmSectionTame R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough}
    {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F hF.2 y hy} {d : ℕ} {V : Set R.S.A.Obj} (hV : V ⊆ indexClassPart R 𝒰 a d) (ho : IsOrientationOver (isTame_rep R) hF hft hsec V o) :
    R.S.A.X.TameOrientedOver d V (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) hF.2 hsec o) :=
  theorem_15_4_1_over ho isWFunctor_pullΛ (fun _ hx => h.hasRepNear_classPart (hV hx).1) (fun _ hx hpos => h.generalPos_classPart (hV hx).1 hpos) fun _ hx hpos => h.isIndexAt_of_mem hF hft (hV hx) hpos

/-- The points of the support in a class have a local branching structure described by kernels. -/
theorem nonempty_kernelBranching (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) {x : R.S.A.Obj} (hx : x ∈ classPart R 𝒰 a) (hpos : 0 < pullΛ R Λ (R.F x)) :
    Nonempty (KernelBranching R.S.A R.F (pullΛ R Λ) x) :=
  exists_kernelBranching hF hft (isGoodPositionAt_of_hasRepNear hF hft (h.hasRepNear_classPart hx) hpos (h.generalPos_classPart hx hpos))

end Part

/-! ## 2. The index of the solutions -/

section Index

variable (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F)

include h in
theorem nonempty_localLinData {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) ∈ 𝒰) : Nonempty (LocalLinData R.S.A (pullΛ R Λ) x) := by
  obtain ⟨O, k, s, σ, hO, hxO, hrep⟩ := (scPlusGermClass R.S.A).hasRepNear (h.multi.2 _ hx)
  obtain ⟨c, hc, hxc⟩ := StrongBundle.exists_chart_mem R.S.A.B (R.S.A.X.PObj.levelVal 1 x)
  exact ⟨⟨O, hO, k, s, σ, hrep, c.restrict (s := c.φ.source ∩ O) inter_subset_left (c.φ.isOpen_source.inter hO), (R.S.A.B.isChart_of_mem hc).restrict _ _, fun _ hy => hy.2, ⟨hxc, hxO⟩⟩⟩

include h hR hF in
/-- A solution is smooth, and in general position. -/
theorem exists_level {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ α) :
    ∃ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y = x ∧ x ∈ R.S.A.X.PObj.smoothSet ∧ 0 < pullΛ R Λ (R.F x) ∧ Nonempty (LocalLinData R.S.A (pullΛ R Λ) y) ∧ IsReducedOntoAtPt R.F (pullΛ R Λ) y := by
  have hpos : 0 < pullΛ R Λ (R.F x) := by rw [pullΛ_section hR hF.1.1.1 Λ hx]; exact hα.2
  obtain ⟨h1, h2⟩ := h.generalPos x (hx ▸ hα.1) hpos
  have h3 := R.S.A.X.PObj.levelVal_levelMk 1 x h1
  obtain ⟨d⟩ := h.nonempty_localLinData (x := R.S.A.X.PObj.levelMk 1 x h1) (by rw [h3, hx]; exact hα.1)
  exact ⟨_, h3, h3 ▸ mem_smoothSet_of_pos hF d (by rw [h3]; exact hpos), hpos, ⟨d⟩, h2⟩

include h hR hF in
/-- The index does not depend on the object over the building. -/
theorem isIndexAt_of_hasInd {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {i : ℤ} (hi : HasInd R α i) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ α) : R.S.A.B.IsIndexAt R.F x (i - 1) := by
  obtain ⟨y, hy, hi⟩ := hi
  obtain ⟨-, -, h1, -⟩ := h.exists_level hR hF hα hx
  obtain ⟨-, -, h2, -⟩ := h.exists_level hR hF hα hy
  obtain ⟨φ, h3, h4⟩ := (GroupoidStr.π_eq_π_iff _).1 ((g_eq_iff R).1 (hy.trans hx.symm))
  exact isIndexAt_of_mor hF (hasScPlusSectionsThrough_rep R) φ h3 h4 h2 h1 hi

include h hR hF in
/-- **The number `ind D` of a solution**: it exists and is unique. -/
theorem existsUnique_ind {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) : ∃! i, HasInd R α i := by
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
  obtain ⟨-, -, h1, -⟩ := h.exists_level hR hF hα hx
  obtain ⟨i, hi⟩ := StrongBundle.exists_isIndexAt (admitsBumpFunctions_rep R) hF.2 h1
  refine ⟨i + 1, ⟨x, hx, by rwa [add_sub_cancel_right]⟩, fun j hj => ?_⟩
  have := (h.isIndexAt_of_hasInd hR hF hα hj hx).unique hF.2 hi
  omega

include h hR hF in
/-- **`ind D ≥ 1`** for every solution. -/
theorem one_le_ind {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {i : ℤ} (hi : HasInd R α i) : 1 ≤ i := by
  obtain ⟨x, hx, hi⟩ := hi
  obtain ⟨y, rfl, h1, h2, ⟨d⟩, h3⟩ := h.exists_level hR hF hα hx
  have := index_nonneg hF (hasScPlusSectionsThrough_rep R) h1 d (support_nonempty hF d h2) h3 hi
  omega

include h hR hF in
/-- What is used of the perturbation at an object over a solution with `ind D = k + 1`. -/
theorem isPartReady (hft : R.S.A.B.IsScFredholmSectionTame R.F) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {k : ℕ} (hi : HasInd R α (k + 1)) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) : IsPartReady R Λ k x where
  lin := h.nonempty_localLinData (hx ▸ hα.1)
  ker := h.nonempty_kernelBranching hF hft (ConsistentPerturbation.mem_classPart_of_solution (R := R) hα hx) (ConsistentPerturbation.pos_of_solution hR hF hα hx)
  onto := by
    obtain ⟨y, hy, -, -, -, hgp⟩ := h.exists_level hR hF hα hx
    obtain rfl := R.S.A.X.PObj.levelVal_injective 1 hy
    exact hgp
  index := (add_sub_cancel_right (k : ℤ) 1) ▸ h.isIndexAt_of_hasInd hR hF hα hi hx
  pos := ConsistentPerturbation.pos_of_solution hR hF hα hx

end Index

end PerturbationOver

/-! ## 3. Buildings which split at their floors -/

/-- **The two properties of the floors of `γ`**: `γ` is a solution if and only if its trivial cylinders are holomorphic and its floors are solutions; and if the floors lie in `𝒰`, then `Λ(γ, e)` is the product of the weights at the floors for all forms `e` which vanish on the trivial cylinders, and `0` for the other forms. -/
structure IsFloorSplit (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (γ : Building H 3 (δ.δ 0).δ) : Prop where
  solution_iff : IsSolutionFor 𝒰 Λ γ ↔ γ.CylHolomorphic ∧ ∀ i (hi : i ≤ γ.data.top), IsSolutionFor 𝒰 Λ (γ.floorBlock hi)
  product : (∀ i (hi : i ≤ γ.data.top), buildingClass δ (γ.floorBlock hi) ∈ 𝒰) → ∀ e : γ.Forms, @IsProductAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ γ γ.floorPartition (Λ (formClass γ e)) (fun _ : Fin (γ.data.top + 1) => Λ) e

/-- **`α` splits at its floors**: the buildings near `α` with the same number of floors have the two properties. -/
def SplitsAtFloors (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (α : Building H 3 (δ.δ 0).δ) : Prop :=
  ∀ᶠ z in @nhds (BldSpace δ) _ (buildingClass δ α), ∀ γ : Building H 3 (δ.δ 0).δ, buildingClass δ γ = z → γ.data.top = α.data.top → IsFloorSplit 𝒰 Λ γ

namespace SplitsAtFloors

variable {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {α : Building H 3 (δ.δ 0).δ}

theorem self (h : SplitsAtFloors 𝒰 Λ α) : IsFloorSplit 𝒰 Λ α := (@Filter.Eventually.self_of_nhds (BldSpace δ) _ _ _ h) α rfl rfl

theorem iso (h : SplitsAtFloors 𝒰 Λ α) {β : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) : SplitsAtFloors 𝒰 Λ β := by
  have h1 : buildingClass δ β = buildingClass δ α := buildingClass_eq.2 ⟨f.symm⟩
  unfold SplitsAtFloors at h ⊢
  rw [h1]
  filter_upwards [h] with z hz γ hγ ht
  exact hz γ hγ (ht.trans f.top)

/-- The same near an object over `α`. -/
theorem eventually {R : CRRep δ} (h : SplitsAtFloors 𝒰 Λ α) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ α) :
    ∀ᶠ y in 𝓝 x, ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → γ.data.top = α.data.top → IsFloorSplit 𝒰 Λ γ := by
  unfold SplitsAtFloors at h
  rw [← hx] at h
  filter_upwards [(continuous_g R).continuousAt.tendsto.eventually h] with y hy γ hγ ht
  exact hy γ hγ.symm ht

/-- The property follows from the same property near one object over `α`. -/
theorem of_eventually {R : CRRep δ} {x : R.S.A.Obj} (hx : R.g x = buildingClass δ α) (h : ∀ᶠ y in 𝓝 x, ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → γ.data.top = α.data.top → IsFloorSplit 𝒰 Λ γ) : SplitsAtFloors 𝒰 Λ α := by
  unfold SplitsAtFloors
  rw [← hx]
  obtain ⟨W, h1, h2, h3⟩ := _root_.mem_nhds_iff.1 h
  filter_upwards [(isOpen_image_g R h2).mem_nhds ⟨x, h3, rfl⟩] with z hz γ hγ ht
  obtain ⟨y, hy, rfl⟩ := hz
  exact h1 hy γ hγ.symm ht

/-- The buildings near `α` with the same number of floors split at their floors too. -/
theorem eventually_splits {R : CRRep δ} (h : SplitsAtFloors 𝒰 Λ α) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ α) :
    ∀ᶠ y in 𝓝 x, ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → γ.data.top = α.data.top → SplitsAtFloors 𝒰 Λ γ := by
  filter_upwards [eventually_eventually_nhds.2 (h.eventually hx)] with y hy γ hγ ht
  refine SplitsAtFloors.of_eventually hγ ?_
  filter_upwards [hy] with z hz β hβ hb
  exact hz β hβ (hb.trans ht)

end SplitsAtFloors

end SFT
