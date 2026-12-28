import SFT.Invariance.MarkedBlock
import SFT.Invariance.MarkedSphere
import SFT.Invariance.MarkedValue
import SFT.Invariance.HolomorphicMonomials
import SFT.Hamiltonian.IndexSolutions
import SFT.Lift.IndexPart
import SFT.Lift.PerturbationOriented
import SFT.SectionIndex.ParityIndex

/-!
# The perturbation for the buildings with a marked sphere, and the count of the blocks

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 16 and 18.

Let `Λ₀` and `Λ₁` be two consistent perturbations of `∂̄_J̃`. They are compared by a perturbation `Λ` of `∂̄_J̃` for the buildings `b ⊔ c` with a marked sphere `c` and three marked points, which lie on `c`: below the floor of `c` it is given by `Λ₀`, above it by `Λ₁`.

* **`MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ`**: the conditions, in the form of `ConsistentPerturbation`: an sc⁺-multisection over an open set of buildings with a marked sphere, which contains the holomorphic ones; it vanishes on `c`; the product formula with one block; the solutions of a class are compact; general position; there are solutions only near
  holomorphic buildings. The index of a solution is not restricted.
* `MarkedPerturbation.existsUnique_ind`: the number `ind D` of a solution.
* `IsRigidBlock R 𝒰 Λ q₀ β`: `β = b ⊔ c` is a solution with `ind D = 2 n`, so `ind b = 0`, and `c` has the value `q₀`. **`MarkedPerturbation.isRigidBlock_constSphere`**: the constant sphere `c₀` with the value `q₀` is a rigid block. **`MarkedPerturbation.exists_iso_of_inv`**: it is the only one without `b`.
* `IsGenericValue R 𝒰 Λ q₀`: every rigid block over `q₀` is isolated among the rigid blocks over `q₀`. **`MarkedPerturbation.finite_rigidBlocks`**: then every class contains finitely many of them.
* **`MarkedPerturbation.blockCount`**: signed weights of the rigid blocks over a generic value `q₀` form a `BlockCount` for the parity of the Conley–Zehnder index; **`MarkedPerturbation.isHol_blockCount`**, **`MarkedPerturbation.isNormalized_blockCount`**: the conditions of the invariance theorem on the blocks.

*What is assumed*: the perturbation itself (it exists for data from the induction, `exists_markedPerturbation` in `SFT/Invariance/MarkedExists.lean`), the generic value `q₀`, and the signed weights with their behaviour under isomorphisms and changes of the decorations (`DecoWeight`), which comes from the orientations; for the normalization the weight `1` of the constant sphere. The boundary identity with one block is not treated here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. The conditions -/

/-- **A perturbation of `∂̄_J̃` for the buildings with a marked sphere** over the open set `𝒰`, which is given by `Λ₀` (over `𝒰₀`) on the pieces below the floor of the marked sphere and by `Λ₁` (over `𝒰₁`) on the pieces above it. `R` is a representative of the section. -/
structure MarkedPerturbation (R : CRRep δ) (𝒰₀ : Set (BldSpace δ)) (Λ₀ : FormSpace δ → ℚ≥0) (𝒰₁ : Set (BldSpace δ)) (Λ₁ : FormSpace δ → ℚ≥0) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) : Prop where
  isOpen : IsOpen 𝒰
  /-- the buildings in `𝒰` have a marked sphere -/
  sub : 𝒰 ⊆ markedSet δ
  /-- the buildings in `𝒰` have three marked points, those of the marked sphere -/
  three : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ 𝒰 → α.data.mark.ncard = 3
  /-- `𝒰` contains the holomorphic buildings with a marked sphere and no further marked points -/
  hol : ∀ α : Building H 3 (δ.δ 0).δ, α.IsHolomorphic → α.IsMarked → α.data.mark.ncard = 3 → buildingClass δ α ∈ 𝒰
  /-- `Λ` is an sc⁺-multisection over `𝒰` -/
  multi : (scPlusGermClass R.S.A).IsOver (R.over 𝒰) (pullΛ R Λ)
  /-- there is no perturbation on the marked sphere: a form with positive weight is `0` on the marked sphere -/
  vanish : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ 𝒰 → ∀ e : α.Forms, 0 < Λ (formClass α e) → ∀ x ∈ α.data.sphereMark, ∀ y ∈ connectedComponent x, ∀ v, e.eval y v = 0
  /-- the marked sphere without block has the weight `1` -/
  start : ∀ α : Building H 3 (δ.δ 0).δ, α.inv = sphereInv → buildingClass δ α ∈ 𝒰 → Λ (formClass α 0) = 1
  /-- the product formula with one block, where the block and the pieces lie in the three open sets -/
  product : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ 𝒰 → buildingClass δ α.block ∈ 𝒰 → (∀ p : α.floorPieces, pieceFloor p < α.sphereFloor → buildingClass δ (α.piece p) ∈ 𝒰₀) →
    (∀ p : α.floorPieces, α.sphereFloor < pieceFloor p → buildingClass δ (α.piece p) ∈ 𝒰₁) → ∀ e : α.Forms, IsBlockProductAt (Λ (formClass α e)) Λ₀ Λ₁ Λ e
  /-- `α` is a solution if and only if its trivial cylinders are holomorphic, its block is a solution, and its pieces are solutions for `Λ₀` below and for `Λ₁` above the block -/
  solution_iff : ∀ α : Building H 3 (δ.δ 0).δ, α.IsMarked → α.data.mark.ncard = 3 → (IsSolutionFor 𝒰 Λ α ↔
    α.CylHolomorphic ∧ IsSolutionFor 𝒰 Λ α.block ∧ (∀ p : α.floorPieces, pieceFloor p < α.sphereFloor → IsSolutionFor 𝒰₀ Λ₀ (α.piece p)) ∧ ∀ p : α.floorPieces, α.sphereFloor < pieceFloor p → IsSolutionFor 𝒰₁ Λ₁ (α.piece p))
  /-- in every class the set of solutions is compact -/
  compact : ∀ a : BClass H, IsCompact {z : BldSpace δ | ∃ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = z ∧ α.cls = a ∧ IsSolutionFor 𝒰 Λ α}
  /-- general position at the solutions -/
  generalPos : ∀ x, R.g x ∈ 𝒰 → 0 < pullΛ R Λ (R.F x) → IsInGeneralPositionAt R.F (pullΛ R Λ) x
  /-- for a solution `b ⊔ c` with `b ≠ ∅` there is a holomorphic building with the invariant of `b` -/
  inv : ∀ α : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ α → α.inv = sphereInv ∨ ∃ t, maxHeight δ t ≠ 0 ∧ α.inv = t + sphereInv
  /-- the solutions with a given invariant lie in finitely many classes. The class contains the genera of the components; `b` need not be connected, so the invariant does not determine the class. -/
  finite_cls : ∀ i : Invariants H, {a : BClass H | ∃ α : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ α ∧ α.inv = i ∧ α.cls = a}.Finite

/-- **A rigid block over `q₀`**: a solution `b ⊔ c` with `ind D = 2 n`, that is `ind b = 0`, where the marked sphere `c` has the value `q₀`. -/
def IsRigidBlock (R : CRRep δ) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (q₀ : Q) (β : Building H 3 (δ.δ 0).δ) : Prop := IsSolutionFor 𝒰 Λ β ∧ HasInd R β (2 * n) ∧ β.HasMarkValue q₀

/-- **A generic value `q₀`**: the rigid blocks over `q₀` are isolated. The solutions with `ind D = 2 n` form a weighted branched space of dimension `2 n - 1 = dim Q`, so this is expected for almost all `q₀`, by Sard's theorem for the value of the marked sphere; generic values are dense by `MarkedPerturbation.dense_regular`. -/
def IsGenericValue (R : CRRep δ) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (q₀ : Q) : Prop :=
  ∀ β : Building H 3 (δ.δ 0).δ, IsRigidBlock R 𝒰 Λ q₀ β → ∀ᶠ z in @nhds (BldSpace δ) _ (buildingClass δ β), ∀ γ : Building H 3 (δ.δ 0).δ, buildingClass δ γ = z → IsRigidBlock R 𝒰 Λ q₀ γ → buildingClass δ γ = buildingClass δ β

theorem IsRigidBlock.iso {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {q₀ : Q} {α β : Building H 3 (δ.δ 0).δ} (h : IsRigidBlock R 𝒰 Λ q₀ α) (f : Building.Iso α β) : IsRigidBlock R 𝒰 Λ q₀ β :=
  ⟨h.1.iso ⟨f⟩, h.2.1.congr ⟨f⟩, h.2.2.iso f⟩

namespace MarkedPerturbation

variable {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ)

include h

/-- A solution has three marked points. -/
theorem ncard_mark_eq {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) : α.data.mark.ncard = 3 := h.three α hα.1

theorem isMarked {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) : α.IsMarked := mem_markedSet.1 (h.sub hα.1)

/-! ## 2. The index -/

section Index

variable (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F)

include hR hF

/-- The objects over a solution are smooth points. -/
theorem mem_smoothSet {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ α) : x ∈ R.S.A.X.PObj.smoothSet := by
  have hpos : 0 < pullΛ R Λ (R.F x) := by rw [pullΛ_section hR hF.1.1.1 Λ hx]; exact hα.2
  obtain ⟨h1, -⟩ := h.generalPos x (hx ▸ hα.1) hpos
  have h3 := R.S.A.X.PObj.levelVal_levelMk 1 x h1
  have h4 : R.g (R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.levelMk 1 x h1)) ∈ 𝒰 := by rw [h3, hx]; exact hα.1
  obtain ⟨O, k, s, σ, hO, hxO, hrep⟩ := (scPlusGermClass R.S.A).hasRepNear (h.multi.2 _ h4)
  obtain ⟨c, hc, hxc⟩ := StrongBundle.exists_chart_mem R.S.A.B (R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.levelMk 1 x h1))
  have d : LocalLinData R.S.A (pullΛ R Λ) (R.S.A.X.PObj.levelMk 1 x h1) := ⟨O, hO, k, s, σ, hrep, c.restrict (s := c.φ.source ∩ O) inter_subset_left (c.φ.isOpen_source.inter hO), (R.S.A.B.isChart_of_mem hc).restrict _ _, fun _ hy => hy.2, ⟨hxc, hxO⟩⟩
  exact h3 ▸ mem_smoothSet_of_pos hF d (by rw [h3]; exact hpos)

/-- The index does not depend on the object over the building. -/
theorem isIndexAt_of_hasInd {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {i : ℤ} (hi : HasInd R α i) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ α) : R.S.A.B.IsIndexAt R.F x (i - 1) := by
  obtain ⟨y, hy, hi⟩ := hi
  obtain ⟨φ, h3, h4⟩ := (GroupoidStr.π_eq_π_iff _).1 ((g_eq_iff R).1 (hy.trans hx.symm))
  exact isIndexAt_of_mor hF (hasScPlusSectionsThrough_rep R) φ h3 h4 (h.mem_smoothSet hR hF hα hy) (h.mem_smoothSet hR hF hα hx) hi

/-- **The number `ind D` of a solution**: it exists and is unique. -/
theorem existsUnique_ind {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) : ∃! i, HasInd R α i := by
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
  obtain ⟨i, hi⟩ := StrongBundle.exists_isIndexAt (admitsBumpFunctions_rep R) hF.2 (h.mem_smoothSet hR hF hα hx)
  refine ⟨i + 1, ⟨x, hx, by rwa [add_sub_cancel_right]⟩, fun j hj => ?_⟩
  have := (h.isIndexAt_of_hasInd hR hF hα hj hx).unique hF.2 hi
  omega

/-- **The number `ind D` is locally constant on the solutions.** -/
theorem eventually_hasInd (hft : R.S.A.B.IsScFredholmSectionTame R.F) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {i : ℤ} (hi : HasInd R α i) :
    ∀ᶠ z in @nhds (BldSpace δ) _ (buildingClass δ α), ∀ γ : Building H 3 (δ.δ 0).δ, buildingClass δ γ = z → IsSolutionFor 𝒰 Λ γ → HasInd R γ i := by
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
  have h1 : x ∈ indexPart R.S.A R.F (i - 1) := (mem_indexPart_iff (admitsBumpFunctions_rep R) hft (h.mem_smoothSet hR hF hα hx)).2 (h.isIndexAt_of_hasInd hR hF hα hi hx)
  filter_upwards [(isOpen_image_g R (isOpen_indexPart (A := R.S.A) (f := R.F) (i - 1))).mem_nhds ⟨x, h1, hx⟩] with z hz γ hγ hs
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨y, hγ.symm, (mem_indexPart_iff (admitsBumpFunctions_rep R) hft (h.mem_smoothSet hR hF hs hγ.symm)).1 hy⟩

end Index

/-! ## 3. The solutions without block -/

/-- **A solution with the invariant of the marked sphere is a constant sphere.** -/
theorem exists_iso_of_inv {β : Building H 3 (δ.δ 0).δ} (hβ : IsSolutionFor 𝒰 Λ β) (hi : β.inv = sphereInv) {q₀ : Q} (hq : β.HasMarkValue q₀) {P : Set S2} (hP : P.ncard = 3) :
    Nonempty (Building.Iso (constSphere q₀ hP (δ.δ 0).δ) β) := by
  obtain ⟨x, hx, -, hu, -⟩ := exists_sphere_of_inv hi le_rfl (δ.δ 0).pos
  have hx : x ∈ β.data.sphereMark := ⟨hx, by rw [hu]; exact congrArg (fun t => t.1) hi⟩
  have h1 : β.IsHolomorphic := Building.cr_eq_zero_iff.1 (Building.Forms.ext_eval fun y v => h.vanish β hβ.1 _ hβ.2 x hx y (hu ▸ mem_univ y) v)
  obtain ⟨f⟩ := h1.exists_iso_constSphere hi hP x
  rw [hq x hx] at f
  exact ⟨f.symm⟩

/-- **The constant sphere with the value `q₀` is a rigid block over `q₀`.** -/
theorem isRigidBlock_constSphere (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (q₀ : Q) {P : Set S2} (hP : P.ncard = 3) :
    IsRigidBlock R 𝒰 Λ q₀ (constSphere q₀ hP (δ.δ 0).δ) := by
  have h1 := isHolomorphic_constSphere q₀ hP δ
  have h2 := h.hol _ h1 (isMarked_of_inv (inv_constSphere q₀ hP) le_rfl (δ.δ 0).pos) (ncard_mark.symm.trans (congrArg (fun t : Invariants H => t.1.2.2) (inv_constSphere q₀ hP)))
  refine ⟨⟨h2, ?_⟩, hasInd_constSphere q₀ hP δ hn hR, fun x _ => rfl⟩
  rw [Building.cr_eq_zero_iff.2 h1, h.start _ (inv_constSphere q₀ hP) h2]
  exact zero_lt_one

/-! ## 4. Finiteness -/

/-- **Every class contains finitely many rigid blocks over a generic value.** -/
theorem finite_rigidBlocks (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {q₀ : Q} (hq : IsGenericValue R 𝒰 Λ q₀) (a : BClass H) :
    {z : Cl H 3 (δ.δ 0).δ | z.out.cls = a ∧ IsRigidBlock R 𝒰 Λ q₀ z.out}.Finite := by
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  set F : Set (BldSpace δ) := {z | ∃ β : Building H 3 (δ.δ 0).δ, buildingClass δ β = z ∧ IsRigidBlock R 𝒰 Λ q₀ β} with hFdef
  have key : ∀ z ∈ {z : BldSpace δ | ∃ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = z ∧ α.cls = a ∧ IsSolutionFor 𝒰 Λ α}, ∃ V ∈ 𝓝 z, V ∩ F ⊆ {z} := by
    rintro _ ⟨α, rfl, -, hα⟩
    by_cases h1 : α.HasMarkValue q₀
    · obtain ⟨i, hi, -⟩ := h.existsUnique_ind hR hF hα
      by_cases h2 : i = 2 * n
      · subst h2
        refine ⟨_, hq α ⟨hα, hi, h1⟩, ?_⟩
        rintro _ ⟨h3, γ, rfl, hγ⟩
        exact h3 γ rfl hγ
      · refine ⟨_, h.eventually_hasInd hR hF hft hα hi, ?_⟩
        rintro _ ⟨h3, γ, rfl, hγ⟩
        exact absurd ((h.existsUnique_ind hR hF hγ.1).unique (h3 γ rfl hγ.1) hγ.2.1) h2
    · refine ⟨_, (isClosed_markValue (δ := δ) q₀).isOpen_compl.mem_nhds fun h2 => h1 (h2 α rfl), ?_⟩
      rintro _ ⟨h3, γ, rfl, hγ⟩
      refine absurd (fun β hβ => ?_) h3
      obtain ⟨f⟩ := buildingClass_eq.1 hβ
      exact hγ.2.2.iso f.symm
  choose! V hV hVF using key
  obtain ⟨t, ht, hsub⟩ := (h.compact a).elim_nhds_subcover V hV
  refine Finite.of_finite_image (f := fun z : Cl H 3 (δ.δ 0).δ => buildingClass δ z.out) (t.finite_toSet.subset ?_) fun z _ w _ hzw => ?_
  · rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    obtain ⟨x, hx, h3⟩ := mem_iUnion₂.1 (hsub (show buildingClass δ z.out ∈ _ from ⟨z.out, rfl, h1, h2.1⟩))
    obtain rfl : buildingClass δ z.out = x := hVF x (ht x hx) ⟨h3, z.out, rfl, h2⟩
    exact hx
  · have h5 := toCl_eq_iff.2 (buildingClass_eq.1 hzw)
    rwa [toCl_out, toCl_out] at h5

/-- **Finitely many rigid blocks with a bound for period, area and `-χ`.** -/
theorem finite_le (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {q₀ : Q} (hq : IsGenericValue R 𝒰 Λ q₀) (C : ℝ) :
    {z : Cl H 3 (δ.δ 0).δ | IsRigidBlock R 𝒰 Λ q₀ z.out ∧ totalPeriod z.out.inv.2.2 ≤ C ∧ z.out.inv.1.1 ≤ C ∧ -(z.out.inv.1.2.1 : ℝ) ≤ C}.Finite := by
  have h1 := ((hc.finite_invariants_le hN (C + 2)).image (· + sphereInv)).insert sphereInv
  refine (h1.biUnion fun i _ => (h.finite_cls i).biUnion fun a _ => h.finite_rigidBlocks hn hR hq a).subset ?_
  rintro z ⟨hz, h2, h3, h4⟩
  refine mem_iUnion₂.2 ⟨z.out.inv, ?_, mem_iUnion₂.2 ⟨z.out.cls, ⟨z.out, hz.1, rfl, rfl⟩, rfl, hz⟩⟩
  rcases h.inv _ hz.1 with h5 | ⟨t, ht, h5⟩
  · exact Or.inl h5
  · refine Or.inr ⟨t, ⟨ht, ?_, ?_, ?_, ?_⟩, h5.symm⟩
    · have h6 : z.out.inv.1.2.2 = 3 := ncard_mark.trans (h.ncard_mark_eq hz.1)
      rw [h5] at h6
      exact Nat.add_right_cancel (h6.trans (Nat.zero_add 3).symm)
    · rw [h5] at h2
      have h7 : (t + sphereInv).2.2 = t.2.2 := add_zero _
      rw [h7] at h2; linarith
    · rw [h5] at h3
      have h7 : (t + sphereInv).1.1 = t.1.1 := add_zero _
      rw [h7] at h3; linarith
    · rw [h5] at h4
      have h7 : (t + sphereInv).1.2.1 = t.1.2.1 + 2 := rfl
      rw [h7] at h4; push_cast at h4; linarith

/-! ## 5. The count of the blocks -/

/-- **The signed weights of the rigid blocks over a generic value** `q₀`, for the parity of the Conley–Zehnder index. The weights `w` with their behaviour under isomorphisms and changes of the decorations are given; they come from the orientations. -/
def blockCount (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {q₀ : Q} (hq : IsGenericValue R 𝒰 Λ q₀) {bp : orbits H → Q}
    (w : DecoWeight δ (czParity J) bp) (hw : ∀ β d, w.σ β d ≠ 0 → IsRigidBlock R 𝒰 Λ q₀ β) : BlockCount δ (czParity J) bp where
  toDecoWeight := w
  marks β d hd := h.ncard_mark_eq (hw β d hd).1
  even β d hd := by
    rw [hasInd_parity hn hR (isTameFredholm_rep hn hR).1 (hw β d hd).2.1]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  finite C := (h.finite_le hc hN hn hR hq C).subset fun _ ⟨⟨d, hd⟩, h1⟩ => ⟨hw _ d hd, h1⟩

variable (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {q₀ : Q} (hq : IsGenericValue R 𝒰 Λ q₀) {bp : orbits H → Q}
  {w : DecoWeight δ (czParity J) bp} (hw : ∀ β d, w.σ β d ≠ 0 → IsRigidBlock R 𝒰 Λ q₀ β)

/-- **Blocks only near holomorphic buildings.** -/
theorem isHol_blockCount : (h.blockCount hc hN hn hR hq w hw).IsHol := fun β d hd => h.inv β (hw β d hd).1

/-- **The normalization**: the constant sphere with the value `q₀` is the only rigid block with its invariant. Its weight is `1` for the orientation of the marked sphere for which it counts positively; this is the hypothesis `h1`. -/
theorem isNormalized_blockCount {P : Set S2} (hP : P.ncard = 3) (h1 : ∀ d, w.σ (constSphere q₀ hP (δ.δ 0).δ) d = 1) :
    (h.blockCount hc hN hn hR hq w hw).IsNormalized (constSphere q₀ hP (δ.δ 0).δ) where
  top := rfl
  inv := inv_constSphere q₀ hP
  one := h1
  only β d hd hi' := h.exists_iso_of_inv (hw β d hd).1 hi' (hw β d hd).2.2 hP

end MarkedPerturbation

end SFT
