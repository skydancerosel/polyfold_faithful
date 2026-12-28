import SFT.MarkedInvariance.UnionGermBranch
import SFT.MarkedInvariance.UnionGermCharts
import SFT.MarkedInvariance.UnionGermIndex
import SFT.Marked.JoinFormula
import SFT.Marked.GermFormula

/-!
# The sheets and the oriented branches at one solution

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 9.3.8 and §15.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4.

* `PerturbationOver.linOr_dim_carrier`: at a solution the oriented kernel of a branch `L` is the space `ker L` with its dimension.
* `PerturbationOver.sum_sheets`: at a solution in the domain of a branching structure the oriented tangent spaces of the sheets, with their weights, are the oriented branches with theirs.
* **`PerturbationOver.isUnionBranches_orComp`**: the relation between the branches at a union and at its parts, for another orientation at the union.
* `Building.IsSplit.endsOK`: the ends of the parts of a union with good ends are good.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory Module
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
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

namespace PerturbationOver

variable (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
include h

include hn hR in
/-- The weight at a solution is positive. -/
theorem pos_of_isOneSol {y : R.S.A.Obj} (hy : IsOneSol R 𝒰 Λ y) : 0 < pullΛ R Λ (R.F y) := by
  obtain ⟨γ, h1, -, h3⟩ := hy
  rw [pullΛ_section hR (isTameFredholm_rep hn hR).1.1.1.1 Λ h1]
  exact h3.2

set_option maxHeartbeats 1600000 in
-- the kernels of the branches are read in charts of the bundle
/-- **The oriented kernels at a solution.** -/
theorem linOr_dim_carrier {a : BClass H} {y : R.S.A.X.PObj.Level 1} (hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) (hya : R.S.A.X.PObj.levelVal 1 y ∈ classPart R 𝒰 a) (hsol : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 y))
    (o : Orx R.F (isTameFredholm_rep hn hR).1.2 _ hs) {L : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 y}} (hL : L ∈ (linearization R.F (pullΛ R Λ) y).support) :
    (linOr (isTameFredholm_rep hn hR).1.2 hs o L).dim = finrank ℝ (LinearMap.ker L) ∧ (linOr (isTameFredholm_rep hn hR).1.2 hs o L).carrier = Subtype.val '' (LinearMap.ker L : Set (R.S.A.X.PObj.tangentFiber y)) := by
  have h0 := h.pos_of_isOneSol hn hR hsol
  obtain ⟨k⟩ := h.nonempty_kernelBranching (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 hya h0
  obtain ⟨k1, k3⟩ := h.generalPos_classPart hya h0
  rw [show R.S.A.X.PObj.levelMk 1 (R.S.A.X.PObj.levelVal 1 y) k1 = y from R.S.A.X.PObj.levelVal_injective 1 (R.S.A.X.PObj.levelVal_levelMk 1 _ k1)] at k3
  obtain ⟨P, S', hS', hr⟩ := exists_reads_of_mem_support (isTameFredholm_rep hn hR).1 (hasScPlusSectionsThrough_rep R) k k.mem_U hs hL
  obtain ⟨c⟩ := R.S.A.X.PObj.nonempty_presentedChart (R.S.A.X.PObj.levelVal 1 y)
  have hsu : Surjective L := fun w => let ⟨b, hb⟩ := k3 L hL c.φ c.isChart c.mem_source c.n c.W c.T c.hT w; ⟨b.1, hb⟩
  exact SFT.linOr_dim_carrier (isTameFredholm_rep hn hR).1.2 hs o hS' hr (Polyfold.SBLocalization.Reads.surjective hr hsu)

open Classical in
/-- **The sheets at a solution**: the sums over the sheets through `y`, in an open set, and over the branches at `y` agree. -/
theorem sum_sheets {a : BClass H} {p : ℕ} {x₁ : R.S.A.Obj} (C : R.S.A.X.OrientedTameStructure p ((indexClassPart R 𝒰 a p).indicator (modelTheta R Λ)) x₁) {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F (isTameFredholm_rep hn hR).1.2 y hy}
    (hC : C.Represents (extT (indexClassPart R 𝒰 a p) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) o))) {y : R.S.A.X.PObj.Level 1} (hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet)
    (hyU : R.S.A.X.PObj.levelVal 1 y ∈ C.U) (hya : R.S.A.X.PObj.levelVal 1 y ∈ indexClassPart R 𝒰 a p) (hsol : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 y)) {V : Set R.S.A.Obj} (hV : IsOpen V) (hyV : R.S.A.X.PObj.levelVal 1 y ∈ V) (F : R.S.A.X.PObj.OrTangent → ℚ) :
    (∑ i, @ite ℚ (R.S.A.X.PObj.levelVal 1 y ∈ C.M i ∩ V) (Classical.propDecidable _) (C.σ i * F (((C.orient i).restrict hV).tangent (R.S.A.X.PObj.levelVal 1 y))) 0) = (linearization R.F (pullΛ R Λ) y).sum fun L q => (q : ℚ) * F (linOr (isTameFredholm_rep hn hR).1.2 hs (o _ hs) L) := by
  have hpos : (0 : ℚ) < (indexClassPart R 𝒰 a p).indicator (modelTheta R Λ) (R.S.A.X.PObj.levelVal 1 y) := by
    rw [indicator_of_mem hya]
    change (0 : ℚ) < ((pullΛ R Λ (R.F _) : ℚ≥0) : ℚ)
    exact_mod_cast h.pos_of_isOneSol hn hR hsol
  obtain ⟨j, hj⟩ := (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure hyU).1 hpos
  obtain ⟨h1, ⟨K⟩, -⟩ := h.branch_data (hF := (isTameFredholm_rep hn hR).1) (isTameFredholm_rep hn hR).2 (indexClassPart_subset _) hC hj
  refine Eq.trans ?_ (OrientedTameStructure.sum_sheets_eq (isTameFredholm_rep hn hR).1 (hasScPlusSectionsThrough_rep R) o K K.mem_U hs C h1 F)
  refine Eq.trans ?_ (sum_restrict C.orient C.σ hV hyV F)
  exact Finset.sum_congr rfl fun i _ => by congr

set_option maxHeartbeats 1600000 in
-- the tangent spaces at four objects
/-- **The relation between the branches at a union and at its parts, for another orientation at the union.** -/
theorem isUnionBranches_orComp {a : BClass H} {y : R.S.A.X.PObj.Level 1} {yb : Fin 3 → R.S.A.X.PObj.Level 1} {τ : ∀ b, R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber (yb b)} {hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet} {hsb : ∀ b, R.S.A.X.PObj.levelVal 1 (yb b) ∈ R.S.A.X.PObj.smoothSet}
    (hya : R.S.A.X.PObj.levelVal 1 y ∈ classPart R 𝒰 a) (hsol : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 y)) {o : Orx R.F (isTameFredholm_rep hn hR).1.2 _ hs} (o' : Orx R.F (isTameFredholm_rep hn hR).1.2 _ hs) {ob : ∀ b, Orx R.F (isTameFredholm_rep hn hR).1.2 _ (hsb b)} {s : ℚ}
    (hB : IsUnionBranches (isTameFredholm_rep hn hR).1.2 (pullΛ R Λ) τ o ob s) : IsUnionBranches (isTameFredholm_rep hn hR).1.2 (pullΛ R Λ) τ o' ob (s * orComp o o') := by
  by_cases he : o' = o
  · subst he
    rwa [orComp_self, mul_one]
  · rw [show orComp o o' = -1 from if_neg fun h => he h.symm]
    obtain ⟨hinj, κ, hκ, hw⟩ := hB
    refine ⟨hinj, κ, fun L hL => ⟨(hκ L hL).1, (hκ L hL).2.1, fun {m q p} a b c ha hb hc hb0 hc0 l0 l1 l2 e e0 e1 e2 => ?_⟩, hw⟩
    have h1 := (hκ L hL).2.2 a b c ha hb hc hb0 hc0 l0 l1 l2 e e0 e1 e2
    obtain ⟨d1, d2⟩ := h.linOr_dim_carrier hn hR hs hya hsol o hL
    have hop := (linOr_opposite (isTameFredholm_rep hn hR).1.2 hs he L).resolve_right fun e => linOr_ne_junk d2 e.1
    -- the vectors `a`, `b`, `c` are independent
    have hker : ∀ i, Fin.append (Fin.append a b) c i ∈ LinearMap.ker L := fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · rw [Fin.append_left]; exact ha i
        · rw [Fin.append_right]; exact hb i
      · rw [Fin.append_right]; exact hc i
    have hli := linearIndependent_append₃ (τ 0) (τ 1) (fun i => (hc0 i).1) l0 l1
    have h3 := hop.frameSign_eq d2 (m := m + q + p) (e.trans d1.symm) (a := fun i => ⟨Fin.append (Fin.append a b) c i, hker i⟩) (LinearIndependent.of_comp (LinearMap.ker L).subtype hli)
    refine h3.trans ?_
    rw [show (frameSign (linOr (isTameFredholm_rep hn hR).1.2 hs o L) fun i => ((⟨Fin.append (Fin.append a b) c i, hker i⟩ : LinearMap.ker L).1).1) = _ from h1]
    ring

end PerturbationOver

/-- **The ends of the parts of a union with good ends are good.** -/
theorem Building.IsSplit.endsOK {par : orbits H → ZMod 2} {α : Building H 3 (δ.δ 0).δ} {ha : α.IsMarked} (ht : α.data.top = 0) {W₁ W₂ : Set α.dom.S} (hW : α.IsSplit ha W₁ W₂) (hα : α.cls.EndsOK par) :
    (Building.part hW.left).cls.EndsOK par ∧ (Building.part hW.right).cls.EndsOK par := by
  have h1 := hW.inv_add ht
  have e1 : (Building.part hW.left).cls.1.2.2.1 + (Building.part hW.right).cls.1.2.2.1 = α.cls.1.2.2.1 := (congrArg (fun i : Invariants H => i.2.1) h1).trans (add_zero _)
  have e2 : (Building.part hW.left).cls.1.2.2.2 + (Building.part hW.right).cls.1.2.2.2 = α.cls.1.2.2.2 := (congrArg (fun i : Invariants H => i.2.2) h1).trans (add_zero _)
  exact ⟨⟨hα.1.mono (e1 ▸ Multiset.le_add_right _ _), hα.2.mono (e2 ▸ Multiset.le_add_right _ _)⟩, ⟨hα.1.mono (e1 ▸ Multiset.le_add_left _ _), hα.2.mono (e2 ▸ Multiset.le_add_left _ _)⟩⟩

end SFT
