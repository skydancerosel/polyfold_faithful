import SFT.Marked.GermFormula
import SFT.Marked.LocalProduct
import SFT.Marked.SheetBranches
import SFT.Marked.CutInjective
import SFT.Marked.JoinLimit

/-!
# Solutions with two floors near one of them, and the integrals over the sheets at a floor

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.6–1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 14; HWZ, *Polyfold and Fredholm Theory* (2021), §9.5.

* `isReducedVec_of_degIndex_eq_zero`: at the points with degeneracy index `0` all tangent vectors are reduced.
* `exists_nhds_class`: in the domain `U(x)` of a natural representation the objects whose classes are near the class of `x` are near `x`.
* `floorValue C o x η K`: the sum of the integrals of `η` over the parts over `K` of the oriented sheets at `x`; in the dimension `0` it is the value at `x`, with the signs of the branches, if the class of `x` is in `K`. **`sum_partInteg_eq`**: it is the sum of the numbers `partInteg` of the sheets.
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
open SFT.ConsistentPerturbation (branchSum)

noncomputable section

universe u

namespace Polyfold

theorem partInteg_of_pos {A : EP.{u}} {n : ℕ} (hn : 0 < n) (M : Set A.Obj) (o : A.X.PObj.SubmanifoldOrientation M n) (α : A.X.epForms n) (x₀ : A.X.PObj.Level 1) {K K' : Set A.Obj} (hK : K ∩ M = K') :
    SFT.partInteg M o α x₀ K = (A.epFormsInftyEval n).msInteg (A.epFormsInftyOf n 0 α) M o.tangent K' := hK ▸ if_neg hn.ne'

/-- At a smooth point with the degeneracy index `0` every tangent vector is reduced. -/
theorem MPolyfold.isReducedVec_of_degIndex_eq_zero {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} (hP : P.IsTame) {x : P.Level 1} (hs : P.levelVal 1 x ∈ P.smoothSet) (hd : P.degIndex (P.levelVal 1 x) = 0)
    {α : P.TangentSpace} (hα : P.levelVal 1 (P.tangentProj α) = P.levelVal 1 x) : P.IsReducedVec (P.levelVal 1 x) α := by
  obtain ⟨c⟩ := P.nonempty_presentedChart (P.levelVal 1 x)
  have hα' : P.tangentProj α = x := P.levelVal_injective 1 hα
  have h1 := quotDim_reducedTangentFiber hP hs c
  rw [hd] at h1
  set B := reducedTangentFiber c.isChart c.mem_source c.T with hB
  let φ : P.tangentFiber x →ₗ[ℝ] (Fin c.n → ℝ) := (LinearMap.fst ℝ (Fin c.n → ℝ) (c.W 0)) ∘ₗ (c.T 0 : c.φ.model.E 0 →ₗ[ℝ] (Fin c.n → ℝ) × c.W 0) ∘ₗ (fiberCoord c.isChart c.mem_source : P.tangentFiber x →ₗ[ℝ] c.φ.model.E 0)
  have hker : LinearMap.ker φ ≤ B := fun β hβ => by
    refine (mem_minimalSubspaceWith c.T).2 fun i _ => ?_
    exact congrFun (LinearMap.mem_ker.1 hβ) i
  have hfin : FiniteDimensional ℝ (P.tangentFiber x ⧸ B) := by
    have : FiniteDimensional ℝ (P.tangentFiber x ⧸ LinearMap.ker φ) := (LinearMap.quotKerEquivRange φ).symm.finiteDimensional
    exact Module.Finite.of_surjective (Submodule.factor hker) (Submodule.factor_surjective hker)
  have h2 : finrank ℝ (P.tangentFiber x ⧸ B) = 0 := by
    rw [← h1, quotDim]
    exact (LinearEquiv.finrank_eq (Submodule.Quotient.equiv _ _ Submodule.topEquiv (by
      ext β
      simp))).symm
  have h3 : B = ⊤ := by
    have := Module.finrank_zero_iff.1 h2
    exact Submodule.Quotient.subsingleton_iff.1 this
  have h4 : (⟨α, hα'⟩ : P.tangentFiber x) ∈ B := h3 ▸ Submodule.mem_top
  exact (P.isReducedVec_iff c hα).2 h4

end Polyfold

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions}

theorem isOpenMap_g (R : CRRep δ) : IsOpenMap R.g := R.S.γ.isOpenMap.comp R.S.A.X.proposition_7_1_8

/-- **Objects of `U(x)` with classes near the class of `x` are near `x`.** -/
theorem exists_nhds_class {x : R.S.A.Obj} (r : R.S.A.X.NaturalRep x) {V : Set R.S.A.Obj} (hV : V ∈ 𝓝 x) : ∃ W : Set (BldSpace δ), IsOpen W ∧ R.g x ∈ W ∧ ∀ y ∈ r.U, R.g y ∈ W → y ∈ V := by
  obtain ⟨V₀, h1, h2, h3⟩ := _root_.mem_nhds_iff.1 hV
  obtain ⟨r', h4, h5, -⟩ := EpGroupoid.exists_naturalRep_shrink _ r h2 h3
  refine ⟨R.g '' r'.U, isOpenMap_g R _ r'.isOpen_U, ⟨x, r'.mem_U, rfl⟩, fun y hy hyW => h1 (h4 ?_).1⟩
  obtain ⟨z, hz, h6⟩ := hyW
  exact mem_of_π_mem_image_of_invariant r (fun a ha => (h4 ha).2) (fun g => h5 ▸ r'.mapsTo_Φ g) hy ⟨z, hz, (g_eq_iff R).1 h6⟩

/-! ## 1. The integrals over the sheets at a floor -/

open Classical in
/-- **The integral of `η` over the parts over `K` of the oriented sheets at `x`.** In the dimension `0` it is the value of `η` at `x`, multiplied by the sum of the weights of the branches with their signs, if the class of `x` is in `K`. -/
def floorValue (Λ : FormSpace δ → ℚ≥0) (o : PtOrientation R hn hR) {m : ℕ} {Θ : R.S.A.Obj → ℚ} {x : R.S.A.X.PObj.Level 1} (C : R.S.A.X.OrientedTameStructure m Θ (R.S.A.X.PObj.levelVal 1 x)) (η : EpForm R m) (K : Set (BldSpace δ)) : ℝ :=
  if m = 0 then if R.g (R.S.A.X.PObj.levelVal 1 x) ∈ K then ptValue Λ o η x else 0
  else ∑ i, (C.σ i : ℝ) * (R.S.A.baseEP.epFormsInftyEval m).msInteg (R.S.A.baseEP.epFormsInftyOf m 0 η) (C.M i) (C.orient i).tangent (R.g ⁻¹' K ∩ C.M i)

theorem floorValue_of_pos {o : PtOrientation R hn hR} {m : ℕ} (hm : 0 < m) {Θ : R.S.A.Obj → ℚ} {x : R.S.A.X.PObj.Level 1} (C : R.S.A.X.OrientedTameStructure m Θ (R.S.A.X.PObj.levelVal 1 x)) (η : EpForm R m) (K : Set (BldSpace δ)) : floorValue Λ o C η K =
    ∑ i, (C.σ i : ℝ) * (R.S.A.baseEP.epFormsInftyEval m).msInteg (R.S.A.baseEP.epFormsInftyOf m 0 η) (C.M i) (C.orient i).tangent (R.g ⁻¹' K ∩ C.M i) := if_neg hm.ne'

open Classical in
theorem floorValue_zero {o : PtOrientation R hn hR} {Θ : R.S.A.Obj → ℚ} {x : R.S.A.X.PObj.Level 1} (C : R.S.A.X.OrientedTameStructure 0 Θ (R.S.A.X.PObj.levelVal 1 x)) (η : EpForm R 0) (K : Set (BldSpace δ)) : floorValue Λ o C η K = if R.g (R.S.A.X.PObj.levelVal 1 x) ∈ K then ptValue Λ o η x else 0 := if_pos rfl

namespace PerturbationOver

variable (h : PerturbationOver R 𝒰 Λ)

include h in
/-- **The sum of the integrals over the sheets at a floor.** The set `K₀` contains the same points of the sheets as the preimage of `K`. -/
theorem sum_partInteg_eq {o : PtOrientation R hn hR} {a : BClass H} {V : Set R.S.A.Obj} (hV : V ⊆ classPart R 𝒰 a) {m : ℕ} {x : R.S.A.X.PObj.Level 1} (C : R.S.A.X.OrientedTameStructure m (V.indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x))
    (hC : C.Represents (extT V (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) o))) (hpos : 0 < (V.indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x)) (η : EpForm R m) {K : Set (BldSpace δ)} {K₀ : Set R.S.A.Obj} (hK : ∀ y ∈ C.U, y ∈ K₀ ↔ R.g y ∈ K) :
    ∑ j, (C.σ j : ℝ) * partInteg (A := R.S.A.baseEP) (C.M j) (C.orient j) η x K₀ = floorValue Λ o C η K := by
  classical
  obtain ⟨j₀, hj₀⟩ := (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure C.mem_U).1 hpos
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [floorValue_zero]
    have h0 : ∀ j, partInteg (A := R.S.A.baseEP) (C.M j) (C.orient j) η x K₀ = if R.S.A.X.PObj.levelVal 1 x ∈ K₀ then (if ((C.orient j).frames (R.S.A.X.PObj.levelVal 1 x)).Nonempty then 1 else -1) * η.1 x (fun _ => 0) else 0 := fun j => if_pos rfl
    simp only [h0]
    by_cases hx : R.g (R.S.A.X.PObj.levelVal 1 x) ∈ K
    · have hx' := (hK _ C.mem_U).2 hx
      simp only [if_pos hx, if_pos hx', ← mul_assoc]
      rw [← Finset.sum_mul, ptValue]
      congr 1
      have hys := (C.isSmoothSubmanifold j₀).subset_smoothSet hj₀
      obtain ⟨h1, ⟨k⟩, -⟩ := h.branch_data (hF := (isTameFredholm_rep hn hR).1) (isTameFredholm_rep hn hR).2 hV hC hj₀
      have h2 := OrientedTameStructure.sum_sheets_eq (isTameFredholm_rep hn hR).1 (hasScPlusSectionsThrough_rep R) o k k.mem_U hys C h1 zeroSign
      have h3 : branchSum R Λ (ptSign o x) = (linearization R.F (pullΛ R Λ) x).sum fun L q => (q : ℚ) * zeroSign (linOr (isTameFredholm_rep hn hR).1.2 hys (o _ hys) L) := Finset.sum_congr rfl fun L _ => congrArg (_ * ·) (dif_pos hys)
      rw [h3, ← h2]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [if_pos (C.mem_M j)]
      push_cast
      refine congrArg _ ?_
      have h4 : zeroSign ((C.orient j).tangent (R.S.A.X.PObj.levelVal 1 x)) = if ((C.orient j).frames (R.S.A.X.PObj.levelVal 1 x)).Nonempty then 1 else -1 := by
        refine if_pos ⟨rfl, ?_⟩
        obtain ⟨L, -, -, h5⟩ := h.exists_branch_sheet (hF := (isTameFredholm_rep hn hR).1) (isTameFredholm_rep hn hR).2 hV hys C hC (C.mem_M j)
        exact ⟨_, h5.superset ⟨0, (LinearMap.ker L).zero_mem, rfl⟩⟩
      rw [h4]
      split_ifs <;> simp
    · have hx' := fun h' => hx ((hK _ C.mem_U).1 h')
      simp only [if_neg hx, if_neg hx', mul_zero, Finset.sum_const_zero]
  · refine Eq.trans ?_ (floorValue_of_pos hm C η K).symm
    refine Finset.sum_congr rfl fun j _ => congrArg (fun t : ℝ => (C.σ j : ℝ) * t) ?_
    exact partInteg_of_pos (A := R.S.A.baseEP) hm (C.M j) (C.orient j) η x (ext fun y => and_congr_left fun hy => hK y (C.subset_U j hy))

end PerturbationOver

end SFT
