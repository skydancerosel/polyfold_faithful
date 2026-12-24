import GWMemoir.General.Theorem112Integral

/-!
# Theorem 1.12 for negative index

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.4, Theorem 1.12; HWZ, *Polyfold and Fredholm Theory*
(Springer 2021), Definitions 15.2.1, 15.2.4, 15.3.4, Corollary 15.3.10 and Theorem 16.6.6.

If the index `d = 2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m` is negative, the solution set `S(∂̄_J, λ)` is empty for every admissible
perturbation `λ`, so that the integral of Theorem 1.12 is taken over the empty set and the invariant is `0`.

The admissible perturbations are those of Theorem 16.6.6: `(n, U)` controls the compactness of the section `f`, and `λ` is an
sc⁺-multisection controlled by `(n, U)` such that `(f, λ)` is in general position.  These notions do not refer to the index.  The
solution set of `(f, λ)` is the set of all `z` with `λ(f(z)) > 0`, the support of `λ ∘ f` (`perturbedSolutionSet`).

The reason is the following.  Let `x` be a solution and `s` a local sc⁺-section of `λ` with `f(x) = s(x)`.  The linearization
`(f - s)'(x)` is an sc-Fredholm operator of index `d`, and it is surjective because of the general position.  Hence `d` is the dimension of
its kernel, and `d ≥ 0`.

## Main results

* `kernelBranching_dim_eq`, `index_nonneg_of_isInGeneralPosition`: the index at a solution in general position is a dimension;
* **`perturbedSolutionSet_eq_empty`**, `exists_admissible_multisection`: for an sc-Fredholm section of negative index of a strong
  polyfold bundle all these solution sets are empty, and admissible `λ` exist for every pair `(n, U)` which controls the compactness;
* `HasEmptyPerturbations s`: such pairs `(n, U)` exist, for each of them admissible `λ` exist, and all solution sets are empty;
* **`theorem_1_12_negative_index`**: this holds for `∂̄_J` if `d < 0`, for every covering as in `theorem_1_12_classes`;
* **`theorem_1_12_integral_negative`**: the same without hypotheses, all choices made, as in `theorem_1_12_integral`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module
open Polyfold Polyfold.StrongBundle Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization

noncomputable section

namespace GWMemoir.General

/-! ## 1. The index at a solution in general position -/

section Model

universe u

open StrongRetr MPolyfold Linearization15 EpGroupoid

variable {A : SEP.{u}} {f : A.Obj → A.W} {Λ : A.W → ℚ≥0} {x : A.Obj}

/-- The sheets of a local branching structure of `Λ ∘ f` which is described by kernels have the dimension `ind(f, x)`, for an index
in `ℤ`: `T_xMᵢ` is the kernel of the surjective operator `(f - sᵢ)'(x)`. -/
theorem kernelBranching_dim_eq (K : KernelBranching A f Λ x) (hf : A.B.IsScFredholmSection f)
    (hsec : A.B.HasScPlusSectionsThrough) {d : ℤ} (hidx : A.B.IsIndexAt f x d) (i : K.ι) : (K.dim i : ℤ) = d := by
  have hx : x ∈ K.M i := K.mem_M i
  set p := K.pt (K.mem_O hx) (K.smooth i x hx) with hp
  have hL := subOp_mem_linSet hf K.isOpen_O (K.isScPlus i) p (K.chart_subset x) (K.eq_of_mem hx) (K.smooth i x hx) hsec
  obtain ⟨hF, hi⟩ := p.fredholmIndex_of_mem_linSet hf hidx hL
  have h1 := finrank_ker_eq_fredholmIndex_of_surjective hF (K.surj hf hx)
  have h2 := K.finrank_ker hf hx
  have h3 := (Submodule.equivMapOfInjective (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0)
    Subtype.val_injective (LinearMap.ker ((subOp hf.isScSmooth (K.isScPlus i) p
      (K.chart_subset x) (K.eq_of_mem hx) : ↥p.T →L[ℝ] ↥p.K) : ↥p.T →ₗ[ℝ] ↥p.K))).finrank_eq
  rw [← h2, ← h3]
  exact h1.trans hi

/-- **At a solution of `(f, Λ)` in general position the index is not negative.** -/
theorem index_nonneg_of_isInGeneralPosition (hF : A.E.IsScFredholmSectionFunctor f) (hft : A.B.IsScFredholmSectionTame f)
    (hsec : A.B.HasScPlusSectionsThrough) (hΛ : IsScPlusMultisection A Λ) (hgp : IsInGeneralPosition A f Λ)
    (hpos : 0 < Λ (f x)) {d : ℤ} (hidx : A.B.IsIndexAt f x d) : 0 ≤ d := by
  obtain ⟨K⟩ := exists_kernelBranching hF hft (isGoodPositionAt_of_isInGeneralPosition hF hft hΛ hgp hpos)
  have hne : Nonempty K.ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 := K.eq_sum x K.mem_U
    rw [Finset.sum_of_isEmpty] at h0
    have : (0 : ℚ) < (Λ (f x) : ℚ) := by exact_mod_cast hpos
    exact this.ne' h0
  obtain ⟨i⟩ := hne
  rw [← kernelBranching_dim_eq K hF.2 hsec hidx i]
  exact Int.natCast_nonneg _

end Model

/-! ## 2. Sections of strong polyfold bundles -/

section Bundle

universe u

open StrongPolyfoldBundleStructure

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z} {c : StrongPolyfoldBundle p}

/-- **The solution set `S(f, λ)`** of a section `f` and an sc⁺-multisection `λ`: all `z` with `λ(f(z)) > 0`. -/
def perturbedSolutionSet (s : FredholmSection c) (t : ScPlusMultisection c) : Set Z :=
  {z | 0 < perturbedFun s.1 t z}

/-- **For negative index the solution set of `(f, λ)` is empty** if `(f, λ)` is in general position. -/
theorem perturbedSolutionSet_eq_empty (hbump : c.polyfold.AdmitsBumpFunctions) (s : FredholmSection c) (a : SectionRep c)
    (ha : ⟦a⟧ = s.1) (hft : a.S.A.B.IsScFredholmSectionTame a.F) {d : ℤ} (hd : d < 0)
    (hidx : ∀ x ∈ a.S.A.X.PObj.smoothSet, a.S.A.B.IsIndexAt a.F x d) (t : ScPlusMultisection c)
    (hgp : s.1.IsInGeneralPositionWith t) : perturbedSolutionSet s t = ∅ := by
  obtain ⟨Λ, hΛ, hl⟩ := exists_functor_rep t a.hS
  have hgpΛ := (ScSection.isInGeneralPositionWith_iff_of_rep s.1 s.2 t a ha hΛ hl).1 hgp
  have hF := (s.1.isFredholm_iff.1 s.2) a ha
  have hb : a.S.A.X.PObj.AdmitsBumpFunctions :=
    (c.polyfold.definition_16_1_5_one).1 hbump a.S.toPolyfoldStructure (toPolyfoldStructure_mem a.hS)
  refine eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨x, rfl⟩ := a.S.surjective_γπ z
  have e : perturbedFun s.1 t (a.S.γ (a.S.A.X.π x)) = ((Λ (a.F x) : ℚ≥0) : ℚ) := by
    rw [← ha]
    change ((t.toFun (a.f (a.S.γ (a.S.A.X.π x))) : ℚ≥0) : ℚ) = _
    rw [lam_f_eq a.comm hl x]
  have hpos : 0 < Λ (a.F x) := by
    have h : 0 < perturbedFun s.1 t (a.S.γ (a.S.A.X.π x)) := hz
    rw [e] at h
    exact_mod_cast h
  exact absurd hd (not_lt.2 (index_nonneg_of_isInGeneralPosition hF hft
    (MPolyfold.AdmitsBumpFunctions.hasScPlusSectionsThrough hb) hΛ hgpΛ hpos (hidx x (mem_smoothSet_of_pos hft hΛ hpos))))

/-- **Admissible sc⁺-multisections exist** for every pair `(n, U)` which controls the compactness of `f` (Corollary 15.3.10 (1)), for
every index. -/
theorem exists_admissible_multisection (hbump : c.polyfold.AdmitsBumpFunctions) (hbd : c.polyfold.boundary = ∅)
    (s : FredholmSection c) (hcs : s.1.HasCompactSolutionSet) (a : SectionRep c) (ha : ⟦a⟧ = s.1)
    (hft : a.S.A.B.IsScFredholmSectionTame a.F) {n : Y → ℝ} {U : Set Z} (hcc : s.1.ControlsCompactness n U) :
    ∃ t : ScPlusMultisection c, t.IsControlledBy n U ∧ s.1.IsInGeneralPositionWith t := by
  have hF := (s.1.isFredholm_iff.1 s.2) a ha
  have hb : a.S.A.X.PObj.AdmitsBumpFunctions :=
    (c.polyfold.definition_16_1_5_one).1 hbump a.S.toPolyfoldStructure (toPolyfoldStructure_mem a.hS)
  have hSa : a.S.A.E.HasCompactSolutionSetEp a.F := by
    rw [← a.hasCompactSolutionSet_iff, ha]; exact hcs
  have hcca := (a.controlsCompactness_iff hcc.1 hcc.2.1).1 (by rw [ha]; exact hcc)
  obtain ⟨Λ, hreg, hgp, -⟩ := corollary_15_3_10_1 (degIndex_eq_zero_of_boundary_eq_empty hbd a.hS) a.S.paracompact
    (a.S.A.X.theorem_12_3_2_1.2 hb) hF hft hSa hcca
  exact ⟨⟦ofFunctor a.S a.hS Λ hreg.2.1.1⟧,
    isControlledBy_of_isRegularPerturbation a hreg.2.1.1 (fun x => (hreg.2.2.2.1 x).le) hreg.2.2.1,
    a, Λ, hreg.2.1.1, ha, rfl, hgp⟩

/-- Pairs `(n, U)` which control the compactness exist (Proposition 16.3.10, Theorem 16.6.4). -/
private lemma exists_controlling_pair {s : FredholmSection c} (hcs : s.1.HasCompactSolutionSet) :
    ∃ (n : Y → ℝ) (U : Set Z), s.1.ControlsCompactness n U := by
  obtain ⟨n, hn⟩ := proposition_16_3_10 (c := c)
  have hprop : s.1.IsProper := ((theorem_16_6_4 s).out 0 1).1 hcs
  obtain ⟨U, hU, hsU, hcpt⟩ := hprop.2 n hn
  exact ⟨n, U, hn, hU, hsU, hcpt⟩

/-- **The perturbed solution sets of the section `f` are empty**, for all admissible perturbations, and the admissible perturbations
exist.  This is the content of Theorem 1.12 for negative index. -/
structure HasEmptyPerturbations (s : FredholmSection c) : Prop where
  /-- Pairs which control the compactness exist. -/
  exists_pair : ∃ (n : Y → ℝ) (U : Set Z), s.1.ControlsCompactness n U
  /-- For each of them there are controlled sc⁺-multisections in general position. -/
  exists_multisection : ∀ (n : Y → ℝ) (U : Set Z), s.1.ControlsCompactness n U →
    ∃ t : ScPlusMultisection c, t.IsControlledBy n U ∧ s.1.IsInGeneralPositionWith t
  /-- For all of these the solution set is empty. -/
  eq_empty : ∀ (n : Y → ℝ) (U : Set Z), s.1.ControlsCompactness n U → ∀ t : ScPlusMultisection c, t.IsControlledBy n U →
    s.1.IsInGeneralPositionWith t → perturbedSolutionSet s t = ∅

/-- **An sc-Fredholm section of negative index with compact solution set** has empty perturbed solution sets. -/
theorem hasEmptyPerturbations_of_index_neg (hbump : c.polyfold.AdmitsBumpFunctions) (hbd : c.polyfold.boundary = ∅)
    (s : FredholmSection c) (hcs : s.1.HasCompactSolutionSet) (a : SectionRep c) (ha : ⟦a⟧ = s.1)
    (hft : a.S.A.B.IsScFredholmSectionTame a.F) {d : ℤ} (hd : d < 0)
    (hidx : ∀ x ∈ a.S.A.X.PObj.smoothSet, a.S.A.B.IsIndexAt a.F x d) : HasEmptyPerturbations s :=
  ⟨exists_controlling_pair hcs, fun _ _ h => exists_admissible_multisection hbump hbd s hcs a ha hft h,
    fun _ _ _ t _ hgp => perturbedSolutionSet_eq_empty hbump s a ha hft hd hidx t hgp⟩

end Bundle

/-! ## 3. Theorem 1.12 for negative index -/

open GoodData GoodData.UniformizingDomain LiftedChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

section Covering

variable (h213 : Theorem_2_13 Unit .exponential) (hJ : IsCompatible om J) (h0 : 0 < δ 0)
  (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) (g : ℤ)
  (c : Module.Dual ℝ (DeRhamH2 E Q)) (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ))
  {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A)

include h213 hmono hlt hA in
/-- **Memoir Theorem 1.12, negative index.**  Let `2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m = d < 0`, and let `(n, U)` control the compactness of
the section `∂̄_J` of `W → Z_{g,m,A}`.  Then sc⁺-multisections `λ` which are controlled by `(n, U)` and in general position to `∂̄_J`
exist, and for all of them the solution set `S(∂̄_J, λ)` is empty. -/
theorem theorem_1_12_negative_index {d : ℤ} (hd : IsExpectedIndex m J g c d) (hneg : d < 0) :
    HasEmptyPerturbations (gwSection h0 h1 g c D A hcov hest) :=
  hasEmptyPerturbations_of_index_neg
    (type_bump h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A))
    (type_boundary h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)) _
    (compact_solutionSet_gwSection h213 hJ h0 h1 hmono hlt g c D A hcov hest)
    (gwOrientation hJ h0 h1 g c D A hcov hest hA).a (gwOrientation hJ h0 h1 g c D A hcov hest hA).ha
    (g2cCR_theorem_1_11 (isZhou_type D.metrizable_natTop) (isEffective_type D.metrizable_natTop) _ _ _ _ _
      (type_crProps h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest)).1
    hneg (isIndexAt_gwSection h213 h0 h1 hmono hlt g c D A hcov hest hd rfl)

end Covering

/-- **Memoir Theorem 1.12, negative index**, without further hypotheses and with all choices made: for `d < 0` the solution sets
`S(∂̄_J, λ)` of all admissible perturbations are empty, and admissible perturbations exist. -/
theorem theorem_1_12_integral_negative (hJ : IsCompatible om J) (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi)
    (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q)) {d : ℤ}
    (hd : IsExpectedIndex m J g c d) (hneg : d < 0) :
    ∃ (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) (κ : Type) (_ : Countable κ)
      (A : κ → LiftedChart om m δ J)
      (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
        Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
      (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (_ : CoversSmoothPart hJ.isTame A),
      HasEmptyPerturbations (gwSection h0 h1 g c D A hcov hest) := by
  have D := polyfoldData_of_theorem_2_13 (om := om) (m := m) (theorem_2_13 Unit) h0 hmono hlt
  obtain ⟨κ, hκ, A, hest, hcov, hA⟩ := exists_covering_of_theorem_2_13 (m := m) (theorem_2_13 Unit) hJ h0 hmono hlt
  exact ⟨D, κ, hκ, A, hcov, hest, hA, theorem_1_12_negative_index (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D A hcov hest hA hd hneg⟩

end GWMemoir.General
