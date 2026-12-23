import GWMemoir.G1WA9
import GWMemoir.G1WC2
import Polyfold.Chapter16.IndexZeroNoBumpsUnconditional
import Polyfold.Chapter16.InvariantNoBumpsUnconditional

/-!
# The multisection of `P(4,6)` on the strong polyfold bundle

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 16.5.1,
16.5.4, 16.6.4 and Theorem 16.6.6.

## What is formalized (namespace `GWMemoir`)

* `norm_le_g1wLamT`, `pointwiseNorm_g1wLamW_le`: `N(Λ) ≤ 1` for the norm `N = ρ |v|`.
* `g1wT PM`, **`isControlledBy_g1wT`**, **`isInGeneralPositionWith_g1wT`**: the class `λ` of `Λ`, an
  sc⁺-multisection of `g1wBundle PM`, is controlled by `(g1wNorm PM, everything)` and in general
  position with `g1wFredholmSection hM`.
* `eq_g1wLamW_of_mk_eq`: `λ` has the representative `Λ` in the model `g1wStructure PM`, and no
  other.
* `canonicalGermInput_g1wRep`: the standing input of Theorem 16.6.6, for an orientation over the
  model `g1wRep hM`.
* `exists_canonical_g1wT_zero`, `exists_canonical_g1wT`: for compact `M`, a perturbed solution set
  of `λ` with the canonical orientation, in the cases `dim M = 0` and `dim M = m' + 1`.
* `g1wPt_multisection`, `g1wT2_multisection`: the two cases `M` a point and `M = T²`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Polyfold Polyfold.MPolyfold Filter

noncomputable section

namespace GWMemoir

open Polyfold.StrongBundle Polyfold.StrongPolyfoldBundle
  Polyfold.StrongPolyfoldBundleStructure Polyfold.SBLocalization

/-! ### The norm bound -/

/-- **`ρ |v| ≤ 1` on the support of `Λ`.** -/
theorem norm_le_g1wLamT {e : G1wTot} (h : 0 < g1wLamT e) : g1wNv e ≤ 1 := by
  obtain ⟨h2, h1⟩ := g1wbRho_mul_norm_le_of_g1wLam2_pos h
  have hn : ‖g1wCE (g1wV e)‖ = ‖(g1wCE (g1wV e)).1‖ := by
    rw [Prod.norm_def, h2, norm_zero, max_eq_left (norm_nonneg _)]
  change g1wRhoP (g1wP e) * ‖g1wCE (g1wV e)‖ ≤ 1
  rw [hn]
  exact h1

variable {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [SecondCountableTopology M] {PM : MPolyfold M} {n : ℕ}

/-- **`N(Λ) ≤ 1`** (Definition 13.2.3). -/
theorem pointwiseNorm_g1wLamW_le (x : (g1wAM PM).Obj) :
    pointwiseNorm (g1wNM PM) (g1wLamW PM) x ≤ 1 := by
  have hΛ := isScPlusMultisection_g1wLamW (PM := PM)
  refine csSup_le ((hΛ.suppAt_nonempty x).image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [normW_of_mem _ (hΛ.suppAt_subset_oneSet x hw), g1wNM_eq]
  exact norm_le_g1wLamT hw.2

/-! ### The class -/

variable (PM) in
/-- **The sc⁺-multisection `λ` of the strong polyfold bundle `g1wBundle PM`**, the class of `Λ`
(Definition 16.5.1). -/
def g1wT : ScPlusMultisection (g1wBundle PM) :=
  ⟦ofFunctor (g1wStructure PM) rfl (g1wLamW PM) isScPlusMultisection_g1wLamW⟧

/-- **`λ` is controlled by `(n, everything)`** (Definition 16.5.4). -/
theorem isControlledBy_g1wT :
    (g1wT PM).IsControlledBy (g1wNorm PM) (univ : Set (g1wAM PM).X.OrbitSpace) := by
  refine ⟨fun z => ?_, subset_univ _⟩
  obtain ⟨x, rfl⟩ := (g1wStructure PM).surjective_γπ z
  set b := ofFunctor (g1wStructure PM) rfl (g1wLamW PM) isScPlusMultisection_g1wLamW
  have h := normLam_eq (c := g1wBundle PM) (S := g1wStructure PM) rfl (g1wNorm PM) (g1wLamW PM)
    b.lam x fun w _ => b.comm w
  rw [normOf_g1wNorm] at h
  exact h.le.trans (pointwiseNorm_g1wLamW_le x)

/-- **`(f, λ)` is in general position** (Definition 16.6.4). -/
theorem isInGeneralPositionWith_g1wT (hM : IsLocallyRn PM n) :
    (g1wFredholmSection hM).1.IsInGeneralPositionWith (g1wT PM) :=
  ⟨g1wRep hM, g1wLamW PM, isScPlusMultisection_g1wLamW, rfl, rfl, isInGeneralPosition_g1wLamW hM⟩

/-- **The representative of `λ` in the model `g1wStructure PM` is `Λ`.** -/
theorem eq_g1wLamW_of_mk_eq {Λ : (g1wAM PM).W → ℚ≥0}
    (hΛ : IsScPlusMultisection (g1wAM PM) Λ)
    (h : (⟦ofFunctor (g1wStructure PM) rfl Λ hΛ⟧ : ScPlusMultisection (g1wBundle PM)) = g1wT PM) :
    Λ = g1wLamW PM := by
  funext w
  have h1 := congrFun (congrArg ScPlusMultisection.toFun h)
    ((g1wStructure PM).Γ ((g1wStructure PM).A.E.toEpGroupoid.π w))
  have ca := (ofFunctor (g1wStructure PM) rfl Λ hΛ).comm w
  have cb := (ofFunctor (g1wStructure PM) rfl (g1wLamW PM) isScPlusMultisection_g1wLamW).comm w
  exact ca.symm.trans (h1.trans cb)

/-! ### Perturbed solution sets with the canonical orientation -/

/-- **The standing input of Theorem 16.6.6**: tame germ data and the index `n = dim M`, for an
orientation of `f` over the model `g1wRep hM`. -/
theorem canonicalGermInput_g1wRep (hM : IsLocallyRn PM n)
    {o : OrientationRep (g1wFredholmSection hM)} (ho : o.a = g1wRep hM) :
    CanonicalGermInput o n := by
  have h1 : (g1wRep hM).S.A.B.IsScFredholmSectionTame (g1wRep hM).F :=
    isScFredholmSectionTame_g1wFM hM
  have h2 : ∀ x ∈ (g1wRep hM).S.A.X.PObj.smoothSet,
      (g1wRep hM).S.A.B.IsIndexAt (g1wRep hM).F x (n : ℤ) := fun x _ => isIndexAt_g1wFM hM x
  exact ⟨by rw [ho]; exact h1, by rw [ho]; exact h2⟩

/-- **`dim M = 0`: `λ` is admissible and has a canonically oriented perturbed solution set**, for
every orientation of `f` with the standing input. -/
theorem exists_canonical_g1wT_zero [CompactSpace M] (hM : IsLocallyRn PM 0)
    {o : OrientationRep (g1wFredholmSection hM)} (H : CanonicalGermInput o 0) :
    ∃ Q : PointOrientedPerturbation (g1wFredholmSection hM).1, Q.t = g1wT PM ∧
      Q.IsAdmissible (g1wNorm PM) (univ : Set (g1wAM PM).X.OrbitSpace) ∧
      IsCanonicalPointSolutionSet o Q :=
  theorem_16_6_6_index_zero_solutionSet_noBumps (g1wBundle_boundary_eq_empty hM)
    isAuxNorm_g1wNorm isOpen_univ (controlsCompactness_g1wNorm hM) H (g1wT PM)
    isControlledBy_g1wT (isInGeneralPositionWith_g1wT hM)

/-- **`dim M = m' + 1`: `λ` is admissible and has a canonically oriented perturbed solution set**,
for every orientation of `f` with the standing input. -/
theorem exists_canonical_g1wT [CompactSpace M] {m' : ℕ} (hM : IsLocallyRn PM (m' + 1))
    {o : OrientationRep (g1wFredholmSection hM)} (H : CanonicalGermInput o (m' + 1)) :
    ∃ Q : OrientedPerturbation (g1wFredholmSection hM).1 m', Q.t = g1wT PM ∧
      Q.IsAdmissible (g1wNorm PM) (univ : Set (g1wAM PM).X.OrbitSpace) ∧
      IsCanonicalSolutionSet o Q :=
  theorem_16_6_6_solutionSet_noBumps (g1wBundle_boundary_eq_empty hM)
    isAuxNorm_g1wNorm isOpen_univ (controlsCompactness_g1wNorm hM) H (g1wT PM)
    isControlledBy_g1wT (isInGeneralPositionWith_g1wT hM)

/-! ### The two cases -/

/-- For `M` with at most one point the perturbed solutions are one orbit. -/
theorem g1w_π_eq_of_subsingleton [Subsingleton M] {x : G1wObj × M}
    (h : 0 < g1wLamW PM (g1wFM PM x)) (m : M) : (g1wXM PM).π (g1wOne, m) = (g1wXM PM).π x := by
  obtain ⟨m', hm'⟩ := g1w_exists_π_eq h
  rwa [Subsingleton.elim m' m] at hm'

/-- **`M` a point**: `λ` is controlled and in general position; the perturbed solutions are the
orbit of `(1, z = 1, w = 0)`, of weight `2/24` and with isotropy group of order `2`. -/
theorem g1wPt_multisection :
    (g1wT (rnPolyfold 0)).IsControlledBy (g1wNorm (rnPolyfold 0)) univ ∧
      (g1wFredholmSection (isLocallyRn_rn 0)).1.IsInGeneralPositionWith (g1wT (rnPolyfold 0)) ∧
      (∀ x : G1wObj × (Fin 0 → ℝ), 0 < g1wLamW (rnPolyfold 0) (g1wFM (rnPolyfold 0) x) ↔
        (g1wXM (rnPolyfold 0)).π (g1wOne, 0) = (g1wXM (rnPolyfold 0)).π x) ∧
      g1wLamW (rnPolyfold 0) (g1wFM (rnPolyfold 0) (g1wOne, 0)) = 2 / 24 ∧
      Nat.card ((g1wXM (rnPolyfold 0)).Isotropy (g1wOne, 0)) = 2 := by
  refine ⟨isControlledBy_g1wT, isInGeneralPositionWith_g1wT _, fun x => ?_,
    g1wLamW_g1wFM_one _, card_isotropy_g1wXM_one _⟩
  obtain ⟨p, m⟩ := x
  obtain rfl : m = 0 := Subsingleton.elim _ _
  exact g1wLamW_g1wFM_pos_iff_π p 0

/-- **`M = T²`**: `λ` is controlled and in general position; the perturbed solution set in the
orbit space is the injective continuous image of `T²` under
`m ↦ |(1, z = 1, w = 0, m)|`. -/
theorem g1wT2_multisection :
    (g1wT g1wPT2).IsControlledBy (g1wNorm g1wPT2) univ ∧
      (g1wFredholmSection isLocallyRn_g1wPT2).1.IsInGeneralPositionWith (g1wT g1wPT2) ∧
      (Continuous fun m : G1wT2 => (g1wXM g1wPT2).π (g1wOne, m)) ∧
      (Injective fun m : G1wT2 => (g1wXM g1wPT2).π (g1wOne, m)) ∧
      (g1wXM g1wPT2).π '' {x : G1wObj × G1wT2 | 0 < g1wLamW g1wPT2 (g1wFM g1wPT2 x)} =
        range fun m : G1wT2 => (g1wXM g1wPT2).π (g1wOne, m) :=
  ⟨isControlledBy_g1wT, isInGeneralPositionWith_g1wT _, continuous_g1w_π_one,
    injective_g1w_π_one, g1w_image_solutions⟩

end GWMemoir
