import GWMemoir.G1WE2
import Polyfold.Chapter16.IndexZeroUnconditional
import Polyfold.Chapter16.InvariantUnconditional
import Polyfold.Chapter15.CylinderGlue

/-!
# The count over a point for every pair that controls compactness

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Theorem 16.6.6
(p. 739) and the last paragraph of the proof of Corollary 15.3.10 (p. 700).

## What is formalized (namespace `GWMemoir`)

* `controlsCompactness_max_pair`, `isControlledBy_of_max_left`, `isControlledBy_of_max_right`: if
  `(n, U)` and `(n', U')` control the compactness of `f`, so does `(max(n, n'), U ∩ U')`, and a
  multisection controlled by it is controlled by both.
* **`count_eq_of_pairs`**, **`integral_eq_of_pairs`**: for a polyfold with bump functions and
  without boundary, canonically oriented perturbed solution sets which are admissible for two
  different pairs have the same count (index `0`) and the same integral (index `m + 1`) of a
  closed form.
* **`g1w_count_eq`**: for `M` a point, every pair `(n, U)` that controls compactness and every
  admissible canonically oriented `Q`, the count of a closed `0`-form `τ` is `∓ (1/24) τ(x)` at
  `x = ((1, z = 1, w = 0), m)`; the effective count is the same.
* **`g1wPt_count_one_of_pos`**, **`g1wPt_count_one_of_neg`**: the count of the constant form `1`
  is `-1/24` if the orientation is positive at the identity, and `1/24` if it is not.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Polyfold Polyfold.MPolyfold Filter

noncomputable section

namespace GWMemoir

open Polyfold.StrongBundle Polyfold.StrongPolyfoldBundle
  Polyfold.StrongPolyfoldBundleStructure Polyfold.SBLocalization Polyfold.EpGroupoid
  Polyfold.PolyfoldClass

/-! ### Two pairs that control compactness -/

section Pairs

universe u

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z}
  {c : StrongPolyfoldBundle p}

/-- `max(n, n')` of two auxiliary norms is one (Definition 16.3.9). -/
theorem isAuxNorm_max_pair {n n' : Y → ℝ} (h : c.IsAuxNorm n) (h' : c.IsAuxNorm n') :
    c.IsAuxNorm fun y => max (n y) (n' y) := fun S hS => isAuxNorm_max (h S hS) (h' S hS)

/-- **If `(n, U)` and `(n', U')` control the compactness of `f`, so does
`(max(n, n'), U ∩ U')`.** -/
theorem controlsCompactness_max_pair {s : ScSection c} {n n' : Y → ℝ} {U U' : Set Z}
    (h : s.ControlsCompactness n U) (h' : s.ControlsCompactness n' U') :
    s.ControlsCompactness (fun y => max (n y) (n' y)) (U ∩ U') := by
  refine ⟨isAuxNorm_max_pair h.1 h'.1, h.2.1.inter h'.2.1, subset_inter h.2.2.1 h'.2.2.1, ?_⟩
  refine h.2.2.2.of_isClosed_subset isClosed_closure (closure_mono ?_)
  rintro z ⟨hz, hy, hle⟩
  exact ⟨hz.1, hy, (le_max_left _ _).trans hle⟩

/-- A multisection controlled by `(max(n, n'), U ∩ U')` is controlled by `(n, U)`. -/
theorem isControlledBy_of_max_left {t : ScPlusMultisection c} {n n' : Y → ℝ} {U U' : Set Z}
    (h : t.IsControlledBy (fun y => max (n y) (n' y)) (U ∩ U')) : t.IsControlledBy n U := by
  obtain ⟨b, rfl⟩ := Quotient.exists_rep t
  refine ⟨fun z => ?_, h.2.trans inter_subset_left⟩
  have hz := h.1 z
  obtain ⟨x, rfl⟩ := b.S.surjective_γπ z
  have e1 := normLam_eq b.hS n b.Λ b.lam x fun w _ => b.comm w
  have e2 := normLam_eq b.hS (fun y => max (n y) (n' y)) b.Λ b.lam x fun w _ => b.comm w
  have hz' : c.normLam (fun y => max (n y) (n' y)) b.lam (b.S.γ (b.S.A.X.π x)) ≤ 1 := hz
  rw [e2] at hz'
  change c.normLam n b.lam (b.S.γ (b.S.A.X.π x)) ≤ 1
  rw [e1]
  exact (pointwiseNorm_le_max_left b.isScPlusMultisection x).trans hz'

/-- A multisection controlled by `(max(n, n'), U ∩ U')` is controlled by `(n', U')`. -/
theorem isControlledBy_of_max_right {t : ScPlusMultisection c} {n n' : Y → ℝ} {U U' : Set Z}
    (h : t.IsControlledBy (fun y => max (n y) (n' y)) (U ∩ U')) : t.IsControlledBy n' U' := by
  have e : (fun y => max (n y) (n' y)) = fun y => max (n' y) (n y) :=
    funext fun y => max_comm _ _
  rw [e, inter_comm] at h
  exact isControlledBy_of_max_left h

/-- **The count does not depend on the pair `(n, U)`** (Theorem 16.6.6, index `0`): canonically
oriented perturbed solution sets which are admissible for `(n, U)` and for `(n', U')` have the
same count of a closed `0`-form; both are compared with a perturbation admissible for
`(max(n, n'), U ∩ U')`. -/
theorem count_eq_of_pairs (hbump : c.polyfold.AdmitsBumpFunctions)
    (hbd : c.polyfold.boundary = ∅) {s : FredholmSection c} (hcs : s.1.HasCompactSolutionSet)
    {n n' : Y → ℝ} {U U' : Set Z} (hcc : s.1.ControlsCompactness n U)
    (hcc' : s.1.ControlsCompactness n' U') {o : OrientationRep s} (H : CanonicalGermInput o 0)
    {Q₀ Q₁ : PointOrientedPerturbation s.1}
    (a₀ : Q₀.IsAdmissible n U) (c₀ : IsCanonicalPointSolutionSet o Q₀)
    (a₁ : Q₁.IsAdmissible n' U') (c₁ : IsCanonicalPointSolutionSet o Q₁)
    (τ : ScForm c.polyfold 0) (hτ : ScForm.d τ = 0) :
    Q₀.count τ = Q₁.count τ ∧ Q₀.countEff τ = Q₁.countEff τ := by
  have hm := controlsCompactness_max_pair hcc hcc'
  obtain ⟨Q, a, i⟩ := theorem_16_6_6_index_zero_exists_all hbump hbd hcs hm.1 hm.2.1 hm
    (o := o) ⟨H.tame, H.index⟩
  have c' := i.isCanonicalPointSolutionSet
  have h₀ := theorem_16_6_6_index_zero_count_eq_unconditional hbd hcc.1 hcc.2.1 hcc H a₀ c₀
    ⟨isControlledBy_of_max_left a.1, a.2⟩ c' τ hτ
  have h₁ := theorem_16_6_6_index_zero_count_eq_unconditional hbd hcc'.1 hcc'.2.1 hcc' H a₁ c₁
    ⟨isControlledBy_of_max_right a.1, a.2⟩ c' τ hτ
  exact ⟨h₀.1.trans h₁.1.symm, h₀.2.trans h₁.2.symm⟩

/-- **The integral does not depend on the pair `(n, U)`** (Theorem 16.6.6, index `m + 1`). -/
theorem integral_eq_of_pairs (hbump : c.polyfold.AdmitsBumpFunctions)
    (hbd : c.polyfold.boundary = ∅) {s : FredholmSection c} (hcs : s.1.HasCompactSolutionSet)
    {n n' : Y → ℝ} {U U' : Set Z} (hcc : s.1.ControlsCompactness n U)
    (hcc' : s.1.ControlsCompactness n' U') {m : ℕ} {o : OrientationRep s}
    (H : CanonicalGermInput o (m + 1)) {Q₀ Q₁ : OrientedPerturbation s.1 m}
    (a₀ : Q₀.IsAdmissible n U) (c₀ : IsCanonicalSolutionSet o Q₀)
    (a₁ : Q₁.IsAdmissible n' U') (c₁ : IsCanonicalSolutionSet o Q₁)
    (τ : ScForm c.polyfold (m + 1)) (hτ : ScForm.d τ = 0) :
    Q₀.integral τ = Q₁.integral τ ∧ Q₀.integralEff τ = Q₁.integralEff τ := by
  have hm := controlsCompactness_max_pair hcc hcc'
  obtain ⟨Q, a, i⟩ := theorem_16_6_6_canonical_exists_all hbump hbd hcs hm.1 hm.2.1 hm
    (o := o) ⟨H.tame, H.index⟩
  have c' := i.isCanonicalSolutionSet
  have h₀ := (theorem_16_6_6_wellDefined_unconditional hbd hcc.1 hcc.2.1 hcc H).2.1 Q₀ Q a₀ c₀
    ⟨isControlledBy_of_max_left a.1, a.2⟩ c' τ hτ
  have h₁ := (theorem_16_6_6_wellDefined_unconditional hbd hcc'.1 hcc'.2.1 hcc' H).2.1 Q₁ Q a₁ c₁
    ⟨isControlledBy_of_max_right a.1, a.2⟩ c' τ hτ
  exact ⟨h₀.1.trans h₁.1.symm, h₀.2.trans h₁.2.symm⟩

end Pairs

/-! ### The count for every admissible perturbation -/

variable {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [SecondCountableTopology M] {PM : MPolyfold M}

/-- The polyfold of `g1wBundle PM` has sc-smooth bump functions. -/
theorem admitsBumpFunctions_g1wBundle {n : ℕ} (hM : IsLocallyRn PM n) :
    (g1wBundle PM).polyfold.AdmitsBumpFunctions :=
  ⟨(g1wStructure PM).toPolyfoldStructure,
    toPolyfoldStructure_mem rfl, admitsBumpFunctions_g1wAM hM⟩

section Point

variable [Subsingleton M] [CompactSpace M] {n : (g1wAM PM).E.toEpGroupoid.OrbitSpace → ℝ}
  {U : Set (g1wAM PM).X.OrbitSpace}

open scoped Classical in
/-- **The count for every admissible perturbation and every pair** (Theorem 16.6.6, index `0`):
for `M` with one point, an orientation `o` over the model `g1wRep hM`, a pair `(n, U)` that
controls compactness and a canonically oriented `Q` admissible for `(n, U)`, the count of a closed
`0`-form `τ` is `∓ (1/2)(2/24) τ(x)`, `x = ((1, z = 1, w = 0), m)`, with the sign `-` iff the
orientation is positive at the identity; the effective count is the same. -/
theorem g1w_count_eq (hM : IsLocallyRn PM 0) (m : M)
    {o : OrientationRep (g1wFredholmSection hM)} (ho : o.a = g1wRep hM)
    (hcc : (g1wFredholmSection hM).1.ControlsCompactness n U)
    {Q : PointOrientedPerturbation (g1wFredholmSection hM).1} (hQ : Q.IsAdmissible n U)
    (hcan : IsCanonicalPointSolutionSet o Q) (τ : ScForm (g1wBundle PM).polyfold 0)
    (hτ : ScForm.d τ = 0) :
    Q.count τ = (if G1wPosIdRep hM o m then -1 else 1) *
        ((2 : ℝ)⁻¹ * (2 / 24) * g1wEval PM τ (g1wOne, m)) ∧
      Q.countEff τ = Q.count τ := by
  have H := canonicalGermInput_g1wRep hM ho
  obtain ⟨Q₁, ht, a₁, c₁⟩ := exists_canonical_g1wT_zero hM H
  have h := count_eq_of_pairs (admitsBumpFunctions_g1wBundle hM) (g1wBundle_boundary_eq_empty hM)
    (hasCompactSolutionSet_g1wFredholmSection hM) hcc (controlsCompactness_g1wNorm hM) H hQ hcan
    a₁ c₁ τ hτ
  obtain ⟨h1, h2⟩ := count_g1wT_eq hM m ho ht c₁ τ
  exact ⟨h.1.trans h1, h.2.trans (h2.trans h.1.symm)⟩

/-- Admissible canonically oriented perturbed solution sets exist for every pair `(n, U)` that
controls compactness. -/
theorem g1w_exists_admissible (hM : IsLocallyRn PM 0)
    {o : OrientationRep (g1wFredholmSection hM)} (ho : o.a = g1wRep hM)
    (hcc : (g1wFredholmSection hM).1.ControlsCompactness n U) :
    ∃ Q : PointOrientedPerturbation (g1wFredholmSection hM).1, Q.IsAdmissible n U ∧
      IsCanonicalPointSolutionSet o Q := by
  have H := canonicalGermInput_g1wRep hM ho
  obtain ⟨Q, a, i⟩ := theorem_16_6_6_index_zero_exists_all (admitsBumpFunctions_g1wBundle hM)
    (g1wBundle_boundary_eq_empty hM) (hasCompactSolutionSet_g1wFredholmSection hM) hcc.1 hcc.2.1
    hcc (o := o) ⟨H.tame, H.index⟩
  exact ⟨Q, a, i.isCanonicalPointSolutionSet⟩

end Point

/-! ### `M` a point: the constant form `1` -/

section One

variable {n : (g1wAM (rnPolyfold 0)).E.toEpGroupoid.OrbitSpace → ℝ}
  {U : Set (g1wAM (rnPolyfold 0)).X.OrbitSpace}

/-- **The count of `1` is `-1/24` if the orientation is positive at the identity**: `M` a point,
for every pair that controls compactness and every admissible canonically oriented `Q`. -/
theorem g1wPt_count_one_of_pos
    {o : OrientationRep (g1wFredholmSection (isLocallyRn_rn 0))}
    (ho : o.a = g1wRep (isLocallyRn_rn 0)) (hs : G1wPosIdRep (isLocallyRn_rn 0) o 0)
    (hcc : (g1wFredholmSection (isLocallyRn_rn 0)).1.ControlsCompactness n U)
    {Q : PointOrientedPerturbation (g1wFredholmSection (isLocallyRn_rn 0)).1}
    (hQ : Q.IsAdmissible n U) (hcan : IsCanonicalPointSolutionSet o Q) :
    Q.count (g1wOneForm (rnPolyfold 0)) = -(1 / 24) ∧
      Q.countEff (g1wOneForm (rnPolyfold 0)) = -(1 / 24) := by
  obtain ⟨h1, h2⟩ := g1w_count_eq (isLocallyRn_rn 0) 0 ho hcc hQ hcan _ d_g1wOneForm
  rw [if_pos hs, g1wEval_g1wOneForm (isLocallyRn_rn 0)] at h1
  have h3 : Q.count (g1wOneForm (rnPolyfold 0)) = -(1 / 24) := h1.trans (by norm_num)
  exact ⟨h3, h2.trans h3⟩

/-- **The count of `1` is `1/24` if the orientation is not positive at the identity**: `M` a
point, for every pair that controls compactness and every admissible canonically oriented `Q`. -/
theorem g1wPt_count_one_of_neg
    {o : OrientationRep (g1wFredholmSection (isLocallyRn_rn 0))}
    (ho : o.a = g1wRep (isLocallyRn_rn 0)) (hs : ¬ G1wPosIdRep (isLocallyRn_rn 0) o 0)
    (hcc : (g1wFredholmSection (isLocallyRn_rn 0)).1.ControlsCompactness n U)
    {Q : PointOrientedPerturbation (g1wFredholmSection (isLocallyRn_rn 0)).1}
    (hQ : Q.IsAdmissible n U) (hcan : IsCanonicalPointSolutionSet o Q) :
    Q.count (g1wOneForm (rnPolyfold 0)) = 1 / 24 ∧
      Q.countEff (g1wOneForm (rnPolyfold 0)) = 1 / 24 := by
  obtain ⟨h1, h2⟩ := g1w_count_eq (isLocallyRn_rn 0) 0 ho hcc hQ hcan _ d_g1wOneForm
  rw [if_neg hs, g1wEval_g1wOneForm (isLocallyRn_rn 0)] at h1
  have h3 : Q.count (g1wOneForm (rnPolyfold 0)) = 1 / 24 := h1.trans (by norm_num)
  exact ⟨h3, h2.trans h3⟩

end One

end GWMemoir
