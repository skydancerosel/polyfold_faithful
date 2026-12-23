import GWMemoir.G1WE1
import Polyfold.Examples.PointCountFiniteSupport
import Polyfold.Examples.ConstantFormClosed
import Polyfold.Examples.Classical.NonEffectiveEffCount

/-!
# The count over a point: `∓ (1/2)(2/24)`

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 9.5.6
(p. 439) and Theorem 16.6.6 (p. 739) for Fredholm index `0`.

## What is formalized (namespace `GWMemoir`)

* `g1wEval PM τ x`: the value of a `0`-form `τ` on the polyfold of `g1wBundle PM` at an object
  `x`; `g1wOneForm PM`: the constant form `1`, which is closed.
* `G1wPosIdRep hM o m`: `G1wPosId` for an `OrientationRep` over the model `g1wRep hM`.
* **`count_g1wT`**: for `M` with at most one point and a perturbed solution set `Q` of `g1wT PM`
  with the canonical orientation of `(f, o)`, the count of `τ` is
  `(1/2) · (signed weight at (1, z = 1, w = 0)) · τ(1, z = 1, w = 0)`, `2 = ♯G`; the effective
  count is the same.
* `count_g1wT_eq`: this is `-(1/2)(2/24) τ` if `G1wPosIdRep hM o m` holds and `(1/2)(2/24) τ` if
  not.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Polyfold Polyfold.MPolyfold Filter

noncomputable section

namespace GWMemoir

open Polyfold.StrongBundle Polyfold.StrongPolyfoldBundle
  Polyfold.StrongPolyfoldBundleStructure Polyfold.SBLocalization Polyfold.EpGroupoid
  Polyfold.Examples.Classical Polyfold.PolyfoldClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [SecondCountableTopology M] {PM : MPolyfold M} {n : ℕ}

/-! ### `0`-forms -/

variable (PM) in
/-- The value of a `0`-form on the polyfold at an object of the model. -/
def g1wEval (τ : ScForm (g1wBundle PM).polyfold 0) (x : G1wObj × M) : ℝ :=
  (g1wAM PM).baseEP.zeroFormEval
    (ScForm.toStructure (g1wStructure PM).toPolyfoldStructure (toPolyfoldStructure_mem rfl) τ) x

variable (PM) in
/-- **The constant `0`-form `1`.** -/
def g1wOneForm : ScForm (g1wBundle PM).polyfold 0 :=
  ScForm.mk (g1wStructure PM).toPolyfoldStructure (toPolyfoldStructure_mem rfl)
    ((g1wStructure PM).toPolyfoldStructure.X.constFormInfty 1)

/-- The constant form `1` is closed. -/
theorem d_g1wOneForm : ScForm.d (g1wOneForm PM) = 0 := by
  have h : (g1wStructure PM).toPolyfoldStructure.X.epFormsInftyD 0
      ((g1wStructure PM).toPolyfoldStructure.X.constFormInfty 1) = 0 :=
    (g1wStructure PM).toPolyfoldStructure.X.epFormsInftyD_constFormInfty 1
  rw [g1wOneForm, ScForm.d_mk, h]
  have h0 := ScForm.mk_toStructure (c := (g1wBundle PM).polyfold)
    (g1wStructure PM).toPolyfoldStructure
    (toPolyfoldStructure_mem rfl) (0 : ScForm (g1wBundle PM).polyfold (0 + 1))
  rw [ScForm.toStructure_zero] at h0
  exact h0

/-- The constant form `1` has the value `1` at every point. -/
theorem g1wEval_g1wOneForm (hM : IsLocallyRn PM n) (x : G1wObj × M) :
    g1wEval PM (g1wOneForm PM) x = 1 := by
  have h := ScForm.toStructure_mk (g1wStructure PM).toPolyfoldStructure
    (toPolyfoldStructure_mem (c := g1wBundle PM) rfl)
    ((g1wStructure PM).toPolyfoldStructure.X.constFormInfty 1)
  have h1 : g1wEval PM (g1wOneForm PM) x = (g1wStructure PM).toPolyfoldStructure.X.zeroFormEval
      ((g1wStructure PM).toPolyfoldStructure.X.constFormInfty 1) x :=
    congrArg (fun ω => (g1wStructure PM).toPolyfoldStructure.X.zeroFormEval ω x) h
  exact h1.trans ((g1wStructure PM).toPolyfoldStructure.X.zeroFormEval_constFormInfty 1
    (mem_smoothSet_g1wAM hM x))

/-! ### The sign for an orientation over the model -/

/-- **`G1wPosId` for an orientation of `f` over the model `g1wRep hM`**: `o.o`, read as a family
over `g1wFM PM`, is positive at the operator of `(z, w) ↦ (z - 1, w)` at
`((1, z = 1, w = 0), m)`. -/
def G1wPosIdRep (hM : IsLocallyRn PM n) (o : OrientationRep (g1wFredholmSection hM)) (m : M) :
    Prop :=
  ∃ (hf : (g1wAM PM).B.IsScFredholmSection (g1wFM PM))
    (oo : ∀ y (hy : y ∈ (g1wAM PM).X.PObj.smoothSet), Orx (g1wFM PM) hf y hy),
    HEq oo o.o ∧ G1wPosId hM oo m

/-! ### The count -/

variable [Subsingleton M]

set_option maxHeartbeats 1600000 in
-- the model of the orientation is unfolded to `g1wAM PM`
/-- **The count over a point** (Definition 9.5.6 (1) for `n = 0`): for `M` with at most one point,
a perturbed solution set `Q` of `g1wT PM` with the canonical orientation of `(f, o)`, `o` over the
model `g1wRep hM`, is the class of a point solution set `(Λ, T̂)` with `T̂` canonical, and its count
of a `0`-form `τ` is `(1/2) · signedWeight (T̂ x) · τ(x)` for `x = ((1, z = 1, w = 0), m)`, with
`2 = ♯G_x`; the effective count is the same number. -/
theorem count_g1wT (hM : IsLocallyRn PM 0) (m : M)
    {o : OrientationRep (g1wFredholmSection hM)} (ho : o.a = g1wRep hM)
    {Q : PointOrientedPerturbation (g1wFredholmSection hM).1} (ht : Q.t = g1wT PM)
    (hcan : IsCanonicalPointSolutionSet o Q) (τ : ScForm (g1wBundle PM).polyfold 0) :
    ∃ (hf : (g1wAM PM).B.IsScFredholmSection (g1wFM PM))
      (hsec : (g1wAM PM).B.HasScPlusSectionsThrough)
      (oo : ∀ y (hy : y ∈ (g1wAM PM).X.PObj.smoothSet), Orx (g1wFM PM) hf y hy)
      (T : (g1wAM PM).Obj → (g1wAM PM).X.PObj.OrTangent →₀ ℚ),
      HEq oo o.o ∧ IsCanonicalFor (g1wLamW PM) hf hsec oo 0 T ∧
      Q.count τ = (2 : ℝ)⁻¹ *
        (signedWeight (X := (g1wAM PM).X) (T (g1wOne, m)) * g1wEval PM τ (g1wOne, m)) ∧
      Q.countEff τ = (2 : ℝ)⁻¹ *
        (signedWeight (X := (g1wAM PM).X) (T (g1wOne, m)) * g1wEval PM τ (g1wOne, m)) := by
  classical
  obtain ⟨a, ha, hF, hsec, t, hot, oo, hoo⟩ := o
  dsimp only at ho
  subst ho
  obtain ⟨P, hP, rfl⟩ := hcan
  have hΛ : P.Λ = g1wLamW PM := eq_g1wLamW_of_mk_eq P.isScPlusMultisection ht
  let x₀ : (g1wAM PM).Obj := ((g1wOne, m) : G1wObj × M)
  have hpos : ∀ x ∈ ({x₀} : Finset (g1wAM PM).Obj), 0 < P.Λ (g1wFM PM x) := by
    intro x hx
    rw [Finset.mem_singleton.1 hx, hΛ]
    exact (g1wLamW_g1wFM_pos_iff_π g1wOne m).2 rfl
  have hinj : Set.InjOn (g1wAM PM).X.π (↑({x₀} : Finset (g1wAM PM).Obj) : Set (g1wAM PM).Obj) := by
    rw [Finset.coe_singleton]; exact Set.injOn_singleton _ _
  have hcov : ∀ y, 0 < P.Λ (g1wFM PM y) →
      ∃ x ∈ ({x₀} : Finset (g1wAM PM).Obj), (g1wAM PM).X.π x = (g1wAM PM).X.π y := by
    intro y hy
    rw [hΛ] at hy
    exact ⟨x₀, Finset.mem_singleton_self _, g1w_π_eq_of_subsingleton hy m⟩
  have hc : (solutionPointSuborbifold (c := g1wBundle PM) (g1wRep hM) P).count τ =
      (2 : ℝ)⁻¹ * (signedWeight (X := (g1wAM PM).X) (P.T (g1wOne, m)) *
        g1wEval PM τ (g1wOne, m)) := by
    refine (count_solutionPointSuborbifold (c := g1wBundle PM) (g1wRep hM) P τ).trans ?_
    refine (P.count_eq_sum _ _ hpos hinj hcov).trans ?_
    refine (Finset.sum_singleton _ _).trans ?_
    have hiso : Nat.card ((g1wRep hM).S.A.X.Isotropy x₀) = 2 :=
      card_isotropy_g1wXM_one (PM := PM) m
    rw [hiso]
    rfl
  refine ⟨hF.2, hsec, oo, P.T, HEq.rfl, ?_, hc, ?_⟩
  · have hP' : IsCanonicalFor P.Λ hF.2 hsec oo 0 P.T := hP
    rw [hΛ] at hP'
    exact hP'
  · refine Eq.trans ?_ hc
    refine (countEff_solutionPointSuborbifold (c := g1wBundle PM) (g1wRep hM) P τ).trans ?_
    refine Eq.trans ?_ (count_solutionPointSuborbifold (c := g1wBundle PM) (g1wRep hM) P τ).symm
    refine (NonEffective.countEff_eq_mul _ P _ _ hpos hinj hcov 1 fun x _ => ?_).trans (one_mul _)
    have heff : (g1wRep hM).S.A.X.IsEffective := isEffective_g1wXM (PM := PM)
    have h1 := card_effIsotropy_eq_of_isEffective heff x
    have h2 := card_isotropy_g1wXM_one (PM := PM) m
    have h3 : Nat.card ((g1wRep hM).S.A.X.Isotropy x) = 2 := by
      rename_i hx
      rw [Finset.mem_singleton.1 hx]; exact h2
    rw [h1, h3]
    norm_num

open scoped Classical in
/-- **The count over a point, with its sign**: `-(1/2)(2/24) τ(x)` if the orientation is positive
at the identity (`G1wPosIdRep`), and `(1/2)(2/24) τ(x)` if it is not. -/
theorem count_g1wT_eq (hM : IsLocallyRn PM 0) (m : M)
    {o : OrientationRep (g1wFredholmSection hM)} (ho : o.a = g1wRep hM)
    {Q : PointOrientedPerturbation (g1wFredholmSection hM).1} (ht : Q.t = g1wT PM)
    (hcan : IsCanonicalPointSolutionSet o Q) (τ : ScForm (g1wBundle PM).polyfold 0) :
    Q.count τ = (if G1wPosIdRep hM o m then -1 else 1) *
        ((2 : ℝ)⁻¹ * (2 / 24) * g1wEval PM τ (g1wOne, m)) ∧
      Q.countEff τ = Q.count τ := by
  obtain ⟨hf, hsec, oo, T, he, hT, h1, h2⟩ := count_g1wT hM m ho ht hcan τ
  refine ⟨?_, h2.trans h1.symm⟩
  have hiff : G1wPosIdRep hM o m ↔ G1wPosId hM oo m := by
    constructor
    · rintro ⟨hf', oo', he', h⟩
      obtain rfl : oo' = oo := eq_of_heq (he'.trans he.symm)
      exact h
    · exact fun h => ⟨hf, oo, he, h⟩
  rw [h1, signedWeight_g1wOne hM hT m]
  by_cases h : G1wPosId hM oo m
  · rw [if_pos h, if_pos (hiff.2 h)]; ring
  · rw [if_neg h, if_neg (fun h' => h (hiff.1 h'))]; ring

end GWMemoir
