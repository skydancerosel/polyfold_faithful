import GWMemoir.TorusOrientModel

/-!
# The trivial perturbation as an admissible perturbation of Theorem 16.6.6

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), §16.6, p. 739 (Theorem 16.6.6), with
Corollary 15.3.10 (p. 699) and Definition 15.4.2 (p. 702); for the use in Memoir Theorem 1.12
(p. 9).

Generic part (namespace `Polyfold.StrongPolyfoldBundle`): when the representative `F` of an
oriented sc-Fredholm section is transversal to the zero section (Definition 15.2.1 for the
trivial multisection `Λ₀`, 2021 p. 607) and `(F, Λ₀)` is in general position (Definition
15.3.5), no perturbation is needed:

* `zeroMultisection_pos_iff`, `supp_zeroMultisection_comp`: `supp(Λ₀ ∘ F) = S_F`;
* `isRegularPerturbation_zeroMultisection`: `(N, U, Λ₀)` is a structurable regular perturbation
  for every `(N, U)` controlling compactness (Corollary 15.3.10 (1));
* `trivialPerturbation`: the oriented regular perturbation `(Λ₀ ∘ F, T̂)` with the canonical
  orientation of `(F, o)` (Definition 15.4.2), and `trivialSolutionSet` its class on `Z`;
* **`trivialSolutionSet_isAdmissible`**, **`trivialSolutionSet_isInheritedFrom`**: it is
  admissible for `(n, U)` and carries the orientation inherited from `(f, o)`, so it is one of
  the perturbations over which Theorem 16.6.6 integrates;
* `trivialSolutionSet_integral_eq`: `∫_θ̂ τ` is the ep-groupoid integral `∫_{(Λ₀ ∘ F, T̂)} ω` of
  the representative `ω` of `τ` in the model of `o` (Definition 9.5.6).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology

noncomputable section

namespace Polyfold

universe u

namespace SBLocalization

variable {A : SEP.{u}}

/-- `Λ₀(w) > 0` exactly on the zero section. -/
theorem zeroMultisection_pos_iff (w : A.W) :
    0 < zeroMultisection A w ↔ w = fiberZero A.P (A.P w) := by
  classical
  unfold zeroMultisection
  by_cases h : w = fiberZero A.P (A.P w)
  · rw [if_pos h]; exact iff_of_true one_pos h
  · rw [if_neg h]; exact iff_of_false (lt_irrefl _) h

/-- **`supp(Λ₀ ∘ F) = S_F`**: the support of the trivial perturbation of a section is its
solution set. -/
theorem supp_zeroMultisection_comp {f : A.Obj → A.W} (hf : IsSection A.P f) :
    EpGroupoid.supp (fun z => (zeroMultisection A (f z) : ℚ)) =
      {x | f x = fiberZero A.P x} := by
  ext x
  change (0 : ℚ) < (zeroMultisection A (f x) : ℚ) ↔ _
  rw [show (0 : ℚ) = ((0 : ℚ≥0) : ℚ) from rfl, NNRat.coe_lt_coe, zeroMultisection_pos_iff,
    hf x]
  rfl

/-- **The trivial multisection is a structurable regular perturbation** (Corollary 15.3.10 (1),
2021 p. 699) for every `(N, U)` controlling compactness, when `(f, Λ₀)` is transversal:
`dom-supp(Λ₀) = ∅` and `N(Λ₀) ≡ 0`. -/
theorem isRegularPerturbation_zeroMultisection (hX : A.X.HasParacompactOrbitSpace)
    {f : A.Obj → A.W} {N : A.B.One → ℝ} {U : Set A.Obj} (hcc : ControlsCompactness A f N U)
    (htr : IsTransversal f (zeroMultisection A)) :
    IsRegularPerturbation A f N U (zeroMultisection A) :=
  ⟨hcc, isStructurable_zeroMultisection hX,
    by rw [domSupp_zeroMultisection]; exact empty_subset _,
    fun x => by rw [pointwiseNorm_zeroMultisection hcc.1.isAuxNorm]; exact one_pos, htr⟩

end SBLocalization

namespace StrongPolyfoldBundle

open StrongPolyfoldBundleStructure PolyfoldClass SBLocalization SEP

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z}
  {c : StrongPolyfoldBundle p}

section Trivial

variable (hbump : c.polyfold.AdmitsBumpFunctions) (hbd : c.polyfold.boundary = ∅)
  {s : FredholmSection c} {n : Y → ℝ} (hn : c.IsAuxNorm n) {U : Set Z} (hU : IsOpen U)
  (hcc : s.1.ControlsCompactness n U) {m : ℕ} (o : OrientationRep s)
  (H : CanonicalInput_all o (m + 1))
  (htr : IsTransversal o.a.F (zeroMultisection o.a.S.A))

include hn hU hcc in
/-- `(normOf n, g⁻¹(U))` controls the compactness of the representative `F` of `o`. -/
theorem OrientationRep.controlsCompactness_model :
    SBLocalization.ControlsCompactness o.a.S.A o.a.F (o.a.S.normOf n) (o.a.g ⁻¹' U) :=
  (o.a.controlsCompactness_iff hn hU).1 (by rw [o.ha]; exact hcc)

include hn hU hcc htr in
/-- `(normOf n, g⁻¹(U), Λ₀)` is a structurable regular perturbation of the representative `F`. -/
theorem OrientationRep.isRegularPerturbation_zero :
    IsRegularPerturbation o.a.S.A o.a.F (o.a.S.normOf n) (o.a.g ⁻¹' U)
      (zeroMultisection o.a.S.A) :=
  isRegularPerturbation_zeroMultisection o.a.S.paracompact
    (o.controlsCompactness_model hn hU hcc) htr

/-- **The trivial perturbation with the canonical orientation** (Definition 15.4.2, 2021 p. 702)
in the model of `o`: `Θ = Λ₀ ∘ F` with the orientation `T̂_((F, o), Λ₀)`. -/
def trivialPerturbation : OrientedRegularPerturbation o.a.S.A o.a.F m :=
  OrientedRegularPerturbation.canonical
    (o.a.S.A.X.isTame_of_degIndex_eq_zero (degIndex_eq_zero_of_boundary_eq_empty hbd o.a.hS))
    ((c.polyfold.definition_16_1_5_one).1 hbump o.a.S.toPolyfoldStructure
      (toPolyfoldStructure_mem o.a.hS))
    o.hF H.tame o.hsec o.o o.isOrientation.2
    (o.isSectionOrientation_of_boundary_eq_empty_all hbump hbd H.tame)
    (o.isRegularPerturbation_zero hn hU hcc htr)
    (fun x hx => absurd hx (by
      have h := degIndex_eq_zero_of_boundary_eq_empty hbd o.a.hS x
      change ¬ (1 ≤ o.a.S.A.X.PObj.degIndex x)
      omega))
    (fun x hx => H.index x (mem_smoothSet_of_pos H.tame
      (o.isRegularPerturbation_zero hn hU hcc htr).2.1.1 (by exact_mod_cast hx)))

@[simp] theorem trivialPerturbation_Λ :
    (trivialPerturbation hbump hbd hn hU hcc o H htr).Λ = zeroMultisection o.a.S.A := rfl

/-- **The support of the trivial perturbation is the solution set of `F`.** -/
theorem supp_trivialPerturbation :
    EpGroupoid.supp (fun z => ((trivialPerturbation hbump hbd hn hU hcc o H htr).Λ
        (o.a.F z) : ℚ)) = {x | o.a.F x = fiberZero o.a.S.A.P x} :=
  supp_zeroMultisection_comp o.hF.1.1.1

/-- **The trivial perturbation carries the canonical orientation of `(F, o)`.** -/
theorem trivialPerturbation_isCanonical :
    IsCanonicalPerturbation o.hF.2 o.hsec o.o (trivialPerturbation hbump hbd hn hU hcc o H htr) :=
  isCanonicalPerturbation_canonical _ _ _ _ _ _ _ _ _ _ _

/-- **The oriented perturbed solution set `θ̂ = Λ₀ ∘ f` on `Z`** (2021 p. 739): the class of the
trivial perturbation of the model of `o`. -/
def trivialSolutionSet : OrientedPerturbation s.1 m :=
  ModelPerturbation.toOrientedPerturbation
    (ModelPerturbation.ofRegular (trivialPerturbation hbump hbd hn hU hcc o H htr)) o.ha

/-- **The trivial solution set has the orientation inherited from `(f, o)`** (Theorem 16.6.6,
2021 p. 739, read in the model of `o`). -/
theorem trivialSolutionSet_isInheritedFrom :
    IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o
      (trivialSolutionSet hbump hbd hn hU hcc o H htr) :=
  ⟨_, trivialPerturbation_isCanonical hbump hbd hn hU hcc o H htr, rfl⟩

/-- **The trivial solution set is admissible** (Theorem 16.6.6, 2021 p. 739): `λ₀ = [Λ₀]` is
controlled by `(n, U)` and, for `(F, Λ₀)` in general position, `(f, λ₀)` is in general
position. -/
theorem trivialSolutionSet_isAdmissible
    (hgp : IsInGeneralPosition o.a.S.A o.a.F (zeroMultisection o.a.S.A)) :
    (trivialSolutionSet hbump hbd hn hU hcc o H htr).IsAdmissible n U := by
  have hreg := o.isRegularPerturbation_zero hn hU hcc htr
  exact ⟨isControlledBy_of_isRegularPerturbation o.a hreg.2.1.1 (fun x => (hreg.2.2.2.1 x).le)
    hreg.2.2.1, o.a, zeroMultisection o.a.S.A, hreg.2.1.1, o.ha, rfl, hgp⟩

/-- **`∫_θ̂` over the trivial solution set is the ep-groupoid integral over `Λ₀ ∘ F`** in the
model of `o` (Definition 9.5.6, 2021 p. 439), for a form given in that model. -/
theorem trivialSolutionSet_integral (ω : o.a.S.A.baseEP.epFormsInfty (m + 1)) :
    (trivialSolutionSet hbump hbd hn hU hcc o H htr).integral
        (ScForm.mk o.a.S.toPolyfoldStructure (toPolyfoldStructure_mem o.a.hS) ω) =
      (trivialPerturbation hbump hbd hn hU hcc o H htr).integral ω :=
  ((ModelPerturbation.ofRegular _).integral_toCompact ω).trans
    (ModelPerturbation.integral_ofRegular _ ω)

/-- **`∫_θ̂ τ` over the trivial solution set is the ep-groupoid integral of the representative of
`τ`** in the model of `o` (Definition 9.5.6, 2021 p. 439; Definition 16.4.4, p. 731). -/
theorem trivialSolutionSet_integral_eq (τ : ScForm c.polyfold (m + 1)) :
    (trivialSolutionSet hbump hbd hn hU hcc o H htr).integral τ =
      (trivialPerturbation hbump hbd hn hU hcc o H htr).integral
        (ScForm.toStructure o.a.S.toPolyfoldStructure (toPolyfoldStructure_mem o.a.hS) τ) := by
  conv_lhs => rw [← ScForm.mk_toStructure o.a.S.toPolyfoldStructure
    (toPolyfoldStructure_mem o.a.hS) τ]
  exact trivialSolutionSet_integral hbump hbd hn hU hcc o H htr _

end Trivial

end StrongPolyfoldBundle

end Polyfold
