import GWMemoir.Invariants
import Polyfold.Chapter16.IndexZeroUnconditional

/-!
# Memoir Theorem 1.12 in index `0`

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179,
**Theorem 1.12** (p. 9), for a component on which `Ind(∂̄_J) = 0`, read through the book's
**Theorem 16.6.6 for Fredholm index `0`** (*Polyfold and Fredholm Theory*, Springer 2021, p. 739;
with Corollary 15.4.4, p. 703), in the form `theorem_16_6_6_index_zero_wellDefined_all`
(`Polyfold/Chapter16/IndexZeroUnconditional.lean`).

`memoir_theorem_1_12` takes the index `m' + 1` and integrates `(m' + 1)`-forms over oriented
branched suborbifolds.  In index `0` the perturbed solution set is a finite weighted set of signed
points and the integral of a closed `0`-form is the weighted signed count.

* `invariant_wellDefined_index_zero`: for an sc-Fredholm section of a strong polyfold bundle
  over a polyfold without boundary with sc-smooth bump functions, with compact solution set and an
  orientation of index `0` with tame germs, and an sc-smooth `ev : Z → W'`: admissible
  perturbations with the inherited signs exist, and the count and the effective count of
  `ev^*τ` agree for any two of them, for every closed `0`-form `τ` on `W'`.
* **`memoir_theorem_1_12_index_zero`**: the same for `∂̄_J` of `memoir_theorem_1_11`, with the
  hypotheses of `memoir_theorem_1_12` and `Index_4_6 o 0` in place of `Index_4_6 o (m' + 1)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization

/-! ### The invariant in index `0` for a strong polyfold bundle -/

section Abstract

universe u

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z}
  {c : StrongPolyfoldBundle p} {W' : Type u} [TopologicalSpace W'] {d : PolyfoldClass W'}

/-- **The invariant of Theorem 16.6.6 in index `0` for `ev^*τ`** (2021 Theorem 16.6.6, p. 739,
with Proposition 16.3.10 and Theorem 16.6.4 for the controlling pair `(n, U)`): admissible
perturbations with the signs inherited from the orientation `o` exist, and the weighted signed
count and the effective count of `ev^*τ` are the same for any two of them. -/
theorem invariant_wellDefined_index_zero (hbump : c.polyfold.AdmitsBumpFunctions)
    (hbd : c.polyfold.boundary = ∅) {s : FredholmSection c} (hcs : s.1.HasCompactSolutionSet)
    {o : OrientationRep s} (H : CanonicalInput_all o 0) (ev : ScMap c.polyfold d) :
    ∃ (n : Y → ℝ) (U : Set Z), s.1.ControlsCompactness n U ∧
      (∃ Q : PointOrientedPerturbation s.1, Q.IsAdmissible n U ∧
        IsInheritedFromPoint (fun o P => P.IsCanonical o.hF.2 o.hsec o.o) o Q) ∧
      ∀ Q₀ Q₁ : PointOrientedPerturbation s.1, Q₀.IsAdmissible n U →
        IsInheritedFromPoint (fun o P => P.IsCanonical o.hF.2 o.hsec o.o) o Q₀ →
        Q₁.IsAdmissible n U →
        IsInheritedFromPoint (fun o P => P.IsCanonical o.hF.2 o.hsec o.o) o Q₁ →
        ∀ τ : ScForm d 0, ScForm.d τ = 0 →
          Q₀.count (ScMap.pullback ev 0 τ) = Q₁.count (ScMap.pullback ev 0 τ) ∧
            Q₀.countEff (ScMap.pullback ev 0 τ) = Q₁.countEff (ScMap.pullback ev 0 τ) := by
  obtain ⟨n, hn⟩ := proposition_16_3_10 (c := c)
  have hprop : s.1.IsProper := ((theorem_16_6_4 s).out 0 1).1 hcs
  obtain ⟨U, hU, hsU, hcpt⟩ := hprop.2 n hn
  have hcc : s.1.ControlsCompactness n U := ⟨hn, hU, hsU, hcpt⟩
  obtain ⟨hex, hind⟩ := theorem_16_6_6_index_zero_wellDefined_all hbump hbd hcs hn hU hcc H
  exact ⟨n, U, hcc, hex, fun Q₀ Q₁ h₀ i₀ h₁ i₁ τ hτ =>
    hind Q₀ Q₁ h₀ i₀ h₁ i₁ _ (d_pullback_eq_zero ev hτ)⟩

end Abstract

/-! ### Memoir Theorem 1.12 in index `0` -/

section GW

open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ} {J : AlmostComplexStructure E Q} {k' : ℕ} {δ' : ℝ}

variable {C : GroupoidalCategory.{1}} {U : C.UniformizerConstruction} {CS : CSPred U}
  {h310 : U.HasClassUniformizers} {H : Theorem_3_13 U CS} {hCS : CSClosed U CS}
  {hPF : PointFinite U}
  {h322 : Theorem_3_22 U (gwTransitionData H hCS hPF)}
  {h16 : Theorem_1_6_sc U (gwTransitionData H hCS hPF) h310}
  {hTF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y}
  {hLF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, IsLocallyFaithful Ψ}
  {V : (gwGCT h310 H hCS hPF h322 h16).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (gwPolyfoldConstruction h310 H hCS hPF h322 h16)}
  {h339 : Proposition_3_39 Fb} {L : StableMapLabel om m k δ C}
  {ιV : FibreRepresentation om m k δ L V.toBanachFunctor J k' δ'} {hd : DbarInDom ιV}
  {c : (ofProposition_3_39 Fb h339).BundleCoveringFamily}

/-- **Memoir Theorem 1.12 in index `0`, from the named propositions** (p. 9; 2021 Theorem 16.6.6
for Fredholm index `0`, p. 739): with the hypotheses of `memoir_theorem_1_11`, Gromov compactness,
the orientation of Theorem 4.6 on the model functor with index `0`, sc-smooth bump functions and
`∂Z = ∅`, and an sc-smooth map `ev : Z → W'`: admissible perturbations of `∂̄_J` with the
inherited signs exist, and for every closed `0`-form `τ` on `W'` the weighted signed count of
`ev^*τ` over the perturbed solution set, and its effective count, are the same for any two of
them. -/
theorem memoir_theorem_1_12_index_zero (h : CRProps Fb h339 ιV hd c)
    (hbump : (gwBundle hTF hLF Fb h339 c).polyfold.AdmitsBumpFunctions)
    (hbd : (gwBundle hTF hLF Fb h339 c).polyfold.boundary = ∅)
    (hcs : GromovCompactness hTF hLF Fb h339 ιV hd c h)
    (o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd c h))
    (ho : o.a = sectionRepOfFunctor (gwStructure hTF hLF Fb h339 c) rfl _
      (dbarFunctor_mem_fredholm h).1)
    (hidx : Index_4_6 o 0)
    {W' : Type 1} [TopologicalSpace W'] {d : PolyfoldClass W'}
    (ev : ScMap (gwBundle hTF hLF Fb h339 c).polyfold d) :
    ∃ (n : V.groupoid.OrbitSpace → ℝ) (U' : Set C.OrbitSpace),
      (dbarSection hTF hLF Fb h339 ιV hd c h).1.ControlsCompactness n U' ∧
      (∃ P : PointOrientedPerturbation (dbarSection hTF hLF Fb h339 ιV hd c h).1,
        P.IsAdmissible n U' ∧
        IsInheritedFromPoint (fun o P => P.IsCanonical o.hF.2 o.hsec o.o) o P) ∧
      ∀ P₀ P₁ : PointOrientedPerturbation (dbarSection hTF hLF Fb h339 ιV hd c h).1,
        P₀.IsAdmissible n U' →
        IsInheritedFromPoint (fun o P => P.IsCanonical o.hF.2 o.hsec o.o) o P₀ →
        P₁.IsAdmissible n U' →
        IsInheritedFromPoint (fun o P => P.IsCanonical o.hF.2 o.hsec o.o) o P₁ →
        ∀ τ : ScForm d 0, ScForm.d τ = 0 →
          P₀.count (ScMap.pullback ev 0 τ) = P₁.count (ScMap.pullback ev 0 τ) ∧
            P₀.countEff (ScMap.pullback ev 0 τ) = P₁.countEff (ScMap.pullback ev 0 τ) := by
  have htame : o.a.S.A.B.IsScFredholmSectionTame o.a.F := by
    rw [ho]
    exact (memoir_theorem_1_11 hTF hLF Fb h339 ιV hd c h).1
  exact invariant_wellDefined_index_zero hbump hbd hcs ⟨htame, fun x hx => by
    exact_mod_cast hidx x hx⟩ ev

end GW

end GWMemoir
