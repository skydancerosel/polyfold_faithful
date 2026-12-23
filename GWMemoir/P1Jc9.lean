import GWMemoir.P1Jc7
import GWMemoir.P1Jc8
import GWMemoir.P1Wt5

/-!
# Theorem 1.12 for `(S², ω, J)` with an arbitrary compatible `J`, degree one

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Q = S²`, `ω = omS2`, every smooth almost complex structure `J` compatible with `ω`, genus `0`,
three marked points and the class `[ℙ¹]`.

* **`P1fbModel.jc_main`**: the statement on every model `M` with the natural orientation and for
  every biholomorphic map `ψ : (S², jStd) → (S², J)`;
* `P1fbModel.jc_value_disc`: the value `1` for the forms of disc data;
* **`memoir_theorem_1_12_p1_J`**: Theorem 1.12 for every `J`, with the value `∏ᵢ ∫_{S²} αᵢ`;
* `memoir_theorem_1_12_p1_J_weights`: the same for every sequence of weights;
* `memoir_theorem_1_12_p1_J1`: the case of the structure `J₁ ≠ jStd` of `GWMemoir.P1Jc8`.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function
open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

namespace P1fbModel

variable (M : P1fbModel) {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J)

/-- **The conclusion of Theorem 1.12 for `J` on the model `M`**, with the objects `α` of `Z` read as
the stable maps `ψ ∘ α`.

1. `∂Z = ∅`; the section `∂̄_J` (`dbarJ`) has compact solution set and, with the orientation
   `orientJ`, index `6`; control pairs exist; for every control pair `(n, V)` admissible
   perturbations `λ` exist, and all of them give
   `∫_{S(∂̄_J, λ)} ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃ = ∏ᵢ ∫_{S²} αᵢ` for all smooth `2`-forms `αᵢ` on `S²`.
2. The map underlying the object `α` is `ψ ∘ u`.
3. `ev` takes the class of `α` to the values of `ψ ∘ u` at the three marked points.
4. The vector of `∂̄_J` at `α` vanishes exactly when `ψ ∘ α` is `J`-holomorphic, for the objects
   with continuous `∂̄_J (ψ ∘ α)`.
5. Every `J`-holomorphic stable map of arithmetic genus `0` with three marked points and class
   `[ℙ¹]` is isomorphic to `ψ ∘ α` for an object `α` of `Z`. -/
def JConcl (hJ : P1jcTame J) (h : M.Oriented) : Prop :=
  (M.Z.boundary = ∅ ∧ (M.dbarJ U hJ).1.HasCompactSolutionSet ∧ Index_4_6 (M.orientJ U hJ h) 6 ∧
    (∃ (n : M.WPt → ℝ) (V : Set M.ZPt), (M.dbarJ U hJ).1.ControlsCompactness n V) ∧
    ∀ (n : M.WPt → ℝ) (V : Set M.ZPt), (M.dbarJ U hJ).1.ControlsCompactness n V →
      (∃ P, M.AdmissibleJ U hJ h n V P) ∧ ∀ P, M.AdmissibleJ U hJ h n V P →
        ∀ (α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2)
          (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)),
          P.integral (ScMap.pullback (M.evJ U) 6 (p1fmTau α hα)) = ∏ i, p1fmInt (α i)) ∧
  (∀ (a : (p1g2Cat M.F.D).Obj) (y : a.1.dom.S),
    ((M.jcLabel U hJ).obj a).u y = U.ψ (a.1.u y)) ∧
  (M.evJ U).toFun = evOrbit (M.jcLabel U hJ) ∧
  (∀ a : (p1g2Cat M.F.D).Obj,
    IsContForm ((M.jcLabel U hJ).obj a).u (((M.jcLabel U hJ).obj a).dbar J) →
      (M.jcVal U hJ a = 0 ↔ ((M.jcLabel U hJ).obj a).IsHolomorphic J)) ∧
  ∀ β : StableMap omS2 3 3 M.F.D.d, P1jcSol J β →
    ∃ a : (p1g2Cat M.F.D).Obj, Nonempty (β.Iso ((M.jcLabel U hJ).obj a))

/-- **Theorem 1.12 for `J` on every model with the natural orientation.** -/
theorem jc_main (hJ : P1jcTame J) (h : M.Oriented) : M.JConcl U hJ h :=
  ⟨M.jc_value U hJ h, M.jcLabel_u U hJ, M.evJ_toFun U hJ, M.jc_zero_iff U hJ, M.jc_solutions U hJ⟩

/-- **The value `1`** for the forms `α₁, α₂, α₃` of integral `1` of disc data. -/
theorem jc_value_disc (hJ : P1jcTame J) (h : M.Oriented) {n : M.WPt → ℝ} {V : Set M.ZPt}
    (hn : (M.dbarJ U hJ).1.ControlsCompactness n V)
    {P : OrientedPerturbation (M.dbarJ U hJ).1 5} (hP : M.AdmissibleJ U hJ h n V P)
    (D : P1DiscData) : P.integral (ScMap.pullback (M.evJ U) 6 (p1Tau D)) = 1 := by
  rw [← p1fm_tau_alpha D]
  refine (((M.jc_value U hJ h).2.2.2.2 n V hn).2 P hP D.alpha D.alpha_contMDiff).trans ?_
  exact Finset.prod_eq_one fun i _ => p1fmInt_alpha D i

end P1fbModel

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` and every compatible almost complex structure
`J`** (p. 9): `Ψ^{ℙ¹}_{[ℙ¹],0,3}(α₁, α₂, α₃) = (∫_{S²} α₁)(∫_{S²} α₂)(∫_{S²} α₃)`.

For every smooth almost complex structure `J` on `S²` compatible with `ω` there are a
biholomorphic map `ψ : (S², jStd) → (S², J)` and a strong polyfold bundle `W → Z` with an
orientation, for which the conclusion `P1fbModel.JConcl` holds: the section `∂̄_J` is Fredholm of
index `6` with compact solution set, and for every control pair and every admissible perturbation
the integral of `ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃` over the perturbed solution set is `∏ᵢ ∫_{S²} αᵢ`.

Readings.  Those of `memoir_theorem_1_12_p1_forms`.  The polyfold for `J` is given by the maps
`ψ ∘ α`, `α` an object of a model for `jStd`, with the fibres of `W` identified by the complex
linear maps `dψ`; the orientation of `∂̄_J` is the one that corresponds to the natural orientation
of `∂̄_{jStd}` in this way (`P1fbModel.orientJ`).  `P1fbModel.jc_main` gives the conclusion for
every `ψ` and every model with the natural orientation, so the value does not depend on them. -/
theorem memoir_theorem_1_12_p1_J (J : AlmostComplexStructure E2 S2) (hJ : IsCompatible omS2 J) :
    ∃ (U : P1jcUnif J) (M : P1fbModel) (h : M.Oriented),
      M.JConcl U ((p1jc_tame_iff J).2 hJ) h := by
  obtain ⟨U⟩ := p1jc_exists_unif J
  obtain ⟨M, -, h⟩ := p1fd_exists_model p1faOne
  exact ⟨U, M, h, M.jc_main U _ h⟩

/-- **The same for every sequence of weights** `0 < δ₀ < δ₁ < … < 2π`. -/
theorem memoir_theorem_1_12_p1_J_weights (J : AlmostComplexStructure E2 S2)
    (hJ : IsCompatible omS2 J) (δ : ℕ → ℝ)
    (hδ : 0 < δ 0 ∧ StrictMono δ ∧ ∀ m, δ m < 2 * Real.pi) :
    ∃ (U : P1jcUnif J) (M : P1fbModel) (h : M.Oriented),
      P1wtFit δ hδ p1faOne M.F ∧ M.JConcl U ((p1jc_tame_iff J).2 hJ) h := by
  obtain ⟨U⟩ := p1jc_exists_unif J
  obtain ⟨M, hM, h⟩ := p1wt_exists_model δ hδ p1faOne
  exact ⟨U, M, h, hM, M.jc_main U _ h⟩

/-- **The case of the structure `J₁`**, which is compatible with `ω` and is not `jStd`. -/
theorem memoir_theorem_1_12_p1_J1 :
    p1jcJ1 ≠ jStd ∧ ∃ (U : P1jcUnif p1jcJ1) (M : P1fbModel) (h : M.Oriented),
      M.JConcl U p1jc_J1_tame h :=
  ⟨p1jc_J1_ne, memoir_theorem_1_12_p1_J p1jcJ1 p1jc_J1_compatible⟩

end GWMemoir
