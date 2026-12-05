import GWMemoir.TorusIntegralGlue

/-!
# Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})`: the integral formula from the local formula

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); in the
book, Theorem 9.5.4 (2021 p. 438), Definition 9.5.6 (p. 439) and Theorem 15.4.1 (p. 702).

* `TorusLocalFormula`: near every `e₀ ∈ E`, an oriented tame structure (Definition 9.3.5) at
  `[ξ_e₀]` describing the canonical orientation of the trivial perturbation, with sheets in the
  integration class, whose constant maps are those of a ball `B(e₀, r)`, `r ≤ 1/2`, and whose
  local measure (9.20) of `|[ξ_{A'}]|` is `∫_{A'} ω(α e) dμ_b(e)`.
* **`torus_integralFormula_of_local`**: for cocompact `Λ`, `TorusLocalFormula` gives
  `TorusIntegralFormula`: the branched integral is glued from the local measures
  (`torus_integral_eq_of_local`) and the fundamental domain is changed by `Λ`-periodicity.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace MeasureTheory

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q : TorusQ L} (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ) (k' : ℕ) (δ' : ℝ)
  (hδ : 0 < δ 0)

local notation "J'" => torusJ L J₀ hsq
local notation "FbT" => torusFb L hsq hskew J' A δ h0 hmono d
local notation "h339T" => torusFb_proposition_3_39 L hsq hskew J' A δ h0 hmono d
local notation "cT" => torusCover L hsq hskew J' A δ h0 hmono d
local notation "SEPT" => torusSEP L hsq hskew A δ h0 hmono d
local notation "ιT" => torusFibRep L hsq hskew A δ h0 hmono d k' δ'
local notation "hdT" => torusFibRep_dbarInDom (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d) G k' δ'
local notation "FT" => dbarFunctor (FbT) (h339T) (ιT) (hdT) (cT)
local notation "hTFT" => torusU_tangentFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hLFT" => torusU_locallyFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hCR" => torus_crProps L hsq hskew A G δ h0 hmono d k' δ' hδ
local notation "sT" => dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)
local notation "cstT" => torusCstObj L hsq hskew A δ h0 hmono d
local notation "ψT" => torusψ L hsq hskew A δ h0 hmono d

open TorusModelOrient MPolyfold

/-- The trivial perturbation `Λ₀` of `∂̄_J` on the model, with the canonical orientation of
Theorem 15.4.1 (2021 p. 702) for the ray `torusθ` (Definition 15.4.2, p. 702). -/
abbrev torusTrivialPert {n : (torusV L hsq hskew J' A δ h0 hmono d).groupoid.OrbitSpace → ℝ}
    {U' : Set (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace}
    (hcc : (sT).1.ControlsCompactness n U') {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E) :
    OrientedRegularPerturbation (SEPT) (FT) m' :=
  trivialPerturbation (torus_admitsBumpFunctions L hsq hskew A δ h0 hmono d)
    (torus_boundary L hsq hskew A δ h0 hmono d) hcc.1 hcc.2.1 hcc _
    (torusR_canonicalInput L hsq hskew A G δ h0 hmono d k' δ' hδ hm)
    (torus_isTransversal L hsq hskew A G δ h0 hmono d k' δ' hδ)

/-- **The local formula along the constant maps** (Memoir Theorem 1.12, p. 9; Definition 9.3.5,
2021 p. 426, (9.20), p. 437, and Theorem 15.4.1, p. 702): for every `(n, U)` controlling
compactness, every form `ω`, every coordinate frame `α` of `e ↦ [ξ_e]` for `b = torusBasis` and
every `e₀ ∈ E`, there are `0 < r ≤ 1/2` and an oriented tame structure `C` at `[ξ_e₀]`
describing the canonical orientation, with sheets in the integration class, such that the
constant maps in `U(C)` are those of `B(e₀, r)`, `e ↦ ω(α e)` is integrable near `e₀`, and for
measurable `A' ⊆ B(e₀, r)` with `[ξ_{A'}] ⊆ U(C)` the local measure of `|[ξ_{A'}]|` is
`∫_{A'} ω(α e) dμ_b(e)`. -/
def TorusLocalFormula {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E) : Prop :=
  ∀ {n : (torusV L hsq hskew J' A δ h0 hmono d).groupoid.OrbitSpace → ℝ}
    {U' : Set (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace}
    (hcc : (sT).1.ControlsCompactness n U') (w : (SEPT).baseEP.epFormsInfty (m' + 1))
    (α : E → Fin (m' + 1) → (SEPT).X.PObj.TangentSpace),
    IsTorusFrame L hsq hskew A δ h0 hmono d (torusBasis hm) α →
    ∀ e₀ : E, ∃ r > 0, r ≤ 1 / 2 ∧ ∃ C : (SEPT).X.OrientedTameStructure (m' + 1)
        (fun z => ((torusTrivialPert L hsq hskew A G δ h0 hmono d k' δ' hδ hcc hm).Λ
          ((FT) z) : ℚ)) (cstT e₀),
      (∀ i, C.M i ∈ ((SEPT).baseEP.epFormsInftyEval (m' + 1)).sheets) ∧
      C.Represents (torusTrivialPert L hsq hskew A G δ h0 hmono d k' δ' hδ hcc hm).T ∧
      (∀ y ∈ C.U, y ∈ range cstT → ∃ e ∈ Metric.ball e₀ r, cstT e = y) ∧
      (∃ r' > 0, IntegrableOn (fun e => ((SEPT).baseEP.epFormsInftyEval (m' + 1)).ev w (α e))
        (Metric.ball e₀ r') (torusBasis hm).addHaar) ∧
      ∀ A' ⊆ Metric.ball e₀ r ∩ cstT ⁻¹' C.U, MeasurableSet A' →
        C.localMeasure (((SEPT).baseEP.epFormsInftyEval (m' + 1)).sheetIntegration
          (Nat.succ_pos m')) w (ψT '' A') =
          ∫ e in A', ((SEPT).baseEP.epFormsInftyEval (m' + 1)).ev w (α e) ∂(torusBasis hm).addHaar

set_option maxHeartbeats 1000000 in
-- matching the oriented tame structures of the local formula unfolds the trivial perturbation
/-- **`TorusIntegralFormula` from the local formula** (Memoir Theorem 1.12, p. 9; Theorem 9.5.4,
2021 p. 438, and Definition 9.5.6, p. 439), for cocompact `Λ`. -/
theorem torus_integralFormula_of_local (hL : L.Cocompact) {m' : ℕ}
    (hm : m' + 1 = Module.finrank ℝ E)
    (hloc : TorusLocalFormula L hsq hskew A G δ h0 hmono d k' δ' hδ hm) :
    TorusIntegralFormula L hsq hskew A G δ h0 hmono d k' δ' hδ hm := by
  intro n U' hcc w α hα K₀ hK₀
  have hsupp := (torus_trivialSolutionSet L hsq hskew A G δ h0 hmono d k' δ' hδ hcc hm).2.2.2
  rw [setIntegral_fundamentalDomain_eq L hsq hskew A δ h0 hmono d (torusBasis hm) hα _ _ hK₀
    (torusDomain_isAddFundamentalDomain L hL _)]
  have hint : ∀ e₀ : E, ∃ r > 0, IntegrableOn
      (fun e => ((SEPT).baseEP.epFormsInftyEval (m' + 1)).ev w (α e)) (Metric.ball e₀ r)
      (torusBasis hm).addHaar := fun e₀ => by
    obtain ⟨r, hr, hr2, C, hS, hCT, hU, hi, hform⟩ := hloc hcc w α hα e₀
    exact hi
  refine torus_integral_eq_of_local L hsq hskew A δ h0 hmono d hL
    (torusTrivialPert L hsq hskew A G δ h0 hmono d k' δ' hδ hcc hm) hsupp w (torusBasis hm).addHaar
    (fun e => ((SEPT).baseEP.epFormsInftyEval (m' + 1)).ev w (α e))
    (fun γ e => by rw [isTorusFrame_add L hsq hskew A δ h0 hmono d _ hα]) (fun e₀ => ?_) hint
  obtain ⟨r, hr, hr2, C, hS, hCT, hU, -, hform⟩ := hloc hcc w α hα e₀
  exact ⟨r, hr, C, hS, hCT, hU, injOn_torusψ_ball L hsq hskew A δ h0 hmono d e₀ hr2, hform⟩

end GWMemoir
