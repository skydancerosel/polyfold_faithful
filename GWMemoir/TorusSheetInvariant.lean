import GWMemoir.TorusSheetFormula
import GWMemoir.TorusEval

/-!
# Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})`: the invariant with the evaluation at the marked points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); in the
book, Theorem 16.6.6 (2021 p. 739) and Definition 9.5.6 (p. 439).

* `TorusUnitForm hm`: a closed sc-form `τ` on `Q³` such that the representative of
  `ev^*τ` on the model takes the value `1` on the coordinate frames of `e ↦ [ξ_e]`.
* **`memoir_theorem_1_12_torus_invariant_of_unitForm`**: given such a `τ`, the invariant of
  Theorem 1.12 for `ev = torusEv` is `covol(Λ) ≠ 0` (`torus_invariant_eq_covolume`, with the
  fundamental domain `torusDomain` and a frame from `exists_isTorusFrame`).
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
variable (L : TorusLattice E) [Fact L.Cocompact] {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q : TorusQ L} (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ) (k' : ℕ) (δ' : ℝ)
  (hδ : 0 < δ 0)

local notation "J'" => torusJ L J₀ hsq
local notation "FbT" => torusFb L hsq hskew J' A δ h0 hmono d
local notation "h339T" => torusFb_proposition_3_39 L hsq hskew J' A δ h0 hmono d
local notation "cT" => torusCover L hsq hskew J' A δ h0 hmono d
local notation "SEPT" => torusSEP L hsq hskew A δ h0 hmono d
local notation "E₀" => secSc A δ h0 hmono
local notation "ιT" => torusFibRep L hsq hskew A δ h0 hmono d k' δ'
local notation "hdT" => torusFibRep_dbarInDom (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d) G k' δ'
local notation "FT" => dbarFunctor (FbT) (h339T) (ιT) (hdT) (cT)
local notation "hz0" => zero_mem_secSc_smooth A δ h0 hmono
local notation "hfT" => memoir_theorem_1_11_torus L hsq hskew A G δ h0 hmono d k' δ' hδ
local notation "hTs" => crSc_surjective J' G δ h0 hmono hδ 0
local notation "KT" => AffOrient.kerOp (crSc J' G δ h0 hmono)
local notation "cstT" => torusCstObj L hsq hskew A δ h0 hmono d
local notation "hTFT" => torusU_tangentFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hLFT" => torusU_locallyFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hCR" => torus_crProps L hsq hskew A G δ h0 hmono d k' δ' hδ
local notation "sT" => dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)
local notation "ψT" => torusψ L hsq hskew A δ h0 hmono d
local notation "RT" => torusR L hsq hskew A G δ h0 hmono d k' δ' hδ

open TorusModelOrient MPolyfold AffOrient StrongBundle StrongRetr

/-- **A unit form for the evaluation at the marked points** (Memoir Theorem 1.12, p. 9): a closed
`τ ∈ Ω^{2n}_sc(Q³)` such that, for every coordinate frame `α` of `e ↦ [ξ_e]` for `b = torusBasis`,
the representative of `ev^*τ` on the model takes the value `1` on `α e` for every `e ∈ E`. -/
def TorusUnitForm {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E) : Prop :=
  ∃ τ : ScForm (powClass E (TorusQ L) 3) (m' + 1), ScForm.d τ = 0 ∧
    ∀ α : E → Fin (m' + 1) → (SEPT).X.PObj.TangentSpace,
      IsTorusFrame L hsq hskew A δ h0 hmono d (torusBasis hm) α → ∀ e,
        ((SEPT).baseEP.epFormsInftyEval (m' + 1)).ev
          (ScForm.toStructure (RT).a.S.toPolyfoldStructure (toPolyfoldStructure_mem (RT).a.hS)
            (ScMap.pullback (torusEv L hsq hskew A δ h0 hmono d) (m' + 1) τ)) (α e) = 1

/-- **Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})`: the invariant is `covol(Λ)`** (p. 9; 2021
Theorem 16.6.6, Definition 9.5.6, p. 439), for cocompact `Λ`, `0 < δ₀`, `m' + 1 = dim E = 2n` and
`ev = torusEv`: given a unit form `τ` (`TorusUnitForm hm`), for every admissible `θ̂` with the
orientation inherited from `R`, `∫_θ̂ ev^*τ = μ_b(K₀) ≠ 0`, `K₀` the fundamental domain
`torusDomain` of `Λ`. -/
theorem memoir_theorem_1_12_torus_invariant_of_unitForm {m' : ℕ}
    (hm : m' + 1 = Module.finrank ℝ E) (hU : TorusUnitForm L hsq hskew A G δ h0 hmono d k' δ' hδ hm) :
    ∃ τ : ScForm (powClass E (TorusQ L) 3) (m' + 1), ScForm.d τ = 0 ∧
    ∃ (n : (torusV L hsq hskew J' A δ h0 hmono d).groupoid.OrbitSpace → ℝ)
      (U' : Set (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace),
      (sT).1.ControlsCompactness n U' ∧
      ∀ P : OrientedPerturbation (sT).1 m', P.IsAdmissible n U' →
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) (RT) P →
        P.integral (ScMap.pullback (torusEv L hsq hskew A δ h0 hmono d) (m' + 1) τ) =
            ((torusBasis hm).addHaar (torusDomain L Fact.out)).toReal ∧
          P.integral (ScMap.pullback (torusEv L hsq hskew A δ h0 hmono d) (m' + 1) τ) ≠ 0 := by
  obtain ⟨τ, hτ, hτ1⟩ := hU
  obtain ⟨α, hα⟩ := exists_isTorusFrame L hsq hskew A G δ h0 hmono d k' δ' hδ (torusBasis hm)
  have h1 := hτ1 α hα
  have hK := torusDomain_isAddFundamentalDomain L (Fact.out : L.Cocompact) (torusBasis hm).addHaar
  have key := torus_invariant_eq_covolume L hsq hskew A G δ h0 hmono d k' δ' hδ Fact.out hm
    (torusEv L hsq hskew A δ h0 hmono d) α hα _ hK τ hτ h1
  exact ⟨τ, hτ, key⟩

end GWMemoir
