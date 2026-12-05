import GWMemoir.TorusEvalMap
import GWMemoir.TorusOrientModel
import GWMemoir.EvaluationForms

/-!
# Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})` with the evaluation at the marked points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for the
flat torus `T^{2n} = E/Λ` with cocompact `Λ` (as `Fact L.Cocompact`), the constant `J₀`, genus `0`,
three marked points and `A = 0`; read through the 2021 book, Definition 16.1.8 (sc-smooth maps
between polyfolds) and Theorem 16.6.6.

* **`torus_evaluation_scSmooth`**: `Evaluation_ScSmooth` for `Z_{0,3}(T^{2n})`: on the uniformizer
  `Ψ([ξ]) = π ∘ ξ`, `[ξ] ↦ (π ξ(z_1), π ξ(z_2), π ξ(z_3))` is sc-smooth into `Q³`
  (`torusEvX_isScSmoothMap`).
* `torusEv`: `ev = (ev_1, ev_2, ev_3) : Z → Q³` as an sc-smooth map of polyfolds (`gwEv`);
  `toFun_torusEv`: its continuous map is `ev`.
* `torusEv_cst`: on the class of the constant map `π ∘ ξ_e`, `ev = (π e, π e, π e)`;
  **`torusEv_solutionSet`**: every point of the solution set of `∂̄_J` is such a class.
* **`memoir_theorem_1_12_torus_ev`**: Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})` for `0 < δ₀`,
  `m' + 1 = dim E = 2n`, with `ev` the evaluation at the marked points and `τ` the sc-form of a
  closed `C^∞` form on `Q³` (`toScForm`): there is an orientation, admissible perturbations exist,
  and `∫_{S(∂̄_J, λ)} ev^*(τ + dη)` does not depend on the admissible perturbation nor on `η`.
* `memoir_theorem_1_12_torus_ev_scForm`: the same for every closed `τ ∈ Ω^{2n}_sc(Q³)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) [Fact L.Cocompact] {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q : TorusQ L} (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ) (k' : ℕ) (δ' : ℝ)
  (hδ : 0 < δ 0)

local notation "HB" => torusU_hasClassUniformizers L hsq hskew A δ h0 hmono d
local notation "H313" => torusU_theorem_3_13 (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "HCS" => torusU_csClosed (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "HPF" => torusU_pointFinite (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "TT" => torusT L hsq hskew A δ h0 hmono d
local notation "H322" => torusU_theorem_3_22 (TT)
local notation "H16" => torusU_theorem_1_6_sc (TT)
local notation "J'" => torusJ L J₀ hsq
local notation "FbT" => torusFb L hsq hskew J' A δ h0 hmono d
local notation "h339T" => torusFb_proposition_3_39 L hsq hskew J' A δ h0 hmono d
local notation "cT" => torusCover L hsq hskew J' A δ h0 hmono d
local notation "ιT" => torusFibRep L hsq hskew A δ h0 hmono d k' δ'
local notation "hdT" => torusFibRep_dbarInDom (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d) G k' δ'
local notation "hTFT" => torusU_tangentFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hLFT" => torusU_locallyFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hCR" => torus_crProps L hsq hskew A G δ h0 hmono d k' δ' hδ
local notation "LT" => torusLabel L hsq hskew A δ h0 hmono d

/-- **The sc-smoothness of the evaluation maps on `Z_{0,3}(T^{2n})`** (memoir p. 9; the named
`Evaluation_ScSmooth`): on the only uniformizer `Ψ([ξ]) = π ∘ ξ`, `[ξ] ↦ (u(z_i))_i` with
`u = π ∘ ξ` is sc-smooth into `Q³`. -/
theorem torus_evaluation_scSmooth :
    Evaluation_ScSmooth E (TorusQ L) (HB) (H313) (HCS) (HPF) (H322) (H16) (LT) := by
  rintro ⟨⟨Ψ, -⟩, α, hΨ⟩
  have h1 : Ψ = torusUnif L hsq hskew A δ h0 hmono d := mem_singleton_iff.1 hΨ
  subst h1
  refine (torusEvX_isScSmoothMap L A δ h0 hmono).congr fun o _ => ?_
  obtain ⟨z⟩ := o
  induction z using QuotientAddGroup.induction_on with | H x => rfl

/-- **`ev = (ev_1, ev_2, ev_3) : Z_{0,3}(T^{2n}) → Q³` as an sc-smooth map of polyfolds**
(memoir p. 9; 2021 Definition 16.1.8), `ev(S, j, M, D, u) = (u(z_1), u(z_2), u(z_3))`. -/
def torusEv :
    ScMap (gwBundle (hTFT) (hLFT) (FbT) (h339T) (cT)).polyfold (powClass E (TorusQ L) 3) :=
  gwEv (hTF := hTFT) (hLF := hLFT) (torus_evaluation_scSmooth L hsq hskew A δ h0 hmono d) (cT)

/-- The continuous map of `torusEv` (2021 Remark 16.1.9) is `ev` on classes of stable maps. -/
theorem toFun_torusEv : (torusEv L hsq hskew A δ h0 hmono d).toFun = evOrbit (LT) :=
  toFun_gwEv _ _

/-- **On the constant maps `π ∘ ξ_e`, `ev = (π e, π e, π e)`** (the solutions of `∂̄_J`,
`torus_dbar_zero_iff`). -/
theorem torusEv_cst (e : E) :
    (torusEv L hsq hskew A δ h0 hmono d).toFun
        ((torusCat L hsq hskew A δ h0 hmono d).toGroupoidStr.π
          (torusObj (cstSc0 (A := A) δ h0 hmono e))) =
      ULift.up fun _ => torusPi L e := by
  rw [toFun_torusEv, evOrbit_π]
  change ULift.up (fun i => torusPi L (torusEta (cstSc0 (A := A) δ h0 hmono e) (sphere3.marked i)))
    = _
  rw [torusEta_cst]

/-- **On the solution set the evaluation is `e ↦ (π e, π e, π e)`**: every solution of `∂̄_J` is the
class of a constant map `π ∘ ξ_e` (`torus_dbar_zero_iff`), at which `ev = (π e, π e, π e)`. -/
theorem torusEv_solutionSet :
    ∀ z ∈ (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1.solutionSet,
      ∃ e : E, z = (torusCat L hsq hskew A δ h0 hmono d).toGroupoidStr.π
          (torusObj (cstSc0 (A := A) δ h0 hmono e)) ∧
        (torusEv L hsq hskew A δ h0 hmono d).toFun z = ULift.up fun _ => torusPi L e := by
  have h' : (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1.solutionSet = _ :=
    solutionSet_fredholmSectionOfFunctor (gwStructure (hTFT) (hLFT) (FbT) (h339T) (cT)) rfl _
      (dbarFunctor_mem_fredholm (hCR))
  intro z hz
  rw [h'] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨e, rfl⟩ := (torus_dbar_zero_iff L hsq hskew A G δ h0 hmono d k' δ' x).1 hx
  exact ⟨e, rfl, torusEv_cst L hsq hskew A δ h0 hmono d e⟩

include hδ in
/-- **Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})` with the evaluation at the marked points**
(p. 9; 2021 Theorem 16.6.6), for cocompact `Λ`, `0 < δ₀` and `m' + 1 = dim E = 2n`: with
`ev = torusEv : Z → Q³` and `τ` a closed `C^∞` form on `Q³` (read as the sc-form `toScForm τ`,
closed by `d_toScForm_eq_zero`), there is an orientation `R` of `∂̄_J` (Definition 16.6.5 on the
model representative), admissible perturbations exist, and
`∫_{S(∂̄_J, λ₀)} ev^*(τ + dη) = ∫_{S(∂̄_J, λ₁)} ev^*τ`. -/
theorem memoir_theorem_1_12_torus_ev {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E) :
    ∃ R : OrientationRep (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)),
      R.a = sectionRepOfFunctor (gwStructure (hTFT) (hLFT) (FbT) (h339T) (cT)) rfl _
        (dbarFunctor_mem_fredholm (hCR)).1 ∧
      ∃ (n : (torusV L hsq hskew J' A δ h0 hmono d).groupoid.OrbitSpace → ℝ)
        (U' : Set (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace),
        (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1.ControlsCompactness
          n U' ∧
        (∃ P : OrientedPerturbation
            (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1 m',
          P.IsAdmissible n U' ∧
          IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) R P) ∧
        ∀ P₀ P₁ : OrientedPerturbation
            (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1 m',
          P₀.IsAdmissible n U' →
          IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) R P₀ →
          P₁.IsAdmissible n U' →
          IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) R P₁ →
          ∀ (τ : ManifoldForm (powModel E 3) (Fin 3 → TorusQ L) (m' + 1))
            (hτ : ManifoldForm.ContMDiffForm (powModel E 3) ∞ τ), ManifoldForm.extDeriv τ = 0 →
          ∀ η : ScForm (powClass E (TorusQ L) 3) m',
            P₀.integral (ScMap.pullback (torusEv L hsq hskew A δ h0 hmono d) (m' + 1)
                (toScForm (powModel E 3) (Fin 3 → TorusQ L) Homeomorph.ulift τ hτ +
                  ScForm.d η)) =
              P₁.integral (ScMap.pullback (torusEv L hsq hskew A δ h0 hmono d) (m' + 1)
                (toScForm (powModel E 3) (Fin 3 → TorusQ L) Homeomorph.ulift τ hτ)) := by
  obtain ⟨R, hR, n, U', hc, hex, hinv⟩ :=
    memoir_theorem_1_12_torus_unconditional L hsq hskew A G δ h0 hmono d k' δ' hδ
      (Fact.out : L.Cocompact) hm (torusEv L hsq hskew A δ h0 hmono d)
  exact ⟨R, hR, n, U', hc, hex, fun P₀ P₁ a₀ i₀ a₁ i₁ τ hτ hdτ η =>
    hinv P₀ P₁ a₀ i₀ a₁ i₁ _ (d_toScForm_eq_zero _ hτ (extD_formFamily_eq_zero _ hτ hdτ)) η⟩

include hδ in
/-- **Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})` with the evaluation, for sc-forms** (p. 9; 2021
Theorem 16.6.6): `memoir_theorem_1_12_torus_unconditional` with `ev = torusEv`, for every closed
`τ ∈ Ω^{2n}_sc(Q³)`. -/
theorem memoir_theorem_1_12_torus_ev_scForm {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E) :
    ∃ R : OrientationRep (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)),
      R.a = sectionRepOfFunctor (gwStructure (hTFT) (hLFT) (FbT) (h339T) (cT)) rfl _
        (dbarFunctor_mem_fredholm (hCR)).1 ∧
      ∃ (n : (torusV L hsq hskew J' A δ h0 hmono d).groupoid.OrbitSpace → ℝ)
        (U' : Set (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace),
        (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1.ControlsCompactness
          n U' ∧
        (∃ P : OrientedPerturbation
            (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1 m',
          P.IsAdmissible n U' ∧
          IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) R P) ∧
        ∀ P₀ P₁ : OrientedPerturbation
            (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1 m',
          P₀.IsAdmissible n U' →
          IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) R P₀ →
          P₁.IsAdmissible n U' →
          IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) R P₁ →
          ∀ τ : ScForm (powClass E (TorusQ L) 3) (m' + 1), ScForm.d τ = 0 →
          ∀ η : ScForm (powClass E (TorusQ L) 3) m',
            P₀.integral (ScMap.pullback (torusEv L hsq hskew A δ h0 hmono d) (m' + 1)
                (τ + ScForm.d η)) =
              P₁.integral (ScMap.pullback (torusEv L hsq hskew A δ h0 hmono d) (m' + 1) τ) :=
  memoir_theorem_1_12_torus_unconditional L hsq hskew A G δ h0 hmono d k' δ' hδ
    (Fact.out : L.Cocompact) hm (torusEv L hsq hskew A δ h0 hmono d)

end GWMemoir
