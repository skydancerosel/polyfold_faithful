import GWMemoir.TorusCR
import GWMemoir.Invariants
import Polyfold.Chapter6.DegIndexLevelZero

/-!
# Memoir Theorems 1.11, 4.6 and 1.12 on `Z_{0,3}(T^{2n})`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179: Theorem 1.11 (p. 8),
Theorem 4.6 (p. 101) and Theorem 1.12 (p. 9) for the flat torus `T^{2n} = E/Λ` with the constant
complex structure `J₀`, genus `0`, `k = 3` marked points and `A = 0`, at `0 < δ₀`.

* `memoir_theorem_1_11_torus`: `∂̄_J` is an sc-Fredholm section with tame germs on the model of
  `Z_{0,3}(T^{2n})` (from `torus_crProps`);
* `torus_index_4_6`: for the orientation on the model functor, the index is `2n = dim E` at every
  smooth point (Theorem 4.6, Riemann–Roch with `g = 0`, `A = 0`, `k = 3`);
* `torus_boundary`: `∂Z_{0,3}(T^{2n}) = ∅`;
* `memoir_theorem_1_12_torus`: Theorem 1.12 for `Z_{0,3}(T^{2n})`, with `CRProps`, the actions'
  faithfulness, `∂Z = ∅` and `Index_4_6` proved, and with the bump functions, Gromov compactness,
  the orientation and the evaluation map as arguments (2021 Theorem 16.6.6).
-/

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

section Boundary

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  {A : SectionAtlas (E := E) sphere3 (fun _ => q)} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
  {hmono : StrictMono δ}

/-- **`E₀ / Λ'` has no boundary**: the degeneracy index (2021 Definition 2.4.1) is `0` at every
point, read in a descended chart with `C = E₀`. -/
theorem torusPoly_degIndex (L : TorusLattice E) (x : ULift.{1} (TorusX L A δ h0 hmono)) :
    (torusPoly L A δ h0 hmono).degIndex x = 0 := by
  obtain ⟨a, rfl⟩ := (torusP_isDescentMap L A δ h0 hmono).surjective x
  have hz := zero_mem_secSc_smooth A δ h0 hmono
  refine Nat.le_zero.1 (((torusPoly L A δ h0 hmono).degIndex_le (tChart_isChart L a 0 hz)
    (mem_tChart_source L a 0 hz)).trans (le_of_eq ?_))
  unfold MPolyfold.chartDegIndex
  rw [tChart_model_C]
  exact Polyfold.degIndex_univ _ _

end Boundary

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q : TorusQ L} (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ) (k' : ℕ) (δ' : ℝ)
  (hδ : 0 < δ 0)

local notation "J'" => torusJ L J₀ hsq
local notation "FbT" => torusFb L hsq hskew J' A δ h0 hmono d
local notation "h339T" => torusFb_proposition_3_39 L hsq hskew J' A δ h0 hmono d
local notation "ιT" => torusFibRep L hsq hskew A δ h0 hmono d k' δ'
local notation "hdT" => torusFibRep_dbarInDom (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d) G k' δ'
local notation "cT" => torusCover L hsq hskew J' A δ h0 hmono d
local notation "hTFT" => torusU_tangentFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hLFT" => torusU_locallyFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hCR" => torus_crProps L hsq hskew A G δ h0 hmono d k' δ' hδ

/-- **`∂Z_{0,3}(T^{2n}) = ∅`** (2021 Definitions 16.1.17, 17.1.30): the degeneracy index of the
Gromov–Witten polyfold of `T^{2n}` vanishes, since every object is `Ψ([ξ])` and `E₀ / Λ'` has no
boundary. -/
theorem torus_boundary :
    (gwBundle (hTFT) (hLFT) (FbT) (h339T) (cT)).polyfold.boundary = ∅ := by
  rw [polyfold_bundleOf]
  refine eq_empty_of_forall_notMem fun z hz => ?_
  induction z using Quotient.inductionOn with | h α => ?_
  change 1 ≤ PolyfoldClass.degIndex _ _ at hz
  erw [GCT.PolyfoldConstruction.degIndex_polyfoldClass] at hz
  obtain ⟨y, hy⟩ := torusΨ_surj L hsq hskew A δ h0 hmono d α
  rw [GCT.PolyfoldConstruction.definition_17_1_30 (torusΨ_mem L hsq hskew A δ h0 hmono d α) hy]
    at hz
  have h := torusPoly_degIndex (A := A) (δ := δ) (h0 := h0) (hmono := hmono) L y
  change 1 ≤ (torusPoly L A δ h0 hmono).degIndex y at hz
  omega

include hδ in
/-- **Memoir Theorem 1.11 on `Z_{0,3}(T^{2n})`** (p. 8, Fredholm part; 2021 Definitions 3.1.16,
3.6.4): the Cauchy–Riemann section `∂̄_J` is an sc-Fredholm section with tame germs on the model
`W_Ψ̄ → X_Ψ` of the Gromov–Witten polyfold of `T^{2n}`, for `0 < δ₀`. -/
theorem memoir_theorem_1_11_torus :
    ((ofProposition_3_39 (FbT) (h339T)).modelSEP (cT).Ψ).B.IsScFredholmSectionTame
      (dbarFunctor (FbT) (h339T) (ιT) (hdT) (cT)) :=
  (memoir_theorem_1_11 (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1

/-- **Memoir Theorem 4.6 on `Z_{0,3}(T^{2n})`** (p. 101; Riemann–Roch with `g = 0`, `A = 0`,
`k = 3`: `2n(1 − g) + 2c₁(A) + 6g − 6 + 2k = 2n`): for the orientation on the model functor, the
index is `dim E = 2n` at every smooth point, for `0 < δ₀`. -/
theorem torus_index_4_6 (o : OrientationRep (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT)
      (cT) (hCR)))
    (ho : o.a = sectionRepOfFunctor (gwStructure (hTFT) (hLFT) (FbT) (h339T) (cT)) rfl _
      (dbarFunctor_mem_fredholm (hCR)).1) :
    Index_4_6 o (Module.finrank ℝ E) :=
  index_4_6_of_fillerIndex (index_4_6_of_pieces (h := hCR)
    (fun i x hx => by
      rw [torus_dbarPiece_eq]
      exact torusCR_fillerIndex L hsq hskew J' A G δ h0 hmono d hδ x hx) o.a ho)

/-- **Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})`** (p. 9; 2021 Theorem 16.6.6), for `0 < δ₀` and
`m' + 1 = dim E = 2n`: with `CRProps`, the faithfulness of the actions, `∂Z = ∅` and the index
formula `Index_4_6` proved here, and with sc-smooth bump functions, Gromov compactness, the
orientation `o` of `∂̄_J` on the model functor and an sc-smooth `ev : Z → W'` as arguments,
admissible perturbations of `∂̄_J` exist, and `∫_{S(∂̄_J, λ)} ev^*τ` is the same for any two of
them and depends only on the class of the closed form `τ`. -/
theorem memoir_theorem_1_12_torus
    (hbump : (gwBundle (hTFT) (hLFT) (FbT) (h339T) (cT)).polyfold.AdmitsBumpFunctions)
    (hcs : GromovCompactness (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR))
    {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E)
    (o : OrientationRep (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)))
    (ho : o.a = sectionRepOfFunctor (gwStructure (hTFT) (hLFT) (FbT) (h339T) (cT)) rfl _
      (dbarFunctor_mem_fredholm (hCR)).1)
    {W' : Type 1} [TopologicalSpace W'] {dW : PolyfoldClass W'}
    (ev : ScMap (gwBundle (hTFT) (hLFT) (FbT) (h339T) (cT)).polyfold dW) :
    ∃ (n : (torusV L hsq hskew J' A δ h0 hmono d).groupoid.OrbitSpace → ℝ)
      (U' : Set (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace),
      (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1.ControlsCompactness n U' ∧
      (∃ P : OrientedPerturbation
          (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1 m',
        P.IsAdmissible n U' ∧
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P) ∧
      ∀ P₀ P₁ : OrientedPerturbation
          (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1 m',
        P₀.IsAdmissible n U' →
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P₀ →
        P₁.IsAdmissible n U' →
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P₁ →
        ∀ τ : ScForm dW (m' + 1), ScForm.d τ = 0 → ∀ η : ScForm dW m',
          P₀.integral (ScMap.pullback ev (m' + 1) (τ + ScForm.d η)) =
            P₁.integral (ScMap.pullback ev (m' + 1) τ) := by
  have hidx : Index_4_6 o (m' + 1) := by
    rw [hm]; exact torus_index_4_6 L hsq hskew A G δ h0 hmono d k' δ' hδ o ho
  exact memoir_theorem_1_12 (hCR) hbump (torus_boundary L hsq hskew A δ h0 hmono d) hcs o ho
    hidx ev

end GWMemoir
