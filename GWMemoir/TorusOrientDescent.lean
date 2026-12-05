import GWMemoir.TorusOrientRep
import GWMemoir.TorusInputs

/-!
# Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})` with the orientation as the only input

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for the
flat torus `T^{2n} = E/Λ` with cocompact `Λ`, the constant `J₀`, genus `0`, three marked points and
`A = 0`.  The orientation input is read as an orientation of the model functor `F = ∂̄_J` on
`X_Ψ = Σ_{pt} E₀ / Λ'` in the sense of Definition 6.6.16, 2021 p. 225.

* `TorusModelOrientable`: the statement "the model functor `F = ∂̄_J` has an orientation in the
  sense of Definition 6.6.16".
* **`memoir_theorem_1_12_torus_of_orientable`**: Theorem 1.12 on `Z_{0,3}(T^{2n})` for `0 < δ₀`,
  cocompact `Λ`, `m' + 1 = dim E` and `ev`, from `TorusModelOrientable`; the bump functions
  (`torus_admitsBumpFunctions`), Gromov compactness (`torus_gromovCompactness`), the topology of
  Theorem 6.6.17 and the invariance under the morphisms (`torusOrientationRep`) are supplied.

## Not formalized here

`TorusModelOrientable` itself.  On the local model `E₀ ◁ F` (one global chart) the orientation
`o_b` is `torus_isSectionOrientation`.  On `X_Ψ` the charts are the descended charts
`[b] ↦ b − e` (`tChart`) pulled back to `O × F₀` (`cpChartData`) and pushed into the disjoint
union (`StrongBundleChart.sigmaPush`); in each of them the section reads `v ↦ D(v + e)`
(`torusCR_tChart_symm`), so the construction `orθ` and the push-forwards along straight segments
(`push_orθ`) carry over chart by chart.  What is needed beyond that is the comparison of two such
charts at a smooth point: their base transition is a translation by `e − e' + λ`, `λ ∈ Λ'`,
locally constant, so `ChartPoint.baseDeriv` is the identity of `E₀`, and the fibre transition
`ChartPoint.fiberMap` is the identity of `F₀`; with `orTransfer_surjRay` the orientation which
induces `θ` on `ker D` in one chart then induces `θ` in the other.
-/

set_option maxSynthPendingDepth 3

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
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
local notation "hTFT" => torusU_tangentFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hLFT" => torusU_locallyFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hCR" => torus_crProps L hsq hskew A G δ h0 hmono d k' δ' hδ
local notation "FT" => dbarFunctor (FbT) (h339T) (ιT) (hdT) (cT)
local notation "hfT" => memoir_theorem_1_11_torus L hsq hskew A G δ h0 hmono d k' δ' hδ

/-- **The model functor `F = ∂̄_J` of `Z_{0,3}(T^{2n})` has an orientation** in the sense of
Definition 6.6.16, 2021 p. 225: a map `y ↦ o_y ∈ Or_y^F` on the smooth points of
`X_Ψ = Σ_{pt} E₀ / Λ'` which is a continuous orientation over every orientable neighbourhood. -/
def TorusModelOrientable : Prop :=
  haveI := paracompactSpace_rn_prod (SEPT).X.PObj
  haveI := paracompactSpace_rn_pullback (SEPT).B
  ∃ o : ∀ x (hs : x ∈ (SEPT).X.PObj.smoothSet), Orx (FT) (hfT).toIsScFredholmSection x hs,
    IsSectionOrientation (FT) (hfT).toIsScFredholmSection o

/-- **Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})` with the orientation as the only input** (p. 9;
2021 Theorem 16.6.6), for `0 < δ₀`, cocompact `Λ` and `m' + 1 = dim E = 2n`: from an orientation
of the model functor in the sense of Definition 6.6.16 (2021 p. 225) there is an orientation `R`
of `∂̄_J` in the sense of Definition 16.6.5 on the model representative, and for it admissible
perturbations exist and `∫_{S(∂̄_J, λ)} ev^*τ` depends only on the class of the closed form `τ`.
The bump functions on `Z` and Gromov compactness are proved (`torus_admitsBumpFunctions`,
`torus_gromovCompactness`). -/
theorem memoir_theorem_1_12_torus_of_orientable (hL : L.Cocompact) {m' : ℕ}
    (hm : m' + 1 = Module.finrank ℝ E)
    (hor : TorusModelOrientable L hsq hskew A G δ h0 hmono d k' δ' hδ)
    {W' : Type 1} [TopologicalSpace W'] {dW : PolyfoldClass W'}
    (ev : ScMap (gwBundle (hTFT) (hLFT) (FbT) (h339T) (cT)).polyfold dW) :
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
          ∀ τ : ScForm dW (m' + 1), ScForm.d τ = 0 → ∀ η : ScForm dW m',
            P₀.integral (ScMap.pullback ev (m' + 1) (τ + ScForm.d η)) =
              P₁.integral (ScMap.pullback ev (m' + 1) τ) := by
  obtain ⟨o, ho⟩ := hor
  have hbump := torus_admitsBumpFunctions L hsq hskew A δ h0 hmono d
  let R := torusOrientationRep L hsq hskew A G δ h0 hmono d k' δ' hδ hbump o ho
  have hR := torusOrientationRep_a L hsq hskew A G δ h0 hmono d k' δ' hδ hbump o ho
  exact ⟨R, hR, memoir_theorem_1_12_torus L hsq hskew A G δ h0 hmono d k' δ' hδ hbump
    (torus_gromovCompactness L hsq hskew A G δ h0 hmono d k' δ' hδ hL) hm R hR ev⟩

end GWMemoir
