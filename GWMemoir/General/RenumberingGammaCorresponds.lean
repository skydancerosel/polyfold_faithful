import GWMemoir.General.RenumberingPairing
import GWMemoir.General.ModuliRenumberingGamma

/-!
# The map `γ : Z_{g,m,A} → M̄_{g,m}` for the lifted families `A_i` and `A_i^σ`

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.8 and 1.12.

The map `γ` of Theorem 1.8 commutes with the renumbering `R_σ` of the marked points of the stable maps and of the stable surfaces.  Under
the equivalence of the strong bundles `W → Z_{g,m,A}` which are given by the lifted families `A_i` and `A_i^σ` the form `γ^*(R_σ^*β)`
corresponds to the form `γ^*β`.

* **`RenumberingFunctor.gammaCorresponds`**: the statement for every strong bundle equivalence over the identity of the parameters.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace CategoryTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.EPLocalization Polyfold.EPLocalization.EPLoc
open Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization Polyfold.StrongPolyfoldBundleStructure
open Polyfold.GCT Polyfold.GCT.VectorBundle
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GWMemoir GoodData GoodData.UniformizingDomain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] [Nontrivial E]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}
  (hJ : IsCompatible om J) {h0 : 0 < δ 0}
  {h1 : δ 0 < 2 * Real.pi} (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) {g : ℤ} (h3 : 3 ≤ 2 * g + m)
  {c : Module.Dual ℝ (DeRhamH2 E Q)} {D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)}
  {κ : Type} {A : κ → LiftedChart om m δ J}
  {hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x)))}
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)
  (hA : CoversSmoothPart hJ.isTame A) {σ : Equiv.Perm (Fin m)}
  (R : RenumberingFunctor σ h0 h1 g c D.metrizable_natTop A hcov (covers_permutedChart σ hcov) (D.liftedTransitionsSmooth A)
    (D.liftedTransitionsSmooth fun j => permutedChart σ (A j)))

set_option maxHeartbeats 3200000 in -- the two models are unfolded
/-- **`γ ∘ R_σ = R_σ ∘ γ`**: the forms `γ^*(R_σ^*β)` for the families `A_i` and `γ^*β` for the families `A_i^σ` correspond. -/
theorem RenumberingFunctor.gammaCorresponds : R.GammaCorresponds hJ hmono hlt h3 hest hA := fun _ β =>
  isFormMap_typeGamma σ D.metrizable_natTop (fun _ _ h => let ⟨V, _, hV⟩ := D.T_germ h; ⟨V, hV⟩)
    (exists_stabilizationCover h0 h1 g c h3 (hasStabilizationFamilies h0 hmono hlt)).some h3 R _ β.1

end GWMemoir.General
