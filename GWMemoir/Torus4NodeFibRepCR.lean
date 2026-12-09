import GWMemoir.Torus4NodeFibRep

/-!
# `CRProps` and Theorem 1.11 on the nodal charts, from the zeros of the filled section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 (p. 8),
Theorem 4.6 (p. 101) and Propositions 4.7, 4.23, 4.25 (pp. 102–121), on the strong bundles
`W → Z` of `GWMemoir.Torus4NodeB` (`12 | 34`) and `GWMemoir.Torus4NodeBRel` (relabelled), with
the fibre representations `t4nfrRep`, `t4nfrRRep` of `GWMemoir.Torus4NodeFibRep`.

The results of `GWMemoir.Torus4NodeFibCR` and `GWMemoir.Torus4NodeFibRel` take `ι_V`, `DbarInDom`
and `hfib`; here these three are built, and the only hypothesis left is `T4nZeros` (the glued map
`Ψ(a, η)` is `J`-holomorphic exactly where `fGlue(a, η) = 0`).

* **`t4nfr_crProps`**, **`memoir_theorem_1_11_torus4_node_zeros`**,
  **`torus4_node_index_4_6_zeros`**: `12 | 34`.
* **`t4nfrR_crProps`**, **`memoir_theorem_1_11_torus4_node_rel_zeros`**,
  **`torus4_node_rel_index_4_6_zeros`**: every relabelling `σ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle
open Neck (isCutoff_stdCutoff)

open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction Polyfold.StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (om : SymplecticForm E Q) (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  (h1 : ∀ j, A.s0 j = 1) (σ : Equiv.Perm (Fin 4)) {Jt : AlmostComplexStructure E Q}
  (k' : ℕ) (δ' : ℝ) (hZ : T4nZeros om q J hsm G δ h0 hmono hA hδ hδ0 hG Jt)

/-! ### 1. The splitting `12 | 34` -/

section SaQ

local notation "FbN" => t4nbFb om q J hsm G δ h0 hmono hA hδ hδ0 hG h1
local notation "h339N" => t4nbFb_proposition_3_39 om q J hsm G δ h0 hmono hA hδ hδ0 hG h1
local notation "cN" => t4nbCover om q J hsm G δ h0 hmono hA hδ hδ0 hG h1
local notation "ιN" => t4nfrRep h1 k' δ' hZ
local notation "hdN" => t4nfrRep_dbarInDom h1 k' δ' hZ

/-- **`CRProps` on the nodal chart `12 | 34`** (memoir Propositions 4.7, 4.23, 4.25,
pp. 102–121), for the fibre representation `t4nfrRep`, under `T4nZeros`. -/
theorem t4nfr_crProps : CRProps (FbN) (h339N) (ιN) (hdN) (cN) :=
  t4nf_crProps om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 (ιN) (hdN) (t4nfrRep_hfib h1 k' δ' hZ)

/-- **Memoir Theorem 1.11 on the nodal chart `12 | 34`** (p. 8, Fredholm part; 2021 Definitions
3.1.16, 3.6.4), under `T4nZeros`: `∂̄_J` is an sc-Fredholm section with tame germs on the model
`W_Ψ̄ → X_Ψ` over `O_q`. -/
theorem memoir_theorem_1_11_torus4_node_zeros :
    ((ofProposition_3_39 (FbN) (h339N)).modelSEP (cN).Ψ).B.IsScFredholmSectionTame
      (dbarFunctor (FbN) (h339N) (ιN) (hdN) (cN)) :=
  memoir_theorem_1_11_torus4_node om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 (ιN) (hdN)
    (t4nfrRep_hfib h1 k' δ' hZ)

/-- **Memoir Theorem 4.6 on the nodal chart `12 | 34`** (p. 101; `2n + 2` for `g = 0`, `A = 0`,
`k = 4`), under `T4nZeros`: the index is `dim E + 2` at every smooth point. -/
theorem torus4_node_index_4_6_zeros
    (o : OrientationRep (dbarSection saQ_tangentFaithful saQ_locallyFaithful (FbN) (h339N) (ιN)
      (hdN) (cN) (t4nfr_crProps om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 k' δ' hZ)))
    (ho : o.a = sectionRepOfFunctor (gwStructure saQ_tangentFaithful saQ_locallyFaithful (FbN)
      (h339N) (cN)) rfl _
      (dbarFunctor_mem_fredholm (t4nfr_crProps om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 k' δ'
        hZ)).1) :
    Index_4_6 o (Module.finrank ℝ E + 2) :=
  torus4_node_index_4_6 om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 (ιN) (hdN)
    (t4nfrRep_hfib h1 k' δ' hZ) o ho

end SaQ

/-! ### 2. The relabelled splittings -/

section Rel

local notation "FbR" => t4nbRFb om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ
local notation "h339R" => t4nbRFb_proposition_3_39 om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ
local notation "cR" => t4nbRCover om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ
local notation "ιR" => t4nfrRRep h1 σ k' δ' hZ
local notation "hdR" => t4nfrRRep_dbarInDom h1 σ k' δ' hZ

/-- **`CRProps` on the relabelled nodal chart `Ψ_σ`**, under `T4nZeros`. -/
theorem t4nfrR_crProps : CRProps (FbR) (h339R) (ιR) (hdR) (cR) :=
  t4nfR_crProps om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ (ιR) (hdR) (t4nfrRRep_hfib h1 σ k' δ' hZ)

/-- **Memoir Theorem 1.11 on the relabelled nodal chart `Ψ_σ`** (p. 8), under `T4nZeros`. -/
theorem memoir_theorem_1_11_torus4_node_rel_zeros :
    ((ofProposition_3_39 (FbR) (h339R)).modelSEP (cR).Ψ).B.IsScFredholmSectionTame
      (dbarFunctor (FbR) (h339R) (ιR) (hdR) (cR)) :=
  memoir_theorem_1_11_torus4_node_rel om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ (ιR) (hdR)
    (t4nfrRRep_hfib h1 σ k' δ' hZ)

/-- **Memoir Theorem 4.6 on the relabelled nodal chart `Ψ_σ`** (p. 101), under `T4nZeros`: the
index is `dim E + 2` at every smooth point. -/
theorem torus4_node_rel_index_4_6_zeros
    (o : OrientationRep (dbarSection t4n_tangentFaithful t4n_locallyFaithful (FbR) (h339R) (ιR)
      (hdR) (cR) (t4nfrR_crProps om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ k' δ' hZ)))
    (ho : o.a = sectionRepOfFunctor (gwStructure t4n_tangentFaithful t4n_locallyFaithful (FbR)
      (h339R) (cR)) rfl _
      (dbarFunctor_mem_fredholm (t4nfrR_crProps om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ k' δ'
        hZ)).1) :
    Index_4_6 o (Module.finrank ℝ E + 2) :=
  torus4_node_rel_index_4_6 om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ (ιR) (hdR)
    (t4nfrRRep_hfib h1 σ k' δ' hZ) o ho

end Rel

end GWMemoir
