import GWMemoir.Torus4NodeFibRepSa
import GWMemoir.Torus4NodeFibRepCR

/-!
# Theorem 1.11 on the three nodal charts of `Z_{0,4}(T^{2n})`, from the kernel on `S_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 (p. 8),
Theorem 4.6 (p. 101), (4.4)–(4.6) and (4.18) (pp. 103–116), on the flat torus
`Q = T^{2n} = E / Λ` with `J = J₀` constant, for the splittings `12 | 34`, `13 | 24`, `14 | 23`.

`T4nZeros` (`GWMemoir.Torus4NodeFibRep`) asks `∂̄_J Ψ(p) = 0 ↔ fGlue(p) = 0` on `O_q`.  On the
torus it is proved except for one direction over `a ≠ 0`:

* over `a = 0`, both directions (`t4n_zeros_zero`);
* over `a ≠ 0`, `∂̄_J Ψ(p) = 0 → fGlue(p) = 0` (`t4n_zeros_sa_of_dbar`);
* over `a ≠ 0`, `fGlue(p) = 0 → ∂̄_J Ψ(p) = 0` is the named proposition **`T4nFillZerosSa`**:
  a zero `(a, η)` of the filled section `filledOp a = hatScale a ∘ (D + K_a)` gives a
  `J₀`-holomorphic glued map on `S_a`.  It is the reading of `⊕̂_a(fGlue)` as `∂̄_{J₀}` of the
  glued map on `S_a` (necks: `memoir_equation_4_18_glue`; core of `Z_a`:
  `saQA_section_identification`), equivalently `ker(filledOp a) ∩ O = ` the constants.

* **`t4n_zeros_torus`**: `T4nFillZerosSa → T4nZeros`.
* **`t4nfrT_crProps`**, **`memoir_theorem_1_11_torus4_node_fib`**,
  **`torus4_node_index_4_6_fib`**: `CRProps`, Theorem 1.11 and the index `dim E + 2` on the nodal
  chart `12 | 34` of the torus, under `T4nFillZerosSa`, with the fibre representation built in
  `GWMemoir.Torus4NodeFibRep`.
* **`t4nfrRT_crProps`**, **`memoir_theorem_1_11_torus4_node_rel_fib`**,
  **`torus4_node_rel_index_4_6_fib`**: the same for every relabelling `σ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle
open Neck (isCutoff_stdCutoff)
open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction Polyfold.StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : TorusLattice E) (J₀ : E →L[ℝ] E) (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (om : SymplecticForm E (TorusQ L)) (q : TorusQ L)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "JN" => torus4NodeJ J₀ hsq
local notation "JT" => torusJ L J₀ hsq
local notation "OQ" => saQCore q JN hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff

/-- **The zeros of the filled section over `a ≠ 0` are `J₀`-holomorphic glued maps** (memoir
(4.18), p. 116, read on `S_a`): for `p = (a, η)` in `O_q` with `a ≠ 0`, `fGlue(p) = 0` gives
`∂̄_{J₀} Ψ(p) = 0` on `S_a`. -/
def T4nFillZerosSa : Prop :=
  ∀ p : OQ, p.1.1 ≠ 0 → fGlue JN hsm G δ h0 hmono hA hδ hδ0 hG p.1 = 0 → (saQObj om p).dbar JT = 0

/-- **`T4nZeros` on the torus** from `T4nFillZerosSa`: over `a = 0` both directions hold
(`t4n_zeros_zero`), over `a ≠ 0` the direction `∂̄_J = 0 → fGlue = 0` holds
(`t4n_zeros_sa_of_dbar`). -/
theorem t4n_zeros_torus (h1 : ∀ j, A.s0 j = 1)
    (hK : T4nFillZerosSa L J₀ hsq om q hsm G δ h0 hmono hA hδ hδ0 hG) :
    T4nZeros om q JN hsm G δ h0 hmono hA hδ hδ0 hG JT := by
  intro p
  by_cases hp : p.1.1 = 0
  · exact t4n_zeros_zero L hsq om q hsm G δ h0 hmono hA hδ hδ0 hG p hp
  · exact ⟨t4n_zeros_sa_of_dbar L hsq om q hsm G δ h0 hmono hA hδ hδ0 hG h1 p hp, hK p hp⟩

variable (h1 : ∀ j, A.s0 j = 1) (σ : Equiv.Perm (Fin 4)) (k' : ℕ) (δ' : ℝ)
  (hK : T4nFillZerosSa L J₀ hsq om q hsm G δ h0 hmono hA hδ hδ0 hG)

/-! ### 1. The splitting `12 | 34` -/

section SaQ

local notation "hZ" => t4n_zeros_torus L J₀ hsq om q hsm G δ h0 hmono hA hδ hδ0 hG h1 hK
local notation "FbN" => t4nbFb om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1
local notation "h339N" => t4nbFb_proposition_3_39 om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1
local notation "cN" => t4nbCover om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1
local notation "ιN" => t4nfrRep h1 k' δ' (hZ)
local notation "hdN" => t4nfrRep_dbarInDom h1 k' δ' (hZ)

/-- **`CRProps` on the nodal chart `12 | 34` of `Z_{0,4}(T^{2n})`** (memoir Propositions 4.7,
4.23, 4.25), under `T4nFillZerosSa`. -/
theorem t4nfrT_crProps : CRProps (FbN) (h339N) (ιN) (hdN) (cN) :=
  t4nfr_crProps om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 k' δ' (hZ)

/-- **Memoir Theorem 1.11 on the nodal chart `12 | 34` of `Z_{0,4}(T^{2n})`** (p. 8), under
`T4nFillZerosSa`: `∂̄_J` is an sc-Fredholm section with tame germs on `W_Ψ̄ → X_Ψ`. -/
theorem memoir_theorem_1_11_torus4_node_fib :
    ((ofProposition_3_39 (FbN) (h339N)).modelSEP (cN).Ψ).B.IsScFredholmSectionTame
      (dbarFunctor (FbN) (h339N) (ιN) (hdN) (cN)) :=
  memoir_theorem_1_11_torus4_node_zeros om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 k' δ' (hZ)

/-- **Memoir Theorem 4.6 on the nodal chart `12 | 34` of `Z_{0,4}(T^{2n})`** (p. 101), under
`T4nFillZerosSa`: the index is `dim E + 2 = 2n + 2` at every smooth point. -/
theorem torus4_node_index_4_6_fib
    (o : OrientationRep (dbarSection saQ_tangentFaithful saQ_locallyFaithful (FbN) (h339N) (ιN)
      (hdN) (cN) (t4nfr_crProps om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 k' δ' (hZ))))
    (ho : o.a = sectionRepOfFunctor (gwStructure saQ_tangentFaithful saQ_locallyFaithful (FbN)
      (h339N) (cN)) rfl _
      (dbarFunctor_mem_fredholm (t4nfr_crProps om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 k' δ'
        (hZ))).1) :
    Index_4_6 o (Module.finrank ℝ E + 2) :=
  torus4_node_index_4_6_zeros om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 k' δ' (hZ) o ho

end SaQ

/-! ### 2. The relabelled splittings `13 | 24`, `14 | 23` -/

section Rel

local notation "hZ" => t4n_zeros_torus L J₀ hsq om q hsm G δ h0 hmono hA hδ hδ0 hG h1 hK
local notation "FbR" => t4nbRFb om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 σ
local notation "h339R" => t4nbRFb_proposition_3_39 om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 σ
local notation "cR" => t4nbRCover om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 σ
local notation "ιR" => t4nfrRRep h1 σ k' δ' (hZ)
local notation "hdR" => t4nfrRRep_dbarInDom h1 σ k' δ' (hZ)

/-- **`CRProps` on the relabelled nodal chart `Ψ_σ` of `Z_{0,4}(T^{2n})`**, under
`T4nFillZerosSa`. -/
theorem t4nfrRT_crProps : CRProps (FbR) (h339R) (ιR) (hdR) (cR) :=
  t4nfrR_crProps om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 σ k' δ' (hZ)

/-- **Memoir Theorem 1.11 on the relabelled nodal chart `Ψ_σ` of `Z_{0,4}(T^{2n})`** (p. 8),
under `T4nFillZerosSa`. -/
theorem memoir_theorem_1_11_torus4_node_rel_fib :
    ((ofProposition_3_39 (FbR) (h339R)).modelSEP (cR).Ψ).B.IsScFredholmSectionTame
      (dbarFunctor (FbR) (h339R) (ιR) (hdR) (cR)) :=
  memoir_theorem_1_11_torus4_node_rel_zeros om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 σ k' δ' (hZ)

/-- **Memoir Theorem 4.6 on the relabelled nodal chart `Ψ_σ` of `Z_{0,4}(T^{2n})`** (p. 101),
under `T4nFillZerosSa`: the index is `dim E + 2` at every smooth point. -/
theorem torus4_node_rel_index_4_6_fib
    (o : OrientationRep (dbarSection t4n_tangentFaithful t4n_locallyFaithful (FbR) (h339R) (ιR)
      (hdR) (cR) (t4nfrR_crProps om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 σ k' δ' (hZ))))
    (ho : o.a = sectionRepOfFunctor (gwStructure t4n_tangentFaithful t4n_locallyFaithful (FbR)
      (h339R) (cR)) rfl _
      (dbarFunctor_mem_fredholm (t4nfrR_crProps om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 σ k' δ'
        (hZ))).1) :
    Index_4_6 o (Module.finrank ℝ E + 2) :=
  torus4_node_rel_index_4_6_zeros om q JN hsm G δ h0 hmono hA hδ hδ0 hG h1 σ k' δ' (hZ) o ho

end Rel

end GWMemoir
