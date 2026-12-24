import GWMemoir.G2A8
import GWMemoir.G1YD6

/-!
# The Cauchy–Riemann section of the node chart: values, equivariance, zeros, the quotient by `Λ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2–1.3 (pp. 6–8),
Proposition 4.7; read through the 2021 book, Definition 16.1.2.

* **`g2aCR_onSa`**: over `(a, v)` with `a ≠ 0`, `T_a v ∈ L(a)`, and `gwIsoCmpS_equiv`, the
  identification of `L(a)` with the `(0,1)`-forms on `S_a`, carries it to `∂̄(⊕_a η_v)`.
* **`g2aCR_smul`**: `s(g ∗ (a, v)) = g ∗ s(a, v)` for `g ∈ ℤ/2`.
* **`g2aCR_zero_iff`**: `s(a, v) = 0` exactly when the stable map `Ψ(a, v)` is `J`-holomorphic.
* `g2aNVal`: the vector `T_a v` as a map of the point `(a, [v])` of the node chart for `E/Λ`;
  **`g2aNVal_mk`**, **`g2aNVal_smul`** (equivariance), and **`g2aNVal_eq_zero_iff`**: it is `0`
  exactly when `π ∘ (⊕_a η_v)` is `J₀`-holomorphic.
* `g2a_witness`: the hypotheses can be met.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist isCutoff_stdCutoff stdCutoff)
open BasicConstruction StrongBundle

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} (S : gwIso_Sym A) (j : Fin A.nn)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi) (G : GlueDataN A)
  (hJc : ∀ x, J.J x = J.J 0)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "a1" => gwIsoKP_a1 A hF
local notation "TT" => g2aFam J S j δ h0 hmono hD hS hF hδ0 hδ G
local notation "FM" => gwIsoFT_fam J S j δ h0 hmono hS hF isCutoff_stdCutoff
local notation "OO" => gwIsoLF_O S j hD hF hδ0 isCutoff_stdCutoff
local notation "CR" => g2aCR J S j δ h0 hmono hD hS hF hδ0 hδ G
local notation "DD" => gwIsoFT_data om J S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff
local notation "PSI" => gwIsoLF_Psi om S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff

/-! ## 1. The value on `S_a` -/

include hJc in
/-- **The section is `∂̄` on `S_a`**: over `x = (a, v)`, `a ≠ 0`, `T_a v` lies in the fibre `L(a)`,
and the identification of `L(a)` with the forms on `S_a` carries it to `∂̄(⊕_a η_v)`. -/
theorem g2aCR_onSa (x : OO) (ha0 : x.down.1.1 ≠ 0) :
    ∃ hL : (ULift.up ((TT) x.down.1.1 0 x.down.1.2) : gwIsoFB_F (FM)) ∈ (DD).rep.L x,
      (gwIsoCmpS_equiv om J S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff x ha0 ⟨_, hL⟩ :
          Form E (gwIsoT_surf ha0 (gwIsoKP_a1_half hF x.down.2.1))) =
        (gwIsoT_surf ha0 (gwIsoKP_a1_half hF x.down.2.1)).dbar J
          (gwIsoG_u stdCutoff x.down.1.1 (gwIsoU_eta hD x.down.1.2)) := by
  have hL : (ULift.up ((TT) x.down.1.1 0 x.down.1.2) : gwIsoFB_F (FM)) ∈ (DD).rep.L x :=
    (gwIsoFB_mem_L (FM)).2 (g2a_mem_L J S j δ h0 hmono hD hS hF hδ0 hδ G x.down.2.1 x.down.2.2)
  refine ⟨hL, ?_⟩
  obtain ⟨ξ, hξ, hr⟩ := g2a_exists_rep J S j δ h0 hmono hD hS hF hδ0 hδ G ha0 x.down.2.1 x.down.2.2
  rw [gwIsoCmpS_equiv_apply om J S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff x ha0 ⟨_, hL⟩ hξ hr]
  exact g2a_toSa_eq_dbar J S j δ h0 hmono hD hS hF hδ0 hδ G hJc ha0 x.down.2.1 _ hξ hr

/-! ## 2. Equivariance -/

include hJc in
/-- **The section is `ℤ/2`-equivariant**: `s(g ∗ (a, v)) = g ∗ s(a, v)`. -/
theorem g2aCR_smul (g : GwIsoUG) (x : OO) :
    letI := gwIsoLF_mulAction S j hD hF hδ0 isCutoff_stdCutoff
    letI := gwIsoFB_mulAction S j hD hF hδ0 isCutoff_stdCutoff (FM) le_rfl
    (CR) (g • x) = g • (CR) x := by
  refine Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl ?_)))
  exact g2aFam_act J S j δ h0 hmono hD hS hF hδ0 hδ G hJc x.down.2.1 x.down.2.2 g.down

/-! ## 3. The zeros -/

include hJc in
/-- **The zeros of the section are the `J`-holomorphic stable maps of the family**: `T_a v = 0`
exactly when `Ψ(a, v)` is `J`-holomorphic. -/
theorem g2aCR_zero_iff (x : OO) :
    ((CR) x).1.2.1.2 = 0 ↔ ((PSI) x.down).IsHolomorphic J := by
  rw [g2aCR_val]
  by_cases ha0 : x.down.1.1 = 0
  · rw [gwIsoLF_Psi_zero om S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff ha0, ha0]
    exact (g2aFam_zero_eq_zero_iff J S j δ h0 hmono hD hS hF hδ0 hδ G hJc x.down.1.2).1
  · rw [gwIsoLF_Psi_ne om S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff ha0]
    exact g2aFam_eq_zero_iff J S j δ h0 hmono hD hS hF hδ0 hδ G hJc ha0 x.down.2.1 x.down.2.2

/-! ## 4. The quotient by `Λ` -/

section Quot

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))

local notation "NP" => g1ydNP L S j hD hF hδ0 isCutoff_stdCutoff
local notation "NO" => G1ydNO L S j hD hF hδ0 isCutoff_stdCutoff

/-- **The vector `T_a v` at the point `(a, [v])`** of the node chart for the target `E/Λ`. -/
def g2aNVal (z : NO) : (fibreSc J A δ h0 hmono (gwIsoFD_formsDense J hF hS δ h0 hmono)) 0 :=
  let x := (g1ydNP_surjective L S j hD hF hδ0 isCutoff_stdCutoff z).choose
  (TT) x.down.1.1 0 x.down.1.2

local notation "NV" => g2aNVal J S j δ h0 hmono hD hS hF hδ0 hδ G L

include hJc in
/-- **`(a, [v]) ↦ T_a v`**: the value does not depend on the representative. -/
theorem g2aNVal_mk (x : OO) : (NV) ((NP) x) = ((CR) x).1.2.1.2 := by
  rw [g2aCR_val]
  obtain ⟨h1, l, -, h2⟩ := (g1ydNP_eq_iff L S j hD hF hδ0 isCutoff_stdCutoff _ _).1
    (g1ydNP_surjective L S j hD hF hδ0 isCutoff_stdCutoff ((NP) x)).choose_spec
  rw [h2, ← h1, g2aFam_add_cst J S j δ h0 hmono hD hS hF hδ0 hδ G hJc (h1 ▸ x.down.2.1)]
  rfl

include hJc in
/-- **Equivariance**: `T_a (g v) = g T_a v` on the points `(a, [v])`. -/
theorem g2aNVal_smul (g : GwIsoUG) (z : NO) :
    letI := g1ydNAct L S j hD hF hδ0 isCutoff_stdCutoff
    (NV) (g • z) = (FM).act g.down 0 ((NV) z) := by
  let _ := gwIsoLF_mulAction S j hD hF hδ0 isCutoff_stdCutoff
  let _ := g1ydNAct L S j hD hF hδ0 isCutoff_stdCutoff
  obtain ⟨x, rfl⟩ := g1ydNP_surjective L S j hD hF hδ0 isCutoff_stdCutoff z
  rw [g1ydNAct_mk, g2aNVal_mk J S j δ h0 hmono hD hS hF hδ0 hδ G hJc,
    g2aNVal_mk J S j δ h0 hmono hD hS hF hδ0 hδ G hJc]
  exact g2aFam_act J S j δ h0 hmono hD hS hF hδ0 hδ G hJc x.down.2.1 x.down.2.2 g.down

/-- `∂̄_{J₀}(π ∘ f) = ∂̄_J f` for the constant structure `J = J₀`. -/
theorem g2a_dbar_push {m : ℕ} (X : NodalSurface m) (hJ : ∀ x, J.J x = J₀) {f : X.S → E}
    (hf : Continuous f) (y : X.S) :
    X.dbar (torusJ L J₀ hsq) (torusPi L ∘ f) y = X.dbar J f y := by
  have e : X.Tu (torusPi L ∘ f) y = X.Tu f y := g1yd_mfderiv_comp L X hf y
  rw [NodalSurface.dbar, NodalSurface.dbar, e, hJ]
  rfl

/-- **The zeros over `E/Λ`**: `T_a v = 0` exactly when `π ∘ (⊕_a η_v)` (`g1ydNObj`) is
`J₀`-holomorphic. -/
theorem g2aNVal_eq_zero_iff (hJ : ∀ x, J.J x = J₀) (z : NO) :
    (NV) z = 0 ↔ (g1ydNObj L hsq hskew S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff z).IsHolomorphic
      (torusJ L J₀ hsq) := by
  have hJc : ∀ x, J.J x = J.J 0 := fun x => (hJ x).trans (hJ 0).symm
  obtain ⟨x, rfl⟩ := g1ydNP_surjective L S j hD hF hδ0 isCutoff_stdCutoff z
  rw [g2aNVal_mk J S j δ h0 hmono hD hS hF hδ0 hδ G hJc, g1ydNObj_mk]
  refine (g2aCR_zero_iff (flatOmega L hsq hskew) J S j δ h0 hmono hD hS hF hδ0 hδ G hJc x).trans ?_
  have e := g2a_dbar_push J L hsq _ hJ
    ((gwIsoLF_Psi (flatOmega L hsq hskew) S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff
      x.down).continuous)
  exact ⟨fun h y => (e y).trans (h y), fun h y => (e y).symm.trans (h y)⟩

end Quot

/-! ## 5. The hypotheses can be met -/

/-- The constant structure `J₀` on `E`. -/
def g2aCst (J₀ : E →L[ℝ] E) (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) :
    AlmostComplexStructure E E where
  J _ := J₀
  sq _ := hsq
  smooth x₀ := by
    rw [inTangentCoordinates_model_space]
    exact contMDiffAt_const

/-- **The hypotheses can be met together**: for every `E` and every `J₀` with `J₀² = -1` there are
the constant structure `J = J₀`, an atlas along `u ≡ 0` with its symmetry, stereographic neck charts
and far discs, weights `0 < δ₀ < δ₁ < … < 2π`, the density of the sections, and gluing data. -/
theorem g2a_witness (J₀ : E →L[ℝ] E) (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) :
    ∃ (J : AlmostComplexStructure E E) (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E)))
      (_ : gwIso_Sym A) (_ : Fin A.nn) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
      (_ : SectionsDense A δ h0 hmono) (_ : gwIso2_IsStd A) (_ : gwIsoKI_Far A) (_ : GlueDataN A),
      0 < δ 0 ∧ (∀ m, δ m < 2 * Real.pi) ∧ ∀ x, J.J x = J₀ := by
  obtain ⟨A, -, ⟨S⟩, hS, hF⟩ := gwIsoKW_exists_atlas (E := E) (fun _ => (0 : E))
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  obtain ⟨G⟩ := g1xb_nonempty_glue ((g1xbStd_iff A).2 hS) ((g1xbFar_iff A).2 hF)
  exact ⟨g2aCst J₀ hsq, A, S, j, nodeWeights, nodeWeights_spec.1.le, nodeWeights_spec.2.1,
    gwIsoKD_sectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hF hS, hS, hF, G,
    nodeWeights_spec.1, nodeWeights_spec.2.2, fun _ => rfl⟩

end GWMemoir
