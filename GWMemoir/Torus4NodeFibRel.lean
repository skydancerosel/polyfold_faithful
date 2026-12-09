import GWMemoir.Torus4NodeFibCR
import GWMemoir.Torus4NodeBRel

/-!
# `CRProps` and Theorem 1.11 on the nodal charts `13 | 24` and `14 | 23`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 (p. 8),
Theorem 4.6 (p. 101) and Propositions 4.7, 4.23, 4.25 (pp. 102–121), on the strong bundle
`W → Z` of `GWMemoir.Torus4NodeBRel` over the relabelled families `t4nUnif σ`
(`σ = (2 3)` gives `13 | 24`, `σ = (2 4)` gives `14 | 23`, `σ = 1` gives `12 | 34` again).
The base `O_q`, its M-polyfold structure and the bundle `ι*K → O_q` are those of
`GWMemoir.Torus4NodeB`; only the objects are relabelled, so the chart data of
`GWMemoir.Torus4NodeFibChart` apply unchanged.  As in `GWMemoir.Torus4NodeFibCR`, the results take
a fibre representation `ι_V`, `DbarInDom` and

  `hfib : ∀ p, (ι_V.dbar (Ψ_σ(p))).down = fGlue(p)`

as arguments.

* `t4nbRCover`: the covering family `{Ψ̄_σ}`.
* `t4nfR_dbarPiece_eq`, **`t4nfR_crProps`**, **`memoir_theorem_1_11_torus4_node_rel`**,
  **`torus4_node_rel_index_4_6`**: as for `12 | 34`, for every relabelling `σ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle
open Neck (isCutoff_stdCutoff)

/-! ### The covering family and the pieces of `F = ∂̄_J` -/

section Piece

open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction Polyfold.StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (om : SymplecticForm E Q) (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  (h1 : ∀ j, A.s0 j = 1) (σ : Equiv.Perm (Fin 4))
  {Jt : AlmostComplexStructure E Q} {k' : ℕ} {δ' : ℝ}

/-- `Ψ̄_σ`, the member of `F̄(Ψ_σ(0, 0))`. -/
abbrev t4nbRΨb : (t4nbRFb om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ).Unif :=
  gwIsoBun_Ψb (t4nbRΨ_surj om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ)
    (t4nbRD om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ) _
    (t4nbRΨ_mem om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ)
    (t4nObjC h1 (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff))

/-- **The covering family `{Ψ̄_σ}`** (its base covers `|C|`, `Ψ_σ` being onto on objects). -/
def t4nbRCover : (ofProposition_3_39 (t4nbRFb om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ)
    (t4nbRFb_proposition_3_39 om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ)).BundleCoveringFamily where
  ι := PUnit
  Ψ _ := t4nbRΨb om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ
  cover := eq_univ_of_forall fun z => mem_iUnion.2 ⟨PUnit.unit, by
    induction z using Quotient.inductionOn with | h α => ?_
    obtain ⟨y, hy⟩ := t4nbRΨ_surj om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ α
    exact (t4nbRΨ om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ).mem_footprint_iff.2
      ⟨y, by rw [hy]; rfl⟩⟩

local notation "FbN" => t4nbRFb om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ
local notation "h339N" => t4nbRFb_proposition_3_39 om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ
local notation "cN" => t4nbRCover om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ

variable (ιV : FibreRepresentation om 4 3 (δ 0)
    (subLabel (t4nOb om q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff σ) (t4nOb_finite h1))
    (t4nbRV om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ).toBanachFunctor Jt k' δ')
  (hd : DbarInDom ιV)

/-- **The pieces of the model functor `F = ∂̄_J` on the nodal chart** (memoir p. 101): if the
fibre representation reads `∂̄_J` on `S_a` as `fGlue(a, η)` (`hfib`), the piece on `O_q` is the
pulled-back section `p ↦ (p, fGlue p)` of `ι*K`. -/
theorem t4nfR_dbarPiece_eq
    (hfib : ∀ p, (ιV.dbar hd (t4nObjC h1 p)).1.down = fGlue J hsm G δ h0 hmono hA hδ hδ0 hG p.1)
    (i) : dbarPiece (FbN) (h339N) ιV hd (cN) i = t4nfSec q J hsm G δ h0 hmono hA hδ hδ0 hG := by
  refine funext fun z => ?_
  have hP := modelP_modelSection (ofProposition_3_39 (FbN) (h339N)) (cN).Ψ (ιV.dbar hd) ⟨i, z⟩
  have hfst := congrArg Sigma.fst hP
  have hmk := mk_sigmaLift (Y := fun j => ((cN).Ψ j).1.K) i
    (modelSection (ofProposition_3_39 (FbN) (h339N)) (cN).Ψ (ιV.dbar hd) ⟨i, z⟩) hfst
  set D := t4nbRD om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ
  set sd := ιV.dbar hd
  set k := dbarPiece (FbN) (h339N) ιV hd (cN) i z with hk
  have hp : D.p k = z := by
    have h := hP
    rw [← hmk] at h
    exact eq_of_heq (Sigma.mk.inj h).2
  have hobj := bundleModelObj_modelSection (ofProposition_3_39 (FbN) (h339N)) (cN).Ψ sd ⟨i, z⟩
  rw [← hmk] at hobj
  have hι := congrArg (gwIsoBun_ev (t4nbRΨ_surj om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ) D.rep)
    hobj
  refine D.ext (hp.trans rfl) (hι.trans (ULift.ext _ _ ?_))
  have hα : ((gwPolyfoldConstruction (t4nU_hasClassUniformizers om q J hsm G δ h0 hmono hA hδ hδ0 hG
      isCutoff_stdCutoff h1 σ) t4n_theorem_3_13 (t4n_csClosed _) t4n_pointFinite
      (t4n_theorem_3_22 _) (t4n_theorem_1_6_sc _)).modelFunctor
      ((ofProposition_3_39 (FbN) (h339N)).modelBase (cN).Ψ)).obj ⟨i, z⟩ = t4nObjC h1 z.down := rfl
  rw [hα]
  refine (hfib z.down).trans ?_
  change _ = ((saSec J hsm G δ h0 hmono hA hδ hδ0 hG
    (t4nbι q J hsm G δ h0 hmono hA hδ hδ0 hG z) : linFamDom (secScN J hsm G δ h0 hmono hA hδ hδ0
      hG) 0 × fibScN J hsm G δ h0 hmono hA hδ hδ0 hG 0)).2
  rw [saSec_val]
  rfl

/-- **`CRProps` on the relabelled nodal chart `Ψ_σ`** (memoir Propositions 4.7, 4.23, 4.25,
pp. 102–121), under `hfib`: the model functor `F = ∂̄_J` is sc-smooth and regularizing, and at
every smooth point of `O_q` it has the chart data of `ChartProps`. -/
theorem t4nfR_crProps
    (hfib : ∀ p, (ιV.dbar hd (t4nObjC h1 p)).1.down = fGlue J hsm G δ h0 hmono hA hδ hδ0 hG p.1) :
    CRProps (FbN) (h339N) ιV hd (cN) :=
  crProps_of_pieces
    (fun i => by
      rw [t4nfR_dbarPiece_eq om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ ιV hd hfib]
      exact t4nf_prop_4_7_section q J hsm G δ h0 hmono hA hδ hδ0 hG)
    (fun i x hx => by
      rw [t4nfR_dbarPiece_eq om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ ιV hd hfib]
      exact t4nf_chartProps q J hsm G δ h0 hmono hA hδ hδ0 hG x hx)

/-- **Memoir Theorem 1.11 on the relabelled nodal chart `Ψ_σ`** (p. 8, Fredholm part; 2021
Definitions 3.1.16, 3.6.4), under `hfib`: the Cauchy–Riemann section `∂̄_J` is an sc-Fredholm section with
tame germs on the model `W_Ψ̄ → X_Ψ` over `O_q`. -/
theorem memoir_theorem_1_11_torus4_node_rel
    (hfib : ∀ p, (ιV.dbar hd (t4nObjC h1 p)).1.down = fGlue J hsm G δ h0 hmono hA hδ hδ0 hG p.1) :
    ((ofProposition_3_39 (FbN) (h339N)).modelSEP (cN).Ψ).B.IsScFredholmSectionTame
      (dbarFunctor (FbN) (h339N) ιV hd (cN)) :=
  (memoir_theorem_1_11 t4n_tangentFaithful t4n_locallyFaithful (FbN) (h339N) ιV hd (cN)
    (t4nfR_crProps om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ ιV hd hfib)).1

/-- **Memoir Theorem 4.6 on the relabelled nodal chart `Ψ_σ`** (p. 101; Riemann–Roch with `g = 0`,
`A = 0`, `k = 4`: `2n(1 − g) + 2c₁(A) + 6g − 6 + 2k = 2n + 2`), under `hfib`: for the orientation
on the model functor, the index is `dim E + 2` at every smooth point.  The two extra dimensions
are the gluing parameter `a ∈ ℂ`. -/
theorem torus4_node_rel_index_4_6
    (hfib : ∀ p, (ιV.dbar hd (t4nObjC h1 p)).1.down = fGlue J hsm G δ h0 hmono hA hδ hδ0 hG p.1)
    (o : OrientationRep (dbarSection t4n_tangentFaithful t4n_locallyFaithful (FbN) (h339N) ιV hd
      (cN) (t4nfR_crProps om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ ιV hd hfib)))
    (ho : o.a = sectionRepOfFunctor (gwStructure t4n_tangentFaithful t4n_locallyFaithful (FbN)
      (h339N) (cN)) rfl _
      (dbarFunctor_mem_fredholm (t4nfR_crProps om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ ιV hd
        hfib)).1) :
    Index_4_6 o (Module.finrank ℝ E + 2) :=
  index_4_6_of_fillerIndex (index_4_6_of_pieces
    (h := t4nfR_crProps om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ ιV hd hfib)
    (fun i x hx => by
      rw [t4nfR_dbarPiece_eq om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 σ ιV hd hfib]
      exact t4nf_fillerIndex q J hsm G δ h0 hmono hA hδ hδ0 hG x hx) o.a ho)

end Piece

end GWMemoir
