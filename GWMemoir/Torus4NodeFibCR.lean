import GWMemoir.Torus4NodeFibChart
import GWMemoir.TorusCR

/-!
# `CRProps` and Theorem 1.11 on the nodal chart `12 | 34` of the four-point family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 (p. 8),
Theorem 4.6 (p. 101) and Propositions 4.7, 4.23, 4.25 (pp. 102–121), on the strong bundle
`W → Z` over the nodal chart `O_q` of `GWMemoir.Torus4NodeB` (the pull-back `ι*K` of the strong
bundle `K → O` of `GWMemoir.SaFredBundle` along `ι : O_q → O`), read through the 2021 book,
Definitions 3.1.16, 3.6.4 and 6.2.1.

The model functor `F = ∂̄_J` is read through a fibre representation `ι_V` with `DbarInDom`; on
`O_q` its piece is the pull-back of the section `(a, η) ↦ ((a, η), fGlue(a, η))` of `K → O`
(memoir §2.4, pp. 46–51, and §4.1: `∂̄_J` read through the hat gluing ⊕̂_a, ⊖̂_a) as soon as

  `hfib : ∀ p, (ι_V.dbar (Ψ(p))).down = fGlue(p)`,

i.e. as soon as `ι_V` represents the forms on the glued domain `S_a` in `fibScN` through
⊕̂_a / ⊖̂_a.  The results below take `ι_V`, `DbarInDom` and `hfib` as arguments.

* `t4nf_prop_4_7_section`: the pulled-back section is sc-smooth and regularizing.
* `t4nf_dbarPiece_eq`: under `hfib`, the piece of `F = ∂̄_J` is `t4nfSec`.
* **`t4nf_crProps`**: `CRProps` (Propositions 4.7, 4.23, 4.25 at every smooth point).
* **`memoir_theorem_1_11_torus4_node`**: Theorem 1.11 on the model `W_Ψ̄ → X_Ψ` over `O_q`.
* **`torus4_node_index_4_6`**: Theorem 4.6, index `dim E + 2 = 2n + 2` at every smooth point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle
open Neck (isCutoff_stdCutoff)

/-! ### 1. The pulled-back section is sc-smooth and regularizing -/

section Reg

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "OQ" => saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "EE" => linFamDom (secScN J hsm G δ h0 hmono hA hδ hδ0 hG)
local notation "QP" => saQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "ψQ" => saURetractChart (saQ_isScRetract q J hsm G δ h0 hmono hA hδ hδ0 hG
  isCutoff_stdCutoff) (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff)
local notation "ιQ" => t4nbι q J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "BQ" => StrongBundle.pullback (saBundle J hsm G δ h0 hmono hA hδ hδ0 hG)
  (t4nbι_isScSmoothMap q J hsm G δ h0 hmono hA hδ hδ0 hG)

/-- **Memoir Proposition 4.7, first part, on the nodal chart** (p. 102): the pulled-back section
`p ↦ (p, fGlue p)` of `ι*K → O_q` is sc-smooth (Proposition 2.6.8 of the book) and regularizing
(by the regularity of `fGlue`, `saSec_regularizing`). -/
theorem t4nf_prop_4_7_section :
    Prop_4_7_section (BQ) (t4nfSec q J hsm G δ h0 hmono hA hδ hδ0 hG) := by
  classical
  refine ⟨(saSec_isScSmoothSection J hsm G δ h0 hmono hA hδ hδ0 hG).pullback
    (t4nbι_isScSmoothMap q J hsm G δ h0 hmono hA hδ hδ0 hG), fun m x hx hfx => ?_⟩
  have hψ := isChart_ψQ q J hsm G δ h0 hmono hA hδ hδ0 hG
  rw [(QP).mem_levelSet_iff hψ (mem_univ x)] at hx ⊢
  obtain ⟨⟨c, ψ, hψc, hmaps, RZ, hRZ, hsmooth⟩, hdc, hxd⟩ :=
    exists_pullbackChartData (t4nbι_isScSmoothMap q J hsm G δ h0 hmono hA hδ hδ0 hG)
      (saChart J hsm G δ h0 hmono hA hδ hδ0 hG) (z := x) (mem_univ _)
  change c = saChart J hsm G δ h0 hmono hA hδ hδ0 hG at hdc
  subst hdc
  set d : PullbackChartData _ _ (QP) ιQ := ⟨_, ψ, hψc, hmaps, RZ, hRZ, hsmooth⟩
  have h2 := (hfx (d.toChart (t4nfSec q J hsm G δ h0 hmono hA hδ hδ0 hG x))
    ⟨d, _, mem_singleton _, rfl⟩ hxd).2
  have hreg := saSec_regularizing J hsm G δ h0 hmono hA hδ hδ0 hG m (ιQ x)
    (by
      rw [(saBase J hsm G δ h0 hmono hA hδ hδ0 hG).mem_levelSet_iff (isChart_retractChart _ _)
        (mem_univ _)]
      exact hx)
    (fun c' hc' _ => by
      rw [mem_singleton_iff.1 hc']
      exact ⟨hx, h2⟩)
  rw [(saBase J hsm G δ h0 hmono hA hδ hδ0 hG).mem_levelSet_iff (isChart_retractChart _ _)
    (mem_univ _)] at hreg
  exact hreg

end Reg

/-! ### 2. The pieces of `F = ∂̄_J`, `CRProps`, Theorems 1.11 and 4.6 -/

section Piece

open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction Polyfold.StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (om : SymplecticForm E Q) (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  (h1 : ∀ j, A.s0 j = 1)
  {Jt : AlmostComplexStructure E Q} {k' : ℕ} {δ' : ℝ}

local notation "FbN" => t4nbFb om q J hsm G δ h0 hmono hA hδ hδ0 hG h1
local notation "h339N" => t4nbFb_proposition_3_39 om q J hsm G δ h0 hmono hA hδ hδ0 hG h1
local notation "cN" => t4nbCover om q J hsm G δ h0 hmono hA hδ hδ0 hG h1

variable (ιV : FibreRepresentation om 4 3 (δ 0)
    (subLabel (saQOb om q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff) (saQOb_finite h1))
    (t4nbV om q J hsm G δ h0 hmono hA hδ hδ0 hG h1).toBanachFunctor Jt k' δ')
  (hd : DbarInDom ιV)

/-- **The pieces of the model functor `F = ∂̄_J` on the nodal chart** (memoir p. 101): if the
fibre representation reads `∂̄_J` on `S_a` as `fGlue(a, η)` (`hfib`), the piece on `O_q` is the
pulled-back section `p ↦ (p, fGlue p)` of `ι*K`. -/
theorem t4nf_dbarPiece_eq
    (hfib : ∀ p, (ιV.dbar hd (saQObjC h1 p)).1.down = fGlue J hsm G δ h0 hmono hA hδ hδ0 hG p.1)
    (i) : dbarPiece (FbN) (h339N) ιV hd (cN) i = t4nfSec q J hsm G δ h0 hmono hA hδ hδ0 hG := by
  refine funext fun z => ?_
  have hP := modelP_modelSection (ofProposition_3_39 (FbN) (h339N)) (cN).Ψ (ιV.dbar hd) ⟨i, z⟩
  have hfst := congrArg Sigma.fst hP
  have hmk := mk_sigmaLift (Y := fun j => ((cN).Ψ j).1.K) i
    (modelSection (ofProposition_3_39 (FbN) (h339N)) (cN).Ψ (ιV.dbar hd) ⟨i, z⟩) hfst
  set D := t4nbD om q J hsm G δ h0 hmono hA hδ hδ0 hG h1
  set σ := ιV.dbar hd
  set k := dbarPiece (FbN) (h339N) ιV hd (cN) i z with hk
  have hp : D.p k = z := by
    have h := hP
    rw [← hmk] at h
    exact eq_of_heq (Sigma.mk.inj h).2
  have hobj := bundleModelObj_modelSection (ofProposition_3_39 (FbN) (h339N)) (cN).Ψ σ ⟨i, z⟩
  rw [← hmk] at hobj
  have hι := congrArg (gwIsoBun_ev (t4nbΨ_surj om q J hsm G δ h0 hmono hA hδ hδ0 hG h1) D.rep) hobj
  refine D.ext (hp.trans rfl) (hι.trans (ULift.ext _ _ ?_))
  have hα : ((saQPC om q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff h1).modelFunctor
      ((ofProposition_3_39 (FbN) (h339N)).modelBase (cN).Ψ)).obj ⟨i, z⟩ = saQObjC h1 z.down := rfl
  rw [hα]
  refine (hfib z.down).trans ?_
  change _ = ((saSec J hsm G δ h0 hmono hA hδ hδ0 hG
    (t4nbι q J hsm G δ h0 hmono hA hδ hδ0 hG z) : linFamDom (secScN J hsm G δ h0 hmono hA hδ hδ0
      hG) 0 × fibScN J hsm G δ h0 hmono hA hδ hδ0 hG 0)).2
  rw [saSec_val]
  rfl

/-- **`CRProps` on the nodal chart `12 | 34`** (memoir Propositions 4.7, 4.23, 4.25,
pp. 102–121), under `hfib`: the model functor `F = ∂̄_J` is sc-smooth and regularizing, and at
every smooth point of `O_q` it has the chart data of `ChartProps`. -/
theorem t4nf_crProps
    (hfib : ∀ p, (ιV.dbar hd (saQObjC h1 p)).1.down = fGlue J hsm G δ h0 hmono hA hδ hδ0 hG p.1) :
    CRProps (FbN) (h339N) ιV hd (cN) :=
  crProps_of_pieces
    (fun i => by
      rw [t4nf_dbarPiece_eq om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 ιV hd hfib]
      exact t4nf_prop_4_7_section q J hsm G δ h0 hmono hA hδ hδ0 hG)
    (fun i x hx => by
      rw [t4nf_dbarPiece_eq om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 ιV hd hfib]
      exact t4nf_chartProps q J hsm G δ h0 hmono hA hδ hδ0 hG x hx)

/-- **Memoir Theorem 1.11 on the nodal chart `12 | 34`** (p. 8, Fredholm part; 2021 Definitions
3.1.16, 3.6.4), under `hfib`: the Cauchy–Riemann section `∂̄_J` is an sc-Fredholm section with
tame germs on the model `W_Ψ̄ → X_Ψ` over `O_q`. -/
theorem memoir_theorem_1_11_torus4_node
    (hfib : ∀ p, (ιV.dbar hd (saQObjC h1 p)).1.down = fGlue J hsm G δ h0 hmono hA hδ hδ0 hG p.1) :
    ((ofProposition_3_39 (FbN) (h339N)).modelSEP (cN).Ψ).B.IsScFredholmSectionTame
      (dbarFunctor (FbN) (h339N) ιV hd (cN)) :=
  (memoir_theorem_1_11 saQ_tangentFaithful saQ_locallyFaithful (FbN) (h339N) ιV hd (cN)
    (t4nf_crProps om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 ιV hd hfib)).1

/-- **Memoir Theorem 4.6 on the nodal chart `12 | 34`** (p. 101; Riemann–Roch with `g = 0`,
`A = 0`, `k = 4`: `2n(1 − g) + 2c₁(A) + 6g − 6 + 2k = 2n + 2`), under `hfib`: for the orientation
on the model functor, the index is `dim E + 2` at every smooth point.  The two extra dimensions
are the gluing parameter `a ∈ ℂ`. -/
theorem torus4_node_index_4_6
    (hfib : ∀ p, (ιV.dbar hd (saQObjC h1 p)).1.down = fGlue J hsm G δ h0 hmono hA hδ hδ0 hG p.1)
    (o : OrientationRep (dbarSection saQ_tangentFaithful saQ_locallyFaithful (FbN) (h339N) ιV hd
      (cN) (t4nf_crProps om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 ιV hd hfib)))
    (ho : o.a = sectionRepOfFunctor (gwStructure saQ_tangentFaithful saQ_locallyFaithful (FbN)
      (h339N) (cN)) rfl _
      (dbarFunctor_mem_fredholm (t4nf_crProps om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 ιV hd
        hfib)).1) :
    Index_4_6 o (Module.finrank ℝ E + 2) :=
  index_4_6_of_fillerIndex (index_4_6_of_pieces
    (h := t4nf_crProps om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 ιV hd hfib)
    (fun i x hx => by
      rw [t4nf_dbarPiece_eq om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 ιV hd hfib]
      exact t4nf_fillerIndex q J hsm G δ h0 hmono hA hδ hδ0 hG x hx) o.a ho)

end Piece

end GWMemoir
