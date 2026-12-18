import GWMemoir.P1GlobT3
import GWMemoir.P1TSmFin1
import GWMemoir.P1CSmTo17

/-!
# The charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` on one family, kept apart by the evaluation

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.9 and 3.11,
Proposition 3.12, Theorem 3.13 (p. 70), Theorem 1.6 (p. 7) and Theorem 1.12 (p. 9: the
evaluation maps), for genus `0`, three marked points and `Q = ℙ¹ = S²`.

The family is the one of `GWMemoir.P1GlobData`: the smooth chart `Ψ_sm`, ghost-bubble charts
`N_{s,j}`, charts `T_j` at `D₁₂₃` and corner charts `C_{s,j}`, all with the cut-off `stdCutoff`
and the weights of one chart `CT` at `D₁₂₃`.  The separation conditions are different.  In
`P1GData` the cross-ratio conditions `P1crsFarV`, `P1crsFar` hold between the chart centres;
these cannot hold for a family whose charts cover `(S²)³` (`p1crs_not_farV_node`,
`P1GData.cN_one_ne_NN`, `P1GData.κC_zero_ne_CC` of `GWMemoir.P1GlobT3W`).  Here the charts are
kept apart by the values at the marked points (`GWMemoir.P1EvSep`):

* every ghost-bubble chart has evaluation radius `εN` at its centre (`P1esNRad`): all its objects
  take values within `εN` of `(c₀, c₂, c₂)` (in the order of its stratum);
* every chart at `D₁₂₃` has evaluation radius `εT` (`P1esTRad`): all three values within `εT` of
  `c₂`;
* every ghost-bubble chart has `2εN + 2εN ≤ d(c₀, c₂)` and `2εN + 2εT ≤ d(c₀, c₂)`.

These keep `N_{s,j}` apart from `N_{s',j'}`, `s ≠ s'` (`p1es_N_N_empty`), and from every `T_{j'}`
(`p1es_N_T_empty`).  No condition is put between the corner charts and the other nodal charts:
a family whose charts cover the configurations near `D_s` has corner charts meeting the charts
`N_s` (`GWMemoir.P1Glob2Cover`), and the evaluation does not separate corner charts of different
labellings (`p1es_C_C_centre_ev`).  The cross-ratio condition `P1crsGhostFar` on the parameter
regions of the charts at `D₁₂₃` is not needed for these separations and is not assumed.

The family also holds `P1TripEc CT` (the sections of `E_{u₀}` vanishing at `inl e₀` lie in
`E_c`), under which the chart maps `T_j → Ψ_sm` hold (`p1tst_localTrans'`).

## Main definitions and results

* `P1GData2 nN nT nC`: the parameters of the charts and the evaluation conditions;
* `p1g2Ob`, `p1g2Unif`: the images and the charts; **`p1g2_haut`**, `p1g2_hsurj`, `p1g2_hG`,
  **`p1g2_hSC`**;
* `p1g2Cat`, `p1g2Psi`, `p1g2UC`, `p1g2CS`, `p1g2_hasClassUniformizers`,
  `p1g2_theorem_1_6_sc`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The data -/

/-- **The parameters of the family of charts, with the evaluation conditions.**

The chart parameters are those of `P1GData` (the smooth chart, the chart `CT` at `D₁₂₃` whose
weights all nodal charts carry, an atlas `A` of `twoSpheres` with centres `cN s j` and radii
`rN s j` of the ghost-bubble charts, the parameter regions `ΛT j`, centres `cT j` and radii of the
charts at `D₁₂₃`, the chain chart `CC₀` with centres `κC s j` and radii `rC s j` of the corner
charts), and `P1TripEc CT`.  The conditions between charts:

* `hEN`: `P1esNRad (cN s j) (rN s j) εN` for every ghost-bubble chart;
* `hET`: `P1esTRad (cT j) (rT j) εT` for every chart at `D₁₂₃`;
* `hdNN`, `hdNT`: `2εN + 2εN ≤ d(c₀, c₂)` and `2εN + 2εT ≤ d(c₀, c₂)` at every centre
  `c = cN s j`. -/
structure P1GData2 (nN nT nC : ℕ) where
  As : SectionAtlas (E := E2) sphere3 ncMU
  hAs : DiscsInCharts As
  hcov : P1OpenCores As
  GS : GlueData As
  δs : ℕ → ℝ
  h0s : 0 ≤ δs 0
  hmonos : StrictMono δs
  hδs : 0 < δs 0
  CT : NTChart sphTree2 ntCentre2
  hle : P1NBLe CT
  hE : P1TripObjE0 CT
  hEc : P1TripEc CT
  hT1 : ∀ j, (ntA2 CT).s0 j = 1
  A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))
  hA : IsStdNeck A
  hDN : P1NDense hA CT.δ CT.h0 CT.hmono
  hG : GlueCharts A
  hσ : P1NSigDisc A
  h1 : ∀ j, A.s0 j = 1
  cN : Fin 3 → Fin nN → p1Conf3
  rN : Fin 3 → Fin nN → ℝ
  hRN : ∀ s j, P1NFRad hA CT.δ CT.h0 CT.hmono hDN (cN s j) (rN s j)
  hSN : ∀ s j, P1NPSig hA CT.δ CT.h0 CT.hmono hDN (rN s j)
  lT : Fin nT → ℂ
  ΛT : Fin nT → Set ℂ
  hΛT : ∀ j, ΛT j ⊆ {κ | P1TripLam (lT j) κ}
  κT : Fin nT → ℂ
  cT : Fin nT → p1Conf3
  rT : Fin nT → ℝ
  ρT : Fin nT → ℝ
  hRT : ∀ j, P1NFRad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) (cT j) (rT j)
  hST : ∀ j, P1NSGSig (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) p1nsgD (rT j)
  hΛo : ∀ j, IsOpen (ΛT j)
  hκT : ∀ j, κT j ∈ ΛT j
  hρT : ∀ j, 0 < ρT j
  CC₀ : NTChart chain3 ntCentre3
  hC1 : ∀ j, (p1gCC CC₀ CT).A.s0 j = 1
  hL : (p1gCC CC₀ CT).L = p1NLoc
  κC : Fin 3 → Fin nC → p1Conf3
  rC : Fin 3 → Fin nC → ℝ
  hRC : ∀ s j, P1coRad (p1gCC CC₀ CT) (κC s j) (rC s j)
  hDC : ∀ s j, P1csgRad (p1gCC CC₀ CT) (rC s j)
  εN : ℝ
  εT : ℝ
  hEN : ∀ s j, P1esNRad hA CT.δ CT.h0 CT.hmono hDN (cN s j) (rN s j) εN
  hET : ∀ j, P1esTRad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) (cT j) (rT j) εT
  hdNN : ∀ s j, 2 * εN + 2 * εN ≤ dist (p1Pt (cN s j) 0) (p1Pt (cN s j) 2)
  hdNT : ∀ s j, 2 * εN + 2 * εT ≤ dist (p1Pt (cN s j) 0) (p1Pt (cN s j) 2)

namespace P1GData2

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- The corner chart `p1gCC CC₀ CT`. -/
abbrev CC : NTChart chain3 ntCentre3 := p1gCC D.CC₀ D.CT

/-- **The radius of the smooth chart**: `min (p1nstRad, s2RegRad)`. -/
abbrev rSm : ℝ := min (p1nstRad D.hAs D.δs D.h0s D.hmonos) (s2RegRad D.As)

lemma rSm_pos : 0 < D.rSm :=
  lt_min (p1nst_aOf_hyp_witness D.hAs D.δs D.h0s D.hmonos).1 (s2RegRad_pos D.As)

lemma rSm_le : D.rSm ≤ p1SmRad D.hAs D.δs D.h0s D.hmonos :=
  (min_le_left _ _).trans (min_le_left _ _)

lemma rSm_le_nsi : D.rSm ≤ p1nsiRad D.hAs D.δs D.h0s D.hmonos :=
  (min_le_left _ _).trans (min_le_right _ _)

lemma rSm_le_reg : D.rSm ≤ s2RegRad D.As := min_le_right _ _

/-- The weight `d = δ₀` of the stable maps of the family. -/
abbrev d : ℝ := D.CT.δ 0

end P1GData2

/-! ## 2. The charts -/

section Family

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **The images of the charts.** -/
def p1g2Ob : P1GIdx nN nT nC → Set (StableMap omS2 3 3 D.d)
  | .sm => p1SmOb D.hAs D.δs D.h0s D.hmonos D.rSm_le D.d
  | .N s j => p1npOb D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0 isCutoff_stdCutoff
      s (D.hRN s j)
  | .T j => p1t1Ob D.CT D.hle isCutoff_stdCutoff (D.hΛT j) (D.κT j) (D.ρT j) (D.hRT j)
  | .C s j => p1cuOb D.CC isCutoff_stdCutoff (D.hRC s j) (p1cdTau s)

theorem p1g2Ob_fin : ∀ i, ∀ α ∈ p1g2Ob D i, ∀ β ∈ p1g2Ob D i, Finite (StableMap.Iso α β)
  | .sm => p1SmOb_finite D.hAs D.δs D.h0s D.hmonos D.rSm_le D.d
  | .N s j => p1npOb_finite D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
      isCutoff_stdCutoff s (D.hRN s j) (D.hSN s j) D.h1
  | .T j => p1t1Ob_finite D.CT D.hle isCutoff_stdCutoff (D.hΛT j) (D.κT j) (D.ρT j) (D.hRT j)
      (D.hST j) D.hE D.hT1
  | .C s j => p1cuOb_finite D.CC isCutoff_stdCutoff (D.hRC s j) (D.hDC s j) (p1cdTau s)

/-- **The charts**: `Ψ_sm`, `N_{s,j}`, `T_j`, `C_{s,j}`. -/
def p1g2Unif : ∀ i, (gwSub (p1g2Ob D i) (p1g2Ob_fin D i)).Uniformizer
  | .sm => p1SmUnif D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d
  | .N s j => p1npUnif D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
      isCutoff_stdCutoff s (D.hRN s j) (D.hSN s j) D.h1
  | .T j => p1t1Unif D.CT D.hle isCutoff_stdCutoff (D.hΛT j) (D.hRT j) (D.hST j) D.hE D.hT1
      (D.hΛo j) (D.hκT j) (D.hρT j)
  | .C s j => p1CornerUnif D.CC D.hC1 D.hL isCutoff_stdCutoff (D.hRC s j) (D.hDC s j)
      (p1cdTau s)

/-- **Every object of the family has only the identity as automorphism** (Proposition 3.12 on
each chart: `p1ss_haut`, `p1nst_haut`, `p1tst_haut`, `p1cst_haut`). -/
theorem p1g2_haut :
    ∀ α ∈ ⋃ i, p1g2Ob D i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := by
  intro α hα g
  obtain ⟨i, hi⟩ := mem_iUnion.1 hα
  cases i with
  | sm => exact p1ss_haut D.hAs D.δs D.h0s D.hmonos D.rSm_le D.d α hi g
  | N s j =>
    exact p1nst_haut (hG := D.hG) (hσ := D.hσ) (hδ0 := D.CT.hδ0)
      (hβ := isCutoff_stdCutoff) s (D.hRN s j) (D.hSN s j) α hi g
  | T j =>
    exact p1tst_haut D.CT D.hle isCutoff_stdCutoff (D.hΛT j) (D.κT j) (D.ρT j) (D.hRT j)
      (D.hST j) D.hE α hi g
  | C s j =>
    exact p1cst_haut D.CC isCutoff_stdCutoff (D.hRC s j) (D.hDC s j) (p1cdTau s) α hi g

/-- Every object of a chart category is in the image of the chart. -/
theorem p1g2_hsurj : ∀ i, ∀ α : (gwSub (p1g2Ob D i) (p1g2Ob_fin D i)).Obj,
    ∃ x, (p1g2Unif D i).obj x = α
  | .sm, α => p1SmUnif_surjective D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d α
  | .N _ _, α => p1npUnif_surjective (a := α)
  | .T j, α => p1t1Unif_surjective (hS := D.hST j) (hE := D.hE) (h1 := D.hT1) (hΛo := D.hΛo j)
      (hκ := D.hκT j) (hρ := D.hρT j) (a := α)
  | .C s j, α => p1CornerUnif_surjective (h1 := D.hC1) (hL := D.hL) (hD := D.hDC s j) (a := α)

/-- Every chart has the trivial group. -/
theorem p1g2_hG : ∀ i, Subsingleton (p1g2Unif D i).G
  | .sm => inferInstanceAs (Subsingleton PUnit)
  | .N _ _ => inferInstanceAs (Subsingleton PUnit)
  | .T _ => inferInstanceAs (Subsingleton PUnit)
  | .C _ _ => inferInstanceAs (Subsingleton PUnit)

/-- **Every chart domain is second countable** (as `p1g_hSC`). -/
theorem p1g2_hSC : ∀ i, SecondCountableTopology (p1g2Unif D i).O
  | .sm => by
    have := scSC_ofSubspace (scSC_sectionSc (ncM_sectionsDense D.δs D.h0s D.hmonos D.As D.hAs))
      (p1h0_isScSubspace D.hAs D.δs D.h0s D.hmonos) 0
    have : SecondCountableTopology (p1SmB D.hAs D.δs D.h0s D.hmonos D.rSm) := inferInstance
    have : SecondCountableTopology (ULift.{1} (p1SmB D.hAs D.δs D.h0s D.hmonos D.rSm)) :=
      (Homeomorph.ulift.{1, 0}).isEmbedding.secondCountableTopology
    exact inferInstanceAs (SecondCountableTopology
      (p1Conf3 × ULift.{1} (p1SmB D.hAs D.δs D.h0s D.hmonos D.rSm)))
  | .N s j => by
    have := scSC_prod (scSC_const ℂ) (scSC_ofSubspace (scSC_blocks D.A D.CT.δ D.CT.h0
      D.CT.hmono) (p1n_isScSubspace_Eu D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)) 0
    have : SecondCountableTopology (p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ
        D.CT.hδ0 isCutoff_stdCutoff (D.rN s j)) := inferInstance
    exact (Homeomorph.ulift.{1, 0}).isEmbedding.secondCountableTopology
  | .T j => by
    have := scSC_prod (scSC_const (ℂ × (Fin sphTree2.k → ℂ))) (p1g_scSC_ntEuSc D.CT) 0
    have : SecondCountableTopology (p1t1O D.CT isCutoff_stdCutoff (D.ΛT j) (D.κT j) (D.rT j)
        (D.ρT j)) := inferInstance
    exact (Homeomorph.ulift.{1, 0}).isEmbedding.secondCountableTopology
  | .C s j => by
    have := scSC_prod (scSC_const (ℂ × ℂ)) (p1g_scSC_ntEuSc D.CC) 0
    have : SecondCountableTopology (p1cuO D.CC isCutoff_stdCutoff (D.rC s j)) := inferInstance
    exact (Homeomorph.ulift.{1, 0}).isEmbedding.secondCountableTopology

/-- **The full subcategory of stable maps on the images of the charts.** -/
abbrev p1g2Cat : GroupoidalCategory.{1} := t4gCat (p1g2Ob D) (p1g2_haut D)

/-- The charts on `p1g2Cat`. -/
abbrev p1g2Psi (i : P1GIdx nN nT nC) : (p1g2Cat D).Uniformizer :=
  t4gPsi _ _ (p1g2Ob_fin D) (p1g2Unif D) i

/-- **The uniformizer construction**, `F(α) = {Ψ_i : Ψ_i is at α}`. -/
abbrev p1g2UC : (p1g2Cat D).UniformizerConstruction := t4gUC _ _ (p1g2Ob_fin D) (p1g2Unif D)

/-- **Core-smoothness**: openness of the domain of a germ. -/
abbrev p1g2CS : CSPred (p1g2UC D) := t4gCS _ _ (p1g2Ob_fin D) (p1g2Unif D)

/-- **Memoir Proposition 3.10 for the family.** -/
theorem p1g2_hasClassUniformizers : (p1g2UC D).HasClassUniformizers := t4gHB (p1g2_hsurj D)

/-- **Memoir Theorem 1.6, second countability, for the family**, for every transition data. -/
theorem p1g2_theorem_1_6_sc (T : (p1g2UC D).TransitionData) :
    Theorem_1_6_sc _ T (p1g2_hasClassUniformizers D) :=
  t4g_theorem_1_6_sc (p1g2_hsurj D) (p1g2_hSC D) T

end Family

end GWMemoir
