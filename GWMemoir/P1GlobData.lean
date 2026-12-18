import GWMemoir.P1GlobGen
import GWMemoir.P1NSmFin1
import GWMemoir.P1TSmTo12
import GWMemoir.P1CSmTo2
import GWMemoir.P1NN3
import GWMemoir.P1CrSepNN2
import GWMemoir.P1CrSepNT
import GWMemoir.P1CrSepN
import GWMemoir.P1CrSepCC
import GWMemoir.SaSepLevels

/-!
# The charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` on one family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.9 and 3.11,
Proposition 3.12, Theorem 3.13 (p. 70) and Theorem 1.6 (p. 7), for Theorem 1.12 (p. 9) with
genus `0`, three marked points and `Q = ℙ¹ = S²`.

A finite family of charts: the smooth chart `Ψ_sm` (`p1SmUnif`), ghost-bubble charts `N_{s,j}`
(`p1npUnif … s`, stratum `s`, centre `c_{s,j}`), charts `T_j` at `D₁₂₃` (`p1t1Unif`) and corner
charts `C_{s,j}` (`p1CornerUnif … (p1cdTau s)`), all with the cut-off `stdCutoff`.  The space
`Z` is the union of their images (`t4gCat`, `GWMemoir.Torus4GlobUnion`).

All charts carry the weights of one chart `T` at `D₁₂₃` (`CT.δ`): the ghost-bubble charts are
built on them, and the corner charts on the chart `p1gCC CC₀ CT`, the chart `CC₀` of `chain3`
with these weights (the weights are a field of `NTChart` on which no other field depends).  The
smooth chart has the radius `min (p1nstRad, s2RegRad)`.

The data `P1GData nN nT nC` also hold the conditions under which the separation results
(`GWMemoir.P1CrSepNN2`, `P1CrSepNT`, `P1CrSepN`, `P1CrSepCC`) apply to the pairs of charts of
different types: `P1crsFarV` between the centres, and `P1crsGhostFar` on the parameter regions of
the charts at `D₁₂₃`.

## Main definitions and results

* `p1gCC`, `p1gCC_eq`: the corner chart with the weights of `CT`;
* `P1GIdx nN nT nC`: the index type (`sm`, `N s j`, `T j`, `C s j`), finite;
* `P1GData nN nT nC`: the parameters of the charts and the separation conditions;
* `p1gOb`, `p1gUnif`: the images and the charts; **`p1g_haut`** (every object has only the
  identity as automorphism), `p1g_hsurj`, `p1g_hG`, **`p1g_hSC`** (every chart domain is second
  countable);
* `p1gCat`, `p1gPsi`, `p1gUC`: the category, the charts on it and the uniformizer construction.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The corner chart with the weights of the chart at `D₁₂₃` -/

/-- **The chart `C₀` of `chain3` with the weights of `CT`.** -/
abbrev p1gCC (C₀ : NTChart chain3 ntCentre3) (CT : NTChart sphTree2 ntCentre2) :
    NTChart chain3 ntCentre3 :=
  { C₀ with δ := CT.δ, hδ0 := CT.hδ0, hmono := CT.hmono, hδ := CT.hδ }

/-- **A chart with the weights of `CT` is unchanged by `p1gCC`.** -/
theorem p1gCC_eq {C₀ : NTChart chain3 ntCentre3} {CT : NTChart sphTree2 ntCentre2}
    (h : C₀.δ = CT.δ) : p1gCC C₀ CT = C₀ := by
  cases C₀
  dsimp only at h
  subst h
  rfl

/-! ## 2. The index type -/

/-- **The charts of the family**: the smooth chart, the ghost-bubble charts `N s j` of the stratum
`s`, the charts `T j` at `D₁₂₃` and the corner charts `C s j` with the labelling `p1cdTau s`. -/
inductive P1GIdx (nN nT nC : ℕ) : Type
  | sm : P1GIdx nN nT nC
  | N : Fin 3 → Fin nN → P1GIdx nN nT nC
  | T : Fin nT → P1GIdx nN nT nC
  | C : Fin 3 → Fin nC → P1GIdx nN nT nC
  deriving DecidableEq

namespace P1GIdx

variable {nN nT nC : ℕ}

/-- The index in `Option ((Fin 3 × Fin nN) ⊕ Fin nT ⊕ (Fin 3 × Fin nC))`. -/
def code : P1GIdx nN nT nC → Option ((Fin 3 × Fin nN) ⊕ Fin nT ⊕ (Fin 3 × Fin nC))
  | sm => none
  | N s j => some (Sum.inl (s, j))
  | T j => some (Sum.inr (Sum.inl j))
  | C s j => some (Sum.inr (Sum.inr (s, j)))

lemma code_injective : Injective (code (nN := nN) (nT := nT) (nC := nC)) := by
  intro i j h
  cases i <;> cases j <;> simp_all [code]

instance : Finite (P1GIdx nN nT nC) := Finite.of_injective _ code_injective

end P1GIdx

/-! ## 3. The data -/

/-- **The parameters of the family of charts.**

* The smooth chart: an atlas `As` of `sphere3` with discs in the charts and open cores, glue data
  `GS` (for the orientation of `GWMemoir.P1OrSm4`) and weights `δs`, `0 < δs 0`.
* The chart `CT` of `sphTree2` at `D₁₂₃` (`P1NBLe`, `P1TripObjE0`, `s0 = 1` on `ntA2 CT`); its
  weights are those of all nodal charts.
* The ghost-bubble charts: an atlas `A` of `twoSpheres` and for every stratum `s` and `j < nN` a
  centre `cN s j` with a radius `rN s j` (`P1NFRad`, `P1NPSig`).
* The charts at `D₁₂₃`: for `j < nT` a parameter region `ΛT j` with `κT j ∈ ΛT j`, a centre
  `cT j`, radii `rT j`, `ρT j`.
* The corner charts: a chart `CC₀` of `chain3` (used as `p1gCC CC₀ CT`) and for every `s` and
  `j < nC` a centre `κC s j` with a radius `rC s j` (`P1coRad`, `P1csgRad`).
* The separation conditions between charts of different types: `P1crsFarV` between the centres
  of ghost-bubble charts of different strata, of a ghost-bubble chart and a chart at `D₁₂₃`, of
  a ghost-bubble chart `N_s` and a corner chart `C_{s'}` with `s' ≠ p1NMain s`; `P1crsFar`
  between corner charts with different labellings; `P1crsGhostFar` on every `ΛT j`. -/
structure P1GData (nN nT nC : ℕ) where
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
  hFNN : ∀ s s' j j', s ≠ s' → P1crsFarV (p1Pt (cN s j) 1) (cN s' j')
  hFNT : ∀ s j j', P1crsFarV (p1Pt (cN s j) 1) (cT j')
  hΛK : ∀ j, ΛT j ⊆ {κ | P1crsGhostFar κ}
  hFNC : ∀ s j s' j', p1NMain s ≠ s' → P1crsFarV (p1Pt (cN s j) 1) (κC s' j')
  hFCC : ∀ s s' j j', s ≠ s' → P1crsFar (κC s j) (κC s' j')

namespace P1GData

variable {nN nT nC : ℕ} (D : P1GData nN nT nC)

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

end P1GData

/-! ## 4. The charts -/

section Family

variable {nN nT nC : ℕ} (D : P1GData nN nT nC)

/-- **The images of the charts.** -/
def p1gOb : P1GIdx nN nT nC → Set (StableMap omS2 3 3 D.d)
  | .sm => p1SmOb D.hAs D.δs D.h0s D.hmonos D.rSm_le D.d
  | .N s j => p1npOb D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0 isCutoff_stdCutoff
      s (D.hRN s j)
  | .T j => p1t1Ob D.CT D.hle isCutoff_stdCutoff (D.hΛT j) (D.κT j) (D.ρT j) (D.hRT j)
  | .C s j => p1cuOb D.CC isCutoff_stdCutoff (D.hRC s j) (p1cdTau s)

theorem p1gOb_fin : ∀ i, ∀ α ∈ p1gOb D i, ∀ β ∈ p1gOb D i, Finite (StableMap.Iso α β)
  | .sm => p1SmOb_finite D.hAs D.δs D.h0s D.hmonos D.rSm_le D.d
  | .N s j => p1npOb_finite D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
      isCutoff_stdCutoff s (D.hRN s j) (D.hSN s j) D.h1
  | .T j => p1t1Ob_finite D.CT D.hle isCutoff_stdCutoff (D.hΛT j) (D.κT j) (D.ρT j) (D.hRT j)
      (D.hST j) D.hE D.hT1
  | .C s j => p1cuOb_finite D.CC isCutoff_stdCutoff (D.hRC s j) (D.hDC s j) (p1cdTau s)

/-- **The charts**: `Ψ_sm`, `N_{s,j}`, `T_j`, `C_{s,j}`. -/
def p1gUnif : ∀ i, (gwSub (p1gOb D i) (p1gOb_fin D i)).Uniformizer
  | .sm => p1SmUnif D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d
  | .N s j => p1npUnif D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
      isCutoff_stdCutoff s (D.hRN s j) (D.hSN s j) D.h1
  | .T j => p1t1Unif D.CT D.hle isCutoff_stdCutoff (D.hΛT j) (D.hRT j) (D.hST j) D.hE D.hT1
      (D.hΛo j) (D.hκT j) (D.hρT j)
  | .C s j => p1CornerUnif D.CC D.hC1 D.hL isCutoff_stdCutoff (D.hRC s j) (D.hDC s j)
      (p1cdTau s)

/-- **Every object of the family has only the identity as automorphism** (Proposition 3.12 on
each chart: `p1ss_haut`, `p1nst_haut`, `p1tst_haut`, `p1cst_haut`). -/
theorem p1g_haut : ∀ α ∈ ⋃ i, p1gOb D i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := by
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
theorem p1g_hsurj : ∀ i, ∀ α : (gwSub (p1gOb D i) (p1gOb_fin D i)).Obj,
    ∃ x, (p1gUnif D i).obj x = α
  | .sm, α => p1SmUnif_surjective D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d α
  | .N _ _, α => p1npUnif_surjective (a := α)
  | .T j, α => p1t1Unif_surjective (hS := D.hST j) (hE := D.hE) (h1 := D.hT1) (hΛo := D.hΛo j)
      (hκ := D.hκT j) (hρ := D.hρT j) (a := α)
  | .C s j, α => p1CornerUnif_surjective (h1 := D.hC1) (hL := D.hL) (hD := D.hDC s j) (a := α)

/-- Every chart has the trivial group. -/
theorem p1g_hG : ∀ i, Subsingleton (p1gUnif D i).G
  | .sm => inferInstanceAs (Subsingleton PUnit)
  | .N _ _ => inferInstanceAs (Subsingleton PUnit)
  | .T _ => inferInstanceAs (Subsingleton PUnit)
  | .C _ _ => inferInstanceAs (Subsingleton PUnit)

/-- `ntEuSc C` is second countable on every level. -/
lemma p1g_scSC_ntEuSc {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) :
    ScSecondCountable (ntEuSc C) :=
  scSC_ofSubspace (scSC_blocks C.A C.δ C.h0 C.hmono) _

/-- **Every chart domain is second countable**: a subset of `V × E` with `V` finite dimensional
and `E` a closed subspace of the blocks of sections (`GWMemoir.SaSepLevels`). -/
theorem p1g_hSC : ∀ i, SecondCountableTopology (p1gUnif D i).O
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
abbrev p1gCat : GroupoidalCategory.{1} := t4gCat (p1gOb D) (p1g_haut D)

/-- The charts on `p1gCat`. -/
abbrev p1gPsi (i : P1GIdx nN nT nC) : (p1gCat D).Uniformizer :=
  t4gPsi _ _ (p1gOb_fin D) (p1gUnif D) i

/-- **The uniformizer construction**, `F(α) = {Ψ_i : Ψ_i is at α}`. -/
abbrev p1gUC : (p1gCat D).UniformizerConstruction := t4gUC _ _ (p1gOb_fin D) (p1gUnif D)

/-- **Core-smoothness**: openness of the domain of a germ. -/
abbrev p1gCS : CSPred (p1gUC D) := t4gCS _ _ (p1gOb_fin D) (p1gUnif D)

/-- **Memoir Proposition 3.10 for the family.** -/
theorem p1g_hasClassUniformizers : (p1gUC D).HasClassUniformizers := t4gHB (p1g_hsurj D)

/-- **Memoir Theorem 1.6, second countability, for the family**, for every transition data. -/
theorem p1g_theorem_1_6_sc (T : (p1gUC D).TransitionData) :
    Theorem_1_6_sc _ T (p1g_hasClassUniformizers D) :=
  t4g_theorem_1_6_sc (p1g_hsurj D) (p1g_hSC D) T

end Family

end GWMemoir
