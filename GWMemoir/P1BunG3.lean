import GWMemoir.P1BunG1
import GWMemoir.P1BunN2

/-!
# The strong bundle over a ghost-bubble chart `N_{s,j}` of the family `P1GData2`, as bundle data
of the chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (the bundle near a nodal
map, pp. 91–98) and Propositions 4.7, 4.23, 4.25 (pp. 102–121), read through the 2021 book,
Definitions 2.6.1–2.6.6 and 3.1.16, on the ghost-bubble chart `N_{s,j}` (`p1npUnif`, its
M-polyfold `p1NPoly` the retract `O = K^S ∩ {‖η‖ < r}` of `ℂ ⊕ E_{u₀}`) of the family
`P1GData2` of `GWMemoir.P1Glob2Data`.

For a family `Φ` of sc-projections `P_a` of a space of forms (`P1FibFam ℂ`) and a base
retraction keeping the parameter (`P1BgBase`), the strong bundle `p1bgBundle` of
`GWMemoir.P1BunN2Gen` (fibre `P_a(X₀)` over `(a, η)`) is bundle data of the chart in the sense of
`GWMemoir.GwIsoBunGen` (`p1gbNData`), on which the construction of `GWMemoir.P1BunG1` runs.
A map `g` with `P_a g(a, η) = g(a, η)` on `O` is a section of it (`p1gbNG`), equal to
`p1bgSec` (`p1gbN_sec_eq`), so:

* **`p1gbN_h47`**: Proposition 4.7 for `x ↦ lift_x(g x)` from Proposition 4.7 for `g` on the
  domain of the base retraction (the field `h47` of `P1GBChartCR` on `N_{s,j}`);
* **`p1gbN_hch`**: `ChartProps` at every smooth point of `N_{s,j}` from the pointwise hypotheses
  `P1BgPoint` (the field `hch` of `P1GBChartCR` on `N_{s,j}`);
* **`p1gbN_fredholm`**: the section is sc-Fredholm with tame germs;
* **`p1gbN_taut`**: the hypotheses can be met: the family `π_a` of the splicing, its retraction
  and the section `(a, η) ↦ η` (`GWMemoir.p1bn_taut_isScFredholmSectionTame`).

For the Cauchy–Riemann section of the memoir, `Φ` is the family `ρ_a` of the forms along the glued
map and `g` the filled section `f′`; on the tree charts these are `p1b3Fam`, `ntFillG`, with
`P1BgPoint` at every smooth point (`GWMemoir.p1b4_tree_inputs`, `GWMemoir.p1b4_tree_fredholm`).
The chart `N_{s,j}` of `P1GData2` is built on the atlas `D.A` of `twoSpheres` with centre
`M_c ∘ u₀`, the tree charts on their own atlases; those inputs are not transported to
`N_{s,j}` here.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

section N

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (s : Fin 3) (j : Fin nN)

set_option hygiene false in
local notation "ON" => p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
  isCutoff_stdCutoff (D.rN s j)
set_option hygiene false in
local notation "EU" => p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN
set_option hygiene false in
local notation "HO" => p1n_isScRetract D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
  isCutoff_stdCutoff (D.rN s j)
set_option hygiene false in
local notation "O0" => p1NO0 D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
  isCutoff_stdCutoff (D.hRN s j).pos
set_option hygiene false in
local notation "ΨN" => (p1gbΨ D In h322 (.N s j)).toUniformizer

variable (Φ : P1FibFam ℂ)

/-- The fibre `p⁻¹(x) ≃L P_{x₁}(X₀)` of `p1bgBundle`. -/
def p1gbNFibCLE (x : ULift.{1} ON) :
    (p1bgP (O := ON) Φ ⁻¹' {x}) ≃L[ℝ] p1bgFib Φ x where
  toLinearEquiv := (p1bgFibEquiv Φ x).linearEquiv ℝ
  continuous_toFun := (((continuous_snd.comp continuous_subtype_val).comp
    continuous_uliftDown).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_uliftUp.comp
    ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)).subtype_mk _

/-- **The fibres `L(x) = P_{x₁}(X₀)`** on `N_{s,j}`, with the trivial action. -/
def p1gbNRep : GwIsoBunRep (ΨN) (ULift.{1} (Φ.X 0)) where
  L q := p1fLU Φ q.down.1.1
  isClosed_L _ := (p1f_isClosed_L Φ _).preimage ContinuousLinearEquiv.ulift.continuous
  act _ := ContinuousLinearMap.id ℝ _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_mem _ _ _ h := h

/-- The trivial action of the group of `N_{s,j}` on the total space. -/
@[instance_reducible] def p1gbNAct : MulAction (ΨN).G (P1bgY (O := ON) Φ) where
  smul _ k := k
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

variable {Φ} (DB : P1BgBase ON Φ)

/-- **The bundle data on `N_{s,j}`**: the strong bundle `p1bgBundle` over `p1NPoly` with fibre
`P_a(X₀)` over `(a, η)`. -/
def p1gbNData : GwIsoBunData (ΨN) (ULift.{1} (Φ.X 0)) where
  rep := p1gbNRep D In h322 s j Φ
  K := P1bgY (O := ON) Φ
  p := p1bgP (O := ON) Φ
  addK q := p1bgFibAddCommGroup (O := ON) Φ q
  modK q := p1bgFibModule (O := ON) Φ q
  B := p1bgBundle HO O0 DB
  actK := p1gbNAct D In h322 s j Φ
  p_smul _ _ := rfl
  isStrongBundleMap_smul _ := StrongBundle.IsStrongBundleMap.id (p1bgBundle HO O0 DB)
  fiber q := (p1gbNFibCLE D s j Φ (show ULift.{1} ON from q)).trans (p1fUpCLE Φ _)
  fiber_smul _ _ := rfl

variable {DB} {g : (parDom ℂ EU) 0 → Φ.X 0} (hgK : ∀ x ∈ ON, Φ.P x.1 0 (g x) = g x)

/-- **The section `(a, η) ↦ g(a, η)` as values in the fibres.** -/
def p1gbNG (x : (ΨN).O) : (p1gbNData D In h322 s j DB).rep.L x :=
  ⟨ULift.up (g x.down.1), (p1f_mem_LU Φ).2 (hgK _ x.down.2)⟩

/-- **The section through the fibres is `p1bgSec`.** -/
theorem p1gbN_sec_eq :
    (fun z => (p1gbNData D In h322 s j DB).lift z (p1gbNG D In h322 s j hgK z)) =
      p1bgSec hgK := by
  funext z
  refine (p1gbNData D In h322 s j DB).ext ((p1gbNData D In h322 s j DB).p_lift z _) ?_
  rw [(p1gbNData D In h322 s j DB).ι_lift]
  rfl

/-- **Proposition 4.7 on `N_{s,j}`** for the section, from Proposition 4.7 for `g`. -/
theorem p1gbN_h47 (h47 : Prop_4_7 DB.r.U g) :
    Prop_4_7_section (p1gbNData D In h322 s j DB).B
      fun z => (p1gbNData D In h322 s j DB).lift z (p1gbNG D In h322 s j hgK z) := by
  rw [p1gbN_sec_eq]
  exact p1bg_prop_4_7_section HO O0 DB hgK h47

/-- **Propositions 4.7, 4.23, 4.25 on `N_{s,j}`** at every smooth point, from `P1BgPoint`. -/
theorem p1gbN_hch (hg : IsScSmooth DB.r.U g)
    (hpt : ∀ e ∈ ON, e ∈ (parDom ℂ EU).smooth → P1BgPoint DB g e) :
    ∀ x ∈ (p1gbΨ D In h322 (.N s j)).P.smoothSet,
      ChartProps (B := (p1gbNData D In h322 s j DB).B)
        (fun z => (p1gbNData D In h322 s j DB).lift z (p1gbNG D In h322 s j hgK z)) x := by
  intro x hx
  rw [p1gbN_sec_eq]
  exact p1bg_chartProps HO O0 DB hgK hg hpt x hx

/-- **The section over `N_{s,j}` is sc-Fredholm with tame germs.** -/
theorem p1gbN_fredholm (h47 : Prop_4_7 DB.r.U g)
    (hpt : ∀ e ∈ ON, e ∈ (parDom ℂ EU).smooth → P1BgPoint DB g e) :
    (p1gbNData D In h322 s j DB).B.IsScFredholmSection
        (fun z => (p1gbNData D In h322 s j DB).lift z (p1gbNG D In h322 s j hgK z)) ∧
      (p1gbNData D In h322 s j DB).B.IsScFredholmSectionTame
        (fun z => (p1gbNData D In h322 s j DB).lift z (p1gbNG D In h322 s j hgK z)) := by
  rw [p1gbN_sec_eq]
  exact p1bg_isScFredholmSectionTame HO O0 DB hgK h47 hpt

/-- **The hypotheses on `N_{s,j}` can be met**: for the family `π_a` of the splicing, its base
retraction and the section `(a, η) ↦ η`, Proposition 4.7 holds for `g` and `P1BgPoint` at every
smooth point of `O`; hence `p1gbN_h47`, `p1gbN_hch`, `p1gbN_fredholm` apply. -/
theorem p1gbN_taut :
    Prop_4_7 (p1bnBase D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
        isCutoff_stdCutoff (r := D.rN s j)).r.U (fun x : (parDom ℂ EU) 0 => x.2) ∧
      ∀ e ∈ ON, e ∈ (parDom ℂ EU).smooth →
        P1BgPoint (p1bnBase D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
          isCutoff_stdCutoff (r := D.rN s j)) (fun x : (parDom ℂ EU) 0 => x.2) e :=
  ⟨prop_4_7_scOperator ((ScBanach.const ℂ).prodSndOp EU)
      (p1bnBase D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
        isCutoff_stdCutoff (r := D.rN s j)).isOpen (p1bt_snd_regularizing EU),
    fun _ heO he => p1bt_point (fun _ => Iff.rfl) (fun _ => Iff.rfl) (saA1_pos D.hG)
      (p1NProj_zero D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ isCutoff_stdCutoff) heO he⟩

end N

end GWMemoir
