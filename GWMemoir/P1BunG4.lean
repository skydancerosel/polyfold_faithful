import GWMemoir.P1BunG2
import GWMemoir.P1BunG3

/-!
# Theorem 1.12 on the chart family `P1GData2` from the data on the nodal charts and the bundle
transitions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 4, Theorem 1.12
(p. 9: the strong bundle and the Cauchy–Riemann section over the chart family), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])` on the family `P1GData2` (`GWMemoir.P1Glob2Data`), with the construction of
`GWMemoir.P1BunG1` and the smooth chart of `GWMemoir.P1BunG2`.

The data on the smooth chart `Ψ_sm` is built (`p1gbBsm`, `p1gbGsm`); what is asked on the nodal
charts `N_{s,j}`, `T_j`, `C_{s,j}` is collected in `P1GBNodal`: bundle data and a section on every
chart, with Proposition 4.7, `ChartProps`, the filling index `6` and the zeros on the nodal
charts.  (`GWMemoir.P1BunG3` builds bundle data on `N_{s,j}` with Proposition 4.7 and
`ChartProps` from a fibre family, a base retraction and `P1BgPoint`.)

## Main results

* `p1gbAllF`, `p1gbAllB`, `p1gbAllG`: the data on all charts, `Ψ_sm` from `GWMemoir.P1BunG2`, the
  nodal charts from `P1GBNodal`; **`p1gbAll_chartCR`**: `P1GBChartCR` for it;
* **`memoir_theorem_1_12_p1_of_nodal`**: Theorem 1.12 with the value `1` on the polyfold of the
  family, from `P1GBNodal` and the bundle transitions `P1GBTrans` (or `P1GBCoords`), the
  strong bundle, the label, the fibre representation, `DbarInDom`, the covering family,
  `CRProps` and the index `6` being built;
* `p1gbNodal_nil`: `P1GBNodal` holds on the family with the smooth chart alone (a witness), and
  `p1gbNodal_nil_trans`: so does `P1GBTrans`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

section Nodal

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **The data on the nodal charts**: bundle data `B_i` with fibres in `F_i` and a section `g_i`
on every chart, with, on the nodal charts (`i ≠ sm`), Proposition 4.7 for `x ↦ lift_x(g_i x)`,
`ChartProps` and the filling index `6` at every smooth point, and `g_i(x) = 0` exactly at the
holomorphic objects (the converse among those with continuous `∂̄_J`).  The values on `Ψ_sm`
are not used. -/
structure P1GBNodal where
  F : P1GIdx nN nT nC → Type 1
  [nag : ∀ i, NormedAddCommGroup (F i)]
  [ns : ∀ i, NormedSpace ℝ (F i)]
  [cs : ∀ i, CompleteSpace (F i)]
  B : ∀ i, GwIsoBunData (p1gbΨ D In h322 i).toUniformizer (F i)
  g : ∀ i x, (B i).rep.L x
  h47 : ∀ i, i ≠ .sm → Prop_4_7_section (B i).B fun z => (B i).lift z (g i z)
  hch : ∀ i, i ≠ .sm → ∀ x ∈ (p1gbΨ D In h322 i).P.smoothSet,
    ChartProps (B := (B i).B) (fun z => (B i).lift z (g i z)) x
  hfi : ∀ i, i ≠ .sm → ∀ x ∈ (p1gbΨ D In h322 i).P.smoothSet,
    Index46FFillerIndex (B i).B (fun z => (B i).lift z (g i z)) x 6
  hz0 : ∀ i, i ≠ .sm → ∀ x,
    ((p1gbLabel D).obj ((p1gbΨ D In h322 i).obj x)).dbar jStd = 0 → g i x = 0
  hz1 : ∀ i, i ≠ .sm → ∀ x, g i x = 0 →
    IsContForm ((p1gbLabel D).obj ((p1gbΨ D In h322 i).obj x)).u
      (((p1gbLabel D).obj ((p1gbΨ D In h322 i).obj x)).dbar jStd) →
    ((p1gbLabel D).obj ((p1gbΨ D In h322 i).obj x)).dbar jStd = 0

attribute [instance] P1GBNodal.nag P1GBNodal.ns P1GBNodal.cs

variable {D In h322} (N : P1GBNodal D In h322)

/-- The fibre spaces on all charts. -/
def p1gbAllF : P1GIdx nN nT nC → Type 1
  | .sm => p1gbFsm D
  | .N s j => N.F (.N s j)
  | .T j => N.F (.T j)
  | .C s j => N.F (.C s j)

instance p1gbAllF_nag : ∀ i, NormedAddCommGroup (p1gbAllF N i)
  | .sm => inferInstanceAs (NormedAddCommGroup (p1gbFsm D))
  | .N s j => N.nag (.N s j)
  | .T j => N.nag (.T j)
  | .C s j => N.nag (.C s j)

instance p1gbAllF_ns : ∀ i, NormedSpace ℝ (p1gbAllF N i)
  | .sm => inferInstanceAs (NormedSpace ℝ (p1gbFsm D))
  | .N s j => N.ns (.N s j)
  | .T j => N.ns (.T j)
  | .C s j => N.ns (.C s j)

instance p1gbAllF_cs : ∀ i, CompleteSpace (p1gbAllF N i)
  | .sm => inferInstanceAs (CompleteSpace (p1gbFsm D))
  | .N s j => N.cs (.N s j)
  | .T j => N.cs (.T j)
  | .C s j => N.cs (.C s j)

/-- **The bundle data on all charts**: `O_sm × F₀` on `Ψ_sm`, `N.B` on the nodal charts. -/
def p1gbAllB : ∀ i, GwIsoBunData (p1gbΨ D In h322 i).toUniformizer (p1gbAllF N i)
  | .sm => p1gbBsm D In h322
  | .N s j => N.B (.N s j)
  | .T j => N.B (.T j)
  | .C s j => N.B (.C s j)

/-- **The Cauchy–Riemann section on all charts.** -/
def p1gbAllG : ∀ i x, (p1gbAllB N i).rep.L x
  | .sm, x => p1gbGsm D In h322 x
  | .N s j, x => N.g (.N s j) x
  | .T j, x => N.g (.T j) x
  | .C s j, x => N.g (.C s j) x

/-- **`P1GBChartCR` on all charts**: built on `Ψ_sm`, from `P1GBNodal` on the nodal charts. -/
theorem p1gbAll_chartCR : P1GBChartCR D In h322 (p1gbAllB N) (p1gbAllG N) where
  h47
    | .sm => p1gb_h47_sm D In h322
    | .N s j => N.h47 (.N s j) (by simp)
    | .T j => N.h47 (.T j) (by simp)
    | .C s j => N.h47 (.C s j) (by simp)
  hch
    | .sm => p1gb_hch_sm D In h322
    | .N s j => N.hch (.N s j) (by simp)
    | .T j => N.hch (.T j) (by simp)
    | .C s j => N.hch (.C s j) (by simp)
  hfi
    | .sm => p1gb_hfi_sm D In h322
    | .N s j => N.hfi (.N s j) (by simp)
    | .T j => N.hfi (.T j) (by simp)
    | .C s j => N.hfi (.C s j) (by simp)
  hz0
    | .sm => p1gb_hz0_sm D In h322
    | .N s j => N.hz0 (.N s j) (by simp)
    | .T j => N.hz0 (.T j) (by simp)
    | .C s j => N.hz0 (.C s j) (by simp)
  hz1
    | .sm => fun x hg _ => p1gb_hz1_sm D In h322 x hg
    | .N s j => N.hz1 (.N s j) (by simp)
    | .T j => N.hz1 (.T j) (by simp)
    | .C s j => N.hz1 (.C s j) (by simp)

end Nodal

/-! ## Theorem 1.12 -/

section Final

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "CR" => p1gb_crProps D In h322 hT (C0) k' δ'

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
the polyfold of the family `D` (transition inputs `In`, Theorem 3.22), with the strong bundle
`W → Z`, the label, the fibre representation, `DbarInDom`, the covering family, `CRProps` and the
index `6` built from the smooth chart (`GWMemoir.P1BunG2`), the data on the nodal charts
(`P1GBNodal`) and the bundle transitions (`P1GBTrans`). -/
theorem memoir_theorem_1_12_p1_of_nodal (τD : P1DiscData)
    (hcs : GromovCompactness (p1g2TF D) (p1g2LF D) (FB) (H39) (IV) (HD) (CV) (CR))
    (o : OrientationRep (dbarSection (p1g2TF D) (p1g2LF D) (FB) (H39) (IV) (HD) (CV) (CR)))
    (ho : o.a = sectionRepOfFunctor (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)) rfl _
      (dbarFunctor_mem_fredholm (CR)).1)
    (hev : Evaluation_ScSmooth E2 S2 (p1g2_hasClassUniformizers D) (p1g2_theorem_3_13 D In)
      t4g_csClosed t4g_pointFinite h322 (p1g2_theorem_1_6_sc D _) (p1gbLabel D))
    (htr : IsTransversal (A := (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A)
      (dbarFunctor (FB) (H39) (IV) (HD) (CV))
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A))
    (hgp : IsInGeneralPosition (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A
      (dbarFunctor (FB) (H39) (IV) (HD) (CV))
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A))
    (obj : (Fin 3 → E2) → (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A.Obj)
    (ha : P1SmFamily (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV) hev obj)
    (hb : P1SolCover (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV) obj)
    (hcar : P1OrCarried D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs
      D.rSm_le_reg (CR) o obj) :
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) o (gwEv hev (CV)) τD 1 ∧ (1 : ℝ) ≠ 0 :=
  memoir_theorem_1_12_p1_of_bun D In h322 hT (C0) k' δ' τD hcs o ho hev htr hgp obj ha hb hcar

end Final

/-! ## Witness -/

section Witness

variable (D : P1GData2 0 0 0) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **`P1GBNodal` can be met**: on the family with the smooth chart alone there is no nodal
chart. -/
def p1gbNodal_nil : P1GBNodal D In h322 where
  F := p1gb0F D
  B := p1gb0B D In h322
  g := p1gb0G D In h322
  h47 i _ := (p1gb0_chartCR D In h322).h47 i
  hch i _ := (p1gb0_chartCR D In h322).hch i
  hfi i _ := (p1gb0_chartCR D In h322).hfi i
  hz0 i _ := (p1gb0_chartCR D In h322).hz0 i
  hz1 i _ := (p1gb0_chartCR D In h322).hz1 i

/-- **`P1GBTrans` can be met together with `P1GBNodal`**: on the family with the smooth chart
alone, for the data `p1gbNodal_nil`. -/
theorem p1gbNodal_nil_trans :
    P1GBTrans D In h322 (p1gbAllB (p1gbNodal_nil D In h322))
      (p1gbAllG (p1gbNodal_nil D In h322)) := by
  have hG := p1gb_hG D In h322
  let E : ∀ i (x : (p1gbΨ D In h322 i).O),
      (p1gbAllB (p1gbNodal_nil D In h322) i).rep.L x →L[ℝ] p1gbFsm D := fun i =>
    match i with
    | .sm => p1gb0E D In h322 .sm
    | .N _ j => j.elim0
    | .T j => j.elim0
    | .C _ j => j.elim0
  let R : ∀ i (x : (p1gbΨ D In h322 i).O),
      p1gbFsm D →L[ℝ] (p1gbAllB (p1gbNodal_nil D In h322) i).rep.L x := fun i =>
    match i with
    | .sm => p1gb0R D In h322 .sm
    | .N _ j => j.elim0
    | .T j => j.elim0
    | .C _ j => j.elim0
  have hre : ∀ i x v, R i x (E i x v) = v := by
    rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x v
    · rfl
    all_goals exact j.elim0
  refine p1gb_trans_of_coords D In h322 _ _ ⟨p1gbFsm D, inferInstance, inferInstance, E, R, hre,
    ?_, ?_, ?_⟩
  · rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x (_ | ⟨_, j'⟩ | j' | ⟨_, j'⟩) y _ v
    all_goals first | rfl | exact j.elim0 | exact j'.elim0
  · rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x (_ | ⟨_, j'⟩ | j' | ⟨_, j'⟩) y h
    all_goals first | exact j.elim0 | exact j'.elim0 | skip
    obtain rfl := mb_eq_of_rel (hG .sm) h
    rfl
  · rintro i j x y -
    rcases i with _ | ⟨_, i⟩ | i | ⟨_, i⟩
    all_goals first | exact i.elim0 | skip
    rcases j with _ | ⟨_, j⟩ | j | ⟨_, j⟩
    all_goals first | exact j.elim0 | skip
    exact MBCoordData.refl hre P1GIdx.sm x

end Witness

end GWMemoir
