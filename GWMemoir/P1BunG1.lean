import GWMemoir.P1Glob2Final
import GWMemoir.Torus4ZB3
import GWMemoir.Torus4ZT2

/-!
# The strong bundle over the chart family `P1GData2` from data on the charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.10 and
Proposition 3.39 (§3.6, pp. 91–98), Theorem 1.11 (p. 8), Theorem 4.6 (p. 101), Propositions 4.7,
4.23, 4.25 (pp. 102–121) and Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the polyfold of the
family of charts `P1GData2` (`GWMemoir.P1Glob2Data`): the smooth chart `Ψ_sm`, the ghost-bubble
charts `N_{s,j}`, the charts `T_j` at `D₁₂₃` and the corner charts `C_{s,j}`.

The bundle inputs of `memoir_theorem_1_12_p1_of_transitions2` — the vector bundle `V`, the strong
bundle uniformizer construction `F̄`, Proposition 3.39, the label `L`, the fibre representation
`ι`, `DbarInDom`, the covering family `c` and `CRProps` — are produced by the construction of
`GWMemoir.Torus4ZB1`–`GWMemoir.Torus4ZB3` (all charts have the trivial group) from:

* bundle data `B_i` on every chart (`GwIsoBunData`: a strong bundle `K_i → O_i` with fibres
  `L_i(x)` in a Banach space `F_i`) and a section `g_i(x) ∈ L_i(x)`;
* `P1GBChartCR B g`: on every chart, Proposition 4.7 for `x ↦ lift_x(g_i x)`, `ChartProps`
  (Propositions 4.7, 4.23, 4.25 in an interior chart) and the filling index `6` at every smooth
  point, and `g_i(x) = 0` exactly at the holomorphic objects (the second direction among the
  objects with continuous `∂̄_J`);
* `P1GBTrans B g`: fibre maps between the charts at isomorphic objects forming a cocycle, strong
  bundle maps and local strong bundle isomorphisms on the transition sets (`MBTrans`), carrying
  `g_i` to `g_j` (the bundle part of Proposition 3.39).  `p1gb_trans_of_coords`: it follows from
  coordinates `e_i(x) : L_i(x) → W` with left inverses and coordinate data at every pair of
  isomorphic objects (`P1GBCoords`, as `GWMemoir.T4zBCoords`).

## Main results

* `p1gbPt`, `p1gbΨ`, `p1gb_hcov`, `p1gb_hG`, `p1gb_memS`: the charts as local uniformizers of
  the GCT `p1g2GCT`, covering every object;
* **`p1gbV`**, **`p1gbFb`**, **`p1gb_proposition_3_39`**, **`p1gbCover`**, `p1gbLabel` (the
  label `L(α) = α`), **`p1gbFibRep`**, `p1gbFibRep_dbarInDom`, **`p1gb_crProps`**,
  **`p1gb_index_4_6`** (index `6`);
* **`memoir_theorem_1_12_p1_of_bun`**: Theorem 1.12 with the value `1` on the polyfold of the
  family, with the bundle inputs and the index discharged by the data on the charts and the
  transitions; `memoir_theorem_1_12_p1_of_bun_proper` with Theorem 3.22 from `P1G2Proper`.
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

/-! ## 1. The charts as local uniformizers of `Z` -/

section Charts

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **A point of each chart**: the centre. -/
def p1gbPt : ∀ i, (p1g2Psi D i).O
  | .sm => (p1Std, ULift.up ⟨0, mem_ball_self D.rSm_pos⟩)
  | .N s j => ULift.up (p1NO0 D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
      isCutoff_stdCutoff (D.hRN s j).pos)
  | .T j => ULift.up (p1t1O0 D.CT isCutoff_stdCutoff (D.hκT j) (D.hRT j).pos (D.hρT j))
  | .C s j => ULift.up (p1cuO0 D.CC isCutoff_stdCutoff (D.hRC s j).pos)

theorem p1gb_mem (i : P1GIdx nN nT nC) :
    p1g2Psi D i ∈ (p1g2UC D).F ((p1g2Psi D i).obj (p1gbPt D i)) :=
  ⟨i, rfl, _, rfl⟩

variable (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

local notation "ZG" => p1g2GCT D In h322
local notation "SZ" => p1g2SZ D In h322
local notation "HM" => gwMetrizable (p1g2_hasClassUniformizers D) (p1g2_theorem_3_13 D In)
  t4g_csClosed t4g_pointFinite h322 (p1g2_theorem_1_6_sc D _)

/-- **The chart `Ψ_i` as a local uniformizer of `Z`** (Theorem 19.2.2 (3)). -/
abbrev p1gbΨ (i : P1GIdx nN nT nC) : (ZG).LocalUniformizer :=
  toLocalUniformizer (HM) (p1gb_mem D i)

/-- **Every object of `Z` is `Ψ_i(x)` for a chart `Ψ_i`.** -/
theorem p1gb_hcov : ∀ α : (ZG).Obj, ∃ i x, (p1gbΨ D In h322 i).obj x = α := by
  rintro ⟨α, hα⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hα
  obtain ⟨x, hx⟩ := p1g2_hsurj D i ⟨α, hi⟩
  have hx' : ((p1g2Unif D i).obj x).1 = α := congrArg Subtype.val hx
  exact ⟨i, x, Subtype.ext hx'⟩

theorem p1gb_hG : ∀ i, Subsingleton (p1gbΨ D In h322 i).G := p1g2_hG D

theorem p1gb_memS : ∀ i, ∃ α, p1gbΨ D In h322 i ∈ (SZ).F α :=
  fun i => ⟨_, toLocalUniformizer_mem (HM) (p1gb_mem D i)⟩

/-- The label `L(α) = α` of the objects of the family by stable maps. -/
abbrev p1gbLabel : StableMapLabel omS2 3 3 D.d (p1g2Cat D) := subLabel _ _

end Charts

/-! ## 2. The data on the charts -/

section Data

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  {F : P1GIdx nN nT nC → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  (B : ∀ i, GwIsoBunData (p1gbΨ D In h322 i).toUniformizer (F i))
  (g : ∀ i x, (B i).rep.L x)

local notation "SZ" => p1g2SZ D In h322

/-- **The Cauchy–Riemann section on the charts** (memoir Propositions 4.7, 4.23, 4.25, Theorem
4.6): on every chart, the section `x ↦ lift_x(g_i x)` of `K_i → O_i` satisfies Proposition 4.7,
`ChartProps` and the filling index `6` at every smooth point, and `g_i(x) = 0` exactly when the
object `Ψ_i(x)` is holomorphic (the converse among the objects with continuous `∂̄_J`). -/
structure P1GBChartCR : Prop where
  h47 : ∀ i, Prop_4_7_section (B i).B fun z => (B i).lift z (g i z)
  hch : ∀ i, ∀ x ∈ (p1gbΨ D In h322 i).P.smoothSet,
    ChartProps (B := (B i).B) (fun z => (B i).lift z (g i z)) x
  hfi : ∀ i, ∀ x ∈ (p1gbΨ D In h322 i).P.smoothSet,
    Index46FFillerIndex (B i).B (fun z => (B i).lift z (g i z)) x 6
  hz0 : ∀ i x, ((p1gbLabel D).obj ((p1gbΨ D In h322 i).obj x)).dbar jStd = 0 → g i x = 0
  hz1 : ∀ i x, g i x = 0 →
    IsContForm ((p1gbLabel D).obj ((p1gbΨ D In h322 i).obj x)).u
      (((p1gbLabel D).obj ((p1gbΨ D In h322 i).obj x)).dbar jStd) →
    ((p1gbLabel D).obj ((p1gbΨ D In h322 i).obj x)).dbar jStd = 0

/-- **The bundle transitions** (memoir Proposition 3.39, p. 98): topological linear maps
`T_{ij}(x, y) : L_i(x) → L_j(y)` at isomorphic objects `Ψ_i(x) ≅ Ψ_j(y)`, forming a cocycle,
such that on every transition set `(φ, k) ↦ lift_{t φ}(T(ι k))` is a strong bundle map covering
`t` and a local strong bundle isomorphism (`MBTrans`), and carrying `g_i` to `g_j`. -/
def P1GBTrans : Prop :=
  ∃ T : MBCocycle (p1gbΨ D In h322) B,
    MBTrans T (SZ) (p1gb_memS D In h322) ∧
      ∀ i j x y, MBRel (p1gbΨ D In h322) i x j y → T.T i j x y (g i x) = g j y

/-- **The fibre identification on the charts** (as `GWMemoir.T4zBCoords`): a coordinate space
`W`, maps `e_i(x) : L_i(x) → W` with left inverses `r_i(x)` such that `e_j(y) r_j(y)` is the
identity on the image of `e_i(x)` whenever `Ψ_i(x) ≅ Ψ_j(y)`, under which the sections agree,
with coordinate data (`MBCoordData`) at every pair of isomorphic objects. -/
def P1GBCoords : Prop :=
  ∃ (W : Type 1) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
    (e : ∀ i (x : (p1gbΨ D In h322 i).O), (B i).rep.L x →L[ℝ] W)
    (r : ∀ i (x : (p1gbΨ D In h322 i).O), W →L[ℝ] (B i).rep.L x),
    (∀ i x v, r i x (e i x v) = v) ∧
    (∀ i x j y, MBRel (p1gbΨ D In h322) i x j y → ∀ v, e j y (r j y (e i x v)) = e i x v) ∧
    (∀ i x j y, MBRel (p1gbΨ D In h322) i x j y → e i x (g i x) = e j y (g j y)) ∧
    (∀ i j x y, MBRel (p1gbΨ D In h322) i x j y → MBCoordData e r i j x)

/-- **The bundle transitions from the fibre identification** (`mb_exists_trans`). -/
theorem p1gb_trans_of_coords (H : P1GBCoords D In h322 B g) : P1GBTrans D In h322 B g := by
  obtain ⟨W, _, _, e, r, hre, hproj, hsec, hcd⟩ := H
  exact mb_exists_trans hre hproj _ (p1gb_memS D In h322) (p1gb_hG D In h322) hcd g hsec

end Data

/-! ## 3. The bundle inputs -/

section Bundle

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  {F : P1GIdx nN nT nC → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {B : ∀ i, GwIsoBunData (p1gbΨ D In h322 i).toUniformizer (F i)}
  {g : ∀ i x, (B i).rep.L x} (hT : P1GBTrans D In h322 B g)

local notation "SZ" => p1g2SZ D In h322
local notation "HC" => p1gb_hcov D In h322
local notation "HG" => p1gb_hG D In h322
local notation "HS" => p1gb_memS D In h322

/-- **The vector bundle GCT `W → Z̄_{0,3}(ℙ¹, [ℙ¹])`** (2021 Definition 17.7.1): the fibre over an
object is the fibre of the bundle data of one of its charts. -/
abbrev p1gbV := mbV (HC) hT.choose (HG) (SZ) (HS) hT.choose_spec.1

/-- **The strong bundle uniformizer construction over all charts** (2021 Definition 17.7.3). -/
abbrev p1gbFb := mbFb (HC) hT.choose (HG) (SZ) (HS) hT.choose_spec.1

/-- **Memoir Proposition 3.39 (1) on every pair of charts of the family** (p. 98). -/
theorem p1gb_proposition_3_39 : Proposition_3_39 (p1gbFb D In h322 hT) :=
  mb_proposition_3_39 (HC) hT.choose (HG) (SZ) (HS) hT.choose_spec.1

/-- **The covering family `{Ψ̄_i}` of all charts.** -/
abbrev p1gbCover := mbCover (HC) hT.choose (HG) (SZ) (HS) hT.choose_spec.1

variable (hc : P1GBChartCR D In h322 B g) (k' : ℕ) (δ' : ℝ)

/-- **The fibre representation on `W → Z`**: `dom α = ℝ ∂̄_J α`, `ι(∂̄_J α) = g_i(x)` for
`α = Ψ_i(x)`. -/
abbrev p1gbFibRep := mbFibRep (HC) hT.choose (HG) (HS) hT.choose_spec.1 (p1gbLabel D) g
  hT.choose_spec.2 hc.hz0 hc.hz1 k' δ'

theorem p1gbFibRep_dbarInDom : DbarInDom (p1gbFibRep D In h322 hT hc k' δ') :=
  mbFibRep_dbarInDom (HC) hT.choose (HG) (HS) hT.choose_spec.1 (p1gbLabel D) g
    hT.choose_spec.2 hc.hz0 hc.hz1 k' δ'

/-- **`CRProps` on `W → Z`** (memoir Propositions 4.7, 4.23, 4.25, pp. 102–121), from the charts. -/
theorem p1gb_crProps :
    CRProps (p1gbFb D In h322 hT) (p1gb_proposition_3_39 D In h322 hT)
      (p1gbFibRep D In h322 hT hc k' δ') (p1gbFibRep_dbarInDom D In h322 hT hc k' δ')
      (p1gbCover D In h322 hT) :=
  mb_crProps (HC) hT.choose (HG) (HS) hT.choose_spec.1 (p1gbLabel D) g hT.choose_spec.2
    hc.hz0 hc.hz1 k' δ' hc.h47 hc.hch

/-- **Memoir Theorem 4.6 on `W → Z`** (p. 101): the index of `∂̄_J` is `6` for every orientation
of the canonical representative. -/
theorem p1gb_index_4_6
    (o : OrientationRep (dbarSection (p1g2TF D) (p1g2LF D) (p1gbFb D In h322 hT)
      (p1gb_proposition_3_39 D In h322 hT) (p1gbFibRep D In h322 hT hc k' δ')
      (p1gbFibRep_dbarInDom D In h322 hT hc k' δ') (p1gbCover D In h322 hT)
      (p1gb_crProps D In h322 hT hc k' δ')))
    (ho : o.a = sectionRepOfFunctor (gwStructure (p1g2TF D) (p1g2LF D) (p1gbFb D In h322 hT)
      (p1gb_proposition_3_39 D In h322 hT) (p1gbCover D In h322 hT)) rfl _
      (dbarFunctor_mem_fredholm (p1gb_crProps D In h322 hT hc k' δ')).1) :
    Index_4_6 o 6 :=
  mb_index_4_6 (HC) hT.choose (HG) (HS) hT.choose_spec.1 (p1gbLabel D) g hT.choose_spec.2
    hc.hz0 hc.hz1 k' δ' (p1g2TF D) (p1g2LF D) hc.h47 hc.hch hc.hfi o ho

end Bundle

/-! ## 4. Theorem 1.12 with the bundle inputs from the charts -/

section Final

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  {F : P1GIdx nN nT nC → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {B : ∀ i, GwIsoBunData (p1gbΨ D In h322 i).toUniformizer (F i)}
  {g : ∀ i x, (B i).rep.L x} (hT : P1GBTrans D In h322 B g) (hc : P1GBChartCR D In h322 B g)
  (k' : ℕ) (δ' : ℝ)

local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT hc k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT hc k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "CR" => p1gb_crProps D In h322 hT hc k' δ'

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
the polyfold of the family `D` with the transition inputs `In` and Theorem 3.22, and the strong
bundle `W → Z`, the fibre representation, `CRProps` and the index `6` built from the data on the
charts (`P1GBChartCR`) and the bundle transitions (`P1GBTrans`).  The remaining inputs are Gromov
compactness, the orientation `o` of the canonical representative, the sc-smoothness of `ev`,
transversality and general position, and the family `obj` with `P1SmFamily`, `P1SolCover`,
`P1OrCarried`. -/
theorem memoir_theorem_1_12_p1_of_bun (τD : P1DiscData)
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
  memoir_theorem_1_12_p1_of_transitions2 D In h322 τD (CR) hcs o ho
    (p1gb_index_4_6 D In h322 hT hc k' δ' o ho) hev htr hgp obj ha hb hcar

end Final

end GWMemoir
