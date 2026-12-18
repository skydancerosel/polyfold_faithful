import GWMemoir.P1BunG1
import GWMemoir.P1BunSm
import GWMemoir.P1Reg

/-!
# The data on the smooth chart of the family `P1GData2`, and the bundle inputs for the smooth
chart alone

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98),
Propositions 4.7, 4.23, 4.25 (pp. 102–121), Theorem 4.6 (p. 101) and Theorem 1.12 (p. 9), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])` on the chart family `P1GData2` of `GWMemoir.P1Glob2Data`, with the
construction of `GWMemoir.P1BunG1`.

On the smooth chart `Ψ_sm` (`O_sm = Conf₃(S²) × (H₀ ∩ B_r)`, `r = D.rSm`) the bundle data is the
trivial bundle `O_sm × F₀` (`p1BunData_sm`, `F₀` the `(0,1)`-forms of class `(2, δ₀)` along
`u = id`) and the section is `(p, ξ) ↦ s2F ξ` (`p1G_sm`), as in `GWMemoir.P1BunSm`.

## Main results

* `p1gbBsm`, `p1gbGsm`: the data on `Ψ_sm`; **`p1gb_h47_sm`**, **`p1gb_hch_sm`**,
  **`p1gb_hfi_sm`**: Proposition 4.7, `ChartProps` and the filling index `6` at every smooth
  point; **`p1gb_hz0_sm`**, **`p1gb_hz1_sm`**: the zeros of the section are the holomorphic
  objects (the second direction with no regularity hypothesis: the continuity of
  `Γ⁻¹ ∂̄ ex_id(η)` is `GWMemoir.p1_isContForm_s2Fu`).
* For the family with the smooth chart alone (`P1GData2 0 0 0`): `p1gb0F`, `p1gb0B`, `p1gb0G`,
  **`p1gb0_chartCR`** (`P1GBChartCR`), **`p1gb0_coords`** (`P1GBCoords`, the identity
  coordinates), **`p1gb0_trans`** (`P1GBTrans`): all bundle inputs of Theorem 1.12 are built with
  no hypothesis, **`memoir_theorem_1_12_p1_sm_bun`**; **`p1gb0_exists_bundle`**: a family with its
  transition inputs, `P1G2Proper`, Theorem 3.22, and the strong bundle, the fibre representation
  and `CRProps` built from the charts.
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

/-! ## 1. The smooth chart -/

section Sm

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- The fibre space `F₀` of the smooth chart. -/
abbrev p1gbFsm : Type 1 := p1BunF_sm D.hAs D.δs D.h0s D.hmonos

/-- **The bundle data on `Ψ_sm`**: the trivial bundle `O_sm × F₀`. -/
abbrev p1gbBsm : GwIsoBunData (p1gbΨ D In h322 .sm).toUniformizer (p1gbFsm D) :=
  p1BunData_sm D.hAs D.δs D.h0s D.hmonos _

/-- **The Cauchy–Riemann section on `Ψ_sm`**: `(p, ξ) ↦ s2F ξ`. -/
def p1gbGsm (x : (p1gbΨ D In h322 .sm).O) : (p1gbBsm D In h322).rep.L x :=
  p1G_sm D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d x

/-- **Memoir Proposition 4.7 on `Ψ_sm`** (p. 102). -/
theorem p1gb_h47_sm :
    Prop_4_7_section (p1gbBsm D In h322).B
      fun z => (p1gbBsm D In h322).lift z (p1gbGsm D In h322 z) :=
  p1_h47_sm D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_le D.d D.hδs D.rSm_le_reg

/-- **Memoir Propositions 4.7, 4.23, 4.25 on `Ψ_sm`** at every smooth point. -/
theorem p1gb_hch_sm : ∀ x ∈ (p1gbΨ D In h322 .sm).P.smoothSet,
    ChartProps (B := (p1gbBsm D In h322).B)
      (fun z => (p1gbBsm D In h322).lift z (p1gbGsm D In h322 z)) x :=
  p1_hch_sm D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_le D.d D.hδs D.rSm_le_reg

/-- **The filling index on `Ψ_sm` is `6`** at every smooth point (Theorem 4.6). -/
theorem p1gb_hfi_sm : ∀ x ∈ (p1gbΨ D In h322 .sm).P.smoothSet,
    Index46FFillerIndex (p1gbBsm D In h322).B
      (fun z => (p1gbBsm D In h322).lift z (p1gbGsm D In h322 z)) x 6 :=
  p1_hfi_sm D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_le D.d D.hδs D.rSm_le_reg

/-- **The section vanishes at the holomorphic objects of `Ψ_sm`.** -/
theorem p1gb_hz0_sm (x : (p1gbΨ D In h322 .sm).O)
    (h : ((p1gbLabel D).obj ((p1gbΨ D In h322 .sm).obj x)).dbar jStd = 0) :
    p1gbGsm D In h322 x = 0 :=
  p1_hz0_sm_chart D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_le D.d D.rSm_le_reg x h

/-- **The objects of `Ψ_sm` where the section vanishes are holomorphic**, with no regularity
hypothesis. -/
theorem p1gb_hz1_sm (x : (p1gbΨ D In h322 .sm).O) (hg : p1gbGsm D In h322 x = 0) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 .sm).obj x)).dbar jStd = 0 := by
  obtain ⟨hc, hrep⟩ := p1H0Sec_spec D.hAs D.δs D.h0s D.hmonos x.2.down.1.1
  have hξ : ‖x.2.down.1.1.1‖ < s2Rad jStd D.As :=
    lt_of_lt_of_le (lt_of_lt_of_le (mem_ball_zero_iff.1 x.2.down.2) D.rSm_le_reg)
      (s2RegRad_le_rad D.As)
  exact p1_hz1_sm_chart D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_le D.d D.rSm_le_reg x hg
    (p1_isContForm_s2Fu jStd D.hAs hc hrep hξ)

end Sm

/-! ## 2. The smooth chart alone -/

section Nil

variable (D : P1GData2 0 0 0) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- The fibre spaces of the family with the smooth chart alone. -/
abbrev p1gb0F : P1GIdx 0 0 0 → Type 1 := fun _ => p1gbFsm D

/-- **The bundle data** of the family with the smooth chart alone. -/
def p1gb0B : ∀ i, GwIsoBunData (p1gbΨ D In h322 i).toUniformizer (p1gb0F D i)
  | .sm => p1gbBsm D In h322
  | .N _ j => j.elim0
  | .T j => j.elim0
  | .C _ j => j.elim0

/-- **The Cauchy–Riemann section** of the family with the smooth chart alone. -/
def p1gb0G : ∀ i x, (p1gb0B D In h322 i).rep.L x
  | .sm, x => p1gbGsm D In h322 x
  | .N _ j, _ => j.elim0
  | .T j, _ => j.elim0
  | .C _ j, _ => j.elim0

/-- **`P1GBChartCR` for the smooth chart alone**: Propositions 4.7, 4.23, 4.25, the index `6`
and the zeros. -/
theorem p1gb0_chartCR : P1GBChartCR D In h322 (p1gb0B D In h322) (p1gb0G D In h322) where
  h47
    | .sm => p1gb_h47_sm D In h322
    | .N _ j => j.elim0
    | .T j => j.elim0
    | .C _ j => j.elim0
  hch
    | .sm => p1gb_hch_sm D In h322
    | .N _ j => j.elim0
    | .T j => j.elim0
    | .C _ j => j.elim0
  hfi
    | .sm => p1gb_hfi_sm D In h322
    | .N _ j => j.elim0
    | .T j => j.elim0
    | .C _ j => j.elim0
  hz0
    | .sm => p1gb_hz0_sm D In h322
    | .N _ j => j.elim0
    | .T j => j.elim0
    | .C _ j => j.elim0
  hz1
    | .sm => fun x hg _ => p1gb_hz1_sm D In h322 x hg
    | .N _ j => j.elim0
    | .T j => j.elim0
    | .C _ j => j.elim0

/-- The coordinates `L(x) = F₀ → F₀` on the smooth chart alone. -/
def p1gb0E : ∀ i (x : (p1gbΨ D In h322 i).O), (p1gb0B D In h322 i).rep.L x →L[ℝ] p1gbFsm D
  | .sm, x => ((p1gb0B D In h322 .sm).rep.L x).subtypeL
  | .N _ j, _ => j.elim0
  | .T j, _ => j.elim0
  | .C _ j, _ => j.elim0

/-- The inverse coordinates on the smooth chart alone. -/
def p1gb0R : ∀ i (x : (p1gbΨ D In h322 i).O), p1gbFsm D →L[ℝ] (p1gb0B D In h322 i).rep.L x
  | .sm, x => (ContinuousLinearMap.id ℝ _).codRestrict ((p1gb0B D In h322 .sm).rep.L x)
      fun _ => Submodule.mem_top
  | .N _ j, _ => j.elim0
  | .T j, _ => j.elim0
  | .C _ j, _ => j.elim0

/-- **`P1GBCoords` for the smooth chart alone**: the identity coordinates; isomorphic objects of
`Ψ_sm` are equal (trivial group). -/
theorem p1gb0_coords : P1GBCoords D In h322 (p1gb0B D In h322) (p1gb0G D In h322) := by
  have hG := p1gb_hG D In h322
  have hre : ∀ i x v, p1gb0R D In h322 i x (p1gb0E D In h322 i x v) = v := by
    rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x v
    · rfl
    all_goals exact j.elim0
  have hproj : ∀ i x j y, MBRel (p1gbΨ D In h322) i x j y → ∀ v,
      p1gb0E D In h322 j y (p1gb0R D In h322 j y (p1gb0E D In h322 i x v)) =
        p1gb0E D In h322 i x v := by
    rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x (_ | ⟨_, j'⟩ | j' | ⟨_, j'⟩) y _ v
    all_goals first | rfl | exact j.elim0 | exact j'.elim0
  refine ⟨p1gbFsm D, inferInstance, inferInstance, p1gb0E D In h322, p1gb0R D In h322, hre,
    hproj, ?_, ?_⟩
  · rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x (_ | ⟨_, j'⟩ | j' | ⟨_, j'⟩) y h
    all_goals first | exact j.elim0 | exact j'.elim0 | skip
    obtain rfl := mb_eq_of_rel (hG .sm) h
    rfl
  · rintro i j x y -
    rcases i with _ | ⟨_, i⟩ | i | ⟨_, i⟩
    all_goals first | exact i.elim0 | skip
    rcases j with _ | ⟨_, j⟩ | j | ⟨_, j⟩
    all_goals first | exact j.elim0 | skip
    exact MBCoordData.refl hre .sm x

/-- **`P1GBTrans` for the smooth chart alone.** -/
theorem p1gb0_trans : P1GBTrans D In h322 (p1gb0B D In h322) (p1gb0G D In h322) :=
  p1gb_trans_of_coords D In h322 _ _ (p1gb0_coords D In h322)

variable (k' : ℕ) (δ' : ℝ)

local notation "T0" => p1gb0_trans D In h322
local notation "C0" => p1gb0_chartCR D In h322
local notation "FB" => p1gbFb D In h322 (T0)
local notation "H39" => p1gb_proposition_3_39 D In h322 (T0)
local notation "IV" => p1gbFibRep D In h322 (T0) (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 (T0) (C0) k' δ'
local notation "CV" => p1gbCover D In h322 (T0)
local notation "CR" => p1gb_crProps D In h322 (T0) (C0) k' δ'

/-- **Memoir Theorem 1.12 on the family with the smooth chart alone, with the bundle built**:
the strong bundle `W → Z` (`p1gbV`, `p1gbFb`, Proposition 3.39), the label, the fibre
representation, `DbarInDom`, the covering family, `CRProps` and the index `6` are constructed
with no hypothesis; the remaining inputs are those of `memoir_theorem_1_12_p1_of_bun`. -/
theorem memoir_theorem_1_12_p1_sm_bun (τD : P1DiscData)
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
  memoir_theorem_1_12_p1_of_bun D In h322 (T0) (C0) k' δ' τD hcs o ho hev htr hgp obj ha hb hcar

end Nil

/-- **The bundle inputs of Theorem 1.12 exist for a family of charts**: a family `P1GData2 0 0 0`
with its transition inputs and `P1G2Proper` (hence Theorem 3.22), bundle data and a section on
its charts with `P1GBChartCR` and `P1GBTrans`; so the strong bundle (`p1gbV`, `p1gbFb`,
Proposition 3.39, `p1gbCover`), the fibre representation with `DbarInDom` and `CRProps` are all
defined for it. -/
theorem p1gb0_exists_bundle :
    ∃ (D : P1GData2 0 0 0) (In : P1G2TransIn D) (P : P1G2Proper D),
      ∃ (B : ∀ i, GwIsoBunData (p1gbΨ D In (p1g2_theorem_3_22 D In P) i).toUniformizer
          (p1gb0F D i))
        (g : ∀ i x, (B i).rep.L x),
        P1GBTrans D In (p1g2_theorem_3_22 D In P) B g ∧
          P1GBChartCR D In (p1g2_theorem_3_22 D In P) B g := by
  obtain ⟨D⟩ := p1g2Data_const 0 0 0
  let In := p1g2_transIn_of_le D (Nat.zero_le _) (Nat.zero_le _)
  let P := p1g2_proper_nil D
  exact ⟨D, In, P, p1gb0B D In _, p1gb0G D In _, p1gb0_trans D In _, p1gb0_chartCR D In _⟩

end GWMemoir
