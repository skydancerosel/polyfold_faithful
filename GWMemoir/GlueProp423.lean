import GWMemoir.GlueProp423Comp
import GWMemoir.GlueFilled

/-!
# Propositions 4.7, 4.11, 4.23, 4.25 and 4.8 near the nodal constant map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.8 (p. 104), 4.11 (p. 106), 4.23 (p. 118), 4.25 (p. 121), at the constant map `u ≡ q` from two
spheres joined at a node (`twoSpheres`), in the coordinates `(a, η) ∈ {|a| < a₀} ⊂ ℂ ⊕ E` of
the gluing (`V = {0}`, `Σ = ∅`).

## The filled section

`glueFam a` is `filledOp a = hatScale a ∘ (D + K_a)` (`GWMemoir.GlueFilled`) for
`0 < |a| < a₀`, and `D` otherwise; `fGlue (a, η) = glueFam a η` (`fGlue_of_ne`, `fGlue_zero`).
At `a = 0` it is `D` itself: the glued surface is the nodal one, `β_0' = 0` so `K_0 = 0`, and
`π̂_0 = id` (`piHatSc_zero`, Memoir p. 51) so `hatScale 0 = 1 + (1 - π̂_0) = 1`.  This is how the
design reads `filledOp` at `a = 0`; `GWMemoir.GlueFilled` defines it for `a ≠ 0` only.

## Named propositions

* `GlueKScSmooth`: the `β_a'` terms `K_a` of the filled section are sc-smooth in `(a, η)` on
  `{|a| < a₀}` (with `K_0 = 0`), and on `0 < |a| < a₀` the map `(a, η) ↦ K_a η` is sc⁰ into the
  shifted fibre `F¹` (`K_a` is sc⁺, continuously in `a ≠ 0`).
* `GlueThetaScSmooth`: `(a, ξ) ↦ (1 - π̂_a) ξ` on the node pair (`hatScale a ξ - ξ`) is
  sc-smooth on `{|a| < a₀} ⊂ ℂ ⊕ F`.  It is the form of `MemoirTheorem250Two` (Theorem 2.50(2))
  on the fibre of the section; `glueTheta_of_memoirTheorem250Two` (`GWMemoir.GlueThetaReduction`) relates the two.
* `GlueCompactZero`: bullet (3) of Proposition 4.23 at the nodal parameter `a₀ = 0`, in the form
  of the family: along `a_j → 0`, `filledOp a_j h_j = y_j + z_j` with `h_j` bounded in `E_m`,
  `y_j → 0` in `F_m`, `z_j` bounded in `F_{m+1}` gives a convergent subsequence of `h_j`.  The
  memoir derives it from Proposition 5.5 (pp. 152–159; with `J` constant Lemma 5.6 is not needed).

## What is proved

* **`memoir_proposition_4_11_glue`**: `GlueKScSmooth` and `GlueThetaScSmooth` give the
  sc-smoothness of the hat gluing part `(a, η) ↦ D η + K_a η` and of the hat anti-gluing part
  `(a, η) ↦ (1 - π̂_a)(D η + K_a η)`; `isScSmooth_fGlue`: hence `hf`.
* `glueFam_isScFredholm`: every `glueFam a`, `|a| < a₀`, is sc-Fredholm of index `dim E`.
* **`memoir_proposition_4_23_glue`** (`A = ℂ × 0`, `H = 0 × E`): bullets (1), (2) from `hf`
  alone; bullet (3) at `a₀ ≠ 0` from the bounds on `hatScale a⁻¹` and `K_a : E_m → F_{m+1}`
  near `a₀`, which `GlueKScSmooth` and `GlueThetaScSmooth` give (`glueCompactAt_of_ne`); at
  `a₀ = 0` from `GlueCompactZero`.
* `memoir_proposition_4_7_glue`, `memoir_proposition_4_25_glue` from `hf`.
* **`memoir_proposition_4_8_glue`**: Proposition 4.8 in `(a, η)`, from `GlueKScSmooth`,
  `GlueThetaScSmooth` and `GlueCompactZero`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold

section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN J hsm G δ h0 hmono hA hδ hδ0 hG

/-! ## 1. The family and the filled section -/

/-- `0 < |a| < a₀`. -/
def GlueSmall (a : ℂ) : Prop := a ≠ 0 ∧ ‖a‖ < glA0 hG

open scoped Classical in
/-- **The family `a ↦ T_a`**: `filledOp a` for `0 < |a| < a₀`, `D` otherwise. -/
def glueFam (a : ℂ) : ScOperator SE SF :=
  if h : GlueSmall hG a then filledOp J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2 else DD

/-- **The filled section** `fGlue (a, η) = T_a η` on `U = {|a| < a₀} ⊂ ℂ ⊕ secScN`. -/
def fGlue : (linFamDom SE) 0 → SF 0 := linFamMap (glueFam J hsm G δ h0 hmono hA hδ hδ0 hG)

/-- `U = {|a| < a₀}`. -/
abbrev glueU : Set ((linFamDom SE) 0) := linFamU SE (glA0 hG)

lemma glueFam_of {a : ℂ} (h : GlueSmall hG a) :
    glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a = filledOp J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2 :=
  dif_pos h

lemma glueFam_of_not {a : ℂ} (h : ¬ GlueSmall hG a) : glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a = DD :=
  dif_neg h

lemma fGlue_of_ne {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG) (η : SE 0) :
    fGlue J hsm G δ h0 hmono hA hδ hδ0 hG (a, η) = filledOp J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 0 η := by
  rw [fGlue, linFamMap, glueFam_of J hsm G δ h0 hmono hA hδ hδ0 hG ⟨ha, ha0⟩]

/-- **At `a = 0` the filled section is `D`.** -/
lemma fGlue_zero (η : SE 0) : fGlue J hsm G δ h0 hmono hA hδ hδ0 hG (0, η) = DD 0 η := by
  rw [fGlue, linFamMap, glueFam_of_not J hsm G δ h0 hmono hA hδ hδ0 hG fun h => h.1 rfl]

/-- **Every `T_a`, `|a| < a₀`, is sc-Fredholm of index `dim E`** (`filledOp_isScFredholm`,
`crScN_isScFredholm`, `scIndex_crScN`). -/
theorem glueFam_isScFredholm (a : ℂ) :
    IsScFredholm (glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a) ∧
      scIndex (glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a) = Module.finrank ℝ E := by
  by_cases h : GlueSmall hG a
  · rw [glueFam_of J hsm G δ h0 hmono hA hδ hδ0 hG h]
    obtain ⟨h1, h2, -⟩ := filledOp_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2
    exact ⟨h1, h2⟩
  · rw [glueFam_of_not J hsm G δ h0 hmono hA hδ hδ0 hG h]
    exact ⟨crScN_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG, scIndex_crScN J hsm G δ h0 hmono hA hδ hδ0 hG⟩

/-! ## 2. The `β_a'` terms and the hat anti-gluing part -/

open scoped Classical in
/-- `(a, η) ↦ K_a η` into `F¹` (`0` unless `0 < |a| < a₀`). -/
def glueKMap (p : (linFamDom SE) 0) : SF 1 :=
  if h : GlueSmall hG p.1 then glueK J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2 0 p.2 else 0

/-- `(a, η) ↦ K_a η` into `F`. -/
def glueKBase (p : (linFamDom SE) 0) : SF 0 := (SF).incl 0 (glueKMap J hsm G δ h0 hmono hA hδ hδ0 hG p)

open scoped Classical in
/-- `(a, ξ) ↦ (1 - π̂_a) ξ = hatScale a ξ - ξ` on the fibre (`0` unless `0 < |a| < a₀`). -/
def glueThetaMap (p : (linFamDom SF) 0) : SF 0 :=
  if h : GlueSmall hG p.1 then hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2 0 p.2 - p.2 else 0

/-- **The `β_a'` terms are sc-smooth in `(a, η)`** (the input of Proposition 4.11 beyond
Theorem 2.50(2)): `(a, η) ↦ K_a η` is sc-smooth `{|a| < a₀} → F`, and sc⁰ into `F¹` on
`0 < |a| < a₀`. -/
def GlueKScSmooth : Prop :=
  IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (glueKBase J hsm G δ h0 hmono hA hδ hδ0 hG) ∧
    IsSc0 (linFamDom SE) (SF).shift {p | GlueSmall hG p.1} (glueKMap J hsm G δ h0 hmono hA hδ hδ0 hG)

/-- **`(a, ξ) ↦ (1 - π̂_a) ξ` is sc-smooth** on `{|a| < a₀} ⊂ ℂ ⊕ F` (Theorem 2.50(2) on the
node pair of the fibre). -/
def GlueThetaScSmooth : Prop :=
  IsScSmooth (linFamU SF (glA0 hG)) (glueThetaMap J hsm G δ h0 hmono hA hδ hδ0 hG)

/-- The hat gluing part `Ξ(a, η) = D η + K_a η`. -/
def glueXi (p : (linFamDom SE) 0) : SF 0 := DD 0 p.2 + glueKBase J hsm G δ h0 hmono hA hδ hδ0 hG p

/-- `(a, η) ↦ (a, Ξ(a, η))`. -/
def gluePair (p : (linFamDom SE) 0) : (linFamDom SF) 0 := (p.1, glueXi J hsm G δ h0 hmono hA hδ hδ0 hG p)

/-- `fGlue = Ξ + (1 - π̂_a) Ξ`. -/
lemma fGlue_eq (p : (linFamDom SE) 0) :
    fGlue J hsm G δ h0 hmono hA hδ hδ0 hG p = glueXi J hsm G δ h0 hmono hA hδ hδ0 hG p +
      glueThetaMap J hsm G δ h0 hmono hA hδ hδ0 hG (gluePair J hsm G δ h0 hmono hA hδ hδ0 hG p) := by
  by_cases h : GlueSmall hG p.1
  · rw [fGlue, linFamMap, glueFam_of J hsm G δ h0 hmono hA hδ hδ0 hG h, glueThetaMap,
      dif_pos (show GlueSmall hG (gluePair J hsm G δ h0 hmono hA hδ hδ0 hG p).1 from h)]
    simp only [gluePair, glueXi, glueKBase, glueKMap, dif_pos h]
    exact (add_sub_cancel _ _).symm
  · rw [fGlue, linFamMap, glueFam_of_not J hsm G δ h0 hmono hA hδ hδ0 hG h, glueThetaMap,
      dif_neg (show ¬ GlueSmall hG (gluePair J hsm G δ h0 hmono hA hδ hδ0 hG p).1 from h), add_zero,
      glueXi, glueKBase, glueKMap, dif_neg h, map_zero, add_zero]

lemma isScDomain_linFamU {X : ScBanach} {r : ℝ} : IsScDomain (linFamDom X) (linFamU X r) :=
  (relOpen_of_isOpen isOpen_linFamU).isScDomain

/-- **Memoir Proposition 4.11, p. 106, at the nodal constant map**: the hat gluing part
`(a, η) ↦ D η + K_a η` and the hat anti-gluing part `(a, η) ↦ (1 - π̂_a)(D η + K_a η)` of the
filled section are sc-smooth on `{|a| < a₀} ⊂ ℂ ⊕ E` (the memoir's `D_s^a`, `D_t^a` and
`C_s^a`, `C_t^a`, applied to `h`). -/
theorem memoir_proposition_4_11_glue (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hΘ : GlueThetaScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG) :
    IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (glueXi J hsm G δ h0 hmono hA hδ hδ0 hG) ∧
      IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG)
        (glueThetaMap J hsm G δ h0 hmono hA hδ hδ0 hG ∘ gluePair J hsm G δ h0 hmono hA hδ hδ0 hG) := by
  have hU : IsScDomain (linFamDom SE) (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) := isScDomain_linFamU
  have hD : IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) fun p : (linFamDom SE) 0 => DD 0 p.2 :=
    ((DD).comp ((ScBanach.const ℂ).prodSndOp SE)).isScSmooth hU
  have hXi : IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (glueXi J hsm G δ h0 hmono hA hδ hδ0 hG) :=
    hD.add hU hK.1
  have hfst : IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) fun p : (linFamDom SE) 0 => p.1 :=
    ((ScBanach.const ℂ).prodFstOp SE).isScSmooth hU
  have hP : IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (gluePair J hsm G δ h0 hmono hA hδ hδ0 hG) :=
    hfst.scPair hU hXi
  exact ⟨hXi, hΘ.comp hU isScDomain_linFamU hP fun p hp => hp⟩

/-- **The filled section is sc-smooth** (the hypothesis `hf` of Propositions 4.23 and 4.8). -/
theorem isScSmooth_fGlue (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hΘ : GlueThetaScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG) :
    IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG) := by
  obtain ⟨h1, h2⟩ := memoir_proposition_4_11_glue J hsm G δ h0 hmono hA hδ hδ0 hG hK hΘ
  exact (h1.add isScDomain_linFamU h2).congr isScDomain_linFamU fun p _ =>
    (fGlue_eq J hsm G δ h0 hmono hA hδ hδ0 hG p).symm

/-! ## 3. Bounds near a parameter `a₀ ≠ 0` -/

/-- `hatScale a⁻¹ = 1 - ½(1 - π̂_a) = (3/2) - ½ hatScale a`. -/
lemma hatScale_symm_apply {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG) (m : ℕ) (y : SF m) :
    ((hatScale J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0) m).symm y =
      (3 / 2 : ℝ) • y - (1 / 2 : ℝ) • (hatScale J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0) m y := by
  apply Subtype.ext
  change y.1 + (-(1 / 2) : ℝ) • glTheta δ h0 hmono Neck.isCutoff_stdCutoff (Neck.glLength a) (Neck.glTwist a)
      (glNodeX A) (glNodeY A) m y.1 =
    (3 / 2 : ℝ) • y.1 - (1 / 2 : ℝ) • (y.1 + (1 : ℝ) • glTheta δ h0 hmono Neck.isCutoff_stdCutoff
      (Neck.glLength a) (Neck.glTwist a) (glNodeX A) (glNodeY A) m y.1)
  module

open scoped Classical in
/-- `1 - π̂_a` on level `m` (`0` unless `0 < |a| < a₀`). -/
def glueThetaLvl (m : ℕ) (a : ℂ) : SF m →L[ℝ] SF m :=
  if h : GlueSmall hG a then
    ((hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2 m : SF m →L[ℝ] SF m) - ContinuousLinearMap.id ℝ _)
  else 0

open scoped Classical in
/-- `K_a : E_m → F_{m+1}` (`0` unless `0 < |a| < a₀`). -/
def glueKLvl (m : ℕ) (a : ℂ) : SE m →L[ℝ] SF (m + 1) :=
  if h : GlueSmall hG a then glueK J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2 m else 0

lemma levelMap_glueThetaMap (m : ℕ) (p : (linFamDom SF) m) :
    levelMap (glueThetaMap J hsm G δ h0 hmono hA hδ hδ0 hG) m p =
      glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG m p.1 p.2 := by
  refine levelMap_eq_of_toBase_eq ?_
  rw [linFamDom_toBase]
  unfold glueThetaLvl glueThetaMap
  by_cases h : GlueSmall hG p.1
  · rw [dif_pos h, dif_pos h, sub_apply, map_sub]
    change (SF).toBase m ((hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2) m p.2) - _ = _
    rw [ScIso.toBase_comm]; rfl
  · rw [dif_neg h, dif_neg h, zero_apply, map_zero]

lemma levelMap_glueKMap (m : ℕ) (p : (linFamDom SE) m) :
    levelMap (F := (SF).shift) (glueKMap J hsm G δ h0 hmono hA hδ hδ0 hG) m p =
      glueKLvl J hsm G δ h0 hmono hA hδ hδ0 hG m p.1 p.2 := by
  refine levelMap_eq_of_toBase_eq ?_
  rw [linFamDom_toBase]
  unfold glueKLvl glueKMap
  by_cases h : GlueSmall hG p.1
  · rw [dif_pos h, dif_pos h, ScOperator.toBase_comm]
  · rw [dif_neg h, dif_neg h, zero_apply, map_zero]

lemma isOpen_glueSmall : IsOpen {p : (linFamDom SE) 0 | GlueSmall hG p.1} :=
  (isOpen_ne.preimage continuous_fst).inter (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)

/-- **`1 - π̂_a` is bounded on level `m` near `a₀`** (`GlueThetaScSmooth`). -/
theorem glueThetaLvl_bound (hΘ : GlueThetaScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG) (m : ℕ) {a₀ : ℂ}
    (ha0 : ‖a₀‖ < glA0 hG) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ a in 𝓝 a₀, ‖glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a‖ ≤ C := by
  have hc := (hΘ.isSck 0).continuousOn m
  have hmem : ((a₀, 0) : (linFamDom SF) m) ∈ (linFamDom SF).lvlSet (linFamU SF (glA0 hG)) m :=
    mem_lvlSet_linFamU.2 ha0
  have hca := hc.continuousAt ((ScBanach.isOpen_lvlSet _ isOpen_linFamU m).mem_nhds hmem)
  refine eventually_opNorm_le_of_continuousAt (glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG m) ?_
  have e : (fun p : ℂ × SF m => glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG m p.1 p.2) =
      levelMap (glueThetaMap J hsm G δ h0 hmono hA hδ hδ0 hG) m :=
    funext fun p => (levelMap_glueThetaMap J hsm G δ h0 hmono hA hδ hδ0 hG m p).symm
  rw [e]; exact hca

/-- **`K_a : E_m → F_{m+1}` is bounded near `a₀ ≠ 0`** (`GlueKScSmooth`). -/
theorem glueKLvl_bound (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG) (m : ℕ) {a₀ : ℂ}
    (ha : GlueSmall hG a₀) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ a in 𝓝 a₀, ‖glueKLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a‖ ≤ C := by
  have hc := hK.2.continuousOn m
  have hmem : ((a₀, 0) : (linFamDom SE) m) ∈
      (linFamDom SE).lvlSet {p : (linFamDom SE) 0 | GlueSmall hG p.1} m := by
    rw [ScBanach.mem_lvlSet, linFamDom_toBase]; exact ha
  have hca := hc.continuousAt
    ((ScBanach.isOpen_lvlSet _ (isOpen_glueSmall J hsm G δ h0 hmono hA hδ hδ0 hG) m).mem_nhds hmem)
  refine eventually_opNorm_le_of_continuousAt (glueKLvl J hsm G δ h0 hmono hA hδ hδ0 hG m) ?_
  have e : (fun p : ℂ × SE m => glueKLvl J hsm G δ h0 hmono hA hδ hδ0 hG m p.1 p.2) =
      levelMap (F := (SF).shift) (glueKMap J hsm G δ h0 hmono hA hδ hδ0 hG) m :=
    funext fun p => (levelMap_glueKMap J hsm G δ h0 hmono hA hδ hδ0 hG m p).symm
  rw [e]; exact hca

/-- `‖hatScale a⁻¹‖ ≤ 2 + C` on level `m` when `‖1 - π̂_a‖ ≤ C` there. -/
lemma norm_hatScale_symm_le {a : ℂ} (h : GlueSmall hG a) (m : ℕ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ‖glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a‖ ≤ C) :
    ‖(((hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2) m).symm : SF m →L[ℝ] SF m)‖ ≤ 2 + C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have hS : (hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2) m y =
      glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a y + y := by
    rw [glueThetaLvl, dif_pos h]; simp
  have hT : ‖glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a y‖ ≤ C * ‖y‖ :=
    (ContinuousLinearMap.le_opNorm _ y).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  rw [ContinuousLinearEquiv.coe_coe, hatScale_symm_apply, hS]
  calc ‖(3 / 2 : ℝ) • y - (1 / 2 : ℝ) • (glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a y + y)‖
      = ‖y - (1 / 2 : ℝ) • glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a y‖ := by
        congr 1; module
    _ ≤ ‖y‖ + (1 / 2 : ℝ) * ‖glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a y‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ ≤ (2 + C) * ‖y‖ := by nlinarith [norm_nonneg y]

/-- **Bullet (3) of Proposition 4.23 at a parameter `a₀ ≠ 0`**: along `a_j → a₀`, the bounds on
`hatScale a_j⁻¹` (levels `m`, `m + 1`) and on `K_{a_j} : E_m → F_{m+1}` reduce the compactness to
that of `D` (`exists_subseq_of_bounds`). -/
theorem glueCompactAt_of_ne (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hΘ : GlueThetaScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG) {a₀ : ℂ} (ha : a₀ ≠ 0)
    (ha0 : ‖a₀‖ < glA0 hG) :
    LinFamCompactAt (glueFam J hsm G δ h0 hmono hA hδ hδ0 hG) (glA0 hG) a₀ := by
  intro m a h y z har hat hhb hT hy hz
  obtain ⟨C1, hC1, hev1⟩ := glueThetaLvl_bound J hsm G δ h0 hmono hA hδ hδ0 hG hΘ m ha0
  obtain ⟨C2, hC2, hev2⟩ := glueThetaLvl_bound J hsm G δ h0 hmono hA hδ hδ0 hG hΘ (m + 1) ha0
  obtain ⟨C3, hC3, hev3⟩ := glueKLvl_bound J hsm G δ h0 hmono hA hδ hδ0 hG hK m ⟨ha, ha0⟩
  have hall := (hat.eventually hev1).and ((hat.eventually hev2).and
    ((hat.eventually hev3).and (hat.eventually_ne ha)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  have hs : ∀ j, GlueSmall hG (a (j + N)) := fun j => ⟨(hN (j + N) (by omega)).2.2.2, har _⟩
  apply exists_subseq_of_shift N
  set C := max (2 + C1) (max (2 + C2) C3)
  refine exists_subseq_of_bounds (crScN_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG)
    (fun j => hatScale J hsm G δ h0 hmono hA hδ hδ0 hG (hs j).1 (hs j).2)
    (fun j => glueK J hsm G δ h0 hmono hA hδ hδ0 hG (hs j).1 (hs j).2) (C := C)
    (h := fun j => h (j + N)) (y := fun j => y (j + N)) (z := fun j => z (j + N))
    (fun j => ?_) (fun j => ?_) (fun j => ?_) ?_ (fun j => ?_) ((tendsto_add_atTop_iff_nat N).2 hy) ?_
  · exact (norm_hatScale_symm_le J hsm G δ h0 hmono hA hδ hδ0 hG (hs j) m hC1
      (hN (j + N) (by omega)).1).trans (le_max_left _ _)
  · exact (norm_hatScale_symm_le J hsm G δ h0 hmono hA hδ hδ0 hG (hs j) (m + 1) hC2
      (hN (j + N) (by omega)).2.1).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have := (hN (j + N) (by omega)).2.2.1
    rw [glueKLvl, dif_pos (hs j)] at this
    exact this.trans ((le_max_right _ _).trans (le_max_right _ _))
  · obtain ⟨M, hM⟩ := hhb; exact ⟨M, fun j => hM _⟩
  · have := hT (j + N)
    rw [glueFam_of J hsm G δ h0 hmono hA hδ hδ0 hG (hs j)] at this
    exact this
  · obtain ⟨M, hM⟩ := hz; exact ⟨M, fun j => hM _⟩

/-- **Bullet (3) of Proposition 4.23 at the nodal parameter `a₀ = 0`**, for the filled operators:
along `a_j → 0` in `{|a| < a₀}`, a bounded sequence `h_j` in `E_m` with
`T_{a_j} h_j = y_j + z_j`, `y_j → 0` in `F_m` and `z_j` bounded in `F_{m+1}` has a convergent
subsequence in `E_m`.  The memoir obtains it from Proposition 5.5 (pp. 152–159), applied to the
equations (5.36) on the node pair with `J_k = J₀`, together with the classical case on the discs
(pp. 123–129). -/
def GlueCompactZero : Prop := LinFamCompactAt (glueFam J hsm G δ h0 hmono hA hδ hδ0 hG) (glA0 hG) 0

/-- The compactness of the family on the whole disc. -/
theorem glueCompact (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hΘ : GlueThetaScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hZ : GlueCompactZero J hsm G δ h0 hmono hA hδ hδ0 hG) :
    LinFamCompact (glueFam J hsm G δ h0 hmono hA hδ hδ0 hG) (glA0 hG) := fun a₀ ha0 => by
  by_cases ha : a₀ = 0
  · subst ha; exact hZ
  · exact glueCompactAt_of_ne J hsm G δ h0 hmono hA hδ hδ0 hG hK hΘ ha ha0

/-! ## 4. Propositions 4.7, 4.23, 4.25, 4.8 -/

/-- **Memoir Proposition 4.7, p. 102, near the nodal constant map**: `fGlue` is sc-smooth and
regularizing (every `T_a` is sc-Fredholm). -/
theorem memoir_proposition_4_7_glue
    (hf : IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG)) :
    Prop_4_7 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  prop_4_7_linFam hf fun a _ => (glueFam_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG a).1

/-- **Memoir Proposition 4.23, p. 118, near the nodal constant map**, with `A = ℂ × 0`,
`H = 0 × secScN`: (1) at smooth points the linearization is sc-Fredholm of index `dim E + 2`;
(2) `η ↦ fGlue(a, η)` is affine on every level; (3) the compactness property, at `a₀ ≠ 0` from
`GlueKScSmooth` and `GlueThetaScSmooth`, at `a₀ = 0` from `GlueCompactZero`. -/
theorem memoir_proposition_4_23_glue
    (hf : IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG))
    (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hΘ : GlueThetaScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hZ : GlueCompactZero J hsm G δ h0 hmono hA hδ hδ0 hG) :
    Prop_4_23 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG)
      (linFamA SE) (linFamH SE) hf :=
  prop_4_23_linFam hf (fun a _ => (glueFam_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG a).1)
    (fun a _ => (glueFam_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG a).2)
    (glueCompact J hsm G δ h0 hmono hA hδ hδ0 hG hK hΘ hZ)

/-- **Bullet (1) of Proposition 4.23 from `hf` alone**: at every smooth point of `U` the
linearization of `fGlue` is sc-Fredholm of index `dim E + 2`. -/
theorem memoir_proposition_4_23_glue_one
    (hf : IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG))
    {x : (linFamDom SE) 1} (hx : x ∈ (linFamDom SE).lvlSet (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) 1)
    (hs : x ∈ (linFamDom SE).smoothLvl 1) :
    IsScFredholm (derivOpAt hf hx hs) ∧ scIndex (derivOpAt hf hx hs) = Module.finrank ℝ E + 2 := by
  obtain ⟨h1, h2⟩ := glueFam_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG x.1
  obtain ⟨h3, h4⟩ := isScFredholm_derivOpAt_linFam hf hx hs h1
  exact ⟨h3, h4.trans (by rw [h2])⟩

/-- **Memoir Proposition 4.25, p. 121, near the nodal constant map**: `D₃f(a, η) = T_a` does not
depend on `η`. -/
theorem memoir_proposition_4_25_glue
    (hf : IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG)) :
    Prop_4_25 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG)
      (linFamA SE) (linFamH SE) :=
  prop_4_25_linFam hf

/-- **Memoir Proposition 4.8, p. 104, in the coordinates `(a, η)` near the nodal constant map**:
`fGlue` is sc-smooth and `fGlue - fGlue(0)` is conjugated near `0` to a basic germ, given
`GlueKScSmooth`, `GlueThetaScSmooth` (Theorem 2.50(2) on the fibre) and `GlueCompactZero`
(Proposition 5.5). -/
theorem memoir_proposition_4_8_glue (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hΘ : GlueThetaScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hZ : GlueCompactZero J hsm G δ h0 hmono hA hδ hδ0 hG) :
    Prop_4_8 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  prop_4_8_linFam (glA0_pos hG) (isScSmooth_fGlue J hsm G δ h0 hmono hA hδ hδ0 hG hK hΘ)
    (fun a _ => (glueFam_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG a).1)
    (fun a _ => (glueFam_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG a).2)
    (glueCompact J hsm G δ h0 hmono hA hδ hδ0 hG hK hΘ hZ)

end Glue

end GWMemoir
