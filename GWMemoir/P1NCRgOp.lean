import GWMemoir.P1NCRgAbs
import GWMemoir.P1NCOOp
import GWMemoir.P1NCDFill
import GWMemoir.S2LevIdx

/-!
# The operator along the nodal centre is regularizing: the reduction to two local statements

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) and Theorem 1.12 (p. 9), for genus `0`, three marked points, `Q = ℙ¹ = S²`,
`J = jStd`, for the operator `D' = p1ncoD : E_{u₀} → F_{u₀}` along the centre `u₀ = p1NFold` of
the chart of a stratum `D_{ij}` (`GWMemoir.P1NCOOp`).

## The two models

Let `χ₄ = p1ncsChi4` (height transition in `[21/25, 43/50]`) and `χ₃ = p1ncsChi3`
(`[19/25, 39/50]`), so `χ₃ = 1` where `χ₄ ≠ 0`.

* **The main sphere.**  `E₁` the sections along the identity of `S²` for the atlas `B` of the
  discs on the main sphere (`p1ncbAtlas`), `T₁ = ι ∘ D f_{id}(0)` (`GWMemoir.s2LinOp`, sc-Fredholm
  of index `6`, read in the fibre blocks of `B`), `R₁ = p1ncbRS : η ↦ (1 − χ₄) η`,
  `Q₁ = p1ncrQ1 : ξ ↦ (1 − χ₄) ξ` on the disc blocks, `S₁ = p1ncrS1` the transfer of the disc
  blocks back to the blocks of the atlas at `u₀`.
* **The node.**  `T₂ = D = crScN` the operator of the constant map `e₂` (regularizing,
  `GWMemoir.crScN_isRegularizing`), `R₂ = Θ⁻ = χ₄ Γ⁻¹`, `Q₂ = χ₄ Γ⁻¹` on the forms,
  `S₂ = Θ⁺ = χ₃ Γ` (`p1ncrS2`).

The maps `S_i` take values in the block space, which contains `E_{u₀}` (they do not respect the
condition `η(σ) = 0`).

## Main results

* `p1ncr_recompose`: `χ₃ Γ (χ₄ Γ⁻¹ η) + (1 − χ₄) η = η`;
* **`p1ncr_partition`**: `S₁ R₁ + S₂ R₂ = ι` on `E_{u₀}`, `ι` the inclusion in the blocks;
* `p1ncrT1_isRegularizing`, `p1ncrT2_isRegularizing`: the models are regularizing;
* `P1NCRLoc`: the local statement for a model, `e ∈ E_m`, `D' e ∈ F_{m+1}` ⇒
  `T_i R_i e ∈ (F_i)_{m+1}`; **`p1ncr_loc_iff`**: `D'` is regularizing if and only if the
  local statements hold for both models;
* `P1NCRRemainders`: the remainders `T_i R_i − Q_i D'` raise the level; **`p1ncr_isRegularizing`**
  (through `GWMemoir.p1ncr_regularizing_amb`), **`p1ncr_identities`**: then
  `T_i R_i = Q_i D' + K_i` with `K_i` sc⁺ on every level;
* **`p1ncr_onto_iff`**, **`p1ncr_transversal_of_excision`**: under `P1NCRRemainders`, `D'` is
  onto on every level if and only if it is onto on level `0`, and the conclusions of
  `GWMemoir.p1nco_transversal_of_excision` hold from an excision identity on level `0`;
* `p1ncr_exists_chart`: for the atlas of `GWMemoir.p1ncb_exists_chart` the partition and the
  regularity of the models hold, and the local statements are equivalent to the regularity of
  `D'`.

## The open statements

`P1NCRLoc` for both models (implied by `P1NCRRemainders`).  Where `χ₄ ≠ 0` the operator `D'` is
`Γ D Γ⁻¹` (the section is linear in the chart at `e₂` there, `GWMemoir.p1ncs_fu_main`), and
where `χ₄ ≠ 1` it is the linearization at the identity of `S²`; by the Leibniz rule the
remainders are then the multiplications of `Γ⁻¹ η` and of `−η` by `∂̄χ₄`, operators of order zero
supported in the region `21/25 ≤ height ≤ 43/50` of the main sphere, away from the necks.  The
identification of the blocks of `D'` with these operators and the Leibniz rule on the blocks are
not formalized here.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The cut-offs and the decomposition of a section -/

section Cut

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hs0 : ∀ j, 1 ≤ A.s0 j)

include hA hs0 in
lemma p1ncrChi4_cut : IsP1NDCut A p1ncsChi4 :=
  p1ncs_isCut hA hs0 (by norm_num) (by norm_num) (by norm_num)

/-- `χ₃ = 1` where `χ₄ ≠ 0`. -/
lemma p1ncrChi3_eq_one {y : twoSpheres.S} (h : p1ncsChi4 y ≠ 0) : p1ncsChi3 y = 1 :=
  p1ncsCut_one (by norm_num)
    (le_trans (by norm_num) (p1ncsCut_pos (a := 21 / 25) (b := 43 / 50) (by norm_num) h).le)

include hA hs0 in
/-- **`χ₃ Γ (χ₄ Γ⁻¹ η) + (1 − χ₄) η = η`.** -/
lemma p1ncr_recompose (η : Section E2 twoSpheres) :
    (p1ndUp p1ncsChi3 (p1ndDown p1ncsChi4 η) + fun y => (1 - p1ncsChi4 y) • η y) = η := by
  funext y
  change p1ncsChi3 y • p1NGam y (p1ncsChi4 y • tangentCoordChange 𝓘(ℝ, E2) (p1NFold y)
    (pt 2 : S2) (p1NFold y) (η y)) + (1 - p1ncsChi4 y) • η y = η y
  by_cases h : p1ncsChi4 y = 0
  · simp [h]
  have h2 : p1NFold y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
    (p1ncrChi4_cut hA hs0).supp y (subset_tsupport _ h)
  rw [p1ncrChi3_eq_one h, map_smul, p1NGam,
    tangentCoordChange_comp ⟨⟨mem_extChartAt_source (p1NFold y), h2⟩, mem_extChartAt_source _⟩,
    tangentCoordChange_self (mem_extChartAt_source _)]
  module

end Cut

/-! ## 2. The operators -/

section Ops

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (N : P1NCLData A)
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono) (G : GlueDataN A) (hG : GlueCharts A)
  (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hs0 : ∀ j, 1 ≤ A.s0 j)

local notation "BB" => p1ncbAtlas hA hs0
local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "SE" => secScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "FU" => p1ncgFib hA δ h0 hmono hG hδ hδ0
local notation "SB" => S2Q.qSecSc contMDiff_ncMU (p1ncb_discsInCharts hA hs0) δ h0 hmono
local notation "FBB" => fibreBlocks BB δ h0 hmono
local notation "DU" => p1ncoD N hA δ h0 hmono hD hG hδ hδ0

/-! ### The model at the node -/

/-- `Θ⁺ = χ₃ Γ` on the blocks, as an sc-operator. -/
def p1ncrUpB : ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono) :=
  IsScOperator.toScOperator (T₀ := p1ndThUp (p1ncsChi3_cut hA hs0) δ h0 hmono p1ncsChi3_smooth 0)
    fun n => ⟨p1ndThUp (p1ncsChi3_cut hA hs0) δ h0 hmono p1ncsChi3_smooth n,
      toBase_p1ndThUp (p1ncsChi3_cut hA hs0) δ h0 hmono p1ncsChi3_smooth n⟩

/-- **`S₂ = Θ⁺ = χ₃ Γ`** from the sections along the constant map to the blocks. -/
def p1ncrS2 : ScOperator SE (blocks A δ h0 hmono) :=
  (p1ncrUpB hA δ h0 hmono hs0).comp
    (p1ncbIncl (sectionsDense_twoSpheres jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0
      hG))

/-- **`R₂ = Θ⁻ = χ₄ Γ⁻¹`** from `E_{u₀}` to the sections along the constant map. -/
def p1ncrR2 : ScOperator EU SE :=
  p1ncsDn hA δ h0 hmono hD G hG hδ hδ0 (p1ncrChi4_cut hA hs0) p1ncsChi4_smooth

/-- **`Q₂ = χ₄ Γ⁻¹`** from the fibre at `u₀` to the fibre at the constant map. -/
def p1ncrQ2 : ScOperator FU SF :=
  p1ncsDnF hA δ h0 hmono G hG hδ hδ0 (p1ncrChi4_cut hA hs0) p1ncsChi4_smooth

lemma p1ncrS2R2 (x : EU 0) :
    p1ncrS2 hA δ h0 hmono G hG hδ hδ0 hs0 0 (p1ncrR2 hA δ h0 hmono hD G hG hδ hδ0 hs0 0 x) =
      p1ndThUp (p1ncsChi3_cut hA hs0) δ h0 hmono p1ncsChi3_smooth 0
        (p1ndThDown (p1ncrChi4_cut hA hs0) δ h0 hmono p1ncsChi4_smooth 0 x.1) := by
  change p1ncrUpB hA δ h0 hmono hs0 0 (p1ncrR2 hA δ h0 hmono hD G hG hδ hδ0 hs0 0 x).1 = _
  rw [p1ncrR2, p1ncsDn_coe]
  exact DFunLike.congr_fun (IsScOperator.toScOperator_zero _) _

/-! ### The model on the main sphere -/

variable (A) in
/-- The index in the atlas of `S²` of a disc block of `A`. -/
def p1ncrIxS (o : Fin A.nd × Fin (Module.finrank ℝ E2)) :
    Option (Fin (A.nd + 1) × Fin (Module.finrank ℝ E2)) :=
  some (o.1.castSucc, o.2)

variable (A) in
/-- The index of the disc of `A` behind a disc of the atlas of `S²`, for the forms. -/
def p1ncrIxF (o : Fin (A.nd + 1) × Fin 2 × Fin (Module.finrank ℝ E2)) :
    Option (Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E2)) :=
  Fin.lastCases none (fun i => some (i, o.2)) o.1

/-- **`S₁`**: the disc blocks of the atlas of `S²` back to the disc blocks of `A`, `0` on the
neck blocks. -/
def p1ncrS1 : ScOperator SB (blocks A δ h0 hmono) :=
  ((p1ncbPull (Neck.scCyl δ h0 hmono) (p1ncrIxS A)).prodMap (ScOperator.zero _ _)).comp
    (p1ncbIncl (sectionsDense_of_discsInCharts rfl sphere3_chartsOnto contMDiff_ncMU BB
      (p1ncb_discsInCharts hA hs0) δ h0 hmono))

/-- Multiplication by `1 − χ₄` on the disc blocks of the forms at `u₀`. -/
def p1ncrMF : ScOperator (fibreBlocks (p1NAtlas A hA) δ h0 hmono)
    (fibreBlocks (p1NAtlas A hA) δ h0 hmono) :=
  p1ncbMulF δ h0 hmono
    (fun i => contDiff_p1ncbC (A := p1NAtlas A hA) twoSpheres_target p1ncb_one_sub_smooth i)
    (fun i => tsupport_p1ncbC (A := p1NAtlas A hA) _ i)

/-- **`Q₁ : ξ ↦ (1 − χ₄) ξ`** from the fibre at `u₀` to the fibre blocks of the atlas of `S²`,
`0` on the last disc. -/
def p1ncrQ1 : ScOperator FU FBB :=
  ((p1ncbPull (Neck.scCylOff 2 δ h0 hmono) (p1ncrIxF A)).prodMap (ScOperator.zero _ _)).comp
    ((p1ncrMF hA δ h0 hmono).comp (p1ncbIncl (p1ncg_formsDense hA δ h0 hmono hG hδ hδ0)))

/-- **`T₁`**: the linearization `D f_{id}(0)` of the section of the identity of `S²` for the
atlas `B`, read in the fibre blocks of `B`. -/
def p1ncrT1 : ScOperator SB FBB :=
  (p1ncbIncl (ncM_formsDense δ h0 hmono jStd BB (p1ncb_discsInCharts hA hs0))).comp
    (s2LinOp (p1ncb_discsInCharts hA hs0) (p1ncbGlue hA hs0) δ h0 hmono)

/-- The inclusion `ι : E_{u₀} → blocks`. -/
def p1ncrIota : ScOperator EU (blocks A δ h0 hmono) :=
  p1ncbIncl (p1n_isScSubspace_Eu hA δ h0 hmono hD)

/-! ## 3. The partition of the identity -/

/-- `S₁ R₁ x` represents `(1 − χ₄) η` when `x` represents `η`. -/
theorem p1ncrS1R1_rep {η : Section E2 twoSpheres} (x : EU 0)
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η x.1) :
    IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
      (fun y => (1 - p1ncsChi4 y) • η y)
      (p1ncrS1 hA δ h0 hmono hs0 0 (p1ncbRS hA δ h0 hmono hD hs0 0 x)) := by
  have hχ := p1ncrChi4_cut hA hs0
  refine ⟨fun i k => ?_, fun j k => ⟨?_, ?_⟩⟩
  · have e : discBlock (A := p1NAtlas A hA)
        (p1ncrS1 hA δ h0 hmono hs0 0 (p1ncbRS hA δ h0 hmono hD hs0 0 x)) i k =
        (p1ncbMS δ h0 hmono 0 x.1).1 (i, k) := by
      change p1ncbPull (Neck.scCyl δ h0 hmono) (p1ncrIxS A) 0
          (p1ncbRSB hA hs0 δ h0 hmono 0 x.1).1 (i, k) = _
      exact (p1ncbPull_some (Neck.scCyl δ h0 hmono) (f := p1ncrIxS A) (k := ((i : Fin A.nd), k))
        (i := ((i : Fin A.nd).castSucc, k)) rfl 0 _).trans
        (p1ncbRSB_cast hA hs0 δ h0 hmono x.1 i k)
    rw [e]
    filter_upwards [coeFn_p1ncbMulS δ h0 hmono
      (fun i => contDiff_p1ncbC (A := A) twoSpheres_target p1ncb_one_sub_smooth i)
      (fun i => tsupport_p1ncbC (A := A) _ i) x.1 i k, hr.1 i k] with p hp1 hp2
    refine hp1.trans ?_
    change _ * H.val (discBlock (A := p1NAtlas A hA) x.1 i k) p = _
    rw [hp2]
    change chiP p * (1 - p1ncsChi4 (twoSpheres.discPt (A.center i) (A.ε i) p)) *
        (discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2)
          (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p)) (p1NFold (A.center i))
          (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p))
          (η (twoSpheres.discPt (A.center i) (A.ε i) p)))) =
      discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2)
          (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p)) (p1NFold (A.center i))
          (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p))
          ((1 - p1ncsChi4 (twoSpheres.discPt (A.center i) (A.ε i) p)) •
            η (twoSpheres.discPt (A.center i) (A.ε i) p)))
    rw [map_smul, map_smul, smul_eq_mul]
    have h := p1ncb_discCut_chiP p
    linear_combination (1 - p1ncsChi4 (twoSpheres.discPt (A.center i) (A.ε i) p)) *
      crd k (tangentCoordChange 𝓘(ℝ, E2)
          (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p)) (p1NFold (A.center i))
          (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p))
          (η (twoSpheres.discPt (A.center i) (A.ε i) p))) * h
  · change (0 : ℝ) = crd k ((1 - p1ncsChi4 (A.node j)) • η (A.node j))
    rw [hχ.node j]
    simp
  · have e : neckRep (p1NAtlas A hA) j k (fun y => (1 - p1ncsChi4 y) • η y) = 0 := by
      funext p
      by_cases hp : 0 ≤ p.1
      · have hχy : p1ncsChi4 (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)) = 1 :=
          hχ.neck j _ (by change A.s0 j ≤ p.1 + A.s0 j; linarith)
        change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) _ _ _
          ((1 - p1ncsChi4 (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2))) •
            η (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)))) -
          crd k ((1 - p1ncsChi4 (A.node j)) • η (A.node j))) = 0
        rw [hχy, hχ.node j]
        simp
      · have h0' : Real.smoothTransition p.1 = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith)
        simp [neckRep, h0']
    change (H.val (0 : H 3 (Neck.δ_nonneg δ h0 hmono 0)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    exact val_zero_ae.trans (EventuallyEq.of_eq e.symm)

/-- **The partition of the identity**: `S₁ R₁ + S₂ R₂ = ι` on `E_{u₀}`. -/
theorem p1ncr_partition (x : EU 0) :
    p1ncrS1 hA δ h0 hmono hs0 0 (p1ncbRS hA δ h0 hmono hD hs0 0 x) +
      p1ncrS2 hA δ h0 hmono G hG hδ hδ0 hs0 0 (p1ncrR2 hA δ h0 hmono hD G hG hδ hδ0 hs0 0 x) =
      p1ncrIota hA δ h0 hmono hD 0 x := by
  obtain ⟨η, -, -, hr, -⟩ := (mem_p1NEu_iff hA δ h0 hmono).1 x.2
  have h1 := p1ncrS1R1_rep hA δ h0 hmono hD hs0 x hr
  have h2 : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
      (p1ndUp p1ncsChi3 (p1ndDown p1ncsChi4 η))
      (p1ncrS2 hA δ h0 hmono G hG hδ hδ0 hs0 0 (p1ncrR2 hA δ h0 hmono hD G hG hδ hδ0 hs0 0 x)) := by
    rw [p1ncrS2R2]
    exact p1ndUp_isRep (p1ncsChi3_cut hA hs0) hA δ h0 hmono p1ncsChi3_smooth
      (p1ndDown_isRep (p1ncrChi4_cut hA hs0) hA δ h0 hmono p1ncsChi4_smooth hr)
  have h3 := h2.add h1
  rw [p1ncr_recompose hA hs0] at h3
  rw [add_comm]
  have h4 := secRep_unique (A := p1NAtlas A hA) h3 hr
  exact h4

/-! ## 4. The models are regularizing -/

include hδ0 in
lemma p1ncrT1_isRegularizing : (p1ncrT1 hA δ h0 hmono hs0).IsRegularizing :=
  p1ncr_regularizing_incl _
    (prop_4_23_1_s2F_zero (p1ncb_discsInCharts hA hs0) (p1ncbGlue hA hs0) δ h0 hmono
      hδ0).1.isRegularizing

lemma p1ncrT2_isRegularizing : (DD).IsRegularizing :=
  crScN_isRegularizing jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG

/-! ## 5. The reduction -/

/-- The inclusion of `E_{u₀}` in the blocks reflects the levels. -/
lemma p1ncrIota_reflect (m : ℕ) (x : EU 0)
    (hx : p1ncrIota hA δ h0 hmono hD 0 x ∈ range ((blocks A δ h0 hmono).toBase m)) :
    x ∈ range ((EU).toBase m) :=
  p1ncr_reflect_ofSubspace _ m x hx

include hδ0 in
/-- **`D'` is regularizing if and only if the local statements hold for both models**: for
`e ∈ E_m` with `D' e ∈ F_{m+1}`, `D f_{id}(0)((1 − χ₄) e)` is on level `m + 1` of the fibre
blocks of the atlas of `S²`, and `D(χ₄ Γ⁻¹ e)` is on level `m + 1` of the fibre at the
constant map. -/
theorem p1ncr_loc_iff :
    (P1NCRLoc (DU) ((p1ncrT1 hA δ h0 hmono hs0).comp (p1ncbRS hA δ h0 hmono hD hs0)) ∧
      P1NCRLoc (DU) ((DD).comp (p1ncrR2 hA δ h0 hmono hD G hG hδ hδ0 hs0))) ↔
      (DU).IsRegularizing :=
  ⟨fun h => p1ncr_regularizing_amb_loc (p1ncrT1_isRegularizing hA δ h0 hmono hδ0 hs0)
      (p1ncrT2_isRegularizing hA δ h0 hmono G hG hδ hδ0) (p1ncrIota hA δ h0 hmono hD)
      (p1ncrIota_reflect hA δ h0 hmono hD) (p1ncbRS hA δ h0 hmono hD hs0)
      (p1ncrR2 hA δ h0 hmono hD G hG hδ hδ0 hs0) (p1ncrS1 hA δ h0 hmono hs0)
      (p1ncrS2 hA δ h0 hmono G hG hδ hδ0 hs0) (p1ncr_partition hA δ h0 hmono hD G hG hδ hδ0 hs0)
      h.1 h.2,
    fun h => ⟨p1ncr_loc_of_regularizing h _, p1ncr_loc_of_regularizing h _⟩⟩

/-- **The remainders** `T_i R_i − Q_i D'` of the two models raise the level: on the main sphere
`D f_{id}(0)((1 − χ₄) η) − (1 − χ₄) D' η`, at the node `D(χ₄ Γ⁻¹ η) − χ₄ Γ⁻¹ D' η`. -/
def P1NCRRemainders : Prop :=
  P1NCRRaise (p1ncrSub ((p1ncrT1 hA δ h0 hmono hs0).comp (p1ncbRS hA δ h0 hmono hD hs0))
      ((p1ncrQ1 hA δ h0 hmono hG hδ hδ0 hs0).comp (DU))) ∧
    P1NCRRaise (p1ncrSub ((DD).comp (p1ncrR2 hA δ h0 hmono hD G hG hδ hδ0 hs0))
      ((p1ncrQ2 hA δ h0 hmono G hG hδ hδ0 hs0).comp (DU)))

include hδ0 in
/-- **`D'` is regularizing** when the remainders of the two models raise the level
(`GWMemoir.p1ncr_regularizing_amb`). -/
theorem p1ncr_isRegularizing (h : P1NCRRemainders N hA δ h0 hmono hD G hG hδ hδ0 hs0) :
    (DU).IsRegularizing :=
  p1ncr_regularizing_amb (p1ncrT1_isRegularizing hA δ h0 hmono hδ0 hs0)
    (p1ncrT2_isRegularizing hA δ h0 hmono G hG hδ hδ0) (p1ncrIota hA δ h0 hmono hD)
    (p1ncrIota_reflect hA δ h0 hmono hD) (p1ncbRS hA δ h0 hmono hD hs0)
    (p1ncrR2 hA δ h0 hmono hD G hG hδ hδ0 hs0) (p1ncrS1 hA δ h0 hmono hs0)
    (p1ncrS2 hA δ h0 hmono G hG hδ hδ0 hs0) (p1ncrQ1 hA δ h0 hmono hG hδ hδ0 hs0)
    (p1ncrQ2 hA δ h0 hmono G hG hδ hδ0 hs0) (p1ncr_partition hA δ h0 hmono hD G hG hδ hδ0 hs0)
    h.1 h.2

/-- **The identities `T_i R_i = Q_i D' + K_i`** with `K_i` sc⁺, on every level, from
`P1NCRRemainders`; conversely such identities give `P1NCRRemainders`. -/
theorem p1ncr_identities :
    P1NCRRemainders N hA δ h0 hmono hD G hG hδ hδ0 hs0 ↔
      (∃ K₁ : ScPlus EU FBB, ∀ m x,
          p1ncrT1 hA δ h0 hmono hs0 m (p1ncbRS hA δ h0 hmono hD hs0 m x) =
            p1ncrQ1 hA δ h0 hmono hG hδ hδ0 hs0 m (DU m x) + K₁.toScOperator m x) ∧
        ∃ K₂ : ScPlus EU SF, ∀ m x,
          DD m (p1ncrR2 hA δ h0 hmono hD G hG hδ hδ0 hs0 m x) =
            p1ncrQ2 hA δ h0 hmono G hG hδ hδ0 hs0 m (DU m x) + K₂.toScOperator m x := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨p1ncrPlus _ h₁, fun m x => ?_⟩, ⟨p1ncrPlus _ h₂, fun m x => ?_⟩⟩ <;>
    · rw [p1ncrPlus_toScOperator, p1ncrSub_apply, ScOperator.comp_apply,
        ScOperator.comp_apply, add_sub_cancel]
  · rintro ⟨⟨K₁, hK₁⟩, ⟨K₂, hK₂⟩⟩
    refine ⟨fun m x hx => ?_, fun m x hx => ?_⟩
    · have e : p1ncrSub ((p1ncrT1 hA δ h0 hmono hs0).comp (p1ncbRS hA δ h0 hmono hD hs0))
          ((p1ncrQ1 hA δ h0 hmono hG hδ hδ0 hs0).comp (DU)) 0 x = K₁.toScOperator 0 x := by
        rw [p1ncrSub_apply, ScOperator.comp_apply, ScOperator.comp_apply, hK₁, add_sub_cancel_left]
      rw [e]
      exact p1ncr_raise_scPlus K₁ m x hx
    · have e : p1ncrSub ((DD).comp (p1ncrR2 hA δ h0 hmono hD G hG hδ hδ0 hs0))
          ((p1ncrQ2 hA δ h0 hmono G hG hδ hδ0 hs0).comp (DU)) 0 x = K₂.toScOperator 0 x := by
        rw [p1ncrSub_apply, ScOperator.comp_apply, ScOperator.comp_apply, hK₂, add_sub_cancel_left]
      rw [e]
      exact p1ncr_raise_scPlus K₂ m x hx

include hδ0 in
/-- **Ontoness on level `0` suffices**: under `P1NCRRemainders`, `D'` is onto on every level if
and only if it is onto on level `0`, and then it is sc-Fredholm of index `4`. -/
theorem p1ncr_onto_iff (h : P1NCRRemainders N hA δ h0 hmono hD G hG hδ hδ0 hs0) :
    ((∀ m, Surjective (DU m)) ↔ Surjective (DU 0)) ∧
      (Surjective (DU 0) → IsScFredholm (DU) ∧ scIndex (DU) = 4) := by
  have hreg := p1ncr_isRegularizing N hA δ h0 hmono hD G hG hδ hδ0 hs0 h
  have e := p1nco_onto_iff_lvl0 N hA δ h0 hmono hD hG hδ hδ0
  refine ⟨⟨fun hs => hs 0, fun hs => e.2 ⟨hreg, hs⟩⟩, fun hs => ?_⟩
  exact p1nco_index N hA δ h0 hmono hD hG hδ hδ0 (e.2 ⟨hreg, hs⟩)

include hδ0 in
/-- **Index `4` and transversality from an excision identity**: under `P1NCRRemainders`, if on
level `0` `(B × C) ∘ Φ − Ψ ∘ (D'₀ × D)` is compact for Fredholm operators `B`, `C`, `D` with
`ind B + ind C − ind D = 4` and isomorphisms `Φ`, `Ψ`, then `D'` is sc-Fredholm of index `4`,
onto on every level, and `T(a, v) = D' v` is sc-Fredholm of index `6`, onto on level `0`, with
kernel of dimension `6`. -/
theorem p1ncr_transversal_of_excision {ED FD EB FB' EC FC : Type*}
    [NormedAddCommGroup ED] [NormedSpace ℝ ED] [CompleteSpace ED]
    [NormedAddCommGroup FD] [NormedSpace ℝ FD] [CompleteSpace FD]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
    [NormedAddCommGroup FB'] [NormedSpace ℝ FB'] [CompleteSpace FB']
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [CompleteSpace EC]
    [NormedAddCommGroup FC] [NormedSpace ℝ FC] [CompleteSpace FC]
    (h : P1NCRRemainders N hA δ h0 hmono hD G hG hδ hδ0 hs0)
    {B : EB →L[ℝ] FB'} {C : EC →L[ℝ] FC} {D : ED →L[ℝ] FD}
    (hB : B.IsFredholm) (hC : C.IsFredholm) (hDF : D.IsFredholm)
    (Φ : (EU 0 × ED) ≃L[ℝ] EB × EC) (Ψ : (FU 0 × FD) ≃L[ℝ] FB' × FC)
    (hK : IsCompactOperator ((B.prodMap C) ∘L (Φ : (EU 0 × ED) →L[ℝ] EB × EC) -
      (Ψ : (FU 0 × FD) →L[ℝ] FB' × FC) ∘L ((DU 0).prodMap D)))
    (hind : fredholmIndex B + fredholmIndex C - fredholmIndex D = 4) :
    (IsScFredholm (DU) ∧ scIndex (DU) = 4) ∧ (∀ m, Surjective (DU m)) ∧
      IsScFredholm (p1nclT ℂ (DU)) ∧ scIndex (p1nclT ℂ (DU)) = 6 ∧
      Surjective (p1nclT ℂ (DU) 0) ∧
      Module.finrank ℝ (LinearMap.ker (p1nclT ℂ (DU) 0 :
        ((ScBanach.const ℂ).prod EU) 0 →ₗ[ℝ] FU 0)) = 6 :=
  p1nco_transversal_of_excision N hA δ h0 hmono hD hG hδ hδ0
    (p1ncr_isRegularizing N hA δ h0 hmono hD G hG hδ hδ0 hs0 h) hB hC hDF Φ Ψ hK hind

end Ops

/-! ## 6. One atlas -/

local notation "δN" => nodeWeights
set_option quotPrecheck false in
local notation "h0N" => nodeWeights_spec.1.le
set_option quotPrecheck false in
local notation "hmN" => nodeWeights_spec.2.1
set_option quotPrecheck false in
local notation "hδN" => nodeWeights_spec.2.2
set_option quotPrecheck false in
local notation "hδ0N" => nodeWeights_spec.1

/-- **The setting is not empty**: for the atlas of `GWMemoir.p1ncb_exists_chart` (standard neck
charts starting at `s₀ = 1`, gluing charts, the stabilization point in a disc) with the weights
`δ_m = π − 1/(m+2)`, glue data `G` and data `N` of the operator, the partition
`S₁ R₁ + S₂ R₂ = ι` holds, both models are regularizing, and `D'` is regularizing if and only if
the local statements hold for both models. -/
theorem p1ncr_exists_chart :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hG : GlueCharts A) (hD : P1NDense hA δN h0N hmN) (G : GlueDataN A) (N : P1NCLData A)
      (hs0 : ∀ j, 1 ≤ A.s0 j), P1NSigDisc A ∧
      (∀ x, p1ncrS1 hA δN h0N hmN hs0 0 (p1ncbRS hA δN h0N hmN hD hs0 0 x) +
          p1ncrS2 hA δN h0N hmN G hG hδN hδ0N hs0 0
            (p1ncrR2 hA δN h0N hmN hD G hG hδN hδ0N hs0 0 x) =
          p1ncrIota hA δN h0N hmN hD 0 x) ∧
      (p1ncrT1 hA δN h0N hmN hs0).IsRegularizing ∧
      (crScN jStd (neckSmooth_of_isStdNeck hA) G δN h0N hmN hA hδN hδ0N hG).IsRegularizing ∧
      ((P1NCRLoc (p1ncoD N hA δN h0N hmN hD hG hδN hδ0N)
          ((p1ncrT1 hA δN h0N hmN hs0).comp (p1ncbRS hA δN h0N hmN hD hs0)) ∧
        P1NCRLoc (p1ncoD N hA δN h0N hmN hD hG hδN hδ0N)
          ((crScN jStd (neckSmooth_of_isStdNeck hA) G δN h0N hmN hA hδN hδ0N hG).comp
            (p1ncrR2 hA δN h0N hmN hD G hG hδN hδ0N hs0))) ↔
        (p1ncoD N hA δN h0N hmN hD hG hδN hδ0N).IsRegularizing) := by
  obtain ⟨A, hA, hG, hσ, hs1, -⟩ := p1ncb_exists_chart
  have hD : P1NDense hA δN h0N hmN := p1n_dense hA _ _ _ hG hδN hδ0N
  obtain ⟨G⟩ := nonempty_glueDataN hG twoSpheres_target
  obtain ⟨N⟩ := p1ncl_nonempty_data hA ⟨G⟩
  have hs0 : ∀ j, 1 ≤ A.s0 j := fun j => (hs1 j).ge
  exact ⟨A, hA, hG, hD, G, N, hs0, hσ, p1ncr_partition hA _ _ _ hD G hG _ _ hs0,
    p1ncrT1_isRegularizing hA _ _ _ hδ0N hs0, p1ncrT2_isRegularizing hA _ _ _ G hG _ _,
    p1ncr_loc_iff N hA _ _ _ hD G hG _ _ hs0⟩

end GWMemoir
