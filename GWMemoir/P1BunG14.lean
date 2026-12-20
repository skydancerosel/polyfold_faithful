import GWMemoir.P1BunG13
import GWMemoir.P1BunG4

/-!
# The data `P1GBNodal` from the ghost-bubble charts of a fitting family, the zeros there, and the
data on the charts at `D₁₂₃` and the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 4 and Theorem 1.12
(p. 9: the strong bundle and the Cauchy–Riemann section over the chart family), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])` on the family `P1GData2`.

`P1GBNodal` (`GWMemoir.P1BunG4`) asks for bundle data and a section on every nodal chart, with
Proposition 4.7, `ChartProps`, the filling index `6` and the zeros.  On the ghost-bubble charts
`N_{s,j}` of a family fitting a tree chart (`P1GBNFit`) the data `p1gb10B`, `p1gb10g` carry the
first three (`p1gb10_h47`, `p1gb10_hch`, `p1gb12_hfi`); the zeros are known on a part of each
chart (`GWMemoir.p1gb13_zero_iff`).  Here:

* `P1GBNZeros F`: the fields `hz0`, `hz1` of `P1GBNodal` for `p1gb10g` on every `N_{s,j}`;
  `p1gb14_zeros_of_nil`: it holds when there is no ghost-bubble chart;
* `P1GBNodalTC D`: the data of `P1GBNodal` on the charts `T_j` and `C_{s,j}`;
  `p1gb14TC_nil`: it exists when there are none;
* **`p1gb14Nodal`**: `P1GBNodal` from `P1GBNFit`, `P1GBNZeros` and `P1GBNodalTC`, with the data
  on `N_{s,j}` those of `GWMemoir.P1BunG10`; **`p1gb14_chartCR`**: `P1GBChartCR` on all charts
  for it;
* **`p1gb14_exists_fit`**: for all `nN, nT, nC` there is `D : P1GData2 nN nT nC` with
  `P1GBNFit D` (as `GWMemoir.p1g2Data_const`, the atlas of `twoSpheres` being `ntA2 CN`);
  `p1gb14_exists_nodal`: for `nT = nC = 0`, `nN = 0`, a family with `P1GBNodal` built this way.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Parts

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (F : P1GBNFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **The zeros on the ghost-bubble charts**: the fields `hz0`, `hz1` of `P1GBNodal` for the
section `p1gb10g` on every chart `N_{s,j}`. -/
def P1GBNZeros : Prop :=
  ∀ (s : Fin 3) (j : Fin nN) (x : (p1gbΨ D In h322 (.N s j)).O),
    (((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj x)).dbar jStd = 0 →
        p1gb10g F In h322 s j x = 0) ∧
      (p1gb10g F In h322 s j x = 0 →
        IsContForm ((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj x)).u
          (((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj x)).dbar jStd) →
        ((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj x)).dbar jStd = 0)

omit F in
/-- **`P1GBNZeros` holds when there is no ghost-bubble chart.** -/
theorem p1gb14_zeros_of_nil {nT nC : ℕ} {D : P1GData2 0 nT nC} (F : P1GBNFit D)
    (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) :
    P1GBNZeros F In h322 :=
  fun _ j => j.elim0

/-- **The data of `P1GBNodal` on the charts `T_j` at `D₁₂₃` and the corner charts `C_{s,j}`.** -/
structure P1GBNodalTC where
  FT : Fin nT → Type 1
  [nagT : ∀ j, NormedAddCommGroup (FT j)]
  [nsT : ∀ j, NormedSpace ℝ (FT j)]
  [csT : ∀ j, CompleteSpace (FT j)]
  BT : ∀ j, GwIsoBunData (p1gbΨ D In h322 (.T j)).toUniformizer (FT j)
  gT : ∀ j x, (BT j).rep.L x
  h47T : ∀ j, Prop_4_7_section (BT j).B fun z => (BT j).lift z (gT j z)
  hchT : ∀ j, ∀ x ∈ (p1gbΨ D In h322 (.T j)).P.smoothSet,
    ChartProps (B := (BT j).B) (fun z => (BT j).lift z (gT j z)) x
  hfiT : ∀ j, ∀ x ∈ (p1gbΨ D In h322 (.T j)).P.smoothSet,
    Index46FFillerIndex (BT j).B (fun z => (BT j).lift z (gT j z)) x 6
  hz0T : ∀ j x,
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).dbar jStd = 0 → gT j x = 0
  hz1T : ∀ j x, gT j x = 0 →
    IsContForm ((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).u
      (((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).dbar jStd) →
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).dbar jStd = 0
  FC : Fin 3 → Fin nC → Type 1
  [nagC : ∀ s j, NormedAddCommGroup (FC s j)]
  [nsC : ∀ s j, NormedSpace ℝ (FC s j)]
  [csC : ∀ s j, CompleteSpace (FC s j)]
  BC : ∀ s j, GwIsoBunData (p1gbΨ D In h322 (.C s j)).toUniformizer (FC s j)
  gC : ∀ s j x, (BC s j).rep.L x
  h47C : ∀ s j, Prop_4_7_section (BC s j).B fun z => (BC s j).lift z (gC s j z)
  hchC : ∀ s j, ∀ x ∈ (p1gbΨ D In h322 (.C s j)).P.smoothSet,
    ChartProps (B := (BC s j).B) (fun z => (BC s j).lift z (gC s j z)) x
  hfiC : ∀ s j, ∀ x ∈ (p1gbΨ D In h322 (.C s j)).P.smoothSet,
    Index46FFillerIndex (BC s j).B (fun z => (BC s j).lift z (gC s j z)) x 6
  hz0C : ∀ s j x,
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0 → gC s j x = 0
  hz1C : ∀ s j x, gC s j x = 0 →
    IsContForm ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).u
      (((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd) →
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0

attribute [instance] P1GBNodalTC.nagT P1GBNodalTC.nsT P1GBNodalTC.csT P1GBNodalTC.nagC
  P1GBNodalTC.nsC P1GBNodalTC.csC

omit F in
/-- **`P1GBNodalTC` exists when there is no chart at `D₁₂₃` and no corner chart.** -/
def p1gb14TC_nil {nN : ℕ} {D : P1GData2 nN 0 0} (In : P1G2TransIn D)
    (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) : P1GBNodalTC In h322 where
  FT j := j.elim0
  nagT j := j.elim0
  nsT j := j.elim0
  csT j := j.elim0
  BT j := j.elim0
  gT j := j.elim0
  h47T j := j.elim0
  hchT j := j.elim0
  hfiT j := j.elim0
  hz0T j := j.elim0
  hz1T j := j.elim0
  FC _ j := j.elim0
  nagC _ j := j.elim0
  nsC _ j := j.elim0
  csC _ j := j.elim0
  BC _ j := j.elim0
  gC _ j := j.elim0
  h47C _ j := j.elim0
  hchC _ j := j.elim0
  hfiC _ j := j.elim0
  hz0C _ j := j.elim0
  hz1C _ j := j.elim0

variable {In h322} (TC : P1GBNodalTC In h322)

/-- The fibre spaces: those of `p1gb10B` on `N_{s,j}`, of `TC` on `T_j`, `C_{s,j}`, of `Ψ_sm`
on `Ψ_sm` (not used). -/
def p1gb14F : P1GIdx nN nT nC → Type 1
  | .sm => p1gbFsm D
  | .N _ _ => ULift.{1} ((p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam F.C)).X 0)
  | .T j => TC.FT j
  | .C s j => TC.FC s j

instance p1gb14F_nag : ∀ i, NormedAddCommGroup (p1gb14F F TC i)
  | .sm => inferInstanceAs (NormedAddCommGroup (p1gbFsm D))
  | .N _ _ => inferInstanceAs
      (NormedAddCommGroup (ULift.{1} ((p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam F.C)).X 0)))
  | .T j => TC.nagT j
  | .C s j => TC.nagC s j

instance p1gb14F_ns : ∀ i, NormedSpace ℝ (p1gb14F F TC i)
  | .sm => inferInstanceAs (NormedSpace ℝ (p1gbFsm D))
  | .N _ _ => inferInstanceAs
      (NormedSpace ℝ (ULift.{1} ((p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam F.C)).X 0)))
  | .T j => TC.nsT j
  | .C s j => TC.nsC s j

instance p1gb14F_cs : ∀ i, CompleteSpace (p1gb14F F TC i)
  | .sm => inferInstanceAs (CompleteSpace (p1gbFsm D))
  | .N _ _ => inferInstanceAs
      (CompleteSpace (ULift.{1} ((p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam F.C)).X 0)))
  | .T j => TC.csT j
  | .C s j => TC.csC s j

/-- The bundle data on all charts. -/
def p1gb14B : ∀ i, GwIsoBunData (p1gbΨ D In h322 i).toUniformizer (p1gb14F F TC i)
  | .sm => p1gbBsm D In h322
  | .N s j => p1gb10B F In h322 s j
  | .T j => TC.BT j
  | .C s j => TC.BC s j

/-- The sections on all charts. -/
def p1gb14G : ∀ i x, (p1gb14B F TC i).rep.L x
  | .sm, x => p1gbGsm D In h322 x
  | .N s j, x => p1gb10g F In h322 s j x
  | .T j, x => TC.gT j x
  | .C s j, x => TC.gC s j x

/-- **`P1GBNodal` from the ghost-bubble charts of a fitting family, the zeros there, and the
data on `T_j`, `C_{s,j}`**: on `N_{s,j}` the bundle data `p1gb10B` and the section `p1gb10g`
(`p1gb10_h47`, `p1gb10_hch`, `p1gb12_hfi`). -/
def p1gb14Nodal (hz : P1GBNZeros F In h322) : P1GBNodal D In h322 where
  F := p1gb14F F TC
  B := p1gb14B F TC
  g := p1gb14G F TC
  h47
    | .sm, h => absurd rfl h
    | .N s j, _ => p1gb10_h47 F In h322 s j
    | .T j, _ => TC.h47T j
    | .C s j, _ => TC.h47C s j
  hch
    | .sm, h => absurd rfl h
    | .N s j, _ => p1gb10_hch F In h322 s j
    | .T j, _ => TC.hchT j
    | .C s j, _ => TC.hchC s j
  hfi
    | .sm, h => absurd rfl h
    | .N s j, _ => p1gb12_hfi F In h322 s j
    | .T j, _ => TC.hfiT j
    | .C s j, _ => TC.hfiC s j
  hz0
    | .sm, h => absurd rfl h
    | .N s j, _ => fun x => (hz s j x).1
    | .T j, _ => TC.hz0T j
    | .C s j, _ => TC.hz0C s j
  hz1
    | .sm, h => absurd rfl h
    | .N s j, _ => fun x => (hz s j x).2
    | .T j, _ => TC.hz1T j
    | .C s j, _ => TC.hz1C s j

/-- **`P1GBChartCR` on all charts** for the data of `p1gb14Nodal`. -/
theorem p1gb14_chartCR (hz : P1GBNZeros F In h322) :
    P1GBChartCR D In h322 (p1gbAllB (p1gb14Nodal F TC hz)) (p1gbAllG (p1gb14Nodal F TC hz)) :=
  p1gbAll_chartCR (p1gb14Nodal F TC hz)

end Parts

/-! ## Witnesses -/

/-- **Families fitting a tree chart exist for all numbers of charts**: as
`GWMemoir.p1g2Data_const`, with the atlas of `twoSpheres` the atlas `ntA2 CN` of the tree chart
of `GWMemoir.p1gb10_chart` and the radii of the ghost-bubble charts below `ntIdxRad CN`. -/
theorem p1gb14_exists_fit (nN nT nC : ℕ) : ∃ D : P1GData2 nN nT nC, Nonempty (P1GBNFit D) := by
  obtain ⟨As, hAs, hcov⟩ := exists_atlas_openCores
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto As rfl
  obtain ⟨CT, hT1, -, -, -, hδT, -, hle, hiff, -, -⟩ := p1nb_D123
  have hE : P1TripObjE0 CT := fun v hv => ((hiff v).1 hv).2
  have hEc : P1TripEc CT := fun v hv hη => (hiff v).2 ⟨hv, hη⟩
  have hs1T : ∀ j, 1 ≤ (ntA2 CT).s0 j := fun j => (hT1 j).ge
  obtain ⟨r₁, hR₁, hS₁⟩ := p1trip_exists_rad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono
    (p1nb_dense CT) hs1T CT.hδ0 (CT.hδ 0) p1Std
  obtain ⟨ρ', hρ', hET⟩ := p1es_exists_tRad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono
    (p1nb_dense CT) hs1T p1Std (by norm_num : (0 : ℝ) < 1 / 4)
  have hrT : 0 < min r₁ ρ' := lt_min hR₁.pos hρ'
  have hRT := hR₁.rad.mono hrT (min_le_left _ _)
  have hST := p1es_sgSig_mono hS₁ (min_le_left r₁ ρ')
  have hET' := hET.mono (min_le_right r₁ ρ')
  obtain ⟨CC₀, hC1, hL, -, -, hδC, -, -, -, HC⟩ := p1corner_exists_chart
  have hCC : p1gCC CC₀ CT = CC₀ := p1gCC_eq (hδC.trans hδT.symm)
  obtain ⟨rC, -, hRC, hDC, -⟩ := HC p1Std isCutoff_stdCutoff
  obtain ⟨CN, hs0N, h1, -, hLN, hδN, hEuN, -, hmainN⟩ := p1gb10_chart
  have hA : IsStdNeck (ntA2 CN) := p1nb_isStdNeck CN
  have hG : GlueCharts (ntA2 CN) := p1nb_glueCharts CN
  have hσ : P1NSigDisc (ntA2 CN) := p1nb_sigDisc CN
  have hDN : P1NDense hA CT.δ CT.h0 CT.hmono := p1n_dense hA CT.δ CT.h0 CT.hmono hG CT.hδ CT.hδ0
  have hs1 : ∀ j, 1 ≤ (ntA2 CN).s0 j := fun j => (h1 j).ge
  have hs0 : ∀ j, 0 ≤ (ntA2 CN).s0 j := fun j => by rw [h1 j]; norm_num
  obtain ⟨r₀, hR₀⟩ := p1nf_exists_rad hA CT.δ CT.h0 CT.hmono hDN hs1 CT.hδ0 (CT.hδ 0) p1Std
  obtain ⟨r₂, hr₂, hS₂⟩ := p1np_exists_sigRad hA CT.δ CT.h0 CT.hmono hDN hs0
  obtain ⟨ρ, hρ, hEN⟩ := p1es_exists_nRad hA CT.δ CT.h0 CT.hmono hDN hs0 p1Std
    (by norm_num : (0 : ℝ) < 1 / 4)
  set r := min (min r₀ (min r₂ ρ)) (ntIdxRad CN ntNodeDiscs_centre2) with hrdef
  have hr : 0 < r :=
    lt_min (lt_min hR₀.pos (lt_min hr₂ hρ)) (ntIdxRad_pos CN ntNodeDiscs_centre2)
  have hRN := hR₀.mono hr ((min_le_left _ _).trans (min_le_left _ _))
  have hSN := hS₂.mono ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)) :
    r ≤ r₂)
  have hEN' := hEN.mono ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)) :
    r ≤ ρ)
  have hrI : r ≤ ntIdxRad CN ntNodeDiscs_centre2 := min_le_right _ _
  have hRC' : P1coRad (p1gCC CC₀ CT) p1Std rC := by rw [hCC]; exact hRC
  have hDC' : P1csgRad (p1gCC CC₀ CT) rC := by rw [hCC]; exact hDC
  have hC1' : ∀ j, (p1gCC CC₀ CT).A.s0 j = 1 := by rw [hCC]; exact hC1
  have hL' : (p1gCC CC₀ CT).L = p1NLoc := by rw [hCC]; exact hL
  let D : P1GData2 nN nT nC := {
    As := As, hAs := hAs, hcov := hcov, GS := GS, δs := CT.δ, h0s := CT.h0,
    hmonos := CT.hmono, hδs := CT.hδ0, CT := CT, hle := hle, hE := hE, hEc := hEc,
    hT1 := hT1, A := ntA2 CN, hA := hA, hDN := hDN, hG := hG, hσ := hσ, h1 := h1,
    cN := fun _ _ => p1Std, rN := fun _ _ => r, hRN := fun _ _ => hRN,
    hSN := fun _ _ => hSN, lT := fun _ => 1, ΛT := fun _ => (p1trcLam : Set ℂ),
    hΛT := fun _ => p1tu_lam_sub, κT := fun _ => -1, cT := fun _ => p1Std,
    rT := fun _ => min r₁ ρ', ρT := fun _ => 1, hRT := fun _ => hRT, hST := fun _ => hST,
    hΛo := fun _ => p1trcLam.isOpen, hκT := fun _ => p1trcLam_mem, hρT := fun _ => one_pos,
    CC₀ := CC₀, hC1 := hC1', hL := hL', κC := fun _ _ => p1Std, rC := fun _ _ => rC,
    hRC := fun _ _ => hRC', hDC := fun _ _ => hDC',
    εN := 1 / 4, εT := 1 / 4, hEN := fun _ _ => hEN', hET := fun _ => hET',
    hdNN := fun _ _ => p1es_std_sep, hdNT := fun _ _ => p1es_std_sep }
  have F : P1GBNFit D :=
    { C := CN, hA := rfl, hδ := hδT.trans hδN.symm, hs0 := hs0N, hL := hLN, hE := hEuN,
      hrR := fun _ _ => hrI, hmain := fun he => hmainN he }
  exact ⟨D, ⟨F⟩⟩

/-- **`P1GBNodal` from the parts, on a family with the smooth chart alone**: the hypotheses
`P1GBNFit`, `P1GBNZeros`, `P1GBNodalTC` of `p1gb14Nodal` hold together there. -/
theorem p1gb14_exists_nodal :
    ∃ (D : P1GData2 0 0 0) (F : P1GBNFit D) (In : P1G2TransIn D)
      (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)),
      Nonempty (P1GBNodalTC In h322) ∧ P1GBNZeros F In h322 := by
  obtain ⟨D, ⟨F⟩⟩ := p1gb14_exists_fit 0 0 0
  let In := p1g2_transIn_of_le D (Nat.zero_le _) (Nat.zero_le _)
  exact ⟨D, F, In, p1g2_theorem_3_22_nil D In, ⟨p1gb14TC_nil In _⟩,
    p1gb14_zeros_of_nil F In _⟩

end GWMemoir
