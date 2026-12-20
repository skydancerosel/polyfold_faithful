import GWMemoir.P1BunC3
import GWMemoir.P1BunG11
import GWMemoir.P1BunG14

/-!
# The data `P1GBNodalTC` on the charts `T_j` and `C_{s,j}`, and `P1GBNodal` on all nodal charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 4 and Theorem 1.12
(p. 9: the strong bundle and the Cauchy–Riemann section over the chart family), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])` on the family `P1GData2`.

The bundle data and the sections of `GWMemoir.P1BunC2` (charts `T_j`) and `GWMemoir.P1BunC3`
(corner charts `C_{s,j}`) carry Proposition 4.7, `ChartProps` and the filling index `6`.  The
zeros of the section are named here, in the shape of `P1GBNZeros`:

* `P1GBTZeros TF`, `P1GBCZeros CF`: the fields `hz0T, hz1T`, `hz0C, hz1C` of `P1GBNodalTC` for
  `p1bcTg`, `p1bcCg`; `p1bc_tZeros_nil`, `p1bc_cZeros_nil`: they hold when there are no such
  charts;
* **`p1bcTC`**: `P1GBNodalTC` from `P1GBTFit`, `P1GBCFit` and the two zero conditions;
* **`p1bcNodal`**, **`p1bc_chartCR`**: `P1GBNodal` from `P1GBNFit`, `P1GBTFit`, `P1GBCFit` and the
  zeros on the three kinds of nodal charts, and `P1GBChartCR` on all charts for it;
* **`p1bc_exists_fit`**: for all `nN, nT, nC` a family with `P1GBNFit`, `P1GBTFit`, `P1GBCFit`;
* **`p1bc_exists_cover`**: for every `nT` a covering family with the conclusions of
  `GWMemoir.p1gb11_exists_cover` and also `P1GBTFit`, `P1GBCFit` (the radii of `T_j` cut to
  `ntIdxRad`, which the covering argument does not use, and those of `C_{s,j}` as given by
  `GWMemoir.p1corner_exists_chart`);
* `p1bc_exists_nodal`: for `nN = nT = nC = 0` the hypotheses of `p1bcNodal` hold together.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Zeros

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (TF : P1GBTFit D) (CF : P1GBCFit D)
  (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **The zeros on the charts `T_j`**: the fields `hz0T`, `hz1T` of `P1GBNodalTC` for the section
`p1bcTg`. -/
def P1GBTZeros : Prop :=
  ∀ (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O),
    (((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).dbar jStd = 0 →
        p1bcTg TF In h322 j x = 0) ∧
      (p1bcTg TF In h322 j x = 0 →
        IsContForm ((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).u
          (((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).dbar jStd) →
        ((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj x)).dbar jStd = 0)

/-- **The zeros on the corner charts `C_{s,j}`**: the fields `hz0C`, `hz1C` of `P1GBNodalTC` for
the section `p1bcCg`. -/
def P1GBCZeros : Prop :=
  ∀ (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O),
    (((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0 →
        p1bcCg CF In h322 s j x = 0) ∧
      (p1bcCg CF In h322 s j x = 0 →
        IsContForm ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).u
          (((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd) →
        ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0)

/-- **`P1GBNodalTC` from the fitting data and the zeros on `T_j`, `C_{s,j}`**: the bundle data
`p1bcTB`, `p1bcCB`, the sections `p1bcTg`, `p1bcCg`, with Proposition 4.7, `ChartProps` and the
filling index `6` from `GWMemoir.P1BunC2`, `GWMemoir.P1BunC3`. -/
def p1bcTC (hzT : P1GBTZeros TF In h322) (hzC : P1GBCZeros CF In h322) :
    P1GBNodalTC In h322 where
  FT _ := ULift.{1} ((p1bcTFam D.CT).X 0)
  BT j := p1bcTB TF In h322 j
  gT j := p1bcTg TF In h322 j
  h47T j := p1bcT_h47 TF In h322 j
  hchT j := p1bcT_hch TF In h322 j
  hfiT j := p1bcT_hfi TF In h322 j
  hz0T j x := (hzT j x).1
  hz1T j x := (hzT j x).2
  FC _ _ := ULift.{1} ((p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC)).X 0)
  BC s j := p1bcCB CF In h322 s j
  gC s j := p1bcCg CF In h322 s j
  h47C s j := p1bcC_h47 CF In h322 s j
  hchC s j := p1bcC_hch CF In h322 s j
  hfiC s j := p1bcC_hfi CF In h322 s j
  hz0C s j x := (hzC s j x).1
  hz1C s j x := (hzC s j x).2

variable (NF : P1GBNFit D)

/-- **`P1GBNodal` on all nodal charts** from the three fitting conditions and the zeros on the
charts `N_{s,j}`, `T_j`, `C_{s,j}`. -/
def p1bcNodal (hzN : P1GBNZeros NF In h322) (hzT : P1GBTZeros TF In h322)
    (hzC : P1GBCZeros CF In h322) : P1GBNodal D In h322 :=
  p1gb14Nodal NF (p1bcTC TF CF In h322 hzT hzC) hzN

/-- **`P1GBChartCR` on all charts** for the data of `p1bcNodal`. -/
theorem p1bc_chartCR (hzN : P1GBNZeros NF In h322) (hzT : P1GBTZeros TF In h322)
    (hzC : P1GBCZeros CF In h322) :
    P1GBChartCR D In h322 (p1gbAllB (p1bcNodal TF CF In h322 NF hzN hzT hzC))
      (p1gbAllG (p1bcNodal TF CF In h322 NF hzN hzT hzC)) :=
  p1gb14_chartCR NF _ hzN

end Zeros

/-- **`P1GBTZeros` holds when there is no chart at `D₁₂₃`.** -/
theorem p1bc_tZeros_nil {nN nC : ℕ} {D : P1GData2 nN 0 nC} (TF : P1GBTFit D)
    (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) :
    P1GBTZeros TF In h322 :=
  fun j => j.elim0

/-- **`P1GBCZeros` holds when there is no corner chart.** -/
theorem p1bc_cZeros_nil {nN nT : ℕ} {D : P1GData2 nN nT 0} (CF : P1GBCFit D)
    (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) :
    P1GBCZeros CF In h322 :=
  fun _ j => j.elim0

/-! ## Witnesses -/

/-- `Λ = ball(-1, 1/2)` lies within distance `1` of `κ = -1`. -/
lemma p1bc_lam_near : ∀ κ ∈ (p1trcLam : Set ℂ), ‖κ - (-1)‖ < 1 := fun κ hκ => by
  have h : dist κ (-1) < 1 / 2 := hκ
  rw [dist_eq_norm] at h
  linarith

/-- **Families fitting the constructions on all nodal charts exist for all numbers of charts**:
as `GWMemoir.p1gb14_exists_fit`, with the radii of `T_j` cut to `ntIdxRad CT` and those of
`C_{s,j}` as given by `GWMemoir.p1corner_exists_chart`. -/
theorem p1bc_exists_fit (nN nT nC : ℕ) :
    ∃ D : P1GData2 nN nT nC, Nonempty (P1GBNFit D) ∧ P1GBTFit D ∧ P1GBCFit D := by
  obtain ⟨As, hAs, hcov⟩ := exists_atlas_openCores
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto As rfl
  obtain ⟨CT, hT1, -, hLT, -, hδT, ⟨esT, -⟩, hle, hiff, -, -⟩ := p1nb_D123
  have hE : P1TripObjE0 CT := fun v hv => ((hiff v).1 hv).2
  have hEc : P1TripEc CT := fun v hv hη => (hiff v).2 ⟨hv, hη⟩
  have hs1T : ∀ j, 1 ≤ (ntA2 CT).s0 j := fun j => (hT1 j).ge
  obtain ⟨r₁, hR₁, hS₁⟩ := p1trip_exists_rad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono
    (p1nb_dense CT) hs1T CT.hδ0 (CT.hδ 0) p1Std
  obtain ⟨ρ', hρ', hET⟩ := p1es_exists_tRad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono
    (p1nb_dense CT) hs1T p1Std (by norm_num : (0 : ℝ) < 1 / 4)
  set rT := min (min r₁ ρ') (ntIdxRad CT ntNodeDiscs_centre2) with hrTdef
  have hrT : 0 < rT := lt_min (lt_min hR₁.pos hρ') (ntIdxRad_pos CT ntNodeDiscs_centre2)
  have hRT := hR₁.rad.mono hrT ((min_le_left _ _).trans (min_le_left _ _))
  have hST := p1es_sgSig_mono hS₁ ((min_le_left _ _).trans (min_le_left _ _) : rT ≤ r₁)
  have hET' := hET.mono ((min_le_left _ _).trans (min_le_right _ _) : rT ≤ ρ')
  obtain ⟨CC₀, hC1, hL, -, -, hδC, ⟨esC, -⟩, -, -, HC⟩ := p1corner_exists_chart
  have hCC : p1gCC CC₀ CT = CC₀ := p1gCC_eq (hδC.trans hδT.symm)
  obtain ⟨rC, hrCI, hRC, hDC, -⟩ := HC p1Std isCutoff_stdCutoff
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
  have hrCI' : rC ≤ ntIdxRad (p1gCC CC₀ CT) ntNodeDiscs_centre3 := by rw [hCC]; exact hrCI
  let D : P1GData2 nN nT nC := {
    As := As, hAs := hAs, hcov := hcov, GS := GS, δs := CT.δ, h0s := CT.h0,
    hmonos := CT.hmono, hδs := CT.hδ0, CT := CT, hle := hle, hE := hE, hEc := hEc,
    hT1 := hT1, A := ntA2 CN, hA := hA, hDN := hDN, hG := hG, hσ := hσ, h1 := h1,
    cN := fun _ _ => p1Std, rN := fun _ _ => r, hRN := fun _ _ => hRN,
    hSN := fun _ _ => hSN, lT := fun _ => 1, ΛT := fun _ => (p1trcLam : Set ℂ),
    hΛT := fun _ => p1tu_lam_sub, κT := fun _ => -1, cT := fun _ => p1Std,
    rT := fun _ => rT, ρT := fun _ => 1, hRT := fun _ => hRT, hST := fun _ => hST,
    hΛo := fun _ => p1trcLam.isOpen, hκT := fun _ => p1trcLam_mem, hρT := fun _ => one_pos,
    CC₀ := CC₀, hC1 := hC1', hL := hL', κC := fun _ _ => p1Std, rC := fun _ _ => rC,
    hRC := fun _ _ => hRC', hDC := fun _ _ => hDC',
    εN := 1 / 4, εT := 1 / 4, hEN := fun _ _ => hEN', hET := fun _ => hET',
    hdNN := fun _ _ => p1es_std_sep, hdNT := fun _ _ => p1es_std_sep }
  have F : P1GBNFit D :=
    { C := CN, hA := rfl, hδ := hδT.trans hδN.symm, hs0 := hs0N, hL := hLN, hE := hEuN,
      hrR := fun _ _ => hrI, hmain := fun he => hmainN he }
  exact ⟨D, ⟨F⟩, ⟨hLT, esT, fun _ => min_le_right _ _, fun _ => p1bc_lam_near⟩,
    ⟨esC, fun _ _ => hrCI'⟩⟩

/-- **A covering family fitting the constructions on all nodal charts**: for every `nT` a family
`D : P1GData2 nN nT nC` with the conclusions of `GWMemoir.p1gb11_exists_cover` and also
`P1GBTFit D`, `P1GBCFit D`.  The construction is that of `GWMemoir.p1gb11_exists_cover`, with the
radii of `T_j` cut to `ntIdxRad CT` (the covering argument uses only the charts `N_{s,j}` and
`C_{s,j}`) and the bound `rC ≤ ntIdxRad` of `GWMemoir.p1corner_exists_chart` kept. -/
theorem p1bc_exists_cover (nT : ℕ) :
    ∃ (nN nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧ Nonempty (P1GBNFit D) ∧
      P1GBTFit D ∧ P1GBCFit D := by
  obtain ⟨As, hAs, hcov⟩ := exists_atlas_openCores
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto As rfl
  obtain ⟨CT, hT1, -, hLT, -, hδT, ⟨esT, -⟩, hle, hiff, -, -⟩ := p1nb_D123
  have hE : P1TripObjE0 CT := fun v hv => ((hiff v).1 hv).2
  have hEc : P1TripEc CT := fun v hv hη => (hiff v).2 ⟨hv, hη⟩
  have hs1T : ∀ j, 1 ≤ (ntA2 CT).s0 j := fun j => (hT1 j).ge
  -- the corner chart and the corner centres
  obtain ⟨CC₀, hC1, hL, -, -, hδC, ⟨e, hσe⟩, -, -, HC⟩ := p1corner_exists_chart
  have hCC : p1gCC CC₀ CT = CC₀ := p1gCC_eq (hδC.trans hδT.symm)
  have hσC : P1gcSig (p1gCC CC₀ CT) := by rw [hCC]; exact p1gc_sig_of_eq e hσe
  have hC1' : ∀ j, (p1gCC CC₀ CT).A.s0 j = 1 := by rw [hCC]; exact hC1
  have hL' : (p1gCC CC₀ CT).L = p1NLoc := by rw [hCC]; exact hL
  have HC' : ∀ y : S2, ∃ r, ∃ (_ : P1coRad (p1gCC CC₀ CT) (p1g2CentreD y) r)
      (_ : P1csgRad (p1gCC CC₀ CT) r), r ≤ ntIdxRad (p1gCC CC₀ CT) ntNodeDiscs_centre3 :=
    fun y => by
    obtain ⟨r, hrI, hR, hD, -⟩ := HC (p1g2CentreD y) isCutoff_stdCutoff
    rw [hCC]
    exact ⟨r, hR, hD, hrI⟩
  choose rC hRC hDC hrCI using HC'
  obtain ⟨tC, d₀, hd₀, Hcor⟩ := p1g2_C_cover (p1gCC CC₀ CT) hσC hC1' hL' isCutoff_stdCutoff
    rC hRC hDC
  have hε : (0 : ℝ) < d₀ / 4 := by positivity
  -- the charts at `D₁₂₃`
  obtain ⟨r₁, hR₁, hS₁⟩ := p1trip_exists_rad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono
    (p1nb_dense CT) hs1T CT.hδ0 (CT.hδ 0) p1Std
  obtain ⟨ρ', hρ', hET⟩ := p1es_exists_tRad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono
    (p1nb_dense CT) hs1T p1Std hε
  set rT := min (min r₁ ρ') (ntIdxRad CT ntNodeDiscs_centre2) with hrTdef
  have hrT : 0 < rT := lt_min (lt_min hR₁.pos hρ') (ntIdxRad_pos CT ntNodeDiscs_centre2)
  have hRT := hR₁.rad.mono hrT ((min_le_left _ _).trans (min_le_left _ _))
  have hST := p1es_sgSig_mono hS₁ ((min_le_left _ _).trans (min_le_left _ _) : rT ≤ r₁)
  have hET' := hET.mono ((min_le_left _ _).trans (min_le_right _ _) : rT ≤ ρ')
  -- the ghost-bubble charts
  obtain ⟨CN, hs0N, h1, -, hLN, hδN, hEuN, -, hmainN⟩ := p1gb10_chart
  have hA : IsStdNeck (ntA2 CN) := p1nb_isStdNeck CN
  have hG : GlueCharts (ntA2 CN) := p1nb_glueCharts CN
  have hσ : P1NSigDisc (ntA2 CN) := p1nb_sigDisc CN
  have hDN : P1NDense hA CT.δ CT.h0 CT.hmono := p1n_dense hA CT.δ CT.h0 CT.hmono hG CT.hδ CT.hδ0
  have hs1 : ∀ j, 1 ≤ (ntA2 CN).s0 j := fun j => (h1 j).ge
  have hs0 : ∀ j, 0 ≤ (ntA2 CN).s0 j := fun j => by rw [h1 j]; norm_num
  obtain ⟨r₂, hr₂, hS₂⟩ := p1np_exists_sigRad hA CT.δ CT.h0 CT.hmono hDN hs0
  have HN : ∀ q : P1g2K d₀, ∃ r, P1NFRad hA CT.δ CT.h0 CT.hmono hDN (p1prop7CK hd₀ q) r ∧
      P1NPSig hA CT.δ CT.h0 CT.hmono hDN r ∧
      P1esNRad hA CT.δ CT.h0 CT.hmono hDN (p1prop7CK hd₀ q) r (d₀ / 4) ∧
      r ≤ ntIdxRad CN ntNodeDiscs_centre2 := fun q => by
    obtain ⟨r₀, hR₀⟩ := p1nf_exists_rad hA CT.δ CT.h0 CT.hmono hDN hs1 CT.hδ0 (CT.hδ 0)
      (p1prop7CK hd₀ q)
    obtain ⟨ρ, hρ, hEN⟩ := p1es_exists_nRad hA CT.δ CT.h0 CT.hmono hDN hs0 (p1prop7CK hd₀ q) hε
    have hr : 0 < min (min r₀ (min r₂ ρ)) (ntIdxRad CN ntNodeDiscs_centre2) :=
      lt_min (lt_min hR₀.pos (lt_min hr₂ hρ)) (ntIdxRad_pos CN ntNodeDiscs_centre2)
    exact ⟨_, hR₀.mono hr ((min_le_left _ _).trans (min_le_left _ _)),
      hS₂.mono ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      hEN.mono ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))),
      min_le_right _ _⟩
  choose rN hRN hSN hEN hrI using HN
  obtain ⟨tN, Hnod⟩ := p1prop7_N_cover hA CT.δ CT.h0 CT.hmono hDN hG hσ CT.hδ0 isCutoff_stdCutoff h1
    (CT.hδ 0) hd₀ rN hRN hSN
  have hmid : ∀ q : P1g2K d₀, d₀ / 4 < dist (p1Pt (p1prop7CK hd₀ q) 1) (p1Pt (p1prop7CK hd₀ q) 0) :=
    fun q => p1prop7CK_mid hd₀ q
  -- the indices
  set fC : Fin tC.card → S2 := fun j => (tC.equivFin.symm j).1 with hfC
  set fN : Fin tN.card → P1g2K d₀ := fun j => (tN.equivFin.symm j).1 with hfN
  have hdN : ∀ j, 2 * (d₀ / 4) + 2 * (d₀ / 4) ≤
      dist (p1Pt (p1prop7CK hd₀ (fN j)) 0) (p1Pt (p1prop7CK hd₀ (fN j)) 2) := fun j => by
    have := (fN j).2
    change d₀ ≤ dist (fN j).1.1 (fN j).1.2 at this
    change _ ≤ dist (fN j).1.1 (fN j).1.2
    linarith
  let D : P1GData2 tN.card nT tC.card := {
    As := As, hAs := hAs, hcov := hcov, GS := GS, δs := CT.δ, h0s := CT.h0,
    hmonos := CT.hmono, hδs := CT.hδ0, CT := CT, hle := hle, hE := hE, hEc := hEc,
    hT1 := hT1, A := ntA2 CN, hA := hA, hDN := hDN, hG := hG, hσ := hσ, h1 := h1,
    cN := fun _ j => p1prop7CK hd₀ (fN j), rN := fun _ j => rN (fN j),
    hRN := fun _ j => hRN (fN j), hSN := fun _ j => hSN (fN j),
    lT := fun _ => 1, ΛT := fun _ => (p1trcLam : Set ℂ),
    hΛT := fun _ => p1tu_lam_sub, κT := fun _ => -1, cT := fun _ => p1Std,
    rT := fun _ => rT, ρT := fun _ => 1, hRT := fun _ => hRT, hST := fun _ => hST,
    hΛo := fun _ => p1trcLam.isOpen, hκT := fun _ => p1trcLam_mem, hρT := fun _ => one_pos,
    CC₀ := CC₀, hC1 := hC1', hL := hL', κC := fun _ j => p1g2CentreD (fC j),
    rC := fun _ j => rC (fC j), hRC := fun _ j => hRC (fC j), hDC := fun _ j => hDC (fC j),
    εN := d₀ / 4, εT := d₀ / 4, hEN := fun _ j => hEN (fN j), hET := fun _ => hET',
    hdNN := fun _ j => hdN j, hdNT := fun _ j => hdN j }
  have F : P1GBNFit D :=
    { C := CN, hA := rfl, hδ := hδT.trans hδN.symm, hs0 := hs0N, hL := hLN, hE := hEuN,
      hrR := fun _ j => hrI (fN j), hmain := fun he => hmainN he }
  refine ⟨tN.card, tC.card, D, (p1g2_cover_iff D).2 fun p hp => ?_, fun _ j => hmid (fN j),
    p1prop7_ends D fun _ j => hmid (fN j), ⟨e, hσe⟩, ⟨F⟩,
    ⟨hLT, esT, fun _ => min_le_right _ _, fun _ => p1bc_lam_near⟩,
    ⟨e, fun _ j => hrCI (fC j)⟩⟩
  obtain ⟨m, X, Y, rfl⟩ := p1g2_eq_cfg_of_not_conf hp
  by_cases hXY : dist X Y < d₀
  · -- a corner chart
    obtain ⟨y, hy, H⟩ := Hcor X Y hXY
    obtain ⟨j, hfj⟩ : ∃ j, fC j = y :=
      ⟨tC.equivFin ⟨y, hy⟩, by
        change (tC.equivFin.symm (tC.equivFin ⟨y, hy⟩)).1 = y
        rw [Equiv.symm_apply_apply]⟩
    subst hfj
    obtain ⟨z, hz⟩ := H m
    exact ⟨.C m j, by simp, z, p1g2_objEv_of hz⟩
  · -- a ghost-bubble chart
    obtain ⟨q, hq, H⟩ := Hnod X Y (not_lt.1 hXY)
    obtain ⟨j, hfj⟩ : ∃ j, fN j = q :=
      ⟨tN.equivFin ⟨q, hq⟩, by
        change (tN.equivFin.symm (tN.equivFin ⟨q, hq⟩)).1 = q
        rw [Equiv.symm_apply_apply]⟩
    subst hfj
    obtain ⟨s, hs⟩ := p1g2_main_surj m
    subst hs
    obtain ⟨z, hz⟩ := H s
    exact ⟨.N s j, by simp, z, p1g2_objEv_of hz⟩

/-- **`P1GBNodal` from the parts, on a family with the smooth chart alone**: the hypotheses of
`p1bcNodal` hold together there. -/
theorem p1bc_exists_nodal :
    ∃ (D : P1GData2 0 0 0) (NF : P1GBNFit D) (TF : P1GBTFit D) (CF : P1GBCFit D)
      (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)),
      P1GBNZeros NF In h322 ∧ P1GBTZeros TF In h322 ∧ P1GBCZeros CF In h322 := by
  obtain ⟨D, ⟨NF⟩, TF, CF⟩ := p1bc_exists_fit 0 0 0
  let In := p1g2_transIn_of_le D (Nat.zero_le _) (Nat.zero_le _)
  exact ⟨D, NF, TF, CF, In, p1g2_theorem_3_22_nil D In, p1gb14_zeros_of_nil NF In _,
    p1bc_tZeros_nil TF In _, p1bc_cZeros_nil CF In _⟩

end GWMemoir
