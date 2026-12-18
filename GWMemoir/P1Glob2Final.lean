import GWMemoir.P1Glob2T3

/-!
# Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` with the value `1`, from the family `P1GData2`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
genus `0`, three marked points and `Q = ℙ¹ = S²`, on the polyfold of the family of charts
`P1GData2` (`GWMemoir.P1Glob2Data`), kept apart by the evaluation, with the transition inputs
`P1G2TransIn` (`GWMemoir.P1Glob2Trans`) and Theorem 3.22 from `P1G2Proper`
(`GWMemoir.P1Glob2T3`).  The orientation part (`P1OrCarried`, `memoir_theorem_1_12_p1_pos`) is
the one of `GWMemoir.P1GlobFinal`, which does not depend on the family.

## Main results

* `p1g2_chartGood`, **`p1g2_boundary`**, **`p1g2_admitsBumpFunctions`**;
* **`memoir_theorem_1_12_p1_of_transitions2`**: the value `1`, with Theorem 3.22 as a hypothesis;
* **`memoir_theorem_1_12_p1_of_proper2`**: the value `1`, with `P1G2Proper` in place of
  Theorem 3.22; `memoir_theorem_1_12_p1_of_proper2_families` with Gromov compactness from the
  families of `P1CptFamilies`.

## Witnesses

* **`p1g2Data_const nN nT nC`**: for all `nN, nT, nC` a family `P1GData2` with `nN` ghost-bubble
  charts per stratum, `nT` charts at `D₁₂₃` and `nC` corner charts per labelling, all centred at
  `p1Std = (e₀, e₁, e₂)`, with `εN = εT = 1/4` (`d(e₀, e₂) ≥ 1`, `p1es_std_sep`);
* **`p1g2_transIn_of_le`**: the transition inputs hold for every family with at most one
  ghost-bubble chart per stratum, at most one chart at `D₁₂₃` and no corner chart; so
  **`p1g2_theorem_3_13_one`**: Theorem 3.13 holds for the families `P1GData2 1 1 0` (the smooth
  chart, three ghost-bubble charts, one chart at `D₁₂₃`) with no input;
* `p1g2_proper_nil`, `p1g2_theorem_3_22_nil`, **`p1g2_exists_data_proper`**: the smooth chart
  alone.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. The charts are `P1ChartGood` -/

section Good

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **Every chart of the family is `P1ChartGood`**: degeneracy index `0` and charts with
level-`0` norm dominated by a Hilbert norm. -/
theorem p1g2_chartGood : ∀ i, P1ChartGood (p1g2Unif D i).P
  | .sm => p1_chartGood_smUnif D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d
  | .N s j => p1_chartGood_npUnif D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
      isCutoff_stdCutoff s (D.hRN s j) (D.hSN s j) D.h1
  | .T j => p1_chartGood_trip1Unif D.CT D.hle isCutoff_stdCutoff (D.hΛT j) (D.hRT j) (D.hST j)
      D.hE D.hT1 (D.hΛo j) (D.hκT j) (D.hρT j)
  | .C s j => p1_chartGood_cornerUnif D.CC D.hC1 D.hL isCutoff_stdCutoff (D.hRC s j) (D.hDC s j)
      (p1cdTau s)

/-- Every uniformizer of the construction `p1g2UC` is `P1ChartGood`. -/
theorem p1g2_chartGood_F : ∀ α, ∀ Φ ∈ (p1g2UC D).F α, P1ChartGood Φ.P :=
  p1_chartGood_t4gUC (p1g2_chartGood D)

end Good

/-! ## 2. The value `1` on the polyfold of the charts -/

section Final

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
variable {k : ℕ} {δ : ℝ} {k' : ℕ} {δ' : ℝ}
  {V : (p1g2GCT D In h322).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (p1g2SZ D In h322)}
  {h339 : Proposition_3_39 Fb} {L : StableMapLabel omS2 3 k δ (p1g2Cat D)}
  {ιV : FibreRepresentation omS2 3 k δ L V.toBanachFunctor jStd k' δ'} {hd : DbarInDom ιV}
  {c : (ofProposition_3_39 Fb h339).BundleCoveringFamily}

/-- **`∂Z = ∅`** for every strong bundle over the polyfold of the charts. -/
theorem p1g2_boundary :
    (gwBundle (p1g2TF D) (p1g2LF D) Fb h339 c).polyfold.boundary = ∅ :=
  p1_boundary_of_charts (p1g2_chartGood_F D) c

/-- **`Z` admits sc-smooth bump functions** for every strong bundle over the polyfold of the
charts. -/
theorem p1g2_admitsBumpFunctions :
    (gwBundle (p1g2TF D) (p1g2LF D) Fb h339 c).polyfold.AdmitsBumpFunctions :=
  p1_admitsBumpFunctions_of_charts (p1g2_chartGood_F D) c

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
the polyfold built from the family `D : P1GData2` with the transition inputs `In` and Theorem
3.22 (`h322`), under the hypotheses of `memoir_theorem_1_12_p1_of_transitions`: `Z` admits
sc-smooth bump functions, `∂Z = ∅`, and there is a control pair such that every admissible
perturbation inherited from `o` gives `∫_{S(∂̄_J, P)} ev^*τ = 1`. -/
theorem memoir_theorem_1_12_p1_of_transitions2 (τD : P1DiscData)
    (h : CRProps Fb h339 ιV hd c)
    (hcs : GromovCompactness (p1g2TF D) (p1g2LF D) Fb h339 ιV hd c h)
    (o : OrientationRep (dbarSection (p1g2TF D) (p1g2LF D) Fb h339 ιV hd c h))
    (ho : o.a = sectionRepOfFunctor (gwStructure (p1g2TF D) (p1g2LF D) Fb h339 c) rfl _
      (dbarFunctor_mem_fredholm h).1)
    (hidx : Index_4_6 o 6)
    (hev : Evaluation_ScSmooth E2 S2 (p1g2_hasClassUniformizers D) (p1g2_theorem_3_13 D In)
      t4g_csClosed t4g_pointFinite h322 (p1g2_theorem_1_6_sc D _) L)
    (htr : IsTransversal (A := (gwStructure (p1g2TF D) (p1g2LF D) Fb h339 c).A)
      (dbarFunctor Fb h339 ιV hd c)
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) Fb h339 c).A))
    (hgp : IsInGeneralPosition (gwStructure (p1g2TF D) (p1g2LF D) Fb h339 c).A
      (dbarFunctor Fb h339 ιV hd c)
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) Fb h339 c).A))
    (obj : (Fin 3 → E2) → (gwStructure (p1g2TF D) (p1g2LF D) Fb h339 c).A.Obj)
    (ha : P1SmFamily (p1g2TF D) (p1g2LF D) Fb h339 L ιV hd c hev obj)
    (hb : P1SolCover (p1g2TF D) (p1g2LF D) Fb h339 L ιV hd c obj)
    (hcar : P1OrCarried D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs
      D.rSm_le_reg h o obj) :
    (gwBundle (p1g2TF D) (p1g2LF D) Fb h339 c).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF D) (p1g2LF D) Fb h339 c).polyfold.boundary = ∅ ∧
    P1Value h o (gwEv hev c) τD 1 ∧ (1 : ℝ) ≠ 0 :=
  ⟨p1g2_admitsBumpFunctions D In h322, p1g2_boundary D In h322,
    memoir_theorem_1_12_p1_pos D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs
      D.rSm_le_reg τD h (p1g2_admitsBumpFunctions D In h322) (p1g2_boundary D In h322) hcs o ho
      hidx hev htr hgp obj ha hb hcar, one_ne_zero⟩

end Final

section FinalP

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D) (P : P1G2Proper D)
variable {k : ℕ} {δ : ℝ} {k' : ℕ} {δ' : ℝ}
  {V : (p1g2GCT D In (p1g2_theorem_3_22 D In P)).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (p1g2SZ D In (p1g2_theorem_3_22 D In P))}
  {h339 : Proposition_3_39 Fb} {L : StableMapLabel omS2 3 k δ (p1g2Cat D)}
  {ιV : FibreRepresentation omS2 3 k δ L V.toBanachFunctor jStd k' δ'} {hd : DbarInDom ιV}
  {c : (ofProposition_3_39 Fb h339).BundleCoveringFamily}

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
the polyfold built from the family `D : P1GData2` with the transition inputs `In`, with Theorem
3.22 from `P1G2Proper` (`p1g2_theorem_3_22`). -/
theorem memoir_theorem_1_12_p1_of_proper2 (τD : P1DiscData)
    (h : CRProps Fb h339 ιV hd c)
    (hcs : GromovCompactness (p1g2TF D) (p1g2LF D) Fb h339 ιV hd c h)
    (o : OrientationRep (dbarSection (p1g2TF D) (p1g2LF D) Fb h339 ιV hd c h))
    (ho : o.a = sectionRepOfFunctor (gwStructure (p1g2TF D) (p1g2LF D) Fb h339 c) rfl _
      (dbarFunctor_mem_fredholm h).1)
    (hidx : Index_4_6 o 6)
    (hev : Evaluation_ScSmooth E2 S2 (p1g2_hasClassUniformizers D) (p1g2_theorem_3_13 D In)
      t4g_csClosed t4g_pointFinite (p1g2_theorem_3_22 D In P) (p1g2_theorem_1_6_sc D _) L)
    (htr : IsTransversal (A := (gwStructure (p1g2TF D) (p1g2LF D) Fb h339 c).A)
      (dbarFunctor Fb h339 ιV hd c)
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) Fb h339 c).A))
    (hgp : IsInGeneralPosition (gwStructure (p1g2TF D) (p1g2LF D) Fb h339 c).A
      (dbarFunctor Fb h339 ιV hd c)
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) Fb h339 c).A))
    (obj : (Fin 3 → E2) → (gwStructure (p1g2TF D) (p1g2LF D) Fb h339 c).A.Obj)
    (ha : P1SmFamily (p1g2TF D) (p1g2LF D) Fb h339 L ιV hd c hev obj)
    (hb : P1SolCover (p1g2TF D) (p1g2LF D) Fb h339 L ιV hd c obj)
    (hcar : P1OrCarried D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs
      D.rSm_le_reg h o obj) :
    (gwBundle (p1g2TF D) (p1g2LF D) Fb h339 c).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF D) (p1g2LF D) Fb h339 c).polyfold.boundary = ∅ ∧
    P1Value h o (gwEv hev c) τD 1 ∧ (1 : ℝ) ≠ 0 :=
  memoir_theorem_1_12_p1_of_transitions2 D In (p1g2_theorem_3_22 D In P) τD h hcs o ho hidx hev
    htr hgp obj ha hb hcar

/-- **The same with Gromov compactness from the families** (`p1_gromovCompactness_of_families`):
the input `hcs` replaced by `P1CptFamilies`. -/
theorem memoir_theorem_1_12_p1_of_proper2_families (τD : P1DiscData)
    (h : CRProps Fb h339 ιV hd c)
    (F : P1CptFamilies (p1g2TF D) (p1g2LF D) Fb h339 L ιV hd c)
    (o : OrientationRep (dbarSection (p1g2TF D) (p1g2LF D) Fb h339 ιV hd c h))
    (ho : o.a = sectionRepOfFunctor (gwStructure (p1g2TF D) (p1g2LF D) Fb h339 c) rfl _
      (dbarFunctor_mem_fredholm h).1)
    (hidx : Index_4_6 o 6)
    (hev : Evaluation_ScSmooth E2 S2 (p1g2_hasClassUniformizers D) (p1g2_theorem_3_13 D In)
      t4g_csClosed t4g_pointFinite (p1g2_theorem_3_22 D In P) (p1g2_theorem_1_6_sc D _) L)
    (htr : IsTransversal (A := (gwStructure (p1g2TF D) (p1g2LF D) Fb h339 c).A)
      (dbarFunctor Fb h339 ιV hd c)
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) Fb h339 c).A))
    (hgp : IsInGeneralPosition (gwStructure (p1g2TF D) (p1g2LF D) Fb h339 c).A
      (dbarFunctor Fb h339 ιV hd c)
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) Fb h339 c).A))
    (obj : (Fin 3 → E2) → (gwStructure (p1g2TF D) (p1g2LF D) Fb h339 c).A.Obj)
    (ha : P1SmFamily (p1g2TF D) (p1g2LF D) Fb h339 L ιV hd c hev obj)
    (hb : P1SolCover (p1g2TF D) (p1g2LF D) Fb h339 L ιV hd c obj)
    (hcar : P1OrCarried D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs
      D.rSm_le_reg h o obj) :
    (gwBundle (p1g2TF D) (p1g2LF D) Fb h339 c).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF D) (p1g2LF D) Fb h339 c).polyfold.boundary = ∅ ∧
    P1Value h o (gwEv hev c) τD 1 ∧ (1 : ℝ) ≠ 0 :=
  memoir_theorem_1_12_p1_of_proper2 D In P τD h (p1_gromovCompactness_of_families h F) o ho
    hidx hev htr hgp obj ha hb hcar

end FinalP

/-! ## 3. Witnesses -/

section Witness

/-- **A family `P1GData2` with `nN, nT, nC` nodal charts of each kind**, all centred at
`p1Std = (e₀, e₁, e₂)`: the tree chart of `p1nb_D123` at `D₁₂₃` (weights `nodeWeights`,
`P1TripObjE0`, `P1TripEc`) with `Λ₀ = p1trcLam`, `κ₀ = -1`, `λ = 1`, `ρ = 1`; the corner chart of
`p1corner_exists_chart` (also with the weights `nodeWeights`); an atlas of `twoSpheres` of
`p1n_exists_atlas`; an atlas of `sphere3` with open cores; radii with the evaluation radii
`εN = εT = 1/4`, and `2 · 1/4 + 2 · 1/4 ≤ d(e₀, e₂)` (`p1es_std_sep`). -/
theorem p1g2Data_const (nN nT nC : ℕ) : Nonempty (P1GData2 nN nT nC) := by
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
  obtain ⟨A, hA, h1, hG, -, -, hσ⟩ := p1n_exists_atlas
  have hDN : P1NDense hA CT.δ CT.h0 CT.hmono := p1n_dense hA CT.δ CT.h0 CT.hmono hG CT.hδ CT.hδ0
  have hs1 : ∀ j, 1 ≤ A.s0 j := fun j => (h1 j).ge
  have hs0 : ∀ j, 0 ≤ A.s0 j := fun j => by rw [h1 j]; norm_num
  obtain ⟨r₀, hR₀⟩ := p1nf_exists_rad hA CT.δ CT.h0 CT.hmono hDN hs1 CT.hδ0 (CT.hδ 0) p1Std
  obtain ⟨r₂, hr₂, hS₂⟩ := p1np_exists_sigRad hA CT.δ CT.h0 CT.hmono hDN hs0
  obtain ⟨ρ, hρ, hEN⟩ := p1es_exists_nRad hA CT.δ CT.h0 CT.hmono hDN hs0 p1Std
    (by norm_num : (0 : ℝ) < 1 / 4)
  set r := min r₀ (min r₂ ρ) with hrdef
  have hr : 0 < r := lt_min hR₀.pos (lt_min hr₂ hρ)
  have hRN := hR₀.mono hr (min_le_left _ _)
  have hSN := hS₂.mono ((min_le_right _ _).trans (min_le_left _ _) : r ≤ r₂)
  have hEN' := hEN.mono ((min_le_right _ _).trans (min_le_right _ _) : r ≤ ρ)
  have hRC' : P1coRad (p1gCC CC₀ CT) p1Std rC := by rw [hCC]; exact hRC
  have hDC' : P1csgRad (p1gCC CC₀ CT) rC := by rw [hCC]; exact hDC
  have hC1' : ∀ j, (p1gCC CC₀ CT).A.s0 j = 1 := by rw [hCC]; exact hC1
  have hL' : (p1gCC CC₀ CT).L = p1NLoc := by rw [hCC]; exact hL
  exact ⟨{
    As := As, hAs := hAs, hcov := hcov, GS := GS, δs := CT.δ, h0s := CT.h0,
    hmonos := CT.hmono, hδs := CT.hδ0, CT := CT, hle := hle, hE := hE, hEc := hEc,
    hT1 := hT1, A := A, hA := hA, hDN := hDN, hG := hG, hσ := hσ, h1 := h1,
    cN := fun _ _ => p1Std, rN := fun _ _ => r, hRN := fun _ _ => hRN,
    hSN := fun _ _ => hSN, lT := fun _ => 1, ΛT := fun _ => (p1trcLam : Set ℂ),
    hΛT := fun _ => p1tu_lam_sub, κT := fun _ => -1, cT := fun _ => p1Std,
    rT := fun _ => min r₁ ρ', ρT := fun _ => 1, hRT := fun _ => hRT, hST := fun _ => hST,
    hΛo := fun _ => p1trcLam.isOpen, hκT := fun _ => p1trcLam_mem, hρT := fun _ => one_pos,
    CC₀ := CC₀, hC1 := hC1', hL := hL', κC := fun _ _ => p1Std, rC := fun _ _ => rC,
    hRC := fun _ _ => hRC', hDC := fun _ _ => hDC',
    εN := 1 / 4, εT := 1 / 4, hEN := fun _ _ => hEN', hET := fun _ => hET',
    hdNN := fun _ _ => p1es_std_sep, hdNT := fun _ _ => p1es_std_sep }⟩

/-- **The transition inputs hold for every family with at most one ghost-bubble chart per
stratum, at most one chart at `D₁₂₃` and no corner chart**: every field of `P1G2TransIn` is
about a pair `j < j'` of charts of one kind or about a corner chart. -/
theorem p1g2_transIn_of_le {nN nT : ℕ} (D : P1GData2 nN nT 0) (hN : nN ≤ 1) (hT : nT ≤ 1) :
    P1G2TransIn D where
  csmInv _ j := j.elim0
  offNN _ j j' h := absurd h (fun h' => by
    have h1 := j'.isLt
    have h2 : (j : ℕ) < j' := h'
    omega)
  offNC _ _ _ j := j.elim0
  offTT j j' h := absurd h (fun h' => by
    have h1 := j'.isLt
    have h2 : (j : ℕ) < j' := h'
    omega)
  offTC _ _ j := j.elim0
  offCC _ j := j.elim0

/-- **Memoir Theorem 3.13 for the families `P1GData2 1 1 0`, with no input**: the smooth chart,
one ghost-bubble chart for each stratum and one chart at `D₁₂₃`; the pairs `(N_s, N_{s'})` and
`(N_s, T)` have no isomorphic objects, and the pairs with `Ψ_sm` have the chart maps
`p1g2_chartTo_N`, `p1g2_chartTo_T`. -/
theorem p1g2_theorem_3_13_one (D : P1GData2 1 1 0) :
    Theorem_3_13 (p1g2UC D) (p1g2CS D) :=
  p1g2_theorem_3_13 D (p1g2_transIn_of_le D le_rfl le_rfl)

/-- **A family with nodal charts and its transition inputs exist**: `P1GData2 1 1 0`. -/
theorem p1g2_exists_data_transIn_one : ∃ D : P1GData2 1 1 0, Nonempty (P1G2TransIn D) :=
  let ⟨D⟩ := p1g2Data_const 1 1 0
  ⟨D, ⟨p1g2_transIn_of_le D le_rfl le_rfl⟩⟩

/-- **`P1G2Proper` holds for every family with the smooth chart alone.** -/
theorem p1g2_proper_nil (D : P1GData2 0 0 0) : P1G2Proper D where
  ends i hi _ := by
    cases i with
    | sm => exact absurd rfl hi
    | N _ j => exact j.elim0
    | T j => exact j.elim0
    | C _ j => exact j.elim0
  smAt i hi _ _ := by
    cases i with
    | sm => exact absurd rfl hi
    | N _ j => exact j.elim0
    | T j => exact j.elim0
    | C _ j => exact j.elim0
  nodal i _ hm _ _ := by
    cases i with
    | sm => exact absurd rfl (p1g2_ne_sm_of_meet hm).1
    | N _ j => exact j.elim0
    | T j => exact j.elim0
    | C _ j => exact j.elim0

/-- **Theorem 3.22 holds for every family with the smooth chart alone**, for its transition
inputs. -/
theorem p1g2_theorem_3_22_nil (D : P1GData2 0 0 0) (In : P1G2TransIn D) :
    Theorem_3_22 (p1g2UC D) (p1g2TD D In) :=
  p1g2_theorem_3_22 D In (p1g2_proper_nil D)

/-- **The data of `memoir_theorem_1_12_p1_of_proper2` up to the bundle exist**: a family with
its transition inputs and `P1G2Proper`, hence with Theorem 3.22. -/
theorem p1g2_exists_data_proper :
    ∃ (D : P1GData2 0 0 0) (In : P1G2TransIn D), P1G2Proper D ∧
      Theorem_3_22 (p1g2UC D) (p1g2TD D In) :=
  let ⟨D⟩ := p1g2Data_const 0 0 0
  let In := p1g2_transIn_of_le D (Nat.zero_le _) (Nat.zero_le _)
  ⟨D, In, p1g2_proper_nil D, p1g2_theorem_3_22_nil D In⟩

end Witness

end GWMemoir
