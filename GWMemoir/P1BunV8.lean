import GWMemoir.P1BunV7

/-!
# The two fibre maps at the glued points of the nodal charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8 (pp. 14–15), §3
(Theorem 3.5) and Lemma 3.17 (pp. 72–74).

Let `χ` be a holomorphic diffeomorphism of `S²`, `p` a triple and `A'` an atlas of `S²`. At a point
of a nodal chart with all gluing parameters `≠ 0` whose stable map is near `M_p ∘ χ` in the sense of
`P1bvgNear`, the forms along the stable maps of the chart and the forms along the sections near
`M_p` correspond through fibre maps which are sc-smooth in all variables, on `[0]` and on `[1]`.

* **`p1bvg_loc_N`**, **`p1bvg_loc_T`**, **`p1bvg_loc_C`**: `P1bvgOut` and `P1bvgIn` at the glued
  points of `N_{s,j}`, `T_j`, `C_{s,j}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The smooth diffeomorphisms of `S²`. -/
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The charts `N_{s,j}` -/

section N

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (s : Fin 3) (j : Fin nN)
  (hrN : D.rN s j ≤ p1bzRadF NF)

local notation "ΦN" => p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam NF.C)

/-- `(l, y) ↦ Θ_{a(l)}(y)` is smooth. -/
lemma p1bvg_sΘ_N (s : Fin 3) {l : Fin 8 → ℝ} (h : l ∈ p1g14LamU) (y : S2) :
    ContMDiffAt (𝓘(ℝ, Fin 8 → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : (Fin 8 → ℝ) × S2 => p1nsTh s (p1nsEnc.symm q.1).1 q.2) (l, y) := by
  have ha : ContDiff ℝ ∞ fun l : Fin 8 → ℝ => (p1nsEnc.symm l).1 :=
    contDiff_fst.comp p1nsEnc.symm.contDiff
  have hin : ContMDiffAt (𝓘(ℝ, Fin 8 → ℝ).prod 𝓘(ℝ, E2)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) ∞
      (fun q : (Fin 8 → ℝ) × S2 => ((p1nsEnc.symm q.1).1, q.2)) (l, y) :=
    (ContMDiffAt.comp (g := fun l : Fin 8 → ℝ => (p1nsEnc.symm l).1)
      (f := fun q : (Fin 8 → ℝ) × S2 => q.1) (l, y) ha.contMDiff.contMDiffAt
      contMDiffAt_fst).prodMk contMDiffAt_snd
  refine (ContMDiffAt.comp (g := p1nsThf s) (l, y) (contMDiffAt_p1nsThf s h y)
    hin).congr_of_eventuallyEq ?_
  have hU : IsOpen {q : (Fin 8 → ℝ) × S2 | q.1 ∈ p1g14LamU} :=
    isOpen_p1g14LamU.preimage continuous_fst
  filter_upwards [hU.mem_nhds h] with q hq
  exact p1nsTh_eq_f s hq q.2

/-- The glued point for the triple `M_p⁻¹ M_c`. -/
lemma p1bvg_T_N (c p : p1Conf3) (y : (p1gbΨ D In h322 (.N s j)).O) (ha0 : y.down.1.1 ≠ 0)
    (z : S2) : p1g14Tx (p1bvgConf c p) D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s y.down.1 z =
      p1Mob (p1bvgConf c p) (p1bu1G y.down.1.1 (p1bvEtaN In h322 s j y)
        (p1nsTh s y.down.1.1 z)) := by
  have ha := p1bvg_mem_N In h322 ha0
  rw [p1g14_Tx_eq s y.down ha0]
  have e : p1Mob (p1nstWx s y.down ha0) z = t4kM y.down.1.1 (p1nsTh s y.down.1.1 z) := by
    have h1 : p1bvtMh y.down.1.1 (p1nsTh s y.down.1.1) z = p1nsMW s y.down.1.1 z := by
      rw [p1bvg_Mh_N]
    refine Eq.trans ?_ h1.symm
    rw [p1nsMW_apply, p1nsW_eq s ha]
  rw [e]
  change p1Mob (p1bvgConf c p) (p1NGl stdCutoff y.down.1.1 (p1NPre p1NLoc
      (p1bvEtaN In h322 s j y)) (nodeSa_mobInv (nodeSa_c y.down.1.1) (t4kM y.down.1.1
        (p1nsTh s y.down.1.1 z)))) = _
  have h2 : nodeSa_mobInv (nodeSa_c y.down.1.1) (t4kM y.down.1.1 (p1nsTh s y.down.1.1 z)) =
      p1nsTh s y.down.1.1 z := by
    rw [← t4kM_symm_eq ha]
    exact (t4kM y.down.1.1).symm_apply_apply _
  rw [h2]

/-- **The two fibre maps at a glued point of `N_{s,j}`.** -/
theorem p1bvg_loc_N {χ : S2D} (hχ : P1BvgHol χ) (p : p1Conf3)
    {A' : SectionAtlas (E := E2) sphere3 ncMU} (hA' : DiscsInCharts A')
    {x : (p1gbΨ D In h322 (.N s j)).O} (ha0 : x.down.1.1 ≠ 0)
    (hn : P1bvgNear χ p A' (p1bz7Ob D (.N s j) x)) :
    P1bvgOut (ΦN) (fun y : (p1gbΨ D In h322 (.N s j)).O => p1bz7Ob D (.N s j) y)
        (fun y => (p1bz12N NF In h322 s j hrN y).Rep) χ p hA' D.δs D.h0s D.hmonos x ∧
      P1bvgIn (ΦN) (fun y : (p1gbΨ D In h322 (.N s j)).O => p1bz7Ob D (.N s j) y)
        (fun y => (p1bz12N NF In h322 s j hrN y).Rep) χ p hA' D.δs D.h0s D.hmonos x := by
  have ha₀ := p1bvg_mem_N In h322 ha0
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto A' rfl
  obtain ⟨φ, hh₀, hw₀⟩ := hn
  obtain ⟨E₀, F₀, An₀, K₀⟩ := p1bvg_pt_N NF In h322 s j hrN ha0 NF.hs0
    (p1bv_small_N (NF := NF) x.down.2)
  set T : (parDom ℂ (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)) 0 → S2 → S2 := fun u =>
    p1g14Tx (p1bvgConf (D.cN s j) p) D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s u with hTdef
  have hT₀ : p1bvgT p φ = T x.down.1 := funext fun y =>
    (K₀.T_eq φ y).trans (p1bvg_T_N In h322 s j (D.cN s j) p x ha0 y).symm
  rw [hT₀] at hh₀ hw₀
  obtain ⟨As, -, hDu⟩ := exists_atlas_two contMDiff_ncMU.continuous χ.continuous
  obtain ⟨B, F, U, hBo, hBΛ, hF, hUo, hxU, hUB, hUp⟩ := p1g14_fwd_raw D.hA D.CT.δ D.CT.h0
    D.CT.hmono D.hDN D.hG s D.h1 χ.contMDiff hDu D.δs D.h0s D.hmonos (c := p1bvgConf (D.cN s j) p) ha₀ hh₀
  have hdU : IsScDomain (parDom ℂ (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)) U :=
    (relOpen_of_isOpen hUo).isScDomain
  have hF' := ((p1ncbIncl (sectionsDense_of_discsInCharts rfl sphere3_chartsOnto χ.contMDiff
    (reAtlasD (χ : S2 → S2) As hDu) discsInCharts_reAtlasD D.δs D.h0s D.hmonos)).isScSmooth
    (isScDomain_univ _)).comp hdU (isScDomain_univ _) (hF.of_subset hdU hUB) (mapsTo_univ _ _)
  obtain ⟨O₁⟩ := p1bvgN_exists_ops NF.C A' D.δs D.h0s D.hmonos s NF.hs0 ha₀
  obtain ⟨O, -⟩ := P1BvtOps.toG NF.C O₁
  have hlU : ∀ u ∈ U, u.1 ∈ t4kΛ := fun u hu => hBΛ (hUB hu)
  have hll : ∀ u, p1nsEnc.symm (p1nsLamOp D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s 0 u) =
      (u.1, p1nstEvLin D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s u) := fun u => by
    rw [p1nsLamOp_zero, p1nsEnc_symm_lam]
  have hl0 : p1nsLamOp D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s 0 x.down.1 ≠ 0 := fun h => ha0 (by
    have h1 := congrArg Prod.fst (hll x.down.1)
    rw [h, map_zero] at h1
    exact h1.symm)
  have hsa : ∀ᶠ l' in 𝓝 (p1nsLamOp D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s 0 x.down.1),
      (p1nsEnc.symm l').1 ∈ t4kΛ ∧ ∀ y : S2,
      ContMDiffAt (𝓘(ℝ, Fin 8 → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
        (fun q : (Fin 8 → ℝ) × S2 => p1nsTh s (p1nsEnc.symm q.1).1 q.2) (l', y) := by
    have hl₀ : p1nsLamOp D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s 0 x.down.1 ∈ p1g14LamU := by
      change (p1nsEnc.symm _).1 ∈ t4kΛ
      rw [hll]; exact ha₀
    filter_upwards [isOpen_p1g14LamU.mem_nhds hl₀] with l' hl'
    exact ⟨hl', fun y => p1bvg_sΘ_N s hl' y⟩
  obtain ⟨G', hG'o, hxG', A, Bm, hA, hB, H⟩ := p1bvg_side (dα := D.d) (X := sphTree2.X)
    (Y := ntFib NF.C) (Rp := p1bvgRpN NF.C)
    (An := IsAntiOff jStd sphTree2.X ntCentre2.fold) (αp := fun a : ℂ => a)
    (Θ := fun a : ℂ => p1nsTh s a) (dn := fun _ F => F) (up := fun _ F => F)
    (η := fun u => p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN u.2) (T := T)
    (S := p1gb10O D s j) hχ (D.cN s j) p hA' GS hUo hxU x.down.2
    ((p1nsLamOp D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s).isScSmooth hdU)
    (πa := fun l => (p1nsEnc.symm l).1) (πΘ := fun l => p1nsTh s (p1nsEnc.symm l).1)
    hl0 (fun u _ _ => congrArg Prod.fst (hll u))
    (fun u _ _ => congrArg (p1nsTh s) (congrArg Prod.fst (hll u)))
    hsa (fun u hu _ => hlU u hu) (fun u hu _ => p1bu1_holo_Th s u.1)
    (fun u hu hS y => p1bvg_T_N In h322 s j (D.cN s j) p ⟨⟨u, hS⟩⟩ (hlU u hu).1 y)
    (fun u hu _ => p1g14_continuous_Tx s (hlU u hu)) (fun u hu _ => (hUp u hu).1) hDu hF'
    (fun u hu _ => (hUp u hu).2.2) hw₀ O (fun _ _ _ => rfl) (fun F F' x x' h h' => IsFormRep.add h h')
    (fun _ _ F hF _ => hF)
  have hGU : IsOpen (G' ∩ U) := hG'o.inter hUo
  have key := fun (y : (p1gbΨ D In h322 (.N s j)).O) (hy : y.down.1 ∈ G' ∩ U) =>
    let hy0 : y.down.1.1 ≠ 0 := (hlU _ hy.2).1
    p1bvg_pt_N NF In h322 s j hrN hy0 NF.hs0 (p1bv_small_N (NF := NF) y.down.2)
  refine ⟨⟨G' ∩ U, A, hGU, ⟨hxG', hxU⟩, hA.mono hGU inter_subset_left, fun y hy v ζ hv => ?_⟩,
    ⟨G' ∩ U, Bm, hGU, ⟨hxG', hxU⟩, hB.mono hGU inter_subset_left, fun y hy w ζ hw => ?_⟩⟩
  · obtain ⟨E, Fm, An, K⟩ := key y hy
    exact (H y.down.1 hy.1 y.down.2 K).1 v ζ hv
  · obtain ⟨E, Fm, An, K⟩ := key y hy
    exact (H y.down.1 hy.1 y.down.2 K).2 w ζ hw

end N

/-! ## 2. The charts `T_j` -/

section T

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (TF : P1GBTFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (j : Fin nT) (hrT : D.rT j ≤ p1bwTRad TF)

local notation "ΦT" => p1bcTFam D.CT

/-- `(l, y) ↦ Θ_T(a(l), κ₀ + λ(l))(y)` is smooth. -/
lemma p1bvg_sΘ_T (l κ₀ : ℂ) {L : Fin 10 → ℝ} (h : L ∈ p1g35LamU l κ₀) (y : S2) :
    ContMDiffAt (𝓘(ℝ, Fin 10 → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : (Fin 10 → ℝ) × S2 =>
        p1bvThT l (p1tsEnc.symm q.1).1.1 (κ₀ + (p1tsEnc.symm q.1).1.2) q.2) (L, y) := by
  have ha : ContDiff ℝ ∞ fun L : Fin 10 → ℝ => (p1tsEnc.symm L).1.1 :=
    contDiff_fst.comp (contDiff_fst.comp p1tsEnc.symm.contDiff)
  have hk : ContDiff ℝ ∞ fun L : Fin 10 → ℝ => κ₀ + (p1tsEnc.symm L).1.2 :=
    contDiff_const.add (contDiff_snd.comp (contDiff_fst.comp p1tsEnc.symm.contDiff))
  have hin : ContMDiffAt (𝓘(ℝ, Fin 10 → ℝ).prod 𝓘(ℝ, E2))
      (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))) ∞
      (fun q : (Fin 10 → ℝ) × S2 =>
        ((p1tsEnc.symm q.1).1.1, κ₀ + (p1tsEnc.symm q.1).1.2, q.2)) (L, y) :=
    (ContMDiffAt.comp (g := fun L : Fin 10 → ℝ => (p1tsEnc.symm L).1.1)
      (f := fun q : (Fin 10 → ℝ) × S2 => q.1) (L, y) ha.contMDiff.contMDiffAt
      contMDiffAt_fst).prodMk ((ContMDiffAt.comp
        (g := fun L : Fin 10 → ℝ => κ₀ + (p1tsEnc.symm L).1.2)
        (f := fun q : (Fin 10 → ℝ) × S2 => q.1) (L, y) hk.contMDiff.contMDiffAt
        contMDiffAt_fst).prodMk contMDiffAt_snd)
  have hT := ContMDiffAt.comp (g := p1tsThf l) (I' := 𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)))
    (f := fun q : (Fin 10 → ℝ) × S2 =>
      ((p1tsEnc.symm q.1).1.1, κ₀ + (p1tsEnc.symm q.1).1.2, q.2)) (L, y)
    (contMDiffAt_p1tsThf l h.1 h.2 y) hin
  refine hT.congr_of_eventuallyEq ?_
  have hc : Continuous fun q : (Fin 10 → ℝ) × S2 => (p1tsEnc.symm q.1).1.1 :=
    ha.continuous.comp continuous_fst
  filter_upwards [(isOpen_t4kΛ.preimage hc).mem_nhds h.1] with q hq
  exact p1tsTh_eq_f l hq _ _

/-- The glued point for a triple `c'`. -/
lemma p1bvg_T_T (c' : p1Conf3) (y : (p1gbΨ D In h322 (.T j)).O) (ha0 : p1bvTa In h322 j y ≠ 0)
    (z : S2) : p1g36Tx D.CT D.hle (D.lT j) (D.κT j) c' y.down.1 z =
      p1Mob c' (p1bu1G (p1bvTa In h322 j y) (ntKEta D.CT y.down.1.2) (p1bvTΘ In h322 j y z)) := by
  have ha := p1bvg_mem_T In h322 ha0
  have h := p1g38_Tx_eq D j y ha0 z
  have e : p1Mob (p1tstWx (p1g38_lam D j y) (p1g38X D j y) ha0) z =
      p1bvtMh (p1bvTa In h322 j y) (p1bvTΘ In h322 j y) z := p1tst_W_eq ha0 _ _ z
  rw [e] at h
  have h2 := h.trans (congrFun (p1bz13T_u In h322 j y ha) _)
  have h3 : p1bz12U (p1bvTa In h322 j y) (ntKEta D.CT y.down.1.2) (p1MobAut (D.cT j))
      (p1bvtMh (p1bvTa In h322 j y) (p1bvTΘ In h322 j y) z) =
      p1Mob (D.cT j) (p1bu1G (p1bvTa In h322 j y) (ntKEta D.CT y.down.1.2)
        (p1bvTΘ In h322 j y z)) := by
    change p1Mob (D.cT j) (p1bu1G _ _ ((t4kM (p1bvTa In h322 j y)).symm
      (t4kM (p1bvTa In h322 j y) (p1bvTΘ In h322 j y z)))) = _
    rw [(t4kM (p1bvTa In h322 j y)).symm_apply_apply]
  have h4 := congrArg (p1MobInv (D.cT j)) (h2.trans h3)
  rw [p1MobInv_p1Mob] at h4
  rw [← h4]
  exact congrArg (p1Mob c') (p1MobInv_p1Mob (D.cT j) _).symm

/-- **The two fibre maps at a glued point of `T_j`.** -/
theorem p1bvg_loc_T {χ : S2D} (hχ : P1BvgHol χ) (p : p1Conf3)
    {A' : SectionAtlas (E := E2) sphere3 ncMU} (hA' : DiscsInCharts A')
    {x : (p1gbΨ D In h322 (.T j)).O} (ha0 : p1bvTa In h322 j x ≠ 0)
    (hn : P1bvgNear χ p A' (p1bz7Ob D (.T j) x)) :
    P1bvgOut (ΦT) (fun y : (p1gbΨ D In h322 (.T j)).O => p1bz7Ob D (.T j) y)
        (fun y => (p1bz13T TF In h322 j hrT y).Rep) χ p hA' D.δs D.h0s D.hmonos x ∧
      P1bvgIn (ΦT) (fun y : (p1gbΨ D In h322 (.T j)).O => p1bz7Ob D (.T j) y)
        (fun y => (p1bz13T TF In h322 j hrT y).Rep) χ p hA' D.δs D.h0s D.hmonos x := by
  have ha₀ := p1bvg_mem_T In h322 ha0
  have hsm : ∀ y : (p1gbΨ D In h322 (.T j)).O, ‖p1bvTa In h322 j y‖ < ntSpA1 D.CT := fun y =>
    (norm_le_pi_norm y.down.1.1.2 p1nbJ).trans_lt (p1bv_mem_T y).1
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto A' rfl
  obtain ⟨φ, hh₀, hw₀⟩ := hn
  obtain ⟨E₀, F₀, An₀, K₀⟩ := p1bvg_pt_T TF In h322 j hrT ha0 D.hT1 (hsm x)
  set T : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc D.CT)) 0 → S2 → S2 := fun u =>
    p1g36Tx D.CT D.hle (D.lT j) (D.κT j) (p1bvgConf (D.cT j) p) u with hTdef
  have hT₀ : p1bvgT p φ = T x.down.1 := funext fun y =>
    (K₀.T_eq φ y).trans (p1bvg_T_T In h322 j (p1bvgConf (D.cT j) p) x ha0 y).symm
  rw [hT₀] at hh₀ hw₀
  obtain ⟨As, -, hDu⟩ := exists_atlas_two contMDiff_ncMU.continuous χ.continuous
  have hU₀ : IsOpen (ppDom (Fin sphTree2.k → ℂ) (ntEuSc D.CT) (D.ρT j) {x | ‖x‖ < D.rT j}) :=
    isOpen_ppDom (isOpen_lt continuous_norm continuous_const)
  obtain ⟨B, F, U, hBo, hBΛ, hF, hUo, hxU, hUB, hUp⟩ := p1g37_fwd_raw D.CT D.hle D.hT1
    (D.lT j) (D.κT j) (p1bvgConf (D.cT j) p) (D.hΛo j) (D.hΛT j) hU₀ χ.contMDiff hDu D.δs D.h0s
    D.hmonos (p1t1O_sub_cr D.CT isCutoff_stdCutoff le_rfl le_rfl x.down.2) ha₀ hh₀
  have hdU : IsScDomain (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc D.CT)) U :=
    (relOpen_of_isOpen hUo).isScDomain
  have hF' := ((p1ncbIncl (sectionsDense_of_discsInCharts rfl sphere3_chartsOnto χ.contMDiff
    (reAtlasD (χ : S2 → S2) As hDu) discsInCharts_reAtlasD D.δs D.h0s D.hmonos)).isScSmooth
    (isScDomain_univ _)).comp hdU (isScDomain_univ _) (hF.of_subset hdU hUB) (mapsTo_univ _ _)
  have hlU : ∀ u ∈ U, u.1.2 p1nbJ ∈ t4kΛ ∧ P1TripLam (D.lT j) (D.κT j + u.1.1) := fun u hu =>
    hBΛ (hUB hu).2
  obtain ⟨O₁⟩ := p1bvT_exists_ops D.CT A' D.δs D.h0s D.hmonos (D.lT j) (D.κT j) D.hT1 ha₀
    (hlU _ hxU).2
  obtain ⟨O, -⟩ := P1BvtOps.toG D.CT O₁
  have hll : ∀ u, p1tsEnc.symm (p1tsLam D.CT (D.lT j) (D.κT j) u) =
      ((u.1.2 p1nbJ, u.1.1), p1tstMk D.CT (D.lT j) (D.κT j) u) := fun u => p1tsEnc_symm_lam _ _ _ u
  have hΘl : ∀ u, p1bvThT (D.lT j) (p1tsEnc.symm (p1tsLam D.CT (D.lT j) (D.κT j) u)).1.1
      (D.κT j + (p1tsEnc.symm (p1tsLam D.CT (D.lT j) (D.κT j) u)).1.2) =
      p1bvThT (D.lT j) (u.1.2 p1nbJ) (D.κT j + u.1.1) := fun u => by rw [hll]
  have hl0 : p1tsLam D.CT (D.lT j) (D.κT j) x.down.1 ≠ 0 := fun h => ha0 (by
    have h1 := congrArg (fun q => q.1.1) (hll x.down.1)
    rw [h, map_zero] at h1
    exact h1.symm)
  have hsa : ∀ᶠ l' in 𝓝 (p1tsLam D.CT (D.lT j) (D.κT j) x.down.1),
      (p1tsEnc.symm l').1.1 ∈ t4kΛ ∧ ∀ y : S2,
      ContMDiffAt (𝓘(ℝ, Fin 10 → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
        (fun q : (Fin 10 → ℝ) × S2 => p1bvThT (D.lT j) (p1tsEnc.symm q.1).1.1
          (D.κT j + (p1tsEnc.symm q.1).1.2) q.2) (l', y) := by
    have hl₀ : p1tsLam D.CT (D.lT j) (D.κT j) x.down.1 ∈ p1g35LamU (D.lT j) (D.κT j) := by
      change (p1tsEnc.symm _).1.1 ∈ t4kΛ ∧ P1TripLam _ (_ + (p1tsEnc.symm _).1.2)
      rw [hll]; exact ⟨ha₀, (hlU _ hxU).2⟩
    filter_upwards [(isOpen_p1g35LamU (D.lT j) (D.κT j)).mem_nhds hl₀] with l' hl'
    exact ⟨hl'.1, fun y => p1bvg_sΘ_T _ _ hl' y⟩
  obtain ⟨G', hG'o, hxG', A, Bm, hA, hB, H⟩ := p1bvg_side (dα := D.d) (X := sphTree2.X)
    (Y := ntFib D.CT) (Rp := p1bvgRpN D.CT)
    (An := IsAntiOff jStd sphTree2.X ntCentre2.fold)
    (αp := fun v : ℂ × (Fin sphTree2.k → ℂ) => v.2 p1nbJ)
    (Θ := fun v => p1bvThT (D.lT j) (v.2 p1nbJ) (D.κT j + v.1))
    (dn := fun _ F => F) (up := fun _ F => F)
    (η := fun u => ntKEta D.CT u.2) (T := T)
    (S := p1t1O D.CT isCutoff_stdCutoff (D.ΛT j) (D.κT j) (D.rT j) (D.ρT j)) hχ (D.cT j) p hA' GS
    hUo hxU x.down.2
    ((p1tsLam_isScSmooth D.CT (D.lT j) (D.hΛo j) (D.hΛT j) (D.κT j) hU₀).of_subset hdU
      (hUB.trans inter_subset_left))
    (πa := fun l => (p1tsEnc.symm l).1.1)
    (πΘ := fun l => p1bvThT (D.lT j) (p1tsEnc.symm l).1.1 (D.κT j + (p1tsEnc.symm l).1.2))
    hl0 (fun u _ _ => congrArg (fun q => q.1.1) (hll u))
    (fun u _ _ => hΘl u)
    hsa (fun u hu _ => (hlU u hu).1) (fun u hu _ => p1bvThT_holo _ (hlU u hu).1 _)
    (fun u hu hS y => p1bvg_T_T In h322 j (p1bvgConf (D.cT j) p) ⟨⟨u, hS⟩⟩ (hlU u hu).1.1 y)
    (fun u hu _ => p1g36_continuous_Tx D.CT D.hle _ _ _ (hlU u hu).1 (hlU u hu).2)
    (fun u hu _ => (hUp u hu).1) hDu hF'
    (fun u hu _ => (hUp u hu).2.2) hw₀ O (fun _ _ _ => rfl) (fun F F' x x' h h' => IsFormRep.add h h')
    (fun _ _ F hF _ => hF)
  have hGU : IsOpen (G' ∩ U) := hG'o.inter hUo
  have key := fun (y : (p1gbΨ D In h322 (.T j)).O) (hy : y.down.1 ∈ G' ∩ U) =>
    let hy0 : p1bvTa In h322 j y ≠ 0 := (hlU _ hy.2).1.1
    p1bvg_pt_T TF In h322 j hrT hy0 D.hT1 (hsm y)
  refine ⟨⟨G' ∩ U, A, hGU, ⟨hxG', hxU⟩, hA.mono hGU inter_subset_left, fun y hy v ζ hv => ?_⟩,
    ⟨G' ∩ U, Bm, hGU, ⟨hxG', hxU⟩, hB.mono hGU inter_subset_left, fun y hy w ζ hw => ?_⟩⟩
  · obtain ⟨E, Fm, An, K⟩ := key y hy
    exact (H y.down.1 hy.1 y.down.2 K).1 v ζ hv
  · obtain ⟨E, Fm, An, K⟩ := key y hy
    rw [p1bv_P_T y]
    exact (H y.down.1 hy.1 y.down.2 K).2 w ζ hw

end T

/-! ## 3. The corner charts -/

section C

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (CF : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)
  (s : Fin 3) (j : Fin nC)

local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC)

/-- `(l, y) ↦ Θ_C(a₁(l), a₂(l))(y)` is smooth. -/
lemma p1bvg_sΘ_C (τ : Equiv.Perm (Fin 3)) {L : Fin 10 → ℝ} (h : L ∈ p1g48LamU) (y : S2) :
    ContMDiffAt (𝓘(ℝ, Fin 10 → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : (Fin 10 → ℝ) × S2 =>
        p1bvThC τ (p1csEnc.symm q.1).1.1 (p1csEnc.symm q.1).1.2 q.2) (L, y) := by
  have ha : ContDiff ℝ ∞ fun L : Fin 10 → ℝ => (p1csEnc.symm L).1.1 :=
    contDiff_fst.comp (contDiff_fst.comp p1csEnc.symm.contDiff)
  have ha₂ : ContDiff ℝ ∞ fun L : Fin 10 → ℝ => (p1csEnc.symm L).1.2 :=
    contDiff_snd.comp (contDiff_fst.comp p1csEnc.symm.contDiff)
  have hW : ContMDiffAt (𝓘(ℝ, Fin 10 → ℝ).prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun q : (Fin 10 → ℝ) × S2 => p1csW τ (p1csEnc.symm q.1).1.2) (L, y) :=
    ContMDiffAt.comp (g := p1csW τ)
      (f := fun q : (Fin 10 → ℝ) × S2 => (p1csEnc.symm q.1).1.2) (L, y)
      (contMDiffAt_p1csW τ h.2)
      (ContMDiffAt.comp (g := fun L : Fin 10 → ℝ => (p1csEnc.symm L).1.2)
        (f := fun q : (Fin 10 → ℝ) × S2 => q.1) (L, y) ha₂.contMDiff.contMDiffAt contMDiffAt_fst)
  have hM := p1bv_cmdAt_mob hW (contMDiffAt_snd (I := 𝓘(ℝ, Fin 10 → ℝ)) (J := 𝓘(ℝ, E2)))
  have hA : ContMDiffAt (𝓘(ℝ, Fin 10 → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞
      (fun q : (Fin 10 → ℝ) × S2 => (p1csEnc.symm q.1).1.1) (L, y) :=
    ContMDiffAt.comp (g := fun L : Fin 10 → ℝ => (p1csEnc.symm L).1.1)
      (f := fun q : (Fin 10 → ℝ) × S2 => q.1) (L, y) ha.contMDiff.contMDiffAt contMDiffAt_fst
  have hT := ContMDiffAt.comp (g := p1tsSf) (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))
    (f := fun q : (Fin 10 → ℝ) × S2 => ((p1csEnc.symm q.1).1.1,
      p1Mob (p1csW τ (p1csEnc.symm q.1).1.2) q.2)) (L, y)
    (contMDiffAt_p1tsSf h.1 _) (hA.prodMk hM)
  refine hT.congr_of_eventuallyEq ?_
  have hc : Continuous fun q : (Fin 10 → ℝ) × S2 => (p1csEnc.symm q.1).1.1 :=
    ha.continuous.comp continuous_fst
  filter_upwards [(isOpen_t4kΛ.preimage hc).mem_nhds h.1] with q hq
  exact p1tsS_eq_f hq _

/-- The glued point of a corner chart. -/
lemma p1bvg_T_C (τ : Equiv.Perm (Fin 3)) (c' : p1Conf3)
    {u : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0} (hu : u.1 ∈ t4kΛ ×ˢ t4kΛ) (z : S2) :
    p1g49Tx D.CC τ c' u z =
      p1Mob c' (p1bu1G u.1.1 (p1bvcEta u.1.2 (ntKEta D.CC u.2)) (p1bvThC τ u.1.1 u.1.2 z)) := by
  rw [p1g51_Tx_eq D.CC τ c' D.hL hu z]
  have e1 : p1bu1G u.1.1 (p1bvcEta u.1.2 (ntKEta D.CC u.2)) (p1bvThC τ u.1.1 u.1.2 z) =
      p1cgGl11 (p1byU (ntKEta D.CC u.2)) stdCutoff u.1.1 u.1.2 (p1csTh τ u.1.2 z) := by
    change p1bu1G u.1.1 (p1bvcEta u.1.2 (ntKEta D.CC u.2)) (p1tsS u.1.1 (p1bvWC τ u.1.2 z)) = _
    rw [p1bvc_S_eq hu.1]
    exact p1bvc_gl _ hu.1 hu.2 _
  rw [e1]
  change p1Mob c' (p1cgGl11 (ntExp ntCentre3 D.CC.L (ntocEta D.CC u.2)) stdCutoff u.1.1 u.1.2 _) = _
  rw [D.hL]
  rfl

/-- **The two fibre maps at a point of `C_{s,j}` with both gluing parameters `≠ 0`.** -/
theorem p1bvg_loc_C {χ : S2D} (hχ : P1BvgHol χ) (p : p1Conf3)
    {A' : SectionAtlas (E := E2) sphere3 ncMU} (hA' : DiscsInCharts A')
    {x : (p1gbΨ D In h322 (.C s j)).O} (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 ≠ 0)
    {Rp : ∀ y : (p1gbΨ D In h322 (.C s j)).O, (p1bcCB CF In h322 s j).rep.L y →
      Form E2 (p1bz7Ob D (.C s j) y).dom → Prop}
    (hRp : ∀ (y : (p1gbΨ D In h322 (.C s j)).O) (g1 : y.down.1.1.1 ≠ 0) (g2 : y.down.1.1.2 ≠ 0) v ζ,
      Rp y v ζ ↔ (p1byAt11 CF In h322 hrC s j y g1 g2).Rep v ζ)
    (hn : P1bvgNear χ p A' (p1bz7Ob D (.C s j) x)) :
    P1bvgOut (ΦC) (fun y : (p1gbΨ D In h322 (.C s j)).O => p1bz7Ob D (.C s j) y)
        Rp χ p hA' D.δs D.h0s D.hmonos x ∧
      P1bvgIn (ΦC) (fun y : (p1gbΨ D In h322 (.C s j)).O => p1bz7Ob D (.C s j) y)
        Rp χ p hA' D.δs D.h0s D.hmonos x := by
  have ha₁ : x.down.1.1.1 ∈ t4kΛ := ⟨h1, p1co_half₁ (p1cuPt x.down)⟩
  have ha₂ : x.down.1.1.2 ∈ t4kΛ := ⟨h2, p1co_half₂ (p1cuPt x.down)⟩
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto A' rfl
  obtain ⟨φ, hh₀, hw₀⟩ := hn
  obtain ⟨E₀, F₀, An₀, K₀⟩ := p1bvg_pt_C CF In h322 hrC s j h1 h2 (p1bvC_isUnit _)
    (p1bv_holo_aut _)
  set T : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0 → S2 → S2 := fun u =>
    p1g49Tx D.CC (p1cdTau s) (p1bvgConf (D.κC s j) p) u with hTdef
  have hT₀ : p1bvgT p φ = T x.down.1 := funext fun y =>
    (K₀.T_eq φ y).trans (p1bvg_T_C (p1cdTau s) (p1bvgConf (D.κC s j) p) ⟨ha₁, ha₂⟩ y).symm
  rw [hT₀] at hh₀ hw₀
  obtain ⟨As, -, hDu⟩ := exists_atlas_two contMDiff_ncMU.continuous χ.continuous
  obtain ⟨B, F, U, hBo, hBΛ, hF, hUo, hxU, hUB, hUp⟩ := p1g50_fwd_raw D.CC (p1cdTau s)
    (p1bvgConf (D.κC s j) p) χ.contMDiff hDu D.δs D.h0s D.hmonos (x₀ := x.down.1) ⟨ha₁, ha₂⟩ hh₀
  have hdU : IsScDomain (parDom (ℂ × ℂ) (ntEuSc D.CC)) U := (relOpen_of_isOpen hUo).isScDomain
  have hF' := ((p1ncbIncl (sectionsDense_of_discsInCharts rfl sphere3_chartsOnto χ.contMDiff
    (reAtlasD (χ : S2 → S2) As hDu) discsInCharts_reAtlasD D.δs D.h0s D.hmonos)).isScSmooth
    (isScDomain_univ _)).comp hdU (isScDomain_univ _) (hF.of_subset hdU hUB) (mapsTo_univ _ _)
  have hlU : ∀ u ∈ U, u.1 ∈ t4kΛ ×ˢ t4kΛ := fun u hu => hBΛ (hUB hu)
  obtain ⟨O, hOB⟩ := p1bvC_exists_ops D.CC A' D.δs D.h0s D.hmonos (p1cdTau s)
    (v₀ := x.down.1.1) ha₁ ha₂
  have hll : ∀ u, p1csEnc.symm (p1csLam D.CC (p1cdTau s) u) = (u.1, p1cevLin D.CC (p1cdTau s) u) :=
    fun u => p1csEnc_symm_lam _ _ u
  have hΘl : ∀ u, p1bvThC (p1cdTau s) (p1csEnc.symm (p1csLam D.CC (p1cdTau s) u)).1.1
      (p1csEnc.symm (p1csLam D.CC (p1cdTau s) u)).1.2 =
      p1bvThC (p1cdTau s) u.1.1 u.1.2 := fun u => by rw [hll]
  have hl0 : p1csLam D.CC (p1cdTau s) x.down.1 ≠ 0 := fun h => h1 (by
    have h1 := congrArg (fun q => q.1.1) (hll x.down.1)
    rw [h, map_zero] at h1
    exact h1.symm)
  have hsa : ∀ᶠ l' in 𝓝 (p1csLam D.CC (p1cdTau s) x.down.1),
      (p1csEnc.symm l').1.1 ∈ t4kΛ ∧ ∀ y : S2,
      ContMDiffAt (𝓘(ℝ, Fin 10 → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
        (fun q : (Fin 10 → ℝ) × S2 => p1bvThC (p1cdTau s) (p1csEnc.symm q.1).1.1
          (p1csEnc.symm q.1).1.2 q.2) (l', y) := by
    have hl₀ : p1csLam D.CC (p1cdTau s) x.down.1 ∈ p1g48LamU := by
      change (p1csEnc.symm _).1.1 ∈ t4kΛ ∧ (p1csEnc.symm _).1.2 ∈ t4kΛ
      rw [hll]; exact ⟨ha₁, ha₂⟩
    filter_upwards [isOpen_p1g48LamU.mem_nhds hl₀] with l' hl'
    exact ⟨hl'.1, fun y => p1bvg_sΘ_C _ hl' y⟩
  obtain ⟨G', hG'o, hxG', A, Bm, hA, hB, H⟩ := p1bvg_side (dα := D.d) (X := chain3.X)
    (Y := ntFib D.CC) (Rp := p1bvgRpC D.CC)
    (An := IsAntiOff jStd chain3.X ntCentre3.fold)
    (αp := fun v : ℂ × ℂ => v.1) (Θ := fun v => p1bvThC (p1cdTau s) v.1 v.2)
    (dn := fun v => p1bvcDn v.2) (up := fun v => p1bvcUp v.2)
    (η := fun u => p1bvcEta u.1.2 (ntKEta D.CC u.2)) (T := T)
    (S := univ) hχ (D.κC s j) p hA' GS hUo hxU (mem_univ _)
    ((p1cev_clm_isScSmooth (p1csLam D.CC (p1cdTau s))).of_subset hdU (subset_univ _))
    (πa := fun l => (p1csEnc.symm l).1.1)
    (πΘ := fun l => p1bvThC (p1cdTau s) (p1csEnc.symm l).1.1 (p1csEnc.symm l).1.2)
    hl0 (fun u _ _ => congrArg (fun q => q.1.1) (hll u))
    (fun u _ _ => hΘl u)
    hsa (fun u hu _ => (hlU u hu).1) (fun u hu _ => p1bvThC_holo _ (hlU u hu).1 _)
    (fun u hu _ y => p1bvg_T_C (p1cdTau s) (p1bvgConf (D.κC s j) p) (hlU u hu) y)
    (fun u hu _ => p1g49_continuous_Tx D.CC _ _ (hlU u hu))
    (fun u hu _ => (hUp u hu).1) hDu hF'
    (fun u hu _ => (hUp u hu).2.2) hw₀ O (fun v F F' => p1bvcUp_add F F')
    (fun F F' x x' h h' => IsFormRep.add h h')
    (fun v hv F hF _ => p1bvcDn_anti (hOB v hv).2 hF)
  have hGU : IsOpen (G' ∩ U) := hG'o.inter hUo
  have key := fun (y : (p1gbΨ D In h322 (.C s j)).O) (hy : y.down.1 ∈ G' ∩ U) =>
    p1bvg_pt_C CF In h322 hrC s j (hlU _ hy.2).1.1 (hlU _ hy.2).2.1 (p1bvC_isUnit _)
      (p1bv_holo_aut _)
  refine ⟨⟨G' ∩ U, A, hGU, ⟨hxG', hxU⟩, hA.mono hGU inter_subset_left, fun y hy v ζ hv => ?_⟩,
    ⟨G' ∩ U, Bm, hGU, ⟨hxG', hxU⟩, hB.mono hGU inter_subset_left, fun y hy w ζ hw => ?_⟩⟩
  · obtain ⟨E, Fm, An, K⟩ := key y hy
    exact (H y.down.1 hy.1 (mem_univ _) K).1 v ζ
      ((hRp y (hlU _ hy.2).1.1 (hlU _ hy.2).2.1 v ζ).1 hv)
  · obtain ⟨E, Fm, An, K⟩ := key y hy
    have h := (H y.down.1 hy.1 (mem_univ _) K).2 w ζ hw
    exact ⟨h.1, fun v hv => (hRp y (hlU _ hy.2).1.1 (hlU _ hy.2).2.1 v ζ).2 (h.2 v hv)⟩

end C

end GWMemoir
