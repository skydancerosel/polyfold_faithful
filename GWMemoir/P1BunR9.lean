import GWMemoir.P1BunR8
import GWMemoir.P1BunV8

/-!
# The part away from the second node for a corner chart: the fibre maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §4 (pp. 101–121) and Theorem 1.12.

* `P1brcC0`: the map of a section on the chain is `C⁰`-close to `(id, e₂, e₂)`;
* `P1brcRadC`: the maps glued at both nodes for `(a₁, c)`, `c` small, are near `M_{c₁}`;
  `p1brc_exists_radC`: it holds for small `a₁` and sections small in `C⁰`;
* **`p1brc_far_C`**: at height `≤ H < 1` on the sphere `A ∪ B` of a corner chart with `a₁ ≠ 0` the
  pair fulfils `P1brcFar`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. Closeness -/

section Rad

variable (C : NTChart chain3 ntCentre3) (As : SectionAtlas (E := E2) sphere3 ncMU)

/-- **The map of a section on the chain is within `ε` of `(id, e₂, e₂)`.** -/
def P1brcC0 (x : (ntEuSc C) 0) (ε : ℝ) : Prop :=
  (∀ y, dist (p1cgCmp (p1byU (ntKEta C x)) 0 y) y < ε) ∧
    ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ w, dist (p1cgCmp (p1byU (ntKEta C x)) v w) (pt 2) < ε

/-- **The maps glued at both nodes for `(a₁, c)`, `|c| < r`, are near `M_{c₁}`.** -/
def P1brcRadC (a₁ : ℂ) (x : (ntEuSc C) 0) (r : ℝ) : Prop :=
  ∀ c ∈ t4kΛ, ‖c‖ < r →
    (∀ y, p1cgGl11 (p1byU (ntKEta C x)) stdCutoff a₁ c y ∈ ncM_hemi (p1byS2 a₁ y)) ∧
    ∀ i, ∀ q ∈ KP, p1cgGl11 (p1byU (ntKEta C x)) stdCutoff a₁ c ((p1byS2 a₁).symm
      ((extChartAt 𝓘(ℝ, E2) (As.center i)).symm (sphere3.place (As.center i) (As.ε i) q))) ∈
        (extChartAt 𝓘(ℝ, E2) (As.center i)).source

/-- The discs of an atlas stay in the charts under maps near the identity. -/
lemma p1brc9_disc : ∃ e > 0, ∀ i, ∀ q ∈ KP, ∀ W : S2,
    dist W ((extChartAt 𝓘(ℝ, E2) (As.center i)).symm
      (sphere3.place (As.center i) (As.ε i) q)) < e →
      W ∈ (extChartAt 𝓘(ℝ, E2) (As.center i)).source := by
  have h1 : ∀ i : Fin As.nd, ∃ e > 0, ∀ q ∈ KP, ∀ W : S2,
      dist W (p1nsDp (As.center i) (As.ε i) q) < e →
        W ∈ (extChartAt 𝓘(ℝ, E2) (As.center i)).source := fun i => by
    have hK : IsCompact (p1nsDp (As.center i) (As.ε i) '' KP) :=
      isCompact_KP.image (contMDiff_p1nsDp (As.center i) (As.ε i)).continuous
    obtain ⟨e, he, h⟩ := hK.exists_thickening_subset_open
      (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (As.center i))
      (by rintro _ ⟨q, -, rfl⟩; exact p1nsDp_mem_source _ _ _)
    exact ⟨e, he, fun q hq W hW => h (Metric.mem_thickening_iff.2 ⟨_, ⟨q, hq, rfl⟩, hW⟩)⟩
  choose e he h using h1
  obtain ⟨m, hm, hle⟩ : ∃ m > 0, ∀ i, m ≤ e i := by
    by_cases hn : Nonempty (Fin As.nd)
    · obtain ⟨i₀, h₀⟩ := Finite.exists_min e
      exact ⟨e i₀, he i₀, h₀⟩
    · exact ⟨1, one_pos, fun i => (hn ⟨i⟩).elim⟩
  refine ⟨m, hm, fun i q hq W hW => h i q hq W ?_⟩
  have e : p1nsDp (As.center i) (As.ε i) q = (extChartAt 𝓘(ℝ, E2) (As.center i)).symm
      (sphere3.place (As.center i) (As.ε i) q) := p1nsDp_eq _ _ _
  exact (congrArg (dist W) e).trans_lt (hW.trans_le (hle i))

/-- **`P1brcRadC` holds for small `a₁` and sections small in `C⁰`.** -/
theorem p1brc_exists_radC : ∃ ε > 0, ∃ r > 0, ∀ a₁ ∈ t4kΛ, ‖a₁‖ < r → ∀ x : (ntEuSc C) 0,
    P1brcC0 C x ε → P1brcRadC C As a₁ x r := by
  obtain ⟨e₀, he₀, hd⟩ := p1brc9_disc As
  obtain ⟨ε₁, hε₁, r₁, hr₁, H₁⟩ := p1c8_gl_close (lt_min he₀ (one_pos : (0 : ℝ) < 1))
  obtain ⟨ε₂, hε₂, r₂, hr₂, H₂⟩ := p1c8_gl_closeF hε₁
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, min r₁ r₂, lt_min hr₁ hr₂, fun a₁ ha₁ ha x hx c hc hcr => ?_⟩
  have hcl : ∀ y, dist (p1cgGl11 (p1byU (ntKEta C x)) stdCutoff a₁ c y) (p1byS2 a₁ y) <
      min e₀ 1 := fun y => by
    rw [← p1bvc_gl _ ha₁ hc]
    refine H₁ isCutoff_stdCutoff a₁ ha₁.1 (ha.trans_le (min_le_left _ _))
      (p1NPre p1NLoc (p1bvcEta c (ntKEta C x))) (fun y => ?_) (fun w => ?_) _
    · rw [p1bvc_pre_inl]; exact (hx.1 y).trans_le (min_le_left _ _)
    · rw [p1bvc_pre_inr, p1cgGl01_inr]
      refine H₂ isCutoff_stdCutoff c hc.1 (hcr.trans_le (min_le_right _ _)) (fun _ => pt 2) _
        (fun _ _ _ => by rw [dist_self]; exact hε₂) (fun y => ?_) (fun z => ?_) _
      · exact (hx.2 1 (by decide) _).trans_le (min_le_right _ _)
      · exact (hx.2 2 (by decide) _).trans_le (min_le_right _ _)
  refine ⟨fun y => ?_, fun i q hq => hd i q hq _ ?_⟩
  · exact lt_of_lt_of_le (by norm_num)
      (p1bx6_inner ((hcl y).le.trans (min_le_right _ _))).1
  · have h : ∀ z : S2, dist (p1cgGl11 (p1byU (ntKEta C x)) stdCutoff a₁ c ((p1byS2 a₁).symm z)) z <
        e₀ := fun z => by
      have h := hcl ((p1byS2 a₁).symm z)
      rw [(p1byS2 a₁).apply_symm_apply] at h
      exact h.trans_le (min_le_left _ _)
    exact h _

end Rad

/-! ## 2. The change of the second parameter -/

lemma p1brc9_jc {W : ScBanach} (c : ℂ) :
    IsScSmooth (E := parDom (ℂ × ℂ) W) (F := parDom (ℂ × ℂ) W) univ
      (fun q => (((q.1.1, c), q.2) : (parDom (ℂ × ℂ) W) 0)) := by
  have hd := isScDomain_univ (parDom (ℂ × ℂ) W)
  have h1 : IsScSmooth (E := parDom (ℂ × ℂ) W) (F := ScBanach.const (ℂ × ℂ)) univ
      (fun q => ((q.1.1, c) : ℂ × ℂ)) := by
    refine IsScSmooth.of_contDiffOn_levels_finiteDimensional_text hd fun l => ?_
    let T : (parDom (ℂ × ℂ) W) 0 →L[ℝ] ℂ :=
      (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.fst ℝ (ℂ × ℂ) (W 0))
    exact ((T.comp ((parDom (ℂ × ℂ) W).toBase l)).contDiff.prodMk contDiff_const).contDiffOn
  exact h1.scPair hd (((ScBanach.const (ℂ × ℂ)).prodSndOp W).isScSmooth hd)

/-! ## 3. The far interface -/

section Far

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (C₀ : NTChart sphTree2 ntCentre2)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (GS : GlueData As)
  (κ : p1Conf3)

lemma p1brc9_mob (z : S2) : p1Mob (p1bvgConf κ κ) z = z := by
  rw [p1bvgConf_mob, p1MobInv_p1Mob]

/-- The map glued at both nodes in the coordinate of the marked points. -/
lemma p1brc9_T {u : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0} (hu : u.1 ∈ t4kΛ ×ˢ t4kΛ) (z : S2) :
    p1g49Tx D.CC 1 (p1bvgConf κ κ) u z =
      p1cgGl11 (p1byU (ntKEta D.CC u.2)) stdCutoff u.1.1 u.1.2 (p1bvWC 1 u.1.2 z) := by
  rw [p1bvg_T_C 1 (p1bvgConf κ κ) hu z, p1brc9_mob]
  change p1bu1G u.1.1 (p1bvcEta u.1.2 (ntKEta D.CC u.2)) (p1tsS u.1.1 (p1bvWC 1 u.1.2 z)) = _
  rw [p1bvc_S_eq hu.1]
  exact p1bvc_gl _ hu.1 hu.2 _

local notation "PC" => parDom (ℂ × ℂ) (ntEuSc D.CC)

include GS κ in
/-- **The far interface for a corner chart** at `a₁ ≠ 0`. -/
theorem p1brc_far_C {q₀ : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0} (ha₁ : q₀.1.1 ∈ t4kΛ) {r : ℝ}
    (hr0 : 0 < r) (hr : P1brcRadC D.CC As q₀.1.1 q₀.2 r) {H : ℝ} (hH : H < 1) :
    P1brcFar (V := ℂ × ℂ) (W := ntEuSc D.CC) (X := chain3.X)
      (p1brcCh C₀ D.CC.hδ0 D.CC.hmono D.CC.hδ) hAs (ntFib D.CC)
      (fun F w => IsFormRep (A := D.CC.ntAtlas) (δ := D.CC.δ) (h0 := D.CC.h0)
        (hmono := D.CC.hmono) F w.1)
      (fun F => IsAntiOff jStd chain3.X ntCentre3.fold F) (p1brcWC D.CC) (p1brcFC D.CC) q₀ H := by
  obtain ⟨c, hc, hcr, hcb⟩ := p1brc7_param hH hr0
  obtain ⟨hr1, hr2⟩ := hr c hc hcr
  set jc : PC 0 → PC 0 := fun q => ((q.1.1, c), q.2) with hjc
  have hjs : IsScSmooth (E := PC) (F := PC) univ jc := p1brc9_jc c
  set χ : S2D := (p1bvWC 1 c).trans (p1byS2 q₀.1.1) with hχdef
  have hSh : P1BvgHol (p1byS2 q₀.1.1) := by
    rw [← p1bvc_S_eq ha₁]; exact p1bv_holo_S ha₁
  have hχ : P1BvgHol χ := p1bv_holo_trans (p1bv_holo_aut _) hSh
  have hx1 : (jc q₀).1 ∈ t4kΛ ×ˢ t4kΛ := ⟨ha₁, hc⟩
  set T : PC 0 → S2 → S2 := fun u => p1g49Tx D.CC 1 (p1bvgConf κ κ) u with hTdef
  have hT₀ : ∀ y, T (jc q₀) y =
      p1cgGl11 (p1byU (ntKEta D.CC q₀.2)) stdCutoff q₀.1.1 c (p1bvWC 1 c y) :=
    fun y => p1brc9_T D κ hx1 y
  have hh₀ : ∀ y, T (jc q₀) y ∈ ncM_hemi (χ y) := fun y => by
    rw [hT₀]; exact hr1 (p1bvWC 1 c y)
  have hw₀ : ∀ i, ∀ q ∈ KP, T (jc q₀) (χ.symm ((extChartAt 𝓘(ℝ, E2) (As.center i)).symm
      (sphere3.place (As.center i) (As.ε i) q))) ∈
        (extChartAt 𝓘(ℝ, E2) (As.center i)).source := fun i q hq => by
    have e : ∀ z, T (jc q₀) (χ.symm z) = p1cgGl11 (p1byU (ntKEta D.CC q₀.2)) stdCutoff q₀.1.1 c
        ((p1byS2 q₀.1.1).symm z) := fun z => by
      rw [hT₀]
      change p1cgGl11 _ stdCutoff q₀.1.1 c
        (p1bvWC 1 c ((p1bvWC 1 c).symm ((p1byS2 q₀.1.1).symm z))) = _
      rw [(p1bvWC 1 c).apply_symm_apply]
    exact (congrArg (fun z : S2 => z ∈ (extChartAt 𝓘(ℝ, E2) (As.center i)).source) (e _)).mpr
      (hr2 i q hq)
  obtain ⟨Aχ, -, hDu⟩ := exists_atlas_two contMDiff_ncMU.continuous χ.continuous
  obtain ⟨B, F, U, hBo, hBΛ, hF, hUo, hxU, hUB, hUp⟩ := p1g50_fwd_raw D.CC 1
    (p1bvgConf κ κ) χ.contMDiff hDu D.CC.δ D.CC.h0 D.CC.hmono (x₀ := jc q₀) hx1 hh₀
  have hdU : IsScDomain PC U := (relOpen_of_isOpen hUo).isScDomain
  have hF' := ((p1ncbIncl (sectionsDense_of_discsInCharts rfl sphere3_chartsOnto χ.contMDiff
    (reAtlasD (χ : S2 → S2) Aχ hDu) discsInCharts_reAtlasD D.CC.δ D.CC.h0 D.CC.hmono)).isScSmooth
    (isScDomain_univ _)).comp hdU (isScDomain_univ _) (hF.of_subset hdU hUB) (mapsTo_univ _ _)
  have hlU : ∀ u ∈ U, u.1 ∈ t4kΛ ×ˢ t4kΛ := fun u hu => hBΛ (hUB hu)
  obtain ⟨O, hOB⟩ := p1bvC_exists_ops D.CC As D.CC.δ D.CC.h0 D.CC.hmono 1 (v₀ := (jc q₀).1) ha₁ hc
  have hll : ∀ u, p1csEnc.symm (p1csLam D.CC 1 u) = (u.1, p1cevLin D.CC 1 u) :=
    fun u => p1csEnc_symm_lam _ _ u
  have hΘl : ∀ u, p1bvThC 1 (p1csEnc.symm (p1csLam D.CC 1 u)).1.1
      (p1csEnc.symm (p1csLam D.CC 1 u)).1.2 = p1bvThC 1 u.1.1 u.1.2 := fun u => by rw [hll]
  have hl0 : p1csLam D.CC 1 (jc q₀) ≠ 0 := fun h => ha₁.1 (by
    have h1 := congrArg (fun q => q.1.1) (hll (jc q₀))
    rw [h, map_zero] at h1
    exact h1.symm)
  have hsa : ∀ᶠ l' in 𝓝 (p1csLam D.CC 1 (jc q₀)), (p1csEnc.symm l').1.1 ∈ t4kΛ ∧ ∀ y : S2,
      ContMDiffAt (𝓘(ℝ, Fin 10 → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
        (fun q : (Fin 10 → ℝ) × S2 => p1bvThC 1 (p1csEnc.symm q.1).1.1
          (p1csEnc.symm q.1).1.2 q.2) (l', y) := by
    have hl₀ : p1csLam D.CC 1 (jc q₀) ∈ p1g48LamU := by
      change (p1csEnc.symm _).1.1 ∈ t4kΛ ∧ (p1csEnc.symm _).1.2 ∈ t4kΛ
      rw [hll]; exact hx1
    filter_upwards [isOpen_p1g48LamU.mem_nhds hl₀] with l' hl'
    exact ⟨hl'.1, fun y => p1bvg_sΘ_C _ hl' y⟩
  have hTT : ∀ u ∈ U, ∀ y, T u y = p1Mob (p1bvgConf κ κ) (p1bu1G u.1.1
      (p1bvcEta u.1.2 (ntKEta D.CC u.2)) (p1bvThC 1 u.1.1 u.1.2 y)) := fun u hu y =>
    p1bvg_T_C 1 (p1bvgConf κ κ) (hlU u hu) y
  obtain ⟨G', hG'o, hxG', hG'U, NA, NB, hNA, hNB, HH⟩ := p1bvg_core (X := chain3.X)
    (Y := ntFib D.CC) (Rp := p1bvgRpC D.CC)
    (An := IsAntiOff jStd chain3.X ntCentre3.fold)
    (α := fun v : ℂ × ℂ => v.1) (Θ := fun v => p1bvThC 1 v.1 v.2)
    (dn := fun v => p1bvcDn v.2) (up := fun v => p1bvcUp v.2)
    (η := fun u => p1bvcEta u.1.2 (ntKEta D.CC u.2)) (T := T)
    (S := univ) hχ κ κ hAs GS hUo hxU (mem_univ _)
    ((p1cev_clm_isScSmooth (p1csLam D.CC 1)).of_subset hdU (subset_univ _))
    (πa := fun l => (p1csEnc.symm l).1.1)
    (πΘ := fun l => p1bvThC 1 (p1csEnc.symm l).1.1 (p1csEnc.symm l).1.2)
    hl0 (fun u _ _ => congrArg (fun q => q.1.1) (hll u)) (fun u _ _ => hΘl u)
    hsa (fun u hu _ => (hlU u hu).1) (fun u hu _ => p1bvThC_holo _ (hlU u hu).1 _)
    (fun u hu _ y => hTT u hu y)
    (fun u hu _ => p1g49_continuous_Tx D.CC _ _ (hlU u hu))
    (fun u hu _ => (hUp u hu).1) hDu hF'
    (fun u hu _ => (hUp u hu).2.2) hw₀ O (fun v F F' => p1bvcUp_add F F')
    (fun F F' x x' h h' => IsFormRep.add h h')
    (fun v hv F hF _ => p1bvcDn_anti (hOB v hv).2 hF)
  obtain ⟨Sg, hSg⟩ := p1bvg_exists_secOp χ hDu As D.CC.δ D.CC.h0 D.CC.hmono
  set G : Set (PC 0) := jc ⁻¹' G' with hG
  have hGo : IsOpen G := by
    have h := (hjs.isSc1.isSc0.continuousOn_base).isOpen_inter_preimage isOpen_univ hG'o
    rwa [univ_inter] at h
  have hdG : IsScDomain PC G := (relOpen_of_isOpen hGo).isScDomain
  have hjG : IsScSmooth (E := PC) (F := PC) G jc := hjs.of_subset hdG (subset_univ _)
  have hdG' : IsScDomain PC G' := (relOpen_of_isOpen hG'o).isScDomain
  have hc1 : IsScSmooth (E := PC) (F := ScBanach.const (Fin 1 → ℝ)) G
      (fun _ => (fun _ => 1 : Fin 1 → ℝ)) := (ncMap_isScSmooth_of
    (fun m _ => ⟨(fun _ => 1 : Fin 1 → ℝ), by rw [ScBanach.const_toBase]⟩)
    fun m => contDiff_const).of_subset hdG (subset_univ _)
  have hm1 := ((Sg.isScSmooth (isScDomain_univ _)).comp hdG' (isScDomain_univ _)
    (hF'.of_subset hdG' hG'U) (mapsTo_univ _ _)).comp hdG hdG' hjG fun u hu => hu
  refine ⟨p1byS2 q₀.1.1, G, fun u => p1bvgXi χ (T (jc u)), _, fun u => NA (jc u),
    fun u => NB (jc u), hSh, hGo, hxG', hc1.scPair hdG hm1, fun _ => rfl, fun u hu => ?_, ?_,
    p1by_fib_pre hGo hG'o hjG (fun u hu => hu) hNA, p1by_fib_pre hGo hG'o hjG (fun u hu => hu) hNB,
    fun u hu => ?_⟩
  · have hU := hG'U hu
    exact ⟨p1bvgXi_cont (p1g49_continuous_Tx D.CC _ _ (hlU _ hU)) (hUp _ hU).1,
      hSg _ _ (hUp _ hU).2.2⟩
  · exact p1bvg_good (fun y => p1bvgXi_ex hh₀ y) hw₀
  have hU := hG'U hu
  have ha : u.1.1 ∈ t4kΛ := (hlU _ hU).1
  have Hb := p1bvg_base (c := κ) (p := κ) hχ ha (p1bvThC_holo 1 ha c) (T := T (jc u))
    (fun y => hTT _ hU y) (hUp _ hU).1
  obtain ⟨n1, n2⟩ := HH _ hu (mem_univ _) Hb
  have hφ : (p1bu1Aut κ κ).φ = id := funext fun z => p1MobInv_p1Mob κ z
  have hψ : (p1bu1Aut κ κ).ψ = id := funext fun z => p1MobInv_p1Mob κ z
  have hΘ : ∀ y, χ.symm.trans (p1bvThC 1 u.1.1 c) (p1byS2 q₀.1.1 y) = p1byS2 u.1.1 y := fun y => by
    change p1tsS u.1.1 (p1bvWC 1 c ((p1bvWC 1 c).symm ((p1byS2 q₀.1.1).symm
      (p1byS2 q₀.1.1 y)))) = _
    rw [(p1byS2 q₀.1.1).symm_apply_apply, (p1bvWC 1 c).apply_symm_apply, p1bvc_S_eq ha]
  refine ⟨Hb.hS, fun y hy => p1brc8_ex ha hc Hb hΘ hφ (hcb y hy), fun F w hF hw => ?_,
    fun ϖ w hϖ hw hv => ?_⟩
  · exact ⟨_, p1bvtNA_anti (π := (⟨fun _ => u.1.1, fun _ => χ.symm.trans (p1bvThC 1 u.1.1 c),
      fun _ => p1bu1Aut κ κ⟩ : P1BvtPar 0)) (l := 0) Hb (p1bvcDn_anti hc hF), n1 F w hF hw,
      fun y hy => p1brc8_dn ha Hb hΘ hφ F (hcb y hy)⟩
  · obtain ⟨k1, k2, k3⟩ := p1brc8_up ha hc Hb hΘ hψ (p1bvC_isUnit _) ϖ hcb hv
    exact ⟨_, n2 ϖ w hϖ hw, k1, k2, k3⟩

end Far

end GWMemoir
