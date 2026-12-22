import GWMemoir.P1BunU16

/-!
# The bundle transitions between the corner charts at the maps with two nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12: the transitions
of the strong bundle over `Z̄_{0,3}(ℙ¹, [ℙ¹])` between two charts at stable maps with three
components (§2.4, §3.1, Lemma 3.17), at the points over `a₁ = a₂ = 0`.

* `P1bucRad`, `p1buc17_exists_rad`: the conditions on the radius, and one radius for all families;
* **`p1buc17_half_CC`**: at the points of `C_{s,j}` over `a₁ = a₂ = 0` in the overlap with
  `C_{s',j'}` the pull-back of forms is an sc-smooth local fibre map;
* **`p1buc_small_CC00`**: this holds on families with small sizes: the part `a₁ = a₂ = 0` of the
  field `CC` of `GWMemoir.P1bwtHalvesC`; `p1buc_small_CC`: the field from its part at `a₁ ≠ 0`;
* witnesses: `p1buc_exists_fam` for the families, `p1buc_point_witness` for the points.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The radius -/

section Rad

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1)

/-- **The condition on the radius `ρ` of a corner chart**: the sections below `ρ` satisfy
`P1bucSrad` and `P1bucSm`. -/
def P1bucRad (ρ : ℝ) : Prop := ∃ (As : SectionAtlas (E := E2) sphere3 ncMU) (r : ℝ),
  DiscsInCharts As ∧ ∀ x : (ntEuSc C) 0, ‖x‖ < ρ → P1bucSrad hσ h1 As r x ∧ P1bucSm hσ h1 x

/-- Such radii exist. -/
theorem p1buc17_exists_rad₀ {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) :
    ∃ ρ > 0, P1bucRad C hσ h1 ρ := by
  obtain ⟨r₁, hr₁, -, H₁⟩ := p1bx6_exists_rad (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C)
    (As := As)
  obtain ⟨r₂, hr₂, -, H₂⟩ := p1bx6_exists_rad (p1csA2_isStdNeck C) C.δ C.h0 C.hmono (p1ccD2 C)
    (As := As)
  obtain ⟨r₃, hr₃, -, H₃⟩ := p1bx6_exists_rad (p1buc3_A3_std C) C.δ C.h0 C.hmono (p1bucD3 C)
    (As := As)
  obtain ⟨r₄, hr₄, H₄⟩ := p1bwt_exists_neck (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C)
    (fun j => (p1cc_s0A1 h1 j).ge) (ε := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨ρ₅, hρ₅, N₁, N₂, -, -, -, hN₂, H₅⟩ := p1cc_exists_adm hσ h1
  set r := min r₁ (min r₂ r₃) with hr
  have hr0 : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  have small : ∀ {Y : ScBanach} (T : ScOperator (ntEuSc C) Y) {t : ℝ}, 0 < t →
      ∃ ρ > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < ρ → ‖T 0 x‖ < t := fun {Y} T {t} ht => by
    have hc : ContinuousAt (fun x : (ntEuSc C) 0 => T 0 x) 0 := (T 0).continuous.continuousAt
    obtain ⟨ρ, hρ, h⟩ := Metric.continuousAt_iff.1 hc t ht
    refine ⟨ρ, hρ, fun x hx => ?_⟩
    have h2 := h (x := x) (by rwa [dist_zero_right])
    rwa [map_zero, dist_zero_right] at h2
  obtain ⟨ρ₁, hρ₁, L₁⟩ := small (p1ccOA hσ) (lt_min hr0 hr₄)
  obtain ⟨ρ₂, hρ₂, L₂⟩ := small (p1ccOB h1) hr0
  obtain ⟨ρ₃, hρ₃, L₃⟩ := small (p1bucOC h1) hr0
  set ρ := min (min ρ₁ ρ₅) (min ρ₂ ρ₃)
  have e₁ : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have e₅ : ρ ≤ ρ₅ := (min_le_left _ _).trans (min_le_right _ _)
  have e₂ : ρ ≤ ρ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have e₃ : ρ ≤ ρ₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ, lt_min (lt_min hρ₁ hρ₅) (lt_min hρ₂ hρ₃), As, r, hAs, fun x hx => ⟨?_, ?_⟩⟩
  · have a₁ : r ≤ r₁ := min_le_left _ _
    have a₂ : r ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
    have a₃ : r ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨fun a ha0 ha x hx => H₁ a ha0 (ha.trans_le a₁) x (hx.trans_le a₁),
      fun a ha0 ha x hx => H₂ a ha0 (ha.trans_le a₂) x (hx.trans_le a₂),
      fun a ha0 ha x hx => H₃ a ha0 (ha.trans_le a₃) x (hx.trans_le a₃),
      (L₁ x (hx.trans_le e₁)).trans_le (min_le_left _ _), L₂ x (hx.trans_le e₂),
      L₃ x (hx.trans_le e₃)⟩
  · filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    obtain ⟨ζ, z1, z2⟩ := H₄ _ ((L₁ y (hy.trans_le e₁)).trans_le (min_le_right _ _))
    obtain ⟨-, m2, -⟩ := H₅ y (hy.trans_le e₅)
    obtain ⟨ζ', z1', z2'⟩ := hN₂ _ m2
    exact ⟨⟨ζ, _, z1, z2⟩, ⟨ζ', _, z1', z2'⟩⟩

/-- **One radius for all families on the charts `p1mob8CC`, `p1mob8CT`.** -/
theorem p1buc17_exists_rad : ∃ ρ > 0, ∀ {nN nT nC : ℕ} (D : P1GData2 nN nT nC),
    D.CT = p1mob8CT → D.CC₀ = p1mob8CC →
      ∃ hσ : ∃ e : D.CC.s = 2, D.CC.σ = ntSig3 ∘ Fin.cast e, P1bucRad D.CC hσ D.hC1 ρ := by
  obtain ⟨hs1, hL, -, -, -, hσ, -⟩ := p1corner_exists_chart.choose_spec
  obtain ⟨F₀, hF₀⟩ := p1fa_exists_fit p1faOne
  have hC1 : ∀ j, (p1gCC p1mob8CC p1mob8CT).A.s0 j = 1 := hs1
  have hσ' : ∃ e : (p1gCC p1mob8CC p1mob8CT).s = 2,
      (p1gCC p1mob8CC p1mob8CT).σ = ntSig3 ∘ Fin.cast e := hσ
  obtain ⟨ρ, hρ, H⟩ := p1buc17_exists_rad₀ (p1gCC p1mob8CC p1mob8CT) hσ' hC1 F₀.D.hAs
  have key : ∀ (CC : NTChart chain3 ntCentre3), CC = p1gCC p1mob8CC p1mob8CT →
      ∀ h1 : ∀ j, CC.A.s0 j = 1, ∃ hσ : ∃ e : CC.s = 2, CC.σ = ntSig3 ∘ Fin.cast e,
        P1bucRad CC hσ h1 ρ := by
    rintro _ rfl _
    exact ⟨hσ', H⟩
  exact ⟨ρ, hρ, fun D h h' => key D.CC (by change p1gCC D.CC₀ D.CT = _; rw [h, h']) D.hC1⟩

end Rad

/-! ## 2. The transition of the fibres -/

section Half

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC)

set_option hygiene false in
local notation "RR" => p1byReal (NF := NF) (TF := TF) CF In h322 hrN hrT hrC

variable {κ κ' : p1Conf3} {r' : ℝ} {A : HolAutS2}
  {z₀ : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0} {x₀' : (ntEuSc D.CC) 0}
  {AB : ℂ × ℂ} {K1 K2 Dp Dm : ℂ × p1ccPar → ℂ} {M : ℝ} {Vw : Set p1ccPar}
  {L1 L2 Ep Em : ℂ × p1ccPar → ℂ} {M' : ℝ} {Vw' : Set p1ccPar} {N : Set (ℂ × p1ccPar)}
  {V : Set ((parDom (ℂ × ℂ) (ntEuSc D.CC)) 0)}
  {w : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0 → ℂ × ℂ}
  {q : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0 → ℂ × p1ccPar}
  {X : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0 → (ntEuSc D.CC) 0}
  {W : Set ((parDom (ℂ × ℂ) (ntEuSc D.CC)) 0)}

/-- **The maps of the transition at a point near the maps with two nodes.** -/
lemma p1buc17_tr (H : P1ccAmb D.CC isCutoff_stdCutoff κ κ' r' A z₀ x₀' AB K1 K2 Dp Dm M Vw
      L1 L2 Ep Em M' Vw' N V w q X W) {z : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0} (hz : z ∈ W)
    {z' : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0} (hz' : z' = p1ccPrj D.CC isCutoff_stdCutoff (q z) (X z))
    (hG : P1bucGeo (p1bxMd (p1ttCf K1 K2 Dp (q z))) (p1bxMd (p1ttCg K1 K2 Dm (q z)))
      (p1bxMd (p1ttCg L1 L2 Em (p1ccSw (q z)))) (p1bxMd (p1ttCf L1 L2 Ep (p1ccSw (q z))))
      z.1 z'.1) :
    P1bucTr κ κ' (p1ttCf K1 K2 Dp (q z)) (p1ttCg K1 K2 Dm (q z))
      (p1ttCg L1 L2 Em (p1ccSw (q z))) (p1ttCf L1 L2 Ep (p1ccSw (q z))) z.1 z'.1
      (ntKEta D.CC z.2) (ntKEta D.CC z'.2) := by
  have hN := H.loc.q_mem z (H.sub hz)
  have hnd := H.loc.nd
  have hrel := H.rel D.hC1 hz
  obtain ⟨z1, z2⟩ := H.zero_iff hz
  rw [← hz', ← p1buc9_U, ← p1buc9_U] at hrel
  have e2 : z'.1.2 = (q z).2.1 := by rw [hz']; rfl
  refine ⟨hG, hrel, hnd.mark_E hN, (hnd.mark_C hN).1, (hnd.mark_C hN).2,
    fun h => p1tt_cf_zero_at (z1.2 h), fun h => hnd.base_B hN (z1.2 h),
    fun h => p1tt_cf_zero_at (κ := p1ccSw (q z)) (z2.2 h),
    fun h => hnd.base_C hN (by rw [z2.2 h, sdnl_cZ_zero, mul_zero]), fun h => ?_,
    fun v w hv => p1by_src_ghost _ hv w, fun v w hv => p1by_src_ghost _ hv w⟩
  have h' : (p1ccSw (q z)).1 ≠ 0 := fun h0 => h (z2.1 h0)
  rw [e2]
  exact p1tt_conj (hnd.la2 _ hN) h' h (H.loc.cz₂ z (H.sub hz))

variable {R : p1Conf3 → ℝ} (hR : P1ccRadD D R) (hr : ∀ s j, D.rC s j ≤ R (D.κC s j)) {ρ : ℝ}
  (hσ : ∃ e : D.CC.s = 2, D.CC.σ = ntSig3 ∘ Fin.cast e) (hρ : P1bucRad D.CC hσ D.hC1 ρ)
  (hr' : ∀ s j, D.rC s j ≤ ρ)

include hR hr hρ hr' in
/-- **The pull-back of forms from `C_{s,j}` to `C_{s',j'}`** at the points over `a₁ = a₂ = 0`. -/
theorem p1buc17_half_CC (s : Fin 3) (j : Fin nC) (s' : Fin 3) (j' : Fin nC)
    (x : (p1gbΨ D In h322 (.C s j)).O) (h₀ : x.down.1.1 = 0)
    (hx : x ∈ p1bz8V D (.C s j) (.C s' j')) :
    P1byHalf (ΦC) (ΦC) (p1bz8Tau D (.C s j) (.C s' j')) (p1bz8V D (.C s j) (.C s' j'))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .C s j) (j := .C s' j') y y' t) x := by
  obtain rfl : s = s' := p1cc_corner hx h₀
  obtain ⟨y₀', h₀', A, -, AB, K1, K2, Dp, Dm, M, Vw, L1, L2, Ep, Em, M', Vw', N, V, w, q, X, W, H,
    hτ⟩ := p1cc_transition hR hr hx h₀
  obtain ⟨As, r, hAs, hsr⟩ := hρ
  have s1 := hsr x.down.1.2 ((p1co_lt (p1cuPt x.down)).trans_le (hr' s j))
  have s2 := hsr y₀'.down.1.2 ((p1co_lt (p1cuPt y₀'.down)).trans_le (hr' s j'))
  obtain ⟨G, T, hG, hG₀, hGW, hTf, HT⟩ := p1buc13_core hσ D.hC1 hAs H h₀ s1.1 s2.1 s1.2
  have hGd : IsScDomain (parDom (ℂ × ℂ) (ntEuSc D.CC)) G := p1nsi_isScDomain hG
  have ha' : IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc D.CC)) (F := ScBanach.const (ℂ × ℂ)) G
      fun z => (p1ccPrj D.CC isCutoff_stdCutoff (q z) (X z)).1 :=
    IsScSmooth.comp hGd (isScDomain_univ _) (((ScBanach.const (ℂ × ℂ)).prodFstOp
      (ntEuSc D.CC)).isScSmooth (isScDomain_univ _)) (H.smooth.of_subset hGd hGW)
      (mapsTo_univ _ _)
  have hrad : ∀ z ∈ G, ‖(p1ccPrj D.CC isCutoff_stdCutoff (q z) (X z)).1‖ < (ΦC).r := fun z hz =>
    ((p1cuO_mem_iff D.CC isCutoff_stdCutoff).1 (H.mem_O z (hGW hz))).1.trans
      (p1bc_ntSpA1_lt_ntA0 D.CC)
  have hP := p1by_fib_P (V' := ℂ × ℂ) (W := ntEuSc D.CC) (ΦC) hG
    (b := fun z => (p1ccPrj D.CC isCutoff_stdCutoff (q z) (X z)).1) ha' hrad
  refine p1by_half_of_fib hG hG₀ (P1BvFib.comp hG hP hTf) fun y _ hy y' hyy => ?_
  have hy1 : y'.down.1 = p1ccPrj D.CC isCutoff_stdCutoff (q y.down.1) (X y.down.1) := by
    rw [← hyy]; exact (hτ y (hGW hy)).2
  refine ⟨fun ζ _ => ?_, fun t ht g w ξ hw => ?_⟩
  · have h := (ΦC).idem _ (hrad _ hy) (T y.down.1 ζ)
    rw [← hy1] at h ⊢
    exact h
  · obtain ⟨hgeo, hF⟩ := HT _ hy
    rw [← hy1] at hgeo hF
    refine p1buc16_geo CF In h322 hrC hrN hrT (p1buc17_tr H (hGW hy) hy1 hgeo)
      (fun F hFa hFr => ?_) hw g
    obtain ⟨F', a1, a2⟩ := hF F _ hFa hFr
    refine ⟨F', T y.down.1 w.1.down, a1, ?_, a2⟩
    refine (ht w).trans ?_
    rw [← hy1]
    rfl

end Half

/-! ## 3. The families -/

/-- **The conditions of `GWMemoir.p1buc17_half_CC` are small.** -/
theorem p1buc17_small_rad : P1faSmall fun F =>
    (∃ R : p1Conf3 → ℝ, P1ccRadD F.D R ∧ ∀ s j, F.D.rC s j ≤ R (F.D.κC s j)) ∧
    ∃ (ρ : ℝ) (hσ : ∃ e : F.D.CC.s = 2, F.D.CC.σ = ntSig3 ∘ Fin.cast e),
      P1bucRad F.D.CC hσ F.D.hC1 ρ ∧ ∀ s j, F.D.rC s j ≤ ρ := by
  obtain ⟨ρ, hρ, H⟩ := p1buc17_exists_rad
  have h : P1faSmall fun F => ∃ (ρ : ℝ) (hσ : ∃ e : F.D.CC.s = 2,
      F.D.CC.σ = ntSig3 ∘ Fin.cast e), P1bucRad F.D.CC hσ F.D.hC1 ρ ∧ ∀ s j, F.D.rC s j ≤ ρ :=
    ⟨{ p1faOne with C := fun _ _ => ρ, hC := fun _ _ => hρ }, fun F hF => by
      obtain ⟨hσ, h⟩ := H F.D hF.CT hF.CC₀
      exact ⟨ρ, hσ, h, hF.rC⟩⟩
  exact p1cc_small_rad.and h

/-- **The part `a₁ = a₂ = 0` of the field `CC` of `GWMemoir.P1bwtHalvesC`**, on families with small
sizes. -/
theorem p1buc_small_CC00 : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
    (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)) (s : Fin 3) (j : Fin F.nC) (s' : Fin 3)
    (j' : Fin F.nC) (x : (p1gbΨ F.D In h322 (.C s j)).O), x.down.1.1 = 0 →
    x ∈ p1bz8V F.D (.C s j) (.C s' j') →
    P1byHalf (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam F.D.CC)) (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam F.D.CC))
      (p1bz8Tau F.D (.C s j) (.C s' j')) (p1bz8V F.D (.C s j) (.C s' j'))
      (fun y y' t => P1Bz7Real.Geo (p1byReal F.CF In h322 F.hrN F.hrT F.hrC)
        (i := .C s j) (j := .C s' j') y y' t) x :=
  p1buc17_small_rad.mono fun F ⟨⟨_, hR, hr⟩, _, hσ, hρ, hr'⟩ In h322 s j s' j' x h₀ hx =>
    p1buc17_half_CC F.CF In h322 F.hrN F.hrT F.hrC hR hr hσ hρ hr' s j s' j' x h₀ hx

/-- **The field `CC` of `GWMemoir.P1bwtHalvesC` from its part at `a₁ ≠ 0 = a₂`**, on families with
small sizes. -/
theorem p1buc_small_CC : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
    (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)) (s : Fin 3) (j : Fin F.nC) (s' : Fin 3)
    (j' : Fin F.nC) (x : (p1gbΨ F.D In h322 (.C s j)).O),
    (x.down.1.1.1 ≠ 0 → P1byHalf (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam F.D.CC))
      (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam F.D.CC))
      (p1bz8Tau F.D (.C s j) (.C s' j')) (p1bz8V F.D (.C s j) (.C s' j'))
      (fun y y' t => P1Bz7Real.Geo (p1byReal F.CF In h322 F.hrN F.hrT F.hrC)
        (i := .C s j) (j := .C s' j') y y' t) x) →
    x.down.1.1.2 = 0 → x ∈ p1bz8V F.D (.C s j) (.C s' j') →
    P1byHalf (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam F.D.CC)) (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam F.D.CC))
      (p1bz8Tau F.D (.C s j) (.C s' j')) (p1bz8V F.D (.C s j) (.C s' j'))
      (fun y y' t => P1Bz7Real.Geo (p1byReal F.CF In h322 F.hrN F.hrT F.hrC)
        (i := .C s j) (j := .C s' j') y y' t) x :=
  p1buc_small_CC00.mono fun F H In h322 s j s' j' x h h₂ hx => by
    by_cases h₁ : x.down.1.1.1 = 0
    · exact H In h322 s j s' j' x (Prod.ext h₁ h₂) hx
    · exact h h₁

/-- **Families with the conditions exist below all sizes.** -/
theorem p1buc_exists_fam (ρ : P1faSize) : ∃ F : P1FinFam, P1faFit ρ F ∧
    (∃ R : p1Conf3 → ℝ, P1ccRadD F.D R ∧ ∀ s j, F.D.rC s j ≤ R (F.D.κC s j)) ∧
    ∃ (ρ : ℝ) (hσ : ∃ e : F.D.CC.s = 2, F.D.CC.σ = ntSig3 ∘ Fin.cast e),
      P1bucRad F.D.CC hσ F.D.hC1 ρ ∧ ∀ s j, F.D.rC s j ≤ ρ :=
  p1buc17_small_rad.exists_fit ρ

/-- **Points as in `GWMemoir.p1buc_small_CC00` exist** in every corner chart. -/
theorem p1buc_point_witness (F : P1FinFam) (In : P1G2TransIn F.D)
    (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)) (s : Fin 3) (j : Fin F.nC) :
    ∃ x : (p1gbΨ F.D In h322 (.C s j)).O, x.down.1.1 = 0 ∧
      x ∈ p1bz8V F.D (.C s j) (.C s j) := by
  obtain ⟨q₀, h1, h2⟩ := p1cc_transition_witness (D := F.D) s j
  exact ⟨q₀, h2, h1⟩

end GWMemoir
