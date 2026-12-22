import GWMemoir.P1CCa12
import GWMemoir.P1NN107

/-!
# The corner charts near two nodes: the new section away from the nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56) and
Lemmas 3.14–3.17 (the transitions between charts of the same type), for the corner charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`, near a stable map on the chain `A – B – C`.

* **`p1cc_far`**: let `x(s)` be sc-smooth into `E_c`, `q(s)` sc-smooth parameters of the domain maps
  `D_A, D_B, D_C` (`P1ccNd`), `g` a change of target, and `τ < 1`.  Near the base point there is an
  sc-smooth `T(s) ∈ E_c` such that `exp(η_{T(s)}) = g ∘ exp(η_{x(s)}) ∘ (D_A ⊔ D_B ⊔ D_C)` at the
  points of `A`, `B`, `C` at distance from the nodes given by the height `τ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- **The map of a point `T` near the nodes**: `exp(η_T) = g ∘ exp(η_x) ∘ (D_A ⊔ D_B ⊔ D_C)` at the
points of height `≤ τ`, and `≥ −τ` on `B`. -/
structure P1ccFar {C : NTChart chain3 ntCentre3} (g : S2 → S2) (DA DB DC : S2 → S2) (τ : ℝ)
    (x T : (ntEuSc C) 0) : Prop where
  A : ∀ y, p1nsHt y ≤ τ → p1ccUx T (NTSph.comp chain3.k 0 y) =
    g (p1ccUx x (NTSph.comp chain3.k 0 (DA y)))
  B : ∀ y, p1nsHt y ≤ τ → -τ ≤ p1nsHt y → p1ccUx T (NTSph.comp chain3.k 1 y) =
    g (p1ccUx x (NTSph.comp chain3.k 1 (DB y)))
  C : ∀ y, p1nsHt y ≤ τ → p1ccUx T (NTSph.comp chain3.k 2 y) =
    g (p1ccUx x (NTSph.comp chain3.k 2 (DC y)))

section Far

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (hs1 : ∀ j, C.A.s0 j = 1)
  {AB : ℂ × ℂ} {K1 K2 Dp Dm : ℂ × p1ccPar → ℂ} {M : ℝ} {Vw : Set p1ccPar}
  {L1 L2 Ep Em : ℂ × p1ccPar → ℂ} {M' : ℝ} {Vw' : Set p1ccPar} {N : Set (ℂ × p1ccPar)}
  (H : P1ccNd AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N)

/-- `A` and `C` carry the points `w` with `T w` equal to the section of the point. -/
lemma p1cc_eta_zero_of {T : (ntEuSc C) 0} {y : S2}
    (h : p1ccUx T (NTSph.comp chain3.k 0 y) = y) : ntocEta C T (NTSph.comp chain3.k 0 y) = 0 := by
  rw [p1ccUx_A] at h
  exact p1ng1_ex_inj y (h.trans (p1NLocEx_zero y).symm)

set_option maxHeartbeats 1600000 in
-- the three parts of the new section on the chain are assembled in one statement
include hσ hs1 H in
/-- **The new section away from the nodes**, sc-smooth along `s ↦ (q(s), x(s))`. -/
theorem p1cc_far {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) {O : Set E2}
    {Ge : E2 → E2} (hOo : IsOpen O) (hGe : ContDiff ℝ ∞ Ge)
    (hOs : ∀ v ∈ O, g ((φp).symm v) ∈ (φp).source)
    (hO : ∀ v ∈ O, Ge v = φp (g ((φp).symm v)))
    {S : ScBanach} {U : Set (S 0)} (hUo : IsOpen U) {x : S 0 → (ntEuSc C) 0}
    (hxs : IsScSmooth U x) {q : S 0 → ℂ × p1ccPar}
    (hqs : IsScSmooth (F := ScBanach.const (ℂ × p1ccPar)) U q) (hqN : ∀ s ∈ U, q s ∈ N)
    {s₀ : S 0} (hs₀ : s₀ ∈ U) (hq₀ : q s₀ = ((0 : ℂ), ((0 : ℂ), AB)))
    (hxO : ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ y,
      ntocEta C (x s₀) (NTSph.comp chain3.k v y) ∈ O)
    {x₀' : (ntEuSc C) 0} (hrel : ∀ y, p1ccUx x₀' (NTSph.comp chain3.k 0 y) =
      g (p1ccUx (x s₀) (NTSph.comp chain3.k 0 (p1Mob (p1ttCf K1 K2 Dp (q s₀)) y))))
    (hz0 : ∀ s ∈ U, g (p1ccUx (x s) (NTSph.comp chain3.k 0
      (p1Mob (p1ttCf K1 K2 Dp (q s)) (pt 0)))) = pt 0)
    (hz1 : ∀ s ∈ U, g (p1ccUx (x s) (NTSph.comp chain3.k 0
      (p1Mob (p1ttCf K1 K2 Dp (q s)) (pt 1)))) = pt 1)
    {τ : ℝ} (hτ : τ < 1) :
    ∃ V : Set (S 0), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ U ∧ ∃ T : S 0 → (ntEuSc C) 0, IsScSmooth V T ∧
      ∀ s ∈ V, P1ccFar g (p1Mob (p1ttCf K1 K2 Dp (q s))) (p1Mob (p1ttCg K1 K2 Dm (q s)))
        (p1Mob (p1ttCg L1 L2 Em (p1ccSw (q s)))) τ (x s) (T s) := by
  have hN₀ : q s₀ ∈ N := hqN s₀ hs₀
  have hqc : ContinuousOn q U := hqs.isSc1.isSc0.continuousOn_base
  have hxc : ContinuousOn x U := hxs.isSc1.isSc0.continuousOn_base
  have hUd : IsScDomain S U := p1nsi_isScDomain hUo
  obtain ⟨hΛo, hcf, hcg⟩ := p1tt_families H.co1.k1_smooth H.co1.k2_smooth H.co1.dp_smooth
    H.co1.dm_smooth
  obtain ⟨hΛo', hcf', hcg'⟩ := p1tt_families H.co2.k1_smooth H.co2.k2_smooth H.co2.dp_smooth
    H.co2.dm_smooth
  have hswc := p1ccSw_contDiff.continuous
  have hsw : ∀ κ, ContMDiffAt 𝓘(ℝ, ℂ × p1ccPar) 𝓘(ℝ, ℂ × p1ccPar) ∞ p1ccSw κ := fun κ =>
    p1ccSw_contDiff.contMDiff.contMDiffAt
  set cA := p1ttCf K1 K2 Dp with hcA
  set cB := p1ttCg K1 K2 Dm with hcB
  set cC : ℂ × p1ccPar → p1Conf3 := fun κ => p1ttCg L1 L2 Em (p1ccSw κ) with hcC
  have hcCs : ∀ κ ∈ p1ccSw ⁻¹' p1ttLa L1 L2, ContMDiffAt 𝓘(ℝ, ℂ × p1ccPar) p1I3 ∞ cC κ :=
    fun κ hκ => ContMDiffAt.comp κ (hcg' _ hκ) (hsw κ)
  have hκ₁ : q s₀ ∈ p1ttLa K1 K2 := H.la1 _ hN₀
  have hκ₂ : q s₀ ∈ p1ccSw ⁻¹' p1ttLa L1 L2 := H.la2 _ hN₀
  have h0 : (q s₀).1 = 0 := by rw [hq₀]
  have h00 : sdnl_cZ (q s₀).1 * sdnl_cZ (q s₀).2.1 = 0 := by rw [h0, sdnl_cZ_zero, zero_mul]
  -- the heights
  set τ₁ : ℝ := max τ (19 / 20) with hτ₁
  have hτ₁1 : τ₁ < 1 := max_lt hτ (by norm_num)
  have hτ₁2 : 19 / 20 ≤ τ₁ := le_max_right _ _
  obtain ⟨τ₂, h12, hτ₂⟩ := exists_between hτ₁1
  have hfix : p1Mob (cA (q s₀)) (pt 2) = pt 2 := p1tt_cf_zero_at h0
  obtain ⟨H₁, hH₁1, hH₁⟩ := p1ng1_exists_height (f := p1Mob (cA (q s₀)))
    (p1nf4Mu cA (q s₀)).continuous (fun y hy => p1tt_cf_zero_pt2 h0 hy) hτ₂
  have hrel1 : ∀ y, p1NPre p1NLoc (p1ccEt1 C (p1ccOA hσ 0 x₀')) (Sum.inl y) =
      g (p1NPre p1NLoc (p1ccEt1 C (p1ccOA hσ 0 (x s₀))) (Sum.inl (p1Mob (cA (q s₀)) y))) :=
    fun y => by rw [p1ccUx_OA_inl, p1ccUx_OA_inl]; exact hrel y
  obtain ⟨m, hm, Hm, hHm1, hmar⟩ := p1ng1_margin (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C)
    hg.continuous hfix hrel1
  obtain ⟨Hh, hHh, hHh1⟩ := exists_between (show max (max H₁ τ₂) (max (4 / 5) Hm) < 1 from
    max_lt (max_lt hH₁1 hτ₂) (max_lt (by norm_num) hHm1))
  have hHh2 : H₁ < Hh := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hHh
  have hHh3 : τ₂ < Hh := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hHh
  have hHh4 : 4 / 5 < Hh := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hHh
  have hHh5 : Hm < Hh := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hHh
  obtain ⟨Hi, hHi, hHi1⟩ := exists_between hHh1
  set χ := p1ccHi τ₁ τ₂ with hχ
  have hχn : ∀ᶠ y in 𝓝 (pt 2), χ y = 0 := p1ccHi_near h12 hτ₂
  have hχ1 : ∀ y, p1nsHt y ≤ τ₁ → χ y = 1 := fun y hy => p1ccHi_one h12 hy
  have hχH : ∀ y, χ y ≠ 0 → p1nsHt y ≤ τ₂ := fun y hy => p1ccHi_ht h12 hy
  -- the part on `A`
  obtain ⟨As⟩ := ncM_sectionAtlas
  obtain ⟨GB⟩ := exists_glueData (E := E3) sphere3_chartsOnto (p1nsCst E3 As) rfl
  have hOAs : IsScSmooth U fun s => p1ccOA hσ 0 (x s) :=
    IsScSmooth.comp hUd (isScDomain_univ _) ((p1ccOA hσ).isScSmooth (isScDomain_univ _)) hxs
      (mapsTo_univ _ _)
  have hidB : ∀ y, p1nf4Mu cB (q s₀) y = y := fun y => H.base_B hN₀ h0 y
  have hidC : ∀ y, p1nf4Mu cC (q s₀) y = y := fun y => H.base_C hN₀ h00 y
  obtain ⟨V₁, hV₁o, hs₁, hV₁U, T₁, hT₁s, hT₁⟩ := p1mx_far (cf := cA) (cg := cB) (gf := g)
    (Gf := fun _ => 0) (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C) (p1csA1_glueCharts C)
    (p1cc_s0A1 hs1) (p1csA1_isStdNeck C) (p1cc_s0A1 hs1) (p1ccD1 C) As C.δ C.h0 C.hmono
    hΛo hΛo hcf hcg hHh1 hHh4.le GB hg contDiff_const hm hUo hqc hqs
    hOAs.isSc1.isSc0.continuousOn_base hOAs hs₀ hκ₁ hκ₁ (hmar Hh hHh5.le hHh1) (H' := τ₂) χ hχn
    (fun y hy => hχ1 y (hy.le.trans hτ₁2)) hχH (fun y hy => (hH₁ y hy).trans hHh2)
    (fun y hy => by rw [hidB]; exact hy.trans_lt hHh3)
    (fun s _ => p1ng1_continuous_pre (p1NEta_spec _ _ _ _ (p1ccD1 C) _).1)
    (fun s hs => by
      refine Eq.trans ?_ (hz1 s hs)
      exact congrArg g (p1ccUx_OA_inl hσ (x s) _))
  -- the parts on `B` and `C`
  obtain ⟨XB, hXB⟩ := p1cc_exists_inB C As hHi hHi1
  obtain ⟨XC, hXC⟩ := p1cc_exists_inC C As hHi hHi1
  obtain ⟨YB, hYB⟩ := p1cc_exists_outB (C := C) As hs1 χ hχn
  obtain ⟨YC, hYC⟩ := p1cc_exists_outC (C := C) As χ hχn
  obtain ⟨V₂, hV₂o, hs₂, hV₂U, WB, hWBs, hWB⟩ := p1cc_moved As C.δ C.h0 C.hmono hΛo hcg
    (XB.comp (p1ccIn C)) YB hGe hUo hqc hqs hxs hs₀ hκ₁
  obtain ⟨V₃, hV₃o, hs₃, hV₃U, WC, hWCs, hWC⟩ := p1cc_moved As C.δ C.h0 C.hmono
    (hΛo'.preimage hswc) hcCs (XC.comp (p1ccIn C)) YC hGe hUo hqc hqs hxs hs₀ hκ₂
  -- the open conditions
  have hqat : ContinuousAt q s₀ := hqc.continuousAt (hUo.mem_nhds hs₀)
  have hxat : ContinuousAt x s₀ := hxc.continuousAt (hUo.mem_nhds hs₀)
  have hnO : ∀ᶠ z in 𝓝 (x s₀), ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ y,
      ntocEta C z (NTSph.comp chain3.k v y) ∈ O := by
    have hK : IsCompact ((range fun y => ntocEta C (x s₀) (NTSph.comp chain3.k 1 y)) ∪
        range fun y => ntocEta C (x s₀) (NTSph.comp chain3.k 2 y)) :=
      (isCompact_range (p1cs_continuous_ghost (ntocEta_spec C _).1 (v := 1) (by decide))).union
        (isCompact_range (p1cs_continuous_ghost (ntocEta_spec C _).1 (v := 2) (by decide)))
    obtain ⟨ρ, hρ, hρO⟩ := hK.exists_thickening_subset_open hOo (by
      rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · exact hxO 1 (by decide) y
      · exact hxO 2 (by decide) y)
    filter_upwards [p1cc_ghost_near (x s₀) hρ] with z hz v hv y
    refine hρO (Metric.mem_thickening_iff.2 ⟨ntocEta C (x s₀) (NTSph.comp chain3.k v y), ?_, ?_⟩)
    · rcases p1cec_fin3 v with rfl | rfl | rfl
      · exact absurd rfl hv
      · exact Or.inl ⟨y, rfl⟩
      · exact Or.inr ⟨y, rfl⟩
    · rw [dist_eq_norm]; exact hz v hv y
  have hcf'' : ∀ κ ∈ p1ccSw ⁻¹' p1ttLa L1 L2, ContMDiffAt 𝓘(ℝ, ℂ × p1ccPar) p1I3 ∞
      (fun κ => p1ttCf L1 L2 Ep (p1ccSw κ)) κ :=
    fun κ hκ => ContMDiffAt.comp κ (hcf' _ hκ) (hsw κ)
  have e1 := hqat.eventually (p1ng1_ht_near hcg hκ₁ (H' := τ₂) (H := Hh)
    fun y hy => by rw [hidB]; exact hy.trans_lt hHh3)
  have e2 := hqat.eventually (p1ng1_ht_near hcCs hκ₂ (H' := τ₂) (H := Hh)
    fun y hy => by rw [hidC]; exact hy.trans_lt hHh3)
  have e3 := hqat.eventually (p1ng1_ht_near hcf'' hκ₂ (H' := τ₂) (H := Hh)
    fun y hy => by
      rw [show p1nf4Mu (fun κ => p1ttCf L1 L2 Ep (p1ccSw κ)) (q s₀) y = y from
        H.base_B' hN₀ h0 y]
      exact hy.trans_lt hHh3)
  obtain ⟨V₄, hV₄s, hV₄o, hs₄⟩ := mem_nhds_iff.1 (((e1.and e2).and e3).and (hxat.eventually hnO))
  set V := (V₁ ∩ V₂) ∩ (V₃ ∩ V₄) with hV
  have hVo : IsOpen V := (hV₁o.inter hV₂o).inter (hV₃o.inter hV₄o)
  have hVd : IsScDomain S V := p1nsi_isScDomain hVo
  -- the sections
  let ch : S2 → ℝ := fun y => p1nsChit y * χ y + (1 - p1nsChit y) * χ (gwIso_R y)
  have hchc : Continuous ch := by
    have a := (contMDiff_p1nsCut (-1 / 2) 0).continuous
    have b := χ.contMDiff.continuous
    exact (a.mul b).add ((continuous_const.sub a).mul (b.comp gwIso_R.continuous))
  have hch0 : ∀ y, ch y ≠ 0 → p1nsHt y ≤ τ₂ ∧ -τ₂ ≤ p1nsHt y := by
    intro y hy
    have hτ₂0 : (1 : ℝ) / 2 ≤ τ₂ := by linarith
    by_contra hcon
    apply hy
    change p1nsChit y * χ y + (1 - p1nsChit y) * χ (gwIso_R y) = 0
    rcases not_and_or.1 hcon with h | h
    · rw [p1nsChit_one (by linarith [not_le.1 h]), not_not.1 fun h' => h (hχH y h')]; ring
    · have h' := not_le.1 h
      rw [p1nsChit_zero (by linarith), not_not.1 fun h'' : χ (gwIso_R y) ≠ 0 =>
        absurd (hχH _ h'') (not_le.2 (by rw [p1nsHt_R]; linarith))]
      ring
  have hch1 : ∀ y, p1nsHt y ≤ τ₁ → -τ₁ ≤ p1nsHt y → ch y = 1 := by
    intro y h h'
    change p1nsChit y * χ y + (1 - p1nsChit y) * χ (gwIso_R y) = 1
    rw [hχ1 y h, hχ1 (gwIso_R y) (by rw [p1nsHt_R]; linarith)]; ring
  let Z : S 0 → Section E2 chain3.X := fun s =>
    p1ciMk (fun y => p1ccEt1 C (T₁ s) (Sum.inl y))
      (fun y => ch y • Ge (ntocEta C (x s) (NTSph.comp chain3.k 1 (p1Mob (cB (q s)) y))))
      (fun y => χ y • Ge (ntocEta C (x s) (NTSph.comp chain3.k 2 (p1Mob (cC (q s)) y))))
  let W : S 0 → (blocks C.ntAtlas C.δ C.h0 C.hmono) 0 := fun s =>
    ((p1ciTr1 C).comp (p1ccIn1 C)) 0 (T₁ s) + WB s + WC s
  have hWs : IsScSmooth V W := by
    refine ((IsScSmooth.comp hVd (isScDomain_univ _)
      (((p1ciTr1 C).comp (p1ccIn1 C)).isScSmooth (isScDomain_univ _))
      (hT₁s.of_subset hVd fun s hs => hs.1.1) (mapsTo_univ _ _)).add hVd
        (hWBs.of_subset hVd fun s hs => hs.1.2)).add hVd (hWCs.of_subset hVd fun s hs => hs.2.1)
  have hZr : ∀ s ∈ V, IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (Z s) (W s) := by
    intro s hs
    obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := hV₄s hs.2.2
    have r1 := p1ciTr1_isRep (p1NEta_spec _ _ _ _ (p1ccD1 C) (T₁ s)).2.2.1
    obtain ⟨-, ρ, hρ, hρr⟩ := hWB s hs.1.2
    obtain ⟨-, ρ', hρ', hρr'⟩ := hWC s hs.2.1
    obtain ⟨ξ, hξ, hξe⟩ := hXB _ _ (ntocEta_spec C (x s)).2.2.1
    obtain ⟨ξ', hξ', hξe'⟩ := hXC _ _ (ntocEta_spec C (x s)).2.2.1
    have r2 := hYB _ _ (hρr ξ hξ)
    have r3 := hYC _ _ (hρr' ξ' hξ')
    rw [← hρ] at r2
    rw [← hρ'] at r3
    refine p1ns_isRep_congr ?_ ((r1.add r2).add r3)
    have hsec := (hT₁ s hs.1.1).2.2
    funext w
    obtain ⟨v, y, rfl⟩ := NTSph.exists_comp w
    rcases p1cec_fin3 v with rfl | rfl | rfl
    · change p1ccEt1 C (T₁ s) (Sum.inl y) + 0 + 0 = _
      rw [add_zero, add_zero]; rfl
    · change p1nsChit y • p1ccEt1 C (T₁ s) (Sum.inr y) + ch y • Ge (ξ (p1nf4Mu cB (q s) y)) + 0 =
        ch y • Ge (ntocEta C (x s) (NTSph.comp chain3.k 1 (p1Mob (cB (q s)) y)))
      have e : p1ccEt1 C (T₁ s) (Sum.inr y) = 0 := by
        refine (congrFun hsec _).trans ?_
        change χ y • (0 : E2) = 0
        exact smul_zero _
      rw [e, smul_zero, zero_add, add_zero]
      by_cases hy : ch y = 0
      · rw [hy, zero_smul, zero_smul]
      · obtain ⟨g1, g2⟩ := hch0 y hy
        have k1 := f1 y g1
        have k2 := f3 (gwIso_R y) (by rw [p1nsHt_R]; linarith)
        have k3 : p1nf4Mu (fun κ => p1ttCf L1 L2 Ep (p1ccSw κ)) (q s) (gwIso_R y) =
            gwIso_R (p1nf4Mu cB (q s) y) := H.compat (hqN s (hV₁U hs.1.1)) y
        rw [k3, p1nsHt_R] at k2
        rw [hξe _ k1.le (by linarith)]
        rfl
    · change 0 + 0 + χ y • Ge (ξ' (p1nf4Mu cC (q s) y)) =
        χ y • Ge (ntocEta C (x s) (NTSph.comp chain3.k 2 (p1Mob (cC (q s)) y)))
      rw [add_zero, zero_add]
      by_cases hy : χ y = 0
      · rw [hy, zero_smul, zero_smul]
      · rw [hξe' _ (f2 y (hχH y hy)).le]
        rfl
  have hχ2 : χ (pt 2) = 0 := hχn.self_of_nhds
  have hsA : ∀ s ∈ V, p1ccEt1 C (T₁ s) (Sum.inl (pt 2)) = 0 := fun s hs => by
    refine (congrFun (hT₁ s hs.1.1).2.2 _).trans ?_
    change χ (pt 2) • _ = (0 : E2)
    rw [hχ2, zero_smul]
  have hZc : ∀ s ∈ V, IsContSection ntCentre3.fold (Z s) := by
    intro s hs
    have hc1 := (p1NEta_spec _ _ _ _ (p1ccD1 C) (T₁ s)).1
    have hcx := (ntocEta_spec C (x s)).1
    refine p1ci_isContSection (fun z => ?_) ?_ ?_
    · exact (Topology.IsOpenEmbedding.inl.continuousAt_iff).2 (hc1 (Sum.inl z))
    · exact hchc.smul (hGe.continuous.comp ((p1cs_continuous_ghost hcx (v := 1) (by decide)).comp
        (p1mx_continuous_mob _)))
    · exact χ.contMDiff.continuous.smul (hGe.continuous.comp
        ((p1cs_continuous_ghost hcx (v := 2) (by decide)).comp (p1mx_continuous_mob _)))
  have hAval : ∀ s ∈ V, ∀ y, p1nsHt y ≤ τ₁ →
      p1NPre p1NLoc (p1ccEt1 C (T₁ s)) (Sum.inl y) =
        g (p1ccUx (x s) (NTSph.comp chain3.k 0 (p1Mob (cA (q s)) y))) := by
    intro s hs y hy
    obtain ⟨-, h2, h3⟩ := hT₁ s hs.1.1
    have a := h3
    refine Eq.trans ?_ (congrArg g (p1ccUx_OA_inl hσ (x s) _))
    have e : p1ccEt1 C (T₁ s) (Sum.inl y) = p1NLocInv y (p1ng1T (p1csA1_isStdNeck C) C.δ C.h0
        C.hmono (p1ccD1 C) cA g (q s) (p1ccOA hσ 0 (x s)) y) := by
      refine (congrFun h3 _).trans ?_
      change χ y • _ = _
      rw [hχ1 y hy, one_smul]
    exact (congrArg (fun v : E2 => p1NLoc.ex ⟨y, v⟩) e).trans
      (p1NLoc_ex_inv (h2 y (hy.trans h12.le)).2.2)
  have hfixz : ∀ {y : S2} {v : E2}, p1NLoc.ex ⟨y, v⟩ = y → v = 0 := fun {y v} h =>
    p1ng1_ex_inj y (h.trans (p1NLocEx_zero y).symm)
  have hmem : ∀ s ∈ V, W s ∈ ntEu C := by
    intro s hs
    refine p1cc_mem_ntEu hσ (hZc s hs) (p1cc_matching ?_ ?_) (hZr s hs) ?_ ?_
    · change p1ccEt1 C (T₁ s) (Sum.inl (pt 2)) = ch (pt 2) • _
      rw [hsA s hs, not_not.1 fun h => absurd (hch0 (pt 2) h).1 (by
        rw [p1nsHt_pt2]; exact not_le.2 hτ₂), zero_smul]
    · change ch (-pt 2) • _ = χ (pt 2) • _
      rw [hχ2, zero_smul, not_not.1 fun h => absurd (hch0 (-pt 2) h).2 (by
        rw [p1nsHt_neg_two]; exact not_le.2 (by linarith)), zero_smul]
    · exact hfixz ((hAval s hs (pt 0) (by rw [p1nsHt_pt0]; linarith)).trans
        (hz0 s (hV₁U hs.1.1)))
    · exact hfixz ((hAval s hs (pt 1) (by rw [p1nsHt_pt1]; linarith)).trans
        (hz1 s (hV₁U hs.1.1)))
  have hGval : ∀ s ∈ V, ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ y,
      (φp).symm (Ge (ntocEta C (x s) (NTSph.comp chain3.k v y))) =
        g (p1ccUx (x s) (NTSph.comp chain3.k v y)) := by
    intro s hs v hv y
    have h := (hV₄s hs.2.2).2 v hv y
    rw [hO _ h, p1ccUx_gh _ hv, (φp).left_inv (hOs _ h)]
  refine ⟨V, hVo, ⟨⟨hs₁, hs₂⟩, hs₃, hs₄⟩, fun s hs => hV₁U hs.1.1,
    scCod (nt_isScSubspace_Eu C) W, isScSmooth_scCod _ hVo hWs hmem, fun s hs => ?_⟩
  have hval : ntocEta C (scCod (nt_isScSubspace_Eu C) W s) = Z s := by
    refine p1cc_eta_eq (hZc s hs) ?_
    have e := scCod_val (nt_isScSubspace_Eu C) (f := W) (hmem s hs)
    exact e.symm ▸ hZr s hs
  refine ⟨fun y hy => ?_, fun y hy hy' => ?_, fun y hy => ?_⟩
  · rw [p1ccUx_A, hval]
    exact hAval s hs y (hy.trans (le_max_left _ _))
  · rw [p1ccUx_gh _ (by decide), hval]
    change (φp).symm (ch y • Ge _) = _
    rw [hch1 y (hy.trans (le_max_left _ _)) (by linarith [le_max_left τ (19 / 20 : ℝ)]), one_smul]
    exact hGval s hs 1 (by decide) _
  · rw [p1ccUx_gh _ (by decide), hval]
    change (φp).symm (χ y • Ge _) = _
    rw [hχ1 y (hy.trans (le_max_left _ _)), one_smul]
    exact hGval s hs 2 (by decide) _

end Far

end GWMemoir
