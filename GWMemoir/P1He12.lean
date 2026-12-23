import GWMemoir.P1He11
import GWMemoir.P1CCa18

/-!
# The corner charts near two nodes: the new section, for target maps depending on a parameter and on
the point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.57, p. 58) and
Lemmas 3.14–3.17, for the corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a stable map on the chain
`A – B – C`.

* `p1he_cc_band₁`, `p1he_cc_band₂`: the relations on the bands at the two nodes;
* **`p1he_cccore`**: along sc-smooth `a(s) = (a₁, a₂)`, `x(s)`, parameters `q(s)` of the domain maps
  and `l(s)` of the target maps, near a base point with `a = 0`, there is an sc-smooth `X(s)` with
  the relation `P1heCcRel`.  With one map `g` in place of the families this is the part of
  `GWMemoir.p1cc_exists_loc` after the choice of the parameters.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)
open Neck.Trans257

local notation "mI" => Complex.I
local notation "kI" => (1 - Complex.I)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

section Band

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (hs1 : ∀ j, C.A.s0 j = 1) {g₁ g₂ : S2 → S2} {GA GB GC : S2 → S2 → S2} {DA DB DC E : S2 → S2}
  {τ σ : ℝ} {x T : (ntEuSc C) 0}

/-- The relations on the band at the node `A ∼ B`. -/
lemma p1he_cc_band₁ (F : P1heCcFar GA GB GC DA DB DC τ x T)
    (hn : ∀ s, σ < s → ∀ t w, GA (p1ng1Pt s t) w = g₁ w ∧ GB (p1ng1Pt s t) w = g₁ w) (h0 : 0 ≤ σ)
    (hτ : p1nsHt (p1ng1Pt (σ + 1) 0) ≤ τ) {X₁ : (p1ccE1 C) 0}
    (sA : ∀ y, p1NPre p1NLoc (p1ccEt1 C X₁) (Sum.inl y) = p1ccUx x (NTSph.comp chain3.k 0 y))
    (sB : ∀ y, -9 / 10 ≤ p1nsHt y →
      p1NPre p1NLoc (p1ccEt1 C X₁) (Sum.inr y) = p1ccUx x (NTSph.comp chain3.k 1 y))
    (htB : ∀ y, |p1nsHt (DB y) - p1nsHt y| < 1 / 1600) :
    P1mxBand g₁ DA DB (p1ccEt1 C X₁) (p1ccEt1 C (p1ccOA hσ 0 T)) σ := by
  intro s hs t
  have h1 : p1nsHt (p1ng1Pt s t) ≤ τ := ((p1ng1_ht_pt_lt t 0).2 hs.2).le.trans hτ
  have h2 := p1cc_ht_pt (h0.trans hs.1.le) t
  have h3 := abs_lt.1 (htB (p1ng1Pt s t))
  refine ⟨?_, ?_⟩
  · rw [p1ccUx_OA_inl, sA]; exact (F.A _ h1).trans (hn s hs.1 t _).1
  · rw [p1ccUx_OA_inr hσ T (by linarith), sB _ (by linarith)]
    exact (F.B _ h1 (by linarith)).trans (hn s hs.1 t _).2

/-- The relations on the band at the node `B ∼ C`. -/
lemma p1he_cc_band₂ (F : P1heCcFar GA GB GC DA DB DC τ x T)
    (hn : ∀ s, σ < s → ∀ t w, GB (gwIso_R (p1ng1Pt s t)) w = g₂ w ∧ GC (p1ng1Pt s t) w = g₂ w)
    (h0 : 1599 / 1600 ≤ p1nsHt (p1ng1Pt σ 0)) (hτ : p1nsHt (p1ng1Pt (σ + 1) 0) ≤ τ)
    (hc : ∀ y, E (gwIso_R y) = gwIso_R (DB y))
    (htE : ∀ y, |p1nsHt (E y) - p1nsHt y| < 1 / 1600) :
    P1mxBand g₂ E DC (p1ccEt2 C (p1ccPB hs1 x)) (p1ccEt2 C (p1ccPB hs1 T)) σ := by
  intro s hs t
  have h1 : p1nsHt (p1ng1Pt s t) ≤ τ := ((p1ng1_ht_pt_lt t 0).2 hs.2).le.trans hτ
  have h2 : 1599 / 1600 < p1nsHt (p1ng1Pt s t) := h0.trans_lt ((p1ng1_ht_pt_lt 0 t).2 hs.1)
  have h3 := abs_lt.1 (htE (p1ng1Pt s t))
  refine ⟨?_, ?_⟩
  · rw [p1ccUx_PB_inl hs1 T (by linarith), p1ccUx_PB_inl hs1 x (by linarith),
      F.B _ (by rw [p1nsHt_R]; linarith) (by rw [p1nsHt_R]; linarith),
      ← gwIso_R_R (DB _), ← hc, gwIso_R_R]
    exact (hn s hs.1 t _).1
  · rw [p1ccUx_PB_inr, p1ccUx_PB_inr]; exact (F.C _ h1).trans (hn s hs.1 t _).2

end Band

section Core

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (hs1 : ∀ j, C.A.s0 j = 1)
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

set_option maxHeartbeats 4000000 in
-- the assembly uses the data of the two neck steps and of the part away from the nodes
include hσ hs1 in
/-- **The new section near a base point with `a₁ = a₂ = 0`**, for target maps `G_{l(s),y}` on the
three spheres which are `g₁` near the first and `g₂` near the second node, and given parameters
`q(s)` of the domain maps. -/
theorem p1he_cccore {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ ρ > 0, ∀ {g₁ g₂ : S2 → S2} {GA GB GC : Q → S2 → S2 → S2} {Λ : Set Q},
      P1heCcNear g₁ g₂ GA GB GC Λ →
      ∀ {AB : ℂ × ℂ} {K1 K2 Dp Dm : ℂ × p1ccPar → ℂ} {M : ℝ} {Vw : Set p1ccPar}
        {L1 L2 Ep Em : ℂ × p1ccPar → ℂ} {M' : ℝ} {Vw' : Set p1ccPar} {N : Set (ℂ × p1ccPar)},
      P1ccNd AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N →
      ∀ {S : ScBanach} {U : Set (S 0)}, IsOpen U →
      ∀ {a : S 0 → ℂ × ℂ}, IsScSmooth (F := ScBanach.const (ℂ × ℂ)) U a →
      ∀ {x : S 0 → (ntEuSc C) 0}, IsScSmooth U x → (∀ s ∈ U, ‖x s‖ < ρ) →
      ∀ {q : S 0 → ℂ × p1ccPar}, IsScSmooth (F := ScBanach.const (ℂ × p1ccPar)) U q →
        (∀ s ∈ U, q s ∈ N) →
        (∀ s ∈ U, p1ccB p1ccQp1 (p1ccQm1 mI kI) (q s) = (a s).1) →
        (∀ s ∈ U, p1ccB (p1ccQp2 mI kI) (p1ccQm2 kI) (p1ccSw (q s)) = (a s).2) →
        (∀ s ∈ U, (a s).1 = 0 ↔ (q s).1 = 0) → (∀ s ∈ U, (a s).2 = 0 ↔ (q s).2.1 = 0) →
      ∀ {l : S 0 → Q}, IsScSmooth (F := ScBanach.const Q) U l →
        (∀ s ∈ U, GA (l s) (pt 0) (p1ccUx (x s) (NTSph.comp chain3.k 0
          (p1Mob (p1ttCf K1 K2 Dp (q s)) (pt 0)))) = pt 0) →
        (∀ s ∈ U, GA (l s) (pt 1) (p1ccUx (x s) (NTSph.comp chain3.k 0
          (p1Mob (p1ttCf K1 K2 Dp (q s)) (pt 1)))) = pt 1) →
      ∀ {s₀ : S 0}, s₀ ∈ U → q s₀ = ((0 : ℂ), ((0 : ℂ), AB)) → l s₀ ∈ Λ →
      ∀ {x₀' : (ntEuSc C) 0}, ‖x₀'‖ < ρ →
        (∀ y, p1ccUx x₀' (NTSph.comp chain3.k 0 y) = GA (l s₀) y
          (p1ccUx (x s₀) (NTSph.comp chain3.k 0 (p1Mob (p1ttCf K1 K2 Dp (q s₀)) y)))) →
        (∀ y, p1ccUx x₀' (NTSph.comp chain3.k 1 y) = GB (l s₀) y
          (p1ccUx (x s₀) (NTSph.comp chain3.k 1 y))) →
        (∀ y, p1ccUx x₀' (NTSph.comp chain3.k 2 y) = GC (l s₀) y
          (p1ccUx (x s₀) (NTSph.comp chain3.k 2 y))) →
      ∃ V : Set (S 0), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ U ∧ ∃ X : S 0 → (ntEuSc C) 0, IsScSmooth V X ∧
        X s₀ = x₀' ∧
        P1mxNeckForm (p1ccB p1ccQp1 (p1ccQm1 mI kI)) K1 K2 Dp Dm M Vw q V ∧
        P1mxNeckForm (p1ccB (p1ccQp2 mI kI) (p1ccQm2 kI)) L1 L2 Ep Em M' Vw'
          (fun s => p1ccSw (q s)) V ∧
        ∀ s ∈ V, l s ∈ Λ ∧
          sdnl_cZ (a s).1 =
            Complex.exp (2 * Real.pi * (Dm (q s) - Dp (q s))) * sdnl_cZ (q s).1 ∧
          sdnl_cZ (a s).2 = Complex.exp (2 * Real.pi *
            (Em (p1ccSw (q s)) - Ep (p1ccSw (q s)))) * sdnl_cZ (q s).2.1 ∧
          P1heCcRel β (GA (l s)) (GB (l s)) (GC (l s)) (p1Mob (p1ttCf K1 K2 Dp (q s)))
            (p1Mob (p1ttCg K1 K2 Dm (q s))) (p1Mob (p1ttCg L1 L2 Em (p1ccSw (q s))))
            (p1Mob (p1ttCf L1 L2 Ep (p1ccSw (q s)))) (a s) ((q s).1, (q s).2.1)
            (p1ccUx (x s)) (p1ccUx (X s)) := by
  obtain ⟨ρ₁, hρ₁, N₁, N₂, hN₁o, hN₂o, hN₁, hN₂, hadm⟩ := p1cc_exists_adm hσ hs1
  refine ⟨ρ₁, hρ₁, fun {g₁ g₂ GA GB GC Λ} HG {AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N} H {S} {U}
    hUo {a} has {x} hxs hxρ {q} hqs hqN hb₁ hb₂ hz₁ hz₂ {l} hls hpt0 hpt1 {s₀} hs₀ hq₀ hl₀ {x₀'}
    hx₀' hrelA hrelB hrelC => ?_⟩
  have hUd : IsScDomain S U := p1nsi_isScDomain hUo
  have hqc : ContinuousOn q U := hqs.isSc1.isSc0.continuousOn_base
  have hN₀ : q s₀ ∈ N := hqN s₀ hs₀
  have hq1 : (q s₀).1 = 0 := by rw [hq₀]
  have hq2 : (q s₀).2.1 = 0 := by rw [hq₀]
  have ha₀ : a s₀ = 0 := Prod.ext ((hz₁ s₀ hs₀).2 hq1) ((hz₂ s₀ hs₀).2 hq2)
  -- the points where the families are `g₁`, `g₂`
  obtain ⟨hg₁, hhg₁, hn₁⟩ := p1ng1_ht_nhds HG.near₁
  obtain ⟨hg₂, hhg₂, hn₂⟩ := p1ng1_ht_nhds HG.near₂
  obtain ⟨c₁, hc₁⟩ := p1ng1_exists_ht_gt hhg₁
  obtain ⟨c₂, hc₂⟩ := p1ng1_exists_ht_gt hhg₂
  have n₁2 := HG.near₁.self_of_nhds
  have n₂2 := HG.near₂.self_of_nhds
  obtain ⟨Xo, -, hXp⟩ := p1cc_exists_OA_open hσ hs1 isOpen_univ (x s₀) fun _ => mem_univ _
  have hX1s : IsScSmooth U fun s => Xo 0 (x s) :=
    IsScSmooth.comp hUd (isScDomain_univ _) (Xo.isScSmooth (isScDomain_univ _)) hxs
      (mapsTo_univ _ _)
  have hPBs : IsScSmooth U fun s => p1ccPB hs1 (x s) :=
    IsScSmooth.comp hUd (isScDomain_univ _) (p1ccPB_smooth hs1 (isScDomain_univ _)) hxs
      (mapsTo_univ _ _)
  have hA1 := p1csA1_isStdNeck C
  have hA2 := p1csA2_isStdNeck C
  have h1 := p1cc_s0A1 (C := C) hs1
  have h2 := p1cc_s0A2 (C := C) hs1
  obtain ⟨σ₁, hσ₁⟩ := p1ng1_exists_ht_gt (show (1599 / 1600 : ℝ) < 1 by norm_num)
  have hσmono : ∀ {σ : ℝ}, max 1 σ₁ ≤ σ → 1 ≤ σ ∧ 1599 / 1600 ≤ p1nsHt (p1ng1Pt σ 0) :=
    fun {σ} h => ⟨(le_max_left _ _).trans h, by
      rcases ((le_max_right _ _).trans h).eq_or_lt with e | e
      · rw [← e]; exact hσ₁.le
      · exact hσ₁.le.trans ((p1ng1_ht_pt_lt 0 0).2 e).le⟩
  -- the two neck steps
  obtain ⟨σ, hσ1, hneck1⟩ := p1he_neck hA1 (p1ccD1 C) h1 hA1 (p1ccD1 C) (p1csA1_glueCharts C)
    (p1n_sigDisc_of_one hA1 h1) h1 C.hδ0 C.hδ hW hβ HG.g₁_smooth
    (P1tc1Coef.of_mx H.co1) hUo
    (a := fun s => (a s).1) (p1cc_sm_comp contDiff_fst hUo has)
    (x := fun s => Xo 0 (x s)) hX1s (P := q) hqs hb₁ hz₁ hs₀ hq₀
    (fun s hs => (hadm (x s) (hxρ s hs)).2.2.2 _ (hXp (x s)).1
      ((hXp (x s)).2.1 _ (hadm (x s) (hxρ s hs)).2.2.1))
    hN₁o hN₁ (x₀' := p1ccOA hσ 0 x₀') (hadm x₀' hx₀').1
    (by
      rw [(hXp (x s₀)).2.2.2 _ (by rw [p1nsHt_pt2]; norm_num), ← (n₁2 _ hl₀ _).2, ← hrelB]
      exact p1ns_mem_source (p1cc_Ux_ne x₀' (by decide) _)) one_pos (max (max 1 σ₁) c₁)
  obtain ⟨σ', hσ1', hneck2⟩ := p1he_neck hA2 (p1ccD2 C) h2 hA2 (p1ccD2 C) (p1csA2_glueCharts C)
    (p1n_sigDisc_of_one hA2 h2) h2 C.hδ0 C.hδ hW hβ HG.g₂_smooth
    (P1tc1Coef.of_mx H.co2) hUo
    (a := fun s => (a s).2) (p1cc_sm_comp contDiff_snd hUo has)
    (x := fun s => p1ccPB hs1 (x s)) hPBs (P := fun s => p1ccSw (q s))
    (p1cc_sm_comp p1ccSw_contDiff hUo hqs) hb₂ hz₂ hs₀ (by rw [hq₀]; rfl)
    (fun s hs => hN₂ _ (hadm (x s) (hxρ s hs)).2.1)
    hN₂o (fun v hv => (hN₂ v hv).imp fun _ h => h.1) (x₀' := p1ccPB hs1 x₀')
    (hadm x₀' hx₀').2.1
    (by
      rw [p1ccUx_PB_inr, ← (n₂2 _ hl₀ _).2, ← hrelC]
      exact p1ns_mem_source (p1cc_Ux_ne x₀' (by decide) _)) one_pos (max (max 1 σ₁) c₂)
  -- the part away from the nodes
  obtain ⟨hs1a, hs1b⟩ := hσmono ((le_max_left _ _).trans hσ1)
  obtain ⟨hs2a, hs2b⟩ := hσmono ((le_max_left _ _).trans hσ1')
  have hN1 : ∀ κ ∈ Λ, ∀ s', σ < s' → ∀ t w, GA κ (p1ng1Pt s' t) w = g₁ w ∧
      GB κ (p1ng1Pt s' t) w = g₁ w := fun κ hκ s' hs' t w =>
    hn₁ _ (hc₁.trans ((p1ng1_ht_pt_lt _ _).2 (((le_max_right _ _).trans hσ1).trans_lt hs'))) κ hκ w
  have hN2 : ∀ κ ∈ Λ, ∀ s', σ' < s' → ∀ t w, GB κ (gwIso_R (p1ng1Pt s' t)) w = g₂ w ∧
      GC κ (p1ng1Pt s' t) w = g₂ w := fun κ hκ s' hs' t w =>
    hn₂ _ (hc₂.trans ((p1ng1_ht_pt_lt _ _).2 (((le_max_right _ _).trans hσ1').trans_lt hs'))) κ
      hκ w
  set τ : ℝ := max (p1nsHt (p1ng1Pt (σ + 1) 0)) (p1nsHt (p1ng1Pt (σ' + 1) 0)) with hτ
  have hτ1 : τ < 1 := max_lt (p1ng1_ht_pt_lt_one _) (p1ng1_ht_pt_lt_one _)
  have hτa : p1nsHt (p1ng1Pt (σ + 1) 0) ≤ τ := le_max_left _ _
  have hτb : p1nsHt (p1ng1Pt (σ' + 1) 0) ≤ τ := le_max_right _ _
  have hτ9 : 9 / 10 ≤ τ := by
    have := (p1ng1_ht_pt_lt 0 0).2 (by linarith : σ < σ + 1)
    linarith
  obtain ⟨b, hb⟩ := p1cc_exists_near H hτ1
  obtain ⟨V₂, hV₂o, hs₀V₂, hV₂V, T, hTs, hTf⟩ := p1he_ccfar hσ hs1 H HG hUo hxs hqs hqN hls hs₀
    hq₀ hl₀ (fun y => by
      rw [← hrelB]; exact p1ns_mem_source (p1cc_Ux_ne x₀' (by decide) _))
    (fun y => by rw [← hrelC]; exact p1ns_mem_source (p1cc_Ux_ne x₀' (by decide) _))
    (x₀' := x₀') hrelA hpt0 hpt1 hτ1
  -- the inverse neck maps
  obtain ⟨ε₁, hε₁, Hy₁⟩ := H.co1.hyp _ le_rfl
  obtain ⟨ε₂, hε₂, Hy₂⟩ := H.co2.hyp _ le_rfl
  -- the neighbourhood
  set r : ℝ := min (min (glSmall (2 * b + 2)) (glSmall (2 * σ + 4)))
    (min (glSmall (2 * σ' + 4)) (min (1 / 2) (min ε₁ ε₂))) with hr
  have hr0 : 0 < r := lt_min (lt_min (glSmall_pos _) (glSmall_pos _))
    (lt_min (glSmall_pos _) (lt_min (by norm_num) (lt_min hε₁ hε₂)))
  have hqA : ContinuousAt q s₀ := hqc.continuousAt (hUo.mem_nhds hs₀)
  have haA : ContinuousAt a s₀ :=
    (has.isSc1.isSc0.continuousOn_base : ContinuousOn a U).continuousAt (hUo.mem_nhds hs₀)
  have ev1 := hqA.eventually (hq₀ ▸ (p1cc_exists_ht H).and hb)
  have ev2 : ∀ᶠ s in 𝓝 s₀, ‖(q s).1‖ < r ∧ ‖(q s).2.1‖ < r :=
    (hqA.fst.norm.eventually (gt_mem_nhds (by
      change ‖(q s₀).1‖ < r; rw [hq1, norm_zero]; exact hr0))).and
      (hqA.snd.fst.norm.eventually (gt_mem_nhds (by
        change ‖(q s₀).2.1‖ < r; rw [hq2, norm_zero]; exact hr0)))
  have ev3 : ∀ᶠ s in 𝓝 s₀, ‖a s‖ < r := haA.norm.eventually (gt_mem_nhds (by
    change ‖a s₀‖ < r; rw [ha₀, norm_zero]; exact hr0))
  obtain ⟨V₃, hV₃, hV₃o, hs₀V₃⟩ := eventually_nhds_iff.1 (ev1.and (ev2.and ev3))
  set U₂ := V₂ ∩ V₃ with hU₂
  have hU₂o : IsOpen U₂ := hV₂o.inter hV₃o
  have hU₂d := p1nsi_isScDomain hU₂o
  have hs₀U₂ : s₀ ∈ U₂ := ⟨hs₀V₂, hs₀V₃⟩
  have hTs' : IsScSmooth U₂ T := hTs.of_subset hU₂d inter_subset_left
  -- the section at the centre
  have hB0 := H.base_B hN₀ hq1
  have hB0' := H.base_B' hN₀ hq1
  have hC0 := H.base_C hN₀ (by rw [hq1, sdnl_cZ_zero, zero_mul])
  have hF0 := (hTf s₀ hs₀V₂).2
  have tA : ∀ y, p1nsHt y ≤ τ → ntocEta C (T s₀) (NTSph.comp chain3.k 0 y) =
      ntocEta C x₀' (NTSph.comp chain3.k 0 y) := fun y hy =>
    p1cc_eta_of_Ux ((hF0.A y hy).trans (hrelA y).symm)
  have tB : ∀ y, p1nsHt y ≤ τ → -τ ≤ p1nsHt y → ntocEta C (T s₀) (NTSph.comp chain3.k 1 y) =
      ntocEta C x₀' (NTSph.comp chain3.k 1 y) := fun y hy hy' =>
    p1cc_eta_of_Ux ((hF0.B y hy hy').trans (by rw [hB0]; exact (hrelB y).symm))
  have tC : ∀ y, p1nsHt y ≤ τ → ntocEta C (T s₀) (NTSph.comp chain3.k 2 y) =
      ntocEta C x₀' (NTSph.comp chain3.k 2 y) := fun y hy =>
    p1cc_eta_of_Ux ((hF0.C y hy).trans (by rw [hC0]; exact (hrelC y).symm))
  -- the two steps
  obtain ⟨V₄, hV₄o, hs₀V₄, hV₄U, P₁, hP₁s, hP₁0, hnf₁, hP₁⟩ := hneck1 hU₂o hs₀U₂
    (T := fun s => p1ccOA hσ 0 (T s))
    (IsScSmooth.comp hU₂d (isScDomain_univ _) ((p1ccOA hσ).isScSmooth (isScDomain_univ _)) hTs'
      (mapsTo_univ _ _))
    (fun s hs => p1he_cc_band₁ hσ (hTf s hs.1).2 (hN1 _ (hTf s hs.1).1) (by linarith) hτa
      (hXp (x s)).2.2.1 (hXp (x s)).2.2.2 (hV₃ s hs.2).1.1.1)
    (p1cc_low₁ hσ hτa hτ9 tA tB)
    (fun s hs t => by
      have h3 := p1cc_ht_pt (by linarith : 0 ≤ s) t
      rw [← hq₀]
      refine ⟨?_, ?_⟩
      · rw [p1ccUx_OA_inl, (hXp (x s₀)).2.2.1, ← (hN1 _ hl₀ s hs t _).1]; exact hrelA _
      · rw [p1ccUx_OA_inr hσ _ (by linarith), hB0, (hXp (x s₀)).2.2.2 _ (by linarith),
          ← (hN1 _ hl₀ s hs t _).2]
        exact hrelB _)
  obtain ⟨V₅, hV₅o, hs₀V₅, hV₅U, P₂, hP₂s, hP₂0, hnf₂, hP₂⟩ := hneck2 hU₂o hs₀U₂
    (T := fun s => p1ccPB hs1 (T s))
    (IsScSmooth.comp hU₂d (isScDomain_univ _) (p1ccPB_smooth hs1 (isScDomain_univ _)) hTs'
      (mapsTo_univ _ _))
    (fun s hs => p1he_cc_band₂ hs1 (hTf s hs.1).2 (hN2 _ (hTf s hs.1).1) hs2b hτb
      (H.compat (hqN s (hV₂V hs.1))) (hV₃ s hs.2).1.1.2)
    (p1cc_low₂ hs1 hτb tB tC)
    (fun s hs t => by
      have h3 := p1cc_ht_pt (by linarith : 0 ≤ s) t
      have e0 : ((0 : ℂ), ((0 : ℂ), AB)) = p1ccSw (q s₀) := by rw [hq₀]; rfl
      rw [e0]
      refine ⟨?_, ?_⟩
      · rw [p1ccUx_PB_inl hs1 _ h3, hB0', p1ccUx_PB_inl hs1 _ h3,
          ← (hN2 _ hl₀ s hs t _).1]
        exact hrelB _
      · rw [p1ccUx_PB_inr, p1ccUx_PB_inr, hC0, ← (hN2 _ hl₀ s hs t _).2]
        exact hrelC _)
  set V := V₄ ∩ V₅ with hV
  have hVo : IsOpen V := hV₄o.inter hV₅o
  have hVd := p1nsi_isScDomain hVo
  have hVU₂ : V ⊆ U₂ := fun s hs => (hV₄U hs.1).2
  have hVV₁ : V ⊆ U := fun s hs => (hV₄U hs.1).1
  have hrelV : ∀ s ∈ V, P1heCcRel β (GA (l s)) (GB (l s)) (GC (l s))
      (p1Mob (p1ttCf K1 K2 Dp (q s))) (p1Mob (p1ttCg K1 K2 Dm (q s)))
      (p1Mob (p1ttCg L1 L2 Em (p1ccSw (q s))))
      (p1Mob (p1ttCf L1 L2 Ep (p1ccSw (q s)))) (a s) ((q s).1, (q s).2.1)
      (p1ccUx (x s)) (p1ccUx (p1ccIns hσ hs1 (T s) (P₁ s) (P₂ s))) := fun s hs => by
    obtain ⟨⟨⟨htB, htE⟩, hbs⟩, ⟨q1r, q2r⟩, har⟩ := hV₃ s (hVU₂ hs).2
    obtain ⟨-, -, -, cz1, low1, sd1, gl1⟩ := hP₁ s hs.1
    obtain ⟨-, -, -, cz2, low2, sd2, gl2⟩ := hP₂ s hs.2
    have hN' := hqN s (hVV₁ hs)
    have hlL := (hTf s (hVU₂ hs).1).1
    have z1 : (q s).1 = 0 ↔ (a s).1 = 0 := (hz₁ s (hVV₁ hs)).symm
    have z2 : (q s).2.1 = 0 ↔ (a s).2 = 0 := (hz₂ s (hVV₁ hs)).symm
    have hrr : ∀ c : ℂ, ‖c‖ < r → c ≠ 0 → 2 * b + 2 < glLength c ∧ 2 * σ + 4 < glLength c ∧
        2 * σ' + 4 < glLength c ∧ ‖c‖ < 1 / 2 := fun c hc h0 =>
      ⟨lt_glLength h0 (hc.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
        lt_glLength h0 (hc.trans_le ((min_le_left _ _).trans (min_le_right _ _))),
        lt_glLength h0 (hc.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
        hc.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
    have a1r : ‖(a s).1‖ < r := (norm_fst_le _).trans_lt har
    have a2r : ‖(a s).2‖ < r := (norm_snd_le _).trans_lt har
    refine P1heCcPre.rel (hσ := hσ) (hs1 := hs1) (σ := σ) (σ' := σ') (b := b) (τ := τ)
      (X₁ := Xo 0 (x s)) (g₁ := g₁) (g₂ := g₂) ?_ hβ
      (p1he_continuous_slice (HG.A_smooth _ hlL)) (p1he_continuous_slice (HG.C_smooth _ hlL))
      (p1mx_continuous_mob _) (p1mx_continuous_mob _)
    refine
      { near₁ := ⟨n₁2 _ hlL, hN1 _ hlL⟩
        near₂ := ⟨fun w => by rw [← gwIso_R_pt2]; exact n₂2 _ hlL w, hN2 _ hlL⟩
        far := (hTf s (hVU₂ hs).1).2
        sig₁ := ⟨hs1a, hs1b⟩
        sig₂ := ⟨hs2a, hs2b⟩
        tau₁ := hτa
        tau₂ := hτb
        compat := H.compat hN'
        low₁ := low1
        low₂ := low2
        srcA := (hXp (x s)).2.2.1
        srcB := (hXp (x s)).2.2.2
        side₁ := fun h => ⟨p1tt_cf_zero_at (z1.2 h), H.base_B hN' (z1.2 h) _, sd1 h⟩
        side₂ := fun h => ⟨?_, H.base_C hN' (by rw [z2.2 h, sdnl_cZ_zero, mul_zero]) _, sd2 h⟩
        glue₁ := fun h => gl1 h
        glue₂ := fun h => gl2 h
        htB := htB
        htE := htE
        bA := fun y hy => (hbs y (hy.le.trans hτa)).1
        bB := fun y hy => (hbs y (hy.le.trans hτa)).2.1
        bE := fun y hy => (hbs y (hy.le.trans hτb)).2.2.1
        bC := fun y hy => (hbs y (hy.le.trans hτb)).2.2.2
        len₁ := fun h => ?_
        len₂ := fun h => ?_
        conj₁ := fun h => p1tt_conj (H.la1 _ hN') (fun e => h (z1.1 e)) h cz1
        conj₂ := fun h => p1tt_conj (H.la2 _ hN') (fun e => h (z2.1 e)) h cz2 }
    · have e := H.compat hN' (-pt 2)
      rw [gwIso_R_neg_pt2, p1tt_cf_zero_at (show (p1ccSw (q s)).1 = 0 from z2.2 h)] at e
      rw [← gwIso_R_R (p1Mob (p1ttCg K1 K2 Dm (q s)) (-pt 2)), ← e, gwIso_R_pt2]
    · have h' : (q s).1 ≠ 0 := fun e => h (z1.1 e)
      obtain ⟨c1, -, -, c4⟩ := hrr _ a1r h
      obtain ⟨-, d2, -, d4⟩ := hrr _ q1r h'
      exact ⟨h', by linarith, by linarith, c4, d4⟩
    · have h' : (q s).2.1 ≠ 0 := fun e => h (z2.1 e)
      obtain ⟨c1, -, -, c4⟩ := hrr _ a2r h
      obtain ⟨-, -, d3, d4⟩ := hrr _ q2r h'
      exact ⟨h', by linarith, by linarith, c4, d4⟩
  have hs₀V : s₀ ∈ V := ⟨hs₀V₄, hs₀V₅⟩
  have hnear0 : ∀ s ∈ V, ‖(q s).1‖ < r ∧ ‖(q s).2.1‖ < r := fun s hs => (hV₃ s (hVU₂ hs).2).2.1
  have hre : r ≤ ε₁ ∧ r ≤ ε₂ := by
    have h : r ≤ min ε₁ ε₂ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩
  refine ⟨V, hVo, hs₀V, hVV₁, fun s => p1ccIns hσ hs1 (T s) (P₁ s) (P₂ s),
    p1ccIns_smooth hσ hs1 hVd (hTs'.of_subset hVd hVU₂) (hP₁s.of_subset hVd inter_subset_left)
      (hP₂s.of_subset hVd inter_subset_right), ?_, ?_, ?_, fun s hs =>
    ⟨(hTf s (hVU₂ hs).1).1, (hP₁ s hs.1).2.2.2.1, (hP₂ s hs.2).2.2.2.1, hrelV s hs⟩⟩
  · have hR := hrelV s₀ hs₀V
    have a1 : (a s₀).1 = 0 := by rw [ha₀]; rfl
    have a2 : (a s₀).2 = 0 := by rw [ha₀]; rfl
    refine p1cc_eq_of_Ux fun v y => ?_
    obtain ⟨v, hv3⟩ := v
    have hv3' : v < 3 := hv3
    interval_cases v
    · exact (hR.A a1 y).trans (hrelA y).symm
    · exact (hR.B a1 a2 y).trans (by rw [hB0]; exact (hrelB y).symm)
    · exact (hR.C a2 y).trans (by rw [hC0]; exact (hrelC y).symm)
  · obtain ⟨ε, h₁, hh, hP⟩ := hnf₁
    exact ⟨ε₁, _, Hy₁, fun s hs => ⟨(hnear0 s hs).1.trans_le hre.1, (hP s hs.1).2⟩⟩
  · obtain ⟨ε, h₁, hh, hP⟩ := hnf₂
    exact ⟨ε₂, _, Hy₂, fun s hs => ⟨(hnear0 s hs).2.trans_le hre.2, (hP s hs.2).2⟩⟩

end Core

end GWMemoir
