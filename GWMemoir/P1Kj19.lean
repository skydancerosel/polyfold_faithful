import GWMemoir.P1Kj18

/-!
# The memoir's chart with two nodes in the twisted chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, for the chain
`A – B – C`.

* **`p1kjc_two_amb`**, **`p1kjc_two_emb`**: the memoir's chart at a smooth centre `u` with two nodes
  is an open sc-embedding into the twisted chart, over the two gluing parameters, and the maps of
  the two charts agree.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

section Two

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (hs1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
  {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw)

local notation "ET" => parDom (ℂ × ℂ) (ntEuSc C)
local notation "𝐎" => p1hhO C isCutoff_stdCutoff

variable {L : LocalAddition E2 S2} {u : chain3.X.S → S2} {Θ : chain3.X.S → E2 →L[ℝ] E2}
  {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2}

omit hσ hs1 hL hW in
/-- The point `y₀` of the twisted chart is smooth. -/
lemma p1kjc_y0_cont (hC : P1kjCenC L u Θ ψ₁ ψ₂) (T : P1hdTw chain3.X) {y₀ : (ntEuSc C) 0}
    (hu : ∀ z, p1Mob (T.c z) (p1ccUx y₀ z) = u z) :
    Continuous fun y => incD (ntCentre3.fold y) (ntocEta C y₀ y) := by
  refine p1kjc_cont_sec fun i => ?_
  have e : p1cgCmp (p1ccUx y₀) i = fun y => p1Mob (p1hdInv (p1hhCmp T i y)) (p1cgCmp u i y) :=
    funext fun y => by
      have k : p1Mob (p1hhCmp T i y) (p1cgCmp (p1ccUx y₀) i y) = p1cgCmp u i y := hu _
      rw [← k, p1Mob_p1hdInv, p1MobInv_p1Mob]
  rw [e]
  intro z
  exact ContMDiffAt.comp (g := fun q : p1Conf3 × S2 => p1Mob q.1 q.2)
    (f := fun z => (p1hdInv (p1hhCmp T i z), p1cgCmp u i z)) z (contMDiff_p1Mob _)
    ((p1hdInv_smoothAt (p1hhCmp_smooth T i z)).prodMk (hC.smooth i z))

set_option maxHeartbeats 1600000 in
-- the families of the three components are combined with the two lifts
include hσ hs1 hL hW in
/-- **The coordinate change between the memoir's chart with two nodes and the twisted chart**, on
open sets of the sc-Banach space: sc-smooth maps `F`, `G` over the gluing parameters, inverse to
each other on the splicing cores, with `F(0, 0) = (0, y₀)`, such that the maps at `(a, η)` and
`F(a, η)` agree. -/
theorem p1kjc_two_amb : ∃ r₀ > 0, ∀ {L : LocalAddition E2 S2} {u : chain3.X.S → S2}
    {Θ : chain3.X.S → E2 →L[ℝ] E2} {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2},
    P1kjCenC L u Θ ψ₁ ψ₂ → ∀ {D : P1hhDat}, D.r ≤ r₀ → ∀ {y₀ : (ntEuSc C) 0}, ‖y₀‖ < D.r →
    (∀ z, p1Mob (D.A.c z) (p1ccUx y₀ z) = u z) →
    ∃ ε > 0, ∀ (r s : ℝ) (hr : 0 < r) (hs : 0 < s), r ≤ ε → s ≤ ε →
      ∃ (V V' : Set ((ET) 0)) (F G : (ET) 0 → (ET) 0), IsOpen V ∧ IsScSmooth V F ∧ IsOpen V' ∧
        IsScSmooth V' G ∧ 𝐎 (D.cut hr hs) ⊆ V ∧ (∀ x ∈ 𝐎 (D.cut hr hs), F x ∈ 𝐎 D ∧ F x ∈ V') ∧
        (∀ y ∈ V', y ∈ 𝐎 D → G y ∈ 𝐎 (D.cut hr hs)) ∧ (∀ x ∈ 𝐎 (D.cut hr hs), G (F x) = x) ∧
        (∀ y ∈ V', y ∈ 𝐎 D → F (G y) = y) ∧
        F ((0 : ℂ × ℂ), (0 : (ntEuSc C) 0)) = ((0 : ℂ × ℂ), y₀) ∧
        ∀ x ∈ 𝐎 (D.cut hr hs), (F x).1 = x.1 ∧
          P1kjcSameMap D.A L u Θ ψ₁ ψ₂ x.1 (ntocEta C x.2) (p1ccUx (F x).2) := by
  obtain ⟨r₀, hr₀, HL⟩ := p1kjc_two_lifts hσ hs1 hL hW isCutoff_stdCutoff
  refine ⟨r₀, hr₀, fun {L u Θ ψ₁ ψ₂} hC {D} hDr {y₀} hyr hu => ?_⟩
  have m1 := Finset.mem_singleton_self (pt 2 : S2)
  have m2 : (pt 2 : S2) ∈ ({pt 2, -pt 2} : Finset S2) := Finset.mem_insert_self _ _
  have m3 : (-pt 2 : S2) ∈ ({pt 2, -pt 2} : Finset S2) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hyc := p1kjc_y0_cont hC D.A hu
  obtain ⟨b, κ₁, κ₂, hb, hbr, hbc, cm⟩ := p1kjc_base C hC hr₀
  obtain ⟨t0, t1, t1', t2, te, te'⟩ := p1kjc_twist_near D.A
  obtain ⟨n₁, n₂⟩ := p1kjc_match C b
  obtain ⟨ε₁, hε₁, M₁⟩ := cm.A.maps (t := p1hhCmp D.A 0) (p1hhCmp_smooth D.A 0) fun p hp => by
    rw [Finset.mem_singleton.1 hp]; exact t0
  obtain ⟨ε₂, hε₂, M₂⟩ := cm.B.maps (t := p1hhCmp D.A 1) (p1hhCmp_smooth D.A 1) fun p hp => by
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact t1
    · rw [Finset.mem_singleton.1 hp]; exact t1'
  obtain ⟨ε₃, hε₃, M₃⟩ := cm.C.maps (t := p1hhCmp D.A 2) (p1hhCmp_smooth D.A 2) fun p hp => by
    rw [Finset.mem_singleton.1 hp]; exact t2
  have hε' : 0 < min ε₁ (min ε₂ ε₃) := by positivity
  obtain ⟨GA, HA, hGA, hHA, ⟨r₁, hr₁, a1, a2⟩, a3⟩ := M₁ _ hε' (min_le_left _ _)
  obtain ⟨GB, HB, hGB, hHB, ⟨r₂, hr₂, b1, b2⟩, b3⟩ := M₂ _ hε'
    ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨GC, HC, hGC, hHC, ⟨r₃, hr₃, c1, c2⟩, c3⟩ := M₃ _ hε'
    ((min_le_right _ _).trans (min_le_right _ _))
  have a3 := a3 _ m1
  have b3₁ := b3 _ m2
  have b3₂ := b3 _ m3
  have c3 := c3 _ m1
  have ec : ∀ i y, p1kjc (p1kjcBs i) (p1kjcE b i) y = p1cgCmp (p1ccUx b) i y := fun _ _ => rfl
  rw [p1kjcSel_pt2, p1kjcSel_pt2, ec, ← n₁, ← te, ← hC.node₁] at b3₁
  rw [p1kjcSel_neg, p1kjcSel_neg, ec, n₂, te', hC.node₂] at b3₂
  rw [ec] at a3 c3
  simp only [ec] at a1 b1 c1
  have rA : ∀ y, p1cgCmp (p1ccUx y₀) 0 y = GA y (p1cgCmp (p1ccUx b) 0 y) := fun y => by
    refine p1Mob_injective (p1hhCmp D.A 0 y) ?_
    have h := (a1 y _ (by rw [dist_self]; exact hr₁)).1
    exact (hu _).trans ((p1kjF_c y).symm.trans h.symm)
  have rB : ∀ y, p1cgCmp (p1ccUx y₀) 1 y = GB y (p1cgCmp (p1ccUx b) 1 y) := fun y => by
    refine p1Mob_injective (p1hhCmp D.A 1 y) ?_
    have h := (b1 y _ (by rw [dist_self]; exact hr₂)).1
    exact (hu _).trans ((p1kjF_c y).symm.trans h.symm)
  have rC : ∀ y, p1cgCmp (p1ccUx y₀) 2 y = GC y (p1cgCmp (p1ccUx b) 2 y) := fun y => by
    refine p1Mob_injective (p1hhCmp D.A 2 y) ?_
    have h := (c1 y _ (by rw [dist_self]; exact hr₃)).1
    exact (hu _).trans ((p1kjF_c y).symm.trans h.symm)
  have sb := p1kjc_Ux_pt hσ b
  have sy := p1kjc_Ux_pt hσ y₀
  have g0 : GA (pt 0) (pt 0) = pt 0 := by
    have h := rA (pt 0)
    change p1ccUx y₀ _ = GA (pt 0) (p1ccUx b _) at h
    rw [sb.1, sy.1] at h; exact h.symm
  have g1 : GA (pt 1) (pt 1) = pt 1 := by
    have h := rA (pt 1)
    change p1ccUx y₀ _ = GA (pt 1) (p1ccUx b _) at h
    rw [sb.2, sy.2] at h; exact h.symm
  have h0 : HA (pt 0) (pt 0) = pt 0 := by
    have h := (a1 (pt 0) (pt 0) (by
      change dist (pt 0) (p1ccUx b _) < r₁
      rw [sb.1, dist_self]; exact hr₁)).2
    rwa [g0] at h
  have h1 : HA (pt 1) (pt 1) = pt 1 := by
    have h := (a1 (pt 1) (pt 1) (by
      change dist (pt 1) (p1ccUx b _) < r₁
      rw [sb.2, dist_self]; exact hr₁)).2
    rwa [g1] at h
  have FG : P1kjcFam _ _ GA GB GC :=
    ⟨hGA, hGB, hGC, a3.mono fun y hy w => (hy w).1, b3₁.mono fun y hy w => (hy w).1,
      b3₂.mono fun y hy w => (hy w).1, c3.mono fun y hy w => (hy w).1, g0, g1⟩
  have FH : P1kjcFam _ _ HA HB HC :=
    ⟨hHA, hHB, hHC, a3.mono fun y hy w => (hy w).2, b3₁.mono fun y hy w => (hy w).2,
      b3₂.mono fun y hy w => (hy w).2, c3.mono fun y hy w => (hy w).2, h0, h1⟩
  -- uniform continuity of the twist
  have hr' : 0 < min r₁ (min r₂ r₃) := by positivity
  obtain ⟨ρ₀, hρ₀, hU₁⟩ := p1kjc_mod D.A hr'
  have hU : ∀ i y w, dist w (p1cgCmp (p1ccUx y₀) i y) < ρ₀ →
      dist (p1Mob (p1hhCmp D.A i y) w) (p1cgCmp u i y) < min r₁ (min r₂ r₃) := fun i y w hw => by
    have h := hU₁ i y w _ hw
    have e : p1Mob (p1hhCmp D.A i y) (p1cgCmp (p1ccUx y₀) i y) = p1cgCmp u i y := hu _
    rwa [e] at h
  have hρ : 0 < min ρ₀ (min r₁ (min r₂ r₃)) := by positivity
  have l1 : min r₁ (min r₂ r₃) ≤ r₁ := min_le_left _ _
  have l2 : min r₁ (min r₂ r₃) ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have l3 : min r₁ (min r₂ r₃) ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ε, hε, HF⟩ := HL FG FH hb hbc hyc hbr hDr hyr rA rB rC hρ
    (fun y z hz => (a1 y z (hz.trans_le ((min_le_right _ _).trans l1))).2)
    (fun y z hz => (b1 y z (hz.trans_le ((min_le_right _ _).trans l2))).2)
    (fun y z hz => (c1 y z (hz.trans_le ((min_le_right _ _).trans l3))).2)
    (fun y z hz => a2 y z ((hU 0 _ _ (hz.trans_le (min_le_left _ _))).trans_le l1))
    (fun y z hz => b2 y z ((hU 1 _ _ (hz.trans_le (min_le_left _ _))).trans_le l2))
    (fun y z hz => c2 y z ((hU 2 _ _ (hz.trans_le (min_le_left _ _))).trans_le l3))
  obtain ⟨ε', hε₀, HS⟩ := p1kjc_formula hL hbc cm D.A hr'
    (fun y z hz => (a1 y z (hz.trans_le l1)).1) (fun y z hz => (b1 y z (hz.trans_le l2)).1)
    (fun y z hz => (c1 y z (hz.trans_le l3)).1)
  refine ⟨min ε ε', lt_min hε hε₀, fun r s hr hs hre hse => ?_⟩
  obtain ⟨V, V', F, G, hV, hF, hV', hG', k1, k2, k3, k4, k5, k6, k7⟩ := HF r s hr hs
    (hre.trans (min_le_left _ _)) (hse.trans (min_le_left _ _))
  refine ⟨V, V', F, G, hV, hF, hV', hG', k1, k2, k3, k4, k5, k6, fun x hx => ?_⟩
  obtain ⟨-, -, n3, n4⟩ := (mem_p1kjcO isCutoff_stdCutoff).1 hx
  obtain ⟨l1, l2⟩ := k7 x hx
  exact ⟨l1, HS _ _ _ ((n4.trans_le (min_le_left _ _)).trans_le (hse.trans (min_le_right _ _)))
    (n3.trans_le (hre.trans (min_le_right _ _))) l2⟩

include hσ hs1 hL hW in
/-- **The memoir's chart with two nodes is an open sc-embedding into the twisted chart.**  Let `u`
be a smooth centre with frame `Θ`, and `y₀` a point of the twisted chart `D` with `A · ex(y₀) = u`.
For small radii there is an sc-diffeomorphism `τ` of the domain of the memoir's chart onto an open
subset of the domain of `D`, over the gluing parameters, with `τ(0, 0) = (0, y₀)`, such that the
maps at `(a, η)` and `τ(a, η)` agree. -/
theorem p1kjc_two_emb : ∃ r₀ > 0, ∀ {L : LocalAddition E2 S2} {u : chain3.X.S → S2}
    {Θ : chain3.X.S → E2 →L[ℝ] E2} {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2},
    P1kjCenC L u Θ ψ₁ ψ₂ → ∀ {D : P1hhDat}, D.r ≤ r₀ → ∀ {y₀ : (ntEuSc C) 0}, ‖y₀‖ < D.r →
    (∀ z, p1Mob (D.A.c z) (p1ccUx y₀ z) = u z) →
    ∃ ε > 0, ∀ (r s : ℝ) (hr : 0 < r) (hs : 0 < s), r ≤ ε → s ≤ ε →
      ∃ (τ : p1hhOU C isCutoff_stdCutoff (D.cut hr hs) → p1hhOU C isCutoff_stdCutoff D)
        (g : p1hhOU C isCutoff_stdCutoff D → p1hhOU C isCutoff_stdCutoff (D.cut hr hs)),
        (p1hhPoly C isCutoff_stdCutoff (D.cut hr hs)).IsScDiffeoOn
          (p1hhPoly C isCutoff_stdCutoff D) τ g univ (τ '' univ) ∧
        (∀ q, q.down.1 = ((0 : ℂ × ℂ), (0 : (ntEuSc C) 0)) →
          (τ q).down.1 = ((0 : ℂ × ℂ), y₀)) ∧
        ∀ q, (τ q).down.1.1 = q.down.1.1 ∧
          P1kjcSameMap D.A L u Θ ψ₁ ψ₂ q.down.1.1 (ntocEta C q.down.1.2)
            (p1ccUx (τ q).down.1.2) := by
  obtain ⟨r₀, hr₀, H⟩ := p1kjc_two_amb hσ hs1 hL hW
  refine ⟨r₀, hr₀, fun {L u Θ ψ₁ ψ₂} hC {D} hDr {y₀} hyr hu => ?_⟩
  obtain ⟨ε, hε, HL⟩ := H hC hDr hyr hu
  refine ⟨ε, hε, fun r s hr hs hre hse => ?_⟩
  obtain ⟨V, V', F, G, hV, hF, hV', hG', k1, k2, k3, k4, k5, k6, k7⟩ := HL r s hr hs hre hse
  obtain ⟨τ, g, hτ, hd⟩ := p1kj_emb
    (p1hh_isScRetract C isCutoff_stdCutoff (D.cut hr hs))
    (p1hhO0 C isCutoff_stdCutoff (D.cut hr hs))
    (p1hh_isScRetract C isCutoff_stdCutoff D) (p1hhO0 C isCutoff_stdCutoff D)
    univ_prod_univ univ_prod_univ hV hF hV' hG' k1 k2 k3 k4 k5
  refine ⟨τ, g, hd, fun q hq => by rw [hτ, hq]; exact k6, fun q => ?_⟩
  rw [hτ]
  exact k7 _ q.down.2

end Two

end GWMemoir
