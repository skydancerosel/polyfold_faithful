import GWMemoir.P1Hi16

/-!
# Charts of the common family with a constant twist

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 and Proposition
3.12.

For every `c` the twist with the constant value `c` satisfies the conditions of the charts of the
types `N`, `T`, `C`, so the family `P1hiIdx B Q` contains, for all further conditions `Q`, charts of
arbitrarily small radii with this twist: `p1kg_idx_N`, `p1kg_idx_T`, `p1kg_idx_C`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "S22" => S2 ⊕ S2
local notation "𝕊" => p1jcSph jStd

/-! ## 1. The centre of a constant twist -/

lemma p1kg_mob_area (c : p1Conf3) : (𝕊).area omS2 (p1Mob c) (pt 0) = p1soA :=
  (p1hd_area_centre c (pt 0)).1

/-- The constant twist has the areas `∫ ω` and `0`. -/
lemma p1kg_of_area (c : p1Conf3) :
    twoSpheres.area omS2 (p1hfV (P1hdTw.of twoSpheres c)) (Sum.inl (pt 0)) = p1soA ∧
      twoSpheres.area omS2 (p1hfV (P1hdTw.of twoSpheres c)) (Sum.inr (pt 0)) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [p1hf_area_main]
    exact p1kg_mob_area c
  · refine p1so_area_const (X := twoSpheres) _ fun y hy => ?_
    have h1 : y ∈ connectedComponent (Sum.inr (pt 0) : S22) := hy
    rw [connectedComponent_inr] at h1
    obtain ⟨z, rfl⟩ := h1
    rfl

lemma p1kg_of_cls (c : p1Conf3) : P1hhCls (P1hdTw.of chain3.X c) := by
  have hg : ∀ v : Fin (chain3.k + 1), v ≠ 0 →
      (𝕊).area omS2 (fun z => p1hhV (P1hdTw.of chain3.X c) (NTSph.comp chain3.k v z))
        (pt 0) = 0 := fun v hv => by
    refine p1so_area_const (X := 𝕊) _ fun y _ => ?_
    rw [p1hhV_ghost _ hv, p1hhV_ghost _ hv]; rfl
  refine ⟨?_, ?_, ?_⟩
  · have e : (fun z : S2 => p1hhV (P1hdTw.of chain3.X c) (NTSph.comp chain3.k 0 z)) = p1Mob c :=
      funext fun z => p1hhV_main _ z
    rw [← p1hh_area_Vv 0 (pt 0), e]
    exact p1kg_mob_area c
  · rw [← p1hh_area_Vv 1 (pt 0)]; exact hg 1 (by decide)
  · rw [← p1hh_area_Vv 2 (pt 0)]; exact hg 2 (by decide)

/-! ## 2. The charts -/

variable {B : P1hiBase} (Q : P1hiExt B) (c : p1Conf3) {b : ℝ} (hb : 0 < b)

include hb in
/-- **A chart of type `N` with the constant twist `c`.** -/
theorem p1kg_idx_N (s : Fin 3) : ∃ (D : P1hfDat) (_ : P1hiNok B D) (_ : P1hiNc B D.r) (_ : Q.QN D),
    D.A = P1hdTw.of twoSpheres c ∧ D.lab = s ∧ D.r ≤ b ∧ D.s ≤ b := by
  obtain ⟨a1, a2⟩ := p1kg_of_area c
  obtain ⟨s₁, r₀, hr₀, H⟩ := p1hf_ok_small (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono
    (p1nb_dense B.CN) (fun j => (B.N_h1 j).ge) B.CN.hδ0 (B.CN.hδ 0) (P1hdTw.of twoSpheres c) s a1 a2
    (p1hf_mob_dinj (p1MobAut c) (pt 1))
    (fun h => absurd (p1Mob_injective c h) (by exact fun e => absurd (pt_injective e) (by decide)))
    (fun h => absurd (p1Mob_injective c h) p1np_pt1_ne_pt2)
  obtain ⟨r₁, hr₁, hc⟩ := p1hi_exists_Nc B
  obtain ⟨r₂, hr₂, hq⟩ := Q.smN
  set r := min (min r₀ b) (min r₁ r₂) with hrd
  have hr : 0 < r := lt_min (lt_min hr₀ hb) (lt_min hr₁ hr₂)
  have k0 : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have kb : r ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have k1 : r ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have k2 : r ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s₀, hs₀, hq⟩ := hq _ (H r r hr hr k0 k0) k2
  have hs : 0 < min s₀ r := lt_min hs₀ hr
  exact ⟨_, H r (min s₀ r) hr hs k0 ((min_le_right _ _).trans k0), hc r k1,
    hq (min s₀ r) hs (min_le_left _ _) (min_le_right _ _), rfl, rfl, kb, (min_le_right _ _).trans kb⟩

include hb in
/-- **A chart of type `T` with the constant twist `c`** and the parameter `(l, κ)`. -/
theorem p1kg_idx_T {l κ : ℂ} (hl : P1TripLam l κ) : ∃ (D : P1hgDat) (_ : P1hiTok B D)
    (_ : P1hiTc B D.r D.t) (_ : Q.QT D),
    D.A = P1hdTw.of twoSpheres c ∧ D.l = l ∧ D.κ₀ = κ ∧ D.r ≤ b ∧ D.t ≤ b ∧ D.s ≤ b := by
  obtain ⟨a1, a2⟩ := p1kg_of_area c
  obtain ⟨t₀, ht₀, hd⟩ := p1hg_exists_disc hl
  obtain ⟨r₁, hr₁, hc⟩ := p1hi_exists_Tc B
  obtain ⟨r₂, hr₂, t₂, ht₂, hq⟩ := Q.smT
  set t := min (min t₀ b) (min 1 t₂) with htd
  have ht : 0 < t := lt_min (lt_min ht₀ hb) (lt_min one_pos ht₂)
  have m0 : t ≤ t₀ := (min_le_left _ _).trans (min_le_left _ _)
  have mb : t ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have m1 : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have m2 : t ≤ t₂ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s₁, r₀, hr₀, H⟩ := p1hg_ok_small (p1nb_isStdNeck B.CT) B.CT.δ B.CT.h0 B.CT.hmono
    (p1nb_dense B.CT) (fun j => (B.T_h1 j).ge) B.CT.hδ0 (B.CT.hδ 0) (P1hdTw.of twoSpheres c) ht
    (fun k hk => hd k (closedBall_subset_closedBall m0 hk)) a1 a2
    (fun q _ => p1hf_mob_dinj (p1MobAut c) q)
  set r := min (min r₀ b) (min r₁ r₂) with hrd
  have hr : 0 < r := lt_min (lt_min hr₀ hb) (lt_min hr₁ hr₂)
  have k0 : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have kb : r ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have k1 : r ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have k2 : r ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s₀, hs₀, hq⟩ := hq _ (H r r hr hr k0 k0) k2 m2
  have hs : 0 < min s₀ r := lt_min hs₀ hr
  exact ⟨_, H r (min s₀ r) hr hs k0 ((min_le_right _ _).trans k0), hc r k1 t m1,
    hq (min s₀ r) hs (min_le_left _ _) (min_le_right _ _), rfl, rfl, rfl, kb, mb,
    (min_le_right _ _).trans kb⟩

include hb in
/-- **A chart of type `C` with the constant twist `c`.** -/
theorem p1kg_idx_C (m : Fin 3) : ∃ (D : P1hhDat) (_ : P1hhOK B.CC D) (_ : P1hiCc B D.r)
    (_ : Q.QC D), D.A = P1hdTw.of chain3.X c ∧ D.lab = p1cdTau m ∧ D.r ≤ b ∧ D.s ≤ b := by
  have hst : P1csgStab B.CC := by obtain ⟨e, hσ⟩ := B.C_hσ; exact p1corner_stab e hσ
  have e0 : (fun z : S2 => p1hhV (P1hdTw.of chain3.X c) (NTSph.comp chain3.k 0 z)) = p1Mob c :=
    funext fun z => p1hhV_main _ z
  obtain ⟨s₁, r₀, hr₀, H⟩ := p1hh_ok_small B.C_hL hst (P1hdTw.of chain3.X c) (p1cdTau m)
    (p1kg_of_cls c) (fun i _ => by rw [e0]; exact p1hf_mob_dinj (p1MobAut c) (pt i))
    (fun i j h => by
      have h' : p1Mob c (pt i) = p1Mob c (pt j) :=
        (p1hhV_main (P1hdTw.of chain3.X c) (pt i)).symm.trans
          (h.trans (p1hhV_main (P1hdTw.of chain3.X c) (pt j)))
      exact pt_injective (p1Mob_injective c h'))
  obtain ⟨r₁, hr₁, hc⟩ := p1hi_exists_Cc B
  obtain ⟨r₂, hr₂, hq⟩ := Q.smC
  set r := min (min r₀ b) (min r₁ r₂) with hrd
  have hr : 0 < r := lt_min (lt_min hr₀ hb) (lt_min hr₁ hr₂)
  have k0 : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have kb : r ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have k1 : r ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have k2 : r ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s₀, hs₀, hq⟩ := hq _ (H r r hr hr k0 k0) k2
  have hs : 0 < min s₀ r := lt_min hs₀ hr
  exact ⟨_, H r (min s₀ r) hr hs k0 ((min_le_right _ _).trans k0), hc r k1,
    hq (min s₀ r) hs (min_le_left _ _) (min_le_right _ _), rfl, rfl, kb, (min_le_right _ _).trans kb⟩

end GWMemoir
