import GWMemoir.P1Kv3
import GWMemoir.P1Kv8
import GWMemoir.P1Kj10

/-!
# The memoir's chart at a smooth centre near a given map, one node

Let `D` be a twisted chart for the maps on two spheres and `y₀` a point of it over `a = 0`.  There
are a local addition `L` and radii `e`, `r > 0`, such that for every point `y` with
`‖y - y₀‖ < e` whose map is `C^∞` on both spheres, the chart of Definition 3.9 at the centre
`u = A · ex(η_y)` with the radius `r` is defined, is an open sc-embedding into `D`, and contains the
map of `y₀`.  The radius does not depend on `y`.

* **`p1kvN_amb`**: this statement, in the ambient spaces;
* `p1kv_glue`: the glueing in the chart `φ ∘ A⁻¹ - b` of the twisted map is the twist of the glued
  map;
* `p1kv_same_of`: maps related by a bijection which is the identity near the nodal points have the
  same glued maps at the same time.
-/

set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Glueing -/

/-- The inverse of the chart `φ ∘ M_c - b`. -/
lemma p1kvPsi_symm (c : p1Conf3) (b v : E2) :
    (p1kvPsi c b).symm v = p1MobInv c ((φ₂).symm (v + b)) := by
  set w := p1MobInv c ((φ₂).symm (v + b)) with hw
  have h1 : p1Mob c w = (φ₂).symm (v + b) := p1Mob_p1MobInv c _
  have h2 : w ∈ (p1kvPsi c b).source := (p1kvPsi_mem c b).2 (by
    rw [h1]
    exact (φ₂).map_target (by rw [S2_target]; exact mem_univ _))
  have h3 : p1kvPsi c b w = v := by
    rw [p1kvPsi_apply, h1, p1ng_phi_symm, add_sub_cancel_right]
  rw [← h3]
  exact (p1kvPsi c b).left_inv h2

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ in
/-- **The glueing in the chart `φ ∘ A⁻¹ - b` of the twisted map is the twist of the glued map.** -/
theorem p1kv_glue (T : P1hdTw twoSpheres) {c₀ : p1Conf3}
    (hm : ∀ᶠ y in 𝓝 (pt 2 : S2), T.c (Sum.inl y) = c₀)
    (hg : ∀ᶠ y in 𝓝 (pt 2 : S2), T.c (Sum.inr y) = c₀) :
    ∃ s > 0, ∀ a : ℂ, a ≠ 0 → ‖a‖ < s → ∀ (b : E2) (W : twoSpheres.S → S2),
      (∀ y, W (Sum.inr y) ∈ (φ₂).source) → ∀ y,
        p1kjGl (p1kvPsi (p1hdInv c₀) b) β a (fun z => p1Mob (T.c z) (W z)) y =
          p1hfGl T β a W y := by
  obtain ⟨ρ, hρ, h4⟩ := p1hf_exists_disc (hm.and hg)
  obtain ⟨s, hs, h5⟩ := p1he_exists_thin hρ
  obtain ⟨s', hs', h6⟩ := p1kj_twist hβ T
  refine ⟨min s s', lt_min hs hs', fun a ha0 ha b W hWs y => ?_⟩
  have k5 := h5 a ha0 (ha.trans_le (min_le_left _ _))
  obtain ⟨t1, t2⟩ := h6 a ha0 (ha.trans_le (min_le_right _ _)) y
  by_cases hy : p1heSide β a y
  · rw [p1hfGl, p1kj_gl_side hy, p1kjGl, if_pos hy, t1 hy]
  · obtain ⟨y1, y2⟩ := p1he_not_side_disc hβ le_rfl hy
    rw [p1hfGl, p1kj_gl_not hy, p1kjGl, if_neg hy, t2 hy]
    by_cases hb : p1kjB β a y = 0
    · rw [if_pos hb, hb, zero_smul, zero_add, sub_zero, one_smul, (φ₂).left_inv (hWs _)]
    · obtain ⟨z1, z2⟩ := p1kj_partner_disc hβ hy hb
      have b1 := (h4 y y1 (y2.trans k5)).1
      have b2 := (h4 _ z1 (z2.trans k5)).2
      have e : ∀ w : S2, p1kvPsi (p1hdInv c₀) b (p1Mob c₀ w) = φ₂ w - b := fun w => by
        rw [p1kvPsi_apply, p1Mob_p1hdInv, p1MobInv_p1Mob]
      rw [if_neg hb, b1, b2, e, e, p1kvPsi_symm]
      have e2 : ∀ w : S2, p1MobInv (p1hdInv c₀) w = p1Mob c₀ w := fun w => by
        refine p1Mob_injective (p1hdInv c₀) ?_
        rw [p1Mob_p1MobInv, p1Mob_p1hdInv, p1MobInv_p1Mob]
      rw [e2]
      congr 2
      module

include hβ in
/-- **Maps related by a bijection which is the identity near the nodal points** have the same glued
maps at the same time. -/
theorem p1kv_same_of {U : Set S2} (hU : U ∈ 𝓝 (pt 2 : S2)) : ∃ s > 0, ∀ a : ℂ, ‖a‖ < s →
    ∀ W W' V V' : twoSpheres.S → S2, (∀ y, W (Sum.inr y) ∈ (φ₂).source) →
      (∀ y, W' (Sum.inr y) ∈ (φ₂).source) → (∀ y, V (Sum.inr y) ∈ (φ₂).source) →
      (∀ y, V' (Sum.inr y) ∈ (φ₂).source) → (∀ z, W' z = V' z → W z = V z) →
      (∀ y ∈ U, W' (Sum.inl y) = W (Sum.inl y) ∧ W' (Sum.inr y) = W (Sum.inr y) ∧
        V' (Sum.inl y) = V (Sum.inl y) ∧ V' (Sum.inr y) = V (Sum.inr y)) →
      P1kjSame β a W' V' → P1kjSame β a W V := by
  obtain ⟨ρ, hρ, h4⟩ := p1hf_exists_disc hU
  obtain ⟨s, hs, h5⟩ := p1he_exists_thin hρ
  refine ⟨s, hs, fun a ha W W' V V' s1 s2 s3 s4 h1 h2 h => ⟨fun e => ?_,
    fun e => funext fun y => ?_⟩⟩
  · exact funext fun z => h1 z (congrFun (h.1 e) z)
  · have k := congrFun (h.2 e) y
    by_cases hy : p1heSide β a y
    · rw [p1kj_gl_side hy, p1kj_gl_side hy] at k ⊢
      exact h1 _ k
    · obtain ⟨y1, y2⟩ := p1he_not_side_disc hβ le_rfl hy
      by_cases hb : p1kjB β a y = 0
      · have hv : ∀ W : twoSpheres.S → S2, (∀ y, W (Sum.inr y) ∈ (φ₂).source) →
            p1NGl β a W y = W (Sum.inr (p1ng1Inv (nodeSa_c a) y)) := fun W hW => by
          rw [p1kj_gl_not hy, hb, zero_smul, zero_add, sub_zero, one_smul, (φ₂).left_inv (hW _)]
        rw [hv _ s2, hv _ s4] at k
        rw [hv _ s1, hv _ s3]
        exact h1 _ k
      · obtain ⟨z1, z2⟩ := p1kj_partner_disc hβ hy hb
        have k5 := h5 a e ha
        obtain ⟨b1, -, b3, -⟩ := h2 y (h4 y y1 (y2.trans k5))
        obtain ⟨-, b2, -, b4⟩ := h2 _ (h4 _ z1 (z2.trans k5))
        rw [p1kj_gl_not hy, p1kj_gl_not hy, b1, b2, b3, b4] at k
        rw [p1kj_gl_not hy, p1kj_gl_not hy]
        exact k

/-- A property which holds near `e₂` holds above some height. -/
lemma p1kv_height {p : S2 → Prop} (h : ∀ᶠ y in 𝓝 (pt 2 : S2), p y) :
    ∃ H < (1 : ℝ), ∀ y, H < p1nsHt y → p y := by
  obtain ⟨U, hU, hUo, hU2⟩ := _root_.mem_nhds_iff.1 h
  have hc : Continuous p1nsHt := continuous_subtype_val.inner continuous_const
  have hK : IsCompact (Uᶜ : Set S2) := hUo.isClosed_compl.isCompact
  rcases (Uᶜ : Set S2).eq_empty_or_nonempty with he | hne
  · exact ⟨0, one_pos, fun y _ => hU (by
      by_contra hy
      exact (he ▸ (show y ∈ (Uᶜ : Set S2) from hy) : y ∈ (∅ : Set S2)))⟩
  · obtain ⟨y₁, h1, h2⟩ := hK.exists_isMaxOn hne hc.continuousOn
    refine ⟨p1nsHt y₁, ?_, fun y hy => hU ?_⟩
    · have hne' : y₁ ≠ pt 2 := fun e => h1 (e ▸ hU2)
      refine lt_of_le_of_ne ?_ fun e => hne' (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one
        (𝕜 := ℝ) (norm_eq_of_mem_sphere y₁) (norm_eq_of_mem_sphere (pt 2))).1 e))
      have := real_inner_le_norm (y₁ : E3) ((pt 2 : S2) : E3)
      rwa [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul] at this
    · by_contra hy'
      exact absurd (h2 hy') (not_le.2 hy)

/-! ## 2. The operators on two spheres -/

section Two

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (h1 : ∀ j, A.s0 j = 1)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "𝐖" => p1kjW hA δ h0 hmono hD
local notation "π𝐬" => p1NProj hA δ h0 hmono hD hG hσ hβ

/-- The two nodal points. -/
def p1kvF2 : Finset twoSpheres.S :=
  open Classical in ({Sum.inl (pt 2), Sum.inr (pt 2)} : Finset (S2 ⊕ S2))

lemma mem_p1kvF2 {z : twoSpheres.S} : z ∈ p1kvF2 ↔ z = Sum.inl (pt 2) ∨ z = Sum.inr (pt 2) := by
  classical
  have h : ∀ z : S2 ⊕ S2, z ∈ ({Sum.inl (pt 2), Sum.inr (pt 2)} : Finset (S2 ⊕ S2)) ↔
      z = Sum.inl (pt 2) ∨ z = Sum.inr (pt 2) := fun z => by
    rw [Finset.mem_insert, Finset.mem_singleton]
  exact h z

include hG h1 in
/-- The space `E_{u₀}` has superposition operators with two arguments. -/
theorem p1kv_sup_N : P1kvSup p1NFold p1kvF2 ηA := fun n hn hnz hn0 => by
  obtain ⟨As⟩ := ncM_sectionAtlas
  have e1 : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ w, n (Sum.inl y, w) = 0 :=
    (continuous_inl (X := S2) (Y := S2)).continuousAt.eventually
      (hnz (Sum.inl (pt 2)) (mem_p1kvF2.2 (Or.inl rfl)))
  have e2 : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ w, n (Sum.inr y, w) = 0 :=
    (continuous_inr (X := S2) (Y := S2)).continuousAt.eventually
      (hnz (Sum.inr (pt 2)) (mem_p1kvF2.2 (Or.inr rfl)))
  obtain ⟨H, hH, k⟩ := p1kv_height (e1.and e2)
  obtain ⟨N, hN, h⟩ := p1kv_sup_two hA δ h0 hmono hG h1 As hD hn hH (fun b y hy => by
    cases b
    · exact (k y hy).2
    · exact (k y hy).1) (hn0 _)
  exact ⟨N, hN, h⟩

lemma p1kv_sec_N (x : EU 0) : Continuous fun z => incD (p1NFold z) (ηA x z) :=
  p1kvH_cont hA δ h0 hmono hD x

/-- Sections of small norm are small. -/
lemma p1kv_small_N {ε : ℝ} (hε : 0 < ε) : ∃ r > 0, ∀ x : EU 0, ‖x‖ < r →
    ∀ z, ‖incD (p1NFold z) (ηA x z)‖ < ε := by
  obtain ⟨e, he, h⟩ := p1kv_small hε
  obtain ⟨r, hr, H⟩ := p1c7_eta_close hA δ h0 hmono hD p1NLoc he
  exact ⟨r, hr, fun x hx z => h _ _ (H x hx z)⟩

variable (T : P1hdTw twoSpheres)

/-- The centre `A · ex(η_y)`. -/
abbrev p1kvU (y : (p1NEuSc hA δ h0 hmono hD) 0) (z : twoSpheres.S) : S2 :=
  p1Mob (T.c z) (p1kjW hA δ h0 hmono hD y z)

/-- The frame at the centre. -/
abbrev p1kvTf (y : (p1NEuSc hA δ h0 hmono hD) 0) (z : twoSpheres.S) : E2 →L[ℝ] E2 :=
  p1kvTh p1NFold T.c z (p1NEta hA δ h0 hmono hD y z)

/-- The chart at the nodal value of the centre. -/
abbrev p1kvPs (c₀ : p1Conf3) (y : (p1NEuSc hA δ h0 hmono hD) 0) : OpenPartialHomeomorph S2 E2 :=
  p1kvPsi (p1hdInv c₀) (φ₂ (p1Mob (p1hdInv c₀) (p1kvU hA δ h0 hmono hD T y (Sum.inl (pt 2)))))

/-- The data of the centre in the form of `P1Kj7`. -/
theorem p1kv_cen_N {L : LocalAddition E2 S2} {c₀ : p1Conf3}
    (hc : ∀ z ∈ p1kvF2, ∀ᶠ y in 𝓝 z, T.c y = c₀) {y : EU 0} (hy : P1kjSm p1NFold (ηA y))
    (ha : P1kjAff L (p1kvPs hA δ h0 hmono hD T c₀ y)) :
    P1kjCen L (p1kvU hA δ h0 hmono hD T y) (p1kvTf hA δ h0 hmono hD T y)
      (p1kvPs hA δ h0 hmono hD T c₀ y) := by
  have hf := contMDiff_p1NFold
  have hs : ContMDiff 𝐈 𝓘(ℝ, E3) ∞ fun z => incD (p1NFold z) (ηA y z) := contMDiff_p1l_incD.comp hy
  have hW : ContMDiff 𝐈 𝐈 ∞ (𝐖 y) := contMDiff_p1NLocEx.comp hy
  have hB : ∀ z, p1kvB p1NFold T.c z (incD (p1NFold z) (ηA y z)) = p1kvU hA δ h0 hmono hD T y z :=
    fun z => p1kvB_incD z _
  have hu : ContMDiff 𝐈 𝐈 ∞ (p1kvU hA δ h0 hmono hD T y) := fun z =>
    ContMDiffAt.comp (g := fun q : p1Conf3 × S2 => p1Mob q.1 q.2)
      (f := fun z => (T.c z, 𝐖 y z)) z (contMDiff_p1Mob _) ((T.smooth z).prodMk (hW z))
  have hn : p1kvU hA δ h0 hmono hD T y (Sum.inl (pt 2)) =
      p1kvU hA δ h0 hmono hD T y (Sum.inr (pt 2)) := by
    change p1Mob _ _ = p1Mob _ _
    rw [(hc _ (mem_p1kvF2.2 (Or.inl rfl))).self_of_nhds,
      (hc _ (mem_p1kvF2.2 (Or.inr rfl))).self_of_nhds, p1kjW_node]
  have hfr := p1kvTh_hat hf T.smooth hs
  simp only [hB] at hfr
  have near : ∀ z ∈ p1kvF2, (∀ᶠ y' in 𝓝 z, ∀ v : E2,
      (mfderiv 𝐈 𝐈 (p1kvPs hA δ h0 hmono hD T c₀ y) (p1kvU hA δ h0 hmono hD T y y')
        (p1kvTf hA δ h0 hmono hD T y y' v) : E2) =
          tangentCoordChange 𝐈 (p1NFold y') (pt 2 : S2) (p1NFold y') v) ∧
      p1kvU hA δ h0 hmono hD T y z ∈ (p1kvPs hA δ h0 hmono hD T c₀ y).source := fun z hz => by
    have e : p1kvU hA δ h0 hmono hD T y z = p1kvU hA δ h0 hmono hD T y (Sum.inl (pt 2)) := by
      rcases mem_p1kvF2.1 hz with rfl | rfl
      · rfl
      · exact hn.symm
    obtain ⟨k1, k2, -⟩ := p1kv_near_node (L := L) (P₀ := incD (p1NFold z) (ηA y z))
      ⟨hf, T.smooth⟩ (z₀ := z) (c₀ := c₀) (by
        rcases mem_p1kvF2.1 hz with rfl | rfl <;> rfl) (hc z hz)
      ((congrArg (fun q => P1kjAff L (p1kvPsi (p1hdInv c₀) (φ₂ (p1Mob (p1hdInv c₀) q))))
        ((hB z).trans e)).mpr ha)
    refine ⟨k1.mono fun y' h v => ?_, ?_⟩
    · have := h (φ₂ (p1Mob (p1hdInv c₀) (p1kvU hA δ h0 hmono hD T y (Sum.inl (pt 2)))))
        (ηA y y') v
      rw [hB] at this
      exact this
    · have := k2.self_of_nhds (φ₂ (p1Mob (p1hdInv c₀)
        (p1kvU hA δ h0 hmono hD T y (Sum.inl (pt 2))))) (incD (p1NFold z) (ηA y z))
      exact (congrArg (fun q => q ∈ (p1kvPs hA δ h0 hmono hD T c₀ y).source) (hB z)).mp this
  exact
    { u_main := hu.comp ContMDiff.inl
      u_ghost := hu.comp ContMDiff.inr
      node := hn
      frame_main := hfr.comp ContMDiff.inl
      frame_ghost := hfr.comp ContMDiff.inr
      frame_inj := fun z => p1kvTh_inj hf T.smooth z _
      atlas := p1kvPsi_atlas _ _
      chart := ⟨(near _ (mem_p1kvF2.2 (Or.inl rfl))).2, by rw [p1kvPsi_apply, sub_self]⟩
      affine := ha
      near_main := (continuous_inl (X := S2) (Y := S2)).continuousAt.eventually
        (near _ (mem_p1kvF2.2 (Or.inl rfl))).1
      near_ghost := (continuous_inr (X := S2) (Y := S2)).continuousAt.eventually
        (near _ (mem_p1kvF2.2 (Or.inr rfl))).1 }

end Two

end GWMemoir
