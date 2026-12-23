import GWMemoir.P1Kj17

/-!
# The coordinate change of the memoir's chart with two nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, for the chain
`A – B – C`.

* **`p1kjc_formula`**: over the relation of the coordinate change the maps of the twisted chart are
  the memoir's glued maps `⊕_a exp_u(Θη)`;
* **`p1kjc_base`**: a small smooth base point `b` with constant differences at the two nodes;
* `p1kjc_twist_near`, `p1kjc_mod`: the twist near the nodes and its uniform continuity.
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

/-! ## 1. The formula -/

section Formula

variable {C : NTChart chain3 ntCentre3} (hL : C.L = p1NLoc) {L : LocalAddition E2 S2}
  {u : chain3.X.S → S2} {Θ : chain3.X.S → E2 →L[ℝ] E2}
  {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2} {b : (ntEuSc C) 0} {κ₁ κ₂ : E2}

set_option maxHeartbeats 1000000 in
-- the four types of the gluing parameters are compared on all parts
include hL in
/-- **The formula.** -/
theorem p1kjc_formula (hbc : Continuous fun y => incD (ntCentre3.fold y) (ntocEta C b y))
    (h : P1kjcCmp L u Θ ψ₁ ψ₂ b κ₁ κ₂) (T : P1hdTw chain3.X) {GA GB GC : S2 → S2 → S2} {ρ : ℝ}
    (hρ : 0 < ρ)
    (gA : ∀ y z, dist z (p1cgCmp (p1ccUx b) 0 y) < ρ →
      p1Mob (p1hhCmp T 0 y) (GA y z) = p1kjcF L u Θ b 0 y z)
    (gB : ∀ y z, dist z (p1cgCmp (p1ccUx b) 1 y) < ρ →
      p1Mob (p1hhCmp T 1 y) (GB y z) = p1kjcF L u Θ b 1 y z)
    (gC : ∀ y z, dist z (p1cgCmp (p1ccUx b) 2 y) < ρ →
      p1Mob (p1hhCmp T 2 y) (GC y z) = p1kjcF L u Θ b 2 y z) :
    ∃ ε > 0, ∀ (a : ℂ × ℂ) (x : (ntEuSc C) 0) (U' : chain3.X.S → S2), ‖a‖ < ε → ‖x‖ < ε →
      P1kjcRel stdCutoff a GA GB GC (p1ccUx (x + b)) U' →
        P1kjcSameMap T L u Θ ψ₁ ψ₂ a (ntocEta C x) U' := by
  obtain ⟨e₁, he₁, s₁, hs₁, K₁⟩ := p1kjc_gl_nodes h
  obtain ⟨e₂, he₂, s₂, hs₂, K₂⟩ := p1kjc_close C isCutoff_stdCutoff b hρ
  obtain ⟨s₃, hs₃, K₃⟩ := p1kjc_twist isCutoff_stdCutoff T
  obtain ⟨r, hr, N⟩ := p1kjc_near C hL hbc (lt_min he₁ he₂)
  refine ⟨min (min s₁ s₂) (min (min s₃ r) (1 / 2)), by positivity, fun a x U' ha hx hR => ?_⟩
  have a1 := ha.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have a2 := ha.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have a3 := ha.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have a4 := ha.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have n := N x (hx.trans_le
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  obtain ⟨q₁, q₂⟩ := K₁ x fun z => (n z).trans_le (min_le_left _ _)
  obtain ⟨cA, cM⟩ := K₂ a a2 (x + b) fun z => (n z).trans_le (min_le_right _ _)
  obtain ⟨t₁, t₂, t₃⟩ := K₃ a.1 a.2 ((norm_fst_le a).trans_lt a3) ((norm_snd_le a).trans_lt a3)
  obtain ⟨rA, rM⟩ := hR
  have b1 := (norm_fst_le a).trans_lt a1
  have b2 := (norm_snd_le a).trans_lt a1
  have hM := p1kjc_M_eq L u Θ b x
  -- the parts of the domains
  have pA : a.1 = 0 → ∀ y, p1Mob (p1hhCmp T 0 y) (p1cgCmp U' 0 y) =
      p1cgCmp (p1kjMC L u Θ (ntocEta C x)) 0 y := fun h₁ y => by
    rw [rA h₁, gA _ _ (cA h₁ y), hM]
  have pC : a.2 = 0 → ∀ y, p1Mob (p1hhCmp T 2 y) (p1cgCmp U' 2 y) =
      p1cgCmp (p1kjMC L u Θ (ntocEta C x)) 2 y := fun h₂ y => by
    have k := (rM.1 h₂ y).2
    have c := cM.1 h₂ (Sum.inr y)
    have e : ∀ U : chain3.X.S → S2, p1kjcMid stdCutoff U a.1 (Sum.inr y) = p1cgCmp U 2 y :=
      fun U => by
        by_cases h₁ : a.1 = 0
        · rw [p1kjcMid_zero h₁]; rfl
        · rw [p1kjcMid_ne h₁]; rfl
    rw [e, e] at k
    rw [e] at c
    rw [k, gC _ _ c, hM]
  refine ⟨fun h₁ h₂ => funext fun z => ?_, fun h₁ h₂ => funext fun z => ?_,
    fun h₁ h₂ => funext fun z => ?_, fun h₁ h₂ => funext fun y => ?_⟩
  · obtain ⟨i, y, rfl⟩ := NTSph.exists_comp z
    have key : ∀ (i : Fin (chain3.k + 1)) (y : S2), p1Mob (p1hhCmp T i y) (p1cgCmp U' i y) =
        p1cgCmp (p1kjMC L u Θ (ntocEta C x)) i y := by
      intro i y
      fin_cases i
      · exact pA h₁ y
      · have k := (rM.1 h₂ (rotS ntFlip y)).1
        have c := cM.1 h₂ (Sum.inl (rotS ntFlip y))
        have e : ∀ U : chain3.X.S → S2,
            p1kjcMid stdCutoff U a.1 (Sum.inl (rotS ntFlip y)) = p1cgCmp U 1 y := fun U => by
          rw [p1kjcMid_zero h₁]
          change p1cgCmp U 1 (rotS ntFlip (rotS ntFlip y)) = _
          rw [p1cg_flip_flip]
        have e2 : ∀ {X : Type} (GA GB : S2 → X),
            p1kjcGm stdCutoff a.1 GA GB (rotS ntFlip y) = GB y := fun GA GB => by
          rw [p1kjcGm, if_pos h₁, p1cg_R_eq_flip, p1cg_flip_flip]
        rw [e, e, e2] at k
        rw [Sum.elim_inl, e, e2] at c
        change p1Mob (p1hhCmp T 1 y) (p1cgCmp U' 1 y) = p1cgCmp _ 1 y
        rw [k, gB _ _ c, hM]
      · exact pC h₂ y
    exact key i y
  · rcases z with y | y
    · have k := (rM.1 h₂ y).1
      have c := cM.1 h₂ (Sum.inl y)
      rw [p1kjcMid_ne h₁, p1kjcMid_ne h₁] at k
      rw [Sum.elim_inl, p1kjcMid_ne h₁] at c
      change p1Mob (p1hhC10 T a.1 (Sum.inl y)) (p1cgGl10 U' stdCutoff a.1 (Sum.inl y)) = _
      rw [k, t₁ h₁, p1kjc_Gm_mob gA gB _ _ c, q₁ a.1 h₁ b1]
    · exact pC h₂ y
  · rcases z with y | y
    · exact pA h₁ y
    · obtain ⟨k1, k2⟩ := rM.2 h₂ (gwIso_R y)
      obtain ⟨c1, c2⟩ := cM.2 h₂ (gwIso_R y)
      obtain ⟨s1, s2⟩ := t₂ h₂ (gwIso_R y)
      obtain ⟨m1, m2⟩ := q₂ a.2 h₂ b2 (gwIso_R y)
      rw [p1kjcMid_zero h₁, p1kjcMid_zero h₁] at k1 k2
      rw [p1kjcMid_zero h₁] at c1 c2
      change p1Mob (p1hfC (p1hhT2 T) a.2 (gwIso_R y))
        (p1NGl stdCutoff a.2 (p1cgW2 U') (gwIso_R y)) =
          p1kjGl ψ₂ stdCutoff a.2 (p1cgW2 (p1kjMC L u Θ (ntocEta C x))) (gwIso_R y)
      by_cases hs : p1heSide stdCutoff a.2 (gwIso_R y)
      · have k1 := k1 hs
        have c1 := c1 hs
        rw [p1kjcGm, if_pos h₁] at k1
        rw [Sum.elim_inl, p1kjcGm, if_pos h₁] at c1
        rw [k1, s1 hs, gB _ _ c1, m1 hs]
      · rw [k2 hs, s2 hs, gC _ _ (c2 hs), m2 hs]
  · obtain ⟨k1, k2⟩ := rM.2 h₂ y
    obtain ⟨c1, c2⟩ := cM.2 h₂ y
    obtain ⟨s1, s2⟩ := t₃ h₁ h₂ y
    rw [p1kjcMid_ne h₁, p1kjcMid_ne h₁] at k1 k2
    rw [p1kjcMid_ne h₁] at c1 c2
    change p1Mob (p1hhC11 T a.1 a.2 y) (p1NGl stdCutoff a.2 (p1cgGl10 U' stdCutoff a.1) y) = _
    by_cases hs : p1heSide stdCutoff a.2 y
    · rw [k1 hs, s1 hs, p1kjc_Gm_mob gA gB _ _ (c1 hs), p1kj_gl_side hs, ← q₁ a.1 h₁ b1]
      exact (if_pos hs).symm
    · have l1 := (norm_fst_le a).trans_lt a4
      have l2 := (norm_snd_le a).trans_lt a4
      have e : p1NGl stdCutoff a.2 (p1cgGl10 (p1ccUx (x + b)) stdCutoff a.1) y =
          p1NGl stdCutoff a.2 (p1cgW2 (p1ccUx (x + b))) y :=
        p1kjc_gl_not (u := p1ccUx (x + b)) isCutoff_stdCutoff h₁ l1 h₂ l2
          (fun y => p1cc_Ux_ne _ (by decide) y) hs
      have c2 := c2 hs
      rw [e] at c2
      rw [k2 hs, s2 hs, e, gC _ _ c2, p1kjc_kj_not h₁ l1 h₂ l2 hs, (q₂ a.2 h₂ b2 y).2 hs]

end Formula

/-! ## 2. The base point -/

section Base

variable (C : NTChart chain3 ntCentre3)

lemma p1kjcBs_zero (y : S2) : p1kjcBs 0 y = y := p1c7_fold_main y

lemma p1kjcBs_ghost {i : Fin (chain3.k + 1)} (hi : i ≠ 0) (y : S2) : p1kjcBs i y = pt 2 :=
  p1ci_fold_ghost hi y

lemma p1kjcBs_smooth (i : Fin (chain3.k + 1)) : ContMDiff 𝐈 𝐈 ∞ (p1kjcBs i) :=
  ntCentre3.contMDiff_fold.comp (NTSph.contMDiff_comp chain3.k i)

lemma p1kjcBs_node {i : Fin (chain3.k + 1)} : p1kjcBs i (pt 2) = pt 2 := by
  by_cases h : i = 0
  · rw [h, p1kjcBs_zero]
  · exact p1kjcBs_ghost h _

variable {C} in
/-- A point of `E_c` represented on every level is a smooth point. -/
lemma p1kjc_mem_smooth {x : (ntEuSc C) 0}
    (h : ∀ n, ∃ w : (blocks C.ntAtlas C.δ C.h0 C.hmono) n,
      (blocks C.ntAtlas C.δ C.h0 C.hmono).toBase n w = x.1) : x ∈ (ntEuSc C).smooth := by
  refine (ntEuSc C).mem_smooth_iff.2 fun n => ?_
  obtain ⟨w, hw⟩ := h n
  have hm : (blocks C.ntAtlas C.δ C.h0 C.hmono).toBase n w ∈ ntEu C := by rw [hw]; exact x.2
  exact ⟨⟨w, hm⟩, Subtype.ext ((ScBanach.ofSubspace_toBase_coe _ n _).trans hw)⟩

variable {C} in
/-- **The map of a smooth map `U_x` is a smooth section.** -/
theorem p1kjc_cont_sec {x : (ntEuSc C) 0} (hx : ∀ i, ContMDiff 𝐈 𝐈 ∞ (p1cgCmp (p1ccUx x) i)) :
    Continuous fun y => incD (ntCentre3.fold y) (ntocEta C x y) := by
  have hx' : ContMDiff 𝐈 𝐈 ∞ (p1ccUx x) := fun z => by
    obtain ⟨i, y, rfl⟩ := NTSph.exists_comp z
    exact (NTSph.contMDiffAt_comp_iff chain3.k i _ y).2 (hx i y)
  have hs : P1kjSm ntCentre3.fold (p1hiSec ntCentre3.fold (p1ccUx x)) :=
    p1kj_sec_smooth ntCentre3.contMDiff_fold hx' fun y => p1NLocEx_mem_img _ _
  have he : p1hiSec ntCentre3.fold (p1ccUx x) = ntocEta C x := funext fun y => p1NLocInv_ex _ _
  rw [he] at hs
  exact (contMDiff_p1l_incD.comp hs).continuous

variable {L : LocalAddition E2 S2} {u : chain3.X.S → S2} {Θ : chain3.X.S → E2 →L[ℝ] E2}
  {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2}

set_option maxHeartbeats 1000000 in
-- the three components are treated one after the other
/-- **The base point**: `b ∈ E_c` smooth and small, such that the three components satisfy the
relations of `P1kjCmp`, with one constant at each node. -/
theorem p1kjc_base (hC : P1kjCenC L u Θ ψ₁ ψ₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ (b : (ntEuSc C) 0) (κ₁ κ₂ : E2), b ∈ (ntEuSc C).smooth ∧ ‖b‖ < ε ∧
      (Continuous fun y => incD (ntCentre3.fold y) (ntocEta C b y)) ∧
      P1kjcCmp L u Θ ψ₁ ψ₂ b κ₁ κ₂ := by
  have m1 := Finset.mem_singleton_self (pt 2 : S2)
  have m2 : (pt 2 : S2) ∈ ({pt 2, -pt 2} : Finset S2) := Finset.mem_insert_self _ _
  have m3 : (-pt 2 : S2) ∈ ({pt 2, -pt 2} : Finset S2) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hB : ∀ p ∈ ({pt 2, -pt 2} : Finset S2), p1cgCmp u 1 p ∈ (p1kjcSel ψ₁ ψ₂ p).source ∧
      p1kjcSel ψ₁ ψ₂ p (p1cgCmp u 1 p) = 0 := fun p hp => by
    rcases Finset.mem_insert.1 hp with rfl | hp
    · rw [p1kjcSel_pt2, ← hC.node₁]; exact hC.chart₁
    · rw [Finset.mem_singleton.1 hp, p1kjcSel_neg, hC.node₂]; exact hC.chart₂
  obtain ⟨w₀, hw₀, hi₀, hn₀⟩ := p1kj_basemap (p1kjcBs_smooth 0) (hC.smooth 0) (P := {pt 2})
    (fun p hp => by rw [Finset.mem_singleton.1 hp]; exact p1kjcBs_node) (ψ := fun _ => ψ₁)
    (fun _ _ => hC.atlas₁) (fun p hp => by rw [Finset.mem_singleton.1 hp]; exact hC.chart₁)
  obtain ⟨w₁, hw₁, hi₁, hn₁⟩ := p1kj_basemap (p1kjcBs_smooth 1) (hC.smooth 1)
    (P := {pt 2, -pt 2}) (fun p hp => p1kjcBs_ghost (by decide) p) (ψ := p1kjcSel ψ₁ ψ₂)
    (fun p hp => by
      rcases Finset.mem_insert.1 hp with rfl | hp
      · rw [p1kjcSel_pt2]; exact hC.atlas₁
      · rw [Finset.mem_singleton.1 hp, p1kjcSel_neg]; exact hC.atlas₂) hB
  obtain ⟨w₂, hw₂, hi₂, hn₂⟩ := p1kj_basemap (p1kjcBs_smooth 2) (hC.smooth 2) (P := {pt 2})
    (fun p hp => p1kjcBs_ghost (by decide) p) (ψ := fun _ => ψ₂)
    (fun _ _ => hC.atlas₂) (fun p hp => by rw [Finset.mem_singleton.1 hp]; exact hC.chart₂)
  obtain ⟨hm₀, hn₀⟩ := hn₀ _ m1
  obtain ⟨hm₁, hn₁₁⟩ := hn₁ _ m2
  obtain ⟨hm₁', hn₁₂⟩ := hn₁ _ m3
  obtain ⟨hm₂, hn₂⟩ := hn₂ _ m1
  rw [p1kjcSel_pt2] at hn₁₁
  rw [p1kjcSel_neg] at hn₁₂
  -- the map on the chain
  set w : chain3.X.S → S2 := fun z => (![w₀, w₁, w₂] : Fin 3 → S2 → S2)
    (NTSph.proj chain3.k z).1 (NTSph.proj chain3.k z).2 with hw
  have hwc : ∀ (i : Fin (chain3.k + 1)) (y : S2), w (NTSph.comp chain3.k i y) =
      (![w₀, w₁, w₂] : Fin 3 → S2 → S2) i y := fun i y => by
    rw [hw]; simp only [NTSph.proj_comp]
  have hws : ContMDiff 𝐈 𝐈 ∞ w := fun z => by
    obtain ⟨i, y, rfl⟩ := NTSph.exists_comp z
    refine (NTSph.contMDiffAt_comp_iff chain3.k i _ y).2 ?_
    have e : w ∘ NTSph.comp chain3.k i = (![w₀, w₁, w₂] : Fin 3 → S2 → S2) i :=
      funext (hwc i)
    rw [e]
    have key : ∀ i : Fin 3, ContMDiff 𝐈 𝐈 ∞ ((![w₀, w₁, w₂] : Fin 3 → S2 → S2) i) := by
      intro i; fin_cases i
      exacts [hw₀, hw₁, hw₂]
    exact key i y
  have hwi : ∀ z, w z ∈ p1NLocImg (ntCentre3.fold z) := fun z => by
    obtain ⟨i, y, rfl⟩ := NTSph.exists_comp z
    rw [hwc]
    have key : ∀ i : Fin 3, ∀ y, (![w₀, w₁, w₂] : Fin 3 → S2 → S2) i y ∈
        p1NLocImg (p1kjcBs i y) := by
      intro i; fin_cases i
      exacts [hi₀, hi₁, hi₂]
    exact key i y
  have hwm : ∀ x y, s(x, y) ∈ chain3.X.nodes → w x = w y := by
    intro x y hxy
    have h0 : w (NTSph.comp 2 0 (pt 2)) = pt 2 := (hwc 0 _).trans hm₀
    have h1 : w (NTSph.comp 2 1 (pt 2)) = pt 2 := (hwc 1 _).trans hm₁
    have h1' : w (NTSph.comp 2 1 (-pt 2)) = pt 2 := (hwc 1 _).trans hm₁'
    have h2 : w (NTSph.comp 2 2 (pt 2)) = pt 2 := (hwc 2 _).trans hm₂
    rw [chain3_nodes] at hxy
    rcases hxy with hxy | hxy
    · rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h0.trans h1.symm
      · exact h1.trans h0.symm
    · rcases Sym2.eq_iff.1 (mem_singleton_iff.1 hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1'.trans h2.symm
      · exact h2.trans h1'.symm
  have hKn : ∀ j, C.ntAtlas.node j ∉ range C.σ := fun j => by
    rintro ⟨l, hl⟩
    obtain ⟨i, hi⟩ := C.hσdisc l
    exact p1hi_disc_node C.hG hi j hl.symm
  obtain ⟨e, v, he, hem, hev, hl, hvε, he0, hκ⟩ := p1kj_base (p1hi_at_tree C) (p1hi_cap_tree C)
    ntCentre3.contMDiff_fold C.h0 C.hmono C.hδ
    (fun p hp z hz => ntCentre3.fold_nodal ⟨p, hp, hz⟩) hws hwi hwm
    (finite_range C.σ).isCompact hKn hε
  have hec : IsContSection ntCentre3.fold e := p1kj_sm_cont he
  set b : (ntEuSc C) 0 := ⟨v, (mem_ntEu_iff C).2 ⟨e, hec, hem, hev, fun l => he0 _ ⟨l, rfl⟩⟩⟩
    with hb
  have hηb : ntocEta C b = e := p1n_rep_unique C.δ C.h0 C.hmono
    ntCentre3.contMDiff_fold.continuous C.ntAtlas (ntocEta_spec C b).1 (ntocEta_spec C b).2.2.1
    hec hev
  have hsE : ContMDiff 𝐈 𝓘(ℝ, E3) ∞ fun y => incD (ntCentre3.fold y) (e y) :=
    contMDiff_p1l_incD.comp he
  have hsEi : ∀ i, ContMDiff 𝐈 𝓘(ℝ, E3) ∞ fun y => incD (p1kjcBs i y) (p1kjcE b i y) := fun i => by
    unfold p1kjcE
    rw [hηb]; exact hsE.comp (NTSph.contMDiff_comp chain3.k i)
  obtain ⟨κ₁, hκ₁⟩ := hκ _ p1cd00_node0
  obtain ⟨κ₂, hκ₂⟩ := hκ _ p1cd00_node1
  have pull : ∀ (i : Fin (chain3.k + 1)) (p : S2) (κ : E2),
      (∀ᶠ y in 𝓝 (NTSph.comp chain3.k i p),
        φ₂ (p1NLoc.ex ⟨ntCentre3.fold y, e y⟩) = φ₂ (w y) - κ) →
      ∀ᶠ y in 𝓝 p, φ₂ (p1NLoc.ex ⟨p1kjcBs i y, p1kjcE b i y⟩) =
        φ₂ ((![w₀, w₁, w₂] : Fin 3 → S2 → S2) i y) - κ := fun i p κ h => by
    have k := (NTSph.continuous_comp chain3.k i).continuousAt.eventually h
    filter_upwards [k] with y hy
    unfold p1kjcE
    rw [hηb, ← hwc]; exact hy
  have k0 := pull 0 _ _ (hκ₁ _ (Sym2.mem_mk_left _ _))
  have k1 := pull 1 _ _ (hκ₁ _ (Sym2.mem_mk_right _ _))
  have k1' := pull 1 _ _ (hκ₂ _ (Sym2.mem_mk_left _ _))
  have k2 := pull 2 _ _ (hκ₂ _ (Sym2.mem_mk_right _ _))
  have eB : ∀ i : Fin (chain3.k + 1), i ≠ 0 → p1kjcBs i = fun _ => pt 2 := fun i hi =>
    funext fun y => p1kjcBs_ghost hi y
  have eA : p1kjcBs 0 = fun y => y := funext p1kjcBs_zero
  refine ⟨b, κ₁, κ₂, p1kjc_mem_smooth hl, hvε, by rw [hηb]; exact hsE.continuous, ?_, ?_, ?_⟩
  · exact
      { b_smooth := p1kjcBs_smooth 0
        u_smooth := hC.smooth 0
        frame_smooth := by rw [eA]; exact hC.frame_main
        frame_inj := fun y => hC.frame_inj _
        sec_smooth := hsEi 0
        node := fun p hp => by rw [Finset.mem_singleton.1 hp]; exact p1kjcBs_node
        chart := fun p hp => by rw [Finset.mem_singleton.1 hp]; exact hC.chart₁
        affine := fun _ _ => hC.affine₁
        near := fun p hp => by
          rw [Finset.mem_singleton.1 hp]
          filter_upwards [hC.near_main, hn₀, k0] with y a1 a2 a3
          exact ⟨by rw [p1kjcBs_zero]; exact a1, by rw [← a2]; exact a3⟩ }
  · exact
      { b_smooth := p1kjcBs_smooth 1
        u_smooth := hC.smooth 1
        frame_smooth := by rw [eB 1 (by decide)]; exact hC.frame_ghost 1 (by decide)
        frame_inj := fun y => hC.frame_inj _
        sec_smooth := hsEi 1
        node := fun p hp => p1kjcBs_ghost (by decide) p
        chart := hB
        affine := fun p hp => by
          rcases Finset.mem_insert.1 hp with rfl | hp
          · rw [p1kjcSel_pt2]; exact hC.affine₁
          · rw [Finset.mem_singleton.1 hp, p1kjcSel_neg]; exact hC.affine₂
        near := fun p hp => by
          rcases Finset.mem_insert.1 hp with rfl | hp
          · rw [p1kjcSel_pt2, p1kjcSel_pt2]
            filter_upwards [hC.near_mid₁, hn₁₁, k1] with y a1 a2 a3
            exact ⟨by rw [p1kjcBs_ghost (by decide)]; exact a1, by rw [← a2]; exact a3⟩
          · rw [Finset.mem_singleton.1 hp, p1kjcSel_neg, p1kjcSel_neg]
            filter_upwards [hC.near_mid₂, hn₁₂, k1'] with y a1 a2 a3
            exact ⟨by rw [p1kjcBs_ghost (by decide)]; exact a1, by rw [← a2]; exact a3⟩ }
  · exact
      { b_smooth := p1kjcBs_smooth 2
        u_smooth := hC.smooth 2
        frame_smooth := by rw [eB 2 (by decide)]; exact hC.frame_ghost 2 (by decide)
        frame_inj := fun y => hC.frame_inj _
        sec_smooth := hsEi 2
        node := fun p hp => p1kjcBs_ghost (by decide) p
        chart := fun p hp => by rw [Finset.mem_singleton.1 hp]; exact hC.chart₂
        affine := fun _ _ => hC.affine₂
        near := fun p hp => by
          rw [Finset.mem_singleton.1 hp]
          filter_upwards [hC.near_end, hn₂, k2] with y a1 a2 a3
          exact ⟨by rw [p1kjcBs_ghost (by decide)]; exact a1, by rw [← a2]; exact a3⟩ }

end Base

/-! ## 3. The coordinate change -/

section Two

/-- The twist is constant near the two nodes. -/
lemma p1kjc_twist_near (T : P1hdTw chain3.X) :
    (∀ᶠ y in 𝓝 (pt 2 : S2), p1hhCmp T 0 y = p1hhCmp T 0 (pt 2)) ∧
    (∀ᶠ y in 𝓝 (pt 2 : S2), p1hhCmp T 1 y = p1hhCmp T 1 (pt 2)) ∧
    (∀ᶠ y in 𝓝 (-pt 2 : S2), p1hhCmp T 1 y = p1hhCmp T 1 (-pt 2)) ∧
    (∀ᶠ y in 𝓝 (pt 2 : S2), p1hhCmp T 2 y = p1hhCmp T 2 (pt 2)) ∧
    p1hhCmp T 0 (pt 2) = p1hhCmp T 1 (pt 2) ∧ p1hhCmp T 1 (-pt 2) = p1hhCmp T 2 (pt 2) := by
  have hc := fun i => NTSph.continuous_comp chain3.k i
  obtain ⟨c₁, h₁⟩ := T.const _ p1cd00_node0
  obtain ⟨c₂, h₂⟩ := T.const _ p1cd00_node1
  have a1 := (hc 0).continuousAt.eventually (h₁ _ (Sym2.mem_mk_left _ _))
  have a2 := (hc 1).continuousAt.eventually (h₁ _ (Sym2.mem_mk_right _ _))
  have a3 := (hc 1).continuousAt.eventually (h₂ _ (Sym2.mem_mk_left _ _))
  have a4 := (hc 2).continuousAt.eventually (h₂ _ (Sym2.mem_mk_right _ _))
  have b1 : p1hhCmp T 0 (pt 2) = c₁ := a1.self_of_nhds
  have b2 : p1hhCmp T 1 (pt 2) = c₁ := a2.self_of_nhds
  have b3 : p1hhCmp T 1 (-pt 2) = c₂ := a3.self_of_nhds
  have b4 : p1hhCmp T 2 (pt 2) = c₂ := a4.self_of_nhds
  exact ⟨a1.mono fun y hy => hy.trans b1.symm, a2.mono fun y hy => hy.trans b2.symm,
    a3.mono fun y hy => hy.trans b3.symm, a4.mono fun y hy => hy.trans b4.symm,
    b1.trans b2.symm, b3.trans b4.symm⟩

/-- Uniform continuity of a smooth family of automorphisms. -/
lemma p1kjc_mod (T : P1hdTw chain3.X) {κ : ℝ} (hκ : 0 < κ) : ∃ e > 0,
    ∀ (i : Fin (chain3.k + 1)) (y w w' : S2), dist w w' < e →
      dist (p1Mob (p1hhCmp T i y) w) (p1Mob (p1hhCmp T i y) w') < κ := by
  have key : ∀ c : S2 → p1Conf3, Continuous c → ∃ e > 0, ∀ y w w' : S2, dist w w' < e →
      dist (p1Mob (c y) w) (p1Mob (c y) w') < κ := fun c hc => by
    have h1 : Continuous ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
        fun q : S2 × S2 => ((c q.1, q.2) : p1Conf3 × S2)) :=
      contMDiff_p1Mob.continuous.comp ((hc.comp continuous_fst).prodMk continuous_snd)
    obtain ⟨e, he, h⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous h1) κ hκ
    refine ⟨e, he, fun y w w' hw => h (a := (y, w)) (b := (y, w')) ?_⟩
    rw [Prod.dist_eq, dist_self]
    exact max_lt he hw
  have hc := fun i => key (p1hhCmp T i) (p1hhCmp_smooth T i).continuous
  obtain ⟨e₀, he₀, h₀⟩ := hc 0
  obtain ⟨e₁, he₁, h₁⟩ := hc 1
  obtain ⟨e₂, he₂, h₂⟩ := hc 2
  refine ⟨min e₀ (min e₁ e₂), by positivity, fun i y w w' hw => ?_⟩
  have key2 : ∀ i : Fin 3, dist (p1Mob (p1hhCmp T i y) w) (p1Mob (p1hhCmp T i y) w') < κ := by
    intro i; fin_cases i
    exacts [h₀ y w w' (hw.trans_le (min_le_left _ _)),
      h₁ y w w' (hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
      h₂ y w w' (hw.trans_le ((min_le_right _ _).trans (min_le_right _ _)))]
  exact key2 i

end Two

end GWMemoir
