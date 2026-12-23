import GWMemoir.P1Kv14

/-!
# The memoir's chart at a smooth centre near a given map, two nodes: glueing and centre

* `p1kvc_same_of`: maps on the chain related by a bijection which is the identity near the nodal
  points have the same glued maps at the same time;
* `p1kvc_glue`: the glueing in the charts `φ ∘ A⁻¹ - b` of the twisted map is the twist of the glued
  map, for the four types;
* **`p1kvc_sameMap`**: the maps of the twisted chart over a map `exp_u(Θη) = A · U`;
* **`p1kv_cen_C`**: the centre `A · ex(η_y)` and its frame satisfy `P1kjCenC`.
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

/-! ## 1. The same glued maps -/

section Same

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ in
/-- `p1kv_same_of` at one point of the glued sphere. -/
theorem p1kv_same_pt {U : Set S2} (hU : U ∈ 𝓝 (pt 2 : S2)) : ∃ s > 0, ∀ a : ℂ, a ≠ 0 → ‖a‖ < s →
    ∀ W W' V V' : twoSpheres.S → S2, (∀ y, W (Sum.inr y) ∈ (φ₂).source) →
      (∀ y, W' (Sum.inr y) ∈ (φ₂).source) → (∀ y, V (Sum.inr y) ∈ (φ₂).source) →
      (∀ y, V' (Sum.inr y) ∈ (φ₂).source) → (∀ z, W' z = V' z → W z = V z) →
      (∀ y ∈ U, W' (Sum.inl y) = W (Sum.inl y) ∧ W' (Sum.inr y) = W (Sum.inr y) ∧
        V' (Sum.inl y) = V (Sum.inl y) ∧ V' (Sum.inr y) = V (Sum.inr y)) →
      ∀ y, p1NGl β a W' y = p1NGl β a V' y → p1NGl β a W y = p1NGl β a V y := by
  obtain ⟨ρ, hρ, h4⟩ := p1hf_exists_disc hU
  obtain ⟨s, hs, h5⟩ := p1he_exists_thin hρ
  refine ⟨s, hs, fun a e ha W W' V V' s1 s2 s3 s4 h1 h2 y k => ?_⟩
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

/-- `W'` and `W` agree near the four nodal points. -/
def P1kvEqN (U : Set S2) (W' W : chain3.X.S → S2) : Prop := ∀ y ∈ U,
  p1cgCmp W' 0 y = p1cgCmp W 0 y ∧ p1cgCmp W' 1 y = p1cgCmp W 1 y ∧
    p1cgCmp W' 1 (rotS ntFlip y) = p1cgCmp W 1 (rotS ntFlip y) ∧ p1cgCmp W' 2 y = p1cgCmp W 2 y

/-- The values on `B` and `C` are not `-e₂`. -/
def P1kvSrc (W : chain3.X.S → S2) : Prop := ∀ y, p1cgCmp W 1 y ≠ -pt 2 ∧ p1cgCmp W 2 y ≠ -pt 2

lemma P1kvSrc.w1 {W : chain3.X.S → S2} (h : P1kvSrc W) (y : S2) :
    p1cgW1 W (Sum.inr y) ∈ (φ₂).source := p1ns_mem_source (h y).1

lemma P1kvSrc.w2 {W : chain3.X.S → S2} (h : P1kvSrc W) (y : S2) :
    p1cgW2 W (Sum.inr y) ∈ (φ₂).source := p1ns_mem_source (h y).2

include hβ in
/-- **Maps on the chain related by a bijection which is the identity near the nodal points** have
the same glued maps at the same time. -/
theorem p1kvc_same_of {U : Set S2} (hU : U ∈ 𝓝 (pt 2 : S2)) : ∃ s > 0, ∀ a : ℂ × ℂ, ‖a‖ < s →
    ∀ W W' V V' : chain3.X.S → S2, P1kvSrc W → P1kvSrc W' → P1kvSrc V → P1kvSrc V' →
      (∀ z, W' z = V' z → W z = V z) → P1kvEqN U W' W → P1kvEqN U V' V →
      P1kjcSame β a W' V' → P1kjcSame β a W V := by
  obtain ⟨s, hs, H⟩ := p1kv_same_pt hβ hU
  refine ⟨min s (1 / 2), by positivity, fun a ha W W' V V' s1 s2 s3 s4 h1 h2 h3 h => ?_⟩
  have a1 := ((norm_fst_le a).trans_lt ha).trans_le (min_le_left _ _)
  have a2 := ((norm_snd_le a).trans_lt ha).trans_le (min_le_left _ _)
  have b1 := ((norm_fst_le a).trans_lt ha).trans_le (min_le_right _ _)
  have b2 := ((norm_snd_le a).trans_lt ha).trans_le (min_le_right _ _)
  have G1 : a.1 ≠ 0 → ∀ y, p1NGl β a.1 (p1cgW1 W') y = p1NGl β a.1 (p1cgW1 V') y →
      p1NGl β a.1 (p1cgW1 W) y = p1NGl β a.1 (p1cgW1 V) y := fun e =>
    H a.1 e a1 _ _ _ _ s1.w1 s2.w1 s3.w1 s4.w1 (fun z hz => by
      rcases z with z | z
      · exact h1 _ hz
      · exact h1 _ hz) fun y hy => ⟨(h2 y hy).1, (h2 y hy).2.1, (h3 y hy).1, (h3 y hy).2.1⟩
  have G2' : ∀ z, p1cgW2 W' z = p1cgW2 V' z → p1cgW2 W z = p1cgW2 V z := fun z hz => by
    rcases z with z | z
    · exact h1 _ hz
    · exact h1 _ hz
  have G2 : a.2 ≠ 0 → ∀ y, p1NGl β a.2 (p1cgW2 W') y = p1NGl β a.2 (p1cgW2 V') y →
      p1NGl β a.2 (p1cgW2 W) y = p1NGl β a.2 (p1cgW2 V) y := fun e =>
    H a.2 e a2 _ _ _ _ s1.w2 s2.w2 s3.w2 s4.w2 G2' fun y hy =>
      ⟨(h2 y hy).2.2.1, (h2 y hy).2.2.2, (h3 y hy).2.2.1, (h3 y hy).2.2.2⟩
  obtain ⟨hA, hM⟩ := h
  refine ⟨fun e => funext fun y => h1 _ (congrFun (hA e) y), fun e2 => funext fun z => ?_,
    fun e2 => funext fun y => ?_⟩
  · have k := congrFun (hM.1 e2) z
    by_cases e1 : a.1 = 0
    · rw [p1kjcMid_zero e1, p1kjcMid_zero e1] at k ⊢
      exact G2' z k
    · rw [p1kjcMid_ne e1, p1kjcMid_ne e1] at k ⊢
      rcases z with z | z
      · exact G1 e1 _ k
      · exact h1 _ k
  · have k := congrFun (hM.2 e2) y
    by_cases e1 : a.1 = 0
    · rw [p1kjcMid_zero e1, p1kjcMid_zero e1] at k ⊢
      exact G2 e2 y k
    · rw [p1kjcMid_ne e1, p1kjcMid_ne e1] at k ⊢
      by_cases hy : p1heSide β a.2 y
      · rw [p1kj_gl_side hy, p1kj_gl_side hy] at k ⊢
        exact G1 e1 _ k
      · rw [p1kjc_gl_not hβ e1 b1 e2 b2 (fun y => (s2 y).1) hy,
          p1kjc_gl_not hβ e1 b1 e2 b2 (fun y => (s4 y).1) hy] at k
        rw [p1kjc_gl_not hβ e1 b1 e2 b2 (fun y => (s1 y).1) hy,
          p1kjc_gl_not hβ e1 b1 e2 b2 (fun y => (s3 y).1) hy]
        exact G2 e2 y k

end Same

/-! ## 2. The glued maps -/

section Glue

/-- **The glueing in the charts `φ ∘ A⁻¹ - b` of the twisted map is the twist of the glued map**, on
the chain. -/
theorem p1kvc_glue (T : P1hdTw chain3.X) :
    ∃ s > 0, ∀ a : ℂ × ℂ, ‖a‖ < s → ∀ (b₁ b₂ : E2) (U : chain3.X.S → S2), P1kvSrc U →
      (a.1 ≠ 0 → p1hhMap10 T stdCutoff a.1 U =
        p1kjGl10 (p1kvPsi (p1hdInv (p1hhCmp T 0 (pt 2))) b₁) (fun z => p1Mob (T.c z) (U z)) a.1) ∧
      (a.2 ≠ 0 → p1hhMap01 T stdCutoff a.2 U =
        p1kjGl01 (p1kvPsi (p1hdInv (p1hhCmp T 2 (pt 2))) b₂) (fun z => p1Mob (T.c z) (U z)) a.2) ∧
      (a.1 ≠ 0 → a.2 ≠ 0 → p1hhMap11 T stdCutoff a.1 a.2 U =
        p1kjGl11 (p1kvPsi (p1hdInv (p1hhCmp T 0 (pt 2))) b₁)
          (p1kvPsi (p1hdInv (p1hhCmp T 2 (pt 2))) b₂) (fun z => p1Mob (T.c z) (U z)) a.1 a.2) := by
  obtain ⟨g1, g2, g3, g4, e1, e2⟩ := p1kjc_twist_near T
  obtain ⟨s₁, hs₁, H₁⟩ := p1kv_glue isCutoff_stdCutoff (p1hhT1 T) (c₀ := p1hhCmp T 0 (pt 2)) g1
    (g2.mono fun y hy => hy.trans e1.symm)
  have g3' : ∀ᶠ y in 𝓝 (pt 2 : S2), p1hhCmp T 1 (rotS ntFlip y) = p1hhCmp T 1 (-pt 2) := by
    have hc : ContinuousAt gwIso_R (pt 2 : S2) := gwIso_R.contMDiff.continuous.continuousAt
    have := hc.eventually (p := fun y => p1hhCmp T 1 y = p1hhCmp T 1 (-pt 2)) (by
      rw [gwIso_R_pt2]; exact g3)
    refine this.mono fun y hy => ?_
    rwa [p1cg_R_eq_flip] at hy
  obtain ⟨s₂, hs₂, H₂⟩ := p1kv_glue isCutoff_stdCutoff (p1hhT2 T) (c₀ := p1hhCmp T 2 (pt 2))
    (g3'.mono fun y hy => hy.trans e2) g4
  obtain ⟨s₃, hs₃, H₃⟩ := p1kjc_twist isCutoff_stdCutoff T
  refine ⟨min (min s₁ s₂) (min s₃ (1 / 2)), by positivity, fun a ha b₁ b₂ U hU => ?_⟩
  have n1 := (norm_fst_le a).trans_lt ha
  have n2 := (norm_snd_le a).trans_lt ha
  simp only [lt_min_iff] at n1 n2
  obtain ⟨t1, t2, t3⟩ := H₃ a.1 a.2 n1.2.1 n2.2.1
  set w : chain3.X.S → S2 := fun z => p1Mob (T.c z) (U z) with hw
  have w1 : p1cgW1 w = fun z => p1Mob ((p1hhT1 T).c z) (p1cgW1 U z) :=
    funext fun z => by rcases z with z | z <;> rfl
  have w2 : p1cgW2 w = fun z => p1Mob ((p1hhT2 T).c z) (p1cgW2 U z) :=
    funext fun z => by rcases z with z | z <;> rfl
  have k1 : a.1 ≠ 0 → ∀ y, p1hfGl (p1hhT1 T) stdCutoff a.1 (p1cgW1 U) y =
      p1kjGl (p1kvPsi (p1hdInv (p1hhCmp T 0 (pt 2))) b₁) stdCutoff a.1 (p1cgW1 w) y := fun h y => by
    rw [w1]; exact (H₁ a.1 h n1.1.1 b₁ _ hU.w1 y).symm
  have k2 : a.2 ≠ 0 → ∀ y, p1hfGl (p1hhT2 T) stdCutoff a.2 (p1cgW2 U) y =
      p1kjGl (p1kvPsi (p1hdInv (p1hhCmp T 2 (pt 2))) b₂) stdCutoff a.2 (p1cgW2 w) y := fun h y => by
    rw [w2]; exact (H₂ a.2 h n2.1.2 b₂ _ hU.w2 y).symm
  refine ⟨fun h1 => funext fun z => ?_, fun h2 => funext fun z => ?_,
    fun h1 h2 => funext fun y => ?_⟩
  · rcases z with y | y
    · exact k1 h1 _
    · rfl
  · rcases z with y | y
    · rfl
    · exact k2 h2 _
  · by_cases hy : p1heSide stdCutoff a.2 y
    · change p1Mob (p1hhC11 T a.1 a.2 y) (p1NGl stdCutoff a.2 (p1cgGl10 U stdCutoff a.1) y) = _
      rw [(t3 h1 h2 y).1 hy, ← t1 h1, p1kj_gl_side hy]
      refine (k1 h1 (p1cgSc a.1 y)).trans ?_
      exact (if_pos hy).symm
    · rw [p1kjc_kj_not h1 n1.2.2 h2 n2.2.2 hy, ← k2 h2 y]
      change p1Mob (p1hhC11 T a.1 a.2 y) (p1NGl stdCutoff a.2 (p1cgGl10 U stdCutoff a.1) y) =
        p1Mob (p1hfC (p1hhT2 T) a.2 y) _
      rw [(t3 h1 h2 y).2 hy, (t2 h2 y).2 hy,
        p1kjc_gl_not isCutoff_stdCutoff h1 n1.2.2 h2 n2.2.2 (fun y => (hU y).1) hy]

/-- **The maps of the twisted chart** over a map `exp_u(Θη) = A · U`, for all points with the glued
maps of `U`. -/
theorem p1kvc_sameMap (T : P1hdTw chain3.X) : ∃ s > 0, ∀ a : ℂ × ℂ, ‖a‖ < s →
    ∀ (L : LocalAddition E2 S2) (u : chain3.X.S → S2) (Θ : chain3.X.S → E2 →L[ℝ] E2) (b₁ b₂ : E2)
      (η : Section E2 chain3.X) (U U' : chain3.X.S → S2), P1kvSrc U →
      (p1kjMC L u Θ η = fun z => p1Mob (T.c z) (U z)) → P1kjcSame stdCutoff a U' U →
      P1kjcSameMap T L u Θ (p1kvPsi (p1hdInv (p1hhCmp T 0 (pt 2))) b₁)
        (p1kvPsi (p1hdInv (p1hhCmp T 2 (pt 2))) b₂) a η U' := by
  obtain ⟨s, hs, H⟩ := p1kvc_glue T
  refine ⟨s, hs, fun a ha L u Θ b₁ b₂ η U U' hU hM hS => ?_⟩
  obtain ⟨g1, g2, g3⟩ := H a ha b₁ b₂ U hU
  obtain ⟨sA, sM⟩ := hS
  rw [P1kjcSameMap, hM]
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have k := sM.1 h2
    rw [p1kjcMid_zero h1, p1kjcMid_zero h1] at k
    have key : ∀ (i : Fin (chain3.k + 1)) y, p1cgCmp U' i y = p1cgCmp U i y := fun i y => by
      rcases p1cec_fin3 i with rfl | rfl | rfl
      · exact congrFun (sA h1) y
      · have := congrFun k (Sum.inl (rotS ntFlip y))
        change p1cgCmp U' 1 (rotS ntFlip (rotS ntFlip y)) =
          p1cgCmp U 1 (rotS ntFlip (rotS ntFlip y)) at this
        rwa [p1cg_flip_flip] at this
      · exact congrFun k (Sum.inr y)
    funext z
    obtain ⟨i, y, rfl⟩ := NTSph.exists_comp z
    exact congrArg (p1Mob _) (key i y)
  · have k := sM.1 h2
    rw [p1kjcMid_ne h1, p1kjcMid_ne h1] at k
    rw [← g1 h1]
    unfold p1hhMap10
    rw [k]
  · have k := sM.2 h2
    rw [p1kjcMid_zero h1, p1kjcMid_zero h1] at k
    rw [← g2 h2]
    funext z
    rcases z with y | y
    · exact congrArg (p1Mob _) (congrFun (sA h1) y)
    · exact congrArg (p1Mob _) (congrFun k (gwIso_R y))
  · have k := sM.2 h2
    rw [p1kjcMid_ne h1, p1kjcMid_ne h1] at k
    rw [← g3 h1 h2]
    funext y
    exact congrArg (p1Mob _) (congrFun k y)

end Glue

/-! ## 3. The centre -/

section Centre

variable (C : NTChart chain3 ntCentre3) (T : P1hdTw chain3.X)

/-- The centre `A · ex(η_y)` on the chain. -/
abbrev p1kvcU (y : (ntEuSc C) 0) (z : chain3.X.S) : S2 := p1Mob (T.c z) (p1ccUx y z)

/-- The frame at the centre. -/
abbrev p1kvcTf (y : (ntEuSc C) 0) (z : chain3.X.S) : E2 →L[ℝ] E2 :=
  p1kvTh ntCentre3.fold T.c z (ntocEta C y z)

/-- The nodal points as pairs: component `0` for the first node, component `2` for the second. -/
abbrev p1kvcPs (i : Fin (chain3.k + 1)) (y : (ntEuSc C) 0) : OpenPartialHomeomorph S2 E2 :=
  p1kvPsi (p1hdInv (p1hhCmp T i (pt 2)))
    (φ₂ (p1Mob (p1hdInv (p1hhCmp T i (pt 2))) (p1kvcU C T y (NTSph.comp chain3.k i (pt 2)))))

lemma p1kvcB (y : (ntEuSc C) 0) (z : chain3.X.S) :
    p1kvB ntCentre3.fold T.c z (incD (ntCentre3.fold z) (ntocEta C y z)) = p1kvcU C T y z :=
  p1kvB_incD z _

/-- The equal values of `U_y` at the nodes. -/
lemma p1kvc_nodes (y : (ntEuSc C) 0) :
    p1kvcU C T y (NTSph.comp chain3.k 0 (pt 2)) = p1kvcU C T y (NTSph.comp chain3.k 1 (pt 2)) ∧
    p1kvcU C T y (NTSph.comp chain3.k 1 (-pt 2)) = p1kvcU C T y (NTSph.comp chain3.k 2 (pt 2)) := by
  obtain ⟨-, -, -, -, e1, e2⟩ := p1kjc_twist_near T
  obtain ⟨n1, n2⟩ := p1kjc_match C y
  exact ⟨(congrArg (fun c => p1Mob c (p1cgCmp (p1ccUx y) 0 (pt 2))) e1).trans
      (congrArg (p1Mob (p1hhCmp T 1 (pt 2))) n1),
    (congrArg (fun c => p1Mob c (p1cgCmp (p1ccUx y) 1 (-pt 2))) e2).trans
      (congrArg (p1Mob (p1hhCmp T 2 (pt 2))) n2)⟩

/-- For each nodal point the constant value of the twist near it, and the chart. -/
lemma p1kvc_at (y : (ntEuSc C) 0) {z : chain3.X.S} (hz : z ∈ p1kvF3) :
    ∃ i : Fin (chain3.k + 1), (i = 0 ∨ i = 2) ∧ ntCentre3.fold z = pt 2 ∧
      (∀ᶠ z' in 𝓝 z, T.c z' = p1hhCmp T i (pt 2)) ∧
      p1kvcU C T y z = p1kvcU C T y (NTSph.comp chain3.k i (pt 2)) := by
  obtain ⟨n1, n2⟩ := p1kvc_nodes C T y
  obtain ⟨-, -, -, -, e1, e2⟩ := p1kjc_twist_near T
  obtain ⟨c₁, h₁⟩ := T.const _ p1cd00_node0
  obtain ⟨c₂, h₂⟩ := T.const _ p1cd00_node1
  have a1 := h₁ _ (Sym2.mem_mk_left _ _)
  have a2 := h₁ _ (Sym2.mem_mk_right _ _)
  have a3 := h₂ _ (Sym2.mem_mk_left _ _)
  have a4 := h₂ _ (Sym2.mem_mk_right _ _)
  have b1 : p1hhCmp T 0 (pt 2) = c₁ := a1.self_of_nhds
  have b4 : p1hhCmp T 2 (pt 2) = c₂ := a4.self_of_nhds
  rcases mem_p1kvF3.1 hz with rfl | rfl | rfl | rfl
  · exact ⟨0, Or.inl rfl, p1c7_fold_main _, by rw [b1]; exact a1, rfl⟩
  · exact ⟨0, Or.inl rfl, p1kjcBs_ghost (by decide) _, by rw [b1]; exact a2, n1.symm⟩
  · exact ⟨2, Or.inr rfl, p1kjcBs_ghost (by decide) _, by rw [b4]; exact a3, n2⟩
  · exact ⟨2, Or.inr rfl, p1kjcBs_ghost (by decide) _, by rw [b4]; exact a4, rfl⟩

/-- The frame in the chart near a nodal point. -/
theorem p1kvc_near {L : LocalAddition E2 S2} {y : (ntEuSc C) 0} {z : chain3.X.S}
    {i : Fin (chain3.k + 1)} (hfz : ntCentre3.fold z = pt 2)
    (hc : ∀ᶠ z' in 𝓝 z, T.c z' = p1hhCmp T i (pt 2))
    (e : p1kvcU C T y z = p1kvcU C T y (NTSph.comp chain3.k i (pt 2)))
    (ha : P1kjAff L (p1kvcPs C T i y)) :
    (∀ᶠ y' in 𝓝 z, ∀ v : E2, (mfderiv 𝐈 𝐈 (p1kvcPs C T i y) (p1kvcU C T y y')
      (p1kvcTf C T y y' v) : E2) =
        tangentCoordChange 𝐈 (ntCentre3.fold y') (pt 2 : S2) (ntCentre3.fold y') v) ∧
    p1kvcU C T y z ∈ (p1kvcPs C T i y).source := by
  set b := φ₂ (p1Mob (p1hdInv (p1hhCmp T i (pt 2)))
    (p1kvcU C T y (NTSph.comp chain3.k i (pt 2)))) with hb
  obtain ⟨k1, k2, -⟩ := p1kv_near_node (L := L)
    (P₀ := incD (ntCentre3.fold z) (ntocEta C y z)) ⟨ntCentre3.contMDiff_fold, T.smooth⟩ (z₀ := z)
    (c₀ := p1hhCmp T i (pt 2)) hfz hc
    ((congrArg (fun q => P1kjAff L (p1kvPsi (p1hdInv (p1hhCmp T i (pt 2)))
      (φ₂ (p1Mob (p1hdInv (p1hhCmp T i (pt 2))) q)))) ((p1kvcB C T y z).trans e)).mpr ha)
  refine ⟨k1.mono fun y' h v => ?_, ?_⟩
  · refine Eq.trans ?_ (h b (ntocEta C y y') v)
    exact (congrArg (fun q : S2 => (mfderiv 𝐈 𝐈 (p1kvPsi (p1hdInv (p1hhCmp T i (pt 2))) b) q
      (p1kvTh ntCentre3.fold T.c y' (ntocEta C y y') v : E2) : E2)) (p1kvcB C T y y')).symm
  · exact (congrArg (fun q => q ∈ (p1kvPsi (p1hdInv (p1hhCmp T i (pt 2))) b).source)
      (p1kvcB C T y z)).mp (k2.self_of_nhds b _)

set_option maxHeartbeats 800000 in
-- the fields are read on the three spheres
/-- **The data of the centre** in the form of `P1Kj13`. -/
theorem p1kv_cen_C {L : LocalAddition E2 S2} {y : (ntEuSc C) 0}
    (hy : P1kjSm ntCentre3.fold (ntocEta C y)) (ha₁ : P1kjAff L (p1kvcPs C T 0 y))
    (ha₂ : P1kjAff L (p1kvcPs C T 2 y)) :
    P1kjCenC L (p1kvcU C T y) (p1kvcTf C T y) (p1kvcPs C T 0 y) (p1kvcPs C T 2 y) := by
  have hf := ntCentre3.contMDiff_fold
  have hs : ContMDiff 𝐈 𝓘(ℝ, E3) ∞ fun z => incD (ntCentre3.fold z) (ntocEta C y z) :=
    contMDiff_p1l_incD.comp hy
  have hW : ContMDiff 𝐈 𝐈 ∞ (p1ccUx y) := contMDiff_p1NLocEx.comp hy
  have hu : ContMDiff 𝐈 𝐈 ∞ (p1kvcU C T y) := fun z =>
    ContMDiffAt.comp (g := fun q : p1Conf3 × S2 => p1Mob q.1 q.2)
      (f := fun z => (T.c z, p1ccUx y z)) z (contMDiff_p1Mob _) ((T.smooth z).prodMk (hW z))
  have hfr : ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun z =>
      p1wiHat (ntCentre3.fold z) (p1kvcU C T y z) (p1kvcTf C T y z) :=
    (p1kvTh_hat hf T.smooth hs).congr fun z =>
      congrArg (fun q : S2 => p1wiHat (ntCentre3.fold z) q (p1kvcTf C T y z)) (p1kvcB C T y z).symm
  obtain ⟨n1, n2⟩ := p1kvc_nodes C T y
  have hcmp := fun i => NTSph.contMDiff_comp chain3.k i
  obtain ⟨c₁, h₁⟩ := T.const _ p1cd00_node0
  obtain ⟨c₂, h₂⟩ := T.const _ p1cd00_node1
  have a1 := h₁ _ (Sym2.mem_mk_left _ _)
  have a2 := h₁ _ (Sym2.mem_mk_right _ _)
  have a3 := h₂ _ (Sym2.mem_mk_left _ _)
  have a4 := h₂ _ (Sym2.mem_mk_right _ _)
  have b1 : c₁ = p1hhCmp T 0 (pt 2) := a1.self_of_nhds.symm
  have b4 : c₂ = p1hhCmp T 2 (pt 2) := a4.self_of_nhds.symm
  rw [b1] at a1 a2
  rw [b4] at a3 a4
  have N1 := p1kvc_near C T (i := 0) (p1c7_fold_main _) a1 rfl ha₁
  have N2 := p1kvc_near C T (z := NTSph.comp chain3.k 1 (pt 2)) (i := 0)
    (p1kjcBs_ghost (by decide) _) a2 n1.symm ha₁
  have N3 := p1kvc_near C T (z := NTSph.comp chain3.k 1 (-pt 2)) (i := 2)
    (p1kjcBs_ghost (by decide) _) a3 n2 ha₂
  have N4 := p1kvc_near C T (z := NTSph.comp chain3.k 2 (pt 2)) (i := 2)
    (p1kjcBs_ghost (by decide) _) a4 rfl ha₂
  have hcc := fun i => NTSph.continuous_comp chain3.k i
  exact
    { smooth := fun i => hu.comp (hcmp i)
      node₁ := n1
      node₂ := n2
      frame_main := (hfr.comp (hcmp 0)).congr fun y' => by
        change p1wiHat y' _ _ = p1wiHat (ntCentre3.fold (NTSph.comp chain3.k 0 y')) _ _
        rw [p1c7_fold_main]; rfl
      frame_ghost := fun i hi => (hfr.comp (hcmp i)).congr fun y' => by
        change p1wiHat (pt 2) _ _ = p1wiHat (p1kjcBs i y') _ _
        rw [p1kjcBs_ghost hi]; rfl
      frame_inj := fun z => p1kvTh_inj hf T.smooth z _
      atlas₁ := p1kvPsi_atlas _ _
      atlas₂ := p1kvPsi_atlas _ _
      chart₁ := ⟨N1.2, by rw [p1kvPsi_apply]; exact sub_self _⟩
      chart₂ := ⟨N4.2, by rw [p1kvPsi_apply]; exact sub_self _⟩
      affine₁ := ha₁
      affine₂ := ha₂
      near_main := ((hcc 0).continuousAt.eventually N1.1).mono fun y' h v => by
        have := h v
        rwa [p1c7_fold_main] at this
      near_mid₁ := ((hcc 1).continuousAt.eventually N2.1).mono fun y' h v => by
        have := h v
        have e : ntCentre3.fold (NTSph.comp chain3.k 1 y') = pt 2 := p1kjcBs_ghost (by decide) _
        rwa [e] at this
      near_mid₂ := ((hcc 1).continuousAt.eventually N3.1).mono fun y' h v => by
        have := h v
        have e : ntCentre3.fold (NTSph.comp chain3.k 1 y') = pt 2 := p1kjcBs_ghost (by decide) _
        rwa [e] at this
      near_end := ((hcc 2).continuousAt.eventually N4.1).mono fun y' h v => by
        have := h v
        have e : ntCentre3.fold (NTSph.comp chain3.k 2 y') = pt 2 := p1kjcBs_ghost (by decide) _
        rwa [e] at this }

end Centre

end GWMemoir
