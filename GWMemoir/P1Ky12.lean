import GWMemoir.P1Ky11
import GWMemoir.P1Kj19

/-!
# The memoir's bundle at a chain of three spheres: the conditions at one point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and §4.4, for two
nodes.

* `p1ky_sm_of`: the maps of the memoir's chart, over the coordinate change, satisfy `P1kySm`;
* **`p1ky_exists_tg`**: for small gluing parameters the necks are long and the twist is constant on
  the parts of the necks;
* **`p1ky_cx_of`**: if the glued map of the section `x₁` is the glued centre, then the conditions of
  the neck lemma hold at both nodes, also when only one of the two parameters is zero.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The maps of the memoir's chart -/

section Same

variable {C : NTChart chain3 ntCentre3} {T : P1hdTw chain3.X} {τ : Equiv.Perm (Fin 3)}
  {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2} {a : ℂ × ℂ}

/-- The four types of the same map. -/
lemma p1ky_sm_of {L : LocalAddition E2 S2} {u : chain3.X.S → S2} {Θ : chain3.X.S → E2 →L[ℝ] E2}
    {η : Section E2 chain3.X} {x : (ntEuSc C) 0}
    (h : P1kjcSameMap T L u Θ ψ₁ ψ₂ a η (p1ccUx x)) :
    P1kySm C T τ ψ₁ ψ₂ a (p1kjMC L u Θ η) x := by
  intro N hN y
  have e : p1kyU C x = p1ccUx x := p1buc9_U x
  rw [e]
  cases hN with
  | n00 h₁ h₂ => exact congrFun (h.1 h₁ h₂) y
  | n01 h₁ h₂ hm => exact congrFun (h.2.2.1 h₁ h₂) y
  | n10 h₁ h₂ hm => exact congrFun (h.2.1 h₁ h₂) y
  | n11 h₁ h₂ hm => exact congrFun (h.2.2.2 h₁ h₂) y

end Same

/-! ## 2. Small gluing parameters -/

section Small

/-- Below a bound of `|a|` the neck is long, and thin in the chart. -/
lemma p1ky_exists_thin {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) : ∃ s > 0, ∀ a : ℂ, a ≠ 0 → ‖a‖ < s →
    (n : ℝ) ≤ glLength a ∧ Real.exp (-Real.pi * glLength a) ≤ ρ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (-Real.log ρ)
  obtain ⟨s, hs, K⟩ := Metric.eventually_nhds_iff.1 (eventually_le_glLength (max (n : ℝ) m))
  refine ⟨s, hs, fun a h ha => ?_⟩
  have k := K (by rw [dist_zero_right]; exact ha) h
  refine ⟨(le_max_left _ _).trans k, ?_⟩
  rw [← Real.le_log_iff_exp_le hρ]
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (m : ℝ) ≤ glLength a := (le_max_right _ _).trans k
  nlinarith [Real.pi_gt_three]

/-- **One node**: the length of the neck and the twist on its two sides. -/
lemma p1ky_exists_tw {T : P1hdTw twoSpheres} {ψ : OpenPartialHomeomorph S2 E2} {S : ℝ}
    {c₀ : p1Conf3} {r : ℝ} {u : twoSpheres.S → S2} (H : P1kwNb T ψ S c₀ r u) :
    ∃ s > 0, ∀ a : ℂ, ‖a‖ < s → ‖a‖ < 1 / 2 ∧ (a ≠ 0 → 10 ≤ glLength a ∧
      (∀ y ∈ p1bxWp a, p1hfC T a y = T.c (Sum.inl y)) ∧
      ∀ w ∈ p1bxWm a, p1hfC T a (t4kI a w) = T.c (Sum.inr w)) := by
  obtain ⟨ρ, hρ⟩ := p1hf_exists_flat T
  obtain ⟨n, hn⟩ := exists_nat_gt (max 10 (2 * S + 8))
  obtain ⟨s, hs, K⟩ := p1ky_exists_thin hρ.pos n
  refine ⟨min s (1 / 2), lt_min hs (by norm_num), fun a ha =>
    ⟨ha.trans_le (min_le_right _ _), fun h => ?_⟩⟩
  obtain ⟨k1, k2⟩ := K a h (ha.trans_le (min_le_left _ _))
  exact ⟨(le_max_left _ _).trans (hn.le.trans k1),
    p1kw_hfC H hρ ⟨h, ha.trans_le (min_le_right _ _)⟩
      ((le_max_right _ _).trans (hn.le.trans k1)) k2⟩

/-- **The conditions on the two gluing parameters hold for small parameters.** -/
theorem p1ky_exists_tg {T : P1hdTw chain3.X} {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2} {S₁ S₂ : ℝ}
    {c₁ c₂ : p1Conf3} {r₁ r₂ : ℝ} {u₁ u₂ : twoSpheres.S → S2}
    (H₁ : P1kwNb (p1hhT1 T) ψ₁ S₁ c₁ r₁ u₁) (H₂ : P1kwNb (p1hhT2 T) ψ₂ S₂ c₂ r₂ u₂) :
    ∃ s > 0, ∀ a : ℂ × ℂ, ‖a.1‖ < s → ‖a.2‖ < s → P1kyLg a ∧ P1kyTg T a := by
  obtain ⟨s₁, hs₁, K₁⟩ := p1ky_exists_tw H₁
  obtain ⟨s₂, hs₂, K₂⟩ := p1ky_exists_tw H₂
  obtain ⟨s₃, hs₃, K₃⟩ := p1kjc_twist isCutoff_stdCutoff T
  refine ⟨min (min s₁ s₂) s₃, lt_min (lt_min hs₁ hs₂) hs₃, fun a h1 h2 => ?_⟩
  obtain ⟨a1, a2⟩ := K₁ a.1 (h1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨b1, b2⟩ := K₂ a.2 (h2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨c1, c2, c3⟩ := K₃ a.1 a.2 (h1.trans_le (min_le_right _ _))
    (h2.trans_le (min_le_right _ _))
  refine ⟨⟨a1, b1, fun h => (a2 h).1, fun h => (b2 h).1⟩, fun h => (a2 h).2.1, fun h => (a2 h).2.2,
    fun h => (b2 h).2.1, fun h => (b2 h).2.2, fun h h' y => ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [(c3 h h' y).1 (p1hn8_side.2 e), ← c1 h y]; rfl
  · have k : ¬ p1heSide stdCutoff a.2 y := fun k => e (p1hn8_side.1 k)
    rw [(c3 h h' y).2 k, (c2 h' y).2 k]

end Small

/-! ## 3. The conditions of the neck lemma from the glued map -/

section One

variable {C : NTChart sphTree2 ntCentre2}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {hD : P1NDense hA C.δ C.h0 C.hmono} {T : P1hdTw twoSpheres}
  {ψ : OpenPartialHomeomorph S2 E2} {y₀ x₁ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0} {b : ℂ}

local notation "ηA" => p1NEta hA C.δ C.h0 C.hmono hD

lemma p1ky_GP_congr {W W' : twoSpheres.S → S2} (hb : ‖b‖ < 1 / 2) {z : S2}
    (h1 : W (Sum.inl z) = W' (Sum.inl z))
    (h2 : b ≠ 0 → W (Sum.inr (t4kI b z)) = W' (Sum.inr (t4kI b z))) :
    p1kyGP ψ b W z = p1kyGP ψ b W' z := by
  by_cases h : b = 0
  · rw [p1kyGP0 h, p1kyGP0 h, h1]
  · rw [p1kyGP1 h, p1kyGP1 h]
    exact p1kwGl_congr ⟨h, hb⟩ (fun _ => h1) fun _ => h2 h

lemma p1ky_GM_congr {W W' : twoSpheres.S → S2} (hb : ‖b‖ < 1 / 2) {w : S2}
    (h1 : W (Sum.inr w) = W' (Sum.inr w))
    (h2 : b ≠ 0 → W (Sum.inl (t4kI b w)) = W' (Sum.inl (t4kI b w))) :
    p1kyGM ψ b W w = p1kyGM ψ b W' w := by
  by_cases h : b = 0
  · rw [p1kyGM0 h, p1kyGM0 h, h1]
  · rw [p1kyGM1 h, p1kyGM1 h]
    exact p1kwGl_congr ⟨h, hb⟩ (fun _ => h2 h) fun _ => by rw [t4kI_invol ⟨h, hb⟩, h1]

/-- **One node**: the condition of the neck lemma, from the two sides of the neck. -/
lemma p1ky_cx_one (hb : ‖b‖ < 1 / 2)
    (tP : b ≠ 0 → ∀ y ∈ p1bxWp b, p1hfC T b y = T.c (Sum.inl y))
    (tM : b ≠ 0 → ∀ w ∈ p1bxWm b, p1hfC T b (t4kI b w) = T.c (Sum.inr w))
    (hP : ∀ z ∈ p1bxWp b, p1Mob (T.c (Sum.inl z)) (p1bucPm b (p1bxPre (ηA x₁)) z) =
      p1kyGP ψ b (p1kwU C hA hD T y₀) z)
    (hM : ∀ w ∈ p1bxWm b, p1Mob (T.c (Sum.inr w)) (p1bucMm b (p1bxPre (ηA x₁)) w) =
      p1kyGM ψ b (p1kwU C hA hD T y₀) w) : P1kwCx C hA hD T ψ y₀ b x₁ := by
  refine ⟨fun h z => ?_, fun h y => ?_⟩
  · rcases z with z | w
    · have k := hP z (Or.inl h)
      rwa [p1buc6_Pm0 h, p1kyGP0 h] at k
    · have k := hM w (Or.inl h)
      rwa [p1buc6_Mm0 h, p1kyGM0 h] at k
  · have hΛ : b ∈ t4kΛ := ⟨h, hb⟩
    by_cases e : zyB b y = 0
    · have hw : t4kI b y ∈ p1bxWm b := Or.inr (by
        rw [t4kI_invol hΛ, e]; exact zero_ne_one)
      have k := hM _ hw
      have k' := tM h _ hw
      rw [p1buc6_Mm1 h, p1kyGM1 h, t4kI_invol hΛ, ← k', t4kI_invol hΛ] at k
      exact k
    · have k := hP y (Or.inr e)
      rw [p1buc6_Pm1 h, p1kyGP1 h, ← tP h y (Or.inr e)] at k
      exact k

end One

section Chain

variable {C : NTChart chain3 ntCentre3} {hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e}
  {h1 : ∀ j, C.A.s0 j = 1} {T : P1hdTw chain3.X} {τ : Equiv.Perm (Fin 3)}
  {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2} {y₀ x₁ : (ntEuSc C) 0} {a : ℂ × ℂ}

/-- The section of the first node at low heights is determined by the map on the middle sphere. -/
lemma p1ky_preA (hm : ∀ w : S2, |p1nsHt w| ≤ 999 / 1000 →
      p1cgCmp (p1kyU C x₁) 1 w = p1cgCmp (p1kyU C y₀) 1 w) {w : S2} (hw : p1nsHt w ≤ -1 / 2) :
    p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x₁)) (Sum.inr w) =
      p1bxPre (p1ccEt1 C (p1ccOA hσ 0 y₀)) (Sum.inr w) := by
  have key : p1ccEt1 C (p1ccOA hσ 0 x₁) (Sum.inr w) = p1ccEt1 C (p1ccOA hσ 0 y₀) (Sum.inr w) := by
    rw [p1ccOA_eta, p1ccOA_eta, p1ccZA_inr, p1ccZA_inr]
    by_cases h : p1nsHt w ≤ -9 / 10
    · rw [p1csTh1_zero h, zero_smul, zero_smul]
    · have k := hm w (abs_le.2 ⟨by linarith [not_le.1 h], by linarith⟩)
      have e : ∀ x : (ntEuSc C) 0, p1kyU C x = p1ccUx x := fun x => p1buc9_U x
      rw [e, e] at k
      rw [p1cc_eta_of_Ux k]
  change p1NLoc.ex ⟨_, _⟩ = p1NLoc.ex ⟨_, _⟩
  rw [key]

/-- The section of the second node at heights `≤ 999/1000` on the main sphere. -/
lemma p1ky_preB (hm : ∀ w : S2, |p1nsHt w| ≤ 999 / 1000 →
      p1cgCmp (p1kyU C x₁) 1 w = p1cgCmp (p1kyU C y₀) 1 w) {z : S2} (hz : p1nsHt z ≤ 999 / 1000) :
    p1bxPre (p1ccEt2 C (p1ccPB h1 x₁)) (Sum.inl z) =
      p1bxPre (p1ccEt2 C (p1ccPB h1 y₀)) (Sum.inl z) := by
  have key : p1ccEt2 C (p1ccPB h1 x₁) (Sum.inl z) = p1ccEt2 C (p1ccPB h1 y₀) (Sum.inl z) := by
    rw [p1ccPB_eta, p1ccPB_eta]
    refine congrArg (fun v : E2 => v + p1ccCe (Sum.inl z)) ?_
    rw [p1ccZB_inl, p1ccZB_inl]
    by_cases h : p1nsHt z ≤ 1 / 2
    · rw [p1ccTh_zero h, zero_smul, zero_smul]
    · have h0 : |p1nsHt (gwIso_R z)| ≤ 999 / 1000 := by
        rw [p1bv_ht_R, abs_neg]
        exact abs_le.2 ⟨by linarith [not_le.1 h], hz⟩
      have k := hm (gwIso_R z) h0
      have e : ∀ x : (ntEuSc C) 0, p1kyU C x = p1ccUx x := fun x => p1buc9_U x
      rw [e, e] at k
      rw [p1cc_eta_of_Ux k]
  change p1NLoc.ex ⟨_, _⟩ = p1NLoc.ex ⟨_, _⟩
  rw [key]

lemma p1ky_src (x : (ntEuSc C) 0) (w : S2) : p1cgW1 (p1kyU C x) (Sum.inr w) ∈ (φp).source :=
  p1kyU_srcB x w

/-- **The conditions of the neck lemma at the two nodes**, from the same map. -/
theorem p1ky_cx_of (L : P1kyLg a) (H : P1kyTg T a) {N : P1kyNf} (hN : P1kyNa T τ ψ₁ ψ₂ a N)
    (h : P1kySm C T τ ψ₁ ψ₂ a (p1kyCen C T y₀) x₁) : P1kyCx C hσ h1 T ψ₁ ψ₂ y₀ a x₁ := by
  have mc := hN.mp_c L H
  have mG := hN.mp_G (U := p1kyU C x₁) L (p1kyU_srcB x₁) (p1kyU_srcC x₁)
  have mg := hN.mp_gl L (p1kyCen C T y₀)
  have hh := h N hN
  -- the four equations
  have qA : ∀ z ∈ p1bxWp a.1, p1Mob ((p1hhT1 T).c (Sum.inl z)) (p1bucPm a.1 (p1cgW1 (p1kyU C x₁)) z) =
      p1kyGP ψ₁ a.1 (p1cgW1 (p1kyCen C T y₀)) z := fun z hz => by
    have k := hh (N.pA z)
    rw [show N.c (N.pA z) = _ from mc.A z hz, show N.G _ (N.pA z) = _ from mG.A z hz,
      show N.gl _ (N.pA z) = _ from mg.A z hz] at k
    exact k
  have qB : ∀ w ∈ p1bxWm a.1, -1 / 2 ≤ p1nsHt w →
      p1Mob ((p1hhT1 T).c (Sum.inr w)) (p1bucMm a.1 (p1cgW1 (p1kyU C x₁)) w) =
      p1kyGM ψ₁ a.1 (p1cgW1 (p1kyCen C T y₀)) w := fun w hw hl => by
    have k := hh (N.pB w)
    rw [show N.c (N.pB w) = _ from mc.B₁ w hw hl, show N.G _ (N.pB w) = _ from mG.B₁ w hw hl,
      show N.gl _ (N.pB w) = _ from mg.B₁ w hw hl] at k
    exact k
  have qB' : ∀ z ∈ p1bxWp a.2, -1 / 2 ≤ p1nsHt z →
      p1Mob ((p1hhT2 T).c (Sum.inl z)) (p1bucPm a.2 (p1cgW2 (p1kyU C x₁)) z) =
      p1kyGP ψ₂ a.2 (p1cgW2 (p1kyCen C T y₀)) z := fun z hz hl => by
    have k := hh (N.pB (gwIso_R z))
    rw [show N.c (N.pB (gwIso_R z)) = _ from mc.B₂ z hz hl,
      show N.G _ (N.pB (gwIso_R z)) = _ from mG.B₂ z hz hl,
      show N.gl _ (N.pB (gwIso_R z)) = _ from mg.B₂ z hz hl] at k
    exact k
  have qC : ∀ w ∈ p1bxWm a.2, p1Mob ((p1hhT2 T).c (Sum.inr w))
      (p1bucMm a.2 (p1cgW2 (p1kyU C x₁)) w) = p1kyGM ψ₂ a.2 (p1cgW2 (p1kyCen C T y₀)) w :=
    fun w hw => by
      have k := hh (N.pC w)
      rw [show N.c (N.pC w) = _ from mc.C w hw, show N.G _ (N.pC w) = _ from mG.C w hw,
        show N.gl _ (N.pC w) = _ from mg.C w hw] at k
      exact k
  -- the middle sphere
  have mid : ∀ w : S2, |p1nsHt w| ≤ 999 / 1000 →
      p1cgCmp (p1kyU C x₁) 1 w = p1cgCmp (p1kyU C y₀) 1 w := fun w hw => by
    obtain ⟨w1, w2⟩ := abs_le.1 hw
    by_cases hl : -1 / 2 ≤ p1nsHt w
    · have k := qB w (p1ky_lowM_mem L.half₁ L.len₁ w2) hl
      rw [p1buc6_mfar' L.half₁ (p1ky_src x₁ w) (p1ky_lowM L.half₁ L.len₁ w2),
        p1kyGM_far L.half₁ (p1ky_lowM L.half₁ L.len₁ w2)] at k
      exact p1kw_mob_inj _ k
    · have hr : p1nsHt (gwIso_R w) = -p1nsHt w := p1bv_ht_R w
      have low : p1nsHt (gwIso_R w) ≤ 999 / 1000 := by linarith
      have k := qB' (gwIso_R w) (p1ky_lowP_mem L.len₂ low) (by linarith [not_le.1 hl])
      rw [p1buc6_mfar (p1ky_lowP L.len₂ low), p1kyGP_far (p1ky_lowP L.len₂ low)] at k
      have fl : ∀ U : chain3.X.S → S2, p1cgW2 U (Sum.inl (gwIso_R w)) = p1cgCmp U 1 w := fun U => by
        rw [← gwIso_R_R w, gwIso_R_R (gwIso_R w)]
        exact congrArg (p1cgCmp U 1) (p1cg_R_eq_flip (gwIso_R w)).symm
      rw [fl, fl] at k
      have fc : (p1hhT2 T).c (Sum.inl (gwIso_R w)) = p1hhCmp T 1 w :=
        congrArg (p1hhCmp T 1) ((p1cg_R_eq_flip (gwIso_R w)).symm.trans (gwIso_R_R w))
      rw [fc] at k
      exact p1kw_mob_inj _ k
  -- the centre in the charts of the two nodes
  have e1 : ∀ z : S2, p1cgW1 (p1kyCen C T y₀) (Sum.inl z) =
      p1kwU (p1bucC1 C h1) (p1csA1_isStdNeck C) (p1ccD1 C) (p1hhT1 T) (p1ccOA hσ 0 y₀) (Sum.inl z) :=
    fun z => congrArg (p1Mob ((p1hhT1 T).c (Sum.inl z))) (p1buc9_v1A hσ y₀ 0 z).1.symm
  have e2 : ∀ w : S2, -1 / 2 ≤ p1nsHt w → p1cgW1 (p1kyCen C T y₀) (Sum.inr w) =
      p1kwU (p1bucC1 C h1) (p1csA1_isStdNeck C) (p1ccD1 C) (p1hhT1 T) (p1ccOA hσ 0 y₀) (Sum.inr w) :=
    fun w hw => congrArg (p1Mob ((p1hhT1 T).c (Sum.inr w))) (p1buc9_v1B hσ y₀ 0 hw).1.symm
  have e3 : ∀ z : S2, 399 / 400 ≤ p1nsHt z → p1cgW2 (p1kyCen C T y₀) (Sum.inl z) =
      p1kwU (p1bucC2 C h1) (p1csA2_isStdNeck C) (p1ccD2 C) (p1hhT2 T) (p1ccPB h1 y₀) (Sum.inl z) :=
    fun z hz => congrArg (p1Mob ((p1hhT2 T).c (Sum.inl z))) (p1buc9_v2B h1 y₀ 0 hz).1.symm
  have e4 : ∀ w : S2, p1cgW2 (p1kyCen C T y₀) (Sum.inr w) =
      p1kwU (p1bucC2 C h1) (p1csA2_isStdNeck C) (p1ccD2 C) (p1hhT2 T) (p1ccPB h1 y₀) (Sum.inr w) :=
    fun w => congrArg (p1Mob ((p1hhT2 T).c (Sum.inr w)))
      (p1buc9_v2C y₀ 0 _ (p1ccUx_PB_inr h1 y₀) w).1.symm
  refine ⟨p1ky_cx_one L.half₁ H.P₁ H.M₁ (fun z hz => ?_) fun w hw => ?_,
    p1ky_cx_one L.half₂ H.P₂ H.M₂ (fun z hz => ?_) fun w hw => ?_, mid⟩
  · refine (congrArg (p1Mob _) (p1ky_m1P hσ x₁ L hz)).trans ((qA z hz).trans ?_)
    exact p1ky_GP_congr L.half₁ (e1 z) fun h => e2 _ (by
      have := p1ky_high' ⟨h, L.half₁⟩ (L.len₁ h) (hz.resolve_left h)
      linarith)
  · by_cases hl : -1 / 2 ≤ p1nsHt w
    · refine (congrArg (p1Mob _) (p1ky_m1M hσ x₁ L hw hl)).trans ((qB w hw hl).trans ?_)
      exact p1ky_GM_congr L.half₁ (e2 w hl) fun _ => e1 _
    · have low : p1nsHt w ≤ 999 / 1000 := by linarith
      refine (congrArg (p1Mob _) ((p1buc6_mfar' L.half₁ (p1bxPre_inr_source _ w)
        (p1ky_lowM L.half₁ L.len₁ low)).trans (p1ky_preA mid (by linarith)))).trans ?_
      exact (p1kyGM_far (ψ := ψ₁) (W := p1kwU (p1bucC1 C h1) (p1csA1_isStdNeck C)
        (p1ccD1 C) (p1hhT1 T) (p1ccOA hσ 0 y₀)) L.half₁ (p1ky_lowM L.half₁ L.len₁ low)).symm
  · by_cases hl : 399 / 400 ≤ p1nsHt z
    · refine (congrArg (p1Mob _) (p1ky_m2P h1 x₁ L hz hl)).trans
        ((qB' z hz (by linarith)).trans ?_)
      exact p1ky_GP_congr L.half₂ (e3 z hl) fun _ => e4 _
    · have low : p1nsHt z ≤ 999 / 1000 := by linarith
      refine (congrArg (p1Mob _) ((p1buc6_mfar (p1ky_lowP L.len₂ low)).trans
        (p1ky_preB mid low))).trans ?_
      exact (p1kyGP_far (ψ := ψ₂) (W := p1kwU (p1bucC2 C h1) (p1csA2_isStdNeck C)
        (p1ccD2 C) (p1hhT2 T) (p1ccPB h1 y₀)) (p1ky_lowP L.len₂ low)).symm
  · refine (congrArg (p1Mob _) (p1ky_m2M h1 x₁ L hw)).trans ((qC w hw).trans ?_)
    exact p1ky_GM_congr L.half₂ (e4 w) fun h => e3 _ (by
      have := p1ky_high (L.len₂ h) (hw.resolve_left h)
      linarith)

end Chain

end GWMemoir
