import GWMemoir.P1Ky3

/-!
# The two nodes of the chain and the glued forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 and §4.4, for the domain
which is a chain of three spheres `A ∼ B ∼ C`.

A form on the chain whose part on `B` is supported near one of the two nodes, or in between, is read
in the chart of the node `A ∼ B` (`p1ccOA`), of the node `B ∼ C` (`p1ccPB`), or on the spheres
`(C, B)` without glueing (`p1bucOC`):

* `p1ky_in1`, `p1ky_in2`, `p1ky_in3`: the glued form on the chain gives the glued form at the node;
* **`p1ky_out1`**, **`p1ky_out2`**, **`p1ky_out3`**: conversely.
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

/-! ## 1. Pairs with the same values near the node -/

section One

variable {b : ℂ} {W W' : twoSpheres.S → S2} {Φ Φ' : Form E2 twoSpheres}

lemma p1ky_lowP (hR : b ≠ 0 → 10 ≤ glLength b) {z : S2} (h : p1nsHt z ≤ 999 / 1000) :
    b = 0 ∨ zyB b z = 1 := or_iff_not_imp_left.2 fun h0 => by
  by_contra h1
  exact absurd (p1ky_high (hR h0) h1) (not_lt.2 h)

lemma p1ky_lowM (hb : ‖b‖ < 1 / 2) (hR : b ≠ 0 → 10 ≤ glLength b) {w : S2}
    (h : p1nsHt w ≤ 999 / 1000) : b = 0 ∨ zyB b (t4kI b w) = 0 :=
  or_iff_not_imp_left.2 fun h0 => by
    by_contra h1
    have := p1ky_high' ⟨h0, hb⟩ (hR h0) h1
    rw [t4kI_invol ⟨h0, hb⟩] at this
    exact absurd this (not_lt.2 h)

lemma p1ky_lowP_mem (hR : b ≠ 0 → 10 ≤ glLength b) {z : S2} (h : p1nsHt z ≤ 999 / 1000) :
    z ∈ p1bxWp b := (p1ky_lowP hR h).imp_right fun e => by rw [e]; exact one_ne_zero

lemma p1ky_lowM_mem (hb : ‖b‖ < 1 / 2) (hR : b ≠ 0 → 10 ≤ glLength b) {w : S2}
    (h : p1nsHt w ≤ 999 / 1000) : w ∈ p1bxWm b :=
  (p1ky_lowM hb hR h).imp_right fun e => by rw [e]; exact zero_ne_one

lemma p1ky_congrP (hb : ‖b‖ < 1 / 2) (hR : b ≠ 0 → 10 ≤ glLength b) {z : S2} (hz : z ∈ p1bxWp b)
    (h1 : W (Sum.inl z) = W' (Sum.inl z) ∧ Φ (Sum.inl z) = Φ' (Sum.inl z))
    (h2 : ∀ w, 999 / 1000 < p1nsHt w → W (Sum.inr w) = W' (Sum.inr w) ∧
      Φ (Sum.inr w) = Φ' (Sum.inr w)) :
    p1bucPm b W z = p1bucPm b W' z ∧ p1bucPf b W Φ z = p1bucPf b W' Φ' z := by
  have k : b ≠ 0 → zyB b z ≠ 1 → _ := fun h0 _ =>
    h2 _ (p1ky_high' ⟨h0, hb⟩ (hR h0) (hz.resolve_left h0))
  exact ⟨p1buc6_mcongr hb h1.1 fun h0 h => (k h0 h).1, p1buc6_congr hb h1.1 h1.2 k⟩

lemma p1ky_congrM (hb : ‖b‖ < 1 / 2) (hR : b ≠ 0 → 10 ≤ glLength b) {w : S2} (hw : w ∈ p1bxWm b)
    (h1 : W (Sum.inr w) = W' (Sum.inr w) ∧ Φ (Sum.inr w) = Φ' (Sum.inr w))
    (h2 : ∀ z, 999 / 1000 < p1nsHt z → W (Sum.inl z) = W' (Sum.inl z) ∧
      Φ (Sum.inl z) = Φ' (Sum.inl z)) :
    p1bucMm b W w = p1bucMm b W' w ∧ p1bucMf b W Φ w = p1bucMf b W' Φ' w := by
  by_cases h0 : b = 0
  · exact ⟨by rw [p1buc6_Mm0 h0, p1buc6_Mm0 h0, h1.1],
      by rw [p1buc6_Mf0 h0, p1buc6_Mf0 h0]; exact h1.2⟩
  · have ha : b ∈ t4kΛ := ⟨h0, hb⟩
    have k := h2 _ (p1ky_high (hR h0) (hw.resolve_left h0))
    have e := t4kI_invol ha w
    have h3 : W (Sum.inr (t4kI b (t4kI b w))) = W' (Sum.inr (t4kI b (t4kI b w))) ∧
        Φ (Sum.inr (t4kI b (t4kI b w))) = Φ' (Sum.inr (t4kI b (t4kI b w))) := by rw [e]; exact h1
    refine ⟨?_, ?_⟩
    · rw [p1buc6_Mm1 h0, p1buc6_Mm1 h0, ← p1buc6_Pm1 h0, ← p1buc6_Pm1 h0]
      exact p1buc6_mcongr hb k.1 fun _ _ => h3.1
    · rw [p1buc6_Mf1 h0, p1buc6_Mf1 h0, p1ky_pull_apply, p1ky_pull_apply]
      exact congrArg (fun L : E2 →L[ℝ] E2 => L.comp (mfderiv 𝐈 𝐈 (t4kI b) w : E2 →L[ℝ] E2))
        (p1buc6_congr hb k.1 k.2 fun _ _ => h3)

lemma p1ky_Pf_zero' (hb : ‖b‖ < 1 / 2) (hR : b ≠ 0 → 10 ≤ glLength b) {z : S2} (hz : z ∈ p1bxWp b)
    (h1 : Φ (Sum.inl z) = 0) (h2 : ∀ w, 999 / 1000 < p1nsHt w → Φ (Sum.inr w) = 0) :
    p1bucPf b W Φ z = 0 :=
  p1ky_Pf_zero h1 fun h0 _ => h2 _ (p1ky_high' ⟨h0, hb⟩ (hR h0) (hz.resolve_left h0))

lemma p1ky_Mf_zero' (hb : ‖b‖ < 1 / 2) (hR : b ≠ 0 → 10 ≤ glLength b) {w : S2} (hw : w ∈ p1bxWm b)
    (h1 : Φ (Sum.inr w) = 0) (h2 : ∀ z, 999 / 1000 < p1nsHt z → Φ (Sum.inl z) = 0) :
    p1bucMf b W Φ w = 0 := by
  by_cases h0 : b = 0
  · rw [p1buc6_Mf0 h0]; exact h1
  · have e := t4kI_invol (⟨h0, hb⟩ : b ∈ t4kΛ) w
    have k : p1bucPf b W Φ (t4kI b w) = 0 := p1ky_Pf_zero
      (h2 _ (p1ky_high (hR h0) (hw.resolve_left h0))) fun _ _ => by rw [e]; exact h1
    rw [p1buc6_Mf1 h0, p1ky_pull_apply, k]
    exact ContinuousLinearMap.zero_comp _

end One

lemma p1ky_rot_eq {ξ ζ : Form E2 sphere3} {z : S2} (h : ξ (gwIso_R z) = ζ (gwIso_R z)) :
    p1byRot ξ z = p1byRot ζ z :=
  congrArg (fun L : E2 →L[ℝ] E2 => L.comp (mfderiv 𝐈 𝐈 gwIso_R z : E2 →L[ℝ] E2)) h

lemma p1ky_rot_zero {ξ : Form E2 sphere3} {z : S2} (h : ξ (gwIso_R z) = 0) : p1byRot ξ z = 0 :=
  (p1ky_rot_eq (ζ := 0) h).trans (ContinuousLinearMap.zero_comp _)

lemma p1ky_rot_back {ξ ζ : Form E2 sphere3} {w : S2}
    (h : p1byRot ξ (gwIso_R w) = p1byRot ζ (gwIso_R w)) : ξ w = ζ w := by
  have k := p1ky_rot_eq h
  rwa [p1byRot_rot, p1byRot_rot] at k

/-! ## 2. The charts of the nodes -/

section Nodes

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1) (x : (ntEuSc C) 0) {a : ℂ × ℂ} (L : P1kyLg a)

/-- The map `exp(η_x)` on the chain. -/
abbrev p1kyU (C : NTChart chain3 ntCentre3) (x : (ntEuSc C) 0) : chain3.X.S → S2 :=
  p1byU (ntKEta C x)

/-- The form of the fibre coordinate `F` along `exp(η_x)`. -/
abbrev p1kyL (C : NTChart chain3 ntCentre3) (x : (ntEuSc C) 0) (F : Form E2 chain3.X) :
    Form E2 chain3.X := p1bucL (ntKEta C x) F

local notation "ζ₁" => p1ccEt1 C (p1ccOA hσ 0 x)
local notation "ζ₂" => p1ccEt2 C (p1ccPB h1 x)
local notation "ζ₃" => p1bucEt3 C (p1bucOC h1 0 x)

lemma p1kyU_srcB (w : S2) : p1cgCmp (p1kyU C x) 1 w ∈ (φp).source := p1by_src_ghost _ (by decide) w
lemma p1kyU_srcC (w : S2) : p1cgCmp (p1kyU C x) 2 w ∈ (φp).source := p1by_src_ghost _ (by decide) w

/-! ### The maps -/

include L in
lemma p1ky_m1P {z : S2} (hz : z ∈ p1bxWp a.1) :
    p1bucPm a.1 (p1bxPre ζ₁) z = p1bucPm a.1 (p1cgW1 (p1kyU C x)) z :=
  (p1ky_congrP (Φ := 0) (Φ' := 0) L.half₁ L.len₁ hz ⟨(p1buc9_v1A hσ x 0 z).1, rfl⟩
    fun _ hw => ⟨(p1buc9_v1B hσ x 0 (by linarith)).1, rfl⟩).1

include L in
lemma p1ky_m1M {w : S2} (hw : w ∈ p1bxWm a.1) (hh : -1 / 2 ≤ p1nsHt w) :
    p1bucMm a.1 (p1bxPre ζ₁) w = p1bucMm a.1 (p1cgW1 (p1kyU C x)) w :=
  (p1ky_congrM (Φ := 0) (Φ' := 0) L.half₁ L.len₁ hw ⟨(p1buc9_v1B hσ x 0 hh).1, rfl⟩
    fun _ _ => ⟨(p1buc9_v1A hσ x 0 _).1, rfl⟩).1

include L in
lemma p1ky_m2P {z : S2} (hz : z ∈ p1bxWp a.2) (hh : 399 / 400 ≤ p1nsHt z) :
    p1bucPm a.2 (p1bxPre ζ₂) z = p1bucPm a.2 (p1cgW2 (p1kyU C x)) z :=
  (p1ky_congrP (Φ := 0) (Φ' := 0) L.half₂ L.len₂ hz ⟨(p1buc9_v2B h1 x 0 hh).1, rfl⟩
    fun w _ => ⟨(p1buc9_v2C x 0 _ (p1ccUx_PB_inr h1 x) w).1, rfl⟩).1

include L in
lemma p1ky_m2M {w : S2} (hw : w ∈ p1bxWm a.2) :
    p1bucMm a.2 (p1bxPre ζ₂) w = p1bucMm a.2 (p1cgW2 (p1kyU C x)) w :=
  (p1ky_congrM (Φ := 0) (Φ' := 0) L.half₂ L.len₂ hw
    ⟨(p1buc9_v2C x 0 _ (p1ccUx_PB_inr h1 x) w).1, rfl⟩
    fun _ h => ⟨(p1buc9_v2B h1 x 0 (by linarith)).1, rfl⟩).1

/-! ### From the chain to the nodes -/

variable {F Q : Form E2 chain3.X}

include L in
theorem p1ky_in1 (h : P1kyGl a (p1kyU C x) (p1kyL C x F) Q)
    (hF : ∀ w, p1nsHt w ≤ -1 / 4 → p1byCmp 1 F w = 0)
    (hQ : ∀ w, p1nsHt w ≤ -1 / 4 → p1byCmp 1 Q w = 0) :
    (∀ z ∈ p1bxWp a.1, p1bucPf a.1 (p1bxPre ζ₁) (p1bucOm ζ₁ (p1bucI1 F)) z = p1byCmp 0 Q z) ∧
      ∀ w ∈ p1bxWm a.1, p1bucMf a.1 (p1bxPre ζ₁) (p1bucOm ζ₁ (p1bucI1 F)) w = p1byCmp 1 Q w := by
  refine ⟨fun z hz => ?_, fun w hw => ?_⟩
  · rw [← h.A z hz]
    exact (p1ky_congrP L.half₁ L.len₁ hz (p1buc9_v1A hσ x F z)
      fun _ hw => p1buc9_v1B hσ x F (by linarith)).2
  · by_cases hh : -1 / 2 ≤ p1nsHt w
    · rw [← h.B₁ w hw hh]
      exact (p1ky_congrM L.half₁ L.len₁ hw (p1buc9_v1B hσ x F hh)
        fun z _ => p1buc9_v1A hσ x F z).2
    · have h4 : p1nsHt w ≤ -1 / 4 := by linarith
      rw [p1buc6_far' L.half₁ (p1bxPre_inr_source _ w)
        (p1ky_lowM L.half₁ L.len₁ (by linarith)), hQ w h4]
      change (p1bxKM _ w).comp (p1csTh1 w • p1byCmp 1 F w) = 0
      rw [hF w h4, smul_zero, ContinuousLinearMap.comp_zero]

include L in
theorem p1ky_in2 (h : P1kyGl a (p1kyU C x) (p1kyL C x F) Q)
    (hF : ∀ w, -(399 / 400) ≤ p1nsHt w → p1byCmp 1 F w = 0)
    (hQ : ∀ w, -(399 / 400) ≤ p1nsHt w → p1byCmp 1 Q w = 0) :
    (∀ z ∈ p1bxWp a.2, p1bucPf a.2 (p1bxPre ζ₂) (p1bucOm ζ₂ (p1bucI2 F)) z =
      p1byRot (p1byCmp 1 Q) z) ∧
      ∀ w ∈ p1bxWm a.2, p1bucMf a.2 (p1bxPre ζ₂) (p1bucOm ζ₂ (p1bucI2 F)) w = p1byCmp 2 Q w := by
  refine ⟨fun z hz => ?_, fun w hw => ?_⟩
  · by_cases hh : 399 / 400 ≤ p1nsHt z
    · rw [← h.B₂ z hz (by linarith)]
      exact (p1ky_congrP L.half₂ L.len₂ hz (p1buc9_v2B h1 x F hh)
        fun w _ => p1buc9_v2C x F _ (p1ccUx_PB_inr h1 x) w).2
    · have h4 : -(399 / 400) ≤ p1nsHt (gwIso_R z) := by rw [p1bv_ht_R]; linarith
      rw [p1buc6_far (p1ky_lowP L.len₂ (by linarith)), p1ky_rot_zero (hQ _ h4)]
      change (p1bu1M _ z).comp (p1bu1Chi3 z • (p1bxFr z).comp
        (p1csTh1 z • p1byRot (p1byCmp 1 F) z)) = 0
      rw [p1ky_rot_zero (hF _ h4), smul_zero, ContinuousLinearMap.comp_zero, smul_zero,
        ContinuousLinearMap.comp_zero]
  · rw [← h.C w hw]
    exact (p1ky_congrM L.half₂ L.len₂ hw (p1buc9_v2C x F _ (p1ccUx_PB_inr h1 x) w)
      fun z hz => p1buc9_v2B h1 x F (by linarith)).2

include L in
/-- In between, for any `y` with the same map as `x` there. -/
theorem p1ky_in3 (y : (ntEuSc C) 0) (hy : ∀ w, |p1nsHt w| ≤ 999 / 1000 →
      p1cgCmp (p1kyU C y) 1 w = p1cgCmp (p1kyU C x) 1 w)
    (h : P1kyGl a (p1kyU C x) (p1kyL C x F) Q) (hC : ∀ w : S2, p1byCmp 2 F w = 0)
    (hF : ∀ w, 1 / 4 ≤ p1nsHt w ∨ p1nsHt w ≤ -(999 / 1000) → p1byCmp 1 F w = 0)
    (hQ : ∀ w, 1 / 4 ≤ p1nsHt w ∨ p1nsHt w ≤ -(999 / 1000) → p1byCmp 1 Q w = 0) :
    (∀ z, p1bucOm (p1bucEt3 C (p1bucOC h1 0 y)) (p1bucI3 F) (Sum.inl z) = 0) ∧
      ∀ z, p1bucOm (p1bucEt3 C (p1bucOC h1 0 y)) (p1bucI3 F) (Sum.inr z) =
        p1byRot (p1byCmp 1 Q) z := by
  refine ⟨fun z => ?_, fun z => ?_⟩
  · change (p1bu1M _ z).comp (p1bu1Chi3 z • (p1bxFr z).comp (p1byCmp 2 F z)) = 0
    rw [hC, ContinuousLinearMap.comp_zero, smul_zero, ContinuousLinearMap.comp_zero]
  · by_cases hh : 1 / 4 ≤ p1nsHt (gwIso_R z) ∨ p1nsHt (gwIso_R z) ≤ -(999 / 1000)
    · rw [p1ky_rot_zero (hQ _ hh)]
      change (p1bxKM _ z).comp (p1csTh1 z • p1byRot (p1byCmp 1 F) z) = 0
      rw [p1ky_rot_zero (hF _ hh), smul_zero, ContinuousLinearMap.comp_zero]
    · obtain ⟨k1, k2⟩ := not_or.1 hh
      have k3 := p1bv_ht_R z
      have k4 : -1 / 2 ≤ p1nsHt z := by linarith
      have k5 : p1nsHt z ≤ 999 / 1000 := by linarith
      rw [← h.B₂ z (p1ky_lowP_mem L.len₂ k5) k4, p1buc6_far (p1ky_lowP L.len₂ k5),
        (p1buc9_v3 h1 y F k4).2]
      refine p1ky_rot_eq ?_
      change (p1byLg _ _).comp (p1byCmp 1 F (gwIso_R z)) =
        (p1byLg _ _).comp (p1byCmp 1 F (gwIso_R z))
      rw [p1buc9_Lgh y (by decide), p1buc9_Lgh x (by decide)]
      exact congrArg (fun p => (p1bxFr p).comp (p1byCmp 1 F (gwIso_R z)))
        (hy _ (abs_le.2 ⟨by linarith, by linarith⟩))

/-! ### From the nodes to the chain -/

variable {μ : Form E2 twoSpheres} {R : Form E2 chain3.X}

lemma p1ky_KM_inj {η : Section E2 twoSpheres} {w : S2} {T : E2 →L[ℝ] E2}
    (h : (p1bxKM η w).comp T = 0) : T = 0 := by
  rw [← p1buc6_To_KM η w T, h, ContinuousLinearMap.comp_zero]

lemma p1ky_O1_id {w : S2} (hw : -1 / 2 ≤ p1nsHt w) :
    p1bucI1 (p1bucO1 μ) (Sum.inr w) = μ (Sum.inr w) := by
  change p1csTh1 w • p1csTh1 w • μ (Sum.inr w) = _
  rw [p1csTh1_one hw, one_smul, one_smul]

include L in
theorem p1ky_out1
    (hP : ∀ z ∈ p1bxWp a.1, p1bucPf a.1 (p1bxPre ζ₁) (p1bucOm ζ₁ μ) z = p1byCmp 0 R z)
    (hM : ∀ w ∈ p1bxWm a.1, p1bucMf a.1 (p1bxPre ζ₁) (p1bucOm ζ₁ μ) w = p1byCmp 1 R w)
    (hR : ∀ w, p1nsHt w ≤ -1 / 4 → p1byCmp 1 R w = 0)
    (hRC : ∀ w ∈ p1bxWm a.2, p1byCmp 2 R w = 0) :
    P1kyGl a (p1kyU C x) (p1kyL C x (p1bucO1 μ)) R := by
  have vA : ∀ z : S2, p1bucOm ζ₁ μ (Sum.inl z) =
      p1byPull0 (p1kyL C x (p1bucO1 μ)) (Sum.inl z) := fun z =>
    (p1buc9_v1A hσ x (p1bucO1 μ) z).2
  have vB : ∀ w : S2, -1 / 2 ≤ p1nsHt w → p1bucOm ζ₁ μ (Sum.inr w) =
      p1byPull0 (p1kyL C x (p1bucO1 μ)) (Sum.inr w) := fun w hw => by
    rw [← (p1buc9_v1B hσ x (p1bucO1 μ) hw).2]
    exact congrArg (fun T : E2 →L[ℝ] E2 => (p1bxKM ζ₁ w).comp T) (p1ky_O1_id hw).symm
  -- the values on `B` far from the first node
  have key : ∀ w : S2, p1nsHt w ≤ 1 / 2 → p1byCmp 1 (p1kyL C x (p1bucO1 μ)) w = p1byCmp 1 R w :=
    fun w hw => by
      have h2 : p1nsHt w ≤ 999 / 1000 := by linarith
      have e := hM w (p1ky_lowM_mem L.half₁ L.len₁ h2)
      rw [p1buc6_far' L.half₁ (p1bxPre_inr_source _ w) (p1ky_lowM L.half₁ L.len₁ h2)] at e
      by_cases hh : -1 / 2 ≤ p1nsHt w
      · rw [← e]; exact (vB w hh).symm
      · have h0 := hR w (by linarith)
        rw [h0] at e ⊢
        have e2 : μ (Sum.inr w) = 0 := p1ky_KM_inj e
        change (p1byLg _ _).comp (p1csTh1 w • μ (Sum.inr w)) = 0
        rw [e2, smul_zero, ContinuousLinearMap.comp_zero]
  have hC : ∀ w : S2, p1byCmp 2 (p1kyL C x (p1bucO1 μ)) w = 0 := fun w =>
    ContinuousLinearMap.comp_zero _
  have hB0 : ∀ z : S2, 1 / 4 ≤ p1nsHt z → p1byRot (p1byCmp 1 (p1kyL C x (p1bucO1 μ))) z = 0 :=
    fun z hz => p1ky_rot_zero (by
      have k := p1bv_ht_R z
      rw [key _ (by linarith)]; exact hR _ (by linarith))
  refine ⟨fun z hz => ?_, fun w hw hh => ?_, fun z hz hh => ?_, fun w hw => ?_⟩
  · rw [← hP z hz]
    exact ((p1ky_congrP L.half₁ L.len₁ hz ⟨(p1buc9_v1A hσ x 0 z).1, vA z⟩
      fun w hw => ⟨(p1buc9_v1B hσ x 0 (by linarith)).1, vB w (by linarith)⟩).2).symm
  · rw [← hM w hw]
    exact ((p1ky_congrM L.half₁ L.len₁ hw ⟨(p1buc9_v1B hσ x 0 hh).1, vB w hh⟩
      fun z _ => ⟨(p1buc9_v1A hσ x 0 z).1, vA z⟩).2).symm
  · have k := p1bv_ht_R z
    by_cases h4 : 1 / 4 ≤ p1nsHt z
    · rw [p1ky_rot_zero (hR _ (by linarith))]
      exact p1ky_Pf_zero' L.half₂ L.len₂ hz (hB0 z h4) fun w _ => hC w
    · rw [p1buc6_far (p1ky_lowP L.len₂ (by linarith))]
      exact p1ky_rot_eq (key _ (by linarith))
  · rw [hRC w hw]
    exact p1ky_Mf_zero' L.half₂ L.len₂ hw (hC w) fun z hz => hB0 z (by linarith)

lemma p1ky_M_inj (η : Section E2 twoSpheres) {z : S2} {T : E2 →L[ℝ] E2}
    (h : (p1bu1M η z).comp T = 0) : T = 0 := by
  have k := congrArg (fun K : E2 →L[ℝ] E2 => (Ring.inverse (p1bu1M η z)).comp K) h
  rw [← ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_zero] at k
  exact ((congrArg (fun K : E2 →L[ℝ] E2 => K.comp T)
    (Ring.inverse_mul_cancel _ (p1bu1_hU η z))).trans (ContinuousLinearMap.id_comp _)).symm.trans k

lemma p1ky_FrTo {z : S2} (hz : 1 / 2 ≤ p1nsHt z) (T : E2 →L[ℝ] E2) :
    (p1bxFr z).comp ((p1bxTo z).comp T) = T :=
  (ContinuousLinearMap.comp_assoc _ _ _).symm.trans ((congrArg (fun K : E2 →L[ℝ] E2 => K.comp T)
    (p1bxFr_To (p1bu1_source hz))).trans (ContinuousLinearMap.id_comp _))

lemma p1ky_I2_inl (F : Form E2 chain3.X) {z : S2} (hz : 399 / 400 ≤ p1nsHt z) :
    p1bucI2 F (Sum.inl z) = (p1bxFr z).comp (p1byRot (p1byCmp 1 F) z) := by
  have h3 : p1bu1Chi3 z = 1 := p1nsCut_eq_one (by norm_num) (by linarith)
  have h5 : p1csTh1 z = 1 := p1csTh1_one (by linarith)
  change p1bu1Chi3 z • (p1bxFr z).comp (p1csTh1 z • p1byRot (p1byCmp 1 F) z) = _
  rw [h3, h5, one_smul, one_smul]

lemma p1ky_O2_rot (μ : Form E2 twoSpheres) (z : S2) :
    p1byRot (p1byCmp 1 (p1bucO2 μ)) z = p1csTh1 z • p1byL (p1bvQf μ) z :=
  congrFun (p1byRot_rot (zwM p1csTh1 (p1byL (p1bvQf μ)))) z

lemma p1ky_Q_inl (μ : Form E2 twoSpheres) (z : S2) :
    p1byL (p1bvQf μ) z = p1bu1Chi z • (p1bxTo z).comp (μ (Sum.inl z)) := rfl

lemma p1ky_O2_id {z : S2} (hz : 399 / 400 ≤ p1nsHt z) :
    p1bucI2 (p1bucO2 μ) (Sum.inl z) = μ (Sum.inl z) := by
  have h4 : p1bu1Chi z = 1 := p1nsCut_eq_one (by norm_num) (by linarith)
  have h5 : p1csTh1 z = 1 := p1csTh1_one (by linarith)
  have e : p1byRot (p1byCmp 1 (p1bucO2 μ)) z = (p1bxTo z).comp (μ (Sum.inl z)) := by
    rw [p1ky_O2_rot, h5, p1ky_Q_inl, h4]
    exact (one_smul ℝ _).trans (one_smul ℝ _)
  exact (p1ky_I2_inl _ hz).trans ((congrArg (fun T : E2 →L[ℝ] E2 => (p1bxFr z).comp T) e).trans
    (p1ky_FrTo (by linarith) _))

lemma p1ky_O2_inr (μ : Form E2 twoSpheres) (w : S2) :
    p1bucI2 (p1bucO2 μ) (Sum.inr w) = μ (Sum.inr w) := rfl

lemma p1ky_O2_zero {w : S2} (h : μ (Sum.inl (gwIso_R w)) = 0) : p1byCmp 1 (p1bucO2 μ) w = 0 := by
  have e : p1byRot (p1byCmp 1 (p1bucO2 μ)) (gwIso_R w) = 0 := by
    rw [p1ky_O2_rot, p1ky_Q_inl, h, ContinuousLinearMap.comp_zero]
    exact (congrArg (fun T : E2 →L[ℝ] E2 => p1csTh1 (gwIso_R w) • T) (smul_zero _)).trans
      (smul_zero _)
  exact p1ky_rot_back (ζ := 0) (e.trans (p1ky_rot_zero rfl).symm)

lemma p1ky_L_zero {v : Fin (chain3.k + 1)} {F : Form E2 chain3.X} {w : S2}
    (h : p1byCmp v F w = 0) : p1byCmp v (p1kyL C x F) w = 0 := by
  rw [p1buc8_L, h]; exact ContinuousLinearMap.comp_zero _

include L in
theorem p1ky_out2
    (hP : ∀ z ∈ p1bxWp a.2, p1bucPf a.2 (p1bxPre ζ₂) (p1bucOm ζ₂ μ) z = p1byRot (p1byCmp 1 R) z)
    (hM : ∀ w ∈ p1bxWm a.2, p1bucMf a.2 (p1bxPre ζ₂) (p1bucOm ζ₂ μ) w = p1byCmp 2 R w)
    (hR : ∀ w, -(399 / 400) ≤ p1nsHt w → p1byCmp 1 R w = 0)
    (hRA : ∀ z ∈ p1bxWp a.1, p1byCmp 0 R z = 0) :
    P1kyGl a (p1kyU C x) (p1kyL C x (p1bucO2 μ)) R := by
  have vC : ∀ w : S2, p1bucOm ζ₂ μ (Sum.inr w) =
      p1byPull1 (p1kyL C x (p1bucO2 μ)) (Sum.inr w) := fun w => by
    rw [← (p1buc9_v2C x (p1bucO2 μ) _ (p1ccUx_PB_inr h1 x) w).2]
    exact congrArg (fun T : E2 →L[ℝ] E2 => (p1bxKM ζ₂ w).comp T) (p1ky_O2_inr μ w).symm
  have vB : ∀ z : S2, 399 / 400 ≤ p1nsHt z → p1bucOm ζ₂ μ (Sum.inl z) =
      p1byPull1 (p1kyL C x (p1bucO2 μ)) (Sum.inl z) := fun z hz => by
    rw [← (p1buc9_v2B h1 x (p1bucO2 μ) hz).2]
    exact congrArg (fun T : E2 →L[ℝ] E2 => (p1bu1M ζ₂ z).comp T) (p1ky_O2_id hz).symm
  -- the form vanishes on `B` away from the second node
  have key : ∀ w : S2, -(399 / 400) ≤ p1nsHt w → p1byCmp 1 (p1kyL C x (p1bucO2 μ)) w = 0 :=
    fun w hw => by
      have k := p1bv_ht_R w
      have h2 : p1nsHt (gwIso_R w) ≤ 999 / 1000 := by linarith
      have e := hP _ (p1ky_lowP_mem L.len₂ h2)
      rw [p1buc6_far (p1ky_lowP L.len₂ h2), p1ky_rot_zero (by rw [gwIso_R_R]; exact hR w hw)] at e
      have e2 : μ (Sum.inl (gwIso_R w)) = 0 := p1ky_M_inj _ e
      exact p1ky_L_zero x (p1ky_O2_zero e2)
  have hA : ∀ w : S2, p1byCmp 0 (p1kyL C x (p1bucO2 μ)) w = 0 := fun w =>
    p1ky_L_zero x rfl
  refine ⟨fun z hz => ?_, fun w hw hh => ?_, fun z hz hh => ?_, fun w hw => ?_⟩
  · rw [hRA z hz]
    exact p1ky_Pf_zero' L.half₁ L.len₁ hz (hA z) fun w hw => key w (by linarith)
  · rw [hR w (by linarith)]
    exact p1ky_Mf_zero' L.half₁ L.len₁ hw (key w (by linarith)) fun z _ => hA z
  · by_cases h4 : 399 / 400 ≤ p1nsHt z
    · rw [← hP z hz]
      exact ((p1ky_congrP L.half₂ L.len₂ hz ⟨(p1buc9_v2B h1 x 0 h4).1, vB z h4⟩
        fun w _ => ⟨(p1buc9_v2C x 0 _ (p1ccUx_PB_inr h1 x) w).1, vC w⟩).2).symm
    · have k := p1bv_ht_R z
      rw [p1buc6_far (p1ky_lowP L.len₂ (by linarith)), p1ky_rot_zero (hR _ (by linarith))]
      exact p1ky_rot_zero (key _ (by linarith))
  · rw [← hM w hw]
    exact ((p1ky_congrM L.half₂ L.len₂ hw ⟨(p1buc9_v2C x 0 _ (p1ccUx_PB_inr h1 x) w).1, vC w⟩
      fun z hz => ⟨(p1buc9_v2B h1 x 0 (by linarith)).1, vB z (by linarith)⟩).2).symm

include L in
/-- In between, for any `y` with the same map as `x` there. -/
theorem p1ky_out3 (y : (ntEuSc C) 0) (hy : ∀ w, |p1nsHt w| ≤ 999 / 1000 →
      p1cgCmp (p1kyU C y) 1 w = p1cgCmp (p1kyU C x) 1 w)
    (hP : ∀ z, p1bucOm (p1bucEt3 C (p1bucOC h1 0 y)) μ (Sum.inl z) = 0)
    (hM : ∀ z, p1bucOm (p1bucEt3 C (p1bucOC h1 0 y)) μ (Sum.inr z) = p1byRot (p1byCmp 1 R) z)
    (hR : ∀ w, 1 / 4 ≤ p1nsHt w ∨ p1nsHt w ≤ -(999 / 1000) → p1byCmp 1 R w = 0)
    (hRA : ∀ z ∈ p1bxWp a.1, p1byCmp 0 R z = 0) (hRC : ∀ w ∈ p1bxWm a.2, p1byCmp 2 R w = 0) :
    P1kyGl a (p1kyU C x) (p1kyL C x (p1bucO3 μ)) R := by
  have eB : ∀ w : S2, p1byCmp 1 (p1bucO3 μ) w =
      p1byRot (zwM p1csTh1 fun z => μ (Sum.inr z)) w := fun _ => rfl
  have key : ∀ w : S2, p1byCmp 1 (p1kyL C x (p1bucO3 μ)) w = p1byCmp 1 R w := fun w => by
    have k := p1bv_ht_R w
    have e := hM (gwIso_R w)
    change (p1byLg _ _).comp (p1byCmp 1 (p1bucO3 μ) w) = _
    by_cases hh : 1 / 4 ≤ p1nsHt w ∨ p1nsHt w ≤ -(999 / 1000)
    · rw [p1ky_rot_zero (by rw [gwIso_R_R]; exact hR w hh)] at e
      have e2 : μ (Sum.inr (gwIso_R w)) = 0 := p1ky_KM_inj e
      have e3 : p1byCmp 1 (p1bucO3 μ) w = 0 := p1ky_rot_zero (by
        change p1csTh1 _ • μ (Sum.inr (gwIso_R w)) = 0
        rw [e2, smul_zero])
      rw [e3, hR w hh, ContinuousLinearMap.comp_zero]
    · obtain ⟨k1, k2⟩ := not_or.1 hh
      have hz : -1 / 2 ≤ p1nsHt (gwIso_R w) := by linarith
      have e1 : p1bucOm (p1bucEt3 C (p1bucOC h1 0 y)) (p1bucI3 (p1bucO3 μ)) (Sum.inr (gwIso_R w)) =
          p1bucOm (p1bucEt3 C (p1bucOC h1 0 y)) μ (Sum.inr (gwIso_R w)) := by
        refine congrArg (fun T : E2 →L[ℝ] E2 =>
          (p1bxKM (p1bucEt3 C (p1bucOC h1 0 y)) (gwIso_R w)).comp T) ?_
        have e : p1byRot (p1byCmp 1 (p1bucO3 μ)) (gwIso_R w) =
            p1csTh1 (gwIso_R w) • μ (Sum.inr (gwIso_R w)) :=
          congrFun (p1byRot_rot (zwM p1csTh1 fun z => μ (Sum.inr z))) (gwIso_R w)
        change p1csTh1 _ • p1byRot (p1byCmp 1 (p1bucO3 μ)) (gwIso_R w) = _
        rw [e, p1csTh1_one hz, one_smul, one_smul]
      rw [← e1, (p1buc9_v3 h1 y (p1bucO3 μ) hz).2] at e
      rw [← p1ky_rot_back e]
      change _ = (p1byLg _ _).comp (p1byCmp 1 (p1bucO3 μ) w)
      rw [p1buc9_Lgh y (by decide), p1buc9_Lgh x (by decide)]
      exact congrArg (fun p => (p1bxFr p).comp (p1byCmp 1 (p1bucO3 μ) w))
        (hy _ (abs_le.2 ⟨by linarith, by linarith⟩)).symm
  have hA : ∀ w : S2, p1byCmp 0 (p1kyL C x (p1bucO3 μ)) w = 0 := fun w =>
    ContinuousLinearMap.comp_zero _
  have hC : ∀ w : S2, p1byCmp 2 (p1kyL C x (p1bucO3 μ)) w = 0 := fun w => by
    have e2 : μ (Sum.inl w) = 0 := p1ky_M_inj _ (hP w)
    change (p1byLg _ _).comp (p1bu1Chi w • (p1bxTo w).comp (μ (Sum.inl w))) = 0
    rw [e2, ContinuousLinearMap.comp_zero, smul_zero, ContinuousLinearMap.comp_zero]
  refine ⟨fun z hz => ?_, fun w hw hh => ?_, fun z hz hh => ?_, fun w hw => ?_⟩
  · rw [hRA z hz]
    exact p1ky_Pf_zero' L.half₁ L.len₁ hz (hA z) fun w hw => (key w).trans
      (hR w (Or.inl (by linarith)))
  · by_cases h2 : p1nsHt w ≤ 999 / 1000
    · rw [p1buc6_far' L.half₁ (p1kyU_srcB x w) (p1ky_lowM L.half₁ L.len₁ h2)]
      exact key w
    · rw [hR w (Or.inl (by linarith))]
      exact p1ky_Mf_zero' L.half₁ L.len₁ hw ((key w).trans (hR w (Or.inl (by linarith))))
        fun z _ => hA z
  · by_cases h2 : p1nsHt z ≤ 999 / 1000
    · rw [p1buc6_far (p1ky_lowP L.len₂ h2)]
      exact p1ky_rot_eq (key _)
    · have k := p1bv_ht_R z
      have h3 := hR (gwIso_R z) (Or.inr (by linarith))
      rw [p1ky_rot_zero h3]
      exact p1ky_Pf_zero' L.half₂ L.len₂ hz (p1ky_rot_zero ((key _).trans h3)) fun w _ => hC w
  · rw [hRC w hw]
    exact p1ky_Mf_zero' L.half₂ L.len₂ hw (hC w) fun z hz => p1ky_rot_zero ((key _).trans
      (hR _ (Or.inr (by rw [p1bv_ht_R]; linarith))))

end Nodes

end GWMemoir
