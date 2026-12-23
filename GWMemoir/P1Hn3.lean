import GWMemoir.P1Hn2
import GWMemoir.P1BunX18

/-!
# The far part and the neck part together, for a target map depending on the point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52), Theorem 2.57 (pp. 57–58) and Theorem 5.1 (pp. 135–147).

The relations of `GWMemoir.P1BunX16` for a change of the target which depends on the point: `g⁺_z`
on the first sphere and `g⁻_w` on the second, equal to one automorphism `g` near the node.  The
neck part `ν = θ Γ R^±` is the one for `g`; the far parts carry `dg^±` at the point.

* `p1hnGP`, `p1hnGM`: the two families on the target, from a family on the first sphere and one on
  the second;
* `P1hnMix`: the relations between the data; `p1hnF'`: the pair over the target;
* **`p1hn3_left`**, **`p1hn3_right`**: its values on the two spheres;
* **`p1hn3_zero`**: over a map with a node, `M' F'₁ = R⁺` and `K' F'₂ = R⁻`;
* **`p1hn3_ne`**: over a glued map, `H' F' = R⁺`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The families on the target -/

section Eff

open Classical in
/-- **The change of the target on the first sphere** with gluing parameter `b`: `G₁` where the
weight of the first sphere is `1`, and `G₂` at the partner point elsewhere. -/
def p1hnGP (b : ℂ) (G₁ G₂ : S2 → HolAutS2) (z : S2) : HolAutS2 :=
  if b = 0 ∨ zyB b z = 1 then G₁ z else G₂ (t4kI b z)

open Classical in
/-- The change of the target on the second sphere. -/
def p1hnGM (b : ℂ) (G₁ G₂ : S2 → HolAutS2) (w : S2) : HolAutS2 :=
  if b = 0 then G₂ w else p1hnGP b G₁ G₂ (t4kI b w)

variable {b : ℂ} {G₁ G₂ : S2 → HolAutS2}

lemma p1hnGP_far {z : S2} (h : b = 0 ∨ zyB b z = 1) : p1hnGP b G₁ G₂ z = G₁ z := if_pos h

lemma p1hnGM_ne (hb : b ≠ 0) (w : S2) : p1hnGM b G₁ G₂ w = p1hnGP b G₁ G₂ (t4kI b w) := if_neg hb

lemma p1hnGM_far (hb : ‖b‖ < 1 / 2) {w : S2} (h : b = 0 ∨ zyB b (t4kI b w) ≠ 1) :
    p1hnGM b G₁ G₂ w = G₂ w := by
  by_cases h0 : b = 0
  · exact if_pos h0
  · rw [p1hnGM_ne h0, p1hnGP, if_neg (not_or.2 ⟨h0, h.resolve_left h0⟩),
      t4kI_invol (p1bx11_mem hb h0)]

/-- One automorphism. -/
lemma p1hnGP_const (g : HolAutS2) (z : S2) : p1hnGP b (fun _ => g) (fun _ => g) z = g := by
  unfold p1hnGP; split_ifs <;> rfl

lemma p1hnGM_const (g : HolAutS2) (w : S2) : p1hnGM b (fun _ => g) (fun _ => g) w = g := by
  unfold p1hnGM; split_ifs
  · rfl
  · exact p1hnGP_const g _

/-- **Near the node** the family on the first sphere is `g`, if `G₁`, `G₂` are `g` above the height
`H(S₀)` and `b` is small. -/
lemma p1hnGP_near (hb : ‖b‖ < 1 / 2) {g : HolAutS2} {S₀ : ℝ} (h1 : ∀ z, p1nnHs S₀ < p1nsHt z →
      G₁ z = g) (h2 : ∀ z, p1nnHs S₀ < p1nsHt z → G₂ z = g)
    (hs : b ≠ 0 → ∀ w, p1nsHt w ≤ p1nnHs S₀ → zyB b (t4kI b w) = 0) {z : S2}
    (hz : z ∈ p1bxWp b) (h : p1nnHs S₀ < p1nsHt z) : p1hnGP b G₁ G₂ z = g := by
  by_cases hc : b = 0 ∨ zyB b z = 1
  · rw [p1hnGP_far hc]; exact h1 z h
  · have h0 : b ≠ 0 := fun e => hc (Or.inl e)
    rw [p1hnGP, if_neg hc]
    refine h2 _ (not_le.1 fun hle => hz.resolve_left h0 ?_)
    have := hs h0 _ hle
    rwa [t4kI_invol (p1bx11_mem hb h0)] at this

lemma p1hnGM_near (hb : ‖b‖ < 1 / 2) {g : HolAutS2} {S₀ : ℝ}
    (h2 : ∀ z, p1nnHs S₀ < p1nsHt z → G₂ z = g) {w : S2} (hw : w ∈ p1bxWm b)
    (h : p1nnHs S₀ < p1nsHt w) : p1hnGM b G₁ G₂ w = g := by
  rw [p1hnGM_far hb hw]; exact h2 w h

end Eff

/-! ## 2. The relations -/

/-- **The relations** between the source `(b, η)`, the target `(b', η')`, the maps `D`, `C`, `g`,
`g^±`, the cut-off `θ = p1bxTh S` and the fixed parameter `c`. -/
structure P1hnMix (gP gM : S2 → HolAutS2) (g : HolAutS2) (D C : S2D) (b b' c : ℂ)
    (η η' : Section E2 twoSpheres)
    (S : ℝ) : Prop where
  one_le : 1 ≤ S
  lt : ‖b‖ < 1 / 2
  lt' : ‖b'‖ < 1 / 2
  mem : c ∈ t4kΛ
  zero : b' = 0 ↔ b = 0
  relP : ∀ z ∈ p1bxWp b', p1bxMP b' η' z = (gP z).φ (p1bxMP b η (D z))
  relM : ∀ w ∈ p1bxWm b', p1bxMM b' η' w = (gM w).φ (p1bxMM b η (C w))
  conj : b ≠ 0 → ∀ w, C w = t4kI b (D (t4kI b' w))
  gconj : b' ≠ 0 → ∀ w, gM w = gP (t4kI b' w)
  nearP : ∀ z ∈ p1bxWp b', p1bxTh S z ≠ 0 → gP z = g
  nearM : ∀ w ∈ p1bxWm b', p1bxTh S w ≠ 0 → gM w = g
  farP : ∀ z, p1bxTh S z ≠ 1 → zyB c z = 1 ∧ zyB c (D z) = 1 ∧ (b = 0 ∨ zyB b (D z) = 1) ∧
    (b' = 0 ∨ zyB b' z = 1)
  farM : ∀ w, p1bxTh S w ≠ 1 → zyB c (t4kI c w) = 0 ∧ zyB c (t4kI c (C w)) = 0 ∧
    (b = 0 ∨ zyB b (t4kI b (C w)) = 0) ∧ (b' = 0 ∨ zyB b' (t4kI b' w) = 0)

section Mix

variable {gP gM : S2 → HolAutS2} {g : HolAutS2} {D C : S2D} {b b' c : ℂ}
    {η η' : Section E2 twoSpheres} {S : ℝ}
  (M : P1hnMix gP gM g D C b b' c η η' S) (F : Form E2 twoSpheres)

/-- The far form of the first sphere. -/
def p1hnG1 (gP : S2 → HolAutS2) (D : S2D) (hc : c ∈ t4kΛ) (η : Section E2 twoSpheres) (S : ℝ)
    (F : Form E2 twoSpheres) : Form E2 sphere3 :=
  p1hn8G hc η gP (fun z => 1 - p1bxTh S z) D F

/-- The far form of the second sphere, read on the first sphere. -/
def p1hnG2 (gM : S2 → HolAutS2) (C : S2D) (hc : c ∈ t4kΛ) (η : Section E2 twoSpheres) (S : ℝ)
    (F : Form E2 twoSpheres) : Form E2 sphere3 :=
  p1hn8G hc η (fun z => gM (t4kI c z)) (fun z => 1 - p1bxTh S (t4kI c z)) (p1bxHat c C) F

/-- **The pair over the target.** -/
def p1hnF' (gP gM : S2 → HolAutS2) (D C : S2D) (hc : c ∈ t4kΛ) (η η' : Section E2 twoSpheres)
    (S : ℝ)
    (F ν : Form E2 twoSpheres) : Form E2 twoSpheres :=
  (p1bu1TrN hc η' (p1bu1_hU η')).B (p1hnG1 gP D hc η S F) +
    (p1bu1TrN hc η' (p1bu1_hU η')).B (p1hnG2 gM C hc η S F) + p1bvUf ν

include M

/-- `G₁ = (1 - θ) R⁺`. -/
lemma p1hn3_G1 (z : S2) : p1hnG1 gP D M.mem η S F z =
    (1 - p1bxTh S z) • p1hnOmP gP D b η F z := by
  by_cases h : p1bxTh S z = 1
  · refine ContinuousLinearMap.ext fun v => ?_
    change ((1 - p1bxTh S z) • _ : E2) = ((1 - p1bxTh S z) • _ : E2)
    rw [h, sub_self, zero_smul, zero_smul]
  · obtain ⟨-, h2, h3, -⟩ := M.farP z h
    refine ContinuousLinearMap.ext fun v => ?_
    change (1 - p1bxTh S z) • (gP z).d (p1bu1G c η (D z)) ((p1bu1TrN M.mem η (p1bu1_hU η)).H F (D z)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D z v)) =
      (1 - p1bxTh S z) • (gP z).d (p1bxMP b η (D z)) (p1bxWP b η F (D z)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D z v))
    rw [p1bx10_G_one η h2, p1bx10_H_one M.mem η h2 F, p1bx11_MP_far η h3,
      p1bx11_WP_far η M.lt h3 F]

/-- `I_c^* G₂ = (1 - θ) R⁻`. -/
lemma p1hn3_G2 (w : S2) : zwPull (t4kI c) (p1hnG2 gM C M.mem η S F) w =
    (1 - p1bxTh S w) • p1hnOmM gM C b η F w := by
  have hI : t4kI c (t4kI c w) = w := t4kI_invol M.mem w
  have e0 : zwPull (t4kI c) (p1hnG2 gM C M.mem η S F) w =
      ((1 - p1bxTh S (t4kI c (t4kI c w))) • (gM (t4kI c (t4kI c w))).d (p1bu1G c η (p1bxHat c C
          (t4kI c w)))).comp
        (zwPull (t4kI c) (zwPull (p1bxHat c C) ((p1bu1TrN M.mem η (p1bu1_hU η)).H F)) w) :=
    ContinuousLinearMap.ext fun v => rfl
  have e1 : p1bxHat c C (t4kI c w) = t4kI c (C w) := by
    change t4kI c (C (t4kI c (t4kI c w))) = _; rw [hI]
  have e2 : zwPull (t4kI c) (zwPull (p1bxHat c C) ((p1bu1TrN M.mem η (p1bu1_hU η)).H F)) =
      zwPull C (zwPull (t4kI c) ((p1bu1TrN M.mem η (p1bu1_hU η)).H F)) := by
    rw [p1bxHat, zwPull_trans, zwPull_trans, zwPull_I_I M.mem]
  rw [e0, e1, e2, hI]
  by_cases h : p1bxTh S w = 1
  · refine ContinuousLinearMap.ext fun v => ?_
    change ((1 - p1bxTh S w) • _ : E2) = ((1 - p1bxTh S w) • _ : E2)
    rw [h, sub_self, zero_smul, zero_smul]
  · obtain ⟨-, h2, h3, -⟩ := M.farM w h
    refine ContinuousLinearMap.ext fun v => ?_
    change (1 - p1bxTh S w) • (gM w).d (p1bu1G c η (t4kI c (C w)))
        (zwPull (t4kI c) ((p1bu1TrN M.mem η (p1bu1_hU η)).H F) (C w)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) C w v)) =
      (1 - p1bxTh S w) • (gM w).d (p1bxMM b η (C w)) (p1bxWM b η F (C w)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) C w v))
    rw [p1bx10_G_zero M.mem η h2, p1bx10_H_zero M.mem η h2 F, p1bx11_MM_far η M.lt h3,
      p1bx11_WM_far η M.lt h3 F]

lemma p1hn3_G1_zero {z : S2} (h : p1bxTh S z = 1) : p1hnG1 gP D M.mem η S F z = 0 := by
  rw [p1hn3_G1 M F, h, sub_self, zero_smul]

lemma p1hn3_G2_zero {z : S2} (h : p1bxTh S (t4kI c z) = 1) :
    p1hnG2 gM C M.mem η S F z = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  change ((1 - p1bxTh S (t4kI c z)) • _ : E2) = 0
  rw [h, sub_self, zero_smul]

/-- The two far pairs have disjoint supports: the first sphere. -/
lemma p1hn3_B2_inl (z : S2) :
    (p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1hnG2 gM C M.mem η S F) (Sum.inl z) = 0 := by
  by_cases h : p1bxTh S (t4kI c z) = 1
  · exact p1bx10_B_van M.mem η' (p1hn3_G2_zero M F h)
  · refine p1bx10_B_van' M.mem η' ?_ _
    have := (M.farM _ h).1
    rwa [t4kI_invol M.mem] at this

lemma p1hn3_B1_inr (w : S2) :
    (p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1hnG1 gP D M.mem η S F) (Sum.inr w) = 0 := by
  refine p1bx10_B_van2 M.mem η' ?_
  by_cases h : p1bxTh S (t4kI c w) = 1
  · exact Or.inl (p1hn3_G1_zero M F h)
  · exact Or.inr (M.farP _ h).1

/-- `M' (B G₁)₁ = (1 - θ) R⁺`. -/
lemma p1hn3_B1_inl (z : S2) : (p1bu1M η' z).comp
      ((p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1hnG1 gP D M.mem η S F) (Sum.inl z)) =
    (1 - p1bxTh S z) • p1hnOmP gP D b η F z := by
  rw [← p1hn3_G1 M F z]
  by_cases h : p1bxTh S z = 1
  · rw [p1bx10_B_van M.mem η' (p1hn3_G1_zero M F h), p1hn3_G1_zero M F h,
      ContinuousLinearMap.comp_zero]
  · exact p1bx10_B_one M.mem η' (M.farP z h).1 _

/-- `K' (B G₂)₂ = (1 - θ) R⁻`. -/
lemma p1hn3_B2_inr (w : S2) : (p1bxKM η' w).comp
      ((p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1hnG2 gM C M.mem η S F) (Sum.inr w)) =
    (1 - p1bxTh S w) • p1hnOmM gM C b η F w := by
  by_cases h : p1bxTh S w = 1
  · rw [p1bx10_B_van2 M.mem η' (Or.inl (p1hn3_G2_zero M F (by
      rw [t4kI_invol M.mem]; exact h))), h, sub_self, zero_smul, ContinuousLinearMap.comp_zero]
  · rw [p1bx10_B_zero M.mem η' (M.farM w h).1, p1hn3_G2 M F w]

variable {F} {ν : Form E2 twoSpheres}

lemma p1hn3_inl (z : S2) : p1hnF' gP gM D C M.mem η η' S F ν (Sum.inl z) =
    (p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1hnG1 gP D M.mem η S F) (Sum.inl z) +
      p1bu1Chi3 z • (p1bxFr z).comp (ν (Sum.inl z)) := by
  change (p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1hnG1 gP D M.mem η S F) (Sum.inl z) +
    (p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1hnG2 gM C M.mem η S F) (Sum.inl z) + _ = _
  rw [p1hn3_B2_inl M F z, add_zero]
  rfl

lemma p1hn3_inr (w : S2) : p1hnF' gP gM D C M.mem η η' S F ν (Sum.inr w) =
    (p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1hnG2 gM C M.mem η S F) (Sum.inr w) +
      ν (Sum.inr w) := by
  change (p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1hnG1 gP D M.mem η S F) (Sum.inr w) +
    (p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1hnG2 gM C M.mem η S F) (Sum.inr w) + _ = _
  rw [p1hn3_B1_inr M F w, zero_add]
  rfl

variable (hP : ∀ z ∈ p1bxWp b', ν (Sum.inl z) = p1bxTh S z • p1bxGaP g D b η F z)
  (hM : ∀ w ∈ p1bxWm b', ν (Sum.inr w) = p1bxTh S w • p1bxGaM g C b η F w)

include hP in
/-- **The first sphere away from the neck.** -/
theorem p1hn3_left_far {z : S2} (hz : z ∈ p1bxWp b') (h : p1bxTh S z = 0) :
    (p1bu1M η' z).comp (p1hnF' gP gM D C M.mem η η' S F ν (Sum.inl z)) = p1hnOmP gP D b η F z := by
  rw [p1hn3_inl M, hP z hz, h, zero_smul, ContinuousLinearMap.comp_zero, smul_zero, add_zero,
    p1hn3_B1_inl M F z, h, sub_zero, one_smul]

include hP in
/-- **The first sphere**, at height `≥ 1/2`. -/
theorem p1hn3_left {z : S2} (hz : z ∈ p1bxWp b') (h : 1 / 2 ≤ p1nsHt z) :
    (p1bxTo z).comp (p1hnF' gP gM D C M.mem η η' S F ν (Sum.inl z)) =
      (p1bxTo (p1bxMP b' η' z)).comp (p1hnOmP gP D b η F z) := by
  have hzs := p1bu1_source h
  -- the far part
  have e1 : (p1bxTo z).comp
      ((p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1hnG1 gP D M.mem η S F) (Sum.inl z)) =
      (1 - p1bxTh S z) • (p1bxTo (p1bxMP b' η' z)).comp (p1hnOmP gP D b η F z) := by
    by_cases ht : p1bxTh S z = 1
    · rw [p1bx10_B_van M.mem η' (p1hn3_G1_zero M F ht), ht, sub_self, zero_smul,
        ContinuousLinearMap.comp_zero]
    · have e2 := p1hn3_B1_inl (η' := η') M F z
      rw [p1bx10_M η' h] at e2
      have e3 := congrArg (fun T : E2 →L[ℝ] E2 =>
        (p1bxTo (p1bxPre η' (Sum.inl z))).comp T) e2
      have e4 : (p1bxTo (p1bxPre η' (Sum.inl z))).comp (p1bxFr (p1bxPre η' (Sum.inl z))) =
          ContinuousLinearMap.id ℝ E2 := p1bxTo_Fr (p1bxPre_inl_source η' h)
      rw [p1bx11_MP_far η' (M.farP z ht).2.2.2, ← ContinuousLinearMap.comp_smul, ← e3]
      refine ContinuousLinearMap.ext fun v => ?_
      exact (congrArg (fun T : E2 →L[ℝ] E2 => T (p1bxTo z ((p1bu1TrN M.mem η' (p1bu1_hU η')).B
        (p1hnG1 gP D M.mem η S F) (Sum.inl z) v))) e4).symm
  -- the neck part
  have e2 : (p1bxTo z).comp (p1bu1Chi3 z • (p1bxFr z).comp (ν (Sum.inl z))) =
      p1bxTh S z • (p1bxTo (p1bxMP b' η' z)).comp (p1hnOmP gP D b η F z) := by
    rw [hP z hz]
    by_cases ht : p1bxTh S z = 0
    · rw [ht, zero_smul, zero_smul, ContinuousLinearMap.comp_zero, smul_zero,
        ContinuousLinearMap.comp_zero]
    · have h9 := p1bx16_ht M.one_le ht
      have h3 : p1bu1Chi3 z = 1 := p1bu1Chi3_eq fun h0 => by
        have := p1bu1Chi_ht' (y := z) (by rw [h0]; exact zero_ne_one)
        linarith
      rw [h3, one_smul, ← ContinuousLinearMap.comp_assoc, p1bxTo_Fr hzs,
        ContinuousLinearMap.id_comp, M.relP z hz,
        show p1hnOmP gP D b η F z = p1bxOmP (gP z) D b η F z from rfl, M.nearP z hz ht]
      rfl
  rw [p1hn3_inl M, ContinuousLinearMap.comp_add, e1, e2, ← add_smul, sub_add_cancel, one_smul]

include hM in
/-- **The second sphere.** -/
theorem p1hn3_right {w : S2} (hw : w ∈ p1bxWm b') :
    p1hnF' gP gM D C M.mem η η' S F ν (Sum.inr w) =
      (p1bxTo (p1bxMM b' η' w)).comp (p1hnOmM gM C b η F w) := by
  have e1 : (p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1hnG2 gM C M.mem η S F) (Sum.inr w) =
      (1 - p1bxTh S w) • (p1bxTo (p1bxMM b' η' w)).comp (p1hnOmM gM C b η F w) := by
    by_cases ht : p1bxTh S w = 1
    · rw [p1bx10_B_van2 M.mem η' (Or.inl (p1hn3_G2_zero M F (by
        rw [t4kI_invol M.mem]; exact ht))), ht, sub_self, zero_smul]
    · have e2 := p1hn3_B2_inr (η' := η') M F w
      have e3 := congrArg (fun T : E2 →L[ℝ] E2 => (p1bxKMi η' w).comp T) e2
      rw [← ContinuousLinearMap.comp_assoc, p1bxKMi_KM, ContinuousLinearMap.id_comp] at e3
      rw [e3, ContinuousLinearMap.comp_smul, p1bx11_MM_far η' M.lt' (M.farM w ht).2.2.2]
      rfl
  rw [p1hn3_inr M, e1, hM w hw]
  have e2 : p1bxTh S w • p1bxGaM g C b η F w =
      p1bxTh S w • (p1bxTo (p1bxMM b' η' w)).comp (p1hnOmM gM C b η F w) := by
    by_cases ht : p1bxTh S w = 0
    · rw [ht, zero_smul, zero_smul]
    · rw [M.relM w hw,
        show p1hnOmM gM C b η F w = p1bxOmM (gM w) C b η F w from rfl, M.nearM w hw ht]; rfl
  rw [e2, ← add_smul, sub_add_cancel, one_smul]

include hP hM in
/-- **Over a map with a node.** -/
theorem p1hn3_zero (h0 : b' = 0) :
    (∀ z, (p1bu1M η' z).comp (p1hnF' gP gM D C M.mem η η' S F ν (Sum.inl z)) =
      p1hnOmP gP D b η F z) ∧
    ∀ w, (p1bxKM η' w).comp (p1hnF' gP gM D C M.mem η η' S F ν (Sum.inr w)) =
      p1hnOmM gM C b η F w := by
  refine ⟨fun z => ?_, fun w => ?_⟩
  · by_cases ht : p1bxTh S z = 0
    · exact p1hn3_left_far M hP (Or.inl h0) ht
    · have h9 : 1 / 2 ≤ p1nsHt z := by linarith [p1bx16_ht M.one_le ht]
      have e := p1hn3_left M hP (z := z) (Or.inl h0) h9
      rw [p1bx11_MP_far η' (Or.inl h0)] at e
      have e4 : (p1bxFr (p1bxPre η' (Sum.inl z))).comp (p1bxTo (p1bxPre η' (Sum.inl z))) =
          ContinuousLinearMap.id ℝ E2 := p1bxFr_To (p1bxPre_inl_source η' h9)
      have e5 := congrArg (fun T : E2 →L[ℝ] E2 => (p1bxFr (p1bxPre η' (Sum.inl z))).comp T) e
      rw [← ContinuousLinearMap.comp_assoc _ (p1bxTo (p1bxPre η' (Sum.inl z))), e4,
        ContinuousLinearMap.id_comp] at e5
      rw [p1bx10_M η' h9]
      exact e5
  · rw [p1hn3_right M hM (Or.inl h0), p1bx11_MM_far η' M.lt' (Or.inl h0)]
    have e := p1bxKM_KMi η' w
    have e5 := congrArg (fun T : E2 →L[ℝ] E2 => T.comp (p1hnOmM gM C b η F w)) e
    rw [ContinuousLinearMap.id_comp] at e5
    exact e5

/-- For `b' ≠ 0`, `R⁻ = I_{b'}^* R⁺`. -/
lemma p1hn3_conj (h0 : b' ≠ 0) (w : S2) :
    p1hnOmM gM C b η F w = zwPull (t4kI b') (p1hnOmP gP D b η F) w := by
  have hb : b ≠ 0 := fun h => h0 (M.zero.2 h)
  have hbm := p1bx11_mem M.lt hb
  have e : t4kI b (C w) = D (t4kI b' w) := by rw [M.conj hb w, t4kI_invol hbm]
  have e2 : C.trans (t4kI b) = (t4kI b').trans D := Diffeomorph.ext fun y => by
    change t4kI b (C y) = D (t4kI b' y)
    rw [M.conj hb y, t4kI_invol hbm]
  have e3 : zwPull C (zwPull (t4kI b) ((p1bu1TrN hbm η (p1bu1_hU η)).H F)) =
      zwPull (t4kI b') (zwPull D ((p1bu1TrN hbm η (p1bu1_hU η)).H F)) := by
    rw [← zwPull_trans, ← zwPull_trans, e2]
  have e4 : p1hnOmM gM C b η F w = ((gM w).d (p1bu1G b η (t4kI b (C w)))).comp
      (zwPull C (zwPull (t4kI b) ((p1bu1TrN hbm η (p1bu1_hU η)).H F)) w) := by
    change ((gM w).d (p1bxMM b η (C w))).comp (zwPull C (p1bxWM b η F) w) = _
    rw [p1bxMM, if_neg hb, p1bxWM, dif_pos hbm]
  have e5 : zwPull (t4kI b') (p1hnOmP gP D b η F) w = ((gP (t4kI b' w)).d (p1bu1G b η (D
      (t4kI b' w)))).comp
      (zwPull (t4kI b') (zwPull D ((p1bu1TrN hbm η (p1bu1_hU η)).H F)) w) := by
    have e6 : p1hnOmP gP D b η F = fun z => ((gP z).d (p1bu1G b η (D z))).comp
        (zwPull D ((p1bu1TrN hbm η (p1bu1_hU η)).H F) z) := by
      funext z
      change ((gP z).d (p1bxMP b η (D z))).comp (zwPull D (p1bxWP b η F) z) = _
      rw [p1bxMP, if_neg hb, p1bxWP, dif_pos hbm]
    rw [e6]
    rfl
  rw [e4, e5, e, e3, M.gconj h0 w]

include hP hM in
/-- **Over a glued map.** -/
theorem p1hn3_ne (h0 : b' ≠ 0) (hb' : b' ∈ t4kΛ) :
    (p1bu1TrN hb' η' (p1bu1_hU η')).H (p1hnF' gP gM D C M.mem η η' S F ν) =
      p1hnOmP gP D b η F := by
  refine p1bx10_crit hb' η' (fun z hz => ?_) (fun z hz hz' => ?_) fun w hw => ?_
  · have h1 := p1bu1Chi_ht' hz
    have h2 : p1bxTh S z = 0 := by
      by_contra h
      linarith [p1bx16_ht M.one_le h]
    refine p1hn3_left_far M hP (Or.inr ?_) h2
    by_contra h
    linarith [p1bx10_ht hb' (z := z) (by rw [h]; exact zero_ne_one)]
  · have h1 : 1 / 2 ≤ p1nsHt z := by
      linarith [p1bu1Chi_ht (y := z) (by rw [hz]; exact one_ne_zero)]
    have e := p1hn3_left M hP (z := z) (Or.inr hz') h1
    rw [p1bxMP, if_neg h0] at e
    exact e
  · have e := p1hn3_right M hM (w := w) (Or.inr hw)
    rw [p1bxMM, if_neg h0, p1hn3_conj M h0 w] at e
    exact e

include M

lemma p1hn3_rel1 (y : S2) (h : 1 - p1bxTh S y ≠ 0) :
    (gP y).φ (p1bu1G c η (D y)) = p1bu1G c η' y := by
  obtain ⟨h1, h2, h3, h4⟩ := M.farP y fun h' => h (by rw [h', sub_self])
  have hW : y ∈ p1bxWp b' := h4.imp_right fun h => by rw [h]; exact one_ne_zero
  have e := M.relP y hW
  rw [p1bx11_MP_far η' h4, p1bx11_MP_far η h3] at e
  rw [p1bx10_G_one η h2, p1bx10_G_one η' h1, e]

lemma p1hn3_rel2 (y : S2) (h : 1 - p1bxTh S (t4kI c y) ≠ 0) :
    (gM (t4kI c y)).φ (p1bu1G c η (p1bxHat c C y)) = p1bu1G c η' y := by
  obtain ⟨h1, h2, h3, h4⟩ := M.farM (t4kI c y) fun h' => h (by rw [h', sub_self])
  have hW : t4kI c y ∈ p1bxWm b' := h4.imp_right fun h => by rw [h]; exact zero_ne_one
  have e := M.relM _ hW
  rw [p1bx11_MM_far η' M.lt' h4, p1bx11_MM_far η M.lt h3] at e
  have e1 := p1bx10_G_zero M.mem η' h1
  rw [t4kI_invol M.mem] at e1
  have e2 : p1bu1G c η (p1bxHat c C y) = p1bxPre η (Sum.inr (C (t4kI c y))) :=
    p1bx10_G_zero M.mem η h2
  rw [e1, e2, e]

end Mix

end GWMemoir
