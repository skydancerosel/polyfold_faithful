import GWMemoir.P1BunX15

/-!
# The far part and the neck part together: the forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52), Theorem 2.57 (pp. 57–58) and Theorem 5.1 (pp. 135–147).

A pair `F` over the source with gluing parameter `b` is carried to a pair `F'` over the target with
gluing parameter `b'`.  With `R⁺ = dg W⁺(D ·) dD`, `R⁻ = dg W⁻(C ·) dC`, the pair is
`F' = B(G₁) + B(G₂) + U ν`: `G₁` is `(1 - θ) R⁺`, `G₂` is `(1 - θ) R⁻` read on the first sphere,
both glued with a fixed parameter, and `ν = θ Γ R^±` is the neck part.

* `P1bxMix`: the relations between the data;
* **`p1bx16_left`**, **`p1bx16_right`**: the values of `F'` on the two spheres;
* **`p1bx16_zero`**: for `b' = 0`, `M' F'₁ = R⁺` and `K' F'₂ = R⁻`;
* **`p1bx16_ne`**: for `b' ≠ 0`, `H' F' = R⁺`.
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

/-- The coordinate change from the chart at `p` to the chart at `e₂`, at `p`. -/
def p1bxTo (p : S2) : E2 →L[ℝ] E2 := tangentCoordChange 𝓘(ℝ, E2) p (pt 2 : S2) p

/-- The coordinate change from the chart at `e₂` to the chart at `p`, at `p`. -/
def p1bxFr (p : S2) : E2 →L[ℝ] E2 := tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) p p

lemma p1bxTo_Fr {p : S2} (hp : p ∈ (φp).source) :
    (p1bxTo p).comp (p1bxFr p) = ContinuousLinearMap.id ℝ E2 :=
  ContinuousLinearMap.ext fun v => s2_tcc_inv' _ _ hp v

lemma p1bxFr_To {p : S2} (hp : p ∈ (φp).source) :
    (p1bxFr p).comp (p1bxTo p) = ContinuousLinearMap.id ℝ E2 :=
  ContinuousLinearMap.ext fun v => s2_tcc_inv _ _ hp v

/-- **The relations** between the source `(b, η)`, the target `(b', η')`, the maps `D`, `C`, `g`, the
cut-off `θ = p1bxTh S` and the fixed parameter `c`. -/
structure P1bxMix (g : HolAutS2) (D C : S2D) (b b' c : ℂ) (η η' : Section E2 twoSpheres)
    (S : ℝ) : Prop where
  one_le : 1 ≤ S
  lt : ‖b‖ < 1 / 2
  lt' : ‖b'‖ < 1 / 2
  mem : c ∈ t4kΛ
  zero : b' = 0 ↔ b = 0
  relP : ∀ z ∈ p1bxWp b', p1bxMP b' η' z = g.φ (p1bxMP b η (D z))
  relM : ∀ w ∈ p1bxWm b', p1bxMM b' η' w = g.φ (p1bxMM b η (C w))
  conj : b ≠ 0 → ∀ w, C w = t4kI b (D (t4kI b' w))
  farP : ∀ z, p1bxTh S z ≠ 1 → zyB c z = 1 ∧ zyB c (D z) = 1 ∧ (b = 0 ∨ zyB b (D z) = 1) ∧
    (b' = 0 ∨ zyB b' z = 1)
  farM : ∀ w, p1bxTh S w ≠ 1 → zyB c (t4kI c w) = 0 ∧ zyB c (t4kI c (C w)) = 0 ∧
    (b = 0 ∨ zyB b (t4kI b (C w)) = 0) ∧ (b' = 0 ∨ zyB b' (t4kI b' w) = 0)

section Mix

variable {g : HolAutS2} {D C : S2D} {b b' c : ℂ} {η η' : Section E2 twoSpheres} {S : ℝ}
  (M : P1bxMix g D C b b' c η η' S) (F : Form E2 twoSpheres)

/-- The second diffeomorphism read on the first sphere. -/
def p1bxHat (c : ℂ) (C : S2D) : S2D := ((t4kI c).trans C).trans (t4kI c)

/-- The far form of the first sphere. -/
def p1bxG1 (g : HolAutS2) (D : S2D) (hc : c ∈ t4kΛ) (η : Section E2 twoSpheres) (S : ℝ)
    (F : Form E2 twoSpheres) : Form E2 sphere3 :=
  p1bx8G hc η g (fun z => 1 - p1bxTh S z) D F

/-- The far form of the second sphere, read on the first sphere. -/
def p1bxG2 (g : HolAutS2) (C : S2D) (hc : c ∈ t4kΛ) (η : Section E2 twoSpheres) (S : ℝ)
    (F : Form E2 twoSpheres) : Form E2 sphere3 :=
  p1bx8G hc η g (fun z => 1 - p1bxTh S (t4kI c z)) (p1bxHat c C) F

/-- **The pair over the target.** -/
def p1bxF' (g : HolAutS2) (D C : S2D) (hc : c ∈ t4kΛ) (η η' : Section E2 twoSpheres) (S : ℝ)
    (F ν : Form E2 twoSpheres) : Form E2 twoSpheres :=
  (p1bu1TrN hc η' (p1bu1_hU η')).B (p1bxG1 g D hc η S F) +
    (p1bu1TrN hc η' (p1bu1_hU η')).B (p1bxG2 g C hc η S F) + p1bvUf ν

lemma p1bx16_ht {z : S2} (hS : 1 ≤ S) (h : p1bxTh S z ≠ 0) : 9 / 10 < p1nsHt z := by
  by_contra hc
  refine h (p1bxTh_zero ((not_lt.1 hc).trans ?_))
  exact p1bx11_Hs1.trans (p1nnHs_mono' hS)

include M

/-- `G₁ = (1 - θ) R⁺`. -/
lemma p1bx16_G1 (z : S2) : p1bxG1 g D M.mem η S F z =
    (1 - p1bxTh S z) • p1bxOmP g D b η F z := by
  by_cases h : p1bxTh S z = 1
  · refine ContinuousLinearMap.ext fun v => ?_
    change ((1 - p1bxTh S z) • _ : E2) = ((1 - p1bxTh S z) • _ : E2)
    rw [h, sub_self, zero_smul, zero_smul]
  · obtain ⟨-, h2, h3, -⟩ := M.farP z h
    refine ContinuousLinearMap.ext fun v => ?_
    change (1 - p1bxTh S z) • g.d (p1bu1G c η (D z)) ((p1bu1TrN M.mem η (p1bu1_hU η)).H F (D z)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D z v)) =
      (1 - p1bxTh S z) • g.d (p1bxMP b η (D z)) (p1bxWP b η F (D z)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D z v))
    rw [p1bx10_G_one η h2, p1bx10_H_one M.mem η h2 F, p1bx11_MP_far η h3,
      p1bx11_WP_far η M.lt h3 F]

/-- `I_c^* G₂ = (1 - θ) R⁻`. -/
lemma p1bx16_G2 (w : S2) : zwPull (t4kI c) (p1bxG2 g C M.mem η S F) w =
    (1 - p1bxTh S w) • p1bxOmM g C b η F w := by
  have hI : t4kI c (t4kI c w) = w := t4kI_invol M.mem w
  have e0 : zwPull (t4kI c) (p1bxG2 g C M.mem η S F) w =
      ((1 - p1bxTh S (t4kI c (t4kI c w))) • g.d (p1bu1G c η (p1bxHat c C (t4kI c w)))).comp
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
    change (1 - p1bxTh S w) • g.d (p1bu1G c η (t4kI c (C w)))
        (zwPull (t4kI c) ((p1bu1TrN M.mem η (p1bu1_hU η)).H F) (C w)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) C w v)) =
      (1 - p1bxTh S w) • g.d (p1bxMM b η (C w)) (p1bxWM b η F (C w)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) C w v))
    rw [p1bx10_G_zero M.mem η h2, p1bx10_H_zero M.mem η h2 F, p1bx11_MM_far η M.lt h3,
      p1bx11_WM_far η M.lt h3 F]

lemma p1bx16_G1_zero {z : S2} (h : p1bxTh S z = 1) : p1bxG1 g D M.mem η S F z = 0 := by
  rw [p1bx16_G1 M F, h, sub_self, zero_smul]

lemma p1bx16_G2_zero {z : S2} (h : p1bxTh S (t4kI c z) = 1) :
    p1bxG2 g C M.mem η S F z = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  change ((1 - p1bxTh S (t4kI c z)) • _ : E2) = 0
  rw [h, sub_self, zero_smul]

/-- The two far pairs have disjoint supports: the first sphere. -/
lemma p1bx16_B2_inl (z : S2) :
    (p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1bxG2 g C M.mem η S F) (Sum.inl z) = 0 := by
  by_cases h : p1bxTh S (t4kI c z) = 1
  · exact p1bx10_B_van M.mem η' (p1bx16_G2_zero M F h)
  · refine p1bx10_B_van' M.mem η' ?_ _
    have := (M.farM _ h).1
    rwa [t4kI_invol M.mem] at this

lemma p1bx16_B1_inr (w : S2) :
    (p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1bxG1 g D M.mem η S F) (Sum.inr w) = 0 := by
  refine p1bx10_B_van2 M.mem η' ?_
  by_cases h : p1bxTh S (t4kI c w) = 1
  · exact Or.inl (p1bx16_G1_zero M F h)
  · exact Or.inr (M.farP _ h).1

/-- `M' (B G₁)₁ = (1 - θ) R⁺`. -/
lemma p1bx16_B1_inl (z : S2) : (p1bu1M η' z).comp
      ((p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1bxG1 g D M.mem η S F) (Sum.inl z)) =
    (1 - p1bxTh S z) • p1bxOmP g D b η F z := by
  rw [← p1bx16_G1 M F z]
  by_cases h : p1bxTh S z = 1
  · rw [p1bx10_B_van M.mem η' (p1bx16_G1_zero M F h), p1bx16_G1_zero M F h,
      ContinuousLinearMap.comp_zero]
  · exact p1bx10_B_one M.mem η' (M.farP z h).1 _

/-- `K' (B G₂)₂ = (1 - θ) R⁻`. -/
lemma p1bx16_B2_inr (w : S2) : (p1bxKM η' w).comp
      ((p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1bxG2 g C M.mem η S F) (Sum.inr w)) =
    (1 - p1bxTh S w) • p1bxOmM g C b η F w := by
  by_cases h : p1bxTh S w = 1
  · rw [p1bx10_B_van2 M.mem η' (Or.inl (p1bx16_G2_zero M F (by
      rw [t4kI_invol M.mem]; exact h))), h, sub_self, zero_smul, ContinuousLinearMap.comp_zero]
  · rw [p1bx10_B_zero M.mem η' (M.farM w h).1, p1bx16_G2 M F w]

variable {F} {ν : Form E2 twoSpheres}

lemma p1bx16_inl (z : S2) : p1bxF' g D C M.mem η η' S F ν (Sum.inl z) =
    (p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1bxG1 g D M.mem η S F) (Sum.inl z) +
      p1bu1Chi3 z • (p1bxFr z).comp (ν (Sum.inl z)) := by
  change (p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1bxG1 g D M.mem η S F) (Sum.inl z) +
    (p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1bxG2 g C M.mem η S F) (Sum.inl z) + _ = _
  rw [p1bx16_B2_inl M F z, add_zero]
  rfl

lemma p1bx16_inr (w : S2) : p1bxF' g D C M.mem η η' S F ν (Sum.inr w) =
    (p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1bxG2 g C M.mem η S F) (Sum.inr w) +
      ν (Sum.inr w) := by
  change (p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1bxG1 g D M.mem η S F) (Sum.inr w) +
    (p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1bxG2 g C M.mem η S F) (Sum.inr w) + _ = _
  rw [p1bx16_B1_inr M F w, zero_add]
  rfl

variable (hP : ∀ z ∈ p1bxWp b', ν (Sum.inl z) = p1bxTh S z • p1bxGaP g D b η F z)
  (hM : ∀ w ∈ p1bxWm b', ν (Sum.inr w) = p1bxTh S w • p1bxGaM g C b η F w)

include hP in
/-- **The first sphere away from the neck.** -/
theorem p1bx16_left_far {z : S2} (hz : z ∈ p1bxWp b') (h : p1bxTh S z = 0) :
    (p1bu1M η' z).comp (p1bxF' g D C M.mem η η' S F ν (Sum.inl z)) = p1bxOmP g D b η F z := by
  rw [p1bx16_inl M, hP z hz, h, zero_smul, ContinuousLinearMap.comp_zero, smul_zero, add_zero,
    p1bx16_B1_inl M F z, h, sub_zero, one_smul]

include hP in
/-- **The first sphere**, at height `≥ 1/2`. -/
theorem p1bx16_left {z : S2} (hz : z ∈ p1bxWp b') (h : 1 / 2 ≤ p1nsHt z) :
    (p1bxTo z).comp (p1bxF' g D C M.mem η η' S F ν (Sum.inl z)) =
      (p1bxTo (p1bxMP b' η' z)).comp (p1bxOmP g D b η F z) := by
  have hzs := p1bu1_source h
  -- the far part
  have e1 : (p1bxTo z).comp
      ((p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1bxG1 g D M.mem η S F) (Sum.inl z)) =
      (1 - p1bxTh S z) • (p1bxTo (p1bxMP b' η' z)).comp (p1bxOmP g D b η F z) := by
    by_cases ht : p1bxTh S z = 1
    · rw [p1bx10_B_van M.mem η' (p1bx16_G1_zero M F ht), ht, sub_self, zero_smul,
        ContinuousLinearMap.comp_zero]
    · have e2 := p1bx16_B1_inl (η' := η') M F z
      rw [p1bx10_M η' h] at e2
      have e3 := congrArg (fun T : E2 →L[ℝ] E2 =>
        (p1bxTo (p1bxPre η' (Sum.inl z))).comp T) e2
      have e4 : (p1bxTo (p1bxPre η' (Sum.inl z))).comp (p1bxFr (p1bxPre η' (Sum.inl z))) =
          ContinuousLinearMap.id ℝ E2 := p1bxTo_Fr (p1bxPre_inl_source η' h)
      rw [p1bx11_MP_far η' (M.farP z ht).2.2.2, ← ContinuousLinearMap.comp_smul, ← e3]
      refine ContinuousLinearMap.ext fun v => ?_
      exact (congrArg (fun T : E2 →L[ℝ] E2 => T (p1bxTo z ((p1bu1TrN M.mem η' (p1bu1_hU η')).B
        (p1bxG1 g D M.mem η S F) (Sum.inl z) v))) e4).symm
  -- the neck part
  have e2 : (p1bxTo z).comp (p1bu1Chi3 z • (p1bxFr z).comp (ν (Sum.inl z))) =
      p1bxTh S z • (p1bxTo (p1bxMP b' η' z)).comp (p1bxOmP g D b η F z) := by
    rw [hP z hz]
    by_cases ht : p1bxTh S z = 0
    · rw [ht, zero_smul, zero_smul, ContinuousLinearMap.comp_zero, smul_zero,
        ContinuousLinearMap.comp_zero]
    · have h9 := p1bx16_ht M.one_le ht
      have h3 : p1bu1Chi3 z = 1 := p1bu1Chi3_eq fun h0 => by
        have := p1bu1Chi_ht' (y := z) (by rw [h0]; exact zero_ne_one)
        linarith
      rw [h3, one_smul, ← ContinuousLinearMap.comp_assoc, p1bxTo_Fr hzs,
        ContinuousLinearMap.id_comp, M.relP z hz]
      rfl
  rw [p1bx16_inl M, ContinuousLinearMap.comp_add, e1, e2, ← add_smul, sub_add_cancel, one_smul]

include hM in
/-- **The second sphere.** -/
theorem p1bx16_right {w : S2} (hw : w ∈ p1bxWm b') :
    p1bxF' g D C M.mem η η' S F ν (Sum.inr w) =
      (p1bxTo (p1bxMM b' η' w)).comp (p1bxOmM g C b η F w) := by
  have e1 : (p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1bxG2 g C M.mem η S F) (Sum.inr w) =
      (1 - p1bxTh S w) • (p1bxTo (p1bxMM b' η' w)).comp (p1bxOmM g C b η F w) := by
    by_cases ht : p1bxTh S w = 1
    · rw [p1bx10_B_van2 M.mem η' (Or.inl (p1bx16_G2_zero M F (by
        rw [t4kI_invol M.mem]; exact ht))), ht, sub_self, zero_smul]
    · have e2 := p1bx16_B2_inr (η' := η') M F w
      have e3 := congrArg (fun T : E2 →L[ℝ] E2 => (p1bxKMi η' w).comp T) e2
      rw [← ContinuousLinearMap.comp_assoc, p1bxKMi_KM, ContinuousLinearMap.id_comp] at e3
      rw [e3, ContinuousLinearMap.comp_smul, p1bx11_MM_far η' M.lt' (M.farM w ht).2.2.2]
      rfl
  rw [p1bx16_inr M, e1, hM w hw]
  have e2 : p1bxGaM g C b η F w = (p1bxTo (p1bxMM b' η' w)).comp (p1bxOmM g C b η F w) := by
    rw [M.relM w hw]; rfl
  rw [e2, ← add_smul, sub_add_cancel, one_smul]

include hP hM in
/-- **Over a map with a node.** -/
theorem p1bx16_zero (h0 : b' = 0) :
    (∀ z, (p1bu1M η' z).comp (p1bxF' g D C M.mem η η' S F ν (Sum.inl z)) =
      p1bxOmP g D b η F z) ∧
    ∀ w, (p1bxKM η' w).comp (p1bxF' g D C M.mem η η' S F ν (Sum.inr w)) =
      p1bxOmM g C b η F w := by
  refine ⟨fun z => ?_, fun w => ?_⟩
  · by_cases ht : p1bxTh S z = 0
    · exact p1bx16_left_far M hP (Or.inl h0) ht
    · have h9 : 1 / 2 ≤ p1nsHt z := by linarith [p1bx16_ht M.one_le ht]
      have e := p1bx16_left M hP (z := z) (Or.inl h0) h9
      rw [p1bx11_MP_far η' (Or.inl h0)] at e
      have e4 : (p1bxFr (p1bxPre η' (Sum.inl z))).comp (p1bxTo (p1bxPre η' (Sum.inl z))) =
          ContinuousLinearMap.id ℝ E2 := p1bxFr_To (p1bxPre_inl_source η' h9)
      have e5 := congrArg (fun T : E2 →L[ℝ] E2 => (p1bxFr (p1bxPre η' (Sum.inl z))).comp T) e
      rw [← ContinuousLinearMap.comp_assoc _ (p1bxTo (p1bxPre η' (Sum.inl z))), e4,
        ContinuousLinearMap.id_comp] at e5
      rw [p1bx10_M η' h9]
      exact e5
  · rw [p1bx16_right M hM (Or.inl h0), p1bx11_MM_far η' M.lt' (Or.inl h0)]
    have e := p1bxKM_KMi η' w
    have e5 := congrArg (fun T : E2 →L[ℝ] E2 => T.comp (p1bxOmM g C b η F w)) e
    rw [ContinuousLinearMap.id_comp] at e5
    exact e5

/-- For `b' ≠ 0`, `R⁻ = I_{b'}^* R⁺`. -/
lemma p1bx16_conj (h0 : b' ≠ 0) (w : S2) :
    p1bxOmM g C b η F w = zwPull (t4kI b') (p1bxOmP g D b η F) w := by
  have hb : b ≠ 0 := fun h => h0 (M.zero.2 h)
  have hbm := p1bx11_mem M.lt hb
  have e : t4kI b (C w) = D (t4kI b' w) := by rw [M.conj hb w, t4kI_invol hbm]
  have e2 : C.trans (t4kI b) = (t4kI b').trans D := Diffeomorph.ext fun y => by
    change t4kI b (C y) = D (t4kI b' y)
    rw [M.conj hb y, t4kI_invol hbm]
  have e3 : zwPull C (zwPull (t4kI b) ((p1bu1TrN hbm η (p1bu1_hU η)).H F)) =
      zwPull (t4kI b') (zwPull D ((p1bu1TrN hbm η (p1bu1_hU η)).H F)) := by
    rw [← zwPull_trans, ← zwPull_trans, e2]
  have e4 : p1bxOmM g C b η F w = (g.d (p1bu1G b η (t4kI b (C w)))).comp
      (zwPull C (zwPull (t4kI b) ((p1bu1TrN hbm η (p1bu1_hU η)).H F)) w) := by
    change (g.d (p1bxMM b η (C w))).comp (zwPull C (p1bxWM b η F) w) = _
    rw [p1bxMM, if_neg hb, p1bxWM, dif_pos hbm]
  have e5 : zwPull (t4kI b') (p1bxOmP g D b η F) w = (g.d (p1bu1G b η (D (t4kI b' w)))).comp
      (zwPull (t4kI b') (zwPull D ((p1bu1TrN hbm η (p1bu1_hU η)).H F)) w) := by
    have e6 : p1bxOmP g D b η F = fun z => (g.d (p1bu1G b η (D z))).comp
        (zwPull D ((p1bu1TrN hbm η (p1bu1_hU η)).H F) z) := by
      funext z
      change (g.d (p1bxMP b η (D z))).comp (zwPull D (p1bxWP b η F) z) = _
      rw [p1bxMP, if_neg hb, p1bxWP, dif_pos hbm]
    rw [e6]
    rfl
  rw [e4, e5, e, e3]

include hP hM in
/-- **Over a glued map.** -/
theorem p1bx16_ne (h0 : b' ≠ 0) (hb' : b' ∈ t4kΛ) :
    (p1bu1TrN hb' η' (p1bu1_hU η')).H (p1bxF' g D C M.mem η η' S F ν) =
      p1bxOmP g D b η F := by
  refine p1bx10_crit hb' η' (fun z hz => ?_) (fun z hz hz' => ?_) fun w hw => ?_
  · have h1 := p1bu1Chi_ht' hz
    have h2 : p1bxTh S z = 0 := by
      by_contra h
      linarith [p1bx16_ht M.one_le h]
    refine p1bx16_left_far M hP (Or.inr ?_) h2
    by_contra h
    linarith [p1bx10_ht hb' (z := z) (by rw [h]; exact zero_ne_one)]
  · have h1 : 1 / 2 ≤ p1nsHt z := by
      linarith [p1bu1Chi_ht (y := z) (by rw [hz]; exact one_ne_zero)]
    have e := p1bx16_left M hP (z := z) (Or.inr hz') h1
    rw [p1bxMP, if_neg h0] at e
    exact e
  · have e := p1bx16_right M hM (w := w) (Or.inr hw)
    rw [p1bxMM, if_neg h0, p1bx16_conj M h0 w] at e
    exact e

end Mix

end GWMemoir
