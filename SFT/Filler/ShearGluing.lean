import SFT.Filler.ShearReading
import SFT.Filler.PairValues
import SFT.Filler.Filler

/-!
# The operators of the gluing after a shear of one half of the neck

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 3.28 (the decoration `ϑ` at a periodic orbit); Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 and §4.4.

The gluing parameter `a` at a periodic orbit has the length `R` and the twist `ϑ`.  Let `Sh_θ` be the shear of the second half of the neck with the function `χ`, and let `χ = 1` for `s ≤ -(R/2 - 3)`, that is, on
all of the part of the second half which is used in the gluing of the first half.  Let `a`, `a₀` have the same length and the twists `ϑ = ϑ₀ + θ`.  Then the operators of the gluing satisfy

`T(a) Sh_θ = Sh_θ T(a₀)`.

* `IsGluOp`: the operators `(u, v) ↦ (A u + B v(· - (R, ϑ)), A' v + B' u(· + (R, ϑ)))` on pairs, with functions of `s`; **`IsGluOp.shear`**: the identity above.
* **`gluCut_shear`**, **`rhoOp_shear`**, **`ctOp_shear`**: the gluing followed by a cut-off function, the projection `π̂_a`, and the operators in the correction term of the filler.
* **`rkOp_shear`**: the terms of rank one; `rkOp_eq_of_norm`: they do not depend on the twist; `shear_rkOp`: their values are functions of `s`, so the shears do not change them.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.Comp51 SFT SFT.Fredholm

noncomputable section

namespace SFT.Filler

variable {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {χ : ℝ → ℝ} {m : ℕ} {ι : Type} [Fintype ι]

/-! ## 1. Representatives -/

lemma qPo_eq (hk : 2 ≤ ℓ + m) {a b : H (ℓ + m) (δ_nonneg δ h0 hmono m)} (h : ∀ y : ℝ × ℝ, 0 < y.1 → evC hk a y = evC hk b y) : qPo ℓ δ h0 hmono m a = qPo ℓ δ h0 hmono m b := by
  refine ((SFT.Orbit.modP ℓ δ h0 hmono).π_eq_iff (m := m) a b).2 ?_
  filter_upwards [evC_ae hk a, evC_ae hk b] with y e2 e3 hy
  exact e2.trans ((h y hy).trans e3.symm)

lemma qNo_eq (hk : 2 ≤ ℓ + m) {a b : H (ℓ + m) (δ_nonneg δ h0 hmono m)} (h : ∀ y : ℝ × ℝ, y.1 < 0 → evC hk a y = evC hk b y) : qNo ℓ δ h0 hmono m a = qNo ℓ δ h0 hmono m b := by
  refine ((SFT.Orbit.modN ℓ δ h0 hmono).π_eq_iff (m := m) a b).2 ?_
  filter_upwards [evC_ae hk a, evC_ae hk b] with y e2 e3 hy
  exact e2.trans ((h y hy).trans e3.symm)

lemma pr_congr (hk : 2 ≤ ℓ + m) {u u' v v' : Cyl ℓ δ h0 hmono ι m} (h1 : ∀ i (y : ℝ × ℝ), 0 < y.1 → evC hk (u i) y = evC hk (u' i) y) (h2 : ∀ i (y : ℝ × ℝ), y.1 < 0 → evC hk (v i) y = evC hk (v' i) y) :
    pr m u v = pr m u' v' := Prod.ext (funext fun i => qPo_eq hk (h1 i)) (funext fun i => qNo_eq hk (h2 i))

lemma pairShear_pr (h : IsShearProfile χ) (θ : ℝ) (u v : Cyl ℓ δ h0 hmono ι m) :
    pairShear ℓ δ h0 hmono ι χ θ m (pr m u v) = pr m u fun i => shearCyl ℓ δ h0 hmono χ θ m (v i) :=
  Prod.ext rfl (funext fun i => shear_mk (h0 := h0) (hmono := hmono) (hI := measurableSet_Iio) h θ m (v i))

/-! ## 2. Operators of the gluing -/

/-- **The operators of the gluing** with the length `R` and the twist `ϑ`: `(u, v) ↦ (A u + B v(· - (R, ϑ)), A' v + B' u(· + (R, ϑ)))`. -/
def IsGluOp (hk : 2 ≤ ℓ + m) (A B A' B' : ℝ → ℝ) (R ϑ : ℝ) (T : (pairSc ℓ δ h0 hmono ι) m →L[ℝ] (pairSc ℓ δ h0 hmono ι) m) : Prop :=
  ∀ u v : Cyl ℓ δ h0 hmono ι m, ∃ u' v' : Cyl ℓ δ h0 hmono ι m, T (pr m u v) = pr m u' v' ∧
    (∀ i (y : ℝ × ℝ), 0 < y.1 → evC hk (u' i) y = A y.1 * evC hk (u i) y + B y.1 * evC hk (v i) (y - (R, ϑ))) ∧
      ∀ i (y : ℝ × ℝ), y.1 < 0 → evC hk (v' i) y = A' y.1 * evC hk (v i) y + B' y.1 * evC hk (u i) (y + (R, ϑ))

/-- **Shears and operators of the gluing.** -/
theorem IsGluOp.shear {hk : 2 ≤ ℓ + m} {A B A' B' : ℝ → ℝ} {R ϑ ϑ₀ θ : ℝ} {T T₀ : (pairSc ℓ δ h0 hmono ι) m →L[ℝ] (pairSc ℓ δ h0 hmono ι) m} (hT : IsGluOp hk A B A' B' R ϑ T)
    (hT₀ : IsGluOp hk A B A' B' R ϑ₀ T₀) (h : IsShearProfile χ) (hϑ : ∃ n : ℤ, ϑ = ϑ₀ + θ + n) (hB : ∀ s, B s ≠ 0 → χ (s - R) = 1) (hB' : ∀ s, B' s ≠ 0 → χ s = 1) (x : (pairSc ℓ δ h0 hmono ι) m) :
    T (pairShear ℓ δ h0 hmono ι χ θ m x) = pairShear ℓ δ h0 hmono ι χ θ m (T₀ x) := by
  obtain ⟨u, v, rfl⟩ := exists_pr m x
  obtain ⟨n, hn⟩ := hϑ
  rw [pairShear_pr h]
  obtain ⟨u₁, v₁, e1, f1, g1⟩ := hT u fun i => shearCyl ℓ δ h0 hmono χ θ m (v i)
  obtain ⟨u₂, v₂, e2, f2, g2⟩ := hT₀ u v
  rw [e1, e2, pairShear_pr h]
  have hs : ∀ (w : H (ℓ + m) (δ_nonneg δ h0 hmono m)) (p : ℝ × ℝ), evC hk (shearCyl ℓ δ h0 hmono χ θ m w) p = evC hk w (p.1, p.2 + θ * χ p.1) := fun w p => congrFun (evC_shearCyl h hk θ w) p
  refine pr_congr hk (fun i y hy => ?_) fun i y hy => ?_
  · rw [f1 i y hy, f2 i y hy, hs]
    congr 1
    by_cases hb : B y.1 = 0
    · rw [hb, zero_mul, zero_mul]
    · congr 1
      change evC hk (v i) (y.1 - R, y.2 - ϑ + θ * χ (y.1 - R)) = evC hk (v i) (y.1 - R, y.2 - ϑ₀)
      rw [hB _ hb, hn, show y.2 - (ϑ₀ + θ + n) + θ * 1 = y.2 - ϑ₀ + ((-n : ℤ) : ℝ) by push_cast; ring, evC_perInt]
  · refine (g1 i y hy).trans (Eq.trans ?_ ((hs (v₂ i) y).trans (g2 i (y.1, y.2 + θ * χ y.1) hy)).symm)
    rw [hs]
    congr 1
    by_cases hb : B' y.1 = 0
    · rw [hb, zero_mul, zero_mul]
    · congr 1
      change evC hk (u i) (y.1 + R, y.2 + ϑ) = evC hk (u i) (y.1 + R, y.2 + θ * χ y.1 + ϑ₀)
      rw [hB' _ hb, hn, show y.2 + (ϑ₀ + θ + n) = y.2 + θ * 1 + ϑ₀ + n by ring, evC_perInt]

/-! ## 3. The operators -/

section Ops

variable (hk : 2 ≤ ℓ + m) {a a₀ : ℂ} {f g : ℝ → ℝ} {c c' N N' : ℝ}

/-- Operators with the four blocks `cutPP`, `cutPN`, `cutNN`, `cutNP`. -/
theorem isGluOp_block (hf : IsStep f c N) (hg : IsStep g c' N') (ha : a ≠ 0) (ha' : ‖a‖ < stepRad N') :
    IsGluOp (h0 := h0) (hmono := hmono) (ι := ι) hk (fun s => f (s - glLength a / 2)) (fun s => g (s - glLength a / 2)) (fun s => f (-s - glLength a / 2)) (fun s => g (-s - glLength a / 2)) (glLength a) (glTwist a)
      (blockOp (vecOp (cutPP ℓ δ h0 hmono hf a)) (vecOp (cutPN ℓ δ h0 hmono hg a)) (vecOp (cutNN ℓ δ h0 hmono hf a)) (vecOp (cutNP ℓ δ h0 hmono hg a)) m) := fun u v => by
  refine ⟨fun i => mulHL _ (hf.mult_shift (glLength a / 2) (ℓ + m)) (u i) + mulHL _ (hg.mult_shift (glLength a / 2) (ℓ + m)) (shH (glLength a) (glTwist a) (v i)),
    fun i => mulHL _ (hf.mult_refl (glLength a / 2) (ℓ + m)) (v i) + mulHL _ (hg.mult_refl (glLength a / 2) (ℓ + m)) (shH (-glLength a) (-glTwist a) (u i)), ?_, fun i y _ => ?_, fun i y _ => ?_⟩
  · rw [blockOp_apply]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change cutPP ℓ δ h0 hmono hf a m (qPo ℓ δ h0 hmono m (u i)) + cutPN ℓ δ h0 hmono hg a m (qNo ℓ δ h0 hmono m (v i)) = qPo ℓ δ h0 hmono m _
      rw [cutPP_mk _ ha, cutPN_mk _ ha ha', map_add]
    · change cutNN ℓ δ h0 hmono hf a m (qNo ℓ δ h0 hmono m (v i)) + cutNP ℓ δ h0 hmono hg a m (qPo ℓ δ h0 hmono m (u i)) = qNo ℓ δ h0 hmono m _
      rw [cutNN_mk _ ha, cutNP_mk _ ha ha', map_add]
  · rw [evC_add', evC_mulHL, evC_mulHL, evC_shH]
  · rw [evC_add', evC_mulHL, evC_mulHL, evC_shH]
    congr 3
    exact Prod.ext (sub_neg_eq_add _ _) (sub_neg_eq_add _ _)

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- The projection `π̂_a`. -/
theorem isGluOp_rhoOp (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) :
    IsGluOp (h0 := h0) (hmono := hmono) (ι := ι) hk (fun s => 1 + F4 (β (s - glLength a / 2)) * (β (s - glLength a / 2) - 1)) (fun s => F4 (β (s - glLength a / 2)) * β (s - glLength a / 2))
      (fun s => 1 - F3 (β (s + glLength a / 2)) * β (s + glLength a / 2)) (fun s => -(F3 (β (s + glLength a / 2)) * (β (s + glLength a / 2) - 1))) (glLength a) (glTwist a)
      (rhoOp ℓ δ h0 hmono hβ a m) := fun u v => by
  have hR := two_le_glLength ha ha'
  set R := glLength a
  set ϑ := glTwist a
  set w : Cyl ℓ δ h0 hmono ι m := antiL hβ hR ϑ m (pr m u v) with hw
  have ew : ∀ i y, evC hk (w i) y = (β (y.1 - R / 2) - 1) * evC hk (u i) y + β (y.1 - R / 2) * evC hk (v i) (y - (R, ϑ)) := fun i y => by
    rw [hw, antiL_pr, evC_add', evC_mulHL, evC_mulHL, evC_shH]; rfl
  refine ⟨fun i => u i + (-1 : ℝ) • mulHL _ (m4 hβ R (ℓ + m)) (-w i), fun i => v i + (-1 : ℝ) • shH (-R) (-ϑ) (mulHL _ (m3 hβ R (ℓ + m)) (w i)), ?_, fun i y _ => ?_, fun i y _ => ?_⟩
  · rw [rhoOp_eq hβ m ha ha', wedL_eq_pr]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change qPo ℓ δ h0 hmono m (u i) - qPo ℓ δ h0 hmono m _ = qPo ℓ δ h0 hmono m _
      rw [map_add, neg_one_smul, map_neg, sub_eq_add_neg]
    · change qNo ℓ δ h0 hmono m (v i) - qNo ℓ δ h0 hmono m _ = qNo ℓ δ h0 hmono m _
      rw [map_add, neg_one_smul, map_neg, sub_eq_add_neg]
  · rw [evC_add', evC_smul', evC_mulHL, ← neg_one_smul ℝ (w i), evC_smul', ew]
    change _ + -1 * (F4 (β (y.1 - R / 2)) * _) = _
    ring
  · rw [evC_add', evC_smul', evC_shH, evC_mulHL, ew]
    have e1 : y - (-R, -ϑ) = y + (R, ϑ) := Prod.ext (sub_neg_eq_add _ _) (sub_neg_eq_add _ _)
    rw [e1, add_sub_cancel_right]
    change _ + -1 * (F3 (β (y.1 + R - R / 2)) * ((β (y.1 + R - R / 2) - 1) * _ + β (y.1 + R - R / 2) * _)) = _
    rw [show y.1 + R - R / 2 = y.1 + R / 2 by ring]
    ring

section Shear

variable {θ : ℝ} (h : IsShearProfile χ) (hR : glLength a = glLength a₀) (hϑ : ∃ n : ℤ, glTwist a = glTwist a₀ + θ + n) (hχ : ∀ s ≤ -(glLength a / 2 - 3), χ s = 1)

include h hR hϑ hχ

include hk in
/-- Operators with four blocks, if the function of the mixed terms is `0` off `[-3, 3]`. -/
theorem block_shear (hf : IsStep f c N) (hg : IsStep g 0 N') (hN : N' ≤ 3) (ha : a ≠ 0) (ha₀ : a₀ ≠ 0) (ha' : ‖a‖ < stepRad N') (ha₀' : ‖a₀‖ < stepRad N') (x : (pairSc ℓ δ h0 hmono ι) m) :
    blockOp (vecOp (cutPP ℓ δ h0 hmono hf a)) (vecOp (cutPN ℓ δ h0 hmono hg a)) (vecOp (cutNN ℓ δ h0 hmono hf a)) (vecOp (cutNP ℓ δ h0 hmono hg a)) m (pairShear ℓ δ h0 hmono ι χ θ m x) =
      pairShear ℓ δ h0 hmono ι χ θ m
        (blockOp (vecOp (cutPP ℓ δ h0 hmono hf a₀)) (vecOp (cutPN ℓ δ h0 hmono hg a₀)) (vecOp (cutNN ℓ δ h0 hmono hf a₀)) (vecOp (cutNP ℓ δ h0 hmono hg a₀)) m x) := by
  have h1 := isGluOp_block (h0 := h0) (hmono := hmono) (ι := ι) hk hf hg ha ha'
  have h2 := isGluOp_block (h0 := h0) (hmono := hmono) (ι := ι) hk hf hg ha₀ ha₀'
  rw [← hR] at h2
  refine h1.shear h2 h hϑ (fun s hs => hχ _ ?_) (fun s hs => hχ _ ?_) x
  · by_contra hn
    exact hs (hg.right _ (by linarith))
  · by_contra hn
    exact hs (hg.left _ (by linarith))

/-- **The gluing followed by a cut-off function.** -/
theorem gluCut_shear (hk : 2 ≤ ℓ + m) (ha : a ≠ 0) (ha₀ : a₀ ≠ 0) (ha' : ‖a‖ < stepRad 3) (ha₀' : ‖a₀‖ < stepRad 3) (x : (pairSc ℓ δ h0 hmono ι) m) :
    gluCut ℓ δ h0 hmono hβ ι a m (pairShear ℓ δ h0 hmono ι χ θ m x) = pairShear ℓ δ h0 hmono ι χ θ m (gluCut ℓ δ h0 hmono hβ ι a₀ m x) :=
  block_shear hk h hR hϑ hχ (isStep_β3 hβ) (isStep_gCut hβ) le_rfl ha ha₀ ha' ha₀' x

/-- **The operators in the correction term.** -/
theorem ctOp_shear (hk : 2 ≤ ℓ + m) (hf : IsStep f 0 N) (hN : N ≤ 3) (ha : a ≠ 0) (ha₀ : a₀ ≠ 0) (ha' : ‖a‖ < stepRad N) (ha₀' : ‖a₀‖ < stepRad N) (x : (pairSc ℓ δ h0 hmono ι) m) :
    ctOp ℓ δ h0 hmono hf a m (pairShear ℓ δ h0 hmono ι χ θ m x) = pairShear ℓ δ h0 hmono ι χ θ m (ctOp ℓ δ h0 hmono hf a₀ m x) :=
  block_shear hk h hR hϑ hχ hf hf hN ha ha₀ ha' ha₀' x

/-- **The projection `π̂_a`.** -/
theorem rhoOp_shear (hk : 2 ≤ ℓ + m) (ha : a ≠ 0) (ha₀ : a₀ ≠ 0) (ha' : ‖a‖ < 1 / 2) (ha₀' : ‖a₀‖ < 1 / 2) (x : (pairSc ℓ δ h0 hmono ι) m) :
    rhoOp ℓ δ h0 hmono hβ a m (pairShear ℓ δ h0 hmono ι χ θ m x) = pairShear ℓ δ h0 hmono ι χ θ m (rhoOp ℓ δ h0 hmono hβ a₀ m x) := by
  have h1 := isGluOp_rhoOp (h0 := h0) (hmono := hmono) (ι := ι) hk hβ ha ha'
  have h2 := isGluOp_rhoOp (h0 := h0) (hmono := hmono) (ι := ι) hk hβ ha₀ ha₀'
  rw [← hR] at h2
  refine h1.shear h2 h hϑ (fun s hs => hχ _ ?_) (fun s hs => hχ _ ?_) x
  · by_contra hn
    exact hs (by rw [hβ.zero_of_ge (by linarith), mul_zero])
  · by_contra hn
    refine hs ?_
    rw [hβ.zero_of_ge (by linarith)]
    norm_num [F3]

end Shear

/-! ## 4. The terms of rank one -/

variable {κ : Type} [Fintype κ]

/-- The values of the terms of rank one. -/
theorem rkOp_pr (hf : IsStep f c N) (ℓ' : ℕ) (hℓ : 2 ≤ ℓ) (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (u v : Cyl ℓ δ h0 hmono κ m) :
    rkOp ℓ δ h0 hmono hf ℓ' hℓ a m (pr m u v) = pr (ℓ := ℓ') m
      (fun j => (trH (by omega : 1 ≤ ℓ + m) (glLength a / 2) (u j) + trH (by omega : 1 ≤ ℓ + m) (-(glLength a / 2)) (v j)) •
        stepVec hf (ℓ' + m) (δ_nonneg δ h0 hmono m) (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (glLength a / 2))
      fun j => (trH (by omega : 1 ≤ ℓ + m) (glLength a / 2) (u j) + trH (by omega : 1 ≤ ℓ + m) (-(glLength a / 2)) (v j)) •
        stepVec hf (ℓ' + m) (δ_nonneg δ h0 hmono m) (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) (glLength a / 2) := by
  have e1 := fun j => avX_mk (h0 := h0) (hmono := hmono) (hℓ := hℓ) ha ha' m (u j)
  have e2 := fun j => avY_mk (h0 := h0) (hmono := hmono) (hℓ := hℓ) ha ha' m (v j)
  rw [rkOp, blockOp_apply]
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · change stepP hf ℓ' δ h0 hmono (glLength a / 2) m (avX ℓ δ h0 hmono hℓ a m (qPo ℓ δ h0 hmono m (u j))) +
      stepP hf ℓ' δ h0 hmono (glLength a / 2) m (avY ℓ δ h0 hmono hℓ a m (qNo ℓ δ h0 hmono m (v j))) = qPo ℓ' δ h0 hmono m _
    rw [e1, e2, map_smul]
    exact (add_smul (R := ℝ) (M := (scHalfPosOff ℓ' δ h0 hmono) m) _ _ (qPo ℓ' δ h0 hmono m (stepVec hf (ℓ' + m) (δ_nonneg δ h0 hmono m) (Or.inl rfl) (glLength a / 2)))).symm
  · change stepN hf ℓ' δ h0 hmono (glLength a / 2) m (avY ℓ δ h0 hmono hℓ a m (qNo ℓ δ h0 hmono m (v j))) +
      stepN hf ℓ' δ h0 hmono (glLength a / 2) m (avX ℓ δ h0 hmono hℓ a m (qPo ℓ δ h0 hmono m (u j))) = qNo ℓ' δ h0 hmono m _
    rw [e1, e2, map_smul]
    exact (add_comm _ _).trans (add_smul (R := ℝ) (M := (scHalfNegOff ℓ' δ h0 hmono) m) _ _ (qNo ℓ' δ h0 hmono m (stepVec hf (ℓ' + m) (δ_nonneg δ h0 hmono m) (Or.inr rfl) (glLength a / 2)))).symm

lemma evC_shearCyl_of_s (h : IsShearProfile χ) (θ : ℝ) {φ : ℝ → ℝ} {u : H (ℓ + m) (δ_nonneg δ h0 hmono m)} (hu : ∀ y, evC hk u y = φ y.1) (y : ℝ × ℝ) :
    evC hk (shearCyl ℓ δ h0 hmono χ θ m u) y = evC hk u y := (congrFun (evC_shearCyl h hk θ u) y).trans ((hu _).trans (hu y).symm)

lemma evC_stepVec (hf : IsStep f c N) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (r : ℝ) (y : ℝ × ℝ) :
    evC hk (stepVec hf (ℓ + m) (δ_nonneg δ h0 hmono m) hε r) y = trCut (ε * y.1) * f (ε * y.1 - r) := by
  have ht := isTest_step hf hε r
  exact congrFun (evC_eq hk _ ht.smooth.continuous (fun s t => rfl) (Neck.val_toH (m := ℓ + m) (hδ := δ_nonneg δ h0 hmono m) ht)) y

/-- **The shears do not change the values of the terms of rank one.** -/
theorem shear_rkOp (h : IsShearProfile χ) (θ : ℝ) (hf : IsStep f c N) (ℓ' : ℕ) (hℓ : 2 ≤ ℓ) (hℓ' : 2 ≤ ℓ') (ha' : ‖a‖ < 1 / 2) (x : (pairSc ℓ δ h0 hmono κ) m) :
    pairShear ℓ' δ h0 hmono κ χ θ m (rkOp ℓ δ h0 hmono hf ℓ' hℓ a m x) = rkOp ℓ δ h0 hmono hf ℓ' hℓ a m x := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [rkOp_zero, map_zero]
  obtain ⟨u, v, rfl⟩ := exists_pr m x
  have hk' : 2 ≤ ℓ' + m := by omega
  rw [rkOp_pr (by omega) hf ℓ' hℓ ha ha', pairShear_pr h]
  refine pr_congr hk' (fun _ _ _ => rfl) fun i y _ => ?_
  exact evC_shearCyl_of_s hk' h θ (φ := fun s => (trH (by omega : 1 ≤ ℓ + m) (glLength a / 2) (u i) + trH (by omega : 1 ≤ ℓ + m) (-(glLength a / 2)) (v i)) * (trCut (-1 * s) * f (-1 * s - glLength a / 2)))
    (fun y => (evC_smul' hk' _ _ y).trans (congrArg _ (evC_stepVec (h0 := h0) (hmono := hmono) hk' hf _ _ y))) y

/-- The terms of rank one depend on the length only. -/
theorem rkOp_eq_of_norm (hf : IsStep f c N) (ℓ' : ℕ) (hℓ : 2 ≤ ℓ) (h0a : a = 0 ↔ a₀ = 0) (hR : glLength a = glLength a₀) (ha' : ‖a‖ < 1 / 2) (ha₀' : ‖a₀‖ < 1 / 2) (x : (pairSc ℓ δ h0 hmono κ) m) :
    rkOp ℓ δ h0 hmono hf ℓ' hℓ a m x = rkOp ℓ δ h0 hmono hf ℓ' hℓ a₀ m x := by
  rcases eq_or_ne a 0 with ha | ha
  · rw [ha, h0a.1 ha]
  obtain ⟨u, v, rfl⟩ := exists_pr m x
  rw [rkOp_pr (by omega) hf ℓ' hℓ ha ha', rkOp_pr (by omega) hf ℓ' hℓ (fun h => ha (h0a.2 h)) ha₀', hR]

/-- **The terms of rank one after a shear**: the averages on the circle `s = -R/2` do not change, if `χ` is `1` there; more generally for two elements which differ there by a rotation. -/
theorem rkOp_congr (hf : IsStep f c N) (ℓ' : ℕ) (hℓ : 2 ≤ ℓ) (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (hk : 2 ≤ ℓ + m) {u v v' : Cyl ℓ δ h0 hmono κ m} {θ : ℝ}
    (hv : ∀ j t, evC hk (v' j) (-(glLength a / 2), t) = evC hk (v j) (-(glLength a / 2), t + θ)) :
    rkOp ℓ δ h0 hmono hf ℓ' hℓ a m (pr m u v') = rkOp ℓ δ h0 hmono hf ℓ' hℓ a m (pr m u v) := by
  have key : ∀ w : H (ℓ + m) (δ_nonneg δ h0 hmono m), trH (by omega : 1 ≤ ℓ + m) (-(glLength a / 2)) w = ∫ t in (0 : ℝ)..1, evC hk w (-(glLength a / 2), t) := fun w =>
    SFT.trH_eq_integral (h0 := h0) (hmono := hmono) hℓ _ w
  have e : ∀ j, trH (by omega : 1 ≤ ℓ + m) (-(glLength a / 2)) (v' j) = trH (by omega : 1 ≤ ℓ + m) (-(glLength a / 2)) (v j) := fun j => by
    rw [key, key]
    simp only [hv]
    have hp : Function.Periodic (fun t => evC hk (v j) (-(glLength a / 2), t)) 1 := fun t => evC_per hk _ _ t
    rw [intervalIntegral.integral_comp_add_right (fun t => evC hk (v j) (-(glLength a / 2), t)), zero_add, add_comm 1 θ, hp.intervalIntegral_add_eq θ 0, zero_add]
  rw [rkOp_pr hk hf ℓ' hℓ ha ha', rkOp_pr hk hf ℓ' hℓ ha ha']
  simp only [e]

end Ops

end SFT.Filler
