import SFT.Filler.SectionCRHat
import SFT.Building.FilledNecksLocal

/-!
# The change of the target on a neck as an sc-smooth family of operators

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.7 and Proposition 2.6.8.

`Θ_a = 1 + D_a`, `Θ'_a = 1 - D_a`, with `D_a = 𝑓̂_a ⊕̂_a - π̂_a`.

* `gaugeDiff`: the sc-operators `D_a`; `gaugeSc`, `gaugeInvSc`: `Θ_a` and its inverse as sc-operators, with the functions `gaugeOp`, `gaugeInv` on the levels.
* **`isScFam_gaugeSc`**, **`isScFam_gaugeInvSc`**: these families are sc-smooth in the gluing parameter for `|a| < 1/4`, `a = 0` included, also on the shifted scale; **`isScSmooth_gaugeOp`**, **`isScSmooth_gaugeInv`**: the maps
  `(a, x) ↦ Θ_a x`, `(a, x) ↦ Θ'_a x`.
* `gaugeDiff_values`: `D_a x` is zero for `s ≤ R/2 - 1`; `gaugeDiff_congr`: `D_a x` depends only on the values of `x` for `s > S`, if `S ≤ R/2 - 3`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT.Filler

variable {ι : Type} [Fintype ι] {ℓ : ℕ} (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-! ## 1. The operators -/

/-- `D_a = 𝑓̂_a ⊕̂_a - π̂_a`. -/
def gaugeDiff (a : ℂ) : ScOperator (pairSc ℓ δ h0 hmono (Option ι)) (pairSc ℓ δ h0 hmono (Option ι)) := SFT.gluCut ℓ δ h0 hmono hβ (Option ι) a + smulSc (-1) (rhoOp ℓ δ h0 hmono hβ a)

/-- `Θ_a = 1 + D_a`. -/
def gaugeSc (a : ℂ) : ScOperator (pairSc ℓ δ h0 hmono (Option ι)) (pairSc ℓ δ h0 hmono (Option ι)) := ScOperator.id _ + gaugeDiff δ h0 hmono hβ a

/-- `Θ'_a = 1 - D_a`. -/
def gaugeInvSc (a : ℂ) : ScOperator (pairSc ℓ δ h0 hmono (Option ι)) (pairSc ℓ δ h0 hmono (Option ι)) := ScOperator.id _ + smulSc (-1) (gaugeDiff δ h0 hmono hβ a)

variable {δ h0 hmono} {m : ℕ}

lemma gaugeDiff_apply (a : ℂ) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) :
    gaugeDiff δ h0 hmono hβ a m x = SFT.gluCut ℓ δ h0 hmono hβ (Option ι) a m x - rhoOp ℓ δ h0 hmono hβ a m x := by
  rw [gaugeDiff, ScOperator.add_apply, sub_eq_add_neg]
  exact congrArg _ (neg_one_smul ℝ (rhoOp ℓ δ h0 hmono hβ a m x))

lemma gaugeSc_eq (a : ℂ) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : gaugeSc δ h0 hmono hβ a m x = x + gaugeDiff δ h0 hmono hβ a m x := by
  rw [gaugeSc, ScOperator.add_apply]; rfl

lemma gaugeInvSc_eq (a : ℂ) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : gaugeInvSc δ h0 hmono hβ a m x = x - gaugeDiff δ h0 hmono hβ a m x := by
  rw [gaugeInvSc, ScOperator.add_apply, sub_eq_add_neg]
  exact congrArg (x + ·) (neg_one_smul ℝ (gaugeDiff δ h0 hmono hβ a m x))

/-- On the levels it is `gaugeOp`. -/
lemma gaugeSc_apply (a : ℂ) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : gaugeSc δ h0 hmono hβ a m x = gaugeOp δ hmono hβ h0 a m x := by
  rw [gaugeSc_eq, gaugeDiff_apply, gaugeOp]; abel

lemma gaugeInvSc_apply (a : ℂ) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : gaugeInvSc δ h0 hmono hβ a m x = gaugeInv δ hmono hβ h0 a m x := by
  rw [gaugeInvSc_eq, gaugeDiff_apply, gaugeInv]; abel

theorem gaugeInvSc_gaugeSc {a : ℂ} (ha : ‖a‖ < 1 / 4) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : gaugeInvSc δ h0 hmono hβ a m (gaugeSc δ h0 hmono hβ a m x) = x := by
  rw [gaugeSc_apply, gaugeInvSc_apply, gaugeInv_gaugeOp ha]

theorem gaugeSc_gaugeInvSc {a : ℂ} (ha : ‖a‖ < 1 / 4) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : gaugeSc δ h0 hmono hβ a m (gaugeInvSc δ h0 hmono hβ a m x) = x := by
  rw [gaugeSc_apply, gaugeInvSc_apply, gaugeOp_gaugeInv ha]

lemma gaugeDiff_zero (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : gaugeDiff δ h0 hmono hβ 0 m x = 0 := by rw [gaugeDiff_apply, SFT.gluCut_zero, rhoOp_zero, sub_self]

/-! ## 2. The families are sc-smooth -/

theorem isScFam_gaugeDiff (n : ℕ) : IsScFam n ℂ (pairSc ℓ δ h0 hmono (Option ι)) (pairSc ℓ δ h0 hmono (Option ι)) (ball 0 (1 / 4)) (gaugeDiff δ h0 hmono hβ) :=
  ((SFT.isScFam_gluCut hβ n).mono (ball_subset_ball (SFT.quarter_le_stepRad (by norm_num)))).add
    (((isScFam_rhoOp ℓ δ h0 hmono hβ n).mono (ball_subset_ball (by norm_num))).sandwich (smulSc (-1) (ScOperator.id _)) (ScOperator.id _))

/-- **`Θ_a` is an sc-smooth family of sc-operators**, `a = 0` included. The family on the shifted scale is `(isScFam_gaugeSc hβ n).shift`. -/
theorem isScFam_gaugeSc (n : ℕ) : IsScFam n ℂ (pairSc ℓ δ h0 hmono (Option ι)) (pairSc ℓ δ h0 hmono (Option ι)) (ball 0 (1 / 4)) (gaugeSc δ h0 hmono hβ) :=
  (isScFam_const n _ (ScOperator.id _)).add (isScFam_gaugeDiff hβ n)

/-- **`Θ'_a` is an sc-smooth family of sc-operators**, `a = 0` included. -/
theorem isScFam_gaugeInvSc (n : ℕ) : IsScFam n ℂ (pairSc ℓ δ h0 hmono (Option ι)) (pairSc ℓ δ h0 hmono (Option ι)) (ball 0 (1 / 4)) (gaugeInvSc δ h0 hmono hβ) :=
  (isScFam_const n _ (ScOperator.id _)).add ((isScFam_gaugeDiff hβ n).sandwich (smulSc (-1) (ScOperator.id _)) (ScOperator.id _))

/-- **`(a, x) ↦ Θ_a x` is sc-smooth**, for `|a| < 1/4`, `a = 0` included. -/
theorem isScSmooth_gaugeOp : IsScSmooth (E := (ScBanach.const ℂ).prod (pairSc ℓ δ h0 hmono (Option ι))) (F := pairSc ℓ δ h0 hmono (Option ι)) (ball (0 : ℂ) (1 / 4) ×ˢ univ)
    fun q => gaugeOp δ hmono hβ h0 q.1 0 q.2 := by
  have h1 := SFT.isScSmooth_famMap isOpen_ball fun n => isScFam_gaugeSc (ι := ι) (ℓ := ℓ) (h0 := h0) (hmono := hmono) hβ n
  have e : (ball (0 : ℂ) (1 / 4) ×ˢ univ : Set (((ScBanach.const ℂ).prod (pairSc ℓ δ h0 hmono (Option ι))) 0)) = {q | q.1 ∈ ball (0 : ℂ) (1 / 4)} := by ext q; simp
  rw [e, show (fun q : ((ScBanach.const ℂ).prod (pairSc ℓ δ h0 hmono (Option ι))) 0 => gaugeOp δ hmono hβ h0 q.1 0 q.2) = fun q => gaugeSc δ h0 hmono hβ q.1 0 q.2 from funext fun q => (gaugeSc_apply hβ _ _).symm]
  exact h1

/-- **`(a, x) ↦ Θ'_a x` is sc-smooth**, for `|a| < 1/4`, `a = 0` included. -/
theorem isScSmooth_gaugeInv : IsScSmooth (E := (ScBanach.const ℂ).prod (pairSc ℓ δ h0 hmono (Option ι))) (F := pairSc ℓ δ h0 hmono (Option ι)) (ball (0 : ℂ) (1 / 4) ×ˢ univ)
    fun q => gaugeInv δ hmono hβ h0 q.1 0 q.2 := by
  have h1 := SFT.isScSmooth_famMap isOpen_ball fun n => isScFam_gaugeInvSc (ι := ι) (ℓ := ℓ) (h0 := h0) (hmono := hmono) hβ n
  have e : (ball (0 : ℂ) (1 / 4) ×ˢ univ : Set (((ScBanach.const ℂ).prod (pairSc ℓ δ h0 hmono (Option ι))) 0)) = {q | q.1 ∈ ball (0 : ℂ) (1 / 4)} := by ext q; simp
  rw [e, show (fun q : ((ScBanach.const ℂ).prod (pairSc ℓ δ h0 hmono (Option ι))) 0 => gaugeInv δ hmono hβ h0 q.1 0 q.2) = fun q => gaugeInvSc δ h0 hmono hβ q.1 0 q.2 from funext fun q => (gaugeInvSc_apply hβ _ _).symm]
  exact h1

/-! ## 3. The operators are local -/

variable {a : ℂ} {hk : 2 ≤ ℓ + m}

/-- `𝑓̂_a ⊕̂_a` does not change the functions for `s ≤ R/2 - 1`. -/
lemma gluCut_far (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 4) {x : (pairSc ℓ δ h0 hmono (Option ι)) m} {f g : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : IsRep hk x f)
    (hg : IsRep hk (SFT.gluCut ℓ δ h0 hmono hβ (Option ι) a m x) g) (b : Bool) {y : ℝ × ℝ} (hs : 0 < y.1) (hs' : y.1 ≤ glLength a / 2 - 1) : g b y = f b y := by
  have hR := SFT.Orbit.three_lt_glLength ha ha'
  obtain ⟨h1, h2⟩ := gluCut_values hβ ha ha' hk hf hg y.2 hs (by linarith)
  have e1 : β (y.1 - glLength a / 2 - 2) = 1 := hβ.one_of_le _ (by linarith)
  have e2 : β (y.1 - glLength a / 2) = 1 := hβ.one_of_le _ (by linarith)
  have e3 : β (glLength a / 2 - y.1) = 0 := hβ.zero_of_ge (by linarith)
  cases b
  · exact h2.trans (by rw [e1, e3]; simp)
  · exact h1.trans (by rw [e1, e2]; simp)

/-- **`D_a x` is zero for `s ≤ R/2 - 1`.** -/
theorem gaugeDiff_values (ha' : ‖a‖ < 1 / 4) {x : (pairSc ℓ δ h0 hmono (Option ι)) m} {g : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hg : IsRep hk (gaugeDiff δ h0 hmono hβ a m x) g) (b : Bool) {y : ℝ × ℝ}
    (hs : 0 < y.1) (hs' : a ≠ 0 → y.1 ≤ glLength a / 2 - 1) : g b y = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [gaugeDiff_zero] at hg
    have h1 := (by simpa using hg.lin hg 1 : IsRep hk 0 _)
    simpa using hg.eq_on h1 b hs
  obtain ⟨f, hf⟩ := exists_isRep_one hk x
  obtain ⟨f₁, h1⟩ := exists_isRep_one hk (SFT.gluCut ℓ δ h0 hmono hβ (Option ι) a m x)
  obtain ⟨f₂, h2⟩ := exists_isRep_one hk (rhoOp ℓ δ h0 hmono hβ a m x)
  have h3 := h2.lin h1 (-1)
  rw [show (-1 : ℝ) • rhoOp ℓ δ h0 hmono hβ a m x + SFT.gluCut ℓ δ h0 hmono hβ (Option ι) a m x = gaugeDiff δ h0 hmono hβ a m x by rw [gaugeDiff_apply]; module] at h3
  have e1 := gluCut_far hβ ha ha' hf h1 b hs (hs' ha)
  have e2 := gluCut_far (g := f₁) hβ ha ha' h2 (by rw [gluCut_rhoOp hβ ha']; exact h1) b hs (hs' ha)
  rw [hg.eq_on h3 b hs, ← e2, neg_one_smul, neg_add_cancel]

/-- Two pairs whose functions agree for `s > S` are near. -/
theorem nearAt_of_isRep {S : ℝ} (hS : 0 ≤ S) {x x' : (pairSc ℓ δ h0 hmono (Option ι)) m} {f f' : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : IsRep hk x f) (hf' : IsRep hk x' f')
    (e : ∀ b (y : ℝ × ℝ), S < y.1 → f b y = f' b y) : NearAt S x x' := by
  obtain ⟨u, v, rfl, h1⟩ := hf.ex
  obtain ⟨u', v', rfl, h2⟩ := hf'.ex
  refine (nearAt_pr hk hS u v u' v').2 ⟨fun i y hy => ?_, fun i y hy => ?_⟩
  · have h3 := e true y hy
    rw [(h1 y (hS.trans_lt hy)).1, (h2 y (hS.trans_lt hy)).1] at h3
    exact congrFun ((SFT.Orbit.vecE ι).injective h3) i
  · have hy' : S < (-y).1 := by rw [Prod.fst_neg]; linarith
    have h3 := e false (-y) hy'
    rw [(h1 _ (hS.trans_lt hy')).2, (h2 _ (hS.trans_lt hy')).2, neg_neg] at h3
    exact congrFun ((SFT.Orbit.vecE ι).injective h3) i

/-- **`D_a x` depends only on the functions of `x` for `s > S`**, if `S ≤ R/2 - 3`. -/
theorem gaugeDiff_congr (ha' : ‖a‖ < 1 / 4) {S : ℝ} (hS : 0 ≤ S) (hR : a ≠ 0 → S ≤ glLength a / 2 - 3) {x x' : (pairSc ℓ δ h0 hmono (Option ι)) m} {f f' : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι}
    (hf : IsRep hk x f) (hf' : IsRep hk x' f') (e : ∀ b (y : ℝ × ℝ), S < y.1 → f b y = f' b y) : gaugeDiff δ h0 hmono hβ a m x = gaugeDiff δ h0 hmono hβ a m x' := by
  have h1 := nearAt_of_isRep hS hf hf' e
  have h2 := (h1.gluCut hβ ha' hS hR hk).add ((h1.rhoOp hβ ha' hS hR hk).smul (-1))
  have h3 : ∀ z : (pairSc ℓ δ h0 hmono (Option ι)) m, SFT.gluCut ℓ δ h0 hmono hβ (Option ι) a m z + (-1 : ℝ) • rhoOp ℓ δ h0 hmono hβ a m z = gaugeDiff δ h0 hmono hβ a m z := fun z => by rw [gaugeDiff_apply]; module
  rw [h3, h3] at h2
  obtain ⟨g, hg⟩ := exists_isRep_one hk (gaugeDiff δ h0 hmono hβ a m x)
  obtain ⟨g', hg'⟩ := exists_isRep_one hk (gaugeDiff δ h0 hmono hβ a m x')
  refine hg.unique hg' fun b y hy => ?_
  by_cases hy' : a ≠ 0 → y.1 ≤ glLength a / 2 - 1
  · rw [gaugeDiff_values hβ ha' hg b hy hy', gaugeDiff_values hβ ha' hg' b hy hy']
  · push Not at hy'
    exact h2.eq_rep hS hg hg' b (by linarith [hR hy'.1, hy'.2])

end SFT.Filler
