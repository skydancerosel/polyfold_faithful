import SFT.Filler.SectionCRValues
import SFT.Filler.OrbitDecorations

/-!
# The two projections on a neck, and the Cauchy–Riemann part for the fibres of the bundle

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.7 and Proposition 2.6.8.

On a neck there are two projections with the kernel `ker ⊕̂_a`: `π̂_a` (`rhoOp`), along `ker ⊕̂_a` onto `ker ⊖̂_a`, and `𝑓̂_a ⊕̂_a` (`gluCut`), whose fixed points are the fibres of the bundle in the reading `HatEq`.

* `gluCut_rhoOp`, `rhoOp_gluCut`: `κ ρ = κ` and `ρ κ = ρ`, `κ = 𝑓̂_a ⊕̂_a`, `ρ = π̂_a`.
* **`zero_of_fixed`**: a pair fixed by both is zero for `0 < |s - R/2| < 1`; `crPart_ne`: so `crPart` is not in the fibre, unless the form is zero there.
* `crPartH`: the Cauchy–Riemann part with values in the fibres; `crPartH_eq`: `crPartH = κ (crPart)`, `crPart = ρ (crPartH)`.
* `gaugeOp`: `Θ_a = κ + 1 - ρ` with the inverse `Θ'_a = ρ + 1 - κ`; **`gaugeOp_fillLvl`**: `Θ_a (fillLvl) = crPartH + G`, so the two filled operators differ by a linear isomorphism of the target which is the identity for `a = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Orbit (vecE CRData dbarAt DerivPair SobModel)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

/-! ## 1. The two projections -/

section Two

variable {ι : Type} [Fintype ι] {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {m : ℕ} {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ}

/-- `⊕_a (F₃(β) w, F₄(β) w) = w`. -/
lemma plusRep_hat {n : ℕ} {d : ℝ} {hd : 0 ≤ d} (R ϑ : ℝ) (w : H n hd) :
    SFT.plusRep hβ R ϑ (mulHL _ (m3 hβ R n) w) (shH (-R) (-ϑ) (mulHL _ (m4 hβ R n) w)) = w := by
  have e : shH R ϑ (shH (-R) (-ϑ) (mulHL _ (m4 hβ R n) w)) = mulHL _ (m4 hβ R n) w := by
    have := shH_shH (hδ := hd) (-R) (-ϑ) (mulHL _ (m4 hβ R n) w)
    rwa [neg_neg, neg_neg] at this
  rw [SFT.plusRep, e]
  have := comb_add (m1 hβ R n) (m3 hβ R n) (m2 hβ R n) (m4 hβ R n) (k := 1) (fun s => ?_) w
  · rw [this, one_smul]
  · have hp : 0 < βa β R s ^ 2 + (1 - βa β R s) ^ 2 := by nlinarith [sq_nonneg (2 * βa β R s - 1)]
    simp only [F3, F4]; field_simp; try ring

/-- `𝑓̂_a ⊕̂_a π̂_a = 𝑓̂_a ⊕̂_a`. -/
theorem gluCut_rhoOp (ha' : ‖a‖ < 1 / 4) (x : (pairSc ℓ δ h0 hmono ι) m) :
    SFT.gluCut ℓ δ h0 hmono hβ ι a m (rhoOp ℓ δ h0 hmono hβ a m x) = SFT.gluCut ℓ δ h0 hmono hβ ι a m x := by
  rcases eq_or_ne a 0 with rfl | h
  · rw [rhoOp_zero]
  have h1 : ‖a‖ < SFT.stepRad 3 := ha'.trans_le (SFT.quarter_le_stepRad (by norm_num))
  obtain ⟨u, v, rfl⟩ := SFT.pairMk_surjective m x
  rw [rhoOp_pairMk hβ h (by linarith), SFT.gluCut_mk hβ h h1, SFT.gluCut_mk hβ h h1]
  simp only [plusRep_hat]

/-- `π̂_a 𝑓̂_a ⊕̂_a = π̂_a`. -/
theorem rhoOp_gluCut (ha' : ‖a‖ < 1 / 4) (x : (pairSc ℓ δ h0 hmono ι) m) :
    rhoOp ℓ δ h0 hmono hβ a m (SFT.gluCut ℓ δ h0 hmono hβ ι a m x) = rhoOp ℓ δ h0 hmono hβ a m x := by
  rcases eq_or_ne a 0 with rfl | h
  · rw [SFT.gluCut_zero]
  obtain ⟨u, v, rfl⟩ := SFT.pairMk_surjective m x
  rw [SFT.gluCut_mk hβ h (ha'.trans_le (SFT.quarter_le_stepRad (by norm_num))), rhoOp_pairMk hβ h (by linarith), rhoOp_pairMk hβ h (by linarith)]
  simp only [SFT.plusRep_mul]

/-- The first function of `π̂_a x` for `0 < s < R`. -/
theorem rhoOp_values (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 4) {x : (pairSc ℓ δ h0 hmono (Option ι)) m} {f g : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hk : 2 ≤ ℓ + m) (hf : IsRep hk x f)
    (hg : IsRep hk (rhoOp ℓ δ h0 hmono hβ a m x) g) {s : ℝ} (t : ℝ) (hs : 0 < s) (hs' : s < glLength a) :
    g true (s, t) = F3 (β (s - glLength a / 2)) • (β (s - glLength a / 2) • f true (s, t) + (1 - β (s - glLength a / 2)) • f false (glLength a - s, glTwist a - t)) := by
  have hR : 0 < glLength a - s := by linarith
  refine (vecE ι).symm.injective (funext fun o => ?_)
  have h1 := (SFT.PairEnds.isRep_fnC hg (y := (s, t)) hs o).1
  have h2 := (SFT.PairEnds.isRep_fnC hf (y := (s, t)) hs o).1
  have h3 := (SFT.PairEnds.isRep_fnC hf (y := (glLength a - s, glTwist a - t)) hR o).2
  simp only [map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [← h1, ← h2, ← h3]
  obtain ⟨u, v, rfl⟩ := SFT.pairMk_surjective m x
  rw [rhoOp_pairMk hβ ha (by linarith)]
  change SFT.fnC (Ici 0) (SFT.Orbit.modP ℓ δ h0 hmono) hk (qPo ℓ δ h0 hmono m _) _ = _ * (_ * SFT.fnC (Ici 0) (SFT.Orbit.modP ℓ δ h0 hmono) hk (qPo ℓ δ h0 hmono m _) _ +
    _ * SFT.fnC (Iic 0) (SFT.Orbit.modN ℓ δ h0 hmono) hk (qNo ℓ δ h0 hmono m _) _)
  rw [SFT.fnC_modP_mk, SFT.fnC_modP_mk, SFT.fnC_modN_mk, SFT.repC_mulHL, SFT.repC_plusRep]
  have e : ((s - glLength a, (t : S¹) - ((glTwist a : ℝ) : S¹)) : ℝ × S¹) = (-(glLength a - s), ((-(glTwist a - t) : ℝ) : S¹)) :=
    Prod.ext (neg_sub _ _).symm ((AddCircle.coe_sub _ _ _).symm.trans (congrArg _ (neg_sub _ _).symm))
  exact congrArg (fun q => F3 (β (s - glLength a / 2)) * (β (s - glLength a / 2) * _ + (1 - β (s - glLength a / 2)) * SFT.repC hk (v o) q)) e

include hβ in
lemma F3_ne_one {s : ℝ} (h : |s| < 1) (h0 : s ≠ 0) : F3 (β s) ≠ 1 := fun e => by
  obtain ⟨c1, c2⟩ := abs_lt.1 h
  have hp : 0 < β s ^ 2 + (1 - β s) ^ 2 := by nlinarith [sq_nonneg (2 * β s - 1)]
  rw [F3, div_eq_one_iff_eq hp.ne'] at e
  have h1 : (β s - 1) * (2 * β s - 1) = 0 := by linear_combination -e
  have hanti : StrictAntiOn β (Icc (-1) 1) := strictAntiOn_of_deriv_neg (convex_Icc _ _) hβ.smooth.continuous.continuousOn (by rw [interior_Icc]; exact hβ.deriv_neg)
  have hz : β 0 = 1 / 2 := by have := hβ.symm 0; rw [neg_zero] at this; linarith
  rcases mul_eq_zero.1 h1 with h2 | h2
  · have := hanti (left_mem_Icc.2 (by norm_num)) ⟨c1.le, c2.le⟩ c1
    rw [hβ.one_of_le _ le_rfl] at this; linarith
  · exact h0 (hanti.injOn ⟨c1.le, c2.le⟩ ⟨by norm_num, by norm_num⟩ (by rw [hz]; linarith))

/-- **A pair fixed by both projections is zero for `0 < |s - R/2| < 1`.** -/
theorem zero_of_fixed (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 4) (hk : 2 ≤ ℓ + m) {x : (pairSc ℓ δ h0 hmono (Option ι)) m} {f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : IsRep hk x f)
    (h1 : SFT.gluCut ℓ δ h0 hmono hβ (Option ι) a m x = x) (h2 : rhoOp ℓ δ h0 hmono hβ a m x = x) {s : ℝ} (t : ℝ) (hs : |s - glLength a / 2| < 1) (hs' : s ≠ glLength a / 2) :
    f true (s, t) = 0 := by
  have hR3 : 3 < glLength a / 2 := SFT.Orbit.three_lt_glLength ha ha'
  obtain ⟨c1, c2⟩ := abs_lt.1 hs
  have h3 := (gluCut_values hβ ha ha' hk hf (by rw [h1]; exact hf) t (s := s) (by linarith) (by linarith)).1
  have h4 := rhoOp_values hβ ha ha' hk hf (by rw [h2]; exact hf) t (s := s) (by linarith) (by linarith)
  rw [hβ.one_of_le _ (by linarith), one_smul] at h3
  rw [← h3] at h4
  by_contra h
  have h5 : (F3 (β (s - glLength a / 2)) - 1) • f true (s, t) = 0 := by rw [sub_smul, one_smul, ← h4, sub_self]
  rcases smul_eq_zero.1 h5 with h6 | h6
  · exact F3_ne_one hβ hs (sub_ne_zero.2 hs') (sub_eq_zero.1 h6)
  · exact h h6

end Two

/-! ## 2. The Cauchy–Riemann part with values in the fibres -/

section CR

variable {P ι κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype ι] [Fintype κ] [DecidableEq κ] (N : NeckData P (Option ι) κ) (Dx Dy : CRData P ι)
  {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The Cauchy–Riemann part in the reading of the fibres**: `𝑓̂_a ⊕̂_a` of the Cauchy–Riemann operators of the two halves of the glued map of `π_v h`. In `crPart` the outer operator is `π̂_a`. -/
def crPartH (m : ℕ) (v : P) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) : (pairSc ℓ δ h0.le hmono (Option ι)) m :=
  SFT.gluCut ℓ δ h0.le hmono hβ (Option ι) (N.a v) m
    (crPair Dx Dy hℓ δ h0 hmono m (v, SFT.gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a v) m (N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ v m h)))

variable {N Dx Dy hℓ δ h0 hmono hβ} {m : ℕ} {v : P}

theorem crPartH_eq (ha : ‖N.a v‖ < 1 / 4) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) :
    crPartH N Dx Dy hℓ δ h0 hmono hβ m v h = SFT.gluCut ℓ δ h0.le hmono hβ (Option ι) (N.a v) m (crPart N Dx Dy hℓ δ h0 hmono hβ m v h) := (gluCut_rhoOp hβ ha _).symm

theorem crPart_eq (ha : ‖N.a v‖ < 1 / 4) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) :
    crPart N Dx Dy hℓ δ h0 hmono hβ m v h = rhoOp ℓ δ h0.le hmono hβ (N.a v) m (crPartH N Dx Dy hℓ δ h0 hmono hβ m v h) := (rhoOp_gluCut hβ ha _).symm

/-- For `a = 0` there is no difference. -/
theorem crPartH_of_zero (ha : N.a v = 0) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) : crPartH N Dx Dy hℓ δ h0 hmono hβ m v h = crPart N Dx Dy hℓ δ h0 hmono hβ m v h := by
  rw [crPartH, crPart, ha, SFT.gluCut_zero (ℓ := ℓ), rhoOp_zero]

/-- **The comparison of the two readings**: if the pair `crPart` is in the fibre, then it is zero for `0 < |s - R/2| < 1`. -/
theorem crPart_zero_of_fixed (ha : N.a v ≠ 0) (ha' : ‖N.a v‖ < 1 / 4) (hk : 2 ≤ ℓ + m) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m)
    (h1 : SFT.gluCut ℓ δ h0.le hmono hβ (Option ι) (N.a v) m (crPart N Dx Dy hℓ δ h0 hmono hβ m v h) = crPart N Dx Dy hℓ δ h0 hmono hβ m v h) {f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι}
    (hf : IsRep hk (crPart N Dx Dy hℓ δ h0 hmono hβ m v h) f) {s : ℝ} (t : ℝ) (hs : |s - glLength (N.a v) / 2| < 1) (hs' : s ≠ glLength (N.a v) / 2) : f true (s, t) = 0 :=
  zero_of_fixed hβ ha ha' hk hf h1 (rhoOp_idem hβ (by linarith) _ _) t hs hs'

variable (δ hmono hβ) in
/-- `Θ_a = 𝑓̂_a ⊕̂_a + 1 - π̂_a`. -/
def gaugeOp (h0 : 0 ≤ δ 0) (a : ℂ) (m : ℕ) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : (pairSc ℓ δ h0 hmono (Option ι)) m :=
  SFT.gluCut ℓ δ h0 hmono hβ (Option ι) a m x + (x - rhoOp ℓ δ h0 hmono hβ a m x)

variable (δ hmono hβ) in
/-- `Θ'_a = π̂_a + 1 - 𝑓̂_a ⊕̂_a`. -/
def gaugeInv (h0 : 0 ≤ δ 0) (a : ℂ) (m : ℕ) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : (pairSc ℓ δ h0 hmono (Option ι)) m :=
  rhoOp ℓ δ h0 hmono hβ a m x + (x - SFT.gluCut ℓ δ h0 hmono hβ (Option ι) a m x)

theorem gaugeInv_gaugeOp {h0 : 0 ≤ δ 0} {a : ℂ} (ha : ‖a‖ < 1 / 4) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : gaugeInv δ hmono hβ h0 a m (gaugeOp δ hmono hβ h0 a m x) = x := by
  rw [gaugeInv, gaugeOp, map_add, map_add, map_sub, map_sub, rhoOp_gluCut hβ ha, rhoOp_idem hβ (by linarith), SFT.gluCut_idem hβ (ha.trans_le (SFT.quarter_le_stepRad (by norm_num))), gluCut_rhoOp hβ ha]
  abel

theorem gaugeOp_gaugeInv {h0 : 0 ≤ δ 0} {a : ℂ} (ha : ‖a‖ < 1 / 4) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : gaugeOp δ hmono hβ h0 a m (gaugeInv δ hmono hβ h0 a m x) = x := by
  rw [gaugeInv, gaugeOp, map_add, map_add, map_sub, map_sub, rhoOp_gluCut hβ ha, rhoOp_idem hβ (by linarith), SFT.gluCut_idem hβ (ha.trans_le (SFT.quarter_le_stepRad (by norm_num))), gluCut_rhoOp hβ ha]
  abel

/-- For `a = 0` it is the identity. -/
theorem gaugeOp_zero {h0 : 0 ≤ δ 0} (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : gaugeOp δ hmono hβ h0 0 m x = x := by rw [gaugeOp, SFT.gluCut_zero, rhoOp_zero, sub_self, add_zero]

/-- **`Θ_a` of the filled operator is the filled operator with `crPartH`.** -/
theorem gaugeOp_fillLvl (hv : v ∈ N.D ∩ N.C) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) :
    gaugeOp δ hmono hβ h0.le (N.a v) m (fillLvl N Dx Dy hℓ δ h0 hmono hβ m v h) = crPartH N Dx Dy hℓ δ h0 hmono hβ m v h + N.fillOp hℓ δ h0.le hmono hβ v m h := by
  have ha : ‖N.a v‖ < 1 / 4 := N.small v hv.1
  have h1 := N.rhoOp_fillOp hℓ (h0 := h0.le) (hmono := hmono) hβ hv m h
  have h2 : SFT.gluCut ℓ δ h0.le hmono hβ (Option ι) (N.a v) m (N.fillOp hℓ δ h0.le hmono hβ v m h) = 0 := by rw [← gluCut_rhoOp hβ ha, h1, map_zero]
  have h3 : rhoOp ℓ δ h0.le hmono hβ (N.a v) m (crPart N Dx Dy hℓ δ h0 hmono hβ m v h) = crPart N Dx Dy hℓ δ h0 hmono hβ m v h := rhoOp_idem hβ (by linarith) _ _
  rw [gaugeOp, fillLvl_eq_add, map_add, map_add, h1, h2, h3, ← crPartH_eq ha]
  abel

end CR

end SFT.Filler
