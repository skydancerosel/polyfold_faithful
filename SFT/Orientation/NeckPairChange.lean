import SFT.Orientation.NeckPairValues

/-!
# The change of the values at a neck, and the supports

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11, Theorem 11.3, §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4, §4.4.

`Q_a = 1 + κ̂_a - 2 ρ_a` on the values, `ρ_a` the projection of the splicing and `κ̂_a` the operator which reads the glued values in the fibres. `(1 + κ̂_a - ρ_a)(2 - ρ_a) = 1 + Q_a`.

* `chgOp_idem`: `Q_a` is a projection.
* `chgOp_near`: `Q_a x = 0` for `s ≤ R/2 - 1`; `chgOp_eq_zero`: `Q_a x = 0` if `x = 0` for `s ≥ R/2 - 3`.
* `exists_chgOp_bound`, `tendsto_chgOp`: `Q_{a(v)}` is bounded for `v` near `0`, and tends to `0` at each point.
* `neckN_near`, `neckN_eq_zero`: `N_v k` has its support in `|s - R/2| ≤ 1` and depends only on the values of `k` for `|s - R/2| < 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.General SFT.Fredholm
open GWMemoir.Neck (IsCutoff glTwist glLength two_le_glLength)
open SFT.Orbit (vecE CRData)

noncomputable section

namespace SFT.Filler

variable {ι : Type} [Fintype ι]

/-! ## 1. The operator `Q_a` -/

section Chg

variable {ℓ : ℕ} {δ : ℕ → ℝ} (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- `Q_a = 1 + κ̂_a - 2 ρ_a`. -/
def chgOp (a : ℂ) (m : ℕ) : (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m :=
  ContinuousLinearMap.id ℝ _ + SFT.gluCut ℓ δ h0 hmono hβ (Option ι) a m - (2 : ℝ) • rhoOp ℓ δ h0 hmono hβ a m

theorem chgOp_apply (a : ℂ) (m : ℕ) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) :
    chgOp h0 hmono hβ a m x = x + SFT.gluCut ℓ δ h0 hmono hβ (Option ι) a m x - (2 : ℝ) • rhoOp ℓ δ h0 hmono hβ a m x := rfl

theorem chgOp_zero (m : ℕ) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : chgOp h0 hmono hβ 0 m x = 0 := by
  rw [chgOp_apply, SFT.gluCut_zero, rhoOp_zero]; module

/-- **`Q_a` is a projection.** -/
theorem chgOp_idem {a : ℂ} (ha : ‖a‖ < 1 / 4) (m : ℕ) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : chgOp h0 hmono hβ a m (chgOp h0 hmono hβ a m x) = chgOp h0 hmono hβ a m x := by
  have e1 := gluCut_rhoOp (ℓ := ℓ) (δ := δ) (h0 := h0) (hmono := hmono) (ι := Option ι) hβ ha x
  have e2 := rhoOp_gluCut (ℓ := ℓ) (δ := δ) (h0 := h0) (hmono := hmono) (ι := Option ι) hβ ha x
  have e3 := rhoOp_idem (ℓ := ℓ) (δ := δ) (h0 := h0) (hmono := hmono) (ι := Option ι) hβ (ha.trans (by norm_num)) m x
  have e4 := SFT.gluCut_idem (ℓ := ℓ) (δ := δ) (h0 := h0) (hmono := hmono) (ι := Option ι) hβ (ha.trans_le (SFT.quarter_le_stepRad (by norm_num))) m x
  rw [chgOp_apply, chgOp_apply, map_sub, map_add, map_smul, map_sub, map_add, map_smul, e1, e2, e3, e4]
  module

/-- **`(1 + κ̂_a - ρ_a)(2 - ρ_a) = 1 + Q_a`.** -/
theorem gaugeOp_dblOp {a : ℂ} (ha : ‖a‖ < 1 / 4) (m : ℕ) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : gaugeOp δ hmono hβ h0 a m (dblOp h0 hmono hβ a m x) = x + chgOp h0 hmono hβ a m x := by
  rw [gaugeOp, dblOp_apply, chgOp_apply]
  rw [map_sub, map_smul, map_sub, map_smul, gluCut_rhoOp (ℓ := ℓ) (δ := δ) (h0 := h0) (hmono := hmono) (ι := Option ι) hβ ha x, rhoOp_idem (ℓ := ℓ) (δ := δ) (h0 := h0) (hmono := hmono) (ι := Option ι) hβ (ha.trans (by norm_num)) m x]
  module

variable {h0 hmono} {m : ℕ} (hk : 2 ≤ ℓ + m) {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 4) {x : (pairSc ℓ δ h0 hmono (Option ι)) m} {f g : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι}

include hβ ha ha' in
/-- `ρ_a` does not change the functions for `s ≤ R/2 - 1`. -/
theorem rhoOp_near (hf : IsRep hk x f) (hg : IsRep hk (rhoOp ℓ δ h0 hmono hβ a m x) g) (b : Bool) {y : ℝ × ℝ} (hs : 0 < y.1) (hs' : y.1 ≤ glLength a / 2 - 1) : g b y = f b y := by
  cases b
  · have h1 := gluR_rhoOp hk hβ ha (ha'.trans (by norm_num)) hf hg (y := (glLength a, glTwist a) - y) ⟨by simp only [Prod.fst_sub]; linarith, by simp only [Prod.fst_sub]; linarith⟩
    have e : β (glLength a - y.1 - glLength a / 2) = 0 := hβ.zero_of_ge (by linarith)
    simpa [gluR, e] using h1
  · have h1 := gluR_rhoOp hk hβ ha (ha'.trans (by norm_num)) hf hg (y := y) ⟨hs, by linarith⟩
    have e : β (y.1 - glLength a / 2) = 1 := hβ.one_of_le _ (by linarith)
    simpa [gluR, e] using h1

include hβ ha ha' in
/-- `ρ_a x = 0` for `s ≥ R/2 + 1`. -/
theorem rhoOp_far (hg : IsRep hk (rhoOp ℓ δ h0 hmono hβ a m x) g) (b : Bool) {y : ℝ × ℝ} (hs' : glLength a / 2 + 1 ≤ y.1) : g b y = 0 := by
  cases b
  · have h1 := antR_rhoOp hk hβ ha (ha'.trans (by norm_num)) hg ((glLength a, glTwist a) - y)
    have e : β (glLength a - y.1 - glLength a / 2) = 1 := hβ.one_of_le _ (by linarith)
    simpa [antR, e] using h1
  · have h1 := antR_rhoOp hk hβ ha (ha'.trans (by norm_num)) hg y
    have e : β (y.1 - glLength a / 2) = 0 := hβ.zero_of_ge (by linarith)
    simpa [antR, e] using h1

include ha ha' in
/-- **`Q_a x = 0` for `s ≤ R/2 - 1`.** -/
theorem chgOp_near (hg : IsRep hk (chgOp h0 hmono hβ a m x) g) (b : Bool) {y : ℝ × ℝ} (hs : 0 < y.1) (hs' : y.1 ≤ glLength a / 2 - 1) : g b y = 0 := by
  obtain ⟨f, hf⟩ := exists_isRep_one hk x
  obtain ⟨f₁, h1⟩ := exists_isRep_one hk (SFT.gluCut ℓ δ h0 hmono hβ (Option ι) a m x)
  obtain ⟨f₂, h2⟩ := exists_isRep_one hk (rhoOp ℓ δ h0 hmono hβ a m x)
  have h3 := h2.lin (hf.lin h1 1) (-2)
  rw [show (-2 : ℝ) • rhoOp ℓ δ h0 hmono hβ a m x + ((1 : ℝ) • x + SFT.gluCut ℓ δ h0 hmono hβ (Option ι) a m x) = chgOp h0 hmono hβ a m x by rw [chgOp_apply]; module] at h3
  rw [hg.eq_on h3 b hs, gluCut_far hβ ha ha' hf h1 b hs hs', rhoOp_near hβ hk ha ha' hf h2 b hs hs']
  module

include ha ha' in
/-- **`Q_a x = 0` if `x` is zero for `s ≥ R/2 - 3`.** -/
theorem chgOp_eq_zero (hL : 6 ≤ glLength a) (hf : IsRep hk x f) (hf0 : ∀ b (y : ℝ × ℝ), 0 < y.1 → glLength a / 2 - 3 ≤ y.1 → f b y = 0) : chgOp h0 hmono hβ a m x = 0 := by
  have hR := SFT.Orbit.three_lt_glLength ha ha'
  obtain ⟨f₁, h1⟩ := exists_isRep_one hk (SFT.gluCut ℓ δ h0 hmono hβ (Option ι) a m x)
  obtain ⟨f₂, h2⟩ := exists_isRep_one hk (rhoOp ℓ δ h0 hmono hβ a m x)
  have h3 := h2.lin (hf.lin h1 1) (-2)
  rw [show (-2 : ℝ) • rhoOp ℓ δ h0 hmono hβ a m x + ((1 : ℝ) • x + SFT.gluCut ℓ δ h0 hmono hβ (Option ι) a m x) = chgOp h0 hmono hβ a m x by rw [chgOp_apply]; module] at h3
  have hz : IsRep hk (0 : (pairSc ℓ δ h0 hmono (Option ι)) m) fun _ _ => 0 := isRep_zero hk
  refine h3.unique hz fun b y hy => ?_
  rcases le_or_gt y.1 (glLength a / 2 - 1) with h | h
  · rw [gluCut_far hβ ha ha' hf h1 b hy h, rhoOp_near hβ hk ha ha' hf h2 b hy h]; module
  -- the cut gluing
  have e1 : f₁ b y = 0 := by
    have hL' := hL
    rcases le_or_gt (glLength a / 2 + 3) y.1 with h' | h'
    · exact gluCut_zero_values hβ ha ha' hk h1 b h'
    obtain ⟨g1, g2⟩ := gluCut_values hβ ha ha' hk hf h1 y.2 hy (by linarith)
    have z1 : ∀ b, f b (y.1, y.2) = 0 := fun b => hf0 b (y.1, y.2) hy (by change _ ≤ y.1; linarith)
    have z2 : ∀ b, f b (glLength a - y.1, glTwist a - y.2) = 0 := fun b => hf0 b _ (by change 0 < _ - y.1; linarith) (by change _ ≤ _ - y.1; linarith)
    cases b
    · refine g2.trans ?_
      rw [z1, z2, smul_zero, smul_zero, add_zero, smul_zero]
    · refine g1.trans ?_
      rw [z1, z2, smul_zero, smul_zero, add_zero, smul_zero]
  have e2 : f₂ b y = 0 := by
    rcases le_or_gt (glLength a / 2 + 1) y.1 with h' | h'
    · exact rhoOp_far hβ hk ha ha' h2 b h'
    have key : ∀ z : ℝ × ℝ, glLength a / 2 - 1 < z.1 → z.1 < glLength a / 2 + 1 → f₂ true z = 0 ∧ f₂ false ((glLength a, glTwist a) - z) = 0 := fun z hz1 hz2 => by
      have k1 := gluR_rhoOp hk hβ ha (ha'.trans (by norm_num)) hf h2 (y := z) ⟨by linarith, by linarith⟩
      have k2 := antR_rhoOp hk hβ ha (ha'.trans (by norm_num)) h2 z
      rw [gluR, gluR, hf0 true z (by linarith) (by linarith), hf0 (!true) _ (by simp only [Prod.fst_sub]; linarith) (by simp only [Prod.fst_sub]; linarith), smul_zero, smul_zero, add_zero] at k1
      rw [antR] at k2
      change β (z.1 - glLength a / 2) • f₂ true z + (1 - β (z.1 - glLength a / 2)) • f₂ false ((glLength a, glTwist a) - z) = 0 at k1
      set b := β (z.1 - glLength a / 2)
      have hΔ : b ^ 2 + (1 - b) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (2 * b - 1)]
      constructor
      · refine (smul_eq_zero.1 ?_).resolve_left hΔ
        linear_combination (norm := module) b • k1 - (1 - b) • k2
      · refine (smul_eq_zero.1 ?_).resolve_left hΔ
        linear_combination (norm := module) (1 - b) • k1 + b • k2
    cases b
    · have := (key ((glLength a, glTwist a) - y) (by simp only [Prod.fst_sub]; linarith) (by simp only [Prod.fst_sub]; linarith)).2
      rwa [sub_sub_cancel] at this
    · exact (key y h h').1
  rw [e1, e2, hf0 b y hy (by linarith)]; module

end Chg

/-! ## 2. The supports of `N_v`, and the limits along the parameters -/

section Values

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : Type} [Fintype κ] [DecidableEq κ]
  {N : NeckData P (Option ι) κ} {Dx Dy : CRData P ι} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} {h0 : 0 < δ 0} {hmono : StrictMono δ}
  {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **`Q_{a(v)}` is bounded for `v` near `0`.** -/
theorem exists_chgOp_bound (N : NeckData P (Option ι) κ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (h1 : (0 : P) ∈ N.D) (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ v in 𝓝 (0 : P), ‖chgOp (ι := ι) (ℓ := ℓ) h0 hmono hβ (N.a v) m‖ ≤ C := by
  have hD := N.isOpen_D.mem_nhds h1
  obtain ⟨C₁, hC₁, r₁, hr₁, g1⟩ := exists_uniform_bound hD (T := fun v => SFT.gluCut ℓ δ h0 hmono hβ (Option ι) (N.a v) m) ((N.isScFam_a (SFT.quarter_le_stepRad (by norm_num)) (isScFam_gluCut (ℓ := ℓ) (h0 := h0) (hmono := hmono) (ι := Option ι) hβ 0)).famC m)
  obtain ⟨C₂, hC₂, r₂, hr₂, g2⟩ := exists_uniform_bound hD (T := fun v => rhoOp ℓ δ h0 hmono hβ (N.a v) m) ((N.isScFam_a (by norm_num) (isScFam_rhoOp ℓ δ h0 hmono (ι := Option ι) hβ 0)).famC m)
  refine ⟨1 + C₁ + 2 * C₂, by positivity, ?_⟩
  filter_upwards [Metric.ball_mem_nhds 0 hr₁, Metric.ball_mem_nhds 0 hr₂] with v h1 h2
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [chgOp_apply]
  refine (norm_sub_le _ _).trans ?_
  have e1 := (norm_add_le x (SFT.gluCut ℓ δ h0 hmono hβ (Option ι) (N.a v) m x)).trans (add_le_add_right (g1 v (mem_ball_zero_iff.1 h1) x) _)
  have e2 := g2 v (mem_ball_zero_iff.1 h2) x
  rw [norm_smul, Real.norm_two]
  nlinarith [e1, e2]

/-- **`Q_{a(v)} x → 0`** for `v → 0`. -/
theorem tendsto_chgOp (N : NeckData P (Option ι) κ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (h1 : (0 : P) ∈ N.D) (ha : N.a 0 = 0) (m : ℕ) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) :
    Tendsto (fun v => chgOp h0 hmono hβ (N.a v) m x) (𝓝 0) (𝓝 0) := by
  have hD := N.isOpen_D.mem_nhds h1
  have c1 := (N.isScFam_a (SFT.quarter_le_stepRad (by norm_num)) (isScFam_gluCut (ℓ := ℓ) (h0 := h0) (hmono := hmono) (ι := Option ι) hβ 0)).famC m
  have c2 := (N.isScFam_a (by norm_num) (isScFam_rhoOp ℓ δ h0 hmono (ι := Option ι) hβ 0)).famC m
  have d1 : ContinuousAt (fun v => SFT.gluCut ℓ δ h0 hmono hβ (Option ι) (N.a v) m x) 0 := ContinuousAt.comp (f := fun v : P => (v, x)) (x := 0) (c1.continuousAt (prod_mem_nhds hD univ_mem)) (by fun_prop)
  have d2 : ContinuousAt (fun v => rhoOp ℓ δ h0 hmono hβ (N.a v) m x) 0 := ContinuousAt.comp (f := fun v : P => (v, x)) (x := 0) (c2.continuousAt (prod_mem_nhds hD univ_mem)) (by fun_prop)
  have d3 := ((continuousAt_const (y := x)).add d1).sub (d2.const_smul (2 : ℝ))
  have d4 := d3.tendsto
  have e0 : chgOp h0 hmono hβ (N.a 0) m x = 0 := by rw [ha]; exact chgOp_zero h0 hmono hβ m x
  rw [← e0]
  exact d4

/-- The mean value depends only on the values in the middle. -/
theorem meanR_eq_zero (N : NeckData P (Option ι) κ) (β : ℝ → ℝ) (v : P) {f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (h : ∀ b t, f b (glLength (N.a v) / 2, t) = 0) (t : ℝ) : meanR N β v f t = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have e : lamR N β v f j = 0 := by
    have e1 : ∀ t, gluR β f (glLength (N.a v)) (glTwist (N.a v)) true (glLength (N.a v) / 2, t) = 0 := fun t => by
      have e2 : ((glLength (N.a v), glTwist (N.a v)) - ((glLength (N.a v) / 2, t) : ℝ × ℝ)) = (glLength (N.a v) / 2, glTwist (N.a v) - t) := Prod.ext (by change _ - _ / 2 = _ / 2; ring) rfl
      rw [gluR, e2, h, h, smul_zero, smul_zero, add_zero]
    have e3 : ∀ t, N.Yx.app v t 0 j = 0 := fun t => Finset.sum_eq_zero fun i _ => mul_zero _
    simp only [lamR, e1, map_zero, e3, integral_zero]
  rw [e, zero_smul]

variable {T : ℝ} (hC : IsCRNeck N Dx Dy T) (hc : IsNeckCoef N Dx) {v : P} (hv : v ∈ N.D ∩ N.C) (ha : N.a v ≠ 0)

theorem _root_.GWMemoir.Neck.IsCutoff.deriv_eq_zero_of {β : ℝ → ℝ} (hβ : IsCutoff β) {s : ℝ} (hs : 1 ≤ |s|) : deriv β s = 0 := by
  rcases le_abs.1 hs with h | h
  · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => by rw [hβ.zero_of_ge h]; exact (hβ.mem x).1)
  · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun x => by rw [hβ.one_of_le s (by linarith)]; exact (hβ.mem x).2)

include hC hc hv ha in
/-- **`N_v k = 0` for `|s - R/2| ≥ 1`.** -/
theorem neckN_near {m : ℕ} {k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} {g : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι}
    (hg : IsRep (by omega : 2 ≤ ℓ + m) (neckN N Dx Dy hℓ δ h0 hmono hβ v m k) g) (i : Bool) {z : ℝ × ℝ} (hz0 : 0 < z.1) (hz : 1 ≤ |z.1 - glLength (N.a v) / 2|) : g i z = 0 := by
  rcases le_or_gt (glLength (N.a v) / 2 + 1) z.1 with h | h
  · exact neckN_far hℓ hβ hC hc hv ha hg i hz0 h
  have h' : z.1 ≤ glLength (N.a v) / 2 - 1 := by
    rcases le_abs.1 hz with h2 | h2 <;> linarith
  obtain ⟨f, hf⟩ := exists_isRep_one (by omega : 2 ≤ ℓ + 1 + m) k
  cases i
  · have h1 := (neckN_rep hℓ hβ hC hc hv ha hf hg (y := (glLength (N.a v), glTwist (N.a v)) - z) ⟨by simp only [Prod.fst_sub]; linarith, by simp only [Prod.fst_sub]; linarith⟩).2
    have e : deriv β (((glLength (N.a v), glTwist (N.a v)) - z).1 - glLength (N.a v) / 2) = 0 := hβ.deriv_eq_zero_of (le_abs.2 (Or.inl (by simp only [Prod.fst_sub]; linarith)))
    rw [sub_sub_cancel] at h1
    rw [h1, e, zero_div, zero_smul]
  · have h1 := (neckN_rep hℓ hβ hC hc hv ha hf hg (y := z) ⟨hz0, by linarith⟩).1
    rw [h1, hβ.deriv_eq_zero_of hz, zero_div, zero_smul]

include hC hc hv ha in
/-- **`N_v k = 0` if `k` is zero for `|s - R/2| < 1`.** -/
theorem neckN_eq_zero {m : ℕ} {k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} {f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : IsRep (by omega : 2 ≤ ℓ + 1 + m) k f)
    (h : ∀ b (y : ℝ × ℝ), 0 < y.1 → |y.1 - glLength (N.a v) / 2| < 1 → f b y = 0) : neckN N Dx Dy hℓ δ h0 hmono hβ v m k = 0 := by
  have hR := N.two_le_R hv ha
  obtain ⟨g, hg⟩ := exists_isRep_one (by omega : 2 ≤ ℓ + m) (neckN N Dx Dy hℓ δ h0 hmono hβ v m k)
  refine hg.unique (isRep_zero (by omega)) fun b y hy => ?_
  rcases le_or_gt 1 |y.1 - glLength (N.a v) / 2| with h1 | h1
  · exact neckN_near hℓ hβ hC hc hv ha hg b hy h1
  obtain ⟨h2, h3⟩ := abs_lt.1 h1
  have h4 : ∀ t, meanR N β v f t = 0 := meanR_eq_zero N β v fun b t => h b _ (by change 0 < _ / 2; linarith) (by simp)
  have hfl : ∀ z : ℝ × ℝ, |z.1 - glLength (N.a v) / 2| < 1 → |((glLength (N.a v), glTwist (N.a v)) - z).1 - glLength (N.a v) / 2| < 1 := fun z h => by
    rwa [show ((glLength (N.a v), glTwist (N.a v)) - z).1 - glLength (N.a v) / 2 = -(z.1 - glLength (N.a v) / 2) by simp only [Prod.fst_sub]; ring, abs_neg]
  have key : ∀ z : ℝ × ℝ, |z.1 - glLength (N.a v) / 2| < 1 → 0 < z.1 → z.1 < glLength (N.a v) → g true z = 0 ∧ g false ((glLength (N.a v), glTwist (N.a v)) - z) = 0 := fun z h1 h2 h3 => by
    obtain ⟨k1, k2⟩ := neckN_rep hℓ hβ hC hc hv ha hf hg (y := z) ⟨h2, h3⟩
    have k3 : f false ((glLength (N.a v), glTwist (N.a v)) - z) = 0 := h _ _ (by simp only [Prod.fst_sub]; linarith) (hfl z h1)
    rw [k1, k2, h true z h2 h1, k3, h4]
    simp
  cases b
  · have := (key ((glLength (N.a v), glTwist (N.a v)) - y) (hfl y h1) (by simp only [Prod.fst_sub]; linarith) (by simp only [Prod.fst_sub]; linarith)).2
    rwa [sub_sub_cancel] at this
  · exact (key y h1 hy (by linarith)).1

end Values

end SFT.Filler
