import SFT.Building.IndexGlobalWind
import SFT.Fredholm.FrameExtension
import SFT.Building.SphereSurface

/-!
# Changing a frame in a disc

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3. Third step in the construction of a frame over a punctured surface.

A frame `G` of the bundle is given off a countable closed set, and a frame `Λ` over a punctured disc at `z`.  There is a circle around `z` which avoids the countable set; there `G = Λ M` with a loop
`M` of invertible complex linear maps.  Inside of the circle `G` is replaced by `Λ C`, where `C` is constant in the radial direction and then deformed to a loop in the unitary group.

* `cj e T = e T e⁻¹`.
* **`exists_surgery`**: the new frame is defined over the disc without `z`, it is unchanged off a given neighbourhood of `z`, and it is `Λ(s, t) β(t)` near `z`, with a smooth loop `β` in the unitary group.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev SFT.Fredholm

noncomputable section

namespace SFT.Global

local notation "S¹" => AddCircle (1 : ℝ)

variable {X : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} {K : X.S → F →L[ℝ] F}

/-- `e T e⁻¹`. -/
def cj (e : V ≃L[ℝ] F₀) (T : V →L[ℝ] V) : F₀ →L[ℝ] F₀ := (e : V →L[ℝ] F₀) ∘L (T ∘L (e.symm : F₀ →L[ℝ] V))

lemma cj_apply (e : V ≃L[ℝ] F₀) (T : V →L[ℝ] V) (v : F₀) : cj e T v = e (T (e.symm v)) := rfl

lemma contDiff_cj (e : V ≃L[ℝ] F₀) : ContDiff ℝ ∞ (cj e) := contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)

lemma cj_injective (e : V ≃L[ℝ] F₀) {T : V →L[ℝ] V} (hT : Injective T) : Injective (cj e T) := e.injective.comp (hT.comp e.symm.injective)

lemma cj_cplx {e : V ≃L[ℝ] F₀} (he : ∀ v, e (J₀.J v) = Complex.I • e v) {T : V →L[ℝ] V} (hT : ∀ v, T (J₀.J v) = J₀.J (T v)) (v : F₀) : cj e T (Complex.I • v) = Complex.I • cj e T v := by
  have h1 : e.symm (Complex.I • v) = J₀.J (e.symm v) := e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply])
  rw [cj_apply, cj_apply, h1, hT, he]

/-! ## 1. The transition map of two frames -/

section Trans

variable {Ω₁ O : Set X.S} {G Λ : X.S → F₀ →L[ℝ] F}

/-- `M` with `G = Λ M`. -/
def tr (Λ G : X.S → F₀ →L[ℝ] F) (y : X.S) : F₀ →L[ℝ] F₀ := lft F₀ F (Λ y) ∘L G y

lemma IsFr.tr_eq (hΛ : IsFr K O Λ) (hr : ∀ y ∈ O, ∀ v, K y v ∈ range (Λ y)) (hG : IsFr K Ω₁ G) {y : X.S} (hy : y ∈ Ω₁) (hyO : y ∈ O) (v : F₀) :
    Λ y (tr Λ G y v) = G y v := by
  obtain ⟨w, hw⟩ := hr y hyO (-G y (Complex.I • v))
  have h1 : Λ y w = G y v := by
    rw [hw, map_neg, hG.cplx y hy, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, neg_neg]
  change Λ y (lft F₀ F (Λ y) (G y v)) = _
  rw [← h1, lft_apply (hΛ.inj y hyO)]

lemma IsFr.tr_cplx (hΛ : IsFr K O Λ) (hr : ∀ y ∈ O, ∀ v, K y v ∈ range (Λ y)) (hG : IsFr K Ω₁ G) {y : X.S} (hy : y ∈ Ω₁) (hyO : y ∈ O) (v : F₀) :
    tr Λ G y (Complex.I • v) = Complex.I • tr Λ G y v :=
  hΛ.inj y hyO (by rw [hΛ.tr_eq hr hG hy hyO, ← hΛ.cplx y hyO, hΛ.tr_eq hr hG hy hyO, hG.cplx y hy])

lemma IsFr.tr_inj (hΛ : IsFr K O Λ) (hr : ∀ y ∈ O, ∀ v, K y v ∈ range (Λ y)) (hG : IsFr K Ω₁ G) {y : X.S} (hy : y ∈ Ω₁) (hyO : y ∈ O) :
    Injective (tr Λ G y) := fun v w h => hG.inj y hy (by rw [← hΛ.tr_eq hr hG hy hyO, ← hΛ.tr_eq hr hG hy hyO, h])

lemma IsFr.tr_smooth (hΛ : IsFr K O Λ) (hG : IsFr K Ω₁ G) {y : X.S} (hy : y ∈ Ω₁) (hyO : y ∈ O) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F₀ →L[ℝ] F₀) ∞ (tr Λ G) y :=
  ((contDiffAt_lft (hΛ.inj y hyO)).1.contMDiffAt.comp y (hΛ.smooth y hyO)).clm_comp (hG.smooth y hy)

end Trans

/-! ## 2. The surgery -/

lemma norm_cyl {w : ℂ} (hw : w ≠ 0) : ‖w‖ = Real.exp (-2 * Real.pi * (cyl w).1) := by
  conv_lhs => rw [← expPolar_cyl hw]
  exact GWMemoir.norm_expPolar _

lemma lt_of_exp_lt {a b : ℝ} (h : Real.exp (-2 * Real.pi * a) < Real.exp (-2 * Real.pi * b)) : b < a := by
  have := Real.exp_lt_exp.1 h; nlinarith [Real.pi_pos]

lemma exp_lt_of_lt {a b : ℝ} (h : b < a) : Real.exp (-2 * Real.pi * a) < Real.exp (-2 * Real.pi * b) := Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])

/-- **The surgery at `z`.** -/
theorem exists_surgery {φ : OpenPartialHomeomorph X.S ℂ} {z : X.S} (hφ : X.IsHolChart φ z) {O : Set X.S} (hO : IsOpen O) (hz : z ∈ O) {Λ : X.S → F₀ →L[ℝ] F}
    (hΛ : IsFr K (O \ {z}) Λ) (hr : ∀ y ∈ O \ {z}, ∀ v, K y v ∈ range (Λ y))
    (e : V ≃L[ℝ] F₀) (he : ∀ v, e (J₀.J v) = Complex.I • e v) :
    ∃ D : Set X.S, IsOpen D ∧ z ∈ D ∧ ∀ (Ω₁ : Set X.S) (G : X.S → F₀ →L[ℝ] F), Ω₁ᶜ.Countable → IsFr K Ω₁ G →
      ∃ (G' : X.S → F₀ →L[ℝ] F) (β : UnitaryLoop J₀), β.IsSmooth ∧ IsFr K ((Ω₁ ∪ D) \ {z}) G' ∧ (∀ y ∉ O, G' =ᶠ[𝓝 y] G) ∧
        ∃ s₁ : ℝ, ∀ p : ℝ × ℝ, s₁ ≤ p.1 → G' (X.polar φ p) = Λ (X.polar φ p) ∘L cj e (β.U (p.2 : S¹)) := by
  classical
  have h0t : (0 : ℂ) ∈ φ.target := by have := φ.map_source hφ.1; rwa [hφ.2.1] at this
  have hz0 : φ.symm 0 = z := by rw [← hφ.2.1]; exact φ.left_inv hφ.1
  obtain ⟨R, hR, hRt⟩ := Metric.isOpen_iff.1 (φ.isOpen_inter_preimage_symm hO) 0 ⟨h0t, by rw [mem_preimage, hz0]; exact hz⟩
  refine ⟨φ.source ∩ φ ⁻¹' ball 0 (R / 2), φ.isOpen_inter_preimage isOpen_ball, ⟨hφ.1, by rw [mem_preimage, hφ.2.1]; exact mem_ball_self (by positivity)⟩, fun Ω₁ G hc hG => ?_⟩
  obtain ⟨r, ⟨hr1, hr2⟩, hrC⟩ : ∃ r, r ∈ Ioo (R / 2) R ∧ r ∈ ((fun y => ‖φ y‖) '' Ω₁ᶜ)ᶜ := by
    obtain ⟨r, h1, h2⟩ := ((hc.image (fun y => ‖φ y‖)).dense_compl ℝ).exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.2 (by linarith : R / 2 < R))
    exact ⟨r, h2, h1⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, Real.exp (-2 * Real.pi * s₀) = r := ⟨Real.log r / (-2 * Real.pi), by
    rw [mul_div_cancel₀ _ (by have := Real.pi_pos; nlinarith : (-2 * Real.pi : ℝ) ≠ 0), Real.exp_log hr0]⟩
  let σ : ℝ × ℝ → X.S := X.polar φ
  -- the polar coordinates in the disc
  have hσ : ∀ p : ℝ × ℝ, Real.exp (-2 * Real.pi * p.1) < R → expPolar p ∈ φ.target ∧ σ p ∈ O \ {z} ∧ σ p ∈ φ.source ∧ φ (σ p) = expPolar p := fun p hp => by
    have h1 := hRt (mem_ball_zero_iff.2 (by rw [GWMemoir.norm_expPolar]; exact hp))
    have h2 : φ (σ p) = expPolar p := φ.right_inv h1.1
    refine ⟨h1.1, ⟨h1.2, fun h => expPolar_ne_zero p ?_⟩, φ.map_target h1.1, h2⟩
    rw [← h2, show σ p = z from h, hφ.2.1]
  have hσc : ∀ p : ℝ × ℝ, Real.exp (-2 * Real.pi * p.1) < R → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ σ p := fun p hp =>
    (hφ.smooth_symm _ (hσ p hp).1).comp p p1wi_contDiff_expPolar.contMDiff.contMDiffAt
  have hσp : ∀ s t, σ (s, t + 1) = σ (s, t) := X.polar_add_one φ
  have hσcyl : ∀ y ∈ φ.source, y ≠ z → φ y ≠ 0 ∧ σ (cyl (φ y)) = y := fun y hy hyz => by
    have h1 : φ y ≠ 0 := fun h => hyz (φ.injOn hy hφ.1 (h.trans hφ.2.1.symm))
    exact ⟨h1, by change φ.symm (expPolar (cyl (φ y))) = y; rw [expPolar_cyl h1, φ.left_inv hy]⟩
  -- the annulus
  obtain ⟨δ, hδ, hN⟩ : ∃ δ > 0, ∀ s t : ℝ, |s - s₀| < δ → Real.exp (-2 * Real.pi * s) < R ∧ σ (s, t) ∈ Ω₁ := by
    have h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, t), Real.exp (-2 * Real.pi * p.1) < R ∧ σ (p.1, p.2) ∈ Ω₁ := fun t _ => by
      have h2 : Real.exp (-2 * Real.pi * (s₀, t).1) < R := by rw [hs₀]; exact hr2
      have h3 : σ (s₀, t) ∈ Ω₁ := by
        by_contra h
        refine hrC ⟨_, h, ?_⟩
        beta_reduce
        rw [(hσ _ h2).2.2.2, GWMemoir.norm_expPolar, hs₀]
      refine Filter.Eventually.and ?_ ((hσc _ h2).continuousAt.eventually (hG.isOpen.mem_nhds h3))
      exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const h2
    obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 (isCompact_Icc.eventually_forall_of_forall_eventually (P := fun s t => Real.exp (-2 * Real.pi * s) < R ∧ σ (s, t) ∈ Ω₁) h1)
    refine ⟨δ, hδ, fun s t hs => ?_⟩
    have h5 := h4 (y := s) (by rwa [Real.dist_eq]) (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    refine ⟨h5.1, ?_⟩
    have h6 : Function.Periodic (fun t => σ (s, t)) 1 := hσp s
    have h7 := h6.int_mul ⌊t⌋ (Int.fract t)
    rw [mul_one, Int.fract_add_floor] at h7
    rw [h7]; exact h5.2
  let b : ContDiffBump s₀ := ⟨δ / 2, δ, by positivity, by linarith⟩
  let ς : ℝ → ℝ := fun s => s₀ + (s - s₀) * b s
  have hς : ContDiff ℝ ∞ ς := contDiff_const.add ((contDiff_id.sub contDiff_const).mul b.contDiff)
  have hςδ : ∀ s, |ς s - s₀| < δ := fun s => by
    have e1 : ς s - s₀ = (s - s₀) * b s := add_sub_cancel_left _ _
    rw [e1, abs_mul, abs_of_nonneg b.nonneg]
    by_cases h : |s - s₀| < δ
    · exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) b.le_one) h
    · rw [b.zero_of_le_dist (by rw [Real.dist_eq]; exact not_lt.1 h), mul_zero]; exact hδ
  have hς1 : ∀ s, |s - s₀| ≤ δ / 2 → ς s = s := fun s hs => by
    change s₀ + (s - s₀) * b s = s
    rw [b.one_of_mem_closedBall (by rw [mem_closedBall, Real.dist_eq]; exact hs)]; ring
  have hς0 : ∀ s, s₀ + δ ≤ s → ς s = s₀ := fun s hs => by
    change s₀ + (s - s₀) * b s = s₀
    rw [b.zero_of_le_dist (by rw [Real.dist_eq]; exact (by linarith : δ ≤ s - s₀).trans (le_abs_self _))]; ring
  -- the transition map
  obtain ⟨M, m1, m2, m3, m4⟩ : ∃ M : X.S → F₀ →L[ℝ] F₀, (∀ y, y ∈ Ω₁ → y ∈ O \ {z} → ∀ v, Λ y (M y v) = G y v) ∧ (∀ y, y ∈ Ω₁ → y ∈ O \ {z} → ∀ v, M y (Complex.I • v) = Complex.I • M y v) ∧
      (∀ y, y ∈ Ω₁ → y ∈ O \ {z} → Injective (M y)) ∧ ∀ y, y ∈ Ω₁ → y ∈ O \ {z} → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F₀ →L[ℝ] F₀) ∞ M y :=
    ⟨tr Λ G, fun y h1 h2 => hΛ.tr_eq hr hG h1 h2, fun y h1 h2 => hΛ.tr_cplx hr hG h1 h2, fun y h1 h2 => hΛ.tr_inj hr hG h1 h2, fun y h1 h2 => hΛ.tr_smooth hG h1 h2⟩
  have hNO : ∀ s t, |s - s₀| < δ → σ (s, t) ∈ Ω₁ ∧ σ (s, t) ∈ O \ {z} := fun s t h => ⟨(hN s t h).2, (hσ (s, t) (hN s t h).1).2.1⟩
  have hMc : ContDiff ℝ ∞ fun p : ℝ × ℝ => M (σ (ς p.1, p.2)) := contDiff_iff_contDiffAt.2 fun p => by
    have h1 := hNO (ς p.1) p.2 (hςδ _)
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun p : ℝ × ℝ => (ς p.1, p.2)) p := ((hς.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffAt
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := M) p (m4 _ h1.1 h1.2) (ContMDiffAt.comp (g := σ) p (hσc (ς p.1, p.2) (hN _ p.2 (hςδ _)).1) h2))
  -- the loop
  have h00 : |s₀ - s₀| < δ := by rw [sub_self, abs_zero]; exact hδ
  let c : ℝ → V →L[ℝ] V := fun t => (e.symm : F₀ →L[ℝ] V) ∘L (M (σ (s₀, t)) ∘L (e : V →L[ℝ] F₀))
  have hc1 : ContDiff ℝ ∞ c := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => M (σ (ς s₀, t)) := hMc.comp (contDiff_const.prodMk contDiff_id)
    rw [hς1 s₀ (by rw [sub_self, abs_zero]; positivity)] at h1
    exact contDiff_const.clm_comp (h1.clm_comp contDiff_const)
  have hesymm : ∀ v, e.symm (Complex.I • v) = J₀.J (e.symm v) := fun v => e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply])
  obtain ⟨β, hβ, hβi⟩ := exists_polarLoop (J₀ := J₀) hc1 (fun t => by simp only [c, hσp]) (fun t v => by
    change e.symm (M _ (e (J₀.J v))) = J₀.J (e.symm (M _ (e v)))
    rw [he, m2 _ (hNO s₀ t h00).1 (hNO s₀ t h00).2, hesymm]) (fun t => e.symm.injective.comp ((m3 _ (hNO s₀ t h00).1 (hNO s₀ t h00).2).comp e.injective))
  let τ : ℝ → ℝ := fun s => Real.smoothTransition ((s - (s₀ + δ)) / δ)
  have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hτ0 : ∀ s, s ≤ s₀ + δ → τ s = 0 := fun s hs => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  have hτ1 : ∀ s, s₀ + 2 * δ ≤ s → τ s = 1 := fun s hs => Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))
  let C : ℝ × ℝ → F₀ →L[ℝ] F₀ := fun p => (1 - τ p.1) • M (σ (ς p.1, p.2)) + τ p.1 • cj e (β.U (p.2 : S¹))
  have hC : ContDiff ℝ ∞ C := ((contDiff_const.sub (hτ.comp contDiff_fst)).smul hMc).add ((hτ.comp contDiff_fst).smul
    ((contDiff_cj e).comp (ContDiff.comp (g := fun t : ℝ => β.U (t : S¹)) hβ contDiff_snd)))
  have hCp : ∀ s t, C (s, t + 1) = C (s, t) := fun s t => by simp only [C, hσp, AddCircle.coe_add_period]
  have hCx : ∀ p v, C p (Complex.I • v) = Complex.I • C p v := fun p v => by
    have h1 := hNO (ς p.1) p.2 (hςδ _)
    change (1 - τ p.1) • M _ (Complex.I • v) + τ p.1 • cj e _ (Complex.I • v) = Complex.I • ((1 - τ p.1) • M _ v + τ p.1 • cj e _ v)
    rw [m2 _ h1.1 h1.2, cj_cplx he (β.complex _), smul_add, smul_comm Complex.I, smul_comm Complex.I]
  have hCi : ∀ p, Injective (C p) := fun p => by
    by_cases hp : p.1 ≤ s₀ + δ
    · have h1 := hNO (ς p.1) p.2 (hςδ _)
      have h2 : C p = M (σ (ς p.1, p.2)) := by simp only [C, hτ0 _ hp, sub_zero, one_smul, zero_smul, add_zero]
      rw [h2]; exact m3 _ h1.1 h1.2
    · have h2 : C p = cj e ((1 - τ p.1) • c p.2 + τ p.1 • β.U (p.2 : S¹)) := ContinuousLinearMap.ext fun v => by
        change (1 - τ p.1) • M (σ (ς p.1, p.2)) v + τ p.1 • e (β.U _ (e.symm v)) = e ((1 - τ p.1) • e.symm (M (σ (s₀, p.2)) (e (e.symm v))) + τ p.1 • β.U _ (e.symm v))
        rw [hς0 _ (not_le.1 hp).le, map_add, map_smul, map_smul, e.apply_symm_apply, e.apply_symm_apply]
      rw [h2]; exact cj_injective e (hβi _ _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
  -- the new frame
  let G₁ : X.S → F₀ →L[ℝ] F := fun y => Λ y ∘L C (cyl (φ y))
  let G' : X.S → F₀ →L[ℝ] F := fun y => if y ∈ φ.source ∧ ‖φ y‖ < r then G₁ y else G y
  let r₁ := Real.exp (-2 * Real.pi * (s₀ - δ / 2))
  have hrr : r < r₁ := by rw [← hs₀]; exact exp_lt_of_lt (by linarith)
  have hr₁R : r₁ < R := (hN (s₀ - δ / 2) 0 (by rw [show s₀ - δ / 2 - s₀ = -(δ / 2) by ring, abs_neg, abs_of_pos (by positivity)]; linarith)).1
  have hin : ∀ y ∈ φ.source, y ≠ z → ‖φ y‖ < R → y ∈ O \ {z} := fun y hy hyz h => by
    obtain ⟨h1, h2⟩ := hσcyl y hy hyz
    have := (hσ (cyl (φ y)) (by rw [← norm_cyl h1]; exact h)).2.1
    rwa [h2] at this
  have c1 : ∀ y ∈ φ.source, y ≠ z → ‖φ y‖ < r₁ → G' y = G₁ y := fun y hy hyz hyr => by
    by_cases h : ‖φ y‖ < r
    · exact if_pos ⟨hy, h⟩
    refine (if_neg fun h' => h h'.2).trans ?_
    obtain ⟨h1, h2⟩ := hσcyl y hy hyz
    rw [norm_cyl h1] at hyr h
    have h3 : s₀ - δ / 2 < (cyl (φ y)).1 := lt_of_exp_lt hyr
    have h4 : (cyl (φ y)).1 ≤ s₀ := le_of_not_gt fun h5 => h (by rw [← hs₀]; exact exp_lt_of_lt h5)
    have h5 : |(cyl (φ y)).1 - s₀| ≤ δ / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h6 := hNO (cyl (φ y)).1 (cyl (φ y)).2 (lt_of_le_of_lt h5 (by linarith))
    have h7 : C (cyl (φ y)) = M y := by
      simp only [C, hτ0 _ (h4.trans (by linarith)), sub_zero, one_smul, zero_smul, add_zero, hς1 _ h5]
      exact congrArg M h2
    rw [Prod.mk.eta, h2] at h6
    refine ContinuousLinearMap.ext fun v => ?_
    change G y v = Λ y (C (cyl (φ y)) v)
    rw [h7]; exact (m1 _ h6.1 h6.2 v).symm
  let Q : Set X.S := φ.symm '' closedBall 0 r
  have hQt : closedBall (0 : ℂ) r ⊆ φ.target := fun w hw => (hRt (closedBall_subset_ball hr2 hw)).1
  have hQ : IsClosed Q := ((isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hQt)).isClosed
  have hQO : Q ⊆ O := by rintro _ ⟨w, hw, rfl⟩; exact (hRt (closedBall_subset_ball hr2 hw)).2
  have hQm : ∀ y ∈ φ.source, ‖φ y‖ ≤ r → y ∈ Q := fun y hy h => ⟨φ y, mem_closedBall_zero_iff.2 h, φ.left_inv hy⟩
  have c2 : ∀ y ∉ Q, G' =ᶠ[𝓝 y] G := fun y hy => by
    filter_upwards [hQ.isOpen_compl.mem_nhds hy] with w hw
    exact if_neg fun h => hw (hQm w h.1 h.2.le)
  refine ⟨G', β, hβ, ⟨(hG.isOpen.union (φ.isOpen_inter_preimage isOpen_ball)).sdiff isClosed_singleton, fun y hy => ?_, fun y hy v => ?_, fun y hy => ?_⟩, fun y hy => c2 y fun h => hy (hQO h), s₀ + 2 * δ, fun p hp => ?_⟩
  · by_cases h : y ∈ φ.source ∧ ‖φ y‖ < r₁
    · have h1 : G' =ᶠ[𝓝 y] G₁ := by
        filter_upwards [φ.open_source.mem_nhds h.1, isOpen_ne.mem_nhds hy.2, (hφ.smooth y h.1).continuousAt.norm.eventually (gt_mem_nhds h.2)] with w a1 a2 a3 using c1 w a1 a2 a3
      refine ContMDiffAt.congr_of_eventuallyEq ?_ h1
      exact (hΛ.smooth y (hin y h.1 hy.2 (h.2.trans hr₁R))).clm_comp (contMDiffAt_cyl (hφ.smooth y h.1) (hσcyl y h.1 hy.2).1 hC.contMDiff hCp)
    · have h1 : y ∉ Q := by
        rintro ⟨w, hw, rfl⟩
        exact h ⟨φ.map_target (hQt hw), by rw [φ.right_inv (hQt hw)]; exact (mem_closedBall_zero_iff.1 hw).trans_lt hrr⟩
      have h2 : y ∈ Ω₁ := hy.1.resolve_right fun h' => h ⟨h'.1, (mem_ball_zero_iff.1 h'.2).trans (hr1.trans hrr)⟩
      exact (hG.smooth y h2).congr_of_eventuallyEq (c2 y h1)
  · by_cases h : y ∈ φ.source ∧ ‖φ y‖ < r₁
    · rw [c1 y h.1 hy.2 h.2]
      change K y (Λ y (C _ v)) = Λ y (C _ (Complex.I • v))
      rw [hCx, hΛ.cplx y (hin y h.1 hy.2 (h.2.trans hr₁R))]
    · have h1 : y ∉ Q := by
        rintro ⟨w, hw, rfl⟩
        exact h ⟨φ.map_target (hQt hw), by rw [φ.right_inv (hQt hw)]; exact (mem_closedBall_zero_iff.1 hw).trans_lt hrr⟩
      have h2 : y ∈ Ω₁ := hy.1.resolve_right fun h' => h ⟨h'.1, (mem_ball_zero_iff.1 h'.2).trans (hr1.trans hrr)⟩
      rw [(c2 y h1).self_of_nhds]; exact hG.cplx y h2 v
  · by_cases h : y ∈ φ.source ∧ ‖φ y‖ < r₁
    · rw [c1 y h.1 hy.2 h.2]
      exact (hΛ.inj y (hin y h.1 hy.2 (h.2.trans hr₁R))).comp (hCi _)
    · have h1 : y ∉ Q := by
        rintro ⟨w, hw, rfl⟩
        exact h ⟨φ.map_target (hQt hw), by rw [φ.right_inv (hQt hw)]; exact (mem_closedBall_zero_iff.1 hw).trans_lt hrr⟩
      have h2 : y ∈ Ω₁ := hy.1.resolve_right fun h' => h ⟨h'.1, (mem_ball_zero_iff.1 h'.2).trans (hr1.trans hrr)⟩
      rw [(c2 y h1).self_of_nhds]; exact hG.inj y h2
  · have h1 : Real.exp (-2 * Real.pi * p.1) < r := by rw [← hs₀]; exact exp_lt_of_lt (by linarith)
    obtain ⟨-, h2, h3, h4⟩ := hσ p (h1.trans hr2)
    have h5 : G' (σ p) = G₁ (σ p) := c1 _ h3 h2.2 (by rw [h4, GWMemoir.norm_expPolar]; exact h1.trans hrr)
    have h6 : C (cyl (φ (σ p))) = cj e (β.U (p.2 : S¹)) := by
      rw [h4, per_cyl hCp p]
      simp only [C, hτ1 _ hp, sub_self, zero_smul, one_smul, zero_add]
    rw [show X.polar φ p = σ p from rfl, h5]
    change Λ (σ p) ∘L C (cyl (φ (σ p))) = _
    rw [h6]

end SFT.Global
