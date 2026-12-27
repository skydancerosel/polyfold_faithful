import SFT.Orientation.EndRates
import SFT.Orientation.NeckOperator
import SFT.Orientation.NeckMapBundle

/-!
# The coefficient on a long neck

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 and §4.3–4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11 and §18.3.

On a long neck the projection, the complex structure, the term of order zero and the two frames are near their limits `G(t)L(t)`, `G(t)JL(t)`, `a(t)`, `G(t)`, with all derivatives and with a factor `ρ`. Then the coefficient of `∂_s + J∂_t + z` in the frame of the neck is near `S(t) = J L G' + 2 L a G`, with the same factor.

* `RateConv.smooth_comp_at`: composition with a map which is smooth near the limit.
* `cxAvg_rate`: the frame of the neck.
* `inv_rate`: its inverse.
* **`coef_rate`**: the coefficient.
* **`RateConv.eventually_ckLe`**: a family with the limit `0` at all points of a compact part of the cylinder is small in `C^k`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold.CylinderSobolev SFT.Fredholm

noncomputable section

namespace SFT.Orientation

variable {ι : Type*} {l : Filter ι} {ρ : ι → ℝ}

namespace RateConv

section

variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The families tend to their limits. -/
theorem tendsto {f : ι → E → F} {g : E → F} {y : E} (h : RateConv l ρ f g y) (hρ : ∀ᶠ i in l, 1 ≤ ρ i) {c : ℝ} (hc : Tendsto (fun i => (ρ i)⁻¹) l (𝓝 c)) : Tendsto (fun p : ι × E => f p.1 p.2) (l ×ˢ 𝓝 y) (𝓝 (g y)) :=
  (h.jets hρ hc).tendsto_zero

/-- **Composition with a map which is smooth near the limit.** -/
theorem smooth_comp_at {f : ι → E → F} {g : E → F} {y : E} {φ : F → G} {U : Set F} (hU : U ∈ 𝓝 (g y)) (hφ : ∀ z ∈ U, ContDiffAt ℝ ∞ φ z) (h : RateConv l ρ f g y) (hρ : ∀ᶠ i in l, 1 ≤ ρ i) {c : ℝ} (hc : Tendsto (fun i => (ρ i)⁻¹) l (𝓝 c)) :
    RateConv l ρ (fun i x => φ (f i x)) (fun x => φ (g x)) y := by
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  let χ : ContDiffBump (g y) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have h1 : ContDiff ℝ ∞ fun z => χ z • φ z := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ closedBall (g y) r
    · exact χ.contDiffAt.smul (hφ z (hs hz))
    · refine contDiffAt_const (c := (0 : G)) |>.congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
      rw [χ.zero_of_le_dist (le_of_lt (not_le.1 hw)), zero_smul]
  have h2 : ∀ z ∈ closedBall (g y) (r / 2), χ z • φ z = φ z := fun z hz => by rw [χ.one_of_mem_closedBall hz, one_smul]
  have hb := closedBall_mem_nhds (g y) (half_pos hr)
  exact (h.smooth_comp h1 hρ hc).congr (((h.tendsto hρ hc).eventually hb).mono fun p hp => (h2 _ hp).symm) ((h.smooth_lim.self_of_nhds.continuousAt.eventually hb).mono fun x hx => (h2 _ hx).symm)

variable (hρ : ∀ᶠ i in l, 1 ≤ ρ i) {c : ℝ} (hc : Tendsto (fun i => (ρ i)⁻¹) l (𝓝 c))
include hρ hc

theorem add {f f' : ι → E → F} {g g' : E → F} {y : E} (h : RateConv l ρ f g y) (h' : RateConv l ρ f' g' y) : RateConv l ρ (fun i x => f i x + f' i x) (fun x => g x + g' x) y :=
  (h.prodMk h').smooth_comp (φ := fun p : F × F => p.1 + p.2) (contDiff_fst.add contDiff_snd) hρ hc

theorem clm {f : ι → E → F} {g : E → F} {y : E} (L : F →L[ℝ] G) (h : RateConv l ρ f g y) : RateConv l ρ (fun i x => L (f i x)) (fun x => L (g x)) y := h.smooth_comp L.contDiff hρ hc

theorem comp {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {f : ι → E → F' →L[ℝ] G} {g : E → F' →L[ℝ] G} {f' : ι → E → F →L[ℝ] F'} {g' : E → F →L[ℝ] F'} {y : E} (h : RateConv l ρ f g y) (h' : RateConv l ρ f' g' y) :
    RateConv l ρ (fun i x => f i x ∘L f' i x) (fun x => g x ∘L g' x) y :=
  (h.prodMk h').smooth_comp (φ := fun p : (F' →L[ℝ] G) × (F →L[ℝ] F') => p.1 ∘L p.2) (contDiff_fst.clm_comp contDiff_snd) hρ hc

end

/-! ## 1. Smallness on a compact part of the cylinder -/

theorem pD_rate (hρ : ∀ᶠ i in l, 1 ≤ ρ i) {c : ℝ} (hc : Tendsto (fun i => (ρ i)⁻¹) l (𝓝 c)) {f : ι → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ} {y : ℝ × ℝ} (h : RateConv l ρ f g y) (a b : ℕ) : RateConv l ρ (fun i => pD a b (f i)) (pD a b g) y := by
  have h1 : ∀ b, RateConv l ρ (fun i => Dt^[b] (f i)) (Dt^[b] g) y := fun b => by
    induction b with
    | zero => exact h
    | succ b ih => simp only [Function.iterate_succ_apply']; exact ih.fderiv_apply hρ hc (0, 1)
  induction a with
  | zero => exact h1 b
  | succ a ih => simp only [pD, Function.iterate_succ_apply'] at ih ⊢; exact ih.fderiv_apply hρ hc (1, 0)

/-- **Smallness in `C^k`.** Smooth functions, `1`-periodic in `t`, which vanish for `|s| > a`, and which tend to `0` at all points with the factor `ρ`, are bounded by `ε ρ^{-1}` with their derivatives up to the order `k`. -/
theorem eventually_ckLe (hρ : ∀ᶠ i in l, 1 ≤ ρ i) {c : ℝ} (hc : Tendsto (fun i => (ρ i)⁻¹) l (𝓝 c)) {f : ι → ℝ × ℝ → ℝ} (hs : ∀ᶠ i in l, SmPer (f i)) {a : ℝ} (h0 : ∀ i (p : ℝ × ℝ), a < |p.1| → f i p = 0)
    (h : ∀ y : ℝ × ℝ, |y.1| ≤ a → RateConv l ρ f (fun _ => 0) y) (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, CkLe k (ε * (ρ i)⁻¹) (f i) := by
  have key : ∀ m n, ∀ᶠ i in l, ∀ x : ℝ × ℝ, |pD m n (f i) x| ≤ ε * (ρ i)⁻¹ := fun m n => by
    have z : pD m n (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := by
      have z1 : ∀ v : ℝ × ℝ, (fun p => _root_.fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) p v) = fun _ => 0 := fun v => by funext p; simp
      have z2 : Dt^[n] (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := Function.iterate_fixed (z1 _) n
      rw [pD, z2]; exact Function.iterate_fixed (z1 _) m
    let 𝒦 : Set (ℝ × ℝ) := Icc (-a) a ×ˢ Icc 0 1
    have hK : IsCompact 𝒦 := isCompact_Icc.prod isCompact_Icc
    have h1 : ∀ᶠ i in l, ∀ y ∈ 𝒦, |ρ i * pD m n (f i) y| < ε := by
      suffices h3 : {p : ι × (ℝ × ℝ) | |ρ p.1 * pD m n (f p.1) p.2| < ε} ∈ l ×ˢ 𝓝ˢ 𝒦 by
        obtain ⟨U, hU, W, hW, h4⟩ := Filter.mem_prod_iff.1 h3
        filter_upwards [hU] with i hi y hy using h4 (show (i, y) ∈ U ×ˢ W from ⟨hi, subset_of_mem_nhdsSet hW hy⟩)
      refine hK.mem_prod_nhdsSet_of_forall fun y hy => ?_
      have h2 := (pD_rate hρ hc (h y (abs_le.2 hy.1)) m n).conv.tendsto_zero
      rw [z] at h2
      simp only [sub_zero, smul_eq_mul] at h2
      filter_upwards [h2.eventually (Metric.ball_mem_nhds 0 hε)] with p hp
      simpa [Real.dist_eq] using hp
    filter_upwards [h1, hs, hρ] with i h2 h3 h4 x
    have r0 : 0 < ρ i := one_pos.trans_le h4
    by_cases hx : |x.1| ≤ a
    · have h5 := h2 (x.1, Int.fract x.2) ⟨abs_le.1 hx, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      rw [abs_mul, abs_of_pos r0] at h5
      rw [show pD m n (f i) x = pD m n (f i) (x.1, Int.fract x.2) from smPer_fract (pD_smPer h3 m n) x.1 x.2, ← div_eq_mul_inv, le_div_iff₀ r0, mul_comm]; exact h5.le
    · have h5 : f i =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).mem_nhds (not_le.1 hx)] with p hp using h0 i p hp
      have h6 : pD m n (f i) x = 0 := by
        have e1 : ∀ {u v : ℝ × ℝ → ℝ} (w : ℝ × ℝ), u =ᶠ[𝓝 x] v → (fun p => _root_.fderiv ℝ u p w) =ᶠ[𝓝 x] fun p => _root_.fderiv ℝ v p w := fun w h => h.eventuallyEq_nhds.mono fun p hp => by
          simp only; rw [Filter.EventuallyEq.fderiv_eq hp]
        have e2 : ∀ n, Dt^[n] (f i) =ᶠ[𝓝 x] Dt^[n] fun _ => 0 := fun n => by
          induction n with
          | zero => exact h5
          | succ n ih => simp only [Function.iterate_succ_apply']; exact e1 _ ih
        have e3 : ∀ m, Ds^[m] (Dt^[n] (f i)) =ᶠ[𝓝 x] Ds^[m] (Dt^[n] fun _ => 0) := fun m => by
          induction m with
          | zero => exact e2 n
          | succ m ih => simp only [Function.iterate_succ_apply']; exact e1 _ ih
        exact (e3 m).self_of_nhds.trans (congrFun z x)
      rw [h6, abs_zero]; positivity
  have h2 := (Finset.eventually_all (I := Finset.range (k + 1) ×ˢ Finset.range (k + 1)) (l := l) (p := fun q i => ∀ x : ℝ × ℝ, |pD q.1 q.2 (f i) x| ≤ ε * (ρ i)⁻¹)).2 fun q _ => key q.1 q.2
  filter_upwards [h2] with i hi m n hmn x
  exact hi (m, n) (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩) x

end RateConv

/-! ## 2. The coefficient in the frame of the neck -/

section Coef

variable {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : ℝ → V →L[ℝ] F} {L : ℝ → F →L[ℝ] V} {J : V →L[ℝ] V} {a : ℝ → F →L[ℝ] F} {y : ℝ × ℝ}
  (hρ : ∀ᶠ i in l, 1 ≤ ρ i) {c : ℝ} (hc : Tendsto (fun i => (ρ i)⁻¹) l (𝓝 c)) (LG : ∀ t v, L t (G t v) = v) (JJ : ∀ v, J (J v) = -v)
  {P K A : ι → ℝ × ℝ → F →L[ℝ] F} {Λ : ι → ℝ × ℝ → V →L[ℝ] F} {Λ' : ι → ℝ × ℝ → F →L[ℝ] V}

include hρ hc LG

section

variable (hP : RateConv l ρ P (fun q => G q.2 ∘L L q.2) y) (hK : RateConv l ρ K (fun q => G q.2 ∘L (J ∘L L q.2)) y)

include JJ hP hK in
/-- **The frame of the neck** is near `G(t)`, if the two frames which it interpolates are. -/
theorem cxAvg_rate {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {Λ₁ Λ₂ : ι → ℝ × ℝ → V →L[ℝ] F} (h1 : RateConv l ρ Λ₁ (fun q => G q.2) y) (h2 : RateConv l ρ Λ₂ (fun q => G q.2) y) :
    RateConv l ρ (fun i q => cxAvg (P i q) (K i q) J (χ q • Λ₁ i q + (1 - χ q) • Λ₂ i q)) (fun q => G q.2) y := by
  have hC : RateConv l ρ (fun _ => χ) χ y := .const (Eventually.of_forall fun _ => hχ.contDiffAt)
  have h3 := (((hC.prodMk (h1.prodMk h2)).prodMk (hP.prodMk hK))).smooth_comp (φ := fun p : (ℝ × (V →L[ℝ] F) × (V →L[ℝ] F)) × ((F →L[ℝ] F) × (F →L[ℝ] F)) =>
    (1 / 2 : ℝ) • (p.2.1 ∘L (p.1.1 • p.1.2.1 + (1 - p.1.1) • p.1.2.2) - p.2.2 ∘L (p.1.1 • p.1.2.1 + (1 - p.1.1) • p.1.2.2) ∘L J)) (by fun_prop) hρ hc
  refine h3.congr (Eventually.of_forall fun p => rfl) (Eventually.of_forall fun q => ContinuousLinearMap.ext fun v => ?_)
  have e : (χ q • G q.2 + (1 - χ q) • G q.2) = G q.2 := by module
  simp only [e]
  change G q.2 v = (1 / 2 : ℝ) • (G q.2 (L q.2 (G q.2 v)) - G q.2 (J (L q.2 (G q.2 (J v)))))
  rw [LG, LG, JJ, map_neg]; module

variable (hΛ : RateConv l ρ Λ (fun q => G q.2) y) (sL : ContDiff ℝ ∞ L)

include hP hΛ sL in
/-- **The inverse of the frame** is near `L(t)`. -/
theorem inv_rate (i1 : ∀ᶠ p in l ×ˢ 𝓝 y, ∀ v, Λ' p.1 p.2 (Λ p.1 p.2 v) = v) (i2 : ∀ᶠ p in l ×ˢ 𝓝 y, ∀ v, Λ p.1 p.2 (Λ' p.1 p.2 v) = P p.1 p.2 v) : RateConv l ρ Λ' (fun q => L q.2) y := by
  have hL : RateConv l ρ (fun _ q => L q.2) (fun q : ℝ × ℝ => L q.2) y := .const (Eventually.of_forall fun _ => (sL.comp contDiff_snd).contDiffAt)
  have h1 := RateConv.comp hρ hc hL hΛ
  have e1 : ∀ q : ℝ × ℝ, L q.2 ∘L G q.2 = 1 := fun q => ContinuousLinearMap.ext fun v => LG _ v
  have hU : {M : V →L[ℝ] V | IsUnit M} ∈ 𝓝 ((fun q : ℝ × ℝ => L q.2 ∘L G q.2) y) := by simp only [e1]; exact Units.isOpen.mem_nhds isUnit_one
  have h2 := RateConv.smooth_comp_at (g := fun q : ℝ × ℝ => L q.2 ∘L G q.2) (φ := Ring.inverse) hU (fun z hz => by obtain ⟨u, rfl⟩ := hz; exact contDiffAt_ringInverse ℝ u) h1 hρ hc
  refine (RateConv.comp hρ hc h2 (RateConv.comp hρ hc hL hP)).congr ?_ (Eventually.of_forall fun q => ContinuousLinearMap.ext fun v => ?_)
  · filter_upwards [i1, i2, (h1.tendsto hρ hc).eventually hU] with p a1 a2 a3
    refine ContinuousLinearMap.ext fun v => ?_
    change _ = Ring.inverse (L p.2.2 ∘L Λ p.1 p.2) (L p.2.2 (P p.1 p.2 v))
    rw [← a2]
    have e2 := congrArg (fun T : V →L[ℝ] V => T (Λ' p.1 p.2 v)) (Ring.inverse_mul_cancel _ a3)
    exact e2.symm
  · change _ = Ring.inverse (L q.2 ∘L G q.2) (L q.2 (G q.2 (L q.2 v)))
    rw [e1, Ring.inverse_one, LG]; rfl

variable (sG : ContDiff ℝ ∞ G) (hA : RateConv l ρ A (fun q => a q.2) y) {S : ℝ → V →L[ℝ] V} (eS : ∀ t v, J (L t (deriv G t v)) + (2 : ℝ) • L t (a t (G t v)) = S t v)

include hK hΛ sG hA eS in
/-- **The coefficient on the neck** is near `S(t)`. -/
theorem coef_rate (hΛ' : RateConv l ρ Λ' (fun q => L q.2) y) : RateConv l ρ (fun i q => Λ' i q ∘L (fderiv ℝ (Λ i) q (1, 0) + K i q ∘L fderiv ℝ (Λ i) q (0, 1) + (2 : ℝ) • (A i q ∘L Λ i q))) (fun q => S q.2) y := by
  have h1 := hΛ.fderiv_apply hρ hc (1, 0)
  have h2 := RateConv.comp hρ hc hK (hΛ.fderiv_apply hρ hc (0, 1))
  have h3 := RateConv.clm hρ hc ((2 : ℝ) • ContinuousLinearMap.id ℝ (V →L[ℝ] F)) (RateConv.comp hρ hc hA hΛ)
  refine (RateConv.comp hρ hc hΛ' (RateConv.add hρ hc (RateConv.add hρ hc h1 h2) h3)).congr (Eventually.of_forall fun p => rfl) (Eventually.of_forall fun q => ContinuousLinearMap.ext fun v => ?_)
  have hd : HasFDerivAt (fun q : ℝ × ℝ => G q.2) ((ContinuousLinearMap.toSpanSingleton ℝ (deriv G q.2)) ∘L ContinuousLinearMap.snd ℝ ℝ ℝ) q := ((sG.differentiable (by simp)) q.2).hasDerivAt.hasFDerivAt.comp q hasFDerivAt_snd
  have d1 : fderiv ℝ (fun q : ℝ × ℝ => G q.2) q (1, 0) = 0 := by rw [hd.fderiv]; simp
  have d2 : fderiv ℝ (fun q : ℝ × ℝ => G q.2) q (0, 1) = deriv G q.2 := by rw [hd.fderiv]; simp
  simp only [d1, d2]
  change _ = L q.2 (0 + G q.2 (J (L q.2 (deriv G q.2 v))) + (2 : ℝ) • a q.2 (G q.2 v))
  rw [zero_add, map_add, LG, map_smul, eS]

end

end Coef

end SFT.Orientation
