import SFT.Fredholm.EndCalculus
import GWMemoir.General.BubbleTreeJets

/-!
# Convergence with all derivatives at a rate

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 and §4.4–4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §8.2 and §18.3.

On a neck of length `2 R_i` the glued map and the coefficients of its linearization converge to those of the trivial cylinder with all derivatives, and the difference multiplied by `ρ_i = e^{δ R_i}` still tends to `0`.

* **`RateConv l ρ f g y`**: `ρ_i (f_i - g) → 0` with all derivatives near `y`, for smooth maps.
* `RateConv.jets`: then `f_i → g` with all derivatives, if `ρ_i ≥ 1`.
* `RateConv.bilinear`, `RateConv.fderiv_apply`, `RateConv.prodMk`, **`RateConv.smooth_comp`**: products, derivatives, pairs, and the composition with a smooth map of the values (Hadamard's lemma).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology GWMemoir.General SFT.Fredholm
open scoped ContDiff

noncomputable section

namespace SFT.Orientation

variable {ι : Type*} {l : Filter ι} {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **`ρ_i (f_i - g) → 0` with all derivatives near `y`.** -/
structure RateConv (l : Filter ι) (ρ : ι → ℝ) (f : ι → E → F) (g : E → F) (y : E) : Prop where
  smooth : ∀ᶠ p in l ×ˢ 𝓝 y, ContDiffAt ℝ ∞ (f p.1) p.2
  smooth_lim : ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y'
  conv : PointJetConv ⊤ l (fun i x => ρ i • (f i x - g x)) (fun _ => 0) y

namespace RateConv

variable {ρ : ι → ℝ} {f f' : ι → E → F} {g g' : E → F} {y : E}

theorem const (h : ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y') : RateConv l ρ (fun _ => g) g y :=
  ⟨eventually_snd h, h, (PointJetConv.const (g := fun _ => (0 : F)) (Eventually.of_forall fun _ => contDiffAt_const)).congr (Eventually.of_forall fun p => by rw [sub_self, smul_zero]) EventuallyEq.rfl⟩

theorem congr (h : RateConv l ρ f g y) (hf : ∀ᶠ p in l ×ˢ 𝓝 y, f' p.1 p.2 = f p.1 p.2) (hg : g' =ᶠ[𝓝 y] g) : RateConv l ρ f' g' y where
  smooth := by filter_upwards [eventuallyEq_nhds_of_prod hf, h.smooth] with p h1 h2 using h2.congr_of_eventuallyEq h1
  smooth_lim := by filter_upwards [hg.eventually_nhds, h.smooth_lim] with p h1 h2 using h2.congr_of_eventuallyEq h1
  conv := h.conv.congr (by filter_upwards [hf, eventually_snd hg] with p h1 h2; rw [h1, h2]) EventuallyEq.rfl

/-- The maps converge with all derivatives if `ρ_i ≥ 1`. -/
theorem jets (h : RateConv l ρ f g y) (hρ : ∀ᶠ i in l, 1 ≤ ρ i) {c : ℝ} (hc : Tendsto (fun i => (ρ i)⁻¹) l (𝓝 c)) : PointJetConv ⊤ l f g y := by
  have h1 : PointJetConv ⊤ l (fun i x => g x + (ρ i)⁻¹ • (ρ i • (f i x - g x))) (fun x => g x + c • (0 : F)) y :=
    PointJetConv.smooth_comp (g₂ := fun q : F × ℝ × F => q.1 + q.2.1 • q.2.2) (Eventually.of_forall fun _ => (contDiff_fst.add (contDiff_snd.fst.smul contDiff_snd.snd)).contDiffAt)
      ((PointJetConv.const h.smooth_lim).prodMk ((PointJetConv.of_const hc).prodMk h.conv))
  refine h1.congr ?_ (Eventually.of_forall fun x => by simp)
  filter_upwards [tendsto_fst.eventually hρ] with p hp
  rw [smul_smul, inv_mul_cancel₀ (by linarith), one_smul, add_sub_cancel]

theorem mono {ρ' : ι → ℝ} (h : RateConv l ρ f g y) {c : ℝ} (hc : Tendsto (fun i => ρ' i / ρ i) l (𝓝 c)) (h0 : ∀ᶠ i in l, ρ i ≠ 0) : RateConv l ρ' f g y where
  smooth := h.smooth
  smooth_lim := h.smooth_lim
  conv := by
    have h1 : PointJetConv ⊤ l (fun i x => (ρ' i / ρ i) • (ρ i • (f i x - g x))) (fun _ => c • (0 : F)) y :=
      PointJetConv.smooth_comp (g₂ := fun q : ℝ × F => q.1 • q.2) (Eventually.of_forall fun _ => (contDiff_fst.smul contDiff_snd).contDiffAt) ((PointJetConv.of_const hc).prodMk h.conv)
    refine h1.congr ?_ (Eventually.of_forall fun x => (smul_zero c).symm)
    filter_upwards [tendsto_fst.eventually h0] with p hp
    rw [smul_smul, div_mul_cancel₀ _ hp]

theorem prodMk {f₂ : ι → E → G} {g₂ : E → G} (h : RateConv l ρ f g y) (h₂ : RateConv l ρ f₂ g₂ y) : RateConv l ρ (fun i x => (f i x, f₂ i x)) (fun x => (g x, g₂ x)) y where
  smooth := by filter_upwards [h.smooth, h₂.smooth] with p a b using a.prodMk b
  smooth_lim := by filter_upwards [h.smooth_lim, h₂.smooth_lim] with p a b using a.prodMk b
  conv := h.conv.prodMk h₂.conv

/-- **Products.** -/
theorem bilinear (B : F →L[ℝ] G →L[ℝ] H) {f₂ : ι → E → G} {g₂ : E → G} (h : RateConv l ρ f g y) (h₂ : RateConv l ρ f₂ g₂ y) (hρ : ∀ᶠ i in l, 1 ≤ ρ i) {c : ℝ} (hc : Tendsto (fun i => (ρ i)⁻¹) l (𝓝 c)) :
    RateConv l ρ (fun i x => B (f i x) (f₂ i x)) (fun x => B (g x) (g₂ x)) y where
  smooth := by filter_upwards [h.smooth, h₂.smooth] with p a b using (B.contDiff.contDiffAt.comp p.2 a).clm_apply b
  smooth_lim := by filter_upwards [h.smooth_lim, h₂.smooth_lim] with p a b using (B.contDiff.contDiffAt.comp p a).clm_apply b
  conv := by
    have sB : ContDiff ℝ ∞ fun q : F × G => B q.1 q.2 := (B.contDiff.comp contDiff_fst).clm_apply contDiff_snd
    have h1 := PointJetConv.smooth_comp (g₂ := fun q : (F × G) × F × G => B q.1.1 q.2.2 + B q.2.1 q.1.2) (Eventually.of_forall fun _ => ((sB.comp (contDiff_fst.fst.prodMk contDiff_snd.snd)).add (sB.comp (contDiff_snd.fst.prodMk contDiff_fst.snd))).contDiffAt)
      (((PointJetConv.const h.smooth_lim).prodMk (h₂.jets hρ hc)).prodMk (h.conv.prodMk h₂.conv))
    refine h1.congr (Eventually.of_forall fun p => ?_) (Eventually.of_forall fun x => by simp)
    simp only [map_smul, map_sub, _root_.smul_apply, _root_.sub_apply]
    module

/-- **Derivatives.** -/
theorem fderiv (h : RateConv l ρ f g y) : RateConv l ρ (fun i => fderiv ℝ (f i)) (_root_.fderiv ℝ g) y where
  smooth := h.smooth.mono fun p hp => hp.fderiv_right (by simp)
  smooth_lim := h.smooth_lim.mono fun p hp => hp.fderiv_right (by simp)
  conv := by
    have h1 : PointJetConv ⊤ l (fun i => _root_.fderiv ℝ fun x => ρ i • (f i x - g x)) (_root_.fderiv ℝ fun _ => (0 : F)) y := PointJetConv.of_forall_nat fun n => (h.conv.mono le_top).fderiv
    refine h1.congr ?_ (Eventually.of_forall fun x => by simp)
    filter_upwards [h.smooth, eventually_snd h.smooth_lim] with p a b
    have da := a.differentiableAt (by simp)
    have db := b.differentiableAt (by simp)
    have d1 : HasFDerivAt (fun x => ρ p.1 • (f p.1 x - g x)) (ρ p.1 • (_root_.fderiv ℝ (f p.1) p.2 - _root_.fderiv ℝ g p.2)) p.2 := (da.hasFDerivAt.sub db.hasFDerivAt).const_smul (ρ p.1)
    exact d1.fderiv.symm

theorem fderiv_apply (h : RateConv l ρ f g y) (hρ : ∀ᶠ i in l, 1 ≤ ρ i) {c : ℝ} (hc : Tendsto (fun i => (ρ i)⁻¹) l (𝓝 c)) (v : E) : RateConv l ρ (fun i x => _root_.fderiv ℝ (f i) x v) (fun x => _root_.fderiv ℝ g x v) y :=
  bilinear (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) h.fderiv (const (g := fun _ => v) (Eventually.of_forall fun _ => contDiffAt_const)) hρ hc

theorem comp_right {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {τ : E' → E} {y' : E'} (h : RateConv l ρ f g (τ y')) (hτ : ∀ᶠ x in 𝓝 y', ContDiffAt ℝ ∞ τ x) : RateConv l ρ (fun i x => f i (τ x)) (fun x => g (τ x)) y' where
  smooth := by
    have c1 : Tendsto (fun p : ι × E' => (p.1, τ p.2)) (l ×ˢ 𝓝 y') (l ×ˢ 𝓝 (τ y')) := tendsto_fst.prodMk (hτ.self_of_nhds.continuousAt.tendsto.comp tendsto_snd)
    filter_upwards [c1.eventually h.smooth, eventually_snd hτ] with p a b using a.comp p.2 b
  smooth_lim := by filter_upwards [hτ.self_of_nhds.continuousAt.eventually h.smooth_lim, hτ] with p a b using a.comp p b
  conv := h.conv.comp_smooth hτ

/-- **Composition with a smooth map of the values.** -/
theorem smooth_comp {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] {f : ι → E → F} {g : E → F} {φ : F → G} (hφ : ContDiff ℝ ∞ φ) (h : RateConv l ρ f g y) (hρ : ∀ᶠ i in l, 1 ≤ ρ i) {c : ℝ} (hc : Tendsto (fun i => (ρ i)⁻¹) l (𝓝 c)) :
    RateConv l ρ (fun i x => φ (f i x)) (fun x => φ (g x)) y where
  smooth := h.smooth.mono fun p a => hφ.contDiffAt.comp p.2 a
  smooth_lim := h.smooth_lim.mono fun p a => hφ.contDiffAt.comp p a
  conv := by
    obtain ⟨D, hD, e⟩ := exists_hadamard hφ
    have h1 := PointJetConv.smooth_comp (g₂ := fun q : (F × F) × F => D (q.1.1, q.1.2 - q.1.1) q.2) (Eventually.of_forall fun _ => ((hD.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.sub contDiff_fst.fst))).clm_apply contDiff_snd).contDiffAt)
      (((PointJetConv.const h.smooth_lim).prodMk (h.jets hρ hc)).prodMk h.conv)
    refine h1.congr (Eventually.of_forall fun p => ?_) (Eventually.of_forall fun x => by simp)
    have := e (g p.2) (f p.1 p.2 - g p.2)
    rw [add_sub_cancel] at this
    simp only [map_smul]
    rw [← this]

end RateConv

end SFT.Orientation
