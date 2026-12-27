import SFT.Building.IndexGlueFrame

/-!
# Comparison of two frames near a puncture

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3 and Lecture 8; preparation for the first Chern number of a glued building.

Let `K₁`, `K₂` be endomorphisms of `F` with `K³ = -K`, complex structures of the subspaces `im K₁`, `im K₂`.

* `tK K₁ K₂ = ½ (P₁ P₂ - K₁ K₂)`, `P = -K²`: a complex linear map `im K₂ → im K₁`, the identity if `K₁ = K₂`; `NearK K₁ K₂`: it is injective on `im K₂`.
* `UL.wind`: winding numbers of functions of `f(s, t)` for large `s` and of the limit.
The winding numbers at the punctures and at the nodal points are in `IndexGlueEndWind.lean`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff Uniformity
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev SFT.Fredholm
open SFT.EndSystem.EndBundle SFT.Global

noncomputable section

namespace SFT.Glue

local notation "S¹" => AddCircle (1 : ℝ)

/-! ## 1. The transfer map -/

section Transfer

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀]

/-- **The map `½ (P₁ P₂ - K₁ K₂)`.** -/
def tK (K₁ K₂ : F →L[ℝ] F) : F →L[ℝ] F := (1 / 2 : ℝ) • (K₁ ∘L (K₁ ∘L (K₂ ∘L K₂)) - K₁ ∘L K₂)

lemma tK_apply (K₁ K₂ : F →L[ℝ] F) (v : F) : tK K₁ K₂ v = (1 / 2 : ℝ) • (K₁ (K₁ (K₂ (K₂ v))) - K₁ (K₂ v)) := rfl

/-- It is injective on `im K₂`. -/
def NearK (K₁ K₂ : F →L[ℝ] F) : Prop := ∀ v, K₂ (K₂ v) = -v → tK K₁ K₂ v = 0 → v = 0

variable {K₁ K₂ : F →L[ℝ] F}

lemma tK_left (h : ∀ v, K₁ (K₁ (K₁ v)) = -K₁ v) (h' : ∀ v, K₂ (K₂ (K₂ v)) = -K₂ v) (v : F) : K₁ (tK K₁ K₂ v) = tK K₁ K₂ (K₂ v) := by
  rw [tK_apply, tK_apply, map_smul, map_sub, h, h', map_neg, map_neg]; congr 1; abel

/-- The values lie in `im K₁`. -/
lemma tK_proj (h : ∀ v, K₁ (K₁ (K₁ v)) = -K₁ v) (v : F) : -K₁ (K₁ (tK K₁ K₂ v)) = tK K₁ K₂ v := by
  rw [tK_apply, map_smul, map_smul, map_sub, map_sub, h, h, ← smul_neg]; congr 1; abel

lemma tK_self {v : F} (hv : K₁ (K₁ v) = -v) : tK K₁ K₁ v = v := by
  rw [tK_apply, hv, map_neg, map_neg, hv, neg_neg, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num

lemma nearK_self : NearK K₁ K₁ := fun v hv h0 => by rwa [tK_self hv] at h0

/-- **The comparison of two frames.** `ℓ` is a left inverse of a frame of `im K₁`, `g` a frame of `im K₂`. -/
def cmp (ℓ : F →L[ℝ] F₀) (K₁ K₂ : F →L[ℝ] F) (g : F₀ →L[ℝ] F) : F₀ →L[ℝ] F₀ := ℓ ∘L (tK K₁ K₂ ∘L g)

/-- `ℓ` is a complex linear isomorphism of `im K₁`. -/
structure IsLf (ℓ : F →L[ℝ] F₀) (K₁ : F →L[ℝ] F) : Prop where
  cube : ∀ v, K₁ (K₁ (K₁ v)) = -K₁ v
  cplx : ∀ v, ℓ (K₁ v) = Complex.I • ℓ v
  inj : ∀ v, K₁ (K₁ v) = -v → ℓ v = 0 → v = 0

/-- `g` is a complex frame of `im K₂`. -/
structure IsRf (K₂ : F →L[ℝ] F) (g : F₀ →L[ℝ] F) : Prop where
  cube : ∀ v, K₂ (K₂ (K₂ v)) = -K₂ v
  cplx : ∀ v, K₂ (g v) = g (Complex.I • v)
  inj : Injective g

variable {ℓ : F →L[ℝ] F₀} {g : F₀ →L[ℝ] F}

lemma IsRf.sq (h : IsRf K₂ g) (v : F₀) : K₂ (K₂ (g v)) = -g v := by rw [h.cplx, h.cplx, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]

lemma cmp_isCL (hℓ : IsLf ℓ K₁) (hg : IsRf K₂ g) : IsCL (cmp ℓ K₁ K₂ g) := fun v => by
  change ℓ (tK K₁ K₂ (g (Complex.I • v))) = Complex.I • ℓ (tK K₁ K₂ (g v))
  rw [← hg.cplx, ← tK_left hℓ.cube hg.cube, hℓ.cplx]

lemma cmp_injective (hℓ : IsLf ℓ K₁) (hg : IsRf K₂ g) (hn : NearK K₁ K₂) : Injective (cmp ℓ K₁ K₂ g) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => hg.inj ?_
  rw [map_zero]
  refine hn _ (hg.sq v) (hℓ.inj _ ?_ hv)
  exact neg_eq_iff_eq_neg.1 (tK_proj hℓ.cube _)

lemma cdet_cmp_ne_zero (hℓ : IsLf ℓ K₁) (hg : IsRf K₂ g) (hn : NearK K₁ K₂) : cdet (cmp ℓ K₁ K₂ g) ≠ 0 := cdet_ne_zero (cmp_isCL hℓ hg) (cmp_injective hℓ hg hn)

/-- The dependence on all the data is smooth. -/
lemma contDiff_cmp : ContDiff ℝ ∞ fun q : (F →L[ℝ] F₀) × (F →L[ℝ] F) × (F →L[ℝ] F) × (F₀ →L[ℝ] F) => cdet (cmp q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have h1 : ContDiff ℝ ∞ fun q : (F →L[ℝ] F₀) × (F →L[ℝ] F) × (F →L[ℝ] F) × (F₀ →L[ℝ] F) => q.2.1 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun q : (F →L[ℝ] F₀) × (F →L[ℝ] F) × (F →L[ℝ] F) × (F₀ →L[ℝ] F) => q.2.2.1 := by fun_prop
  exact contDiff_cdet.comp (contDiff_fst.clm_comp ((((h1.clm_comp (h1.clm_comp (h2.clm_comp h2))).sub (h1.clm_comp h2)).const_smul (1 / 2 : ℝ)).clm_comp (by fun_prop)))

end Transfer

/-! ## 2. Uniform limits -/

section Limits

variable {G G' G'' : Type*} [NormedAddCommGroup G] [NormedAddCommGroup G'] [NormedAddCommGroup G'']

lemma isCompact_range_per {g : ℝ → G} (hg : Continuous g) (hp : ∀ t, g (t + 1) = g t) : IsCompact (range g) := by
  have h : range g = g '' Icc 0 1 := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t, rfl⟩
    refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    have h4 := (show Periodic g 1 from hp).int_mul ⌊t⌋ (Int.fract t)
    rw [mul_one, Int.fract_add_floor] at h4
    exact h4.symm
  rw [h]; exact isCompact_Icc.image hg

/-- Continuous functions of a uniform limit. -/
theorem _root_.SFT.EndSystem.EndBundle.UL.comp {f : ℝ × ℝ → G} {g : ℝ → G} (h : UL f g) (hg : Continuous g) (hp : ∀ t, g (t + 1) = g t) {q : G → G'} (hq : Continuous q) : UL (fun p => q (f p)) fun t => q (g t) := fun ε hε => by
  have h1 := (isCompact_range_per hg hp).uniformContinuousAt_of_continuousAt q (fun a _ => hq.continuousAt) (dist_mem_uniformity hε)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_uniformity_dist.1 h1
  obtain ⟨s, hs⟩ := h δ hδ
  refine ⟨s, fun p hp' => ?_⟩
  have h3 : dist (q (g p.2)) (q (f p)) < ε := h2 (by rw [dist_comm, dist_eq_norm]; exact hs p hp') (mem_range_self p.2)
  rwa [dist_comm, dist_eq_norm] at h3

theorem _root_.SFT.EndSystem.EndBundle.UL.prod {f : ℝ × ℝ → G} {g : ℝ → G} {f' : ℝ × ℝ → G'} {g' : ℝ → G'} (h : UL f g) (h' : UL f' g') : UL (fun p => (f p, f' p)) fun t => (g t, g' t) := fun ε hε => by
  obtain ⟨s, hs⟩ := h ε hε
  obtain ⟨s', hs'⟩ := h' ε hε
  exact ⟨max s s', fun p hp => max_lt (hs p ((le_max_left _ _).trans hp)) (hs' p ((le_max_right _ _).trans hp))⟩

theorem _root_.SFT.EndSystem.EndBundle.UL.const (g : ℝ → G) : UL (fun p => g p.2) g := fun ε hε => ⟨0, fun p _ => by rw [sub_self, norm_zero]; exact hε⟩

theorem _root_.SFT.EndSystem.EndBundle.UL.congr {f f' : ℝ × ℝ → G} {g : ℝ → G} (h : UL f g) {s₀ : ℝ} (hf : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → f p = f' p) : UL f' g := fun ε hε => by
  obtain ⟨s, hs⟩ := h ε hε
  exact ⟨max s s₀, fun p hp => by rw [← hf p ((le_max_right _ _).trans hp)]; exact hs p ((le_max_left _ _).trans hp)⟩

/-- A shift of the angle. -/
theorem _root_.SFT.EndSystem.EndBundle.UL.shift {f : ℝ × ℝ → G} {g : ℝ → G} (h : UL f g) (θ : ℝ) : UL (fun p => f (p.1, p.2 + θ)) fun t => g (t + θ) := fun ε hε => by
  obtain ⟨s, hs⟩ := h ε hε
  exact ⟨s, fun p hp => hs (p.1, p.2 + θ) hp⟩

/-- **The winding numbers for large `s` and in the limit.** -/
theorem _root_.SFT.EndSystem.EndBundle.UL.wind {f : ℝ × ℝ → G} {g : ℝ → G} (h : UL f g) (hg : Continuous g) (hp : ∀ t, g (t + 1) = g t) {q : G → ℂ} (hq : Continuous q) {s₀ : ℝ} (hf : ∀ s, s₀ ≤ s → Continuous fun t => f (s, t))
    (hfp : ∀ s, s₀ ≤ s → ∀ t, f (s, t + 1) = f (s, t)) {k : ℤ} (hk : Wind (fun t => q (g t)) k) : ∃ s₁ : ℝ, ∀ s, s₁ ≤ s → Wind (fun t => q (f (s, t))) k := by
  obtain ⟨t₀, -, ht₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn (nonempty_Icc.2 zero_le_one) hk.1.norm.continuousOn
  have h1 : ∀ t, ‖q (g t₀)‖ ≤ ‖q (g t)‖ := fun t => by
    have h4 := (show Periodic g 1 from hp).int_mul ⌊t⌋ (Int.fract t)
    rw [mul_one, Int.fract_add_floor] at h4
    rw [h4]; exact ht₀ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  obtain ⟨s₁, hs₁⟩ := (h.comp hg hp hq) _ (norm_pos_iff.2 (hk.2.1 t₀))
  refine ⟨max s₀ s₁, fun s hs => hk.close (hq.comp (hf s ((le_max_left _ _).trans hs))) (fun t => by rw [hfp s ((le_max_left _ _).trans hs)]) fun t => ?_⟩
  exact (hs₁ (s, t) ((le_max_right _ _).trans hs)).trans_le (h1 t)

end Limits

end SFT.Glue
