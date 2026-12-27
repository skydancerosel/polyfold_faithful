import SFT.Building.IndexGlueGeom

/-!
# The first Chern number of a bundle does not change under gluing

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3 and Lecture 8.

Let `X'` be glued from `X` along pairs of punctures and nodal points, and let `V → X`, `V' → X'` be bundles with frames at the punctures. On the part of `X` which remains, `V` is close to the bundle
induced by `V'`; at the glued punctures the frames of `V` are matched. Then the first Chern numbers relative to the frames at the punctures are equal.

* `GlueBundle`: these conditions.
* **`chern_glue`**: `c₁(V) = c₁(V')`. The determinant of the comparison of a frame of `V` and a frame of `V'` is a function without zeros on the punctured surface `X`; the sum of its winding numbers
  is `0` (`wind_sum`), the winding numbers on the two sides of a neck cancel, and the others are the differences of the Maslov indices.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev SFT.Fredholm
open SFT.EndSystem.EndBundle SFT.Global

noncomputable section

namespace SFT.Glue

local notation "S¹" => AddCircle (1 : ℝ)

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀] {B : W.EndBundle F} {B' : W'.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F}

/-- The middle circle of a neck, as a curve in the glued surface. -/
def GlueGeom.mid {P : Set X.S} {P' : Set X'.S} (𝒩 : GlueGeom X X' P P') (z : X.S) (t : ℝ) : X'.S := 𝒩.pr (X.polar (𝒩.φ z) (𝒩.m z, t))

/-- **Bundles over a surface and over a surface glued from it**, which are close to each other, with matched frames at the glued punctures. `K₀`, `G₀`, `L₀` are the limits of `K` and of the frames at the
punctures. -/
structure GlueBundle (𝓕 : B.PunctureFrames A) (𝓕' : B'.PunctureFrames A') (𝒢 : GlobalFrame F₀ 𝓕) (𝒢' : GlobalFrame F₀ 𝓕') (𝒩 : GlueGeom X X' W.pts W'.pts)
    (K₀ : W.Γ → ℝ → F →L[ℝ] F) (G₀ : ∀ x, ℝ → 𝓕.V x →L[ℝ] F) (L₀ : ∀ x, ℝ → F →L[ℝ] 𝓕.V x)
    (K₀' : W'.Γ → ℝ → F →L[ℝ] F) (G₀' : ∀ x, ℝ → 𝓕'.V x →L[ℝ] F) (L₀' : ∀ x, ℝ → F →L[ℝ] 𝓕'.V x) : Prop where
  lim : ∀ x, LimAt (𝓕.Φ x) (K₀ x) (G₀ x) (L₀ x)
  lim' : ∀ x, LimAt (𝓕'.Φ x) (K₀' x) (G₀' x) (L₀' x)
  coord : ∀ x : W.Γ, 𝒩.φ x.1 = (𝓕.Φ x).φ
  /-- the bundles are close to each other -/
  near : ∀ y ∉ W.pts, NearK (B.K y) (B'.K (𝒩.prT y))
  near_mid : ∀ x : W.Γ, x.1 ∈ 𝒩.N → ∀ t, NearK (K₀ x t) (B'.K (𝒩.mid x.1 t))
  near_node : ∀ z ∈ W.pts, z ∉ W.Γ → z ∈ 𝒩.N → ∀ t, NearK (B.K z) (B'.K (𝒩.mid z t))
  near_kept : ∀ z ∈ W.pts, z ∉ W.Γ → z ∉ 𝒩.N → NearK (B.K z) (B'.K (𝒩.pr z))
  /-- the glued pairs -/
  pair_Γ : ∀ z ∈ 𝒩.N, z ∈ W.Γ → 𝒩.τ z ∈ W.Γ
  pair_D : ∀ z ∈ 𝒩.N, z ∉ W.Γ → s(z, 𝒩.τ z) ∈ W.D
  /-- the frames at the two punctures of a glued pair are matched -/
  matched : ∀ x x' : W.Γ, x.1 ∈ 𝒩.N → 𝒩.τ x.1 = x'.1 → ∀ a : ℤ,
    Wind (fun t => cdet (cmp ((𝒢.e x : 𝓕.V x →L[ℝ] F₀) ∘L L₀ x t) (K₀ x t) (B'.K (𝒩.mid x.1 t)) (𝒢'.G (𝒩.mid x.1 t)))) a →
    Wind (fun t => cdet (cmp ((𝒢.e x' : 𝓕.V x' →L[ℝ] F₀) ∘L L₀ x' (𝒩.θ x.1 - t)) (K₀ x' (𝒩.θ x.1 - t)) (B'.K (𝒩.mid x.1 t)) (𝒢'.G (𝒩.mid x.1 t)))) a
  /-- the points which are not glued -/
  bij : BijOn 𝒩.pr (W.Γ \ 𝒩.N) W'.Γ
  kept_node : ∀ z ∈ W.pts, z ∉ W.Γ → z ∉ 𝒩.N → 𝒩.pr z ∈ W'.pts ∧ 𝒩.pr z ∉ W'.Γ ∧ ContinuousAt 𝒩.pr z
  /-- at the other punctures `pr` is a rotation in the coordinates, up to a homotopy `h_λ` -/
  kept_Γ : ∀ (x : W.Γ) (x' : W'.Γ), x.1 ∉ 𝒩.N → 𝒩.pr x.1 = x'.1 → ∃ ϑ s₀ : ℝ, ∃ hh : ℝ × (ℝ × ℝ) → X'.S,
    (ContinuousOn hh (Icc 0 1 ×ˢ {p | s₀ ≤ p.1})) ∧ (∀ l ∈ Icc (0 : ℝ) 1, ∀ s t : ℝ, s₀ ≤ s → hh (l, (s, t + 1)) = hh (l, (s, t))) ∧
    (∀ p : ℝ × ℝ, s₀ ≤ p.1 → hh (0, p) = X'.polar (𝓕'.Φ x').φ (p.1, p.2 + ϑ)) ∧ (∀ p : ℝ × ℝ, s₀ ≤ p.1 → hh (1, p) = 𝒩.pr (X.polar (𝒩.φ x.1) p)) ∧
    (∀ l ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, s₀ ≤ p.1 → hh (l, p) ∉ W'.pts ∧ NearK (B.K (X.polar (𝒩.φ x.1) p)) (B'.K (hh (l, p)))) ∧
    Wind (fun t => cdet (cmp ((𝒢.e x : 𝓕.V x →L[ℝ] F₀) ∘L L₀ x t) (K₀ x t) (K₀' x' (t + ϑ)) (G₀' x' (t + ϑ) ∘L ((𝒢'.e x').symm : F₀ →L[ℝ] 𝓕'.V x')))) 0

/-- The winding number of the comparison along a homotopy of the second frame. -/
theorem wind_homotopy {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀]
    {L : ℝ → F →L[ℝ] F₀} {K : ℝ → F →L[ℝ] F} {K' : ℝ × ℝ → F →L[ℝ] F} {G' : ℝ × ℝ → F₀ →L[ℝ] F} (c1 : Continuous L) (c2 : Continuous K) (c3 : ContinuousOn K' (Icc 0 1 ×ˢ univ)) (c4 : ContinuousOn G' (Icc 0 1 ×ˢ univ))
    (p1 : ∀ t, L (t + 1) = L t ∧ K (t + 1) = K t) (p2 : ∀ l ∈ Icc (0 : ℝ) 1, ∀ t, K' (l, t + 1) = K' (l, t) ∧ G' (l, t + 1) = G' (l, t)) (hL : ∀ t, IsLf (L t) (K t))
    (hG : ∀ l ∈ Icc (0 : ℝ) 1, ∀ t, IsRf (K' (l, t)) (G' (l, t)) ∧ NearK (K t) (K' (l, t))) {k : ℤ} (hw : Wind (fun t => cdet (cmp (L t) (K t) (K' (0, t)) (G' (0, t)))) k) :
    Wind (fun t => cdet (cmp (L t) (K t) (K' (1, t)) (G' (1, t)))) k := by
  have c5 : ContinuousOn (fun q : ℝ × ℝ => (L q.2, K q.2, K' q, G' q)) (Icc 0 1 ×ˢ univ) := (c1.comp continuous_snd).continuousOn.prodMk ((c2.comp continuous_snd).continuousOn.prodMk (c3.prodMk c4))
  have h2 : Continuous fun q : (F →L[ℝ] F₀) × (F →L[ℝ] F) × (F →L[ℝ] F) × (F₀ →L[ℝ] F) => cdet (cmp q.1 q.2.1 q.2.2.1 q.2.2.2) := contDiff_cmp.continuous
  have h3 := h2.comp_continuousOn c5
  have h1 : ContinuousOn (fun q : ℝ × ℝ => cdet (cmp (L q.2) (K q.2) (K' q) (G' q))) (Icc 0 1 ×ˢ univ) := h3.congr fun q _ => by simp only [Function.comp_apply]
  refine Wind.homotopyOn (H := fun q : ℝ × ℝ => cdet (cmp (L q.2) (K q.2) (K' q) (G' q))) isPreconnected_Icc h1 (fun l hl t => cdet_cmp_ne_zero (hL t) (hG l hl t).1 (hG l hl t).2) (fun l hl t => ?_)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) hw
  rw [(p1 t).1, (p1 t).2, (p2 l hl t).1, (p2 l hl t).2]

namespace GlueBundle

variable {𝓕 : B.PunctureFrames A} {𝓕' : B'.PunctureFrames A'} {𝒢 : GlobalFrame F₀ 𝓕} {𝒢' : GlobalFrame F₀ 𝓕'} {𝒩 : GlueGeom X X' W.pts W'.pts}
  {K₀ : W.Γ → ℝ → F →L[ℝ] F} {G₀ : ∀ x, ℝ → 𝓕.V x →L[ℝ] F} {L₀ : ∀ x, ℝ → F →L[ℝ] 𝓕.V x}
  {K₀' : W'.Γ → ℝ → F →L[ℝ] F} {G₀' : ∀ x, ℝ → 𝓕'.V x →L[ℝ] F} {L₀' : ∀ x, ℝ → F →L[ℝ] 𝓕'.V x}
  (h : GlueBundle 𝓕 𝓕' 𝒢 𝒢' 𝒩 K₀ G₀ L₀ K₀' G₀' L₀') (hB : Values F₀ B) (hB' : Values F₀ B')
include h

/-- **The determinant of the comparison of the two frames.** -/
def dt (𝒢 : GlobalFrame F₀ 𝓕) (𝒢' : GlobalFrame F₀ 𝓕') (𝒩 : GlueGeom X X' W.pts W'.pts) (y : X.S) : ℂ := cdet (cmp (𝒢.L y) (B.K y) (B'.K (𝒩.prT y)) (𝒢'.G (𝒩.prT y)))

lemma smooth_dt {y : X.S} (hy : y ∉ W.pts) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (dt 𝒢 𝒢' 𝒩) y ∧ dt 𝒢 𝒢' 𝒩 y ≠ 0 := by
  obtain ⟨h1, h2⟩ := 𝒩.smooth_prT hy
  have c1 := 𝒢.L_coeff.smooth y hy
  have c2 := B.K_coeff.smooth y hy
  have c3 := ContMDiffAt.comp (g := B'.K) y (B'.K_coeff.smooth _ h2) h1
  have c4 := ContMDiffAt.comp (g := 𝒢'.G) y (𝒢'.G_coeff.smooth _ h2) h1
  exact ⟨contDiff_cmp.contDiffAt.contMDiffAt.comp y (c1.prodMk_space (c2.prodMk_space (c3.prodMk_space c4))), cdet_cmp_ne_zero (isLf_L 𝒢.toSurfFrame hy) (isRf_G 𝒢'.toSurfFrame h2) (h.near y hy)⟩

/-- The middle circle: continuous, of period `1`, off the special points. -/
lemma mid_spec {z : X.S} (hz : z ∈ 𝒩.N) : (Continuous fun t => B'.K (𝒩.mid z t)) ∧ (Continuous fun t => 𝒢'.G (𝒩.mid z t)) ∧ (∀ t, 𝒩.mid z (t + 1) = 𝒩.mid z t) ∧ ∀ t, 𝒩.mid z t ∉ W'.pts := by
  have hm : 𝒩.S₀ ≤ 𝒩.m z := by have := 𝒩.hm z hz; linarith
  have h1 : ∀ t : ℝ, _ := fun t => 𝒩.smooth_neck z hz (𝒩.m z, t) hm le_rfl
  have c := continuous_circle (f := 𝒩.pr) (fun t => 𝒩.target z hz (𝒩.m z, t) hm) fun t => (h1 t).1.continuousAt
  refine ⟨continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := B'.K) (B'.K_coeff.smooth _ (h1 t).2).continuousAt c.continuousAt,
    continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := 𝒢'.G) (𝒢'.G_coeff.smooth _ (h1 t).2).continuousAt c.continuousAt, fun t => GlueGeom.per_pr _ _, fun t => (h1 t).2⟩

lemma second_mid {z : X.S} (hz : z ∈ 𝒩.N) : Second (fun p => B'.K (𝒩.prT (X.polar (𝒩.φ z) p))) (fun p => 𝒢'.G (𝒩.prT (X.polar (𝒩.φ z) p))) (fun t => B'.K (𝒩.mid z t)) fun t => 𝒢'.G (𝒩.mid z t) := by
  obtain ⟨c1, c2, c3, c4⟩ := h.mid_spec hz
  have e : ∀ p : ℝ × ℝ, 𝒩.m z ≤ p.1 → 𝒩.prT (X.polar (𝒩.φ z) p) = 𝒩.mid z p.2 := fun p hp => 𝒩.prT_deep hz hp
  refine ⟨(UL.const fun t => B'.K (𝒩.mid z t)).congr (s₀ := 𝒩.m z) fun p hp => by rw [e p hp], (UL.const fun t => 𝒢'.G (𝒩.mid z t)).congr (s₀ := 𝒩.m z) fun p hp => by rw [e p hp],
    c1, c2, fun t => by rw [c3], fun t => by rw [c3], 𝒩.m z, fun s hs => ⟨c1.congr fun t => by rw [e (s, t) hs], c2.congr fun t => by rw [e (s, t) hs], fun t => ⟨?_, ?_, ?_⟩⟩⟩
  · rw [e (s, t + 1) hs, e (s, t) hs, c3]
  · rw [e (s, t + 1) hs, e (s, t) hs, c3]
  · rw [e (s, t) hs]; exact isRf_G 𝒢'.toSurfFrame (c4 t)

/-- **The winding number at a glued puncture.** -/
theorem wind_glued (x : W.Γ) (hx : x.1 ∈ 𝒩.N) : ∃ a : ℤ, Wind (fun t => cdet (cmp ((𝒢.e x : 𝓕.V x →L[ℝ] F₀) ∘L L₀ x t) (K₀ x t) (B'.K (𝒩.mid x.1 t)) (𝒢'.G (𝒩.mid x.1 t)))) a ∧
    ∃ s₀ : ℝ, ∀ s, s₀ ≤ s → Wind (fun t => dt 𝒢 𝒢' 𝒩 (X.polar (𝒩.φ x.1) (s, t))) (a - maslov (spLoop (𝒢.β x))) := by
  obtain ⟨c1, c2, c3, c4⟩ := h.mid_spec hx
  have hl := h.lim x
  obtain ⟨a, ha⟩ := exists_wind (f := fun t => cdet (cmp ((𝒢.e x : 𝓕.V x →L[ℝ] F₀) ∘L L₀ x t) (K₀ x t) (B'.K (𝒩.mid x.1 t)) (𝒢'.G (𝒩.mid x.1 t))))
    (contDiff_cmp.continuous.comp ((continuous_const.clm_comp hl.cont_L).prodMk (hl.cont_K.prodMk (c1.prodMk c2))))
    (fun t => cdet_cmp_ne_zero (hl.isLf (𝒢.e_cplx x) t) (isRf_G 𝒢'.toSurfFrame (c4 t)) (h.near_mid x hx t)) fun t => by rw [hl.per_L, hl.per_K, c3]
  obtain ⟨s₁, h1⟩ := wind_puncture 𝒢 x hl (h.second_mid hx) ha
  exact ⟨a, ha, s₁, fun s hs => (h1 s hs).congr fun t => by rw [h.coord x]; rfl⟩

include hB in
/-- The winding number at a glued point of a nodal pair. -/
theorem wind_glued_node {z : X.S} (hz : z ∈ W.pts) (hΓ : z ∉ W.Γ) (hN : z ∈ 𝒩.N) : ∃ a : ℤ, Wind (fun t => cdet (cmp (𝒢.L z) (B.K z) (B'.K (𝒩.mid z t)) (𝒢'.G (𝒩.mid z t)))) a ∧
    ∃ s₀ : ℝ, ∀ s, s₀ ≤ s → Wind (fun t => dt 𝒢 𝒢' 𝒩 (X.polar (𝒩.φ z) (s, t))) a := by
  obtain ⟨c1, c2, c3, c4⟩ := h.mid_spec hN
  obtain ⟨a, ha⟩ := exists_wind (f := fun t => cdet (cmp (𝒢.L z) (B.K z) (B'.K (𝒩.mid z t)) (𝒢'.G (𝒩.mid z t))))
    (contDiff_cmp.continuous.comp (continuous_const.prodMk (continuous_const.prodMk (c1.prodMk c2))))
    (fun t => cdet_cmp_ne_zero (isLf_node hB 𝒢.toSurfFrame hz hΓ) (isRf_G 𝒢'.toSurfFrame (c4 t)) (h.near_node z hz hΓ hN t)) fun t => by rw [c3]
  exact ⟨a, ha, wind_node hB 𝒢.toSurfFrame hz hΓ (𝒩.hol z hz) (h.second_mid hN) ha⟩

/-- The winding number near a puncture of the second surface, in the coordinates there, with a rotation `ϑ`. -/
theorem wind_rotated (x : W.Γ) (x' : W'.Γ) (ϑ : ℝ)
    (h2 : Wind (fun t => cdet (cmp ((𝒢.e x : 𝓕.V x →L[ℝ] F₀) ∘L L₀ x t) (K₀ x t) (K₀' x' (t + ϑ)) (G₀' x' (t + ϑ) ∘L ((𝒢'.e x').symm : F₀ →L[ℝ] 𝓕'.V x')))) 0) :
    ∃ s₀ : ℝ, ∀ s, s₀ ≤ s → Wind (fun t => cdet (cmp (𝒢.L (X.polar (𝓕.Φ x).φ (s, t))) (B.K (X.polar (𝓕.Φ x).φ (s, t))) (B'.K (X'.polar (𝓕'.Φ x').φ (s, t + ϑ))) (𝒢'.G (X'.polar (𝓕'.Φ x').φ (s, t + ϑ)))))
      (maslov (spLoop (𝒢'.β x')) - maslov (spLoop (𝒢.β x))) := by
  have hl := h.lim x
  have hl' := h.lim' x'
  obtain ⟨s₂, h4⟩ := exists_end hl' (𝓕'.mem x') (x_mem_pts x')
  have e1 : ∀ s t : ℝ, X'.polar (𝓕'.Φ x').φ (s, t + 1 + ϑ) = X'.polar (𝓕'.Φ x').φ (s, t + ϑ) := fun s t => by rw [show t + 1 + ϑ = t + ϑ + 1 by ring, X'.polar_add_one]
  have cc : ∀ {G : Type} [TopologicalSpace G] (f : X'.S → G) (s : ℝ), s₂ ≤ s → (∀ y ∉ W'.pts, ContinuousAt f y) → Continuous fun t => f (X'.polar (𝓕'.Φ x').φ (s, t + ϑ)) := fun f s hs hf =>
    (continuous_circle (fun t => (h4 (s, t) hs).1) fun t => hf _ (h4 (s, t) hs).2.2).comp (continuous_add_const ϑ)
  have h₂ : Second (fun p => B'.K (X'.polar (𝓕'.Φ x').φ (p.1, p.2 + ϑ))) (fun p => 𝒢'.G (X'.polar (𝓕'.Φ x').φ (p.1, p.2 + ϑ))) (fun t => K₀' x' (t + ϑ))
      fun t => G₀' x' (t + ϑ) ∘L ((𝒢'.β x').U ((t + ϑ : ℝ) : S¹) ∘L ((𝒢'.e x').symm : F₀ →L[ℝ] 𝓕'.V x')) :=
    ⟨(hl'.lim_K (𝓕'.mem x') (x_mem_pts x')).shift ϑ, (lim_frame 𝒢' x' hl').shift ϑ,
      hl'.cont_K.comp (continuous_add_const ϑ), (hl'.cont_G.clm_comp ((cont_beta 𝒢' x').clm_comp continuous_const)).comp (continuous_add_const ϑ),
      fun t => by rw [show t + 1 + ϑ = t + ϑ + 1 by ring, hl'.per_K], fun t => by rw [show t + 1 + ϑ = t + ϑ + 1 by ring, hl'.per_G, per_beta 𝒢' x'], s₂, fun s hs =>
        ⟨cc B'.K s hs fun y hy => (B'.K_coeff.smooth y hy).continuousAt, cc 𝒢'.G s hs fun y hy => (𝒢'.G_coeff.smooth y hy).continuousAt,
          fun t => ⟨congrArg _ (e1 s t), congrArg _ (e1 s t), isRf_G 𝒢'.toSurfFrame (h4 (s, t + ϑ) hs).2.2⟩⟩⟩
  have w1 := wind_twist 𝒢' x' (fun t => hl.isLf (𝒢.e_cplx x) t) (fun t => hl'.isRf (𝒢'.e_cplx x') (t + ϑ)) h2 ϑ
  rw [zero_add] at w1
  exact wind_puncture 𝒢 x hl h₂ w1

/-- **The winding number at a puncture which is not glued.** -/
theorem wind_kept (x : W.Γ) (x' : W'.Γ) (hx : x.1 ∉ 𝒩.N) (hxx : 𝒩.pr x.1 = x'.1) :
    ∃ s₀ : ℝ, ∀ s, s₀ ≤ s → Wind (fun t => dt 𝒢 𝒢' 𝒩 (X.polar (𝒩.φ x.1) (s, t))) (maslov (spLoop (𝒢'.β x')) - maslov (spLoop (𝒢.β x))) := by
  obtain ⟨ϑ, s₀, hh, q1, q2, q3, q4, q5, h2⟩ := h.kept_Γ x x' hx hxx
  have hxW : x.1 ∈ W.pts := Or.inl x.2
  obtain ⟨s₁, h3⟩ := (𝒩.hol _ hxW).exists_polar_nhds (𝒩.prT_near hxW hx)
  obtain ⟨s₄, h6⟩ := (𝒩.hol _ hxW).exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x.1)
  obtain ⟨s₃, h5⟩ := h.wind_rotated x x' ϑ h2
  refine ⟨max (max s₀ s₁) (max s₃ s₄), fun s hs => ?_⟩
  have a0 := (le_max_left s₀ s₁).trans ((le_max_left _ _).trans hs)
  have a1 := (le_max_right s₀ s₁).trans ((le_max_left _ _).trans hs)
  have a3 := (le_max_left s₃ s₄).trans ((le_max_right _ _).trans hs)
  have a4 := (le_max_right s₃ s₄).trans ((le_max_right _ _).trans hs)
  have cH : ContinuousOn (fun q : ℝ × ℝ => hh (q.1, (s, q.2))) (Icc 0 1 ×ˢ univ) := q1.comp (by fun_prop) fun q hq => ⟨hq.1, a0⟩
  have c1 : Continuous fun t => 𝒢.L (X.polar (𝒩.φ x.1) (s, t)) := continuous_circle (fun t => (h6 (s, t) a4).1) fun t => (𝒢.L_coeff.smooth _ (h6 (s, t) a4).2).continuousAt
  have c2 : Continuous fun t => B.K (X.polar (𝒩.φ x.1) (s, t)) := continuous_circle (fun t => (h6 (s, t) a4).1) fun t => (B.K_coeff.smooth _ (h6 (s, t) a4).2).continuousAt
  have c3 : ContinuousOn (fun q : ℝ × ℝ => B'.K (hh (q.1, (s, q.2)))) (Icc 0 1 ×ˢ univ) := fun q hq =>
    ContinuousAt.comp_continuousWithinAt (g := B'.K) (B'.K_coeff.smooth _ (q5 q.1 hq.1 (s, q.2) a0).1).continuousAt (cH q hq)
  have c4 : ContinuousOn (fun q : ℝ × ℝ => 𝒢'.G (hh (q.1, (s, q.2)))) (Icc 0 1 ×ˢ univ) := fun q hq =>
    ContinuousAt.comp_continuousWithinAt (g := 𝒢'.G) (𝒢'.G_coeff.smooth _ (q5 q.1 hq.1 (s, q.2) a0).1).continuousAt (cH q hq)
  refine (wind_homotopy c1 c2 c3 c4 (fun t => ⟨congrArg 𝒢.L (X.polar_add_one _ s t), congrArg B.K (X.polar_add_one _ s t)⟩) (fun l hl t => ⟨congrArg B'.K (q2 l hl s t a0), congrArg 𝒢'.G (q2 l hl s t a0)⟩)
    (fun t => isLf_L 𝒢.toSurfFrame (h6 (s, t) a4).2) (fun l hl t => ⟨isRf_G 𝒢'.toSurfFrame (q5 l hl (s, t) a0).1, (q5 l hl (s, t) a0).2⟩) ((h5 s a3).congr fun t => ?_)).congr fun t => ?_
  · rw [q3 (s, t) a0, ← h.coord x]
  · have e3 : 𝒩.prT (X.polar (𝒩.φ x.1) (s, t)) = hh (1, (s, t)) := (h3 (s, t) a1).2.trans (q4 (s, t) a0).symm
    rw [dt, e3]

include hB hB' in
/-- The winding number at a point of a nodal pair which is not glued. -/
theorem wind_kept_node {z : X.S} (hz : z ∈ W.pts) (hΓ : z ∉ W.Γ) (hN : z ∉ 𝒩.N) : ∃ s₀ : ℝ, ∀ s, s₀ ≤ s → Wind (fun t => dt 𝒢 𝒢' 𝒩 (X.polar (𝒩.φ z) (s, t))) 0 := by
  obtain ⟨h1, h2, h3⟩ := h.kept_node z hz hΓ hN
  have hφ := 𝒩.hol z hz
  have hnear := 𝒩.prT_near hz hN
  have hT : Tendsto 𝒩.prT (𝓝[≠] z) (𝓝[≠] (𝒩.pr z)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(h3.tendsto.congr' hnear.symm).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [EndSystem.eventually_ne_notMem (W := W) z] with y hy h4
    exact (𝒩.smooth_prT hy).2 (by rw [show 𝒩.prT y = 𝒩.pr z from h4]; exact h1)
  obtain ⟨φ₁, hφ₁, h5⟩ := 𝒢'.lim_G _ h1 h2
  have tK := (hB'.tendsto h2).comp hT
  have tG := (tendsto_of_class hφ₁ h5).comp hT
  obtain ⟨s, hs⟩ := hφ.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) z)
  have c0 : ∀ r t : ℝ, s ≤ r → ContinuousAt 𝒩.prT (X.polar (𝒩.φ z) (r, t)) := fun r t hr => (𝒩.smooth_prT (hs (r, t) hr).2).1.continuousAt
  have h₂ : Second (fun p => B'.K (𝒩.prT (X.polar (𝒩.φ z) p))) (fun p => 𝒢'.G (𝒩.prT (X.polar (𝒩.φ z) p))) (fun _ => B'.K (𝒩.pr z)) fun _ => 𝒢'.G (𝒩.pr z) :=
    ⟨ul_of_tendsto hφ tK, ul_of_tendsto hφ tG, continuous_const, continuous_const, fun _ => rfl, fun _ => rfl, s, fun r hr =>
      ⟨continuous_circle (f := fun y => B'.K (𝒩.prT y)) (fun t => (hs (r, t) hr).1) fun t => ContinuousAt.comp (g := B'.K) (B'.K_coeff.smooth _ (𝒩.smooth_prT (hs (r, t) hr).2).2).continuousAt (c0 r t hr),
        continuous_circle (f := fun y => 𝒢'.G (𝒩.prT y)) (fun t => (hs (r, t) hr).1) fun t => ContinuousAt.comp (g := 𝒢'.G) (𝒢'.G_coeff.smooth _ (𝒩.smooth_prT (hs (r, t) hr).2).2).continuousAt (c0 r t hr),
        fun t => ⟨by rw [X.polar_add_one], by rw [X.polar_add_one], isRf_G 𝒢'.toSurfFrame (𝒩.smooth_prT (hs (r, t) hr).2).2⟩⟩⟩
  exact wind_node hB 𝒢.toSurfFrame hz hΓ hφ h₂ (Wind.const (cdet_cmp_ne_zero (isLf_node hB 𝒢.toSurfFrame hz hΓ) (isRf_node hB' 𝒢'.toSurfFrame h1 h2) (h.near_kept z hz hΓ hN)))

include hB hB' in
/-- **The first Chern number does not change under gluing.** -/
theorem chern_glue [Nonempty X.S] [Fintype W.Γ] [Fintype W'.Γ] : 𝒢.chern = 𝒢'.chern := by
  classical
  let M : X.S → ℤ := fun z => if hz : z ∈ W.Γ then maslov (spLoop (𝒢.β ⟨z, hz⟩)) else 0
  let M' : X'.S → ℤ := fun z => if hz : z ∈ W'.Γ then maslov (spLoop (𝒢'.β ⟨z, hz⟩)) else 0
  -- the winding numbers
  have key : ∀ z ∈ W.pts, ∃ a : ℤ, (∃ s₀ : ℝ, ∀ s, s₀ ≤ s → Wind (fun t => dt 𝒢 𝒢' 𝒩 (X.polar (𝒩.φ z) (s, t))) (a - M z)) ∧ (z ∉ 𝒩.N → z ∉ W.Γ → a = 0) ∧ (z ∉ 𝒩.N → z ∈ W.Γ → a = M' (𝒩.pr z)) ∧
      (∀ hz : z ∈ W.Γ, z ∈ 𝒩.N → Wind (fun t => cdet (cmp ((𝒢.e ⟨z, hz⟩ : 𝓕.V ⟨z, hz⟩ →L[ℝ] F₀) ∘L L₀ ⟨z, hz⟩ t) (K₀ ⟨z, hz⟩ t) (B'.K (𝒩.mid z t)) (𝒢'.G (𝒩.mid z t)))) a) ∧
      (z ∉ W.Γ → z ∈ 𝒩.N → Wind (fun t => cdet (cmp (𝒢.L z) (B.K z) (B'.K (𝒩.mid z t)) (𝒢'.G (𝒩.mid z t)))) a) := fun z hz => by
    by_cases hΓ : z ∈ W.Γ
    · have hM : M z = maslov (spLoop (𝒢.β ⟨z, hΓ⟩)) := dif_pos hΓ
      by_cases hN : z ∈ 𝒩.N
      · obtain ⟨a, h1, h2⟩ := h.wind_glued ⟨z, hΓ⟩ hN
        exact ⟨a, by rw [hM]; exact h2, fun h3 => absurd hN h3, fun h3 => absurd hN h3, fun _ _ => h1, fun h3 => absurd hΓ h3⟩
      · have h1 : 𝒩.pr z ∈ W'.Γ := h.bij.mapsTo ⟨hΓ, hN⟩
        have hM' : M' (𝒩.pr z) = maslov (spLoop (𝒢'.β ⟨_, h1⟩)) := dif_pos h1
        exact ⟨M' (𝒩.pr z), by rw [hM, hM']; exact h.wind_kept ⟨z, hΓ⟩ ⟨_, h1⟩ hN rfl, fun _ h3 => absurd hΓ h3, fun _ _ => rfl, fun _ h3 => absurd h3 hN, fun h3 => absurd hΓ h3⟩
    · have hM : M z = 0 := dif_neg hΓ
      by_cases hN : z ∈ 𝒩.N
      · obtain ⟨a, h1, h2⟩ := h.wind_glued_node hB hz hΓ hN
        exact ⟨a, by rw [hM, sub_zero]; exact h2, fun h3 => absurd hN h3, fun h3 => absurd hN h3, fun h3 => absurd h3 hΓ, fun _ _ => h1⟩
      · exact ⟨0, by rw [hM, sub_zero]; exact h.wind_kept_node hB hB' hz hΓ hN, fun _ _ => rfl, fun _ h3 => absurd h3 hΓ, fun h3 => absurd h3 hΓ, fun _ h3 => absurd h3 hN⟩
  let a : X.S → ℤ := fun z => if hz : z ∈ W.pts then (key z hz).choose else 0
  have ha : ∀ z (hz : z ∈ W.pts), a z = (key z hz).choose := fun z hz => dif_pos hz
  have hP := W.finite_pts
  let _ : Fintype W.pts := hP.fintype
  let P : Finset X.S := hP.toFinset
  have hPm : ∀ {z}, z ∈ P ↔ z ∈ W.pts := hP.mem_toFinset
  have h1 := wind_sum hP (φ := fun z => 𝒩.φ z.1) (fun z => 𝒩.hol z.1 z.2) (d := dt 𝒢 𝒢' 𝒩) (fun y hy => h.smooth_dt hy) (k := fun z => a z.1 - M z.1) fun z => by
    rw [ha z.1 z.2]; exact (key z.1 z.2).choose_spec.1
  have h2 : ∑ z ∈ P, a z = ∑ z ∈ P, M z := by
    have h3 : ∑ z : W.pts, (a z.1 - M z.1) = ∑ z ∈ P, (a z - M z) := (Finset.sum_subtype P (fun _ => hPm) fun z => a z - M z).symm
    rw [h3, Finset.sum_sub_distrib] at h1
    exact sub_eq_zero.1 h1
  -- the glued pairs
  have hNP : ∀ {z}, z ∈ 𝒩.N → z ∈ W.pts := fun hz => 𝒩.sub hz
  have h4 : ∑ z ∈ 𝒩.N, a z = 0 := by
    refine Finset.sum_involution (fun z _ => 𝒩.τ z) (fun z hz => ?_) (fun z hz _ => 𝒩.τ_ne z hz) (fun z hz => 𝒩.τ_mem z hz) fun z hz => 𝒩.τ_τ z hz
    have hz' := 𝒩.τ_mem z hz
    have hmid : ∀ t, 𝒩.mid (𝒩.τ z) (𝒩.θ z - t) = 𝒩.mid z t := fun t => by
      rw [GlueGeom.mid, GlueGeom.mid, 𝒩.neck z hz, 𝒩.m_τ z hz]
    obtain ⟨-, -, -, b1, b2⟩ := (key z (hNP hz)).choose_spec
    obtain ⟨-, -, -, c1, c2⟩ := (key _ (hNP hz')).choose_spec
    rw [← ha z (hNP hz)] at b1 b2
    rw [← ha _ (hNP hz')] at c1 c2
    by_cases hΓ : z ∈ W.Γ
    · have hΓ' := h.pair_Γ z hz hΓ
      have w1 := (c1 hΓ' hz').neg (𝒩.θ z)
      have w2 := h.matched ⟨z, hΓ⟩ ⟨_, hΓ'⟩ hz rfl _ (b1 hΓ hz)
      have := w2.unique (w1.congr fun t => by rw [hmid])
      omega
    · have hD := h.pair_D z hz hΓ
      have hΓ' : 𝒩.τ z ∉ W.Γ := W.disj _ hD _ (Sym2.mem_mk_right _ _)
      have w1 := (c2 hΓ' hz').neg (𝒩.θ z)
      have w2 := b2 hΓ hz
      have := w2.unique (w1.congr fun t => by rw [hmid, 𝒢.pair_L _ _ hD, hB.pair _ _ hD])
      omega
  -- the other punctures
  have h5 : ∑ z ∈ P, a z = ∑ x : W'.Γ, maslov (spLoop (𝒢'.β x)) := by
    rw [← Finset.sum_sdiff (s₁ := 𝒩.N) (s₂ := P) (fun z hz => hPm.2 (hNP hz)), h4, add_zero]
    have h6 : ∑ z ∈ P \ 𝒩.N, a z = ∑ z ∈ W.finite.toFinset \ 𝒩.N, a z := by
      refine (Finset.sum_subset (Finset.sdiff_subset_sdiff (fun z hz => hPm.2 (Or.inl (W.finite.mem_toFinset.1 hz))) le_rfl) fun z hz hz' => ?_).symm
      rw [Finset.mem_sdiff] at hz hz'
      have hzP := hPm.1 hz.1
      rw [ha z hzP]
      exact (key z hzP).choose_spec.2.1 hz.2 fun h7 => hz' ⟨W.finite.mem_toFinset.2 h7, hz.2⟩
    rw [h6]
    have h7 : ∑ x : W'.Γ, maslov (spLoop (𝒢'.β x)) = ∑ z ∈ W'.finite.toFinset, M' z := by
      rw [← Finset.sum_subtype (p := (· ∈ W'.Γ)) W'.finite.toFinset (fun _ => W'.finite.mem_toFinset) M' |>.symm]
      exact Finset.sum_congr rfl fun x _ => (show M' x.1 = _ from dif_pos x.2).symm
    rw [h7]
    refine Finset.sum_bij (fun z _ => 𝒩.pr z) (fun z hz => ?_) (fun z hz w hw e => ?_) (fun x hx => ?_) fun z hz => ?_
    · rw [Finset.mem_sdiff, W.finite.mem_toFinset] at hz
      exact W'.finite.mem_toFinset.2 (h.bij.mapsTo hz)
    · rw [Finset.mem_sdiff, W.finite.mem_toFinset] at hz hw
      exact h.bij.injOn hz hw e
    · obtain ⟨z, hz, e⟩ := h.bij.surjOn (W'.finite.mem_toFinset.1 hx)
      exact ⟨z, by rw [Finset.mem_sdiff, W.finite.mem_toFinset]; exact hz, e⟩
    · rw [Finset.mem_sdiff, W.finite.mem_toFinset] at hz
      rw [ha z (Or.inl hz.1)]
      exact (key z (Or.inl hz.1)).choose_spec.2.2.1 hz.2 hz.1
  have h8 : ∑ z ∈ P, M z = ∑ x : W.Γ, maslov (spLoop (𝒢.β x)) := by
    have h7 : ∑ x : W.Γ, maslov (spLoop (𝒢.β x)) = ∑ z ∈ W.finite.toFinset, M z := by
      rw [← Finset.sum_subtype (p := (· ∈ W.Γ)) W.finite.toFinset (fun _ => W.finite.mem_toFinset) M |>.symm]
      exact Finset.sum_congr rfl fun x _ => (show M x.1 = _ from dif_pos x.2).symm
    rw [h7]
    exact (Finset.sum_subset (fun z hz => hPm.2 (Or.inl (W.finite.mem_toFinset.1 hz))) fun z _ hz => dif_neg fun h9 => hz (W.finite.mem_toFinset.2 h9)).symm
  rw [GlobalFrame.chern, GlobalFrame.chern, ← h8, ← h2, h5]

end GlueBundle

end SFT.Glue
