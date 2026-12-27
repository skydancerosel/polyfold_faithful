import SFT.Building.IndexGlueEnds

/-!
# The winding numbers of the comparison of two frames at the ends

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3 and Lecture 8; preparation for the first Chern number of a glued building.

* `LimAt Φ K₀ G₀ L₀`: the frame `Φ` at a puncture converges to the loops `G₀`, `L₀`, and `K` to the loop `K₀`.
* **`wind_puncture`**: let `𝒢` be a frame of a bundle over a punctured surface with the unitary loop `β_x` at the puncture `x`, and `g₂` a frame of a second bundle near `x`. The winding number of the
  determinant of the comparison `𝒢⁻¹ T g₂` near `x` is the one at the end, for the limit of the frame at `x`, minus `μ_M(β_x)`.
* **`wind_node`**: the same at a point of a nodal pair.
* `lim_frame`, `wind_twist`: the limit of a global frame at a puncture, and its contribution `μ_M(β_x)`.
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

/-- A shift of the parameter. -/
theorem Wind.shift {f : ℝ → ℂ} {k : ℤ} (h : Wind f k) (θ : ℝ) : Wind (fun t => f (t + θ)) k := by
  have h1 := (h.neg θ).neg 0
  rw [neg_neg] at h1
  exact h1.congr fun t => congrArg f (by ring)

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}

/-! ## 1. The algebra at a point -/

section Point

variable (𝒢 : SurfFrame F₀ B) {y : X.S} (hy : y ∉ W.pts)
include hy

lemma cube_K (v : F) : B.K y (B.K y (B.K y v)) = -B.K y v := by rw [B.K_K y hy, B.P_K y hy]

lemma isRf_G : IsRf (B.K y) (𝒢.G y) where
  cube := cube_K hy
  cplx := 𝒢.cplx y hy
  inj v w h := by rw [← 𝒢.inv y hy v, ← 𝒢.inv y hy w, h]

lemma isLf_L : IsLf (𝒢.L y) (B.K y) where
  cube := cube_K hy
  cplx v := (isRf_G 𝒢 hy).inj (by rw [𝒢.proj y hy, B.P_K y hy, ← 𝒢.cplx y hy, 𝒢.proj y hy, B.K_P y hy])
  inj v h1 h2 := by
    have h3 := 𝒢.proj y hy v
    rw [h2, map_zero] at h3
    rw [B.K_K y hy, ← h3, neg_zero, eq_comm, neg_eq_zero] at h1
    exact h1

/-- `𝒢 𝒢⁻¹ T = T`. -/
lemma G_L_tK (K₂ : F →L[ℝ] F) (v : F) : 𝒢.G y (𝒢.L y (tK (B.K y) K₂ v)) = tK (B.K y) K₂ v := by
  rw [𝒢.proj y hy]
  have h := tK_proj (K₂ := K₂) (cube_K (B := B) hy) v
  rwa [B.K_K y hy, neg_neg] at h

end Point

/-! ## 2. Limits at the ends -/

/-- **The limits of a frame at a puncture.** -/
structure LimAt {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A) (K₀ : ℝ → F →L[ℝ] F) (G₀ : ℝ → V →L[ℝ] F) (L₀ : ℝ → F →L[ℝ] V) : Prop where
  cont_G : Continuous G₀
  cont_L : Continuous L₀
  per_G : ∀ t, G₀ (t + 1) = G₀ t
  per_L : ∀ t, L₀ (t + 1) = L₀ t
  inv : ∀ t v, L₀ t (G₀ t v) = v
  eq_K : ∀ t, K₀ t = G₀ t ∘L (Φ.J₀.J ∘L L₀ t)
  lim_G : UL (fun p => Φ.Λ (X.polar Φ.φ p)) G₀
  lim_L : UL (fun p => Φ.Λ' (X.polar Φ.φ p)) L₀

section LimAt

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Φ : B.Frame V A} {K₀ : ℝ → F →L[ℝ] F} {G₀ : ℝ → V →L[ℝ] F} {L₀ : ℝ → F →L[ℝ] V}
  (h : LimAt Φ K₀ G₀ L₀)
include h

lemma LimAt.cont_K : Continuous K₀ := (funext h.eq_K : K₀ = _) ▸ h.cont_G.clm_comp (continuous_const.clm_comp h.cont_L)

lemma LimAt.per_K (t : ℝ) : K₀ (t + 1) = K₀ t := by rw [h.eq_K, h.eq_K, h.per_G, h.per_L]

lemma LimAt.K_G (t : ℝ) (v : V) : K₀ t (G₀ t v) = G₀ t (Φ.J₀.J v) := by rw [h.eq_K]; exact congrArg (fun w => G₀ t (Φ.J₀.J w)) (h.inv t v)

lemma LimAt.L_K (t : ℝ) (v : F) : L₀ t (K₀ t v) = Φ.J₀.J (L₀ t v) := by rw [h.eq_K]; exact h.inv t _

lemma LimAt.cube (t : ℝ) (v : F) : K₀ t (K₀ t (K₀ t v)) = -K₀ t v := by
  have h1 : K₀ t v = G₀ t (Φ.J₀.J (L₀ t v)) := by rw [h.eq_K]; rfl
  rw [h1, h.K_G, h.K_G, Φ.J₀.sq, map_neg]

lemma LimAt.isLf {e : V ≃L[ℝ] F₀} (he : ∀ v, e (Φ.J₀.J v) = Complex.I • e v) (t : ℝ) : IsLf ((e : V →L[ℝ] F₀) ∘L L₀ t) (K₀ t) where
  cube := h.cube t
  cplx v := by
    change e (L₀ t (K₀ t v)) = Complex.I • e (L₀ t v)
    rw [h.L_K, he]
  inj v h1 h2 := by
    have h3 : L₀ t v = 0 := e.injective (h2.trans (map_zero e).symm)
    have h4 : K₀ t v = 0 := by rw [h.eq_K]; change G₀ t (Φ.J₀.J (L₀ t v)) = 0; rw [h3, map_zero, map_zero]
    rw [h4, map_zero, eq_comm, neg_eq_zero] at h1
    exact h1

lemma LimAt.isRf {e : V ≃L[ℝ] F₀} (he : ∀ v, e (Φ.J₀.J v) = Complex.I • e v) (t : ℝ) : IsRf (K₀ t) (G₀ t ∘L (e.symm : F₀ →L[ℝ] V)) where
  cube := h.cube t
  cplx v := by
    change K₀ t (G₀ t (e.symm v)) = G₀ t (e.symm (Complex.I • v))
    rw [h.K_G]
    exact congrArg _ (e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply]))
  inj v w hvw := e.symm.injective (by rw [← h.inv t (e.symm v), ← h.inv t (e.symm w)]; exact congrArg _ hvw)

/-- The points near the end. -/
lemma exists_end (hx : Φ.x ∈ Φ.U) (_ : Φ.x ∈ W.pts) : ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → expPolar p ∈ Φ.φ.target ∧ X.polar Φ.φ p ∈ Φ.U ∧ X.polar Φ.φ p ∉ W.pts := by
  obtain ⟨s, hs⟩ := Φ.hφ.exists_polar_mem (inter_mem (nhdsWithin_le_nhds (Φ.isOpen.mem_nhds hx)) (EndSystem.eventually_ne_notMem (W := W) Φ.x))
  exact ⟨s, fun p hp => ⟨(hs p hp).1, (hs p hp).2.1, (hs p hp).2.2⟩⟩

lemma LimAt.lim_K (hx : Φ.x ∈ Φ.U) (hp : Φ.x ∈ W.pts) : UL (fun p => B.K (X.polar Φ.φ p)) K₀ := by
  obtain ⟨s, hs⟩ := exists_end h hx hp
  have h1 := (h.lim_G.prod h.lim_L).comp (h.cont_G.prodMk h.cont_L) (fun t => by rw [h.per_G, h.per_L]) (q := fun q : (V →L[ℝ] F) × (F →L[ℝ] V) => q.1 ∘L (Φ.J₀.J ∘L q.2))
    (continuous_fst.clm_comp (continuous_const.clm_comp continuous_snd))
  rw [show K₀ = _ from funext h.eq_K]
  refine h1.congr (s₀ := s) fun p hp => ContinuousLinearMap.ext fun v => ?_
  obtain ⟨-, a, b⟩ := hs p hp
  change Φ.Λ _ (Φ.J₀.J (Φ.Λ' _ v)) = _
  rw [← Φ.cplx _ a b, Φ.proj _ a b, B.K_P _ b]

end LimAt

/-- The coordinates of a circle are continuous on the surface. -/
lemma continuous_circle {G : Type*} [TopologicalSpace G] {φ : OpenPartialHomeomorph X.S ℂ} {f : X.S → G} {s : ℝ} (ht : ∀ t, expPolar (s, t) ∈ φ.target) (hf : ∀ t, ContinuousAt f (X.polar φ (s, t))) :
    Continuous fun t => f (X.polar φ (s, t)) := continuous_iff_continuousAt.2 fun t =>
  ContinuousAt.comp (g := f) (hf t) (ContinuousAt.comp (g := X.polar φ) (continuousAt_polar (ht t)) (by fun_prop))

/-- **A second frame near an end**, given on the half cylinder, with its limits. -/
structure Second (K₂ : ℝ × ℝ → F →L[ℝ] F) (g₂ : ℝ × ℝ → F₀ →L[ℝ] F) (k₂ : ℝ → F →L[ℝ] F) (γ₂ : ℝ → F₀ →L[ℝ] F) : Prop where
  lim_K : UL K₂ k₂
  lim_g : UL g₂ γ₂
  cont_k : Continuous k₂
  cont_γ : Continuous γ₂
  per_k : ∀ t, k₂ (t + 1) = k₂ t
  per_γ : ∀ t, γ₂ (t + 1) = γ₂ t
  ev : ∃ s₀ : ℝ, ∀ s, s₀ ≤ s → (Continuous fun t => K₂ (s, t)) ∧ (Continuous fun t => g₂ (s, t)) ∧ ∀ t, K₂ (s, t + 1) = K₂ (s, t) ∧ g₂ (s, t + 1) = g₂ (s, t) ∧ IsRf (K₂ (s, t)) (g₂ (s, t))

section Punct

variable {𝓕 : B.PunctureFrames A} (𝒢 : GlobalFrame F₀ 𝓕) (x : W.Γ) {K₀ : ℝ → F →L[ℝ] F} {G₀ : ℝ → 𝓕.V x →L[ℝ] F} {L₀ : ℝ → F →L[ℝ] 𝓕.V x} (h : LimAt (𝓕.Φ x) K₀ G₀ L₀)

lemma x_mem_pts : (𝓕.Φ x).x ∈ W.pts := by rw [𝓕.at_x x]; exact Or.inl x.2

/-- `Λ' 𝒢 e → β`. -/
lemma lim_beta : UL (fun p => (𝓕.Φ x).Λ' (X.polar (𝓕.Φ x).φ p) ∘L (𝒢.G (X.polar (𝓕.Φ x).φ p) ∘L (𝒢.e x : 𝓕.V x →L[ℝ] F₀))) fun t => (𝒢.β x).U (t : S¹) := fun ε hε => by
  obtain ⟨I, hI, hIU⟩ := mem_comap.1 (tendsto_of_end le_rfl (W.w_pos 0 x.1) (𝒢.lim x 2 0) (ball_mem_nhds _ hε))
  obtain ⟨s, hs⟩ := mem_atTop_sets.1 hI
  exact ⟨s, fun p hp => mem_ball_zero_iff.1 (hIU (hs p.1 hp))⟩

lemma cont_beta : Continuous fun t : ℝ => (𝒢.β x).U (t : S¹) := (𝒢.β x).U.continuous.comp continuous_coeCircle

lemma per_beta (t : ℝ) : (𝒢.β x).U ((t + 1 : ℝ) : S¹) = (𝒢.β x).U (t : S¹) := by rw [AddCircle.coe_add_period]

include h in
/-- **The limit of a global frame at a puncture.** -/
theorem lim_frame : UL (fun p => 𝒢.G (X.polar (𝓕.Φ x).φ p)) fun t => G₀ t ∘L ((𝒢.β x).U (t : S¹) ∘L ((𝒢.e x).symm : F₀ →L[ℝ] 𝓕.V x)) := by
  obtain ⟨s, hs⟩ := exists_end h (𝓕.mem x) (x_mem_pts x)
  refine ((h.lim_G.prod (lim_beta 𝒢 x)).comp (h.cont_G.prodMk (cont_beta 𝒢 x)) (fun t => by rw [h.per_G, per_beta 𝒢 x])
    (q := fun q : (𝓕.V x →L[ℝ] F) × (𝓕.V x →L[ℝ] 𝓕.V x) => q.1 ∘L (q.2 ∘L ((𝒢.e x).symm : F₀ →L[ℝ] 𝓕.V x))) (continuous_fst.clm_comp (continuous_snd.clm_comp continuous_const))).congr (s₀ := s) fun p hp => ?_
  obtain ⟨-, a, b⟩ := hs p hp
  ext1 v
  change (𝓕.Φ x).Λ _ ((𝓕.Φ x).Λ' _ (𝒢.G _ (𝒢.e x ((𝒢.e x).symm v)))) = _
  rw [(𝒢.e x).apply_symm_apply, (𝓕.Φ x).proj _ a b]
  have h1 := (isRf_G 𝒢.toSurfFrame b).sq v
  rw [B.K_K _ b] at h1
  exact neg_injective h1

/-- The contribution of the unitary loop. -/
theorem wind_twist {ℓ : ℝ → F →L[ℝ] F₀} {k₁ k₂ : ℝ → F →L[ℝ] F} {g : ℝ → 𝓕.V x →L[ℝ] F} (hℓ : ∀ t, IsLf (ℓ t) (k₁ t)) (hg : ∀ t, IsRf (k₂ t) (g t ∘L ((𝒢.e x).symm : F₀ →L[ℝ] 𝓕.V x))) {c : ℤ}
    (hc : Wind (fun t => cdet (cmp (ℓ t) (k₁ t) (k₂ t) (g t ∘L ((𝒢.e x).symm : F₀ →L[ℝ] 𝓕.V x)))) c) (θ : ℝ) :
    Wind (fun t => cdet (cmp (ℓ t) (k₁ t) (k₂ t) (g t ∘L ((𝒢.β x).U ((t + θ : ℝ) : S¹) ∘L ((𝒢.e x).symm : F₀ →L[ℝ] 𝓕.V x))))) (c + maslov (spLoop (𝒢.β x))) := by
  refine (hc.mul ((wind_unitary (𝒢.e_cplx x) (𝒢.β x)).shift θ)).congr fun t => ?_
  rw [← cdet_comp (cmp_isCL (hℓ t) (hg t)) (cj_cplx (𝒢.e_cplx x) ((𝒢.β x).complex _))]
  congr 1
  ext1 v
  change ℓ t (tK _ _ (g t ((𝒢.e x).symm (𝒢.e x _)))) = ℓ t (tK _ _ (g t _))
  rw [(𝒢.e x).symm_apply_apply]

include h in
/-- **The comparison near a puncture.** -/
theorem wind_puncture {K₂ : ℝ × ℝ → F →L[ℝ] F} {g₂ : ℝ × ℝ → F₀ →L[ℝ] F} {k₂ : ℝ → F →L[ℝ] F} {γ₂ : ℝ → F₀ →L[ℝ] F} (h₂ : Second K₂ g₂ k₂ γ₂) {a : ℤ}
    (ha : Wind (fun t => cdet (cmp ((𝒢.e x : 𝓕.V x →L[ℝ] F₀) ∘L L₀ t) (K₀ t) (k₂ t) (γ₂ t))) a) :
    ∃ s₁ : ℝ, ∀ s, s₁ ≤ s → Wind (fun t => cdet (cmp (𝒢.L (X.polar (𝓕.Φ x).φ (s, t))) (B.K (X.polar (𝓕.Φ x).φ (s, t))) (K₂ (s, t)) (g₂ (s, t)))) (a - maslov (spLoop (𝒢.β x))) := by
  set Φ := 𝓕.Φ x
  obtain ⟨s, hs⟩ := exists_end h (𝓕.mem x) (x_mem_pts x)
  obtain ⟨s', hs'⟩ := h₂.ev
  have cL : ∀ r, s ≤ r → Continuous fun t => Φ.Λ' (X.polar Φ.φ (r, t)) := fun r hr => continuous_circle (fun t => (hs (r, t) hr).1) fun t => (Φ.smooth' _ (hs (r, t) hr).2.1 (hs (r, t) hr).2.2).continuousAt
  have cK : ∀ r, s ≤ r → Continuous fun t => B.K (X.polar Φ.φ (r, t)) := fun r hr => continuous_circle (fun t => (hs (r, t) hr).1) fun t => (B.K_coeff.smooth _ (hs (r, t) hr).2.2).continuousAt
  have cG : ∀ r, s ≤ r → Continuous fun t => 𝒢.G (X.polar Φ.φ (r, t)) := fun r hr => continuous_circle (fun t => (hs (r, t) hr).1) fun t => (𝒢.G_coeff.smooth _ (hs (r, t) hr).2.2).continuousAt
  have per : ∀ {G : Type} (f : X.S → G) (r t : ℝ), f (X.polar Φ.φ (r, t + 1)) = f (X.polar Φ.φ (r, t)) := fun f r t => congrArg f (X.polar_add_one _ r t)
  -- the comparison with the frame at the puncture
  obtain ⟨s₁, h1⟩ := UL.wind (h.lim_L.prod ((h.lim_K (𝓕.mem x) (x_mem_pts x)).prod (h₂.lim_K.prod h₂.lim_g))) (h.cont_L.prodMk (h.cont_K.prodMk (h₂.cont_k.prodMk h₂.cont_γ)))
    (fun t => by rw [h.per_L, h.per_K, h₂.per_k, h₂.per_γ])
    (q := fun q : (F →L[ℝ] 𝓕.V x) × (F →L[ℝ] F) × (F →L[ℝ] F) × (F₀ →L[ℝ] F) => cdet (cmp ((𝒢.e x : 𝓕.V x →L[ℝ] F₀) ∘L q.1) q.2.1 q.2.2.1 q.2.2.2))
    ((contDiff_cmp.continuous).comp ((continuous_const.clm_comp continuous_fst).prodMk continuous_snd)) (s₀ := max s s')
    (fun r hr => (cL r ((le_max_left _ _).trans hr)).prodMk ((cK r ((le_max_left _ _).trans hr)).prodMk ((hs' r ((le_max_right _ _).trans hr)).1.prodMk (hs' r ((le_max_right _ _).trans hr)).2.1)))
    (fun r hr t => by
      obtain ⟨a1, a2, -⟩ := (hs' r ((le_max_right _ _).trans hr)).2.2 t
      exact Prod.ext (per Φ.Λ' r t) (Prod.ext (per B.K r t) (Prod.ext a1 a2))) ha
  -- the unitary loop
  obtain ⟨s₂, h2⟩ := UL.wind (lim_beta 𝒢 x) (cont_beta 𝒢 x) (per_beta 𝒢 x) (q := fun M => cdet (cj (𝒢.e x) M)) (contDiff_cdet.continuous.comp (contDiff_cj _).continuous) (s₀ := s)
    (fun r hr => (cL r hr).clm_comp ((cG r hr).clm_comp continuous_const)) (fun r _ t => by
      change Φ.Λ' (X.polar Φ.φ (r, t + 1)) ∘L (𝒢.G (X.polar Φ.φ (r, t + 1)) ∘L _) = Φ.Λ' (X.polar Φ.φ (r, t)) ∘L (𝒢.G (X.polar Φ.φ (r, t)) ∘L _)
      rw [X.polar_add_one]) (wind_unitary (𝒢.e_cplx x) (𝒢.β x))
  refine ⟨max (max s s') (max s₁ s₂), fun r hr => ?_⟩
  obtain ⟨hr1, hr2⟩ := max_le_iff.1 hr
  have w1 := h1 r ((le_max_left _ _).trans hr2)
  have w2 := h2 r ((le_max_right _ _).trans hr2)
  rw [sub_eq_add_neg]
  refine (w1.mul w2.inv).congr fun t => ?_
  obtain ⟨-, hU, hy⟩ := hs (r, t) ((le_max_left _ _).trans hr1)
  have hR := ((hs' r ((le_max_right _ _).trans hr1)).2.2 t).2.2
  have hcj : ∀ v, Φ.Λ' (X.polar Φ.φ (r, t)) (𝒢.G (X.polar Φ.φ (r, t)) (Complex.I • v)) = Φ.J₀.J (Φ.Λ' (X.polar Φ.φ (r, t)) (𝒢.G (X.polar Φ.φ (r, t)) v)) := fun v => by
    rw [← 𝒢.cplx _ hy, ← Φ.inv _ hU hy (Φ.J₀.J _), ← Φ.cplx _ hU hy, Φ.proj _ hU hy, B.K_P _ hy]
  have hM : ∀ v, (Φ.Λ' (X.polar Φ.φ (r, t)) ∘L (𝒢.G (X.polar Φ.φ (r, t)) ∘L (𝒢.e x : 𝓕.V x →L[ℝ] F₀))) (Φ.J₀.J v) =
      Φ.J₀.J ((Φ.Λ' (X.polar Φ.φ (r, t)) ∘L (𝒢.G (X.polar Φ.φ (r, t)) ∘L (𝒢.e x : 𝓕.V x →L[ℝ] F₀))) v) := fun v => by
    change Φ.Λ' _ (𝒢.G _ (𝒢.e x (Φ.J₀.J v))) = Φ.J₀.J (Φ.Λ' _ (𝒢.G _ (𝒢.e x v)))
    rw [𝒢.e_cplx x, hcj]
  have h5 := w2.2.1 t
  rw [mul_inv_eq_iff_eq_mul₀ h5, mul_comm, ← cdet_comp (cj_cplx (𝒢.e_cplx x) hM) (cmp_isCL (isLf_L 𝒢.toSurfFrame hy) hR)]
  congr 1
  ext1 v
  change 𝒢.e x (Φ.Λ' _ (tK _ _ _)) = 𝒢.e x (Φ.Λ' _ (𝒢.G _ (𝒢.e x ((𝒢.e x).symm (𝒢.L _ (tK _ _ _))))))
  rw [(𝒢.e x).apply_symm_apply, G_L_tK 𝒢.toSurfFrame hy]

end Punct

/-! ## 3. Nodal points -/

/-- A limit on the surface gives a uniform limit on the half cylinder. -/
theorem ul_of_tendsto {G : Type*} [NormedAddCommGroup G] {f : X.S → G} {z : X.S} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ z) {a : G} (h : Tendsto f (𝓝[≠] z) (𝓝 a)) :
    UL (fun p => f (X.polar φ p)) fun _ => a := fun ε hε => by
  obtain ⟨s, hs⟩ := hφ.exists_polar_mem (h (ball_mem_nhds a hε))
  exact ⟨s, fun p hp => mem_ball_iff_norm.1 (hs p hp).2⟩

lemma tendsto_of_class {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {f : X.S → G} {z : X.S} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ z)
    (h : ∀ k m, 2 ≤ k → EndClass k (W.w m z) (fun p => f (X.polar φ p)) (f z)) : Tendsto f (𝓝[≠] z) (𝓝 (f z)) := fun U hU => by
  obtain ⟨s, hs⟩ := (h 3 0 (by norm_num)).eventually le_rfl hU
  exact hφ.eventually_of_polar_ge hs

lemma tcl {α G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] {l : Filter α} {f : α → G →L[ℝ] G'} {g : α → G} {a : G →L[ℝ] G'} {b : G}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) : Tendsto (fun y => f y (g y)) l (𝓝 (a b)) :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := G) (F := G')).continuous.continuousAt.tendsto.comp (hf.prodMk_nhds hg)

/-- The frame at a point of a nodal pair. -/
lemma node_spec (hB : Values F₀ B) (𝒢 : SurfFrame F₀ B) {z : X.S} (hz : z ∈ W.pts) (hΓ : z ∉ W.Γ) :
    (∀ v, 𝒢.L z (𝒢.G z v) = v) ∧ (∀ v, 𝒢.G z (𝒢.L z v) = -B.K z (B.K z v)) ∧ ∀ v, B.K z (𝒢.G z v) = 𝒢.G z (Complex.I • v) := by
  obtain ⟨φ, hφ, h1⟩ := 𝒢.lim_L z hz hΓ
  obtain ⟨φ', hφ', h2⟩ := 𝒢.lim_G z hz hΓ
  have tL := tendsto_of_class hφ h1
  have tG := tendsto_of_class hφ' h2
  have tK := hB.tendsto hΓ
  have hne : (𝓝[≠] z).NeBot := by
    refine ⟨fun h => ?_⟩
    have h3 : ∀ᶠ y in 𝓝[≠] z, False := by rw [h]; trivial
    obtain ⟨s, hs⟩ := hφ.exists_polar_mem h3
    exact (hs (s, 0) le_rfl).2
  have ev := EndSystem.eventually_ne_notMem (W := W) z
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
  · refine tendsto_nhds_unique (tcl tL (tcl tG tendsto_const_nhds)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [ev] with y hy using (𝒢.inv y hy v).symm
  · refine tendsto_nhds_unique (tcl tG (tcl tL tendsto_const_nhds)) ((tcl tK (tcl tK tendsto_const_nhds)).neg.congr' ?_)
    filter_upwards [ev] with y hy
    rw [𝒢.proj y hy, B.K_K y hy, neg_neg]
  · refine tendsto_nhds_unique (tcl tK (tcl tG tendsto_const_nhds)) ((tcl tG tendsto_const_nhds).congr' ?_)
    filter_upwards [ev] with y hy using (𝒢.cplx y hy v).symm

lemma isRf_node (hB : Values F₀ B) (𝒢 : SurfFrame F₀ B) {z : X.S} (hz : z ∈ W.pts) (hΓ : z ∉ W.Γ) : IsRf (B.K z) (𝒢.G z) where
  cube := (hB.cx z hΓ).1
  cplx := (node_spec hB 𝒢 hz hΓ).2.2
  inj v w h := by rw [← (node_spec hB 𝒢 hz hΓ).1 v, ← (node_spec hB 𝒢 hz hΓ).1 w, h]

lemma isLf_node (hB : Values F₀ B) (𝒢 : SurfFrame F₀ B) {z : X.S} (hz : z ∈ W.pts) (hΓ : z ∉ W.Γ) : IsLf (𝒢.L z) (B.K z) := by
  obtain ⟨h1, h2, h3⟩ := node_spec hB 𝒢 hz hΓ
  refine ⟨(hB.cx z hΓ).1, fun v => (isRf_node hB 𝒢 hz hΓ).inj ?_, fun v h4 h5 => ?_⟩
  · rw [h2, (hB.cx z hΓ).1, neg_neg, ← h3, h2, map_neg, (hB.cx z hΓ).1, neg_neg]
  · have h6 := h2 v
    rw [h5, map_zero, h4, neg_neg] at h6
    exact h6.symm

/-- **The comparison near a point of a nodal pair.** -/
theorem wind_node (hB : Values F₀ B) (𝒢 : SurfFrame F₀ B) {z : X.S} (hz : z ∈ W.pts) (hΓ : z ∉ W.Γ) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ z)
    {K₂ : ℝ × ℝ → F →L[ℝ] F} {g₂ : ℝ × ℝ → F₀ →L[ℝ] F} {k₂ : ℝ → F →L[ℝ] F} {γ₂ : ℝ → F₀ →L[ℝ] F} (h₂ : Second K₂ g₂ k₂ γ₂) {a : ℤ}
    (ha : Wind (fun t => cdet (cmp (𝒢.L z) (B.K z) (k₂ t) (γ₂ t))) a) :
    ∃ s₁ : ℝ, ∀ s, s₁ ≤ s → Wind (fun t => cdet (cmp (𝒢.L (X.polar φ (s, t))) (B.K (X.polar φ (s, t))) (K₂ (s, t)) (g₂ (s, t)))) a := by
  obtain ⟨φ₁, hφ₁, h1⟩ := 𝒢.lim_L z hz hΓ
  obtain ⟨s, hs⟩ := hφ.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) z)
  obtain ⟨s', hs'⟩ := h₂.ev
  exact UL.wind ((ul_of_tendsto hφ (tendsto_of_class hφ₁ h1)).prod ((ul_of_tendsto hφ (hB.tendsto hΓ)).prod (h₂.lim_K.prod h₂.lim_g)))
    (continuous_const.prodMk (continuous_const.prodMk (h₂.cont_k.prodMk h₂.cont_γ))) (fun t => by rw [h₂.per_k, h₂.per_γ]) contDiff_cmp.continuous (s₀ := max s s')
    (fun r hr => (continuous_circle (fun t => (hs (r, t) ((le_max_left _ _).trans hr)).1) fun t => (𝒢.L_coeff.smooth _ (hs (r, t) ((le_max_left _ _).trans hr)).2).continuousAt).prodMk
      ((continuous_circle (fun t => (hs (r, t) ((le_max_left _ _).trans hr)).1) fun t => (B.K_coeff.smooth _ (hs (r, t) ((le_max_left _ _).trans hr)).2).continuousAt).prodMk
        ((hs' r ((le_max_right _ _).trans hr)).1.prodMk (hs' r ((le_max_right _ _).trans hr)).2.1)))
    (fun r hr t => by
      obtain ⟨a1, a2, -⟩ := (hs' r ((le_max_right _ _).trans hr)).2.2 t
      exact Prod.ext (congrArg 𝒢.L (X.polar_add_one _ r t)) (Prod.ext (congrArg B.K (X.polar_add_one _ r t)) (Prod.ext a1 a2))) ha

end SFT.Glue
