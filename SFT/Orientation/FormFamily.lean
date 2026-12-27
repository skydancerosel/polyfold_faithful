import SFT.Orientation.PathMultiply

/-!
# Families of forms with bounded derivatives at the ends

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §13 and §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §1.1 and §2.2.

A term of order zero `r ↦ (v ↦ η_t(y)(v) r)` from sections to forms depends continuously on `t` in the operator norm, if in polar coordinates all derivatives of `η_t(∂_s)`, `η_t(∂_τ)` and of their first derivatives in `t` are bounded, uniformly on the ends and locally uniformly in `t`.
A limit at the punctures is not needed.

* `EndDiff`: families of functions on a half cylinder with this property; `comp`, `prodMk`, and `shift` for `g(s, τ + ϑ(t))`.
* `DiffForm`: families of forms `ω_t(y) : T_yS → V` with this property. **`DiffForm.diffCoeff`**: their values on the fields `∂_s` of the covering are families of coefficients (`DiffCoeff`).
* `EndoFam`: families of endomorphisms of the tangent spaces; `DiffForm.precomp`; **`endoFam_shift`**: the maps `χ_t⁻¹` and `j_t χ_t⁻¹` for a family of complex structures.
* **`DiffCoeff.diffForm_d`**: the derivatives of a family of coefficients. **`DiffForm.of_zeroOrder`**: a term of order zero after a substitution.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Orientation

open NodedSurface EndSystem EndSystem.EndBundle

variable {V V' U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] {t₀ : ℝ}

/-! ## 1. Functions on the ends -/

/-- **Bounded derivatives, also of the first derivative in `t`.** -/
def EndDiff (t₀ : ℝ) (f : ℝ → ℝ × ℝ → V) : Prop :=
  EndBdd t₀ f ∧ ∃ f' : ℝ → ℝ × ℝ → V, EndBdd t₀ f' ∧ ∃ s₀ : ℝ, ∀ᶠ t in 𝓝 t₀, ∀ p : ℝ × ℝ, s₀ ≤ p.1 → HasDerivAt (fun s => f s p) (f' t p) t

namespace EndDiff
variable {f g : ℝ → ℝ × ℝ → V}

theorem congr (h : EndDiff t₀ f) {s₁ : ℝ} (hf : ∀ᶠ t in 𝓝 t₀, ∀ p : ℝ × ℝ, s₁ ≤ p.1 → f t p = g t p) : EndDiff t₀ g := by
  obtain ⟨h1, f', h2, s₀, h3⟩ := h
  refine ⟨h1.congr hf, f', h2, max s₀ s₁, ?_⟩
  filter_upwards [h3, hf.eventually_nhds] with t a b p hp
  exact (a p ((le_max_left _ _).trans hp)).congr_of_eventuallyEq (b.mono fun s hs => (hs p ((le_max_right _ _).trans hp)).symm)

theorem comp (h : EndDiff t₀ f) {G : V → V'} (hG : ContDiff ℝ ∞ G) : EndDiff t₀ fun t p => G (f t p) := by
  obtain ⟨h1, f', h2, s₀, h3⟩ := h
  refine ⟨h1.comp hG, fun t p => fderiv ℝ G (f t p) (f' t p), ?_, s₀, h3.mono fun t ht p hp => ((hG.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t (ht p hp)⟩
  exact (h1.prodMk h2).comp (g := fun q : V × V => fderiv ℝ G q.1 q.2) (((hG.fderiv_right (m := ∞) le_rfl).comp contDiff_fst).clm_apply contDiff_snd)

theorem prodMk {k : ℝ → ℝ × ℝ → V'} (h : EndDiff t₀ f) (h' : EndDiff t₀ k) : EndDiff t₀ fun t p => (f t p, k t p) := by
  obtain ⟨h1, f', h2, s₀, h3⟩ := h
  obtain ⟨k1, k', k2, s₁, k3⟩ := h'
  refine ⟨h1.prodMk k1, fun t p => (f' t p, k' t p), h2.prodMk k2, max s₀ s₁, ?_⟩
  filter_upwards [h3, k3] with t a b p hp using (a p ((le_max_left _ _).trans hp)).prodMk (b p ((le_max_right _ _).trans hp))

theorem of_bddEnd {k : ℝ × ℝ → V} (h : BddEnd k) : EndDiff t₀ fun _ => k :=
  ⟨.of_bddEnd h, fun _ _ => 0, .of_bddEnd (.const 0), 0, Eventually.of_forall fun _ _ _ => hasDerivAt_const _ _⟩

/-- **A shift by an angle which depends on `t`.** -/
theorem shift {k : ℝ × ℝ → V} (h : BddEnd k) {ϑ : ℝ → ℝ} (hϑ : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ ∞ ϑ t) : EndDiff t₀ fun t p => k (p.1, p.2 + ϑ t) := by
  obtain ⟨g, s₀, h2, h3, h4⟩ := h
  have hc : ContinuousAt (deriv ϑ) t₀ :=
    ((hϑ.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const).congr (Eventually.of_forall fun t => rfl)
  have e : ∀ (p : ℝ × ℝ) t, p + (0, ϑ t) = (p.1, p.2 + ϑ t) := fun p t => Prod.ext (add_zero _) rfl
  have hr : EndBdd t₀ fun t (_ : ℝ × ℝ) => ((0, ϑ t) : ℝ × ℝ) := EndBdd.of_param (continuousAt_const.prodMk hϑ.self_of_nhds.continuousAt)
  have k0 := (EndBdd.of_bddEnd (t₀ := t₀) (⟨g, s₀, h2, h3, fun _ _ => rfl⟩ : BddEnd g)).subst hr
  have k1 := (EndBdd.of_bddEnd (t₀ := t₀) (bddEnd_angle h2 h3)).subst hr
  simp only [e] at k0 k1
  refine EndDiff.congr (f := fun t p => g (p.1, p.2 + ϑ t)) ⟨k0, _, ((EndBdd.of_param hc).prodMk k1).comp (g := fun q : ℝ × V => q.1 • q.2) (contDiff_fst.smul contDiff_snd), 0, ?_⟩ (s₁ := s₀) (Eventually.of_forall fun t p hp => (h4 (p.1, p.2 + ϑ t) hp).symm)
  filter_upwards [hϑ] with t ht p _
  have h6 : HasDerivAt (fun s => ((p.1, p.2 + ϑ s) : ℝ × ℝ)) (0, deriv ϑ t) t := (hasDerivAt_const t p.1).prodMk (((ht.differentiableAt (by simp)).hasDerivAt).const_add p.2)
  have h7 := ((h2.smooth.differentiable (by simp)) (p.1, p.2 + ϑ t)).hasFDerivAt.comp_hasDerivAt t h6
  rwa [show ((0, deriv ϑ t) : ℝ × ℝ) = deriv ϑ t • ((0, 1) : ℝ × ℝ) from Prod.ext (by simp) (by simp), map_smul] at h7

end EndDiff

/-- The derivatives in `(s, τ)`. -/
theorem EndBdd.fderiv_apply {f : ℝ → ℝ × ℝ → V} (h : EndBdd t₀ f) (q : ℝ × ℝ) : EndBdd t₀ fun t p => fderiv ℝ (f t) p q := by
  obtain ⟨s₀, h1, h2⟩ := h
  refine EndBdd.clm (f := fun t p => fderiv ℝ (f t) p) ⟨s₀, h1.mono fun t ht p hp => (ht p hp).fderiv_right (m := ∞) (by simp), fun k => ?_⟩ (ContinuousLinearMap.apply ℝ V q)
  obtain ⟨C, hC⟩ := h2 (k + 1)
  exact ⟨C, hC.mono fun t ht p hp => by rw [norm_iteratedFDeriv_fderiv]; exact ht p hp⟩

/-- The derivatives in `t` and in `p` commute. -/
lemma hasDerivAt_fderiv_swap {F : ℝ → ℝ × ℝ → V} {F' : ℝ × ℝ → V} {t : ℝ} {p : ℝ × ℝ} (h : ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => F q.1 q.2) (t, p)) (h' : ∀ᶠ p' in 𝓝 p, HasDerivAt (fun s => F s p') (F' p') t) (q : ℝ × ℝ) :
    HasDerivAt (fun s => fderiv ℝ (F s) p q) (fderiv ℝ F' p q) t := by
  let G : ℝ × (ℝ × ℝ) → V := fun q => F q.1 q.2
  replace h : ContDiffAt ℝ ∞ G (t, p) := h
  have hd : ∀ᶠ z in 𝓝 (t, p), DifferentiableAt ℝ G z := ((h.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
  have h2 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (t, p)) (t, p) := ((h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hs : fderiv ℝ (fderiv ℝ G) (t, p) (1, 0) (0, q) = fderiv ℝ (fderiv ℝ G) (t, p) (0, q) (1, 0) := (h.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)).eq (1, 0) (0, q)
  have i1 : ∀ p' : ℝ × ℝ, HasDerivAt (fun s : ℝ => (s, p')) ((1, 0) : ℝ × (ℝ × ℝ)) t := fun p' => (hasDerivAt_id t).prodMk (hasDerivAt_const t p')
  have i2 : HasFDerivAt (fun p' : ℝ × ℝ => (t, p')) (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) p := hasFDerivAt_prodMk_right t p
  have e1 : (fun s => fderiv ℝ (F s) p q) =ᶠ[𝓝 t] fun s => fderiv ℝ G (s, p) (0, q) := by
    filter_upwards [(i1 p).continuousAt.eventually hd] with s hs
    have h5 : HasFDerivAt (F s) (fderiv ℝ G (s, p) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) p := HasFDerivAt.comp (g := G) (f := fun p' : ℝ × ℝ => (s, p')) p hs.hasFDerivAt (hasFDerivAt_prodMk_right s p)
    rw [h5.fderiv]; rfl
  have e2 : F' =ᶠ[𝓝 p] fun p' => fderiv ℝ G (t, p') (1, 0) := by
    filter_upwards [i2.continuousAt.eventually hd, h'] with p' hp' hq
    have h5 : HasDerivAt (fun s => F s p') (fderiv ℝ G (t, p') (1, 0)) t := HasFDerivAt.comp_hasDerivAt (l := G) (f := fun s : ℝ => (s, p')) t hp'.hasFDerivAt (i1 p')
    exact hq.unique h5
  have h3 : HasDerivAt (fun s => fderiv ℝ G (s, p) (0, q)) (fderiv ℝ (fderiv ℝ G) (t, p) (1, 0) (0, q)) t :=
    HasFDerivAt.comp_hasDerivAt (l := fun L : ℝ × (ℝ × ℝ) →L[ℝ] V => L (0, q)) t (ContinuousLinearMap.apply ℝ V ((0, q) : ℝ × (ℝ × ℝ))).hasFDerivAt (HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ G) t h2 (i1 p))
  have h4 : HasFDerivAt (fun p' => fderiv ℝ G (t, p') (1, 0)) ((ContinuousLinearMap.apply ℝ V ((1, 0) : ℝ × (ℝ × ℝ))) ∘L (fderiv ℝ (fderiv ℝ G) (t, p) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) p :=
    HasFDerivAt.comp (g := fun L : ℝ × (ℝ × ℝ) →L[ℝ] V => L (1, 0)) p (ContinuousLinearMap.apply ℝ V ((1, 0) : ℝ × (ℝ × ℝ))).hasFDerivAt (HasFDerivAt.comp (g := fderiv ℝ G) p h2 i2)
  rw [e2.fderiv_eq, h4.fderiv]
  exact (h3.congr_of_eventuallyEq e1).congr_deriv hs

variable {X : NodedSurface} {W : EndSystem X} {φ : X.S → OpenPartialHomeomorph X.S ℂ}

theorem DiffCoeff.endDiff {c : ℝ → X.S → V} (h : DiffCoeff W φ c) {x : X.S} (hx : x ∈ W.pts) (hφ : X.IsHolChart (φ x) x) (t₀ : ℝ) : EndDiff t₀ fun t p => c t (X.polar (φ x) p) := by
  obtain ⟨h1, c', h2, h3⟩ := h
  obtain ⟨s₁, h4⟩ := hφ.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
  exact ⟨h1.endBdd hx hφ t₀, _, h2.endBdd hx hφ t₀, s₁, Eventually.of_forall fun t p hp => h3 t _ (h4 p hp).2⟩

theorem DiffCoeff.of_endDiff {c : ℝ → X.S → V} (h : ∀ t, ∀ y ∉ W.pts, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, V) ∞ (fun q : ℝ × X.S => c q.1 q.2) (t, y)) (h' : ∀ t₀, ∀ x ∈ W.pts, EndDiff t₀ fun t p => c t (X.polar (φ x) p)) : DiffCoeff W φ c :=
  .of_endBdd h fun t₀ x hx => by
    obtain ⟨h1, f', h2, s₀, h3⟩ := h' t₀ x hx
    exact ⟨h1, h2.congr (s₁ := s₀) (h3.mono fun t ht p hp => (ht p hp).deriv.symm)⟩

/-- Finite sums. -/
theorem DiffCoeff.sum (hφ : ∀ x ∈ W.pts, X.IsHolChart (φ x) x) {ι : Type*} (s : Finset ι) {c : ι → ℝ → X.S → V} (h : ∀ i, DiffCoeff W φ (c i)) : DiffCoeff W φ fun t y => ∑ i ∈ s, c i t y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using DiffCoeff.of_isCoeff hφ (EndSystem.IsCoeff.const (W := W) (0 : V))
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add hφ ih

/-! ## 2. Families of forms -/

variable (W φ) in
/-- **A family of forms with values in `V`**: smooth in `(t, y)` off the points of `W`; in polar coordinates at `x ∈ W` the values on the fields `z β ∂_z`, `β ∈ ℂ`, have bounded derivatives, also after one derivative in `t`. -/
structure DiffForm (η : ℝ → X.S → E2 →L[ℝ] V) : Prop where
  smooth : ∀ t, ∀ y ∉ W.pts, ∀ (ψ : OpenPartialHomeomorph X.S ℂ) (c : X.S), X.IsHolChart ψ c → y ∈ ψ.source → ∀ b : ℂ, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, V) ∞ (fun q : ℝ × X.S => η q.1 q.2 (X.vec ψ q.2 b)) (t, y)
  bdd : ∀ t₀, ∀ x ∈ W.pts, ∀ b : ℂ, EndDiff t₀ fun t p => η t (X.polar (φ x) p) (X.vec (φ x) (X.polar (φ x) p) (expPolar p * b))

namespace DiffForm
variable {η : ℝ → X.S → E2 →L[ℝ] V} {η₂ : ℝ → X.S → E2 →L[ℝ] U}

/-- **Products with families of coefficients**, and more general functions of the values. -/
theorem map (hφ : ∀ x ∈ W.pts, X.IsHolChart (φ x) x) (h : DiffForm W φ η) {c : ℝ → X.S → U} (hc : DiffCoeff W φ c) {G : U × V → V'} (hG : ContDiff ℝ ∞ G) {η' : ℝ → X.S → E2 →L[ℝ] V'}
    (he : ∀ t, ∀ y ∉ W.pts, ∀ v, η' t y v = G (c t y, η t y v)) : DiffForm W φ η' := by
  refine ⟨fun t y hy ψ z hψ hz b => ?_, fun t₀ x hx b => ?_⟩
  · refine (hG.contMDiff.contMDiffAt.comp (t, y) ((hc.1.smooth t y hy).prodMk_space (h.smooth t y hy ψ z hψ hz b))).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_snd (p := (t, y))).eventually (EndSystem.eventually_notMem hy)] with q hq using he _ _ hq _
  · obtain ⟨s₁, h4⟩ := (hφ x hx).exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
    exact (((hc.endDiff hx (hφ x hx) t₀).prodMk (h.bdd t₀ x hx b)).comp hG).congr (s₁ := s₁) (Eventually.of_forall fun t p hp => (he _ _ (h4 p hp).2 _).symm)

/-- Pairs of forms. -/
theorem prod (h : DiffForm W φ η) (h₂ : DiffForm W φ η₂) : DiffForm W φ fun t y => (η t y).prod (η₂ t y) :=
  ⟨fun t y hy ψ z hψ hz b => (h.smooth t y hy ψ z hψ hz b).prodMk_space (h₂.smooth t y hy ψ z hψ hz b), fun t₀ x hx b => (h.bdd t₀ x hx b).prodMk (h₂.bdd t₀ x hx b)⟩

/-- The value on a multiple. -/
lemma vec_mul_eq (L : E2 →L[ℝ] V) (ψ : OpenPartialHomeomorph X.S ℂ) (y : X.S) (z b : ℂ) : L (X.vec ψ y (z * b)) = b.re • L (X.vec ψ y (z * 1)) + b.im • L (X.vec ψ y (z * Complex.I)) := by
  rw [← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 2
  simp only [Complex.real_smul]
  linear_combination -z * Complex.re_add_im b

/-- **The values on the fields `∂_s` of the covering**, cut off by the partition, are a family of coefficients. -/
theorem diffCoeff (hφ : ∀ x ∈ W.pts, X.IsHolChart (φ x) x) (h : DiffForm W φ η) (a : W.cov.Idx) : DiffCoeff W φ fun t y => W.part a y • η t y (X.ds (W.cov.ch a) y) := by
  refine .of_endDiff (fun t y hy => ?_) fun t₀ x hx => ?_
  · rcases part_cases a hy with h1 | ⟨h1, -⟩
    · refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
      filter_upwards [(continuousAt_snd (p := (t, y))).eventually h1] with q hq
      rw [hq, zero_smul]
    have ha := W.cov.isHol a
    have k1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × X.S => W.part a q.2) (t, y) := (W.part a).contMDiff.contMDiffAt.comp (t, y) contMDiffAt_snd
    have k3 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × X.S => W.cov.ch a q.2) (t, y) :=
      ContMDiffAt.comp (g := W.cov.ch a) (f := fun q : ℝ × X.S => q.2) (t, y) (ha.smooth _ h1) contMDiffAt_snd
    let g : (ℝ × ℂ) × (V × V) → V := fun w => w.1.1 • ((-2 * Real.pi * w.1.2 : ℂ).re • w.2.1 + (-2 * Real.pi * w.1.2 : ℂ).im • w.2.2)
    have hg : ContDiff ℝ ∞ g := by
      have n2 : ContDiff ℝ ∞ fun w : (ℝ × ℂ) × (V × V) => (-2 * Real.pi * w.1.2 : ℂ) := contDiff_const.mul (contDiff_snd.comp contDiff_fst)
      exact (contDiff_fst.comp contDiff_fst).smul (((Complex.reCLM.contDiff.comp n2).smul (contDiff_fst.comp contDiff_snd)).add ((Complex.imCLM.contDiff.comp n2).smul (contDiff_snd.comp contDiff_snd)))
    refine (hg.contMDiff.contMDiffAt.comp (t, y) ((k1.prodMk_space k3).prodMk_space ((h.smooth t y hy _ _ ha h1 1).prodMk_space (h.smooth t y hy _ _ ha h1 Complex.I)))).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    have e := vec_mul_eq (η q.1 q.2) (W.cov.ch a) q.2 1 (-2 * Real.pi * W.cov.ch a q.2)
    simp only [one_mul] at e
    exact congrArg (W.part a q.2 • ·) e
  · have hx' := hφ x hx
    obtain ⟨s₁, h2⟩ := hx'.exists_polar_nhds (part_near ⟨x, hx⟩)
    by_cases hab : a = Sum.inr ⟨x, hx⟩
    · subst hab
      set χ := W.cov.ch (Sum.inr ⟨x, hx⟩)
      have hχ : X.IsHolChart χ x := W.cov.isHol (Sum.inr ⟨x, hx⟩)
      obtain ⟨q, hq, -, hq1⟩ := hx'.exists_ds_factor hχ
      obtain ⟨s₂, h3⟩ := hx'.exists_polar_nhds (hq1.and ((show ∀ᶠ y in 𝓝 x, y ∈ (φ x).source from (φ x).open_source.mem_nhds hx'.1).and (show ∀ᶠ y in 𝓝 x, y ∈ χ.source from χ.open_source.mem_nhds hχ.1)))
      have k1 : BddEnd fun p => q (χ ((φ x).symm (expPolar p))) := bddEnd_polar (a := fun z => q (χ ((φ x).symm z))) (by
        have hs0 : (φ x).symm 0 = x := by rw [← hx'.2.1, (φ x).left_inv hx'.1]
        have ht0 : (0 : ℂ) ∈ (φ x).target := by rw [← hx'.2.1]; exact (φ x).map_source hx'.1
        have hc0 : ContinuousAt (φ x).symm 0 := (φ x).continuousAt_symm ht0
        filter_upwards [(φ x).open_target.mem_nhds ht0, hc0.eventually (χ.open_source.mem_nhds (by rw [hs0]; exact hχ.1))] with z hz hz'
        exact hq.contDiffAt.comp z (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := χ) z (hχ.smooth _ hz') (hx'.smooth_symm _ hz))))
      let g : ℂ × (V × V) → V := fun w => (w.1 * (-2 * Real.pi) : ℂ).re • w.2.1 + (w.1 * (-2 * Real.pi) : ℂ).im • w.2.2
      have hg : ContDiff ℝ ∞ g := by
        have n2 : ContDiff ℝ ∞ fun w : ℂ × (V × V) => (w.1 * (-2 * Real.pi) : ℂ) := contDiff_fst.mul contDiff_const
        exact ((Complex.reCLM.contDiff.comp n2).smul (contDiff_fst.comp contDiff_snd)).add ((Complex.imCLM.contDiff.comp n2).smul (contDiff_snd.comp contDiff_snd))
      refine (((EndDiff.of_bddEnd k1).prodMk ((h.bdd t₀ x hx 1).prodMk (h.bdd t₀ x hx Complex.I))).comp hg).congr (s₁ := max s₁ s₂) (Eventually.of_forall fun t p hp => ?_)
      obtain ⟨p1, p2⟩ := max_le_iff.1 hp
      obtain ⟨m1, m3, m5, m6⟩ := h3 p p2
      have hy1 : φ x (X.polar (φ x) p) = expPolar p := (φ x).right_inv m1
      have e1 : X.ds χ (X.polar (φ x) p) = X.vec (φ x) (X.polar (φ x) p) (expPolar p * (q (χ (X.polar (φ x) p)) * (-2 * Real.pi))) := by
        rw [← hx'.vec_dφ m5 (X.ds χ _), m3, hy1]; congr 1; ring
      beta_reduce
      rw [(h2 p p1).2.1, one_smul, e1]
      exact (vec_mul_eq (η t _) (φ x) _ (expPolar p) _).symm
    · refine (EndDiff.of_bddEnd (t₀ := t₀) (BddEnd.const (0 : V))).congr (s₁ := s₁) (Eventually.of_forall fun t p hp => ?_)
      beta_reduce
      rw [(h2 p hp).2.2.2 a hab, zero_smul]

end DiffForm

/-! ## 3. Families of endomorphisms -/

variable (W φ) in
/-- **A family of endomorphisms `L_t(y)` of `T_yS`**, smooth in `(t, y)` off the points of `W`, which near these points is the multiplication by the complex number `c`. -/
structure EndoFam (c : ℂ) (L : ℝ → X.S → E2 →L[ℝ] E2) : Prop where
  smooth : ∀ t, ∀ y ∉ W.pts, ∀ (ψ : OpenPartialHomeomorph X.S ℂ) (z : X.S), X.IsHolChart ψ z → y ∈ ψ.source → ∀ b : ℂ, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × X.S => X.dφ ψ q.2 (L q.1 q.2 (X.vec ψ q.2 b))) (t, y)
  near : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, ∀ t b, L t y (X.vec (φ x) y b) = X.vec (φ x) y (c * b)

/-- **Composition** of a family of forms with a family of endomorphisms. -/
theorem DiffForm.precomp (hφ : ∀ x ∈ W.pts, X.IsHolChart (φ x) x) {η : ℝ → X.S → E2 →L[ℝ] V} (h : DiffForm W φ η) {c : ℂ} {L : ℝ → X.S → E2 →L[ℝ] E2} (hL : EndoFam W φ c L) : DiffForm W φ fun t y => η t y ∘L L t y := by
  refine ⟨fun t y hy ψ z hψ hz b => ?_, fun t₀ x hx b => ?_⟩
  · let g : ℂ × (V × V) → V := fun w => w.1.re • w.2.1 + w.1.im • w.2.2
    have hg : ContDiff ℝ ∞ g := ((Complex.reCLM.contDiff.comp contDiff_fst).smul (contDiff_fst.comp contDiff_snd)).add ((Complex.imCLM.contDiff.comp contDiff_fst).smul (contDiff_snd.comp contDiff_snd))
    refine (hg.contMDiff.contMDiffAt.comp (t, y) ((hL.smooth t y hy ψ z hψ hz b).prodMk_space ((h.smooth t y hy ψ z hψ hz 1).prodMk_space (h.smooth t y hy ψ z hψ hz Complex.I)))).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_snd (p := (t, y))).eventually (ψ.open_source.mem_nhds hz)] with q hq
    have e := DiffForm.vec_mul_eq (η q.1 q.2) ψ q.2 1 (X.dφ ψ q.2 (L q.1 q.2 (X.vec ψ q.2 b)))
    rw [one_mul, one_mul, one_mul, hψ.vec_dφ hq] at e
    exact e
  · obtain ⟨s₁, h1⟩ := (hφ x hx).exists_polar_nhds (hL.near x hx)
    refine (h.bdd t₀ x hx (c * b)).congr (s₁ := s₁) (Eventually.of_forall fun t p hp => ?_)
    have e := (h1 p hp).2 t (expPolar p * b)
    rw [show c * (expPolar p * b) = expPolar p * (c * b) by ring] at e
    exact congrArg (η t _) e.symm

/-- **The maps `χ_t⁻¹` and `j_t χ_t⁻¹`** of a smooth family of structures `j_t` which agree with `j` near the points of `W`. -/
theorem endoFam_shift (hφ : ∀ x ∈ W.pts, X.IsHolChart (φ x) x) {j : ℝ → AlmostComplexStructure E2 X.S} (hj : ∀ t, SmoothJ j t) (hi : ∀ t y, Injective (shiftJ X.j (j t) y)) {N : Set X.S} (hN : IsOpen N) (hW : W.pts ⊆ N) (hjN : ∀ t, ∀ y ∈ N, (j t).J y = X.j.J y) :
    EndoFam W φ 1 (fun t y => shiftInv X.j (j t) y) ∧ EndoFam W φ Complex.I fun t y => (j t).J y ∘L shiftInv X.j (j t) y := by
  have key : ∀ t y (ψ : OpenPartialHomeomorph X.S ℂ) (z : X.S), X.IsHolChart ψ z → y ∈ ψ.source → ∀ b : ℂ, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × X.S => rd1 ψ (j q.1) q.2 b) (t, y) := fun t y ψ z hψ hy b => by
    have h1 : ContDiffAt ℝ ∞ (holRead X X ψ ψ (fun x : ℝ × X.S => x.2) fun x => shiftInv X.j (j x.1) x.2) (t, ψ y) :=
      (contDiffAt_holRead (smoothTangent_shiftInv (τ := fun v : ℝ => v) contDiff_id (Eventually.of_forall hj) (Eventually.of_forall hi)) (Eventually.of_forall fun _ => contMDiffAt_snd) hψ hψ hy hy).self_of_nhds
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ × ℂ) ∞ (fun q : ℝ × X.S => (q.1, ψ q.2)) (t, y) := contMDiffAt_fst.prodMk_space (ContMDiffAt.comp (g := ψ) (f := Prod.snd) (t, y) (hψ.smooth _ hy) contMDiffAt_snd)
    refine (ContMDiffAt.comp (g := fun w => holRead X X ψ ψ (fun x : ℝ × X.S => x.2) (fun x => shiftInv X.j (j x.1) x.2) w b) (f := fun q : ℝ × X.S => (q.1, ψ q.2)) (t, y) (h1.clm_apply contDiffAt_const).contMDiffAt h2).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_snd (p := (t, y))).eventually (ψ.open_source.mem_nhds hy)] with q hq
    simp only [comp_apply, holRead, ψ.left_inv hq]; rfl
  have hinv : ∀ t, ∀ y ∈ N, ∀ v, shiftInv X.j (j t) y v = v := fun t y hy v => by
    have h1 : shiftInv X.j (j t) y (shiftJ X.j (j t) y v) = v := DFunLike.congr_fun (shiftInv_comp_shiftJ (hi t y)) v
    rwa [shiftJ_eq_id (hjN t y hy)] at h1
  refine ⟨⟨fun t y _ ψ z hψ hz b => key t y ψ z hψ hz b, fun x hx => ?_⟩, ⟨fun t y _ ψ z hψ hz b => ?_, fun x hx => ?_⟩⟩
  · filter_upwards [hN.mem_nhds (hW hx)] with y hy t b
    rw [hinv t y hy, one_mul]
  · have hg : ContDiff ℝ ∞ fun w : ℂ => 2 * (Complex.I * b) - Complex.I * w := contDiff_const.sub (contDiff_const.mul contDiff_id)
    refine (hg.contMDiff.contMDiffAt.comp (t, y) (key t y ψ z hψ hz b)).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_snd (p := (t, y))).eventually (ψ.open_source.mem_nhds hz)] with q hq
    rw [ContinuousLinearMap.comp_apply, (shiftInv_vec hψ hq (hi q.1 q.2) b).2, hψ.dφ_vec hq]; rfl
  · filter_upwards [hN.mem_nhds (hW hx), (show ∀ᶠ y in 𝓝 x, y ∈ (φ x).source from (φ x).open_source.mem_nhds (hφ x hx).1)] with y hy hys t b
    rw [ContinuousLinearMap.comp_apply, hinv t y hy, hjN t y hy, (hφ x hx).J_vec hys]

/-! ## 4. The terms -/

/-- **The derivatives of a family of coefficients.** -/
theorem DiffCoeff.diffForm_d (hφ : ∀ x ∈ W.pts, X.IsHolChart (φ x) x) {g : ℝ → X.S → V} (hg : DiffCoeff W φ g) : DiffForm W φ fun t => X.d (g t) := by
  have hm : ∀ t, ∀ y ∉ W.pts, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) (g t) y := fun t y hy =>
    (ContMDiffAt.comp (g := fun q : ℝ × X.S => g q.1 q.2) (f := fun y : X.S => (t, y)) y (hg.1.smooth t y hy) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  refine ⟨fun t y hy ψ z hψ hys b => ?_, fun t₀ x hx b => ?_⟩
  · let H : ℝ × ℂ → V := fun q => g q.1 (ψ.symm q.2)
    have hH : ∀ s, ∀ y ∈ ψ.source, y ∉ W.pts → ContDiffAt ℝ ∞ H (s, ψ y) := fun s y hy hy' => by
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) ∞ (fun q : ℝ × ℂ => (q.1, ψ.symm q.2)) (s, ψ y) :=
        contDiff_fst.contMDiff.contMDiffAt.prodMk (ContMDiffAt.comp (g := ψ.symm) (f := Prod.snd) (s, ψ y) (hψ.smooth_symm _ (ψ.map_source hy)) contDiff_snd.contMDiff.contMDiffAt)
      exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := fun q : ℝ × X.S => g q.1 q.2) (f := fun q : ℝ × ℂ => (q.1, ψ.symm q.2)) (s, ψ y) (by simp only [ψ.left_inv hy]; exact hg.1.smooth s y hy') h1)
    have key : ∀ q : ℝ × X.S, q.2 ∈ ψ.source → q.2 ∉ W.pts → X.d (g q.1) q.2 (X.vec ψ q.2 b) = fderiv ℝ H (q.1, ψ q.2) (0, b) := fun q hq hq' => by
      have d5 : HasFDerivAt (fun z : ℂ => (q.1, z)) (ContinuousLinearMap.inr ℝ ℝ ℂ) (ψ q.2) := hasFDerivAt_prodMk_right q.1 (ψ q.2)
      have d6 := ((hH q.1 q.2 hq hq').differentiableAt (by simp)).hasFDerivAt.comp (ψ q.2) d5
      exact congrArg (fun L : ℂ →L[ℝ] V => L b) (HasFDerivAt.unique (hψ.d_vec hq (hm q.1 q.2 hq')) d6)
    have h1 : ContDiffAt ℝ ∞ (fun q => fderiv ℝ H q (0, b)) (t, ψ y) := ((hH t y hys hy).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ × ℂ) ∞ (fun q : ℝ × X.S => (q.1, ψ q.2)) (t, y) := contMDiffAt_fst.prodMk_space (ContMDiffAt.comp (g := ψ) (f := Prod.snd) (t, y) (hψ.smooth _ hys) contMDiffAt_snd)
    refine (ContMDiffAt.comp (g := fun q => fderiv ℝ H q (0, b)) (f := fun q : ℝ × X.S => (q.1, ψ q.2)) (t, y) h1.contMDiffAt h2).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_snd (p := (t, y))).eventually (ψ.open_source.mem_nhds hys), (continuousAt_snd (p := (t, y))).eventually (EndSystem.eventually_notMem hy)] with q h3 h4 using key q h3 h4
  · have hx' := hφ x hx
    obtain ⟨h1, c', h2, h3⟩ := hg
    obtain ⟨s₁, h4⟩ := hx'.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
    let q₀ : ℝ × ℝ := (b.re / (-2 * Real.pi), b.im / (-2 * Real.pi))
    have hq₀ : areaPLin q₀ = b := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      rw [areaPLin_apply]
      simp only [q₀]
      push_cast
      field_simp
      linear_combination Complex.re_add_im b
    have e : ∀ t (p : ℝ × ℝ), s₁ ≤ p.1 → fderiv ℝ (fun p => g t (X.polar (φ x) p)) p q₀ = X.d (g t) (X.polar (φ x) p) (X.vec (φ x) (X.polar (φ x) p) (expPolar p * b)) := fun t p hp => by
      have k : HasFDerivAt (fun p => g t (X.polar (φ x) p)) (((X.d (g t) (X.polar (φ x) p)).comp (X.vec (φ x) (X.polar (φ x) p))).comp (expPolar p • areaPLin)) p := d_polar hx' (h4 p hp).1 (hm t _ (h4 p hp).2)
      rw [k.fderiv]
      simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, hq₀, smul_eq_mul]
    refine EndDiff.congr (f := fun t p => fderiv ℝ (fun p => g t (X.polar (φ x) p)) p q₀) ⟨(h1.endBdd hx hx' t₀).fderiv_apply q₀, _, (h2.endBdd hx hx' t₀).fderiv_apply q₀, s₁ + 1, Eventually.of_forall fun t p hp => ?_⟩ (s₁ := s₁) (Eventually.of_forall fun t p hp => e t p hp)
    have hp' : s₁ ≤ p.1 := by linarith
    refine hasDerivAt_fderiv_swap (F := fun t p => g t (X.polar (φ x) p)) (F' := fun p => c' t (X.polar (φ x) p)) (h1.contDiffAt hx' t (h4 p hp').1 (h4 p hp').2) ?_ q₀
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (show s₁ < p.1 by linarith)] with p' hp'' using h3 t _ (h4 p' (le_of_lt hp'')).2

/-- **A term of order zero after a substitution**, `(y, v) ↦ (u ↦ A(e_t(y)) u (D_t v))`. -/
theorem DiffForm.of_zeroOrder {B : W.EndBundle V} {A : X.S → V →L[ℝ] E2 →L[ℝ] V} (hA : B.IsZeroOrder A) {e e' : ℝ → X.S → X.S} (he : StrongSubst W φ e e') {De : ℝ → X.S → E2 →L[ℝ] E2} (hd : StrongDiff W φ e De) :
    DiffForm W φ fun t y => (A (e t y)).flip ∘L De t y := by
  -- the values on a coordinate field, for a factor `a ∈ ℂ`
  have hval : ∀ (ψ : OpenPartialHomeomorph X.S ℂ) (c y : X.S), X.IsHolChart ψ c → y ∈ ψ.source → y ∉ W.pts → ∀ z a : ℂ, (A y).flip (X.vec ψ y (z * a)) =
      a.re • (ContinuousLinearMap.apply ℝ V (X.vec ψ y z) ∘L A y) - a.im • (B.K y ∘L (ContinuousLinearMap.apply ℝ V (X.vec ψ y z) ∘L A y)) := fun ψ c y hψ hys hy z a => by
    refine ContinuousLinearMap.ext fun u => ?_
    have h1 : X.vec ψ y (z * a) = a.re • X.vec ψ y z + a.im • X.j.J y (X.vec ψ y z) := by
      rw [hψ.J_vec hys, ← map_smul, ← map_smul, ← map_add]
      congr 1
      simp only [Complex.real_smul]
      linear_combination -z * Complex.re_add_im a
    change A y u (X.vec ψ y (z * a)) = a.re • A y u (X.vec ψ y z) - a.im • B.K y (A y u (X.vec ψ y z))
    rw [h1, map_add, map_smul, map_smul, hA.anti y hy, smul_neg, sub_eq_add_neg]
  refine ⟨fun t y hy ψ z hψ hz b => ?_, fun t₀ x hx b => ?_⟩
  · have hy' := he.notMem t hy
    obtain ⟨ψ', hψ', h1⟩ := hA.smooth _ hy'
    have h2 := hd.smooth t y hy ψ' ψ _ _ hψ' hψ hψ'.1 hz b
    have hec : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : ℝ × X.S => e q.1 q.2) (t, y) := he.smooth.contMDiffAt
    have h3 := ContMDiffAt.comp (g := fun z => ContinuousLinearMap.apply ℝ V (X.vec ψ' z 1) ∘L A z) (f := fun q : ℝ × X.S => e q.1 q.2) (t, y) h1.self_of_nhds hec
    have h4 := ContMDiffAt.comp (g := B.K) (f := fun q : ℝ × X.S => e q.1 q.2) (t, y) (B.K_coeff.smooth _ hy') hec
    let g : ℂ × ((V →L[ℝ] V) × (V →L[ℝ] V)) → V →L[ℝ] V := fun w => w.1.re • w.2.1 - w.1.im • (w.2.2 ∘L w.2.1)
    have hg : ContDiff ℝ ∞ g := ((Complex.reCLM.contDiff.comp contDiff_fst).smul (contDiff_fst.comp contDiff_snd)).sub ((Complex.imCLM.contDiff.comp contDiff_fst).smul ((contDiff_snd.comp contDiff_snd).clm_comp (contDiff_fst.comp contDiff_snd)))
    refine (hg.contMDiff.contMDiffAt.comp (t, y) (h2.prodMk_space (h3.prodMk_space h4))).congr_of_eventuallyEq ?_
    filter_upwards [(he.smooth.continuous.continuousAt (x := (t, y))).eventually (ψ'.open_source.mem_nhds hψ'.1), (he.smooth.continuous.continuousAt (x := (t, y))).eventually (EndSystem.eventually_notMem hy')] with q h5 h6
    have h7 := hval ψ' _ (e q.1 q.2) hψ' h5 h6 1 (X.dφ ψ' (e q.1 q.2) (De q.1 q.2 (X.vec ψ q.2 b)))
    rw [one_mul, hψ'.vec_dφ h5] at h7
    exact h7
  · have hx' := he.chart x hx
    obtain ⟨s₁, h1⟩ := hx'.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
    obtain ⟨s₀, h2⟩ := hd.rot t₀ x hx
    obtain ⟨ϑ, s₂, h3⟩ := he.rot t₀ x hx
    let a : ℂ := b / (-2 * Real.pi)
    have hpi : (-2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
    let M : ℝ × ℝ → V →L[ℝ] V := fun p => ContinuousLinearMap.apply ℝ V (X.ds (φ x) (X.polar (φ x) p)) ∘L A (X.polar (φ x) p)
    have hM : BddEnd M := hA.bdd_any hx hx'
    have hk : BddEnd fun p => a.re • M p + (-a.im) • (B.K (X.polar (φ x) p) ∘L M p) :=
      (hM.clm (a.re • ContinuousLinearMap.id ℝ _)).add (((B.K_coeff.bdd x hx _ hx').bilin (ContinuousLinearMap.compL ℝ V V V) hM).clm ((-a.im) • ContinuousLinearMap.id ℝ _))
    refine (EndDiff.shift (t₀ := t₀) hk (h3.mono fun t ht => ht.1)).congr (s₁ := max s₀ (max s₁ s₂)) ?_
    filter_upwards [h2, h3] with t h4 h5 p hp
    simp only [max_le_iff] at hp
    have h6 := h1 (p.1, p.2 + ϑ t) hp.2.1
    have h7 : φ x (X.polar (φ x) (p.1, p.2 + ϑ t)) = expPolar (p.1, p.2 + ϑ t) := (φ x).right_inv h6.1
    have h8 := hval (φ x) x _ hx' ((φ x).map_target h6.1) h6.2 (-2 * Real.pi * expPolar (p.1, p.2 + ϑ t)) a
    rw [show (-2 * Real.pi * expPolar (p.1, p.2 + ϑ t) * a : ℂ) = expPolar (p.1, p.2 + ϑ t) * b by simp only [a]; field_simp] at h8
    change _ = (A (e t (X.polar (φ x) p))).flip (De t (X.polar (φ x) p) (X.vec (φ x) (X.polar (φ x) p) (expPolar p * b)))
    rw [h4 p hp.1, h5.2 p hp.2.2, h7]
    refine Eq.trans ?_ h8.symm
    rw [neg_smul, ← sub_eq_add_neg]
    simp only [M, NodedSurface.ds, h7]
    rfl

/-- **A term of order zero.** -/
theorem DiffForm.of_isZeroOrder (hφ : ∀ x ∈ W.pts, X.IsHolChart (φ x) x) {B : W.EndBundle V} {A : X.S → V →L[ℝ] E2 →L[ℝ] V} (hA : B.IsZeroOrder A) : DiffForm W φ fun _ y => (A y).flip := by
  simpa only [ContinuousLinearMap.comp_id] using DiffForm.of_zeroOrder hA (strongSubst_id hφ) (strongDiff_id hφ)

end SFT.Orientation
