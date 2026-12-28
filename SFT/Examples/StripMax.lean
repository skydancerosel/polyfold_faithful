import Mathlib

/-!
# Functions on `ℝ × ℝ/ℤ` with limits for `s → ±∞`

Functions on `ℝ × ℝ` with period `1` in the second variable `t`; `ps`, `pt` are the partial derivatives.

* `eq_const_of_cr`: a bounded pair of functions with the Cauchy–Riemann equations is constant.
* `le_zero_of_laplace`: if `Δf = c f` with `c > 0` and `f → 0` for `s → ±∞`, then `f ≤ 0`, by the maximum principle.
* **`eq_zero_of_system`**: the system `P_s = R_t - m R`, `R_s = -P_t - m P` has no solution `≠ 0` with limits `0` for `s → ±∞`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Set Function Filter Topology

noncomputable section
namespace SFT.StripMax

variable {f x y P R : ℝ × ℝ → ℝ}

/-- `∂_s`. -/
abbrev ps (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (1, 0)
/-- `∂_t`. -/
abbrev pt (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (0, 1)

/-- Functions with period `1` in `t`. -/
def Per {V : Type*} (f : ℝ × ℝ → V) : Prop := ∀ s t, f (s, t + 1) = f (s, t)

theorem Per.exists_mem {V : Type*} {f : ℝ × ℝ → V} (h : Per f) (p : ℝ × ℝ) : ∃ t ∈ Icc (0 : ℝ) 1, f p = f (p.1, t) := by
  have h1 : Function.Periodic (fun t => f (p.1, t)) 1 := fun t => h p.1 t
  obtain ⟨t, ht, he⟩ := h1.exists_mem_Ico₀ one_pos p.2
  exact ⟨t, ⟨ht.1, ht.2.le⟩, he⟩

/-- A continuous function with period `1` in `t` which is bounded for large `|s|` is bounded. -/
theorem Per.bounded (h : Per f) (hc : Continuous f) (h1 : ∃ C, ∀ᶠ p in comap Prod.fst atTop, |f p| ≤ C) (h2 : ∃ C, ∀ᶠ p in comap Prod.fst atBot, |f p| ≤ C) : ∃ C, ∀ p, |f p| ≤ C := by
  obtain ⟨C₁, h1⟩ := h1
  obtain ⟨C₂, h2⟩ := h2
  obtain ⟨a, ha⟩ := eventually_atTop.1 (eventually_comap.1 h1)
  obtain ⟨b, hb⟩ := eventually_atBot.1 (eventually_comap.1 h2)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := b) (b := a)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C (max C₁ C₂), fun p => ?_⟩
  obtain ⟨t, ht, he⟩ := h.exists_mem p
  rw [he]
  rcases le_total a p.1 with h3 | h3
  · exact (ha _ h3 (p.1, t) rfl).trans (by simp)
  rcases le_total p.1 b with h4 | h4
  · exact (hb _ h4 (p.1, t) rfl).trans (by simp)
  · exact (hC (p.1, t) ⟨⟨h4, h3⟩, ht⟩).trans (le_max_left _ _)

/-- A bounded pair with the Cauchy–Riemann equations is constant. -/
theorem eq_const_of_cr (hx : Differentiable ℝ x) (hy : Differentiable ℝ y) (h1 : ∀ p, ps x p = pt y p) (h2 : ∀ p, pt x p = -ps y p) (bx : ∃ C, ∀ p, |x p| ≤ C) (by' : ∃ C, ∀ p, |y p| ≤ C) (p q : ℝ × ℝ) : x p = x q ∧ y p = y q := by
  let g : ℂ → ℂ := fun z => (x (z.re, z.im) : ℂ) + (y (z.re, z.im) : ℂ) * Complex.I
  have hg : Differentiable ℂ g := fun z => by
    have e1 : HasFDerivAt (fun z : ℂ => (z.re, z.im)) (Complex.reCLM.prod Complex.imCLM) z := Complex.reCLM.hasFDerivAt.prodMk Complex.imCLM.hasFDerivAt
    have e2 := Complex.ofRealCLM.hasFDerivAt.comp z ((hx (z.re, z.im)).hasFDerivAt.comp z e1)
    have e3 := Complex.ofRealCLM.hasFDerivAt.comp z ((hy (z.re, z.im)).hasFDerivAt.comp z e1)
    have e4 : HasFDerivAt g _ z := e2.add (e3.mul_const Complex.I)
    refine (hasFDerivAt_of_restrictScalars (𝕜 := ℝ) (𝕜' := ℂ) (f := g) (f' := ContinuousLinearMap.toSpanSingleton ℂ ((ps x (z.re, z.im) : ℂ) + (ps y (z.re, z.im) : ℂ) * Complex.I)) e4 ?_).differentiableAt
    refine ContinuousLinearMap.ext fun w => ?_
    have hw : ∀ L : ℝ × ℝ →L[ℝ] ℝ, L (w.re, w.im) = w.re * L (1, 0) + w.im * L (0, 1) := fun L => by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]; simp
    have k1 := hw (fderiv ℝ x (z.re, z.im))
    have k2 := hw (fderiv ℝ y (z.re, z.im))
    have k3 := h1 (z.re, z.im)
    have k4 := h2 (z.re, z.im)
    simp only [ps, pt] at k3 k4
    rw [k4] at k1; rw [← k3] at k2
    change w • ((ps x (z.re, z.im) : ℂ) + (ps y (z.re, z.im) : ℂ) * Complex.I) = ((fderiv ℝ x (z.re, z.im) (w.re, w.im) : ℝ) : ℂ) + Complex.I • ((fderiv ℝ y (z.re, z.im) (w.re, w.im) : ℝ) : ℂ)
    rw [k1, k2]
    apply Complex.ext
    · simp; ring
    · simp; try ring
  obtain ⟨C₁, hC₁⟩ := bx
  obtain ⟨C₂, hC₂⟩ := by'
  have hb : Bornology.IsBounded (range g) := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := C₁ + C₂)).subset ?_
    rintro _ ⟨z, rfl⟩
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
    exact add_le_add (hC₁ _) (hC₂ _)
  have h3 : g ⟨p.1, p.2⟩ = g ⟨q.1, q.2⟩ := hg.apply_eq_apply_of_bounded hb _ _
  exact ⟨by simpa [g] using congrArg Complex.re h3, by simpa [g] using congrArg Complex.im h3⟩

/-- At a maximum the second derivatives are `≤ 0`. -/
theorem second_le (hf : ContDiff ℝ 2 f) {p v : ℝ × ℝ} (h : ∀ q, f q ≤ f p) : fderiv ℝ (fun q => fderiv ℝ f q v) p v ≤ 0 := by
  let g : ℝ → ℝ := fun r => f (p + r • v)
  have hl : ∀ r, HasDerivAt (fun r : ℝ => p + r • v) v r := fun r => by simpa using ((hasDerivAt_id r).smul_const v).const_add p
  have h1 : ∀ r, HasDerivAt g (fderiv ℝ f (p + r • v) v) r := fun r => (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (hl r)
  have h2 : deriv g = fun r => fderiv ℝ f (p + r • v) v := funext fun r => (h1 r).deriv
  have hd : Differentiable ℝ fun q => fderiv ℝ f q v := ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable (by simp)
  have h3 : HasDerivAt (deriv g) (fderiv ℝ (fun q => fderiv ℝ f q v) (p + (0 : ℝ) • v) v) 0 := by
    rw [h2]; exact (hd _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hl 0)
  rw [zero_smul, add_zero] at h3
  by_contra! hlt
  have hmax : ∀ r, g r ≤ g 0 := fun r => by simpa [g] using h (p + r • v)
  have h4 : IsLocalMax g 0 := Eventually.of_forall hmax
  have h5 : IsLocalMin g 0 := isLocalMin_of_deriv_deriv_pos (by rwa [h3.deriv]) h4.deriv_eq_zero (h1 0).continuousAt
  have h6 : g =ᶠ[𝓝 0] fun _ => g 0 := h5.mono fun r hr => le_antisymm (hmax r) hr
  have h7 : deriv g =ᶠ[𝓝 0] fun _ => 0 := h6.eventually_nhds.mono fun r hr => by rw [EventuallyEq.deriv_eq hr]; simp
  have h8 := h7.deriv_eq
  rw [h3.deriv] at h8
  simp at h8
  exact hlt.ne' h8

/-- **`Δf = c f` with `c > 0`** has no solution `≠ 0` with period `1` in `t` and limits `0` for `s → ±∞`: `f ≤ 0`. -/
theorem le_zero_of_laplace (hf : ContDiff ℝ 2 f) (h : Per f) {c : ℝ} (hc : 0 < c) (h1 : Tendsto f (comap Prod.fst atTop) (𝓝 0)) (h2 : Tendsto f (comap Prod.fst atBot) (𝓝 0))
    (he : ∀ p, ps (ps f) p + pt (pt f) p = c * f p) (p : ℝ × ℝ) : f p ≤ 0 := by
  by_contra! hp
  obtain ⟨a, ha⟩ := eventually_atTop.1 (eventually_comap.1 (h1.eventually (gt_mem_nhds hp)))
  obtain ⟨b, hb⟩ := eventually_atBot.1 (eventually_comap.1 (h2.eventually (gt_mem_nhds hp)))
  have hK := (isCompact_Icc (a := min b p.1) (b := max a p.1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  obtain ⟨t₀, ht₀, e₀⟩ := h.exists_mem p
  obtain ⟨q, -, hq⟩ := hK.exists_isMaxOn ⟨(p.1, t₀), ⟨⟨min_le_right _ _, le_max_right _ _⟩, ht₀⟩⟩ hf.continuous.continuousOn
  have hpq : f p ≤ f q := e₀.trans_le (hq ⟨⟨min_le_right _ _, le_max_right _ _⟩, ht₀⟩)
  have hmax : ∀ r, f r ≤ f q := fun r => by
    obtain ⟨t, ht, e⟩ := h.exists_mem r
    rcases le_total a r.1 with h3 | h3
    · exact (ha _ h3 r rfl).le.trans hpq
    rcases le_total r.1 b with h4 | h4
    · exact (hb _ h4 r rfl).le.trans hpq
    · exact e.trans_le (hq ⟨⟨(min_le_left _ _).trans h4, h3.trans (le_max_left _ _)⟩, ht⟩)
  have k1 := second_le hf (v := (1, 0)) hmax
  have k2 := second_le hf (v := (0, 1)) hmax
  have k3 := he q
  have k4 : 0 < c * f q := mul_pos hc (hp.trans_le hpq)
  simp only [ps, pt] at k3
  linarith

/-- The mixed derivatives are equal. -/
theorem ps_pt {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) : ps (pt f) p = pt (ps f) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 : ∀ v w : ℝ × ℝ, fderiv ℝ (fun q => fderiv ℝ f q v) p w = fderiv ℝ (fderiv ℝ f) p w v := fun v w => by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]; simp
  change fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (1, 0) = fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1)
  rw [h1, h1]
  exact (hf.isSymmSndFDerivAt (by simp)) _ _

/-- **The system `P_s = R_t - mR`, `R_s = -P_t - mP`** has no solution `≠ 0` with period `1` in `t` and limits `0` for `s → ±∞`. -/
theorem eq_zero_of_system (hP : ContDiff ℝ 2 P) (hR : ContDiff ℝ 2 R) (pP : Per P) (pR : Per R) (P1 : Tendsto P (comap Prod.fst atTop) (𝓝 0)) (P2 : Tendsto P (comap Prod.fst atBot) (𝓝 0))
    (R1 : Tendsto R (comap Prod.fst atTop) (𝓝 0)) (R2 : Tendsto R (comap Prod.fst atBot) (𝓝 0)) {m : ℝ} (e1 : ∀ p, ps P p = pt R p - m * R p) (e2 : ∀ p, ps R p = -pt P p - m * P p) (p : ℝ × ℝ) : P p = 0 ∧ R p = 0 := by
  have hdP : Differentiable ℝ P := hP.differentiable (by simp)
  have hdR : Differentiable ℝ R := hR.differentiable (by simp)
  rcases eq_or_ne m 0 with rfl | hm
  · have hb : ∀ {f : ℝ × ℝ → ℝ} {l : Filter (ℝ × ℝ)}, Tendsto f l (𝓝 0) → ∃ C, ∀ᶠ p in l, |f p| ≤ C := fun {f l} h =>
      ⟨1, (h.eventually (Metric.closedBall_mem_nhds 0 one_pos)).mono fun p hp => by simpa using hp⟩
    have h1 := eq_const_of_cr hdP hdR (fun p => by rw [e1]; ring) (fun p => by rw [e2]; ring) (pP.bounded hP.continuous (hb P1) (hb P2)) (pR.bounded hR.continuous (hb R1) (hb R2))
    have : NeBot (comap (Prod.fst : ℝ × ℝ → ℝ) atTop) := NeBot.comap_of_surj inferInstance Prod.fst_surjective
    exact ⟨tendsto_nhds_unique (tendsto_const_nhds.congr fun q => (h1 p q).1) P1, tendsto_nhds_unique (tendsto_const_nhds.congr fun q => (h1 p q).2) R1⟩
  · have hd1 : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ 2 f → ∀ v, Differentiable ℝ fun q => fderiv ℝ f q v := fun hf v => ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable (by simp)
    have hc : 0 < m ^ 2 := by positivity
    have lP : ∀ p, ps (ps P) p + pt (pt P) p = m ^ 2 * P p := fun p => by
      have a1 : ps (ps P) p = ps (pt R) p - m * ps R p := by
        have : (ps P) = fun q => pt R q - m * R q := funext e1
        rw [this]; simp only [ps, pt]
        rw [fderiv_fun_sub (hd1 hR _ p) ((hdR p).const_mul m), fderiv_const_mul (hdR p)]; simp
      have a2 : pt (ps R) p = -pt (pt P) p - m * pt P p := by
        have : (ps R) = fun q => -pt P q - m * P q := funext e2
        rw [this]; simp only [pt]
        rw [fderiv_fun_sub (hd1 hP _ p).fun_neg ((hdP p).const_mul m), fderiv_const_mul (hdP p), fderiv_fun_neg]; simp
      rw [a1, ps_pt hR.contDiffAt, a2, e2]; ring
    have lR : ∀ p, ps (ps R) p + pt (pt R) p = m ^ 2 * R p := fun p => by
      have a1 : ps (ps R) p = -ps (pt P) p - m * ps P p := by
        have : (ps R) = fun q => -pt P q - m * P q := funext e2
        rw [this]; simp only [ps, pt]
        rw [fderiv_fun_sub (hd1 hP _ p).fun_neg ((hdP p).const_mul m), fderiv_const_mul (hdP p), fderiv_fun_neg]; simp
      have a2 : pt (ps P) p = pt (pt R) p - m * pt R p := by
        have : (ps P) = fun q => pt R q - m * R q := funext e1
        rw [this]; simp only [ps, pt]
        rw [fderiv_fun_sub (hd1 hR _ p) ((hdR p).const_mul m), fderiv_const_mul (hdR p)]; simp
      rw [a1, ps_pt hP.contDiffAt, a2, e1]; ring
    have key : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ 2 f → Per f → Tendsto f (comap Prod.fst atTop) (𝓝 0) → Tendsto f (comap Prod.fst atBot) (𝓝 0) → (∀ p, ps (ps f) p + pt (pt f) p = m ^ 2 * f p) → f p = 0 := fun {f} k1 k2 k3 k4 k5 => by
      refine le_antisymm (le_zero_of_laplace k1 k2 hc k3 k4 k5 p) ?_
      have hn : ∀ v, (fun q => fderiv ℝ (fun q => -f q) q v) = fun q => -fderiv ℝ f q v := fun v => funext fun q => by rw [fderiv_fun_neg]; rfl
      have h3 := le_zero_of_laplace (f := fun q => -f q) k1.neg (fun s t => congrArg Neg.neg (k2 s t)) hc (by simpa using k3.neg) (by simpa using k4.neg) (fun q => by
        have := k5 q
        have hs : ps (fun q => -f q) = fun q => -ps f q := hn _
        have ht : pt (fun q => -f q) = fun q => -pt f q := hn _
        rw [hs, ht]
        change fderiv ℝ (fun q => -ps f q) q (1, 0) + fderiv ℝ (fun q => -pt f q) q (0, 1) = _
        simp only [ps, pt] at this ⊢
        rw [fderiv_fun_neg, fderiv_fun_neg, _root_.neg_apply, _root_.neg_apply]; linarith) p
      linarith
    exact ⟨key hP pP P1 P2 lP, key hR pR R1 R2 lR⟩

end SFT.StripMax
