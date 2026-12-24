import GWMemoir.NcAnyCompC1
import GWMemoir.AreaPoinc

/-!
# Primitives of a closed `2`-form near a periodic orbit

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §3.1: the integrals `∫_C u*ω` over punctured surfaces, `u`
asymptotic to periodic orbits. They are compared by a primitive of `ω` near the orbits which vanishes on the orbits. The forms
are read in a vector space `V` (`Q` is embedded in `V`).

* `relH ρ y σ = ρ(y) + σ (y - ρ(y))`: the segment from `ρ(y)` to `y`.
* `relLam ω ρ`: the `1`-form `η_y(v) = ∫₀¹ ω_{h(σ)}(∂_σ h, D_y h v) dσ`; `relLam_eq_zero`: it vanishes where `ρ(y) = y`.
* **`relLam_d`**: `dη = ω - ρ*ω` where `ω` is closed along the segments.
* **`exists_relative_prim`**: `ω` closed on an open set `O`, `A ⊂ O` compact, `ρ` smooth near `A`, `ρ = id` on `A`, `ρ*ω = 0`.
  Then there is a smooth `1`-form `λ` on `V` with `λ = 0` at the points of `A` and `dλ = ω` near `A`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory Metric
open scoped ContDiff
open GWMemoir GWMemoir.NcAny

noncomputable section

namespace SFT

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞)))

/-- The segment from `ρ(y)` to `y`. -/
def relH (ρ : V → V) (y : V) (σ : ℝ) : V := ρ y + σ • (y - ρ y)

/-- The derivative of `y ↦ h(y, σ)`. -/
def relDH (ρ : V → V) (y : V) (σ : ℝ) : V →L[ℝ] V := fderiv ℝ ρ y + σ • (ContinuousLinearMap.id ℝ V - fderiv ℝ ρ y)

/-- The integrand of `η`. -/
def relG (τ : V → V →L[ℝ] V →L[ℝ] ℝ) (ρ : V → V) (y : V) (σ : ℝ) : V →L[ℝ] ℝ :=
  (τ (relH ρ y σ) (y - ρ y)).comp (relDH ρ y σ)

/-- `η_y(v) = ∫₀¹ τ_{h(σ)}(∂_σ h, D_y h v) dσ`. -/
def relLam (τ : V → V →L[ℝ] V →L[ℝ] ℝ) (ρ : V → V) (y : V) : V →L[ℝ] ℝ := ∫ σ in (0 : ℝ)..1, relG τ ρ y σ

variable {τ : V → V →L[ℝ] V →L[ℝ] ℝ} {ρ : V → V}

theorem relLam_eq_zero {y : V} (h : ρ y = y) : relLam τ ρ y = 0 := by
  have : ∀ σ, relG τ ρ y σ = 0 := fun σ => by
    ext v; simp [relG, h]
  simp [relLam, this]

section Smooth

variable (hτ : ContDiff ℝ ∞ τ) (hρ : ContDiff ℝ ∞ ρ)

include hρ in
theorem contDiff_relH : ContDiff ℝ ∞ (uncurry (relH ρ)) := by
  have h1 : ContDiff ℝ ∞ fun p : V × ℝ => ρ p.1 := hρ.comp contDiff_fst
  exact h1.add (contDiff_snd.smul (contDiff_fst.sub h1))

include hρ in
theorem contDiff_relDH : ContDiff ℝ ∞ (uncurry (relDH ρ)) := by
  have h1 : ContDiff ℝ ∞ fun p : V × ℝ => fderiv ℝ ρ p.1 := (hρ.fderiv_right (m := ∞) (by simp)).comp contDiff_fst
  exact h1.add (contDiff_snd.smul (contDiff_const.sub h1))

include hτ hρ in
theorem contDiff_relG : ContDiff ℝ ∞ (uncurry (relG τ ρ)) := by
  have h1 : ContDiff ℝ ∞ fun p : V × ℝ => ρ p.1 := hρ.comp contDiff_fst
  exact ((hτ.comp (contDiff_relH hρ)).clm_apply (contDiff_fst.sub h1)).clm_comp (contDiff_relDH hρ)

include hτ hρ in
theorem contDiff_relLam [FiniteDimensional ℝ V] : ContDiff ℝ ∞ (relLam τ ρ) :=
  contDiff_integral01_infty (contDiff_relG hτ hρ)

include hρ in
theorem hasFDerivAt_relH (y : V) (σ : ℝ) : HasFDerivAt (fun y => relH ρ y σ) (relDH ρ y σ) y := by
  have h1 := (hρ.differentiable (by simp) y).hasFDerivAt
  exact h1.add (((hasFDerivAt_id y).sub h1).const_smul σ)

theorem hasDerivAt_relH (y : V) (σ : ℝ) : HasDerivAt (relH ρ y) (y - ρ y) σ := by
  have h := ((hasDerivAt_id σ).smul_const (y - ρ y)).const_add (ρ y)
  rw [one_smul] at h
  exact h

/-- The derivative of the integrand. -/
def relG' (τ : V → V →L[ℝ] V →L[ℝ] ℝ) (ρ : V → V) (y : V) (σ : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  fderiv ℝ (fun y => relG τ ρ y σ) y

include hτ hρ in
theorem relG'_apply (y : V) (σ : ℝ) (v w : V) : relG' τ ρ y σ v w =
    fderiv ℝ τ (relH ρ y σ) (relDH ρ y σ v) (y - ρ y) (relDH ρ y σ w) + τ (relH ρ y σ) (v - fderiv ℝ ρ y v) (relDH ρ y σ w) +
      (1 - σ) * τ (relH ρ y σ) (y - ρ y) (fderiv ℝ (fderiv ℝ ρ) y v w) := by
  have h1 := (hρ.differentiable (by simp) y).hasFDerivAt
  have h2 : HasFDerivAt (fun y => τ (relH ρ y σ)) ((fderiv ℝ τ (relH ρ y σ)).comp (relDH ρ y σ)) y :=
    (hτ.differentiable (by simp) _).hasFDerivAt.comp y (hasFDerivAt_relH hρ y σ)
  have h3' : HasFDerivAt (fun y => y - ρ y) (ContinuousLinearMap.id ℝ V - fderiv ℝ ρ y) y := (hasFDerivAt_id y).sub h1
  have h3 := h2.clm_apply h3'
  have h4 : HasFDerivAt (fderiv ℝ ρ) (fderiv ℝ (fderiv ℝ ρ) y) y :=
    ((hρ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y).hasFDerivAt
  have h5 : HasFDerivAt (fun y => relDH ρ y σ) ((1 - σ) • fderiv ℝ (fderiv ℝ ρ) y) y := by
    refine (h4.add (((hasFDerivAt_const (ContinuousLinearMap.id ℝ V) y).sub h4).const_smul σ)).congr_fderiv ?_
    rw [zero_sub, smul_neg, sub_smul, one_smul, sub_eq_add_neg]
  have h6 := h3.clm_comp h5
  have h7 : relG' τ ρ y σ = _ := h6.fderiv
  rw [h7]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
    smul_apply, _root_.sub_apply, map_smul, smul_eq_mul, ContinuousLinearMap.id_apply]
  ring

/-- **`dη = τ - ρ*τ`.** -/
theorem relLam_d [FiniteDimensional ℝ V] (hτ : ContDiff ℝ ∞ τ) (hρ : ContDiff ℝ ∞ ρ) (hanti : ∀ p a b, τ p a b = -τ p b a) {y : V}
    (hcl : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ a b c, fderiv ℝ τ (relH ρ y σ) a b c + fderiv ℝ τ (relH ρ y σ) b c a +
      fderiv ℝ τ (relH ρ y σ) c a b = 0) (v w : V) :
    fderiv ℝ (relLam τ ρ) y v w - fderiv ℝ (relLam τ ρ) y w v =
      τ y v w - τ (ρ y) (fderiv ℝ ρ y v) (fderiv ℝ ρ y w) := by
  have hG := contDiff_relG hτ hρ
  have hG' : Continuous (uncurry (relG' τ ρ)) := by
    have e : uncurry (relG' τ ρ) = fun p : V × ℝ => (fderiv ℝ (uncurry (relG τ ρ)) p).comp (ContinuousLinearMap.inl ℝ V ℝ) := by
      funext ⟨y, σ⟩
      have h1 : HasFDerivAt (uncurry (relG τ ρ)) (fderiv ℝ (uncurry (relG τ ρ)) (y, σ)) (y, σ) :=
        (hG.differentiable (by simp) _).hasFDerivAt
      have h2 : HasFDerivAt (fun y : V => (y, σ)) (ContinuousLinearMap.inl ℝ V ℝ) y := hasFDerivAt_prodMk_left y σ
      exact (h1.comp y h2).fderiv
    rw [e]
    exact (hG.continuous_fderiv (by simp)).clm_comp continuous_const
  have hdG : ∀ y σ, HasFDerivAt (fun y => relG τ ρ y σ) (relG' τ ρ y σ) y := fun y σ =>
    ((hG.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) y).hasFDerivAt
  have hc : ∀ y, Continuous (relG τ ρ y) := fun y => hG.continuous.comp (continuous_const.prodMk continuous_id)
  have hc' : ∀ y, Continuous (relG' τ ρ y) := fun y => hG'.comp (continuous_const.prodMk continuous_id)
  have hD : HasFDerivAt (relLam τ ρ) (∫ σ in (0 : ℝ)..1, relG' τ ρ y σ) y := by
    obtain ⟨B, hB⟩ := ((isCompact_closedBall y 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      hG'.continuousOn
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (bound := fun _ => B) (Metric.ball_mem_nhds y one_pos)
      (Eventually.of_forall fun x => (hc x).aestronglyMeasurable)
      ((hc y).intervalIntegrable 0 1) (hc' y).aestronglyMeasurable
      (ae_of_all _ fun t ht x hx => ?_) intervalIntegrable_const
      (ae_of_all _ fun t _ x _ => hdG x t)
    rw [uIoc_of_le zero_le_one] at ht
    exact hB (x, t) ⟨Metric.ball_subset_closedBall hx, ht.1.le, ht.2⟩
  have happ : ∀ a b : V, (∫ σ in (0 : ℝ)..1, relG' τ ρ y σ) a b = ∫ σ in (0 : ℝ)..1, relG' τ ρ y σ a b := fun a b => by
    rw [ContinuousLinearMap.intervalIntegral_apply ((hc' y).intervalIntegrable 0 1),
      ContinuousLinearMap.intervalIntegral_apply (((hc' y).clm_apply continuous_const).intervalIntegrable 0 1)]
  have hci : ∀ a b : V, IntervalIntegrable (fun σ => relG' τ ρ y σ a b) volume 0 1 := fun a b =>
    (((hc' y).clm_apply continuous_const).clm_apply continuous_const).intervalIntegrable 0 1
  rw [hD.fderiv, happ, happ, ← intervalIntegral.integral_sub (hci v w) (hci w v)]
  -- the integrand is the derivative of `τ_h(D h v, D h w)`
  have hsym : ∀ a b, fderiv ℝ (fderiv ℝ ρ) y a b = fderiv ℝ (fderiv ℝ ρ) y b a := fun a b =>
    ((hρ.contDiffAt (x := y)).isSymmSndFDerivAt (by simpa using two_le_infty)).eq a b
  have hanti' : ∀ p c a b, fderiv ℝ τ p c a b = -fderiv ℝ τ p c b a := fun p c a b =>
    areaPoinc_fderiv_antisymm (hτ.of_le (by simp)) hanti p c a b
  have hF : ∀ σ : ℝ, HasDerivAt (fun σ => τ (relH ρ y σ) (relDH ρ y σ v) (relDH ρ y σ w))
      (fderiv ℝ τ (relH ρ y σ) (y - ρ y) (relDH ρ y σ v) (relDH ρ y σ w) +
        τ (relH ρ y σ) (v - fderiv ℝ ρ y v) (relDH ρ y σ w) + τ (relH ρ y σ) (relDH ρ y σ v) (w - fderiv ℝ ρ y w)) σ := by
    intro σ
    have h1 : HasDerivAt (fun σ => τ (relH ρ y σ)) (fderiv ℝ τ (relH ρ y σ) (y - ρ y)) σ :=
      (hτ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt σ (hasDerivAt_relH y σ)
    have h2 : ∀ a, HasDerivAt (fun σ => relDH ρ y σ a) (a - fderiv ℝ ρ y a) σ := fun a => by
      have := ((hasDerivAt_id σ).smul_const (a - fderiv ℝ ρ y a)).const_add (fderiv ℝ ρ y a)
      simpa [relDH] using this
    have h3 := (h1.clm_apply (h2 v)).clm_apply (h2 w)
    simpa using h3
  have hint : ∀ σ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun σ => τ (relH ρ y σ) (relDH ρ y σ v) (relDH ρ y σ w))
      (relG' τ ρ y σ v w - relG' τ ρ y σ w v) σ := by
    intro σ hσ
    rw [uIcc_of_le zero_le_one] at hσ
    convert hF σ using 1
    rw [relG'_apply hτ hρ, relG'_apply hτ hρ, hsym w v]
    have e1 := hcl σ hσ (y - ρ y) (relDH ρ y σ v) (relDH ρ y σ w)
    have e2 := hanti' (relH ρ y σ) (relDH ρ y σ v) (y - ρ y) (relDH ρ y σ w)
    have e3 := hanti (relH ρ y σ) (relDH ρ y σ v) (w - fderiv ℝ ρ y w)
    linear_combination e2 - e1 - e3
  have hint' : IntervalIntegrable (fun σ => relG' τ ρ y σ v w - relG' τ ρ y σ w v) volume 0 1 := (hci v w).sub (hci w v)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hint hint']
  simp [relH, relDH]

end Smooth

/-- The exterior derivative of a smooth `1`-form, as an `AreaPrim`. -/
def primOf {l : V → V →L[ℝ] ℝ} (hl : ContDiff ℝ ∞ l) : AreaPrim V where
  om y := fderiv ℝ l y - (fderiv ℝ l y).flip
  lam := l
  lam' := fderiv ℝ l
  hasDeriv p := (hl.differentiable (by simp) p).hasFDerivAt
  cont_lam' := hl.continuous_fderiv (by simp)
  cont_om := (hl.continuous_fderiv (by simp)).sub
    ((ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).continuous.comp (hl.continuous_fderiv (by simp)))
  d_lam _ _ _ := rfl

theorem primOf_om {l : V → V →L[ℝ] ℝ} (hl : ContDiff ℝ ∞ l) (y a b : V) :
    (primOf hl).om y a b = fderiv ℝ l y a b - fderiv ℝ l y b a := rfl

theorem contDiff_primOf {l : V → V →L[ℝ] ℝ} (hl : ContDiff ℝ ∞ l) : ContDiff ℝ ∞ (primOf hl).om := by
  have h := hl.fderiv_right (m := ∞) (by simp)
  exact h.sub ((ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).contDiff.comp h)

/-- `d(dλ) = 0`. -/
theorem primOf_closed {l : V → V →L[ℝ] ℝ} (hl : ContDiff ℝ ∞ l) (y a b c : V) :
    fderiv ℝ (primOf hl).om y a b c + fderiv ℝ (primOf hl).om y b c a + fderiv ℝ (primOf hl).om y c a b = 0 := by
  have h := hl.fderiv_right (m := ∞) (by simp)
  have h1 : HasFDerivAt (fderiv ℝ l) (fderiv ℝ (fderiv ℝ l) y) y := (h.differentiable (by simp) y).hasFDerivAt
  have h2 : ∀ a b c, fderiv ℝ (primOf hl).om y a b c = fderiv ℝ (fderiv ℝ l) y a b c - fderiv ℝ (fderiv ℝ l) y a c b := by
    intro a b c
    have h3 : HasFDerivAt (primOf hl).om _ y :=
      h1.sub ((ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp y h1)
    rw [h3.fderiv]; rfl
  have hs : ∀ a b, fderiv ℝ (fderiv ℝ l) y a b = fderiv ℝ (fderiv ℝ l) y b a := fun a b =>
    ((hl.contDiffAt (x := y)).isSymmSndFDerivAt (by simpa using two_le_infty)).eq a b
  rw [h2, h2, h2, hs a b, hs b c, hs c a]
  ring

/-- **A primitive which vanishes on `A`**, for a closed form near a compact set `A` with a smooth retraction `ρ` of a
neighbourhood such that `ρ*τ = 0`. -/
theorem exists_relative_prim [FiniteDimensional ℝ V] {O : Set V} (hO : IsOpen O) (hτ : ContDiffOn ℝ ∞ τ O)
    (hanti : ∀ p ∈ O, ∀ a b, τ p a b = -τ p b a)
    (hcl : ∀ p ∈ O, ∀ a b c, fderiv ℝ τ p a b c + fderiv ℝ τ p b c a + fderiv ℝ τ p c a b = 0)
    {A U₀ : Set V} (hA : IsCompact A) (hAO : A ⊆ O) (hU₀ : IsOpen U₀) (hAU : A ⊆ U₀) (hρ : ContDiffOn ℝ ∞ ρ U₀)
    (hid : ∀ a ∈ A, ρ a = a) (h0 : ∀ y ∈ U₀, ∀ v w, τ (ρ y) (fderiv ℝ ρ y v) (fderiv ℝ ρ y w) = 0) :
    ∃ (l : V → V →L[ℝ] ℝ) (hl : ContDiff ℝ ∞ l) (U : Set V), IsOpen U ∧ A ⊆ U ∧ U ⊆ O ∧ (∀ a ∈ A, l a = 0) ∧
      ∀ y ∈ U, (primOf hl).om y = τ y := by
  -- cut-off functions
  have hcut : ∀ W : Set V, IsOpen W → A ⊆ W → ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ W ∧ ∀ᶠ y in 𝓝ˢ A, χ y = 1 := by
    intro W hW hAW
    obtain ⟨K, hK, hAK, hKW⟩ := exists_compact_between hA hW hAW
    obtain ⟨K', hK', hKK', hKW'⟩ := exists_compact_between hK hW hKW
    obtain ⟨χ, h1, h2, h3⟩ := exists_contMDiff_support_eq_eq_one_iff (modelWithCornersSelf ℝ V) (n := ⊤) isOpen_interior
      hK.isClosed hKK'
    refine ⟨χ, h1.contDiff, ?_, ?_⟩
    · exact (closure_minimal (h3.1.subset.trans interior_subset) hK'.isClosed).trans hKW'
    · exact mem_of_superset (isOpen_interior.mem_nhdsSet.2 hAK) fun y hy => (h3.2 y).1 (interior_subset hy)
  have hsm : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : V → G) (W : Set V) (χ : V → ℝ), IsOpen W → ContDiffOn ℝ ∞ f W →
      ContDiff ℝ ∞ χ → tsupport χ ⊆ W → ContDiff ℝ ∞ fun y => χ y • f y := by
    intro G _ _ f W χ hW hf hχ hs
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ tsupport χ
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hW.mem_nhds (hs hy)))
    · refine contDiffAt_const (c := (0 : G)) |>.congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      rw [hz]; exact zero_smul ℝ _
  obtain ⟨χ₁, a1, a2, a3⟩ := hcut O hO hAO
  obtain ⟨χ₂, b1, b2, b3⟩ := hcut U₀ hU₀ hAU
  set ω₁ : V → V →L[ℝ] V →L[ℝ] ℝ := fun y => χ₁ y • τ y with hω₁
  set ρ₁ : V → V := fun y => χ₂ y • ρ y with hρ₁
  have hω₁s : ContDiff ℝ ∞ ω₁ := hsm τ O χ₁ hO hτ a1 a2
  have hρ₁s : ContDiff ℝ ∞ ρ₁ := hsm ρ U₀ χ₂ hU₀ hρ b1 b2
  have hanti₁ : ∀ p a b, ω₁ p a b = -ω₁ p b a := fun p a b => by
    by_cases hp : p ∈ O
    · simp only [hω₁, smul_apply, smul_eq_mul, hanti p hp a b]; ring
    · have : χ₁ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (a2 h)
      simp [hω₁, this]
  -- the set where `χ₁ = 1`
  obtain ⟨O₁, hO₁, hAO₁, hO₁'⟩ := mem_nhdsSet_iff_exists.1 (a3.and (hO.mem_nhdsSet.2 hAO))
  obtain ⟨U₁, hU₁, hAU₁, hU₁'⟩ := mem_nhdsSet_iff_exists.1 (b3.and (hU₀.mem_nhdsSet.2 hAU))
  have hτe : ∀ p ∈ O₁, ω₁ =ᶠ[𝓝 p] τ := fun p hp => by
    filter_upwards [hO₁.mem_nhds hp] with z hz
    simp only [hω₁, (hO₁' hz).1, one_smul]
  have hρe : ∀ p ∈ U₁, ρ₁ =ᶠ[𝓝 p] ρ := fun p hp => by
    filter_upwards [hU₁.mem_nhds hp] with z hz
    simp only [hρ₁, (hU₁' hz).1, one_smul]
  -- the segments stay in `O₁`
  have hseg : ∀ a ∈ A, ∀ᶠ y in 𝓝 a, ∀ σ ∈ Icc (0 : ℝ) 1, relH ρ₁ y σ ∈ O₁ := by
    intro a ha
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun σ _ => ?_
    refine ((contDiff_relH hρ₁s).continuous.continuousAt (x := (a, σ))).eventually (hO₁.mem_nhds ?_)
    have : ρ₁ a = a := by rw [(hρe a (hAU₁ ha)).self_of_nhds, hid a ha]
    simpa [relH, this] using hAO₁ ha
  obtain ⟨U₂, hU₂, hAU₂, hU₂'⟩ := mem_nhdsSet_iff_exists.1 (eventually_nhdsSet_iff_forall.2 hseg)
  have hl := contDiff_relLam hω₁s hρ₁s
  refine ⟨relLam ω₁ ρ₁, hl, U₂ ∩ U₁, hU₂.inter hU₁, fun a ha => ⟨hAU₂ ha, hAU₁ ha⟩, fun y hy => ?_, fun a ha => ?_, fun y hy => ?_⟩
  · have := hU₂' hy.1 1 ⟨zero_le_one, le_rfl⟩
    simp only [relH, one_smul, add_sub_cancel] at this
    exact (hO₁' this).2
  · exact relLam_eq_zero (by rw [(hρe a (hAU₁ ha)).self_of_nhds, hid a ha])
  · ext v w
    have hy1 := hU₂' hy.1 1 ⟨zero_le_one, le_rfl⟩
    have hy0 := hU₂' hy.1 0 ⟨le_rfl, zero_le_one⟩
    simp only [relH, one_smul, add_sub_cancel, zero_smul, add_zero] at hy1 hy0
    rw [primOf_om, relLam_d hω₁s hρ₁s hanti₁ (fun σ hσ a b c => ?_)]
    · rw [(hτe _ hy1).self_of_nhds, (hτe _ hy0).self_of_nhds, (hρe y hy.2).fderiv_eq, (hρe y hy.2).self_of_nhds,
        h0 y (hU₁' hy.2).2, sub_zero]
    · have h := hU₂' hy.1 σ hσ
      rw [(hτe _ h).fderiv_eq]
      exact hcl _ (hO₁' h).2 a b c

end SFT
