import GWMemoir.General.GenusLocal

/-!
# The second cohomology and Poincaré duality for a closed surface

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §1.1 and §2.1: the genus of the domain components.  The first cohomology of a closed
connected surface carries the non-degenerate alternating form `([α], [β]) ↦ ∫ α ∧ β`; its dimension
`2g` is therefore even.

## Main results

* `exists_functional`: a linear functional on the `2`-forms which vanishes on the exact ones is
  `σ ↦ ∫ c σ` for a locally constant function `c`.
* **`exact_of_integral₂_eq_zero`**: a `2`-form with integral `0` over every component is exact.
* **`exists_smooth_representative`**: every closed `1`-form, given by arbitrary local primitives, has
  a smooth representative in its class.
* **`exact_of_pairing_eq_zero`** (Poincaré duality): a closed `1`-form `α` with `∫ α ∧ β = 0` for all
  closed `β` is exact.
* `even_finrank_of_alternating`: the dimension of a space with a non-degenerate alternating form.
* `cutPairing`: the form `∫_W α ∧ β` for an open and closed set `W`.
* **`two_mul_genusOf`**: the first Betti number of a component is even, `b₁(C) = 2 g(C)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. Locally constant functions and the integral -/

lemma contMDiff_of_locallyConstant {c : X.S → ℝ} (hc : IsLocallyConstant c) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ c := fun z =>
  (contMDiffAt_const (c := c z)).congr_of_eventuallyEq ((IsLocallyConstant.iff_eventually_eq c).1 hc z)

lemma integral₂_congr {σ τ : closedTwoForms E2 X.S} (h : ∀ z, σ.1 z = τ.1 z) :
    integral₂ σ = integral₂ τ := congrArg integral₂ (Subtype.ext (funext h))

lemma mulForm_sum {ι : Type*} (s : Finset ι) {χ : ι → X.S → ℝ}
    (hχ : ∀ i, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (χ i)) (h1 : ∀ z, ∑ i ∈ s, χ i z = 1)
    (σ : closedTwoForms E2 X.S) : σ = ∑ i ∈ s, mulForm (χ i) (hχ i) σ := by
  refine Subtype.ext (funext fun z => ?_)
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  simp only [mulForm_coe]
  rw [← Finset.sum_smul, h1, one_smul]

lemma suppIn_mulForm {χ : X.S → ℝ} (hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ) {D : Set X.S}
    (h : tsupport χ ⊆ D) (σ : closedTwoForms E2 X.S) : SuppIn D (mulForm χ hχ σ) :=
  ⟨tsupport χ, isClosed_tsupport χ, h, fun z hz => by
    change χ z • σ.1 z = 0
    rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]⟩

/-- **Functionals on the second cohomology**: a functional which vanishes on the exact forms is
`σ ↦ ∫ c σ` with a locally constant function `c`. -/
theorem exists_functional (l : closedTwoForms E2 X.S →ₗ[ℝ] ℝ)
    (hl : ∀ θ ∈ exactTwoForms E2 X.S, l θ = 0) :
    ∃ (c : X.S → ℝ) (hc : IsLocallyConstant c),
      ∀ σ, l σ = integral₂ (mulForm c (contMDiff_of_locallyConstant hc) σ) := by
  choose D hD hxD _ τ' hex using fun x : X.S => exists_local_exact x isOpen_univ (mem_univ x)
  choose τ hτ hτ0 using τ'
  let c : X.S → ℝ := fun x => l (τ x) / integral₂ (τ x)
  have h1 : ∀ x, ∀ σ : closedTwoForms E2 X.S, SuppIn (D x) σ → l σ = c x * integral₂ σ := by
    intro x σ hσ
    have h2 : SuppIn (D x) (σ - (integral₂ σ / integral₂ (τ x)) • τ x) := by
      obtain ⟨K, hK, hKD, h0⟩ := hσ
      obtain ⟨K', hK', hKD', h0'⟩ := hτ x
      refine ⟨K ∪ K', hK.union hK', union_subset hKD hKD', fun z hz => ?_⟩
      change σ.1 z - (integral₂ σ / integral₂ (τ x)) • (τ x).1 z = 0
      rw [h0 z fun h => hz (Or.inl h), h0' z fun h => hz (Or.inr h), smul_zero, sub_zero]
    obtain ⟨lam, h3, -⟩ := hex x _ h2 (by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (hτ0 x), sub_self])
    have h4 := hl _ ⟨lam, h3⟩
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h4
    rw [h4]; simp only [c]; ring
  have hc : IsLocallyConstant c := (IsLocallyConstant.iff_eventually_eq c).2 fun x => by
    filter_upwards [(hD x).mem_nhds (hxD x)] with y hy
    obtain ⟨D', -, -, hD', ⟨σ, hσ, hσ0⟩, -⟩ := exists_local_exact y ((hD x).inter (hD y)) ⟨hy, hxD y⟩
    have h2 := h1 x σ (hσ.mono (hD'.trans inter_subset_left))
    have h3 := h1 y σ (hσ.mono (hD'.trans inter_subset_right))
    exact mul_right_cancel₀ hσ0 (h3.symm.trans h2)
  refine ⟨c, hc, fun σ => ?_⟩
  -- a partition of unity subordinate to discs on which `c` is constant
  obtain ⟨χ, s, hχ, hχD, hχ1⟩ := exists_partition X
    (O := fun x => D x ∩ c ⁻¹' {c x}) (fun x => (hD x).inter (hc.isOpen_fiber _)) fun x => ⟨hxD x, rfl⟩
  conv_lhs => rw [mulForm_sum s hχ hχ1 σ]
  conv_rhs => rw [mulForm_sum s hχ hχ1 (mulForm c (contMDiff_of_locallyConstant hc) σ)]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1 i _ (suppIn_mulForm (hχ i) ((hχD i).trans inter_subset_left) σ), ← smul_eq_mul,
    ← map_smul]
  refine integral₂_congr fun z => ?_
  change c i • χ i z • σ.1 z = χ i z • c z • σ.1 z
  by_cases hz : z ∈ tsupport (χ i)
  · have h2 : c z = c i := (hχD i hz).2
    rw [h2, smul_comm]
  · rw [image_eq_zero_of_notMem_tsupport hz, zero_smul, zero_smul, smul_zero]

/-- **The second cohomology of a closed surface**: a `2`-form `σ` with `∫ c σ = 0` for all locally
constant `c`, that is with integral `0` over every component, is exact. -/
theorem exact_of_integral₂_eq_zero (σ : closedTwoForms E2 X.S)
    (h : ∀ (c : X.S → ℝ) (hc : IsLocallyConstant c),
      integral₂ (mulForm c (contMDiff_of_locallyConstant hc) σ) = 0) :
    ∃ lam, IsPrimitive lam σ.1 := by
  have h1 : (exactTwoForms E2 X.S).mkQ σ = 0 := by
    have hfree : Module.Free ℝ (closedTwoForms E2 X.S ⧸ exactTwoForms E2 X.S) :=
      Module.Free.of_divisionRing ℝ _
    have hproj : Module.Projective ℝ (closedTwoForms E2 X.S ⧸ exactTwoForms E2 X.S) :=
      Module.Projective.of_free
    refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun f => ?_
    obtain ⟨c, hc, h2⟩ := exists_functional (f.comp (exactTwoForms E2 X.S).mkQ) fun θ hθ => by
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hθ, map_zero]
    exact (h2 σ).trans (h c hc)
  exact (Submodule.Quotient.mk_eq_zero _).1 h1

/-! ## 2. Smooth representatives -/

/-- Around every point there is an open set on which `F_p` differs from the other local primitives
by locally constant functions. -/
lemma exists_open_cocycle {F : X.S → X.S → ℝ} (hF : P1utCo F) (p : X.S) :
    ∃ O : Set X.S, IsOpen O ∧ p ∈ O ∧ ∀ z ∈ O, ∀ᶠ w in 𝓝 z, F p w - F z w = F p z - F z z := by
  obtain ⟨O, h1, h2, h3⟩ := _root_.mem_nhds_iff.1 (hF p)
  exact ⟨O, h2, h3, fun z hz => h1 hz⟩

/-- **Smooth representatives**: a closed `1`-form given by arbitrary local primitives differs from a
smooth one by an exact form. -/
theorem exists_smooth_representative {F : X.S → X.S → ℝ} (hF : P1utCo F) :
    ∃ F', SmoothCocycle F' ∧ ∃ u : X.S → ℝ, ∀ p z, F' p z = F p z - u z := by
  choose O hO hpO hOF using exists_open_cocycle hF
  obtain ⟨χ, s, hχ, hχO, hχ1⟩ := exists_partition X hO hpO
  let u : X.S → ℝ := fun z => ∑ i ∈ s, χ i z * F i z
  have e : ∀ p z, F p z - u z = ∑ i ∈ s, χ i z * (F p z - F i z) := fun p z => by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hχ1, one_mul, u]
  refine ⟨fun p z => F p z - u z, ⟨fun p => ?_, fun p => ?_⟩, u, fun _ _ => rfl⟩
  · filter_upwards [hF p] with z hz
    filter_upwards [hz] with w hw
    linear_combination hw
  · have h1 : (fun z => F p z - u z) = fun z => ∑ i ∈ s, χ i z * (F p z - F i z) := funext (e p)
    rw [h1]
    refine contMDiffAt_finsetSum fun i _ => ?_
    by_cases hp : p ∈ tsupport (χ i)
    · have h2 : (fun z => χ i z * (F p z - F i z)) =ᶠ[𝓝 p] fun z => χ i z * (F p p - F i p) := by
        filter_upwards [hOF i p (hχO i hp)] with w hw
        have : F p w - F i w = F p p - F i p := by linarith
        rw [this]
      exact ((hχ i p).mul contMDiffAt_const).congr_of_eventuallyEq h2
    · have h2 : (fun z => χ i z * (F p z - F i z)) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport (χ i)).isOpen_compl.mem_nhds hp] with w hw
        rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
      exact contMDiffAt_const.congr_of_eventuallyEq h2

/-! ## 3. Poincaré duality -/

/-- `∫ α ∧ λ`. -/
def pairForms (α lam : X.S → E2 →L[ℝ] ℝ) : ℝ := X.surfaceIntegral fun z => wedge (α z) (lam z)

lemma pairForms_eq {α lam : X.S → E2 →L[ℝ] ℝ} (hα : ∀ x, OneSmoothAt α x)
    (hl : ∀ x, OneSmoothAt lam x) : pairForms α lam = integral₂ (wedgeForm α lam hα hl) := rfl

lemma pairForms_add_right {α lam mu : X.S → E2 →L[ℝ] ℝ} (hα : ∀ x, OneSmoothAt α x)
    (hl : ∀ x, OneSmoothAt lam x) (hm : ∀ x, OneSmoothAt mu x) :
    pairForms α (fun z => lam z + mu z) = pairForms α lam + pairForms α mu := by
  rw [pairForms_eq hα hl, pairForms_eq hα hm, ← map_add,
    pairForms_eq hα (fun x => (hl x).add (hm x))]
  refine integral₂_congr fun z => ?_
  ext v w
  change wedge _ _ v w = wedge _ _ v w + wedge _ _ v w
  simp only [wedge_apply, _root_.add_apply]; ring

lemma pairForms_smul_right {α lam : X.S → E2 →L[ℝ] ℝ} (hα : ∀ x, OneSmoothAt α x)
    (hl : ∀ x, OneSmoothAt lam x) (c : ℝ) :
    pairForms α (fun z => c • lam z) = c * pairForms α lam := by
  rw [pairForms_eq hα hl, ← smul_eq_mul, ← map_smul,
    pairForms_eq hα (fun x => (hl x).smul_fun (f := fun _ => c) contMDiffAt_const)]
  refine integral₂_congr fun z => ?_
  ext v w
  change wedge _ _ v w = c * wedge _ _ v w
  simp only [wedge_apply, _root_.smul_apply, smul_eq_mul]; ring

lemma pairForms_swap {α lam : X.S → E2 →L[ℝ] ℝ} (hα : ∀ x, OneSmoothAt α x)
    (hl : ∀ x, OneSmoothAt lam x) : pairForms lam α = -pairForms α lam := by
  rw [pairForms_eq hα hl, pairForms_eq hl hα, ← map_neg]
  refine integral₂_congr fun z => ?_
  ext v w
  change wedge _ _ v w = -wedge _ _ v w
  simp only [wedge_apply]; ring

/-- `∫ dh ∧ λ = - ∫ h dλ`. -/
lemma pairForms_differential {h : X.S → ℝ} (hh : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ h)
    {lam : X.S → E2 →L[ℝ] ℝ} {θ : closedTwoForms E2 X.S} (hl : IsPrimitive lam θ.1) :
    pairForms (differential h) lam = -integral₂ (mulForm h hh θ) := by
  have hl' := isPrimitive_iff.1 hl
  have h1 : IsPrimitive (fun z => h z • lam z)
      (wedgeForm (differential h) lam (fun x => (primAt_differential (hh x)).smooth)
        (fun x => (hl' x).smooth) + mulForm h hh θ).1 :=
    isPrimitive_iff.2 fun x => (hl' x).smul_fun (hh x)
  have h2 := integral₂_eq_zero h1
  rw [map_add] at h2
  rw [pairForms_eq (fun x => (primAt_differential (hh x)).smooth) fun x => (hl' x).smooth]
  linarith

/-- **Poincaré duality**: a closed `1`-form `α` with `∫ α ∧ β = 0` for all closed `1`-forms `β` is
exact. -/
theorem exact_of_pairing_eq_zero {F : X.S → X.S → ℝ} (hF : SmoothCocycle F)
    (h : ∀ lam : X.S → E2 →L[ℝ] ℝ, (∀ z, PrimAt lam (fun _ => 0) z) → pairForms (formOf F) lam = 0) :
    ∃ G : X.S → ℝ, P1utLift F id G := by
  have hα : ∀ x, OneSmoothAt (formOf F) x := hF.oneSmoothAt
  -- the functional `dλ ↦ ∫ α ∧ λ`, extended to all `2`-forms
  have hwell : ∀ {lam mu : X.S → E2 →L[ℝ] ℝ} {θ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ}, IsPrimitive lam θ →
      IsPrimitive mu θ → pairForms (formOf F) lam = pairForms (formOf F) mu := by
    intro lam mu θ hl hm
    have h1 := isPrimitive_iff.1 (hl.add (hm.smul (-1)))
    have h2 := h (lam + (-1 : ℝ) • mu) fun z => (h1 z).congr (EventuallyEq.refl _ _) (by
      change 0 = θ z + (-1 : ℝ) • θ z
      rw [neg_one_smul, add_neg_cancel])
    have hls := fun x => (isPrimitive_iff.1 hl x).smooth
    have hms := fun x => (isPrimitive_iff.1 hm x).smooth
    have h3 := pairForms_add_right hα hls (fun x => (hms x).smul_fun (f := fun _ => (-1 : ℝ))
      contMDiffAt_const)
    rw [pairForms_smul_right hα hms] at h3
    have h4 : pairForms (formOf F) (fun z => lam z + (-1 : ℝ) • mu z) = 0 := h2
    linarith
  choose L hL using fun θ : exactTwoForms E2 X.S => θ.2
  let f₀ : exactTwoForms E2 X.S →ₗ[ℝ] ℝ :=
    { toFun := fun θ => pairForms (formOf F) (L θ)
      map_add' := fun θ τ => by
        rw [← pairForms_add_right hα (fun x => (isPrimitive_iff.1 (hL θ) x).smooth)
          fun x => (isPrimitive_iff.1 (hL τ) x).smooth]
        exact hwell (hL (θ + τ)) ((hL θ).add (hL τ))
      map_smul' := fun c θ => by
        refine Eq.trans ?_ (pairForms_smul_right hα
          (fun x => (isPrimitive_iff.1 (hL θ) x).smooth) c)
        exact hwell (hL (c • θ)) ((hL θ).smul c) }
  obtain ⟨g, hg⟩ := f₀.exists_extend
  have hg1 : ∀ (θ : closedTwoForms E2 X.S) (lam : X.S → E2 →L[ℝ] ℝ), IsPrimitive lam θ.1 →
      g θ = pairForms (formOf F) lam := fun θ lam hl => by
    have h1 := congrArg (fun k : exactTwoForms E2 X.S →ₗ[ℝ] ℝ => k ⟨θ, ⟨lam, hl⟩⟩) hg
    exact h1.trans (hwell (hL _) hl)
  -- small discs with a global function `h_p` which is a primitive of `α` there
  have hdisc : ∀ p : X.S, ∃ (D : Set X.S) (k : X.S → ℝ), IsOpen D ∧ p ∈ D ∧
      ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ k ∧ (∀ z ∈ D, ∀ᶠ w in 𝓝 z, k w - F z w = k z - F z z) ∧
      ∃ c : ℝ, ∀ (σ : closedTwoForms E2 X.S), SuppIn D σ → ∀ hk : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ k,
        g σ = -integral₂ (mulForm k hk σ) + c * integral₂ σ := by
    intro p
    obtain ⟨O₁, hO₁, hpO₁, hOF⟩ := exists_open_cocycle hF.cocycle p
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (F p) p := hF.smooth p
    -- `F_p` is smooth on `O₁`
    have hsm : ∀ z ∈ O₁, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (F p) z := fun z hz => by
      refine ((hF.smooth z).add (contMDiffAt_const (c := F p z - F z z))).congr_of_eventuallyEq ?_
      filter_upwards [hOF z hz] with w hw
      change F p w = F z w + (F p z - F z z)
      linarith
    obtain ⟨K, hKn, hKc, hKO⟩ := exists_mem_nhds_isClosed_subset (hO₁.mem_nhds hpO₁)
    obtain ⟨θ, hθ, hθ1, hθO, -⟩ := p1na_exists_cutoff X hKc hO₁ hKO
    let k : X.S → ℝ := fun z => θ z * F p z
    have hk : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ k := fun z => by
      by_cases hz : z ∈ tsupport θ
      · exact (hθ z).mul (hsm z (hθO hz))
      · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hz] with w hw
        simp only [k, image_eq_zero_of_notMem_tsupport hw, zero_mul]
    obtain ⟨D, hD, hpD, hDK, ⟨τ, hτ, hτ0⟩, hex⟩ := exists_local_exact p isOpen_interior
      (mem_interior_iff_mem_nhds.2 hKn)
    have hkF : ∀ z ∈ D, ∀ᶠ w in 𝓝 z, k w - F z w = k z - F z z := fun z hz => by
      have hzK := interior_subset (hDK hz)
      filter_upwards [hθ1 z hzK, hOF z (hKO hzK)] with w h2 h3
      simp only [k, h2, (hθ1 z hzK).self_of_nhds, one_mul, h3]
    have hdk : ∀ z ∈ D, differential k z = formOf F z := fun z hz => differential_eq_of_sub (hkF z hz)
    refine ⟨D, k, hD, hpD, hk, hkF, (g τ + integral₂ (mulForm k hk τ)) / integral₂ τ,
      fun σ hσ _ => ?_⟩
    have h2 : SuppIn D (integral₂ τ • σ - integral₂ σ • τ) := by
      obtain ⟨K, hK, hKD, h0⟩ := hσ
      obtain ⟨K', hK', hKD', h0'⟩ := hτ
      refine ⟨K ∪ K', hK.union hK', union_subset hKD hKD', fun z hz => ?_⟩
      change integral₂ τ • σ.1 z - integral₂ σ • τ.1 z = 0
      rw [h0 z fun h => hz (Or.inl h), h0' z fun h => hz (Or.inr h), smul_zero, smul_zero, sub_zero]
    obtain ⟨lam, h3, h4⟩ := hex _ h2 (by
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring)
    have h5 := hg1 _ lam h3
    have h6 : pairForms (formOf F) lam = pairForms (differential k) lam := by
      refine congrArg X.surfaceIntegral (funext fun z => ?_)
      by_cases hz : z ∈ D
      · rw [hdk z hz]
      · rw [h4 z hz]; ext v w; simp
    have h7 : mulForm k hk (integral₂ τ • σ - integral₂ σ • τ) =
        integral₂ τ • mulForm k hk σ - integral₂ σ • mulForm k hk τ :=
      Subtype.ext (funext fun z => by
        change k z • (integral₂ τ • σ.1 z - integral₂ σ • τ.1 z) =
          integral₂ τ • k z • σ.1 z - integral₂ σ • k z • τ.1 z
        rw [smul_sub, smul_comm (k z), smul_comm (k z)])
    rw [h6, pairForms_differential hk h3, h7] at h5
    simp only [map_sub, map_smul, smul_eq_mul] at h5
    field_simp
    linarith
  choose D k hD hpD hk hkF c hc using hdisc
  have hover : ∀ p, ∀ q ∈ D p, k p q - c p = k q q - c q := by
    intro p q hq
    have h1 : ∀ᶠ w in 𝓝 q, k p w - k q w = k p q - k q q := by
      filter_upwards [hkF p q hq, hkF q q (hpD q)] with w h2 h3
      linarith
    obtain ⟨O, hO1, hO2, hO3⟩ := _root_.mem_nhds_iff.1 h1
    obtain ⟨D', -, -, hD', ⟨σ, hσ, hσ0⟩, -⟩ := exists_local_exact q
      (((hD p).inter (hD q)).inter hO2) ⟨⟨hq, hpD q⟩, hO3⟩
    have h2 := hc p σ (hσ.mono (hD'.trans (inter_subset_left.trans inter_subset_left))) (hk p)
    have h3 := hc q σ (hσ.mono (hD'.trans (inter_subset_left.trans inter_subset_right))) (hk q)
    have h4 : mulForm (k p) (hk p) σ - mulForm (k q) (hk q) σ = (k p q - k q q) • σ :=
      Subtype.ext (funext fun z => by
        change k p z • σ.1 z - k q z • σ.1 z = (k p q - k q q) • σ.1 z
        obtain ⟨K, -, hKD, h0⟩ := hσ
        by_cases hz : z ∈ K
        · rw [← sub_smul, hO1 (hD' (hKD hz)).2]
        · rw [h0 z hz, smul_zero, smul_zero, smul_zero, sub_zero])
    have h5 := congrArg integral₂ h4
    rw [map_sub, map_smul, smul_eq_mul] at h5
    have h6 : ((k p q - k q q) - (c p - c q)) * integral₂ σ = 0 := by linarith
    have h7 := (mul_eq_zero.1 h6).resolve_right hσ0
    linarith
  refine ⟨fun q => k q q - c q, fun p => ?_⟩
  filter_upwards [(hD p).mem_nhds (hpD p), hkF p p (hpD p)] with q hq h1
  change k q q - c q - F p q = k p p - c p - F p p
  rw [← hover p q hq]
  linarith

/-! ## 4. The dimension is even -/

/-- **The dimension of a space with a non-degenerate alternating form is even.**  The form is given
on a space `V` which maps onto `H` with the radical as kernel. -/
theorem even_finrank_of_alternating {V H : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup H]
    [Module ℝ H] [FiniteDimensional ℝ H] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (π : V →ₗ[ℝ] H)
    (hπ : Surjective π) (halt : ∀ v, B v v = 0) (hker : ∀ v, (∀ w, B v w = 0) ↔ π v = 0) :
    Even (finrank ℝ H) := by
  have hskew : ∀ v w, B v w = -B w v := fun v w => by
    have h1 := halt (v + w)
    simp only [map_add, LinearMap.add_apply, halt] at h1
    linarith
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  let b := finBasis ℝ H
  choose v hv using fun i => hπ (b i)
  let A : Matrix (Fin (finrank ℝ H)) (Fin (finrank ℝ H)) ℝ := Matrix.of fun i j => B (v i) (v j)
  have hA : A.transpose = -A := by ext i j; exact hskew _ _
  have hdet : A.det = 0 := by
    have h1 : A.det = (-1) ^ finrank ℝ H * A.det := by
      conv_lhs => rw [← Matrix.det_transpose, hA, Matrix.det_neg, Fintype.card_fin]
    rw [hodd.neg_one_pow] at h1
    linarith
  obtain ⟨c, hc, h0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  let z := ∑ i, c i • v i
  have h1 : ∀ j, B z (v j) = 0 := fun j => by
    have h2 := congrFun h0 j
    simp only [z, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact h2
  have h2 : ∀ w, B z w = 0 := fun w => by
    let w' := ∑ j, b.repr (π w) j • v j
    have h3 : π (w - w') = 0 := by
      rw [map_sub, map_sum]
      simp only [map_smul, hv, b.sum_repr, sub_self]
    have h4 : B z (w - w') = 0 := by rw [hskew, (hker _).2 h3, neg_zero]
    have h5 : B z w' = 0 := by
      simp only [w', map_sum, map_smul, h1, smul_zero, Finset.sum_const_zero]
    rw [map_sub, h5, sub_zero] at h4
    exact h4
  have h3 := (hker z).1 h2
  have h4 : ∑ i, c i • b i = 0 := by
    rw [← h3, map_sum]; simp only [map_smul, hv]
  exact hc (funext fun i => Fintype.linearIndependent_iff.1 b.linearIndependent c h4 i)

variable (X) in
/-- The smooth closed `1`-forms, given by local primitives. -/
def smoothCocycles : Submodule ℝ (cocycles X.S) where
  carrier := {F | SmoothCocycle F.1}
  zero_mem' := ⟨(0 : cocycles X.S).2, fun _ => contMDiffAt_const⟩
  add_mem' := fun {F G} hF hG => ⟨(F + G).2, fun p => (hF.2 p).add (hG.2 p)⟩
  smul_mem' := fun c F hF => ⟨(c • F).2, fun p => contMDiffAt_const.mul (hF.2 p)⟩

lemma formOf_add {F G : X.S → X.S → ℝ} (hF : SmoothCocycle F) (hG : SmoothCocycle G) (p : X.S) :
    formOf (F + G) p = formOf F p + formOf G p :=
  ((((hF.2 p).mdifferentiableAt (by simp)).hasMFDerivAt).add
    ((hG.2 p).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv

lemma formOf_smul {F : X.S → X.S → ℝ} (hF : SmoothCocycle F) (c : ℝ) (p : X.S) :
    formOf (c • F) p = c • formOf F p :=
  ((((hF.2 p).mdifferentiableAt (by simp)).hasMFDerivAt).const_smul c).mfderiv

lemma locallyConstant_indicator {W : Set X.S} (hW : IsClopen W) :
    IsLocallyConstant (W.indicator fun _ => (1 : ℝ)) := (IsLocallyConstant.iff_eventually_eq _).2
  fun z => by
    by_cases hz : z ∈ W
    · filter_upwards [hW.isOpen.mem_nhds hz] with w hw
      rw [indicator_of_mem hw, indicator_of_mem hz]
    · filter_upwards [hW.isClosed.isOpen_compl.mem_nhds hz] with w hw
      rw [indicator_of_notMem hw, indicator_of_notMem hz]

/-- The part of a closed form over an open and closed set. -/
lemma SmoothCocycle.cut {F : X.S → X.S → ℝ} (hF : SmoothCocycle F) {W : Set X.S} (hW : IsClopen W) :
    SmoothCocycle (fun p z => W.indicator (fun _ => (1 : ℝ)) p * F p z) ∧
      ∀ p, formOf (fun p z => W.indicator (fun _ => (1 : ℝ)) p * F p z) p =
        W.indicator (fun _ => (1 : ℝ)) p • formOf F p := by
  refine ⟨⟨fun p => ?_, fun p => contMDiffAt_const.mul (hF.2 p)⟩, fun p => ?_⟩
  · filter_upwards [hF.1 p, (IsLocallyConstant.iff_eventually_eq _).1 (locallyConstant_indicator hW) p]
      with z h1 h2
    filter_upwards [h1] with w h3
    rw [h2, ← mul_sub, ← mul_sub, h3]
  · exact (((hF.2 p).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul _).mfderiv

/-- **The form `∫_W α ∧ β`** on the smooth closed `1`-forms, for an open and closed set `W`. -/
def cutPairing {W : Set X.S} (hW : IsClopen W) :
    smoothCocycles X →ₗ[ℝ] smoothCocycles X →ₗ[ℝ] ℝ :=
  have hs : ∀ F : smoothCocycles X, ∀ x, OneSmoothAt
      (fun z => W.indicator (fun _ => (1 : ℝ)) z • formOf F.1.1 z) x := fun F x =>
    (F.2.oneSmoothAt x).smul_fun (contMDiff_of_locallyConstant (locallyConstant_indicator hW) x)
  have hadd : ∀ F G H : smoothCocycles X,
      pairForms (fun z => W.indicator (fun _ => (1 : ℝ)) z • formOf F.1.1 z) (formOf (G + H).1.1) =
      pairForms (fun z => W.indicator (fun _ => (1 : ℝ)) z • formOf F.1.1 z) (formOf G.1.1) +
      pairForms (fun z => W.indicator (fun _ => (1 : ℝ)) z • formOf F.1.1 z) (formOf H.1.1) :=
    fun F G H => by
      rw [← pairForms_add_right (hs F) G.2.oneSmoothAt H.2.oneSmoothAt]
      exact congrArg _ (funext fun p => formOf_add G.2 H.2 p)
  have hsmul : ∀ (c : ℝ) (F G : smoothCocycles X),
      pairForms (fun z => W.indicator (fun _ => (1 : ℝ)) z • formOf F.1.1 z) (formOf (c • G).1.1) =
      c * pairForms (fun z => W.indicator (fun _ => (1 : ℝ)) z • formOf F.1.1 z) (formOf G.1.1) :=
    fun c F G => by
      rw [← pairForms_smul_right (hs F) G.2.oneSmoothAt]
      exact congrArg _ (funext fun p => formOf_smul G.2 c p)
  have hskew : ∀ F G : smoothCocycles X,
      pairForms (fun z => W.indicator (fun _ => (1 : ℝ)) z • formOf F.1.1 z) (formOf G.1.1) =
      -pairForms (fun z => W.indicator (fun _ => (1 : ℝ)) z • formOf G.1.1 z) (formOf F.1.1) :=
    fun F G => by
      rw [← pairForms_swap (hs G) F.2.oneSmoothAt]
      refine congrArg X.surfaceIntegral (funext fun z => ?_)
      ext v w
      simp only [wedge_apply, _root_.smul_apply, smul_eq_mul]; ring
  LinearMap.mk₂ ℝ
    (fun F G => pairForms (fun z => W.indicator (fun _ => (1 : ℝ)) z • formOf F.1.1 z) (formOf G.1.1))
    (fun F F' G => by rw [hskew, hadd, hskew F, hskew F']; ring)
    (fun c F G => by rw [hskew, hsmul, hskew F, smul_eq_mul]; ring)
    hadd hsmul

lemma cutPairing_apply {W : Set X.S} (hW : IsClopen W) (F G : smoothCocycles X) :
    cutPairing hW F G =
      pairForms (fun z => W.indicator (fun _ => (1 : ℝ)) z • formOf F.1.1 z) (formOf G.1.1) := rfl

lemma cutPairing_self {W : Set X.S} (hW : IsClopen W) (F : smoothCocycles X) :
    cutPairing hW F F = 0 := by
  rw [cutPairing_apply]
  refine Eq.trans (congrArg X.surfaceIntegral (funext fun z => ?_)) (surfaceIntegral_zero (X := X))
  ext v w
  simp only [wedge_apply, _root_.smul_apply, smul_eq_mul, _root_.zero_apply]; ring

/-- A primitive of a smooth closed form is smooth, with the form as differential. -/
lemma smooth_of_lift {F : X.S → X.S → ℝ} (hF : SmoothCocycle F) {G : X.S → ℝ} {p : X.S}
    (h : ∀ᶠ q in 𝓝 p, G q - F p q = G p - F p p) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ G p ∧ differential G p = formOf F p := by
  refine ⟨?_, differential_eq_of_sub h⟩
  refine ((hF.2 p).add (contMDiffAt_const (c := G p - F p p))).congr_of_eventuallyEq ?_
  filter_upwards [h] with w hw
  change G w = F p w + (G p - F p p)
  linarith

/-- **The radical of the pairing over a component** consists of the forms without periods there. -/
theorem cutPairing_radical (x : X.S) (F : smoothCocycles X) :
    (∀ G, cutPairing (isClopen_component (X := X) x) F G = 0) ↔ componentPeriods X x F.1 = 0 := by
  set hW := isClopen_component (X := X) x
  obtain ⟨h1, h2⟩ := F.2.cut hW
  have h2' : formOf (fun p z => (connectedComponent x).indicator (fun _ => (1 : ℝ)) p * F.1.1 p z) =
      fun z => (connectedComponent x).indicator (fun _ => (1 : ℝ)) z • formOf F.1.1 z := funext h2
  constructor
  · intro h
    obtain ⟨G, hG⟩ := exact_of_pairing_eq_zero h1 fun lam hl => by
      obtain ⟨G, hG, rfl⟩ := exists_smoothCocycle hl
      rw [h2']
      exact h ⟨⟨G, hG.1⟩, hG⟩
    refine (componentPeriods_eq_zero_iff x F.1).2 ⟨G, fun p hp => ?_⟩
    have h3 := hG p
    simp only [indicator_of_mem hp, one_mul, id] at h3
    exact h3
  · intro h G
    obtain ⟨u, hu⟩ := (componentPeriods_eq_zero_iff x F.1).1 h
    let k : X.S → ℝ := fun z => (connectedComponent x).indicator (fun _ => (1 : ℝ)) z * u z
    have hk1 : ∀ p, ∀ᶠ q in 𝓝 p, k q - (fun p z => (connectedComponent x).indicator
        (fun _ => (1 : ℝ)) p * F.1.1 p z) p q = k p - (fun p z =>
          (connectedComponent x).indicator (fun _ => (1 : ℝ)) p * F.1.1 p z) p p := by
      intro p
      by_cases hp : p ∈ connectedComponent x
      · filter_upwards [hu p hp, hW.isOpen.mem_nhds hp] with q h3 h4
        simp only [k, indicator_of_mem hp, indicator_of_mem h4, one_mul, h3]
      · filter_upwards [hW.isClosed.isOpen_compl.mem_nhds hp] with q h4
        simp only [k, indicator_of_notMem hp, indicator_of_notMem h4, zero_mul]
    have hk : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ k := fun p => (smooth_of_lift h1 (hk1 p)).1
    have hkd : differential k = fun z =>
        (connectedComponent x).indicator (fun _ => (1 : ℝ)) z • formOf F.1.1 z := funext fun p =>
      (smooth_of_lift h1 (hk1 p)).2.trans (h2 p)
    rw [cutPairing_apply, ← hkd, pairForms_differential hk (θ := 0)
      (isPrimitive_iff.2 fun z => G.2.primAt z)]
    have h3 : mulForm k hk (0 : closedTwoForms E2 X.S) = 0 :=
      Subtype.ext (funext fun z => smul_zero _)
    rw [h3, map_zero, neg_zero]

/-- The smooth closed forms have all periods. -/
lemma smooth_componentPeriods_surjective (x : X.S) :
    Surjective ((componentPeriods X x).comp (smoothCocycles X).subtype) := fun φ => by
  obtain ⟨F, hF, -⟩ := componentPeriods_surjective x φ
  obtain ⟨F', hF', u, hu⟩ := exists_smooth_representative F.2
  refine ⟨⟨⟨F', hF'.1⟩, hF'⟩, ?_⟩
  change componentPeriods X x ⟨F', hF'.1⟩ = φ
  have h1 : componentPeriods X x (⟨F', hF'.1⟩ - F) = 0 :=
    (componentPeriods_eq_zero_iff x _).2 ⟨fun z => -u z, fun p _ => Eventually.of_forall fun q => by
      change -u q - (F' p q - F.1 p q) = -u p - (F' p p - F.1 p p)
      rw [hu, hu]; ring⟩
  rw [map_sub, hF, sub_eq_zero] at h1
  exact h1

/-- **The first Betti number of a component is even.** -/
theorem even_finrank_periodSpace (x : X.S) :
    Even (finrank ℝ (PeriodSpace (connectedComponent x) (compBase X x))) :=
  even_finrank_of_alternating (cutPairing (isClopen_component (X := X) x))
    ((componentPeriods X x).comp (smoothCocycles X).subtype) (smooth_componentPeriods_surjective x)
    (cutPairing_self _) (cutPairing_radical x)

/-- **`b₁(C) = 2 g(C)`.** -/
theorem two_mul_genusOf (x : X.S) :
    2 * NodalSurface.genusOf (connectedComponent x) (compBase X x) =
      finrank ℝ (PeriodSpace (connectedComponent x) (compBase X x)) := by
  obtain ⟨k, hk⟩ := even_finrank_periodSpace x
  rw [(genusOf_component x).1, hk]; omega

/-- **The arithmetic genus** in terms of the first cohomology of `S`:
`2 g_a = 2 + 2 #D + b₁(S) - 2 b₀(S)`. -/
theorem two_mul_arithGenus (X : NodalSurface m) :
    2 * X.arithGenus = 2 + 2 * X.nodes.ncard + finrank ℝ (FirstCohomology X) -
      2 * Nat.card (ConnectedComponents X.S) := by
  classical
  have : Fintype (ConnectedComponents X.S) := Fintype.ofFinite _
  have h1 : ∀ C : ConnectedComponents X.S, 2 * ((NodalSurface.genusOf (connectedComponent (C.out : X.S))
      ⟨C.out, mem_connectedComponent⟩ : ℤ) - 1) =
        (finrank ℝ (PeriodSpace (connectedComponent (C.out : X.S)) (compBase X C.out)) : ℤ) - 2 :=
    fun C => by
      have h2 := two_mul_genusOf (X := X) C.out
      change 2 * ((NodalSurface.genusOf (connectedComponent (C.out : X.S)) (compBase X C.out) : ℤ) - 1) = _
      rw [← h2]; push_cast; ring
  rw [NodalSurface.arithGenus, finsum_eq_sum_of_fintype, mul_add, Finset.mul_sum,
    Finset.sum_congr rfl fun C _ => h1 C, Finset.sum_sub_distrib, ← Nat.cast_sum,
    sum_finrank_periodSpace]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  ring

end GWMemoir.General
