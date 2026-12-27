import SFT.Building.FilledCoreSubst

/-!
# A smooth coefficient after a shift of the point

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4.

On the collars of the interface pairs the shears move the point of evaluation: a form whose value at `ζ` is `G₀(p, ζ, u'(ζ), Du'(ζ))` is evaluated at `ψ(c, ζ)`, for the section `u'(ζ) = A(c, ζ) u(ψ'(c, ζ)) + a(c, ζ)`, `ψ'(c, ·)` the inverse of
`ψ(c, ·)`. The result is again a smooth function of `(p, ζ, u(ζ), Du(ζ))`.

* `ShiftData`: the maps `ψ, ψ', A, a, L`, smooth near `(0, ζ₀)`, which for `c = 0` are `ζ, ζ, 1, 0, 1`; an example is `ShiftData.refl`.
* `ShiftData.coef`: the new coefficient; **`ShiftData.exists_contDiffOn`**: it is smooth near the centre.
* `ShiftData.fderiv_shift`: the derivative of the section `u'` at `ψ(c, ζ)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace SFT

variable {C F : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The maps of a shift near `(0, ζ₀)`**: the shift `ψ`, its inverse `ψ'`, the linear part `A` and the constant part `a` of the change of the sections, and the change `L` of the forms. -/
structure ShiftData (C F : Type) [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup F] [NormedSpace ℝ F] (ζ₀ : ℂ) where
  ψ : C × ℂ → ℂ
  ψ' : C × ℂ → ℂ
  A : C × ℂ → F →L[ℝ] F
  a : C × ℂ → F
  L : C × ℂ → F →L[ℝ] F
  N : Set (C × ℂ)
  isOpen : IsOpen N
  mem : (0, ζ₀) ∈ N
  smooth_ψ : ContDiffOn ℝ ∞ ψ N
  smooth_ψ' : ContDiffOn ℝ ∞ ψ' N
  smooth_A : ContDiffOn ℝ ∞ A N
  smooth_a : ContDiffOn ℝ ∞ a N
  smooth_L : ContDiffOn ℝ ∞ L N
  ψ_zero : ψ (0, ζ₀) = ζ₀
  a_zero : a (0, ζ₀) = 0

namespace ShiftData

variable {ζ₀ : ℂ}

/-- The shift `0`. -/
def refl (C F : Type) [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup F] [NormedSpace ℝ F] (ζ₀ : ℂ) : ShiftData C F ζ₀ where
  ψ q := q.2
  ψ' q := q.2
  A _ := ContinuousLinearMap.id ℝ F
  a _ := 0
  L _ := ContinuousLinearMap.id ℝ F
  N := univ
  isOpen := isOpen_univ
  mem := mem_univ _
  smooth_ψ := contDiffOn_snd
  smooth_ψ' := contDiffOn_snd
  smooth_A := contDiffOn_const
  smooth_a := contDiffOn_const
  smooth_L := contDiffOn_const
  ψ_zero := rfl
  a_zero := rfl

variable (S : ShiftData C F ζ₀)

/-- The value of the section after the shift, at the point `ψ(c, ζ)`. -/
def val (q : C × ℂ) (u : F) : F := S.A (q.1, S.ψ q) u + S.a (q.1, S.ψ q)

/-- The derivative of the section after the shift, at the point `ψ(c, ζ)`. -/
def der (q : C × ℂ) (u : F) (D : ℂ →L[ℝ] F) : ℂ →L[ℝ] F :=
  ((fderiv ℝ S.A (q.1, S.ψ q)).comp (ContinuousLinearMap.inr ℝ C ℂ)).flip u + (S.A (q.1, S.ψ q)).comp (D.comp ((fderiv ℝ S.ψ' (q.1, S.ψ q)).comp (ContinuousLinearMap.inr ℝ C ℂ))) +
    (fderiv ℝ S.a (q.1, S.ψ q)).comp (ContinuousLinearMap.inr ℝ C ℂ)

/-- **The coefficient after the shift.** -/
def coef {Λ : Type} (G₀ : (Λ × C) × ℂ × F × (ℂ →L[ℝ] F) → F) (x : (Λ × C) × ℂ × F × (ℂ →L[ℝ] F)) : F :=
  S.L (x.1.2, x.2.1) (G₀ (x.1, S.ψ (x.1.2, x.2.1), S.val (x.1.2, x.2.1) x.2.2.1, S.der (x.1.2, x.2.1) x.2.2.1 x.2.2.2))

/-- **The coefficient after the shift is smooth near the centre.** -/
theorem exists_contDiffOn {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {θ₀ : Λ} {O : Set (Λ × C)} (hO : IsOpen O) (hO0 : (θ₀, 0) ∈ O) {V : Set ℂ} (hV : IsOpen V) (hζ : ζ₀ ∈ V) {r : ℝ} (hr : 0 < r)
    {G₀ : (Λ × C) × ℂ × F × (ℂ →L[ℝ] F) → F} (hG : ContDiffOn ℝ ∞ G₀ (O ×ˢ V ×ˢ ball 0 r ×ˢ univ)) :
    ∃ (O' : Set (Λ × C)) (V' : Set ℂ) (r' : ℝ), IsOpen O' ∧ (θ₀, 0) ∈ O' ∧ O' ⊆ O ∧ IsOpen V' ∧ ζ₀ ∈ V' ∧ 0 < r' ∧ (∀ p ∈ O', ∀ ζ ∈ V', (p.2, ζ) ∈ S.N ∧ (p.2, S.ψ (p.2, ζ)) ∈ S.N ∧ S.ψ (p.2, ζ) ∈ V) ∧
      ContDiffOn ℝ ∞ (S.coef G₀) (O' ×ˢ V' ×ˢ ball 0 r' ×ˢ univ) := by
  have c1 : ContinuousAt S.ψ (0, ζ₀) := S.smooth_ψ.continuousOn.continuousAt (S.isOpen.mem_nhds S.mem)
  have c2 : ContinuousAt (fun q : (Λ × C) × ℂ × F => (q.1.2, S.ψ (q.1.2, q.2.1))) ((θ₀, 0), ζ₀, 0) :=
    (continuousAt_fst.snd).prodMk (ContinuousAt.comp (g := S.ψ) (f := fun q : (Λ × C) × ℂ × F => (q.1.2, q.2.1)) c1 (by fun_prop))
  have e2 : (fun q : (Λ × C) × ℂ × F => (q.1.2, S.ψ (q.1.2, q.2.1))) ((θ₀, 0), ζ₀, 0) = (0, ζ₀) := Prod.ext rfl S.ψ_zero
  have c3 : ContinuousAt (fun q : (Λ × C) × ℂ × F => S.val (q.1.2, q.2.1) q.2.2) ((θ₀, 0), ζ₀, 0) := by
    have hA : ContinuousAt S.A (0, ζ₀) := S.smooth_A.continuousOn.continuousAt (S.isOpen.mem_nhds S.mem)
    have ha : ContinuousAt S.a (0, ζ₀) := S.smooth_a.continuousOn.continuousAt (S.isOpen.mem_nhds S.mem)
    rw [← e2] at hA ha
    let k : (Λ × C) × ℂ × F → C × ℂ := fun q => (q.1.2, S.ψ (q.1.2, q.2.1))
    exact ((ContinuousAt.comp (g := S.A) (f := k) hA c2).clm_apply continuousAt_snd.snd).add (ContinuousAt.comp (g := S.a) (f := k) ha c2)
  have e3 : (fun q : (Λ × C) × ℂ × F => S.val (q.1.2, q.2.1) q.2.2) ((θ₀, 0), ζ₀, 0) = 0 := by
    change S.A (0, S.ψ (0, ζ₀)) 0 + S.a (0, S.ψ (0, ζ₀)) = 0
    rw [map_zero, S.ψ_zero, S.a_zero, add_zero]
  have h1 : ∀ᶠ q : (Λ × C) × ℂ × F in 𝓝 ((θ₀, 0), ζ₀, 0), q.1 ∈ O ∧ (q.1.2, q.2.1) ∈ S.N ∧ (q.1.2, S.ψ (q.1.2, q.2.1)) ∈ S.N ∧ S.ψ (q.1.2, q.2.1) ∈ V ∧ S.val (q.1.2, q.2.1) q.2.2 ∈ ball (0 : F) r := by
    have a1 : ∀ᶠ q : (Λ × C) × ℂ × F in 𝓝 ((θ₀, 0), ζ₀, 0), q.1 ∈ O := continuousAt_fst.eventually (hO.mem_nhds hO0)
    have a2 : ∀ᶠ q : (Λ × C) × ℂ × F in 𝓝 ((θ₀, 0), ζ₀, 0), (q.1.2, q.2.1) ∈ S.N :=
      (show ContinuousAt (fun q : (Λ × C) × ℂ × F => (q.1.2, q.2.1)) ((θ₀, 0), ζ₀, 0) by fun_prop).eventually (S.isOpen.mem_nhds S.mem)
    have a3 := c2.eventually (e2.symm ▸ S.isOpen.mem_nhds S.mem)
    have a4 := c2.snd.eventually (show V ∈ 𝓝 (S.ψ (0, ζ₀)) from S.ψ_zero.symm ▸ hV.mem_nhds hζ)
    have a5 : ∀ᶠ q : (Λ × C) × ℂ × F in 𝓝 ((θ₀, 0), ζ₀, 0), S.val (q.1.2, q.2.1) q.2.2 ∈ ball (0 : F) r := c3.eventually (show ball (0 : F) r ∈ 𝓝 _ from e3.symm ▸ ball_mem_nhds (0 : F) hr)
    filter_upwards [a1, a2, a3, a4, a5] with q b1 b2 b3 b4 b5 using ⟨b1, b2, b3, b4, b5⟩
  obtain ⟨O₁, hO₁, U, hU, h2⟩ := mem_nhds_prod_iff.1 h1
  obtain ⟨V₁, hV₁, W, hW, h3⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨O', o1, o2, o3⟩ := _root_.mem_nhds_iff.1 hO₁
  obtain ⟨V', v1, v2, v3⟩ := _root_.mem_nhds_iff.1 hV₁
  obtain ⟨r', hr', hW'⟩ := Metric.mem_nhds_iff.1 hW
  have h4 : ∀ p ∈ O', ∀ ζ ∈ V', ∀ u ∈ ball (0 : F) r', p ∈ O ∧ (p.2, ζ) ∈ S.N ∧ (p.2, S.ψ (p.2, ζ)) ∈ S.N ∧ S.ψ (p.2, ζ) ∈ V ∧ S.val (p.2, ζ) u ∈ ball (0 : F) r := fun p hp ζ hz u hu =>
    h2 (show (p, ζ, u) ∈ O₁ ×ˢ U from ⟨o1 hp, h3 ⟨v1 hz, hW' hu⟩⟩)
  refine ⟨O', V', r', o2, o3, fun p hp => (h4 p hp ζ₀ v3 0 (mem_ball_self hr')).1, v2, v3, hr', fun p hp ζ hz => ?_, ?_⟩
  · obtain ⟨-, b1, b2, b3, -⟩ := h4 p hp ζ hz 0 (mem_ball_self hr')
    exact ⟨b1, b2, b3⟩
  · set D := O' ×ˢ V' ×ˢ ball (0 : F) r' ×ˢ (univ : Set (ℂ →L[ℝ] F)) with hD
    have d1 : ContDiffOn ℝ ∞ (fun x : (Λ × C) × ℂ × F × (ℂ →L[ℝ] F) => S.ψ (x.1.2, x.2.1)) D := S.smooth_ψ.comp (by fun_prop) fun x hx => (h4 x.1 hx.1 x.2.1 hx.2.1 x.2.2.1 hx.2.2.1).2.1
    have d2 : ContDiffOn ℝ ∞ (fun x : (Λ × C) × ℂ × F × (ℂ →L[ℝ] F) => (x.1.2, S.ψ (x.1.2, x.2.1))) D := (contDiffOn_fst.snd).prodMk d1
    have m2 : MapsTo (fun x : (Λ × C) × ℂ × F × (ℂ →L[ℝ] F) => (x.1.2, S.ψ (x.1.2, x.2.1))) D S.N := fun x hx => (h4 x.1 hx.1 x.2.1 hx.2.1 x.2.2.1 hx.2.2.1).2.2.1
    have dA := S.smooth_A.comp d2 m2
    have da := S.smooth_a.comp d2 m2
    have dA' := (S.smooth_A.fderiv_of_isOpen (m := ∞) S.isOpen (by simp)).comp d2 m2
    have da' := (S.smooth_a.fderiv_of_isOpen (m := ∞) S.isOpen (by simp)).comp d2 m2
    have dψ' := (S.smooth_ψ'.fderiv_of_isOpen (m := ∞) S.isOpen (by simp)).comp d2 m2
    have du : ContDiffOn ℝ ∞ (fun x : (Λ × C) × ℂ × F × (ℂ →L[ℝ] F) => x.2.2.1) D := by fun_prop
    have dD : ContDiffOn ℝ ∞ (fun x : (Λ × C) × ℂ × F × (ℂ →L[ℝ] F) => x.2.2.2) D := by fun_prop
    have dv : ContDiffOn ℝ ∞ (fun x : (Λ × C) × ℂ × F × (ℂ →L[ℝ] F) => S.val (x.1.2, x.2.1) x.2.2.1) D := (dA.clm_apply du).add da
    have dd : ContDiffOn ℝ ∞ (fun x : (Λ × C) × ℂ × F × (ℂ →L[ℝ] F) => S.der (x.1.2, x.2.1) x.2.2.1 x.2.2.2) D := by
      refine ContDiffOn.add (ContDiffOn.add ?_ (dA.clm_comp (dD.clm_comp (dψ'.clm_comp contDiffOn_const)))) (da'.clm_comp contDiffOn_const)
      have b1 := dA'.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ C ℂ))
      have b2 : ContDiffOn ℝ ∞ (fun x : (Λ × C) × ℂ × F × (ℂ →L[ℝ] F) => (((fderiv ℝ S.A) ∘ fun x : (Λ × C) × ℂ × F × (ℂ →L[ℝ] F) => (x.1.2, S.ψ (x.1.2, x.2.1))) x |>.comp (ContinuousLinearMap.inr ℝ C ℂ)).flip) D :=
        (ContinuousLinearMap.flipₗᵢ ℝ ℂ F F).toContinuousLinearEquiv.contDiff.comp_contDiffOn b1
      exact b2.clm_apply du
    have dG := hG.comp (contDiffOn_fst.prodMk (d1.prodMk (dv.prodMk dd))) fun x hx => by
      obtain ⟨b1, -, -, b4, b5⟩ := h4 x.1 hx.1 x.2.1 hx.2.1 x.2.2.1 hx.2.2.1
      exact ⟨b1, b4, b5, mem_univ _⟩
    exact (S.smooth_L.comp (by fun_prop) fun x hx => (h4 x.1 hx.1 x.2.1 hx.2.1 x.2.2.1 hx.2.2.1).2.1).clm_apply dG

/-- **The derivative of the section after the shift**, at `ψ(c, ζ)`: if `u'(ζ') = A(c, ζ') u(ψ'(c, ζ')) + a(c, ζ')` near `ψ(c, ζ)` and `ψ'(c, ψ(c, ζ)) = ζ`, then `Du'(ψ(c, ζ))` is `der`. -/
theorem fderiv_shift {c : C} {ζ : ℂ} (hm : (c, S.ψ (c, ζ)) ∈ S.N) (hi : S.ψ' (c, S.ψ (c, ζ)) = ζ) {u u' : ℂ → F} (hu : DifferentiableAt ℝ u ζ) (h : ∀ᶠ ζ' in 𝓝 (S.ψ (c, ζ)), u' ζ' = S.A (c, ζ') (u (S.ψ' (c, ζ'))) + S.a (c, ζ')) :
    u' (S.ψ (c, ζ)) = S.val (c, ζ) (u ζ) ∧ fderiv ℝ u' (S.ψ (c, ζ)) = S.der (c, ζ) (u ζ) (fderiv ℝ u ζ) := by
  set ζ₁ := S.ψ (c, ζ) with hζ
  have hN := S.isOpen.mem_nhds hm
  have hi1 : HasFDerivAt (fun ζ' : ℂ => (c, ζ')) (ContinuousLinearMap.inr ℝ C ℂ) ζ₁ := hasFDerivAt_prodMk_right c ζ₁
  have dA := ((S.smooth_A.contDiffAt hN).differentiableAt (by simp)).hasFDerivAt.comp ζ₁ hi1
  have da := ((S.smooth_a.contDiffAt hN).differentiableAt (by simp)).hasFDerivAt.comp ζ₁ hi1
  have dψ := ((S.smooth_ψ'.contDiffAt hN).differentiableAt (by simp)).hasFDerivAt.comp ζ₁ hi1
  have du : HasFDerivAt u (fderiv ℝ u ζ) ((S.ψ' ∘ fun ζ' : ℂ => (c, ζ')) ζ₁) := by
    have e : (S.ψ' ∘ fun ζ' : ℂ => (c, ζ')) ζ₁ = ζ := hi
    rw [e]; exact hu.hasFDerivAt
  have d1 := (dA.clm_apply (du.comp ζ₁ dψ)).add da
  refine ⟨?_, ?_⟩
  · rw [h.self_of_nhds, hi]; rfl
  · refine ((d1.congr_of_eventuallyEq h).fderiv).trans ?_
    ext v
    simp only [ShiftData.der, comp_apply, hi, ← hζ, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    abel

end ShiftData

end SFT
