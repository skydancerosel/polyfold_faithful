import GWMemoir.General.DomainFamilyGluedIsomorphisms
import GWMemoir.General.HolomorphicCompactness
import GWMemoir.General.TransitionNeckMap

/-!
# Local estimates for isomorphisms of glued surfaces near the identity

This file is part of the proof of Theorem 2.13 of H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold
Theory I: The Polyfolds of Gromov–Witten Theory*: it contains the two local steps of the statement that isomorphisms
`φ_n : (Z_{c_n}, J(v_n)) → (Z_{c'_n}, J(v'_n))` which converge to the identity away from the nodal points are the
identity for large `n`.

In a chart away from the nodal points the maps `φ_n` are holomorphic for two complex structures of a smooth family.
If `|φ_n - id|` and `|v'_n - v_n|` are at most `C ε_n`, the quotients `(φ_n - id) / ε_n` converge to a vector field
`h` whose `∂̄`-derivative is given by the derivative of the family.  In a neck the quotient `φ_n(w) / w` is
holomorphic on an annulus, and it is estimated by its values on the two boundary circles, uniformly in the gluing
parameter.

## Main results

* `holCoord_deriv`: the derivative in the parameter of the equation for holomorphic coordinates of a family.
* `exists_velocity`: the limit of the difference quotients and its equation.
* `circle_mean_eq`, `norm_circle_mean_sub_le`, `norm_le_of_annulus`: mean values and the maximum principle on an
  annulus.
* `norm_sub_le_of_neck`, `norm_sub_le_of_disc`: the estimate in the neck and in the disc at a node.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

/-! ## 1. The limit of the difference quotients in the plane -/

section Plane

variable {ι : Type} {𝒰 : Ultrafilter ι} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The derivative of the equation for a family of holomorphic coordinates. -/
lemma holCoord_deriv {K : E × ℂ → ℂ →L[ℝ] ℂ} {z₀ : ℂ} {ζ : E × ℂ → ℂ} (hK : ContDiffAt ℝ ∞ K (0, z₀))
    (h0 : ∀ᶠ z in 𝓝 z₀, K (0, z) = nodeBel_Jc) (hζ : ContDiffAt ℝ (2 : ℕ) ζ (0, z₀)) (hζ0 : ∀ z, ζ (0, z) = z)
    (hζK : ∀ᶠ p in 𝓝 ((0 : E), z₀), ∀ w, fderiv ℝ (fun z => ζ (p.1, z)) p.2 (K p w) =
      Complex.I * fderiv ℝ (fun z => ζ (p.1, z)) p.2 w) (e : E) (w : ℂ) :
    fderiv ℝ (fun z => fderiv ℝ ζ (0, z) (e, 0)) z₀ (Complex.I * w) + fderiv ℝ (fun v => K (v, z₀)) 0 e w =
      Complex.I * fderiv ℝ (fun z => fderiv ℝ ζ (0, z) (e, 0)) z₀ w := by
  have hd : ∀ᶠ p in 𝓝 ((0 : E), z₀), DifferentiableAt ℝ ζ p :=
    (hζ.eventually (by simp)).mono fun p hp => hp.differentiableAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ ζ) (0, z₀) :=
    (hζ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  set D2 := fderiv ℝ (fderiv ℝ ζ) (0, z₀) with hD2
  have hsymm : ∀ a b, D2 a b = D2 b a := fun a b =>
    (hζ.isSymmSndFDerivAt (by simp)) a b
  -- the derivative in the point of the derivative in the parameter
  have h1 : ∀ u : ℂ, fderiv ℝ (fun z => fderiv ℝ ζ (0, z) (e, 0)) z₀ u = D2 (0, u) (e, 0) := fun u => by
    have a1 : HasFDerivAt (fun z : ℂ => ((0 : E), z)) (ContinuousLinearMap.inr ℝ E ℂ) z₀ :=
      hasFDerivAt_prodMk_right _ _
    have a2 := (HasFDerivAt.comp z₀ (g := fderiv ℝ ζ) hD.hasFDerivAt a1).clm_apply
      (hasFDerivAt_const ((e, 0) : E × ℂ) z₀)
    have a3 : HasFDerivAt (fun z => fderiv ℝ ζ (0, z) (e, 0)) _ z₀ := a2
    rw [a3.fderiv]; simp [hD2]
  -- the equation, differentiated in the parameter
  have h2 : ∀ᶠ v : E in 𝓝 0, fderiv ℝ ζ (v, z₀) (0, K (v, z₀) w) = Complex.I * fderiv ℝ ζ (v, z₀) (0, w) := by
    have a1 : Tendsto (fun v : E => (v, z₀)) (𝓝 0) (𝓝 (0, z₀)) :=
      (continuous_id.prodMk continuous_const).tendsto _
    filter_upwards [a1.eventually hζK, a1.eventually hd] with v a2 a3
    have a4 := a2 w
    have a5 : fderiv ℝ (fun z => ζ ((v, z₀).1, z)) (v, z₀).2 = dPt ζ (v, z₀) := rfl
    rw [a5, dPt_eq a3] at a4
    exact a4
  have b1 : HasFDerivAt (fun v : E => (v, z₀)) (ContinuousLinearMap.inl ℝ E ℂ) 0 := hasFDerivAt_prodMk_left _ _
  have b2 : HasFDerivAt (fun v : E => fderiv ℝ ζ (v, z₀)) (D2.comp (ContinuousLinearMap.inl ℝ E ℂ)) 0 :=
    HasFDerivAt.comp (0 : E) (g := fderiv ℝ ζ) hD.hasFDerivAt b1
  have b3 : HasFDerivAt (fun v : E => K (v, z₀)) (fderiv ℝ (fun v => K (v, z₀)) 0) 0 := by
    have : DifferentiableAt ℝ (fun v : E => K (v, z₀)) 0 :=
      DifferentiableAt.comp (0 : E) (g := K) (hK.differentiableAt (by simp)) b1.differentiableAt
    exact this.hasFDerivAt
  have b4 : HasFDerivAt (fun v : E => ((0 : E), K (v, z₀) w))
      ((ContinuousLinearMap.inr ℝ E ℂ).comp ((fderiv ℝ (fun v => K (v, z₀)) 0).flip w)) 0 := by
    have a1 : HasFDerivAt (fun v : E => K (v, z₀) w) ((fderiv ℝ (fun v => K (v, z₀)) 0).flip w) 0 := by
      have := b3.clm_apply (hasFDerivAt_const w (0 : E))
      refine this.congr_fderiv ?_
      ext u; simp
    exact (ContinuousLinearMap.inr ℝ E ℂ).hasFDerivAt.comp (0 : E) a1
  have b5 := b2.clm_apply b4
  have b6 := (b2.clm_apply (hasFDerivAt_const ((0, w) : E × ℂ) (0 : E))).const_mul Complex.I
  have b7 := b5.unique (b6.congr_of_eventuallyEq h2)
  have b8 := congrArg (fun T : E →L[ℝ] ℂ => T e) b7
  have hK0 : K (0, z₀) = nodeBel_Jc := h0.self_of_nhds
  have hdz : ∀ u : ℂ, fderiv ℝ ζ (0, z₀) (0, u) = u := fun u => by
    have a1 := congrArg (fun T : ℂ →L[ℝ] ℂ => T u) (dPt_eq hd.self_of_nhds)
    have a2 : dPt ζ (0, z₀) = ContinuousLinearMap.id ℝ ℂ := by
      have : (fun z => ζ ((0 : E), z)) = id := funext hζ0
      change fderiv ℝ (fun z => ζ ((0 : E), z)) z₀ = _
      rw [this]; exact fderiv_id
    rw [a2] at a1; exact a1.symm
  simp [hK0, nodeBel_Jc_apply, hdz] at b8
  rw [h1, h1, hsymm (0, Complex.I * w), hsymm (0, w), ← b8, add_comm]

/-- **The limit of the difference quotients.**  Let `K(v, z)` be a smooth family of complex structures near `z₀`,
`K(0, z) = i`, let `v_n, v'_n → 0` with `(v'_n - v_n) / ε_n → e`, and let `f_n` be holomorphic from `K(v_n, ·)` to
`K(v'_n, ·)` with `|f_n(z) - z| ≤ C ε_n`.  Then `(f_n - id) / ε_n` converges to a function `h` with
`Dh ∘ i - i Dh = D_v K(0, z)e`. -/
theorem exists_velocity (n : ℕ) {K : E × ℂ → ℂ →L[ℝ] ℂ} {z₀ : ℂ} (hK : ContDiffAt ℝ ∞ K (0, z₀))
    (hKz : ∀ᶠ p in 𝓝 ((0 : E), z₀), ContDiffAt ℝ ∞ (fun z => K (p.1, z)) p.2)
    (hsq : ∀ᶠ p in 𝓝 ((0 : E), z₀), ∀ v, K p (K p v) = -v) (h0 : ∀ᶠ z in 𝓝 z₀, K (0, z) = nodeBel_Jc)
    {f : ι → ℂ → ℂ} {v v' : ι → E} {ε : ι → ℝ} {e : E} {C : ℝ} (hv : Tendsto v 𝒰 (𝓝 0))
    (hv' : Tendsto v' 𝒰 (𝓝 0)) (hε : Tendsto ε 𝒰 (𝓝 0)) (hε0 : ∀ᶠ i in 𝒰, 0 < ε i)
    (he : Tendsto (fun i => (ε i)⁻¹ • (v' i - v i)) 𝒰 (𝓝 e))
    (hb : ∀ᶠ q : ι × ℂ in (𝒰 : Filter ι) ×ˢ 𝓝 z₀, ‖f q.1 q.2 - q.2‖ ≤ C * ε q.1)
    (hhol : ∀ᶠ q : ι × ℂ in (𝒰 : Filter ι) ×ˢ 𝓝 z₀, ∃ T : ℂ →L[ℝ] ℂ, HasFDerivAt (f q.1) T q.2 ∧
      ∀ w, T (K (v q.1, q.2) w) = K (v' q.1, f q.1 q.2) (T w)) :
    ∃ h : ℂ → ℂ, ContDiffAt ℝ (n + 1 : ℕ) h z₀ ∧ (∃ r > 0, ContConv 𝒰 (fun i z => (ε i)⁻¹ • (f i z - z)) h (ball z₀ r)) ∧
      ∀ w, fderiv ℝ h z₀ (Complex.I * w) - Complex.I * fderiv ℝ h z₀ w = fderiv ℝ (fun v => K (v, z₀)) 0 e w := by
  obtain ⟨ζ, hζ, hζ0, hζK⟩ := exists_holCoord (n + 2) hK hKz hsq h0
  have hζ2 : ContDiffAt ℝ (2 : ℕ) ζ (0, z₀) := hζ.of_le (by norm_cast; omega)
  have hζe : ∀ᶠ p in 𝓝 ((0 : E), z₀), ContDiffAt ℝ (n + 2 : ℕ) ζ p :=
    hζ.eventually (by exact_mod_cast ENat.natCast_ne_coe_top (n + 2))
  have hid : ∀ z, dPt ζ (0, z) = ContinuousLinearMap.id ℝ ℂ := fun z => by
    have : (fun z => ζ ((0 : E), z)) = id := funext hζ0
    change fderiv ℝ (fun z => ζ ((0 : E), z)) z = _
    rw [this]; exact fderiv_id
  have hinv : (dPt ζ (0, z₀)).IsInvertible := by
    rw [hid]; exact ⟨ContinuousLinearEquiv.refl ℝ ℂ, rfl⟩
  have hinve := eventually_dPt_invertible (hζ.of_le (by norm_cast; omega)) hinv
  have := FiniteDimensional.complete ℝ E
  obtain ⟨Φ, hΦ0, hΦ, hΦs⟩ := exists_fibre_inverse (n := n + 1) hζ hinv
  rw [hζ0] at hΦs
  -- a Lipschitz constant
  obtain ⟨Λ, N, hN, hΛ⟩ := (hζ2.of_le (m := 1) (by norm_num)).exists_lipschitzOnWith
  -- the domain
  have hsrc : ∀ᶠ p in 𝓝 ((0 : E), z₀), p ∈ Φ.source := Φ.open_source.mem_nhds hΦ0
  have hN' : ∀ᶠ p in 𝓝 ((0 : E), z₀), p ∈ N := hN
  have hall := hζe.and (hinve.and (hζK.and (hsrc.and hN')))
  have hval : ∀ p, Φ p = (p.1, ζ p) := hΦ
  have hΦt : Tendsto Φ.symm (𝓝 (0, z₀)) (𝓝 (0, z₀)) := by
    have h1 : Φ (0, z₀) = (0, z₀) := by rw [hval, hζ0]
    have h2 := Φ.continuousAt_symm (Φ.map_source hΦ0)
    rw [ContinuousAt, Φ.left_inv hΦ0, h1] at h2; exact h2
  have hΦtgt : ∀ᶠ p in 𝓝 ((0 : E), z₀), p ∈ Φ.target := Φ.open_target.mem_nhds (by
    have h1 : Φ (0, z₀) = (0, z₀) := by rw [hval, hζ0]
    rw [← h1]; exact Φ.map_source hΦ0)
  -- the points `s_i(y)` with `ζ(v_i, s_i(y)) = y`
  let s : ι → ℂ → ℂ := fun i y => (Φ.symm (v i, y)).2
  have hvy : Tendsto (fun q : ι × ℂ => (v q.1, q.2)) ((𝒰 : Filter ι) ×ˢ 𝓝 z₀) (𝓝 (0, z₀)) := by
    rw [nhds_prod_eq]; exact hv.prodMap tendsto_id
  have hs1 : ∀ᶠ q : ι × ℂ in (𝒰 : Filter ι) ×ˢ 𝓝 z₀, Φ.symm (v q.1, q.2) = (v q.1, s q.1 q.2) ∧
      ζ (v q.1, s q.1 q.2) = q.2 := by
    filter_upwards [hvy.eventually hΦtgt] with q hq
    have h1 := Φ.right_inv hq
    rw [hval] at h1
    have h2 : (Φ.symm (v q.1, q.2)).1 = v q.1 := congrArg Prod.fst h1
    have h3 : Φ.symm (v q.1, q.2) = (v q.1, s q.1 q.2) := Prod.ext h2 rfl
    refine ⟨h3, ?_⟩
    rw [← h3]; exact congrArg Prod.snd h1
  have hs2 : Tendsto (fun q : ι × ℂ => s q.1 q.2) ((𝒰 : Filter ι) ×ˢ 𝓝 z₀) (𝓝 z₀) :=
    (continuous_snd.tendsto _).comp (hΦt.comp hvy)
  have hs3 : Tendsto (fun q : ι × ℂ => (q.1, s q.1 q.2)) ((𝒰 : Filter ι) ×ˢ 𝓝 z₀) ((𝒰 : Filter ι) ×ˢ 𝓝 z₀) :=
    tendsto_fst.prodMk hs2
  have hfz : Tendsto (fun q : ι × ℂ => f q.1 q.2) ((𝒰 : Filter ι) ×ˢ 𝓝 z₀) (𝓝 z₀) := by
    have h1 : Tendsto (fun q : ι × ℂ => C * ε q.1) ((𝒰 : Filter ι) ×ˢ 𝓝 z₀) (𝓝 0) := by
      have h2 : Tendsto (fun q : ι × ℂ => ε q.1) ((𝒰 : Filter ι) ×ˢ 𝓝 z₀) (𝓝 0) := hε.comp tendsto_fst
      have := h2.const_mul C
      rwa [mul_zero] at this
    have h2 := squeeze_zero_norm' hb h1
    have h3 := h2.add (tendsto_snd (f := (𝒰 : Filter ι)) (g := 𝓝 z₀))
    rw [zero_add] at h3
    exact h3.congr fun q => sub_add_cancel _ _
  have hvs : Tendsto (fun q : ι × ℂ => (v q.1, s q.1 q.2)) ((𝒰 : Filter ι) ×ˢ 𝓝 z₀) (𝓝 (0, z₀)) := hvy.comp hs3
  have hvf : Tendsto (fun q : ι × ℂ => (v' q.1, f q.1 (s q.1 q.2))) ((𝒰 : Filter ι) ×ˢ 𝓝 z₀) (𝓝 (0, z₀)) := by
    rw [nhds_prod_eq]
    exact (hv'.comp tendsto_fst).prodMk (hfz.comp hs3)
  -- the holomorphic maps `G_i`
  let G : ι → ℂ → ℂ := fun i y => ζ (v' i, f i (s i y))
  have hG : ∀ᶠ q : ι × ℂ in (𝒰 : Filter ι) ×ˢ 𝓝 z₀, DifferentiableAt ℂ (G q.1) q.2 ∧
      ‖G q.1 q.2 - q.2‖ ≤ Λ * ((‖e‖ + 1 + |C|) * ε q.1) := by
    have hen : ∀ᶠ q : ι × ℂ in (𝒰 : Filter ι) ×ˢ 𝓝 z₀, ‖v' q.1 - v q.1‖ ≤ (‖e‖ + 1) * ε q.1 := by
      have h1 : ∀ᶠ i in 𝒰, ‖v' i - v i‖ ≤ (‖e‖ + 1) * ε i := by
        filter_upwards [hε0, he.norm.eventually (gt_mem_nhds (lt_add_one ‖e‖))] with i a1 a2
        rw [norm_smul, norm_inv, Real.norm_of_nonneg a1.le, inv_mul_lt_iff₀ a1] at a2
        linarith
      exact (tendsto_fst (f := (𝒰 : Filter ι)) (g := 𝓝 z₀)).eventually h1
    filter_upwards [hs1, hvs.eventually hall, hvf.eventually hall, hs3.eventually hhol, hs3.eventually hb, hen,
      tendsto_fst.eventually hε0, hvy.eventually hΦtgt] with q ⟨a1, a2⟩ ⟨b1, b2, b3, b4, b5⟩ ⟨c1, c2, c3, c4, c5⟩
        ⟨T, hT, hTK⟩ d1 d2 d3 d4
    constructor
    · -- the derivative of `s`
      obtain ⟨A, hA⟩ := b2
      have e1 : HasFDerivAt (fun z => ζ (v q.1, z)) (A : ℂ →L[ℝ] ℂ) (s q.1 q.2) := by
        rw [hA]
        exact ((b1.differentiableAt (by simp)).comp (s q.1 q.2)
          (hasFDerivAt_prodMk_right (v q.1) (s q.1 q.2)).differentiableAt).hasFDerivAt
      have e2 : ContinuousAt (s q.1) q.2 := by
        have h1 := Φ.continuousAt_symm d4
        exact continuousAt_snd.comp (ContinuousAt.comp (g := Φ.symm) h1
          (continuousAt_const.prodMk continuousAt_id))
      have e3 : ∀ᶠ y in 𝓝 q.2, ζ (v q.1, s q.1 y) = y := by
        have h1 : ContinuousAt (fun y => (v q.1, y)) q.2 := continuousAt_const.prodMk continuousAt_id
        filter_upwards [h1.eventually (Φ.open_target.mem_nhds d4)] with y hy
        have h2 := Φ.right_inv hy
        rw [hval] at h2
        have h3 : (Φ.symm (v q.1, y)).1 = v q.1 := congrArg Prod.fst h2
        have h4 : Φ.symm (v q.1, y) = (v q.1, s q.1 y) := Prod.ext h3 rfl
        rw [← h4]; exact congrArg Prod.snd h2
      have e4 : HasFDerivAt (s q.1) (A.symm : ℂ →L[ℝ] ℂ) q.2 := e1.of_local_left_inverse e2 e3
      have e5 : HasFDerivAt (fun z => ζ (v' q.1, z)) (dPt ζ (v' q.1, f q.1 (s q.1 q.2))) (f q.1 (s q.1 q.2)) :=
        ((c1.differentiableAt (by simp)).comp (f q.1 (s q.1 q.2))
          (hasFDerivAt_prodMk_right (v' q.1) (f q.1 (s q.1 q.2))).differentiableAt).hasFDerivAt
      have e6 := HasFDerivAt.comp q.2 (g := fun z => ζ (v' q.1, z)) (f := fun y => f q.1 (s q.1 y)) e5
        (HasFDerivAt.comp q.2 (g := f q.1) hT e4)
      refine (hasDerivAt_of_comm (T := (dPt ζ (v' q.1, f q.1 (s q.1 q.2))).comp
        (T.comp (A.symm : ℂ →L[ℝ] ℂ))) e6 ?_).differentiableAt
      refine ContinuousLinearMap.ext fun w => ?_
      change dPt ζ _ (T (A.symm (Complex.I * w))) = Complex.I * dPt ζ _ (T (A.symm w))
      have k1 : A.symm (Complex.I * w) = K (v q.1, s q.1 q.2) (A.symm w) := by
        rw [ContinuousLinearEquiv.symm_apply_eq]
        have h1 := b3 (A.symm w)
        change dPt ζ (v q.1, s q.1 q.2) _ = Complex.I * dPt ζ (v q.1, s q.1 q.2) _ at h1
        rw [← hA] at h1
        change A _ = Complex.I * A (A.symm w) at h1
        rw [A.apply_symm_apply] at h1; exact h1.symm
      rw [k1, hTK]
      exact c3 (T (A.symm w))
    · have h1 := hΛ.norm_sub_le c5 b5
      rw [a2] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ Λ.2)
      refine norm_prod_le_iff.2 ⟨?_, ?_⟩
      · refine d2.trans (mul_le_mul_of_nonneg_right ?_ d3.le)
        linarith [abs_nonneg C]
      · refine d1.trans (mul_le_mul_of_nonneg_right ?_ d3.le)
        change C ≤ _
        linarith [le_abs_self C, norm_nonneg e]
  -- the limit of `(G_i - id) / ε_i`
  obtain ⟨p₁, hp₁, p₂, hp₂, hp⟩ := eventually_prod_iff.1 hG
  have hrr := (hp₂.and ((continuous_const.prodMk continuous_id).tendsto z₀ |>.eventually
    (hall.eventually_nhds)) : ∀ᶠ z in 𝓝 z₀, _)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hrr
  obtain ⟨H, hH1, hH2, -⟩ := exists_contConv (𝒰 := 𝒰) (g := fun i y => (ε i)⁻¹ • (G i y - y)) (a := z₀) (r := r)
    (B := Λ * (‖e‖ + 1 + |C|)) (by
      filter_upwards [hp₁, hε0] with i hi hi0
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · have h1 : DifferentiableAt ℂ (G i) y := (hp hi (hball y hy).1).1
        exact ((h1.sub differentiableAt_id).const_smul ((ε i)⁻¹)).differentiableWithinAt
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg hi0.le, inv_mul_le_iff₀ hi0]
        refine (hp hi (hball y hy).1).2.trans (le_of_eq (by ring)))
  obtain ⟨b₁, hb₁, b₂, hb₂, hbb⟩ := eventually_prod_iff.1 hb
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.1 hb₂.eventually_nhds
  refine ⟨fun z => H z - fderiv ℝ ζ (0, z) (e, 0), ?_, ⟨min r r₂, lt_min hr hr₂, fun z hz y hy => ?_⟩, fun w => ?_⟩
  · have h1 : ContDiffAt ℝ (n + 1 : ℕ) H z₀ :=
      ((hH1.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr))).contDiffAt (n := (n + 1 : ℕ))).restrict_scalars ℝ
    have h2 : ContDiffAt ℝ (n + 1 : ℕ) (fderiv ℝ ζ) (0, z₀) := hζ.fderiv_right (by norm_cast)
    exact h1.sub ((ContDiffAt.comp z₀ (g := fderiv ℝ ζ) (f := fun z : ℂ => ((0 : E), z)) h2
      (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const)
  · have hz1 : z ∈ ball z₀ r := ball_subset_ball (min_le_left _ _) hz
    have hz2 : z ∈ ball z₀ r₂ := ball_subset_ball (min_le_right _ _) hz
    obtain ⟨-, hz3⟩ := hball z hz1
    obtain ⟨c1, c2, c3, c4, c5⟩ := hz3.self_of_nhds
    have k1 : Tendsto (fun i => (v i, y i)) 𝒰 (𝓝 (0, z)) := hv.prodMk_nhds hy
    have k2 : ∀ᶠ i in 𝒰, ‖f i (y i) - y i‖ ≤ C * ε i := by
      filter_upwards [hb₁, hy.eventually (hball₂ z hz2)] with i a1 a2 using hbb a1 a2
    have k3 : Tendsto (fun i => f i (y i)) 𝒰 (𝓝 z) := by
      have h1 : Tendsto (fun i => C * ε i) 𝒰 (𝓝 0) := by have := hε.const_mul C; rwa [mul_zero] at this
      have h3 := (squeeze_zero_norm' k2 h1).add hy
      rw [zero_add] at h3
      exact h3.congr fun q => sub_add_cancel _ _
    have k4 : Tendsto (fun i => (v' i, f i (y i))) 𝒰 (𝓝 (0, z)) := hv'.prodMk_nhds k3
    -- the values `ζ(v_i, y_i)`
    have k5 : Tendsto (fun i => ζ (v i, y i)) 𝒰 (𝓝 z) := by
      have := c1.continuousAt.tendsto.comp k1; rwa [hζ0] at this
    have k6 : ∀ᶠ i in 𝒰, s i (ζ (v i, y i)) = y i := by
      filter_upwards [k1.eventually hz3] with i hi
      have h1 := Φ.left_inv hi.2.2.2.1
      rw [hval] at h1
      exact congrArg Prod.snd h1
    have k7 := hH2 z hz1 _ k5
    -- the strict derivative
    have k8 := (c1.hasStrictFDerivAt (by simp)).isLittleO.comp_tendsto (k4.prodMk_nhds k1)
    set P : ι → E × ℂ := fun i => (ε i)⁻¹ • ((v' i, f i (y i)) - (v i, y i)) with hP
    have k9 : ∀ᶠ i in 𝒰, ‖P i‖ ≤ ‖e‖ + 1 + |C| := by
      filter_upwards [hε0, he.norm.eventually (gt_mem_nhds (lt_add_one ‖e‖)), k2] with i a1 a2 a3
      refine norm_prod_le_iff.2 ⟨?_, ?_⟩
      · change ‖(ε i)⁻¹ • (v' i - v i)‖ ≤ _
        linarith [abs_nonneg C]
      · change ‖(ε i)⁻¹ • (f i (y i) - y i)‖ ≤ _
        rw [norm_smul, norm_inv, Real.norm_of_nonneg a1.le, inv_mul_le_iff₀ a1]
        refine a3.trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self C, norm_nonneg e]) a1.le
    have k10 : Tendsto (fun i => (ε i)⁻¹ • (ζ (v' i, f i (y i)) - ζ (v i, y i)) - fderiv ℝ ζ (0, z) (P i)) 𝒰 (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      set B := ‖e‖ + 1 + |C| with hB
      have hB0 : 0 < B := by positivity
      filter_upwards [k8.def (show 0 < η / (2 * B) by positivity), k9, hε0] with i a1 a2 a3
      rw [dist_zero_right]
      have h1 : (ε i)⁻¹ • (ζ (v' i, f i (y i)) - ζ (v i, y i)) - fderiv ℝ ζ (0, z) (P i) =
          (ε i)⁻¹ • (ζ (v' i, f i (y i)) - ζ (v i, y i) - fderiv ℝ ζ (0, z) ((v' i, f i (y i)) - (v i, y i))) := by
        rw [hP]; dsimp only; rw [map_smul]; exact (smul_sub _ _ _).symm
      rw [h1, norm_smul]
      have h2 : ‖P i‖ = ‖(ε i)⁻¹‖ * ‖(v' i, f i (y i)) - (v i, y i)‖ := norm_smul _ _
      calc _ ≤ ‖(ε i)⁻¹‖ * (η / (2 * B) * ‖(v' i, f i (y i)) - (v i, y i)‖) :=
            mul_le_mul_of_nonneg_left a1 (norm_nonneg _)
        _ = η / (2 * B) * ‖P i‖ := by rw [h2]; ring
        _ ≤ η / (2 * B) * B := mul_le_mul_of_nonneg_left a2 (by positivity)
        _ < η := by field_simp; linarith
    have k11 : ∀ i, fderiv ℝ ζ (0, z) (P i) = fderiv ℝ ζ (0, z) ((ε i)⁻¹ • (v' i - v i), 0) +
        (ε i)⁻¹ • (f i (y i) - y i) := fun i => by
      have h1 : P i = ((ε i)⁻¹ • (v' i - v i), (0 : ℂ)) + ((0 : E), (ε i)⁻¹ • (f i (y i) - y i)) := by
        rw [hP]; ext <;> simp
      rw [h1, map_add]
      congr 1
      have h2 := congrArg (fun T : ℂ →L[ℝ] ℂ => T ((ε i)⁻¹ • (f i (y i) - y i)))
        (dPt_eq (c1.differentiableAt (by simp)))
      rw [hid] at h2; exact h2.symm
    have k12 : Tendsto (fun i => fderiv ℝ ζ (0, z) ((ε i)⁻¹ • (v' i - v i), 0)) 𝒰 (𝓝 (fderiv ℝ ζ (0, z) (e, 0))) :=
      ((fderiv ℝ ζ (0, z)).continuous.tendsto _).comp (he.prodMk_nhds tendsto_const_nhds)
    have k13 := (k7.sub k12).sub k10
    rw [sub_zero] at k13
    refine k13.congr' ?_
    filter_upwards [k6] with i hi
    rw [k11]
    simp only [G]
    rw [hi]; abel
  · have h1 : DifferentiableAt ℂ H z₀ := hH1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))
    have h2 := holCoord_deriv hK h0 hζ2 hζ0 hζK e w
    have h3 : DifferentiableAt ℝ (fun z => fderiv ℝ ζ (0, z) (e, 0)) z₀ := by
      have a1 : ContDiffAt ℝ (1 : ℕ) (fderiv ℝ ζ) (0, z₀) := hζ2.fderiv_right (by norm_num)
      exact ((ContDiffAt.comp z₀ (g := fderiv ℝ ζ) (f := fun z : ℂ => ((0 : E), z)) a1
        (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const).differentiableAt (by simp)
    have h4 : HasFDerivAt H ((fderiv ℂ H z₀).restrictScalars ℝ) z₀ := h1.hasFDerivAt.restrictScalars ℝ
    have h5 : fderiv ℝ (fun z => H z - fderiv ℝ ζ (0, z) (e, 0)) z₀ =
        (fderiv ℂ H z₀).restrictScalars ℝ - fderiv ℝ (fun z => fderiv ℝ ζ (0, z) (e, 0)) z₀ :=
      (h4.sub h3.hasFDerivAt).fderiv
    rw [h5]
    change fderiv ℂ H z₀ (Complex.I * w) - _ - Complex.I * (fderiv ℂ H z₀ w - _) = _
    have h6 : fderiv ℂ H z₀ (Complex.I * w) = Complex.I * fderiv ℂ H z₀ w := by
      rw [← smul_eq_mul, map_smul, smul_eq_mul]
    rw [h6]
    linear_combination -h2

end Plane

/-! ## 2. Functions on an annulus -/

/-- The mean values of a holomorphic function over the boundary circles of an annulus agree. -/
lemma circle_mean_eq {g : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hg : ∀ z, r ≤ ‖z‖ → ‖z‖ ≤ R → DifferentiableAt ℂ g z) :
    ∮ z in C(0, R), z⁻¹ • g z = ∮ z in C(0, r), z⁻¹ • g z := by
  have h := Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    (c := (0 : ℂ)) (f := g) hr hrR countable_empty (fun z hz => by
      obtain ⟨h1, h2⟩ := hz
      rw [mem_closedBall_zero_iff] at h1
      rw [mem_ball_zero_iff, not_lt] at h2
      exact (hg z h2 h1).continuousAt.continuousWithinAt) (fun z hz => by
      obtain ⟨⟨h1, h2⟩, -⟩ := hz
      rw [mem_ball_zero_iff] at h1
      rw [mem_closedBall_zero_iff, not_le] at h2
      exact hg z h2.le h1.le)
  simpa using h

/-- The mean value is close to a number to which the values are close. -/
lemma norm_circle_mean_sub_le {g : ℂ → ℂ} {r δ : ℝ} {a : ℂ} (hr : 0 < r)
    (hc : ∀ z, ‖z‖ = r → ContinuousAt g z) (h : ∀ z, ‖z‖ = r → ‖g z - a‖ ≤ δ) :
    ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ z in C(0, r), z⁻¹ • g z) - a‖ ≤ δ := by
  have hne : ∀ z ∈ sphere (0 : ℂ) r, z ≠ 0 := fun z hz h0 => by
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hz; exact hr.ne hz
  have i1 : CircleIntegrable (fun z => z⁻¹ • g z) 0 r := ContinuousOn.circleIntegrable hr.le fun z hz =>
    ((continuousAt_inv₀ (hne z hz)).smul (hc z (mem_sphere_zero_iff_norm.1 hz))).continuousWithinAt
  have i2 : CircleIntegrable (fun z : ℂ => z⁻¹ • a) 0 r := ContinuousOn.circleIntegrable hr.le fun z hz =>
    ((continuousAt_inv₀ (hne z hz)).smul continuousAt_const).continuousWithinAt
  have h1 : ∮ z in C(0, r), z⁻¹ • a = (2 * Real.pi * Complex.I : ℂ) • a := by
    rw [circleIntegral.integral_smul_const]
    congr 1
    simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) hr.ne'
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h2 : (2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ z in C(0, r), z⁻¹ • g z) - a =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, r), (z⁻¹ • g z - z⁻¹ • a) := by
    rw [circleIntegral.integral_sub i1 i2, h1, smul_sub, inv_smul_smul₀ hpi]
  rw [h2]
  have h3 := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (c := (0 : ℂ)) (R := r) (C := r⁻¹ * δ)
    (f := fun z => z⁻¹ • g z - z⁻¹ • a) hr.le fun z hz => by
      have hz' := mem_sphere_zero_iff_norm.1 hz
      rw [← smul_sub, norm_smul, norm_inv, hz']
      exact mul_le_mul_of_nonneg_left (h z hz') (inv_nonneg.2 hr.le)
  rwa [mul_inv_cancel_left₀ hr.ne'] at h3

/-- **The maximum principle on an annulus.** -/
lemma norm_le_of_annulus {g : ℂ → ℂ} {r R δ : ℝ}
    (hg : ∀ z, r ≤ ‖z‖ → ‖z‖ ≤ R → DifferentiableAt ℂ g z) (h1 : ∀ z, ‖z‖ = r → ‖g z‖ ≤ δ)
    (h2 : ∀ z, ‖z‖ = R → ‖g z‖ ≤ δ) {z : ℂ} (hz : r ≤ ‖z‖) (hz' : ‖z‖ ≤ R) : ‖g z‖ ≤ δ := by
  rcases hz.eq_or_lt with h | h
  · exact h1 z h.symm
  rcases hz'.eq_or_lt with h' | h'
  · exact h2 z h'
  have hcl : closure (ann r R) ⊆ {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} := closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ann r R) (isBounded_ball.subset
    (fun z hz => mem_ball_zero_iff.2 hz.2)) ⟨fun z hz => (hg z hz.1.le hz.2.le).differentiableWithinAt,
      fun z hz => (hg z (hcl hz).1 (hcl hz).2).continuousAt.continuousWithinAt⟩ (fun z hz => ?_)
    (subset_closure ⟨h, h'⟩)
  obtain ⟨a1, a2⟩ := hcl (frontier_subset_closure hz)
  rw [(isOpen_ann r R).frontier_eq] at hz
  rcases a1.eq_or_lt with a3 | a3
  · exact h1 z a3.symm
  · rcases a2.eq_or_lt with a4 | a4
    · exact h2 z a4
    · exact absurd ⟨a3, a4⟩ hz.2

/-- **The plumbing coordinates of a map which is close to the identity on the boundary circles of a neck.** Let `F`
be holomorphic on `{|c| / ρ ≤ |w| ≤ ρ}` and `F(w) F'(c / w) = c'`.  If `|F(w) - w| ≤ δ |w|` and `|F'(w) - w| ≤ δ |w|`
for `|w| = ρ`, then `|F(w) - w| ≤ 6 δ |w|` on the annulus. -/
theorem norm_sub_le_of_neck {F F' : ℂ → ℂ} {c c' : ℂ} {ρ δ : ℝ} (hc : c ≠ 0) (hρ : 0 < ρ) (hcρ : ‖c‖ / ρ ≤ ρ)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) (hF : ∀ w, ‖c‖ / ρ ≤ ‖w‖ → ‖w‖ ≤ ρ → DifferentiableAt ℂ F w)
    (hFF : ∀ w, ‖w‖ = ρ → F (c / w) * F' w = c') (h1 : ∀ w, ‖w‖ = ρ → ‖F w - w‖ ≤ δ * ‖w‖)
    (h2 : ∀ w, ‖w‖ = ρ → ‖F' w - w‖ ≤ δ * ‖w‖) {w : ℂ} (hw : ‖c‖ / ρ ≤ ‖w‖) (hw' : ‖w‖ ≤ ρ) :
    ‖F w - w‖ ≤ 6 * δ * ‖w‖ := by
  have hcn := norm_pos_iff.2 hc
  have hr : 0 < ‖c‖ / ρ := div_pos hcn hρ
  have hne : ∀ z : ℂ, ‖c‖ / ρ ≤ ‖z‖ → z ≠ 0 := fun z hz => norm_pos_iff.1 (hr.trans_le hz)
  set g : ℂ → ℂ := fun w => F w / w with hg
  have hgd : ∀ z, ‖c‖ / ρ ≤ ‖z‖ → ‖z‖ ≤ ρ → DifferentiableAt ℂ g z := fun z hz hz' =>
    (hF z hz hz').div differentiableAt_id (hne z hz)
  have hq : ∀ {u v : ℂ}, u ≠ 0 → ‖v - u‖ ≤ δ * ‖u‖ → ‖v / u - 1‖ ≤ δ := fun {u v} hu h => by
    rw [div_sub_one hu, norm_div, div_le_iff₀ (norm_pos_iff.2 hu)]; exact h
  have hout : ∀ z, ‖z‖ = ρ → ‖g z - 1‖ ≤ δ := fun z hz => hq (hne z (by rw [hz]; exact hcρ)) (h1 z hz)
  set κ := c' / c with hκ
  -- the values on the inner circle
  have hin : ∀ z, ‖z‖ = ‖c‖ / ρ → ‖g z - κ‖ ≤ 4 / 3 * δ * ‖κ‖ := fun z hz => by
    have hz0 := hne z hz.ge
    set u := c / z with hu
    have hun : ‖u‖ = ρ := by rw [hu, norm_div, hz]; field_simp
    have hu0 : u ≠ 0 := by rw [← norm_pos_iff, hun]; exact hρ
    have hcu : c / u = z := by rw [hu]; field_simp
    have a1 := hFF u hun
    rw [hcu] at a1
    have a2 := hq hu0 (h2 u hun)
    set q := F' u / u with hqd
    have a3 : 3 / 4 ≤ ‖q‖ := by
      have := norm_sub_norm_le (1 : ℂ) (1 - q)
      rw [norm_one, sub_sub_cancel, norm_sub_rev] at this
      linarith
    have hq0 : q ≠ 0 := norm_pos_iff.1 (by linarith)
    have a4 : g z * q = κ := by
      rw [hg, hqd, hκ, ← a1]
      have : z * u = c := by rw [hu]; field_simp
      rw [← this]; field_simp
    have a5 : g z - κ = κ * ((1 - q) / q) := by rw [← a4]; field_simp
    rw [a5, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [norm_div, norm_sub_rev]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  -- the mean values
  have m1 := norm_circle_mean_sub_le (g := g) hρ (fun z hz => (hgd z (by rw [hz]; exact hcρ) hz.le).continuousAt) hout
  have m2 := norm_circle_mean_sub_le (g := g) hr
    (fun z hz => (hgd z hz.ge (by rw [hz]; exact hcρ)).continuousAt) hin
  rw [circle_mean_eq hr hcρ hgd] at m1
  have m3 : ‖κ - 1‖ ≤ δ + 4 / 3 * δ * ‖κ‖ := by
    set M := (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, ‖c‖ / ρ), z⁻¹ • g z
    calc ‖κ - 1‖ = ‖(M - 1) - (M - κ)‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add m1 m2)
  have m4 : ‖κ‖ ≤ ‖κ - 1‖ + 1 := by
    have := norm_sub_norm_le κ 1; rw [norm_one] at this; linarith
  have m5 : ‖κ‖ ≤ 15 / 8 := by nlinarith [norm_nonneg κ]
  have m6 : 4 / 3 * δ * ‖κ‖ ≤ 5 / 2 * δ := by nlinarith
  have m7 : ‖g w - 1‖ ≤ 6 * δ := by
    refine norm_le_of_annulus (g := fun z => g z - 1) (fun z hz hz' => (hgd z hz hz').sub_const 1)
      (fun z hz => ?_) (fun z hz => (hout z hz).trans (by linarith)) hw hw'
    calc ‖g z - 1‖ = ‖(g z - κ) + (κ - 1)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith [hin z hz])
  have hw0 := hne w hw
  have m8 : F w - w = (g w - 1) * w := by rw [hg]; field_simp
  rw [m8, norm_mul]
  exact mul_le_mul_of_nonneg_right m7 (norm_nonneg _)

/-- The same for a node which is not glued. -/
theorem norm_sub_le_of_disc {F : ℂ → ℂ} {ρ δ : ℝ} (hρ : 0 < ρ)
    (hF : ∀ w, ‖w‖ ≤ ρ → DifferentiableAt ℂ F w) (hF0 : F 0 = 0) (h1 : ∀ w, ‖w‖ = ρ → ‖F w - w‖ ≤ δ * ‖w‖)
    {w : ℂ} (hw : ‖w‖ ≤ ρ) : ‖F w - w‖ ≤ δ * ‖w‖ := by
  set g : ℂ → ℂ := dslope (fun w => F w - w) 0 with hg
  have hd : ∀ w, ‖w‖ ≤ ρ → DifferentiableAt ℂ (fun w => F w - w) w := fun w hw => (hF w hw).sub differentiableAt_id
  have he : ∀ w, F w - w = w * g w := fun w => by
    have := sub_smul_dslope (fun w => F w - w) 0 w
    rw [hF0] at this
    simpa using this.symm
  have hcl : closure (ball (0 : ℂ) ρ) ⊆ closedBall 0 ρ := closure_ball_subset_closedBall
  have hgc : ContinuousOn g (closedBall 0 ρ) := by
    intro z hz
    by_cases h0 : z = 0
    · subst h0
      exact (continuousAt_dslope_same.2 (hd 0 (by simpa using hρ.le))).continuousWithinAt
    · exact ((continuousAt_dslope_of_ne h0).2 (hd z (mem_closedBall_zero_iff.1 hz)).continuousAt).continuousWithinAt
  have hgd : DifferentiableOn ℂ g (ball 0 ρ) := (Complex.differentiableOn_dslope (ball_mem_nhds 0 hρ)).2
    fun z hz => (hd z (mem_ball_zero_iff.1 hz).le).differentiableWithinAt
  have h2 : ‖g w‖ ≤ δ := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) ρ) isBounded_ball
      ⟨hgd, hgc.mono hcl⟩ (fun z hz => ?_) (by rw [closure_ball _ hρ.ne']; exact mem_closedBall_zero_iff.2 hw)
    rw [frontier_ball _ hρ.ne', mem_sphere_zero_iff_norm] at hz
    have h3 := h1 z hz
    rw [he, norm_mul, mul_comm] at h3
    exact le_of_mul_le_mul_right h3 (by rw [hz]; exact hρ)
  rw [he, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

end GWMemoir.General
