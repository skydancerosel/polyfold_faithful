import SFT.Building.StraightenDomainGerm

/-!
# The gluing parameters for varying coordinates at the nodal points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.19.

The surface `(S, j(v))` glued with the coordinates `h_x = G_x((τ, v), z_x)` and the gluing parameter `b` is isomorphic to a member `α_{(a', v')}`, `(a', v') = A(τ, (b, v))`, of the uniformizing
family.  For fixed `τ` the map `(b, v) ↦ A(τ, (b, v))` is invertible near `0`, and the inverse is smooth in `(τ, (a', v'))`, also at `a' = 0`: one has `A(τ, (0, v)) = (0, v)` and
`c(a'_x) = c(b_x) exp B_x`, with a smooth function `B_x`, and in the exponential gluing profile this gives `b_x` as a smooth function of `a'_x` and `exp B_x`, which is `0` for `a'_x = 0`.

* `exists_param_inverse`: the inverse function theorem in this form.
* `mulPar_mulPar`: the change of the gluing parameter by a constant factor.
* **`exists_discInverse`**: the inverse `N` of `A`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

/-! ## 1. The inverse function theorem -/

section Inverse

variable {P E ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]

/-- Let `A(τ, (b, v))` be smooth, `A(τ, (0, v)) = (0, v)`, and `b_e = R_e(τ, b, v, A(τ, (b, v))_e)` with `R_e(·, 0) = 0`. Then the differential of `(τ, (b, v)) ↦ (τ, A(τ, (b, v)))` is injective. -/
theorem injective_fderiv_param {A : P × ((ι → ℂ) × E) → (ι → ℂ) × E} {τ₀ : P} (hA : DifferentiableAt ℝ A (τ₀, 0))
    (h1 : ∀ᶠ y in 𝓝 (τ₀, (0 : (ι → ℂ) × E)), y.2.1 = 0 → A y = y.2) {R : ι → (P × ((ι → ℂ) × E)) × ℂ → ℂ} (hR : ∀ e, DifferentiableAt ℝ (R e) ((τ₀, 0), 0))
    (hR0 : ∀ e y, R e (y, 0) = 0) (h2 : ∀ e, ∀ᶠ y in 𝓝 (τ₀, (0 : (ι → ℂ) × E)), y.2.1 e = R e (y, (A y).1 e)) :
    Injective (fderiv ℝ (fun y : P × ((ι → ℂ) × E) => (y.1, A y)) (τ₀, 0)) := by
  set T := fderiv ℝ A (τ₀, 0) with hT
  have hT' : HasFDerivAt A T (τ₀, 0) := hA.hasFDerivAt
  have hA0 : A (τ₀, 0) = 0 := h1.self_of_nhds rfl
  have h3 : HasFDerivAt (fun y : P × ((ι → ℂ) × E) => (y.1, A y)) ((ContinuousLinearMap.fst ℝ P ((ι → ℂ) × E)).prod T) (τ₀, 0) := hasFDerivAt_fst.prodMk hT'
  rw [h3.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun δ hδ => ?_
  obtain ⟨δ₁, δb, δv⟩ := δ
  have e1 : δ₁ = 0 := congrArg Prod.fst hδ
  have e2 : T (δ₁, (δb, δv)) = 0 := congrArg Prod.snd hδ
  have e3 : δb = 0 := funext fun e => by
    let pe : ((ι → ℂ) × E) →L[ℝ] ℂ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) e).comp (ContinuousLinearMap.fst ℝ (ι → ℂ) E)
    have a1 : HasFDerivAt (fun y : P × ((ι → ℂ) × E) => (y, (A y).1 e)) ((ContinuousLinearMap.id ℝ (P × ((ι → ℂ) × E))).prod (pe.comp T)) (τ₀, 0) :=
      (hasFDerivAt_id _).prodMk (pe.hasFDerivAt.comp (τ₀, (0 : (ι → ℂ) × E)) hT')
    have a0 : ((fun y : P × ((ι → ℂ) × E) => (y, (A y).1 e)) (τ₀, 0)) = ((τ₀, 0), 0) := by
      change ((τ₀, 0), (A (τ₀, 0)).1 e) = _; rw [hA0]; rfl
    have a2 : HasFDerivAt (R e) (fderiv ℝ (R e) ((τ₀, 0), 0)) ((fun y : P × ((ι → ℂ) × E) => (y, (A y).1 e)) (τ₀, 0)) := by rw [a0]; exact (hR e).hasFDerivAt
    have a3 : HasFDerivAt (fun y : P × ((ι → ℂ) × E) => y.2.1 e) ((fderiv ℝ (R e) ((τ₀, 0), 0)).comp ((ContinuousLinearMap.id ℝ (P × ((ι → ℂ) × E))).prod (pe.comp T))) (τ₀, 0) :=
      (HasFDerivAt.comp (g := R e) (τ₀, (0 : (ι → ℂ) × E)) a2 a1).congr_of_eventuallyEq (h2 e)
    have a4 : HasFDerivAt (fun y : P × ((ι → ℂ) × E) => y.2.1 e) (pe.comp (ContinuousLinearMap.snd ℝ P ((ι → ℂ) × E))) (τ₀, 0) :=
      (pe.comp (ContinuousLinearMap.snd ℝ P ((ι → ℂ) × E))).hasFDerivAt
    have a5 := congrArg (fun S : (P × ((ι → ℂ) × E)) →L[ℝ] ℂ => S (δ₁, (δb, δv))) (a4.unique a3)
    have a6 : pe (T (δ₁, (δb, δv))) = 0 := by rw [e2, map_zero]
    have a7 : δb e = fderiv ℝ (R e) ((τ₀, 0), 0) ((δ₁, (δb, δv)), pe (T (δ₁, (δb, δv)))) := a5
    -- `R_e` vanishes for `n = 0`
    have b1 : HasFDerivAt (fun y : P × ((ι → ℂ) × E) => R e (y, (0 : ℂ))) ((fderiv ℝ (R e) ((τ₀, 0), 0)).comp (ContinuousLinearMap.inl ℝ (P × ((ι → ℂ) × E)) ℂ)) (τ₀, 0) :=
      HasFDerivAt.comp (g := R e) (τ₀, (0 : (ι → ℂ) × E)) (hR e).hasFDerivAt (hasFDerivAt_prodMk_left _ _)
    have b2 : HasFDerivAt (fun y : P × ((ι → ℂ) × E) => R e (y, (0 : ℂ))) (0 : (P × ((ι → ℂ) × E)) →L[ℝ] ℂ) (τ₀, 0) := by
      have : (fun y : P × ((ι → ℂ) × E) => R e (y, (0 : ℂ))) = fun _ => 0 := funext (hR0 e)
      rw [this]; exact hasFDerivAt_const _ _
    have b3 := congrArg (fun S : (P × ((ι → ℂ) × E)) →L[ℝ] ℂ => S (δ₁, (δb, δv))) (b1.unique b2)
    rw [a7, a6]; exact b3
  have e4 : δv = 0 := by
    let i : E →L[ℝ] P × ((ι → ℂ) × E) := (ContinuousLinearMap.inr ℝ P ((ι → ℂ) × E)).comp (ContinuousLinearMap.inr ℝ (ι → ℂ) E)
    have a1 : HasFDerivAt (fun v : E => ((τ₀, ((0 : ι → ℂ), v)) : P × ((ι → ℂ) × E))) i 0 :=
      (hasFDerivAt_prodMk_right τ₀ ((0 : ι → ℂ), (0 : E))).comp (0 : E) (hasFDerivAt_prodMk_right (0 : ι → ℂ) (0 : E))
    have a2 : HasFDerivAt (fun v : E => A (τ₀, ((0 : ι → ℂ), v))) (T.comp i) 0 := HasFDerivAt.comp (g := A) (0 : E) hT' a1
    have a3 : HasFDerivAt (fun v : E => A (τ₀, ((0 : ι → ℂ), v))) (ContinuousLinearMap.inr ℝ (ι → ℂ) E) 0 :=
      (hasFDerivAt_prodMk_right (0 : ι → ℂ) (0 : E)).congr_of_eventuallyEq ((a1.continuousAt.eventually h1).mono fun v h => h rfl)
    have a4 := congrArg (fun S : E →L[ℝ] (ι → ℂ) × E => S δv) (a2.unique a3)
    have a5 : T (δ₁, (δb, δv)) = ((0 : ι → ℂ), δv) := by rw [e1, e3]; exact a4
    exact (congrArg Prod.snd a5).symm.trans (congrArg Prod.snd e2)
  rw [e1, e3, e4]; rfl

/-- **The inverse function theorem with parameters**: under the hypotheses of `injective_fderiv_param` there is a smooth function `N(τ, o)` near `(τ₀, 0)` with `A(τ, N(τ, o)) = o` and
`N(τ, A(τ, (b, v))) = (b, v)`. -/
theorem exists_param_inverse {A : P × ((ι → ℂ) × E) → (ι → ℂ) × E} {τ₀ : P} (hA : ∀ᶠ y in 𝓝 (τ₀, (0 : (ι → ℂ) × E)), ContDiffAt ℝ ∞ A y)
    (h1 : ∀ᶠ y in 𝓝 (τ₀, (0 : (ι → ℂ) × E)), y.2.1 = 0 → A y = y.2) {R : ι → (P × ((ι → ℂ) × E)) × ℂ → ℂ} (hR : ∀ e, DifferentiableAt ℝ (R e) ((τ₀, 0), 0))
    (hR0 : ∀ e y, R e (y, 0) = 0) (h2 : ∀ e, ∀ᶠ y in 𝓝 (τ₀, (0 : (ι → ℂ) × E)), y.2.1 e = R e (y, (A y).1 e)) :
    ∃ N : P × ((ι → ℂ) × E) → (ι → ℂ) × E, (∀ᶠ y in 𝓝 (τ₀, (0 : (ι → ℂ) × E)), ContDiffAt ℝ ∞ N y) ∧ N (τ₀, 0) = 0 ∧
      (∀ᶠ y in 𝓝 (τ₀, (0 : (ι → ℂ) × E)), A (y.1, N y) = y.2) ∧ ∀ᶠ y in 𝓝 (τ₀, (0 : (ι → ℂ) × E)), N (y.1, A y) = y.2 := by
  let Φ : P × ((ι → ℂ) × E) → P × ((ι → ℂ) × E) := fun y => (y.1, A y)
  have hA0 : A (τ₀, 0) = 0 := h1.self_of_nhds rfl
  have hΦ0 : Φ (τ₀, 0) = (τ₀, 0) := Prod.ext rfl hA0
  have hΦ : ∀ᶠ y in 𝓝 (τ₀, (0 : (ι → ℂ) × E)), ContDiffAt ℝ ∞ Φ y := hA.mono fun y h => contDiffAt_fst.prodMk h
  have hinj := injective_fderiv_param (hA.self_of_nhds.differentiableAt (by simp)) h1 hR hR0 h2
  let e₀ : (P × ((ι → ℂ) × E)) ≃L[ℝ] (P × ((ι → ℂ) × E)) := (LinearEquiv.ofInjectiveEndo (fderiv ℝ Φ (τ₀, 0) : (P × ((ι → ℂ) × E)) →ₗ[ℝ] _) hinj).toContinuousLinearEquiv
  have he₀ : (e₀ : (P × ((ι → ℂ) × E)) →L[ℝ] _) = fderiv ℝ Φ (τ₀, 0) := ContinuousLinearMap.ext fun v => rfl
  have hd : HasFDerivAt Φ (e₀ : (P × ((ι → ℂ) × E)) →L[ℝ] _) (τ₀, 0) := by rw [he₀]; exact (hΦ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  let H := hΦ.self_of_nhds.toOpenPartialHomeomorph Φ hd (by simp)
  have hH : ⇑H = Φ := hΦ.self_of_nhds.toOpenPartialHomeomorph_coe hd (by simp)
  have hs : (τ₀, (0 : (ι → ℂ) × E)) ∈ H.source := hΦ.self_of_nhds.mem_toOpenPartialHomeomorph_source hd (by simp)
  have ht : (τ₀, (0 : (ι → ℂ) × E)) ∈ H.target := by have := H.map_source hs; rwa [hH, hΦ0] at this
  have hs0 : H.symm (τ₀, 0) = (τ₀, 0) := by have := H.left_inv hs; rwa [hH, hΦ0] at this
  have hc : ContinuousAt H.symm (τ₀, 0) := H.continuousAt_symm ht
  have hc' : Tendsto H.symm (𝓝 (τ₀, 0)) (𝓝 (τ₀, 0)) := by have := hc.tendsto; rwa [hs0] at this
  have hinv : ∀ᶠ y in 𝓝 (τ₀, (0 : (ι → ℂ) × E)), ∃ e : (P × ((ι → ℂ) × E)) ≃L[ℝ] (P × ((ι → ℂ) × E)), (e : (P × ((ι → ℂ) × E)) →L[ℝ] _) = fderiv ℝ Φ y := by
    have a1 : ContinuousAt (fderiv ℝ Φ) (τ₀, 0) := (hΦ.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt
    exact a1.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e₀, he₀⟩)
  have hfst : ∀ᶠ y in 𝓝 (τ₀, (0 : (ι → ℂ) × E)), Φ (H.symm y) = y := by
    filter_upwards [H.open_target.mem_nhds ht] with y hy
    rw [← hH]; exact H.right_inv hy
  refine ⟨fun y => (H.symm y).2, ?_, congrArg Prod.snd hs0, ?_, ?_⟩
  · filter_upwards [hc'.eventually hΦ, hc'.eventually hinv, H.open_target.mem_nhds ht] with y a1 ⟨e, a2⟩ a3
    refine contDiffAt_snd.comp y (H.contDiffAt_symm a3 (f₀' := e) ?_ (by rw [hH]; exact a1))
    rw [a2, hH]; exact (a1.differentiableAt (by simp)).hasFDerivAt
  · filter_upwards [hfst] with y hy
    have a1 : (H.symm y).1 = y.1 := (congrArg Prod.fst hy : (Φ (H.symm y)).1 = y.1)
    rw [← a1]; exact (congrArg Prod.snd hy : (Φ (H.symm y)).2 = y.2)
  · filter_upwards [H.open_source.mem_nhds hs] with y hy
    have := H.left_inv hy
    rw [hH] at this
    exact congrArg Prod.snd this

end Inverse

/-! ## 2. The gluing parameters -/

/-- Multiplication of the gluing constant by `u` and by `u⁻¹`. -/
theorem mulPar_mulPar {a u : ℂ} (hu : u ≠ 0) (h : ‖gluingConst a * u‖ < 1) (h' : ‖gluingConst a‖ < 1) : mulPar (mulPar (a, u), u⁻¹) = a := by
  have h1 : gluingConst (mulPar (a, u)) * u⁻¹ = gluingConst a := by rw [gluingConst_mulPar hu h, mul_assoc, mul_inv_cancel₀ hu, mul_one]
  exact (mulPar_unique (inv_ne_zero hu) (by rwa [h1]) h1.symm).symm

section Disc

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {O : Set (P × F.𝔡.E)} {hO : IsOpen O} {B : NodalDiscs α.X (P × F.𝔡.E) O} {l : SphereScale}

/-- **The inverse of the parameters**: for the germ of `exists_discGerm`, `A(y) = μ(discPar y)`, there is a smooth function `N(τ, o)` near `(τ₀, 0)` with `A(τ, N(τ, o)) = o`,
`N(τ, A(τ, (b, v))) = (b, v)`, and `N(τ, (a, v))_e = 0` if and only if `a_e = 0`. -/
theorem exists_discInverse {τ₀ : P} (hl : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), DiscGood F hO B l y) {μ : DomainPar (inner F.𝒟 l) α.marks → F.O}
    {f : ∀ t : DomainPar (inner F.𝒟 l) α.marks, (inner F.𝒟 l).Glued (GluingProfile.exponential.par t.1) → F.𝒟.Glued (F.c .exponential (μ t))}
    (hμ : ∀ᶠ t in 𝓝 (discPar F hO B l (τ₀, 0)), IsSmoothGermAt .exponential (markLabel α) F μ f t)
    (h0 : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), y.2.1 = 0 → (μ (discPar F hO B l y)).1 = y.2 ∧
      ∀ p, f (discPar F hO B l y) ((inner F.𝒟 l).proj (GluingProfile.exponential.par (discPar F hO B l y).1) p) =
        F.𝒟.proj (F.c .exponential (μ (discPar F hO B l y))) ((B.diffeo F.𝒟 hO (discW F y)).symm p)) :
    ∃ N : P × F.Param → F.Param, (∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ContDiffAt ℝ ∞ N y) ∧ N (τ₀, 0) = 0 ∧
      (∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), (μ (discPar F hO B l (y.1, N y))).1 = y.2) ∧
      (∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), N (y.1, (μ (discPar F hO B l y)).1) = y.2) ∧
      ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ e, (N y).1 e = 0 ↔ y.2.1 e = 0 := by
  have hτ : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), SmoothInto (discPar F hO B l) y := hl.eventually_nhds.mono fun y h => smoothInto_discPar h
  have hg0 := hl.self_of_nhds
  have hsm : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ContDiffAt ℝ ∞ (fun y => (μ (discPar F hO B l y)).1) y := by
    filter_upwards [hτ.self_of_nhds.continuousAt.eventually hμ, hτ] with y a1 a2 using (a1.smooth _ _ y rfl a2).1
  obtain ⟨hA0, hf0⟩ := h0.self_of_nhds rfl
  -- the constants
  have hc : ∀ e : α.X.nodes, ∃ Bf : P × F.Param → ℂ, (∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ContDiffAt ℝ ∞ Bf y) ∧
      ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), gluingConst ((μ (discPar F hO B l y)).1.1 e) = gluingConst (y.2.1 e) * Complex.exp (Bf y) := fun e => by
    obtain ⟨x, rfl⟩ := exists_nodeOf e
    have hx : ∀ x : nodalPts α.X, f (discPar F hO B l (τ₀, 0)) ((inner F.𝒟 l).proj (GluingProfile.exponential.par (discPar F hO B l (τ₀, 0)).1) x.1) =
        F.𝒟.proj (F.c .exponential (μ (discPar F hO B l (τ₀, 0)))) x.1 := fun x =>
      (hf0 x.1).trans (congrArg _ ((B.diffeo_symm_apply hg0.memW _).trans (B.symm.move_node hg0.memW x)))
    obtain ⟨A, Bf, U, ρ, -, -, -, a1, -, -, -, a2⟩ := exists_neck_holo (x := x) (y := x) hμ hτ ((discPar_at hg0 x).trans gluingConst_zero) (at_eq_zero (congrArg Prod.fst hA0) x) (hx x) (hx (partner x))
    refine ⟨Bf, a1, ?_⟩
    filter_upwards [a2, hl] with y b1 b2
    have b3 := b1.1
    rw [discPar_at b2] at b3
    exact b3
  choose Bf hB hc using hc
  -- all gluing constants near `0` are small
  have hsmall : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ e, ‖gluingConst (y.2.1 e)‖ < 1 := eventually_all.2 fun e => by
    have : ContinuousAt (fun y : P × F.Param => ‖gluingConst (y.2.1 e)‖) (τ₀, 0) :=
      ((contDiff_gluingConst.continuous.comp ((continuous_apply e).comp (continuous_fst.comp continuous_snd))).norm).continuousAt
    exact this.eventually (gt_mem_nhds (by change ‖gluingConst 0‖ < 1; rw [gluingConst_zero, norm_zero]; exact one_pos))
  let R : α.X.nodes → (P × F.Param) × ℂ → ℂ := fun e q => mulPar (q.2, Complex.exp (-Bf e q.1))
  obtain ⟨N, b1, b2, b3, b4⟩ := exists_param_inverse (A := fun y => (μ (discPar F hO B l y)).1) hsm (h0.mono fun y h h' => (h h').1) (R := R) (fun e => by
      have a1 : ContDiffAt ℝ ∞ (fun q : (P × F.Param) × ℂ => (q.2, Complex.exp (-Bf e q.1))) ((τ₀, 0), 0) :=
        contDiffAt_snd.prodMk (Complex.contDiff_exp.contDiffAt.comp _ (ContDiffAt.comp ((τ₀, (0 : F.Param)), (0 : ℂ)) (g := Bf e) (hB e).self_of_nhds contDiffAt_fst).neg)
      exact (ContDiffAt.comp ((τ₀, (0 : F.Param)), (0 : ℂ)) (g := mulPar) (contDiffAt_mulPar (Complex.exp_ne_zero _) (by rw [gluingConst_zero, zero_mul, norm_zero]; exact one_pos)) a1).differentiableAt (by simp))
    (fun e y => mulPar_zero_left _) (fun e => by
      filter_upwards [hc e, hsmall] with y a1 a2
      have a3 : gluingConst (y.2.1 e) = gluingConst ((μ (discPar F hO B l y)).1.1 e) * Complex.exp (-Bf e y) := by
        rw [a1, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      exact mulPar_unique (Complex.exp_ne_zero _) (by rw [← a3]; exact a2 e) a3)
  refine ⟨N, b1, b2, b3, b4, ?_⟩
  have hN : Tendsto (fun y : P × F.Param => (y.1, N y)) (𝓝 (τ₀, 0)) (𝓝 (τ₀, 0)) := by
    have := (continuousAt_fst (p := (τ₀, (0 : F.Param)))).prodMk b1.self_of_nhds.continuousAt
    have h' := this.tendsto
    rwa [b2] at h'
  filter_upwards [b3, hN.eventually (eventually_all.2 hc)] with y a1 a2 e
  have a3 := a2 e
  rw [a1] at a3
  rw [← gluingConst_eq_zero_iff, ← gluingConst_eq_zero_iff (a := y.2.1 e), a3, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)]

end Disc

end SFT
