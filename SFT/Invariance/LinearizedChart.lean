import SFT.Perturbation.ProductPositionCylVarSection

/-!
# The linearized operator in coordinates of `Q`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 9; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.7.

The operator `D_u ξ = dξ + (DK(u) ξ) du ∘ j + K(u) dξ ∘ j` is written in the space `ℝ × ℝ^N`, in which `ℝ × Q` is embedded. Let `Ψ : E → ℝ^N` be a parametrization of `Q`, for instance the inverse of a chart or a covering of `Q` followed by the embedding, and let `I` be the almost complex structure on `ℝ × E` with `K(Ψ) ∘ (1 × DΨ) = (1 × DΨ) ∘ I`. If `u = (1 × Ψ)(û)` is holomorphic and `ξ = (1 × DΨ(û)) ξ̂`, then

  `D_u ξ (v) = (1 × DΨ(û)) (dξ̂(v) + (DI(û) ξ̂)(dû(j v)) + I(û) dξ̂(j v))`.

* `par1 T`: the map `1 × T`; `chart_identity`: the identity for the derivatives at a point.
* `linK K U ξ`: the operator `D_u ξ` for maps to `ℝ × V`; **`linK_chart`**: the formula above.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The map `1 × T` of `ℝ × E` to `ℝ × V`. -/
def par1 (T : E →L[ℝ] V) : ℝ × E →L[ℝ] ℝ × V := (ContinuousLinearMap.id ℝ ℝ).prodMap T

@[simp] theorem par1_apply (T : E →L[ℝ] V) (w : ℝ × E) : par1 T w = (w.1, T w.2) := rfl

/-- **The identity at a point.** -/
theorem chart_identity {Ψ : E → V} {x : E} (hΨ : ContDiffAt ℝ 2 Ψ x) {K : V → ℝ × V →L[ℝ] ℝ × V} (hK : DifferentiableAt ℝ K (Ψ x)) {I : E → ℝ × E →L[ℝ] ℝ × E} (hI : DifferentiableAt ℝ I x)
    (hr : ∀ᶠ z in 𝓝 x, ∀ w, K (Ψ z) (par1 (fderiv ℝ Ψ z) w) = par1 (fderiv ℝ Ψ z) (I z w)) {w₁ w₂ : ℝ × E} (hol : w₁ + I x w₂ = 0) (ζ z₁ z₂ : ℝ × E) :
    par1 (fderiv ℝ Ψ x) z₁ + (0, fderiv ℝ (fderiv ℝ Ψ) x w₁.2 ζ.2) + (fderiv ℝ K (Ψ x) (fderiv ℝ Ψ x ζ.2) (par1 (fderiv ℝ Ψ x) w₂) + K (Ψ x) (par1 (fderiv ℝ Ψ x) z₂ + (0, fderiv ℝ (fderiv ℝ Ψ) x w₂.2 ζ.2))) =
      par1 (fderiv ℝ Ψ x) (z₁ + (fderiv ℝ I x ζ.2 w₂ + I x z₂)) := by
  have hd : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) x) x := ((hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hsym : ∀ a b, fderiv ℝ (fderiv ℝ Ψ) x a b = fderiv ℝ (fderiv ℝ Ψ) x b a := fun a b => (hΨ.isSymmSndFDerivAt (by simp)) a b
  -- the derivatives along the line `x + τ ζ`
  have hl : HasDerivAt (fun τ : ℝ => x + τ • ζ.2) ζ.2 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ζ.2).const_add x
  have e0 : x + (0 : ℝ) • ζ.2 = x := by rw [zero_smul, add_zero]
  have k1 : HasDerivAt (fun τ : ℝ => fderiv ℝ Ψ (x + τ • ζ.2)) (fderiv ℝ (fderiv ℝ Ψ) x ζ.2) 0 := hd.comp_hasDerivAt_of_eq (0 : ℝ) hl e0.symm
  have k2 : HasDerivAt (fun τ : ℝ => Ψ (x + τ • ζ.2)) (fderiv ℝ Ψ x ζ.2) 0 := (hΨ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl e0.symm
  have k3 : HasDerivAt (fun τ : ℝ => K (Ψ (x + τ • ζ.2))) (fderiv ℝ K (Ψ x) (fderiv ℝ Ψ x ζ.2)) 0 := hK.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) k2 (by rw [e0])
  have k4 : HasDerivAt (fun τ : ℝ => I (x + τ • ζ.2)) (fderiv ℝ I x ζ.2) 0 := hI.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl e0.symm
  have p1 : HasDerivAt (fun τ : ℝ => par1 (fderiv ℝ Ψ (x + τ • ζ.2)) w₂) (0, fderiv ℝ (fderiv ℝ Ψ) x ζ.2 w₂.2) 0 := by
    have := k1.clm_apply (hasDerivAt_const (0 : ℝ) w₂.2)
    rw [map_zero, add_zero] at this
    exact (hasDerivAt_const (0 : ℝ) w₂.1).prodMk this
  have p2 := k3.clm_apply p1
  have p3 : HasDerivAt (fun τ : ℝ => I (x + τ • ζ.2) w₂) (fderiv ℝ I x ζ.2 w₂) 0 := by
    have := k4.clm_apply (hasDerivAt_const (0 : ℝ) w₂)
    rwa [map_zero, add_zero] at this
  have p4 : HasDerivAt (fun τ : ℝ => par1 (fderiv ℝ Ψ (x + τ • ζ.2)) (I (x + τ • ζ.2) w₂)) ((fderiv ℝ I x ζ.2 w₂).1, fderiv ℝ (fderiv ℝ Ψ) x ζ.2 (I x w₂).2 + fderiv ℝ Ψ x (fderiv ℝ I x ζ.2 w₂).2) 0 := by
    have h2 : HasDerivAt (fun τ : ℝ => (I (x + τ • ζ.2) w₂).2) (fderiv ℝ I x ζ.2 w₂).2 0 := (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt (0 : ℝ) p3
    have h1 : HasDerivAt (fun τ : ℝ => (I (x + τ • ζ.2) w₂).1) (fderiv ℝ I x ζ.2 w₂).1 0 := (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt (0 : ℝ) p3
    have h3 := k1.clm_apply h2
    simp only [e0] at h3
    exact h1.prodMk h3
  have hev : ∀ᶠ τ : ℝ in 𝓝 0, x + τ • ζ.2 ∈ {z | ∀ w, K (Ψ z) (par1 (fderiv ℝ Ψ z) w) = par1 (fderiv ℝ Ψ z) (I z w)} := by
    have h1 := hl.continuousAt.tendsto
    rw [e0] at h1
    exact h1.eventually hr
  have key := (p2.congr_of_eventuallyEq (hev.mono fun τ h => (h w₂).symm)).unique p4
  simp only [e0] at key
  have h0 := hr.self_of_nhds
  have hw : w₁ = -I x w₂ := eq_neg_of_add_eq_zero_left hol
  have h5 : fderiv ℝ (fderiv ℝ Ψ) x w₁.2 ζ.2 = -fderiv ℝ (fderiv ℝ Ψ) x ζ.2 (I x w₂).2 := by rw [hsym, hw, Prod.snd_neg, map_neg]
  have h6 : fderiv ℝ (fderiv ℝ Ψ) x w₂.2 ζ.2 = fderiv ℝ (fderiv ℝ Ψ) x ζ.2 w₂.2 := hsym _ _
  have h7 : fderiv ℝ K (Ψ x) (fderiv ℝ Ψ x ζ.2) (par1 (fderiv ℝ Ψ x) w₂) = ((fderiv ℝ I x ζ.2 w₂).1, fderiv ℝ (fderiv ℝ Ψ) x ζ.2 (I x w₂).2 + fderiv ℝ Ψ x (fderiv ℝ I x ζ.2 w₂).2) - K (Ψ x) (0, fderiv ℝ (fderiv ℝ Ψ) x ζ.2 w₂.2) := eq_sub_of_add_eq key
  rw [h7, h5, h6, map_add, h0]
  refine Prod.ext ?_ ?_
  · simp only [par1_apply, Prod.fst_add, Prod.fst_sub]; ring
  · simp only [par1_apply, Prod.snd_add, Prod.snd_sub, map_add]; abel

variable (X : NodedSurface)

/-- **The linearized operator** `dξ + (DK(U) ξ) dU ∘ j + K(U) dξ ∘ j` for maps to `ℝ × V`, where `K` does not depend on `ℝ`. -/
def linK (K : V → ℝ × V →L[ℝ] ℝ × V) (U ξ : X.S → ℝ × V) (y : X.S) (v : E2) : ℝ × V :=
  X.d ξ y v + (fderiv ℝ K (U y).2 (ξ y).2 (X.d U y (X.j.J y v)) + K (U y).2 (X.d ξ y (X.j.J y v)))

/-- **The linearized operator in coordinates.** -/
theorem linK_chart {Ψ : E → V} {K : V → ℝ × V →L[ℝ] ℝ × V} {I : E → ℝ × E →L[ℝ] ℝ × E} {û η : X.S → ℝ × E} {y : X.S} (hΨ : ContDiffAt ℝ 2 Ψ (û y).2) (hK : DifferentiableAt ℝ K (Ψ (û y).2)) (hI : DifferentiableAt ℝ I (û y).2)
    (hr : ∀ᶠ z in 𝓝 (û y).2, ∀ w, K (Ψ z) (par1 (fderiv ℝ Ψ z) w) = par1 (fderiv ℝ Ψ z) (I z w)) (hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × E) û y) (hη : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × E) η y)
    {v : E2} (hol : X.d û y v + I (û y).2 (X.d û y (X.j.J y v)) = 0) {U ξ : X.S → ℝ × V} (hU : U =ᶠ[𝓝 y] fun z => ((û z).1, Ψ (û z).2)) (hξ : ξ =ᶠ[𝓝 y] fun z => par1 (fderiv ℝ Ψ (û z).2) (η z)) :
    linK X K U ξ y v = par1 (fderiv ℝ Ψ (û y).2) (linK X I û η y v) := by
  have hd : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) (û y).2) (û y).2 := ((hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have d1 : ∀ v, X.d U y v = par1 (fderiv ℝ Ψ (û y).2) (X.d û y v) := fun v => by
    have a1 : HasFDerivAt (fun p : ℝ × E => (p.1, Ψ p.2)) (par1 (fderiv ℝ Ψ (û y).2)) (û y) := hasFDerivAt_fst.prodMk ((hΨ.differentiableAt (by norm_num)).hasFDerivAt.comp (û y) hasFDerivAt_snd)
    have a2 := (HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ × E)) y a1.hasMFDerivAt hu.hasMFDerivAt).congr_of_eventuallyEq hU
    exact congrArg (fun T : E2 →L[ℝ] ℝ × V => T v) a2.mfderiv
  have d2 : ∀ v, X.d ξ y v = par1 (fderiv ℝ Ψ (û y).2) (X.d η y v) + (0, fderiv ℝ (fderiv ℝ Ψ) (û y).2 (X.d û y v).2 (η y).2) := fun v => by
    have a0 : HasFDerivAt (fun p : (ℝ × E) × (ℝ × E) => fderiv ℝ Ψ p.1.2) ((fderiv ℝ (fderiv ℝ Ψ) (û y).2).comp ((ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.fst ℝ (ℝ × E) (ℝ × E)))) (û y, η y) :=
      HasFDerivAt.comp (û y, η y) hd ((ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.fst ℝ (ℝ × E) (ℝ × E))).hasFDerivAt
    have a1 := a0.clm_apply ((ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ (ℝ × E) (ℝ × E))).hasFDerivAt
    have a2 := ((ContinuousLinearMap.fst ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ (ℝ × E) (ℝ × E))).hasFDerivAt.prodMk a1 (x := (û y, η y))
    have a3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, (ℝ × E) × (ℝ × E)) (fun z => (û z, η z)) y ((X.d û y).prod (X.d η y)) := ⟨hu.hasMFDerivAt.1.prodMk hη.hasMFDerivAt.1, hu.hasMFDerivAt.2.prodMk hη.hasMFDerivAt.2⟩
    have a4 := (HasMFDerivAt.comp (I' := 𝓘(ℝ, (ℝ × E) × (ℝ × E))) (g := fun p : (ℝ × E) × (ℝ × E) => (p.2.1, fderiv ℝ Ψ p.1.2 p.2.2)) y a2.hasMFDerivAt a3).congr_of_eventuallyEq hξ
    refine (congrArg (fun T : E2 →L[ℝ] ℝ × V => T v) a4.mfderiv).trans (Prod.ext ?_ ?_)
    · exact (add_zero _).symm
    · rfl
  have e1 : (U y).2 = Ψ (û y).2 := congrArg Prod.snd hU.self_of_nhds
  have e2 : (ξ y).2 = fderiv ℝ Ψ (û y).2 (η y).2 := congrArg Prod.snd hξ.self_of_nhds
  rw [linK, d1, d2, d2, e1, e2]
  exact chart_identity hΨ hK hI hr hol (η y) (X.d η y v) (X.d η y (X.j.J y v))

/-- The operator of a parameter of a chart of the space of buildings is of this form. -/
theorem ChartData.linV_eq_linK {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
    {X : ChartData δ} (𝒜 : SFT.Fredholm.Ambient J (SFT.Filler.emC X.L)) (ξ : X.Srf.S → ℝ × (Fin X.N → ℝ)) (y : X.Srf.S) (v : E2) :
    SFT.Perturbation.Change.linV (X := X) 𝒜 ξ y v = linK X.Srf 𝒜.aK (SFT.Filler.glW X X.center) ξ y v := rfl

end SFT
