import SFT.Building.FilledCoreSolve

/-!
# The term of order zero at a centre which is not holomorphic

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3 and Lecture 11.

If `β = ½ (dU(v) + J̃ dU(jv))` is not zero at the centre `U = (a₀, Φ(u₀))`, the derivative of the filled section contains the derivative of the change of the fibre, applied to `β`.

* `dG`: the derivative of the maps `fibG w u χ` of the fibres in `w`, at `w = u`; `cenS = P (dG_0 - dG_χ)`, which is `0` for `χ = 0`.
* `Ambient.zB_eq_add`: the anti-linear part of the term of order zero, for any `(T, w)`.
* **`aP_dG_zero`**: for `χ = 0` the derivative of the change of the fibre is this correction; so only `cenS` remains.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt

noncomputable section

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}

/-! ## 1. The algebra at a point -/

section Alg

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ψ : Q → ι → ℝ} (𝒜 : Ambient J Ψ) {q : Q}

/-- `zA(w) h = P D(J̃ P)(h) w` on tangent vectors. -/
theorem zA_eq_dK {w h : ℝ × (ι → ℝ)} (hw : 𝒜.aP (Ψ q) w = w) (hh : 𝒜.aP (Ψ q) h = h) : 𝒜.zA (Ψ q) w h = 𝒜.aP (Ψ q) (fderiv ℝ 𝒜.aK (Ψ q) h.2 w) := by
  have e2 := ((𝒜.hasFDerivAt_A (Ψ q)).clm_comp (𝒜.hasFDerivAt_aP (Ψ q))).fderiv
  rw [𝒜.zA_apply, show 𝒜.aK = fun v => (𝒜.A v).comp (𝒜.aP v) from rfl, e2, ← 𝒜.fderiv_aP_symm hh hw, 𝒜.dA_apply, 𝒜.dP_apply]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  rw [hw]

/-- The derivative of `K² = -P` along `Q`. -/
theorem aP_dK_aK {w h : ℝ × (ι → ℝ)} (hw : 𝒜.aP (Ψ q) w = w) (hh : 𝒜.aP (Ψ q) h = h) :
    𝒜.aP (Ψ q) (fderiv ℝ 𝒜.aK (Ψ q) h.2 (𝒜.aK (Ψ q) w)) = -𝒜.aK (Ψ q) (fderiv ℝ 𝒜.aK (Ψ q) h.2 w) := by
  have h3 := 𝒜.aP_dP hh hw
  obtain ⟨a, ξ, rfl⟩ := 𝒜.exists_tv_of hh
  have h1 := 𝒜.fderiv_const (g := fun v => 𝒜.aK v (𝒜.aK v w) + 𝒜.aP v w) (c := 0)
    ((𝒜.contDiff_aK.clm_apply (𝒜.contDiff_aK.clm_apply contDiff_const)).add (𝒜.contDiff_aP.clm_apply contDiff_const)) (fun q => by rw [𝒜.aK_aK, neg_add_cancel]) q ξ
  have dK := (𝒜.contDiff_aK.differentiable (by simp) (Ψ q)).hasFDerivAt
  have d1 := dK.clm_apply (hasFDerivAt_const w (Ψ q))
  have d2 := (dK.clm_apply d1).add ((𝒜.hasFDerivAt_aP (Ψ q)).clm_apply (hasFDerivAt_const w (Ψ q)))
  have h2 := congrArg (fun L : (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) => L (tanMap E Ψ q ξ)) d2.fderiv
  have h4 := h2.symm.trans h1
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_zero, zero_add] at h4
  have h5 := congrArg (𝒜.aP (Ψ q)) h4
  rw [map_add, map_add, map_zero, 𝒜.aP_aK] at h5
  rw [𝒜.dP_apply] at h3
  change 𝒜.aP (Ψ q) (fderiv ℝ 𝒜.aK (Ψ q) (tanMap E Ψ q ξ) (𝒜.aK (Ψ q) w)) = -𝒜.aK (Ψ q) (fderiv ℝ 𝒜.aK (Ψ q) (tanMap E Ψ q ξ) w)
  change 𝒜.aP (Ψ q) (fderiv ℝ 𝒜.aP (Ψ q) (tanMap E Ψ q ξ) w) = 0 at h3
  rw [h3, add_zero] at h5
  exact eq_neg_of_add_eq_zero_right h5

/-- **The anti-linear part of the term of order zero** for tangent vectors `T`, `w` with `T + J̃ w = 2 β`. -/
theorem zB_eq_add {T w h β : ℝ × (ι → ℝ)} (hw : 𝒜.aP (Ψ q) w = w) (e : T + 𝒜.A (Ψ q) w = (2 : ℝ) • β) (hh : 𝒜.aP (Ψ q) h = h) :
    𝒜.zB (Ψ q) (T, w) h = (1 / 2 : ℝ) • 𝒜.zA (Ψ q) w h - (1 / 2 : ℝ) • 𝒜.aK (Ψ q) (𝒜.zA (Ψ q) β h) := by
  have hAw : 𝒜.aP (Ψ q) (-𝒜.A (Ψ q) w) = -𝒜.A (Ψ q) w := by rw [map_neg, ← 𝒜.aK_of hw, 𝒜.aP_aK]
  have h1 := 𝒜.zB_eq hAw hw (neg_add_cancel _) hh
  have h2 : T = -𝒜.A (Ψ q) w + (2 : ℝ) • β := by rw [← e]; abel
  have h3 : 𝒜.zA (Ψ q) T h = 𝒜.zA (Ψ q) (-𝒜.A (Ψ q) w) h + (2 : ℝ) • 𝒜.zA (Ψ q) β h := by
    rw [h2, 𝒜.zA_add, _root_.add_apply]
    congr 1
    simp only [𝒜.zA_apply, map_smul, _root_.smul_apply, ← smul_add]
  rw [← h1]
  change (1 / 4 : ℝ) • (𝒜.zA (Ψ q) w h - 𝒜.aK (Ψ q) (𝒜.zA (Ψ q) T h)) = (1 / 4 : ℝ) • (𝒜.zA (Ψ q) w h - 𝒜.aK (Ψ q) (𝒜.zA (Ψ q) (-𝒜.A (Ψ q) w) h)) - _
  rw [h3, map_add, map_smul]
  module

end Alg

/-! ## 2. The derivative of the change of the fibre -/

variable (C : SecCoord X 𝒜 h)

theorem contDiff_fibG : ContDiff ℝ ∞ (fibM 𝒜.aP 𝒜.aK (chM C)) := contDiff_fibM (P := 𝒜.aP) (K := 𝒜.aK) (M := chM C) 𝒜.contDiff_aP 𝒜.contDiff_aK (contDiff_chM C)

/-- **The derivative of `w ↦ fibG w u χ`** at `w = u`. -/
def dG (u : Fin X.N → ℝ) (χ : Pr X.B → ℝ) : (Fin X.N → ℝ) →L[ℝ] (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × (Fin X.N → ℝ) :=
  (fderiv ℝ (fibM 𝒜.aP 𝒜.aK (chM C)) (u, u, χ)).comp (ContinuousLinearMap.inl ℝ (Fin X.N → ℝ) ((Fin X.N → ℝ) × (Pr X.B → ℝ)))

theorem hasFDerivAt_fibG (u : Fin X.N → ℝ) (χ : Pr X.B → ℝ) : HasFDerivAt (fun w => fibG C w u χ) (dG C u χ) u :=
  HasFDerivAt.comp (g := fibM 𝒜.aP 𝒜.aK (chM C)) u ((contDiff_fibG C).differentiable (by simp) (u, u, χ)).hasFDerivAt (hasFDerivAt_prodMk_left u ((u, χ) : (Fin X.N → ℝ) × (Pr X.B → ℝ)))

theorem contDiff_dG : ContDiff ℝ ∞ fun x : (Fin X.N → ℝ) × (Pr X.B → ℝ) => dG C x.1 x.2 :=
  (((contDiff_fibG C).fderiv_right (m := ∞) (by simp)).comp (contDiff_fst.prodMk (contDiff_fst.prodMk contDiff_snd))).clm_comp contDiff_const

/-- `S(u, χ)(η) = P(u) (dG_0(η) - dG_χ(η))`. -/
def cenS (u : Fin X.N → ℝ) (χ : Pr X.B → ℝ) (η : Fin X.N → ℝ) : (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × (Fin X.N → ℝ) := (𝒜.aP u).comp (dG C u 0 η - dG C u χ η)

lemma cenS_zero (u η : Fin X.N → ℝ) : cenS C u 0 η = 0 := by rw [cenS, sub_self, ContinuousLinearMap.comp_zero]

theorem contDiff_cenS : ContDiff ℝ ∞ fun x : (Fin X.N → ℝ) × (Pr X.B → ℝ) × (Fin X.N → ℝ) => cenS C x.1 x.2.1 x.2.2 :=
  (𝒜.contDiff_aP.comp contDiff_fst).clm_comp ((((contDiff_dG C).comp (contDiff_fst.prodMk contDiff_const)).clm_apply contDiff_snd.snd).sub (((contDiff_dG C).comp (contDiff_fst.prodMk contDiff_snd.fst)).clm_apply contDiff_snd.snd))

/-- **For `χ = 0`** the derivative of the change of the fibre is `½ J̃ zA(β) η` on tangent vectors. -/
theorem aP_dG_zero {q : Q} {β η : ℝ × (Fin X.N → ℝ)} (hβ : 𝒜.aP (emC X.L q) β = β) (hη : 𝒜.aP (emC X.L q) η = η) :
    𝒜.aP (emC X.L q) (dG C (emC X.L q) 0 η.2 β) = (1 / 2 : ℝ) • 𝒜.aK (emC X.L q) (𝒜.zA (emC X.L q) β η) := by
  set u := emC X.L q with hu
  have e : (fun w => fibG C w u 0 β) = fun w => (1 / 2 : ℝ) • 𝒜.aP w (𝒜.aP w β - 𝒜.aK w (𝒜.aK u β)) := funext fun w => by
    change (𝒜.aP w * ((1 - ∑ j : Pr X.B, (0 : ℝ)) • ((1 / 2 : ℝ) • (𝒜.aP w * 𝒜.aP u - 𝒜.aK w * 𝒜.aK u)) + ∑ j : Pr X.B, (0 : ℝ) • chM C j w u) * 𝒜.aP u + (1 - 𝒜.aP w) * (1 - 𝒜.aP u)) β = _
    simp only [Finset.sum_const_zero, zero_smul, sub_zero, one_smul, add_zero]
    change 𝒜.aP w ((1 / 2 : ℝ) • (𝒜.aP w (𝒜.aP u (𝒜.aP u β)) - 𝒜.aK w (𝒜.aK u (𝒜.aP u β)))) + ((β - 𝒜.aP u β) - 𝒜.aP w (β - 𝒜.aP u β)) = _
    rw [hβ, hβ, sub_self, map_zero, sub_zero, add_zero, map_smul]
  have dK := (𝒜.contDiff_aK.differentiable (by simp) u).hasFDerivAt
  have dP := 𝒜.hasFDerivAt_aP u
  have d0 := dP.clm_apply ((dP.clm_apply (hasFDerivAt_const β u)).sub (dK.clm_apply (hasFDerivAt_const (𝒜.aK u β) u))) |>.const_smul (1 / 2 : ℝ)
  have d1 := (hasFDerivAt_fibG C u 0).clm_apply (hasFDerivAt_const β u)
  have d2 := congrArg (fun L : (Fin X.N → ℝ) →L[ℝ] ℝ × (Fin X.N → ℝ) => L η.2) (d1.unique (d0.congr_of_eventuallyEq (Eventually.of_forall fun w => congrFun e w)))
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_zero, zero_add, Pi.sub_apply] at d2
  have h3 := 𝒜.aP_dP (q := q) hη hβ
  rw [𝒜.dP_apply] at h3
  have hKK : 𝒜.aP u β - 𝒜.aK u (𝒜.aK u β) = (2 : ℝ) • β := by rw [𝒜.aK_aK, hβ]; module
  rw [d2, map_smul, map_add, 𝒜.aP_aP, map_sub, hKK, map_smul, map_smul, h3, smul_zero, zero_sub, add_zero, aP_dK_aK 𝒜 hβ hη, neg_neg, zA_eq_dK 𝒜 hβ hη]
  congr 1
  exact (𝒜.aK_aP _).symm

end SFT.Filler
