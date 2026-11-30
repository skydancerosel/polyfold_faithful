import GWMemoir.SaQFredSPts
import GWMemoir.SaQFredZ

/-!
# `∂̄_J` along `Ψ_a` on the neck `Z_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces
`S_a`, pp. 13, 20), §1.3 (the Cauchy–Riemann operator, p. 8) and (4.18) (p. 116), at the nodal
pair of `twoSpheres`, for `0 < |a| < 1/2`, with the structure frozen at `J(q)` on the neck as in
`GWMemoir.SaQFredW` – `GWMemoir.SaQFredZ`.

## Reading

On `Z_a`, `Ψ_a[s, t] = M_{c(a)}(χ⁻¹(e^{-2π(s + 1 + it)}))` (`nodeSa_Phi_cyl`, `nodeSa_ep_real`);
`saQSN_P a` is this map on all of `ℝ²`, and `saQSN_Psi_cyl` matches it with `Ψ_a` on
`[0, R] × S¹`.  It is the composition of `(s, t) ↦ s + it`, the entire function
`ζ ↦ e^{-2π(ζ + 1)}` (derivative `≠ 0`), `χ⁻¹` and `M_{c(a)}`, so it is holomorphic,
`TP(∂_t) = j TP(∂_s)`, with an invertible derivative (`saQSN_P_holCyl`).

If `g = v ∘ P` near `(s, t)`, the chain rule and `TP(∂_t) = j TP(∂_s)` give
`∂_s g + J(g) ∂_t g = 2 ∂̄_J(v)(P(s, t)) TP(∂_s)`; since `∂̄_J(v)` is anti-linear and `TP` is
invertible, the left side vanishes exactly when `∂̄_J(v)(P(s, t)) = 0` (`saQSN_dbar_cyl`).  With
`J` frozen at `q` in the chart at `q` (`saQSN_dbarC_cyl`, `qJMat J q q = J(q)`,
`saQSN_qJMat_sq`), this reads the neck equations of `saQX_section_neck_full` and `saQZ_anti_full`
as `∂̄_{J(q)}(w_a ∘ Ψ_a⁻¹) ∘ TΨ_a` (`saQSN_glue_neck_partial`, `saQSN_anti_neck_partial`).

## Main results

* **`saQSN_P_holCyl`**: `Ψ_a` on the neck is holomorphic with an invertible derivative.
* **`saQSN_dbar_cyl`**: for `g = v ∘ Ψ_a` on the neck, `∂_s g + J ∂_t g = 2 ∂̄_J(v) TΨ_a(∂_s)`,
  and the two vanish together.
* **`saQSN_glue_neck_partial`**, **`saQSN_anti_neck_partial`**: the glued and anti-glued neck
  equations at `a ≠ 0` in terms of `∂̄_{J(q)}(V) ∘ TΨ_a`, for any `V` with `V ∘ Ψ_a = ⊕_a η`,
  resp. `⊖_a η`, on the open neck and differentiable there.
* **`saQSN_witness`**: `a = 1/4`, `Q = S²`, `J = j`, `v = id`, `g = Ψ_a` on the neck.

## What this file leaves open

* A map `V` with `V ∘ Ψ_a = ⊕_a η` (resp. `⊖_a η`) on the neck, differentiable there, for a
  nonzero smooth `η`: `V = g ∘ P⁻¹` with the local inverse `y ↦ -log(χ(M_c⁻¹ y))/(2π) - 1` and
  the periodicity of `g` in `t`.  The two neck results are stated for any such `V`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. `Ψ_a` on the neck -/

section Neck

/-- The entire function `ζ ↦ e^{-2π(ζ + 1)}`. -/
def saQSN_G (ζ : ℂ) : ℂ := Complex.exp (-2 * Real.pi * (ζ + 1))

/-- `Ψ_a` on the neck: `(s, t) ↦ M_{c(a)}(χ⁻¹(e^{-2π(s + it + 1)}))`. -/
def saQSN_P (a : ℂ) (x : ℝ × ℝ) : S2 :=
  nodeSa_mob (nodeSa_c a) (nodeU_chart.symm (saQSN_G (Complex.equivRealProdCLM.symm x)))

lemma saQSN_Psi_cyl (a : ℂ) {s : ℝ} (hs : s ∈ Icc 0 (glLength a)) (t : ℝ) :
    nodeSa_Psi a (Sum.inr (⟨s, hs⟩, (t : S1))) = saQSN_P a (s, t) := by
  change nodeSa_mob (nodeSa_c a) (nodeU_chart.symm (nodeU_ep (s, (t : S1)))) = _
  rw [nodeSa_ep_real]
  unfold saQSN_P saQSN_G
  rw [Complex.equivRealProdCLM_symm_apply]
  congr 4
  ring

/-- `P` is holomorphic at `y`, `TP(∂_t) = j TP(∂_s)`, with an invertible derivative. -/
def saQSN_HolCyl (P : ℝ × ℝ → S2) (y : ℝ × ℝ) : Prop :=
  MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) P y ∧
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) P y (0, 1) =
      jStdMap (P y) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) P y (1, 0)) ∧
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) P y)

/-- **`Ψ_a` on the neck is holomorphic with an invertible derivative.** -/
theorem saQSN_P_holCyl {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (y : ℝ × ℝ) :
    saQSN_HolCyl (saQSN_P a) y := by
  set φ : ℝ × ℝ →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)
  set z := φ y
  set G' : ℂ := saQSN_G z * (-2 * Real.pi)
  have hG : HasDerivAt saQSN_G G' z := by
    have h := (((hasDerivAt_id' z).add_const 1).const_mul (-2 * (Real.pi : ℂ))).cexp
    rw [mul_one] at h
    exact h
  have hG0 : G' ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (by simp [Real.pi_ne_zero])
  have h0 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) φ y φ := φ.hasFDerivAt.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) saQSN_G z
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) G').restrictScalars ℝ) :=
    (hG.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) nodeU_chart.symm (saQSN_G z)
      (DtauS (-1) (by norm_num) (saQSN_G z)) :=
    (mdifferentiable_holChart_symm _ _ _).hasMFDerivAt
  obtain ⟨hm, hj, hb⟩ := saQS_mob_holInv_all (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha)
    (nodeU_chart.symm (saQSN_G z))
  have hc0 := hm.hasMFDerivAt.comp y (h3.comp y (h2.comp y h0))
  have hc : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (saQSN_P a) y _ := hc0
  refine ⟨hc.mdifferentiableAt, ?_, ?_⟩
  · rw [hc.mfderiv]
    have e1 : φ (0, 1) = Complex.I := by simp [φ, Complex.equivRealProdCLM_symm_apply]
    have e2 : φ (1, 0) = 1 := by simp [φ, Complex.equivRealProdCLM_symm_apply]
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSa_mob (nodeSa_c a)) _
        (DtauS (-1) _ (saQSN_G z) (φ (0, 1) * G')) =
      jStdMap _ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSa_mob (nodeSa_c a)) _
        (DtauS (-1) _ (saQSN_G z) (φ (1, 0) * G')))
    rw [e1, e2, one_mul, DtauS_I]
    exact DFunLike.congr_fun hj _
  · rw [hc.mfderiv]
    have hτ : Bijective (DtauS (-1) (by norm_num) (saQSN_G z)) :=
      ⟨fun u v h => by rw [← DsigS_DtauS (-1) (by norm_num) (saQSN_G z) u, h, DsigS_DtauS],
        fun v => ⟨_, DtauS_DsigS (-1) (by norm_num) (saQSN_G z) v⟩⟩
    have hL : Bijective fun v : ℂ => v * G' :=
      ⟨fun u v h => mul_right_cancel₀ hG0 h, fun v => ⟨v / G', div_mul_cancel₀ v hG0⟩⟩
    exact hb.comp (hτ.comp (hL.comp Complex.equivRealProdCLM.symm.bijective))

end Neck

/-! ## 2. `∂̄_J` along `Ψ_a` on the neck -/

section Dbar

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The cylinder operator `∂_s + J₀ ∂_t` applied to a derivative `T` at `(s, t)`. -/
def saQSN_cr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (J0 : F →L[ℝ] F)
    (T : ℝ × ℝ →L[ℝ] F) : F :=
  T (1, 0) + J0 (T (0, 1))

/-- `½(T + J₀ T j)`, the complex anti-linear part of `T : E₂ → E`. -/
def saQSN_half (J0 : E →L[ℝ] E) (T : E2 →L[ℝ] E) (j : E2 →L[ℝ] E2) : E2 →L[ℝ] E :=
  (1 / 2 : ℝ) • (T + J0.comp (T.comp j))

lemma saQSN_alg (Jy : E →L[ℝ] E) (Tv : E2 →L[ℝ] E) (D : ℝ × ℝ →L[ℝ] E2) (j : E2 →L[ℝ] E2)
    (hD : D (0, 1) = j (D (1, 0))) :
    saQSN_cr Jy (Tv.comp D) = (2 : ℝ) • saQSN_half Jy Tv j (D (1, 0)) := by
  simp only [saQSN_cr, saQSN_half, ContinuousLinearMap.comp_apply, hD,
    FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add, Pi.add_apply, smul_smul]
  norm_num

lemma saQSN_alg_zero (Jy : E →L[ℝ] E) (hJ : Jy.comp Jy = -ContinuousLinearMap.id ℝ E)
    (Tv : E2 →L[ℝ] E) (D : ℝ × ℝ →L[ℝ] E2) (j : E2 →L[ℝ] E2)
    (hj : j.comp j = -ContinuousLinearMap.id ℝ E2) (hD : D (0, 1) = j (D (1, 0)))
    (hb : Surjective D) :
    saQSN_cr Jy (Tv.comp D) = 0 ↔ saQSN_half Jy Tv j = 0 := by
  rw [saQSN_alg Jy Tv D j hD]
  set B := saQSN_half Jy Tv j
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have h1 : B (D (1, 0)) = 0 := (smul_eq_zero.1 h).resolve_left (by norm_num)
  have hJ' : ∀ u, Jy (Jy u) = -u := fun u => DFunLike.congr_fun hJ u
  have hj' : ∀ u, j (j u) = -u := fun u => DFunLike.congr_fun hj u
  have hanti : ∀ u, B (j u) = -Jy (B u) := fun u => by
    simp only [B, saQSN_half, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add, Pi.add_apply,
      ContinuousLinearMap.comp_apply, hj', map_neg, map_add, map_smul, hJ']
    module
  have h2 : B (D (0, 1)) = 0 := by rw [hD, hanti, h1, map_zero, neg_zero]
  have hBD : B.comp D = 0 := by
    refine ContinuousLinearMap.ext fun u => ?_
    have hu : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [ContinuousLinearMap.comp_apply, hu, map_add, map_smul, map_smul, map_add, map_smul,
      map_smul, h1, h2]
    simp
  refine ContinuousLinearMap.ext fun u => ?_
  obtain ⟨x, rfl⟩ := hb u
  simpa using DFunLike.congr_fun hBD x

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

/-- **`∂̄_J` along `Ψ_a` on the neck**: if `g = v ∘ Ψ_a` near `(s, t)`, then
`∂_s g + J(g) ∂_t g = 2 ∂̄_J(v)(Ψ_a(s, t)) TΨ_a(∂_s)`, and the two vanish together. -/
theorem saQSN_dbar_cyl (J : AlmostComplexStructure E Q) {g : ℝ × ℝ → Q} {v : S2 → Q}
    {y : ℝ × ℝ} (hg : g =ᶠ[𝓝 y] v ∘ saQSN_P a)
    (hv : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) v (saQSN_P a y)) :
    saQSN_cr (J.J (g y)) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) g y) =
        (2 : ℝ) • (nodeSa_surf a ha0 ha).dbar J v (saQSN_P a y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (saQSN_P a) y (1, 0)) ∧
      (saQSN_cr (J.J (g y)) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) g y) = 0 ↔
        (nodeSa_surf a ha0 ha).dbar J v (saQSN_P a y) = 0) := by
  obtain ⟨hP, hj, hb⟩ := saQSN_P_holCyl ha0 ha y
  have hT : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) g y =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) v (saQSN_P a y)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (saQSN_P a) y) := by
    rw [hg.mfderiv_eq]; exact mfderiv_comp y hv hP
  rw [hT, show g y = v (saQSN_P a y) from hg.eq_of_nhds]
  unfold NodalSurface.dbar NodalSurface.Tu
  exact ⟨saQSN_alg (E := E) _ _ _ _ hj,
    saQSN_alg_zero (E := E) _ (J.sq _) _ _ _ (jStd.sq _) hj hb.2⟩

/-- `∂̄_{J₀}` on `(S², j)` for a constant structure `J₀` on `E`: `½(TV + J₀ TV j)`. -/
def saQSN_dbarC (J0 : E →L[ℝ] E) (V : S2 → E) (x : S2) : E2 →L[ℝ] E :=
  saQSN_half J0 (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) V x) (jStdMap x)

include ha0 ha in
/-- **The same with `J` frozen**: for `g = V ∘ Ψ_a` near `(s, t)` with values in `E` and a
constant `J₀`, `J₀² = -1`: `∂_s g + J₀ ∂_t g = 2 ∂̄_{J₀}(V)(Ψ_a(s, t)) TΨ_a(∂_s)`, and the two
vanish together. -/
theorem saQSN_dbarC_cyl (J0 : E →L[ℝ] E) (hJ0 : J0.comp J0 = -ContinuousLinearMap.id ℝ E)
    {g : ℝ × ℝ → E} {V : S2 → E} {y : ℝ × ℝ} (hg : g =ᶠ[𝓝 y] V ∘ saQSN_P a)
    (hV : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) V (saQSN_P a y)) :
    saQSN_cr J0 (fderiv ℝ g y) = (2 : ℝ) • saQSN_dbarC J0 V (saQSN_P a y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (saQSN_P a) y (1, 0)) ∧
      (saQSN_cr J0 (fderiv ℝ g y) = 0 ↔
        saQSN_dbarC J0 V (saQSN_P a y) = 0) := by
  obtain ⟨hP, hj, hb⟩ := saQSN_P_holCyl ha0 ha y
  have hT : fderiv ℝ g y = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) V (saQSN_P a y)).comp
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (saQSN_P a) y) := by
    rw [← mfderiv_eq_fderiv, hg.mfderiv_eq]; exact mfderiv_comp y hV hP
  rw [hT]
  exact ⟨saQSN_alg (E := E) _ _ _ _ hj, saQSN_alg_zero (E := E) _ hJ0 _ _ _ (jStd.sq _) hj hb.2⟩

/-- `J(q)` read in the chart at `q` squares to `-1`. -/
lemma saQSN_qJMat_sq (J : AlmostComplexStructure E Q) (q : Q) :
    (qJMat J q q).comp (qJMat J q q) = -ContinuousLinearMap.id ℝ E := by
  have h : q ∈ (extChartAt 𝓘(ℝ, E) q).source := mem_extChartAt_source q
  have e : qJMat J q q = J.J q := by
    refine ContinuousLinearMap.ext fun u => ?_
    change tangentCoordChange 𝓘(ℝ, E) q q q (J.J q (tangentCoordChange 𝓘(ℝ, E) q q q u)) = _
    rw [tangentCoordChange_self h, tangentCoordChange_self h]
  rw [e]
  exact J.sq q

end Dbar

/-! ## 3. The neck equations of (4.18) at `a ≠ 0` -/

section Section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (N : NcNodeData E A)
  (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  (J : AlmostComplexStructure E Q) (q : Q)

local notation "SE" => secScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OO" => saO N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OQ" => saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG (saQRadJ J q)
local notation "FN" => N.fN hsm G δ h0 hmono hA hδ hδ0 hG
local notation "PX" => twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
local notation "PY" => twoSpheres.polar (nodeChart (Sum.inr (pt 2)))

lemma saQSN_norm_half (x : OQ) {a : ℂ} (hxa : ((x.1 : OO) : (linFamDom SE) 0).1 = a) :
    ‖a‖ < 1 / 2 := by
  have ha2 : ‖a‖ < saA2 hG := by
    rw [← hxa]; exact mem_saBU_of_mem_saO N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG x.1.2
  exact ha2.trans_le ((saA2_le_a1 hG).trans (saA1_le_half hG))

lemma saQSN_ev {a : ℂ} {g : ℝ × ℝ → E} {V : S2 → E}
    (hV : ∀ z : ℝ × ℝ, z.1 ∈ Ioo 0 (glLength a) → V (saQSN_P a z) = g z) {y : ℝ × ℝ}
    (hy : y.1 ∈ Ioo 0 (glLength a)) : g =ᶠ[𝓝 y] V ∘ saQSN_P a := by
  filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds hy] with z hz
  exact (hV z hz).symm

/-- **The glued neck equation (4.18) through `Ψ_a`**: under the hypotheses of
`saQX_section_neck_full`, for any `V : S² → E` with `V ∘ Ψ_a = ⊕_a η` on the open neck and
differentiable there, almost everywhere on `(0, R) × S¹`, in every coordinate,
`⊕̂_a f̃(a, η) = β⁺(s) β⁺(R - s) ∂̄_{J(q)}(V)(Ψ_a(s, t)) TΨ_a(∂_s)`; and the neck expression
`(∂_s + J(q) ∂_t) ⊕_a η` vanishes at `(s, t)` exactly when `∂̄_{J(q)}(V)(Ψ_a(s, t)) = 0`. -/
theorem saQSN_glue_neck_partial (h1 : ∀ j, A.s0 j = 1) (hND : N.D = saQExt J q) (x : OQ)
    {a : ℂ} (hxa : ((x.1 : OO) : (linFamDom SE) 0).1 = a) (ha : a ≠ 0)
    {v : (blocks A δ h0 hmono) 0} (hxv : ((x.1 : OO) : (linFamDom SE) 0).2.1 = v)
    {η : Section E twoSpheres} (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η) (hr : IsRep η v)
    (hm : IsMatchingSection twoSpheres η)
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) (k : Fin (Module.finrank ℝ E))
    {V : S2 → E} (hV : ∀ z : ℝ × ℝ, z.1 ∈ Ioo 0 (glLength a) →
      V (saQSN_P a z) = saQW_gv stdCutoff (glLength a) (glTwist a) η z)
    (hVd : ∀ z : ℝ × ℝ, z.1 ∈ Ioo 0 (glLength a) →
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) V (saQSN_P a z)) :
    (∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) →
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
          (glHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0
            k (FN ((x.1 : OO) : (linFamDom SE) 0)).1) y =
        Real.smoothTransition y.1 * Real.smoothTransition (glLength a - y.1) *
          crd k (saQSN_dbarC (qJMat J q q) V (saQSN_P a y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (saQSN_P a) y (1, 0)))) ∧
    ∀ y : ℝ × ℝ, y.1 ∈ Ioo 0 (glLength a) →
      (fderiv ℝ (saQW_gv stdCutoff (glLength a) (glTwist a) η) y (1, 0) +
          qJMat J q q (fderiv ℝ (saQW_gv stdCutoff (glLength a) (glTwist a) η) y (0, 1)) = 0 ↔
        saQSN_dbarC (qJMat J q q) V (saQSN_P a y) = 0) := by
  have hah := saQSN_norm_half N hsm G δ h0 hmono hA hδ hδ0 hG J q x hxa
  have key := fun (y : ℝ × ℝ) (hy : y.1 ∈ Ioo 0 (glLength a)) =>
    saQSN_dbarC_cyl ha hah (qJMat J q q) (saQSN_qJMat_sq J q) (saQSN_ev hV hy) (hVd y hy)
  refine ⟨?_, fun y hy => (key y hy).2⟩
  filter_upwards [saQX_section_neck_full N hsm G δ h0 hmono hA hδ hδ0 hG J q h1 hND x hxa ha hxv
    hs hr hm hX hY k] with y e hy
  have k1 := (key y hy).1
  unfold saQSN_cr at k1
  rw [e hy, k1, smul_smul]
  norm_num

/-- **The anti-glued neck equation (4.18) through `Ψ_a`**: under the hypotheses of
`saQZ_anti_full`, for any `V : S² → E` with `V ∘ Ψ_a = ⊖_a η` on the open neck and differentiable
there, almost everywhere on `(0, R) × S¹`, in every coordinate,
`⊖̂_a f̃(a, η) = 2 ∂̄_{J(q)}(V)(Ψ_a(s, t)) TΨ_a(∂_s)`; and `(∂_s + J(q) ∂_t) ⊖_a η` vanishes at
`(s, t)` exactly when `∂̄_{J(q)}(V)(Ψ_a(s, t)) = 0`. -/
theorem saQSN_anti_neck_partial (h1 : ∀ j, A.s0 j = 1) (hND : N.D = saQExt J q) (x : OQ)
    {a : ℂ} (hxa : ((x.1 : OO) : (linFamDom SE) 0).1 = a) (ha : a ≠ 0)
    {v : (blocks A δ h0 hmono) 0} (hxv : ((x.1 : OO) : (linFamDom SE) 0).2.1 = v)
    {η : Section E twoSpheres} (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η) (hr : IsRep η v)
    (hm : IsMatchingSection twoSpheres η)
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) (k : Fin (Module.finrank ℝ E))
    {V : S2 → E} (hV : ∀ z : ℝ × ℝ, z.1 ∈ Ioo 0 (glLength a) →
      V (saQSN_P a z) = saQZ_anti stdCutoff (glLength a) (glTwist a) η z)
    (hVd : ∀ z : ℝ × ℝ, z.1 ∈ Ioo 0 (glLength a) →
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) V (saQSN_P a z)) :
    (∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) →
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
          (glAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A)
            0 k (FN ((x.1 : OO) : (linFamDom SE) 0)).1) y =
        crd k ((2 : ℝ) • saQSN_dbarC (qJMat J q q) V (saQSN_P a y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (saQSN_P a) y (1, 0)))) ∧
    ∀ y : ℝ × ℝ, y.1 ∈ Ioo 0 (glLength a) →
      (fderiv ℝ (saQZ_anti stdCutoff (glLength a) (glTwist a) η) y (1, 0) +
          qJMat J q q (fderiv ℝ (saQZ_anti stdCutoff (glLength a) (glTwist a) η) y (0, 1)) = 0 ↔
        saQSN_dbarC (qJMat J q q) V (saQSN_P a y) = 0) := by
  have hah := saQSN_norm_half N hsm G δ h0 hmono hA hδ hδ0 hG J q x hxa
  have key := fun (y : ℝ × ℝ) (hy : y.1 ∈ Ioo 0 (glLength a)) =>
    saQSN_dbarC_cyl ha hah (qJMat J q q) (saQSN_qJMat_sq J q) (saQSN_ev hV hy) (hVd y hy)
  refine ⟨?_, fun y hy => (key y hy).2⟩
  filter_upwards [saQZ_anti_full N hsm G δ h0 hmono hA hδ hδ0 hG J q h1 hND x hxa ha hxv hs hr hm
    hX hY k] with y e hy
  have k1 := (key y hy).1
  unfold saQSN_cr at k1
  rw [e hy, k1]

end Section

/-! ## 4. The witness -/

/-- **Witness**: `a = 1/4`, `Q = S²`, `J = j`, `v = id` and `g = Ψ_a` on the neck satisfy the
hypotheses of `saQSN_dbar_cyl` at `(1, 0)`. -/
theorem saQSN_witness :
    ∃ (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2),
      saQSN_cr (jStd.J (saQSN_P a (1, 0))) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (saQSN_P a) (1, 0)) =
        (2 : ℝ) • (nodeSa_surf a ha0 ha).dbar jStd id (saQSN_P a (1, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (saQSN_P a) (1, 0) (1, 0)) := by
  have ha0 : ((1 / 4 : ℝ) : ℂ) ≠ 0 := by norm_num
  have ha : ‖((1 / 4 : ℝ) : ℂ)‖ < 1 / 2 := by rw [Complex.norm_real]; norm_num
  exact ⟨_, ha0, ha, (saQSN_dbar_cyl ha0 ha jStd (g := saQSN_P _) (v := id)
    (Filter.EventuallyEq.refl _ _) mdifferentiableAt_id).1⟩

end GWMemoir
