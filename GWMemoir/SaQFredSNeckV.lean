import GWMemoir.SaQFredSNeck

/-!
# `w_a ∘ Ψ_a⁻¹` on the neck `Z_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces
`S_a`, pp. 13, 20), §1.3 (the Cauchy–Riemann operator, p. 8) and (4.18) (p. 116), at the nodal
pair of `twoSpheres`, for `0 < |a| < 1/2`, with the structure frozen at `J(q)` on the neck as in
`GWMemoir.SaQFredW` – `GWMemoir.SaQFredZ`.

## Reading

On the neck, `Ψ_a[s, t] = M_c(χ⁻¹(e^{-2π(s + it + 1)}))` with `c = c(a)` (`saQSN_Psi_cyl`).
For `y ∈ S²` put `ζ(y) = -log(χ(M_c⁻¹ y))/(2π) - 1` (principal branch, `saQSNV_zeta`), and for
a map `g` on `ℝ²` put `V = g ∘ ζ` (`saQSNV_V`), so `V = g ∘ Ψ_a⁻¹`.  Here `M_c⁻¹` is the inverse
of the Möbius diffeomorphism `nodeSaMfd_mobC`.  Two values of `ζ` with the same image under
`ζ ↦ e^{-2π(ζ + 1)}` differ by `i n`, `n ∈ ℤ`, so for `g` 1-periodic in `t`,
`V(Ψ_a(s, t)) = g(s, t)` for every `(s, t)` (`saQSNV_V_P`).  Near `Ψ_a(s₀, t₀)` the branch
`ζ_{t₀}(y) = -log(χ(M_c⁻¹ y) e^{2πit₀})/(2π) - 1 + it₀` gives the same `V`, and it is
differentiable there, since its argument of `log` is the positive real `e^{-2π(s₀ + 1)}` at that
point; so `V` is differentiable at `Ψ_a(s₀, t₀)` when `g` is at `(s₀, t₀)` (`saQSNV_V_mdiff`).

`⊕_a η` and `⊖_a η` are 1-periodic in `t` and smooth on the open neck, so this `V` discharges
the hypotheses on `V` of `saQSN_glue_neck_partial` and `saQSN_anti_neck_partial`.

## Main results

* **`saQSNV_V_P`**, **`saQSNV_V_mdiff`**: `V ∘ Ψ_a = g` and `V` is differentiable on `Ψ_a` of
  the open neck, for any `g` that is 1-periodic in `t` and differentiable there.
* **`saQSNV_glue_neck`**, **`saQSNV_anti_neck`**: the glued and anti-glued neck equations of
  (4.18) at `a ≠ 0`, `⊕̂_a f̃(a, η) = β⁺(s) β⁺(R - s) ∂̄_{J(q)}(w_a ∘ Ψ_a⁻¹)(Ψ_a(s, t)) TΨ_a(∂_s)`,
  resp. `⊖̂_a f̃(a, η) = 2 ∂̄_{J(q)}(w_a ∘ Ψ_a⁻¹)(Ψ_a(s, t)) TΨ_a(∂_s)`, a.e. on the neck, and
  the neck expression vanishes exactly where `∂̄_{J(q)}(w_a ∘ Ψ_a⁻¹)` does.
* **`saQSNV_witness`**: a point of `O_q` with `a ≠ 0` and a nonzero smooth section `η` meeting
  all hypotheses of `saQSNV_glue_neck` and `saQSNV_anti_neck`, with `⊕_a η ∘ Ψ_a⁻¹` not
  constant on `Ψ_a` of the neck.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The neck coordinate `ζ` -/

section Inverse

/-- `M_c⁻¹`, the inverse of the Möbius diffeomorphism (the identity when `c ∈ {1, i}`). -/
def saQSNV_mobInv (c : ℂ) (y : S2) : S2 :=
  if h : c ≠ 1 ∧ c ≠ Complex.I then (nodeSaMfd_mobC h.1 h.2).symm y else y

lemma saQSNV_mobInv_eq {c : ℂ} (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) :
    saQSNV_mobInv c = (nodeSaMfd_mobC hc1 hcI).symm := by
  funext y
  unfold saQSNV_mobInv
  rw [dif_pos ⟨hc1, hcI⟩]

lemma saQSNV_mobInv_mob {c : ℂ} (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) (y : S2) :
    saQSNV_mobInv c (nodeSa_mob c y) = y := by
  rw [saQSNV_mobInv_eq hc1 hcI, ← nodeSaMfd_mobC_apply hc1 hcI]
  exact (nodeSaMfd_mobC hc1 hcI).symm_apply_apply y

/-- The neck coordinate `ζ = s + it` of `y ∈ S²`: `-log(χ(M_c⁻¹ y))/(2π) - 1`. -/
def saQSNV_zeta (a : ℂ) (y : S2) : ℂ :=
  -Complex.log (nodeU_chart (saQSNV_mobInv (nodeSa_c a) y)) / (2 * Real.pi) - 1

/-- `V = g ∘ Ψ_a⁻¹`: the map `g` of the neck coordinates read on `S²`. -/
def saQSNV_V {F : Type} (a : ℂ) (g : ℝ × ℝ → F) (y : S2) : F :=
  g (Complex.equivRealProdCLM (saQSNV_zeta a y))

lemma saQSNV_G_log {w : ℂ} (hw : w ≠ 0) (τ : ℝ) :
    saQSN_G (-Complex.log (w * Complex.exp (2 * Real.pi * τ * Complex.I)) / (2 * Real.pi) - 1 +
      τ * Complex.I) = w := by
  have hu : w * Complex.exp (2 * Real.pi * τ * Complex.I) ≠ 0 :=
    mul_ne_zero hw (Complex.exp_ne_zero _)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  unfold saQSN_G
  have e : -2 * (Real.pi : ℂ) * (-Complex.log (w * Complex.exp (2 * Real.pi * τ * Complex.I)) /
      (2 * Real.pi) - 1 + τ * Complex.I + 1) =
      Complex.log (w * Complex.exp (2 * Real.pi * τ * Complex.I)) +
        -(2 * Real.pi * τ * Complex.I) := by
    field_simp
    ring
  rw [e, Complex.exp_add, Complex.exp_log hu, Complex.exp_neg, mul_assoc,
    mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]

lemma saQSNV_G_log0 {w : ℂ} (hw : w ≠ 0) :
    saQSN_G (-Complex.log w / (2 * Real.pi) - 1) = w := by
  have h := saQSNV_G_log hw 0
  simpa using h

lemma saQSNV_G_inj {ζ₁ ζ₂ : ℂ} (h : saQSN_G ζ₁ = saQSN_G ζ₂) :
    ∃ n : ℤ, ζ₁ = ζ₂ + n * Complex.I := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨-n, ?_⟩
  have hπ : (-2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  apply mul_left_cancel₀ hπ
  push_cast
  linear_combination hn

/-- For `g` 1-periodic in `t`, `g ∘ ζ` depends only on `e^{-2π(ζ + 1)}`. -/
lemma saQSNV_per {F : Type} {g : ℝ × ℝ → F} (hper : ∀ s t : ℝ, g (s, t + 1) = g (s, t))
    {ζ₁ ζ₂ : ℂ} (h : saQSN_G ζ₁ = saQSN_G ζ₂) :
    g (Complex.equivRealProdCLM ζ₁) = g (Complex.equivRealProdCLM ζ₂) := by
  obtain ⟨n, rfl⟩ := saQSNV_G_inj h
  have hp : Function.Periodic (fun t => g (ζ₂.re, t)) 1 := fun t => hper _ t
  have e := (hp.int_mul n) ζ₂.im
  simp only [mul_one] at e
  change g ((ζ₂ + n * Complex.I).re, (ζ₂ + n * Complex.I).im) = g (ζ₂.re, ζ₂.im)
  simpa using e

end Inverse

/-! ## 2. `V = g ∘ Ψ_a⁻¹` -/

section V

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℂ} (ha0 : a ≠ 0)
  (ha : ‖a‖ < 1 / 2)

include ha0 ha in
/-- **`V ∘ Ψ_a = g`** on the whole cylinder, for `g` 1-periodic in `t`. -/
theorem saQSNV_V_P {g : ℝ × ℝ → F} (hper : ∀ s t : ℝ, g (s, t + 1) = g (s, t))
    (z : ℝ × ℝ) : saQSNV_V a g (saQSN_P a z) = g z := by
  unfold saQSNV_V saQSNV_zeta saQSN_P
  rw [saQSNV_mobInv_mob (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha),
    holChart_holChart_symm]
  rw [show g z = g (Complex.equivRealProdCLM (Complex.equivRealProdCLM.symm z)) by simp]
  exact saQSNV_per hper (saQSNV_G_log0 (Complex.exp_ne_zero _))

include ha0 ha in
/-- **`V` is differentiable at `Ψ_a(z)`** when `g` is differentiable at `z`, for `g` 1-periodic
in `t`. -/
theorem saQSNV_V_mdiff {g : ℝ × ℝ → F} (hper : ∀ s t : ℝ, g (s, t + 1) = g (s, t))
    {z : ℝ × ℝ} (hg : DifferentiableAt ℝ g z) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) (saQSNV_V a g) (saQSN_P a z) := by
  have hc1 := nodeSa_c_ne_one ha0 ha
  have hcI := nodeSa_c_ne_I ha0 ha
  set w : S2 → ℂ := fun y => nodeU_chart (saQSNV_mobInv (nodeSa_c a) y) with hw_def
  have hmz : saQSNV_mobInv (nodeSa_c a) (saQSN_P a z) =
      nodeU_chart.symm (saQSN_G (Complex.equivRealProdCLM.symm z)) :=
    saQSNV_mobInv_mob hc1 hcI _
  have hw0 : w (saQSN_P a z) = saQSN_G (Complex.equivRealProdCLM.symm z) := by
    simp only [w, hmz]
    exact holChart_holChart_symm _ _ _
  have hwd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) w (saQSN_P a z) := by
    have hm : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (saQSNV_mobInv (nodeSa_c a))
        (saQSN_P a z) := by
      rw [saQSNV_mobInv_eq hc1 hcI]
      exact (nodeSaMfd_mobC hc1 hcI).symm.contMDiff.mdifferentiableAt (by simp)
    have hs : saQSNV_mobInv (nodeSa_c a) (saQSN_P a z) ∈ nodeU_chart.source := by
      rw [hmz]; exact holChart_symm_mem _ _ _
    exact (holChart_holo _ _ _ hs).1.comp _ hm
  set τ : ℝ := z.2
  set e : ℂ := Complex.exp (2 * Real.pi * τ * Complex.I)
  set H : ℂ → ℂ := fun u => -Complex.log (u * e) / (2 * Real.pi) - 1 + τ * Complex.I
  set L : S2 → ℝ × ℝ := fun y => Complex.equivRealProdCLM (H (w y))
  have hu0 : w (saQSN_P a z) * e = ((Real.exp (-2 * Real.pi * (z.1 + 1)) : ℝ) : ℂ) := by
    rw [hw0, Complex.ofReal_exp]
    unfold saQSN_G
    rw [← Complex.exp_add]
    congr 1
    rw [Complex.equivRealProdCLM_symm_apply]
    push_cast
    ring
  have hL0 : L (saQSN_P a z) = z := by
    simp only [L, H, hu0]
    rw [← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have e2 : -((-2 * Real.pi * (z.1 + 1) : ℝ) : ℂ) / (2 * Real.pi) - 1 + τ * Complex.I =
        Complex.equivRealProdCLM.symm z := by
      rw [Complex.equivRealProdCLM_symm_apply]
      push_cast
      field_simp
      ring
    rw [e2, ContinuousLinearEquiv.apply_symm_apply]
  have hev : saQSNV_V a g =ᶠ[𝓝 (saQSN_P a z)] g ∘ L := by
    have hne : ∀ᶠ y in 𝓝 (saQSN_P a z), w y ≠ 0 :=
      hwd.continuousAt.eventually_ne (by rw [hw0]; exact Complex.exp_ne_zero _)
    filter_upwards [hne] with y hy
    exact saQSNV_per hper ((saQSNV_G_log0 hy).trans (saQSNV_G_log hy τ).symm)
  have hH : DifferentiableAt ℝ H (w (saQSN_P a z)) := by
    have h1 : DifferentiableAt ℂ (fun u : ℂ => u * e) (w (saQSN_P a z)) :=
      differentiableAt_id.mul_const _
    have h2 : w (saQSN_P a z) * e ∈ Complex.slitPlane := by
      rw [hu0]; exact Complex.ofReal_mem_slitPlane.2 (Real.exp_pos _)
    exact ((((h1.clog h2).neg.div_const _).sub_const _).add_const _).restrictScalars ℝ
  have hLd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) L (saQSN_P a z) :=
    (Complex.equivRealProdCLM.differentiableAt.comp _ hH).mdifferentiableAt.comp _ hwd
  have hgL : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, F) g (L (saQSN_P a z)) := by
    rw [hL0]; exact hg.mdifferentiableAt
  exact (hgL.comp _ hLd).congr_of_eventuallyEq hev

end V

/-! ## 3. `⊕_a η` and `⊖_a η` are periodic and differentiable on the open neck -/

section Glued

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "PX" => twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
local notation "PY" => twoSpheres.polar (nodeChart (Sum.inr (pt 2)))

lemma saQSNV_anti_periodic (β : ℝ → ℝ) (R ϑ : ℝ) (η : twoSpheres.S → E) (s t : ℝ) :
    saQZ_anti β R ϑ η (s, t + 1) = saQZ_anti β R ϑ η (s, t) := by
  simp only [saQZ_anti, saQV_ah_periodic]

lemma saQSNV_gv_diff {R ϑ : ℝ} {η : twoSpheres.S → E}
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) {z : ℝ × ℝ} (hz : z.1 ∈ Ioo 0 R) :
    DifferentiableAt ℝ (saQW_gv stdCutoff R ϑ η) z :=
  ((saQW_gv_contDiffOn isCutoff_stdCutoff R ϑ hX hY).contDiffAt
    ((isOpen_Ioo.preimage continuous_fst).mem_nhds hz)).differentiableAt (by simp)

lemma saQSNV_anti_diff {R ϑ : ℝ} {η : twoSpheres.S → E}
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) {z : ℝ × ℝ} (hz : z.1 ∈ Ioo 0 R) :
    DifferentiableAt ℝ (saQZ_anti stdCutoff R ϑ η) z := by
  have hah : DifferentiableAt ℝ (saQV_ah stdCutoff R ϑ η) z :=
    ((saQV_ah_contDiffOn isCutoff_stdCutoff R ϑ hX hY).contDiffAt
      ((isOpen_Ioo.preimage continuous_fst).mem_nhds hz)).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ (fun s => 2 * βa stdCutoff R s - 1) z.1 :=
    ((((contDiff_βa isCutoff_stdCutoff).differentiable (by simp)) z.1).const_mul 2).sub_const 1
  exact hah.sub ((hb.comp z differentiableAt_fst).smul_const
    (av R (nodeU_pair nodeU_stdDisks η)))

end Glued

/-! ## 4. The neck equations of (4.18) at `a ≠ 0` through `w_a ∘ Ψ_a⁻¹` -/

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

/-- **The glued neck equation (4.18) through `Ψ_a`**: under the hypotheses of
`saQX_section_neck_full`, with `V = ⊕_a η ∘ Ψ_a⁻¹`, almost everywhere on `(0, R) × S¹`, in
every coordinate, `⊕̂_a f̃(a, η) = β⁺(s) β⁺(R - s) ∂̄_{J(q)}(V)(Ψ_a(s, t)) TΨ_a(∂_s)`; and
`(∂_s + J(q) ∂_t) ⊕_a η` vanishes at `(s, t)` exactly when `∂̄_{J(q)}(V)(Ψ_a(s, t)) = 0`. -/
theorem saQSNV_glue_neck (h1 : ∀ j, A.s0 j = 1) (hND : N.D = saQExt J q) (x : OQ)
    {a : ℂ} (hxa : ((x.1 : OO) : (linFamDom SE) 0).1 = a) (ha : a ≠ 0)
    {v : (blocks A δ h0 hmono) 0} (hxv : ((x.1 : OO) : (linFamDom SE) 0).2.1 = v)
    {η : Section E twoSpheres} (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η) (hr : IsRep η v)
    (hm : IsMatchingSection twoSpheres η)
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) (k : Fin (Module.finrank ℝ E)) :
    (∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) →
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
          (glHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0
            k (FN ((x.1 : OO) : (linFamDom SE) 0)).1) y =
        Real.smoothTransition y.1 * Real.smoothTransition (glLength a - y.1) *
          crd k (saQSN_dbarC (qJMat J q q)
            (saQSNV_V a (saQW_gv stdCutoff (glLength a) (glTwist a) η)) (saQSN_P a y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (saQSN_P a) y (1, 0)))) ∧
    ∀ y : ℝ × ℝ, y.1 ∈ Ioo 0 (glLength a) →
      (fderiv ℝ (saQW_gv stdCutoff (glLength a) (glTwist a) η) y (1, 0) +
          qJMat J q q (fderiv ℝ (saQW_gv stdCutoff (glLength a) (glTwist a) η) y (0, 1)) = 0 ↔
        saQSN_dbarC (qJMat J q q) (saQSNV_V a (saQW_gv stdCutoff (glLength a) (glTwist a) η))
          (saQSN_P a y) = 0) := by
  have hah := saQSN_norm_half N hsm G δ h0 hmono hA hδ hδ0 hG J q x hxa
  exact saQSN_glue_neck_partial N hsm G δ h0 hmono hA hδ hδ0 hG J q h1 hND x hxa ha hxv hs hr
    hm hX hY k (fun z _ => saQSNV_V_P ha hah (saQW_gv_periodic _ _ _ η) z)
    (fun z hz => saQSNV_V_mdiff ha hah (saQW_gv_periodic _ _ _ η) (saQSNV_gv_diff hX hY hz))

/-- **The anti-glued neck equation (4.18) through `Ψ_a`**: under the hypotheses of
`saQZ_anti_full`, with `V = ⊖_a η ∘ Ψ_a⁻¹`, almost everywhere on `(0, R) × S¹`, in every
coordinate, `⊖̂_a f̃(a, η) = 2 ∂̄_{J(q)}(V)(Ψ_a(s, t)) TΨ_a(∂_s)`; and `(∂_s + J(q) ∂_t) ⊖_a η`
vanishes at `(s, t)` exactly when `∂̄_{J(q)}(V)(Ψ_a(s, t)) = 0`. -/
theorem saQSNV_anti_neck (h1 : ∀ j, A.s0 j = 1) (hND : N.D = saQExt J q) (x : OQ)
    {a : ℂ} (hxa : ((x.1 : OO) : (linFamDom SE) 0).1 = a) (ha : a ≠ 0)
    {v : (blocks A δ h0 hmono) 0} (hxv : ((x.1 : OO) : (linFamDom SE) 0).2.1 = v)
    {η : Section E twoSpheres} (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η) (hr : IsRep η v)
    (hm : IsMatchingSection twoSpheres η)
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) (k : Fin (Module.finrank ℝ E)) :
    (∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) →
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
          (glAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A)
            0 k (FN ((x.1 : OO) : (linFamDom SE) 0)).1) y =
        crd k ((2 : ℝ) • saQSN_dbarC (qJMat J q q)
          (saQSNV_V a (saQZ_anti stdCutoff (glLength a) (glTwist a) η)) (saQSN_P a y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (saQSN_P a) y (1, 0)))) ∧
    ∀ y : ℝ × ℝ, y.1 ∈ Ioo 0 (glLength a) →
      (fderiv ℝ (saQZ_anti stdCutoff (glLength a) (glTwist a) η) y (1, 0) +
          qJMat J q q (fderiv ℝ (saQZ_anti stdCutoff (glLength a) (glTwist a) η) y (0, 1)) = 0 ↔
        saQSN_dbarC (qJMat J q q) (saQSNV_V a (saQZ_anti stdCutoff (glLength a) (glTwist a) η))
          (saQSN_P a y) = 0) := by
  have hah := saQSN_norm_half N hsm G δ h0 hmono hA hδ hδ0 hG J q x hxa
  exact saQSN_anti_neck_partial N hsm G δ h0 hmono hA hδ hδ0 hG J q h1 hND x hxa ha hxv hs hr
    hm hX hY k (fun z _ => saQSNV_V_P ha hah (saQSNV_anti_periodic _ _ _ η) z)
    (fun z hz => saQSNV_V_mdiff ha hah (saQSNV_anti_periodic _ _ _ η) (saQSNV_anti_diff hX hY hz))

end Section

/-! ## 5. The witness -/

local notation "PX" => twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
local notation "PY" => twoSpheres.polar (nodeChart (Sum.inr (pt 2)))

/-- **Witness**: a point `x` of `O_q` with `a ≠ 0` and a nonzero smooth section `η` meeting all
hypotheses of `saQSNV_glue_neck` and `saQSNV_anti_neck` (with `E = Q = ℝ²` and `q = 0`), for
which `V = ⊕_a η ∘ Ψ_a⁻¹` takes two different values on `Ψ_a` of the open neck. -/
theorem saQSNV_witness :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (_ : ∀ j, A.s0 j = 1)
      (N : NcNodeData NcJR2 A)
      (x : saNlOr N hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp hG
        (saQRadJ ncAnyWit.acs (0 : NcJR2)))
      (v : (blocks A nodeWeights saQX_wd saQX_wm) 0) (η : Section NcJR2 twoSpheres) (a : ℂ),
      N.D = saQExt ncAnyWit.acs (0 : NcJR2) ∧
      ((x.1 : saO N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp hG))
          0).1 = a ∧ a ≠ 0 ∧
      ((x.1 : saO N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp hG))
          0).2.1 = v ∧
      ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, NcJR2) ∞ η ∧ IsRep η v ∧ IsMatchingSection twoSpheres η ∧
      ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} ∧
      ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} ∧ η ≠ 0 ∧
      ∃ y y' : ℝ × ℝ, y.1 ∈ Ioo 0 (glLength a) ∧ y'.1 ∈ Ioo 0 (glLength a) ∧
        saQSNV_V a (saQW_gv stdCutoff (glLength a) (glTwist a) η) (saQSN_P a y) ≠
          saQSNV_V a (saQW_gv stdCutoff (glLength a) (glTwist a) η) (saQSN_P a y') := by
  obtain ⟨A, hsm, G, hA, hG, h1, N, x, v, η, hND, -, ha, hxv, -, hr, hm, hX, hY, hη, hs,
    ⟨y, y', hy, hy', hne⟩, -⟩ := saQX_witness_nonconst
  have hah := saQSN_norm_half N hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp hG
    ncAnyWit.acs (0 : NcJR2) x rfl
  refine ⟨A, hsm, G, hA, hG, h1, N, x, v, η, _, hND, rfl, ha, hxv, hs, hr, hm, hX, hY, hη,
    y, y', ⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [hy'.1], by linarith [hy'.2]⟩,
    ?_⟩
  rw [saQSNV_V_P ha hah (saQW_gv_periodic _ _ _ η), saQSNV_V_P ha hah (saQW_gv_periodic _ _ _ η)]
  exact hne

end GWMemoir
