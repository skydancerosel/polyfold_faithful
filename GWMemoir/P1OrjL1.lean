import GWMemoir.P1BunV10

/-!
# Change of the centre for `(0,1)`-forms along maps `S² → S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66: the fibres
`(0,1)`-forms along `u`), §3.6 (p. 93: the transport `Γ(ex(p, v), p)`), Theorem 2.55 and
Lemma 3.17, for the target `S²`.

Let `w : S² → S²` be written as `w(χ⁻¹ z) = M(ex(z, ξ z))` with a section `ξ` along the identity
and a holomorphic automorphism `M`, and as `w(y) = ex(u(y), η(y))` with a section `η` along a
smooth map `u`.  A form `ζ` along `w` has the readings `(dM Γ_ξ)⁻¹ (χ⁻¹)^*ζ` along the identity
and `Γ_η⁻¹ ζ` along `u`.  As maps of `ℝ³` the transports are

  `Γ(e, q) x = ½ ⟪q, e⟫ ((1 + ⟪q, e⟫) x - ⟪e, x⟫ (e + q))`,
  `Γ(e, q)⁻¹ x = 2 / (⟪q, e⟫ (1 + ⟪q, e⟫)) (x - ⟪q, x⟫ / (1 + ⟪q, e⟫) (e + q))`,

which are smooth in the two points `q`, `e` with `⟪q, e⟫ > 0`.  The two readings therefore differ
by the pull-back along `χ` and by a bundle map which is smooth in the point `z` and in `ξ(z)`.

* `p1ollGm`, `p1ollGi`; **`p1oll_Gm_incD`**, **`p1oll_Gi_incD`**: the transports in `ℝ³`;
  `p1oll_Gm_smooth`, `p1oll_Gi_smooth`;
* `p1ollNo`, `p1ollNi`: the bundle maps between the two readings; **`p1oll_No_incD`**,
  **`p1oll_Ni_incD`**; `p1oll_No_smooth`, `p1oll_Ni_smooth`;
* **`p1oll_exists_coefs`**: they are given by coefficients in the sense of `P1Bu1Coef`;
* `p1oll_coef_rep`: multiplication of forms with values in fixed spaces.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The smooth diffeomorphisms of `S²`. -/
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The transports of the radial local addition as maps of `ℝ³` -/

/-- **`Γ(e, q)`** as a map of `ℝ³`. -/
def p1ollGm (r : E3 × E3) : E3 →L[ℝ] E3 :=
  (inner ℝ r.1 r.2 / 2) • ((1 + inner ℝ r.1 r.2) • ContinuousLinearMap.id ℝ E3 -
    (innerSL ℝ r.2).smulRight (r.2 + r.1))

/-- **`Γ(e, q)⁻¹`** as a map of `ℝ³`. -/
def p1ollGi (r : E3 × E3) : E3 →L[ℝ] E3 :=
  (2 * (inner ℝ r.1 r.2 * (1 + inner ℝ r.1 r.2))⁻¹) • (ContinuousLinearMap.id ℝ E3 -
    (1 + inner ℝ r.1 r.2)⁻¹ • (innerSL ℝ r.1).smulRight (r.2 + r.1))

lemma p1ollGm_apply (q e x : E3) : p1ollGm (q, e) x =
    (inner ℝ q e / 2) • ((1 + inner ℝ q e) • x - inner ℝ e x • (e + q)) := rfl

lemma p1ollGi_apply (q e x : E3) : p1ollGi (q, e) x =
    (2 * (inner ℝ q e * (1 + inner ℝ q e))⁻¹) •
      (x - (1 + inner ℝ q e)⁻¹ • (inner ℝ q x • (e + q))) := rfl

lemma p1oll_inner_smooth : ContDiff ℝ ∞ fun r : E3 × E3 => (inner ℝ r.1 r.2 : ℝ) :=
  contDiff_fst.inner ℝ contDiff_snd

theorem p1oll_Gm_smooth : ContDiff ℝ ∞ p1ollGm := by
  have h := p1oll_inner_smooth
  have h2 : ContDiff ℝ ∞ fun r : E3 × E3 => (innerSL ℝ r.2).smulRight (r.2 + r.1) :=
    ((innerSL ℝ).contDiff.comp contDiff_snd).smulRight (contDiff_snd.add contDiff_fst)
  exact (h.div_const 2).smul (((contDiff_const.add h).smul contDiff_const).sub h2)

theorem p1oll_Gi_smooth {r : E3 × E3} (hr : 0 < (inner ℝ r.1 r.2 : ℝ)) :
    ContDiffAt ℝ ∞ p1ollGi r := by
  have h : ContDiffAt ℝ ∞ (fun r : E3 × E3 => (inner ℝ r.1 r.2 : ℝ)) r :=
    p1oll_inner_smooth.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun r : E3 × E3 => (innerSL ℝ r.1).smulRight (r.2 + r.1)) r :=
    (((innerSL ℝ).contDiff.comp contDiff_fst).smulRight
      (contDiff_snd.add contDiff_fst)).contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun r : E3 × E3 => (1 + inner ℝ r.1 r.2 : ℝ)) r :=
    contDiffAt_const.add h
  have n1 : (1 + inner ℝ r.1 r.2 : ℝ) ≠ 0 := by positivity
  exact (contDiffAt_const.mul ((h.mul h1).inv (mul_ne_zero hr.ne' n1))).smul
    (contDiffAt_const.sub ((h1.inv n1).smul h2))

/-- `⟪q, q⟫ = 1` on `S²`. -/
lemma p1oll_inner_self (q : S2) : (inner ℝ (q : E3) (q : E3) : ℝ) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]

/-- `Γ(e, q)⁻¹ Γ(e, q) x = x` for `x ⊥ q`. -/
lemma p1oll_GiGm {q e : S2} (h : e ∈ ncM_hemi q) {x : E3} (hx : inner ℝ (q : E3) x = 0) :
    p1ollGi ((q : E3), (e : E3)) (p1ollGm ((q : E3), (e : E3)) x) = x := by
  have ht : (0 : ℝ) < inner ℝ (q : E3) (e : E3) := h
  have hqq := p1oll_inner_self q
  rw [p1ollGi_apply, p1ollGm_apply]
  set t : ℝ := inner ℝ (q : E3) (e : E3)
  have h1 : (1 + t : ℝ) ≠ 0 := by positivity
  have h0 : t ≠ 0 := ht.ne'
  simp only [inner_smul_right, inner_sub_right, inner_add_right, hx, hqq]
  change (2 * (t * (1 + t))⁻¹) • ((t / 2) • ((1 + t) • x - inner ℝ (e : E3) x • ((e : E3) + q)) -
    (1 + t)⁻¹ • ((t / 2 * ((1 + t) * 0 - inner ℝ (e : E3) x * (t + 1))) • ((e : E3) + q))) = x
  match_scalars <;> field_simp <;> ring

/-- `Γ(e, q) Γ(e, q)⁻¹ x = x` for `x ⊥ e`. -/
lemma p1oll_GmGi {q e : S2} (h : e ∈ ncM_hemi q) {x : E3} (hx : inner ℝ (e : E3) x = 0) :
    p1ollGm ((q : E3), (e : E3)) (p1ollGi ((q : E3), (e : E3)) x) = x := by
  have ht : (0 : ℝ) < inner ℝ (q : E3) (e : E3) := h
  have hee := p1oll_inner_self e
  have hc : (inner ℝ (e : E3) (q : E3) : ℝ) = inner ℝ (q : E3) (e : E3) := real_inner_comm _ _
  rw [p1ollGi_apply, p1ollGm_apply]
  simp only [inner_smul_right, inner_sub_right, inner_add_right, hx, hee, hc]
  set t : ℝ := inner ℝ (q : E3) (e : E3)
  have h1 : (1 + t : ℝ) ≠ 0 := by positivity
  have h0 : t ≠ 0 := ht.ne'
  match_scalars <;> field_simp <;> ring

/-- **`Γ(ex(y, v), y)` in `ℝ³`.** -/
theorem p1oll_Gm_incD (y : S2) (v w : E2) :
    incD (ncM_ex ⟨y, v⟩) (ncM_localAddition.transport jStd y v w) =
      p1ollGm ((y : E3), ((ncM_ex ⟨y, v⟩ : S2) : E3)) (incD y w) := by
  set e : S2 := ncM_ex ⟨y, v⟩ with he
  set w' : E3 := incD y w with hw'
  have hj : ∀ (z : S2) (a : E2), incD z (jStdMap z a) = crossL z (incD z a) := fun z a =>
    incD_retrD_of_perp z (inner_crossL_self _ _)
  have h1 := p1bvg_dex y v w
  have h2 := p1bvg_dex y v (jStdMap y w)
  rw [hj] at h2
  set n : ℝ := ‖(y : E3) + incD y v‖ with hn
  have hn0 : n ≠ 0 := norm_ne_zero_iff.2 (ncM_lift_ne_zero y v)
  have hce : crossL (e : E3) (e : E3) = 0 := by
    have h5 : crossL (e : E3) (e : E3) = WithLp.toLp 2
        (crossProduct (WithLp.ofLp (e : E3)) (WithLp.ofLp (e : E3))) := crossL_apply _ _
    rw [h5, cross_self]; rfl
  have hG : n • incD e (ncM_localAddition.transport jStd y v w) =
      (1 / 2 : ℝ) • ((w' - inner ℝ (e : E3) w' • (e : E3)) - crossL e (crossL y w')) := by
    have h3 : ncM_localAddition.transport jStd y v w = (1 / 2 : ℝ) •
        (ncM_localAddition.dex y v w - jStdMap e (ncM_localAddition.dex y v (jStdMap y w))) := rfl
    have h4 : n • crossL (e : E3) (incD e (ncM_localAddition.dex y v (jStdMap y w))) =
        crossL e (crossL y w') := by
      rw [← map_smul, h2, map_sub, map_smul, hce, smul_zero, sub_zero]
    rw [h3, map_smul, map_sub, hj, smul_comm, smul_sub, h1, h4]
  -- the double product and the norm
  have hcc : crossL (e : E3) (crossL (y : E3) w') =
      (inner ℝ (e : E3) w' : ℝ) • (y : E3) - (inner ℝ (y : E3) (e : E3) : ℝ) • w' := by
    ext i
    have hi : ∀ a b : E3, (inner ℝ a b : ℝ) = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b => by
      simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
    rw [hi, hi]
    fin_cases i <;>
      simp [crossL_apply, cross_apply, PiLp.sub_apply, PiLp.smul_apply] <;> ring
  have ht : n * inner ℝ (y : E3) (e : E3) = 1 := by
    have h : (inner ℝ (y : E3) (e : E3) : ℝ) = n⁻¹ := by
      rw [he, ncM_ex_coe, inner_smul_right, ncM_inner_lift, mul_one]
    rw [h, mul_inv_cancel₀ hn0]
  have hG' : incD e (ncM_localAddition.transport jStd y v w) = (inner ℝ (y : E3) (e : E3) : ℝ) •
      ((1 / 2 : ℝ) • ((w' - inner ℝ (e : E3) w' • (e : E3)) - crossL e (crossL y w'))) := by
    rw [← hG, smul_smul, mul_comm, ht, one_smul]
  rw [hG', hcc, p1ollGm_apply]
  match_scalars <;> ring

/-- **`Γ(ex(y, v), y)⁻¹` in `ℝ³`.** -/
theorem p1oll_Gi_incD (y : S2) (v w : E2) :
    incD y (Ring.inverse (ncM_localAddition.transport jStd y v) w) =
      p1ollGi ((y : E3), ((ncM_ex ⟨y, v⟩ : S2) : E3)) (incD (ncM_ex ⟨y, v⟩) w) := by
  have hu := p1bvg_isUnit_transport y v
  have h1 : ncM_localAddition.transport jStd y v
      (Ring.inverse (ncM_localAddition.transport jStd y v) w) = w :=
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (Ring.mul_inverse_cancel _ hu)
  have h2 := p1oll_Gm_incD y v (Ring.inverse (ncM_localAddition.transport jStd y v) w)
  rw [h1] at h2
  rw [h2, p1oll_GiGm (ncM_ex_mem_hemi y v) (inner_incD _ _)]

/-! ## 2. The bundle maps between the two readings -/

section Mult

variable (g : HolAutS2)

/-- **From the reading along the identity to the reading along `u`**: `Γ(M e, a)⁻¹ dM Γ(e, z)`. -/
def p1ollNo (a z e : S2) : E3 →L[ℝ] E3 :=
  (p1ollGi ((a : E3), (g.φ e : E3))).comp
    ((p1bvAmb (fun q : ℝ × S2 => g.φ q.2) (0, (e : E3))).comp (p1ollGm ((z : E3), (e : E3))))

/-- **From the reading along `u` to the reading along the identity**:
`Γ(e, z)⁻¹ dM⁻¹ Γ(M e, a)`. -/
def p1ollNi (a z e : S2) : E3 →L[ℝ] E3 :=
  (p1ollGi ((z : E3), (e : E3))).comp
    ((p1bvAmb (fun q : ℝ × S2 => g.ψ q.2) (0, (g.φ e : E3))).comp
      (p1ollGm ((a : E3), (g.φ e : E3))))

variable {g}

theorem p1oll_No_incD {a z : S2} {v x : E2} (h : g.φ (ncM_ex ⟨z, x⟩) = ncM_ex ⟨a, v⟩) (w : E2) :
    p1ollNo g a z (ncM_ex ⟨z, x⟩) (incD z w) =
      incD a (Ring.inverse (ncM_localAddition.transport jStd a v)
        (g.d (ncM_ex ⟨z, x⟩) (ncM_localAddition.transport jStd z x w))) := by
  have h1 := p1bvAmb_incD (Φ := fun q : ℝ × S2 => g.φ q.2) (l := 0) (w := ncM_ex ⟨z, x⟩)
    ((g.smooth_φ _).mdifferentiableAt (by simp)) (ncM_localAddition.transport jStd z x w)
  change p1ollGi _ (p1bvAmb _ _ (p1ollGm _ (incD z w))) = _
  rw [← p1oll_Gm_incD, h1, p1oll_Gi_incD]
  change p1ollGi ((a : E3), (g.φ (ncM_ex ⟨z, x⟩) : E3)) (incD (g.φ (ncM_ex ⟨z, x⟩))
    (g.d (ncM_ex ⟨z, x⟩) (ncM_localAddition.transport jStd z x w))) = _
  rw [h]

theorem p1oll_Ni_incD {a z : S2} {v x : E2} (h : g.φ (ncM_ex ⟨z, x⟩) = ncM_ex ⟨a, v⟩) (w : E2) :
    p1ollNi g a z (ncM_ex ⟨z, x⟩) (incD a w) =
      incD z (Ring.inverse (ncM_localAddition.transport jStd z x)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.ψ (ncM_ex ⟨a, v⟩)
          (ncM_localAddition.transport jStd a v w))) := by
  have h1 := p1bvAmb_incD (Φ := fun q : ℝ × S2 => g.ψ q.2) (l := 0) (w := ncM_ex ⟨a, v⟩)
    ((g.smooth_ψ _).mdifferentiableAt (by simp)) (ncM_localAddition.transport jStd a v w)
  change p1ollGi _ (p1bvAmb _ (0, (g.φ (ncM_ex ⟨z, x⟩) : E3))
    (p1ollGm ((a : E3), (g.φ (ncM_ex ⟨z, x⟩) : E3)) (incD a w))) = _
  have e : g.ψ (ncM_ex ⟨a, v⟩) = ncM_ex ⟨z, x⟩ := by rw [← h, g.left]
  refine Eq.trans ?_ (p1oll_Gi_incD z x _).symm
  rw [h, ← p1oll_Gm_incD, h1]
  change p1ollGi _ (incD (g.ψ (ncM_ex ⟨a, v⟩)) _) = _
  rw [e]

variable {d : ℕ} {a z e : P1BvArg d → S2} {q : P1BvArg d}

theorem p1oll_No_smooth (ha : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞ a q)
    (hz : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞ z q)
    (he : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞ e q) (h : g.φ (e q) ∈ ncM_hemi (a q)) :
    ContDiffAt ℝ ∞ (fun q => p1ollNo g (a q) (z q) (e q)) q := by
  have hge := p1bv_coe (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) q (g.smooth_φ (e q)) he)
  have h1 : ContDiffAt ℝ ∞ (fun q => p1ollGi ((a q : E3), (g.φ (e q) : E3))) q :=
    ContDiffAt.comp (g := p1ollGi) q (p1oll_Gi_smooth (r := ((a q : E3), (g.φ (e q) : E3))) h)
      ((p1bv_coe ha).prodMk hge)
  have h2 : ContDiffAt ℝ ∞ (fun q => p1bvAmb (fun q : ℝ × S2 => g.φ q.2) (0, (e q : E3))) q :=
    ContDiffAt.comp (g := p1bvAmb fun q : ℝ × S2 => g.φ q.2) q
      (p1bvAmb_smooth (Φ := fun q : ℝ × S2 => g.φ q.2) (l := 0) (w := e q)
      ((g.smooth_φ.comp contMDiff_snd).contMDiffAt)) (contDiffAt_const.prodMk (p1bv_coe he))
  have h3 : ContDiffAt ℝ ∞ (fun q => p1ollGm ((z q : E3), (e q : E3))) q :=
    p1oll_Gm_smooth.contDiffAt.comp q ((p1bv_coe hz).prodMk (p1bv_coe he))
  exact h1.clm_comp (h2.clm_comp h3)

theorem p1oll_Ni_smooth (ha : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞ a q)
    (hz : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞ z q)
    (he : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞ e q) (h : e q ∈ ncM_hemi (z q)) :
    ContDiffAt ℝ ∞ (fun q => p1ollNi g (a q) (z q) (e q)) q := by
  have hge := p1bv_coe (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) q (g.smooth_φ (e q)) he)
  have h1 : ContDiffAt ℝ ∞ (fun q => p1ollGi ((z q : E3), (e q : E3))) q :=
    ContDiffAt.comp (g := p1ollGi) q (p1oll_Gi_smooth (r := ((z q : E3), (e q : E3))) h)
      ((p1bv_coe hz).prodMk (p1bv_coe he))
  have h2 : ContDiffAt ℝ ∞
      (fun q => p1bvAmb (fun q : ℝ × S2 => g.ψ q.2) (0, (g.φ (e q) : E3))) q :=
    ContDiffAt.comp (g := p1bvAmb fun q : ℝ × S2 => g.ψ q.2) q
      (p1bvAmb_smooth (Φ := fun q : ℝ × S2 => g.ψ q.2) (l := 0) (w := g.φ (e q))
      ((g.smooth_ψ.comp contMDiff_snd).contMDiffAt)) (contDiffAt_const.prodMk hge)
  have h3 : ContDiffAt ℝ ∞ (fun q => p1ollGm ((a q : E3), (g.φ (e q) : E3))) q :=
    p1oll_Gm_smooth.contDiffAt.comp q ((p1bv_coe ha).prodMk hge)
  exact h1.clm_comp (h2.clm_comp h3)

end Mult

/-! ## 3. The coefficients -/

section Coef

variable {A : SectionAtlas (E := E2) sphere3 ncMU} {d : ℕ}

/-- The point `y` of the coefficients. -/
def p1ollY (zi : S2) (ε : ℝ) (q : P1BvArg d) : S2 :=
  (extChartAt 𝓘(ℝ, E2) zi).symm (sphere3.place zi ε q.1)

lemma p1ollY_smooth (zi : S2) (ε : ℝ) (q : P1BvArg d) :
    ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞ (p1ollY (d := d) zi ε) q :=
  ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) q (contMDiff_s2_symm zi _)
    ((contDiff_place (X := sphere3) zi ε).comp contDiff_fst).contMDiff.contMDiffAt

lemma p1ollE_hemi (zi : S2) (ε : ℝ) (q : P1BvArg d) :
    p1bvE zi ε q ∈ ncM_hemi (p1ollY zi ε q) := by
  unfold p1bvE p1ollY
  rw [s2Ex_eq]
  exact ncM_ex_mem_hemi _ _

/-- **The coefficients of the change of the reading**, near a section `ξ₀` with
`M ex(z, ξ₀ z)` in the hemisphere of `c(z)`. -/
theorem p1oll_exists_coefs (hA : DiscsInCharts A) (g : HolAutS2) {c : S2 → S2}
    (hc : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ c) {ξ₀ : Section E2 sphere3}
    (hξ₀ : IsContSection ncMU ξ₀) {l₀ : Fin d → ℝ} (hl₀ : l₀ ≠ 0)
    (hh : ∀ z : S2, g.φ (ncM_localAddition.ex ⟨ncMU z, ξ₀ z⟩) ∈ ncM_hemi (c z)) :
    ∃ (k₁ k₂ : P1Bu1Coef A d (Module.finrank ℝ E3) (Module.finrank ℝ E3)) (ε : ℝ), 0 < ε ∧
      ∀ (l : Fin d → ℝ) (ξ : Section E2 sphere3), ‖l - l₀‖ < ε →
        (∀ i, ∀ p ∈ closedDisc, ‖p1bvRd A ξ i p - p1bvRd A ξ₀ i p‖ < ε) →
        ∀ i, ∀ p ∈ closedDisc,
          (∀ k m, k₁.g i k m (p1bvCoord p l (p1bvRd A ξ i p)) =
            crd k (p1ollNo g (c (p1bt9y (A.center i) (A.ε i) p)) (p1bt9y (A.center i) (A.ε i) p)
              (ncM_localAddition.ex ⟨ncMU (p1bt9y (A.center i) (A.ε i) p),
                ξ (p1bt9y (A.center i) (A.ε i) p)⟩) (Module.finBasis ℝ E3 m))) ∧
          (∀ k m, k₂.g i k m (p1bvCoord p l (p1bvRd A ξ i p)) =
            crd k (p1ollNi g (c (p1bt9y (A.center i) (A.ε i) p)) (p1bt9y (A.center i) (A.ε i) p)
              (ncM_localAddition.ex ⟨ncMU (p1bt9y (A.center i) (A.ε i) p),
                ξ (p1bt9y (A.center i) (A.ε i) p)⟩) (Module.finBasis ℝ E3 m))) := by
  have ha : ∀ (zi : S2) (ε : ℝ) (q : P1BvArg d),
      ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞ (fun q => c (p1ollY zi ε q)) q := fun zi ε q =>
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) q (hc _) (p1ollY_smooth zi ε q)
  have he : ∀ (zi : S2) (ε : ℝ) (q : P1BvArg d),
      ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞ (p1bvE zi ε) q := fun zi ε q => p1bvE_smooth
  let Ω : Fin A.nd → Set (P1BvArg d) := fun i =>
    {q | g.φ (p1bvE (A.center i) (A.ε i) q) ∈ ncM_hemi (c (p1ollY (A.center i) (A.ε i) q))}
  have hΩ : ∀ i, IsOpen (Ω i) := fun i => by
    have h1 : Continuous fun q : P1BvArg d => c (p1ollY (A.center i) (A.ε i) q) :=
      continuous_iff_continuousAt.2 fun q => (ha _ _ q).continuousAt
    have h2 : Continuous fun q : P1BvArg d => p1bvE (A.center i) (A.ε i) q :=
      continuous_iff_continuousAt.2 fun q => (he _ _ q).continuousAt
    have h3 : Continuous fun q : P1BvArg d =>
        (inner ℝ (c (p1ollY (A.center i) (A.ε i) q) : E3)
          (g.φ (p1bvE (A.center i) (A.ε i) q) : E3) : ℝ) :=
      (continuous_subtype_val.comp h1).inner
        (continuous_subtype_val.comp (g.smooth_φ.continuous.comp h2))
    exact isOpen_lt (continuous_const (y := (0 : ℝ))) h3
  have hK : ∀ i, ∀ p ∈ closedDisc, (p, l₀, p1bvRd A ξ₀ i p) ∈ Ω i := fun i p _ => by
    have h := hh (p1bt9y (A.center i) (A.ε i) p)
    rw [← p1bvE_pt (l := l₀) (A.center i) (A.ε i) p] at h
    exact h
  obtain ⟨k₁, e₁, he₁, H₁⟩ := p1bv_exists_coef hA hξ₀ hl₀ (f := fun i q =>
      p1ollNo g (c (p1ollY (A.center i) (A.ε i) q)) (p1ollY (A.center i) (A.ε i) q)
        (p1bvE (A.center i) (A.ε i) q)) hΩ
    (fun i q hq => (p1oll_No_smooth (ha _ _ q) (p1ollY_smooth _ _ q) (he _ _ q)
      hq).contDiffWithinAt) hK
  obtain ⟨k₂, e₂, he₂, H₂⟩ := p1bv_exists_coef hA hξ₀ hl₀ (f := fun i q =>
      p1ollNi g (c (p1ollY (A.center i) (A.ε i) q)) (p1ollY (A.center i) (A.ε i) q)
        (p1bvE (A.center i) (A.ε i) q)) hΩ
    (fun i q hq => (p1oll_Ni_smooth (ha _ _ q) (p1ollY_smooth _ _ q) (he _ _ q)
      (p1ollE_hemi _ _ q)).contDiffWithinAt) hK
  refine ⟨k₁, k₂, min e₁ e₂, lt_min he₁ he₂, fun l ξ hl hξ i p hp => ⟨fun k m => ?_, fun k m => ?_⟩⟩
  · rw [← p1bvE_pt (l := l) (A.center i) (A.ε i) p]
    exact (H₁ i p hp l _ (hl.trans_le (min_le_left _ _))
      ((hξ i p hp).trans_le (min_le_left _ _))).2 k m
  · rw [← p1bvE_pt (l := l) (A.center i) (A.ε i) p]
    exact (H₂ i p hp l _ (hl.trans_le (min_le_right _ _))
      ((hξ i p hp).trans_le (min_le_right _ _))).2 k m

variable {E' E'' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E''] [InnerProductSpace ℝ E''] [FiniteDimensional ℝ E'']
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hA : DiscsInCharts A} {G : GlueData A}

/-- **The product represents `y ↦ L(y) ∘ ζ(y)`**, `L(y) : E' → E''`. -/
theorem p1oll_coef_rep {g : P1Bu1Coef A d (Module.finrank ℝ E'') (Module.finrank ℝ E')}
    {ξ : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep ξ v)
    (lam : Fin d → ℝ) {L : S2 → E' →L[ℝ] E''}
    (hT : ∀ i, ∀ p ∈ closedDisc, ∀ k l, g.g i k l (p1bvCoord p lam (p1bvRd A ξ i p)) =
      crd k (L (p1bt9y (A.center i) (A.ε i) p) (Module.finBasis ℝ E' l)))
    {ζ : Form E' sphere3} {w : (fibreBlocks (p1nsCst E' A) δ h0 hmono) 0}
    (hw : IsFormRep (A := p1nsCst E' A) ζ w) :
    IsFormRep (A := p1nsCst E'' A) (δ := δ) (h0 := h0) (hmono := hmono) (p1bvMl L ζ)
      (p1buC_clm g hA G δ h0 hmono (((lam, v) : (p1buCX A d δ h0 hmono) 0)) w) := by
  refine ⟨fun i e k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl A).elim j⟩
  refine (p1bv_coef_rows (hA := hA) (G := G) hr lam
    (T := fun i p => L (p1bt9y (A.center i) (A.ε i) p))
    (z := fun i e p => formAt (fun _ => (0 : E')) (A.center i) ζ
      (sphere3.discPt (A.center i) (A.ε i) p) (EuclideanSpace.single e 1)) hT
    (fun i e l => hw.1 i e l) i e k).trans (Eventually.of_forall fun p => ?_)
  change discCut p * crd k _ = discCut p * crd k _
  rw [p1bt8_formAt_const (u := fun _ : sphere3.S => (0 : E')) (fun _ => rfl)]
  refine congrArg (fun x => discCut p * crd k x) ?_
  exact (p1bt8_formAt_const (X := sphere3) (u := fun _ : sphere3.S => (0 : E''))
    (fun _ => rfl) (A.center i) (p1bvMl L ζ) _ _).symm

end Coef

end GWMemoir
