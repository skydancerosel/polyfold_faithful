import GWMemoir.P1Tau

/-!
# The complex orientation of `S²` and `(S²)³`, the sign of `χ̂` and the positivity of `τ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (pp. 9–10),
for `Q = ℙ¹ = S²`, genus `0`, `m = 3`: the forms `αᵢ` are normalized by `∫ αᵢ = 1` for the
orientation of `S²` given by its complex structure, and the invariant is computed for the
orientation of the solution set induced from the complex orientation.  This file chooses these
orientations in the charts of the library and compares them with the chart `χ̂ = t4fChi` in which
`τ = p1Tau D` is normalized (`GWMemoir.P1Tau`).

Tangent vectors of `S²` at `x` are read in the chart `chartAt E2 x` (Mathlib's `T_x S² = ℝ²`),
and those of `(S²)³` at `w` in the product chart at `w`.

## Orientations

* `p1os_orientation_eq_iff`: a basis `b` has the orientation of a nonzero alternating form `f`
  iff `f(b) > 0`.
* `p1CxDet x`, `p1CxDet_apply`: the area form `ω_x = omS2` as an alternating form,
  `v ↦ ω_x(v₀, v₁)`; **`p1CxOr x`**: its orientation; `p1CxOr_iff`.
* **`p1CxOr_complex`**: it is the complex orientation: `(v, j_x v)` is a positive basis for every
  `v ≠ 0` (`ω_x(v, j_x v) = ‖x × v‖² > 0`, `p1os_omS2_pos`).
* `p1CxDet3 w`, **`p1CxDet3_block`**: the alternating `6`-form of `(S²)³` which on block frames
  is `ω_{w₀} ∧ ω_{w₁} ∧ ω_{w₂}`; **`p1CxOr3 w`**, `p1CxOr3_iff`, `p1CxOr3_block`: the product of
  the complex orientations.

## The sign of `χ̂`

* `p1Dchi_eq_mfderiv`: `Dχ̂(w) = R ∘ Dχ(w)` (`χ = nodeU_chart`, `R : ℂ ≃ ℝ²`);
  `p1Dchi_holo`: `Dχ̂(w)(j_w v) = R(i · Dχ(w) v)` (`holChart_holo`).
* **`p1_tfChi_orientation_sign`**: at every `w ∈ dom χ̂` there is `c > 0` with
  `det(Dχ̂ v₀, Dχ̂ v₁) = c · ω_w(v₀, v₁)`: `χ̂` is orientation preserving for the complex
  orientation of `S²` and the standard orientation of `ℝ²`.
* `p1_tfChi_frame_pos`, **`p1_tfChi_orientation`**: the coordinate frame `(Dχ̂)⁻¹(e₀, e₁)` is a
  positive basis of the complex orientation.
* **`p1_chi3_frame_pos`**, **`p1_chi3_orientation`**: the coordinate frame `(Dχ̂³)⁻¹ B` of `(S²)³`
  is a positive basis of the complex orientation of `(S²)³`.

## The positivity of `τ`

* **`p1_alpha_positive`**: `αᵢ(w) = bᵢ(w) · κ(w) · ω_w` with `κ(w) > 0`, so `∫_{S²} αᵢ = 1` for
  the complex orientation.
* **`p1_tau_positive`**: at every `w`, `τ_w = (b₁(w₁) b₂(w₂) b₃(w₃)) · κ(w) · Ω_w` with
  `κ(w) > 0`, `Ω_w = p1CxDet3 w` the complex volume form; so the sign of `τ` on a complex positive
  frame is the sign of `b₁ b₂ b₃`.
* **`p1_tau_frame`**: on the coordinate frame of `χ̂³`, which is complex positive, `τ` takes the
  value `β₁(y₁) β₂(y₂) β₃(y₃)`, `y = χ̂³(w)`; with `mass_eq_one`, the integral of `τ` over
  `(S²)³` with the complex orientation, read in the chart `χ̂³`, is `∫ β₁ β₂ β₃ = 1`.  The
  normalization of `P1Tau` agrees with the memoir's (`∫ αᵢ = 1` for the orientation of `ω`), with
  sign `+1`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. Orientations of nonzero alternating forms -/

/-- **A basis is positive for the orientation of a nonzero alternating form `f` iff `f` is
positive on it.** -/
theorem p1os_orientation_eq_iff {M : Type*} [AddCommGroup M] [Module ℝ M] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ M) (f : M [⋀^ι]→ₗ[ℝ] ℝ) (hf : f ≠ 0) :
    b.orientation = rayOfNeZero ℝ f hf ↔ 0 < f b := by
  have hfb : f = f b • b.det := f.eq_smul_basis_det b
  have hne : f b ≠ 0 := fun h => hf (by rw [hfb, h, zero_smul])
  unfold Basis.orientation
  rw [ray_eq_iff]
  constructor
  · intro h
    by_contra hle
    have hlt : f b < 0 := lt_of_le_of_ne (not_lt.1 hle) hne
    have h' : SameRay ℝ b.det (f b • b.det) := by rwa [← hfb]
    rcases (sameRay_smul_right_iff).1 h' with h1 | h1
    · exact absurd h1 (not_le.2 hlt)
    · exact b.det_ne_zero h1
  · intro h
    have h' : SameRay ℝ b.det (f b • b.det) := SameRay.sameRay_pos_smul_right _ h
    rwa [← hfb] at h'

/-- A family on which a nonzero value of an alternating form is taken is linearly
independent. -/
lemma p1os_linearIndependent {M : Type*} [AddCommGroup M] [Module ℝ M] {ι : Type*}
    (f : M [⋀^ι]→ₗ[ℝ] ℝ) {v : ι → M} (hv : f v ≠ 0) : LinearIndependent ℝ v := by
  by_contra h
  exact hv (f.map_linearDependent v h)

/-! ## 2. The complex orientation of `S²` -/

/-- **`ω_x(w, j_x w) > 0`** for `w ≠ 0`: `ω_x(w, j w) = ‖x × w‖²`. -/
theorem p1os_omS2_pos (x : S2) {w : E2} (hw : w ≠ 0) : 0 < omS2Map x w (jStdMap x w) := by
  rw [omS2Map_apply, jStdMap]
  simp only [ContinuousLinearMap.comp_apply]
  rw [incD_retrD_of_perp x (inner_crossL_self _ _)]
  refine real_inner_self_pos.2 fun h0 => hw ?_
  have h1 := crossL_crossL (x : E3) (incD x w)
  rw [h0, map_zero, inner_incD, zero_smul, zero_sub, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere x, one_pow, one_smul] at h1
  have ha : incD x w = 0 := neg_eq_zero.1 h1.symm
  rw [← retrD_incD x w, ha, map_zero]

/-- **The area form of `T_x S²` as an alternating form**: `ω_x(e₀, e₁) · det`. -/
def p1CxDet (x : S2) : E2 [⋀^Fin 2]→ₗ[ℝ] ℝ := omS2Map x (p1Basis2 0) (p1Basis2 1) • p1Basis2.det

lemma p1CxDet_apply (x : S2) (v : Fin 2 → E2) : p1CxDet x v = omS2Map x (v 0) (v 1) := by
  rw [p1_bilin_eq (omS2Map x) (omS2Map_antisymm x) (v 0) (v 1)]
  change omS2Map x (p1Basis2 0) (p1Basis2 1) * p1Basis2.det v = _
  rw [p1Basis2_det_apply]
  ring

lemma p1CxDet_ne_zero (x : S2) : p1CxDet x ≠ 0 :=
  smul_ne_zero (omS2_basis_ne x) p1Basis2.det_ne_zero

/-- **The complex orientation of `T_x S²`** (read in the chart at `x`): the orientation of the area
form `ω_x`. -/
def p1CxOr (x : S2) : Orientation ℝ E2 (Fin 2) := rayOfNeZero ℝ (p1CxDet x) (p1CxDet_ne_zero x)

/-- A basis `(b₀, b₁)` of `T_x S²` is positive iff `ω_x(b₀, b₁) > 0`. -/
theorem p1CxOr_iff (x : S2) (b : Basis (Fin 2) ℝ E2) :
    b.orientation = p1CxOr x ↔ 0 < omS2Map x (b 0) (b 1) := by
  rw [p1CxOr, p1os_orientation_eq_iff, p1CxDet_apply]

/-- **`p1CxOr` is the orientation of the complex structure `j`**: for every `v ≠ 0`, `(v, j_x v)`
is a basis of `T_x S²`, and it is positive. -/
theorem p1CxOr_complex (x : S2) {v : E2} (hv : v ≠ 0) :
    ∃ b : Basis (Fin 2) ℝ E2, b 0 = v ∧ b 1 = jStdMap x v ∧ b.orientation = p1CxOr x := by
  have hpos : 0 < p1CxDet x ![v, jStdMap x v] := by
    rw [p1CxDet_apply]; exact p1os_omS2_pos x hv
  have hli := p1os_linearIndependent (p1CxDet x) hpos.ne'
  have hc : Fintype.card (Fin 2) = finrank ℝ E2 := by simp
  set b := basisOfLinearIndependentOfCardEqFinrank hli hc
  have hb : ⇑b = ![v, jStdMap x v] := coe_basisOfLinearIndependentOfCardEqFinrank hli hc
  refine ⟨b, by rw [hb]; rfl, by rw [hb]; rfl, ?_⟩
  rw [p1CxOr, p1os_orientation_eq_iff, hb]
  exact hpos

/-! ## 3. The sign of `χ̂` -/

/-- The coordinates `R : ℂ ≃ ℝ²` in the basis `1, i`. -/
local notation "Rc" => Complex.orthonormalBasisOneI.repr

lemma p1os_R_apply (z : ℂ) : Rc z 0 = z.re ∧ Rc z 1 = z.im := by
  have h := Complex.orthonormalBasisOneI_repr_apply z
  exact ⟨congrFun h 0, congrFun h 1⟩

/-- `det(R a, R(i a)) = |a|²`. -/
lemma p1os_det_R (a : ℂ) : p1Basis2.det ![Rc a, Rc (Complex.I * a)] = Complex.normSq a := by
  rw [p1Basis2_det_apply]
  obtain ⟨h0, h1⟩ := p1os_R_apply a
  obtain ⟨h2, h3⟩ := p1os_R_apply (Complex.I * a)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h0, h1, h2, h3, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.mul_im]
  ring

/-- **`Dχ̂(w) = R ∘ Dχ(w)`**, `χ = nodeU_chart`: the derivative of the chart change from the chart
at `w` to `χ̂ = R ∘ χ` is `R` composed with the tangent map of `χ`. -/
theorem p1Dchi_eq_mfderiv {w : S2} (hw : w ∈ t4fChi.source) (v : E2) :
    p1Dchi w v = Rc (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart w v) := by
  have hmd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart w :=
    (holChart_holo (-1) (by norm_num) w hw).1
  have hfun : ⇑(𝓘(ℝ, E2).extendCoordChange (chartAt E2 w) t4fChi) =
      Rc ∘ writtenInExtChartAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) w nodeU_chart := by
    funext y; rfl
  have hpt : (chartAt E2 w).extend 𝓘(ℝ, E2) w = extChartAt 𝓘(ℝ, E2) w w := rfl
  change fderivWithin ℝ (𝓘(ℝ, E2).extendCoordChange (chartAt E2 w) t4fChi) (range 𝓘(ℝ, E2))
    ((chartAt E2 w).extend 𝓘(ℝ, E2) w) v = _
  rw [hfun, hpt, LinearIsometryEquiv.comp_fderivWithin _
    (by rw [modelWithCornersSelf_coe, range_id]; exact uniqueDiffWithinAt_univ), hmd.mfderiv]
  rfl

/-- **`χ̂` is holomorphic**: `Dχ̂(w)(j_w v) = R(i · Dχ(w) v)`. -/
theorem p1Dchi_holo {w : S2} (hw : w ∈ t4fChi.source) (v : E2) :
    p1Dchi w (jStdMap w v) =
      Rc (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart w v)) := by
  rw [p1Dchi_eq_mfderiv hw]
  exact congrArg _ ((holChart_holo (-1) (by norm_num) w hw).2 v)

/-- `Dχ̂(w)⁻¹ ∘ Dχ̂(w) = id`. -/
lemma p1os_dchiInv_dchi {w : S2} (hw : w ∈ t4fChi.source) (v : E2) :
    P1DiscData.dchiInv w (p1Dchi w v) = v := by
  change chartChangeDeriv 𝓘(ℝ, E2) t4fChi (chartAt E2 w) w
    (chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 w) t4fChi w v) = v
  rw [chartChangeDeriv_comp_apply (n := ∞) (by simp)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E2)) w) t4fChi_mem
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E2)) w) (mem_chart_source E2 w) hw
    (mem_chart_source E2 w), chartChangeDeriv_self (mem_chart_source E2 w)]
  rfl

/-- `Dχ̂(w) ∘ Dχ̂(w)⁻¹ = id`. -/
lemma p1os_dchi_dchiInv {w : S2} (hw : w ∈ t4fChi.source) (u : E2) :
    p1Dchi w (P1DiscData.dchiInv w u) = u := by
  change chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 w) t4fChi w
    (chartChangeDeriv 𝓘(ℝ, E2) t4fChi (chartAt E2 w) w u) = u
  rw [chartChangeDeriv_comp_apply (n := ∞) (by simp) t4fChi_mem
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E2)) w) t4fChi_mem hw
    (mem_chart_source E2 w) hw, chartChangeDeriv_self hw]
  rfl

/-- `det(Dχ̂ v, Dχ̂ (j v)) > 0` for `v ≠ 0`. -/
lemma p1os_det_dchi_j_pos {w : S2} (hw : w ∈ t4fChi.source) {v : E2} (hv : v ≠ 0) :
    0 < p1Basis2.det ![p1Dchi w v, p1Dchi w (jStdMap w v)] := by
  set a : ℂ := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart w v with ha
  have h1 : p1Dchi w v = Rc a := p1Dchi_eq_mfderiv hw v
  have h2 : p1Dchi w (jStdMap w v) = Rc (Complex.I * a) := p1Dchi_holo hw v
  rw [h1, h2, p1os_det_R]
  refine Complex.normSq_pos.2 fun h => hv ?_
  have h3 : p1Dchi w v = 0 := by rw [h1, h, map_zero]
  rw [← p1os_dchiInv_dchi hw v, h3, map_zero]

lemma p1os_comp_vec (A : E2 →L[ℝ] E2) (v₀ v₁ : E2) :
    (fun i => A (![v₀, v₁] i)) = ![A v₀, A v₁] := by
  funext i; fin_cases i <;> rfl

/-- **The sign of `χ̂` against the complex orientation**: at every `w ∈ dom χ̂` there is `c > 0`
with `det(Dχ̂ v₀, Dχ̂ v₁) = c · ω_w(v₀, v₁)` for all `v₀, v₁ ∈ T_w S²`.  So `χ̂` carries the
complex orientation of `S²` to the standard orientation `(e₀, e₁)` of `ℝ²`. -/
theorem p1_tfChi_orientation_sign {w : S2} (hw : w ∈ t4fChi.source) :
    ∃ c : ℝ, 0 < c ∧ ∀ v₀ v₁ : E2,
      p1Basis2.det ![p1Dchi w v₀, p1Dchi w v₁] = c * omS2Map w v₀ v₁ := by
  set A := p1Dchi w
  set Gf : E2 [⋀^Fin 2]→ₗ[ℝ] ℝ := p1Basis2.det.compLinearMap (A : E2 →ₗ[ℝ] E2)
  have hG : ∀ v₀ v₁, p1Basis2.det ![A v₀, A v₁] = Gf p1Basis2 * p1Basis2.det ![v₀, v₁] := by
    intro v₀ v₁
    have h := congrArg (fun f => f ![v₀, v₁]) (Gf.eq_smul_basis_det p1Basis2)
    simp only [AlternatingMap.smul_apply, smul_eq_mul] at h
    rw [← h]
    change _ = p1Basis2.det (fun i => A (![v₀, v₁] i))
    rw [p1os_comp_vec]
  set cw := omS2Map w (p1Basis2 0) (p1Basis2 1)
  have hω : ∀ v₀ v₁, omS2Map w v₀ v₁ = cw * p1Basis2.det ![v₀, v₁] := by
    intro v₀ v₁
    have h := p1CxDet_apply w ![v₀, v₁]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [← h]; rfl
  have hcw : cw ≠ 0 := omS2_basis_ne w
  set e := p1Basis2 0
  have he : e ≠ 0 := p1Basis2.ne_zero 0
  have h1 := p1os_det_dchi_j_pos hw he
  have h2 := p1os_omS2_pos w he
  rw [hG] at h1
  rw [hω] at h2
  have hprod : 0 < Gf p1Basis2 * cw := by
    have h3 := mul_pos h1 h2
    have h4 : Gf p1Basis2 * p1Basis2.det ![e, jStdMap w e] *
        (cw * p1Basis2.det ![e, jStdMap w e]) =
        (Gf p1Basis2 * cw) * (p1Basis2.det ![e, jStdMap w e]) ^ 2 := by ring
    rw [h4] at h3
    exact pos_of_mul_pos_left h3 (sq_nonneg _)
  refine ⟨Gf p1Basis2 / cw, ?_, fun v₀ v₁ => ?_⟩
  · have : Gf p1Basis2 / cw = (Gf p1Basis2 * cw) / cw ^ 2 := by field_simp
    rw [this]
    exact div_pos hprod (by positivity)
  · rw [hG, hω]
    field_simp

/-- **The coordinate frame `(Dχ̂)⁻¹(e₀, e₁)` is positive for `ω`.** -/
theorem p1_tfChi_frame_pos {w : S2} (hw : w ∈ t4fChi.source) :
    0 < omS2Map w (P1DiscData.dchiInv w (p1Basis2 0)) (P1DiscData.dchiInv w (p1Basis2 1)) := by
  obtain ⟨c, hc, hdet⟩ := p1_tfChi_orientation_sign hw
  have h := hdet (P1DiscData.dchiInv w (p1Basis2 0)) (P1DiscData.dchiInv w (p1Basis2 1))
  rw [p1os_dchi_dchiInv hw, p1os_dchi_dchiInv hw] at h
  have h1 : p1Basis2.det ![p1Basis2 0, p1Basis2 1] = 1 := by
    have : ![p1Basis2 0, p1Basis2 1] = ⇑p1Basis2 := by funext i; fin_cases i <;> rfl
    rw [this, Basis.det_self]
  rw [h1] at h
  by_contra hle
  have : c * omS2Map w (P1DiscData.dchiInv w (p1Basis2 0))
      (P1DiscData.dchiInv w (p1Basis2 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.1 hle)
  linarith

/-- **`χ̂` is orientation preserving for the complex orientation**: every basis of `T_w S²` read
`(e₀, e₁)` by `Dχ̂(w)` is positive for `p1CxOr w`. -/
theorem p1_tfChi_orientation {w : S2} (hw : w ∈ t4fChi.source) (b : Basis (Fin 2) ℝ E2)
    (hb : ∀ a, b a = P1DiscData.dchiInv w (p1Basis2 a)) : b.orientation = p1CxOr w := by
  rw [p1CxOr_iff, hb, hb]
  exact p1_tfChi_frame_pos hw

/-! ## 4. The complex orientation of `(S²)³` -/

/-- **The complex volume form of `T_w(S²)³`** (read in the chart at `w`):
`(∏ᵢ ω_{wᵢ}(e₀, e₁)) · det_B`.  On block frames it is `ω_{w₀} ∧ ω_{w₁} ∧ ω_{w₂}`
(`p1CxDet3_block`). -/
def p1CxDet3 (w : Fin 3 → S2) : (Fin 3 → E2) [⋀^Fin 6]→ₗ[ℝ] ℝ :=
  (∏ i, omS2Map (w i) (p1Basis2 0) (p1Basis2 1)) • p1Basis.det

lemma p1CxDet3_ne_zero (w : Fin 3 → S2) : p1CxDet3 w ≠ 0 :=
  smul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => omS2_basis_ne (w i)) p1Basis.det_ne_zero

/-- **`p1CxDet3 = ω_{w₀} ∧ ω_{w₁} ∧ ω_{w₂}`** on block frames
`(ι₀ u₀₀, ι₀ u₀₁, ι₁ u₁₀, ι₁ u₁₁, ι₂ u₂₀, ι₂ u₂₁)`. -/
theorem p1CxDet3_block (w : Fin 3 → S2) (u : Fin 3 → Fin 2 → E2) :
    p1CxDet3 w (fun j => Pi.single (p1Idx.symm j).1 (u (p1Idx.symm j).1 (p1Idx.symm j).2)) =
      ∏ i, omS2Map (w i) (u i 0) (u i 1) := by
  change (∏ i, omS2Map (w i) (p1Basis2 0) (p1Basis2 1)) * p1Basis.det _ = _
  rw [p1Basis_det_block, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact p1CxDet_apply (w i) (u i)

/-- **The complex orientation of `T_w(S²)³`**: the orientation of `p1CxDet3 w`, the product of the
complex orientations of the factors (`p1CxOr3_block`). -/
def p1CxOr3 (w : Fin 3 → S2) : Orientation ℝ (Fin 3 → E2) (Fin 6) :=
  rayOfNeZero ℝ (p1CxDet3 w) (p1CxDet3_ne_zero w)

theorem p1CxOr3_iff (w : Fin 3 → S2) (b : Basis (Fin 6) ℝ (Fin 3 → E2)) :
    b.orientation = p1CxOr3 w ↔ 0 < p1CxDet3 w b := by
  rw [p1CxOr3, p1os_orientation_eq_iff]

/-- **A block basis whose blocks are positive for the complex orientations of the factors is
positive for `p1CxOr3`.** -/
theorem p1CxOr3_block (w : Fin 3 → S2) (u : Fin 3 → Fin 2 → E2)
    (hu : ∀ i, 0 < omS2Map (w i) (u i 0) (u i 1)) (b : Basis (Fin 6) ℝ (Fin 3 → E2))
    (hb : ∀ j, b j = Pi.single (p1Idx.symm j).1 (u (p1Idx.symm j).1 (p1Idx.symm j).2)) :
    b.orientation = p1CxOr3 w := by
  rw [p1CxOr3_iff]
  have : ⇑b = fun j => Pi.single (p1Idx.symm j).1 (u (p1Idx.symm j).1 (p1Idx.symm j).2) :=
    funext hb
  rw [this, p1CxDet3_block]
  exact Finset.prod_pos fun i _ => hu i

/-- The basis `B` is the block basis of the standard bases of the factors. -/
lemma p1Basis_eq_block (j : Fin 6) :
    p1Basis j = Pi.single (p1Idx.symm j).1 (p1Basis2 (p1Idx.symm j).2) := by
  rw [p1Basis, Basis.reindex_apply, Pi.basis_apply]

/-- The coordinate frame `(Dχ̂³)⁻¹ B` of `(S²)³` is a block frame. -/
lemma p1os_chi3_frame_eq (w : Fin 3 → S2) (j : Fin 6) :
    ContinuousLinearMap.piMap (fun i => P1DiscData.dchiInv (w i)) (p1Basis j) =
      Pi.single (p1Idx.symm j).1
        (P1DiscData.dchiInv (w (p1Idx.symm j).1) (p1Basis2 (p1Idx.symm j).2)) := by
  rw [p1Basis_eq_block, P1DiscData.piMap_single]

/-- **The coordinate frame of `χ̂³` is positive for the complex orientation of `(S²)³`.** -/
theorem p1_chi3_frame_pos {w : Fin 3 → S2} (hw : ∀ i, w i ∈ t4fChi.source) :
    0 < p1CxDet3 w
      (fun j => ContinuousLinearMap.piMap (fun i => P1DiscData.dchiInv (w i)) (p1Basis j)) := by
  set u : Fin 3 → Fin 2 → E2 := fun i a => P1DiscData.dchiInv (w i) (p1Basis2 a) with hu
  have e : (fun j => ContinuousLinearMap.piMap (fun i => P1DiscData.dchiInv (w i)) (p1Basis j)) =
      fun j => Pi.single (p1Idx.symm j).1 (u (p1Idx.symm j).1 (p1Idx.symm j).2) :=
    funext fun j => p1os_chi3_frame_eq w j
  rw [e, p1CxDet3_block]
  exact Finset.prod_pos fun i _ => p1_tfChi_frame_pos (hw i)

/-- **`χ̂³` is orientation preserving for the complex orientation of `(S²)³`**: every basis of
`T_w(S²)³` read `B` by `Dχ̂³(w)` is positive for `p1CxOr3 w`. -/
theorem p1_chi3_orientation {w : Fin 3 → S2} (hw : ∀ i, w i ∈ t4fChi.source)
    (b : Basis (Fin 6) ℝ (Fin 3 → E2))
    (hb : ∀ j, b j = ContinuousLinearMap.piMap (fun i => P1DiscData.dchiInv (w i)) (p1Basis j)) :
    b.orientation = p1CxOr3 w := by
  rw [p1CxOr3_iff, show ⇑b = _ from funext hb]
  exact p1_chi3_frame_pos hw

/-! ## 5. The positivity of `τ` -/

namespace P1DiscData

variable (D : P1DiscData)

/-- **`αᵢ` is `bᵢ` times a positive multiple of the area form**: at every `w` there is `κ > 0` with
`αᵢ(w)(v₀, v₁) = bᵢ(w) · κ · ω_w(v₀, v₁)`.  So `∫_{S²} αᵢ = ∫ βᵢ = 1` holds for the complex
orientation of `S²`. -/
theorem p1_alpha_positive (i : Fin 3) (w : S2) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ v : Fin 2 → E2,
      D.alpha i w v = D.bump i w * κ * omS2Map w (v 0) (v 1) := by
  by_cases hw : w ∈ t4fChi.source
  · obtain ⟨c, hc, hdet⟩ := p1_tfChi_orientation_sign hw
    refine ⟨c, hc, fun v => ?_⟩
    rw [alpha_apply, mul_assoc, ← hdet]
    congr 2
    funext a; fin_cases a <;> rfl
  · refine ⟨1, one_pos, fun v => ?_⟩
    rw [alpha_apply, D.bump_of_not_mem hw, zero_mul, zero_mul, zero_mul]

/-- **`τ` is `b₁ b₂ b₃` times a positive multiple of the complex volume form**: at every `w` there
is `κ > 0` with `τ_w = b₁(w₁) b₂(w₂) b₃(w₃) · κ · Ω_w`, `Ω_w = p1CxDet3 w`.  So on a frame positive
for the complex orientation the sign of `τ` is the sign of `b₁ b₂ b₃`, and `τ` integrates
positively against the complex orientation where the bumps are nonnegative. -/
theorem p1_tau_positive (w : Fin 3 → S2) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ v : Fin 6 → (Fin 3 → E2),
      D.form w v = (∏ i, D.bump i (w i)) * κ * p1CxDet3 w v := by
  by_cases hall : ∀ i, w i ∈ t4fChi.source
  · have hc := fun i => p1_tfChi_orientation_sign (hall i)
    choose c hcpos hcdet using hc
    refine ⟨∏ i, c i, Finset.prod_pos fun i _ => hcpos i, fun v => ?_⟩
    rw [formD_apply, p1Det_apply]
    have hG := congrArg (fun f => f v)
      ((p1Basis.det.compLinearMap (p1A w : (Fin 3 → E2) →ₗ[ℝ] (Fin 3 → E2))).eq_smul_basis_det
        p1Basis)
    simp only [AlternatingMap.smul_apply, smul_eq_mul, AlternatingMap.compLinearMap_apply,
      ContinuousLinearMap.coe_coe] at hG
    rw [hG]
    set u : Fin 3 → Fin 2 → E2 := fun i a => p1Dchi (w i) (p1Basis2 a) with hu
    have e : (fun j => p1A w (p1Basis j)) =
        fun j => Pi.single (p1Idx.symm j).1 (u (p1Idx.symm j).1 (p1Idx.symm j).2) := by
      funext j
      rw [p1Basis_eq_block, p1A, piMap_single]
    have hGB : p1Basis.det (fun j => p1A w (p1Basis j)) =
        ∏ i, c i * omS2Map (w i) (p1Basis2 0) (p1Basis2 1) := by
      rw [e, p1Basis_det_block]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← hcdet i]
      congr 1
      funext a; fin_cases a <;> rfl
    rw [hGB, Finset.prod_mul_distrib]
    have hO : p1CxDet3 w v =
        (∏ i, omS2Map (w i) (p1Basis2 0) (p1Basis2 1)) * p1Basis.det v := rfl
    rw [hO]
    ring
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have h0 : ∏ j, D.bump j (w j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (D.bump_of_not_mem hi)
    refine ⟨1, one_pos, fun v => ?_⟩
    rw [formD_apply, h0, zero_mul, zero_mul, zero_mul]

/-- **`τ` on the coordinate frame of `χ̂³`, a complex positive frame**: at `w ∈ (dom χ̂)³` the
frame `(Dχ̂³)⁻¹ B` is positive for the complex orientation of `(S²)³` and
`τ_w((Dχ̂³)⁻¹ B) = β₁(y₁) β₂(y₂) β₃(y₃)`, `y = χ̂³(w)` (`form_frame`).  With `mass_eq_one`: the
integral of `τ` over `(S²)³` with the complex orientation, read in the chart `χ̂³`, is
`∫ β₁ β₂ β₃ = 1`. -/
theorem p1_tau_frame {w : Fin 3 → S2} (hw : ∀ i, w i ∈ t4fChi.source) :
    0 < p1CxDet3 w
        (fun j => ContinuousLinearMap.piMap (fun i => dchiInv (w i)) (p1Basis j)) ∧
      D.form w (fun j => ContinuousLinearMap.piMap (fun i => dchiInv (w i)) (p1Basis j)) =
        ∏ i, D.β i (t4fChi (w i)) ∧
      D.mass = 1 :=
  ⟨p1_chi3_frame_pos hw, D.form_frame hw, D.mass_eq_one⟩

end P1DiscData

end GWMemoir
