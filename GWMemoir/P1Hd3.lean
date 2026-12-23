import GWMemoir.P1Hd1
import GWMemoir.P1Hd2
import GWMemoir.P1Jc5

/-!
# Maps `S² → S²` of equal area differ by a smooth family of rotations

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9.

* `p1hdFrm`: the rotation carrying one frame to another; `p1hd_frm_isRot`.
* `P1hdIsRot c`: the Möbius map of the triple `c` is a rotation; `p1hd_exists_conf`: the triple of
  a rotation.
* `p1hd_dens`: the density of `u*ω` in the stereographic coordinate; `p1hd_dens_int`: two maps of
  equal area which agree near `e₂` have densities with difference of integral `0`.
* **`p1hd_lift_rot`**: if `u, v : S² → S²` are smooth, agree near `e₂` and have the same area, then
  `u(y) = M_{c(y)}(v(y))` for a smooth family `c` of rotations which is the identity near `e₂`.
-/

set_option maxSynthPendingDepth 3

open scoped ContDiff Topology Manifold
open Set Function Filter Metric MeasureTheory

noncomputable section

namespace GWMemoir

/-! ## 1. The rotation carrying one frame to another -/

section Frm

/-- The linear map carrying the frame `(c, V × c, V)` to `(a, U × a, U)`. -/
def p1hdFrm (V c U a : E3) : E3 →L[ℝ] E3 :=
  (innerSL ℝ c).smulRight a + (innerSL ℝ (crossL V c)).smulRight (crossL U a) +
    (innerSL ℝ V).smulRight U

variable {V c U a : E3}

lemma p1hdFrm_apply (V c U a w : E3) : p1hdFrm V c U a w =
    inner ℝ c w • a + inner ℝ (crossL V c) w • crossL U a + inner ℝ V w • U := by
  simp [p1hdFrm]

/-- The cross product in a frame. -/
lemma p1hd_cross_frame (hU : inner ℝ U U = 1) (ha : inner ℝ a a = 1) (h : inner ℝ U a = 0)
    (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    crossL (x₁ • a + x₂ • crossL U a + x₃ • U) (y₁ • a + y₂ • crossL U a + y₃ • U) =
      (x₂ * y₃ - x₃ * y₂) • a + (x₃ * y₁ - x₁ * y₃) • crossL U a + (x₁ * y₂ - x₂ * y₁) • U := by
  obtain ⟨h1, h2, -, -, -⟩ := p1hd_cross_basis hU ha h
  have h3 : crossL (crossL U a) U = a := by rw [p1hd_cross_skew, h1, neg_neg]
  have h4 : crossL (crossL U a) a = -U := by rw [p1hd_cross_skew, h2]
  have h5 : crossL a U = -crossL U a := p1hd_cross_skew _ _
  simp only [map_add, map_smul, add_apply, smul_apply, p1hd_cross_self, h1, h2, h3, h4, h5]
  module

lemma p1hdFrm_V (hV : inner ℝ V V = 1) (hc : inner ℝ c c = 1) (h : inner ℝ V c = 0) :
    p1hdFrm V c U a V = U := by
  obtain ⟨-, -, -, h4, -⟩ := p1hd_cross_basis hV hc h
  rw [p1hdFrm_apply, hV, real_inner_comm V c, h, real_inner_comm V (crossL V c), h4]
  simp

/-- **It is a rotation.** -/
theorem p1hd_frm_isRot (hV : inner ℝ V V = 1) (hc : inner ℝ c c = 1) (h : inner ℝ V c = 0)
    (hU : inner ℝ U U = 1) (ha : inner ℝ a a = 1) (h' : inner ℝ U a = 0) :
    ∃ R : E3 ≃ₗᵢ[ℝ] E3, IsRot R ∧ ∀ w, R w = p1hdFrm V c U a w := by
  obtain ⟨-, -, b3, b4, b5⟩ := p1hd_cross_basis hU ha h'
  have b3' : inner ℝ (crossL U a) U = 0 := by rw [real_inner_comm]; exact b4
  have b4' : inner ℝ (crossL U a) a = 0 := by rw [real_inner_comm]; exact b5
  have b5' : inner ℝ a U = 0 := by rw [real_inner_comm]; exact h'
  have hin : ∀ x y, inner ℝ (p1hdFrm V c U a x) (p1hdFrm V c U a y) = inner ℝ x y := fun x y => by
    rw [p1hd_inner_expand hV hc h x y]
    simp only [p1hdFrm_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, hU, ha, h', b3, b4, b5, b3', b4', b5']
    ring
  let L : E3 →ₗᵢ[ℝ] E3 := (p1hdFrm V c U a).toLinearMap.isometryOfInner hin
  refine ⟨L.toLinearIsometryEquiv rfl, fun x y => ?_, fun w => rfl⟩
  change p1hdFrm V c U a (crossL x y) = crossL (p1hdFrm V c U a x) (p1hdFrm V c U a y)
  have e : p1hdFrm V c U a (crossL x y) = p1hdFrm V c U a (crossL
      (inner ℝ c x • c + inner ℝ (crossL V c) x • crossL V c + inner ℝ V x • V)
      (inner ℝ c y • c + inner ℝ (crossL V c) y • crossL V c + inner ℝ V y • V)) := by
    rw [← p1hd_expand hV hc h x, ← p1hd_expand hV hc h y]
  obtain ⟨-, -, c3, c4, c5⟩ := p1hd_cross_basis hV hc h
  have c3' : inner ℝ (crossL V c) V = 0 := by rw [real_inner_comm]; exact c4
  have c4' : inner ℝ (crossL V c) c = 0 := by rw [real_inner_comm]; exact c5
  have c5' : inner ℝ c V = 0 := by rw [real_inner_comm]; exact h
  have k1 : p1hdFrm V c U a c = a := by rw [p1hdFrm_apply, hc, c4', h]; simp
  have k2 : p1hdFrm V c U a (crossL V c) = crossL U a := by rw [p1hdFrm_apply, c3, c5, c4]; simp
  rw [e, p1hd_cross_frame hV hc h, map_add, map_add, map_smul, map_smul, map_smul, k1, k2,
    p1hdFrm_V hV hc h, p1hdFrm_apply V c U a x, p1hdFrm_apply V c U a y, p1hd_cross_frame hU ha h']

/-- The rotation of a frame to itself is the identity. -/
lemma p1hdFrm_self (hV : inner ℝ V V = 1) (hc : inner ℝ c c = 1) (h : inner ℝ V c = 0) (w : E3) :
    p1hdFrm V c V c w = w := by
  rw [p1hdFrm_apply]; exact (p1hd_expand hV hc h w).symm

end Frm

/-! ## 2. Triples of rotations -/

/-- The Möbius map of the triple `c` is a rotation. -/
def P1hdIsRot (c : p1Conf3) : Prop := ∃ R : E3 ≃ₗᵢ[ℝ] E3, IsRot R ∧ ∀ w, p1Mob c w = rotS R w

/-- The triple of a rotation. -/
def p1hdConf (R : E3 ≃ₗᵢ[ℝ] E3) : p1Conf3 :=
  ⟨(rotS R (pt 0), rotS R (pt 1), rotS R (pt 2)),
    fun h => p1hd_pt_ne (by decide) (rotS_injective R h),
    fun h => p1hd_pt_ne (by decide) (rotS_injective R h),
    fun h => p1hd_pt_ne (by decide) (rotS_injective R h)⟩

theorem p1Mob_p1hdConf {R : E3 ≃ₗᵢ[ℝ] E3} (hR : IsRot R) (w : S2) :
    p1Mob (p1hdConf R) w = rotS R w :=
  (congrFun (p1Mob_unique (p1hdConf R) (rotAut hR) fun i => by fin_cases i <;> rfl) w).symm

lemma p1hd_std_isRot : P1hdIsRot p1Std :=
  ⟨LinearIsometryEquiv.refl ℝ E3, fun _ _ => rfl, fun w => by rw [p1Mob_std]; rfl⟩

/-- A smooth family of linear maps, each of them a rotation, is a smooth family of triples. -/
theorem p1hd_exists_conf {T : S2 → E3 →L[ℝ] E3} (hT : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3 →L[ℝ] E3) ∞ T)
    (hR : ∀ y, ∃ R : E3 ≃ₗᵢ[ℝ] E3, IsRot R ∧ ∀ w, R w = T y w) :
    ∃ c : S2 → p1Conf3, ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c ∧ (∀ y, P1hdIsRot (c y)) ∧
      ∀ y w, ((p1Mob (c y) w : S2) : E3) = T y w := by
  choose R hR hRT using hR
  have hsm : ∀ i : Fin 3, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun y => rotS (R y) (pt i) := fun i => by
    refine ContMDiff.codRestrict_sphere (n := 2) (f := fun y => R y (pt i : E3)) ?_
      (fun y => rot_mem_sphere (R y) (pt i))
    have e : (fun y => R y (pt i : E3)) = fun y => T y (pt i : E3) := funext fun y => hRT y _
    rw [e]
    exact ((ContinuousLinearMap.apply ℝ E3 (pt i : E3)).contDiff.contMDiff).comp hT
  refine ⟨fun y => p1hdConf (R y), fun y => p1hd_conf_smoothAt (hsm 0 y) (hsm 1 y) (hsm 2 y),
    fun y => ⟨R y, hR y, p1Mob_p1hdConf (hR y)⟩, fun y w => ?_⟩
  rw [p1Mob_p1hdConf (hR y), rotS_coe, hRT]

/-! ## 3. The densities in the plane -/

section Dens


/-- A map into `S²`, read in the stereographic coordinate and in `ℝ³`. -/
def p1hdRd (u : S2 → S2) (z : ℂ) : E3 := (u ((holChart (1 : ℝ) (by norm_num)).symm z) : E3)

variable {u v : S2 → S2}

lemma p1hdRd_smooth (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) : ContDiff ℝ ∞ (p1hdRd u) :=
  ((contMDiff_coe_sphere (n := 2) (m := ∞)).comp
    (hu.comp (contMDiff_holChart_symm 1 (by norm_num)))).contDiff

lemma p1hdRd_one (u : S2 → S2) (z : ℂ) : inner ℝ (p1hdRd u z) (p1hdRd u z) = 1 := by
  rw [real_inner_self_eq_norm_sq, p1hdRd, norm_eq_of_mem_sphere, one_pow]

lemma p1hd_src (y : S2) : y ∈ (holChart (1 : ℝ) (by norm_num)).source ↔ y ≠ pt 2 := by
  change (1 : ℝ) * (y : E3) 2 ≠ 1 ↔ _
  rw [one_mul]
  constructor
  · rintro h rfl
    exact h (by simp [pt])
  · intro h h2
    apply h
    have h3 := S2_sq y
    rw [h2] at h3
    have h0 : (y : E3) 0 = 0 := by nlinarith [sq_nonneg ((y : E3) 0), sq_nonneg ((y : E3) 1)]
    have h1 : (y : E3) 1 = 0 := by nlinarith [sq_nonneg ((y : E3) 0), sq_nonneg ((y : E3) 1)]
    apply Subtype.ext
    ext i
    fin_cases i
    · simpa [pt] using h0
    · simpa [pt] using h1
    · simpa [pt] using h2

lemma p1hdRd_fderiv (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (z v : ℂ) :
    fderiv ℝ (p1hdRd u) z v = incD (u ((holChart (1 : ℝ) (by norm_num)).symm z))
      (p1jcD u ((holChart (1 : ℝ) (by norm_num)).symm z) (DtauS 1 (by norm_num) z v)) := by
  set q := (holChart (1 : ℝ) (by norm_num)).symm z with hq
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (holChart (1 : ℝ) (by norm_num)).symm z
      (DtauS 1 (by norm_num) z) := (mdifferentiable_holChart_symm 1 (by norm_num) z).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u q (p1jcD u q) :=
    ((hu q).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (u q) (incD (u q)) :=
    ((contMDiff_coe_sphere (m := ∞) (n := 2) (u q)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 := HasMFDerivAt.comp z h3 (HasMFDerivAt.comp z h2 h1)
  have h5 : HasFDerivAt (p1hdRd u) ((incD (u q)).comp ((p1jcD u q).comp
      (DtauS 1 (by norm_num) z))) z := hasMFDerivAt_iff_hasFDerivAt.1 h4
  exact congrArg (fun T : ℂ →L[ℝ] E3 => T v) h5.fderiv

lemma p1hd_sig_stereoD (z : ℂ) (v : E2) :
    stereoD 1 (((holChart (1 : ℝ) (by norm_num)).symm z : S2) : E3)
      (incD ((holChart (1 : ℝ) (by norm_num)).symm z) v) =
      DsigS 1 (by norm_num) ((holChart (1 : ℝ) (by norm_num)).symm z) v := by
  set q := (holChart (1 : ℝ) (by norm_num)).symm z with hq
  have hd : 1 - 1 * (q : E3) 2 ≠ 0 := one_sub_ne 1 (by norm_num) z
  obtain ⟨h1, h2⟩ := fderiv_stereoC 1 (q : E3) (incD q v) hd
  rw [← h2]
  have h3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) q (incD q) :=
    ((contMDiff_coe_sphere (m := ∞) (n := 2) q).mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 := HasMFDerivAt.comp q h1.hasFDerivAt.hasMFDerivAt h3
  have h5 := h4.mfderiv
  exact (congrArg (fun T : E2 →L[ℝ] ℂ => T v) h5).symm

/-- **The density of `u*ω`** in the stereographic coordinate. -/
theorem p1hd_dens (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (z : ℂ) :
    p1hdDn (p1hdRd u) z = p1jcDens 1 (by norm_num) (p1jcH u) z := by
  set q := (holChart (1 : ℝ) (by norm_num)).symm z with hq
  have hd : 1 - 1 * (q : E3) 2 ≠ 0 := one_sub_ne 1 (by norm_num) z
  have h1 := p1jc_H_eq hu q (DtauS 1 (by norm_num) z 1) (DtauS 1 (by norm_num) z Complex.I)
  rw [p1jc_omS2_apply, p1jc_omS2_apply] at h1
  have h2 := p1jc_stereoD_det 1 (by norm_num) (p1jc_sphere_coord q)
    (p1jc_incD_coord q (DtauS 1 (by norm_num) z 1))
    (p1jc_incD_coord q (DtauS 1 (by norm_num) z Complex.I)) hd
  rw [p1hd_sig_stereoD, p1hd_sig_stereoD, DsigS_DtauS, DsigS_DtauS] at h2
  simp only [Complex.one_re, Complex.I_im, Complex.one_im, Complex.I_re, mul_one, mul_zero,
    sub_zero] at h2
  rw [p1hdDn, p1hdRd_fderiv hu, p1hdRd_fderiv hu]
  refine h1.trans ?_
  rw [p1jcDens]
  congr 1
  rw [← hq]
  have he : (1 - 1 * (q : E3) 2) * (1 - 1 * (q : E3) 2)⁻¹ = 1 := mul_inv_cancel₀ hd
  generalize (1 - 1 * (q : E3) 2)⁻¹ = e at he h2
  generalize inner ℝ (crossL (q : E3) _) _ = W at h2 ⊢
  linear_combination (-(1 - 1 * (q : E3) 2) ^ 2) * h2 - W * ((1 - 1 * (q : E3) 2) * e + 1) * he

lemma p1hd_adm (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) : P1jcAdm sphere3 u :=
  ⟨∅, continuous_subtype_val.comp hu.continuous, fun q _ =>
    ((contMDiff_coe_sphere (n := 2) (m := 1)) (u q)).comp q ((hu q).of_le (by simp)),
    fun _ h => absurd h (Finset.notMem_empty _)⟩

lemma p1hd_comp_univ (x : S2) : connectedComponent (α := sphere3.S) x = univ :=
  PreconnectedSpace.connectedComponent_eq_univ (X := S2) x

/-- The area of `u` as an integral over `S²` with the density of `u*ω`. -/
lemma p1hd_area_T (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (x : S2) :
    sphere3.area omS2 u x = p1jcT sphere3 univ (id : S2 → S2) (p1jcH u) := by
  have h0 : sphere3.area omS2 u x =
      p1jcT sphere3 (connectedComponent (α := sphere3.S) x) (id : S2 → S2) (p1jcH u) := by
    refine (p1na_area_eq (X := sphere3) omS2 u x).trans ?_
    refine congrArg (fun F => sphere3.surfaceIntegral
      ((connectedComponent (α := sphere3.S) x).indicator F)) (funext fun y => ?_)
    ext a b
    have h1 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) y : E2 →L[ℝ] E2) =
      ContinuousLinearMap.id ℝ E2 := mfderiv_id
    refine Eq.trans (p1jc_H_eq hu y a b) ?_
    change _ = p1jcH u y * omS2.form y
      ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) y : E2 →L[ℝ] E2) a)
      ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) y : E2 →L[ℝ] E2) b)
    rw [h1]; rfl
  exact h0.trans (congrArg (fun D => p1jcT sphere3 D (id : S2 → S2) (p1jcH u)) (p1hd_comp_univ x))

/-- The area does not depend on the point. -/
lemma p1hd_area_pt (u : S2 → S2) (x y : S2) : sphere3.area omS2 u x = sphere3.area omS2 u y :=
  p1so_area_congr_comp (X := sphere3) ((p1hd_comp_univ x).trans (p1hd_comp_univ y).symm)

/-- Two maps which agree near a point have the same density there. -/
lemma p1hd_H_congr {q : S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v) (h : u =ᶠ[𝓝 q] v) : p1jcH u q = p1jcH v q := by
  have h1 := p1jc_H_eq hu q (areaE 0) (jStdMap q (areaE 0))
  have h2 := p1jc_H_eq hv q (areaE 0) (jStdMap q (areaE 0))
  have h3 : p1jcD u q = p1jcD v q := h.mfderiv_eq
  have h4 : 0 < omS2.form q (areaE 0) (jStdMap q (areaE 0)) := p1jc_tame_jStd q _ fun h => by
    have := congrArg (fun x : E2 => x 0) h
    simp [areaE] at this
  rw [h3, h.self_of_nhds, h2] at h1
  exact (mul_right_cancel₀ h4.ne' h1).symm

/-- Neighbourhoods of the pole contain a cap. -/
lemma p1hd_cap {N : Set S2} (hN : N ∈ 𝓝 (pt 2 : S2)) :
    ∃ c < (1 : ℝ), ∀ q : S2, c ≤ 1 * (q : E3) 2 → q ∈ N := by
  have hK : IsCompact (interior N)ᶜ := isOpen_interior.isClosed_compl.isCompact
  have hc : Continuous fun q : S2 => (1 : ℝ) * (q : E3) 2 := by fun_prop
  rcases (interior N)ᶜ.eq_empty_or_nonempty with h | h
  · exact ⟨0, one_pos, fun q _ => interior_subset (by
      by_contra h'; exact (h ▸ (show q ∈ (interior N)ᶜ from h') : q ∈ (∅ : Set S2)))⟩
  · obtain ⟨q₀, hq₀, hmax⟩ := hK.exists_isMaxOn h hc.continuousOn
    have h1 : (1 : ℝ) * (q₀ : E3) 2 < 1 := by
      refine lt_of_le_of_ne ?_ ((p1hd_src q₀).2 ?_)
      · nlinarith [S2_sq q₀, sq_nonneg ((q₀ : E3) 0), sq_nonneg ((q₀ : E3) 1),
          sq_nonneg ((q₀ : E3) 2 - 1)]
      · rintro rfl
        exact hq₀ (mem_interior_iff_mem_nhds.2 hN)
    refine ⟨((1 : ℝ) * (q₀ : E3) 2 + 1) / 2, by linarith, fun q hq => interior_subset ?_⟩
    by_contra h'
    have := hmax (show q ∈ (interior N)ᶜ from h')
    simp only [mem_ofPred_eq] at this
    linarith

/-- In the stereographic coordinate they contain the outside of a ball. -/
lemma p1hd_rad {N : Set S2} (hN : N ∈ 𝓝 (pt 2 : S2)) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, r < ‖z‖ → (holChart (1 : ℝ) (by norm_num)).symm z ∈ N := by
  have hK : IsCompact (interior N)ᶜ := isOpen_interior.isClosed_compl.isCompact
  have hsub : (interior N)ᶜ ⊆ (holChart (1 : ℝ) (by norm_num)).source := fun q hq =>
    (p1hd_src q).2 fun h => hq (h ▸ mem_interior_iff_mem_nhds.2 hN)
  obtain ⟨r, hr⟩ := (hK.image_of_continuousOn
    ((holChart (1 : ℝ) (by norm_num)).continuousOn.mono hsub)).isBounded.subset_closedBall 0
  refine ⟨max r 1, by positivity, fun z hz => interior_subset ?_⟩
  by_contra h
  have h1 := mem_closedBall_zero_iff.1 (hr ⟨_, h, holChart_holChart_symm 1 (by norm_num) z⟩)
  exact absurd (le_max_left r 1) (not_le.2 (hz.trans_le h1))

/-- **Two maps of equal area which agree near `e₂`**: the difference of the densities has integral
`0`. -/
theorem p1hd_dens_int (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v) (huv : ∀ᶠ y in 𝓝 (pt 2 : S2), u y = v y)
    (ha : sphere3.area omS2 u (pt 0) = sphere3.area omS2 v (pt 0)) :
    ∫ z, (p1hdDn (p1hdRd u) z - p1hdDn (p1hdRd v) z) = 0 := by
  have hHu := p1jc_H_smooth hu
  have hHv := p1jc_H_smooth hv
  have hHv' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun q => -1 * p1jcH v q := contMDiff_const.mul hHv
  set f : S2 → ℝ := fun q => p1jcH u q + -1 * p1jcH v q with hf
  have hfs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f := hHu.add hHv'
  have hfoff : P1jcOff 1 f := by
    obtain ⟨c, hc, h⟩ := p1hd_cap (eventually_eventually_nhds.2 huv)
    exact ⟨c, hc, fun q hq => by simp only [hf, p1hd_H_congr hu hv (h q hq)]; ring⟩
  have hid : P1jcAdm sphere3 (id : S2 → S2) := p1jc_adm_id jStd
  have hT0 : p1jcT sphere3 univ (id : S2 → S2) f = 0 := by
    have e1 := p1jc_T_add hid isOpen_univ isClosed_univ hHu.continuous hHv'.continuous
    have e2 := p1jc_T_smul (X := sphere3) univ (id : S2 → S2) (-1) (p1jcH v)
    have e3 := p1hd_area_T hu (pt 0)
    have e4 := p1hd_area_T hv (pt 0)
    refine e1.trans ?_
    rw [e2, ← e3, ← e4, ha]
    ring
  have hband : p1jcT sphere3 univ (id : S2 → S2) p1jcBand ≠ 0 := by
    obtain ⟨M, hM⟩ := p1jc_T_mass
    have h1 := hM (fun _ => 1) contMDiff_const hid isOpen_univ isClosed_univ
    have h2 : p1jcT sphere3 univ (id : S2 → S2) (fun _ => 1) = p1soA :=
      (congrArg (fun D => p1jcT sphere3 D (id : S2 → S2) fun _ => 1)
        (p1hd_comp_univ (pt 0)).symm).trans (p1jc_T_one sphere3 (id : S2 → S2) (pt 0))
    intro h
    rw [h2, h, mul_zero] at h1
    exact p1soA_pos.ne' h1
  have h1 := p1jc_T_off 1 (by norm_num) hfs hfoff hid isOpen_univ isClosed_univ
  rw [hT0] at h1
  have h2 := (mul_eq_zero.1 h1.symm).resolve_right hband
  have h3 := (div_eq_zero_iff.1 h2).resolve_right (p1jc_band_mass 1 (by norm_num)).ne'
  rw [← h3]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [p1hd_dens hu, p1hd_dens hv, p1jcDens, hf]
  ring

end Dens
/-! ## 4. The family of rotations -/

/-- **Maps of equal area differ by rotations.**  Let `u, v : S² → S²` be smooth, equal near `e₂`
and of the same area.  Then `u(y) = M_{c(y)}(v(y))` for a smooth family `c` of rotations which is
the identity near `e₂`. -/
theorem p1hd_lift_rot {u v : S2 → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v) (huv : ∀ᶠ y in 𝓝 (pt 2 : S2), u y = v y)
    (ha : sphere3.area omS2 u (pt 0) = sphere3.area omS2 v (pt 0)) :
    ∃ c : S2 → p1Conf3, ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c ∧ (∀ y, P1hdIsRot (c y)) ∧
      (∀ y, p1Mob (c y) (v y) = u y) ∧ ∀ᶠ y in 𝓝 (pt 2 : S2), c y = p1Std := by
  classical
  obtain ⟨r, hr0, hr⟩ := p1hd_rad huv
  obtain ⟨r', R, hr'0, hrr', hr'R, a, c, haF, hcF, hac⟩ := p1hd_plane (p1hdRd_smooth hu)
    (p1hdRd_smooth hv) (p1hdRd_one u) (p1hdRd_one v) (r := r)
    (fun z hz => congrArg Subtype.val (hr z hz)) (p1hd_dens_int hu hv huv ha)
  set σ := holChart (1 : ℝ) (by norm_num) with hσ
  set O : Set S2 := σ.source ∩ σ ⁻¹' ball 0 R with hO
  have hOo : IsOpen O := σ.isOpen_inter_preimage isOpen_ball
  set K : Set S2 := σ.symm '' closedBall 0 r' with hK
  have hKc : IsClosed K := ((isCompact_closedBall (0 : ℂ) r').image
    (contMDiff_holChart_symm 1 (by norm_num)).continuous).isClosed
  have hKO : K ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨holChart_symm_mem 1 (by norm_num) z, ?_⟩
    rw [mem_preimage, holChart_holChart_symm]
    exact closedBall_subset_ball hr'R hz
  have hp2 : pt 2 ∉ O := fun h => (p1hd_src _).1 h.1 rfl
  set T : S2 → E3 →L[ℝ] E3 := fun y => if y ∈ O then
    p1hdFrm (p1hdRd v (σ y)) (c (σ y)) (p1hdRd u (σ y)) (a (σ y)) else ContinuousLinearMap.id ℝ E3
    with hT
  have hTO : ∀ y ∈ O, T y = p1hdFrm (p1hdRd v (σ y)) (c (σ y)) (p1hdRd u (σ y)) (a (σ y)) :=
    fun y hy => if_pos hy
  have hrd : ∀ (w : S2 → S2) (y), y ∈ O → p1hdRd w (σ y) = (w y : E3) := fun w y hy => by
    change ((w (σ.symm (σ y)) : S2) : E3) = _
    rw [σ.left_inv hy.1]
  have hTK : ∀ y ∉ K, T y = ContinuousLinearMap.id ℝ E3 := fun y hy => by
    by_cases h : y ∈ O
    · have h1 : r' < ‖σ y‖ := by
        by_contra h'
        exact hy ⟨σ y, mem_closedBall_zero_iff.2 (not_lt.1 h'), σ.left_inv h.1⟩
      have h2 : ‖σ y‖ < R := mem_ball_zero_iff.1 h.2
      have h3 : p1hdRd u (σ y) = p1hdRd v (σ y) :=
        congrArg Subtype.val (hr (σ y) (hrr'.trans_lt h1))
      rw [hTO y h, hac _ h1 h2, h3]
      ext1 w
      exact p1hdFrm_self (p1hdRd_one v _) (hcF.one _ h.2) (hcF.perp _ h.2) w
    · exact if_neg h
  have hTs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3 →L[ℝ] E3) ∞ T := fun y => by
    by_cases h : y ∈ O
    · have hs := contMDiffAt_holChart 1 (by norm_num) h.1
      have hz : ball (0 : ℂ) R ∈ 𝓝 (σ y) := isOpen_ball.mem_nhds h.2
      have a1 := haF.smooth.contDiffAt hz
      have a2 := hcF.smooth.contDiffAt hz
      have a3 := (p1hdRd_smooth hu).contDiffAt (x := σ y)
      have a4 := (p1hdRd_smooth hv).contDiffAt (x := σ y)
      have b1 : ContDiffAt ℝ ∞ (fun z => crossL (p1hdRd u z) (a z)) (σ y) :=
        (crossL.contDiff.contDiffAt.comp _ a3).clm_apply a1
      have b2 : ContDiffAt ℝ ∞ (fun z => crossL (p1hdRd v z) (c z)) (σ y) :=
        (crossL.contDiff.contDiffAt.comp _ a4).clm_apply a2
      have hF : ContDiffAt ℝ ∞ (fun z => p1hdFrm (p1hdRd v z) (c z) (p1hdRd u z) (a z)) (σ y) :=
        ((((innerSL ℝ).contDiff.contDiffAt.comp _ a2).smulRight a1).add
          (((innerSL ℝ).contDiff.contDiffAt.comp _ b2).smulRight b1)).add
          (((innerSL ℝ).contDiff.contDiffAt.comp _ a4).smulRight a3)
      refine (hF.contMDiffAt.comp y hs).congr_of_eventuallyEq ?_
      filter_upwards [hOo.mem_nhds h] with w hw using hTO w hw
    · have hy : y ∉ K := fun h' => h (hKO h')
      have h0 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3 →L[ℝ] E3) ∞
        (fun _ : S2 => ContinuousLinearMap.id ℝ E3) y := contMDiffAt_const
      refine h0.congr_of_eventuallyEq ?_
      filter_upwards [hKc.isOpen_compl.mem_nhds hy] with w hw using hTK w hw
  obtain ⟨C, hC, hCr, hCT⟩ := p1hd_exists_conf hTs fun y => by
    by_cases h : y ∈ O
    · rw [hTO y h]
      exact p1hd_frm_isRot (p1hdRd_one v _) (hcF.one _ h.2) (hcF.perp _ h.2) (p1hdRd_one u _)
        (haF.one _ h.2) (haF.perp _ h.2)
    · exact ⟨LinearIsometryEquiv.refl ℝ E3, fun _ _ => rfl, fun w => by
        rw [show T y = ContinuousLinearMap.id ℝ E3 from if_neg h]; rfl⟩
  refine ⟨C, hC, hCr, fun y => Subtype.ext ?_, ?_⟩
  · rw [hCT]
    by_cases h : y ∈ O
    · rw [hTO y h, ← hrd v y h, ← hrd u y h]
      exact p1hdFrm_V (p1hdRd_one v _) (hcF.one _ h.2) (hcF.perp _ h.2)
    · have hy : y ∉ K := fun h' => h (hKO h')
      rw [hTK y hy]
      change (v y : E3) = u y
      by_cases h2 : y = pt 2
      · rw [h2, huv.self_of_nhds]
      · have hs := (p1hd_src y).2 h2
        have h3 : r < ‖σ y‖ := by
          by_contra h'
          exact hy ⟨σ y, mem_closedBall_zero_iff.2 ((not_lt.1 h').trans hrr'), σ.left_inv hs⟩
        have h4 := hr (σ y) h3
        rw [σ.left_inv hs] at h4
        exact congrArg Subtype.val (show u y = v y from h4).symm
  · filter_upwards [hKc.isOpen_compl.mem_nhds fun h => hp2 (hKO h)] with y hy
    refine p1Mob_inj fun w => Subtype.ext ?_
    rw [hCT, hTK y hy, p1Mob_std]
    rfl

end GWMemoir
