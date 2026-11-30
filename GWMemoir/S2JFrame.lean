import GWMemoir.S2JCoef

/-!
# A frame that freezes a variable complex structure in a disc

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102),
on `sphere3`, `Q = S²` with a smooth almost complex structure `J`, at a smooth centre `u`.  In the
disc at `z` the target structure is the variable field `K(p) = J̃(U(place p))`, `K² = -1`.  For a
complex structure `K` on `ℝ²` the frame `Φ(K) v = v₀ e₀ + v₁ K e₀` is invertible and
`Φ(K) R = K Φ(K)` (`s2Fr_rot`, `isUnit_s2Fr`).  With `K_c = K(p_c)` at the centre `p_c` of the
disc, `Ψ(p) = Φ(K_c) Φ(K(p))⁻¹` satisfies `Ψ K = K_c Ψ` and `Ψ(p_c) = 1` (`s2Fm_comm`,
`s2Fm_wc`).  So multiplying the frozen equation `C̃ ∂_s w + b K C̃ ∂_t w = F` by `Ψ` gives

  `(Ψ C̃) ∂_s w + (b K_c) (Ψ C̃) ∂_t w = Ψ F`,

the shape of `GWMemoir.ncFR_core` with the constant complex matrix `J₀ = b K_c`.  The matrix
`Ψ C̃` need not be close to `1`; it is extended from the core of the disc to all parameters by
the radial map `y ↦ y_c + χ(y)(y - y_c)` (`s2rad`), along which it stays invertible, so that
`1 + G = Ψ C̃ ∘ s2rad` is invertible everywhere with `G(0) = 0`.

* `s2Fr`, **`s2Fr_rot`**, **`isUnit_s2Fr`**;
* `s2Kf`, `s2Kc`, `s2Fm`, **`s2Fm_comm`**, `s2Fm_wc`, `isCxMat_s2Kc`;
* `s2rad`, `s2rad_zero`, `s2rad_core`, `s2rad_mem`, `contDiff_s2rad`;
* `s2gM`, `s2gPm`, **`contDiff_s2gM`**, `isUnit_one_add_s2gM`, the entries `s2gG`, `s2gGI`,
  `s2gF`, **`s2gG_inv'`**, `s2gG_core`, `s2gF_core`;
* `s2_frame_alg`: the frozen identity in coordinates.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2DegLin

namespace S2J

/-! ## 1. The frame of a complex structure on `ℝ²` -/

section Fr

/-- The frame `v ↦ v₀ e₀ + v₁ K e₀`. -/
def s2Fr (K : E2 →L[ℝ] E2) : E2 →L[ℝ] E2 :=
  (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).smulRight (K (EuclideanSpace.single 0 1))

lemma s2Fr_apply (K : E2 →L[ℝ] E2) (v : E2) :
    s2Fr K v = v 0 • EuclideanSpace.single 0 1 + v 1 • K (EuclideanSpace.single 0 1) := rfl

lemma contDiff_s2Fr : ContDiff ℝ ∞ s2Fr :=
  contDiff_const.add (contDiff_const.smulRight
    (ContinuousLinearMap.apply ℝ E2 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E2)).contDiff)

variable {K : E2 →L[ℝ] E2} (hK : K ∘L K = -ContinuousLinearMap.id ℝ E2)

include hK in
lemma s2_sq_e0 : K (K (EuclideanSpace.single 0 1)) = -EuclideanSpace.single 0 1 := by
  have := congrArg (fun L : E2 →L[ℝ] E2 => L (EuclideanSpace.single 0 1)) hK
  simpa using this

include hK in
/-- **`Φ(K) R = K Φ(K)`.** -/
theorem s2Fr_rot : s2Fr K ∘L s2Rot = K ∘L s2Fr K := by
  ext1 v
  have h2 := s2_sq_e0 hK
  simp only [ContinuousLinearMap.comp_apply, s2Fr_apply, s2Rot_apply, map_add, map_smul, h2]
  simp
  abel

include hK in
lemma s2_e0_crd1_ne : K (EuclideanSpace.single 0 1) 1 ≠ 0 := by
  intro hd
  set a := K (EuclideanSpace.single 0 1) 0
  have hv : K (EuclideanSpace.single 0 1) = a • EuclideanSpace.single 0 1 := by
    ext i; fin_cases i
    · simp [a]
    · simpa using hd
  have h2 := s2_sq_e0 hK
  rw [hv, map_smul, hv, smul_smul] at h2
  have h3 := congrArg (fun w : E2 => w 0) h2
  simp at h3
  nlinarith [sq_nonneg a]

include hK in
/-- **`Φ(K)` is invertible.** -/
theorem isUnit_s2Fr : IsUnit (s2Fr K) := by
  set a := K (EuclideanSpace.single 0 1) 0
  set d := K (EuclideanSpace.single 0 1) 1
  have hd : d ≠ 0 := s2_e0_crd1_ne hK
  have hv : K (EuclideanSpace.single 0 1) =
      a • EuclideanSpace.single 0 1 + d • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [a, d]
  set P : E2 →L[ℝ] E2 :=
    (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1) +
      (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).smulRight
        ((-a / d) • EuclideanSpace.single 0 1 + (1 / d) • EuclideanSpace.single 1 1) with hP
  have h1 : s2Fr K * P = 1 := by
    ext1 v
    change s2Fr K (P v) = v
    rw [s2Fr_apply, hv, hP]
    ext i; fin_cases i
    · simp; field_simp; ring
    · simp; field_simp
  have h2 : P * s2Fr K = 1 := by
    ext1 v
    change P (s2Fr K v) = v
    rw [s2Fr_apply, hv, hP]
    ext i; fin_cases i
    · simp; field_simp; ring
    · simp; field_simp
  exact ⟨⟨s2Fr K, P, h1, h2⟩, rfl⟩

end Fr

/-! ## 2. The frame in a disc -/

section Disc

variable (J : AlmostComplexStructure E2 S2) (u : sphere3.S → S2) (z : S2) (ε ε₁ : ℝ)

/-- The parameter `y_c = (p_c, 0)`, `p_c = (0, 1/2)` the centre of the disc. -/
def s2wc : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ :=
  Sum.elim (fun m => if m = 0 then 0 else 1 / 2) 0

/-- The target structure `K(p) = J̃(U(place p))` at the parameter `y = (p, c)`. -/
def s2Kf (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : E2 →L[ℝ] E2 :=
  s2J J (u z) (s2U u z (sphere3.place z ε (s2pt y)))

/-- `K_c = K(p_c)`. -/
def s2Kc : E2 →L[ℝ] E2 := s2Kf J u z ε s2wc

/-- **The frame change `Ψ(p) = Φ(K_c) Φ(K(p))⁻¹`.** -/
def s2Fm (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : E2 →L[ℝ] E2 :=
  s2Fr (s2Kc J u z ε) ∘L Ring.inverse (s2Fr (s2Kf J u z ε y))

/-- `Ψ C̃` at the parameter `y`. -/
def s2Mh (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : E2 →L[ℝ] E2 :=
  s2Fm J u z ε y ∘L s2Ct J u z (s2xc z ε y)

/-- **The radial map `y ↦ y_c + χ(y)(y − y_c)`**, `χ = s2cut ε₁`. -/
def s2rad (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ :=
  Sum.elim (fun m => s2wc (Sum.inl m) + s2cut ε₁ y * (y (Sum.inl m) - s2wc (Sum.inl m)))
    fun l => s2cut ε₁ y * y (Sum.inr l)

/-- `G = Ψ C̃ ∘ s2rad − 1`. -/
def s2gM (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : E2 →L[ℝ] E2 :=
  s2Mh J u z ε (s2rad ε₁ y) - 1

/-- `Ψ ∘ s2rad − 1`. -/
def s2gPm (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : E2 →L[ℝ] E2 :=
  s2Fm J u z ε (s2rad ε₁ y) - 1

/-- `(1 + G)⁻¹ − 1`. -/
def s2gMI (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : E2 →L[ℝ] E2 :=
  Ring.inverse (1 + s2gM J u z ε ε₁ y) - 1

/-- The entry `(a, l)` of `G`. -/
def s2gG (a l : Fin (Module.finrank ℝ E2)) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  crd a (s2gM J u z ε ε₁ y (Module.finBasis ℝ E2 l))

/-- The entry `(a, l)` of `(1 + G)⁻¹ − 1`. -/
def s2gGI (a l : Fin (Module.finrank ℝ E2)) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  crd a (s2gMI J u z ε ε₁ y (Module.finBasis ℝ E2 l))

/-- The entry `(a, b)` of `Ψ ∘ s2rad − 1`. -/
def s2gF (a b : Fin (Module.finrank ℝ E2)) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  crd a (s2gPm J u z ε ε₁ y (Module.finBasis ℝ E2 b))

variable {J u z ε ε₁}

lemma s2pt_wc : s2pt s2wc = (0, 1 / 2) := rfl

lemma s2cv_wc : s2cv s2wc = 0 := by
  simp [s2wc, s2cv_elim, ncAny_vec]

lemma s2wc_mem_KP : s2pt s2wc ∈ KP := by
  rw [s2pt_wc]; simp only [KP, mem_ofPred_eq]; norm_num

lemma s2Kf_sq (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) :
    s2Kf J u z ε y ∘L s2Kf J u z ε y = -ContinuousLinearMap.id ℝ E2 :=
  s2J_sq J _ _

lemma isUnit_s2Fm (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : IsUnit (s2Fm J u z ε y) :=
  (isUnit_s2Fr (s2Kf_sq s2wc)).mul (isUnit_s2Fr (s2Kf_sq y)).ringInverse

/-- **`Ψ K = K_c Ψ`.** -/
theorem s2Fm_comm (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) :
    s2Fm J u z ε y ∘L s2Kf J u z ε y = s2Kc J u z ε ∘L s2Fm J u z ε y := by
  set Φ := s2Fr (s2Kf J u z ε y)
  set Φc := s2Fr (s2Kc J u z ε)
  set K := s2Kf J u z ε y
  set Kc := s2Kc J u z ε
  have hU : IsUnit Φ := isUnit_s2Fr (s2Kf_sq y)
  have h1 : Φ * s2Rot = K * Φ := s2Fr_rot (s2Kf_sq y)
  have h2 : Φc * s2Rot = Kc * Φc := s2Fr_rot (s2Kf_sq s2wc)
  have h3 : Ring.inverse Φ * K = s2Rot * Ring.inverse Φ := by
    calc Ring.inverse Φ * K = Ring.inverse Φ * K * (Φ * Ring.inverse Φ) := by
          rw [Ring.mul_inverse_cancel _ hU, mul_one]
      _ = Ring.inverse Φ * (K * Φ) * Ring.inverse Φ := by simp only [mul_assoc]
      _ = Ring.inverse Φ * (Φ * s2Rot) * Ring.inverse Φ := by rw [h1]
      _ = s2Rot * Ring.inverse Φ := by
          rw [← mul_assoc, Ring.inverse_mul_cancel _ hU, one_mul]
  change Φc * Ring.inverse Φ * K = Kc * (Φc * Ring.inverse Φ)
  rw [mul_assoc, h3, ← mul_assoc, h2, mul_assoc]

lemma s2Fm_wc : s2Fm J u z ε s2wc = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_s2Fr (s2Kf_sq s2wc))

include J u z ε in
lemma isCxMat_s2Kc : IsCxMat fun k l => s2ChSgn z * Jc (s2Kc J u z ε) k l :=
  isCxMat_Jc (s2Kf_sq s2wc) (s2ChSgn_sq z)

lemma s2cut_zero : s2cut ε₁ 0 = 0 := by
  rw [s2cut, s2pt_zero, chiP_zero, zero_mul]

lemma s2rad_zero : s2rad ε₁ 0 = s2wc := by
  funext t
  cases t with
  | inl m => simp [s2rad, s2cut_zero]
  | inr l => simp [s2rad, s2cut_zero, s2wc]

lemma s2rad_core (hε₁ : 0 < ε₁) {y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ}
    (hp : s2pt y ∈ closedDisc) (hc : ‖s2cv y‖ ≤ ε₁ / 2) : s2rad ε₁ y = y := by
  have h1 := s2cut_eq_one hε₁ hp hc
  funext t
  cases t with
  | inl m => simp [s2rad, h1]
  | inr l => simp [s2rad, h1]

lemma contDiff_s2rad : ContDiff ℝ ∞ (s2rad ε₁) := by
  refine contDiff_pi.2 fun t => ?_
  cases t with
  | inl m =>
    exact contDiff_const.add ((contDiff_s2cut ε₁).mul
      ((contDiff_apply ℝ ℝ (Sum.inl m)).sub contDiff_const))
  | inr l => exact (contDiff_s2cut ε₁).mul (contDiff_apply ℝ ℝ (Sum.inr l))

lemma s2pt_rad (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) :
    s2pt (s2rad ε₁ y) = (s2cut ε₁ y * (s2pt y).1, 1 / 2 + s2cut ε₁ y * ((s2pt y).2 - 1 / 2)) := by
  simp [s2rad, s2pt, s2wc]

lemma s2cv_rad (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) :
    s2cv (s2rad ε₁ y) = s2cut ε₁ y • s2cv y := by
  simp only [s2rad, ncAny_vec, s2cv, Function.comp_apply, Finset.smul_sum, smul_smul,
    Sum.elim_inr]

/-- **The radial map stays in the region where the coefficients are defined.** -/
lemma s2rad_mem (hε₁ : 0 < ε₁) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) :
    s2pt (s2rad ε₁ y) ∈ KP ∧ ‖s2cv (s2rad ε₁ y)‖ ≤ ε₁ := by
  have h0 := s2cut_nonneg (ε₁ := ε₁) y
  have h1 := s2cut_le_one (ε₁ := ε₁) y
  by_cases hy : s2cut ε₁ y = 0
  · rw [s2pt_rad, s2cv_rad, hy]
    refine ⟨?_, by simpa using hε₁.le⟩
    simp only [KP, mem_ofPred_eq]; norm_num
  obtain ⟨hp, hc⟩ := s2cut_ne_zero hε₁ hy
  rw [s2pt_rad, s2cv_rad]
  refine ⟨?_, ?_⟩
  · simp only [KP, mem_ofPred_eq] at hp ⊢
    have e : (s2cut ε₁ y * (s2pt y).1) ^ 2 + (1 / 2 + s2cut ε₁ y * ((s2pt y).2 - 1 / 2) - 1 / 2) ^ 2
        = s2cut ε₁ y ^ 2 * ((s2pt y).1 ^ 2 + ((s2pt y).2 - 1 / 2) ^ 2) := by ring
    rw [e]
    have hX : 0 ≤ (s2pt y).1 ^ 2 + ((s2pt y).2 - 1 / 2) ^ 2 := by positivity
    have hs : s2cut ε₁ y ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · rw [norm_smul, Real.norm_of_nonneg h0]
    nlinarith [norm_nonneg (s2cv y)]

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hε₁ : 0 < ε₁)
  (hW : ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε₁ → (sphere3.place z ε p, c) ∈ s2RegSet J u z)

include hu hW in
lemma contDiffAt_s2Fm {y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ} (hp : s2pt y ∈ KP)
    (hc : ‖s2cv y‖ ≤ ε₁) : ContDiffAt ℝ ∞ (s2Fm J u z ε) y := by
  have hx : sphere3.place z ε (s2pt y) ∈ s2UDom u z := (hW _ hp _ hc).1.1
  have hK : ContDiffAt ℝ ∞ (s2Kf J u z ε) y := by
    have h1 : ContDiffAt ℝ ∞ (fun y => sphere3.place z ε (s2pt y)) y :=
      ((contDiff_place (X := sphere3) z ε).comp contDiff_s2pt).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (s2U u z) (sphere3.place z ε (s2pt y)) :=
      (contDiffOn_s2U hu z).contDiffAt ((isOpen_s2UDom hu.continuous z).mem_nhds hx)
    have h3 : ContDiffAt ℝ ∞ (s2U u z ∘ fun y => sphere3.place z ε (s2pt y)) y := h2.comp y h1
    exact (contDiff_s2J J (u z)).contDiffAt.comp y h3
  have hU := isUnit_s2Fr (s2Kf_sq (J := J) (u := u) (z := z) (ε := ε) y)
  have hI : ContDiffAt ℝ ∞ (fun y => Ring.inverse (s2Fr (s2Kf J u z ε y))) y := by
    have h3 := contDiffAt_ringInverse ℝ (n := ∞) hU.unit
    rw [hU.unit_spec] at h3
    exact h3.comp y (contDiff_s2Fr.contDiffAt.comp y hK)
  exact contDiffAt_const.clm_comp hI

include hu hW in
lemma contDiffAt_s2Mh {y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ} (hp : s2pt y ∈ KP)
    (hc : ‖s2cv y‖ ≤ ε₁) : ContDiffAt ℝ ∞ (s2Mh J u z ε) y := by
  have hg : s2xc z ε y ∈ s2Good J u z := s2RegSet_good (hW _ hp _ hc)
  have h1 : ContDiffAt ℝ ∞ (fun y => s2Ct J u z (s2xc z ε y)) y :=
    ((contDiffOn_s2Ct hu).contDiffAt ((isOpen_s2Good hu).mem_nhds hg)).comp y
      (contDiff_s2xc z ε).contDiffAt
  exact (contDiffAt_s2Fm hu hW hp hc).clm_comp h1

include hu hε₁ hW in
theorem contDiff_s2gM : ContDiff ℝ ∞ (s2gM J u z ε ε₁) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  obtain ⟨hp, hc⟩ := s2rad_mem hε₁ y
  exact ((contDiffAt_s2Mh hu hW hp hc).comp y contDiff_s2rad.contDiffAt).sub contDiffAt_const

include hu hε₁ hW in
theorem contDiff_s2gPm : ContDiff ℝ ∞ (s2gPm J u z ε ε₁) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  obtain ⟨hp, hc⟩ := s2rad_mem hε₁ y
  exact ((contDiffAt_s2Fm hu hW hp hc).comp y contDiff_s2rad.contDiffAt).sub contDiffAt_const

include hε₁ hW in
lemma isUnit_one_add_s2gM (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) :
    IsUnit (1 + s2gM J u z ε ε₁ y) := by
  obtain ⟨hp, hc⟩ := s2rad_mem hε₁ y
  have hm : ‖s2Ct J u z (s2xc z ε (s2rad ε₁ y)) - ContinuousLinearMap.id ℝ E2‖ < 1 / 2 :=
    s2RegSet_norm (hW _ hp _ hc)
  have hC : IsUnit (s2Ct J u z (s2xc z ε (s2rad ε₁ y))) := by
    have h : ‖(1 : E2 →L[ℝ] E2) - s2Ct J u z (s2xc z ε (s2rad ε₁ y))‖ < 1 := by
      rw [norm_sub_rev]; exact lt_of_lt_of_le hm (by norm_num)
    have e : s2Ct J u z (s2xc z ε (s2rad ε₁ y)) =
        1 - ((1 : E2 →L[ℝ] E2) - s2Ct J u z (s2xc z ε (s2rad ε₁ y))) :=
      (sub_sub_cancel _ _).symm
    rw [e, ← Units.val_oneSub _ h]
    exact Units.isUnit _
  have e : 1 + s2gM J u z ε ε₁ y = s2Mh J u z ε (s2rad ε₁ y) := by rw [s2gM]; abel
  rw [e]
  exact (isUnit_s2Fm _).mul hC

include hu hε₁ hW in
theorem contDiff_s2gMI : ContDiff ℝ ∞ (s2gMI J u z ε ε₁) := by
  refine ContDiff.sub (contDiff_iff_contDiffAt.2 fun y => ?_) contDiff_const
  have hU := isUnit_one_add_s2gM hε₁ hW y
  have h1 := contDiffAt_ringInverse ℝ (n := ∞) hU.unit
  rw [hU.unit_spec] at h1
  exact h1.comp y (contDiff_const.add (contDiff_s2gM hu hε₁ hW)).contDiffAt

lemma s2gPm_zero : s2gPm J u z ε ε₁ 0 = 0 := by
  rw [s2gPm, s2rad_zero, s2Fm_wc, sub_self]

lemma s2gM_zero : s2gM J u z ε ε₁ 0 = 0 := by
  have e : s2xc z ε s2wc = (sphere3.place z ε (s2pt s2wc), 0) := by
    rw [← s2cv_wc]; rfl
  rw [s2gM, s2rad_zero, s2Mh, s2Fm_wc, e, s2Ct, s2Y, s2CtT_zero]
  simp

lemma s2gMI_zero : s2gMI J u z ε ε₁ 0 = 0 := by
  rw [s2gMI, s2gM_zero, add_zero, Ring.inverse_one, sub_self]

lemma s2gG_zero (a l : Fin (Module.finrank ℝ E2)) : s2gG J u z ε ε₁ a l 0 = 0 := by
  rw [s2gG, s2gM_zero, zero_apply, map_zero]

lemma s2gGI_zero (a l : Fin (Module.finrank ℝ E2)) : s2gGI J u z ε ε₁ a l 0 = 0 := by
  rw [s2gGI, s2gMI_zero, zero_apply, map_zero]

lemma s2gF_zero (a b : Fin (Module.finrank ℝ E2)) : s2gF J u z ε ε₁ a b 0 = 0 := by
  rw [s2gF, s2gPm_zero, zero_apply, map_zero]

include hu hε₁ hW in
lemma contDiff_s2gG (a l : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (s2gG J u z ε ε₁ a l) :=
  (crdL a).contDiff.comp ((contDiff_s2gM hu hε₁ hW).clm_apply contDiff_const)

include hu hε₁ hW in
lemma contDiff_s2gGI (a l : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (s2gGI J u z ε ε₁ a l) :=
  (crdL a).contDiff.comp ((contDiff_s2gMI hu hε₁ hW).clm_apply contDiff_const)

include hu hε₁ hW in
lemma contDiff_s2gF (a b : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (s2gF J u z ε ε₁ a b) :=
  (crdL a).contDiff.comp ((contDiff_s2gPm hu hε₁ hW).clm_apply contDiff_const)

include hε₁ hW in
/-- **`(1 + G)(1 + G') = 1`** entrywise. -/
theorem s2gG_inv (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) (a c : Fin (Module.finrank ℝ E2)) :
    ∑ l, ((if a = l then (1 : ℝ) else 0) + s2gG J u z ε ε₁ a l y) *
      ((if l = c then (1 : ℝ) else 0) + s2gGI J u z ε ε₁ l c y) = if a = c then 1 else 0 := by
  have hU := isUnit_one_add_s2gM hε₁ hW y
  have e : (1 : E2 →L[ℝ] E2) + s2gMI J u z ε ε₁ y = Ring.inverse (1 + s2gM J u z ε ε₁ y) := by
    rw [s2gMI]; abel
  simp only [s2gG, s2gGI, ← s2_Jc_one_add, e]
  rw [← NcJData.ncJ_Jc_comp]
  change Jc ((1 + s2gM J u z ε ε₁ y) * Ring.inverse (1 + s2gM J u z ε ε₁ y)) a c = _
  rw [Ring.mul_inverse_cancel _ hU, ← NcJData.ncJ_Jc_id (E := E2) a c]
  rfl

include hε₁ hW in
/-- **`(1 + G')(1 + G) = 1`** entrywise. -/
theorem s2gG_inv' (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) (a c : Fin (Module.finrank ℝ E2)) :
    ∑ l, ((if a = l then (1 : ℝ) else 0) + s2gGI J u z ε ε₁ a l y) *
      ((if l = c then (1 : ℝ) else 0) + s2gG J u z ε ε₁ l c y) = if a = c then 1 else 0 := by
  have hU := isUnit_one_add_s2gM hε₁ hW y
  have e : (1 : E2 →L[ℝ] E2) + s2gMI J u z ε ε₁ y = Ring.inverse (1 + s2gM J u z ε ε₁ y) := by
    rw [s2gMI]; abel
  simp only [s2gG, s2gGI, ← s2_Jc_one_add, e]
  rw [← NcJData.ncJ_Jc_comp]
  change Jc (Ring.inverse (1 + s2gM J u z ε ε₁ y) * (1 + s2gM J u z ε ε₁ y)) a c = _
  rw [Ring.inverse_mul_cancel _ hU, ← NcJData.ncJ_Jc_id (E := E2) a c]
  rfl

include hε₁ in
/-- On the core of the disc, `1 + G = Ψ C̃`. -/
lemma s2gG_core {y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ} (hp : s2pt y ∈ closedDisc)
    (hc : ‖s2cv y‖ ≤ ε₁ / 2) (a l : Fin (Module.finrank ℝ E2)) :
    (if a = l then (1 : ℝ) else 0) + s2gG J u z ε ε₁ a l y =
      Jc (s2Fm J u z ε y ∘L s2Ct J u z (s2xc z ε y)) a l := by
  have e : (1 : E2 →L[ℝ] E2) + s2gM J u z ε ε₁ y = s2Fm J u z ε y ∘L s2Ct J u z (s2xc z ε y) := by
    rw [s2gM, s2rad_core hε₁ hp hc, s2Mh]; abel
  rw [s2gG, ← s2_Jc_one_add, e]

include hε₁ in
/-- On the core of the disc, `1 + (Ψ ∘ s2rad − 1) = Ψ`. -/
lemma s2gF_core {y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ} (hp : s2pt y ∈ closedDisc)
    (hc : ‖s2cv y‖ ≤ ε₁ / 2) (a b : Fin (Module.finrank ℝ E2)) :
    (if a = b then (1 : ℝ) else 0) + s2gF J u z ε ε₁ a b y = Jc (s2Fm J u z ε y) a b := by
  have e : (1 : E2 →L[ℝ] E2) + s2gPm J u z ε ε₁ y = s2Fm J u z ε y := by
    rw [s2gPm, s2rad_core hε₁ hp hc]; abel
  rw [s2gF, ← s2_Jc_one_add, e]

end Disc

/-! ## 3. The frozen identity in coordinates -/

lemma s2_Jc_comp_sum (P Q : E2 →L[ℝ] E2) (D : Fin (Module.finrank ℝ E2) → ℝ)
    (a : Fin (Module.finrank ℝ E2)) :
    ∑ l, Jc (P ∘L Q) a l * D l = ∑ b, Jc P a b * ∑ l, Jc Q b l * D l := by
  simp only [NcJData.ncJ_Jc_comp, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- **Multiplying the frozen equation by `Ψ`**: if `Ψ K = K_c Ψ`, then
`∑ (Ψ C)_{al} D₀ₗ + ∑ (σ K_c Ψ C)_{al} D₁ₗ = ∑_b Ψ_{ab} (∑ C_{bl} D₀ₗ + ∑ (σ K C)_{bl} D₁ₗ)`. -/
theorem s2_frame_alg (Ψ C K Kc : E2 →L[ℝ] E2) (hΨ : Ψ ∘L K = Kc ∘L Ψ) (σ : ℝ)
    (D : Fin 2 → Fin (Module.finrank ℝ E2) → ℝ) (a : Fin (Module.finrank ℝ E2)) :
    ∑ l, Jc (Ψ ∘L C) a l * D 0 l +
        ∑ l, (∑ j, σ * Jc Kc a j * Jc (Ψ ∘L C) j l) * D 1 l =
      ∑ b, Jc Ψ a b * (∑ l, Jc C b l * D 0 l +
        ∑ l, (∑ j, σ * Jc K b j * Jc C j l) * D 1 l) := by
  have e1 : ∀ l, ∑ j, σ * Jc Kc a j * Jc (Ψ ∘L C) j l = σ * Jc (Ψ ∘L (K ∘L C)) a l := by
    intro l
    have : Kc ∘L (Ψ ∘L C) = Ψ ∘L (K ∘L C) := by
      rw [← ContinuousLinearMap.comp_assoc, ← hΨ, ContinuousLinearMap.comp_assoc]
    rw [← this, NcJData.ncJ_Jc_comp, Finset.mul_sum]
    simp only [mul_assoc]
  have e2 : ∀ b l, ∑ j, σ * Jc K b j * Jc C j l = σ * Jc (K ∘L C) b l := by
    intro b l
    rw [NcJData.ncJ_Jc_comp, Finset.mul_sum]
    simp only [mul_assoc]
  simp only [e1, e2, mul_add, Finset.sum_add_distrib]
  congr 1
  · exact s2_Jc_comp_sum Ψ C (D 0) a
  · have h := s2_Jc_comp_sum Ψ (K ∘L C) (fun l => σ * D 1 l) a
    simp only [← mul_assoc, mul_comm _ σ] at h ⊢
    convert h using 2

end S2J

end S2DegLin

end GWMemoir
