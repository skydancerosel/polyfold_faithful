import GWMemoir.S2QRegConf

/-!
# A frame that freezes the target complex structure in a disc, for a general `Q`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102),
on `sphere3`, for a finite-dimensional target `Q`, at a smooth centre `u`.  In the disc at `z`
the target structure is the variable field `K(p) = J̃(U(place p))`, `K² = -1`, and `K_c = K(p_c)`
at the centre `p_c = (0, 1/2)`.  The frame

  `Ψ(p) = ½ (1 − K_c K(p))`

satisfies `Ψ K = ½ (K + K_c) = K_c Ψ` (`q_frame_comm`), `Ψ(p_c) = 1`, and
`Ψ = −½ K_c (K + K_c)`, so `Ψ(p)` is invertible exactly when `K(p) + K_c` is
(`q_isUnit_frame`); this is the condition `QFrameGood` on the atlas.  Multiplying the frozen
equation `C̃ ∂_s w + b K C̃ ∂_t w = F` by `Ψ` gives

  `(Ψ C̃) ∂_s w + (b K_c) (Ψ C̃) ∂_t w = Ψ F`,

the shape of `GWMemoir.ncFR_core` with the constant complex matrix `J₀ = b K_c`.  As for `Q = S²`
(`GWMemoir.S2DegLin.S2J.S2JFrame`), `Ψ C̃` is extended from the core of the disc to all parameters
by the radial map `y ↦ y_c + χ(y)(y − y_c)` (`qrad`).

* `q_frame_comm`, `q_isUnit_frame`;
* `qKf`, `qKc`, `qFm`, **`qFm_comm`**, `qFm_wc`, `isCxMat_qKc`;
* `qrad`, `qrad_zero`, `qrad_core`, `qrad_mem`, `contDiff_qrad`;
* `qgM`, `qgPm`, **`contDiff_qgM`**, `isUnit_one_add_qgM`, the entries `qgG`, `qgGI`, `qgF`,
  **`qgG_inv'`**, `qgG_core`, `qgF_core`;
* `q_frame_alg`: the frozen identity in coordinates.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Q

open S2DegLin (s2ChSgn s2ChSgn_sq)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The frame of two complex structures -/

section Alg

variable {K Kc : E →L[ℝ] E}

/-- **`Ψ K = K_c Ψ`** for `Ψ = ½ (1 − K_c K)`. -/
theorem q_frame_comm (hK : K ∘L K = -ContinuousLinearMap.id ℝ E)
    (hKc : Kc ∘L Kc = -ContinuousLinearMap.id ℝ E) :
    ((1 / 2 : ℝ) • (1 - Kc ∘L K)) ∘L K = Kc ∘L ((1 / 2 : ℝ) • (1 - Kc ∘L K)) := by
  have hK' : K * K = -1 := hK
  have hKc' : Kc * Kc = -1 := hKc
  change ((1 / 2 : ℝ) • (1 - Kc * K)) * K = Kc * ((1 / 2 : ℝ) • (1 - Kc * K))
  rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hK',
    ← mul_assoc, hKc', mul_neg, mul_one, neg_mul, one_mul, sub_neg_eq_add, sub_neg_eq_add,
    add_comm]

/-- **`Ψ = ½ (1 − K_c K)` is invertible when `K + K_c` is.** -/
theorem q_isUnit_frame (hKc : Kc ∘L Kc = -ContinuousLinearMap.id ℝ E) (h : IsUnit (K + Kc)) :
    IsUnit ((1 / 2 : ℝ) • (1 - Kc ∘L K)) := by
  have hKc' : Kc * Kc = -1 := hKc
  have hu : IsUnit ((-(1 / 2) : ℝ) • Kc) := by
    refine ⟨⟨(-(1 / 2) : ℝ) • Kc, (2 : ℝ) • Kc, ?_, ?_⟩, rfl⟩ <;>
      · rw [smul_mul_smul_comm, hKc', smul_neg]
        norm_num
  have e : (1 / 2 : ℝ) • (1 - Kc ∘L K) = ((-(1 / 2) : ℝ) • Kc) * (K + Kc) := by
    change (1 / 2 : ℝ) • (1 - Kc * K) = _
    rw [smul_mul_assoc, mul_add, hKc', smul_add, smul_sub, smul_neg]
    module
  rw [e]
  exact hu.mul h

end Alg

/-! ## 2. The frame in a disc -/

section Disc

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) (u : sphere3.S → Q) (z : S2)
  (ε ε₁ : ℝ)

/-- The parameter `y_c = (p_c, 0)`, `p_c = (0, 1/2)` the centre of the disc. -/
def qwc : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ :=
  Sum.elim (fun m => if m = 0 then 0 else 1 / 2) 0

/-- The target structure `K(p) = J̃(U(place p))` at the parameter `y = (p, c)`. -/
def qKf (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) : E →L[ℝ] E := qKp J u z ε (qpt E y)

/-- `K_c = K(p_c)`. -/
def qKc : E →L[ℝ] E := qKp J u z ε (0, 1 / 2)

/-- **The frame change `Ψ(p) = ½ (1 − K_c K(p))`.** -/
def qFm (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) : E →L[ℝ] E :=
  (1 / 2 : ℝ) • (1 - qKc J u z ε ∘L qKf J u z ε y)

/-- `Ψ C̃` at the parameter `y`. -/
def qMh (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) : E →L[ℝ] E :=
  qFm J u z ε y ∘L qCt J L u z (qxc z ε y)

/-- **The radial map `y ↦ y_c + χ(y)(y − y_c)`**, `χ = qcut ε₁`. -/
def qrad (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ :=
  Sum.elim (fun m => qwc (E := E) (Sum.inl m) +
      qcut ε₁ y * (y (Sum.inl m) - qwc (E := E) (Sum.inl m)))
    fun l => qcut ε₁ y * y (Sum.inr l)

/-- `G = Ψ C̃ ∘ qrad − 1`. -/
def qgM (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) : E →L[ℝ] E :=
  qMh J L u z ε (qrad ε₁ y) - 1

/-- `Ψ ∘ qrad − 1`. -/
def qgPm (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) : E →L[ℝ] E :=
  qFm J u z ε (qrad ε₁ y) - 1

/-- `(1 + G)⁻¹ − 1`. -/
def qgMI (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) : E →L[ℝ] E :=
  Ring.inverse (1 + qgM J L u z ε ε₁ y) - 1

/-- The entry `(a, l)` of `G`. -/
def qgG (a l : Fin (Module.finrank ℝ E)) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) : ℝ :=
  crd a (qgM J L u z ε ε₁ y (Module.finBasis ℝ E l))

/-- The entry `(a, l)` of `(1 + G)⁻¹ − 1`. -/
def qgGI (a l : Fin (Module.finrank ℝ E)) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) : ℝ :=
  crd a (qgMI J L u z ε ε₁ y (Module.finBasis ℝ E l))

/-- The entry `(a, b)` of `Ψ ∘ qrad − 1`. -/
def qgF (a b : Fin (Module.finrank ℝ E)) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) : ℝ :=
  crd a (qgPm J u z ε ε₁ y (Module.finBasis ℝ E b))

variable {J L u z ε ε₁}

lemma qpt_wc : qpt E qwc = (0, 1 / 2) := rfl

lemma qcv_wc : qcv (qwc (E := E)) = 0 := by
  simp [qwc, qcv_elim, ncAny_vec]

lemma qwc_mem_KP : qpt E qwc ∈ KP := by
  rw [qpt_wc]; simp only [KP, mem_ofPred_eq]; norm_num

lemma qcut_zero : qcut (E := E) ε₁ 0 = 0 := by
  rw [qcut, qpt_zero, chiP_zero, zero_mul]

lemma qrad_zero : qrad (E := E) ε₁ 0 = qwc := by
  funext t
  cases t with
  | inl m => simp [qrad, qcut_zero]
  | inr l => simp [qrad, qcut_zero, qwc]

lemma qrad_core (hε₁ : 0 < ε₁) {y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ}
    (hp : qpt E y ∈ closedDisc) (hc : ‖qcv y‖ ≤ ε₁ / 2) : qrad ε₁ y = y := by
  have h1 := qcut_eq_one hε₁ hp hc
  funext t
  cases t with
  | inl m => simp [qrad, h1]
  | inr l => simp [qrad, h1]

lemma contDiff_qrad : ContDiff ℝ ∞ (qrad (E := E) ε₁) := by
  refine contDiff_pi.2 fun t => ?_
  cases t with
  | inl m =>
    exact contDiff_const.add ((contDiff_qcut ε₁).mul
      ((contDiff_apply ℝ ℝ (Sum.inl m)).sub contDiff_const))
  | inr l => exact (contDiff_qcut ε₁).mul (contDiff_apply ℝ ℝ (Sum.inr l))

lemma qpt_rad (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) :
    qpt E (qrad ε₁ y) = (qcut ε₁ y * (qpt E y).1, 1 / 2 + qcut ε₁ y * ((qpt E y).2 - 1 / 2)) := by
  simp [qrad, qpt, qwc]

lemma qcv_rad (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) :
    qcv (qrad ε₁ y) = qcut ε₁ y • qcv y := by
  simp only [qrad, ncAny_vec, qcv, Function.comp_apply, Finset.smul_sum, smul_smul,
    Sum.elim_inr]

/-- **The radial map stays in the region where the coefficients are defined.** -/
lemma qrad_mem (hε₁ : 0 < ε₁) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) :
    qpt E (qrad ε₁ y) ∈ KP ∧ ‖qcv (qrad ε₁ y)‖ ≤ ε₁ := by
  have h0 := qcut_nonneg ε₁ y
  have h1 := qcut_le_one ε₁ y
  by_cases hy : qcut ε₁ y = 0
  · rw [qpt_rad, qcv_rad, hy]
    refine ⟨?_, by simpa using hε₁.le⟩
    simp only [KP, mem_ofPred_eq]; norm_num
  obtain ⟨hp, hc⟩ := qcut_ne_zero hε₁ hy
  rw [qpt_rad, qcv_rad]
  refine ⟨?_, ?_⟩
  · simp only [KP, mem_ofPred_eq] at hp ⊢
    have e : (qcut ε₁ y * (qpt E y).1) ^ 2 + (1 / 2 + qcut ε₁ y * ((qpt E y).2 - 1 / 2) - 1 / 2) ^ 2
        = qcut ε₁ y ^ 2 * ((qpt E y).1 ^ 2 + ((qpt E y).2 - 1 / 2) ^ 2) := by ring
    rw [e]
    have hX : 0 ≤ (qpt E y).1 ^ 2 + ((qpt E y).2 - 1 / 2) ^ 2 := by positivity
    have hs : qcut ε₁ y ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · rw [norm_smul, Real.norm_of_nonneg h0]
    nlinarith [norm_nonneg (qcv y)]

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hε₁ : 0 < ε₁)
  (hW : ∀ p ∈ KP, ∀ c : E, ‖c‖ ≤ ε₁ → (sphere3.place z ε p, c) ∈ qRegSet J L u z)
  (hF : ∀ p ∈ KP, IsUnit (qKp J u z ε p + qKp J u z ε (0, 1 / 2)))

include hε₁ hW in
lemma qKf_sq {y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ} (hp : qpt E y ∈ KP) :
    qKf J u z ε y ∘L qKf J u z ε y = -ContinuousLinearMap.id ℝ E :=
  qJ_sq J (u z) (qU_mem_target (E := E) (hW _ hp 0 (by simpa using hε₁.le)).1.1)

include hε₁ hW in
lemma qKc_sq : qKc J u z ε ∘L qKc J u z ε = -ContinuousLinearMap.id ℝ E :=
  qKf_sq (y := qwc) hε₁ hW qwc_mem_KP

include hε₁ hW hF in
lemma isUnit_qFm {y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ} (hp : qpt E y ∈ KP) :
    IsUnit (qFm J u z ε y) :=
  q_isUnit_frame (qKc_sq hε₁ hW) (hF _ hp)

include hε₁ hW in
/-- **`Ψ K = K_c Ψ`.** -/
theorem qFm_comm {y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ} (hp : qpt E y ∈ KP) :
    qFm J u z ε y ∘L qKf J u z ε y = qKc J u z ε ∘L qFm J u z ε y :=
  q_frame_comm (qKf_sq hε₁ hW hp) (qKc_sq hε₁ hW)

include hε₁ hW in
lemma qFm_wc : qFm J u z ε qwc = 1 := by
  have h : qKc J u z ε * qKc J u z ε = -1 := qKc_sq hε₁ hW
  change (1 / 2 : ℝ) • (1 - qKc J u z ε * qKc J u z ε) = 1
  rw [h, sub_neg_eq_add, smul_add, ← add_smul]
  norm_num

include hε₁ hW in
lemma isCxMat_qKc : IsCxMat fun k l => s2ChSgn z * Jc (qKc J u z ε) k l :=
  isCxMat_Jc (qKc_sq hε₁ hW) (s2ChSgn_sq z)

include hu hW in
lemma contDiffAt_qFm {y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ} (hp : qpt E y ∈ KP)
    (hc : ‖qcv y‖ ≤ ε₁) : ContDiffAt ℝ ∞ (qFm J u z ε) y := by
  have hx : sphere3.place z ε (qpt E y) ∈ qUDom (E := E) u z := (hW _ hp _ hc).1.1
  have hK : ContDiffAt ℝ ∞ (qKf J u z ε) y := by
    have h1 : ContDiffAt ℝ ∞ (fun y => sphere3.place z ε (qpt E y)) y :=
      ((contDiff_place (X := sphere3) z ε).comp contDiff_qpt).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (qU (E := E) u z) (sphere3.place z ε (qpt E y)) :=
      (contDiffOn_qU hu z).contDiffAt ((isOpen_qUDom hu.continuous z).mem_nhds hx)
    have h3 : ContDiffAt ℝ ∞ (qU (E := E) u z ∘ fun y => sphere3.place z ε (qpt E y)) y :=
      h2.comp y h1
    exact (contDiffAt_qJ J (u z) (qU_mem_target (E := E) hx)).comp (f := qU (E := E) u z ∘
      fun y => sphere3.place z ε (qpt E y)) y h3
  exact (contDiffAt_const.sub (contDiffAt_const.clm_comp hK)).const_smul (1 / 2 : ℝ)

include hu hW in
lemma contDiffAt_qMh {y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ} (hp : qpt E y ∈ KP)
    (hc : ‖qcv y‖ ≤ ε₁) : ContDiffAt ℝ ∞ (qMh J L u z ε) y := by
  have hg : qxc z ε y ∈ qGoodU J L u z := qRegSet_good (hW _ hp _ hc)
  have h1 : ContDiffAt ℝ ∞ (fun y => qCt J L u z (qxc z ε y)) y :=
    ((contDiffOn_qCt hu).contDiffAt ((isOpen_qGoodU hu).mem_nhds hg)).comp y
      (contDiff_qxc z ε).contDiffAt
  exact (contDiffAt_qFm hu hW hp hc).clm_comp h1

include hu hε₁ hW in
theorem contDiff_qgM : ContDiff ℝ ∞ (qgM J L u z ε ε₁) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  obtain ⟨hp, hc⟩ := qrad_mem hε₁ y
  exact ((contDiffAt_qMh hu hW hp hc).comp y contDiff_qrad.contDiffAt).sub contDiffAt_const

include hu hε₁ hW in
theorem contDiff_qgPm : ContDiff ℝ ∞ (qgPm J u z ε ε₁) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  obtain ⟨hp, hc⟩ := qrad_mem hε₁ y
  exact ((contDiffAt_qFm (L := L) hu hW hp hc).comp y contDiff_qrad.contDiffAt).sub
    contDiffAt_const

include hε₁ hW hF in
lemma isUnit_one_add_qgM (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) :
    IsUnit (1 + qgM J L u z ε ε₁ y) := by
  obtain ⟨hp, hc⟩ := qrad_mem hε₁ y
  have hm : ‖qCt J L u z (qxc z ε (qrad ε₁ y)) - ContinuousLinearMap.id ℝ E‖ < 1 / 2 :=
    qRegSet_norm (hW _ hp _ hc)
  have hC : IsUnit (qCt J L u z (qxc z ε (qrad ε₁ y))) := by
    have h : ‖(1 : E →L[ℝ] E) - qCt J L u z (qxc z ε (qrad ε₁ y))‖ < 1 := by
      rw [norm_sub_rev]; exact lt_of_lt_of_le hm (by norm_num)
    have e : qCt J L u z (qxc z ε (qrad ε₁ y)) =
        1 - ((1 : E →L[ℝ] E) - qCt J L u z (qxc z ε (qrad ε₁ y))) :=
      (sub_sub_cancel _ _).symm
    rw [e, ← Units.val_oneSub _ h]
    exact Units.isUnit _
  have e : 1 + qgM J L u z ε ε₁ y = qMh J L u z ε (qrad ε₁ y) := by rw [qgM]; abel
  rw [e]
  exact (isUnit_qFm hε₁ hW hF hp).mul hC

include hu hε₁ hW hF in
theorem contDiff_qgMI : ContDiff ℝ ∞ (qgMI J L u z ε ε₁) := by
  refine ContDiff.sub (contDiff_iff_contDiffAt.2 fun y => ?_) contDiff_const
  have hU := isUnit_one_add_qgM hε₁ hW hF y
  have h1 := contDiffAt_ringInverse ℝ (n := ∞) hU.unit
  rw [hU.unit_spec] at h1
  exact h1.comp y (contDiff_const.add (contDiff_qgM hu hε₁ hW)).contDiffAt

include hε₁ hW in
lemma qgPm_zero : qgPm J u z ε ε₁ 0 = 0 := by
  rw [qgPm, qrad_zero, qFm_wc hε₁ hW, sub_self]

include hε₁ hW in
lemma qgM_zero : qgM J L u z ε ε₁ 0 = 0 := by
  have hx : sphere3.place z ε (qpt E qwc) ∈ qUDom (E := E) u z :=
    (hW _ qwc_mem_KP 0 (by simpa using hε₁.le)).1.1
  have e : qxc z ε (qwc (E := E)) = (sphere3.place z ε (qpt E qwc), 0) := by
    rw [← qcv_wc]; rfl
  rw [qgM, qrad_zero, qMh, qFm_wc hε₁ hW, e, qCt, qY, qCtT_zero J L (u z)
    (qU_mem_target (E := E) hx)]
  simp

include hε₁ hW in
lemma qgMI_zero : qgMI J L u z ε ε₁ 0 = 0 := by
  rw [qgMI, qgM_zero hε₁ hW, add_zero, Ring.inverse_one, sub_self]

include hε₁ hW in
lemma qgG_zero (a l : Fin (Module.finrank ℝ E)) : qgG J L u z ε ε₁ a l 0 = 0 := by
  rw [qgG, qgM_zero hε₁ hW, zero_apply, map_zero]

include hε₁ hW in
lemma qgGI_zero (a l : Fin (Module.finrank ℝ E)) : qgGI J L u z ε ε₁ a l 0 = 0 := by
  rw [qgGI, qgMI_zero hε₁ hW, zero_apply, map_zero]

include hε₁ hW in
lemma qgF_zero (a b : Fin (Module.finrank ℝ E)) : qgF J u z ε ε₁ a b 0 = 0 := by
  rw [qgF, qgPm_zero (L := L) hε₁ hW, zero_apply, map_zero]

include hu hε₁ hW in
lemma contDiff_qgG (a l : Fin (Module.finrank ℝ E)) : ContDiff ℝ ∞ (qgG J L u z ε ε₁ a l) :=
  (crdL a).contDiff.comp ((contDiff_qgM hu hε₁ hW).clm_apply contDiff_const)

include hu hε₁ hW hF in
lemma contDiff_qgGI (a l : Fin (Module.finrank ℝ E)) : ContDiff ℝ ∞ (qgGI J L u z ε ε₁ a l) :=
  (crdL a).contDiff.comp ((contDiff_qgMI hu hε₁ hW hF).clm_apply contDiff_const)

include hu hε₁ hW in
lemma contDiff_qgF (a b : Fin (Module.finrank ℝ E)) : ContDiff ℝ ∞ (qgF J u z ε ε₁ a b) :=
  (crdL a).contDiff.comp ((contDiff_qgPm hu hε₁ hW).clm_apply contDiff_const)

include hε₁ hW hF in
/-- **`(1 + G)(1 + G') = 1`** entrywise. -/
theorem qgG_inv (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) (a c : Fin (Module.finrank ℝ E)) :
    ∑ l, ((if a = l then (1 : ℝ) else 0) + qgG J L u z ε ε₁ a l y) *
      ((if l = c then (1 : ℝ) else 0) + qgGI J L u z ε ε₁ l c y) = if a = c then 1 else 0 := by
  have hU := isUnit_one_add_qgM hε₁ hW hF y
  have e : (1 : E →L[ℝ] E) + qgMI J L u z ε ε₁ y = Ring.inverse (1 + qgM J L u z ε ε₁ y) := by
    rw [qgMI]; abel
  simp only [qgG, qgGI, ← q_Jc_one_add, e]
  rw [← NcJData.ncJ_Jc_comp]
  change Jc ((1 + qgM J L u z ε ε₁ y) * Ring.inverse (1 + qgM J L u z ε ε₁ y)) a c = _
  rw [Ring.mul_inverse_cancel _ hU, ← NcJData.ncJ_Jc_id (E := E) a c]
  rfl

include hε₁ hW hF in
/-- **`(1 + G')(1 + G) = 1`** entrywise. -/
theorem qgG_inv' (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) (a c : Fin (Module.finrank ℝ E)) :
    ∑ l, ((if a = l then (1 : ℝ) else 0) + qgGI J L u z ε ε₁ a l y) *
      ((if l = c then (1 : ℝ) else 0) + qgG J L u z ε ε₁ l c y) = if a = c then 1 else 0 := by
  have hU := isUnit_one_add_qgM hε₁ hW hF y
  have e : (1 : E →L[ℝ] E) + qgMI J L u z ε ε₁ y = Ring.inverse (1 + qgM J L u z ε ε₁ y) := by
    rw [qgMI]; abel
  simp only [qgG, qgGI, ← q_Jc_one_add, e]
  rw [← NcJData.ncJ_Jc_comp]
  change Jc (Ring.inverse (1 + qgM J L u z ε ε₁ y) * (1 + qgM J L u z ε ε₁ y)) a c = _
  rw [Ring.inverse_mul_cancel _ hU, ← NcJData.ncJ_Jc_id (E := E) a c]
  rfl

include hε₁ in
/-- On the core of the disc, `1 + G = Ψ C̃`. -/
lemma qgG_core {y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ} (hp : qpt E y ∈ closedDisc)
    (hc : ‖qcv y‖ ≤ ε₁ / 2) (a l : Fin (Module.finrank ℝ E)) :
    (if a = l then (1 : ℝ) else 0) + qgG J L u z ε ε₁ a l y =
      Jc (qFm J u z ε y ∘L qCt J L u z (qxc z ε y)) a l := by
  have e : (1 : E →L[ℝ] E) + qgM J L u z ε ε₁ y = qFm J u z ε y ∘L qCt J L u z (qxc z ε y) := by
    rw [qgM, qrad_core hε₁ hp hc, qMh]; abel
  rw [qgG, ← q_Jc_one_add, e]

include hε₁ in
/-- On the core of the disc, `1 + (Ψ ∘ qrad − 1) = Ψ`. -/
lemma qgF_core {y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ} (hp : qpt E y ∈ closedDisc)
    (hc : ‖qcv y‖ ≤ ε₁ / 2) (a b : Fin (Module.finrank ℝ E)) :
    (if a = b then (1 : ℝ) else 0) + qgF J u z ε ε₁ a b y = Jc (qFm J u z ε y) a b := by
  have e : (1 : E →L[ℝ] E) + qgPm J u z ε ε₁ y = qFm J u z ε y := by
    rw [qgPm, qrad_core hε₁ hp hc]; abel
  rw [qgF, ← q_Jc_one_add, e]

end Disc

/-! ## 3. The frozen identity in coordinates -/

lemma q_Jc_comp_sum (P R : E →L[ℝ] E) (D : Fin (Module.finrank ℝ E) → ℝ)
    (a : Fin (Module.finrank ℝ E)) :
    ∑ l, Jc (P ∘L R) a l * D l = ∑ b, Jc P a b * ∑ l, Jc R b l * D l := by
  simp only [NcJData.ncJ_Jc_comp, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- **Multiplying the frozen equation by `Ψ`**: if `Ψ K = K_c Ψ`, then
`∑ (Ψ C)_{al} D₀ₗ + ∑ (σ K_c Ψ C)_{al} D₁ₗ = ∑_b Ψ_{ab} (∑ C_{bl} D₀ₗ + ∑ (σ K C)_{bl} D₁ₗ)`. -/
theorem q_frame_alg (Ψ C K Kc : E →L[ℝ] E) (hΨ : Ψ ∘L K = Kc ∘L Ψ) (σ : ℝ)
    (D : Fin 2 → Fin (Module.finrank ℝ E) → ℝ) (a : Fin (Module.finrank ℝ E)) :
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
  · exact q_Jc_comp_sum Ψ C (D 0) a
  · have h := q_Jc_comp_sum Ψ (K ∘L C) (fun l => σ * D 1 l) a
    simp only [← mul_assoc, mul_comm _ σ] at h ⊢
    convert h using 2

end S2Q

end GWMemoir
