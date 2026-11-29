import GWMemoir.S2RegConf

/-!
# The frozen coefficients of `f_u` in the discs of `S²` and their inverses

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102),
on `sphere3`, `Q = S²`, `J = jStd`, at the centre `u = id`.  In the disc `i` the first-order part
of `f_u(η)` is `C̃ ∂_s w + R C̃ ∂_t w` (`GWMemoir.s2_crd_Qm`), `C̃ = Γ̃⁻¹ D₂ s2E` at
`(place p, c(p))`.  For the difference-quotient argument the matrix `C̃` is replaced by a matrix
`1 + T` with entries in `H^{3+m,0}` that is invertible at every point, with inverse `1 + N` of
the same kind:

  `T(p, c) = χ(p) bump₁(c) (C̃(place p, c) − 1)`,  `N = (1 + T)⁻¹ − 1`,

where `bump₁` cuts off at a size `ε₁ ≤ ε₀` for which `‖C̃ − 1‖ < 1/2` on the discs
(`exists_s2_regEps`); so `‖T‖ ≤ 1/2` everywhere and `1 + T` is invertible.  Where `χ = 1` and
`‖c‖ ≤ ε₁/2`, `1 + T = C̃`.

* `s2Ct_zero`, `contDiffOn_s2Ct`, `s2RegSet`, **`exists_s2_regEps`**, `s2RegEps`;
* `s2Tm`, `s2Nm`, **`contDiff_s2Tm`**, **`contDiff_s2Nm`**, `norm_s2Tm_le`, `isUnit_s2Tm`;
* `s2gT`, `s2gN` (the entries), **`s2gT_inv`**, `s2gT_inv'`;
* **`s2RegG`**, `s2RegGI`: the entries composed with `(χ p, rec_i v)` in `H^{(2+m)+1,0}`;
  `coeFn_s2RegG`, `coeFn_s2RegGI`, **`s2RegG_inv`**, `s2RegG_inv'`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. A size for the discs -/

section Size

variable (z : S2)

lemma s2Ct_zero (x : E2) : s2Ct z (x, 0) = ContinuousLinearMap.id ℝ E2 := by
  simp only [s2Ct, s2Gam_zero, s2_D2_zero, s2_inverse_id, ContinuousLinearMap.id_comp]

lemma contDiffOn_s2Ct : ContDiffOn ℝ ∞ (s2Ct z) (s2Good jStd z) :=
  (contDiffOn_s2GamInv jStd z).clm_comp ((contDiffOn_s2D2 z).mono (s2Good_sub jStd z))

/-- Where `C̃` is defined and `‖C̃ − 1‖ < 1/2`. -/
def s2RegSet : Set (E2 × E2) :=
  s2Good jStd z ∩ (fun xc => ‖s2Ct z xc - ContinuousLinearMap.id ℝ E2‖) ⁻¹' Iio (1 / 2)

lemma isOpen_s2RegSet : IsOpen (s2RegSet z) :=
  (((contDiffOn_s2Ct z).continuousOn.sub continuousOn_const).norm).isOpen_inter_preimage
    isOpen_s2Good isOpen_Iio

lemma zero_mem_s2RegSet (x : E2) : (x, (0 : E2)) ∈ s2RegSet z := by
  refine ⟨(zero_mem_s2Good2 jStd z x).1, ?_⟩
  rw [mem_preimage, s2Ct_zero, sub_self, norm_zero]
  norm_num

lemma exists_s2RegSet {K : Set E2} (hK : IsCompact K) :
    ∃ e > 0, ∀ x ∈ K, ∀ c : E2, ‖c‖ ≤ e → (x, c) ∈ s2RegSet z := by
  have hKW : K ×ˢ ({0} : Set E2) ⊆ s2RegSet z := by
    rintro ⟨x, c⟩ ⟨-, hc⟩
    rw [mem_singleton_iff] at hc
    subst hc
    exact zero_mem_s2RegSet z x
  obtain ⟨e, he, hsub⟩ := (hK.prod isCompact_singleton).exists_cthickening_subset_open
    (isOpen_s2RegSet z) hKW
  refine ⟨e, he, fun x hx c hc => hsub ?_⟩
  refine mem_cthickening_of_dist_le (x, c) (x, 0) e _ ⟨hx, rfl⟩ ?_
  rw [Prod.dist_eq, dist_self, dist_zero_right]
  exact max_le he.le hc

variable (A : SectionAtlas (E := E2) sphere3 ncMU)

/-- **One size `ε₁ ≤ ε₀` for all discs** with `‖C̃ − 1‖ < 1/2`. -/
theorem exists_s2_regEps :
    ∃ e > 0, e ≤ s2BlkEps jStd A ∧ ∀ i, ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ e →
      (sphere3.place (A.center i) (A.ε i) p, c) ∈ s2RegSet (A.center i) := by
  have hK : ∀ i, IsCompact (sphere3.place (A.center i) (A.ε i) '' KP) := fun i =>
    isCompact_KP.image (continuous_place (A.center i) (A.ε i))
  choose e he h using fun i => exists_s2RegSet (A.center i) (hK i)
  have hb := s2BlkEps_pos jStd A
  rcases isEmpty_or_nonempty (Fin A.nd) with hn | hn
  · exact ⟨s2BlkEps jStd A, hb, le_rfl, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min e
    exact ⟨min (e i₀) (s2BlkEps jStd A), lt_min (he i₀) hb, min_le_right _ _,
      fun i p hp c hc => h i _ (mem_image_of_mem _ hp) c
        ((hc.trans (min_le_left _ _)).trans (hi₀ i))⟩

/-- The size `ε₁` of `exists_s2_regEps`. -/
def s2RegEps : ℝ := (exists_s2_regEps A).choose

lemma s2RegEps_pos : 0 < s2RegEps A := (exists_s2_regEps A).choose_spec.1

lemma s2RegEps_le : s2RegEps A ≤ s2BlkEps jStd A := (exists_s2_regEps A).choose_spec.2.1

lemma s2RegEps_spec (i : Fin A.nd) : ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ s2RegEps A →
    (sphere3.place (A.center i) (A.ε i) p, c) ∈ s2RegSet (A.center i) :=
  (exists_s2_regEps A).choose_spec.2.2 i

end Size

/-! ## 2. The matrices `T` and `N` -/

section Mat

/-- A smooth cut-off vanishing off a closed set times a map smooth on an open neighbourhood of
it is smooth. -/
lemma s2_contDiff_smul_of_closed {Y V : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : Y → ℝ} {f : Y → V} {K U : Set Y} (hc : ContDiff ℝ ∞ c) (hcK : ∀ y ∉ K, c y = 0)
    (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ fun y => c y • f y := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ U
  · exact hc.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hy))
  · have hyK : y ∉ K := fun h => hy (hKU h)
    have hev : (fun _ => (0 : V)) =ᶠ[𝓝 y] fun y => c y • f y := by
      filter_upwards [hK.isOpen_compl.mem_nhds hyK] with y' hy'
      rw [hcK y' hy', zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hev.symm

variable (z : S2) (ε ε₁ : ℝ)

/-- `T(p, c) = χ(p) bump₁(c) (C̃(place p, c) − 1)`. -/
def s2Tm (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : E2 →L[ℝ] E2 :=
  s2cut ε₁ y • (s2Ct z (s2xc z ε y) - 1)

/-- `N = (1 + T)⁻¹ − 1`. -/
def s2Nm (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : E2 →L[ℝ] E2 :=
  Ring.inverse (1 + s2Tm z ε ε₁ y) - 1

variable {z ε ε₁}

lemma s2cut_nonneg (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : 0 ≤ s2cut ε₁ y :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma s2cut_le_one (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : s2cut ε₁ y ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- Where the cut-off does not vanish, the point is in `KP` and `‖c‖ ≤ ε₁`. -/
lemma s2cut_ne_zero (hε₁ : 0 < ε₁) {y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ}
    (hy : s2cut ε₁ y ≠ 0) : s2pt y ∈ KP ∧ ‖s2cv y‖ ≤ ε₁ := by
  refine ⟨by_contra fun h => hy (by rw [s2cut, chiP_eq_zero h, zero_mul]), ?_⟩
  by_contra h
  have h2 : ε₁ ^ 2 / 2 ≤ ‖s2cv y‖ ^ 2 := by
    have : ε₁ ^ 2 ≤ ‖s2cv y‖ ^ 2 := pow_le_pow_left₀ hε₁.le (not_le.1 h).le 2
    linarith [sq_nonneg ε₁]
  exact hy (by rw [s2cut, s2bump_eq_zero hε₁ h2, mul_zero])

variable (hε₁ : 0 < ε₁)
  (hW : ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε₁ → (sphere3.place z ε p, c) ∈ s2RegSet z)

include hε₁ hW in
theorem contDiff_s2Tm : ContDiff ℝ ∞ (s2Tm z ε ε₁) := by
  obtain ⟨K, hK, hcK, hKU⟩ := s2cut_support (J := jStd) hε₁ fun p hp c hc => (hW p hp c hc).1
  exact s2_contDiff_smul_of_closed (contDiff_s2cut ε₁) hcK hK
    (isOpen_s2Good.preimage (contDiff_s2xc z ε).continuous) hKU
    (((contDiffOn_s2Ct z).comp (contDiff_s2xc z ε).contDiffOn fun y hy => hy).sub
      contDiffOn_const)

include hε₁ hW in
lemma norm_s2Tm_le (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ‖s2Tm z ε ε₁ y‖ ≤ 1 / 2 := by
  by_cases hy : s2cut ε₁ y = 0
  · rw [s2Tm, hy, zero_smul, norm_zero]; norm_num
  obtain ⟨hp, hc⟩ := s2cut_ne_zero hε₁ hy
  have hm := (hW _ hp _ hc).2
  rw [mem_preimage, mem_Iio] at hm
  rw [s2Tm, norm_smul, Real.norm_of_nonneg (s2cut_nonneg y)]
  calc s2cut ε₁ y * ‖s2Ct z (s2xc z ε y) - 1‖ ≤ 1 * (1 / 2) :=
        mul_le_mul (s2cut_le_one y) hm.le (norm_nonneg _) zero_le_one
    _ = 1 / 2 := one_mul _

include hε₁ hW in
lemma isUnit_s2Tm (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : IsUnit (1 + s2Tm z ε ε₁ y) := by
  have h : ‖-s2Tm z ε ε₁ y‖ < 1 := by
    rw [norm_neg]; linarith [norm_s2Tm_le hε₁ hW y]
  have e : (1 : E2 →L[ℝ] E2) + s2Tm z ε ε₁ y = 1 - -s2Tm z ε ε₁ y := by rw [sub_neg_eq_add]
  rw [e, ← Units.val_oneSub _ h]
  exact Units.isUnit _

include hε₁ hW in
theorem contDiff_s2Nm : ContDiff ℝ ∞ (s2Nm z ε ε₁) := by
  refine ContDiff.sub (contDiff_iff_contDiffAt.2 fun y => ?_) contDiff_const
  have hu := isUnit_s2Tm hε₁ hW y
  have h1 := contDiffAt_ringInverse ℝ (n := ∞) hu.unit
  rw [hu.unit_spec] at h1
  exact h1.comp y (contDiff_const.add (contDiff_s2Tm hε₁ hW)).contDiffAt

lemma s2Tm_zero : s2Tm z ε ε₁ 0 = 0 := by
  rw [s2Tm, s2cut, s2pt_zero, chiP_zero, zero_mul, zero_smul]

lemma s2Nm_zero : s2Nm z ε ε₁ 0 = 0 := by
  rw [s2Nm, s2Tm_zero, add_zero, Ring.inverse_one, sub_self]

variable (z ε ε₁)

/-- The entry `(a, l)` of `T`. -/
def s2gT (a l : Fin (Module.finrank ℝ E2)) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  crd a (s2Tm z ε ε₁ y (Module.finBasis ℝ E2 l))

/-- The entry `(a, l)` of `N`. -/
def s2gN (a l : Fin (Module.finrank ℝ E2)) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  crd a (s2Nm z ε ε₁ y (Module.finBasis ℝ E2 l))

variable {z ε ε₁}

include hε₁ hW in
lemma contDiff_s2gT (a l : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (s2gT z ε ε₁ a l) :=
  (crdL a).contDiff.comp ((contDiff_s2Tm hε₁ hW).clm_apply contDiff_const)

include hε₁ hW in
lemma contDiff_s2gN (a l : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (s2gN z ε ε₁ a l) :=
  (crdL a).contDiff.comp ((contDiff_s2Nm hε₁ hW).clm_apply contDiff_const)

lemma s2gT_zero (a l : Fin (Module.finrank ℝ E2)) : s2gT z ε ε₁ a l 0 = 0 := by
  rw [s2gT, s2Tm_zero, zero_apply, map_zero]

lemma s2gN_zero (a l : Fin (Module.finrank ℝ E2)) : s2gN z ε ε₁ a l 0 = 0 := by
  rw [s2gN, s2Nm_zero, zero_apply, map_zero]

lemma s2_Jc_one_add (P : E2 →L[ℝ] E2) (a l : Fin (Module.finrank ℝ E2)) :
    Jc (1 + P) a l = (if a = l then (1 : ℝ) else 0) + crd a (P (Module.finBasis ℝ E2 l)) := by
  rw [← NcJData.ncJ_Jc_id (E := E2) a l]
  simp only [Jc, add_apply, map_add]
  rfl

include hε₁ hW in
/-- **`(1 + T)(1 + N) = 1`** entrywise. -/
theorem s2gT_inv (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) (a c : Fin (Module.finrank ℝ E2)) :
    ∑ l, ((if a = l then (1 : ℝ) else 0) + s2gT z ε ε₁ a l y) *
      ((if l = c then (1 : ℝ) else 0) + s2gN z ε ε₁ l c y) = if a = c then 1 else 0 := by
  have hu := isUnit_s2Tm hε₁ hW y
  have e : (1 : E2 →L[ℝ] E2) + s2Nm z ε ε₁ y = Ring.inverse (1 + s2Tm z ε ε₁ y) := by
    rw [s2Nm]; abel
  simp only [s2gT, s2gN, ← s2_Jc_one_add, e]
  rw [← NcJData.ncJ_Jc_comp]
  change Jc ((1 + s2Tm z ε ε₁ y) * Ring.inverse (1 + s2Tm z ε ε₁ y)) a c = _
  rw [Ring.mul_inverse_cancel _ hu, ← NcJData.ncJ_Jc_id (E := E2) a c]
  rfl

include hε₁ hW in
/-- **`(1 + N)(1 + T) = 1`** entrywise. -/
theorem s2gT_inv' (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) (a c : Fin (Module.finrank ℝ E2)) :
    ∑ l, ((if a = l then (1 : ℝ) else 0) + s2gN z ε ε₁ a l y) *
      ((if l = c then (1 : ℝ) else 0) + s2gT z ε ε₁ l c y) = if a = c then 1 else 0 := by
  have hu := isUnit_s2Tm hε₁ hW y
  have e : (1 : E2 →L[ℝ] E2) + s2Nm z ε ε₁ y = Ring.inverse (1 + s2Tm z ε ε₁ y) := by
    rw [s2Nm]; abel
  simp only [s2gT, s2gN, ← s2_Jc_one_add, e]
  rw [← NcJData.ncJ_Jc_comp]
  change Jc (Ring.inverse (1 + s2Tm z ε ε₁ y) * (1 + s2Tm z ε ε₁ y)) a c = _
  rw [Ring.inverse_mul_cancel _ hu, ← NcJData.ncJ_Jc_id (E := E2) a c]
  rfl

include hε₁ in
/-- Where `χ = 1` and `‖c‖ ≤ ε₁/2`, `1 + T = C̃`. -/
lemma s2gT_eq {y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ} (hp : s2pt y ∈ closedDisc)
    (hc : ‖s2cv y‖ ≤ ε₁ / 2)
    (a l : Fin (Module.finrank ℝ E2)) :
    (if a = l then (1 : ℝ) else 0) + s2gT z ε ε₁ a l y = Jc (s2Ct z (s2xc z ε y)) a l := by
  have e : (1 : E2 →L[ℝ] E2) + s2Tm z ε ε₁ y = s2Ct z (s2xc z ε y) := by
    rw [s2Tm, s2cut_eq_one hε₁ hp hc, one_smul]; abel
  rw [s2gT, ← s2_Jc_one_add, e]

end Mat

/-! ## 3. The coefficients in `H^{(2+m)+1,0}` -/

section H

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The entry `T_{al}(χ p, rec_i v)` on level `m`, read in `H^{(2+m)+1,0}`. -/
def s2RegG (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E2)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono m) (by omega) (Neck.δ_nonneg δ h0 hmono m)
    (NcAny.compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
      (contDiff_s2gT (s2RegEps_pos A) (s2RegEps_spec A i) a l) (s2gT_zero a l)
      (s2aT δ h0 hmono m) (s2recT hA G δ h0 hmono m v i))

/-- The entry `N_{al}(χ p, rec_i v)` on level `m`, read in `H^{(2+m)+1,0}`. -/
def s2RegGI (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E2)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono m) (by omega) (Neck.δ_nonneg δ h0 hmono m)
    (NcAny.compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
      (contDiff_s2gN (s2RegEps_pos A) (s2RegEps_spec A i) a l) (s2gN_zero a l)
      (s2aT δ h0 hmono m) (s2recT hA G δ h0 hmono m v i))

lemma coeFn_s2RegG (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E2)) :
    (H.val (s2RegG hA G δ h0 hmono m v i a l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      s2gT (A.center i) (A.ε i) (s2RegEps A) a l (s2yPt hA G δ h0 hmono m v i x) := by
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
    (contDiff_s2gT (s2RegEps_pos A) (s2RegEps_spec A i) a l) (s2gT_zero a l)
    (s2aT δ h0 hmono m) (s2recT hA G δ h0 hmono m v i), coeFn_s2aT δ h0 hmono m] with x h1 h2
  refine Eq.trans h1 ?_
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

lemma coeFn_s2RegGI (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E2)) :
    (H.val (s2RegGI hA G δ h0 hmono m v i a l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      s2gN (A.center i) (A.ε i) (s2RegEps A) a l (s2yPt hA G δ h0 hmono m v i x) := by
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
    (contDiff_s2gN (s2RegEps_pos A) (s2RegEps_spec A i) a l) (s2gN_zero a l)
    (s2aT δ h0 hmono m) (s2recT hA G δ h0 hmono m v i), coeFn_s2aT δ h0 hmono m] with x h1 h2
  refine Eq.trans h1 ?_
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

theorem s2RegG_inv (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a c : Fin (Module.finrank ℝ E2)) : ∀ᵐ x ∂cyl,
    ∑ l, ((if a = l then (1 : ℝ) else 0) + H.val (s2RegG hA G δ h0 hmono m v i a l) x) *
      ((if l = c then (1 : ℝ) else 0) + H.val (s2RegGI hA G δ h0 hmono m v i l c) x) =
        if a = c then 1 else 0 := by
  filter_upwards [ae_all_iff.2 fun l => coeFn_s2RegG hA G δ h0 hmono m v i a l,
    ae_all_iff.2 fun l => coeFn_s2RegGI hA G δ h0 hmono m v i l c] with x h1 h2
  simp only [h1, h2]
  exact s2gT_inv (s2RegEps_pos A) (s2RegEps_spec A i) _ a c

theorem s2RegG_inv' (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a c : Fin (Module.finrank ℝ E2)) : ∀ᵐ x ∂cyl,
    ∑ l, ((if a = l then (1 : ℝ) else 0) + H.val (s2RegGI hA G δ h0 hmono m v i a l) x) *
      ((if l = c then (1 : ℝ) else 0) + H.val (s2RegG hA G δ h0 hmono m v i l c) x) =
        if a = c then 1 else 0 := by
  filter_upwards [ae_all_iff.2 fun l => coeFn_s2RegGI hA G δ h0 hmono m v i a l,
    ae_all_iff.2 fun l => coeFn_s2RegG hA G δ h0 hmono m v i l c] with x h1 h2
  simp only [h1, h2]
  exact s2gT_inv' (s2RegEps_pos A) (s2RegEps_spec A i) _ a c

end H

end GWMemoir
