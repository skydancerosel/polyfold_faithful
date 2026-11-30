import GWMemoir.S2JConf

/-!
# The frozen coefficients of `f_u` in the discs, for a general almost complex structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102),
on `sphere3`, `Q = S²` with a smooth almost complex structure `J`, at a smooth centre `u`.  As for
`jStd`, the matrix `C̃ = Γ̃⁻¹ D₂ s2E`, read at `(U(place p), c)`, is replaced by `1 + T` with
`T(p, c) = χ(p) bump₁(c) (C̃ − 1)`, invertible with inverse `1 + N`, for a size `ε₁ ≤ ε₀` with
`‖C̃ − 1‖ < 1/2` on the discs (`exists_s2_regEps`).

* `s2RegSet`, `isOpen_s2RegSet`, **`exists_s2_regEps`**, `s2RegEps`;
* `s2Tm`, `s2Nm`, **`contDiff_s2Tm`**, **`contDiff_s2Nm`**, `isUnit_s2Tm`;
* `s2gT`, `s2gN`, **`s2gT_inv`**, `s2gT_inv'`, `s2gT_eq`;
* **`s2RegG`**, `s2RegGI`, `coeFn_s2RegG`, `coeFn_s2RegGI`, **`s2RegG_inv`**, `s2RegG_inv'`.

At `J = jStd` this is `GWMemoir.S2DegLin.S2DegRegCoef`.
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

/-! ## 1. A size for the discs -/

section Size

variable (J : AlmostComplexStructure E2 S2) (u : sphere3.S → S2) (z : S2)

/-- Where `C̃` is defined and `‖C̃ − 1‖ < 1/2`, read through `U`. -/
def s2RegSet : Set (E2 × E2) := (s2UDom u z ×ˢ univ) ∩ s2Y u z ⁻¹' s2RegSetT J (u z)

variable {J u z}

lemma isOpen_s2RegSet (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) : IsOpen (s2RegSet J u z) :=
  (contDiffOn_s2Y hu z).continuousOn.isOpen_inter_preimage
    ((isOpen_s2UDom hu.continuous z).prod isOpen_univ) (isOpen_s2RegSetT J (u z))

lemma s2RegSet_good {xc : E2 × E2} (h : xc ∈ s2RegSet J u z) : xc ∈ s2Good J u z :=
  ⟨h.1, h.2.1⟩

lemma s2RegSet_norm {xc : E2 × E2} (h : xc ∈ s2RegSet J u z) :
    ‖s2Ct J u z xc - ContinuousLinearMap.id ℝ E2‖ < 1 / 2 := h.2.2

lemma contDiffOn_s2Ct (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) :
    ContDiffOn ℝ ∞ (s2Ct J u z) (s2Good J u z) :=
  (contDiffOn_s2CtT J (u z)).comp ((contDiffOn_s2Y hu z).mono fun _ h => h.1)
    fun _ h => s2Good_Y h

variable {A : SectionAtlas (E := E2) sphere3 u}

/-- **One size `ε₁ ≤ ε₀` for all discs** with `‖C̃ − 1‖ < 1/2`. -/
theorem exists_s2_regEps (J : AlmostComplexStructure E2 S2)
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hA : DiscsInCharts A) :
    ∃ e > 0, e ≤ s2BlkEps J hu hA ∧ ∀ i, ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ e →
      (sphere3.place (A.center i) (A.ε i) p, c) ∈ s2RegSet J u (A.center i) := by
  have hK : ∀ i, IsCompact (s2U u (A.center i) '' (sphere3.place (A.center i) (A.ε i) '' KP)) :=
    fun i => (isCompact_KP.image (continuous_place (A.center i) (A.ε i))).image_of_continuousOn
      ((contDiffOn_s2U hu (A.center i)).continuousOn.mono (by
        rintro _ ⟨p, hp, rfl⟩; exact place_mem_s2UDom hA i hp))
  choose e he h using fun i => exists_s2RegSetT J (u (A.center i)) (hK i)
  have hb := s2BlkEps_pos J hu hA
  rcases isEmpty_or_nonempty (Fin A.nd) with hn | hn
  · exact ⟨s2BlkEps J hu hA, hb, le_rfl, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min e
    exact ⟨min (e i₀) (s2BlkEps J hu hA), lt_min (he i₀) hb, min_le_right _ _,
      fun i p hp c hc => ⟨⟨place_mem_s2UDom hA i hp, trivial⟩,
        h i _ (mem_image_of_mem _ (mem_image_of_mem _ hp)) c
          ((hc.trans (min_le_left _ _)).trans (hi₀ i))⟩⟩

variable (J : AlmostComplexStructure E2 S2) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  (hA : DiscsInCharts A)

/-- The size `ε₁` of `exists_s2_regEps`. -/
def s2RegEps : ℝ := (exists_s2_regEps J hu hA).choose

lemma s2RegEps_pos : 0 < s2RegEps J hu hA := (exists_s2_regEps J hu hA).choose_spec.1

lemma s2RegEps_le : s2RegEps J hu hA ≤ s2BlkEps J hu hA :=
  (exists_s2_regEps J hu hA).choose_spec.2.1

lemma s2RegEps_spec (i : Fin A.nd) : ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ s2RegEps J hu hA →
    (sphere3.place (A.center i) (A.ε i) p, c) ∈ s2RegSet J u (A.center i) :=
  (exists_s2_regEps J hu hA).choose_spec.2.2 i

end Size

/-! ## 2. The matrices `T` and `N` -/

section Mat

variable (J : AlmostComplexStructure E2 S2) (u : sphere3.S → S2) (z : S2) (ε ε₁ : ℝ)

/-- `T(p, c) = χ(p) bump₁(c) (C̃(place p, c) − 1)`. -/
def s2Tm (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : E2 →L[ℝ] E2 :=
  s2cut ε₁ y • (s2Ct J u z (s2xc z ε y) - 1)

/-- `N = (1 + T)⁻¹ − 1`. -/
def s2Nm (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : E2 →L[ℝ] E2 :=
  Ring.inverse (1 + s2Tm J u z ε ε₁ y) - 1

variable {J u z ε ε₁}

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hε₁ : 0 < ε₁)
  (hW : ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε₁ → (sphere3.place z ε p, c) ∈ s2RegSet J u z)

include hu hε₁ hW in
theorem contDiff_s2Tm : ContDiff ℝ ∞ (s2Tm J u z ε ε₁) := by
  obtain ⟨K, hK, hcK, hKU⟩ := s2cut_support (J := J) (u := u) hε₁ fun p hp c hc =>
    s2RegSet_good (hW p hp c hc)
  exact s2_contDiff_smul_of_closed (contDiff_s2cut ε₁) hcK hK
    ((isOpen_s2Good hu).preimage (contDiff_s2xc z ε).continuous) hKU
    (((contDiffOn_s2Ct hu).comp (contDiff_s2xc z ε).contDiffOn fun y hy => hy).sub
      contDiffOn_const)

include hε₁ hW in
lemma norm_s2Tm_le (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) :
    ‖s2Tm J u z ε ε₁ y‖ ≤ 1 / 2 := by
  by_cases hy : s2cut ε₁ y = 0
  · rw [s2Tm, hy, zero_smul, norm_zero]; norm_num
  obtain ⟨hp, hc⟩ := s2cut_ne_zero hε₁ hy
  have hm := s2RegSet_norm (hW _ hp _ hc)
  rw [s2Tm, norm_smul, Real.norm_of_nonneg (s2cut_nonneg y)]
  calc s2cut ε₁ y * ‖s2Ct J u z (s2xc z ε y) - 1‖ ≤ 1 * (1 / 2) :=
        mul_le_mul (s2cut_le_one y) hm.le (norm_nonneg _) zero_le_one
    _ = 1 / 2 := one_mul _

include hε₁ hW in
lemma isUnit_s2Tm (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) :
    IsUnit (1 + s2Tm J u z ε ε₁ y) := by
  have h : ‖-s2Tm J u z ε ε₁ y‖ < 1 := by
    rw [norm_neg]; linarith [norm_s2Tm_le hε₁ hW y]
  have e : (1 : E2 →L[ℝ] E2) + s2Tm J u z ε ε₁ y = 1 - -s2Tm J u z ε ε₁ y := by
    rw [sub_neg_eq_add]
  rw [e, ← Units.val_oneSub _ h]
  exact Units.isUnit _

include hu hε₁ hW in
theorem contDiff_s2Nm : ContDiff ℝ ∞ (s2Nm J u z ε ε₁) := by
  refine ContDiff.sub (contDiff_iff_contDiffAt.2 fun y => ?_) contDiff_const
  have hU := isUnit_s2Tm hε₁ hW y
  have h1 := contDiffAt_ringInverse ℝ (n := ∞) hU.unit
  rw [hU.unit_spec] at h1
  exact h1.comp y (contDiff_const.add (contDiff_s2Tm hu hε₁ hW)).contDiffAt

lemma s2Tm_zero : s2Tm J u z ε ε₁ 0 = 0 := by
  rw [s2Tm, s2cut, s2pt_zero, chiP_zero, zero_mul, zero_smul]

lemma s2Nm_zero : s2Nm J u z ε ε₁ 0 = 0 := by
  rw [s2Nm, s2Tm_zero, add_zero, Ring.inverse_one, sub_self]

variable (J u z ε ε₁)

/-- The entry `(a, l)` of `T`. -/
def s2gT (a l : Fin (Module.finrank ℝ E2)) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  crd a (s2Tm J u z ε ε₁ y (Module.finBasis ℝ E2 l))

/-- The entry `(a, l)` of `N`. -/
def s2gN (a l : Fin (Module.finrank ℝ E2)) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  crd a (s2Nm J u z ε ε₁ y (Module.finBasis ℝ E2 l))

variable {J u z ε ε₁}

include hu hε₁ hW in
lemma contDiff_s2gT (a l : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (s2gT J u z ε ε₁ a l) :=
  (crdL a).contDiff.comp ((contDiff_s2Tm hu hε₁ hW).clm_apply contDiff_const)

include hu hε₁ hW in
lemma contDiff_s2gN (a l : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (s2gN J u z ε ε₁ a l) :=
  (crdL a).contDiff.comp ((contDiff_s2Nm hu hε₁ hW).clm_apply contDiff_const)

lemma s2gT_zero (a l : Fin (Module.finrank ℝ E2)) : s2gT J u z ε ε₁ a l 0 = 0 := by
  rw [s2gT, s2Tm_zero, zero_apply, map_zero]

lemma s2gN_zero (a l : Fin (Module.finrank ℝ E2)) : s2gN J u z ε ε₁ a l 0 = 0 := by
  rw [s2gN, s2Nm_zero, zero_apply, map_zero]

include hε₁ hW in
/-- **`(1 + T)(1 + N) = 1`** entrywise. -/
theorem s2gT_inv (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) (a c : Fin (Module.finrank ℝ E2)) :
    ∑ l, ((if a = l then (1 : ℝ) else 0) + s2gT J u z ε ε₁ a l y) *
      ((if l = c then (1 : ℝ) else 0) + s2gN J u z ε ε₁ l c y) = if a = c then 1 else 0 := by
  have hU := isUnit_s2Tm hε₁ hW y
  have e : (1 : E2 →L[ℝ] E2) + s2Nm J u z ε ε₁ y = Ring.inverse (1 + s2Tm J u z ε ε₁ y) := by
    rw [s2Nm]; abel
  simp only [s2gT, s2gN, ← s2_Jc_one_add, e]
  rw [← NcJData.ncJ_Jc_comp]
  change Jc ((1 + s2Tm J u z ε ε₁ y) * Ring.inverse (1 + s2Tm J u z ε ε₁ y)) a c = _
  rw [Ring.mul_inverse_cancel _ hU, ← NcJData.ncJ_Jc_id (E := E2) a c]
  rfl

include hε₁ hW in
/-- **`(1 + N)(1 + T) = 1`** entrywise. -/
theorem s2gT_inv' (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) (a c : Fin (Module.finrank ℝ E2)) :
    ∑ l, ((if a = l then (1 : ℝ) else 0) + s2gN J u z ε ε₁ a l y) *
      ((if l = c then (1 : ℝ) else 0) + s2gT J u z ε ε₁ l c y) = if a = c then 1 else 0 := by
  have hU := isUnit_s2Tm hε₁ hW y
  have e : (1 : E2 →L[ℝ] E2) + s2Nm J u z ε ε₁ y = Ring.inverse (1 + s2Tm J u z ε ε₁ y) := by
    rw [s2Nm]; abel
  simp only [s2gT, s2gN, ← s2_Jc_one_add, e]
  rw [← NcJData.ncJ_Jc_comp]
  change Jc (Ring.inverse (1 + s2Tm J u z ε ε₁ y) * (1 + s2Tm J u z ε ε₁ y)) a c = _
  rw [Ring.inverse_mul_cancel _ hU, ← NcJData.ncJ_Jc_id (E := E2) a c]
  rfl

include hε₁ in
/-- Where `χ = 1` and `‖c‖ ≤ ε₁/2`, `1 + T = C̃`. -/
lemma s2gT_eq {y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ} (hp : s2pt y ∈ closedDisc)
    (hc : ‖s2cv y‖ ≤ ε₁ / 2) (a l : Fin (Module.finrank ℝ E2)) :
    (if a = l then (1 : ℝ) else 0) + s2gT J u z ε ε₁ a l y = Jc (s2Ct J u z (s2xc z ε y)) a l := by
  have e : (1 : E2 →L[ℝ] E2) + s2Tm J u z ε ε₁ y = s2Ct J u z (s2xc z ε y) := by
    rw [s2Tm, s2cut_eq_one hε₁ hp hc, one_smul]; abel
  rw [s2gT, ← s2_Jc_one_add, e]

end Mat

/-! ## 3. The coefficients in `H^{(2+m)+1,0}` -/

section H

variable (J : AlmostComplexStructure E2 S2) {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The entry `T_{al}(χ p, rec_i v)` on level `m`, read in `H^{(2+m)+1,0}`. -/
def s2RegG (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E2)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono m) (by omega) (Neck.δ_nonneg δ h0 hmono m)
    (NcAny.compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
      (contDiff_s2gT hu (s2RegEps_pos J hu hA) (s2RegEps_spec J hu hA i) a l) (s2gT_zero a l)
      (s2aT δ h0 hmono m) (s2recT hu hA G δ h0 hmono m v i))

/-- The entry `N_{al}(χ p, rec_i v)` on level `m`, read in `H^{(2+m)+1,0}`. -/
def s2RegGI (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E2)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono m) (by omega) (Neck.δ_nonneg δ h0 hmono m)
    (NcAny.compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
      (contDiff_s2gN hu (s2RegEps_pos J hu hA) (s2RegEps_spec J hu hA i) a l) (s2gN_zero a l)
      (s2aT δ h0 hmono m) (s2recT hu hA G δ h0 hmono m v i))

lemma coeFn_s2RegG (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E2)) :
    (H.val (s2RegG J hu hA G δ h0 hmono m v i a l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      s2gT J u (A.center i) (A.ε i) (s2RegEps J hu hA) a l (s2yPt hu hA G δ h0 hmono m v i x) := by
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
    (contDiff_s2gT hu (s2RegEps_pos J hu hA) (s2RegEps_spec J hu hA i) a l) (s2gT_zero a l)
    (s2aT δ h0 hmono m) (s2recT hu hA G δ h0 hmono m v i), coeFn_s2aT δ h0 hmono m]
    with x h1 h2
  refine Eq.trans h1 ?_
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

lemma coeFn_s2RegGI (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E2)) :
    (H.val (s2RegGI J hu hA G δ h0 hmono m v i a l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      s2gN J u (A.center i) (A.ε i) (s2RegEps J hu hA) a l (s2yPt hu hA G δ h0 hmono m v i x) := by
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
    (contDiff_s2gN hu (s2RegEps_pos J hu hA) (s2RegEps_spec J hu hA i) a l) (s2gN_zero a l)
    (s2aT δ h0 hmono m) (s2recT hu hA G δ h0 hmono m v i), coeFn_s2aT δ h0 hmono m]
    with x h1 h2
  refine Eq.trans h1 ?_
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

theorem s2RegG_inv (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a c : Fin (Module.finrank ℝ E2)) : ∀ᵐ x ∂cyl,
    ∑ l, ((if a = l then (1 : ℝ) else 0) + H.val (s2RegG J hu hA G δ h0 hmono m v i a l) x) *
      ((if l = c then (1 : ℝ) else 0) + H.val (s2RegGI J hu hA G δ h0 hmono m v i l c) x) =
        if a = c then 1 else 0 := by
  filter_upwards [ae_all_iff.2 fun l => coeFn_s2RegG J hu hA G δ h0 hmono m v i a l,
    ae_all_iff.2 fun l => coeFn_s2RegGI J hu hA G δ h0 hmono m v i l c] with x h1 h2
  simp only [h1, h2]
  exact s2gT_inv (s2RegEps_pos J hu hA) (s2RegEps_spec J hu hA i) _ a c

theorem s2RegG_inv' (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a c : Fin (Module.finrank ℝ E2)) : ∀ᵐ x ∂cyl,
    ∑ l, ((if a = l then (1 : ℝ) else 0) + H.val (s2RegGI J hu hA G δ h0 hmono m v i a l) x) *
      ((if l = c then (1 : ℝ) else 0) + H.val (s2RegG J hu hA G δ h0 hmono m v i l c) x) =
        if a = c then 1 else 0 := by
  filter_upwards [ae_all_iff.2 fun l => coeFn_s2RegGI J hu hA G δ h0 hmono m v i a l,
    ae_all_iff.2 fun l => coeFn_s2RegG J hu hA G δ h0 hmono m v i l c] with x h1 h2
  simp only [h1, h2]
  exact s2gT_inv' (s2RegEps_pos J hu hA) (s2RegEps_spec J hu hA i) _ a c

end H

end S2J

end S2DegLin

end GWMemoir
