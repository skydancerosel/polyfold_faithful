import GWMemoir.P1Hs10
import GWMemoir.P1BunV1
import GWMemoir.P1Ori42
import GWMemoir.S2DegRegMain

/-!
# The frame `Γ⁻¹ D ex` for sections of every size

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102), for
the section `p1hsF` of `GWMemoir.P1Hs10` at a smooth centre `u` on `sphere3`, `J = j`, with no
condition on the size of `η`.

In the chart at the centre of a disc the first-order part of `Γ(ex(u, η), u)⁻¹ ∂̄ ex(u, η)` is
`C̃ ∂_s + R C̃ ∂_t` with `C̃ = Γ̃⁻¹ D₂ ẽx`.  The matrix `C̃(p, c)` is invertible for every `c`
(`p1hs_isUnit_Ct`), and `C̃(p, 0) = 1`.  So `1 + T(p, c) = C̃(p, χ(p, c) c)`, with a cut-off `χ`,
is a smooth function on `ℝ⁴` with invertible values which is `C̃` where `χ = 1`.

* `p1hs_dex_inj`, `p1hs_isUnit_Cg`, **`p1hs_isUnit_Ct`**;
* `p1hsTm`, `p1hsNm`: `T` and `N = (1 + T)⁻¹ - 1`; `p1hsgT`, `p1hsgN`: their entries, with
  `p1hsgT_inv`, `p1hsgT_eq`;
* `p1hsRG`, `p1hsRGI`: these coefficients along a section, in `H^{(2+m)+1,0}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2DegLin

/-! ## 1. The frame is invertible -/

/-- **`D ex_q(v)` is injective for every `v`.** -/
theorem p1hs_dex_inj (q : S2) (v : E2) : Injective (ncM_localAddition.dex q v) := by
  set G : E3 → E3 := fun W => (inner ℝ (q : E3) W)⁻¹ • W - (q : E3) with hG
  have hin : inner ℝ (q : E3) ((ncM_ex ⟨q, v⟩ : S2) : E3) ≠ 0 :=
    (show 0 < inner ℝ (q : E3) ((ncM_ex ⟨q, v⟩ : S2) : E3) from ncM_ex_mem_hemi q v).ne'
  have hGd : DifferentiableAt ℝ G ((ncM_ex ⟨q, v⟩ : S2) : E3) :=
    (((differentiableAt_const _).inner ℝ differentiableAt_id).inv hin |>.smul
      differentiableAt_id).sub_const _
  have h1 : (fun w : E2 => G ((ncM_localAddition.ex ⟨q, w⟩ : S2) : E3)) = incD q := by
    funext w
    have h := incD_exInv q (ncM_ex ⟨q, w⟩) (ncM_ex_mem_hemi q w)
    rw [ncM_exInv_ex] at h
    exact h.symm
  have h2 : HasFDerivAt (fun w : E2 => G ((ncM_localAddition.ex ⟨q, w⟩ : S2) : E3))
      ((fderiv ℝ G ((ncM_ex ⟨q, v⟩ : S2) : E3)).comp
        ((incD (ncM_ex ⟨q, v⟩)).comp (ncM_localAddition.dex q v))) v :=
    HasFDerivAt.comp (g := G) (f := p1olX q) v hGd.hasFDerivAt (p1olX_deriv q v)
  rw [h1] at h2
  have h3 := (incD q).hasFDerivAt.unique h2
  intro a b hab
  refine p1ol_incD_inj q ?_
  rw [h3]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hab]

/-- `C(q) = Γ⁻¹ D ex` is invertible for every value of the section. -/
theorem p1hs_isUnit_Cg (η : Section E2 sphere3) (q : S2) : IsUnit (GWMemoir.s2Cg jStd η q) := by
  have hi : Injective (GWMemoir.s2Cg jStd η q) := by
    intro a b hab
    have h := Ring.mul_inverse_cancel _ (p1bvg_isUnit_transport q (η q))
    have k : ∀ v, ncM_localAddition.transport jStd q (η q) (GWMemoir.s2Cg jStd η q v) =
        ncM_localAddition.dex q (η q) v := fun v =>
      congrArg (fun T : E2 →L[ℝ] E2 => T (ncM_localAddition.dex q (η q) v)) h
    refine p1hs_dex_inj q (η q) ?_
    rw [← k, hab, k]
  have hs : Surjective (GWMemoir.s2Cg jStd η q) := LinearMap.surjective_of_injective
    (f := (GWMemoir.s2Cg jStd η q : E2 →ₗ[ℝ] E2)) hi
  exact ⟨ContinuousLinearEquiv.toUnit (ContinuousLinearEquiv.ofBijective (GWMemoir.s2Cg jStd η q)
    (LinearMap.ker_eq_bot.2 hi) (LinearMap.range_eq_top.2 hs)), rfl⟩

/-- **`C̃` is invertible wherever it is defined.** -/
theorem p1hs_isUnit_Ct {u : sphere3.S → S2} {z : S2} {xc : E2 × E2} (h : xc ∈ s2Good jStd u z) :
    IsUnit (s2Ct u z xc) := by
  obtain ⟨x, c⟩ := xc
  have hY := s2Good_Y h
  set w := u z
  set x' := s2U u z x
  set q := (extChartAt 𝓘(ℝ, E2) w).symm x' with hq
  have hqs : q ∈ (extChartAt 𝓘(ℝ, E2) w).source := s2_symm_mem_source w x'
  set UT := s2TccUnit w q hqs
  set η : Section E2 sphere3 := fun _ => tangentCoordChange 𝓘(ℝ, E2) w q q c with hη
  have hc : GWMemoir.s2C w η x' = c := by
    change tangentCoordChange 𝓘(ℝ, E2) q w q (tangentCoordChange 𝓘(ℝ, E2) w q q c) = c
    exact congrArg (fun T : E2 →L[ℝ] E2 => T c) UT.mul_inv
  have hdom : (x', GWMemoir.s2C w η x') ∈ s2Dom w := by rw [hc]; exact hY.1
  have h1 := GWMemoir.s2CT_eq jStd w η hdom
  have h2 : GWMemoir.s2CT jStd w η x' = s2Ct u z (x, c) := by
    unfold GWMemoir.s2CT
    rw [hc]; rfl
  have h3 : s2Ct u z (x, c) = (UT : E2 →L[ℝ] E2) * GWMemoir.s2Cg jStd η q *
      ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ)) := by
    rw [← h2, h1]; rfl
  rw [h3]
  exact ((Units.isUnit _).mul (p1hs_isUnit_Cg η q)).mul (Units.isUnit _)

/-! ## 2. The matrices `T` and `N` -/

section Mat

variable (u : sphere3.S → S2) (z : S2) (ε r : ℝ)

/-- The point `(place p, χ(p, c) c)`. -/
def p1hsXc (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : E2 × E2 :=
  (sphere3.place z ε (s2pt y), s2cut r y • s2cv y)

open Classical in
/-- `T(p, c) = C̃(place p, χ(p, c) c) - 1`. -/
def p1hsTm (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : E2 →L[ℝ] E2 :=
  if s2pt y ∈ KP then s2Ct u z (p1hsXc z ε r y) - 1 else 0

/-- `N = (1 + T)⁻¹ − 1`. -/
def p1hsNm (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : E2 →L[ℝ] E2 :=
  Ring.inverse (1 + p1hsTm u z ε r y) - 1

variable {u z ε r}

lemma contDiff_p1hsXc : ContDiff ℝ ∞ (p1hsXc z ε r) :=
  ((contDiff_place (X := sphere3) z ε).comp contDiff_s2pt).prodMk
    ((contDiff_s2cut r).smul contDiff_s2cv)

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (he : 0 < r)
  (hW : ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ r → (sphere3.place z ε p, c) ∈ s2Good jStd u z)

lemma p1hs_Ct_zero (x : E2) : s2Ct u z (x, 0) = 1 := GWMemoir.s2Ct_zero (u z) _

include he hW in
lemma p1hsXc_good {y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ} (hy : s2pt y ∈ KP) :
    p1hsXc z ε r y ∈ s2Good jStd u z := by
  refine hW _ hy _ ?_
  by_cases h : s2cut r y = 0
  · rw [h, zero_smul, norm_zero]; exact he.le
  · rw [norm_smul, Real.norm_of_nonneg (s2cut_nonneg y)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (s2cut_le_one y)).trans (s2cut_ne_zero he h).2

include hu he hW in
theorem contDiff_p1hsTm : ContDiff ℝ ∞ (p1hsTm u z ε r) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : s2pt y ∈ KP
  · have hO : IsOpen (p1hsXc z ε r ⁻¹' s2Good jStd u z) :=
      (isOpen_s2Good hu).preimage contDiff_p1hsXc.continuous
    have h1 : ContDiffAt ℝ ∞ (fun y => s2Ct u z (p1hsXc z ε r y) - 1) y :=
      (((contDiffOn_s2Ct hu).contDiffAt ((isOpen_s2Good hu).mem_nhds
        (p1hsXc_good he hW hy))).comp y contDiff_p1hsXc.contDiffAt).sub contDiffAt_const
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y' => ?_)
    by_cases h' : s2pt y' ∈ KP
    · exact if_pos h'
    · have h0 : s2cut r y' = 0 := by_contra fun h => h' (s2cut_ne_zero he h).1
      have e1 : p1hsXc z ε r y' = (sphere3.place z ε (s2pt y'), 0) := by
        unfold p1hsXc; rw [h0, zero_smul]
      change p1hsTm u z ε r y' = s2Ct u z (p1hsXc z ε r y') - 1
      rw [p1hsTm, if_neg h', e1, p1hs_Ct_zero, sub_self]
  · have hO : IsOpen (s2pt ⁻¹' KPᶜ) := isClosed_KP.isOpen_compl.preimage contDiff_s2pt.continuous
    refine (contDiffAt_const (c := (0 : E2 →L[ℝ] E2))).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hy] with y' hy'
    exact if_neg hy'

include he hW in
lemma isUnit_p1hsTm (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) :
    IsUnit (1 + p1hsTm u z ε r y) := by
  by_cases hy : s2pt y ∈ KP
  · rw [p1hsTm, if_pos hy, add_sub_cancel]
    exact p1hs_isUnit_Ct (p1hsXc_good he hW hy)
  · rw [p1hsTm, if_neg hy, add_zero]; exact isUnit_one

include hu he hW in
theorem contDiff_p1hsNm : ContDiff ℝ ∞ (p1hsNm u z ε r) := by
  refine ContDiff.sub (contDiff_iff_contDiffAt.2 fun y => ?_) contDiff_const
  have hU := isUnit_p1hsTm he hW y
  have h1 := contDiffAt_ringInverse ℝ (n := ∞) hU.unit
  rw [hU.unit_spec] at h1
  exact h1.comp y (contDiff_const.add (contDiff_p1hsTm hu he hW)).contDiffAt

lemma p1hsTm_zero : p1hsTm u z ε r 0 = 0 := by
  by_cases hy : s2pt (0 : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) ∈ KP
  · have h0 : s2cv (0 : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) = 0 := by
      simp [s2cv, ncAny_vec]
    have e1 : p1hsXc z ε r 0 = (sphere3.place z ε (s2pt 0), 0) := by
      unfold p1hsXc; rw [h0, smul_zero]
    rw [p1hsTm, if_pos hy, e1, p1hs_Ct_zero, sub_self]
  · exact if_neg hy

lemma p1hsNm_zero : p1hsNm u z ε r 0 = 0 := by
  rw [p1hsNm, p1hsTm_zero, add_zero, Ring.inverse_one, sub_self]

variable (u z ε r)

/-- The entry `(a, l)` of `T`. -/
def p1hsgT (a l : Fin (Module.finrank ℝ E2)) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  crd a (p1hsTm u z ε r y (Module.finBasis ℝ E2 l))

/-- The entry `(a, l)` of `N`. -/
def p1hsgN (a l : Fin (Module.finrank ℝ E2)) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  crd a (p1hsNm u z ε r y (Module.finBasis ℝ E2 l))

variable {u z ε r}

include hu he hW in
lemma contDiff_p1hsgT (a l : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1hsgT u z ε r a l) :=
  (crdL a).contDiff.comp ((contDiff_p1hsTm hu he hW).clm_apply contDiff_const)

include hu he hW in
lemma contDiff_p1hsgN (a l : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1hsgN u z ε r a l) :=
  (crdL a).contDiff.comp ((contDiff_p1hsNm hu he hW).clm_apply contDiff_const)

lemma p1hsgT_zero (a l : Fin (Module.finrank ℝ E2)) : p1hsgT u z ε r a l 0 = 0 := by
  rw [p1hsgT, p1hsTm_zero, zero_apply, map_zero]

lemma p1hsgN_zero (a l : Fin (Module.finrank ℝ E2)) : p1hsgN u z ε r a l 0 = 0 := by
  rw [p1hsgN, p1hsNm_zero, zero_apply, map_zero]

include he hW in
/-- **`(1 + T)(1 + N) = 1`** entrywise. -/
theorem p1hsgT_inv (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) (a c : Fin (Module.finrank ℝ E2)) :
    ∑ l, ((if a = l then (1 : ℝ) else 0) + p1hsgT u z ε r a l y) *
      ((if l = c then (1 : ℝ) else 0) + p1hsgN u z ε r l c y) = if a = c then 1 else 0 := by
  have hU := isUnit_p1hsTm he hW y
  have e : (1 : E2 →L[ℝ] E2) + p1hsNm u z ε r y = Ring.inverse (1 + p1hsTm u z ε r y) := by
    rw [p1hsNm]; abel
  simp only [p1hsgT, p1hsgN, ← s2_Jc_one_add, e]
  rw [← NcJData.ncJ_Jc_comp]
  change Jc ((1 + p1hsTm u z ε r y) * Ring.inverse (1 + p1hsTm u z ε r y)) a c = _
  rw [Ring.mul_inverse_cancel _ hU, ← NcJData.ncJ_Jc_id (E := E2) a c]
  rfl

include he hW in
/-- **`(1 + N)(1 + T) = 1`** entrywise. -/
theorem p1hsgT_inv' (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) (a c : Fin (Module.finrank ℝ E2)) :
    ∑ l, ((if a = l then (1 : ℝ) else 0) + p1hsgN u z ε r a l y) *
      ((if l = c then (1 : ℝ) else 0) + p1hsgT u z ε r l c y) = if a = c then 1 else 0 := by
  have hU := isUnit_p1hsTm he hW y
  have e : (1 : E2 →L[ℝ] E2) + p1hsNm u z ε r y = Ring.inverse (1 + p1hsTm u z ε r y) := by
    rw [p1hsNm]; abel
  simp only [p1hsgT, p1hsgN, ← s2_Jc_one_add, e]
  rw [← NcJData.ncJ_Jc_comp]
  change Jc (Ring.inverse (1 + p1hsTm u z ε r y) * (1 + p1hsTm u z ε r y)) a c = _
  rw [Ring.inverse_mul_cancel _ hU, ← NcJData.ncJ_Jc_id (E := E2) a c]
  rfl

include he in
/-- Where `χ = 1` and `‖c‖ ≤ r/2`, `1 + T = C̃`. -/
lemma p1hsgT_eq {y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ} (hp : s2pt y ∈ closedDisc)
    (hc : ‖s2cv y‖ ≤ r / 2) (a l : Fin (Module.finrank ℝ E2)) :
    (if a = l then (1 : ℝ) else 0) + p1hsgT u z ε r a l y = Jc (s2Ct u z (s2xc z ε y)) a l := by
  have hK := closedDisc_sub_KP hp
  have e : (1 : E2 →L[ℝ] E2) + p1hsTm u z ε r y = s2Ct u z (s2xc z ε y) := by
    rw [p1hsTm, if_pos hK, p1hsXc, s2cut_eq_one he hp hc, one_smul]
    exact add_sub_cancel _ _
  rw [p1hsgT, ← s2_Jc_one_add, e]

end Mat

/-! ## 3. The coefficients in `H^{(2+m)+1,0}` -/

section H

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) {e : ℝ} (he : 0 < e)
  (hs : P1hsEps jStd u A e)
  (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The entry `T_{al}(χ p, rec_i v)` on level `m`, read in `H^{(2+m)+1,0}`. -/
def p1hsRG (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E2)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono m) (by omega) (Neck.δ_nonneg δ h0 hmono m)
    (NcAny.compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
      (contDiff_p1hsgT hu he (hs i) a l) (p1hsgT_zero a l)
      (s2aT δ h0 hmono m) (s2recT hu hA G δ h0 hmono m v i))

/-- The entry `N_{al}(χ p, rec_i v)` on level `m`, read in `H^{(2+m)+1,0}`. -/
def p1hsRGI (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E2)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono m) (by omega) (Neck.δ_nonneg δ h0 hmono m)
    (NcAny.compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
      (contDiff_p1hsgN hu he (hs i) a l) (p1hsgN_zero a l)
      (s2aT δ h0 hmono m) (s2recT hu hA G δ h0 hmono m v i))

lemma coeFn_p1hsRG (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E2)) :
    (H.val (p1hsRG hu hA he hs G δ h0 hmono m v i a l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      p1hsgT u (A.center i) (A.ε i) e a l (s2yPt hu hA G δ h0 hmono m v i x) := by
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
    (contDiff_p1hsgT hu he (hs i) a l) (p1hsgT_zero a l)
    (s2aT δ h0 hmono m) (s2recT hu hA G δ h0 hmono m v i), coeFn_s2aT δ h0 hmono m]
    with x h1 h2
  refine Eq.trans h1 ?_
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

lemma coeFn_p1hsRGI (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E2)) :
    (H.val (p1hsRGI hu hA he hs G δ h0 hmono m v i a l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      p1hsgN u (A.center i) (A.ε i) e a l (s2yPt hu hA G δ h0 hmono m v i x) := by
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
    (contDiff_p1hsgN hu he (hs i) a l) (p1hsgN_zero a l)
    (s2aT δ h0 hmono m) (s2recT hu hA G δ h0 hmono m v i), coeFn_s2aT δ h0 hmono m]
    with x h1 h2
  refine Eq.trans h1 ?_
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

theorem p1hsRG_inv (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a c : Fin (Module.finrank ℝ E2)) : ∀ᵐ x ∂cyl,
    ∑ l, ((if a = l then (1 : ℝ) else 0) + H.val (p1hsRG hu hA he hs G δ h0 hmono m v i a l) x) *
      ((if l = c then (1 : ℝ) else 0) + H.val (p1hsRGI hu hA he hs G δ h0 hmono m v i l c) x) =
        if a = c then 1 else 0 := by
  filter_upwards [ae_all_iff.2 fun l => coeFn_p1hsRG hu hA he hs G δ h0 hmono m v i a l,
    ae_all_iff.2 fun l => coeFn_p1hsRGI hu hA he hs G δ h0 hmono m v i l c] with x h1 h2
  simp only [h1, h2]
  exact p1hsgT_inv he (hs i) _ a c

theorem p1hsRG_inv' (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a c : Fin (Module.finrank ℝ E2)) : ∀ᵐ x ∂cyl,
    ∑ l, ((if a = l then (1 : ℝ) else 0) + H.val (p1hsRGI hu hA he hs G δ h0 hmono m v i a l) x) *
      ((if l = c then (1 : ℝ) else 0) + H.val (p1hsRG hu hA he hs G δ h0 hmono m v i l c) x) =
        if a = c then 1 else 0 := by
  filter_upwards [ae_all_iff.2 fun l => coeFn_p1hsRGI hu hA he hs G δ h0 hmono m v i a l,
    ae_all_iff.2 fun l => coeFn_p1hsRG hu hA he hs G δ h0 hmono m v i l c] with x h1 h2
  simp only [h1, h2]
  exact p1hsgT_inv' he (hs i) _ a c

end H

end S2DegLin

end GWMemoir
