import GWMemoir.S2MapDisc
import GWMemoir.NcAnyBlock
import GWMemoir.CokernelSphere

/-!
# The coefficients of the section at `u = id` on `S²`, as smooth functions of several variables

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and §4.3:
on `sphere3`, `Q = S²` with the radial local addition and an almost complex structure `J`, at the
centre `u = id`, the section `f_u(η)` read in a disc chart (`GWMemoir.s2_formDiscRep_eq`) is

  `β(p) e_k*(Γ̃(x, c)⁻¹ ½ (DW + J̃(W) DW j̃(x)) e_d)`,
  `DW = D₁ s2E (x, c) + D₂ s2E (x, c) ∘ Dc̃(x)`,

`x = place p`, `c = c̃(x)`.  It is affine in `Dc̃(x)`:

  `Γ̃⁻¹ ½ (DW + J̃ DW j̃) = s2Pm (x, c) + s2Qm (x, c) (Dc̃(x))`  (`s2_form_decomp`),

and `Dc̃(x) = ∑_{d', l} (ε⁻¹ ∂_{d'} c_l) · s2Bm d' l` (`s2Bm` the elementary matrices).  The matrix
entries of `s2Pm` and of `s2Qm (s2Bm d' l)` are smooth near `place(KP) × {‖c‖ ≤ ε₀}`; cut off in
the point and in `c` they become smooth functions of the `2 + 2` variables `(p, c)` vanishing at
`0` (`s2gP`, `s2gQ`), the shape asked by the composition `NcAny.compHVP`.

* `s2Pm`, `s2Qm`, **`s2_form_decomp`**, `s2Bm`, `s2_fderiv_decomp`;
* `contDiffOn_s2Pm`, `contDiffOn_s2Qm`: smooth where the transport is invertible;
* `s2bump`: a cut-off in `c`, `1` for `‖c‖ ≤ ε₀/2`, `0` for `‖c‖² ≥ ε₀²/2`;
* **`contDiff_s2gP`**, **`contDiff_s2gQ`**, `s2gP_zero`, `s2gQ_zero`, `s2gP_eq`, `s2gQ_eq`;
* `s2aPt`, `toHK`: the point coordinates `χ · p_m`, smooth functions supported in `KP`, and smooth
  functions supported in `KP` as elements of `H^{k,δ}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The decomposition of the form in a chart -/

section Decomp

variable (J : AlmostComplexStructure E2 S2) (z : S2)

/-- The part of the form in the chart that does not involve `Dc̃`:
`Γ̃⁻¹ ½ (D₁ + J̃(E) D₁ j̃)`. -/
def s2Pm (xc : E2 × E2) : E2 →L[ℝ] E2 :=
  Ring.inverse (s2Gam J z xc) ∘L ((1 / 2 : ℝ) • (s2D1 z xc +
    (s2J J z (s2E z xc)) ∘L (s2D1 z xc) ∘L s2J jStd z xc.1))

/-- The part of the form in the chart that is linear in `L = Dc̃`:
`Γ̃⁻¹ ½ (D₂ L + J̃(E) D₂ L j̃)`. -/
def s2Qm (xc : E2 × E2) (L : E2 →L[ℝ] E2) : E2 →L[ℝ] E2 :=
  Ring.inverse (s2Gam J z xc) ∘L ((1 / 2 : ℝ) • ((s2D2 z xc).comp L +
    (s2J J z (s2E z xc)) ∘L ((s2D2 z xc).comp L) ∘L s2J jStd z xc.1))

lemma s2Qm_add (xc : E2 × E2) (L L' : E2 →L[ℝ] E2) :
    s2Qm J z xc (L + L') = s2Qm J z xc L + s2Qm J z xc L' := by
  ext1 v
  simp only [s2Qm, ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, smul_add, map_smul]
  abel

lemma s2Qm_smul (xc : E2 × E2) (a : ℝ) (L : E2 →L[ℝ] E2) :
    s2Qm J z xc (a • L) = a • s2Qm J z xc L := by
  ext1 v
  simp only [s2Qm, ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, map_add, smul_add, map_smul]
  rw [smul_comm a (1 / 2 : ℝ), smul_comm a (1 / 2 : ℝ)]

lemma s2Qm_sum {κ : Type} (s : Finset κ) (xc : E2 × E2) (a : κ → ℝ)
    (L : κ → E2 →L[ℝ] E2) :
    s2Qm J z xc (∑ t ∈ s, a t • L t) = ∑ t ∈ s, a t • s2Qm J z xc (L t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := s2Qm_smul J z xc 0 0
    rwa [zero_smul, zero_smul] at h
  | insert a' s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, s2Qm_add, s2Qm_smul, ih]

/-- **The form in the chart is affine in `Dc̃`.** -/
theorem s2_form_decomp (xc : E2 × E2) (L : E2 →L[ℝ] E2) :
    Ring.inverse (s2Gam J z xc) ∘L ((1 / 2 : ℝ) • ((s2D1 z xc + (s2D2 z xc).comp L) +
      (s2J J z (s2E z xc)) ∘L (s2D1 z xc + (s2D2 z xc).comp L) ∘L s2J jStd z xc.1)) =
      s2Pm J z xc + s2Qm J z xc L := by
  ext1 v
  simp only [s2Pm, s2Qm, ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.add_apply,
    map_add, smul_add]
  abel

lemma s2_form_decomp_xc (x c : E2) (L : E2 →L[ℝ] E2) :
    Ring.inverse (s2Gam J z (x, c)) ∘L ((1 / 2 : ℝ) • ((s2D1 z (x, c) + (s2D2 z (x, c)).comp L) +
      (s2J J z (s2E z (x, c))) ∘L (s2D1 z (x, c) + (s2D2 z (x, c)).comp L) ∘L s2J jStd z x)) =
      s2Pm J z (x, c) + s2Qm J z (x, c) L := by
  ext1 v
  simp only [s2Pm, s2Qm, ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.add_apply,
    map_add, smul_add]
  abel

/-- The elementary matrix `w ↦ w_{d'} b_l`. -/
def s2Bm (d' : Fin 2) (l : Fin (Module.finrank ℝ E2)) : E2 →L[ℝ] E2 :=
  (EuclideanSpace.proj d' : E2 →L[ℝ] ℝ).smulRight (Module.finBasis ℝ E2 l)

/-- A linear map of `ℝ²` from its values on the unit vectors. -/
lemma s2_fderiv_decomp (L : E2 →L[ℝ] E2) (a : Fin 2 → Fin (Module.finrank ℝ E2) → ℝ)
    (h : ∀ d', L (EuclideanSpace.single d' 1) = ∑ l, a d' l • Module.finBasis ℝ E2 l) :
    L = ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), a t.1 t.2 • s2Bm t.1 t.2 := by
  ext1 w
  have hw : w = ∑ d', w d' • EuclideanSpace.single d' (1 : ℝ) := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_two]
  conv_lhs => rw [hw]
  rw [map_sum, _root_.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d' _ => ?_
  rw [map_smul, h d', Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [_root_.smul_apply, s2Bm, ContinuousLinearMap.smulRight_apply, smul_smul]
  rw [mul_comm]
  rfl

/-! ### Smoothness where the transport is invertible -/

/-- The open set where the local addition stays in the chart and the transport is invertible. -/
def s2Good (z : S2) : Set (E2 × E2) := s2Dom z ∩ s2Gam J z ⁻¹' {L | IsUnit L}

variable {J z}

lemma isOpen_s2Good : IsOpen (s2Good J z) :=
  (contDiffOn_s2Gam J z).continuousOn.isOpen_inter_preimage (isOpen_s2Dom z) Units.isOpen

variable (J z)

lemma contDiffOn_s2GamInv :
    ContDiffOn ℝ ∞ (fun xc => Ring.inverse (s2Gam J z xc)) (s2Good J z) := by
  intro xc hxc
  have h1 : ContDiffAt ℝ ∞ (s2Gam J z) xc :=
    (contDiffOn_s2Gam J z).contDiffAt ((isOpen_s2Dom z).mem_nhds hxc.1)
  have hu : IsUnit (s2Gam J z xc) := hxc.2
  have h2 : ContDiffAt ℝ ∞ Ring.inverse (s2Gam J z xc) := by
    have := contDiffAt_ringInverse ℝ (n := ∞) hu.unit
    rwa [hu.unit_spec] at this
  exact (h2.comp xc h1).contDiffWithinAt

lemma contDiffOn_s2JE : ContDiffOn ℝ ∞ (fun xc => s2J J z (s2E z xc)) (s2Dom z) :=
  (contDiff_s2J J z).comp_contDiffOn (contDiffOn_s2E z)

lemma contDiff_s2jfst : ContDiff ℝ ∞ (fun xc : E2 × E2 => s2J jStd z xc.1) :=
  (contDiff_s2J jStd z).comp contDiff_fst

lemma s2Good_sub : s2Good J z ⊆ s2Dom z := inter_subset_left

theorem contDiffOn_s2Pm : ContDiffOn ℝ ∞ (s2Pm J z) (s2Good J z) := by
  have hD1 := (contDiffOn_s2D1 z).mono (s2Good_sub J z)
  have hJE := (contDiffOn_s2JE J z).mono (s2Good_sub J z)
  exact (contDiffOn_s2GamInv J z).clm_comp ((hD1.add ((hJE.clm_comp hD1).clm_comp
    (contDiff_s2jfst z).contDiffOn)).const_smul _)

theorem contDiffOn_s2Qm (L : E2 →L[ℝ] E2) :
    ContDiffOn ℝ ∞ (fun xc => s2Qm J z xc L) (s2Good J z) := by
  have hD2 := ((contDiffOn_s2D2 z).mono (s2Good_sub J z)).clm_comp
    (contDiffOn_const (c := L))
  have hJE := (contDiffOn_s2JE J z).mono (s2Good_sub J z)
  exact (contDiffOn_s2GamInv J z).clm_comp ((hD2.add ((hJE.clm_comp hD2).clm_comp
    (contDiff_s2jfst z).contDiffOn)).const_smul _)

end Decomp

/-! ## 2. Cut-offs -/

section Cut

/-- A cut-off in `c`: `1` for `‖c‖ ≤ ε₀/2`, `0` for `‖c‖² ≥ ε₀²/2`. -/
def s2bump (ε₀ : ℝ) (c : E2) : ℝ := Real.smoothTransition (2 - 4 / ε₀ ^ 2 * ‖c‖ ^ 2)

lemma contDiff_s2bump (ε₀ : ℝ) : ContDiff ℝ ∞ (s2bump ε₀) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

lemma s2bump_eq_one {ε₀ : ℝ} (hε₀ : 0 < ε₀) {c : E2} (hc : ‖c‖ ≤ ε₀ / 2) : s2bump ε₀ c = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : ‖c‖ ^ 2 ≤ (ε₀ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
  have h2 : 4 / ε₀ ^ 2 * ‖c‖ ^ 2 ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith
  linarith

lemma s2bump_eq_zero {ε₀ : ℝ} (hε₀ : 0 < ε₀) {c : E2} (hc : ε₀ ^ 2 / 2 ≤ ‖c‖ ^ 2) :
    s2bump ε₀ c = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h2 : 2 ≤ 4 / ε₀ ^ 2 * ‖c‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

lemma chiP_zero : chiP (0 : ℝ × ℝ) = 0 :=
  Real.smoothTransition.zero_of_nonpos (by norm_num)

lemma chiP_eq_zero {p : ℝ × ℝ} (hp : p ∉ KP) : chiP p = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_chiP h)

/-- The point of the strip in a tuple `(p, c)`. -/
def s2pt (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ × ℝ := (y (Sum.inl 0), y (Sum.inl 1))

/-- The vector of `ℝ²` in a tuple `(p, c)`. -/
def s2cv (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : E2 := ncAny_vec (y ∘ Sum.inr)

lemma contDiff_s2pt : ContDiff ℝ ∞ s2pt :=
  (contDiff_apply ℝ ℝ (Sum.inl 0)).prodMk (contDiff_apply ℝ ℝ (Sum.inl 1))

lemma contDiff_s2cv : ContDiff ℝ ∞ s2cv :=
  contDiff_ncAny_vec.comp (contDiff_pi.2 fun l => contDiff_apply ℝ ℝ (Sum.inr l))

lemma s2pt_zero : s2pt 0 = 0 := rfl

lemma s2cv_elim (a : Fin 2 → ℝ) (c : Fin (Module.finrank ℝ E2) → ℝ) :
    s2cv (Sum.elim a c) = ncAny_vec c := rfl

lemma s2pt_elim (a : Fin 2 → ℝ) (c : Fin (Module.finrank ℝ E2) → ℝ) :
    s2pt (Sum.elim a c) = (a 0, a 1) := rfl

end Cut

/-! ## 3. The coefficient functions -/

section Coef

variable (J : AlmostComplexStructure E2 S2) (z : S2) (ε ε₀ : ℝ)

/-- The map `(p, c) ↦ (place p, c)`. -/
def s2xc (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : E2 × E2 :=
  (sphere3.place z ε (s2pt y), s2cv y)

lemma contDiff_s2xc : ContDiff ℝ ∞ (s2xc z ε) :=
  ((contDiff_place (X := sphere3) z ε).comp contDiff_s2pt).prodMk contDiff_s2cv

/-- The cut-off `χ(p) · bump(c)`. -/
def s2cut (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  chiP (s2pt y) * s2bump ε₀ (s2cv y)

lemma contDiff_s2cut : ContDiff ℝ ∞ (s2cut ε₀) :=
  (contDiff_chiP.comp contDiff_s2pt).mul ((contDiff_s2bump ε₀).comp contDiff_s2cv)

/-- **The coefficient of `β` in the block `(k, d)`**:
`χ(p) bump(c) e_k*(s2Pm (place p, c) e_d)`. -/
def s2gP (k : Fin (Module.finrank ℝ E2)) (d : Fin 2)
    (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  s2cut ε₀ y * crd k (s2Pm J z (s2xc z ε y) (EuclideanSpace.single d 1))

/-- **The coefficient of `ε⁻¹ β ∂_{d'} c_l` in the block `(k, d)`**:
`χ(p) bump(c) e_k*(s2Qm (place p, c) (s2Bm d' l) e_d)`. -/
def s2gQ (k : Fin (Module.finrank ℝ E2)) (d d' : Fin 2) (l : Fin (Module.finrank ℝ E2))
    (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) : ℝ :=
  s2cut ε₀ y * crd k (s2Qm J z (s2xc z ε y) (s2Bm d' l) (EuclideanSpace.single d 1))

lemma s2gP_zero (k d) : s2gP J z ε ε₀ k d 0 = 0 := by
  simp only [s2gP, s2cut, s2pt_zero, chiP_zero, zero_mul]

lemma s2gQ_zero (k d d' l) : s2gQ J z ε ε₀ k d d' l 0 = 0 := by
  simp only [s2gQ, s2cut, s2pt_zero, chiP_zero, zero_mul]

/-- A smooth cut-off vanishing off a closed set times a function smooth on an open neighbourhood
of it is smooth. -/
lemma s2_contDiff_mul_of_closed {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {c f : Y → ℝ} {K U : Set Y} (hc : ContDiff ℝ ∞ c) (hcK : ∀ y ∉ K, c y = 0) (hK : IsClosed K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ fun y => c y * f y := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ U
  · exact hc.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hy))
  · have hyK : y ∉ K := fun h => hy (hKU h)
    have hev : (fun _ => (0 : ℝ)) =ᶠ[𝓝 y] fun y => c y * f y := by
      filter_upwards [hK.isOpen_compl.mem_nhds hyK] with y' hy'
      rw [hcK y' hy', zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev.symm

variable {J z ε ε₀}

/-- The support of the cut-off lies where the chart reading is defined. -/
lemma s2cut_support (hε₀ : 0 < ε₀)
    (hW : ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε₀ → (sphere3.place z ε p, c) ∈ s2Good J z) :
    ∃ K : Set (Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ), IsClosed K ∧
      (∀ y ∉ K, s2cut ε₀ y = 0) ∧ K ⊆ s2xc z ε ⁻¹' s2Good J z := by
  refine ⟨s2pt ⁻¹' KP ∩ {y | ‖s2cv y‖ ^ 2 ≤ ε₀ ^ 2 / 2},
    (isClosed_KP.preimage contDiff_s2pt.continuous).inter
      (isClosed_le (contDiff_s2cv.continuous.norm.pow 2) continuous_const), fun y hy => ?_,
    fun y hy => hW _ hy.1 _ ?_⟩
  · simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, not_and_or, not_le] at hy
    rcases hy with h | h
    · rw [s2cut, chiP_eq_zero h, zero_mul]
    · rw [s2cut, s2bump_eq_zero hε₀ h.le, mul_zero]
  · have h1 : ‖s2cv y‖ ^ 2 ≤ ε₀ ^ 2 := hy.2.trans (by nlinarith)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hε₀.le (by norm_num)).1 h1

variable (J z ε ε₀)

theorem contDiff_s2gP (hε₀ : 0 < ε₀)
    (hW : ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε₀ → (sphere3.place z ε p, c) ∈ s2Good J z) (k d) :
    ContDiff ℝ ∞ (s2gP J z ε ε₀ k d) := by
  obtain ⟨K, hK, hcK, hKU⟩ := s2cut_support hε₀ hW
  refine s2_contDiff_mul_of_closed (contDiff_s2cut ε₀) hcK hK
    (isOpen_s2Good.preimage (contDiff_s2xc z ε).continuous) hKU ?_
  exact (crdL k).contDiff.comp_contDiffOn (((contDiffOn_s2Pm J z).comp
    (contDiff_s2xc z ε).contDiffOn fun y hy => hy).clm_apply contDiffOn_const)

theorem contDiff_s2gQ (hε₀ : 0 < ε₀)
    (hW : ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε₀ → (sphere3.place z ε p, c) ∈ s2Good J z) (k d d' l) :
    ContDiff ℝ ∞ (s2gQ J z ε ε₀ k d d' l) := by
  obtain ⟨K, hK, hcK, hKU⟩ := s2cut_support hε₀ hW
  refine s2_contDiff_mul_of_closed (contDiff_s2cut ε₀) hcK hK
    (isOpen_s2Good.preimage (contDiff_s2xc z ε).continuous) hKU ?_
  exact (crdL k).contDiff.comp_contDiffOn (((contDiffOn_s2Qm J z (s2Bm d' l)).comp
    (contDiff_s2xc z ε).contDiffOn fun y hy => hy).clm_apply contDiffOn_const)

variable {J z ε ε₀}

lemma s2cut_eq_one (hε₀ : 0 < ε₀) {y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ}
    (hp : s2pt y ∈ closedDisc) (hc : ‖s2cv y‖ ≤ ε₀ / 2) : s2cut ε₀ y = 1 := by
  rw [s2cut, chiP_eq_one hp, s2bump_eq_one hε₀ hc, one_mul]

lemma s2gP_eq (hε₀ : 0 < ε₀) {y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ}
    (hp : s2pt y ∈ closedDisc) (hc : ‖s2cv y‖ ≤ ε₀ / 2) (k d) :
    s2gP J z ε ε₀ k d y = crd k (s2Pm J z (s2xc z ε y) (EuclideanSpace.single d 1)) := by
  rw [s2gP, s2cut_eq_one hε₀ hp hc, one_mul]

lemma s2gQ_eq (hε₀ : 0 < ε₀) {y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ}
    (hp : s2pt y ∈ closedDisc) (hc : ‖s2cv y‖ ≤ ε₀ / 2) (k d d' l) :
    s2gQ J z ε ε₀ k d d' l y =
      crd k (s2Qm J z (s2xc z ε y) (s2Bm d' l) (EuclideanSpace.single d 1)) := by
  rw [s2gQ, s2cut_eq_one hε₀ hp hc, one_mul]

end Coef

/-! ## 4. The point coordinates as elements of `H^{k,δ}` -/

section Point

/-- The coordinate `m` of the point of the strip, cut off: `χ(p) · p_m`. -/
def s2aPt (m : Fin 2) (p : ℝ × ℝ) : ℝ := chiP p * (if m = 0 then p.1 else p.2)

lemma contDiff_s2aPt (m : Fin 2) : ContDiff ℝ ∞ (s2aPt m) := by
  unfold s2aPt
  by_cases hm : m = 0
  · simp only [hm, if_true]; exact contDiff_chiP.mul contDiff_fst
  · simp only [hm, if_false]; exact contDiff_chiP.mul contDiff_snd

lemma tsupport_s2aPt (m : Fin 2) : tsupport (s2aPt m) ⊆ KP :=
  tsupport_mul_subset_left.trans tsupport_chiP

lemma s2pt_aPt {p : ℝ × ℝ} (hp : p ∈ closedDisc) (c : Fin (Module.finrank ℝ E2) → ℝ) :
    s2pt (Sum.elim (fun m => s2aPt m p) c) = p := by
  rw [s2pt_elim]
  simp only [s2aPt, chiP_eq_one hp, one_mul, if_true]
  rfl

variable {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hFK : tsupport F ⊆ KP)

include hFK in
lemma hasCompactSupport_of_KP : HasCompactSupport F :=
  isCompact_KP.of_isClosed_subset (isClosed_tsupport F) hFK

include hF hFK in
lemma memLp_of_KP : MemLp F 2 cyl :=
  hF.continuous.memLp_of_hasCompactSupport (hasCompactSupport_of_KP hFK)

include hF hFK in
lemma memH_of_KP (m : ℕ) (δ : ℝ) {hδ : 0 ≤ δ} :
    (memLp_of_KP hF hFK).toLp F ∈ Hsub m hδ := fun a b _ =>
  ⟨pD a b F, (ChartChange.hasWeakDeriv_of_supp isCompact_KP KP_sub hF hFK a b)
    |>.congr_ae (memLp_of_KP hF hFK).coeFn_toLp.symm (ae_eq_refl _),
    ((continuous_wt δ).mul (contDiff_pD hF a b).continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.mul_left (isCompact_KP.of_isClosed_subset (isClosed_tsupport _)
        ((tsupport_pD_subset F a b).trans hFK)))⟩

/-- A smooth function supported in `KP`, as an element of `H^{m,δ}`. -/
def toHK (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : H m hδ :=
  (⟨(memLp_of_KP hF hFK).toLp F, memH_of_KP hF hFK m δ⟩ : Hsub m hδ)

lemma val_toHK (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (H.val (toHK hF hFK m hδ) : ℝ × ℝ → ℝ) =ᵐ[cyl] F :=
  (memLp_of_KP hF hFK).coeFn_toLp

end Point

end GWMemoir
