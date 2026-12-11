import GWMemoir.P1KerCoef
import GWMemoir.P1Reg

/-!
# The kernel of `D f_id(0)` in the disc charts: the Cauchy–Riemann equation for vector fields

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.23 (1) (p. 118) at `η = 0`, for `sphere3`, `Q = S²` with the radial local addition,
`J = jStd`, at the centre `u = id`, for a section atlas `A` with discs in the charts of `S²`.

Let `v` be an element of `H^{3,δ₀}_c(S², u*TS²)` with `D f_id(0) v = 0` (`GWMemoir.s2DF`), and let
`ξ` be the continuous section represented by `v`.  In the disc block `(i, d, k)`,
`GWMemoir.coeFn_s2DF_disc` gives `D f_id(0) v` almost everywhere on the closed disc as

  `β ∑_l ∂_{c_l} P_{kd}(a, 0) rec_l v + ∑_{d', l} e_k*(½ (B + J̃ B J̃) e_d) ru_{d'l} v`.

The first sum vanishes for `J = jStd` (`GWMemoir.p1k_pG_s2gP`), and `ru_{d'l} v = β ε⁻¹ ∂_{d'} c_l`
(`GWMemoir.ruBlock_rep`), `c = c̃_i` the section read in the chart of `S²` at the disc centre
`z_i`.  With `L = D c̃_i` at `x = place_i(p)` and `J̃ = s2J jStd z_i x` this reads

  `β · e_k*(½ (L + J̃ L J̃) e_d) = 0`   almost everywhere,

and since `c̃_i` is `C¹` on the disc (`GWMemoir.p1r_contDiffAt_s2C`) it holds at every point of
`r² < 1/8`.  As `J̃² = -1`, this is `L J̃ = J̃ L`: the vector field `ξ` is holomorphic in the disc
charts.

## Main results

* `p1k_coef_sum`: the coefficient sum as one linear expression in `L`;
* **`p1k_disc_dbar_zero`**: `½ (L + J̃ L J̃) = 0` at every point of `r² < 1/8` of every disc;
* **`p1k_disc_comm`**: `L J̃ = J̃ L` there.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Linear algebra -/

/-- `L ↦ ½ (L + R L R)`. -/
def p1kT (R : E2 →L[ℝ] E2) : (E2 →L[ℝ] E2) →L[ℝ] (E2 →L[ℝ] E2) :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ +
    (ContinuousLinearMap.compL ℝ E2 E2 E2 R).comp ((ContinuousLinearMap.compL ℝ E2 E2 E2).flip R))

lemma p1kT_apply (R L : E2 →L[ℝ] E2) : p1kT R L = (1 / 2 : ℝ) • (L + R ∘L L ∘L R) := by
  simp only [p1kT, _root_.smul_apply, _root_.add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply]

/-- **The coefficient sum is linear in `L`**: if `L = ∑_t a_t B_t`, then
`∑_t e_k*(½ (B_t + R B_t R) e_d) a_t = e_k*(½ (L + R L R) e_d)`. -/
lemma p1k_coef_sum (R : E2 →L[ℝ] E2) (a : Fin 2 × Fin (Module.finrank ℝ E2) → ℝ)
    (k : Fin (Module.finrank ℝ E2)) (d : Fin 2) :
    ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), crd k (((1 / 2 : ℝ) • (s2Bm t.1 t.2 +
        R ∘L s2Bm t.1 t.2 ∘L R)) (EuclideanSpace.single d 1)) * a t =
      crd k (((1 / 2 : ℝ) • ((∑ t : Fin 2 × Fin (Module.finrank ℝ E2), a t • s2Bm t.1 t.2) +
        R ∘L (∑ t : Fin 2 × Fin (Module.finrank ℝ E2), a t • s2Bm t.1 t.2) ∘L R))
          (EuclideanSpace.single d 1)) := by
  set Φ : (E2 →L[ℝ] E2) →L[ℝ] ℝ := (crdL k).comp ((ContinuousLinearMap.apply ℝ E2
    (EuclideanSpace.single d (1 : ℝ))).comp (p1kT R))
  have hΦ : ∀ L, Φ L = crd k (((1 / 2 : ℝ) • (L + R ∘L L ∘L R)) (EuclideanSpace.single d 1)) :=
    fun L => by
      simp only [Φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, crdL_apply,
        p1kT_apply]
  rw [← hΦ, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, hΦ, smul_eq_mul, mul_comm]

/-- `½ (L + R L R) = 0` with `R² = -1` gives `L R = R L`. -/
lemma p1k_comm_of_T {R L : E2 →L[ℝ] E2} (hR : R ∘L R = -ContinuousLinearMap.id ℝ E2)
    (h : (1 / 2 : ℝ) • (L + R ∘L L ∘L R) = 0) : L ∘L R = R ∘L L := by
  have h1 : L + R ∘L L ∘L R = 0 := by
    have := congrArg (fun T => (2 : ℝ) • T) h
    simpa [smul_smul] using this
  have h2 : R ∘L (L + R ∘L L ∘L R) = 0 := by rw [h1, ContinuousLinearMap.comp_zero]
  rw [ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc, hR,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.id_comp] at h2
  ext1 w
  have := congrArg (fun T => T w) h2
  simp only [_root_.add_apply, _root_.neg_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, _root_.zero_apply] at this
  rw [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply]
  exact (add_neg_eq_zero.1 this).symm

/-- A linear map of `ℝ²` all of whose coordinates `e_k*(L e_d)` vanish is `0`. -/
lemma p1k_eq_zero_of_crd {L : E2 →L[ℝ] E2}
    (h : ∀ k d, crd k (L (EuclideanSpace.single d 1)) = 0) : L = 0 := by
  have hd : ∀ d : Fin 2, L (EuclideanSpace.single d 1) = 0 := fun d => by
    rw [← (Module.finBasis ℝ E2).sum_repr (L (EuclideanSpace.single d 1))]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := h k d
    change (Module.finBasis ℝ E2).repr _ k = 0 at this
    rw [this, zero_smul]
  ext1 w
  have hw : w = ∑ d, w d • EuclideanSpace.single d (1 : ℝ) := by
    ext j; fin_cases j <;> simp
  rw [hw, map_sum]
  simp [hd]

/-! ## 2. The kernel in the discs -/

section Disc

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `L = D c̃_i` at `x = place_i(p)`, `c̃_i` the section read in the chart at the centre `z_i`. -/
abbrev p1kL (i : Fin A.nd) (η : Section E2 sphere3) (p : ℝ × ℝ) : E2 →L[ℝ] E2 :=
  fderiv ℝ (s2C (A.center i) η) (sphere3.place (A.center i) (A.ε i) p)

/-- `J̃ = s2J jStd z_i` at `x = place_i(p)`. -/
abbrev p1kR (i : Fin A.nd) (p : ℝ × ℝ) : E2 →L[ℝ] E2 :=
  s2J jStd (A.center i) (sphere3.place (A.center i) (A.ε i) p)

include hA in
/-- `L = ∑_{d', l} ε⁻¹ ∂_{d'} c_l · B_{d'l}` on `r² < 1/8`. -/
lemma p1k_L_decomp {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ discD) :
    p1kL i η p = ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
      ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) p (dir2 t.1)) • s2Bm t.1 t.2 := by
  have hd : ∀ k, DifferentiableAt ℝ (cU A i k η) p := fun k =>
    ((exists_discC1U sphere3_chartsOnto contMDiff_ncMU hA δ h0 hmono hc hr i k).some.cU_deriv
      hp).1
  have h := (s2C_hasFDerivAt A i η (A.ε_pos i).ne' hd).2
  refine s2_fderiv_decomp _ (fun d' l => (A.ε i)⁻¹ * fderiv ℝ (cU A i l η) p (dir2 d')) ?_
  intro d'
  rw [h d', Finset.smul_sum]
  simp_rw [smul_smul]

include hA in
/-- **The kernel of `D f_id(0)` almost everywhere on a disc**: if `D f_id(0) v = 0` and `v`
represents the continuous section `ξ`, then `½ (L + J̃ L J̃) = 0` almost everywhere on
`r² < 1/8`. -/
theorem p1k_ae_dbar_zero {v : (s2SecSc hA δ h0 hmono) 0}
    (hv : s2DF jStd hA G δ h0 hmono v = 0) {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    (hr : IsRep η v.1) (i : Fin A.nd) :
    ∀ᵐ x ∂cyl, x ∈ discD → p1kT (p1kR i x) (p1kL i η x) = 0 := by
  have hk : ∀ k : Fin (Module.finrank ℝ E2), ∀ d : Fin 2, ∀ᵐ x ∂cyl, x ∈ discD →
      crd k (p1kT (p1kR i x) (p1kL i η x) (EuclideanSpace.single d 1)) = 0 := by
    intro k d
    have h1 := coeFn_s2DF_disc jStd hA G δ h0 hmono v (i, d, k)
    have h2 : (H.val ((s2DF jStd hA G δ h0 hmono v).1.1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] 0 := by
      rw [hv]
      exact val_zero_ae
    have h3 : ∀ᵐ x ∂cyl, ∀ t : Fin 2 × Fin (Module.finrank ℝ E2),
        H.val (s2ruL hA G δ h0 hmono 0 (i, t.1, t.2) v.1) x =
          discCut x * ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1)) :=
      ae_all_iff.2 fun t => by
        rw [val_s2ruL_zero]
        exact ruBlock_rep sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono hc hr i t.1 t.2
    filter_upwards [h1, h2, h3] with x e1 e2 e3 hx
    have hxc := discD_sub_closedDisc hx
    have e1 := e1 hxc
    rw [e2] at e1
    simp only [p1k_pG_s2gP (A.center i) (A.ε i) (s2BlkEps jStd A) (s2BlkEps_pos jStd A)
      (s2BlkEps_spec jStd A i) hxc, zero_mul, Finset.sum_const_zero, mul_zero, zero_add,
      e3] at e1
    have e4 : ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), crd k (((1 / 2 : ℝ) • (s2Bm t.1 t.2 +
        p1kR i x ∘L s2Bm t.1 t.2 ∘L p1kR i x)) (EuclideanSpace.single d 1)) *
          (discCut x * ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1))) =
        discCut x * crd k (p1kT (p1kR i x) (p1kL i η x) (EuclideanSpace.single d 1)) := by
      rw [p1k_L_decomp hA δ h0 hmono hc hr i hx, p1kT_apply, ← p1k_coef_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    have e5 : discCut x * crd k (p1kT (p1kR i x) (p1kL i η x) (EuclideanSpace.single d 1)) = 0 :=
      by rw [← e4]; exact e1.symm
    exact (mul_eq_zero.1 e5).resolve_left (discCut_pos hx).ne'
  have hall : ∀ᵐ x ∂cyl, ∀ k : Fin (Module.finrank ℝ E2), ∀ d : Fin 2, x ∈ discD →
      crd k (p1kT (p1kR i x) (p1kL i η x) (EuclideanSpace.single d 1)) = 0 :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun d => hk k d
  filter_upwards [hall] with x hx hxD
  exact p1k_eq_zero_of_crd fun k d => hx k d hxD

include hA in
/-- `p ↦ ½ (L + J̃ L J̃)` is continuous on `r² < 1/8`. -/
lemma p1k_continuousOn {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) (i : Fin A.nd) :
    ContinuousOn (fun p => p1kT (p1kR i p) (p1kL i η p)) discD := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  have hR : ContinuousAt (fun p => p1kR (A := A) i p) p :=
    ((contDiff_s2J jStd (A.center i)).continuous.comp
      (contDiff_place (X := sphere3) (A.center i) (A.ε i)).continuous).continuousAt
  have hL : ContinuousAt (fun p => p1kL i η p) p := by
    have h1 := p1r_contDiffAt_s2C_place hA hc hr i hp
    have h2 : ContinuousAt (fderiv ℝ (s2C (A.center i) η))
        (sphere3.place (A.center i) (A.ε i) p) :=
      (h1.fderiv_right (m := 0) (by simp)).continuousAt
    exact h2.comp (contDiff_place (X := sphere3) (A.center i) (A.ε i)).continuous.continuousAt
  simp only [p1kT_apply]
  exact (hL.add (hR.clm_comp (hL.clm_comp hR))).const_smul (1 / 2 : ℝ)

include hA in
/-- **The kernel of `D f_id(0)` on a disc**: if `D f_id(0) v = 0` and `v` represents the
continuous section `ξ`, then `½ (L + J̃ L J̃) = 0` at every point of `r² < 1/8`, `L = D c̃_i`. -/
theorem p1k_disc_dbar_zero {v : (s2SecSc hA δ h0 hmono) 0}
    (hv : s2DF jStd hA G δ h0 hmono v = 0) {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    (hr : IsRep η v.1) (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ discD) :
    p1kT (p1kR i p) (p1kL i η p) = 0 := by
  have hae := p1k_ae_dbar_zero hA G δ h0 hmono hv hc hr i
  rw [cyl_eq_vol_restrict, ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)] at hae
  have h : (fun p => p1kT (p1kR i p) (p1kL i η p)) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict discD]
      fun _ => 0 := by
    rw [EventuallyEq, ae_restrict_iff' isOpen_discD.measurableSet]
    filter_upwards [hae] with x hx hxD
    exact hx ((discD_sub.trans openStrip_sub) hxD) hxD
  exact Measure.eqOn_open_of_ae_eq h isOpen_discD (p1k_continuousOn hA δ h0 hmono hc hr i)
    continuousOn_const hp

include hA in
/-- **The vector field is holomorphic in the disc charts**: if `D f_id(0) v = 0` and `v`
represents the continuous section `ξ`, then at every point `x = place_i(p)`, `r²(p) < 1/8`, the
reading `c̃_i` of `ξ` in the chart at `z_i` is differentiable with `D c̃_i(x) J̃ = J̃ D c̃_i(x)`. -/
theorem p1k_disc_comm {v : (s2SecSc hA δ h0 hmono) 0}
    (hv : s2DF jStd hA G δ h0 hmono v = 0) {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    (hr : IsRep η v.1) (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ discD) :
    DifferentiableAt ℝ (s2C (A.center i) η) (sphere3.place (A.center i) (A.ε i) p) ∧
      p1kL i η p ∘L p1kR i p = p1kR i p ∘L p1kL i η p := by
  refine ⟨(p1r_contDiffAt_s2C_place hA hc hr i hp).differentiableAt one_ne_zero, ?_⟩
  refine p1k_comm_of_T (s2J_sq jStd _ _) ?_
  rw [← p1kT_apply]
  exact p1k_disc_dbar_zero hA G δ h0 hmono hv hc hr i hp

end Disc

end GWMemoir
