import GWMemoir.P1NCLRep

/-!
# The operator along the centre of a ghost-bubble chart: the disc rows as a twisted derivative

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.23 (p. 118), for genus `0`, three marked points, `Q = ℙ¹ = S²`, at the centre
`u₀ = p1NFold` of the chart of a stratum `D_{ij}`.

For a disc `i` of the atlas with centre `z_i`, a section `η` along `u₀` is read in the chart of
`S² ⊔ S²` at `z_i` and in the chart of `S²` at `u₀(z_i)`:

  `c̃_i(x) = Γ_{u₀(y) → u₀(z_i)} η(y)`,   `y = ψ_{z_i}⁻¹(x)`   (`p1nckC`).

With `L = D c̃_i(x)` at `x = place_i(p)`, `J₀ = J_{u₀(z_i)}` (`p1nclJd`) and `j̃ = jMat z_i y`
the reading of `j`, the expression of the disc row `(i, d, k)` of `p1nclOp_disc_rep` is

  `ε_i⁻¹ ∂_d c_{i,k} + ∑_{d',k'} a^P_{(d,k),(d',k')} ε_i⁻¹ ∂_{d'} c_{i,k'}
      = e_k*((L + J₀ L j̃) e_d)`

on the closed disc (`p1nck_row_eq`).

## Main results

* `p1nckC`, `p1nckC_inl`, `p1nckC_inr`: the reading, on the main sphere `s2C z (p1ncMain η)`,
  on the ghost sphere `η ∘ inr ∘ ψ_z⁻¹`;
* `p1nckC_hasFDerivAt`: the derivative of the reading from the disc coordinates;
* **`p1nck_disc_twist_zero`**: if the disc rows vanish almost everywhere, then
  `L + J₀ L j̃ = 0` at every point of `r² < 1/8`;
* **`p1nck_disc_row_ae`**: if `L + J₀ L j̃ = 0` on `r² < 1/8`, the disc rows vanish almost
  everywhere.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The reading of a section in a disc chart -/

/-- **The section `η` along `u₀` read in the chart of `S² ⊔ S²` at `c` and the chart of `S²` at
`u₀(c)`**: `c̃(x) = Γ_{u₀(y) → u₀(c)} η(y)`, `y = ψ_c⁻¹(x)`. -/
def p1nckC (c : twoSpheres.S) (η : Section E2 twoSpheres) (x : E2) : E2 :=
  secAt p1NFold c η ((extChartAt 𝓘(ℝ, E2) c).symm x)

/-- On the main sphere the reading is the reading `s2C` of the vector field `p1ncMain η`. -/
lemma p1nckC_inl (z : S2) (η : Section E2 twoSpheres) :
    p1nckC (Sum.inl z) η = s2C z (p1ncMain η) := by
  funext x
  have e : (extChartAt 𝓘(ℝ, E2) (Sum.inl z : S22)).symm x =
      Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm x) :=
    congrFun (extChartAt_inl_symm (I := 𝓘(ℝ, E2)) (M := S2) (M' := S2) z) x
  change tangentCoordChange 𝓘(ℝ, E2)
      (p1NFold ((extChartAt 𝓘(ℝ, E2) (Sum.inl z : S22)).symm x)) (p1NFold (Sum.inl z))
      (p1NFold ((extChartAt 𝓘(ℝ, E2) (Sum.inl z : S22)).symm x))
      (η ((extChartAt 𝓘(ℝ, E2) (Sum.inl z : S22)).symm x)) =
    tangentCoordChange 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) z).symm x) z
      ((extChartAt 𝓘(ℝ, E2) z).symm x) (η (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm x)))
  rw [e]
  rfl

/-- On the ghost sphere the reading is `η ∘ inr ∘ ψ_z⁻¹`. -/
lemma p1nckC_inr (z : S2) (η : Section E2 twoSpheres) :
    p1nckC (Sum.inr z) η = fun x => η (Sum.inr ((extChartAt 𝓘(ℝ, E2) z).symm x)) := by
  funext x
  have e : (extChartAt 𝓘(ℝ, E2) (Sum.inr z : S22)).symm x =
      Sum.inr ((extChartAt 𝓘(ℝ, E2) z).symm x) :=
    congrFun (extChartAt_inr_symm (I := 𝓘(ℝ, E2)) (M := S2) (M' := S2) z) x
  change tangentCoordChange 𝓘(ℝ, E2)
      (p1NFold ((extChartAt 𝓘(ℝ, E2) (Sum.inr z : S22)).symm x)) (p1NFold (Sum.inr z))
      (p1NFold ((extChartAt 𝓘(ℝ, E2) (Sum.inr z : S22)).symm x))
      (η ((extChartAt 𝓘(ℝ, E2) (Sum.inr z : S22)).symm x)) =
    η (Sum.inr ((extChartAt 𝓘(ℝ, E2) z).symm x))
  rw [e]
  exact tangentCoordChange_self (I := 𝓘(ℝ, E2)) (mem_extChartAt_source (pt 2 : S2))

section Disc

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)

lemma p1nck_cU_eq (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) (η : Section E2 twoSpheres)
    (p : ℝ × ℝ) :
    cU (p1NAtlas A hA) i k η p =
      crd k (p1nckC (A.center i) η (twoSpheres.place (A.center i) (A.ε i) p)) := rfl

/-- The reading is rebuilt from the disc coordinates. -/
lemma p1nckC_eq_sum (i : Fin A.nd) (η : Section E2 twoSpheres) (x : E2) :
    p1nckC (A.center i) η x =
      ∑ k, cU (p1NAtlas A hA) i k η (placeInv (X := twoSpheres) (A.center i) (A.ε i) x) •
        Module.finBasis ℝ E2 k := by
  simp only [p1nck_cU_eq, place_placeInv _ (A.ε_pos i).ne']
  conv_lhs => rw [← (Module.finBasis ℝ E2).sum_repr (p1nckC (A.center i) η x)]
  rfl

/-- **The derivative of the reading from the disc coordinates.** -/
theorem p1nckC_hasFDerivAt (i : Fin A.nd) (η : Section E2 twoSpheres) {p : ℝ × ℝ}
    (hd : ∀ k, DifferentiableAt ℝ (cU (p1NAtlas A hA) i k η) p) :
    DifferentiableAt ℝ (p1nckC (A.center i) η) (twoSpheres.place (A.center i) (A.ε i) p) ∧
      ∀ d : Fin 2, fderiv ℝ (p1nckC (A.center i) η) (twoSpheres.place (A.center i) (A.ε i) p)
        (EuclideanSpace.single d 1) =
          (A.ε i)⁻¹ • ∑ k, fderiv ℝ (cU (p1NAtlas A hA) i k η) p (dir2 d) •
            Module.finBasis ℝ E2 k := by
  have hε : A.ε i ≠ 0 := (A.ε_pos i).ne'
  set z := A.center i
  set ε := A.ε i
  set x := twoSpheres.place z ε p
  set g : ℝ × ℝ → E2 := fun p' => ∑ k, cU (p1NAtlas A hA) i k η p' • Module.finBasis ℝ E2 k
  have hpx : placeInv (X := twoSpheres) z ε x = p := placeInv_place z hε p
  have hgd : DifferentiableAt ℝ g p :=
    DifferentiableAt.fun_sum fun k _ => (hd k).smul_const _
  have he : p1nckC z η = g ∘ placeInv (X := twoSpheres) z ε :=
    funext (p1nckC_eq_sum hA i η)
  have hpi : DifferentiableAt ℝ (placeInv (X := twoSpheres) z ε) x :=
    (contDiff_placeInv (X := twoSpheres) z ε).differentiable (by simp) x
  have hdiff : DifferentiableAt ℝ (p1nckC z η) x := by
    rw [he]; exact (hpx ▸ hgd).comp x hpi
  refine ⟨hdiff, fun d => ?_⟩
  have hcp : p1nckC z η ∘ twoSpheres.place z ε = g := by
    funext p'; simp only [Function.comp_apply, he, placeInv_place z hε p']
  have h1 : fderiv ℝ (p1nckC z η ∘ twoSpheres.place z ε) p (dir2 d) =
      ε • fderiv ℝ (p1nckC z η) x (EuclideanSpace.single d 1) := by
    rw [fderiv_comp p hdiff (hasFDerivAt_place z ε p).differentiableAt,
      ContinuousLinearMap.comp_apply, fderiv_place_dir, map_smul]
  have h2 : fderiv ℝ g p (dir2 d) = ∑ k, fderiv ℝ (cU (p1NAtlas A hA) i k η) p (dir2 d) •
      Module.finBasis ℝ E2 k := by
    have : HasFDerivAt g
        (∑ k, (fderiv ℝ (cU (p1NAtlas A hA) i k η) p).smulRight (Module.finBasis ℝ E2 k)) p :=
      HasFDerivAt.fun_sum fun k _ => (hd k).hasFDerivAt.smul_const _
    rw [this.fderiv, _root_.sum_apply]
    rfl
  rw [hcp, h2] at h1
  rw [h1, smul_smul, inv_mul_cancel₀ hε, one_smul]

/-! ## 2. The disc rows as a twisted derivative -/

/-- `L = D c̃_i` at `x = place_i(p)`. -/
abbrev p1nckL (i : Fin A.nd) (η : Section E2 twoSpheres) (p : ℝ × ℝ) : E2 →L[ℝ] E2 :=
  fderiv ℝ (p1nckC (A.center i) η) (twoSpheres.place (A.center i) (A.ε i) p)

/-- `j̃`, the reading of `j` in the disc `i` at `p`. -/
abbrev p1nckJm (i : Fin A.nd) (p : ℝ × ℝ) : E2 →L[ℝ] E2 :=
  jMat (X := twoSpheres) (A.center i) (twoSpheres.discPt (A.center i) (A.ε i) p)

/-- `L + J₀ L j̃`. -/
abbrev p1nckTw (i : Fin A.nd) (η : Section E2 twoSpheres) (p : ℝ × ℝ) : E2 →L[ℝ] E2 :=
  p1nckL i η p + p1nclJd A i ∘L p1nckL i η p ∘L p1nckJm i p

/-- **The expression of the disc row `(i, d, k)` is `e_k*((L + J₀ L j̃) e_d)`** on the closed
disc. -/
theorem p1nck_row_eq (i : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E2))
    (η : Section E2 twoSpheres) {p : ℝ × ℝ} (hp : p ∈ closedDisc)
    (hd : ∀ k, DifferentiableAt ℝ (cU (p1NAtlas A hA) i k η) p) :
    (A.ε i)⁻¹ * fderiv ℝ (cU (p1NAtlas A hA) i k η) p (dir2 d) +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), p1nclPCoef A (i, d, k) t p *
          ((A.ε i)⁻¹ * fderiv ℝ (cU (p1NAtlas A hA) i t.2 η) p (dir2 t.1)) =
      crd k (p1nckTw i η p (EuclideanSpace.single d 1)) := by
  have hL : ∀ (d' : Fin 2) (k' : Fin (Module.finrank ℝ E2)),
      crd k' (p1nckL i η p (EuclideanSpace.single d' 1)) =
        (A.ε i)⁻¹ * fderiv ℝ (cU (p1NAtlas A hA) i k' η) p (dir2 d') := by
    intro d' k'
    rw [(p1nckC_hasFDerivAt hA i η hd).2 d', map_smul, smul_eq_mul]
    congr 1
    simp only [Module.Basis.coord_apply, Module.Basis.repr_sum_self]
  set w : E2 := p1nckJm (A := A) i p (EuclideanSpace.single d 1) with hw
  have hLw : ∀ k', crd k' (p1nckL i η p w) =
      ∑ d' : Fin 2, w d' * ((A.ε i)⁻¹ * fderiv ℝ (cU (p1NAtlas A hA) i k' η) p (dir2 d')) := by
    intro k'
    have := sum_fin2_coord w ((crdL k').comp (p1nckL i η p))
    simp only [ContinuousLinearMap.comp_apply, crdL_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun d' _ => by rw [hL]
  have e : p1nckTw i η p (EuclideanSpace.single d 1) =
      p1nckL i η p (EuclideanSpace.single d 1) + p1nclJd A i (p1nckL i η p w) := rfl
  rw [e, map_add, hL, ← sum_Jc]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [hLw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d' _ => ?_
  simp only [p1nclPCoef, aP, chiP_eq_one hp, one_mul]
  rw [← hw]
  ring

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {η : Section E2 twoSpheres} {v : (blocks A δ h0 hmono) 0}

include hA in
/-- The coordinates of a section of class `(3, δ₀)` are differentiable on `r² < 1/8`. -/
lemma p1nck_differentiableAt_cU (hc : IsContSection p1NFold η)
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) {p : ℝ × ℝ} (hp : p ∈ discD) :
    DifferentiableAt ℝ (cU (p1NAtlas A hA) i k η) p :=
  ((exists_discC1U twoSpheres_target contMDiff_p1NFold (p1nd_discsInCharts hA) δ h0 hmono hc hr
    i k).some.cU_deriv hp).1

include hA in
/-- The partial derivatives of the coordinates are continuous on `r² < 1/8`. -/
lemma p1nck_continuousOn_dcU (hc : IsContSection p1NFold η)
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) (d : Fin 2) :
    ContinuousOn (fun p => fderiv ℝ (cU (p1NAtlas A hA) i k η) p (dir2 d)) discD := by
  set D := (exists_discC1U twoSpheres_target contMDiff_p1NFold (p1nd_discsInCharts hA) δ h0
    hmono hc hr i k).some
  have h1 : ContinuousOn (fun p => (D.gd d p - dCut d p * cU (p1NAtlas A hA) i k η p) /
      discCut p) discD := by
    refine ContinuousOn.div ?_ continuous_discCut.continuousOn fun p hp => (discCut_pos hp).ne'
    refine (D.cont_gd d).continuousOn.sub ((contDiff_dCut d).continuous.continuousOn.mul ?_)
    exact fun p hp => (continuousAt_cU twoSpheres_target contMDiff_p1NFold
      (p1nd_discsInCharts hA) hc i k (discD_sub_KP hp)).continuousWithinAt
  refine h1.congr fun p hp => ?_
  have h := (D.cU_deriv hp).2 d
  have hne := (discCut_pos hp).ne'
  change fderiv ℝ (cU (p1NAtlas A hA) i k η) p (dir2 d) =
    (D.gd d p - dCut d p * cU (p1NAtlas A hA) i k η p) / discCut p
  rw [h]
  field_simp
  ring

include hA in
/-- **The disc rows vanish pointwise**: if the expressions of the disc rows of `p1nclOp_disc_rep`
vanish almost everywhere, then `L + J₀ L j̃ = 0` at every point of `r² < 1/8`. -/
theorem p1nck_disc_twist_zero (hc : IsContSection p1NFold η)
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v) (i : Fin A.nd)
    (h : ∀ (d : Fin 2) (k : Fin (Module.finrank ℝ E2)), ∀ᵐ p ∂cyl,
      (1 / 2 : ℝ) * (discCut p * ((A.ε i)⁻¹ *
          fderiv ℝ (cU (p1NAtlas A hA) i k η) p (dir2 d)) +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), p1nclPCoef A (i, d, k) t p *
          (discCut p * ((A.ε i)⁻¹ *
            fderiv ℝ (cU (p1NAtlas A hA) i t.2 η) p (dir2 t.1)))) = 0)
    {p : ℝ × ℝ} (hp : p ∈ discD) : p1nckTw i η p = 0 := by
  refine p1k_eq_zero_of_crd fun k d => ?_
  set f : ℝ × ℝ → ℝ := fun p => (1 / 2 : ℝ) * (discCut p * ((A.ε i)⁻¹ *
      fderiv ℝ (cU (p1NAtlas A hA) i k η) p (dir2 d)) +
    ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), p1nclPCoef A (i, d, k) t p *
      (discCut p * ((A.ε i)⁻¹ * fderiv ℝ (cU (p1NAtlas A hA) i t.2 η) p (dir2 t.1)))) with hf
  have hcont : ContinuousOn f discD := by
    refine continuousOn_const.mul ((continuous_discCut.continuousOn.mul (continuousOn_const.mul
      (p1nck_continuousOn_dcU hA δ h0 hmono hc hr i k d))).add
      (continuousOn_finsetSum _ fun t _ => ?_))
    exact (contDiff_p1nclPCoef (A := A) (i, d, k) t).continuous.continuousOn.mul
      (continuous_discCut.continuousOn.mul (continuousOn_const.mul
        (p1nck_continuousOn_dcU hA δ h0 hmono hc hr i t.2 t.1)))
  have hae := h d k
  rw [cyl_eq_vol_restrict, ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)] at hae
  have h0' : f =ᵐ[(volume : Measure (ℝ × ℝ)).restrict discD] fun _ => 0 := by
    rw [EventuallyEq, ae_restrict_iff' isOpen_discD.measurableSet]
    filter_upwards [hae] with x hx hxD
    exact hx ((discD_sub.trans openStrip_sub) hxD)
  have hz : f p = 0 :=
    Measure.eqOn_open_of_ae_eq h0' isOpen_discD hcont continuousOn_const hp
  have hrow := p1nck_row_eq hA i d k η (discD_sub_closedDisc hp)
    (fun k => p1nck_differentiableAt_cU hA δ h0 hmono hc hr i k hp)
  rw [← hrow]
  have hne := (discCut_pos hp).ne'
  have e : f p = (1 / 2 : ℝ) * discCut p * ((A.ε i)⁻¹ *
      fderiv ℝ (cU (p1NAtlas A hA) i k η) p (dir2 d) +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), p1nclPCoef A (i, d, k) t p *
          ((A.ε i)⁻¹ * fderiv ℝ (cU (p1NAtlas A hA) i t.2 η) p (dir2 t.1))) := by
    have hs : ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), p1nclPCoef A (i, d, k) t p *
        (discCut p * ((A.ε i)⁻¹ * fderiv ℝ (cU (p1NAtlas A hA) i t.2 η) p (dir2 t.1))) =
        discCut p * ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), p1nclPCoef A (i, d, k) t p *
          ((A.ε i)⁻¹ * fderiv ℝ (cU (p1NAtlas A hA) i t.2 η) p (dir2 t.1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    simp only [hf]
    rw [hs]
    ring
  rw [e] at hz
  exact (mul_eq_zero.1 hz).resolve_left (mul_ne_zero (by norm_num) hne)

include hA in
/-- **The disc rows of a section with `L + J₀ L j̃ = 0` vanish almost everywhere.** -/
theorem p1nck_disc_row_ae (hc : IsContSection p1NFold η)
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v) (i : Fin A.nd)
    (hT : ∀ p ∈ discD, p1nckTw i η p = 0) (d : Fin 2) (k : Fin (Module.finrank ℝ E2)) :
    ∀ᵐ p ∂cyl, (1 / 2 : ℝ) * (discCut p * ((A.ε i)⁻¹ *
          fderiv ℝ (cU (p1NAtlas A hA) i k η) p (dir2 d)) +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), p1nclPCoef A (i, d, k) t p *
          (discCut p * ((A.ε i)⁻¹ *
            fderiv ℝ (cU (p1NAtlas A hA) i t.2 η) p (dir2 t.1)))) = 0 := by
  filter_upwards [ae_disc_or_ext] with p hp
  rcases hp.2 with hpD | hpE
  · have hrow := p1nck_row_eq hA i d k η (discD_sub_closedDisc hpD)
      (fun k => p1nck_differentiableAt_cU hA δ h0 hmono hc hr i k hpD)
    rw [hT p hpD] at hrow
    have e : discCut p * ((A.ε i)⁻¹ * fderiv ℝ (cU (p1NAtlas A hA) i k η) p (dir2 d)) +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), p1nclPCoef A (i, d, k) t p *
          (discCut p * ((A.ε i)⁻¹ * fderiv ℝ (cU (p1NAtlas A hA) i t.2 η) p (dir2 t.1))) =
        discCut p * ((A.ε i)⁻¹ * fderiv ℝ (cU (p1NAtlas A hA) i k η) p (dir2 d) +
          ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), p1nclPCoef A (i, d, k) t p *
            ((A.ε i)⁻¹ * fderiv ℝ (cU (p1NAtlas A hA) i t.2 η) p (dir2 t.1))) := by
      rw [mul_add, Finset.mul_sum]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun t _ => by ring)
    rw [e, hrow]
    simp
  · have h0' := discCut_eq_zero (not_mem_closedDisc_of_extD hpE)
    simp [h0']

end Disc

end GWMemoir
