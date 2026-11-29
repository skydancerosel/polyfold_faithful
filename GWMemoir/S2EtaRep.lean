import GWMemoir.S2EtaOp

/-!
# `D f_u(η₀) = D_Z ∘ C + S` on level `0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) at a smooth point `η₀` of the ball, `u = id` on `sphere3`, `J = jStd`.

* **`s2Qm_comp_CT`**: `Q(x, c)(L) = Q(x, 0)(Γ̃⁻¹ D₂ ∘ L)`, since the transport is complex linear;
* `s2C_Cg`: the chart reading of `C ξ` is `C̃ c̃`; `hasFDerivAt_s2C_Cg`: its derivative;
* **`s2_isFormRep_DFv_sub`**: `D f_u(η₀) v − S v` represents `Ψ⁻¹ (½ (dξ' + i dξ' j) + Z ξ')`,
  `ξ' = Ψ C η`, for `η` continuous represented by `v`, `S` the block multiplier with the
  coefficients `GWMemoir.s2EtaCoef`;
* **`s2DFv_eq_add`**: `D f_u(η₀) v = D_Z (C v) + S v` for every `v` of the section space.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The first-order part -/

/-- **`Q(x, c)(L) = Q(x, 0)(Γ̃⁻¹ D₂ ∘ L)`** where the transport is invertible. -/
theorem s2Qm_comp_CT (z : S2) {x c : E2} (h : (x, c) ∈ s2Good jStd z) (L : E2 →L[ℝ] E2) :
    s2Qm jStd z (x, 0) ((Ring.inverse (s2Gam jStd z (x, c)) ∘L s2D2 z (x, c)) ∘L L) =
      s2Qm jStd z (x, c) L := by
  set Γ := s2Gam jStd z (x, c)
  set Jx := s2J jStd z x
  set JE := s2J jStd z (s2E z (x, c))
  have hu : IsUnit Γ := h.2
  have hc : Γ ∘L Jx = JE ∘L Γ :=
    complexPart_comp (s2J_sq jStd z x) (s2J_sq jStd z (s2E z (x, c)))
  have hc' : Ring.inverse Γ ∘L JE = Jx ∘L Ring.inverse Γ := by
    have e1 : Ring.inverse Γ * Γ = 1 := Ring.inverse_mul_cancel Γ hu
    have e2 : Γ * Ring.inverse Γ = 1 := Ring.mul_inverse_cancel Γ hu
    change Ring.inverse Γ * JE = Jx * Ring.inverse Γ
    have hc2 : Γ * Jx = JE * Γ := hc
    calc Ring.inverse Γ * JE = Ring.inverse Γ * JE * (Γ * Ring.inverse Γ) := by rw [e2, mul_one]
      _ = Ring.inverse Γ * (JE * Γ) * Ring.inverse Γ := by simp only [mul_assoc]
      _ = Ring.inverse Γ * (Γ * Jx) * Ring.inverse Γ := by rw [hc2]
      _ = Jx * Ring.inverse Γ := by rw [← mul_assoc, e1, one_mul]
  rw [s2Qm_zero]
  refine ContinuousLinearMap.ext fun w => ?_
  have e3 := congrArg (fun T : E2 →L[ℝ] E2 => T (s2D2 z (x, c) (L (s2J jStd z x w)))) hc'
  simp only [ContinuousLinearMap.comp_apply] at e3
  simp only [s2Qm, ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.add_apply,
    map_add, map_smul]
  rw [e3]

/-! ## 2. The chart reading of `C ξ` -/

section Read

variable {η₀ η : Section E2 sphere3}

/-- **The chart reading of `C ξ`** is `C̃ c̃`. -/
lemma s2C_Cg (z : S2) {x : E2} (hdom : (x, s2C z η₀ x) ∈ s2Dom z) :
    s2C z (fun y => s2Cg jStd η₀ y (η y)) x = s2CT jStd z η₀ x (s2C z η x) := by
  rw [s2CT_eq jStd z η₀ hdom]
  change _ = tangentCoordChange 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) z).symm x) z
    ((extChartAt 𝓘(ℝ, E2) z).symm x) (s2Cg jStd η₀ ((extChartAt 𝓘(ℝ, E2) z).symm x)
      (tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm x)
        ((extChartAt 𝓘(ℝ, E2) z).symm x) (s2C z η x)))
  rw [s2C_tcc]
  rfl

variable (hη : ∀ z : S2, ContDiff ℝ ∞ (s2C z η₀))

include hη in
lemma s2C_Cg_eventually (z : S2) {x : E2} (hdom : (x, s2C z η₀ x) ∈ s2Dom z) :
    s2C z (fun y => s2Cg jStd η₀ y (η y)) =ᶠ[𝓝 x] fun x' => s2CT jStd z η₀ x' (s2C z η x') := by
  filter_upwards [s2_eventually_dom hη z hdom] with x' hx'
  exact s2C_Cg z hx'

include hη in
/-- **The derivative of the chart reading of `C ξ`**: `C̃ ∘ Dc̃ + (w ↦ DC̃ w c̃)`. -/
theorem hasFDerivAt_s2C_Cg (z : S2) {x : E2} (hg : (x, s2C z η₀ x) ∈ s2Good jStd z)
    (hd : DifferentiableAt ℝ (s2C z η) x) :
    HasFDerivAt (s2C z fun y => s2Cg jStd η₀ y (η y))
      ((s2CT jStd z η₀ x).comp (fderiv ℝ (s2C z η) x) +
        (fderiv ℝ (s2CT jStd z η₀) x).flip (s2C z η x)) x := by
  have hCT : DifferentiableAt ℝ (s2CT jStd z η₀) x :=
    (s2_contDiffAt_CT hη z hg).differentiableAt (by simp)
  have h1 := hCT.hasFDerivAt.clm_apply hd.hasFDerivAt
  exact h1.congr_of_eventuallyEq (s2C_Cg_eventually hη z (s2Good_sub jStd z hg))

end Read

/-! ## 3. A real identity -/

lemma s2_eta_alg {ι κ : Type} [Fintype ι] [Fintype κ] (β : ℝ) (Pv cl Wl : κ → ℝ)
    (Qv ρ Rt : ι → ℝ) (Qd : ι → κ → ℝ) :
    (β * ∑ l, Pv l * cl l + ∑ t, (Qv t * (β * ρ t) + (∑ m, Qd t m * cl m) * (β * Rt t))) -
        ∑ l, β * (Pv l + ∑ t, Qd t l * Rt t - Wl l) * cl l =
      β * (∑ t, ρ t * Qv t + ∑ l, cl l * Wl l) := by
  have e2 : ∑ t, (∑ m, Qd t m * cl m) * (β * Rt t) =
      ∑ l, β * (∑ t, Qd t l * Rt t) * cl l := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => by ring
  have e4 : ∑ l, β * (Pv l + ∑ t, Qd t l * Rt t - Wl l) * cl l =
      ∑ l, β * Pv l * cl l + ∑ l, β * (∑ t, Qd t l * Rt t) * cl l -
        ∑ l, β * (cl l * Wl l) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have e5 : ∑ t, Qv t * (β * ρ t) = β * ∑ t, ρ t * Qv t := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
  have e6 : ∑ l, β * Pv l * cl l = β * ∑ l, Pv l * cl l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  have e7 : ∑ l, β * (cl l * Wl l) = β * ∑ l, cl l * Wl l := by
    rw [Finset.mul_sum]
  rw [e4, ← e2, Finset.sum_add_distrib, e5, e6, e7]
  ring

/-! ## 4. `D f_u(η₀) − S` -/

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {Z₀ : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2} (hZ : IsDiscSmooth Z₀) (hZa : IsAntiZ (jC2.J 0) Z₀)
  {η₀ : Section E2 sphere3} (hη : ∀ z : S2, ContDiff ℝ ∞ (s2C z η₀))
  (hs : S2EtaSmall jStd (A := A) η₀)

/-- **The zeroth-order part `S` at `η₀`** on level `0`. -/
def s2EtaB : (blocks A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 :=
  s2MulB hA G δ h0 hmono (contDiff_s2EtaCoef hZ hη hs) tsupport_s2EtaCoef

set_option maxRecDepth 10000 in
include hη hs in
/-- **`D f_u(η₀) v − S v` represents `Ψ⁻¹ (½ (dξ' + i dξ' j) + Z ξ')`**, `ξ' = Ψ C η`, for
`η` continuous represented by `v`, and `η₀` continuous represented by `x₀`. -/
theorem s2_isFormRep_DFv_sub {x₀ : (s2SecSc hA δ h0 hmono) 0} (hb : x₀ ∈ ball 0 (s2Rad jStd A))
    (hc₀ : IsContSection ncMU η₀) (hr₀ : IsRep η₀ x₀.1) {η : Section E2 sphere3}
    (hc : IsContSection ncMU η) {v : (s2SecSc hA δ h0 hmono) 0} (hr : IsRep η v.1) :
    IsFormRep (fun y => (s2PsiInv y).comp
        (s2CRForm Z₀ (fun y => s2Psi y (s2Cg jStd η₀ y (η y))) y))
      ((s2DFv jStd hA G δ h0 hmono hb v).1 - s2EtaB hA G δ h0 hmono hZ hη hs v.1) := by
  refine ⟨fun i d k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl A).elim j⟩
  have hR : ∀ t : Fin 2 × Fin (Module.finrank ℝ E2),
      (H.val (s2ruL hA G δ h0 hmono 0 (i, t.1, t.2) v.1) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
        discCut x * ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1)) := fun t => by
    rw [val_s2ruL_zero]
    exact ruBlock_rep sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono hc hr i t.1 t.2
  have hR₀ : ∀ t : Fin 2 × Fin (Module.finrank ℝ E2),
      (H.val (s2ruL hA G δ h0 hmono 0 (i, t.1, t.2) x₀.1) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
        discCut x * s2EtaR A η₀ i t x := fun t => by
    rw [val_s2ruL_zero]
    exact ruBlock_rep sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono hc₀ hr₀ i t.1 t.2
  filter_upwards [val_sub_ae ((s2DFv jStd hA G δ h0 hmono hb v).1.1 (i, d, k))
      ((s2EtaB hA G δ h0 hmono hZ hη hs v.1).1 (i, d, k)),
    coeFn_s2DBlkv jStd hA G δ h0 hmono 0 x₀.1 v.1 (i, d, k),
    coeFn_s2MulB hA G δ h0 hmono (contDiff_s2EtaCoef hZ hη hs) tsupport_s2EtaCoef v.1 (i, d, k),
    ae_all_iff.2 fun l => recOp_rep sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono hr i l,
    ae_all_iff.2 fun l => recOp_rep sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono hr₀ i l,
    ae_all_iff.2 hR, ae_all_iff.2 hR₀, ae_disc_or_ext] with x h1 h2 h3 h4 h5 h6 h7 h8
  change H.val ((s2DFv jStd hA G δ h0 hmono hb v).1.1 (i, d, k) -
    (s2EtaB hA G δ h0 hmono hZ hη hs v.1).1 (i, d, k)) x = _
  have h2' : H.val ((s2DFv jStd hA G δ h0 hmono hb v).1.1 (i, d, k)) x = _ := h2
  have h3' : H.val ((s2EtaB hA G δ h0 hmono hZ hη hs v.1).1 (i, d, k)) x = _ := h3
  refine h1.trans ?_
  rw [h2', h3']
  simp only [h6, h7]
  rcases h8 with ⟨-, hxD | hxE⟩
  · have hxc : x ∈ closedDisc := discD_sub_closedDisc hxD
    have hxK : x ∈ KP := discD_sub_KP hxD
    have hε : A.ε i ≠ 0 := (A.ε_pos i).ne'
    have hY : s2yPt hA G δ h0 hmono 0 x₀.1 i x = s2EtaY A η₀ i x := by
      funext m
      cases m with
      | inl m => rfl
      | inr l => exact h5 l
    set z : S2 := A.center i
    set p := sphere3.place (A.center i) (A.ε i) x
    set c := s2C z η p
    set c₀ := s2C z η₀ p
    set η' : Section E2 sphere3 := fun y => s2Cg jStd η₀ y (η y)
    obtain ⟨hg2, hsm⟩ := hs i x hxK
    have hg : (p, c₀) ∈ s2Good jStd z := hg2.1
    -- the values of the rebuilt coordinates
    have hrec : ∀ l, H.val ((recOp sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono 0
        v.1).1 (i, l)) x = crd l c := fun l => by
      rw [h4 l, chiP_eq_one hxc, one_mul]; rfl
    have hrec' : ∀ l, H.val (s2recT hA G δ h0 hmono 0 v.1 i l) x = crd l c := fun l => hrec l
    have hY' : s2EtaY A η₀ i x = Sum.elim (fun m => s2aPt m x) fun l => crd l c₀ := by
      funext m
      cases m with
      | inl m => rfl
      | inr l => simp only [s2EtaY, Sum.elim_inr, chiP_eq_one hxc, one_mul]; rfl
    simp only [hrec, hrec', hY]
    -- the derivative of `c̃`
    have D := fun l => (exists_discC1U sphere3_chartsOnto contMDiff_ncMU hA δ h0 hmono hc hr i
      l).some
    have hd : ∀ l, DifferentiableAt ℝ (cU A i l η) x := fun l => ((D l).cU_deriv hxD).1
    obtain ⟨hdiff, hder⟩ := s2C_hasFDerivAt A i η hε hd
    have hL : fderiv ℝ (s2C z η) p = ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
        ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1)) • s2Bm t.1 t.2 := by
      refine s2_fderiv_decomp _ (fun d' l => (A.ε i)⁻¹ * fderiv ℝ (cU A i l η) x (dir2 d'))
        fun d' => ?_
      rw [hder d', Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [smul_smul]
    -- the chart reading of `C ξ`
    have hF := hasFDerivAt_s2C_Cg (η := η) hη z hg hdiff
    have hval : s2C z η' p = s2CT jStd z η₀ p c := s2C_Cg z (s2Good_sub jStd z hg)
    have hd' : ∀ l, DifferentiableAt ℝ (cU A i l η') x := fun l => by
      have e : cU A i l η' = fun x => crdL l (s2C z η' (sphere3.place (A.center i) (A.ε i) x)) :=
        funext fun _ => rfl
      rw [e]
      have hpl : DifferentiableAt ℝ (sphere3.place (A.center i) (A.ε i)) x :=
        (contDiff_place (X := sphere3) (A.center i) (A.ε i)).differentiable (by simp) x
      have h1 : DifferentiableAt ℝ (fun x => s2C z η' (sphere3.place (A.center i) (A.ε i) x)) x :=
        DifferentiableAt.comp (g := s2C z η') x hF.differentiableAt hpl
      exact (crdL l).differentiableAt.comp x h1
    rw [s2_formDiscRep_CR Z₀ η' i d k hd', hF.fderiv, hval]
    -- the coefficients `Q(Y)`
    have hQ : ∀ t : Fin 2 × Fin (Module.finrank ℝ E2),
        s2gQ jStd z (A.ε i) (s2BlkEps jStd A) k d t.1 t.2 (s2EtaY A η₀ i x) =
          crd k (s2Qm jStd z (p, c₀) (s2Bm t.1 t.2) (EuclideanSpace.single d 1)) := fun t => by
      have hp' : s2pt (s2EtaY A η₀ i x) = x := by rw [hY']; exact s2pt_aPt hxc _
      have hcv : s2cv (s2EtaY A η₀ i x) = c₀ := by
        rw [hY']; exact ncAny_vec_crd c₀
      have hx : s2xc z (A.ε i) (s2EtaY A η₀ i x) = (p, c₀) := by
        unfold s2xc; rw [hp', hcv]
      refine (s2gQ_eq (J := jStd) (z := z) (ε := A.ε i) (s2BlkEps_pos jStd A)
        (by rw [hp']; exact hxc) (by rw [hcv]; exact hsm) k d t.1 t.2).trans ?_
      rw [hx]
    simp only [hQ]
    -- the right-hand side
    have hRHS : crd k (s2Qm jStd z (p, 0) ((s2CT jStd z η₀ p).comp (fderiv ℝ (s2C z η) p) +
          (fderiv ℝ (s2CT jStd z η₀) p).flip c) (EuclideanSpace.single d 1) +
        s2RCL Z₀ z p (EuclideanSpace.single d 1) (s2CT jStd z η₀ p c)) =
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
          ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1)) *
            crd k (s2Qm jStd z (p, c₀) (s2Bm t.1 t.2) (EuclideanSpace.single d 1)) +
        ∑ l, crd l c * crd k (s2EtaW Z₀ η₀ z l p (EuclideanSpace.single d 1)) := by
      have e1 : (s2CT jStd z η₀ p).comp (fderiv ℝ (s2C z η) p) =
          (Ring.inverse (s2Gam jStd z (p, c₀)) ∘L s2D2 z (p, c₀)) ∘L fderiv ℝ (s2C z η) p := rfl
      have e2 : (fderiv ℝ (s2CT jStd z η₀) p).flip c = ∑ l, crd l c •
          (ContinuousLinearMap.apply ℝ E2 (Module.finBasis ℝ E2 l)).comp
            (fderiv ℝ (s2CT jStd z η₀) p) := by
        conv_lhs => rw [← crd_basis_sum c]
        rw [map_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [map_smul]; rfl
      have e3 : s2RCL Z₀ z p (EuclideanSpace.single d 1) (s2CT jStd z η₀ p c) =
          ∑ l, crd l c • s2RCL Z₀ z p (EuclideanSpace.single d 1)
            (s2CT jStd z η₀ p (Module.finBasis ℝ E2 l)) := by
        conv_lhs => rw [← crd_basis_sum c]
        rw [map_sum, map_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [map_smul, map_smul]
      rw [s2Qm_add, e1, s2Qm_comp_CT z hg, hL, e2, s2Qm_sum, s2Qm_sum, e3]
      simp only [s2EtaW, _root_.add_apply, _root_.sum_apply, _root_.smul_apply,
        map_add, map_sum, map_smul, smul_eq_mul, Finset.sum_add_distrib, mul_add]
      ring
    rw [hRHS]
    simp only [s2EtaCoef]
    exact s2_eta_alg _ _ _ _ _ _ _ _
  · have hcl := not_mem_closedDisc_of_extD hxE
    simp only [formDiscRep, s2EtaCoef, discCut_eq_zero hcl, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, sub_zero]

end GWMemoir
