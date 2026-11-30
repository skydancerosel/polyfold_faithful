import GWMemoir.S2JFredMul

/-!
# The zeroth-order part at a small smooth `η₀`, for a general `J`, as a block multiplier

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) at a smooth point `η₀` of the ball, at a smooth centre `u` on `sphere3`, `Q = S²` with a
smooth almost complex structure `J` for which `Θ = ½ (1 − j J)` is invertible.  With the point
read in the chart at the centre `zᵢ` of disc `i` and the value in the chart at `u(zᵢ)`, the
coefficient of `rec_{i,l}` in the block `(i, d, k)` of `D f_u(η₀) − Θ⁻¹ D_Z ∘ B` is

  `β · (∂_{c_l} P_{kd}(Y) + ∑_{d', l'} ∂_{c_l} Q_{kdd'l'}(Y) R_{d'l'} − e_k*(W_l(place p) e_d))`,
  `W_l(x) = Θ̃(U x)⁻¹ (Q_j(x, 0)(w ↦ DB̃(x) w b_l) + R̃_u(x)(·)(B̃(x) b_l))`  (`s2EtaWJ`),

with `P`, `Q` the coefficients for `J`, `B̃ = Θ̃ C̃` (`GWMemoir.S2DegLin.S2J.s2BT`) and `R̃_u` the
zeroth-order chart coefficient of the operator for `j` (`GWMemoir.S2DegLin.s2RCL`).  These
coefficients are smooth with support in `KP` (`contDiff_s2EtaCoefJ`).

* `s2EtaVJ`, `s2EtaWJ`, `s2EtaCoefJ`, `s2EtaUJ`, **`contDiff_s2EtaCoefJ`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2DegLin

namespace S2J

section Coef

variable (J : AlmostComplexStructure E2 S2) {u : sphere3.S → S2}
  (A : SectionAtlas (E := E2) sphere3 u)
  (Z₀ : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2) (η₀ : Section E2 sphere3)

variable (u) in
/-- `V_l(x) e = Q_j(x, 0)(w ↦ DB̃(x) w b_l) e + R̃_u(x)(e)(B̃(x) b_l)`. -/
def s2EtaVJ (z : S2) (l : Fin (Module.finrank ℝ E2)) (x e : E2) : E2 :=
  s2Qm jStd u z (x, 0) ((ContinuousLinearMap.apply ℝ E2 (Module.finBasis ℝ E2 l)).comp
      (fderiv ℝ (s2BT J u z η₀) x)) e +
    s2RCL Z₀ u z x e (s2BT J u z η₀ x (Module.finBasis ℝ E2 l))

variable (u) in
/-- `W_l(x) e = Θ̃(U x)⁻¹ V_l(x) e`. -/
def s2EtaWJ (z : S2) (l : Fin (Module.finrank ℝ E2)) (x e : E2) : E2 :=
  Ring.inverse (s2ThT J (u z) (s2U u z x)) (s2EtaVJ J u Z₀ η₀ z l x e)

variable {A} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hA : DiscsInCharts A)

variable (A) in
/-- **The coefficient** of `rec_{i,l}` in the block `(i, d, k)`. -/
def s2EtaCoefJ (i : Fin A.nd) (d : Fin 2) (k l : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) : ℝ :=
  discCut p * (NcAny.pG (s2gP J u (A.center i) (A.ε i) (s2BlkEps J hu hA) k d)
      (Sum.inr l) (s2EtaY A η₀ i p) +
    ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
      NcAny.pG (s2gQ J u (A.center i) (A.ε i) (s2BlkEps J hu hA) k d t.1 t.2)
        (Sum.inr l) (s2EtaY A η₀ i p) * s2EtaR A η₀ i t p -
    crd k (s2EtaWJ J u Z₀ η₀ (A.center i) l (sphere3.place (A.center i) (A.ε i) p)
      (EuclideanSpace.single d 1)))

variable {Z₀ η₀} (hZ : IsDiscSmooth Z₀)

lemma tsupport_s2EtaCoefJ (i : Fin A.nd) (d : Fin 2) (k l : Fin (Module.finrank ℝ E2)) :
    tsupport (s2EtaCoefJ J A Z₀ η₀ hu hA i d k l) ⊆ idCC.K :=
  (tsupport_mul_subset_left).trans tsupport_discCut_KP

variable (η₀) in
/-- The open set of the strip where `U` is defined and `C̃` is smooth, for `J`. -/
def s2EtaUJ (i : Fin A.nd) : Set (ℝ × ℝ) :=
  sphere3.place (A.center i) (A.ε i) ⁻¹' s2UDom u (A.center i) ∩
    (fun p => (sphere3.place (A.center i) (A.ε i) p,
      s2C u (A.center i) η₀ (sphere3.place (A.center i) (A.ε i) p))) ⁻¹'
        s2Good J u (A.center i)

variable (hη : ∀ z : S2, ContDiffOn ℝ ∞ (s2C u z η₀) (s2UDom u z))

include hu hη in
lemma isOpen_s2EtaUJ (i : Fin A.nd) : IsOpen (s2EtaUJ J η₀ i) :=
  ContinuousOn.isOpen_inter_preimage
    (fun _ hp => ((contDiff_place (X := sphere3) _ _).continuous.continuousAt.prodMk
      (contDiffAt_s2C_place hu hη i hp).continuousAt).continuousWithinAt)
    (isOpen_placeU hu i) (isOpen_s2Good hu)

set_option maxRecDepth 10000 in
include hu hη hZ in
lemma contDiffAt_s2EtaVJ (i : Fin A.nd) (d : Fin 2)
    (k l : Fin (Module.finrank ℝ E2)) {p : ℝ × ℝ} (hp : p ∈ s2EtaUJ J η₀ i) :
    ContDiffAt ℝ ∞ (fun p => crd k (s2EtaVJ J u Z₀ η₀ (A.center i) l
      (sphere3.place (A.center i) (A.ε i) p) (EuclideanSpace.single d 1))) p := by
  set z := A.center i
  set pl := sphere3.place (A.center i) (A.ε i)
  have hpl : ContDiff ℝ ∞ pl := contDiff_place (X := sphere3) _ _
  have hO := isOpen_placeU hu i
  have hp1 : p ∈ pl ⁻¹' s2UDom u z := hp.1
  have hCT : ContDiffAt ℝ ∞ (s2BT J u z η₀) (pl p) := s2_contDiffAt_BT hu hη z hp.2
  have hdCT : ContDiffAt ℝ ∞ (fderiv ℝ (s2BT J u z η₀)) (pl p) :=
    hCT.fderiv_right (m := ∞) (by simp)
  have hJ := contDiff_s2J jStd z
  have hJ' := contDiff_s2J jStd (u z)
  have hU : ContDiffAt ℝ ∞ (fun p => s2U u z (pl p)) p :=
    ((contDiffOn_s2U hu z).contDiffAt ((isOpen_s2UDom hu.continuous z).mem_nhds hp1)).comp p
      hpl.contDiffAt
  have hL : ContDiffAt ℝ ∞ (fun p => (ContinuousLinearMap.apply ℝ E2
      (Module.finBasis ℝ E2 l)).comp (fderiv ℝ (s2BT J u z η₀) (pl p))) p :=
    contDiffAt_const.clm_comp (hdCT.comp p hpl.contDiffAt)
  set Lf : ℝ × ℝ → E2 →L[ℝ] E2 := fun p => (ContinuousLinearMap.apply ℝ E2
    (Module.finBasis ℝ E2 l)).comp (fderiv ℝ (s2BT J u z η₀) (pl p)) with hLf
  have hQ : ContDiffAt ℝ ∞ (fun p => s2Qm jStd u z (pl p, 0) (Lf p)
      (EuclideanSpace.single d 1)) p := by
    have e : (fun p => s2Qm jStd u z (pl p, 0) (Lf p) (EuclideanSpace.single d 1)) = fun p =>
        ((1 / 2 : ℝ) • (Lf p + s2J jStd (u z) (s2U u z (pl p)) ∘L Lf p ∘L s2J jStd z (pl p)))
          (EuclideanSpace.single d 1) :=
      funext fun p => by erw [s2Qm_zero]
    rw [e]
    have hJp : ContDiffAt ℝ ∞ (fun p => s2J jStd z (pl p)) p := (hJ.comp hpl).contDiffAt
    have hJp' : ContDiffAt ℝ ∞ (fun p => s2J jStd (u z) (s2U u z (pl p))) p :=
      hJ'.contDiffAt.comp p hU
    exact ((hL.add (hJp'.clm_comp (hL.clm_comp hJp))).const_smul (1 / 2 : ℝ)).clm_apply
      contDiffAt_const
  have hR : ContDiffAt ℝ ∞ (fun p => crd k (s2RCL Z₀ u z (pl p) (EuclideanSpace.single d 1)
      (s2BT J u z η₀ (pl p) (Module.finBasis ℝ E2 l)))) p := by
    have e : (fun p => crd k (s2RCL Z₀ u z (pl p) (EuclideanSpace.single d 1)
        (s2BT J u z η₀ (pl p) (Module.finBasis ℝ E2 l)))) = fun p =>
        ∑ m, crd m (s2BT J u z η₀ (pl p) (Module.finBasis ℝ E2 l)) *
          crd k (s2RCL Z₀ u z (pl p) (EuclideanSpace.single d 1) (Module.finBasis ℝ E2 m)) :=
      funext fun p => by
        conv_lhs => rw [← crd_basis_sum (s2BT J u z η₀ (pl p) (Module.finBasis ℝ E2 l))]
        rw [map_sum, map_sum]
        exact Finset.sum_congr rfl fun m _ => by
          rw [map_smul, map_smul, smul_eq_mul]
    rw [e]
    refine ContDiffAt.sum fun m _ => ?_
    have h1 : ContDiffAt ℝ ∞ (fun p => crd m (s2BT J u z η₀ (pl p)
        (Module.finBasis ℝ E2 l))) p :=
      (crdL m).contDiff.contDiffAt.comp p
        (((hCT.comp p hpl.contDiffAt)).clm_apply contDiffAt_const)
    have h2 : ContDiffAt ℝ ∞ (fun p => crd k (s2RCL Z₀ u z (pl p) (EuclideanSpace.single d 1)
        (Module.finBasis ℝ E2 m))) p :=
      (contDiffOn_crd_s2RCL hu hZ i k (Module.finBasis ℝ E2 m)
        (EuclideanSpace.single d 1)).contDiffAt (hO.mem_nhds hp1)
    exact h1.mul h2
  have e : (fun p => crd k (s2EtaVJ J u Z₀ η₀ z l (pl p) (EuclideanSpace.single d 1))) =
      fun p => crdL k (s2Qm jStd u z (pl p, 0) (Lf p) (EuclideanSpace.single d 1)) +
      crd k (s2RCL Z₀ u z (pl p) (EuclideanSpace.single d 1)
        (s2BT J u z η₀ (pl p) (Module.finBasis ℝ E2 l))) :=
    funext fun p => by unfold s2EtaVJ; exact map_add (crd k) _ _
  rw [e]
  exact ((crdL k).contDiff.contDiffAt.comp p hQ).add hR

variable {J} (hΘ : S2ThUnit J)

include hu hη hZ hΘ in
lemma contDiffAt_s2EtaWJ (i : Fin A.nd) (d : Fin 2)
    (k l : Fin (Module.finrank ℝ E2)) {p : ℝ × ℝ} (hp : p ∈ s2EtaUJ J η₀ i) :
    ContDiffAt ℝ ∞ (fun p => crd k (s2EtaWJ J u Z₀ η₀ (A.center i) l
      (sphere3.place (A.center i) (A.ε i) p) (EuclideanSpace.single d 1))) p := by
  set z := A.center i
  set pl := sphere3.place (A.center i) (A.ε i)
  have hpl : ContDiff ℝ ∞ pl := contDiff_place (X := sphere3) _ _
  have hp1 : p ∈ pl ⁻¹' s2UDom u z := hp.1
  have hU : ContDiffAt ℝ ∞ (fun p => s2U u z (pl p)) p :=
    ((contDiffOn_s2U hu z).contDiffAt ((isOpen_s2UDom hu.continuous z).mem_nhds hp1)).comp p
      hpl.contDiffAt
  obtain ⟨T, hT⟩ := isUnit_s2ThT_U u hΘ hp1
  have hI : ContDiffAt ℝ ∞ (fun p => Ring.inverse (s2ThT J (u z) (s2U u z (pl p)))) p := by
    have h2 : ContDiffAt ℝ ∞ Ring.inverse (s2ThT J (u z) (s2U u z (pl p))) := by
      rw [← hT]; exact contDiffAt_ringInverse ℝ (n := ∞) T
    exact (h2.comp _ (contDiff_s2ThT J (u z)).contDiffAt).comp p hU
  have e : (fun p => crd k (s2EtaWJ J u Z₀ η₀ z l (pl p) (EuclideanSpace.single d 1))) =
      fun p => ∑ m, crd m (s2EtaVJ J u Z₀ η₀ z l (pl p) (EuclideanSpace.single d 1)) *
        crd k (Ring.inverse (s2ThT J (u z) (s2U u z (pl p))) (Module.finBasis ℝ E2 m)) :=
    funext fun p => by
      unfold s2EtaWJ
      conv_lhs => rw [← crd_basis_sum (s2EtaVJ J u Z₀ η₀ z l (pl p) (EuclideanSpace.single d 1))]
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [map_smul, map_smul, smul_eq_mul]
  rw [e]
  refine ContDiffAt.sum fun m _ => ?_
  exact (contDiffAt_s2EtaVJ J hu hZ hη i d m l hp).mul
    ((crdL k).contDiff.contDiffAt.comp p (hI.clm_apply contDiffAt_const))

variable (hs : S2EtaSmall J hu hA η₀)

omit hZ hη hΘ in
lemma closedDisc_sub_s2EtaUJ (hs' : S2EtaSmall J hu hA η₀) (i : Fin A.nd) :
    closedDisc ⊆ s2EtaUJ J η₀ i := by
  intro p hp
  obtain ⟨h1, -⟩ := hs' i p (closedDisc_sub_KP hp)
  exact ⟨h1.1.1, h1.1, h1.2.1⟩

include hη hs hZ hΘ in
/-- **The coefficients are smooth.** -/
theorem contDiff_s2EtaCoefJ (i : Fin A.nd) (d : Fin 2)
    (k l : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (s2EtaCoefJ J A Z₀ η₀ hu hA i d k l) := by
  have hG := contDiff_s2gP J u (A.center i) (A.ε i) _ hu (s2BlkEps_pos J hu hA)
    (s2BlkEps_spec J hu hA i) k d
  have hGQ := fun t : Fin 2 × Fin (Module.finrank ℝ E2) => contDiff_s2gQ J u (A.center i)
    (A.ε i) _ hu (s2BlkEps_pos J hu hA) (s2BlkEps_spec J hu hA i) k d t.1 t.2
  have hf : ContDiffOn ℝ ∞ (fun p =>
      NcAny.pG (s2gP J u (A.center i) (A.ε i) (s2BlkEps J hu hA) k d) (Sum.inr l)
        (s2EtaY A η₀ i p) +
      ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
        NcAny.pG (s2gQ J u (A.center i) (A.ε i) (s2BlkEps J hu hA) k d t.1 t.2)
          (Sum.inr l) (s2EtaY A η₀ i p) * s2EtaR A η₀ i t p -
      crd k (s2EtaWJ J u Z₀ η₀ (A.center i) l (sphere3.place (A.center i) (A.ε i) p)
        (EuclideanSpace.single d 1))) (s2EtaUJ J η₀ i) := fun p hp =>
    ((((NcAny.contDiff_pG hG _).contDiffAt.comp p (contDiffAt_s2EtaY hu hη i hp.1)).add
      (ContDiffAt.sum fun t _ =>
        ((NcAny.contDiff_pG (hGQ t) _).contDiffAt.comp p
          (contDiffAt_s2EtaY hu hη i hp.1)).mul (contDiffAt_s2EtaR hu hη i t hp.1))).sub
      (contDiffAt_s2EtaWJ hu hZ hη hΘ i d k l hp)).contDiffWithinAt
  exact s2_contDiff_mul_of_closed contDiff_discCut (fun p hp => discCut_eq_zero hp)
    isCompact_closedDisc.isClosed (isOpen_s2EtaUJ J hu hη i) (closedDisc_sub_s2EtaUJ hu hA hs i)
    hf

end Coef

end S2J

end S2DegLin

end GWMemoir
