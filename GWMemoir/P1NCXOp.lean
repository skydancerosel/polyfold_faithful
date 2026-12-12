import GWMemoir.P1NCXMul

/-!
# The zeroth-order part at a small smooth `η₀` for a general local addition of `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) at a smooth point `η₀` of the ball, for `f_u` (`GWMemoir.S2Q.qF`) with `Q = S²`,
`J = jStd`, an arbitrary local addition `L`, at a smooth centre `u` on `sphere3`.  With the point
read in the chart at the centre `zᵢ` of disc `i` and the value in the chart at `u(zᵢ)`,
`Y(p) = (a(p), χ(p) c̃₀(place p))` and `R_{d'l}(p) = ε⁻¹ ∂_{d'} c_{i,l}(η₀)(p)`
(`GWMemoir.S2DegLin.s2EtaY`, `GWMemoir.S2DegLin.s2EtaR`), the coefficient of `rec_{i,l}` in the
block `(i, d, k)` of `D f_u(η₀) − D_Z ∘ C` is

  `β · (∂_{c_l} P_{kd}(Y) + ∑_{d', l'} ∂_{c_l} Q_{kdd'l'}(Y) R_{d'l'} − e_k*(W_l(place p) e_d))`,
  `W_l(x) = Q(x, 0)(w ↦ DC̃(x) w b_l) + R̃_u(x)(·)(C̃(x) b_l)`  (`p1ncxEtaW`),

with `P`, `Q` the coefficients `GWMemoir.S2Q.qgP`, `GWMemoir.S2Q.qgQ` of `L`.  These are smooth
with support in `KP` (**`p1ncx_contDiff_EtaCoef`**), as the coefficients of a block multiplier
`GWMemoir.S2DegLin.s2MulL`.

For the radial local addition this is `GWMemoir.S2DegEtaOp`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open S2Q

section Coef

variable (L : LocalAddition E2 S2) {u : sphere3.S → S2} (A : SectionAtlas (E := E2) sphere3 u)
  (Z₀ : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2) (η₀ : Section E2 sphere3)

variable (u) in
/-- `W_l(x) e = Q(x, 0)(w ↦ DC̃(x) w b_l) e + R̃_u(x)(e)(C̃(x) b_l)`. -/
def p1ncxEtaW (z : S2) (l : Fin (Module.finrank ℝ E2)) (x e : E2) : E2 :=
  S2DegLin.s2Qm jStd u z (x, 0) ((ContinuousLinearMap.apply ℝ E2 (Module.finBasis ℝ E2 l)).comp
      (fderiv ℝ (p1ncxCT L u z η₀) x)) e +
    S2DegLin.s2RCL Z₀ u z x e (p1ncxCT L u z η₀ x (Module.finBasis ℝ E2 l))

variable {A} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hA : DiscsInCharts A)

variable (A) in
/-- **The coefficient** of `rec_{i,l}` in the block `(i, d, k)`. -/
def p1ncxEtaCoef (i : Fin A.nd) (d : Fin 2) (k l : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) : ℝ :=
  discCut p * (NcAny.pG (qgP jStd L u (A.center i) (A.ε i) (qBlkEps jStd L hu hA) k d)
      (Sum.inr l) (S2DegLin.s2EtaY A η₀ i p) +
    ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
      NcAny.pG (qgQ jStd L u (A.center i) (A.ε i) (qBlkEps jStd L hu hA) k d t.1 t.2)
        (Sum.inr l) (S2DegLin.s2EtaY A η₀ i p) * S2DegLin.s2EtaR A η₀ i t p -
    crd k (p1ncxEtaW L u Z₀ η₀ (A.center i) l (sphere3.place (A.center i) (A.ε i) p)
      (EuclideanSpace.single d 1)))

variable {Z₀ η₀} (hZ : IsDiscSmooth Z₀)

lemma p1ncx_tsupport_EtaCoef (i : Fin A.nd) (d : Fin 2) (k l : Fin (Module.finrank ℝ E2)) :
    tsupport (p1ncxEtaCoef L A Z₀ η₀ hu hA i d k l) ⊆ idCC.K :=
  (tsupport_mul_subset_left).trans tsupport_discCut_KP

variable (η₀) in
/-- The open set of the strip where `U` is defined and `C̃` is smooth. -/
def p1ncxEtaU (i : Fin A.nd) : Set (ℝ × ℝ) :=
  sphere3.place (A.center i) (A.ε i) ⁻¹' qUDom (E := E2) u (A.center i) ∩
    (fun p => (sphere3.place (A.center i) (A.ε i) p,
      qC u (A.center i) η₀ (sphere3.place (A.center i) (A.ε i) p))) ⁻¹'
        qGoodU jStd L u (A.center i)

variable (hη : ∀ z : S2, ContDiffOn ℝ ∞ (qC u z η₀) (qUDom (E := E2) u z))

include hu hη in
lemma p1ncx_isOpen_EtaU (i : Fin A.nd) : IsOpen (p1ncxEtaU L η₀ i) :=
  ContinuousOn.isOpen_inter_preimage
    (fun _ hp => ((contDiff_place (X := sphere3) _ _).continuous.continuousAt.prodMk
      (S2DegLin.contDiffAt_s2C_place hu hη i hp).continuousAt).continuousWithinAt)
    (S2DegLin.isOpen_placeU hu i) (isOpen_qGoodU hu)

set_option maxRecDepth 10000 in
include hu hη hZ in
lemma p1ncx_contDiffAt_EtaW (i : Fin A.nd) (d : Fin 2)
    (k l : Fin (Module.finrank ℝ E2)) {p : ℝ × ℝ} (hp : p ∈ p1ncxEtaU L η₀ i) :
    ContDiffAt ℝ ∞ (fun p => crd k (p1ncxEtaW L u Z₀ η₀ (A.center i) l
      (sphere3.place (A.center i) (A.ε i) p) (EuclideanSpace.single d 1))) p := by
  set z := A.center i
  set pl := sphere3.place (A.center i) (A.ε i)
  have hpl : ContDiff ℝ ∞ pl := contDiff_place (X := sphere3) _ _
  have hO := S2DegLin.isOpen_placeU hu i
  have hp1 : p ∈ pl ⁻¹' qUDom (E := E2) u z := hp.1
  have hCT : ContDiffAt ℝ ∞ (p1ncxCT L u z η₀) (pl p) := p1ncx_contDiffAt_CT L hu hη z hp.2
  have hdCT : ContDiffAt ℝ ∞ (fderiv ℝ (p1ncxCT L u z η₀)) (pl p) :=
    hCT.fderiv_right (m := ∞) (by simp)
  have hJ := contDiff_s2J jStd z
  have hJ' := contDiff_s2J jStd (u z)
  have hU : ContDiffAt ℝ ∞ (fun p => S2DegLin.s2U u z (pl p)) p :=
    ((S2DegLin.contDiffOn_s2U hu z).contDiffAt
      ((S2DegLin.isOpen_s2UDom hu.continuous z).mem_nhds hp1)).comp p hpl.contDiffAt
  -- the `Q` part
  have hL : ContDiffAt ℝ ∞ (fun p => (ContinuousLinearMap.apply ℝ E2
      (Module.finBasis ℝ E2 l)).comp (fderiv ℝ (p1ncxCT L u z η₀) (pl p))) p :=
    contDiffAt_const.clm_comp (hdCT.comp p hpl.contDiffAt)
  set Lf : ℝ × ℝ → E2 →L[ℝ] E2 := fun p => (ContinuousLinearMap.apply ℝ E2
    (Module.finBasis ℝ E2 l)).comp (fderiv ℝ (p1ncxCT L u z η₀) (pl p)) with hLf
  have hQ : ContDiffAt ℝ ∞ (fun p => S2DegLin.s2Qm jStd u z (pl p, 0) (Lf p)
      (EuclideanSpace.single d 1)) p := by
    have e : (fun p => S2DegLin.s2Qm jStd u z (pl p, 0) (Lf p) (EuclideanSpace.single d 1)) =
        fun p => ((1 / 2 : ℝ) • (Lf p + s2J jStd (u z) (S2DegLin.s2U u z (pl p)) ∘L Lf p ∘L
          s2J jStd z (pl p))) (EuclideanSpace.single d 1) :=
      funext fun p => by erw [S2DegLin.s2Qm_zero]
    rw [e]
    have hJp : ContDiffAt ℝ ∞ (fun p => s2J jStd z (pl p)) p := (hJ.comp hpl).contDiffAt
    have hJp' : ContDiffAt ℝ ∞ (fun p => s2J jStd (u z) (S2DegLin.s2U u z (pl p))) p :=
      hJ'.contDiffAt.comp p hU
    exact ((hL.add (hJp'.clm_comp (hL.clm_comp hJp))).const_smul (1 / 2 : ℝ)).clm_apply
      contDiffAt_const
  -- the `R̃` part
  have hR : ContDiffAt ℝ ∞ (fun p => crd k (S2DegLin.s2RCL Z₀ u z (pl p)
      (EuclideanSpace.single d 1) (p1ncxCT L u z η₀ (pl p) (Module.finBasis ℝ E2 l)))) p := by
    have e : (fun p => crd k (S2DegLin.s2RCL Z₀ u z (pl p) (EuclideanSpace.single d 1)
        (p1ncxCT L u z η₀ (pl p) (Module.finBasis ℝ E2 l)))) = fun p =>
        ∑ m, crd m (p1ncxCT L u z η₀ (pl p) (Module.finBasis ℝ E2 l)) *
          crd k (S2DegLin.s2RCL Z₀ u z (pl p) (EuclideanSpace.single d 1)
            (Module.finBasis ℝ E2 m)) :=
      funext fun p => by
        conv_lhs => rw [← crd_basis_sum (p1ncxCT L u z η₀ (pl p) (Module.finBasis ℝ E2 l))]
        rw [map_sum, map_sum]
        exact Finset.sum_congr rfl fun m _ => by
          rw [map_smul, map_smul, smul_eq_mul]
    rw [e]
    refine ContDiffAt.sum fun m _ => ?_
    have h1 : ContDiffAt ℝ ∞ (fun p => crd m (p1ncxCT L u z η₀ (pl p)
        (Module.finBasis ℝ E2 l))) p :=
      (crdL m).contDiff.contDiffAt.comp p
        (((hCT.comp p hpl.contDiffAt)).clm_apply contDiffAt_const)
    have h2 : ContDiffAt ℝ ∞ (fun p => crd k (S2DegLin.s2RCL Z₀ u z (pl p)
        (EuclideanSpace.single d 1) (Module.finBasis ℝ E2 m))) p :=
      (S2DegLin.contDiffOn_crd_s2RCL hu hZ i k (Module.finBasis ℝ E2 m)
        (EuclideanSpace.single d 1)).contDiffAt (hO.mem_nhds hp1)
    exact h1.mul h2
  have e : (fun p => crd k (p1ncxEtaW L u Z₀ η₀ z l (pl p) (EuclideanSpace.single d 1))) =
      fun p => crdL k (S2DegLin.s2Qm jStd u z (pl p, 0) (Lf p) (EuclideanSpace.single d 1)) +
        crd k (S2DegLin.s2RCL Z₀ u z (pl p) (EuclideanSpace.single d 1)
          (p1ncxCT L u z η₀ (pl p) (Module.finBasis ℝ E2 l))) :=
    funext fun p => by unfold p1ncxEtaW; exact map_add (crd k) _ _
  rw [e]
  exact ((crdL k).contDiff.contDiffAt.comp p hQ).add hR

lemma p1ncx_closedDisc_sub_EtaU (hs' : P1NCXSmall L hu hA η₀) (i : Fin A.nd) :
    closedDisc ⊆ p1ncxEtaU L η₀ i := by
  intro p hp
  obtain ⟨h1, -⟩ := hs' i p (closedDisc_sub_KP hp)
  exact ⟨h1.1.1, qRegSet_good h1⟩

variable (hs : P1NCXSmall L hu hA η₀)

include hη hs hZ in
/-- **The coefficients are smooth.** -/
theorem p1ncx_contDiff_EtaCoef (i : Fin A.nd) (d : Fin 2)
    (k l : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1ncxEtaCoef L A Z₀ η₀ hu hA i d k l) := by
  have hG := contDiff_qgP jStd L u (A.center i) (A.ε i) _ hu (qBlkEps_pos jStd L hu hA)
    (qBlkEps_spec jStd L hu hA i) k d
  have hGQ := fun t : Fin 2 × Fin (Module.finrank ℝ E2) => contDiff_qgQ jStd L u (A.center i)
    (A.ε i) _ hu (qBlkEps_pos jStd L hu hA) (qBlkEps_spec jStd L hu hA i) k d t.1 t.2
  have hf : ContDiffOn ℝ ∞ (fun p =>
      NcAny.pG (qgP jStd L u (A.center i) (A.ε i) (qBlkEps jStd L hu hA) k d) (Sum.inr l)
        (S2DegLin.s2EtaY A η₀ i p) +
      ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
        NcAny.pG (qgQ jStd L u (A.center i) (A.ε i) (qBlkEps jStd L hu hA) k d t.1 t.2)
          (Sum.inr l) (S2DegLin.s2EtaY A η₀ i p) * S2DegLin.s2EtaR A η₀ i t p -
      crd k (p1ncxEtaW L u Z₀ η₀ (A.center i) l (sphere3.place (A.center i) (A.ε i) p)
        (EuclideanSpace.single d 1))) (p1ncxEtaU L η₀ i) := fun p hp =>
    ((((NcAny.contDiff_pG hG _).contDiffAt.comp p
        (S2DegLin.contDiffAt_s2EtaY hu hη i hp.1)).add
      (ContDiffAt.sum fun t _ =>
        ((NcAny.contDiff_pG (hGQ t) _).contDiffAt.comp p
          (S2DegLin.contDiffAt_s2EtaY hu hη i hp.1)).mul
            (S2DegLin.contDiffAt_s2EtaR hu hη i t hp.1))).sub
      (p1ncx_contDiffAt_EtaW L hu hZ hη i d k l hp)).contDiffWithinAt
  exact s2_contDiff_mul_of_closed contDiff_discCut (fun p hp => discCut_eq_zero hp)
    isCompact_closedDisc.isClosed (p1ncx_isOpen_EtaU L hu hη i)
    (p1ncx_closedDisc_sub_EtaU L hu hA hs i) hf

end Coef

end GWMemoir
