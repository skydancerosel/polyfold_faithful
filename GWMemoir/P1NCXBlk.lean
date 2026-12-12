import GWMemoir.S2DegEtaIdx
import GWMemoir.S2QRegMain

/-!
# The linearization of the section `f_u` for a general local addition of `S²`, at a point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118), for `f_u` (`GWMemoir.S2Q.qF`, (4.2), p. 102) with `Q = S²`, an almost complex structure
`J` and an arbitrary local addition `L`, at a smooth centre `u` on `sphere3`.  The disc block
`(i, d, k)` of `GWMemoir.S2Q.qBlkL` is `β · P_{kd}(a, rec v) + ∑_{d', l} Q_{kdd'l}(a, rec v) ·
ru_{d'l}(v)`; its derivative at `v₀` is

  `h ↦ β ∑_l ∂_{c_l} P_{kd}(a, rec v₀) rec_l h + ∑_{d', l} (Q_{kdd'l}(a, rec v₀) ru_{d'l} h +
    (∑_m ∂_{c_m} Q_{kdd'l}(a, rec v₀) rec_m h) ru_{d'l} v₀)`.

* `p1ncxDPv`, `p1ncxDQv`, `p1ncxDBlkv`, `p1ncxDLv`: these derivatives;
* **`p1ncx_hasFDerivAt_qBlkL`**: `qBlkL n` has the derivative `p1ncxDLv n v₀` at every `v₀`;
* **`p1ncx_coeFn_DBlkv`**: the derivative pointwise;
* `p1ncxDFv`, **`p1ncx_hasFDerivAt_qF`**: on the ball `‖x₀‖ < qRad`, `f_u` has the derivative
  `p1ncxDFv` at `x₀`;
* **`p1ncx_derivOpAt_qF`**: the linearization operator at a smooth point of the ball has
  level-`0` map `p1ncxDFv`.

For the radial local addition this is `GWMemoir.S2DegEtaBlk`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open S2Q

variable (J : AlmostComplexStructure E2 S2) (L : LocalAddition E2 S2) {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {A : SectionAtlas (E := E2) sphere3 u}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-! ## 1. The derivative of the block map -/

section Blk

/-- The derivative at `v₀` of `v ↦ P_{kd}(a, rec_i v)`. -/
def p1ncxDPv (n : ℕ) (v₀ : (blocks A δ h0 hmono) n) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) (d : Fin 2) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (NcAny.dCompHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_qgP J L u (A.center i) (A.ε i) _ hu (qBlkEps_pos J L hu hA)
        (qBlkEps_spec J L hu hA i) k d)
    (s2aT δ h0 hmono n) (S2DegLin.s2recTL hu hA G δ h0 hmono n i v₀)).comp (S2DegLin.s2recTL hu hA G δ h0 hmono n i)

/-- The derivative at `v₀` of `v ↦ Q_{kdd'l}(a, rec_i v)`. -/
def p1ncxDQv (n : ℕ) (v₀ : (blocks A δ h0 hmono) n) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) (d d' : Fin 2) (l : Fin (Module.finrank ℝ E2)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (NcAny.dCompHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_qgQ J L u (A.center i) (A.ε i) _ hu (qBlkEps_pos J L hu hA)
        (qBlkEps_spec J L hu hA i) k d d' l)
    (s2aT δ h0 hmono n) (S2DegLin.s2recTL hu hA G δ h0 hmono n i v₀)).comp (S2DegLin.s2recTL hu hA G δ h0 hmono n i)

theorem p1ncx_hasFDerivAt_cP (n : ℕ) (v₀ : (blocks A δ h0 hmono) n) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) (d : Fin 2) :
    HasFDerivAt (fun v : (blocks A δ h0 hmono) n => qcP J L hu hA G δ h0 hmono n v i k d)
      (p1ncxDPv J L hu hA G δ h0 hmono n v₀ i k d) v₀ :=
  (NcAny.hasFDerivAt_compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_qgP J L u (A.center i) (A.ε i) _ hu (qBlkEps_pos J L hu hA)
        (qBlkEps_spec J L hu hA i) k d)
    (qgP_zero J L u (A.center i) (A.ε i) _ k d) (s2aT δ h0 hmono n)
    (S2DegLin.s2recTL hu hA G δ h0 hmono n i v₀)).comp v₀ (S2DegLin.s2recTL hu hA G δ h0 hmono n i).hasFDerivAt

theorem p1ncx_hasFDerivAt_cQ (n : ℕ) (v₀ : (blocks A δ h0 hmono) n) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) (d d' : Fin 2) (l : Fin (Module.finrank ℝ E2)) :
    HasFDerivAt (fun v : (blocks A δ h0 hmono) n => qcQ J L hu hA G δ h0 hmono n v i k d d' l)
      (p1ncxDQv J L hu hA G δ h0 hmono n v₀ i k d d' l) v₀ :=
  (NcAny.hasFDerivAt_compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_qgQ J L u (A.center i) (A.ε i) _ hu (qBlkEps_pos J L hu hA)
        (qBlkEps_spec J L hu hA i) k d d' l)
    (qgQ_zero J L u (A.center i) (A.ε i) _ k d d' l) (s2aT δ h0 hmono n)
    (S2DegLin.s2recTL hu hA G δ h0 hmono n i v₀)).comp v₀ (S2DegLin.s2recTL hu hA G δ h0 hmono n i).hasFDerivAt

/-- **The derivative at `v₀` of the disc block `o = (i, d, k)`.** -/
def p1ncxDBlkv (n : ℕ) (v₀ : (blocks A δ h0 hmono) n) (o : Ix A) :
    (blocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (s2cutL δ h0 hmono n).comp (p1ncxDPv J L hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1) +
    ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
      ((ncBlock_mulL δ h0 hmono n (qcQ J L hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 t.1 t.2)).comp
          (qruL hu hA G δ h0 hmono n (o.1, t.1, t.2)) +
        ((ncBlock_mulL δ h0 hmono n).flip (qruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v₀)).comp
          (p1ncxDQv J L hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 t.1 t.2))

theorem p1ncx_hasFDerivAt_blk (n : ℕ) (v₀ : (blocks A δ h0 hmono) n) (o : Ix A) :
    HasFDerivAt (fun v : (blocks A δ h0 hmono) n => qblk J L hu hA G δ h0 hmono n v o)
      (p1ncxDBlkv J L hu hA G δ h0 hmono n v₀ o) v₀ := by
  have h1 := (s2cutL δ h0 hmono n).hasFDerivAt.comp v₀
    (p1ncx_hasFDerivAt_cP J L hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1)
  have h2 : ∀ t : Fin 2 × Fin (Module.finrank ℝ E2), HasFDerivAt
      (fun v : (blocks A δ h0 hmono) n => ncBlock_mulL δ h0 hmono n
        (qcQ J L hu hA G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2)
        (qruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v))
      ((ncBlock_mulL δ h0 hmono n (qcQ J L hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 t.1 t.2)).comp
          (qruL hu hA G δ h0 hmono n (o.1, t.1, t.2)) +
        ((ncBlock_mulL δ h0 hmono n).flip (qruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v₀)).comp
          (p1ncxDQv J L hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 t.1 t.2)) v₀ := fun t => by
    have h := (ncBlock_mulL δ h0 hmono n).hasFDerivAt_of_bilinear
      (p1ncx_hasFDerivAt_cQ J L hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 t.1 t.2)
      (qruL hu hA G δ h0 hmono n (o.1, t.1, t.2)).hasFDerivAt
    exact h.congr_fderiv (ContinuousLinearMap.ext fun w => rfl)
  exact h1.add (HasFDerivAt.fun_sum fun t _ => h2 t)

/-- **The derivative at `v₀` of the block map on level `n`.** -/
def p1ncxDLv (n : ℕ) (v₀ : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => p1ncxDBlkv J L hu hA G δ h0 hmono n v₀ o).prod 0

/-- **`qBlkL n` has the derivative `p1ncxDLv n v₀` at `v₀`.** -/
theorem p1ncx_hasFDerivAt_qBlkL (n : ℕ) (v₀ : (blocks A δ h0 hmono) n) :
    HasFDerivAt (qBlkL J L hu hA G δ h0 hmono n) (p1ncxDLv J L hu hA G δ h0 hmono n v₀) v₀ := by
  have h1 : HasFDerivAt (fun v : (blocks A δ h0 hmono) n => fun o : Ix A =>
      qblk J L hu hA G δ h0 hmono n v o)
      (ContinuousLinearMap.pi fun o => p1ncxDBlkv J L hu hA G δ h0 hmono n v₀ o) v₀ :=
    hasFDerivAt_pi.2 fun o => p1ncx_hasFDerivAt_blk J L hu hA G δ h0 hmono n v₀ o
  exact h1.prodMk (hasFDerivAt_const _ _)

lemma p1ncx_yPt_ae (n : ℕ) (v₀ : (blocks A δ h0 hmono) n) (i : Fin A.nd) :
    ∀ᵐ x ∂cyl, (Sum.elim (fun m => H.val (s2aT δ h0 hmono n m) x) fun l =>
      H.val (S2DegLin.s2recTL hu hA G δ h0 hmono n i v₀ l) x) = qyPt hu hA G δ h0 hmono n v₀ i x := by
  filter_upwards [coeFn_s2aT δ h0 hmono n] with x h2
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

lemma p1ncx_coeFn_DPv (n : ℕ) (v₀ h : (blocks A δ h0 hmono) n) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) (d : Fin 2) :
    (H.val (p1ncxDPv J L hu hA G δ h0 hmono n v₀ i k d h) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ∑ l, NcAny.pG (qgP J L u (A.center i) (A.ε i) (qBlkEps J L hu hA) k d) (Sum.inr l)
        (qyPt hu hA G δ h0 hmono n v₀ i x) * H.val (qrecT hu hA G δ h0 hmono n h i l) x := by
  filter_upwards [NcAny.val_dCompHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_qgP J L u (A.center i) (A.ε i) _ hu (qBlkEps_pos J L hu hA)
        (qBlkEps_spec J L hu hA i) k d)
    (s2aT δ h0 hmono n) (S2DegLin.s2recTL hu hA G δ h0 hmono n i v₀) (S2DegLin.s2recTL hu hA G δ h0 hmono n i h),
    p1ncx_yPt_ae hu hA G δ h0 hmono n v₀ i] with x h1 h2
  refine h1.trans ?_
  rw [h2]
  rfl

lemma p1ncx_coeFn_DQv (n : ℕ) (v₀ h : (blocks A δ h0 hmono) n) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) (d d' : Fin 2) (l : Fin (Module.finrank ℝ E2)) :
    (H.val (p1ncxDQv J L hu hA G δ h0 hmono n v₀ i k d d' l h) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ∑ m, NcAny.pG (qgQ J L u (A.center i) (A.ε i) (qBlkEps J L hu hA) k d d' l) (Sum.inr m)
        (qyPt hu hA G δ h0 hmono n v₀ i x) * H.val (qrecT hu hA G δ h0 hmono n h i m) x := by
  filter_upwards [NcAny.val_dCompHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_qgQ J L u (A.center i) (A.ε i) _ hu (qBlkEps_pos J L hu hA)
        (qBlkEps_spec J L hu hA i) k d d' l)
    (s2aT δ h0 hmono n) (S2DegLin.s2recTL hu hA G δ h0 hmono n i v₀) (S2DegLin.s2recTL hu hA G δ h0 hmono n i h),
    p1ncx_yPt_ae hu hA G δ h0 hmono n v₀ i] with x h1 h2
  refine h1.trans ?_
  rw [h2]
  rfl

/-- **The derivative at `v₀` pointwise.** -/
theorem p1ncx_coeFn_DBlkv (n : ℕ) (v₀ h : (blocks A δ h0 hmono) n) (o : Ix A) :
    (H.val (p1ncxDBlkv J L hu hA G δ h0 hmono n v₀ o h) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      discCut x * ∑ l, NcAny.pG
          (qgP J L u (A.center o.1) (A.ε o.1) (qBlkEps J L hu hA) o.2.2 o.2.1) (Sum.inr l)
          (qyPt hu hA G δ h0 hmono n v₀ o.1 x) * H.val (qrecT hu hA G δ h0 hmono n h o.1 l) x +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
          (qgQ J L u (A.center o.1) (A.ε o.1) (qBlkEps J L hu hA) o.2.2 o.2.1 t.1 t.2
              (qyPt hu hA G δ h0 hmono n v₀ o.1 x) *
            H.val (qruL hu hA G δ h0 hmono n (o.1, t.1, t.2) h) x +
          (∑ m, NcAny.pG (qgQ J L u (A.center o.1) (A.ε o.1) (qBlkEps J L hu hA) o.2.2 o.2.1
              t.1 t.2) (Sum.inr m) (qyPt hu hA G δ h0 hmono n v₀ o.1 x) *
              H.val (qrecT hu hA G δ h0 hmono n h o.1 m) x) *
            H.val (qruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v₀) x) := by
  set Q := fun t : Fin 2 × Fin (Module.finrank ℝ E2) =>
    ncBlock_mulL δ h0 hmono n (qcQ J L hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 t.1 t.2)
      (qruL hu hA G δ h0 hmono n (o.1, t.1, t.2) h)
  set R := fun t : Fin 2 × Fin (Module.finrank ℝ E2) =>
    ncBlock_mulL δ h0 hmono n (p1ncxDQv J L hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 t.1 t.2 h)
      (qruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v₀)
  have e : p1ncxDBlkv J L hu hA G δ h0 hmono n v₀ o h =
      s2cutL δ h0 hmono n (p1ncxDPv J L hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 h) +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), (Q t + R t) := by
    simp only [p1ncxDBlkv, Q, R, _root_.add_apply, _root_.sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  filter_upwards [val_add_ae ((s2cutL δ h0 hmono n)
        (p1ncxDPv J L hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 h))
      (∑ t : Fin 2 × Fin (Module.finrank ℝ E2), (Q t + R t)),
    coeFn_s2cutL δ h0 hmono n (p1ncxDPv J L hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 h),
    p1ncx_coeFn_DPv J L hu hA G δ h0 hmono n v₀ h o.1 o.2.2 o.2.1,
    s2_coeFn_sumH fun t : Fin 2 × Fin (Module.finrank ℝ E2) => Q t + R t,
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) => val_add_ae (Q t) (R t),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) => ncBlock_val_mulL δ h0 hmono n
      (qcQ J L hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 t.1 t.2)
      (qruL hu hA G δ h0 hmono n (o.1, t.1, t.2) h),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) => ncBlock_val_mulL δ h0 hmono n
      (p1ncxDQv J L hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 t.1 t.2 h)
      (qruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v₀),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) =>
      coeFn_qcQ J L hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 t.1 t.2,
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) =>
      p1ncx_coeFn_DQv J L hu hA G δ h0 hmono n v₀ h o.1 o.2.2 o.2.1 t.1 t.2] with
    x h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [e, h1, h2, h3, h4]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [h5 t, h6 t, h7 t, h8 t, h9 t]

end Blk

/-! ## 2. The derivative of `f_u` on the ball -/

section Sec

variable {x₀ : (qSecSc hu hA δ h0 hmono) 0}

lemma p1ncx_hasFDerivAt_qBlkL_sec :
    HasFDerivAt (fun x : (qSecSc hu hA δ h0 hmono) 0 => qBlkL J L hu hA G δ h0 hmono 0 x.1)
      ((p1ncxDLv J L hu hA G δ h0 hmono 0 x₀.1).comp (S2DegLin.s2SecIn hu hA δ h0 hmono)) x₀ :=
  (p1ncx_hasFDerivAt_qBlkL J L hu hA G δ h0 hmono 0 x₀.1).comp x₀
    (S2DegLin.s2SecIn hu hA δ h0 hmono).hasFDerivAt

lemma p1ncx_hasFDerivAt_qF_val (hx₀ : x₀ ∈ ball 0 (qRad hu hA J L)) :
    HasFDerivAt (fun x => (qF J L hu hA G δ h0 hmono x).1)
      ((p1ncxDLv J L hu hA G δ h0 hmono 0 x₀.1).comp (S2DegLin.s2SecIn hu hA δ h0 hmono)) x₀ := by
  refine (p1ncx_hasFDerivAt_qBlkL_sec J L hu hA G δ h0 hmono).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hx₀] with x hx
  exact qF_eq_ball J L hu hA G δ h0 hmono hx

/-- **On the ball, the projection `Φ` leaves the derivative of the block map unchanged.** -/
theorem p1ncx_qPhi_DLv (hx₀ : x₀ ∈ ball 0 (qRad hu hA J L)) (v : (qSecSc hu hA δ h0 hmono) 0) :
    qPhi J hu hA δ h0 hmono 0 (p1ncxDLv J L hu hA G δ h0 hmono 0 x₀.1 v.1) =
      p1ncxDLv J L hu hA G δ h0 hmono 0 x₀.1 v.1 := by
  have h1 : HasFDerivAt (fun x => (qF J L hu hA G δ h0 hmono x).1)
      ((qPhi J hu hA δ h0 hmono 0).comp
        ((p1ncxDLv J L hu hA G δ h0 hmono 0 x₀.1).comp (S2DegLin.s2SecIn hu hA δ h0 hmono))) x₀ :=
    (qPhi J hu hA δ h0 hmono 0).hasFDerivAt.comp x₀
        (p1ncx_hasFDerivAt_qBlkL_sec J L hu hA G δ h0 hmono)
  exact congrArg (fun T => T v) (h1.unique (p1ncx_hasFDerivAt_qF_val J L hu hA G δ h0 hmono hx₀))

lemma p1ncx_DLv_mem_level (hx₀ : x₀ ∈ ball 0 (qRad hu hA J L))
    (v : (qSecSc hu hA δ h0 hmono) 0) :
    p1ncxDLv J L hu hA G δ h0 hmono 0 x₀.1 v.1 ∈
      (fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) 0 := by
  rw [← p1ncx_qPhi_DLv J L hu hA G δ h0 hmono hx₀ v, ScBanach.mem_levelSub, toBase_qPhi]
  exact qPhi_mem J hu hA δ h0 hmono _

/-- **The linearization `D f_u(x₀)`** on level `0`, for `x₀` in the ball. -/
def p1ncxDFv (hx₀ : x₀ ∈ ball 0 (qRad hu hA J L)) :
    (qSecSc hu hA δ h0 hmono) 0 →L[ℝ] (qFibSc J hu hA δ h0 hmono) 0 :=
  ((p1ncxDLv J L hu hA G δ h0 hmono 0 x₀.1).comp (S2DegLin.s2SecIn hu hA δ h0 hmono)).codRestrict _
    (p1ncx_DLv_mem_level J L hu hA G δ h0 hmono hx₀)

lemma p1ncx_val_DFv (hx₀ : x₀ ∈ ball 0 (qRad hu hA J L)) (v : (qSecSc hu hA δ h0 hmono) 0) :
    (p1ncxDFv J L hu hA G δ h0 hmono hx₀ v).1 = p1ncxDLv J L hu hA G δ h0 hmono 0 x₀.1 v.1 :=
  rfl

/-- **`f_u` has the derivative `p1ncxDFv` at every `x₀` of the ball.** -/
theorem p1ncx_hasFDerivAt_qF (hx₀ : x₀ ∈ ball 0 (qRad hu hA J L)) :
    HasFDerivAt (qF J L hu hA G δ h0 hmono) (p1ncxDFv J L hu hA G δ h0 hmono hx₀) x₀ := by
  refine hasFDerivAt_of_isometry_comp
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) 0).subtypeₗᵢ ?_
  exact (p1ncx_hasFDerivAt_qF_val J L hu hA G δ h0 hmono hx₀).congr_fderiv
    (ContinuousLinearMap.ext fun _ => rfl)

/-- **The linearization operator at a smooth point of the ball** has level-`0` map
`p1ncxDFv`. -/
theorem p1ncx_derivOpAt_qF {x : (qSecSc hu hA δ h0 hmono) 1}
    (hx : x ∈ (qSecSc hu hA δ h0 hmono).lvlSet univ 1)
    (hs : x ∈ (qSecSc hu hA δ h0 hmono).smoothLvl 1)
    (hb : (qSecSc hu hA δ h0 hmono).toBase 1 x ∈ ball 0 (qRad hu hA J L)) :
    derivOpAt (isScSmooth_qF J L hu hA G δ h0 hmono) hx hs 0 =
      p1ncxDFv J L hu hA G δ h0 hmono hb := by
  rw [derivOpAt_zero]
  exact scDeriv_eq_of_hasFDerivAt (S2DegLin.s2_relOpen_univ hu hA δ h0 hmono)
    (isScSmooth_qF J L hu hA G δ h0 hmono).isSc1 hx (p1ncx_hasFDerivAt_qF J L hu hA G δ h0 hmono hb)

end Sec

end GWMemoir
