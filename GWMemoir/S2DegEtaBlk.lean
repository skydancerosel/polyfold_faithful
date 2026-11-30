import GWMemoir.S2DegLinFred

/-!
# The linearization of the section at a smooth centre `u`, at a small `η`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) at a point `η` of the ball, at a smooth centre `u` on `sphere3`.  The disc block
`(i, d, k)` of `GWMemoir.S2DegLin.s2BlkL` is
`β · P_{kd}(a, rec v) + ∑_{d', l} Q_{kdd'l}(a, rec v) · ru_{d'l}(v)`; its derivative at `v₀` is

  `h ↦ β ∑_l ∂_{c_l} P_{kd}(a, rec v₀) rec_l h + ∑_{d', l} (Q_{kdd'l}(a, rec v₀) ru_{d'l} h +
    (∑_m ∂_{c_m} Q_{kdd'l}(a, rec v₀) rec_m h) ru_{d'l} v₀)`.

* `s2dPv`, `s2dQv`, `s2DBlkv`, `s2DLv`: these derivatives;
* **`hasFDerivAt_s2BlkL_at`**: `s2BlkL n` has the derivative `s2DLv n v₀` at every `v₀`;
* **`coeFn_s2DBlkv`**: the derivative pointwise;
* `s2DFv`, **`hasFDerivAt_s2F_at`**: on the ball `‖x₀‖ < s2Rad`, `f_u` has the derivative
  `s2DFv` at `x₀` (the derivative of the block map takes values in the fibre there);
* **`derivOpAt_s2F_at`**: the linearization operator at a smooth point of the ball has
  level-`0` map `s2DFv`.

At `u = id` this is `GWMemoir.S2EtaBlk`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2DegLin

variable (J : AlmostComplexStructure E2 S2) {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {A : SectionAtlas (E := E2) sphere3 u}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-! ## 1. The derivative of the block map -/

section Blk

/-- The derivative at `v₀` of `v ↦ P_{kd}(a, rec_i v)`. -/
def s2dPv (n : ℕ) (v₀ : (blocks A δ h0 hmono) n) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) (d : Fin 2) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (NcAny.dCompHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gP J u (A.center i) (A.ε i) _ hu (s2BlkEps_pos J hu hA)
        (s2BlkEps_spec J hu hA i) k d)
    (s2aT δ h0 hmono n) (s2recTL hu hA G δ h0 hmono n i v₀)).comp (s2recTL hu hA G δ h0 hmono n i)

/-- The derivative at `v₀` of `v ↦ Q_{kdd'l}(a, rec_i v)`. -/
def s2dQv (n : ℕ) (v₀ : (blocks A δ h0 hmono) n) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) (d d' : Fin 2) (l : Fin (Module.finrank ℝ E2)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (NcAny.dCompHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gQ J u (A.center i) (A.ε i) _ hu (s2BlkEps_pos J hu hA)
        (s2BlkEps_spec J hu hA i) k d d' l)
    (s2aT δ h0 hmono n) (s2recTL hu hA G δ h0 hmono n i v₀)).comp (s2recTL hu hA G δ h0 hmono n i)

theorem hasFDerivAt_s2cP (n : ℕ) (v₀ : (blocks A δ h0 hmono) n) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) (d : Fin 2) :
    HasFDerivAt (fun v : (blocks A δ h0 hmono) n => s2cP J hu hA G δ h0 hmono n v i k d)
      (s2dPv J hu hA G δ h0 hmono n v₀ i k d) v₀ :=
  (NcAny.hasFDerivAt_compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gP J u (A.center i) (A.ε i) _ hu (s2BlkEps_pos J hu hA)
        (s2BlkEps_spec J hu hA i) k d)
    (s2gP_zero J u (A.center i) (A.ε i) _ k d) (s2aT δ h0 hmono n)
    (s2recTL hu hA G δ h0 hmono n i v₀)).comp v₀ (s2recTL hu hA G δ h0 hmono n i).hasFDerivAt

theorem hasFDerivAt_s2cQ (n : ℕ) (v₀ : (blocks A δ h0 hmono) n) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) (d d' : Fin 2) (l : Fin (Module.finrank ℝ E2)) :
    HasFDerivAt (fun v : (blocks A δ h0 hmono) n => s2cQ J hu hA G δ h0 hmono n v i k d d' l)
      (s2dQv J hu hA G δ h0 hmono n v₀ i k d d' l) v₀ :=
  (NcAny.hasFDerivAt_compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gQ J u (A.center i) (A.ε i) _ hu (s2BlkEps_pos J hu hA)
        (s2BlkEps_spec J hu hA i) k d d' l)
    (s2gQ_zero J u (A.center i) (A.ε i) _ k d d' l) (s2aT δ h0 hmono n)
    (s2recTL hu hA G δ h0 hmono n i v₀)).comp v₀ (s2recTL hu hA G δ h0 hmono n i).hasFDerivAt

/-- **The derivative at `v₀` of the disc block `o = (i, d, k)`.** -/
def s2DBlkv (n : ℕ) (v₀ : (blocks A δ h0 hmono) n) (o : Ix A) :
    (blocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (s2cutL δ h0 hmono n).comp (s2dPv J hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1) +
    ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
      ((ncBlock_mulL δ h0 hmono n (s2cQ J hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 t.1 t.2)).comp
          (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2)) +
        ((ncBlock_mulL δ h0 hmono n).flip (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v₀)).comp
          (s2dQv J hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 t.1 t.2))

theorem hasFDerivAt_s2blk (n : ℕ) (v₀ : (blocks A δ h0 hmono) n) (o : Ix A) :
    HasFDerivAt (fun v : (blocks A δ h0 hmono) n => s2blk J hu hA G δ h0 hmono n v o)
      (s2DBlkv J hu hA G δ h0 hmono n v₀ o) v₀ := by
  have h1 := (s2cutL δ h0 hmono n).hasFDerivAt.comp v₀
    (hasFDerivAt_s2cP J hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1)
  have h2 : ∀ t : Fin 2 × Fin (Module.finrank ℝ E2), HasFDerivAt
      (fun v : (blocks A δ h0 hmono) n => ncBlock_mulL δ h0 hmono n
        (s2cQ J hu hA G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2)
        (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v))
      ((ncBlock_mulL δ h0 hmono n (s2cQ J hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 t.1 t.2)).comp
          (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2)) +
        ((ncBlock_mulL δ h0 hmono n).flip (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v₀)).comp
          (s2dQv J hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 t.1 t.2)) v₀ := fun t => by
    have h := (ncBlock_mulL δ h0 hmono n).hasFDerivAt_of_bilinear
      (hasFDerivAt_s2cQ J hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 t.1 t.2)
      (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2)).hasFDerivAt
    exact h.congr_fderiv (ContinuousLinearMap.ext fun w => rfl)
  exact h1.add (HasFDerivAt.fun_sum fun t _ => h2 t)

/-- **The derivative at `v₀` of the block map on level `n`.** -/
def s2DLv (n : ℕ) (v₀ : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => s2DBlkv J hu hA G δ h0 hmono n v₀ o).prod 0

/-- **`s2BlkL n` has the derivative `s2DLv n v₀` at `v₀`.** -/
theorem hasFDerivAt_s2BlkL_at (n : ℕ) (v₀ : (blocks A δ h0 hmono) n) :
    HasFDerivAt (s2BlkL J hu hA G δ h0 hmono n) (s2DLv J hu hA G δ h0 hmono n v₀) v₀ := by
  have h1 : HasFDerivAt (fun v : (blocks A δ h0 hmono) n => fun o : Ix A =>
      s2blk J hu hA G δ h0 hmono n v o)
      (ContinuousLinearMap.pi fun o => s2DBlkv J hu hA G δ h0 hmono n v₀ o) v₀ :=
    hasFDerivAt_pi.2 fun o => hasFDerivAt_s2blk J hu hA G δ h0 hmono n v₀ o
  exact h1.prodMk (hasFDerivAt_const _ _)

lemma s2yPt_ae (n : ℕ) (v₀ : (blocks A δ h0 hmono) n) (i : Fin A.nd) :
    ∀ᵐ x ∂cyl, (Sum.elim (fun m => H.val (s2aT δ h0 hmono n m) x) fun l =>
      H.val (s2recTL hu hA G δ h0 hmono n i v₀ l) x) = s2yPt hu hA G δ h0 hmono n v₀ i x := by
  filter_upwards [coeFn_s2aT δ h0 hmono n] with x h2
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

lemma coeFn_s2dPv (n : ℕ) (v₀ h : (blocks A δ h0 hmono) n) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) (d : Fin 2) :
    (H.val (s2dPv J hu hA G δ h0 hmono n v₀ i k d h) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ∑ l, NcAny.pG (s2gP J u (A.center i) (A.ε i) (s2BlkEps J hu hA) k d) (Sum.inr l)
        (s2yPt hu hA G δ h0 hmono n v₀ i x) * H.val (s2recT hu hA G δ h0 hmono n h i l) x := by
  filter_upwards [NcAny.val_dCompHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gP J u (A.center i) (A.ε i) _ hu (s2BlkEps_pos J hu hA)
        (s2BlkEps_spec J hu hA i) k d)
    (s2aT δ h0 hmono n) (s2recTL hu hA G δ h0 hmono n i v₀) (s2recTL hu hA G δ h0 hmono n i h),
    s2yPt_ae hu hA G δ h0 hmono n v₀ i] with x h1 h2
  refine h1.trans ?_
  rw [h2]
  rfl

lemma coeFn_s2dQv (n : ℕ) (v₀ h : (blocks A δ h0 hmono) n) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) (d d' : Fin 2) (l : Fin (Module.finrank ℝ E2)) :
    (H.val (s2dQv J hu hA G δ h0 hmono n v₀ i k d d' l h) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ∑ m, NcAny.pG (s2gQ J u (A.center i) (A.ε i) (s2BlkEps J hu hA) k d d' l) (Sum.inr m)
        (s2yPt hu hA G δ h0 hmono n v₀ i x) * H.val (s2recT hu hA G δ h0 hmono n h i m) x := by
  filter_upwards [NcAny.val_dCompHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gQ J u (A.center i) (A.ε i) _ hu (s2BlkEps_pos J hu hA)
        (s2BlkEps_spec J hu hA i) k d d' l)
    (s2aT δ h0 hmono n) (s2recTL hu hA G δ h0 hmono n i v₀) (s2recTL hu hA G δ h0 hmono n i h),
    s2yPt_ae hu hA G δ h0 hmono n v₀ i] with x h1 h2
  refine h1.trans ?_
  rw [h2]
  rfl

/-- **The derivative at `v₀` pointwise.** -/
theorem coeFn_s2DBlkv (n : ℕ) (v₀ h : (blocks A δ h0 hmono) n) (o : Ix A) :
    (H.val (s2DBlkv J hu hA G δ h0 hmono n v₀ o h) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      discCut x * ∑ l, NcAny.pG
          (s2gP J u (A.center o.1) (A.ε o.1) (s2BlkEps J hu hA) o.2.2 o.2.1) (Sum.inr l)
          (s2yPt hu hA G δ h0 hmono n v₀ o.1 x) * H.val (s2recT hu hA G δ h0 hmono n h o.1 l) x +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
          (s2gQ J u (A.center o.1) (A.ε o.1) (s2BlkEps J hu hA) o.2.2 o.2.1 t.1 t.2
              (s2yPt hu hA G δ h0 hmono n v₀ o.1 x) *
            H.val (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) h) x +
          (∑ m, NcAny.pG (s2gQ J u (A.center o.1) (A.ε o.1) (s2BlkEps J hu hA) o.2.2 o.2.1 t.1 t.2)
              (Sum.inr m) (s2yPt hu hA G δ h0 hmono n v₀ o.1 x) *
              H.val (s2recT hu hA G δ h0 hmono n h o.1 m) x) *
            H.val (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v₀) x) := by
  set Q := fun t : Fin 2 × Fin (Module.finrank ℝ E2) =>
    ncBlock_mulL δ h0 hmono n (s2cQ J hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 t.1 t.2)
      (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) h)
  set R := fun t : Fin 2 × Fin (Module.finrank ℝ E2) =>
    ncBlock_mulL δ h0 hmono n (s2dQv J hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 t.1 t.2 h)
      (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v₀)
  have e : s2DBlkv J hu hA G δ h0 hmono n v₀ o h =
      s2cutL δ h0 hmono n (s2dPv J hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 h) +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), (Q t + R t) := by
    simp only [s2DBlkv, Q, R, _root_.add_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
  filter_upwards [val_add_ae ((s2cutL δ h0 hmono n)
        (s2dPv J hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 h))
      (∑ t : Fin 2 × Fin (Module.finrank ℝ E2), (Q t + R t)),
    coeFn_s2cutL δ h0 hmono n (s2dPv J hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 h),
    coeFn_s2dPv J hu hA G δ h0 hmono n v₀ h o.1 o.2.2 o.2.1,
    s2_coeFn_sumH fun t : Fin 2 × Fin (Module.finrank ℝ E2) => Q t + R t,
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) => val_add_ae (Q t) (R t),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) => ncBlock_val_mulL δ h0 hmono n
      (s2cQ J hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 t.1 t.2)
      (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) h),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) => ncBlock_val_mulL δ h0 hmono n
      (s2dQv J hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 t.1 t.2 h)
      (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v₀),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) =>
      coeFn_s2cQ J hu hA G δ h0 hmono n v₀ o.1 o.2.2 o.2.1 t.1 t.2,
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) =>
      coeFn_s2dQv J hu hA G δ h0 hmono n v₀ h o.1 o.2.2 o.2.1 t.1 t.2] with
    x h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [e, h1, h2, h3, h4]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [h5 t, h6 t, h7 t, h8 t, h9 t]

end Blk

/-! ## 2. The derivative of `f_u` on the ball -/

section Sec

variable {x₀ : (s2SecSc hu hA δ h0 hmono) 0}

lemma hasFDerivAt_s2BlkL_sec_at :
    HasFDerivAt (fun x : (s2SecSc hu hA δ h0 hmono) 0 => s2BlkL J hu hA G δ h0 hmono 0 x.1)
      ((s2DLv J hu hA G δ h0 hmono 0 x₀.1).comp (s2SecIn hu hA δ h0 hmono)) x₀ :=
  (hasFDerivAt_s2BlkL_at J hu hA G δ h0 hmono 0 x₀.1).comp x₀ (s2SecIn hu hA δ h0 hmono).hasFDerivAt

lemma hasFDerivAt_s2F_val_at (hx₀ : x₀ ∈ ball 0 (s2Rad hu hA J)) :
    HasFDerivAt (fun x => (s2F J hu hA G δ h0 hmono x).1)
      ((s2DLv J hu hA G δ h0 hmono 0 x₀.1).comp (s2SecIn hu hA δ h0 hmono)) x₀ := by
  refine (hasFDerivAt_s2BlkL_sec_at J hu hA G δ h0 hmono).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hx₀] with x hx
  exact s2F_eq_ball J hu hA G δ h0 hmono hx

/-- **On the ball, the projection `Φ` leaves the derivative of the block map unchanged.** -/
theorem s2Phi_s2DLv (hx₀ : x₀ ∈ ball 0 (s2Rad hu hA J)) (v : (s2SecSc hu hA δ h0 hmono) 0) :
    s2Phi J hu hA δ h0 hmono 0 (s2DLv J hu hA G δ h0 hmono 0 x₀.1 v.1) =
      s2DLv J hu hA G δ h0 hmono 0 x₀.1 v.1 := by
  have h1 : HasFDerivAt (fun x => (s2F J hu hA G δ h0 hmono x).1)
      ((s2Phi J hu hA δ h0 hmono 0).comp
        ((s2DLv J hu hA G δ h0 hmono 0 x₀.1).comp (s2SecIn hu hA δ h0 hmono))) x₀ :=
    (s2Phi J hu hA δ h0 hmono 0).hasFDerivAt.comp x₀
        (hasFDerivAt_s2BlkL_sec_at J hu hA G δ h0 hmono)
  have h2 := congrArg (fun T => T v) (h1.unique (hasFDerivAt_s2F_val_at J hu hA G δ h0 hmono hx₀))
  exact h2

lemma s2DLv_mem_level (hx₀ : x₀ ∈ ball 0 (s2Rad hu hA J)) (v : (s2SecSc hu hA δ h0 hmono) 0) :
    s2DLv J hu hA G δ h0 hmono 0 x₀.1 v.1 ∈
      (fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) 0 := by
  rw [← s2Phi_s2DLv J hu hA G δ h0 hmono hx₀ v, ScBanach.mem_levelSub, toBase_s2Phi]
  exact s2Phi_mem J hu hA δ h0 hmono _

/-- **The linearization `D f_u(x₀)`** on level `0`, for `x₀` in the ball. -/
def s2DFv (hx₀ : x₀ ∈ ball 0 (s2Rad hu hA J)) :
    (s2SecSc hu hA δ h0 hmono) 0 →L[ℝ] (s2FibSc J hu hA δ h0 hmono) 0 :=
  ((s2DLv J hu hA G δ h0 hmono 0 x₀.1).comp (s2SecIn hu hA δ h0 hmono)).codRestrict _
    (s2DLv_mem_level J hu hA G δ h0 hmono hx₀)

lemma val_s2DFv (hx₀ : x₀ ∈ ball 0 (s2Rad hu hA J)) (v : (s2SecSc hu hA δ h0 hmono) 0) :
    (s2DFv J hu hA G δ h0 hmono hx₀ v).1 = s2DLv J hu hA G δ h0 hmono 0 x₀.1 v.1 := rfl

/-- **`f_u` has the derivative `s2DFv` at every `x₀` of the ball.** -/
theorem hasFDerivAt_s2F_at (hx₀ : x₀ ∈ ball 0 (s2Rad hu hA J)) :
    HasFDerivAt (s2F J hu hA G δ h0 hmono) (s2DFv J hu hA G δ h0 hmono hx₀) x₀ := by
  refine hasFDerivAt_of_isometry_comp
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) 0).subtypeₗᵢ ?_
  exact (hasFDerivAt_s2F_val_at J hu hA G δ h0 hmono hx₀).congr_fderiv
    (ContinuousLinearMap.ext fun _ => rfl)

/-- **The linearization operator at a smooth point of the ball** has level-`0` map `s2DFv`. -/
theorem derivOpAt_s2F_at {x : (s2SecSc hu hA δ h0 hmono) 1}
    (hx : x ∈ (s2SecSc hu hA δ h0 hmono).lvlSet univ 1) (hs : x ∈
        (s2SecSc hu hA δ h0 hmono).smoothLvl 1)
    (hb : (s2SecSc hu hA δ h0 hmono).toBase 1 x ∈ ball 0 (s2Rad hu hA J)) :
    derivOpAt (isScSmooth_s2F J hu hA G δ h0 hmono) hx hs 0 = s2DFv J hu hA G δ h0 hmono hb := by
  rw [derivOpAt_zero]
  exact scDeriv_eq_of_hasFDerivAt (s2_relOpen_univ hu hA δ h0 hmono)
    (isScSmooth_s2F J hu hA G δ h0 hmono).isSc1 hx (hasFDerivAt_s2F_at J hu hA G δ h0 hmono hb)

end Sec


end S2DegLin

end GWMemoir
