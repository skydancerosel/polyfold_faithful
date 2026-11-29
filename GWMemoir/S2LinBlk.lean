import GWMemoir.S2BlkMap

/-!
# The derivative at `0` of the block map of the section at `u = id`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) at `η = 0`, `u = id` on `sphere3`.  The disc block `(i, d, k)` of `GWMemoir.s2BlkL` is

  `β · P_{kd}(a, rec v) + ∑_{d', l} Q_{kdd'l}(a, rec v) · ru_{d'l}(v)`,

with `rec` and `ru` linear in `v` and `P(a, ·)`, `Q(a, ·)` compositions (`NcAny.compHVP`).  As
`ru 0 = 0` and `rec 0 = 0`, its derivative at `v = 0` is

  `h ↦ β · ∑_l ∂_{c_l} P_{kd}(a, 0) rec_l h + ∑_{d', l} Q_{kdd'l}(a, 0) · ru_{d'l}(h)`.

* `s2recTL`: `v ↦ rec_i v` as a continuous linear map;
* `s2dP`, **`hasFDerivAt_s2cP_zero`**: the derivative of `v ↦ P(a, rec v)` at `0`;
* `s2DBlk`, **`hasFDerivAt_s2blk_zero`**: the derivative of a disc block at `0`;
* `s2DL n`, **`hasFDerivAt_s2BlkL_zero`**: the derivative of `s2BlkL n` at `0`, on every level;
* **`coeFn_s2DBlk`**: the derivative pointwise.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable (J : AlmostComplexStructure E2 S2) {A : SectionAtlas (E := E2) sphere3 ncMU}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `v ↦ rec_i v`, the coordinates rebuilt in the disc `i`, as a continuous linear map. -/
def s2recTL (n : ℕ) (i : Fin A.nd) :
    (blocks A δ h0 hmono) n →L[ℝ]
      (Fin (Module.finrank ℝ E2) → H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :=
  ContinuousLinearMap.pi fun l => (secProjL δ h0 hmono n (i, l)).comp
    (recOp sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono n)

lemma s2recTL_apply (n : ℕ) (i : Fin A.nd) (v : (blocks A δ h0 hmono) n) :
    s2recTL hA G δ h0 hmono n i v = s2recT hA G δ h0 hmono n v i := rfl

/-- The derivative at `0` of `v ↦ P_{kd}(a, rec_i v)`. -/
def s2dP (n : ℕ) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) (d : Fin 2) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (NcAny.dCompHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gP J (A.center i) (A.ε i) _ (s2BlkEps_pos J A) (s2BlkEps_spec J A i) k d)
    (s2aT δ h0 hmono n) 0).comp (s2recTL hA G δ h0 hmono n i)

theorem hasFDerivAt_s2cP_zero (n : ℕ) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2))
    (d : Fin 2) :
    HasFDerivAt (fun v : (blocks A δ h0 hmono) n => s2cP J hA G δ h0 hmono n v i k d)
      (s2dP J hA G δ h0 hmono n i k d) 0 := by
  have h := (NcAny.hasFDerivAt_compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gP J (A.center i) (A.ε i) _ (s2BlkEps_pos J A) (s2BlkEps_spec J A i) k d)
    (s2gP_zero J (A.center i) (A.ε i) _ k d) (s2aT δ h0 hmono n)
    (s2recTL hA G δ h0 hmono n i 0)).comp (0 : (blocks A δ h0 hmono) n)
      (s2recTL hA G δ h0 hmono n i).hasFDerivAt
  rw [map_zero] at h
  exact h

/-- **The derivative at `0` of the disc block `o = (i, d, k)`**:
`h ↦ β · DP(rec h) + ∑_{d', l} Q_{kdd'l}(a, 0) · ru_{d'l}(h)`. -/
def s2DBlk (n : ℕ) (o : Ix A) :
    (blocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (s2cutL δ h0 hmono n).comp (s2dP J hA G δ h0 hmono n o.1 o.2.2 o.2.1) +
    ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), (ncBlock_mulL δ h0 hmono n
      (s2cQ J hA G δ h0 hmono n 0 o.1 o.2.2 o.2.1 t.1 t.2)).comp
        (s2ruL hA G δ h0 hmono n (o.1, t.1, t.2))

theorem hasFDerivAt_s2blk_zero (n : ℕ) (o : Ix A) :
    HasFDerivAt (fun v : (blocks A δ h0 hmono) n => s2blk J hA G δ h0 hmono n v o)
      (s2DBlk J hA G δ h0 hmono n o) 0 := by
  have h1 := (s2cutL δ h0 hmono n).hasFDerivAt.comp (0 : (blocks A δ h0 hmono) n)
    (hasFDerivAt_s2cP_zero J hA G δ h0 hmono n o.1 o.2.2 o.2.1)
  have h2 : ∀ t : Fin 2 × Fin (Module.finrank ℝ E2), HasFDerivAt
      (fun v : (blocks A δ h0 hmono) n => ncBlock_mulL δ h0 hmono n
        (s2cQ J hA G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2)
        (s2ruL hA G δ h0 hmono n (o.1, t.1, t.2) v))
      ((ncBlock_mulL δ h0 hmono n (s2cQ J hA G δ h0 hmono n 0 o.1 o.2.2 o.2.1 t.1 t.2)).comp
        (s2ruL hA G δ h0 hmono n (o.1, t.1, t.2))) 0 := fun t => by
    have hQ := ((contDiff_s2cQ J hA G δ h0 hmono n o.1 o.2.2 o.2.1 t.1 t.2).differentiable
      (by simp) 0).hasFDerivAt
    have h := (ncBlock_mulL δ h0 hmono n).hasFDerivAt_of_bilinear hQ
      (s2ruL hA G δ h0 hmono n (o.1, t.1, t.2)).hasFDerivAt
    rw [map_zero (s2ruL hA G δ h0 hmono n (o.1, t.1, t.2)), map_zero, add_zero] at h
    exact h.congr_fderiv (ContinuousLinearMap.ext fun w => rfl)
  exact h1.add (HasFDerivAt.fun_sum fun t _ => h2 t)

/-- **The derivative at `0` of the block map on level `n`.** -/
def s2DL (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => s2DBlk J hA G δ h0 hmono n o).prod 0

/-- **`s2BlkL n` has the derivative `s2DL n` at `0`.** -/
theorem hasFDerivAt_s2BlkL_zero (n : ℕ) :
    HasFDerivAt (s2BlkL J hA G δ h0 hmono n) (s2DL J hA G δ h0 hmono n) 0 := by
  have h1 : HasFDerivAt (fun v : (blocks A δ h0 hmono) n => fun o : Ix A =>
      s2blk J hA G δ h0 hmono n v o)
      (ContinuousLinearMap.pi fun o => s2DBlk J hA G δ h0 hmono n o) 0 :=
    hasFDerivAt_pi.2 fun o => hasFDerivAt_s2blk_zero J hA G δ h0 hmono n o
  exact h1.prodMk (hasFDerivAt_const _ _)

/-- The point `(a(x), 0)` at which the coefficients of the derivative are evaluated. -/
def s2y0 (x : ℝ × ℝ) : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ :=
  Sum.elim (fun m => s2aPt m x) 0

lemma s2yPt_zero_ae (n : ℕ) (i : Fin A.nd) :
    ∀ᵐ x ∂cyl, s2yPt hA G δ h0 hmono n 0 i x = s2y0 x := by
  filter_upwards [val_zero_ae (k := 3 + n) (hd := Neck.δ_nonneg δ h0 hmono n)] with x hx
  funext m
  cases m with
  | inl m => rfl
  | inr l =>
    change H.val ((recOp sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono n 0).1 (i, l)) x = 0
    rw [map_zero]
    exact hx

lemma coeFn_s2dP (n : ℕ) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) (d : Fin 2)
    (h : (blocks A δ h0 hmono) n) :
    (H.val (s2dP J hA G δ h0 hmono n i k d h) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ∑ l, NcAny.pG (s2gP J (A.center i) (A.ε i) (s2BlkEps J A) k d) (Sum.inr l)
        (s2y0 x) * H.val (s2recT hA G δ h0 hmono n h i l) x := by
  filter_upwards [NcAny.val_dCompHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gP J (A.center i) (A.ε i) _ (s2BlkEps_pos J A) (s2BlkEps_spec J A i) k d)
    (s2aT δ h0 hmono n) 0 (s2recTL hA G δ h0 hmono n i h), coeFn_s2aT δ h0 hmono n,
    val_zero_ae (k := 3 + n) (hd := Neck.δ_nonneg δ h0 hmono n)] with x h1 h2 h3
  refine h1.trans ?_
  have e : (Sum.elim (fun m => H.val (s2aT δ h0 hmono n m) x) fun l =>
      H.val ((0 : Fin (Module.finrank ℝ E2) → H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) l) x) =
        s2y0 x := by
    funext m
    cases m with
    | inl m => exact h2 m
    | inr l => exact h3
  rw [e]
  rfl

/-- **The derivative at `0` pointwise**: the block `(i, d, k)` of `s2DL n h` is
`β ∑_l ∂_{c_l} P_{kd}(a, 0) rec_l h + ∑_{d', l} Q_{kdd'l}(a, 0) ru_{d'l} h`. -/
theorem coeFn_s2DBlk (n : ℕ) (h : (blocks A δ h0 hmono) n) (o : Ix A) :
    (H.val (s2DBlk J hA G δ h0 hmono n o h) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      discCut x * ∑ l, NcAny.pG
          (s2gP J (A.center o.1) (A.ε o.1) (s2BlkEps J A) o.2.2 o.2.1) (Sum.inr l) (s2y0 x) *
          H.val (s2recT hA G δ h0 hmono n h o.1 l) x +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
          s2gQ J (A.center o.1) (A.ε o.1) (s2BlkEps J A) o.2.2 o.2.1 t.1 t.2 (s2y0 x) *
          H.val (s2ruL hA G δ h0 hmono n (o.1, t.1, t.2) h) x := by
  filter_upwards [val_add_ae ((s2cutL δ h0 hmono n) (s2dP J hA G δ h0 hmono n o.1 o.2.2 o.2.1 h))
      (∑ t : Fin 2 × Fin (Module.finrank ℝ E2), ncBlock_mulL δ h0 hmono n
        (s2cQ J hA G δ h0 hmono n 0 o.1 o.2.2 o.2.1 t.1 t.2)
        (s2ruL hA G δ h0 hmono n (o.1, t.1, t.2) h)),
    coeFn_s2cutL δ h0 hmono n (s2dP J hA G δ h0 hmono n o.1 o.2.2 o.2.1 h),
    coeFn_s2dP J hA G δ h0 hmono n o.1 o.2.2 o.2.1 h,
    s2_coeFn_sumH fun t : Fin 2 × Fin (Module.finrank ℝ E2) => ncBlock_mulL δ h0 hmono n
      (s2cQ J hA G δ h0 hmono n 0 o.1 o.2.2 o.2.1 t.1 t.2)
      (s2ruL hA G δ h0 hmono n (o.1, t.1, t.2) h),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) => ncBlock_val_mulL δ h0 hmono n
      (s2cQ J hA G δ h0 hmono n 0 o.1 o.2.2 o.2.1 t.1 t.2)
      (s2ruL hA G δ h0 hmono n (o.1, t.1, t.2) h),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) =>
      coeFn_s2cQ J hA G δ h0 hmono n 0 o.1 o.2.2 o.2.1 t.1 t.2,
    s2yPt_zero_ae hA G δ h0 hmono n o.1] with x h1 h2 h3 h4 h5 h6 h7
  have e : s2DBlk J hA G δ h0 hmono n o h =
      s2cutL δ h0 hmono n (s2dP J hA G δ h0 hmono n o.1 o.2.2 o.2.1 h) +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), ncBlock_mulL δ h0 hmono n
          (s2cQ J hA G δ h0 hmono n 0 o.1 o.2.2 o.2.1 t.1 t.2)
          (s2ruL hA G δ h0 hmono n (o.1, t.1, t.2) h) := by
    simp only [s2DBlk, _root_.add_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply]
  rw [e, h1, h2, h3, h4]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [h5 t, h6 t, h7]

end GWMemoir
