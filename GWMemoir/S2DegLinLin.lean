import GWMemoir.S2DegLinSc

/-!
# The linearization of the section at a smooth centre `u : S² → S²`, at `η = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) at the point `η = 0` of `f_u` (`GWMemoir.S2DegLin.s2F`, (4.2), p. 102) on `sphere3`, at
a smooth centre `u`.  The disc block `(i, d, k)` of the block map is
`β · P_{kd}(a, rec v) + ∑_{d', l} Q_{kdd'l}(a, rec v) · ru_{d'l}(v)`; as `rec 0 = 0` and
`ru 0 = 0`, its derivative at `0` is

  `h ↦ β · ∑_l ∂_{c_l} P_{kd}(a, 0) rec_l h + ∑_{d', l} Q_{kdd'l}(a, 0) · ru_{d'l}(h)`.

* `s2DBlk`, `s2DL n`, **`hasFDerivAt_s2BlkL_zero`**, **`coeFn_s2DBlk`**: the derivative of the
  block map at `0`, on every level and pointwise;
* `IsHolS2 u`: `du ∘ j = j ∘ du`; **`s2_holo_chart`**: then `J̃(U x) DU(x) = DU(x) j̃(x)` in the
  two charts;
* **`s2Qm_zero`**: the coefficient of `Dc̃` at `c = 0` is `L ↦ ½ (L + J̃(U x) L j̃(x))`, the
  Cauchy–Riemann operator read in the two charts; **`s2Pm_zero_jStd`**: for `J = jStd` and a
  holomorphic `u` the free coefficient vanishes at `c = 0`;
* **`hasFDerivAt_s2F_zero`**, **`scDeriv_s2F_zero`**, **`derivOpAt_s2F_zero`**: `f_u` has the
  derivative `s2DF` at `0`, and the linearization operator of Proposition 4.23 at `0` has
  level-`0` map `s2DF`; **`coeFn_s2DF_disc`**: `s2DF` pointwise on the closed discs.

At `u = id` this is `GWMemoir.S2LinBlk`, `GWMemoir.S2LinCoef` and `GWMemoir.S2LinDeriv`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2DegLin

section Blk

variable (J : AlmostComplexStructure E2 S2) {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {A : SectionAtlas (E := E2) sphere3 u}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `v ↦ rec_i v`, the coordinates rebuilt in the disc `i`, as a continuous linear map. -/
def s2recTL (n : ℕ) (i : Fin A.nd) :
    (blocks A δ h0 hmono) n →L[ℝ]
      (Fin (Module.finrank ℝ E2) → H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :=
  ContinuousLinearMap.pi fun l => (secProjL δ h0 hmono n (i, l)).comp
    (recOp sphere3_chartsOnto hu hA G δ h0 hmono n)

lemma s2recTL_apply (n : ℕ) (i : Fin A.nd) (v : (blocks A δ h0 hmono) n) :
    s2recTL hu hA G δ h0 hmono n i v = s2recT hu hA G δ h0 hmono n v i := rfl

/-- The derivative at `0` of `v ↦ P_{kd}(a, rec_i v)`. -/
def s2dP (n : ℕ) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) (d : Fin 2) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (NcAny.dCompHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gP J u (A.center i) (A.ε i) _ hu (s2BlkEps_pos J hu hA)
        (s2BlkEps_spec J hu hA i) k d)
    (s2aT δ h0 hmono n) 0).comp (s2recTL hu hA G δ h0 hmono n i)

theorem hasFDerivAt_s2cP_zero (n : ℕ) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2))
    (d : Fin 2) :
    HasFDerivAt (fun v : (blocks A δ h0 hmono) n => s2cP J hu hA G δ h0 hmono n v i k d)
      (s2dP J hu hA G δ h0 hmono n i k d) 0 := by
  have h := (NcAny.hasFDerivAt_compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gP J u (A.center i) (A.ε i) _ hu (s2BlkEps_pos J hu hA)
        (s2BlkEps_spec J hu hA i) k d)
    (s2gP_zero J u (A.center i) (A.ε i) _ k d) (s2aT δ h0 hmono n)
    (s2recTL hu hA G δ h0 hmono n i 0)).comp (0 : (blocks A δ h0 hmono) n)
      (s2recTL hu hA G δ h0 hmono n i).hasFDerivAt
  rw [map_zero] at h
  exact h

/-- **The derivative at `0` of the disc block `o = (i, d, k)`**:
`h ↦ β · DP(rec h) + ∑_{d', l} Q_{kdd'l}(a, 0) · ru_{d'l}(h)`. -/
def s2DBlk (n : ℕ) (o : Ix A) :
    (blocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (s2cutL δ h0 hmono n).comp (s2dP J hu hA G δ h0 hmono n o.1 o.2.2 o.2.1) +
    ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), (ncBlock_mulL δ h0 hmono n
      (s2cQ J hu hA G δ h0 hmono n 0 o.1 o.2.2 o.2.1 t.1 t.2)).comp
        (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2))

theorem hasFDerivAt_s2blk_zero (n : ℕ) (o : Ix A) :
    HasFDerivAt (fun v : (blocks A δ h0 hmono) n => s2blk J hu hA G δ h0 hmono n v o)
      (s2DBlk J hu hA G δ h0 hmono n o) 0 := by
  have h1 := (s2cutL δ h0 hmono n).hasFDerivAt.comp (0 : (blocks A δ h0 hmono) n)
    (hasFDerivAt_s2cP_zero J hu hA G δ h0 hmono n o.1 o.2.2 o.2.1)
  have h2 : ∀ t : Fin 2 × Fin (Module.finrank ℝ E2), HasFDerivAt
      (fun v : (blocks A δ h0 hmono) n => ncBlock_mulL δ h0 hmono n
        (s2cQ J hu hA G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2)
        (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v))
      ((ncBlock_mulL δ h0 hmono n (s2cQ J hu hA G δ h0 hmono n 0 o.1 o.2.2 o.2.1 t.1 t.2)).comp
        (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2))) 0 := fun t => by
    have hQ := ((contDiff_s2cQ J hu hA G δ h0 hmono n o.1 o.2.2 o.2.1 t.1 t.2).differentiable
      (by simp) 0).hasFDerivAt
    have h := (ncBlock_mulL δ h0 hmono n).hasFDerivAt_of_bilinear hQ
      (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2)).hasFDerivAt
    rw [map_zero (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2)), map_zero, add_zero] at h
    exact h.congr_fderiv (ContinuousLinearMap.ext fun w => rfl)
  exact h1.add (HasFDerivAt.fun_sum fun t _ => h2 t)

/-- **The derivative at `0` of the block map on level `n`.** -/
def s2DL (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => s2DBlk J hu hA G δ h0 hmono n o).prod 0

/-- **`s2BlkL n` has the derivative `s2DL n` at `0`.** -/
theorem hasFDerivAt_s2BlkL_zero (n : ℕ) :
    HasFDerivAt (s2BlkL J hu hA G δ h0 hmono n) (s2DL J hu hA G δ h0 hmono n) 0 := by
  have h1 : HasFDerivAt (fun v : (blocks A δ h0 hmono) n => fun o : Ix A =>
      s2blk J hu hA G δ h0 hmono n v o)
      (ContinuousLinearMap.pi fun o => s2DBlk J hu hA G δ h0 hmono n o) 0 :=
    hasFDerivAt_pi.2 fun o => hasFDerivAt_s2blk_zero J hu hA G δ h0 hmono n o
  exact h1.prodMk (hasFDerivAt_const _ _)

lemma s2yPt_zero_ae (n : ℕ) (i : Fin A.nd) :
    ∀ᵐ x ∂cyl, s2yPt hu hA G δ h0 hmono n 0 i x = s2y0 x := by
  filter_upwards [val_zero_ae (k := 3 + n) (hd := Neck.δ_nonneg δ h0 hmono n)] with x hx
  funext m
  cases m with
  | inl m => rfl
  | inr l =>
    change H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono n 0).1 (i, l)) x = 0
    rw [map_zero]
    exact hx

lemma coeFn_s2dP (n : ℕ) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) (d : Fin 2)
    (h : (blocks A δ h0 hmono) n) :
    (H.val (s2dP J hu hA G δ h0 hmono n i k d h) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ∑ l, NcAny.pG (s2gP J u (A.center i) (A.ε i) (s2BlkEps J hu hA) k d) (Sum.inr l)
        (s2y0 x) * H.val (s2recT hu hA G δ h0 hmono n h i l) x := by
  filter_upwards [NcAny.val_dCompHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gP J u (A.center i) (A.ε i) _ hu (s2BlkEps_pos J hu hA)
        (s2BlkEps_spec J hu hA i) k d)
    (s2aT δ h0 hmono n) 0 (s2recTL hu hA G δ h0 hmono n i h), coeFn_s2aT δ h0 hmono n,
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
    (H.val (s2DBlk J hu hA G δ h0 hmono n o h) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      discCut x * ∑ l, NcAny.pG
          (s2gP J u (A.center o.1) (A.ε o.1) (s2BlkEps J hu hA) o.2.2 o.2.1) (Sum.inr l) (s2y0 x) *
          H.val (s2recT hu hA G δ h0 hmono n h o.1 l) x +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
          s2gQ J u (A.center o.1) (A.ε o.1) (s2BlkEps J hu hA) o.2.2 o.2.1 t.1 t.2 (s2y0 x) *
          H.val (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) h) x := by
  filter_upwards [val_add_ae ((s2cutL δ h0 hmono n) (s2dP J hu hA G δ h0 hmono n o.1 o.2.2 o.2.1 h))
      (∑ t : Fin 2 × Fin (Module.finrank ℝ E2), ncBlock_mulL δ h0 hmono n
        (s2cQ J hu hA G δ h0 hmono n 0 o.1 o.2.2 o.2.1 t.1 t.2)
        (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) h)),
    coeFn_s2cutL δ h0 hmono n (s2dP J hu hA G δ h0 hmono n o.1 o.2.2 o.2.1 h),
    coeFn_s2dP J hu hA G δ h0 hmono n o.1 o.2.2 o.2.1 h,
    s2_coeFn_sumH fun t : Fin 2 × Fin (Module.finrank ℝ E2) => ncBlock_mulL δ h0 hmono n
      (s2cQ J hu hA G δ h0 hmono n 0 o.1 o.2.2 o.2.1 t.1 t.2)
      (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) h),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) => ncBlock_val_mulL δ h0 hmono n
      (s2cQ J hu hA G δ h0 hmono n 0 o.1 o.2.2 o.2.1 t.1 t.2)
      (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) h),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) =>
      coeFn_s2cQ J hu hA G δ h0 hmono n 0 o.1 o.2.2 o.2.1 t.1 t.2,
    s2yPt_zero_ae hu hA G δ h0 hmono n o.1] with x h1 h2 h3 h4 h5 h6 h7
  have e : s2DBlk J hu hA G δ h0 hmono n o h =
      s2cutL δ h0 hmono n (s2dP J hu hA G δ h0 hmono n o.1 o.2.2 o.2.1 h) +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), ncBlock_mulL δ h0 hmono n
          (s2cQ J hu hA G δ h0 hmono n 0 o.1 o.2.2 o.2.1 t.1 t.2)
          (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) h) := by
    simp only [s2DBlk, _root_.add_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply]
  rw [e, h1, h2, h3, h4]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [h5 t, h6 t, h7]


end Blk

/-! ## The first-order coefficients at `c = 0` -/

section Coef

/-- **`u` is holomorphic** for the standard structure: `du ∘ j = j ∘ du`. -/
def IsHolS2 (u : sphere3.S → S2) : Prop :=
  ∀ (y : S2) (v : E2), mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y (jStdMap y v) =
    jStdMap (u y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y v)

variable {u : sphere3.S → S2}

/-- The algebra behind `s2_holo_chart`. -/
lemma s2_holo_alg (A A' B B' T J j : E2 →L[ℝ] E2) (hA : ∀ w, A' (A w) = w)
    (hB : ∀ w, B (B' w) = w) (hh : ∀ w, T (j w) = J (T w)) :
    (A ∘L J ∘L A') ∘L (A ∘L T ∘L B) = (A ∘L T ∘L B) ∘L (B' ∘L j ∘L B) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, hA, hB, hh]

/-- **A holomorphic `u` read in the two charts**: `J̃(U x) ∘ DU(x) = DU(x) ∘ j̃(x)`. -/
theorem s2_holo_chart (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hh : IsHolS2 u) {z : S2}
    {x : E2} (hx : x ∈ s2UDom u z) :
    s2J jStd (u z) (s2U u z x) ∘L s2DU u z x = s2DU u z x ∘L s2J jStd z x := by
  have hq : (extChartAt 𝓘(ℝ, E2) z).symm x ∈ (extChartAt 𝓘(ℝ, E2) z).source :=
    s2_symm_mem_source z x
  have huq : u ((extChartAt 𝓘(ℝ, E2) z).symm x) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source := hx
  have hE : ∀ᶠ x' in 𝓝 x, u ((extChartAt 𝓘(ℝ, E2) z).symm x') =
      (extChartAt 𝓘(ℝ, E2) (u z)).symm (s2U u z x') := by
    filter_upwards [(isOpen_s2UDom hu.continuous z).mem_nhds hx] with x' hx'
    exact (s2U_symm hx').symm
  obtain ⟨-, hD⟩ := s2_mfderiv_of_chart2 z (u z) (f := u) (differentiableAt_s2U hu hx) hE
  rw [s2DU, ← hD, s2J, s2J, s2U_symm hx]
  exact s2_holo_alg _ _ _ _ _ _ _ (s2_tcc_inv (u z) _ huq) (s2_tcc_inv z _ hq) (hh _)

lemma s2_inverse_id' : Ring.inverse (ContinuousLinearMap.id ℝ E2) = ContinuousLinearMap.id ℝ E2 :=
  Ring.inverse_one _

variable (J : AlmostComplexStructure E2 S2) (u)

/-- **The coefficient of `Dc̃` at `c = 0`**: `L ↦ ½ (L + J̃(U x) L j̃(x))`. -/
theorem s2Qm_zero (z : S2) (x : E2) (L : E2 →L[ℝ] E2) :
    s2Qm J u z (x, 0) L =
      (1 / 2 : ℝ) • (L + s2J J (u z) (s2U u z x) ∘L L ∘L s2J jStd z x) := by
  simp only [s2Qm, s2Y, s2Gam_zero, s2_D2_zero, s2E_zero, s2_inverse_id',
    ContinuousLinearMap.id_comp]

/-- **The coefficient free of `Dc̃` at `c = 0`**: `½ (DU + J̃(U x) DU j̃(x))`, the chart reading
of `∂̄_J u`. -/
theorem s2Pm_zero (z : S2) (x : E2) :
    s2Pm J u z (x, 0) = (1 / 2 : ℝ) •
      (s2DU u z x + s2J J (u z) (s2U u z x) ∘L s2DU u z x ∘L s2J jStd z x) := by
  simp only [s2Pm, s2Y, s2Gam_zero, s2_D1_zero, s2E_zero, s2_inverse_id',
    ContinuousLinearMap.id_comp]

variable {u}

/-- **For `J = jStd` and a holomorphic `u`, `s2Pm (x, 0) = 0`.** -/
theorem s2Pm_zero_jStd (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hh : IsHolS2 u) {z : S2}
    {x : E2} (hx : x ∈ s2UDom u z) : s2Pm jStd u z (x, 0) = 0 := by
  rw [s2Pm_zero, ← ContinuousLinearMap.comp_assoc, s2_holo_chart hu hh hx,
    ContinuousLinearMap.comp_assoc, s2J_sq, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.comp_id, add_neg_cancel, smul_zero]

/-- **The coefficient `Q_{kdd'l}` at `(a(p), 0)`**, `p` in the closed disc:
`e_k*(½ (B + J̃(U x) B j̃(x)) e_d)`, `B = s2Bm d' l`, `x = place p`. -/
theorem s2gQ_y0 (z : S2) (ε ε₀ : ℝ) (hε₀ : 0 < ε₀) {p : ℝ × ℝ} (hp : p ∈ closedDisc)
    (k d d' l) :
    s2gQ J u z ε ε₀ k d d' l (s2y0 p) =
      crd k (((1 / 2 : ℝ) • (s2Bm d' l + s2J J (u z) (s2U u z (sphere3.place z ε p)) ∘L
        s2Bm d' l ∘L s2J jStd z (sphere3.place z ε p))) (EuclideanSpace.single d 1)) := by
  have hp' : s2pt (s2y0 p) ∈ closedDisc := by
    have h1 : s2pt (s2y0 p) = p := s2pt_aPt hp 0
    rw [h1]; exact hp
  have hc : ‖s2cv (s2y0 p)‖ ≤ ε₀ / 2 := by
    have h2 : s2cv (s2y0 p) = 0 := by rw [s2y0, s2cv_elim]; simp [ncAny_vec]
    rw [h2, norm_zero]; positivity
  rw [s2gQ_eq hε₀ hp' hc, s2xc_y0 z ε hp, s2Qm_zero]

/-- **For `J = jStd` and a holomorphic `u`, the coefficient `P_{kd}` vanishes at `(a(p), 0)`**,
`p` in the closed disc. -/
theorem s2gP_y0_jStd (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hh : IsHolS2 u) (z : S2)
    (ε ε₀ : ℝ) (hε₀ : 0 < ε₀) {p : ℝ × ℝ} (hp : p ∈ closedDisc)
    (hx : sphere3.place z ε p ∈ s2UDom u z) (k d) :
    s2gP jStd u z ε ε₀ k d (s2y0 p) = 0 := by
  have hp' : s2pt (s2y0 p) ∈ closedDisc := by
    have h1 : s2pt (s2y0 p) = p := s2pt_aPt hp 0
    rw [h1]; exact hp
  have hc : ‖s2cv (s2y0 p)‖ ≤ ε₀ / 2 := by
    have h2 : s2cv (s2y0 p) = 0 := by rw [s2y0, s2cv_elim]; simp [ncAny_vec]
    rw [h2, norm_zero]; positivity
  rw [s2gP_eq hε₀ hp' hc, s2xc_y0 z ε hp, s2Pm_zero_jStd hu hh hx]
  simp

end Coef

/-! ## The linearization at `0` -/

section Deriv

variable (J : AlmostComplexStructure E2 S2) {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {A : SectionAtlas (E := E2) sphere3 u}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The inclusion of the section space into the blocks, on level `0`. -/
def s2SecIn : (s2SecSc hu hA δ h0 hmono) 0 →L[ℝ] (blocks A δ h0 hmono) 0 :=
  ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) 0).subtypeL

lemma hasFDerivAt_s2BlkL_sec :
    HasFDerivAt (fun x : (s2SecSc hu hA δ h0 hmono) 0 => s2BlkL J hu hA G δ h0 hmono 0 x.1)
      ((s2DL J hu hA G δ h0 hmono 0).comp (s2SecIn hu hA δ h0 hmono)) 0 := by
  have h1 := hasFDerivAt_s2BlkL_zero J hu hA G δ h0 hmono 0
  rw [← map_zero (s2SecIn hu hA δ h0 hmono)] at h1
  exact h1.comp 0 (s2SecIn hu hA δ h0 hmono).hasFDerivAt

/-- Near `0`, `s2F` is the block map: its derivative there is `s2DL 0`. -/
lemma hasFDerivAt_s2F_val :
    HasFDerivAt (fun x => (s2F J hu hA G δ h0 hmono x).1)
      ((s2DL J hu hA G δ h0 hmono 0).comp (s2SecIn hu hA δ h0 hmono)) 0 := by
  refine (hasFDerivAt_s2BlkL_sec J hu hA G δ h0 hmono).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (s2Rad_pos hu hA J))] with x hx
  exact s2F_eq_ball J hu hA G δ h0 hmono hx

/-- **The projection `Φ` fixes the derivative of the block map** on the section space. -/
theorem s2Phi_s2DL (v : (s2SecSc hu hA δ h0 hmono) 0) :
    s2Phi J hu hA δ h0 hmono 0
        (s2DL J hu hA G δ h0 hmono 0 v.1) = s2DL J hu hA G δ h0 hmono 0 v.1 := by
  have h1 : HasFDerivAt (fun x => (s2F J hu hA G δ h0 hmono x).1)
      ((s2Phi J hu hA δ h0 hmono 0).comp
        ((s2DL J hu hA G δ h0 hmono 0).comp (s2SecIn hu hA δ h0 hmono))) 0 :=
    (s2Phi J hu hA δ h0 hmono 0).hasFDerivAt.comp 0 (hasFDerivAt_s2BlkL_sec J hu hA G δ h0 hmono)
  have h2 := congrArg (fun T => T v) (h1.unique (hasFDerivAt_s2F_val J hu hA G δ h0 hmono))
  exact h2

/-- **The derivative of the block map at `0` takes values in the fibre.** -/
theorem s2DL_mem_fibreSpace (v : (s2SecSc hu hA δ h0 hmono) 0) :
    s2DL J hu hA G δ h0 hmono 0 v.1 ∈ fibreSpace J A δ h0 hmono := by
  rw [← s2Phi_s2DL J hu hA G δ h0 hmono v]
  exact s2Phi_mem J hu hA δ h0 hmono _

lemma s2DL_mem_level (v : (s2SecSc hu hA δ h0 hmono) 0) :
    s2DL J hu hA G δ h0 hmono 0 v.1 ∈
      (fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) 0 := by
  rw [← s2Phi_s2DL J hu hA G δ h0 hmono v, ScBanach.mem_levelSub, toBase_s2Phi]
  exact s2Phi_mem J hu hA δ h0 hmono _

/-- **The linearization `D f_u(0)`** on level `0`: the derivative of the block map at `0`,
restricted to the section space. -/
def s2DF : (s2SecSc hu hA δ h0 hmono) 0 →L[ℝ] (s2FibSc J hu hA δ h0 hmono) 0 :=
  ((s2DL J hu hA G δ h0 hmono 0).comp (s2SecIn hu hA δ h0 hmono)).codRestrict _
    (s2DL_mem_level J hu hA G δ h0 hmono)

lemma val_s2DF (v : (s2SecSc hu hA δ h0 hmono) 0) :
    (s2DF J hu hA G δ h0 hmono v).1 = s2DL J hu hA G δ h0 hmono 0 v.1 := rfl

/-- **`f_u` has the derivative `s2DF` at `0`.** -/
theorem hasFDerivAt_s2F_zero :
    HasFDerivAt (s2F J hu hA G δ h0 hmono) (s2DF J hu hA G δ h0 hmono) 0 := by
  refine hasFDerivAt_of_isometry_comp
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) 0).subtypeₗᵢ ?_
  exact (hasFDerivAt_s2F_val J hu hA G δ h0 hmono).congr_fderiv
    (ContinuousLinearMap.ext fun _ => rfl)

lemma s2_relOpen_univ :
    IsRelOpenInQuadrant (s2SecSc hu hA δ h0 hmono) univ univ :=
  ⟨isPartialQuadrant_univ _, univ, isOpen_univ, (inter_univ _).symm⟩

/-- **The sc-derivative of `f_u` at `0` is `s2DF`.** -/
theorem scDeriv_s2F_zero :
    scDeriv univ (s2F J hu hA G δ h0 hmono) 0 = s2DF J hu hA G δ h0 hmono :=
  scDeriv_zero_eq_of_hasFDerivAt (s2_relOpen_univ hu hA δ h0 hmono)
    (isScSmooth_s2F J hu hA G δ h0 hmono).isSc1 (mem_univ _)
        (hasFDerivAt_s2F_zero J hu hA G δ h0 hmono)

lemma s2_zero_mem_lvlSet :
    (0 : (s2SecSc hu hA δ h0 hmono) 1) ∈ (s2SecSc hu hA δ h0 hmono).lvlSet univ 1 := by
  rw [ScBanach.mem_lvlSet]; exact mem_univ _

/-- **The linearization operator of Proposition 4.23 at `η = 0`** has level-`0` map `s2DF`. -/
theorem derivOpAt_s2F_zero :
    derivOpAt (isScSmooth_s2F J hu hA G δ h0 hmono) (s2_zero_mem_lvlSet hu hA δ h0 hmono)
      (s2SecSc hu hA δ h0 hmono).zero_mem_smoothLvl_one 0 = s2DF J hu hA G δ h0 hmono := by
  rw [derivOpAt_zero, scDeriv_s2F_zero]

/-- **`D f_u(0)` pointwise on the closed disc of each block**: for `h` in the section space and
the block `o = (i, d, k)`, at almost every `x` of the closed disc,
`β ∑_l ∂_{c_l} P_{kd}(a, 0) rec_l h + ∑_{d', l} e_k*(½ (B + J̃ B j̃) e_d) ru_{d'l} h`,
`B = s2Bm d' l`, `J̃`, `j̃` the structures read in the chart at the centre of disc `i`. -/
theorem coeFn_s2DF_disc (v : (s2SecSc hu hA δ h0 hmono) 0) (o : Ix A) :
    ∀ᵐ x ∂cyl, x ∈ closedDisc →
      H.val ((s2DF J hu hA G δ h0 hmono v).1.1 o) x =
        discCut x * ∑ l, NcAny.pG
            (s2gP J u (A.center o.1) (A.ε o.1) (s2BlkEps J hu hA) o.2.2 o.2.1) (Sum.inr l)
                (s2y0 x) *
            H.val (s2recT hu hA G δ h0 hmono 0 v.1 o.1 l) x +
          ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
            crd o.2.2 (((1 / 2 : ℝ) • (s2Bm t.1 t.2 +
              s2J J (u (A.center o.1))
                (s2U u (A.center o.1) (sphere3.place (A.center o.1) (A.ε o.1) x)) ∘L s2Bm t.1 t.2 ∘L
                s2J jStd (A.center o.1) (sphere3.place (A.center o.1) (A.ε o.1) x)))
              (EuclideanSpace.single o.2.1 1)) *
            H.val (s2ruL hu hA G δ h0 hmono 0 (o.1, t.1, t.2) v.1) x := by
  filter_upwards [coeFn_s2DBlk J hu hA G δ h0 hmono 0 v.1 o] with x hx hxd
  change H.val (s2DBlk J hu hA G δ h0 hmono 0 o v.1) x = _
  rw [hx]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have e := s2gQ_y0 (u := u) J (A.center o.1) (A.ε o.1) (s2BlkEps J hu hA)
      (s2BlkEps_pos J hu hA) hxd
    o.2.2 o.2.1 t.1 t.2
  exact congrArg (· * _) e


end Deriv

end S2DegLin

end GWMemoir
