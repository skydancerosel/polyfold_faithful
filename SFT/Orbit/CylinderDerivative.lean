import SFT.Orbit.ParamComposition
import GWMemoir.LinearCR

/-!
# The derivatives `∂_s`, `∂_t` on the scales of half-cylinders

Fish–Hofer, Notes II, 3.8: the operators `∂_s, ∂_t : H^{3+m,δ_m}(I × S¹) → H^{2+m,δ_m}(I × S¹)`, for `I`
open, in particular `I = (0,∞)` and `I = (-∞,0)`; blueprint 15.4 (2).

The levels of the scales are restrictions of maps on `ℝ × S¹` (`SFT.Orbit.SobModel`).  A derivative is local, so it
descends to the restrictions.

* `DerivPair M N`: `I` is open and the levels `H^{k_m,δ_m}`, `H^{k'_m,δ'_m}` of the two scales satisfy
  `2 ≤ k'_m`, `k'_m + 1 ≤ k_m`, `δ'_m ≤ δ_m`; `derivPair_restr`, `derivPair_full`: the scales `H^{ℓ+1,δ}`, `H^{ℓ,δ}`,
  `ℓ ≥ 2`.
* `DerivPair.incl`, `DerivPair.ds`, `DerivPair.dt`: the inclusion and the derivatives, bounded operators
  `E_m → F_m`; `DerivPair.fn_toBase_ds`, …: they are compatible with the inclusions of the levels.
* **`DerivPair.hasFDerivAt_rep`**: if `G` is continuous on `I × (0,1)` and represents `w ∈ E_m`, then for almost every
  `y ∈ I × S¹` the function `G` is differentiable at `y`, with partial derivatives the values of `∂_s w`, `∂_t w`
  (`H³ ⊂ C¹`).
* **`fn_fderiv_of_hasDerivAt`**: the values of the derivative of a map into `H^{k,δ}(I × S¹)`, `k ≥ 2`, are the pointwise
  derivatives of its values.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg

noncomputable section

namespace SFT.Orbit

/-! ## 1. Derivatives on `ℝ × S¹` -/

lemma ae_openStrip : ∀ᵐ y ∂cyl, y ∈ openStrip := by
  have h : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), t ∈ Ioo (0 : ℝ) 1 := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
    (ν := volume.restrict (Ioc (0 : ℝ) 1))).ae h
  exact h2.mono fun y hy => ⟨mem_univ _, hy⟩

lemma ae_restrict_strip {I : Set ℝ} {p : ℝ × ℝ → Prop} (h : ∀ᵐ y ∂cyl, y.1 ∈ I → p y)
    (hI : MeasurableSet I) : ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)).restrict (I ×ˢ Ioo 0 1), p y := by
  rw [cyl_eq_restrict] at h
  have h1 := ae_restrict_of_ae_restrict_of_subset
    (Set.prod_mono (subset_univ I) Ioo_subset_Ioc_self) h
  filter_upwards [h1, ae_restrict_mem (hI.prod measurableSet_Ioo)] with y h2 h3
  exact h2 h3.1

lemma hasWeakDeriv_dsH {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (u : H (k + 1) hδ) :
    HasWeakDeriv 1 0 (H.val u) (H.val (dsH k hδ u)) :=
  (dv_spec (H.toSub u) (idxS k)).1.congr_ae (ae_eq_refl _) (coeFn_dsH u).symm

lemma hasWeakDeriv_dtH {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (u : H (k + 1) hδ) :
    HasWeakDeriv 0 1 (H.val u) (H.val (dtH k hδ u)) :=
  (dv_spec (H.toSub u) (idxT k)).1.congr_ae (ae_eq_refl _) (coeFn_dtH u).symm

/-- **`H³ ⊂ C¹`, locally**: if `G` is continuous on `I × (0,1)` and represents `u ∈ H^{k,δ}`, `k ≥ 3`, on
`I × S¹`, and `v`, `w` are the weak derivatives of `u`, then `G` has the partial derivatives `v`, `w` almost
everywhere on `I × S¹`. -/
theorem hasFDerivAt_of_rep {I : Set ℝ} (hI : IsOpen I) {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} {hδ : 0 ≤ δ}
    (u : H k hδ) {v w : Lp ℝ 2 cyl} (hv : HasWeakDeriv 1 0 (H.val u) v)
    (hw : HasWeakDeriv 0 1 (H.val u) w) {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (I ×ˢ Ioo 0 1))
    (h : ∀ᵐ y ∂cyl, y.1 ∈ I → H.val u y = G y) : ∀ᵐ y ∂cyl, y.1 ∈ I →
      HasFDerivAt G (v y • ContinuousLinearMap.fst ℝ ℝ ℝ + w y • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
  set u₃ : H 3 hδ := inclH hδ hδ hk le_rfl u
  obtain ⟨g, gs, gt, hg, -, -, e, es, et, hd⟩ := exists_C1_rep u₃
  have hv' : (v : ℝ × ℝ → ℝ) =ᵐ[cyl] gs :=
    (HasWeakDeriv.ae_eq hv (hasWeakDeriv_dsH u₃) (Lp.memLp _) (Lp.memLp _)).trans es
  have hw' : (w : ℝ × ℝ → ℝ) =ᵐ[cyl] gt :=
    (HasWeakDeriv.ae_eq hw (hasWeakDeriv_dtH u₃) (Lp.memLp _) (Lp.memLp _)).trans et
  have hopen : IsOpen (I ×ˢ Ioo (0 : ℝ) 1) := hI.prod isOpen_Ioo
  have h1 : ∀ᵐ y ∂cyl, y.1 ∈ I → G y = g y := by
    filter_upwards [h, e] with y a b hy
    exact (a hy).symm.trans b
  have heq : EqOn G g (I ×ˢ Ioo 0 1) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_strip h1 hI.measurableSet) hopen hG hg.continuousOn
  filter_upwards [hv', hw', ae_openStrip] with y e1 e2 e3 hy
  rw [e1, e2]
  exact (hd y e3).congr_of_eventuallyEq
    (heq.eventuallyEq_of_mem (hopen.mem_nhds ⟨hy, e3.2⟩))

/-- Derivatives are local: if `u`, `u'` agree on `I × S¹`, so do their weak derivatives. -/
theorem weakDeriv_local {I : Set ℝ} (hI : IsOpen I) {k k' : ℕ} (hk : 3 ≤ k) (hk' : 3 ≤ k') {δ δ' : ℝ}
    {hδ : 0 ≤ δ} {hδ' : 0 ≤ δ'} (u : H k hδ) (u' : H k' hδ') {v w v' w' : Lp ℝ 2 cyl}
    (hv : HasWeakDeriv 1 0 (H.val u) v) (hw : HasWeakDeriv 0 1 (H.val u) w)
    (hv' : HasWeakDeriv 1 0 (H.val u') v') (hw' : HasWeakDeriv 0 1 (H.val u') w')
    (h : ∀ᵐ y ∂cyl, y.1 ∈ I → H.val u y = H.val u' y) :
    ∀ᵐ y ∂cyl, y.1 ∈ I → v y = v' y ∧ w y = w' y := by
  obtain ⟨g, -, -, hg, -, -, e, -⟩ := exists_C1_rep (inclH hδ hδ hk le_rfl u)
  have e' : ∀ᵐ y ∂cyl, H.val u y = g y := e
  have h1 := hasFDerivAt_of_rep hI hk u hv hw hg.continuousOn (e'.mono fun y hy _ => hy)
  have h2 := hasFDerivAt_of_rep hI hk' u' hv' hw' hg.continuousOn (by
    filter_upwards [h, e'] with y a b hy
    exact (a hy).symm.trans b)
  filter_upwards [h1, h2] with y a b hy
  have h3 := (a hy).unique (b hy)
  have h4 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) h3
  have h5 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) h3
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h4 h5
  exact ⟨h4, h5⟩

/-! ## 2. Operators on restrictions -/

variable {I : Set ℝ} {E F : ScBanach} {M : SobModel I E} {N : SobModel I F}

namespace SobModel

variable (M N) in
/-- A bounded operator on `ℝ × S¹` which is local on `I`, on the restrictions to `I × S¹`. -/
def descOp {m : ℕ} (T : H (M.k m) (M.δ_nonneg m) →L[ℝ] H (N.k m) (N.δ_nonneg m))
    (hT : ∀ u v, (∀ᵐ y ∂cyl, y.1 ∈ I → H.val u y = H.val v y) →
      ∀ᵐ y ∂cyl, y.1 ∈ I → H.val (T u) y = H.val (T v) y) : E m →L[ℝ] F m :=
  have h : ∀ u, N.π m (T (M.lift (M.π m u))) = N.π m (T u) := fun u =>
    (N.π_eq_iff _ _).2 (hT _ _ ((M.π_eq_iff _ _).1 (M.π_lift _)))
  { toFun := fun w => N.π m (T (M.lift w))
    map_add' := fun w w' => by
      conv_lhs => rw [← M.π_lift w, ← M.π_lift w', ← map_add, h, map_add, map_add]
    map_smul' := fun c w => by
      conv_lhs => rw [← M.π_lift w, ← map_smul, h, map_smul, map_smul]
      rfl
    cont := by
      have hq := (M.π m).isOpenMap (M.surj m) |>.isQuotientMap (M.π m).continuous (M.surj m)
      refine hq.continuous_iff.2 (((N.π m).continuous.comp T.continuous).congr fun u => ?_)
      exact (h u).symm }

lemma fn_descOp {m : ℕ} (T : H (M.k m) (M.δ_nonneg m) →L[ℝ] H (N.k m) (N.δ_nonneg m))
    (hT : ∀ u v, (∀ᵐ y ∂cyl, y.1 ∈ I → H.val u y = H.val v y) →
      ∀ᵐ y ∂cyl, y.1 ∈ I → H.val (T u) y = H.val (T v) y) (w : E m) :
    ∀ᵐ y ∂cyl, y.1 ∈ I → N.fn (M.descOp N T hT w) y = H.val (T (M.lift w)) y := N.fn_π _

/-- Values of sums and multiples. -/
lemma fn_add {m : ℕ} (w w' : E m) :
    ∀ᵐ y ∂cyl, y.1 ∈ I → M.fn (w + w') y = M.fn w y + M.fn w' y := by
  have h : M.π m (M.lift (w + w')) = M.π m (M.lift w + M.lift w') := by
    rw [map_add, π_lift, π_lift, π_lift]
  filter_upwards [(M.π_eq_iff _ _).1 h, val_add_ae (M.lift w) (M.lift w')] with y e1 e2 hy
  exact (e1 hy).trans e2

lemma fn_smul {m : ℕ} (c : ℝ) (w : E m) :
    ∀ᵐ y ∂cyl, y.1 ∈ I → M.fn (c • w) y = c * M.fn w y := by
  have h : M.π m (M.lift (c • w)) = M.π m (c • M.lift w) := by
    rw [map_smul, π_lift, π_lift]
  filter_upwards [(M.π_eq_iff _ _).1 h, val_smul_ae c (M.lift w)] with y e1 e2 hy
  exact (e1 hy).trans e2

/-- **The values of a derivative are the pointwise derivatives of the values**, for maps into
`H^{k,δ}(I × S¹)`, `k ≥ 2`. -/
theorem fn_fderiv_of_hasDerivAt {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    (hk : 2 ≤ M.k m) {f : X → E m} {x v : X} (hf : DifferentiableAt ℝ f x) {G : ℝ → ℝ × ℝ → ℝ}
    {G' : ℝ × ℝ → ℝ} (hG : ∀ ε, ∀ᵐ y ∂cyl, y.1 ∈ I → M.fn (f (x + ε • v)) y = G ε y)
    (hd : ∀ᵐ y ∂cyl, y.1 ∈ I → HasDerivAt (fun ε => G ε y) (G' y) 0) :
    ∀ᵐ y ∂cyl, y.1 ∈ I → M.fn (fderiv ℝ f x v) y = G' y := by
  set w := fderiv ℝ f x v
  have h2 : HasDerivAt (fun ε : ℝ => x + ε • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h3 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]; exact hf.hasFDerivAt
  have h4 : HasDerivAt (fun ε : ℝ => f (x + ε • v)) w 0 := by
    have h5 := h3.comp_hasDerivAt (0 : ℝ) h2
    exact h5
  -- the sequence `ε_n = 1/(n+1)`
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he0 : ∀ n, e n ≠ 0 := fun n => by simp only [e]; positivity
  have he : Tendsto e atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall he0⟩
  have h6 : Tendsto (fun n => (e n)⁻¹ • (f (x + e n • v) - f x)) atTop (𝓝 w) := by
    have := (hasDerivAt_iff_tendsto_slope_zero.1 h4).comp he
    simpa only [zero_add, zero_smul, add_zero, Function.comp_def] using this
  obtain ⟨C, hC0, hC⟩ := M.exists_sup_bound hk
  have h7 : ∀ᵐ y ∂cyl, ∀ n, y.1 ∈ I →
      |(e n)⁻¹ * (G (e n) y - G 0 y) - M.fn w y| ≤
        C * ‖(e n)⁻¹ • (f (x + e n • v) - f x) - w‖ := ae_all_iff.2 fun n => by
    have hG0 := hG 0
    simp only [zero_smul, add_zero] at hG0
    filter_upwards [hC ((e n)⁻¹ • (f (x + e n • v) - f x) - w),
      M.fn_sub ((e n)⁻¹ • (f (x + e n • v) - f x)) w, M.fn_smul (e n)⁻¹ (f (x + e n • v) - f x),
      M.fn_sub (f (x + e n • v)) (f x), hG (e n), hG0] with y a1 a2 a3 a4 a5 a6 hy
    have := a1 hy
    rwa [a2 hy, a3 hy, a4 hy, a5 hy, a6 hy] at this
  have h8 : Tendsto (fun n => C * ‖(e n)⁻¹ • (f (x + e n • v) - f x) - w‖) atTop (𝓝 0) := by
    have := ((h6.sub_const w).norm).const_mul C
    simpa only [sub_self, norm_zero, mul_zero] using this
  filter_upwards [h7, hd] with y a1 a2 hy
  have b1 : Tendsto (fun n => (e n)⁻¹ * (G (e n) y - G 0 y)) atTop (𝓝 (M.fn w y)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h8)
    exact a1 n hy
  have b2 := (hasDerivAt_iff_tendsto_slope_zero.1 (a2 hy)).comp he
  simp only [zero_add, Function.comp_def, smul_eq_mul] at b2
  exact tendsto_nhds_unique b1 b2

end SobModel

/-! ## 3. The derivatives on the scales -/

/-- The levels of `F` have one derivative less than those of `E`, and at least two. -/
structure DerivPair (M : SobModel I E) (N : SobModel I F) : Prop where
  isOpen : IsOpen I
  two_le : ∀ m, 2 ≤ N.k m
  succ_le : ∀ m, N.k m + 1 ≤ M.k m
  δ_le : ∀ m, N.δ m ≤ M.δ m

/-- `E = H^{ℓ+1,δ}(I × S¹)`, `F = H^{ℓ,δ}(I × S¹)`, `ℓ ≥ 2`. -/
theorem derivPair_restr {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    (hI : IsOpen I) : DerivPair (SobModel.restr (ℓ + 1) δ h0 hmono I hI.measurableSet)
      (SobModel.restr ℓ δ h0 hmono I hI.measurableSet) where
  isOpen := hI
  two_le m := show 2 ≤ ℓ + m by omega
  succ_le m := show ℓ + m + 1 ≤ ℓ + 1 + m by omega
  δ_le m := le_refl (δ m)

/-- The same on `ℝ × S¹`. -/
theorem derivPair_full {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    DerivPair (SobModel.full (ℓ + 1) δ h0 hmono) (SobModel.full ℓ δ h0 hmono) where
  isOpen := isOpen_univ
  two_le m := show 2 ≤ ℓ + m by omega
  succ_le m := show ℓ + m + 1 ≤ ℓ + 1 + m by omega
  δ_le m := le_refl (δ m)

namespace DerivPair

variable (h : DerivPair M N)

include h in
lemma three_le (m : ℕ) : 3 ≤ M.k m := by have := h.two_le m; have := h.succ_le m; omega

/-- The inclusion on `ℝ × S¹`. -/
def inclT (m : ℕ) : H (M.k m) (M.δ_nonneg m) →L[ℝ] H (N.k m) (N.δ_nonneg m) :=
  inclH _ _ (Nat.le_of_succ_le (h.succ_le m)) (h.δ_le m)

/-- `∂_s` on `ℝ × S¹`. -/
def dsT (m : ℕ) : H (M.k m) (M.δ_nonneg m) →L[ℝ] H (N.k m) (N.δ_nonneg m) :=
  (dsH _ _).comp (inclH _ _ (h.succ_le m) (h.δ_le m))

/-- `∂_t` on `ℝ × S¹`. -/
def dtT (m : ℕ) : H (M.k m) (M.δ_nonneg m) →L[ℝ] H (N.k m) (N.δ_nonneg m) :=
  (dtH _ _).comp (inclH _ _ (h.succ_le m) (h.δ_le m))

lemma weak_dsT {m : ℕ} (u : H (M.k m) (M.δ_nonneg m)) :
    HasWeakDeriv 1 0 (H.val u) (H.val (h.dsT m u)) :=
  hasWeakDeriv_dsH (inclH (N.δ_nonneg m) (M.δ_nonneg m) (h.succ_le m) (h.δ_le m) u)

lemma weak_dtT {m : ℕ} (u : H (M.k m) (M.δ_nonneg m)) :
    HasWeakDeriv 0 1 (H.val u) (H.val (h.dtT m u)) :=
  hasWeakDeriv_dtH (inclH (N.δ_nonneg m) (M.δ_nonneg m) (h.succ_le m) (h.δ_le m) u)

lemma local_T {m m' : ℕ} (u : H (M.k m) (M.δ_nonneg m)) (v : H (M.k m') (M.δ_nonneg m'))
    (huv : ∀ᵐ y ∂cyl, y.1 ∈ I → H.val u y = H.val v y) : ∀ᵐ y ∂cyl, y.1 ∈ I →
      H.val (h.dsT m u) y = H.val (h.dsT m' v) y ∧ H.val (h.dtT m u) y = H.val (h.dtT m' v) y :=
  weakDeriv_local h.isOpen (h.three_le m) (h.three_le m') u v (h.weak_dsT u) (h.weak_dtT u)
    (h.weak_dsT v) (h.weak_dtT v) huv

/-- The inclusion `E_m → F_m`. -/
def incl (m : ℕ) : E m →L[ℝ] F m := M.descOp N (h.inclT m) fun _ _ huv => huv

/-- **`∂_s : E_m → F_m`.** -/
def ds (m : ℕ) : E m →L[ℝ] F m := M.descOp N (h.dsT m) fun _ _ huv =>
  (h.local_T _ _ huv).mono fun _ e hy => (e hy).1

/-- **`∂_t : E_m → F_m`.** -/
def dt (m : ℕ) : E m →L[ℝ] F m := M.descOp N (h.dtT m) fun _ _ huv =>
  (h.local_T _ _ huv).mono fun _ e hy => (e hy).2

/-- The inclusion does not change the values. -/
lemma fn_incl {m : ℕ} (w : E m) : ∀ᵐ y ∂cyl, y.1 ∈ I → N.fn (h.incl m w) y = M.fn w y :=
  SobModel.fn_descOp _ _ w

/-- **The derivatives are the classical derivatives of a continuous representative**, almost everywhere. -/
theorem hasFDerivAt_rep {m : ℕ} (w : E m) {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (I ×ˢ Ioo 0 1))
    (hw : ∀ᵐ y ∂cyl, y.1 ∈ I → M.fn w y = G y) : ∀ᵐ y ∂cyl, y.1 ∈ I →
      HasFDerivAt G (N.fn (h.ds m w) y • ContinuousLinearMap.fst ℝ ℝ ℝ +
        N.fn (h.dt m w) y • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
  filter_upwards [hasFDerivAt_of_rep h.isOpen (h.three_le m) (M.lift w) (h.weak_dsT _) (h.weak_dtT _) hG hw,
    SobModel.fn_descOp (h.dsT m) (fun _ _ huv => (h.local_T _ _ huv).mono fun _ e hy => (e hy).1) w,
    SobModel.fn_descOp (h.dtT m) (fun _ _ huv => (h.local_T _ _ huv).mono fun _ e hy => (e hy).2) w]
    with y e1 e2 e3 hy
  rw [show N.fn (h.ds m w) y = _ from e2 hy, show N.fn (h.dt m w) y = _ from e3 hy]
  exact e1 hy

include h in
/-- Every `w ∈ E_m` has a representative, continuous on `ℝ × ℝ`. -/
lemma exists_rep {m : ℕ} (w : E m) : ∃ G : ℝ × ℝ → ℝ, Continuous G ∧ ∀ᵐ y ∂cyl, y.1 ∈ I → M.fn w y = G y := by
  obtain ⟨G, hG, hw, -⟩ := exists_continuous_rep_wt (by have := h.three_le m; omega) (M.δ_nonneg m) (M.lift w)
  exact ⟨G, hG, hw.mono fun y hy _ => hy⟩

/-- The derivatives on the levels `m` and `0` agree. -/
lemma fn_toBase_deriv {m : ℕ} (w : E m) : ∀ᵐ y ∂cyl, y.1 ∈ I →
    N.fn (h.ds 0 (E.toBase m w)) y = N.fn (h.ds m w) y ∧
      N.fn (h.dt 0 (E.toBase m w)) y = N.fn (h.dt m w) y := by
  obtain ⟨G, hG, hw⟩ := h.exists_rep w
  have h1 := h.hasFDerivAt_rep w hG.continuousOn hw
  have h2 := h.hasFDerivAt_rep (m := 0) (E.toBase m w) hG.continuousOn (by
    filter_upwards [M.fn_toBase w, hw] with y a b hy
    exact (a hy).trans (b hy))
  filter_upwards [h1, h2] with y a b hy
  have h3 := (b hy).unique (a hy)
  have h4 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) h3
  have h5 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) h3
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h4 h5
  exact ⟨h4, h5⟩

end DerivPair

end SFT.Orbit
