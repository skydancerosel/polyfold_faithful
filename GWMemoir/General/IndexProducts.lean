import GWMemoir.General.IndexMeromorphic
import GWMemoir.General.IndexIntegral

/-!
# Line bundles on a closed surface: products, the dual twisted by the canonical bundle, poles

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11): line
bundles, used for the duality in the index formula.

* `FrameSystem.secAt_transfer`, `FrameSystem.frmAt_transfer`, `FrameSystem.dfun_eq_at`: the frame at
  `y` used near a point `z` close to `y`; `FrameSystem.cut_sec`, `FrameSystem.cut_frm`: cut-offs.
* `IsProd 𝔞 𝔟 𝔠`: the frames of the line bundle `𝔠` are the products of those of `𝔞` and `𝔟`;
  `IsProd.mulFrm`, `IsProd.mulSec`: products; **`IsProd.dfun_mul`**: `D(a b) = a D b` for `D a = 0`.
* `canAt X T`: the canonical bundle with the exceptional set `T`; `intAt T`: the integral;
  `intAt_D`, `intAt_ne_zero`: Stokes' theorem and positivity.
* `dualSys 𝔤`: the bundle `K ⊗ 𝔤*`.
* `poleAt 𝔤 hp n`, `vanishAt 𝔤 hp n`: poles, respectively zeros, of order `n` at `p`;
  `poleAt_index`, `vanishAt_index`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Polyfold

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. One frame at the points nearby -/

namespace FrameSystem

section Transfer

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] {𝔤 : FrameSystem X W}

variable (𝔤) in
/-- The frame at `y` gives smooth sections at the points near `y`. -/
lemma secAt_transfer (y : X.S) : ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → ∀ f : X.S → W, SmoothNear f z →
    𝔤.SecAt (fun x => 𝔤.g y x (f x)) z := by
  filter_upwards [𝔤.hol y] with z h4 hzT f h2
  refine ⟨fun x => (Ring.inverse (𝔤.g z x) * 𝔤.g y x) (f x),
    (h4 hzT).smoothNear.clm_applyC h2, ?_⟩
  filter_upwards [𝔤.unit z] with x h7 h8
  exact (mul_ringInverse_apply (h7 h8) _).symm

variable (𝔤) in
/-- The frame at `y` gives smooth forms at the points near `y`. -/
lemma frmAt_transfer (y : X.S) : ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → ∀ f : X.S → W, SmoothNear f z →
    𝔤.FrmAt (fun x => cf y x • 𝔤.g y x (f x)) z := by
  filter_upwards [𝔤.hol y, eventually_mem_ctr y] with z h4 h9 hzT f h2
  have hc : SmoothNear (fun x => (starRingEnd ℂ) ((coDeriv (ctr z) x)⁻¹ * coDeriv (ctr y) x)) z :=
    (holAtW_coDeriv_ratio h9).smoothNear.comp_contDiff (T := starRingEnd ℂ)
      Complex.conjCLE.contDiff
  refine ⟨fun x => (starRingEnd ℂ) ((coDeriv (ctr z) x)⁻¹ * coDeriv (ctr y) x) •
    (Ring.inverse (𝔤.g z x) * 𝔤.g y x) (f x), hc.smulC ((h4 hzT).smoothNear.clm_applyC h2), ?_⟩
  filter_upwards [𝔤.unit z, eventually_mem_ctr z] with x h7 h13 h8
  have e : cf y x = cf z x *
      (starRingEnd ℂ) ((coDeriv (ctr z) x)⁻¹ * coDeriv (ctr y) x) := by
    rw [cf, cf, ← map_mul, mul_inv_cancel_left₀ (coDeriv_ne_zero (ctr_hol z) h13)]
  beta_reduce
  rw [map_smul, smul_smul, ← e]
  congr 1
  exact (mul_ringInverse_apply (h7 h8) _).symm

variable (𝔤) in
/-- `D((g y) f) = (g y) ∂̄f` at the points near `y`. -/
lemma dfun_eq_at (y : X.S) : ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → ∀ η f : X.S → W, SmoothNear f z →
    (∀ᶠ x in 𝓝 z, x ∉ 𝔤.T → η x = 𝔤.g y x (f x)) →
      𝔤.dfun η z = cf y z • 𝔤.g y z (surfaceDbar (ctr y) f z) := by
  filter_upwards [𝔤.hol y, eventually_mem_ctr y] with z h2 h4 hzT η f h3 h1
  have h5 : (fun x => Ring.inverse (𝔤.g z x) (η x)) =ᶠ[𝓝 z]
      fun x => (Ring.inverse (𝔤.g z x) * 𝔤.g y x) (f x) := by
    filter_upwards [h1, eventually_notMem_finset hzT] with x h6 h7
    rw [h6 h7]; rfl
  rw [dfun, if_neg hzT, dbarS_congr h5, dbarS_clm_apply (h2 hzT) h3]
  change 𝔤.g z z (Ring.inverse (𝔤.g z z) (𝔤.g y z _)) = _
  rw [mul_ringInverse_apply ((𝔤.unit z).self_of_nhds hzT), dbarS_eq_surfaceDbar (ctr_hol y) h4 h3,
    map_smul]
  rfl

/-- **Cut-off of a section.** -/
lemma cut_sec {χ : X.S → ℝ} (hχ : ∀ z, SmoothNear χ z) {N : Set X.S} (hN : IsClosed N)
    (h0 : ∀ z ∉ N, χ z = 0) {η : X.S → W} (h : ∀ z ∈ N, 𝔤.SecAt η z) :
    cutOff 𝔤.T (fun z => χ z • η z) ∈ 𝔤.sec := by
  refine ⟨fun z hz => cutOff_of_mem hz, fun z => ?_⟩
  by_cases hz : z ∈ N
  · exact ((h z hz).smul_real (hχ z)).congr
      (Eventually.of_forall fun x hx =>
      (cutOff_of_notMem (η := fun z => χ z • η z) hx).symm)
  · refine (SecAt.zero z).congr ?_
    filter_upwards [hN.isOpen_compl.mem_nhds hz] with x hx hxT
    rw [cutOff_of_notMem hxT, h0 x hx, zero_smul]

/-- **Cut-off of a form.** -/
lemma cut_frm {χ : X.S → ℝ} (hχ : ∀ z, SmoothNear χ z) {N : Set X.S} (hN : IsClosed N)
    (h0 : ∀ z ∉ N, χ z = 0) {η : X.S → W} (h : ∀ z ∈ N, 𝔤.FrmAt η z) :
    cutOff 𝔤.T (fun z => χ z • η z) ∈ 𝔤.frm := by
  refine ⟨fun z hz => cutOff_of_mem hz, fun z => ?_⟩
  by_cases hz : z ∈ N
  · exact ((h z hz).smul_real (hχ z)).congr
      (Eventually.of_forall fun x hx =>
      (cutOff_of_notMem (η := fun z => χ z • η z) hx).symm)
  · refine (FrmAt.zero z).congr ?_
    filter_upwards [hN.isOpen_compl.mem_nhds hz] with x hx hxT
    rw [cutOff_of_notMem hxT, h0 x hx, zero_smul]

/-- A smooth section with `(g y) h` near every `y`, `h` holomorphic, has `D η = 0`. -/
lemma dfun_eq_zero_of_hol {η : X.S → W} {T' : Finset X.S} (hT : 𝔤.T ⊆ T') (hη : η ∈ 𝔤.sec)
    (h : ∀ y, ∃ f : X.S → W, HolAtW f y ∧ ∀ᶠ z in 𝓝 y, z ∉ T' → η z = 𝔤.g y z (f z)) :
    𝔤.dfun η = 0 := by
  funext y
  by_cases hy : y ∈ 𝔤.T
  · exact dfun_of_mem hy
  obtain ⟨f, hf, h1⟩ := h y
  obtain ⟨k, hk, h2⟩ := hη.2 y
  have h3 : k =ᶠ[𝓝 y] f := by
    refine eventuallyEq_of_off (T := T') hk hf.smoothNear ?_
    filter_upwards [h1, h2, 𝔤.unit y] with z h3 h4 h5 h6
    have h7 : z ∉ 𝔤.T := fun h => h6 (hT h)
    have := congrArg (fun v => Ring.inverse (𝔤.g y z) v) ((h4 h7).symm.trans (h3 h6))
    beta_reduce at this
    rwa [ringInverse_mul_apply (h5 h7), ringInverse_mul_apply (h5 h7)] at this
  have h4 := (dfun_eq (𝔤 := 𝔤) hk h2).self_of_nhds hy
  have h5 : dbarS k y = 0 := by rw [dbarS_congr h3]; exact dbarS_of_hol hf
  rw [dbarS_eq_surfaceDbar (ctr_hol y) (mem_ctr y) hk] at h5
  have h6 := (smul_eq_zero.1 h5).resolve_left (cf_ne_zero (mem_ctr y))
  rw [h4, h6, map_zero, smul_zero]; rfl

end Transfer

end FrameSystem

/-! ## 2. Products of line bundles -/

lemma scalar_mul_apply (A B : ℂ →L[ℂ] ℂ) (x y : ℂ) : (A * B) (x * y) = A x * B y := by
  have h : ∀ (C : ℂ →L[ℂ] ℂ) (v : ℂ), C v = v * C 1 := fun C v => by
    conv_lhs => rw [← mul_one v, ← smul_eq_mul, map_smul, smul_eq_mul]
  change A (B (x * y)) = _
  rw [h B, h A, h A x, h B y]; ring

lemma scalar_mul_comm (A B : ℂ →L[ℂ] ℂ) : A * B = B * A := by
  ext
  have h1 := scalar_mul_apply A B 1 1
  have h2 := scalar_mul_apply B A 1 1
  rw [mul_one] at h1 h2
  rw [h1, h2, mul_comm]

/-- **The frames of the line bundle `𝔠` are the products of the frames of `𝔞` and `𝔟`.** -/
structure IsProd (𝔞 𝔟 𝔠 : FrameSystem X ℂ) : Prop where
  left : 𝔞.T = 𝔠.T
  right : 𝔟.T = 𝔠.T
  eq : ∀ y, ∀ᶠ z in 𝓝 y, z ∉ 𝔠.T → 𝔞.g y z * 𝔟.g y z = 𝔠.g y z

namespace IsProd

variable {𝔞 𝔟 𝔠 : FrameSystem X ℂ} (h : IsProd 𝔞 𝔟 𝔠)

include h

lemma symm : IsProd 𝔟 𝔞 𝔠 :=
  ⟨h.right, h.left, fun y => (h.eq y).mono fun z hz hzT => by rw [scalar_mul_comm, hz hzT]⟩

lemma mul_mem_sec {a b : X.S → ℂ} (ha : a ∈ 𝔞.sec) (hb : b ∈ 𝔟.sec) :
    (fun z => a z * b z) ∈ 𝔠.sec := by
  refine ⟨fun z hz => by beta_reduce; rw [ha.1 z (h.left ▸ hz), zero_mul], fun y => ?_⟩
  obtain ⟨f, hf, h1⟩ := ha.2 y
  obtain ⟨k, hk, h2⟩ := hb.2 y
  refine ⟨fun z => f z * k z, hf.smulC hk, ?_⟩
  filter_upwards [h1, h2, h.eq y] with z h3 h4 h5 hz
  rw [h3 (h.left ▸ hz), h4 (h.right ▸ hz), ← h5 hz, scalar_mul_apply]

lemma mul_mem_frm {a θ : X.S → ℂ} (ha : a ∈ 𝔞.sec) (hθ : θ ∈ 𝔟.frm) :
    (fun z => a z * θ z) ∈ 𝔠.frm := by
  refine ⟨fun z hz => by beta_reduce; rw [ha.1 z (h.left ▸ hz), zero_mul], fun y => ?_⟩
  obtain ⟨f, hf, h1⟩ := ha.2 y
  obtain ⟨k, hk, h2⟩ := hθ.2 y
  refine ⟨fun z => f z * k z, hf.smulC hk, ?_⟩
  filter_upwards [h1, h2, h.eq y] with z h3 h4 h5 hz
  rw [h3 (h.left ▸ hz), h4 (h.right ▸ hz), ← h5 hz, scalar_mul_apply, smul_eq_mul, smul_eq_mul,
    mul_left_comm]

/-- **`D(a b) = a D b` if `D a = 0`.** -/
theorem dfun_mul {a b : X.S → ℂ} (ha : a ∈ 𝔞.sec) (h0 : 𝔞.dfun a = 0) (hb : b ∈ 𝔟.sec) (z : X.S) :
    𝔠.dfun (fun z => a z * b z) z = a z * 𝔟.dfun b z := by
  by_cases hz : z ∈ 𝔠.T
  · rw [FrameSystem.dfun_of_mem hz, ha.1 z (h.left ▸ hz), zero_mul]
  obtain ⟨f, hf, h1⟩ := FrameSystem.hol_germ ha h0 z
  obtain ⟨k, hk, h2⟩ := hb.2 z
  have h3 := (FrameSystem.dfun_eq (𝔤 := 𝔠) (η := fun z => a z * b z) (f := fun z => f z * k z)
    (hf.smoothNear.smulC hk) (by
      filter_upwards [h1, h2, h.eq z] with x h3 h4 h5 hx
      rw [h3 (h.left ▸ hx), h4 (h.right ▸ hx), ← h5 hx, scalar_mul_apply])).self_of_nhds hz
  have h4 := (FrameSystem.dfun_eq hk h2).self_of_nhds (h.right ▸ hz)
  have h5 : surfaceDbar (ctr z) (fun z => f z * k z) z = f z * surfaceDbar (ctr z) k z := by
    have h6 : HolAtW (fun x => f x • ContinuousLinearMap.id ℂ ℂ) z := hf.smul (HolAtW.const _)
    have h7 := dbarW_clm_apply (h := fun w => f ((ctr z).symm w) • ContinuousLinearMap.id ℂ ℂ)
      (f := fun w => k ((ctr z).symm w)) (z := ctr z z)
      (h6.read (ctr_hol z) (mem_ctr z)).differentiableAt (hk.differentiableAt (ctr_hol z) (mem_ctr z))
    rw [(ctr z).left_inv (mem_ctr z)] at h7
    exact h7
  rw [h3, h4, h5, ← (h.eq z).self_of_nhds hz, scalar_mul_apply, h1.self_of_nhds (h.left ▸ hz),
    smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- The product of sections and forms. -/
def mulFrm : 𝔞.sec →ₗ[ℂ] 𝔟.frm →ₗ[ℂ] 𝔠.frm :=
  LinearMap.mk₂ ℂ (fun a θ => ⟨fun z => a.1 z * θ.1 z, h.mul_mem_frm a.2 θ.2⟩)
    (fun a a' θ => Subtype.ext (funext fun z => add_mul _ _ _))
    (fun c a θ => Subtype.ext (funext fun z => mul_assoc _ _ _))
    (fun a θ θ' => Subtype.ext (funext fun z => mul_add _ _ _))
    (fun c a θ => Subtype.ext (funext fun z => mul_left_comm _ _ _))

omit h in
lemma mulFrm_val (h : IsProd 𝔞 𝔟 𝔠) (a : 𝔞.sec) (θ : 𝔟.frm) (z : X.S) :
    (h.mulFrm a θ).1 z = a.1 z * θ.1 z := rfl

lemma mulFrm_D {a : 𝔞.sec} (h0 : 𝔞.D a = 0) (b : 𝔟.sec) :
    h.mulFrm a (𝔟.D b) = 𝔠.D ⟨fun z => a.1 z * b.1 z, h.mul_mem_sec a.2 b.2⟩ :=
  Subtype.ext (funext fun z => (h.dfun_mul a.2 (congrArg Subtype.val h0) b.2 z).symm)

end IsProd

/-! ## 3. The canonical bundle with an exceptional set, and the integral -/

variable (X) in
/-- The canonical bundle with the exceptional set `T`. -/
def canAt (T : Finset X.S) : FrameSystem X ℂ := (canSys X).enlarge (T' := T) (Finset.empty_subset T)

lemma canAt_T (T : Finset X.S) : (canAt X T).T = T := rfl

lemma canAt_g (T : Finset X.S) (y z : X.S) (v : ℂ) :
    (canAt X T).g y z v = coDeriv (ctr y) z * v := rfl

/-- The integral of the `(1,1)`-forms given off `T`. -/
def intAt (T : Finset X.S) : (canAt X T).frm →ₗ[ℂ] ℂ :=
  (surfInt X).comp ((canSys X).enlargeFrm (T' := T) (Finset.empty_subset T)).symm.toLinearMap

lemma intAt_D (T : Finset X.S) (a : (canAt X T).sec) : intAt T ((canAt X T).D a) = 0 := by
  obtain ⟨a, rfl⟩ := ((canSys X).enlargeSec (T' := T) (Finset.empty_subset T)).surjective a
  have h := (canSys X).enlarge_D (T' := T) (Finset.empty_subset T) a
  change surfInt X (((canSys X).enlargeFrm (T' := T) _).symm
    (((canSys X).enlarge (T' := T) _).D ((canSys X).enlargeSec _ a))) = 0
  rw [h, LinearEquiv.symm_apply_apply, surfInt_D]

/-- **Positivity off `T`.** -/
lemma intAt_ne_zero {T : Finset X.S} (θ : (canAt X T).frm) (h : ∀ z, 0 ≤ (θ.1 z).re) {z₀ : X.S}
    (h0 : 0 < (θ.1 z₀).re) : intAt T θ ≠ 0 := by
  obtain ⟨τ, rfl⟩ := ((canSys X).enlargeFrm (T' := T) (Finset.empty_subset T)).surjective θ
  have hτ : ∀ z ∉ T, ((canSys X).enlargeFrm (T' := T) (Finset.empty_subset T) τ).1 z = τ.1 z :=
    fun z hz => FrameSystem.cutOff_of_notMem hz
  have hz₀ : z₀ ∉ T := fun hz => by
    have : ((canSys X).enlargeFrm (T' := T) (Finset.empty_subset T) τ).1 z₀ = 0 :=
      FrameSystem.cutOff_of_mem hz
    rw [this] at h0
    exact lt_irrefl _ h0
  have h1 : ∀ z, 0 ≤ (τ.1 z).re := by
    intro z
    obtain ⟨s, hs, h2⟩ := canSys_frm_near τ.2 z
    have h3 : 0 ≤ (s z).re := by
      have h4 : Tendsto (fun x => (s x).re) (𝓝[≠] z) (𝓝 (s z).re) :=
        ((Complex.continuous_re.continuousAt.comp hs.continuousAt_near).tendsto).mono_left
          nhdsWithin_le_nhds
      refine ge_of_tendsto h4 ?_
      rw [eventually_nhdsWithin_iff]
      filter_upwards [h2, eventually_notMem_of_ne T z, eventually_mem_ctr z] with x h5 h6 h7 h8
      have h9 := h x
      rw [hτ x (h6 h8), h5, Complex.re_ofReal_mul] at h9
      exact nonneg_of_mul_nonneg_right h9
        (Complex.normSq_pos.2 (coDeriv_ne_zero (ctr_hol z) h7))
    rw [h2.self_of_nhds, Complex.re_ofReal_mul]
    exact mul_nonneg (Complex.normSq_nonneg _) h3
  rw [hτ z₀ hz₀] at h0
  have h2 := surfInt_pos τ h1 h0
  intro h3
  have h4 : intAt T ((canSys X).enlargeFrm (T' := T) (Finset.empty_subset T) τ) = surfInt X τ := by
    change surfInt X (((canSys X).enlargeFrm (T' := T) _).symm _) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [← h4, h3] at h2
  exact lt_irrefl _ h2

/-! ## 4. The dual bundle twisted by the canonical bundle -/

lemma inverse_smul_scalar {c : ℂ} (hc : c ≠ 0) (A : ℂ →L[ℂ] ℂ) (hA : IsUnit A) :
    Ring.inverse (c • A) = c⁻¹ • Ring.inverse A := by
  obtain ⟨U, rfl⟩ := hA
  rw [Ring.inverse_unit]
  exact Ring.inverse_unit (⟨c • (U : ℂ →L[ℂ] ℂ), c⁻¹ • ((U⁻¹ : (ℂ →L[ℂ] ℂ)ˣ) : ℂ →L[ℂ] ℂ),
    by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, U.mul_inv, one_smul],
    by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, U.inv_mul, one_smul]⟩ : (ℂ →L[ℂ] ℂ)ˣ)

/-- **The line bundle `K ⊗ 𝔤*`.** -/
def dualSys (𝔤 : FrameSystem X ℂ) : FrameSystem X ℂ where
  T := 𝔤.T
  g y z := coDeriv (ctr y) z • Ring.inverse (𝔤.g y z)
  unit y := by
    filter_upwards [eventually_mem_ctr y, 𝔤.unit y] with z hz h1 h2
    exact (isUnit_ringInverse (h1 h2)).smul (Units.mk0 _ (coDeriv_ne_zero (ctr_hol y) hz))
  hol y := by
    filter_upwards [eventually_mem_ctr y, 𝔤.hol y, 𝔤.unit y] with z hz h1 h2 h3
    have h4 := (h1 h3).inverse ((isUnit_ringInverse ((𝔤.unit z).self_of_nhds h3)).mul (h2 h3))
    refine ((holAtW_coDeriv_ratio hz).smul h4).congr ?_
    have h5 : ∀ᶠ x in 𝓝 z, IsUnit (Ring.inverse (𝔤.g z x) * 𝔤.g y x) :=
      eventually_isUnit_of_hol (h1 h3) ((isUnit_ringInverse ((𝔤.unit z).self_of_nhds h3)).mul (h2 h3))
    filter_upwards [eventually_mem_ctr z, 𝔤.unit z, eventually_notMem_finset h3, h5]
      with x hx h6 h7 h8
    have hUz := h6 h7
    have hUy : IsUnit (𝔤.g y x) := by
      have := hUz.mul h8
      rwa [← mul_assoc, Ring.mul_inverse_cancel _ hUz, one_mul] at this
    obtain ⟨U, hU⟩ := hUz
    obtain ⟨V, hV⟩ := hUy
    rw [inverse_smul_scalar (coDeriv_ne_zero (ctr_hol z) hx) _ (isUnit_ringInverse (h6 h7)),
      smul_mul_smul_comm]
    congr 1
    rw [← hU, ← hV, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit, inv_inv,
      ← Units.val_mul, Ring.inverse_unit, mul_inv_rev, inv_inv, Units.val_mul, scalar_mul_comm]

lemma isProd_dual (𝔤 : FrameSystem X ℂ) : IsProd 𝔤 (dualSys 𝔤) (canAt X 𝔤.T) where
  left := rfl
  right := rfl
  eq y := by
    filter_upwards [𝔤.unit y] with z h1 h2
    change 𝔤.g y z * (coDeriv (ctr y) z • Ring.inverse (𝔤.g y z)) = coDeriv (ctr y) z • 1
    rw [mul_smul_comm, Ring.mul_inverse_cancel _ (h1 h2)]

/-! ## 5. Poles and zeros at one point -/

lemma rk_one_scalar : rk (1 : ℂ →L[ℂ] ℂ) = 1 := by
  have h : LinearMap.range ((1 : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ) = ⊤ := LinearMap.range_id
  rw [rk, h, finrank_top, finrank_self, Nat.cast_one]

lemma stepC_one_scalar (w : ℂ) : stepC (1 : ℂ →L[ℂ] ℂ) w = w • 1 := by
  rw [stepC, sub_self, add_zero]

/-- The germ `w^n`. -/
def powGerm (n : ℕ) (w : ℂ) : ℂ →L[ℂ] ℂ := w ^ n • 1

/-- The germ `w^(-n)`. -/
def invPowGerm (n : ℕ) (w : ℂ) : ℂ →L[ℂ] ℂ := (w ^ n)⁻¹ • 1

lemma germOrd_pow (n : ℕ) : GermOrd (powGerm n) n := by
  induction n with
  | zero =>
    exact (GermOrd.unit (Q := fun _ => 1) analyticAt_const isUnit_one).congr
      (Eventually.of_forall fun w => by rw [powGerm, pow_zero, one_smul])
  | succ n ih =>
    have h := GermOrd.step (p := (1 : ℂ →L[ℂ] ℂ)) (one_mul 1) ih
    rw [rk_one_scalar] at h
    push_cast
    refine h.congr (Eventually.of_forall fun w => ?_)
    beta_reduce
    rw [stepC_one_scalar, powGerm, powGerm, smul_mul_smul_comm, one_mul, pow_succ]

lemma germOrd_invPow (n : ℕ) : GermOrd (invPowGerm n) (-n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, neg_zero]
    exact (GermOrd.unit (Q := fun _ => 1) analyticAt_const isUnit_one).congr
      (Eventually.of_forall fun w => by rw [invPowGerm, pow_zero, inv_one, one_smul])
  | succ n ih =>
    have h := GermOrd.unstep (Q := invPowGerm (n + 1)) (p := (1 : ℂ →L[ℂ] ℂ)) (d := -n) (one_mul 1)
      (ih.congr (by
        filter_upwards [ne_zero_nhdsNE] with w hw
        rw [stepC_one_scalar, invPowGerm, invPowGerm, smul_mul_smul_comm, one_mul, pow_succ, mul_inv,
          mul_assoc, inv_mul_cancel₀ hw, mul_one]))
    rw [rk_one_scalar] at h
    push_cast
    have e : -((n : ℤ) + 1) = -n - 1 := by ring
    rw [e]; exact h

variable (𝔤 : FrameSystem X ℂ) {p : X.S} (hp : p ∈ 𝔤.T)

/-- Sections of `𝔤` which may have a pole of order `n` at `p`. -/
def poleAt (n : ℕ) : FrameSystem X ℂ := 𝔤.mulGerm hp (invPowGerm n) (germOrd_invPow n).regularOff

/-- Sections of `𝔤` with a zero of order `n` at `p`. -/
def vanishAt (n : ℕ) : FrameSystem X ℂ := 𝔤.mulGerm hp (powGerm n) (germOrd_pow n).regularOff

lemma poleAt_T (n : ℕ) : (poleAt 𝔤 hp n).T = 𝔤.T := rfl

lemma vanishAt_T (n : ℕ) : (vanishAt 𝔤 hp n).T = 𝔤.T := rfl

lemma poleAt_index (h : 𝔤.IsFinite) (n : ℕ) :
    (poleAt 𝔤 hp n).IsFinite ∧ (poleAt 𝔤 hp n).index = 𝔤.index + n := by
  have := FrameSystem.mulGerm_index h hp (germOrd_invPow n)
  rwa [sub_neg_eq_add] at this

lemma vanishAt_index (h : 𝔤.IsFinite) (n : ℕ) :
    (vanishAt 𝔤 hp n).IsFinite ∧ (vanishAt 𝔤 hp n).index = 𝔤.index - n :=
  FrameSystem.mulGerm_index h hp (germOrd_pow n)

variable {𝔤}

/-- Poles and zeros cancel in a product. -/
lemma IsProd.pole_zero {𝔞 𝔟 𝔠 : FrameSystem X ℂ} (h : IsProd 𝔞 𝔟 𝔠) (ha : p ∈ 𝔞.T) (hb : p ∈ 𝔟.T)
    (n : ℕ) : IsProd (poleAt 𝔞 ha n) (vanishAt 𝔟 hb n) 𝔠 where
  left := h.left
  right := h.right
  eq y := by
    by_cases hy : y = p
    · subst hy
      have hy' : y ∈ 𝔠.T := h.left ▸ ha
      filter_upwards [h.eq y, FrameSystem.eventually_ctr_off hy' ne_zero_nhdsNE] with z h1 h2 h3
      rw [poleAt, vanishAt, FrameSystem.mulGerm_g_self, FrameSystem.mulGerm_g_self, ← h1 h3, invPowGerm,
        powGerm, mul_smul_comm, mul_smul_comm, mul_one, mul_one, smul_mul_smul_comm,
        inv_mul_cancel₀ (pow_ne_zero n (h2 h3)), one_smul]
    · rw [poleAt, vanishAt, FrameSystem.mulGerm_g_of_ne _ _ hy, FrameSystem.mulGerm_g_of_ne _ _ hy]
      exact h.eq y

lemma vanishAt_sec_le (n : ℕ) {η : X.S → ℂ} (h : η ∈ (vanishAt 𝔤 hp n).sec) : η ∈ 𝔤.sec := by
  refine ⟨h.1, fun y => ?_⟩
  obtain ⟨f, hf, h1⟩ := h.2 y
  by_cases hy : y = p
  · subst hy
    refine ⟨fun z => ctr y z ^ n • f z, (FrameSystem.holAtW_comp_ctr (Q := fun w => w ^ n) (mem_ctr y)
      (analyticAt_id.pow _)).smoothNear.smulC hf, ?_⟩
    filter_upwards [h1] with z h2 h3
    rw [h2 h3, vanishAt, FrameSystem.mulGerm_g_self, powGerm, mul_smul_comm, mul_one, map_smul]
    rfl
  · refine ⟨f, hf, h1.mono fun z h2 h3 => ?_⟩
    rw [h2 h3, vanishAt, FrameSystem.mulGerm_g_of_ne _ _ hy]

lemma mulGerm_dfun {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {𝔤 : FrameSystem X W} (hp : p ∈ 𝔤.T) {Q : ℂ → W →L[ℂ] W} (hQ : RegularOff Q) (η : X.S → W) :
    (𝔤.mulGerm hp Q hQ).dfun η = 𝔤.dfun η := FrameSystem.withFrame_dfun η

/-- The trivial line bundle is a unit for the product. -/
lemma isProd_const (𝔤 : FrameSystem X ℂ) : IsProd (constSys X ℂ 𝔤.T) 𝔤 𝔤 :=
  ⟨rfl, rfl, fun _ => Eventually.of_forall fun _ _ => one_mul _⟩

end GWMemoir.General
