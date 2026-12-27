import SFT.Orientation.CylinderCover
import SFT.Building.IndexSpliceCylinder
import SFT.Building.IndexOrbitReverse
import SFT.Building.IndexNormalAll
import SFT.Index.Grading

/-!
# The rotation of the asymptotic marker

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, Lemma 1.8.8 and Remark 1.9.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Definitions 15.3 and 15.4.

`C_S = ∂_s + J ∂_t + β(-s) S(t)`, with the loop `0` for `s → -∞` and `S` for `s → +∞`, is the operator of one end. If `S` comes from a `κ`-fold cover of a simple orbit, `S(t) = κ S'(κ t)`, then `C_S` commutes with the rotation `t ↦ t + 1/κ`. This rotation acts on the orientations of `C_S`.

* `CapGap J₀ S d`: the loop has no eigenvalue in `(-Δ, 0)` for some `Δ > d`; `capF`: the operator `C_S` as a Fredholm operator.
* `SmLoop.cover κ S'`: the loop `κ S'(κ t)`.
* **`rot_capF_cover`**: the rotation by `1/κ` acts by `(-1)^{ind C_S - ind C_{S'}}`; `rot_capF_cover_cz`: by `(-1)^{μ(S) - μ(S')}`.
* **`rot_capF_orbit`**: for a periodic orbit `P` of multiplicity `κ` it acts by `-1` if `P` is bad and by `+1` otherwise; `rot_capF_orbit_neg`: the same at a negative end.
* `par_capF_orbit`: the parity of `ind C_S` is the parity of the orbit, at both ends.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V}

/-! ## 1. The operator of one end -/

/-- **The gap at the end**: `0 < d < Δ ≤ 2π`, and the asymptotic operator of `S` has no eigenvalue in `(-Δ, 0)`. -/
structure CapGap (J₀ : ComplexStr V) (S : SmLoop V) (d : ℝ) : Prop where
  pos : 0 < d
  gap : ∃ Δ, d < Δ ∧ Δ ≤ 2 * Real.pi ∧ ∀ μ ∈ specSet (Fredholm.asymOp J₀ S.1), μ ∉ Ioo (-Δ) 0

variable {S S' : SmLoop V} {d d' : ℝ}

/-- The operator of one end is Fredholm. -/
theorem CapGap.fredholm (h : CapGap J₀ S d) (k : ℕ) : (Mdl.capOp J₀ S k h.pos.le).IsFredholm := by
  obtain ⟨Δ, h1, h2, h3⟩ := h.gap
  exact (Mdl.index_capOp S h2 h3 h.pos h1 (ε := d) h.pos h1).1

/-- **The operator of one end** as a Fredholm operator. -/
def capF (h : CapGap J₀ S d) (k : ℕ) : FredholmOp (Mdl.Sp V (k + 1) h.pos.le) (Mdl.Sp V k h.pos.le) := ⟨Mdl.capOp J₀ S k h.pos.le, h.fredholm k⟩

/-- The gap for a loop without small eigenvalues. -/
theorem CapGap.of_abs (h0 : 0 < d) (h1 : d < 2 * Real.pi) (h : ∀ μ ∈ specSet (Fredholm.asymOp J₀ S.1), d < |μ|) : CapGap J₀ S d := by
  have hf := finite_specSet (J := J₀) (B := jLoop J₀ S.1) (isSymmLoop_jLoop S.2.1) (2 * Real.pi)
  have e1 : ∀ᶠ Δ in 𝓝[>] d, ∀ μ ∈ specSet (Fredholm.asymOp J₀ S.1) ∩ Icc (-(2 * Real.pi)) (2 * Real.pi), Δ < |μ| :=
    (hf.eventually_all).2 fun μ hμ => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (h μ hμ.1))
  have e2 : ∀ᶠ Δ in 𝓝[>] d, Δ < 2 * Real.pi := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h1)
  obtain ⟨Δ, h2, h3, h4⟩ := (e1.and (e2.and self_mem_nhdsWithin)).exists
  refine ⟨h0, Δ, h4, h3.le, fun μ hμ hm => ?_⟩
  have h5 := h2 μ ⟨hμ, by linarith [hm.1], by linarith [hm.2, Real.pi_pos]⟩
  rw [abs_of_neg hm.2] at h5
  linarith [hm.1]

/-- The index of the operator of one end. -/
theorem index_capF (h : CapGap J₀ S d) (k : ℕ) : ∃ Δ, d < Δ ∧ ∀ ε, 0 < ε → ε < Δ → ∃ (nm : ((Mdl.zeroLoop V).shift ε).Nd J₀) (np : (S.shift (-ε)).Nd J₀),
    fredholmIndex (capF h k).1 = (S.shift (-ε)).cz np - ((Mdl.zeroLoop V).shift ε).cz nm := by
  obtain ⟨Δ, h1, h2, h3⟩ := h.gap
  exact ⟨Δ, h1, fun ε e1 e2 => (Mdl.index_capOp S h2 h3 h.pos h1 e1 e2).2⟩

/-! ## 2. The rotation -/

/-- The rotation `u ↦ u(s, t + ϑ)` as an isomorphism. -/
def rtE (n m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (ϑ : ℝ) : (Fin n → H m hδ) ≃L[ℝ] (Fin n → H m hδ) :=
  ContinuousLinearEquiv.equivOfInverse (rtL m hδ n ϑ) (rtL m hδ n (-ϑ)) (fun u => funext fun i => by
    have h := shH_shH (0 : ℝ) (-ϑ) (u i)
    rwa [neg_zero] at h) fun u => funext fun i => by
    have h := shH_shH' (0 : ℝ) (-ϑ) (u i)
    rwa [neg_zero] at h

theorem rtE_apply {n m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (ϑ : ℝ) (u : Fin n → H m hδ) (i : Fin n) : rtE n m hδ ϑ u i = shH 0 (-ϑ) (u i) := rfl

/-- The rotation by `1/κ` has the order `κ`. -/
theorem iterate_rtE {n m κ : ℕ} (hκ : 0 < κ) {δ : ℝ} (hδ : 0 ≤ δ) (u : Fin n → H m hδ) : (rtE n m hδ (κ : ℝ)⁻¹)^[κ] u = u := by
  have h : ∀ j : ℕ, ∀ i, (rtE n m hδ (κ : ℝ)⁻¹)^[j] u i = (shH 0 (-(κ : ℝ)⁻¹))^[j] (u i) := fun j => by
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih => intro i; rw [iterate_succ_apply', iterate_succ_apply', rtE_apply, ih]
  exact funext fun i => (h κ i).trans (iterate_shH hκ (u i))

/-- Derivatives, inclusions and multiplications under the rotation. -/
theorem shH_dsH {m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (ϑ : ℝ) (u : H (m + 1) hδ) : shH 0 ϑ (dsH m hδ u) = dsH m hδ (shH 0 ϑ u) :=
  ext_test ((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _)) ((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _)) (fun φ hφ => by
    rw [comp_apply, comp_apply, dsH_toH, shH_toH, shH_toH, dsH_toH]; congr 1; exact (Ds_add φ _).symm) u

theorem shH_dtH {m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (ϑ : ℝ) (u : H (m + 1) hδ) : shH 0 ϑ (dtH m hδ u) = dtH m hδ (shH 0 ϑ u) :=
  ext_test ((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _)) ((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _)) (fun φ hφ => by
    rw [comp_apply, comp_apply, dtH_toH, shH_toH, shH_toH, dtH_toH]; congr 1; exact (Dt_add φ _).symm) u

theorem shH_lowH {m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (ϑ : ℝ) (u : H (m + 1) hδ) : shH 0 ϑ (lowH m hδ u) = lowH m hδ (shH 0 ϑ u) :=
  ext_test ((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _)) ((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _)) (fun φ hφ => by
    rw [comp_apply, comp_apply, lowH_toH, shH_toH, shH_toH, lowH_toH]) u

theorem shH_mulF_rot {m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} {B B' : ℝ × ℝ → ℝ} (hB : IsCoef B) (hB' : IsCoef B') (ϑ : ℝ) (e : ∀ s t, B' (s, t) = B (s, t - ϑ)) (u : H m hδ) : shH 0 ϑ (mulF m hδ B hB u) = mulF m hδ B' hB' (shH 0 ϑ u) :=
  ext_test ((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _)) ((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _)) (fun φ hφ => by
    rw [comp_apply, comp_apply, mulF_toH, shH_toH, shH_toH, mulF_toH]
    congr 1; funext x
    have e1 : B' x = B (x + (-0, -ϑ)) := (e x.1 x.2).trans (congrArg B (Prod.ext (by change x.1 = x.1 + -0; ring) (sub_eq_add_neg _ _)))
    change B (x + (-0, -ϑ)) * φ (x + (-0, -ϑ)) = B' x * φ (x + (-0, -ϑ))
    rw [e1]) u

/-- **The operators under a rotation**: `(D_Z u)(s, t + ϑ) = D_{Z(s, t + ϑ)} (u(s, t + ϑ))`. -/
theorem rtE_dOp {n m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} {J' : Fin n → Fin n → ℝ} {Z Z' : Fin n → Fin n → ℝ × ℝ → ℝ} (hZ : IsCoefMat Z) (hZ' : IsCoefMat Z') (ϑ : ℝ) (e : ∀ i l s t, Z' i l (s, t) = Z i l (s, t + ϑ)) (u : Fin n → H (m + 1) hδ) :
    dOp m hδ J' Z' hZ' (rtE n (m + 1) hδ ϑ u) = rtE n m hδ ϑ (dOp m hδ J' Z hZ u) := funext fun i => by
  rw [rtE_apply, dOp_apply, dOp_apply, tOp_apply, tOp_apply, map_add, map_sum, rtE_apply, shH_dsH]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [rtE_apply, map_add, map_smul, shH_dtH, shH_mulF_rot (hZ i l) (hZ' i l) (-ϑ) (fun s t => by rw [e, sub_neg_eq_add]), shH_lowH]

/-! ## 3. Covers of loops -/

/-- **The loop of the `κ`-fold cover**: `κ S'(κ t)`. -/
def _root_.SFT.Fredholm.SmLoop.cover (κ : ℕ) (S' : SmLoop V) : SmLoop V := ⟨coverLoop κ S'.1, fun x u v => by
    change ⟪(κ : ℝ) • S'.1 (κ • x) u, v⟫ = ⟪u, (κ : ℝ) • S'.1 (κ • x) v⟫
    rw [real_inner_smul_left, real_inner_smul_right, S'.2.1], by
    have h : ContDiff ℝ ∞ fun t : ℝ => (κ : ℝ) • S'.1 ((κ * t : ℝ) : S¹) := (S'.2.2.comp (contDiff_const.mul contDiff_id)).const_smul (κ : ℝ)
    refine cast (congrArg (ContDiff ℝ ∞) (funext fun t => ?_)) h
    change (κ : ℝ) • S'.1 ((κ * t : ℝ) : S¹) = (κ : ℝ) • S'.1 (κ • (t : S¹))
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul]⟩

theorem cover_coe (κ : ℕ) (S' : SmLoop V) (t : ℝ) : (S'.cover κ).1 (t : S¹) = (κ : ℝ) • S'.1 ((κ * t : ℝ) : S¹) := by
  change (κ : ℝ) • S'.1 (κ • (t : S¹)) = _
  rw [← nsmul_eq_mul, AddCircle.coe_nsmul]

/-- An eigenvalue `μ` of `S'` gives the eigenvalue `κ μ` of the cover. -/
theorem mem_spec_cover {κ : ℕ} (hκ : 0 < κ) {μ : ℝ} (h : μ ∈ specSet (Fredholm.asymOp J₀ S'.1)) : (κ : ℝ) * μ ∈ specSet (Fredholm.asymOp J₀ (S'.cover κ).1) := by
  obtain ⟨u, h0, hu⟩ := mem_specSet_iff_loop.1 h
  refine mem_specSet_iff_loop.2 ⟨u.comp ⟨fun x => κ • x, continuous_nsmul κ⟩, fun h1 => h0 (ContinuousMap.ext fun x => ?_), fun t => ?_⟩
  · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    have h2 := DFunLike.congr_fun h1 (((κ : ℝ)⁻¹ * t : ℝ) : S¹)
    change u (κ • (((κ : ℝ)⁻¹ * t : ℝ) : S¹)) = 0 at h2
    rwa [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hκ.ne')] at h2
  · have e : (fun t : ℝ => (u.comp ⟨fun x => κ • x, continuous_nsmul κ⟩ : C(S¹, V)) (t : S¹)) = fun t : ℝ => u ((κ * t : ℝ) : S¹) := funext fun t => by
      change u (κ • (t : S¹)) = _
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    have h1 := (hu (κ * t)).scomp t ((hasDerivAt_id t).const_mul (κ : ℝ))
    rw [e]
    refine h1.congr_deriv ?_
    rw [cover_coe]
    have e2 : (u.comp ⟨fun x => κ • x, continuous_nsmul κ⟩ : C(S¹, V)) (t : S¹) = u ((κ * t : ℝ) : S¹) := congrFun e t
    rw [e2, mul_one, _root_.smul_apply, ← map_smul]
    congr 1; module

/-- The gap of the cover gives the gap of the simple loop, for the weight `d/κ`. -/
theorem CapGap.of_cover {κ : ℕ} (hκ : 0 < κ) (h : CapGap J₀ (S'.cover κ) d) (hd : d = κ * d') : CapGap J₀ S' d' := by
  have hk : (0 : ℝ) < κ := Nat.cast_pos.2 hκ
  have hk1 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  obtain ⟨Δ, h1, h2, h3⟩ := h.gap
  have h0 : 0 < d' := by have := h.pos; rw [hd] at this; exact pos_of_mul_pos_right this hk.le
  refine ⟨h0, Δ / κ, by rw [lt_div_iff₀ hk, mul_comm, ← hd]; exact h1, (div_le_self (h.pos.trans h1).le hk1).trans h2, fun μ hμ hm => h3 _ (mem_spec_cover hκ hμ) ⟨?_, mul_neg_of_pos_of_neg hk hm.2⟩⟩
  have := mul_lt_mul_of_pos_left hm.1 hk
  rwa [mul_neg, mul_div_cancel₀ _ hk.ne'] at this

/-! ## 4. The sign of the rotation -/

variable {κ : ℕ}

/-- The coefficients of the operator on the quotient. -/
def quotZ (κ : ℕ) (S' : SmLoop V) (i l : Fin (finrank ℝ V)) (x : ℝ × ℝ) : ℝ := stdCutoff (0 - (κ : ℝ)⁻¹ * x.1) * matS (Mdl.bas V) S'.1 i l x

theorem isCoef_quotZ (hκ : 0 < κ) (S' : SmLoop V) : IsCoefMat (quotZ κ S') := fun i l => by
  have hk : (0 : ℝ) < κ := Nat.cast_pos.2 hκ
  refine IsCoef.mul (SFT.isCoef_of_ends (L := κ) (a := 0) (b := 1) (f := fun x : ℝ × ℝ => stdCutoff (0 - (κ : ℝ)⁻¹ * x.1)) (isCutoff_stdCutoff.smooth.comp (by fun_prop)) (fun _ _ => rfl) (fun p hp => ?_) fun p hp => ?_) (isCoef_matS S'.2.2 i l)
  · refine isCutoff_stdCutoff.zero_of_ge ?_
    have : (κ : ℝ)⁻¹ * p.1 < -1 := by rw [inv_mul_lt_iff₀ hk]; linarith
    linarith
  · refine isCutoff_stdCutoff.one_of_le _ ?_
    have : 1 < (κ : ℝ)⁻¹ * p.1 := by rw [lt_inv_mul_iff₀ hk]; linarith
    linarith

theorem hasEnds_quotZ (hκ : 0 < κ) (S' : SmLoop V) : HasEnds (Mdl.bas V) (Mdl.zeroLoop V).1 S'.1 (quotZ κ S') := by
  have hk : (0 : ℝ) < κ := Nat.cast_pos.2 hκ
  refine hasEnds_of_eq (L := κ) (isCoef_quotZ hκ S') (fun i l x hx => ?_) fun i l x hx => ?_
  · have : (κ : ℝ)⁻¹ * x.1 < -1 := by rw [inv_mul_lt_iff₀ hk]; linarith
    rw [quotZ, isCutoff_stdCutoff.zero_of_ge (by linarith), zero_mul, matS]
    exact (inner_zero_right _).symm
  · have : 1 < (κ : ℝ)⁻¹ * x.1 := by rw [lt_inv_mul_iff₀ hk]; linarith
    rw [quotZ, isCutoff_stdCutoff.one_of_le _ (by linarith), one_mul]

theorem canZ_cover (hκ : 0 < κ) (S' : SmLoop V) (i l : Fin (finrank ℝ V)) (x : ℝ × ℝ) : SmLoop.canZ (Mdl.bas V) (Mdl.zeroLoop V) (S'.cover κ) 0 i l x = κ * quotZ κ S' i l (covM κ x) := by
  have hk0 : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hκ.ne'
  have e : matS (Mdl.bas V) (Mdl.zeroLoop V).1 i l x = 0 := inner_zero_right _
  rw [SmLoop.canZ, e, mul_zero, zero_add, quotZ, matS, matS, cover_coe]
  change stdCutoff (0 - x.1) * ⟪Mdl.bas V i, (κ : ℝ) • S'.1 ((κ * x.2 : ℝ) : S¹) (Mdl.bas V l)⟫ = κ * (stdCutoff (0 - (κ : ℝ)⁻¹ * (κ * x.1)) * ⟪Mdl.bas V i, S'.1 ((κ * x.2 : ℝ) : S¹) (Mdl.bas V l)⟫)
  rw [real_inner_smul_right, inv_mul_cancel_left₀ hk0]; ring

/-- `C_S` commutes with the rotation by `1/κ`. -/
theorem rot_capOp (hκ : 0 < κ) (h : CapGap J₀ (S'.cover κ) d) (k : ℕ) (u : Mdl.Sp V (k + 1) h.pos.le) :
    (capF h k).1 (rtE _ (k + 1) h.pos.le (κ : ℝ)⁻¹ u) = rtE _ k h.pos.le (κ : ℝ)⁻¹ ((capF h k).1 u) := by
  have hk0 : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hκ.ne'
  refine rtE_dOp _ _ (κ : ℝ)⁻¹ (fun i l s t => ?_) u
  have e : (S'.cover κ).1 ((t + (κ : ℝ)⁻¹ : ℝ) : S¹) = (S'.cover κ).1 (t : S¹) := by
    rw [cover_coe, cover_coe, mul_add, mul_inv_cancel₀ hk0, AddCircle.coe_add_period]
  rw [SmLoop.canZ, SmLoop.canZ, matS, matS, matS, matS]
  change _ * ⟪_, (0 : V)⟫ + _ * ⟪_, (S'.cover κ).1 (t : S¹) _⟫ = _ * ⟪_, (0 : V)⟫ + _ * ⟪_, (S'.cover κ).1 ((t + (κ : ℝ)⁻¹ : ℝ) : S¹) _⟫
  rw [e]

/-- The gap for the operator on the quotient. -/
theorem gapEnds_quot (h : CapGap J₀ S' d') : ∃ Δ, d' < Δ ∧ GapEnds J₀ Δ (Mdl.zeroLoop V).1 S'.1 := by
  obtain ⟨Δ, g1, g2, g3⟩ := h.gap
  exact ⟨Δ, g1, SFT.Node.isSymm_zero, S'.2.1, SFT.Node.isLoopSmooth_zero, S'.2.2, fun μ hμ h => h.1.ne' (SFT.Node.eq_zero_of_mem_specSet hμ (by
    rw [abs_of_pos h.1]; exact h.2.trans_le g2)), g3⟩

/-- **The operator on the quotient cylinder**: the loop `S'`, with a cut-off function on `[-κ, κ]`. -/
def quotF (hκ : 0 < κ) (h : CapGap J₀ S' d') (k : ℕ) : FredholmOp (Mdl.Sp V (k + 1) h.pos.le) (Mdl.Sp V k h.pos.le) :=
  ⟨dOp k h.pos.le (matJ (Mdl.bas V) J₀) (quotZ κ S') (isCoef_quotZ hκ S'), by
    obtain ⟨Δ, g1, g⟩ := gapEnds_quot h
    exact ((hasEnds_quotZ hκ S').fredholm g k k h.pos g1 h.pos g1).1⟩

/-- The covering map for the operators of the end. -/
theorem capF_covN (hκ : 0 < κ) (h : CapGap J₀ (S'.cover κ) d) (h' : CapGap J₀ S' d') (hd : d = κ * d') (k : ℕ) (v : Mdl.Sp V (k + 1) h'.pos.le) :
    (capF h k).1 (covN (k + 1) h.pos.le h'.pos.le (finrank ℝ V) κ hκ v) = (κ : ℝ) • covN k h.pos.le h'.pos.le (finrank ℝ V) κ hκ ((quotF hκ h' k).1 v) :=
  covN_dOp hκ hd _ (isCoef_quotZ hκ S') (canZ_cover hκ S') v

/-- The rotation acts by the indices of the operators on the cylinder and on the quotient. -/
theorem rot_capF_quot (hκ : 0 < κ) (h : CapGap J₀ (S'.cover κ) d) (h' : CapGap J₀ S' d') (hd : d = κ * d') (k : ℕ) (r : Or (capF h k)) :
    conjOr (rtE _ (k + 1) h.pos.le (κ : ℝ)⁻¹) (rtE _ k h.pos.le (κ : ℝ)⁻¹) (rot_capOp hκ h k) r = sgn (par (capF h k) + par (quotF hκ h' k)) r := by
  have hk : (0 : ℝ) < κ := Nat.cast_pos.2 hκ
  let W : Mdl.Sp V (k + 1) h'.pos.le →ₗ[ℝ] Mdl.Sp V (k + 1) h.pos.le := (covN (k + 1) h.pos.le h'.pos.le (finrank ℝ V) κ hκ : _ →L[ℝ] _)
  let W₀ : Mdl.Sp V k h'.pos.le →ₗ[ℝ] Mdl.Sp V k h.pos.le := (covN k h.pos.le h'.pos.le (finrank ℝ V) κ hκ : _ →L[ℝ] _)
  have i0 : Injective W₀ := covN_injective hκ hd
  have i1 : Injective W := covN_injective hκ hd
  have i2 : Injective ((κ : ℝ) • W₀) := fun u v e => i0 (smul_right_injective _ hk.ne' e)
  have r1 : ∀ v, rtE _ (k + 1) h.pos.le (κ : ℝ)⁻¹ v = v ↔ v ∈ LinearMap.range W := fun v => mem_range_covN hκ hd v
  have r0 : ∀ v, rtE _ k h.pos.le (κ : ℝ)⁻¹ v = v ↔ v ∈ LinearMap.range W₀ := fun v => mem_range_covN hκ hd v
  have r2 : ∀ v, rtE _ k h.pos.le (κ : ℝ)⁻¹ v = v ↔ v ∈ LinearMap.range ((κ : ℝ) • W₀) := fun v => (r0 v).trans (by rw [LinearMap.range_smul _ _ hk.ne'])
  exact conjOr_cover (T := capF h k) (T' := quotF hκ h' k) (W := W) (W' := (κ : ℝ) • W₀) (rot_capOp hκ h k) hκ (iterate_rtE hκ _) (iterate_rtE hκ _) i1 i2 r1 r2 (capF_covN hκ h h' hd k) r

/-- The parity of the sum of the two indices. -/
theorem even_par_quot (hκ : 0 < κ) (h : CapGap J₀ (S'.cover κ) d) (h' : CapGap J₀ S' d') (k : ℕ) {n : ℕ}
    (hn : ∃ Δ > 0, ∀ ε, 0 < ε → ε < Δ → ∃ (np : ((S'.cover κ).shift (-ε)).Nd J₀) (np' : (S'.shift (-ε)).Nd J₀), Even ((n : ℤ) + (((S'.cover κ).shift (-ε)).cz np + (S'.shift (-ε)).cz np'))) :
    Even (par (capF h k) + par (quotF hκ h' k) + n) := by
  obtain ⟨Δ', g1, g⟩ := gapEnds_quot h'
  obtain ⟨Δ, a1, a2⟩ := index_capF h k
  obtain ⟨Δ₂, b1, b2⟩ := hn
  obtain ⟨ε, e0, e1⟩ := exists_between (lt_min (h.pos.trans a1) (lt_min b1 (h'.pos.trans g1)))
  have e2 := lt_min_iff.1 e1
  have e3 := lt_min_iff.1 e2.2
  obtain ⟨nm, np, i1⟩ := a2 ε e0 e2.1
  obtain ⟨nm', np', i2⟩ := index_eq_cz_of_gap (hasEnds_quotZ hκ S') g k h'.pos g1 e0 e3.2
  obtain ⟨nq, nq', i3⟩ := b2 ε e0 e3.1
  have p1 := even_par_add_index (capF h k)
  have p2 := even_par_add_index (quotF hκ h' k)
  rw [i1] at p1
  rw [show fredholmIndex (quotF hκ h' k).1 = _ from i2] at p2
  have : Even ((par (capF h k) + par (quotF hκ h' k) + n : ℕ) : ℤ) := by
    push_cast
    generalize ((S'.cover κ).shift (-ε)).cz np = a at p1 i3
    generalize (S'.shift (-ε)).cz np' = b at p2 i3
    rw [Int.even_iff] at *
    omega
  exact_mod_cast this

/-- **The rotation of the marker**: on the operator of the end with the loop `S(t) = κ S'(κ t)` the rotation `t ↦ t + 1/κ` acts by `(-1)^{μ(S - ε) - μ(S' - ε)}`, `ε > 0` small. -/
theorem rot_capF_cover (hκ : 0 < κ) (h : CapGap J₀ (S'.cover κ) d) (k : ℕ) (r : Or (capF h k)) (n : ℕ)
    (hn : ∃ Δ > 0, ∀ ε, 0 < ε → ε < Δ → ∃ (np : ((S'.cover κ).shift (-ε)).Nd J₀) (np' : (S'.shift (-ε)).Nd J₀), Even ((n : ℤ) + (((S'.cover κ).shift (-ε)).cz np + (S'.shift (-ε)).cz np'))) :
    conjOr (rtE _ (k + 1) h.pos.le (κ : ℝ)⁻¹) (rtE _ k h.pos.le (κ : ℝ)⁻¹) (rot_capOp hκ h k) r = sgn n r := by
  have hd : d = κ * (d / κ) := (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hκ.ne')).symm
  have h' := h.of_cover hκ hd
  exact (rot_capF_quot hκ h h' hd k r).trans (sgn_congr (even_par_quot hκ h h' k hn) r)

/-- `C_S` commutes with the rotation by `1/κ` if `S` has the period `1/κ`. -/
theorem rot_capF_eq (hκ : 0 < κ) (hS : S = S'.cover κ) (h : CapGap J₀ S d) (k : ℕ) (u : Mdl.Sp V (k + 1) h.pos.le) :
    (capF h k).1 (rtE _ (k + 1) h.pos.le (κ : ℝ)⁻¹ u) = rtE _ k h.pos.le (κ : ℝ)⁻¹ ((capF h k).1 u) := by
  subst hS; exact rot_capOp hκ h k u

/-- **The sign of the rotation for a loop without small eigenvalues**: `(-1)^{μ(S) - μ(S')}`. -/
theorem rot_capF_cz (hκ : 0 < κ) (hS : S = S'.cover κ) (h : CapGap J₀ S d) (k : ℕ) (hn : S.Nd J₀) (hn' : S'.Nd J₀) (r : Or (capF h k)) {n : ℕ} (hp : Even ((n : ℤ) + (S.cz hn + S'.cz hn'))) :
    conjOr (rtE _ (k + 1) h.pos.le (κ : ℝ)⁻¹) (rtE _ k h.pos.le (κ : ℝ)⁻¹) (rot_capF_eq hκ hS h k) r = sgn n r := by
  subst hS
  refine rot_capF_cover hκ h k r n ?_
  have key : ∀ S₁ : SmLoop V, S₁.Nd J₀ → ∃ Δ > 0, ∀ ε, 0 < ε → ε < Δ → ∀ μ ∈ specSet (Fredholm.asymOp J₀ S₁.1), |-ε| < |μ| := fun S₁ h1 => by
    refine ⟨S₁.gap J₀, S₁.gap_pos, fun ε e0 e1 μ hμ => ?_⟩
    rw [abs_neg, abs_of_pos e0]
    by_contra hc
    exact h1 (S₁.gap_spec μ hμ ((not_lt.1 hc).trans e1.le) ▸ hμ)
  obtain ⟨Δ₁, a1, a2⟩ := key _ hn
  obtain ⟨Δ₂, b1, b2⟩ := key _ hn'
  refine ⟨min Δ₁ Δ₂, lt_min a1 b1, fun ε e0 e1 => ?_⟩
  have c1 := a2 ε e0 (e1.trans_le (min_le_left _ _))
  have c2 := b2 ε e0 (e1.trans_le (min_le_right _ _))
  have m1 : ((S'.cover κ).shift (-ε)).Nd J₀ := SmLoop.nd_shift.2 fun hm => lt_irrefl _ (c1 _ hm)
  have m2 : (S'.shift (-ε)).Nd J₀ := SmLoop.nd_shift.2 fun hm => lt_irrefl _ (c2 _ hm)
  exact ⟨m1, m2, by rw [SmLoop.cz_shift_of_gap _ hn c1 m1, SmLoop.cz_shift_of_gap _ hn' c2 m2]; exact hp⟩

/-! ## 5. The index and the parity -/

theorem cz_zero_shift {ε : ℝ} (hε : 0 < ε) (hε' : ε < 2 * Real.pi) (h : ((Mdl.zeroLoop V).shift ε).Nd J₀) : ((Mdl.zeroLoop V).shift ε).cz h = J₀.cdim := by
  have h1 := czE_zero (V := V) J₀ hε hε'
  have e0 : (Mdl.zeroLoop V).neg = Mdl.zeroLoop V := Subtype.ext (ContinuousMap.ext fun x => (neg_zero : -(0 : V →L[ℝ] V) = 0))
  have e : (Mdl.zeroLoop V).shift (-ε) = ((Mdl.zeroLoop V).shift ε).neg := by
    have := SmLoop.neg_shift (Mdl.zeroLoop V) ε
    rwa [e0] at this
  have h2 : ((Mdl.zeroLoop V).shift (-ε)).Nd J₀ := by rw [e]; exact h.neg
  rw [czE_eq h2, SmLoop.cz_congr e h2, SmLoop.cz_neg h] at h1
  exact neg_injective h1

/-- **The index of the operator of one end** is `μ(S) - dim_ℂ V` if `0` is not an eigenvalue. -/
theorem index_capF_nd (h : CapGap J₀ S d) (k : ℕ) (hn : S.Nd J₀) : fredholmIndex (capF h k).1 = S.cz hn - J₀.cdim := by
  obtain ⟨Δ, a1, a2⟩ := index_capF h k
  obtain ⟨ε, e0, e1⟩ := exists_between (lt_min (h.pos.trans a1) (lt_min (S.gap_pos (J := J₀)) (by positivity : 0 < 2 * Real.pi)))
  have e2 := lt_min_iff.1 e1
  have e3 := lt_min_iff.1 e2.2
  obtain ⟨nm, np, i⟩ := a2 ε e0 e2.1
  rw [i, cz_zero_shift e0 e3.2, SmLoop.cz_shift_of_gap S hn fun μ hμ => ?_]
  rw [abs_neg, abs_of_pos e0]
  by_contra hc
  exact hn (S.gap_spec μ hμ ((not_lt.1 hc).trans e3.1.le) ▸ hμ)

/-- **The parity of the operator of one end.** -/
theorem par_capF (h : CapGap J₀ S d) (k : ℕ) (hn : S.Nd J₀) : (par (capF h k) : ZMod 2) = ((S.cz hn + J₀.cdim : ℤ) : ZMod 2) := by
  have h1 := even_par_add_index (capF h k)
  rw [index_capF_nd h k hn] at h1
  have h2 : (((par (capF h k) : ℤ) - (S.cz hn + J₀.cdim) : ℤ) : ZMod 2) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine even_iff_two_dvd.1 ?_
    rw [Int.even_iff] at *; omega
  rw [Int.cast_sub, sub_eq_zero] at h2
  exact_mod_cast h2

/-! ## 6. Periodic orbits -/

section Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P : PeriodicOrbit E Q} {ψ : SpecialCoord J (stdCS (n - 1))}

variable (hP : IsReebOrbit H P) (hψ : ψ.IsFor P)

theorem orbS_eq : (orbS hP hψ).1 = skewLoop (stdCS (n - 1)) (asymLoop ψ P) := by
  refine ContinuousMap.ext fun x => ContinuousLinearMap.ext fun v => ?_
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine (SmLoop.twist_coe _ (UnitaryLoop.isSmooth_one (J₀ := stdCS (n - 1))) t v).trans ?_
  rw [UnitaryLoop.der_one, zero_div]
  have e1 : ∀ w, (UnitaryLoop.one (stdCS (n - 1))).inv.U (t : S¹) w = w := fun w => (UnitaryLoop.one (stdCS (n - 1))).apply_inv _ _
  rw [e1]
  change (orbitSmLoop hP hψ).1 ((t : S¹) + ((0 : ℝ) : S¹)) v + (stdCS (n - 1)).J 0 = _
  rw [map_zero, add_zero, AddCircle.coe_zero, add_zero]; rfl

/-- **The frame of the simple orbit**: in special coordinates the loop of `([γ], T, κ)` is `κ S'(κ t)`, `S'` the loop of `([γ], T/κ, 1)`. -/
theorem orbS_cover : orbS hP hψ = (orbS (P := P.prime) hP.prime hψ).cover P.k := by
  refine Subtype.ext ?_
  rw [orbS_eq hP hψ]
  change _ = coverLoop P.k (orbS (P := P.prime) hP.prime hψ).1
  rw [orbS_eq (P := P.prime) hP.prime hψ]
  have e : asymLoop ψ P.prime = ψ.B P.minPeriod := by rw [asymLoop, P.prime_minPeriod]; exact coverLoop_one _
  rw [e, asymLoop]
  refine ContinuousMap.ext fun x => ContinuousLinearMap.ext fun v => ?_
  change -(stdCS (n - 1)).J ((P.k : ℝ) • ψ.B P.minPeriod (P.k • x) v) = (P.k : ℝ) • -(stdCS (n - 1)).J (ψ.B P.minPeriod (P.k • x) v)
  rw [map_smul, smul_neg]

theorem cover_neg (κ : ℕ) (S' : SmLoop V) : (S'.cover κ).neg = S'.neg.cover κ := Subtype.ext (ContinuousMap.ext fun x => by
  change -((κ : ℝ) • S'.1 (κ • -x)) = (κ : ℝ) • -S'.1 (-(κ • x))
  rw [smul_neg, smul_neg])

/-- The same at a negative end. -/
theorem orbS_neg_cover : (orbS hP hψ).neg = (orbS (P := P.prime) hP.prime hψ).neg.cover P.k := (congrArg SmLoop.neg (orbS_cover hP hψ)).trans (cover_neg _ _)

variable (hn : P.IsNondegenerate H)

include hn in
theorem nd_orbS_of : (orbS hP hψ).Nd (stdCS (n - 1)) := by
  rw [SmLoop.Nd, orbS, spec_twOrbit]; exact (remark_18_20 hP hψ).1 hn

include hn in
theorem cz_orbS_of : (orbS hP hψ).cz (nd_orbS_of hP hψ hn) = orbitIndex hP hψ hn := by
  obtain ⟨Ψ, h1, h2⟩ := exists_arc_twOrbit hP hψ 0 (UnitaryLoop.isSmooth_one (J₀ := stdCS (n - 1))) hn
  rw [SmLoop.cz_eq (S := orbS hP hψ) _ h1, h2, UnitaryLoop.maslov_one]; ring

/-- The gap at a positive and at a negative end. -/
theorem capGap_orbS {d : ℝ} (hd : IsAdmissibleWeight J P d) (hc : d < 2 * Real.pi) : CapGap (stdCS (n - 1)) (orbS hP hψ) d := CapGap.of_abs hd.1 hc (spec_orbS hP hψ hd)

theorem capGap_orbS_neg {d : ℝ} (hd : IsAdmissibleWeight J P d) (hc : d < 2 * Real.pi) : CapGap (stdCS (n - 1)) (orbS hP hψ).neg d := CapGap.of_abs hd.1 hc fun μ hμ => by
  have h := neg_mem_spec hμ
  have h1 := spec_orbS hP hψ hd (-μ) h
  rwa [abs_neg] at h1

include hn in
open Classical in
/-- **The rotation of the marker at a periodic orbit** (Lemma 1.8.8): on the orientations of the operator of a positive end the rotation by `1/κ`, `κ` the multiplicity, acts by `-1` if the orbit is bad and trivially otherwise. -/
theorem rot_capF_orbit {d : ℝ} (h : CapGap (stdCS (n - 1)) (orbS hP hψ) d) (k : ℕ) (r : Or (capF h k)) :
    conjOr (rtE _ (k + 1) h.pos.le (P.k : ℝ)⁻¹) (rtE _ k h.pos.le (P.k : ℝ)⁻¹) (rot_capF_eq P.one_le (orbS_cover hP hψ) h k) r = sgn (if IsBad H P then 1 else 0) r := by
  have hn' := hP.nondegenerate_prime hn
  refine rot_capF_cz P.one_le (orbS_cover hP hψ) h k (nd_orbS_of hP hψ hn) (nd_orbS_of (P := P.prime) hP.prime hψ hn') r ?_
  rw [cz_orbS_of hP hψ hn, cz_orbS_of (P := P.prime) hP.prime hψ hn']
  have key := isBad_iff_parity hP hψ hn
  split_ifs with hb
  · have := key.1 hb
    rw [Int.even_add, Int.even_add]; simp only [Nat.cast_one, Int.not_even_one]; tauto
  · have := not_not.1 (mt key.2 hb)
    rw [Int.even_add, Int.even_add]; simp only [Nat.cast_zero, Even.zero]; tauto

include hn in
open Classical in
/-- **The rotation of the marker at a negative end.** -/
theorem rot_capF_orbit_neg {d : ℝ} (h : CapGap (stdCS (n - 1)) (orbS hP hψ).neg d) (k : ℕ) (r : Or (capF h k)) :
    conjOr (rtE _ (k + 1) h.pos.le (P.k : ℝ)⁻¹) (rtE _ k h.pos.le (P.k : ℝ)⁻¹) (rot_capF_eq P.one_le (orbS_neg_cover hP hψ) h k) r = sgn (if IsBad H P then 1 else 0) r := by
  have hn' := hP.nondegenerate_prime hn
  have m1 := nd_orbS_of hP hψ hn
  have m2 := nd_orbS_of (P := P.prime) hP.prime hψ hn'
  refine rot_capF_cz P.one_le (orbS_neg_cover hP hψ) h k m1.neg m2.neg r ?_
  rw [SmLoop.cz_neg m1, SmLoop.cz_neg m2, cz_orbS_of hP hψ hn, cz_orbS_of (P := P.prime) hP.prime hψ hn']
  have key := isBad_iff_parity hP hψ hn
  split_ifs with hb
  · have := key.1 hb
    rw [Int.even_add, Int.even_add, even_neg, even_neg]; simp only [Nat.cast_one, Int.not_even_one]; tauto
  · have := not_not.1 (mt key.2 hb)
    rw [Int.even_add, Int.even_add, even_neg, even_neg]; simp only [Nat.cast_zero, Even.zero]; tauto

theorem parity_aux (hn : P.IsNondegenerate H) (m : ℤ) (hm : m = orbitIndex hP hψ hn ∨ m = -orbitIndex hP hψ hn) : ((m + (stdCS (n - 1)).cdim : ℤ) : ZMod 2) = orbitParity hP hψ hn := by
  have h1 := cdim_add_one hP hψ hn
  rw [orbitParity, orbitGrading, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rcases hm with rfl | rfl <;> omega

include hn in
/-- **The parity of the operator of an end is the parity of the orbit** (Definition 15.4), at a positive end. -/
theorem par_capF_orbit {d : ℝ} (h : CapGap (stdCS (n - 1)) (orbS hP hψ) d) (k : ℕ) : (par (capF h k) : ZMod 2) = orbitParity hP hψ hn := by
  rw [par_capF h k (nd_orbS_of hP hψ hn)]
  exact parity_aux hP hψ hn _ (Or.inl (cz_orbS_of hP hψ hn))

include hn in
/-- The same at a negative end. -/
theorem par_capF_orbit_neg {d : ℝ} (h : CapGap (stdCS (n - 1)) (orbS hP hψ).neg d) (k : ℕ) : (par (capF h k) : ZMod 2) = orbitParity hP hψ hn := by
  have m := nd_orbS_of hP hψ hn
  rw [par_capF h k m.neg]
  exact parity_aux hP hψ hn _ (Or.inr (by rw [SmLoop.cz_neg m, cz_orbS_of hP hψ hn]))

end Orbit

end SFT.Orientation
