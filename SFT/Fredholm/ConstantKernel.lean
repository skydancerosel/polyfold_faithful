import SFT.Fredholm.TrivialCylinder

/-!
# The kernel over the trivial cylinder

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §6.3 and §18.3.  Let `P` be a non-degenerate periodic orbit and `ũ(s, t) = (T s, γ(k t))` the
trivial cylinder over `P`, with admissible weights.

* `EndFrame.full_frozen`: if the term of order zero in the frame does not depend on `s`, the operator `(h, z) ↦ D(h + X_z)` is, in the frame, the operator
  `dOpC` of `SFT.Fredholm.AsymptoticConstants`.
* **`trivCyl_surjective`**: `(h, z) ↦ D_u(h + X_z)` is onto.
* **`trivCyl_ker`**: its kernel consists of the sections `h + X_z = x ∂_a + y R(γ(k t))` with constant `x`, `y ∈ ℝ`: the infinitesimal translations in `ℝ` and
  along the orbit.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module MeasureTheory
open scoped Manifold RealInnerProductSpace ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.Neck GWMemoir.NeckNeg SFT.Orbit SFT.Filler

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : ComplexStr F} {δ : ℕ → ℝ}

/-- The difference of the two ways to cut off the constants. -/
def remC (z : ℂ × ℂ) (s : ℝ) : ℂ := (stdCutoff (1 - s) • z.1 + stdCutoff (1 + s) • z.2) - (stdCutoff s • z.2 + (1 - stdCutoff s) • z.1)

theorem contDiff_remC (z : ℂ × ℂ) : ContDiff ℝ ∞ (remC z) := by
  have h := isCutoff_stdCutoff.smooth
  exact (((h.comp (contDiff_const.sub contDiff_id)).smul contDiff_const).add ((h.comp (contDiff_const.add contDiff_id)).smul contDiff_const)).sub
    ((h.smul contDiff_const).add ((contDiff_const.sub h).smul contDiff_const))

/-- The same in `ℂ ⊕ F`. -/
def remV (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (z : ℂ × ℂ) (x : ℝ × ℝ) : SumV F := (sumE F).symm (remC z x.1, 0)

theorem contDiff_remV (z : ℂ × ℂ) : ContDiff ℝ ∞ (remV F z) := (sumE F).symm.contDiff.comp (((contDiff_remC z).comp contDiff_fst).prodMk contDiff_const)

theorem remC_right (z : ℂ × ℂ) {s : ℝ} (hs : 2 < s) : remC z s = 0 := by
  rw [remC, isCutoff_stdCutoff.one_of_le _ (by linarith : 1 - s ≤ -1), stdCutoff_zero (by linarith), stdCutoff_zero (by linarith)]; simp

theorem remC_left (z : ℂ × ℂ) {s : ℝ} (hs : s < -2) : remC z s = 0 := by
  rw [remC, isCutoff_stdCutoff.one_of_le _ (by linarith : 1 + s ≤ -1), isCutoff_stdCutoff.one_of_le _ (by linarith : s ≤ -1), stdCutoff_zero (by linarith)]; simp

theorem vl_zero {ν : Type} [Fintype ν] {k : ℕ} {d : ℝ} {hd : 0 ≤ d} : ∀ᵐ x ∂cyl, vl (0 : ν → Polyfold.CylinderSobolev.H k hd) x = 0 := by
  have h : ∀ i : ν, ∀ᵐ x ∂cyl, vl (0 : ν → Polyfold.CylinderSobolev.H k hd) x i = 0 := fun i => by
    filter_upwards [Lp.coeFn_zero ℝ 2 cyl] with x hx
    change valCLM k hd 0 x = 0
    rw [map_zero]; exact hx
  filter_upwards [ae_all_iff.2 h] with x hx using funext hx

variable {N : ℕ} (b : OrthonormalBasis (Fin N) ℝ (SumV F))

theorem smoothW_remV (hδ : ∀ m, 0 < δ m) (hmono : StrictMono δ) (m : ℕ) (z : ℂ × ℂ) (i : Fin N) : SmoothW (δ m) fun x => (vecL b).symm (remV F z x) i := by
  have h : ContDiff ℝ ∞ fun x => (vecL b).symm (remV F z x) i := (contDiff_apply ℝ ℝ i).comp ((vecL b).symm.contDiff.comp (contDiff_remV z))
  refine smoothW_of_endLim hmono ((EndLim.const hδ (0 : ℝ)).of_eq h (R := 2) (fun x hx hR => ?_) ?_) ((EndLim.const hδ (0 : ℝ)).of_eq h (R := 2) (fun x hx hR => ?_) ?_)
    (fun _ _ => rfl) m
  · rw [abs_of_nonneg hx] at hR
    simp only [remV, remC_right z hR, ← Prod.zero_eq_mk, map_zero, Pi.zero_apply]
  · have : {s : ℝ | s ∈ Ici (0 : ℝ) ∧ 2 < |s|} = Ioi 2 := by
      ext s; constructor
      · rintro ⟨h, h'⟩; rwa [abs_of_nonneg h] at h'
      · intro h; have h' : (2 : ℝ) < s := h; exact ⟨show (0 : ℝ) ≤ s by linarith, h'.trans_le (le_abs_self _)⟩
    rw [this]; exact isOpen_Ioi
  · rw [abs_of_nonpos hx] at hR
    simp only [remV, remC_left z (by linarith : x.1 < -2), ← Prod.zero_eq_mk, map_zero, Pi.zero_apply]
  · have : {s : ℝ | s ∈ Iic (0 : ℝ) ∧ 2 < |s|} = Iio (-2) := by
      ext s; constructor
      · rintro ⟨h, h'⟩; rw [abs_of_nonpos h] at h'; exact show s < -2 by linarith
      · intro h; have h' : s < -2 := h; exact ⟨show s ≤ 0 by linarith, by rw [abs_of_neg (by linarith)]; linarith⟩
    rw [this]; exact isOpen_Iio

/-- `asymVec = rem + β z₋ + (1 - β) z₊`. -/
theorem asymVec_eq (z : ℂ × ℂ) (x : ℝ × ℝ) : asymVec F z x = remV F z x + (sumE F).symm (stdCutoff x.1 • z.2 + (1 - stdCutoff x.1) • z.1, 0) := by
  rw [remV, ← map_add, Prod.mk_add_mk, add_zero, remC, sub_add_cancel]; rfl

theorem hasFDerivAt_asymVec (z : ℂ × ℂ) (x : ℝ × ℝ) : fderiv ℝ (asymVec F z) x (0, 1) = 0 ∧
    fderiv ℝ (asymVec F z) x (1, 0) = fderiv ℝ (remV F z) x (1, 0) + deriv stdCutoff x.1 • (sumE F).symm (z.2 - z.1, 0) ∧ fderiv ℝ (remV F z) x (0, 1) = 0 := by
  have hβ := (isCutoff_stdCutoff.smooth.differentiable (by simp) x.1).hasDerivAt
  have h1 : HasFDerivAt (remV F z) (fderiv ℝ (remV F z) x) x := ((contDiff_remV z).differentiable (by simp) x).hasFDerivAt
  have h2 : HasDerivAt (fun s => (sumE F).symm (stdCutoff s • z.2 + (1 - stdCutoff s) • z.1, (0 : F))) (deriv stdCutoff x.1 • (sumE F).symm (z.2 - z.1, 0)) x.1 := by
    have h3 := ((hβ.smul_const z.2).add ((hβ.const_sub 1).smul_const z.1)).prodMk (hasDerivAt_const x.1 (0 : F))
    refine (((sumE F).symm : ℂ × F →L[ℝ] SumV F).hasFDerivAt.comp_hasDerivAt x.1 h3).congr_deriv ?_
    rw [← map_smul]
    refine congrArg (sumE F).symm (Prod.ext ?_ ?_)
    · simp only [Prod.smul_mk]; module
    · simp
  have h4 := h2.hasFDerivAt.comp x (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x))
  have h5 : HasFDerivAt (asymVec F z) _ x := (h1.add h4).congr_of_eventuallyEq (Eventually.of_forall (asymVec_eq z))
  have h6 : fderiv ℝ (remV F z) x (0, 1) = 0 := by
    have a1 := ((contDiff_remC z).differentiable (by simp) x.1).hasDerivAt.prodMk (hasDerivAt_const x.1 (0 : F))
    have a2 := ((sumE F).symm : ℂ × F →L[ℝ] SumV F).hasFDerivAt.comp_hasDerivAt x.1 a1
    have a3 : HasFDerivAt (remV F z) _ x := a2.hasFDerivAt.comp x (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x))
    rw [a3.fderiv]; simp
  rw [h5.fderiv]
  exact ⟨by simp [h6], by simp, h6⟩

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {κ : Type} [Fintype κ] [DecidableEq κ] (e : (κ → ℝ) ≃L[ℝ] W)

namespace EndFrame

variable {S : SmLoop F} (Γ : EndFrame J₀ W δ S.1 S.1)

/-- `D (G v) = G ∂_s v` for `v` with values in `ℂ ⊕ 0`, independent of `t`. -/
theorem L_fnW_asymSec (hZ : ∀ x, Γ.Z x = sumS S.1 (x.2 : S¹)) (z : ℂ × ℂ) (x : ℝ × ℝ) : Γ.L x (Γ.fnW (Γ.asymSec z) x) = fderiv ℝ (asymVec F z) x (1, 0) := by
  have h1 : HasFDerivAt (Γ.asymSec z) _ x := ((Γ.lim_Gp.smooth.differentiable (by simp) x).hasFDerivAt).clm_apply ((contDiff_asymVec z).differentiable (by simp) x).hasFDerivAt
  have h2 : Γ.Z x (asymVec F z x) = 0 := by
    rw [hZ]
    refine (sumE F).injective ?_
    have : sumE F (asymVec F z x) = (stdCutoff (1 - x.1) • z.1 + stdCutoff (1 + x.1) • z.2, 0) := (sumE F).apply_symm_apply _
    rw [sumE_sumS, this, map_zero, map_zero]; rfl
  have h3 : ∀ w, Γ.L x (Γ.P x w) = Γ.L x w := fun w => Γ.left x _
  rw [fnW, h3, h1.fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, (hasFDerivAt_asymVec z x).1, map_zero, zero_add, map_add, Γ.left]
  have h4 : Γ.Z x (asymVec F z x) = Γ.L x (fderiv ℝ Γ.G x (1, 0) (asymVec F z x)) + (Γ.L x (Γ.j x (fderiv ℝ Γ.G x (0, 1) (asymVec F z x))) + Γ.L x (Γ.c x (Γ.G x (asymVec F z x)))) := by
    simp [Z]
  rw [h2] at h4
  change _ + _ + _ + Γ.L x (Γ.c x (Γ.G x (asymVec F z x))) = _
  rw [add_assoc, add_assoc, ← h4, add_zero]

/-- The constant loop `z₋ - z₊` in the kernel of the asymptotic operator. -/
def diffK (J₀ : ComplexStr F) (S : SmLoop F) (z : ℂ × ℂ) : kerLoops (sumCS J₀) (sumS S.1) := ⟨cstLoop F (z.2 - z.1), cstLoop_mem _⟩

/-- **The operator in the frame**, if the term of order zero does not depend on `s`. -/
theorem full_frozen (hZ : ∀ x, Γ.Z x = sumS S.1 (x.2 : S¹)) (hmono : StrictMono δ) (k m : ℕ) (w : Fin N → H (k + 1) (Γ.pos m).le) (z : ℂ × ℂ) :
    Γ.full e hmono k m ((Γ.toTFrame e b).equiv (k + 1) (Γ.pos m).le w, z) = (Γ.toTFrame e b).equiv k (Γ.pos m).le
      (dOpC b (sumCS J₀) k (Γ.pos m).le (isSymm_sumS S.2.1) (isLoopSmooth_sumS S.2.2) isCutoff_stdCutoff
        (w + mkN (k + 1) (Γ.pos m).le (fun x => (vecL b).symm (remV F z x)) (smoothW_remV b Γ.pos hmono m z), diffK J₀ S z)) := by
  rw [Γ.full_equiv e b hmono k m w z]
  refine congrArg _ ?_
  have hM : matE b Γ.Z = matS b (sumS S.1) := funext fun i => funext fun l => funext fun x => by simp only [matE, matS, hZ]
  have tr : ∀ {M : Fin N → Fin N → ℝ × ℝ → ℝ} (hM' : IsCoefMat M) (_ : matE b Γ.Z = M),
      dOp k (Γ.pos m).le (matJ b (sumCS J₀)) (matE b Γ.Z) (Γ.hasEnds b).coef w = dOp k (Γ.pos m).le (matJ b (sumCS J₀)) M hM' w := by rintro _ _ rfl; rfl
  rw [tr (isCoef_matS (isLoopSmooth_sumS S.2.2)) hM, dOpC_apply, map_add, add_assoc]
  refine congrArg _ (vl_ext ?_)
  let rN : Fin N → H (k + 1) (Γ.pos m).le := mkN (k + 1) (Γ.pos m).le (fun x => (vecL b).symm (remV F z x)) (smoothW_remV b Γ.pos hmono m z)
  let dk : Fin N → H k (Γ.pos m).le := kerL b (sumCS J₀) k (Γ.pos m).le (isLoopSmooth_sumS S.2.2) isCutoff_stdCutoff (diffK J₀ S z)
  filter_upwards [vl_mkN (k := k) (hd := (Γ.pos m).le) (Γ.smoothW_lam e b hmono m z),
    vl_add (dOp k (Γ.pos m).le (matJ b (sumCS J₀)) (matS b (sumS S.1)) (isCoef_matS (isLoopSmooth_sumS S.2.2)) rN) dk,
    vl_dOp (J' := matJ b (sumCS J₀)) (isCoef_matS (b := b) (isLoopSmooth_sumS S.2.2)) rN, vl_ds_mkN (k := k) (hd := (Γ.pos m).le) (smoothW_remV b Γ.pos hmono m z),
    vl_dt_mkN (k := k) (hd := (Γ.pos m).le) (smoothW_remV b Γ.pos hmono m z), vl_mkN (k := k + 1) (hd := (Γ.pos m).le) (smoothW_remV b Γ.pos hmono m z),
    ae_all_iff.2 fun j => val_kerL (b := b) (J := sumCS J₀) (m := k) (hδ := (Γ.pos m).le) (isLoopSmooth_sumS S.2.2) isCutoff_stdCutoff (diffK J₀ S z) j] with x a1 a2 a3 a4 a5 a6 a7
  have a4' : vl (dsN (Fin N) k (Γ.pos m).le rN) x = _ := a4
  have a5' : vl (dtN (Fin N) k (Γ.pos m).le rN) x = _ := a5
  have a6' : vl rN x = _ := a6
  have a7' : vl dk x = (vecL b).symm (deriv stdCutoff x.1 • (sumE F).symm (z.2 - z.1, 0)) := funext fun j => by
    refine (a7 j).trans ?_
    rw [vecL_symm_apply, real_inner_smul_right]; rfl
  have d : ∀ v, fderiv ℝ (fun x => (vecL b).symm (remV F z x)) x v = (vecL b).symm (fderiv ℝ (remV F z) x v) := fun v => by
    have h : HasFDerivAt (fun x => (vecL b).symm (remV F z x)) _ x :=
      ((vecL b).symm : SumV F →L[ℝ] (Fin N → ℝ)).hasFDerivAt.comp x ((contDiff_remV z).differentiable (by simp) x).hasFDerivAt
    rw [h.fderiv]; rfl
  have c1 : (fun i => ∑ l, matS b (sumS S.1) i l x * (vecL b).symm (remV F z x) l) = 0 := by
    have h := matJ_sum b (sumS S.1 (x.2 : S¹)) ((vecL b).symm (remV F z x))
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    have h2 : sumS S.1 (x.2 : S¹) (remV F z x) = 0 := (sumE F).injective (by
      have : sumE F (remV F z x) = (remC z x.1, 0) := (sumE F).apply_symm_apply _
      rw [sumE_sumS, this, map_zero, map_zero]; rfl)
    rw [h2, map_zero] at h
    exact h
  have h1 : Γ.lamL e b z x = (vecL b).symm (Γ.L x (Γ.fnW (Γ.asymSec z) x)) := by
    have h1 : (Γ.toCROp e).fnL (Γ.asymL e) (Γ.contDiff_asymL e) z x = e.symm (Γ.fnW (Γ.asymSec z) x) :=
      Γ.fn_toCROp e ((Γ.contDiff_asymSec z).differentiable (by simp)) x
    change (Γ.toTFrame e b).L x _ = _
    rw [h1]; simp [toTFrame]
  refine a1.trans (Eq.trans ?_ a2.symm)
  rw [a3, a4', a5', a6', a7', c1, d, d, (hasFDerivAt_asymVec z x).2.2, h1, Γ.L_fnW_asymSec hZ, (hasFDerivAt_asymVec z x).2.1, map_zero, map_add]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  congr 1
  exact (add_zero _).symm

/-- **The operator is onto**, if the term of order zero does not depend on `s`. -/
theorem surjective_frozen (hZ : ∀ x, Γ.Z x = sumS S.1 (x.2 : S¹)) (hmono : StrictMono δ) (h2 : ∀ m, δ m < 2 * Real.pi) (hs : ∀ m, ∀ μ ∈ specSet (asymOp J₀ S.1), δ m < |μ|)
    (k m : ℕ) : Surjective (Γ.full e hmono k m) := fun f => by
  let b := stdOrthonormalBasis ℝ (SumV F)
  obtain ⟨g, rfl⟩ := ((Γ.toTFrame e b).equiv k (Γ.pos m).le).surjective f
  obtain ⟨⟨w, κ'⟩, hp⟩ := dOpC_surjective (b := b) (J := sumCS J₀) (m := k) (hδ := (Γ.pos m).le) (Γ.pos m) (fun μ hμ h => spec_sum (h2 m) (hs m) μ hμ h) (isSymm_sumS S.2.1)
    (isLoopSmooth_sumS S.2.2) isCutoff_stdCutoff g
  have h0 : (0 : ℝ) ∉ specSet (asymOp J₀ S.1) := fun h => by have := hs m 0 h; rw [abs_zero] at this; linarith [Γ.pos m]
  obtain ⟨z, hz⟩ := eq_cstLoop h0 κ'.2
  have hk : diffK J₀ S (0, z) = κ' := Subtype.ext (by change cstLoop F (z - 0) = _; rw [sub_zero, hz])
  refine ⟨((Γ.toTFrame e b).equiv (k + 1) (Γ.pos m).le (w - mkN (k + 1) (Γ.pos m).le (fun x => (vecL b).symm (remV F (0, z) x)) (smoothW_remV b Γ.pos hmono m (0, z))), (0, z)), ?_⟩
  rw [Γ.full_frozen b e hZ hmono, sub_add_cancel, hk, hp]

/-- **The kernel** consists of the sections `G (z, 0)`, `z ∈ ℂ` constant. -/
theorem ker_frozen (hZ : ∀ x, Γ.Z x = sumS S.1 (x.2 : S¹)) (hmono : StrictMono δ) (k m : ℕ) (h : (Γ.toCROp e).Tan (k + 1) (Γ.pos m).le) (z : ℂ × ℂ) :
    Γ.full e hmono k m (h, z) = 0 ↔ z.1 = z.2 ∧ ∀ᵐ x ∂cyl, e (vl (h : κ → H (k + 1) (Γ.pos m).le) x) + Γ.asymSec z x = Γ.G x ((sumE F).symm (z.1, 0)) := by
  let b := stdOrthonormalBasis ℝ (SumV F)
  obtain ⟨w, rfl⟩ := ((Γ.toTFrame e b).equiv (k + 1) (Γ.pos m).le).surjective h
  let rN : Fin (finrank ℝ (SumV F)) → H (k + 1) (Γ.pos m).le := mkN (k + 1) (Γ.pos m).le (fun x => (vecL b).symm (remV F z x)) (smoothW_remV b Γ.pos hmono m z)
  have key : Γ.full e hmono k m ((Γ.toTFrame e b).equiv (k + 1) (Γ.pos m).le w, z) = 0 ↔ w + rN = 0 ∧ diffK J₀ S z = 0 := by
    rw [Γ.full_frozen b e hZ hmono, map_eq_zero_iff _ (ContinuousLinearEquiv.injective _),
      map_eq_zero_iff _ (dOpC_injective (Γ.pos m) (isSymm_sumS S.2.1) (isLoopSmooth_sumS S.2.2) isCutoff_stdCutoff), Prod.ext_iff]
    rfl
  have hd : diffK J₀ S z = 0 ↔ z.1 = z.2 := by
    constructor
    · intro h
      have h1 := congrArg (fun q : kerLoops (sumCS J₀) (sumS S.1) => (sumE F ((q : C(S¹, SumV F)) 0)).1) h
      have h2 : (sumE F (cstLoop F (z.2 - z.1) 0)).1 = z.2 - z.1 := by rw [sumE_cstLoop]
      have h3 : z.2 - z.1 = 0 := h2.symm.trans (h1.trans (by simp))
      exact (sub_eq_zero.1 h3).symm
    · intro h
      refine Subtype.ext (ContinuousMap.ext fun x => (sumE F).injective ?_)
      change sumE F (cstLoop F (z.2 - z.1) x) = sumE F 0
      rw [sumE_cstLoop, h, sub_self, map_zero]; rfl
  rw [key, hd, and_comm]
  refine and_congr_right fun hz => ?_
  have hr : ∀ x, asymVec F z x = remV F z x + (sumE F).symm (z.1, 0) := fun x => by
    rw [asymVec_eq, ← hz, ← add_smul, add_sub_cancel, one_smul]
  have hx : ∀ᵐ x ∂cyl, (e (vl ((Γ.toTFrame e b).equiv (k + 1) (Γ.pos m).le w : κ → H (k + 1) (Γ.pos m).le) x) + Γ.asymSec z x = Γ.G x ((sumE F).symm (z.1, 0)) ↔
      vl (w + rN) x = 0) := by
    filter_upwards [(Γ.toTFrame e b).vl_equiv w, vl_add w rN, vl_mkN (k := k + 1) (hd := (Γ.pos m).le) (smoothW_remV b Γ.pos hmono m z)] with x a1 a2 a3
    have a3' : vl rN x = _ := a3
    have a4 : e (vl ((Γ.toTFrame e b).equiv (k + 1) (Γ.pos m).le w : κ → H (k + 1) (Γ.pos m).le) x) = Γ.G x (vecL b (vl w x)) := by rw [a1]; simp [toTFrame]
    have hi : Injective (Γ.G x) := fun u v huv => by rw [← Γ.left x u, huv, Γ.left]
    rw [a4, asymSec, hr, a2, a3', map_add, ← add_assoc, add_eq_right, ← map_add, map_eq_zero_iff _ hi]
    constructor
    · intro h; exact (vecL b).injective (by rw [map_add, ContinuousLinearEquiv.apply_symm_apply, h, map_zero])
    · intro h
      have := congrArg (vecL b) h
      rwa [map_add, ContinuousLinearEquiv.apply_symm_apply, map_zero] at this
  constructor
  · intro h
    filter_upwards [hx, vl_zero (ν := Fin (finrank ℝ (SumV F))) (k := k + 1) (hd := (Γ.pos m).le)] with x a1 a2
    exact a1.2 (by rw [h]; exact a2)
  · intro h
    refine vl_ext ?_
    filter_upwards [hx, h, vl_zero (ν := Fin (finrank ℝ (SumV F))) (k := k + 1) (hd := (Γ.pos m).le)] with x a1 a2 a3
    rw [a1.1 a2, a3]

/-- If the frame and the coefficients do not depend on `s`, then `Z(s, t) = 0 ⊕ S(t)`. -/
theorem Z_of_const (hG : ∀ x, Γ.G x = Γ.Gp x.2) (hj : ∀ x, Γ.j x = Γ.jp x.2) (hc : ∀ x, Γ.c x = Γ.cp x.2) (hL : ∀ x, Γ.L x = Γ.Lp x.2) (x : ℝ × ℝ) :
    Γ.Z x = sumS S.1 (x.2 : S¹) := ContinuousLinearMap.ext fun v => by
  have h1 := (Γ.lim_Gp.smooth_lim.differentiable (by simp) x.2).hasDerivAt.hasFDerivAt.comp x (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x))
  have h2 : HasFDerivAt Γ.G _ x := h1.congr_of_eventuallyEq (Eventually.of_forall hG)
  have e1 : fderiv ℝ Γ.G x (1, 0) = 0 := by rw [h2.fderiv]; simp
  have e2 : fderiv ℝ Γ.G x (0, 1) = deriv Γ.Gp x.2 := by rw [h2.fderiv]; simp
  rw [Z, e1, e2, zero_add, hj, hc, hL, hG]
  exact Γ.end_p x.2 v

end EndFrame

/-! ### The trivial cylinder -/

section Trivial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P : PeriodicOrbit E Q} {φ : StdCoord J}
  {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) (hP : IsReebOrbit H P) (hφ : φ.IsFor P)

/-- The loop of the orbit. -/
def trivS (hP : IsReebOrbit H P) (hφ : φ.IsFor P) : SmLoop (GWMemoir.StdE (n - 1)) := twOrbit hP hφ 0 UnitaryLoop.isSmooth_one

/-- The frame over the trivial cylinder. -/
def trivFrame (hδ : ∀ m, 0 < δ m) : EndFrame (stdCS (n - 1)) (ℝ × (ι → ℝ)) δ (trivS hP hφ).1 (trivS hP hφ).1 :=
  (trivTriv 𝒜.emb hδ hP hφ).endFrame 𝒜 hP hP hφ hφ

theorem trivFrame_G (hδ : ∀ m, 0 < δ m) (x : ℝ × ℝ) : (trivFrame 𝒜 hP hφ hδ).G x = (trivFrame 𝒜 hP hφ hδ).Gp x.2 :=
  AsymMap.mkFrame_end 𝒜 hP hφ 0 (UnitaryLoop.one _) x.2

theorem trivFrame_Z (hδ : ∀ m, 0 < δ m) (x : ℝ × ℝ) : (trivFrame 𝒜 hP hφ hδ).Z x = sumS (trivS hP hφ).1 (x.2 : S¹) := by
  refine (trivFrame 𝒜 hP hφ hδ).Z_of_const (trivFrame_G 𝒜 hP hφ hδ) (fun _ => rfl) (fun x => ?_) (fun x => ?_) x
  · let u := trivCyl 𝒜.emb hδ φ P
    let g : ℝ → ι → ℝ := fun t => Φ (φ.loop ((P.k * t + 0 : ℝ) : S¹))
    have hg : ContDiff ℝ ∞ g := u.lim_vp.smooth_lim
    have h1 : HasFDerivAt (fun x : ℝ × ℝ => P.T * x.1) _ x := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x)).const_mul P.T
    have h2 := (hg.differentiable (by simp) x.2).hasDerivAt.hasFDerivAt.comp x (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x))
    have h3 : HasFDerivAt u.hat _ x := h1.prodMk h2
    have h4 : fderiv ℝ u.hat x (0, 1) = (0, deriv g x.2) := by rw [h3.fderiv]; simp
    change 𝒜.zerF (Φ (u.v x), fderiv ℝ u.hat x (0, 1)) = 𝒜.zerF (g x.2, (0, deriv g x.2))
    rw [h4]; rfl
  · change (AsymMap.linv ((trivFrame 𝒜 hP hφ hδ).G x)).comp _ = (AsymMap.linv ((trivFrame 𝒜 hP hφ hδ).Gp x.2)).comp _
    rw [trivFrame_G]; rfl

variable (hmono : StrictMono δ) (hadm : ∀ m, IsAdmissibleWeight J P (δ m))

/-- Statements about the operator of the frame are statements about `(h, z) ↦ D_u(h + X_z)`. -/
theorem op_of_full (hδ : ∀ m, 0 < δ m) (k m : ℕ) (C : (T : CROp (Option ι)) → (X : ℂ × ℂ →ₗ[ℝ] (ℝ × ℝ → Option ι → ℝ)) →
      ((T.Tan (k + 1) (hδ m).le × (ℂ × ℂ)) →L[ℝ] T.Tan k (hδ m).le) → Prop)
    (h : C ((trivFrame 𝒜 hP hφ hδ).toCROp (vecE ι)) ((trivFrame 𝒜 hP hφ hδ).asymL (vecE ι)) ((trivFrame 𝒜 hP hφ hδ).full (vecE ι) hmono k m)) :
    C ((trivCyl 𝒜.emb hδ φ P).crop 𝒜) (trivCyl 𝒜.emb hδ φ P).fieldL ((trivCyl 𝒜.emb hδ φ P).op 𝒜 hP hP hφ hφ hmono k m) := by
  have tr : ∀ (T : CROp (Option ι)) (_ : T = (trivCyl 𝒜.emb hδ φ P).crop 𝒜) (X : ℂ × ℂ →ₗ[ℝ] (ℝ × ℝ → Option ι → ℝ)) (_ : X = (trivCyl 𝒜.emb hδ φ P).fieldL)
      (h3 : ∀ z, ContDiff ℝ ∞ (X z)) (h4 : ∀ z i, SmoothW (δ m) fun x => T.fn (X z) x i), C T X (T.full k (hδ m).le X h3 h4) →
      C ((trivCyl 𝒜.emb hδ φ P).crop 𝒜) (trivCyl 𝒜.emb hδ φ P).fieldL ((trivCyl 𝒜.emb hδ φ P).op 𝒜 hP hP hφ hφ hmono k m) := by
    rintro _ rfl _ rfl h3 h4 h; exact h
  exact tr _ ((trivTriv 𝒜.emb hδ hP hφ).toCROp_eq 𝒜 hP hP hφ hφ) _ ((trivTriv 𝒜.emb hδ hP hφ).asymL_eq 𝒜 hP hP hφ hφ) _ _ h

/-- **Over the trivial cylinder the operator `(h, z) ↦ D_u(h + X_z)` is onto.** -/
theorem trivCyl_surjective (h2 : ∀ m, δ m < 2 * Real.pi) (k m : ℕ) :
    Surjective ((trivCyl 𝒜.emb (fun m => (hadm m).1) φ P).op 𝒜 hP hP hφ hφ hmono k m) :=
  op_of_full 𝒜 hP hφ hmono (fun m => (hadm m).1) k m (fun _ _ D => Surjective D) ((trivFrame 𝒜 hP hφ fun m => (hadm m).1).surjective_frozen (vecE ι)
    (trivFrame_Z 𝒜 hP hφ _) hmono h2 (fun m μ hμ => spec_of_admissible hP hφ (hadm m) μ (by unfold trivS at hμ; rwa [spec_twOrbit] at hμ)) k m)

/-- **The kernel over the trivial cylinder consists of the constants**: `D_u(h + X_z) = 0` if and only if `z₊ = z₋ = x + i y` and
`h + X_z = x ∂_a + y R` along the cylinder. -/
theorem trivCyl_ker (k m : ℕ) (h : ((trivCyl 𝒜.emb (fun m => (hadm m).1) φ P).crop 𝒜).Tan (k + 1) (hadm m).1.le) (z : ℂ × ℂ) :
    (trivCyl 𝒜.emb (fun m => (hadm m).1) φ P).op 𝒜 hP hP hφ hφ hmono k m (h, z) = 0 ↔ z.1 = z.2 ∧ ∀ᵐ x ∂cyl,
      vecE ι (vl (h : Option ι → Polyfold.CylinderSobolev.H (k + 1) (hadm m).1.le) x) + (trivCyl 𝒜.emb (fun m => (hadm m).1) φ P).field z x =
        (z.1.re, tanMap E Φ (φ.loop ((P.k * x.2 : ℝ) : S¹)) (z.1.im • H.reeb (φ.loop ((P.k * x.2 : ℝ) : S¹)))) := by
  have key := op_of_full 𝒜 hP hφ hmono (fun m => (hadm m).1) k m (fun T X D => ∀ (h : T.Tan (k + 1) (hadm m).1.le) (z : ℂ × ℂ), D (h, z) = 0 ↔ z.1 = z.2 ∧ ∀ᵐ x ∂cyl,
      vecE ι (vl (h : Option ι → Polyfold.CylinderSobolev.H (k + 1) (hadm m).1.le) x) + vecE ι (X z x) =
        (trivFrame 𝒜 hP hφ fun m => (hadm m).1).G x ((sumE _).symm (z.1, 0))) (fun h z => by
    rw [(trivFrame 𝒜 hP hφ fun m => (hadm m).1).ker_frozen (vecE ι) (trivFrame_Z 𝒜 hP hφ _) hmono k m h z]
    have e : ∀ x, vecE ι ((trivFrame 𝒜 hP hφ fun m => (hadm m).1).asymL (vecE ι) z x) = (trivFrame 𝒜 hP hφ fun m => (hadm m).1).asymSec z x := fun x =>
      (vecE ι).apply_symm_apply _
    simp only [e]) h z
  rw [key]
  refine and_congr_right fun _ => eventually_congr (Eventually.of_forall fun x => ?_)
  have e1 : vecE ι ((trivCyl 𝒜.emb (fun m => (hadm m).1) φ P).fieldL z x) = (trivCyl 𝒜.emb (fun m => (hadm m).1) φ P).field z x := (vecE ι).apply_symm_apply _
  have e2 : (trivFrame 𝒜 hP hφ fun m => (hadm m).1).G x ((sumE _).symm (z.1, 0)) =
      (z.1.re, tanMap E Φ (φ.loop ((P.k * x.2 + 0 : ℝ) : S¹)) (z.1.im • H.reeb (φ.loop ((P.k * x.2 + 0 : ℝ) : S¹)))) := by
    refine ((trivTriv 𝒜.emb (fun m => (hadm m).1) hP hφ).G_apply 𝒜 x _).trans ?_
    rw [ContinuousLinearEquiv.apply_symm_apply, map_zero, add_zero]; rfl
  rw [e1, e2, add_zero]

end Trivial

end SFT.Fredholm
