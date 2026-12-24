import SFT.Fredholm.TangentOperator

/-!
# The index of a Cauchy–Riemann operator from its frame

The bundle, the operator `D h = P (∂_s h + j ∂_t h + c h)` and the frame `G(s, t) : ℂ ⊕ F → W` of `SFT.Fredholm.TangentOperator` are given now with their
limits for `s → ±∞` (`EndLim`), and in a frame over the ends the limit operators are `-(i ⊕ J₀) ∂_t - (0 ⊕ S_±)`, as it is for the linearized operator of a map
which is asymptotic to periodic orbits (Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §18.3).

* `EndFrame`: these data.  `EndFrame.toCROp`, `EndFrame.toTFrame`: the operator and the frame in coordinates.
* **`EndFrame.hasEnds`**: in the frame, `D` is `∂_s + (i ⊕ J₀) ∂_t + Z` with `Z → 0 ⊕ S_±`, with the decay of `HasEnds`.
* `EndFrame.asymSec`: the sections `χ(s) G(s,t)(z₊, 0) + χ(-s) G(s,t)(z₋, 0)`, `z_± ∈ ℂ`; `EndFrame.smoothW_fn`: `D` of them lies in all `H^{k,δ_m}`.
* **`EndFrame.index`**: `(h, z₊, z₋) ↦ D (h + X_z)` is Fredholm of index `μ(Φ_{S_+}) - μ(Φ_{S_-}) + 2`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.Neck GWMemoir.NeckNeg SFT.Orbit SFT.Filler

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : ComplexStr F}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {δ : ℕ → ℝ} {Sm Sp : C(S¹, F →L[ℝ] F)}

/-- **A frame with its limits**, and the operator `D h = G L (∂_s h + j ∂_t h + c h)`. -/
structure EndFrame (J₀ : ComplexStr F) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (δ : ℕ → ℝ) (Sm Sp : C(S¹, F →L[ℝ] F)) where
  j : ℝ × ℝ → W →L[ℝ] W
  c : ℝ × ℝ → W →L[ℝ] W
  G : ℝ × ℝ → SumV F →L[ℝ] W
  L : ℝ × ℝ → W →L[ℝ] SumV F
  (jp jm cp cm : ℝ → W →L[ℝ] W)
  (Gp Gm : ℝ → SumV F →L[ℝ] W)
  (Lp Lm : ℝ → W →L[ℝ] SumV F)
  per_j : ∀ s t, j (s, t + 1) = j (s, t)
  per_c : ∀ s t, c (s, t + 1) = c (s, t)
  per_G : ∀ s t, G (s, t + 1) = G (s, t)
  per_L : ∀ s t, L (s, t + 1) = L (s, t)
  lim_jp : EndLim δ (Ici 0) j jp
  lim_jm : EndLim δ (Iic 0) j jm
  lim_cp : EndLim δ (Ici 0) c cp
  lim_cm : EndLim δ (Iic 0) c cm
  lim_Gp : EndLim δ (Ici 0) G Gp
  lim_Gm : EndLim δ (Iic 0) G Gm
  lim_Lp : EndLim δ (Ici 0) L Lp
  lim_Lm : EndLim δ (Iic 0) L Lm
  left : ∀ x v, L x (G x v) = v
  complex : ∀ x v, j x (G x v) = G x ((sumCS J₀).J v)
  end_p : ∀ (t : ℝ) v, Lp t (jp t (deriv Gp t v) + cp t (Gp t v)) = sumS Sp (t : S¹) v
  end_m : ∀ (t : ℝ) v, Lm t (jm t (deriv Gm t v) + cm t (Gm t v)) = sumS Sm (t : S¹) v

/-- `e⁻¹ A e'` is a matrix. -/
theorem isCoefL_of_endLim {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
    {κ ν : Type} [Fintype κ] [Fintype ν] [DecidableEq ν] (e : (κ → ℝ) ≃L[ℝ] V') (e' : (ν → ℝ) ≃L[ℝ] V) {A : ℝ × ℝ → V →L[ℝ] V'} {Ap Am : ℝ → V →L[ℝ] V'}
    (hp : EndLim δ (Ici 0) A Ap) (hm : EndLim δ (Iic 0) A Am) (h : ∀ s t, A (s, t + 1) = A (s, t)) :
    IsCoefL fun x => (e.symm : V' →L[ℝ] (κ → ℝ)).comp ((A x).comp (e' : (ν → ℝ) →L[ℝ] V)) := fun j i => by
  have h𝓕 : ContDiff ℝ ∞ fun M : V →L[ℝ] V' => e.symm (M (e' (Pi.single i 1))) j :=
    (contDiff_apply ℝ ℝ j).comp (e.symm.contDiff.comp (contDiff_id.clm_apply contDiff_const))
  exact isCoef_of_endLim (f := fun x => e.symm (A x (e' (Pi.single i 1))) j) (hp.comp h𝓕) (hm.comp h𝓕) fun s t => by simp only [h]

/-- `(z₊, z₋) ↦ χ(s) (z₊, 0) + χ(-s) (z₋, 0)`, `χ(s) = β(1 - s)`; `χ = 0` for `s ≤ 0` and `χ = 1` for `s ≥ 2`. -/
def asymVec (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (z : ℂ × ℂ) (x : ℝ × ℝ) : SumV F :=
  (sumE F).symm (stdCutoff (1 - x.1) • z.1 + stdCutoff (1 + x.1) • z.2, 0)

theorem contDiff_asymVec (z : ℂ × ℂ) : ContDiff ℝ ∞ (asymVec F z) := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => stdCutoff (1 - x.1) := isCutoff_stdCutoff.smooth.comp (contDiff_const.sub contDiff_fst)
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => stdCutoff (1 + x.1) := isCutoff_stdCutoff.smooth.comp (contDiff_const.add contDiff_fst)
  exact (sumE F).symm.contDiff.comp (((h1.smul contDiff_const).add (h2.smul contDiff_const)).prodMk contDiff_const)

theorem stdCutoff_zero {s : ℝ} (hs : 1 ≤ s) : stdCutoff s = 0 := by
  have h1 := isCutoff_stdCutoff.symm s
  rw [isCutoff_stdCutoff.one_of_le _ (by linarith : -s ≤ -1)] at h1; linarith

theorem asymVec_right (z : ℂ × ℂ) {x : ℝ × ℝ} (hx : 2 ≤ x.1) : asymVec F z x = (sumE F).symm (z.1, 0) := by
  rw [asymVec, isCutoff_stdCutoff.one_of_le _ (by linarith), stdCutoff_zero (by linarith)]; simp

theorem asymVec_left (z : ℂ × ℂ) {x : ℝ × ℝ} (hx : x.1 ≤ -2) : asymVec F z x = (sumE F).symm (z.2, 0) := by
  rw [asymVec, isCutoff_stdCutoff.one_of_le _ (by linarith : 1 + x.1 ≤ -1), stdCutoff_zero (by linarith)]; simp

theorem endLim_asymVec_p (hδ : ∀ m, 0 < δ m) (z : ℂ × ℂ) : EndLim δ (Ici 0) (asymVec F z) fun _ => (sumE F).symm (z.1, 0) :=
  (EndLim.const hδ ((sumE F).symm (z.1, 0))).of_eq (contDiff_asymVec z) (R := 2)
    (fun x hx h => asymVec_right z (by rw [abs_of_nonneg hx] at h; exact h.le)) (by
      have : {s : ℝ | s ∈ Ici (0 : ℝ) ∧ 2 < |s|} = Ioi 2 := by
        ext s; constructor
        · rintro ⟨h, h'⟩; rwa [abs_of_nonneg h] at h'
        · intro h; have h' : (2 : ℝ) < s := h; exact ⟨show (0 : ℝ) ≤ s by linarith, h'.trans_le (le_abs_self _)⟩
      rw [this]; exact isOpen_Ioi)

theorem endLim_asymVec_m (hδ : ∀ m, 0 < δ m) (z : ℂ × ℂ) : EndLim δ (Iic 0) (asymVec F z) fun _ => (sumE F).symm (z.2, 0) :=
  (EndLim.const hδ ((sumE F).symm (z.2, 0))).of_eq (contDiff_asymVec z) (R := 2)
    (fun x hx h => asymVec_left z (by rw [abs_of_nonpos hx] at h; linarith)) (by
      have : {s : ℝ | s ∈ Iic (0 : ℝ) ∧ 2 < |s|} = Iio (-2) := by
        ext s; constructor
        · rintro ⟨h, h'⟩; rw [abs_of_nonpos h] at h'; exact show s < -2 by linarith
        · intro h; have h' : s < -2 := h; exact ⟨show s ≤ 0 by linarith, by rw [abs_of_neg (by linarith)]; linarith⟩
      rw [this]; exact isOpen_Iio)

namespace EndFrame

variable (Γ : EndFrame J₀ W δ Sm Sp)

include Γ in
theorem pos (m : ℕ) : 0 < δ m := Γ.lim_jp.pos m

/-- The term of order zero in the frame. -/
def Z (x : ℝ × ℝ) : SumV F →L[ℝ] SumV F := (Γ.L x).comp (fderiv ℝ Γ.G x (1, 0) + ((Γ.j x).comp (fderiv ℝ Γ.G x (0, 1)) + (Γ.c x).comp (Γ.G x)))

theorem fderiv_per {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ × ℝ → X} (h : ∀ s t, f (s, t + 1) = f (s, t)) (s t : ℝ) :
    fderiv ℝ f (s, t + 1) = fderiv ℝ f (s, t) := by
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := (s, t)) (0, 1)
  have h1 : (fun y => f (y + (0, 1))) = f := funext fun y => by
    have : y + (0, 1) = (y.1, y.2 + 1) := Prod.ext (add_zero _) rfl
    rw [this, h]
  have h3 : (s, t) + ((0 : ℝ), (1 : ℝ)) = (s, t + 1) := Prod.ext (add_zero _) rfl
  rw [h1, h3] at h2; exact h2.symm

theorem per_Z (s t : ℝ) : Γ.Z (s, t + 1) = Γ.Z (s, t) := by simp only [Z, Γ.per_j, Γ.per_c, Γ.per_G, Γ.per_L, fderiv_per Γ.per_G]

theorem lim_Zp : EndLim δ (Ici 0) Γ.Z fun t => sumS Sp (t : S¹) :=
  (Γ.lim_Lp.clm_comp (Γ.lim_Gp.ds.add ((Γ.lim_jp.clm_comp Γ.lim_Gp.dt).add (Γ.lim_cp.clm_comp Γ.lim_Gp)))).congr rfl
    (funext fun t => ContinuousLinearMap.ext fun v => by rw [← Γ.end_p]; simp)

theorem lim_Zm : EndLim δ (Iic 0) Γ.Z fun t => sumS Sm (t : S¹) :=
  (Γ.lim_Lm.clm_comp (Γ.lim_Gm.ds.add ((Γ.lim_jm.clm_comp Γ.lim_Gm.dt).add (Γ.lim_cm.clm_comp Γ.lim_Gm)))).congr rfl
    (funext fun t => ContinuousLinearMap.ext fun v => by rw [← Γ.end_m]; simp)

/-- **In the frame, the term of order zero converges to `0 ⊕ S_±`.** -/
theorem hasEnds {N : ℕ} (b : OrthonormalBasis (Fin N) ℝ (SumV F)) : HasEnds b (sumS Sm) (sumS Sp) (matE b Γ.Z) := endLim_hasEnds Γ.per_Z Γ.lim_Zp Γ.lim_Zm

variable {κ : Type} [Fintype κ] [DecidableEq κ] (e : (κ → ℝ) ≃L[ℝ] W)

/-- The projection on the bundle. -/
def P (x : ℝ × ℝ) : W →L[ℝ] W := (Γ.G x).comp (Γ.L x)

/-- **The operator in the coordinates `e` of `W`.** -/
def toCROp : CROp κ where
  P x := (e.symm : W →L[ℝ] (κ → ℝ)).comp ((Γ.P x).comp (e : (κ → ℝ) →L[ℝ] W))
  j x := (e.symm : W →L[ℝ] (κ → ℝ)).comp ((Γ.j x).comp (e : (κ → ℝ) →L[ℝ] W))
  c x := (e.symm : W →L[ℝ] (κ → ℝ)).comp ((Γ.c x).comp (e : (κ → ℝ) →L[ℝ] W))
  coef_P := isCoefL_of_endLim e e (Γ.lim_Gp.clm_comp Γ.lim_Lp) (Γ.lim_Gm.clm_comp Γ.lim_Lm) fun s t => by simp only [P, Γ.per_G, Γ.per_L]
  coef_j := isCoefL_of_endLim e e Γ.lim_jp Γ.lim_jm Γ.per_j
  coef_c := isCoefL_of_endLim e e Γ.lim_cp Γ.lim_cm Γ.per_c
  proj x v := by simp [P, Γ.left]

variable {N : ℕ} (b : OrthonormalBasis (Fin N) ℝ (SumV F))

/-- The coordinates of an orthonormal basis. -/
def _root_.SFT.Fredholm.vecL {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (b : OrthonormalBasis (Fin N) ℝ V) : (Fin N → ℝ) ≃L[ℝ] V :=
  b.toBasis.equivFun.symm.toContinuousLinearEquiv

theorem _root_.SFT.Fredholm.vecL_symm_apply {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (b : OrthonormalBasis (Fin N) ℝ V) (v : V)
    (i : Fin N) : (vecL b).symm v i = ⟪b i, v⟫ := by
  change b.toBasis.equivFun v i = _
  rw [Basis.equivFun_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]

theorem _root_.SFT.Fredholm.vecL_single {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (b : OrthonormalBasis (Fin N) ℝ V)
    (i : Fin N) : vecL b (Pi.single i 1) = b i := by
  change b.toBasis.equivFun.symm _ = _
  rw [Basis.equivFun_symm_apply]; simp [Pi.single_apply]

theorem _root_.SFT.Fredholm.matJ_sum {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (b : OrthonormalBasis (Fin N) ℝ V) (A : V →L[ℝ] V)
    (v : Fin N → ℝ) : (fun i => ∑ l, ⟪b i, A (b l)⟫ * v l) = (vecL b).symm (A (vecL b v)) := funext fun i => by
  have h := clm_apply_sum (((vecL b).symm : V →L[ℝ] (Fin N → ℝ)).comp (A.comp (vecL b : (Fin N → ℝ) →L[ℝ] V))) v i
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  change _ = (vecL b).symm (A (vecL b (Pi.single l 1))) i
  rw [vecL_symm_apply, vecL_single]

/-- **The frame in coordinates.** -/
def toTFrame : (Γ.toCROp e).TFrame (Fin N) (matJ b (sumCS J₀)) where
  G x := (e.symm : W →L[ℝ] (κ → ℝ)).comp ((Γ.G x).comp (vecL b : (Fin N → ℝ) →L[ℝ] SumV F))
  L x := ((vecL b).symm : SumV F →L[ℝ] (Fin N → ℝ)).comp ((Γ.L x).comp (e : (κ → ℝ) →L[ℝ] W))
  Z x := ((vecL b).symm : SumV F →L[ℝ] (Fin N → ℝ)).comp ((Γ.Z x).comp (vecL b : (Fin N → ℝ) →L[ℝ] SumV F))
  smooth_G := contDiff_const.clm_comp (Γ.lim_Gp.smooth.clm_comp contDiff_const)
  coef_G := isCoefL_of_endLim e (vecL b) Γ.lim_Gp Γ.lim_Gm Γ.per_G
  coef_L := isCoefL_of_endLim (vecL b) e Γ.lim_Lp Γ.lim_Lm Γ.per_L
  coef_Z := isCoefL_of_endLim (vecL b) (vecL b) Γ.lim_Zp Γ.lim_Zm Γ.per_Z
  left x v := by simp [Γ.left]
  right x v := by simp [toCROp, P]
  complex x v := by
    have h := matJ_sum b (sumCS J₀).J v
    simp only [matJ] at h ⊢
    rw [h]
    simp [toCROp, Γ.complex]
  Z_eq x v := by
    have h : ∀ w : ℝ × ℝ, fderiv ℝ (fun x => (e.symm : W →L[ℝ] (κ → ℝ)).comp ((Γ.G x).comp (vecL b : (Fin N → ℝ) →L[ℝ] SumV F))) x w v =
        e.symm (fderiv ℝ Γ.G x w (vecL b v)) := fun w => by
      have h1 := (Γ.lim_Gp.smooth.differentiable (by simp) x).hasFDerivAt
      have h2 := (hasFDerivAt_const (e.symm : W →L[ℝ] (κ → ℝ)) x).clm_comp (h1.clm_comp (hasFDerivAt_const (vecL b : (Fin N → ℝ) →L[ℝ] SumV F) x))
      rw [h2.fderiv]; simp
    rw [h, h]
    simp [toCROp, Z, add_assoc]

theorem matZ_toTFrame : (Γ.toTFrame e b).matZ = matE b Γ.Z := funext fun i => funext fun l => funext fun x => by
  change (vecL b).symm (Γ.Z x (vecL b (Pi.single l 1))) i = _
  rw [vecL_symm_apply, vecL_single]; rfl

/-! ### The asymptotic constants -/

/-- **`X_z = χ(s) G(s,t)(z₊, 0) + χ(-s) G(s,t)(z₋, 0)`**, for `z = (z₊, z₋) ∈ ℂ × ℂ`. -/
def asymSec (z : ℂ × ℂ) (x : ℝ × ℝ) : W := Γ.G x (asymVec F z x)

theorem contDiff_asymSec (z : ℂ × ℂ) : ContDiff ℝ ∞ (Γ.asymSec z) := Γ.lim_Gp.smooth.clm_apply (contDiff_asymVec z)

/-- `D f` for a `W`-valued function. -/
def fnW (f : ℝ × ℝ → W) (x : ℝ × ℝ) : W := Γ.P x (fderiv ℝ f x (1, 0) + Γ.j x (fderiv ℝ f x (0, 1)) + Γ.c x (f x))

theorem fn_toCROp {f : ℝ × ℝ → W} (hf : Differentiable ℝ f) (x : ℝ × ℝ) : (Γ.toCROp e).fn (fun x => e.symm (f x)) x = e.symm (Γ.fnW f x) := by
  have h : ∀ w, fderiv ℝ (fun x => e.symm (f x)) x w = e.symm (fderiv ℝ f x w) := fun w => by
    have h1 : HasFDerivAt (fun x => e.symm (f x)) _ x := (e.symm : W →L[ℝ] (κ → ℝ)).hasFDerivAt.comp x (hf x).hasFDerivAt
    rw [h1.fderiv]; rfl
  simp only [CROp.fn, h, toCROp, fnW]; simp

/-- `D X_z → 0` at the positive end, faster than all `e^{-δ_m |s|}`. -/
theorem lim_fnW_p (z : ℂ × ℂ) : EndLim δ (Ici 0) (Γ.fnW (Γ.asymSec z)) fun _ => 0 := by
  have hX : EndLim δ (Ici 0) (Γ.asymSec z) fun t => Γ.Gp t ((sumE F).symm (z.1, 0)) := Γ.lim_Gp.clm_apply (endLim_asymVec_p Γ.pos z)
  refine ((Γ.lim_Gp.clm_comp Γ.lim_Lp).clm_apply ((hX.ds.add (Γ.lim_jp.clm_apply hX.dt)).add (Γ.lim_cp.clm_apply hX))).congr rfl (funext fun t => ?_)
  have h1 : deriv (fun t => Γ.Gp t ((sumE F).symm (z.1, 0))) t = deriv Γ.Gp t ((sumE F).symm (z.1, 0)) := by
    have := ((Γ.lim_Gp.smooth_lim.differentiable (by simp) t).hasDerivAt.clm_apply (hasDerivAt_const t ((sumE F).symm (z.1, (0 : F))))).deriv
    simpa using this
  rw [h1, zero_add, ContinuousLinearMap.comp_apply, Γ.end_p]
  have h2 : sumS Sp (t : S¹) ((sumE F).symm (z.1, 0)) = 0 := (sumE F).injective (by rw [sumE_sumS, ContinuousLinearEquiv.apply_symm_apply, map_zero, map_zero]; rfl)
  rw [h2, map_zero]

theorem lim_fnW_m (z : ℂ × ℂ) : EndLim δ (Iic 0) (Γ.fnW (Γ.asymSec z)) fun _ => 0 := by
  have hX : EndLim δ (Iic 0) (Γ.asymSec z) fun t => Γ.Gm t ((sumE F).symm (z.2, 0)) := Γ.lim_Gm.clm_apply (endLim_asymVec_m Γ.pos z)
  refine ((Γ.lim_Gm.clm_comp Γ.lim_Lm).clm_apply ((hX.ds.add (Γ.lim_jm.clm_apply hX.dt)).add (Γ.lim_cm.clm_apply hX))).congr rfl (funext fun t => ?_)
  have h1 : deriv (fun t => Γ.Gm t ((sumE F).symm (z.2, 0))) t = deriv Γ.Gm t ((sumE F).symm (z.2, 0)) := by
    have := ((Γ.lim_Gm.smooth_lim.differentiable (by simp) t).hasDerivAt.clm_apply (hasDerivAt_const t ((sumE F).symm (z.2, (0 : F))))).deriv
    simpa using this
  rw [h1, zero_add, ContinuousLinearMap.comp_apply, Γ.end_m]
  have h2 : sumS Sm (t : S¹) ((sumE F).symm (z.2, 0)) = 0 := (sumE F).injective (by rw [sumE_sumS, ContinuousLinearEquiv.apply_symm_apply, map_zero, map_zero]; rfl)
  rw [h2, map_zero]

theorem per_asymSec (z : ℂ × ℂ) (s t : ℝ) : Γ.asymSec z (s, t + 1) = Γ.asymSec z (s, t) := by simp only [asymSec, Γ.per_G]; rfl

theorem per_fnW (z : ℂ × ℂ) (s t : ℝ) : Γ.fnW (Γ.asymSec z) (s, t + 1) = Γ.fnW (Γ.asymSec z) (s, t) := by
  simp only [fnW, P, Γ.per_j, Γ.per_c, Γ.per_G, Γ.per_L, fderiv_per (Γ.per_asymSec z), Γ.per_asymSec z]

/-- The sections `X_z` in coordinates, linear in `z`. -/
def asymL : ℂ × ℂ →ₗ[ℝ] (ℝ × ℝ → κ → ℝ) where
  toFun z x := e.symm (Γ.asymSec z x)
  map_add' z z' := funext fun x => by
    have : asymVec F (z + z') x = asymVec F z x + asymVec F z' x := by
      simp only [asymVec]; rw [← map_add]; congr 1
      refine Prod.ext ?_ (add_zero _).symm
      simp only [Prod.fst_add, Prod.snd_add, smul_add]; abel
    simp only [asymSec, this, map_add]; rfl
  map_smul' r z := funext fun x => by
    have : asymVec F (r • z) x = r • asymVec F z x := by
      simp only [asymVec]; rw [← map_smul]; congr 1
      refine Prod.ext ?_ (smul_zero _).symm
      simp only [Prod.smul_fst, Prod.smul_snd, smul_add, smul_comm r]
    simp only [asymSec, this, map_smul]; rfl

theorem contDiff_asymL (z : ℂ × ℂ) : ContDiff ℝ ∞ (Γ.asymL e z) := e.symm.contDiff.comp (Γ.contDiff_asymSec z)

theorem smoothW_fn (hmono : StrictMono δ) (m : ℕ) (z : ℂ × ℂ) (i : κ) : SmoothW (δ m) fun x => (Γ.toCROp e).fn (Γ.asymL e z) x i := by
  have h : (fun x => (Γ.toCROp e).fn (Γ.asymL e z) x i) = fun x => e.symm (Γ.fnW (Γ.asymSec z) x) i := funext fun x =>
    congrFun (Γ.fn_toCROp e ((Γ.contDiff_asymSec z).differentiable (by simp)) x) i
  have h𝓕 : ContDiff ℝ ∞ fun v : W => e.symm v i := (contDiff_apply ℝ ℝ i).comp e.symm.contDiff
  rw [h]
  exact smoothW_of_endLim hmono (((Γ.lim_fnW_p z).comp h𝓕).congr rfl (funext fun _ => by simp)) (((Γ.lim_fnW_m z).comp h𝓕).congr rfl (funext fun _ => by simp))
    (fun s t => by simp only [Γ.per_fnW]) m

/-! ### The index -/

/-- **The operator `(h, z) ↦ D (h + X_z)`** from `H^{k+1,δ_m} ⊕ ℂ ⊕ ℂ` to `H^{k,δ_m}`. -/
def full (hmono : StrictMono δ) (k m : ℕ) : ((Γ.toCROp e).Tan (k + 1) (Γ.pos m).le × (ℂ × ℂ)) →L[ℝ] (Γ.toCROp e).Tan k (Γ.pos m).le :=
  (Γ.toCROp e).full k (Γ.pos m).le (Γ.asymL e) (Γ.contDiff_asymL e) (Γ.smoothW_fn e hmono m)

theorem index_aux {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (a : E₁ ≃L[ℝ] E₂) (a' : F₁ ≃L[ℝ] F₂) {T₁ : E₁ →L[ℝ] F₁} {T₂ : E₂ →L[ℝ] F₂} (h : ∀ x, T₂ (a x) = a' (T₁ x)) (hT : T₁.IsFredholm) :
    HasFiniteIndex (T₂ : E₂ →ₗ[ℝ] F₂) ∧ IsClosed (T₂.range : Set F₂) ∧ fredholmIndex T₂ = fredholmIndex T₁ := by
  have e1 : (T₂ : E₂ →ₗ[ℝ] F₂) = ((a'.toLinearEquiv : F₁ →ₗ[ℝ] F₂) ∘ₗ (T₁ : E₁ →ₗ[ℝ] F₁)) ∘ₗ (a.symm.toLinearEquiv : E₂ →ₗ[ℝ] E₁) := LinearMap.ext fun y => by
    have := h (a.symm y); rw [a.apply_symm_apply] at this; exact this
  have f1 := (IsFredholm.hasFiniteIndex hT).comp (HasFiniteIndex.equiv a'.toLinearEquiv)
  have f2 := (HasFiniteIndex.equiv a.symm.toLinearEquiv).comp f1
  refine ⟨e1 ▸ f2, ?_, ?_⟩
  · have : (T₂.range : Set F₂) = a' '' (T₁.range : Set F₁) := by
      ext y; constructor
      · rintro ⟨x, rfl⟩
        exact ⟨T₁ (a.symm x), ⟨_, rfl⟩, by have := h (a.symm x); rw [a.apply_symm_apply] at this; exact this.symm⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨a x, h x⟩
    rw [this]; exact a'.toHomeomorph.isClosedMap _ hT.isClosed_range
  · have h1 := linIndex_comp (IsFredholm.hasFiniteIndex hT) (HasFiniteIndex.equiv a'.toLinearEquiv)
    have h2 := linIndex_comp (HasFiniteIndex.equiv a.symm.toLinearEquiv) f1
    rw [linIndex_equiv, add_zero] at h1
    rw [linIndex_equiv, zero_add, h1] at h2
    rw [fredholmIndex, e1]; exact h2

variable {Sm Sp : SmLoop F} (Γ : EndFrame J₀ W δ Sm.1 Sp.1)

/-- The sections `D X_z` in the frame. -/
def lamL : ℂ × ℂ →ₗ[ℝ] (ℝ × ℝ → Fin N → ℝ) where
  toFun z x := (Γ.toTFrame e b).L x ((Γ.toCROp e).fnL (Γ.asymL e) (Γ.contDiff_asymL e) z x)
  map_add' z z' := funext fun x => by rw [map_add]; exact ((Γ.toTFrame e b).L x).map_add _ _
  map_smul' r z := funext fun x => by rw [map_smul]; exact ((Γ.toTFrame e b).L x).map_smul _ _

theorem smoothW_lam (hmono : StrictMono δ) (m : ℕ) (z : ℂ × ℂ) (i : Fin N) : SmoothW (δ m) fun x => Γ.lamL e b z x i := by
  have h : (fun x => Γ.lamL e b z x i) = fun x => (vecL b).symm (Γ.L x (Γ.fnW (Γ.asymSec z) x)) i := funext fun x => by
    have h1 : (Γ.toCROp e).fnL (Γ.asymL e) (Γ.contDiff_asymL e) z x = e.symm (Γ.fnW (Γ.asymSec z) x) :=
      Γ.fn_toCROp e ((Γ.contDiff_asymSec z).differentiable (by simp)) x
    change (Γ.toTFrame e b).L x _ i = _
    rw [h1]; simp [toTFrame]
  have h𝓕 : ContDiff ℝ ∞ fun v : SumV F => (vecL b).symm v i := (contDiff_apply ℝ ℝ i).comp (vecL b).symm.contDiff
  rw [h]
  exact smoothW_of_endLim hmono (((Γ.lim_Lp.clm_apply (Γ.lim_fnW_p z)).comp h𝓕).congr rfl (funext fun _ => by simp))
    (((Γ.lim_Lm.clm_apply (Γ.lim_fnW_m z)).comp h𝓕).congr rfl (funext fun _ => by simp)) (fun s t => by simp only [Γ.per_fnW, Γ.per_L]) m

/-- **The operator with the asymptotic constants, in the frame**: `D (G w + X_z) = G (∂_s w + J ∂_t w + Z w + λ z)`. -/
theorem full_equiv (hmono : StrictMono δ) (k m : ℕ) (w : Fin N → H (k + 1) (Γ.pos m).le) (z : ℂ × ℂ) :
    Γ.full e hmono k m ((Γ.toTFrame e b).equiv (k + 1) (Γ.pos m).le w, z) = (Γ.toTFrame e b).equiv k (Γ.pos m).le
      (dOp k (Γ.pos m).le (matJ b (sumCS J₀)) (matE b Γ.Z) (Γ.hasEnds b).coef w + mkN k (Γ.pos m).le (Γ.lamL e b z) (Γ.smoothW_lam e b hmono m z)) := by
  let T := Γ.toTFrame e b
  let lz : Fin N → H k (Γ.pos m).le := mkN k (Γ.pos m).le (Γ.lamL e b z) (Γ.smoothW_lam e b hmono m z)
  have e1 : Γ.full e hmono (k) m (T.equiv (k + 1) (Γ.pos m).le w, z) = (Γ.toCROp e).crTan (k) (Γ.pos m).le (T.equiv (k + 1) (Γ.pos m).le w) +
      (Γ.toCROp e).constSec (k) (Γ.pos m).le (Γ.asymL e) (Γ.contDiff_asymL e) (Γ.smoothW_fn e hmono m) z := rfl
  have e2 : ∀ {Z : Fin (N) → Fin (N) → ℝ × ℝ → ℝ} (hZ : IsCoefMat Z) (h : T.matZ = Z),
      dOp (k) (Γ.pos m).le (matJ b (sumCS J₀)) T.matZ (isCoefMat_matZ T) w = dOp (k) (Γ.pos m).le (matJ b (sumCS J₀)) Z hZ w := by
    rintro _ hZ rfl; rfl
  have e3 : (Γ.toCROp e).constSec (k) (Γ.pos m).le (Γ.asymL e) (Γ.contDiff_asymL e) (Γ.smoothW_fn e hmono m) z = T.equiv (k) (Γ.pos m).le (lz) := by
    refine Subtype.ext (vl_ext ?_)
    filter_upwards [(Γ.toCROp e).vl_constSec (k := k) (hd := (Γ.pos m).le) (Γ.asymL e) (Γ.contDiff_asymL e) (Γ.smoothW_fn e hmono m) z,
      T.vl_equiv (k := k) (hd := (Γ.pos m).le) (lz), vl_mkN (k := k) (hd := (Γ.pos m).le) (Γ.smoothW_lam e b hmono m z)] with y a1 a2 a3
    have a3' : vl (lz) y = Γ.lamL e b z y := a3
    rw [a1, a2, a3']
    exact ((T.right y _).trans ((Γ.toCROp e).proj y _)).symm
  have e4 : T.equiv (k) (Γ.pos m).le (dOp (k) (Γ.pos m).le (matJ b (sumCS J₀)) (matE b Γ.Z) (Γ.hasEnds b).coef w + lz) =
      T.equiv (k) (Γ.pos m).le (dOp (k) (Γ.pos m).le (matJ b (sumCS J₀)) (matE b Γ.Z) (Γ.hasEnds b).coef w) + T.equiv (k) (Γ.pos m).le (lz) := map_add _ _ _
  refine e1.trans (Eq.trans ?_ e4.symm)
  rw [crTan_frame, e2 (Γ.hasEnds b).coef (Γ.matZ_toTFrame e b), e3]

/-- **The index of `(h, z) ↦ D (h + X_z)`** is `μ(Φ_{S_+}) - μ(Φ_{S_-}) + 2`; the operator has a finite-dimensional kernel and a closed image of finite
codimension.  Here `H^{ℓ+m+1,δ_m} ⊕ ℂ² → H^{ℓ+m,δ_m}`, for every `m`, and `A_± = -(i ⊕ J₀) ∂_t - (0 ⊕ S_±)` have no eigenvalue in `(-Δ, 0)`, `(0, Δ)`, `δ_m < Δ`. -/
theorem index (hmono : StrictMono δ) {Δ : ℝ} (hΔ : ∀ m, δ m < Δ) (hg : GapEnds (sumCS J₀) Δ (sumS Sm.1) (sumS Sp.1)) {Φm Φp : SpArc J₀}
    (hm : IsFundamental (jLoop J₀ Sm.1) Φm) (hp : IsFundamental (jLoop J₀ Sp.1) Φp) (ℓ m : ℕ) :
    HasFiniteIndex (Γ.full e hmono (ℓ + m) m).toLinearMap ∧ IsClosed ((Γ.full e hmono (ℓ + m) m).range : Set ((Γ.toCROp e).Tan (ℓ + m) (Γ.pos m).le)) ∧
      fredholmIndex (Γ.full e hmono (ℓ + m) m) = cz Φp - cz Φm + 2 := by
  let b := stdOrthonormalBasis ℝ (SumV F)
  let T := Γ.toTFrame e b
  let D := (Γ.hasEnds b).twoEnds hg Γ.pos hΔ
  let lam := constSc ℓ (Γ.pos 0).le hmono (Γ.lamL e b) (Γ.smoothW_lam e b hmono)
  have h4 : finrank ℝ (ℂ × ℂ) = finrank ℝ (kerLoops (sumCS J₀) D.Sp) + finrank ℝ (kerLoops (sumCS J₀) D.Sm) := by
    have h1 : finrank ℝ (kerLoops (sumCS J₀) D.Sp) = 2 := finrank_kerLoops_sum (SmLoop.nd_of_arc hp)
    have h2 : finrank ℝ (kerLoops (sumCS J₀) D.Sm) = 2 := finrank_kerLoops_sum (SmLoop.nd_of_arc hm)
    rw [h1, h2, Module.finrank_prod, Complex.finrank_real_complex]
  have h5 := (sum_index_constants D (Sm := Sm) (Sp := Sp) rfl rfl hm hp ℓ hmono () m h4 lam).2
  obtain ⟨s⟩ := (D.isScFredholm_constants ℓ hmono () lam).1
  have h6 := s.isFredholm m
  have key := index_aux ((T.equiv (ℓ + m + 1) (Γ.pos m).le).prodCongr (ContinuousLinearEquiv.refl ℝ (ℂ × ℂ))) (T.equiv (ℓ + m) (Γ.pos m).le)
    (T₂ := Γ.full e hmono (ℓ + m) m) (fun x => ?_) h6
  · exact ⟨key.1, key.2.1, key.2.2.trans h5⟩
  · exact Γ.full_equiv e b hmono (ℓ + m) m x.1 x.2

end EndFrame

end SFT.Fredholm
