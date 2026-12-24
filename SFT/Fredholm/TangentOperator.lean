import SFT.Fredholm.EndLimit
import SFT.Fredholm.FrameTransfer
import SFT.Fredholm.OrbitCylinderIndex

/-!
# Cauchy–Riemann operators on the sections of a bundle over the cylinder

Let `P(x)`, `x ∈ ℝ × S¹`, be projections of `ℝ^κ`; the images `P(x) ℝ^κ` form a bundle over the cylinder.  For matrices `j(x)`, `c(x)` consider

  `D h = P (∂_s h + j ∂_t h + c h)`,   `h(x) ∈ P(x) ℝ^κ`.

For a map `u : ℝ × S¹ → ℝ × Q ⊂ ℝ × ℝ^ι` the linearized Cauchy–Riemann operator has this form (`SFT.Fredholm.LinearizedMap`), and the bundle is `u^* T(ℝ × Q)`
(Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §6.3 and §18.3).

* `Tan P k` is the space of the sections of class `H^{k,δ}`; `crTan`: the operator `H^{k+1,δ} → H^{k,δ}` on these; **`crTan_smooth`**: on smooth sections it is
  given by the formula above.
* `TFrame`: a frame `G(x) : ℝ^ν → P(x) ℝ^κ` with `j G = G J₀`, `J₀` constant.  **`crTan_frame`**: `D (G w) = G (∂_s w + J₀ ∂_t w + Z w)` with
  `Z = L (∂_s G + j ∂_t G + c G)`, `L` the inverse of `G`.
* `constSec`: `C → H^{k,δ}`, `z ↦ D X_z`, for a finite-dimensional space `C` of sections `X_z` which need not decay, but for which `D X_z` does.
* `CROp.full`: the operator `(h, z) ↦ D h + D X_z`; its index is computed in `SFT.Fredholm.FrameIndex`.

The passage to a frame is standard; the formulation is ours.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.Neck GWMemoir.NeckNeg SFT.Orbit SFT.Filler

noncomputable section

namespace SFT.Fredholm

variable {κ ν ν' : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν'] {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-! ### Multiplication by matrices of functions -/

/-- The entries of `A` are bounded with all derivatives, and `1`-periodic in `t`. -/
def IsCoefL (A : ℝ × ℝ → (ν → ℝ) →L[ℝ] (κ → ℝ)) : Prop := ∀ j i, IsCoef fun x => A x (Pi.single i 1) j

theorem clm_apply_sum (A : (ν → ℝ) →L[ℝ] (κ → ℝ)) (v : ν → ℝ) (j : κ) : A v j = ∑ i, A (Pi.single i 1) j * v i := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (v i) : ν → ℝ) = v i • Pi.single i 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

variable (k hd) in
/-- The multiplication by `A(x)`. -/
def mulL (A : ℝ × ℝ → (ν → ℝ) →L[ℝ] (κ → ℝ)) (hA : IsCoefL A) : (ν → H k hd) →L[ℝ] (κ → H k hd) :=
  ContinuousLinearMap.pi fun j => ∑ i, (mulF k hd _ (hA j i)).comp (ContinuousLinearMap.proj i)

theorem vl_mulL {A : ℝ × ℝ → (ν → ℝ) →L[ℝ] (κ → ℝ)} (hA : IsCoefL A) (u : ν → H k hd) : ∀ᵐ y ∂cyl, vl (mulL k hd A hA u) y = A y (vl u y) := by
  have h1 : ∀ j, ∀ᵐ y ∂cyl, vl (mulL k hd A hA u) y j = A y (vl u y) j := fun j => by
    have h2 : mulL k hd A hA u j = ∑ i, mulF k hd _ (hA j i) (u i) := by simp [mulL]
    simp only [vl, h2, map_sum]
    filter_upwards [coeFn_sumLp Finset.univ fun i => valCLM k hd (mulF k hd _ (hA j i) (u i)), ae_all_iff.2 fun i => val_mulF (hA j i) (u i)] with y e2 e3
    rw [clm_apply_sum]
    exact Eq.trans e2 (Finset.sum_congr rfl fun i _ => e3 i)
  filter_upwards [ae_all_iff.2 h1] with y e using funext e

variable (k hd κ) in
/-- `∂_s`. -/
def dsN : (κ → H (k + 1) hd) →L[ℝ] (κ → H k hd) := ContinuousLinearMap.pi fun i => (dsH k hd).comp (ContinuousLinearMap.proj i)

variable (k hd κ) in
/-- `∂_t`. -/
def dtN : (κ → H (k + 1) hd) →L[ℝ] (κ → H k hd) := ContinuousLinearMap.pi fun i => (dtH k hd).comp (ContinuousLinearMap.proj i)

variable (k hd κ) in
/-- The inclusion. -/
def loN : (κ → H (k + 1) hd) →L[ℝ] (κ → H k hd) := ContinuousLinearMap.pi fun i => (lowH k hd).comp (ContinuousLinearMap.proj i)

theorem vl_loN (u : κ → H (k + 1) hd) : vl (loN κ k hd u) = vl u := rfl

theorem isCoefL_fderiv {A : ℝ × ℝ → (ν → ℝ) →L[ℝ] (κ → ℝ)} (hA : IsCoefL A) (hs : ContDiff ℝ ∞ A) :
    IsCoefL (fun x => fderiv ℝ A x (1, 0)) ∧ IsCoefL fun x => fderiv ℝ A x (0, 1) := by
  have h : ∀ j i x (v : ℝ × ℝ), fderiv ℝ (fun x => A x (Pi.single i 1) j) x v = fderiv ℝ A x v (Pi.single i 1) j := fun j i x v => by
    have h1 := ((hs.differentiable (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i (1 : ℝ) : ν → ℝ) x))
    have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) j).hasFDerivAt.comp x h1
    have h3 : HasFDerivAt (fun x => A x (Pi.single i 1) j) _ x := h2
    rw [h3.fderiv]; simp
  exact ⟨fun j i => (funext fun x => h j i x (1, 0) : Ds (fun x => A x (Pi.single i 1) j) = _) ▸ (hA j i).ds,
    fun j i => (funext fun x => h j i x (0, 1) : Dt (fun x => A x (Pi.single i 1) j) = _) ▸ (hA j i).dt⟩

theorem vl_dsN_mulL {A : ℝ × ℝ → (ν → ℝ) →L[ℝ] (κ → ℝ)} (hA : IsCoefL A) (hs : ContDiff ℝ ∞ A) (u : ν → H (k + 1) hd) :
    ∀ᵐ y ∂cyl, vl (dsN κ k hd (mulL (k + 1) hd A hA u)) y = A y (vl (dsN ν k hd u) y) + fderiv ℝ A y (1, 0) (vl u y) := by
  have e : dsN κ k hd (mulL (k + 1) hd A hA u) = mulL k hd A hA (dsN ν k hd u) + mulL k hd _ (isCoefL_fderiv hA hs).1 (loN ν k hd u) := by
    funext j
    have h2 : mulL (k + 1) hd A hA u j = ∑ i, mulF (k + 1) hd _ (hA j i) (u i) := by simp [mulL]
    change dsH k hd (mulL (k + 1) hd A hA u j) = _
    rw [h2, map_sum]
    simp only [dsH_mulF, Finset.sum_add_distrib]
    have h3 : ∀ i, Ds (fun x => A x (Pi.single i 1) j) = fun x => fderiv ℝ A x (1, 0) (Pi.single i 1) j := fun i => funext fun x => by
      have h1 := ((hs.differentiable (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i (1 : ℝ) : ν → ℝ) x))
      have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) j).hasFDerivAt.comp x h1
      have h3 : HasFDerivAt (fun x => A x (Pi.single i 1) j) _ x := h2
      rw [Ds, h3.fderiv]; simp
    simp only [h3]
    simp [mulL, dsN, loN]
  rw [e]
  filter_upwards [vl_add (mulL k hd A hA (dsN ν k hd u)) (mulL k hd _ (isCoefL_fderiv hA hs).1 (loN ν k hd u)), vl_mulL hA (dsN ν k hd u),
    vl_mulL (isCoefL_fderiv hA hs).1 (loN ν k hd u)] with y e1 e2 e3
  rw [e1, e2, e3]; rfl

theorem vl_dtN_mulL {A : ℝ × ℝ → (ν → ℝ) →L[ℝ] (κ → ℝ)} (hA : IsCoefL A) (hs : ContDiff ℝ ∞ A) (u : ν → H (k + 1) hd) :
    ∀ᵐ y ∂cyl, vl (dtN κ k hd (mulL (k + 1) hd A hA u)) y = A y (vl (dtN ν k hd u) y) + fderiv ℝ A y (0, 1) (vl u y) := by
  have e : dtN κ k hd (mulL (k + 1) hd A hA u) = mulL k hd A hA (dtN ν k hd u) + mulL k hd _ (isCoefL_fderiv hA hs).2 (loN ν k hd u) := by
    funext j
    have h2 : mulL (k + 1) hd A hA u j = ∑ i, mulF (k + 1) hd _ (hA j i) (u i) := by simp [mulL]
    change dtH k hd (mulL (k + 1) hd A hA u j) = _
    rw [h2, map_sum]
    simp only [dtH_mulF, Finset.sum_add_distrib]
    have h3 : ∀ i, Dt (fun x => A x (Pi.single i 1) j) = fun x => fderiv ℝ A x (0, 1) (Pi.single i 1) j := fun i => funext fun x => by
      have h1 := ((hs.differentiable (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i (1 : ℝ) : ν → ℝ) x))
      have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) j).hasFDerivAt.comp x h1
      have h3 : HasFDerivAt (fun x => A x (Pi.single i 1) j) _ x := h2
      rw [Dt, h3.fderiv]; simp
    simp only [h3]
    simp [mulL, dtN, loN]
  rw [e]
  filter_upwards [vl_add (mulL k hd A hA (dtN ν k hd u)) (mulL k hd _ (isCoefL_fderiv hA hs).2 (loN ν k hd u)), vl_mulL hA (dtN ν k hd u),
    vl_mulL (isCoefL_fderiv hA hs).2 (loN ν k hd u)] with y e1 e2 e3
  rw [e1, e2, e3]; rfl

/-! ### The operator -/

/-- **The data of the operator**: projections `P(x)`, and `j(x)`, `c(x)`. -/
structure CROp (κ : Type) [Fintype κ] [DecidableEq κ] where
  /-- the projection on the fibre -/
  P : ℝ × ℝ → (κ → ℝ) →L[ℝ] (κ → ℝ)
  /-- the complex structure -/
  j : ℝ × ℝ → (κ → ℝ) →L[ℝ] (κ → ℝ)
  /-- the term of order zero -/
  c : ℝ × ℝ → (κ → ℝ) →L[ℝ] (κ → ℝ)
  coef_P : IsCoefL P
  coef_j : IsCoefL j
  coef_c : IsCoefL c
  proj : ∀ x v, P x (P x v) = P x v

namespace CROp

variable (T : CROp κ)

/-- **`D f = P (∂_s f + j ∂_t f + c f)`** for a function `f`. -/
def fn (f : ℝ × ℝ → κ → ℝ) (x : ℝ × ℝ) : κ → ℝ := T.P x (fderiv ℝ f x (1, 0) + T.j x (fderiv ℝ f x (0, 1)) + T.c x (f x))

variable (k hd) in
/-- `D : H^{k+1,δ} → H^{k,δ}`. -/
def op : (κ → H (k + 1) hd) →L[ℝ] (κ → H k hd) :=
  (mulL k hd T.P T.coef_P).comp (dsN κ k hd + (mulL k hd T.j T.coef_j).comp (dtN κ k hd) + (mulL k hd T.c T.coef_c).comp (loN κ k hd))

theorem vl_op (u : κ → H (k + 1) hd) : ∀ᵐ y ∂cyl, vl (T.op k hd u) y = T.P y (vl (dsN κ k hd u) y + T.j y (vl (dtN κ k hd u) y) + T.c y (vl u y)) := by
  set a := dsN κ k hd u
  set b := mulL k hd T.j T.coef_j (dtN κ k hd u)
  set c := mulL k hd T.c T.coef_c (loN κ k hd u)
  have e : T.op k hd u = mulL k hd T.P T.coef_P (a + b + c) := rfl
  rw [e]
  filter_upwards [vl_mulL T.coef_P (a + b + c), vl_add (a + b) c, vl_add a b, vl_mulL T.coef_j (dtN κ k hd u), vl_mulL T.coef_c (loN κ k hd u)] with y e1 e2 e3 e4 e5
  rw [e1, e2, e3, e4, e5]; rfl

variable (k hd) in
/-- **The sections of class `H^{k,δ}`**: `h(x) ∈ P(x) ℝ^κ`. -/
def Tan : Submodule ℝ (κ → H k hd) := LinearMap.ker (mulL k hd T.P T.coef_P - ContinuousLinearMap.id ℝ (κ → H k hd)).toLinearMap

theorem mem_Tan {u : κ → H k hd} : u ∈ T.Tan k hd ↔ ∀ᵐ y ∂cyl, T.P y (vl u y) = vl u y := by
  have h1 : u ∈ T.Tan k hd ↔ mulL k hd T.P T.coef_P u = u := by
    rw [Tan, LinearMap.mem_ker]; exact sub_eq_zero
  rw [h1]
  constructor
  · intro h
    filter_upwards [vl_mulL T.coef_P u] with y e
    rw [← e, h]
  · intro h
    refine vl_ext ?_
    filter_upwards [vl_mulL T.coef_P u, h] with y e e'
    rw [e, e']

theorem isClosed_Tan : IsClosed (T.Tan k hd : Set (κ → H k hd)) := (mulL k hd T.P T.coef_P - ContinuousLinearMap.id ℝ (κ → H k hd)).isClosed_ker

instance : CompleteSpace (T.Tan k hd) := T.isClosed_Tan.completeSpace_coe

theorem mem_of_proj {u : κ → H k hd} {f : ℝ × ℝ → κ → ℝ} (h : ∀ᵐ y ∂cyl, vl u y = T.P y (f y)) : u ∈ T.Tan k hd := T.mem_Tan.2 (by
  filter_upwards [h] with y e; rw [e, T.proj])

variable (k hd) in
/-- **The operator on sections**, `D : H^{k+1,δ}(P) → H^{k,δ}(P)`. -/
def crTan : T.Tan (k + 1) hd →L[ℝ] T.Tan k hd :=
  ((T.op k hd).comp (T.Tan (k + 1) hd).subtypeL).codRestrict (T.Tan k hd) fun _u => T.mem_of_proj (T.vl_op _)

theorem coe_crTan (u : T.Tan (k + 1) hd) : (T.crTan k hd u : κ → H k hd) = T.op k hd u := rfl

end CROp

/-! ### Smooth functions as elements of the spaces -/

variable (k hd) in
/-- A function whose components are in `SmoothW` as an element of `H^{k,δ}`. -/
def mkN (f : ℝ × ℝ → κ → ℝ) (hf : ∀ i, SmoothW d fun x => f x i) : κ → H k hd := fun i => mkH k hd (hf i)

theorem vl_mkN {f : ℝ × ℝ → κ → ℝ} (hf : ∀ i, SmoothW d fun x => f x i) : ∀ᵐ y ∂cyl, vl (mkN k hd f hf) y = f y := by
  filter_upwards [ae_all_iff.2 fun i => val_mkH (k := k) (hδ := hd) (hf i)] with y e using funext e

theorem fderiv_apply_comp {f : ℝ × ℝ → κ → ℝ} (hf : ∀ i, SmoothW d fun x => f x i) (x v : ℝ × ℝ) (i : κ) : fderiv ℝ (fun x => f x i) x v = fderiv ℝ f x v i := by
  have h : DifferentiableAt ℝ f x := differentiableAt_pi.2 fun i => (hf i).smPer.1.differentiable (by simp) x
  have h2 : HasFDerivAt (fun x => f x i) _ x := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i).hasFDerivAt.comp x h.hasFDerivAt
  rw [h2.fderiv]; rfl

theorem vl_ds_mkN {f : ℝ × ℝ → κ → ℝ} (hf : ∀ i, SmoothW d fun x => f x i) : ∀ᵐ y ∂cyl, vl (dsN κ k hd (mkN (k + 1) hd f hf)) y = fderiv ℝ f y (1, 0) := by
  have h : dsN κ k hd (mkN (k + 1) hd f hf) = fun i => mkH k hd (hf i).ds := funext fun i => dsH_mkH (hf i)
  rw [h]
  filter_upwards [ae_all_iff.2 fun i => val_mkH (k := k) (hδ := hd) (hf i).ds] with y e
  exact funext fun i => (e i).trans (fderiv_apply_comp hf y (1, 0) i)

theorem vl_dt_mkN {f : ℝ × ℝ → κ → ℝ} (hf : ∀ i, SmoothW d fun x => f x i) : ∀ᵐ y ∂cyl, vl (dtN κ k hd (mkN (k + 1) hd f hf)) y = fderiv ℝ f y (0, 1) := by
  have h : dtN κ k hd (mkN (k + 1) hd f hf) = fun i => mkH k hd (hf i).dt := funext fun i => dtH_mkH (hf i)
  rw [h]
  filter_upwards [ae_all_iff.2 fun i => val_mkH (k := k) (hδ := hd) (hf i).dt] with y e
  exact funext fun i => (e i).trans (fderiv_apply_comp hf y (0, 1) i)

/-- **On smooth sections the operator is `P (∂_s f + j ∂_t f + c f)`.** -/
theorem CROp.crTan_smooth (T : CROp κ) {f : ℝ × ℝ → κ → ℝ} (hf : ∀ i, SmoothW d fun x => f x i) (hP : mkN (k + 1) hd f hf ∈ T.Tan (k + 1) hd) :
    ∀ᵐ y ∂cyl, vl (T.crTan k hd ⟨mkN (k + 1) hd f hf, hP⟩ : κ → H k hd) y = T.fn f y := by
  rw [T.coe_crTan]
  filter_upwards [T.vl_op (k := k) (hd := hd) (mkN (k + 1) hd f hf), vl_ds_mkN (k := k) (hd := hd) hf, vl_dt_mkN (k := k) (hd := hd) hf, vl_mkN (k := k + 1) (hd := hd) hf] with y e1 e2 e3 e4
  rw [e1, e2, e3, e4]; rfl

/-! ### Frames -/

/-- **A frame of the bundle** in which `j` is constant. -/
structure CROp.TFrame (T : CROp κ) (ν : Type) [Fintype ν] [DecidableEq ν] (J' : ν → ν → ℝ) where
  /-- the frame -/
  G : ℝ × ℝ → (ν → ℝ) →L[ℝ] (κ → ℝ)
  /-- its inverse on the bundle, zero on the kernel of `P` -/
  L : ℝ × ℝ → (κ → ℝ) →L[ℝ] (ν → ℝ)
  smooth_G : ContDiff ℝ ∞ G
  coef_G : IsCoefL G
  coef_L : IsCoefL L
  left : ∀ x v, L x (G x v) = v
  right : ∀ x v, G x (L x v) = T.P x v
  complex : ∀ x v, T.j x (G x v) = G x fun i => ∑ l, J' i l * v l
  /-- the term of order zero in the frame -/
  Z : ℝ × ℝ → (ν → ℝ) →L[ℝ] (ν → ℝ)
  coef_Z : IsCoefL Z
  Z_eq : ∀ x v, Z x v = L x (fderiv ℝ G x (1, 0) v + T.j x (fderiv ℝ G x (0, 1) v) + T.c x (G x v))

namespace CROp.TFrame

variable {T : CROp κ} {J' : ν → ν → ℝ} (Γ : T.TFrame ν J')

theorem P_G (x : ℝ × ℝ) (v : ν → ℝ) : T.P x (Γ.G x v) = Γ.G x v := by rw [← Γ.right, Γ.left]

theorem L_P (x : ℝ × ℝ) (v : κ → ℝ) : Γ.L x (T.P x v) = Γ.L x v := by rw [← Γ.right, Γ.left]

variable (k hd) in
/-- **`w ↦ G w`** is an isomorphism of `H^{k,δ}(ℝ × S¹, ℝ^ν)` onto the sections. -/
def equiv : (ν → H k hd) ≃L[ℝ] T.Tan k hd :=
  ContinuousLinearEquiv.equivOfInverse
    ((mulL k hd Γ.G Γ.coef_G).codRestrict (T.Tan k hd) fun w => T.mem_Tan.2 (by
      filter_upwards [vl_mulL Γ.coef_G w] with y e; rw [e, Γ.P_G]))
    ((mulL k hd Γ.L Γ.coef_L).comp (T.Tan k hd).subtypeL)
    (fun w => vl_ext (by
      filter_upwards [vl_mulL Γ.coef_L (mulL k hd Γ.G Γ.coef_G w), vl_mulL Γ.coef_G w] with y e1 e2
      exact e1.trans (by rw [e2, Γ.left])))
    (fun u => Subtype.ext (vl_ext (by
      filter_upwards [vl_mulL Γ.coef_G (mulL k hd Γ.L Γ.coef_L (u : κ → H k hd)), vl_mulL Γ.coef_L (u : κ → H k hd), T.mem_Tan.1 u.2] with y e1 e2 e3
      exact e1.trans (by rw [e2, Γ.right, e3]))))

theorem vl_equiv (w : ν → H k hd) : ∀ᵐ y ∂cyl, vl (Γ.equiv k hd w : κ → H k hd) y = Γ.G y (vl w y) := vl_mulL Γ.coef_G w

/-- The matrix of `Z`. -/
def matZ (i l : ν) (x : ℝ × ℝ) : ℝ := Γ.Z x (Pi.single l 1) i

end CROp.TFrame

section Fin

variable {N : ℕ} {T : CROp κ} {J' : Fin N → Fin N → ℝ} (Γ : T.TFrame (Fin N) J')

theorem isCoefMat_matZ : IsCoefMat Γ.matZ := fun i l => Γ.coef_Z i l

theorem vl_dOp {J' : Fin N → Fin N → ℝ} {Z : Fin N → Fin N → ℝ × ℝ → ℝ} (hZ : IsCoefMat Z) (w : Fin N → H (k + 1) hd) :
    ∀ᵐ y ∂cyl, vl (dOp k hd J' Z hZ w) y = vl (dsN (Fin N) k hd w) y + ((fun i => ∑ l, J' i l * vl (dtN (Fin N) k hd w) y l) + fun i => ∑ l, Z i l y * vl w y l) := by
  have h : ∀ i, ∀ᵐ y ∂cyl, vl (dOp k hd J' Z hZ w) y i =
      vl (dsN (Fin N) k hd w) y i + ((∑ l, J' i l * vl (dtN (Fin N) k hd w) y l) + ∑ l, Z i l y * vl w y l) := fun i => by
    let a : Fin N → H k hd := fun l => J' i l • dtH k hd (w l) + mulF k hd (Z i l) (hZ i l) (lowH k hd (w l))
    have e : dOp k hd J' Z hZ w i = dsH k hd (w i) + ∑ l, a l := by simp [dOp, tOp, a]
    have e0 : vl (dOp k hd J' Z hZ w) = fun y i => valCLM k hd (dOp k hd J' Z hZ w i) y := rfl
    simp only [e0, e]
    have h1 : ∀ l, ∀ᵐ y ∂cyl, valCLM k hd (a l) y = J' i l * valCLM k hd (dtH k hd (w l)) y + Z i l y * valCLM (k + 1) hd (w l) y := fun l => by
      filter_upwards [val_add_ae (J' i l • dtH k hd (w l)) (mulF k hd (Z i l) (hZ i l) (lowH k hd (w l))), val_smul_ae (J' i l) (dtH k hd (w l)),
        val_mulF (hZ i l) (lowH k hd (w l))] with y e1 e2 e3
      exact e1.trans (congrArg₂ (· + ·) e2 e3)
    have h2 := coeFn_sumLp Finset.univ fun l => valCLM k hd (a l)
    filter_upwards [val_add_ae (dsH k hd (w i)) (∑ l, a l), h2, ae_all_iff.2 h1] with y e1 e2 e3
    refine e1.trans (congrArg₂ (· + ·) rfl ?_)
    change valCLM k hd (∑ l, a l) y = _
    rw [map_sum, e2]
    simp only [e3, Finset.sum_add_distrib]; rfl
  filter_upwards [ae_all_iff.2 h] with y e using funext e

/-- **`D (G w) = G (∂_s w + J₀ ∂_t w + Z w)`.** -/
theorem crTan_frame (w : Fin N → H (k + 1) hd) :
    T.crTan k hd (Γ.equiv (k + 1) hd w) = Γ.equiv k hd (dOp k hd J' Γ.matZ (isCoefMat_matZ Γ) w) := by
  refine Subtype.ext (vl_ext ?_)
  rw [T.coe_crTan]
  filter_upwards [T.vl_op (k := k) (hd := hd) (Γ.equiv (k + 1) hd w), Γ.vl_equiv (dOp k hd J' Γ.matZ (isCoefMat_matZ Γ) w), vl_dOp (J' := J') (isCoefMat_matZ Γ) w,
    vl_dsN_mulL Γ.coef_G Γ.smooth_G w, vl_dtN_mulL Γ.coef_G Γ.smooth_G w, Γ.vl_equiv w] with y e1 e2 e3 e4 e5 e6
  have hZ : (fun i => ∑ l, Γ.matZ i l y * vl w y l) = Γ.Z y (vl w y) := funext fun i => (clm_apply_sum (Γ.Z y) (vl w y) i).symm
  have e4' : vl (dsN κ k hd (Γ.equiv (k + 1) hd w : κ → H (k + 1) hd)) y = _ := e4
  have e5' : vl (dtN κ k hd (Γ.equiv (k + 1) hd w : κ → H (k + 1) hd)) y = _ := e5
  rw [e1, e2, e3, e4', e5', e6, hZ, Γ.Z_eq]
  simp only [map_add, Γ.complex, Γ.P_G, Γ.right]
  abel

end Fin

/-! ### Finite-dimensional spaces of sections without decay -/

section Constants

variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

variable (k hd) in
/-- A linear family of smooth functions. -/
def constFn (f : C →ₗ[ℝ] (ℝ × ℝ → κ → ℝ)) (hf : ∀ z i, SmoothW d fun x => f z x i) : C →L[ℝ] (κ → H k hd) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => mkN k hd (f z) (hf z)
      map_add' := fun z z' => vl_ext (by
        filter_upwards [vl_mkN (k := k) (hd := hd) (hf (z + z')), vl_add (mkN k hd (f z) (hf z)) (mkN k hd (f z') (hf z')), vl_mkN (k := k) (hd := hd) (hf z),
          vl_mkN (k := k) (hd := hd) (hf z')] with y e1 e2 e3 e4
        rw [e1, e2, e3, e4, map_add]; rfl)
      map_smul' := fun r z => vl_ext (by
        filter_upwards [vl_mkN (k := k) (hd := hd) (hf (r • z)), vl_smul r (mkN k hd (f z) (hf z)), vl_mkN (k := k) (hd := hd) (hf z)] with y e1 e2 e3
        rw [RingHom.id_apply, e1, e2, e3, map_smul]; rfl) }

theorem constFn_apply (f : C →ₗ[ℝ] (ℝ × ℝ → κ → ℝ)) (hf : ∀ z i, SmoothW d fun x => f z x i) (z : C) : constFn k hd f hf z = mkN k hd (f z) (hf z) := rfl

/-- The same on the scales. -/
def constSc {N : ℕ} {δ : ℕ → ℝ} (ℓ : ℕ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (f : C →ₗ[ℝ] (ℝ × ℝ → Fin N → ℝ)) (hf : ∀ m z i, SmoothW (δ m) fun x => f z x i) :
    ScOperator (ScBanach.const C) (scDnN N ℓ δ h0 hmono) where
  lvl m := constFn (ℓ + m) (δ_nonneg δ h0 hmono m) f (hf m)
  incl_comm m z := funext fun i => H.ext_ae (by
    filter_upwards [val_mkH (k := ℓ + (m + 1)) (hδ := δ_nonneg δ h0 hmono (m + 1)) (hf (m + 1) z i), val_mkH (k := ℓ + m) (hδ := δ_nonneg δ h0 hmono m) (hf m z i)] with y e1 e2
    exact e1.trans e2.symm)

variable (T : CROp κ)

/-- `D` as a linear map on smooth functions, for a linear family. -/
def CROp.fnL (X : C →ₗ[ℝ] (ℝ × ℝ → κ → ℝ)) (hX : ∀ z, ContDiff ℝ ∞ (X z)) : C →ₗ[ℝ] (ℝ × ℝ → κ → ℝ) where
  toFun z := T.fn (X z)
  map_add' z z' := funext fun x => by
    have h : ∀ z, DifferentiableAt ℝ (X z) x := fun z => (hX z).differentiable (by simp) x
    simp only [CROp.fn, map_add, Pi.add_apply]
    rw [fderiv_add (h z) (h z')]
    simp only [_root_.add_apply, map_add]; abel
  map_smul' r z := funext fun x => by
    have h : ∀ z, DifferentiableAt ℝ (X z) x := fun z => (hX z).differentiable (by simp) x
    simp only [CROp.fn, map_smul, Pi.smul_apply, RingHom.id_apply]
    rw [fderiv_const_smul (h z)]
    simp only [_root_.smul_apply, map_smul, map_add, smul_add]

variable (k hd) in
/-- **`z ↦ D X_z`**, as sections of class `H^{k,δ}`. -/
def CROp.constSec (X : C →ₗ[ℝ] (ℝ × ℝ → κ → ℝ)) (hX : ∀ z, ContDiff ℝ ∞ (X z)) (hf : ∀ z i, SmoothW d fun x => T.fn (X z) x i) : C →L[ℝ] T.Tan k hd :=
  (constFn k hd (T.fnL X hX) hf).codRestrict (T.Tan k hd) fun z => T.mem_of_proj (by
    filter_upwards [vl_mkN (k := k) (hd := hd) (hf z)] with y e using e)

theorem CROp.vl_constSec (X : C →ₗ[ℝ] (ℝ × ℝ → κ → ℝ)) (hX : ∀ z, ContDiff ℝ ∞ (X z)) (hf : ∀ z i, SmoothW d fun x => T.fn (X z) x i) (z : C) :
    ∀ᵐ y ∂cyl, vl (T.constSec k hd X hX hf z : κ → H k hd) y = T.fn (X z) y := vl_mkN (k := k) (hd := hd) (hf z)

variable (k hd) in
/-- **The operator with the asymptotic constants**: `(h, z) ↦ D (h + X_z) = D h + D X_z`. -/
def CROp.full (X : C →ₗ[ℝ] (ℝ × ℝ → κ → ℝ)) (hX : ∀ z, ContDiff ℝ ∞ (X z)) (hf : ∀ z i, SmoothW d fun x => T.fn (X z) x i) :
    (T.Tan (k + 1) hd × C) →L[ℝ] T.Tan k hd := (T.crTan k hd).coprod (T.constSec k hd X hX hf)

end Constants

end SFT.Fredholm
