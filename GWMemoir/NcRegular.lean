import GWMemoir.NcSmoothPts

/-!
# The regularizing clause of Proposition 4.7 at a nonconstant complex structure: the reduction

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102),
Theorem 4.17 and Proposition 4.18 (pp. 110–113), in the instance of `GWMemoir.NonconstSection`:
`sphere3`, `Q = ℝ⁴` with the non-integrable `J = jR4`, the centre `u ≡ 0`, `ex = +`, and the section
`f(η) = Γ(η, 0)⁻¹ ∂̄_J(η)` with block representative `ncBlock_F`.

## The memoir, paraphrased

Theorem 4.17: if `u` is of class `(m+3, δ_m)` and `∂̄_J(u)` is of class `(m+3, δ_{m+1})`, then
`u` is of class `(m+4, δ_{m+1})`.  Away from the nodes this is "the standard elliptic regularity
theory"; near the nodes it is Proposition 4.18.  `sphere3` has no nodes, so only the first part
is involved here.

## The frozen operator

For a point `v` of the section blocks on level `n` (the blocks of `η`, `t = η₂`) put

  `L_v ξ = ½ (R + P_{J(0)} R) ξ + ½ (M₁(T v) R ξ + M₂(T v) P R ξ)`

(`ncReg_L`), with the notation of `GWMemoir.NonconstBlock`.  It is linear in `ξ`, its coefficients
are the functions `g_{kk'}(T_i v)` of class `(3+n, δ_n)`, and

* `ncReg_FL_eq`: `F_n(v) = L_v v` (the section is its own frozen operator applied to itself);
* **`ncReg_isFormRep_L`**: on the blocks `v` of `η` and `w` of a continuous `ξ`, `L_v w` represents
  `y ↦ Γ(η(y), 0)⁻¹ ∂̄_{J(η(y))} ξ(y)`, the Cauchy–Riemann operator with the variable complex
  structure `J(η(y))`, frozen along `η`;
* `ncReg_toBase_L`: level `n` agrees with level `0` along the inclusions.

## The reduction

`NcRegFrozen` is the linear regularity statement: for `v, ξ` of class `(3+m, δ_m)` in
`H^{3,δ₀}_c(S², u*TQ)`, if the blocks of `L_v ξ` are of class `(3+m, δ_{m+1})` then `ξ` is of class
`(4+m, δ_{m+1})`.  It is elliptic regularity for the linear Cauchy–Riemann operator
`C(y) ∂̄_{J(y)}` whose coefficients `C(y) = Γ(η(y), 0)⁻¹`, `J(y) = J(η(y))` are only of class
`(3+m, δ_m)` (`H^{3+m} ⊂ C^{1+m}` in the disc charts); the memoir uses it as the standard elliptic
regularity theory.

* **`memoir_proposition_4_7_nonconst_full_of`**: `NcRegFrozen` gives `Prop_4_7 univ ncBlock_F`,
  in full memoir form.  The proof takes `ξ = v`: `f(v) = L_v v` is of class `(3+m, δ_{m+1})`.

`GWMemoir.NcRegularSmooth` proves `NcRegFrozen` at the smooth frozen points `v` (every `ξ`),
where the coefficients are smooth and `J(η(y))` can be nonconstant.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Frozen

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The frozen operator** `L_v ξ = ½ (R + P_{J(0)} R) ξ + ½ (M₁(T v) R ξ + M₂(T v) P R ξ)` on
level `n`: the Cauchy–Riemann operator `Γ(η, 0)⁻¹ ∂̄_{J(η)}` with the coefficients frozen along
the point `v` (the blocks of `η`). -/
def ncReg_L (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  linOpL sphere3_chartsOnto G δ h0 hmono n (jR4.J 0) + (1 / 2 : ℝ) •
    ((ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M1 ncBlock_M1_zero (pr4 2)
        n v).comp (rOpL sphere3_chartsOnto G δ h0 hmono n) +
      (ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M2 ncBlock_M2_zero
        (pr4 2) n v).comp ((ncBlock_twL δ h0 hmono n).comp (rOpL sphere3_chartsOnto G δ h0 hmono n)))

/-- **The section is its own frozen operator applied to itself**: `F_n(v) = L_v v`. -/
theorem ncReg_FL_eq (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    ncBlock_FL G δ h0 hmono n v = ncReg_L G δ h0 hmono n v v := rfl

/-- **Level `n` of `L` agrees with level `0` along the inclusions**, in both arguments. -/
theorem ncReg_toBase_L (n : ℕ) (v w : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (ncReg_L G δ h0 hmono n v w) =
      ncReg_L G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v)
        ((blocks A δ h0 hmono).toBase n w) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  simp only [ncReg_L, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, map_add, map_smul]
  rw [toBase_linOpL sphere3_chartsOnto G δ h0 hmono hnn, ← ncBlock_linOpL_zero,
    ncBlock_toBase_mulFormL _ _ _ _ _ _ _ _ hnn, ncBlock_toBase_mulFormL _ _ _ _ _ _ _ _ hnn,
    toBase_rOpL sphere3_chartsOnto G δ h0 hmono hnn, ← ncBlock_rOpL_zero, ncBlock_toBase_twL,
    toBase_rOpL sphere3_chartsOnto G δ h0 hmono hnn, ← ncBlock_rOpL_zero]

/-- The decomposition of the frozen Cauchy–Riemann form (`Γ(0, 0)⁻¹ = 1`):
`Γ(η, 0)⁻¹ ∂̄_{J(η)} ξ = ½ (dξ + J(0) dξ j) + ½ (M₁(η₂) dξ + M₂(η₂) dξ j)`. -/
theorem ncReg_form_eq (η ξ : Section Euc4 sphere3) :
    (fun y => ncGinv (η y 2) ∘L dbarVar (ncJv η) ξ y) =
      projF (jR4.J 0) (dForm ξ) + (1 / 2 : ℝ) •
        ((fun y => (ncBlock_M1 (pr4 2 (η y))).comp (dForm ξ y)) +
          fun y => (ncBlock_M2 (pr4 2 (η y))).comp
            (twist (ContinuousLinearMap.id ℝ Euc4) (dForm ξ) y)) := by
  funext y
  ext w : 1
  rw [jR4_J_zero]
  simp only [dbarVar, ncJv, projF, twist, ncBlock_M1, ncBlock_M2, ncGinv_zero,
    jR4_J_apply, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, sub_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, PiLp.proj_apply]
  module

/-- **`L_v w` represents the frozen Cauchy–Riemann form**: if `v` represents `η` and `w`
represents a continuous `ξ`, then `L_v w` represents `y ↦ Γ(η(y), 0)⁻¹ ∂̄_{J(η(y))} ξ(y)`.  No
regularity of `η` beyond `IsRep` is used. -/
theorem ncReg_isFormRep_L {η ξ : Section Euc4 sphere3}
    (hc : IsContSection (fun _ : sphere3.S => (0 : Euc4)) ξ) {v w : (blocks A δ h0 hmono) 0}
    (hv : IsRep η v) (hw : IsRep ξ w) :
    IsFormRep (fun y => ncGinv (η y 2) ∘L dbarVar (ncJv η) ξ y)
      (ncReg_L G δ h0 hmono 0 v w) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  have h1 := isFormRep_linOp rfl sphere3_chartsOnto (fun _ => rfl) G hc hw (jR4.J 0)
  have hR := isFormRep_rOp rfl sphere3_chartsOnto (fun _ => rfl) G hc hw
  have hW := P_rep sphere3_chartsOnto (fun _ => rfl) hnn (ContinuousLinearMap.id ℝ Euc4)
    (fun _ _ => contDiff_aP sphere3_chartsOnto _ _ _ _ _ _ _)
    (fun _ _ => tsupport_aP _ _ _ _ _ _ _) hR
  have hN1 := ncBlock_isFormRep_mulForm sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M1
    ncBlock_M1_zero (pr4 2) hnn (fun _ => rfl) hv hR
  have hN2 := ncBlock_isFormRep_mulForm sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M2
    ncBlock_M2_zero (pr4 2) hnn (fun _ => rfl) hv hW
  have h := h1.add ((hN1.add hN2).smul (1 / 2 : ℝ))
  rw [← ncReg_form_eq] at h
  have e : ncReg_L G δ h0 hmono 0 v w =
      linOp sphere3_chartsOnto G δ h0 hmono (jR4.J 0) w + (1 / 2 : ℝ) •
        (ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M1 ncBlock_M1_zero
            (pr4 2) 0 v (rOp sphere3_chartsOnto G δ h0 hmono w) +
          ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M2 ncBlock_M2_zero
            (pr4 2) 0 v (ncBlock_twL δ h0 hmono 0 (rOp sphere3_chartsOnto G δ h0 hmono w))) := by
    simp only [ncReg_L, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply]
    rw [ncBlock_linOpL_zero, ncBlock_rOpL_zero]
  rw [e]
  exact h

/-- At `η = ξ` the frozen form is the section: `Γ(η, 0)⁻¹ ∂̄_{J(η)} η = f(η)`. -/
theorem ncReg_form_self (η : Section Euc4 sphere3) :
    (fun y => ncGinv (η y 2) ∘L dbarVar (ncJv η) η y) = ncF η := by
  funext y
  rw [ncF_apply]
  rfl

/-! ## The linear regularity statement and the reduction -/

/-- **Regularity of the frozen operator at one point** `v` of level `m`: for every `ξ` of class
`(3+m, δ_m)` in `H^{3,δ₀}_c(S², u*TQ)`, if the blocks of `L_v ξ` are of class `(3+m, δ_{m+1})`
then `ξ` is of class `(4+m, δ_{m+1})`. -/
def NcRegFrozenAt (m : ℕ) (v : (secSc A δ h0 hmono) m) : Prop :=
  ∀ ξ : (secSc A δ h0 hmono) m,
    (fibreBlocks A δ h0 hmono).toBase m (ncReg_L G δ h0 hmono m v.1 ξ.1) ∈
        range ((fibreBlocks A δ h0 hmono).toBase (m + 1)) →
      (secSc A δ h0 hmono).toBase m ξ ∈ range ((secSc A δ h0 hmono).toBase (m + 1))

/-- **Regularity of the frozen Cauchy–Riemann operator** (the standard elliptic regularity of the
memoir's Theorem 4.17, for the linear operator `C(y) ∂̄_{J(y)}`, `C(y) = Γ(η(y), 0)⁻¹`,
`J(y) = J(η(y))`, whose coefficients are of class `(3+m, δ_m)`): `NcRegFrozenAt m v` for every
level `m` and every `v` of class `(3+m, δ_m)`. -/
def NcRegFrozen : Prop := ∀ (m : ℕ) (v : (secSc A δ h0 hmono) m), NcRegFrozenAt G δ h0 hmono m v

/-- **The regularizing clause from `NcRegFrozen`**: `x` of class `(3+m, δ_m)` with `f(x)` of class
`(3+m, δ_{m+1})` is of class `(4+m, δ_{m+1})`. -/
theorem ncReg_regularizing_of {m : ℕ} {x : (secSc A δ h0 hmono) m}
    (h : NcRegFrozenAt G δ h0 hmono m x)
    (hfx : ncBlock_F G δ h0 hmono ((secSc A δ h0 hmono).toBase m x) ∈
      range ((fibSc jR4 A δ h0 hmono).toBase (m + 1))) :
    (secSc A δ h0 hmono).toBase m x ∈ range ((secSc A δ h0 hmono).toBase (m + 1)) := by
  refine h x ?_
  obtain ⟨y, hy⟩ := hfx
  refine ⟨y.1, ?_⟩
  rw [← ncBlock_toBase_Fn] at hy
  have hy1 := congrArg Subtype.val hy
  rw [fibSc_coe_toBase, fibSc_coe_toBase] at hy1
  exact hy1

/-- **Memoir Proposition 4.7, p. 102, in full memoir form, from `NcRegFrozen`**: the section
`f = Γ⁻¹ ∂̄_J` at the nonconstant `J = jR4` is sc-smooth and regularizing. -/
theorem memoir_proposition_4_7_nonconst_full_of (h : NcRegFrozen G δ h0 hmono) :
    Prop_4_7 univ (ncBlock_F G δ h0 hmono) :=
  ⟨ncFull_isScSmooth G δ h0 hmono, fun m x _ hfx => ncReg_regularizing_of G δ h0 hmono (h m x) hfx⟩

end Frozen

end GWMemoir
