import GWMemoir.NcJBlock
import GWMemoir.NcFrozenReg

/-!
# The regularizing clause of Proposition 4.7 for the class `NcJData`, at the centre `u ≡ 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102)
and Theorem 4.17 (p. 110), for the almost complex structure `J(w) = Φ(λ w) J₀ Φ(λ w)⁻¹` of
`GWMemoir.NcJBase` on a finite-dimensional `E`.

The frozen operator `L_v ξ = ½ (R + P_{J₀} R) ξ + ½ (M₁(T v) R ξ + M₂(T v) P R ξ)` (`regL`)
satisfies `F_n(v) = L_v v` and represents `Γ(η, 0)⁻¹ ∂̄_{J(η)} ξ` (`isFormRep_regL`).  In a disc
chart a block `w` of `ξ` solves `C ∂_s w + b J₀ C ∂_t w = F` with `C = Γ(λ η)⁻¹`, whose entries
are `1 + H^{3+m}` functions with inverse `Γ(λ η)` of the same kind (`frBlockEq`, `frCoef_inv`);
the difference-quotient argument `ncFR_core` of `GWMemoir.NcFrozenRegCore`, which takes any
complex matrix `b J₀` and any such coefficient matrices, gives one more derivative
(`frDisc_up`).  The only facts about `J` used are `J₀² = -1`, `J₀ C(t) = C(t) J_t` and that the
coefficients are smooth functions of `t = λ η`.

* **`prop_4_7`**: Proposition 4.7 in full memoir form for `f` (sc-smooth and regularizing).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace NcJData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (D : NcJData E)

/-! ## 1. Matrix entries -/

lemma ncJ_Jc_id (k k' : Fin (Module.finrank ℝ E)) :
    Jc (ContinuousLinearMap.id ℝ E) k k' = if k = k' then 1 else 0 := by
  simp only [Jc, ContinuousLinearMap.id_apply, crd, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : k = k'
  · subst h; simp
  · simp [h, Ne.symm h]

lemma ncJ_Jc_sub (P Q : E →L[ℝ] E) (k k' : Fin (Module.finrank ℝ E)) :
    Jc (P - Q) k k' = Jc P k k' - Jc Q k k' := by
  simp [Jc]

lemma ncJ_Jc_comp (P Q : E →L[ℝ] E) (k k' : Fin (Module.finrank ℝ E)) :
    Jc (P ∘L Q) k k' = ∑ j, Jc P k j * Jc Q j k' := by
  rw [Jc, ContinuousLinearMap.comp_apply, ← sum_Jc]
  rfl

/-- `C⁻¹(t) - 1 = Γ(t) - 1`. -/
def MI (t : ℝ) : E →L[ℝ] E := D.gam t - ContinuousLinearMap.id ℝ E

lemma contDiff_MI : ContDiff ℝ ∞ D.MI := D.contDiff_gam.sub contDiff_const

lemma MI_zero : D.MI 0 = 0 := by rw [MI, gam_zero, sub_self]

lemma g_M1 (t : ℝ) (a l : Fin (Module.finrank ℝ E)) :
    (if a = l then (1:ℝ) else 0) + ncBlock_g D.M1 a l t = Jc (D.C t) a l := by
  rw [ncBlock_g, M1, ncJ_Jc_sub, C_zero, ncJ_Jc_id]; ring

lemma g_MI (t : ℝ) (a l : Fin (Module.finrank ℝ E)) :
    (if a = l then (1:ℝ) else 0) + ncBlock_g D.MI a l t = Jc (D.gam t) a l := by
  rw [ncBlock_g, MI, ncJ_Jc_sub, ncJ_Jc_id]; ring

/-- The coefficient of `P R` in `L_v`: `J(0) + M₂(t) = J(0) C(t)`. -/
lemma g_M2 (t : ℝ) (a l : Fin (Module.finrank ℝ E)) :
    ncBlock_g D.M2 a l t =
      ∑ j, Jc (D.J0) a j * Jc (D.C t) j l - Jc (D.J0) a l := by
  rw [ncBlock_g, M2, ncJ_Jc_sub, ← D.C_conj t, ncJ_Jc_comp, C_zero,
    ContinuousLinearMap.id_comp, Jt_zero]


section Frozen

variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)


/-- **The frozen operator** `L_v ξ = ½ (R + P_{J(0)} R) ξ + ½ (M₁(T v) R ξ + M₂(T v) P R ξ)` on
level `n`: the Cauchy–Riemann operator `Γ(η, 0)⁻¹ ∂̄_{J(η)}` with the coefficients frozen along
the point `v` (the blocks of `η`). -/
def regL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  linOpL sphere3_chartsOnto G δ h0 hmono n (D.J0) + (1 / 2 : ℝ) •
    ((ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono D.contDiff_M1 D.M1_zero D.lam
        n v).comp (rOpL sphere3_chartsOnto G δ h0 hmono n) +
      (ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono D.contDiff_M2 D.M2_zero D.lam n v).comp
          ((twL δ h0 hmono n).comp (rOpL sphere3_chartsOnto G δ h0 hmono n)))

/-- **The section is its own frozen operator applied to itself**: `F_n(v) = L_v v`. -/
theorem FL_eq_regL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    D.FL G δ h0 hmono n v = D.regL G δ h0 hmono n v v := rfl

/-- **Level `n` of `L` agrees with level `0` along the inclusions**, in both arguments. -/
theorem toBase_regL (n : ℕ) (v w : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (D.regL G δ h0 hmono n v w) =
      D.regL G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v)
        ((blocks A δ h0 hmono).toBase n w) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  simp only [regL, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, map_add, map_smul]
  rw [toBase_linOpL sphere3_chartsOnto G δ h0 hmono hnn, ← D.linOpL_zero,
    ncBlock_toBase_mulFormL _ _ _ _ _ _ _ _ hnn, ncBlock_toBase_mulFormL _ _ _ _ _ _ _ _ hnn,
    toBase_rOpL sphere3_chartsOnto G δ h0 hmono hnn, ← rOpL_zero, toBase_twL,
    toBase_rOpL sphere3_chartsOnto G δ h0 hmono hnn, ← rOpL_zero]

/-- The decomposition of the frozen Cauchy–Riemann form (`Γ(0, 0)⁻¹ = 1`):
`Γ(η, 0)⁻¹ ∂̄_{J(η)} ξ = ½ (dξ + J₀ dξ j) + ½ (M₁(λ η) dξ + M₂(λ η) dξ j)`. -/
theorem regForm_eq (η ξ : Section E sphere3) :
    (fun y => D.Cv η y ∘L dbarVar (D.Jv η) ξ y) =
      projF D.J0 (dForm ξ) + (1 / 2 : ℝ) •
        ((fun y => (D.M1 (D.lam (η y))).comp (dForm ξ y)) +
          fun y => (D.M2 (D.lam (η y))).comp
            (twist (ContinuousLinearMap.id ℝ E) (dForm ξ) y)) := by
  funext y
  ext w : 1
  simp only [dbarVar, Jv, Cv, acs_J, projF, twist, M1, M2, C_zero, Jt_zero,
    Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.id_apply, map_add, map_smul]
  module

/-- **`L_v w` represents the frozen Cauchy–Riemann form**: if `v` represents `η` and `w`
represents a continuous `ξ`, then `L_v w` represents `y ↦ Γ(η(y), 0)⁻¹ ∂̄_{J(η(y))} ξ(y)`.  No
regularity of `η` beyond `IsRep` is used. -/
theorem isFormRep_regL {η ξ : Section E sphere3}
    (hc : IsContSection (fun _ : sphere3.S => (0 : E)) ξ) {v w : (blocks A δ h0 hmono) 0}
    (hv : IsRep η v) (hw : IsRep ξ w) :
    IsFormRep (fun y => D.Cv η y ∘L dbarVar (D.Jv η) ξ y)
      (D.regL G δ h0 hmono 0 v w) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  have h1 := isFormRep_linOp rfl sphere3_chartsOnto (fun _ => rfl) G hc hw (D.J0)
  have hR := isFormRep_rOp rfl sphere3_chartsOnto (fun _ => rfl) G hc hw
  have hW := P_rep sphere3_chartsOnto (fun _ => rfl) hnn (ContinuousLinearMap.id ℝ E)
    (fun _ _ => contDiff_aP sphere3_chartsOnto _ _ _ _ _ _ _)
    (fun _ _ => tsupport_aP _ _ _ _ _ _ _) hR
  have hN1 := ncBlock_isFormRep_mulForm sphere3_chartsOnto G δ h0 hmono D.contDiff_M1 D.M1_zero
      D.lam hnn (fun _ => rfl) hv hR
  have hN2 := ncBlock_isFormRep_mulForm sphere3_chartsOnto G δ h0 hmono D.contDiff_M2 D.M2_zero
      D.lam hnn (fun _ => rfl) hv hW
  have h := h1.add ((hN1.add hN2).smul (1 / 2 : ℝ))
  rw [← D.regForm_eq] at h
  have e : D.regL G δ h0 hmono 0 v w =
      linOp sphere3_chartsOnto G δ h0 hmono (D.J0) w + (1 / 2 : ℝ) •
        (ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono D.contDiff_M1 D.M1_zero D.lam 0 v (rOp
            sphere3_chartsOnto G δ h0 hmono w) +
          ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono D.contDiff_M2 D.M2_zero D.lam 0 v (twL
              δ h0 hmono 0 (rOp sphere3_chartsOnto G δ h0 hmono w))) := by
    simp only [regL, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply]
    rw [D.linOpL_zero, rOpL_zero]
  rw [e]
  exact h

/-- At `η = ξ` the frozen form is the section: `Γ(η, 0)⁻¹ ∂̄_{J(η)} η = f(η)`. -/
theorem regForm_self (η : Section E sphere3) :
    (fun y => D.Cv η y ∘L dbarVar (D.Jv η) η y) = D.F η := by
  funext y
  rw [F_apply]
  rfl

/-! ## The linear regularity statement and the reduction -/

/-- **Regularity of the frozen operator at one point** `v` of level `m`: for every `ξ` of class
`(3+m, δ_m)` in `H^{3,δ₀}_c(S², u*TQ)`, if the blocks of `L_v ξ` are of class `(3+m, δ_{m+1})`
then `ξ` is of class `(4+m, δ_{m+1})`. -/
def RegFrozenAt (m : ℕ) (v : (secSc A δ h0 hmono) m) : Prop :=
  ∀ ξ : (secSc A δ h0 hmono) m,
    (fibreBlocks A δ h0 hmono).toBase m (D.regL G δ h0 hmono m v.1 ξ.1) ∈
        range ((fibreBlocks A δ h0 hmono).toBase (m + 1)) →
      (secSc A δ h0 hmono).toBase m ξ ∈ range ((secSc A δ h0 hmono).toBase (m + 1))

/-- **Regularity of the frozen Cauchy–Riemann operator** (the standard elliptic regularity of the
memoir's Theorem 4.17, for the linear operator `C(y) ∂̄_{J(y)}`, `C(y) = Γ(η(y), 0)⁻¹`,
`J(y) = J(η(y))`, whose coefficients are of class `(3+m, δ_m)`): `RegFrozenAt m v` for every
level `m` and every `v` of class `(3+m, δ_m)`. -/
def RegFrozen : Prop := ∀ (m : ℕ) (v : (secSc A δ h0 hmono) m), D.RegFrozenAt G δ h0 hmono m v

/-- **The regularizing clause from `RegFrozen`**: `x` of class `(3+m, δ_m)` with `f(x)` of class
`(3+m, δ_{m+1})` is of class `(4+m, δ_{m+1})`. -/
theorem regularizing_of {m : ℕ} {x : (secSc A δ h0 hmono) m}
    (h : D.RegFrozenAt G δ h0 hmono m x)
    (hfx : D.Fb G δ h0 hmono ((secSc A δ h0 hmono).toBase m x) ∈
      range ((fibSc D.acs A δ h0 hmono).toBase (m + 1))) :
    (secSc A δ h0 hmono).toBase m x ∈ range ((secSc A δ h0 hmono).toBase (m + 1)) := by
  refine h x ?_
  obtain ⟨y, hy⟩ := hfx
  refine ⟨y.1, ?_⟩
  rw [← D.toBase_Fn] at hy
  have hy1 := congrArg Subtype.val hy
  rw [fibSc_coe_toBase, fibSc_coe_toBase] at hy1
  exact hy1

/-- **Memoir Proposition 4.7, p. 102, in full memoir form, from `RegFrozen`**: the section
`f = Γ⁻¹ ∂̄_J` of the class `NcJData` is sc-smooth and regularizing. -/
theorem prop_4_7_of (h : D.RegFrozen G δ h0 hmono) :
    Prop_4_7 univ (D.Fb G δ h0 hmono) :=
  ⟨D.isScSmooth G δ h0 hmono, fun m x _ hfx => D.regularizing_of G δ h0 hmono (h m x) hfx⟩



/-! ## 2. The coefficients -/

/-- `C − 1 = Γ(η,0)⁻¹ − 1` in the disc `i`, entry `(a, l)`, read in `H^{(2+m)+1,0}`. -/
def frCoef (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E)) : H (2 + m + 1) (le_refl (0:ℝ)) :=
  inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono m) (by omega) (Neck.δ_nonneg δ h0 hmono m)
    (ncBlock_coefH sphere3_chartsOnto G δ h0 hmono D.contDiff_M1 D.M1_zero D.lam m v i a l)

/-- `C⁻¹ − 1 = Γ(η,0) − 1`, the same way. -/
def frCoefI (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E)) : H (2 + m + 1) (le_refl (0:ℝ)) :=
  inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono m) (by omega) (Neck.δ_nonneg δ h0 hmono m)
    (ncBlock_coefH sphere3_chartsOnto G δ h0 hmono D.contDiff_MI D.MI_zero D.lam m v i a l)

/-- The coordinate `t = T_i v` on level `m`. -/
abbrev frTv (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd) :
    H (3 + m) (Neck.δ_nonneg δ h0 hmono m) :=
  ncBlock_evalL sphere3_chartsOnto G δ h0 hmono m D.lam i v

lemma frCoef_val (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E)) : ∀ᵐ x ∂cyl,
    (if a = l then (1:ℝ) else 0) + H.val (D.frCoef G δ h0 hmono m v i a l) x =
      Jc (D.C (H.val (D.frTv G δ h0 hmono m v i) x)) a l := by
  filter_upwards [SobAlg.val_compH (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
    (contDiff_ncBlock_g D.contDiff_M1 a l) (ncBlock_g_zero D.M1_zero a l)
    (D.frTv G δ h0 hmono m v i)] with x hx
  rw [← D.g_M1]
  exact congrArg _ hx

lemma frCoefI_val (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E)) : ∀ᵐ x ∂cyl,
    (if a = l then (1:ℝ) else 0) + H.val (D.frCoefI G δ h0 hmono m v i a l) x =
      Jc (D.gam (H.val (D.frTv G δ h0 hmono m v i) x)) a l := by
  filter_upwards [SobAlg.val_compH (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
    (contDiff_ncBlock_g D.contDiff_MI a l) (ncBlock_g_zero D.MI_zero a l)
    (D.frTv G δ h0 hmono m v i)] with x hx
  rw [← D.g_MI]
  exact congrArg _ hx

theorem frCoef_inv (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a c : Fin (Module.finrank ℝ E)) : ∀ᵐ x ∂cyl,
    ∑ l, ((if a = l then (1:ℝ) else 0) + H.val (D.frCoef G δ h0 hmono m v i a l) x) *
      ((if l = c then (1:ℝ) else 0) + H.val (D.frCoefI G δ h0 hmono m v i l c) x) =
        if a = c then 1 else 0 := by
  filter_upwards [ae_all_iff.2 fun l => D.frCoef_val G δ h0 hmono m v i a l,
    ae_all_iff.2 fun l => D.frCoefI_val G δ h0 hmono m v i l c] with x h1 h2
  simp only [h1, h2]
  rw [← ncJ_Jc_comp, D.C_gam, ncJ_Jc_id]

theorem frCoef_inv' (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a c : Fin (Module.finrank ℝ E)) : ∀ᵐ x ∂cyl,
    ∑ l, ((if a = l then (1:ℝ) else 0) + H.val (D.frCoefI G δ h0 hmono m v i a l) x) *
      ((if l = c then (1:ℝ) else 0) + H.val (D.frCoef G δ h0 hmono m v i l c) x) =
        if a = c then 1 else 0 := by
  filter_upwards [ae_all_iff.2 fun l => D.frCoefI_val G δ h0 hmono m v i a l,
    ae_all_iff.2 fun l => D.frCoef_val G δ h0 hmono m v i l c] with x h1 h2
  simp only [h1, h2]
  rw [← ncJ_Jc_comp, D.gam_C, ncJ_Jc_id]

/-! ## 3. The terms of the equation -/

lemma ncFR_val_sum_ae {k : ℕ} {d : ℝ} {hd : 0 ≤ d} {ι : Type*} (s : Finset ι) (f : ι → H k hd) :
    (H.val (∑ j ∈ s, f j) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => ∑ j ∈ s, H.val (f j) x := by
  have e : H.val (∑ j ∈ s, f j) = ∑ j ∈ s, H.val (f j) := map_sum (valCLM k hd) _ _
  rw [e]
  filter_upwards [Lp.coeFn_fun_finsetSum s fun j => H.val (f j)] with x hx
  rw [hx]

variable {δ h0 hmono} in
/-- The projection term on the block `(i, 0, k)` for any `J₀`: `b χ ∑_l J₀_{kl} R_{i,1,l}`
(the case `J₀ = J(q)` is `val_fOp_i0k`). -/
lemma frVal_fOp_i0k (J₀ : E →L[ℝ] E) {i : Fin A.nd} {b : ℝ}
    (hb : ∀ p, jMat (X := sphere3) (A.center i) (sphere3.discPt (A.center i) (A.ε i) p)
      (EuclideanSpace.single 0 1) = b • EuclideanSpace.single 1 1)
    (y : (fibreBlocks A δ h0 hmono) 0) (k : Fin (Module.finrank ℝ E)) :
    H.val ((fOp δ h0 hmono (fun _ _ => idCC) (aPI A J₀)
      (fun _ _ => contDiff_aP sphere3_chartsOnto J₀ _ _ _ _ _ _)
      (fun _ _ => tsupport_aP J₀ _ _ _ _ _ _) (srcP A) 0 y).1 (i, 0, k)) =
      ∑ l, (b * Jc J₀ k l) • idCC.compMul chiP (H.val (y.1 (i, 1, l))) := by
  refine (val_fOp ..).trans ?_
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have e0 : ∀ l, aPI A J₀ (i, 0, k) (0, l) = fun _ => (0 : ℝ) := fun l => by
    funext p; simp [aPI, aP, hb p]
  have e1 : ∀ l, aPI A J₀ (i, 0, k) (1, l) = fun p => (b * Jc J₀ k l) * chiP p :=
    fun l => by funext p; simp [aPI, aP, hb p]; ring
  simp only [e0, e1, compMul_zero_fun, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [compMul_const_mul contDiff_chiP.continuous tsupport_chiP]
  rfl

/-- `Z_{i,d,l}` on the level-`m` blocks, read in `H^{(2+m)+1,0}`. -/
def frZ (m : ℕ) (ξ : (blocks A δ h0 hmono) m) (i : Fin A.nd) (d : Fin 2)
    (l : Fin (Module.finrank ℝ E)) : H (2 + m + 1) (le_refl (0:ℝ)) :=
  ∑ j, (G.D i j).op (2 + m + 1) (le_refl 0) (G.hcZ sphere3_chartsOnto d i j)
    (G.hsZ sphere3_chartsOnto d i j) (le_refl 0) (incT δ h0 hmono m (ξ.1 (j, l)))

lemma frVal_Z (m : ℕ) (ξ : (blocks A δ h0 hmono) m) (i : Fin A.nd) (d : Fin 2)
    (l : Fin (Module.finrank ℝ E)) :
    H.val (frZ G δ h0 hmono m ξ i d l) = ∑ j, (G.D i j).compMul
      (coefZ d (G.ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j)) (H.val (ξ.1 (j, l))) := by
  rw [frZ]
  refine (map_sum (valCLM (2 + m + 1) (le_refl 0)) _ _).trans
    (Finset.sum_congr rfl fun j _ => ?_)
  exact ChartChange.val_op (G.hcZ sphere3_chartsOnto d i j) (G.hsZ sphere3_chartsOnto d i j)
    (le_refl 0) _

/-- Multiplication by the entry `C_{al} = δ_{al} + (C - 1)_{al}` on `H^{(2+m)+1,0}`. -/
def frMulC (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E)) :
    H (2 + m + 1) (le_refl (0:ℝ)) →L[ℝ] H (2 + m + 1) (le_refl (0:ℝ)) :=
  (if a = l then (1:ℝ) else 0) • ContinuousLinearMap.id ℝ _ +
    ncFR_mulL (by omega) (by omega) le_rfl (D.frCoef G δ h0 hmono m v i a l)

lemma frVal_mulC (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E)) (u : H (2 + m + 1) (le_refl (0:ℝ))) :
    (H.val (D.frMulC G δ h0 hmono m v i a l u) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ((if a = l then (1:ℝ) else 0) + H.val (D.frCoef G δ h0 hmono m v i a l) x) * H.val u x := by
  have e : D.frMulC G δ h0 hmono m v i a l u = (if a = l then (1:ℝ) else 0) • u +
      ncFR_mulL (by omega) (by omega) le_rfl (D.frCoef G δ h0 hmono m v i a l) u := rfl
  rw [e]
  filter_upwards [val_add_ae ((if a = l then (1:ℝ) else 0) • u)
      (ncFR_mulL (by omega) (by omega) le_rfl (D.frCoef G δ h0 hmono m v i a l) u),
    val_smul_ae (if a = l then (1:ℝ) else 0) u,
    ncFR_val_mulL (by omega) (by omega) le_rfl (D.frCoef G δ h0 hmono m v i a l) u]
    with x h1 h2 h3
  rw [h1, h2, h3, smul_eq_mul]; ring

/-- `(∂_t χ) w_l + χ Z_{i,1,l}` in `H^{(2+m)+1,0}`. -/
def frX (m : ℕ) (ξ : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (l : Fin (Module.finrank ℝ E)) : H (2 + m + 1) (le_refl (0:ℝ)) :=
  idCC.op (2 + m + 1) (le_refl 0) contDiff_dtChiP tsupport_dtChiP (le_refl 0)
      (incT δ h0 hmono m (ξ.1 (i, l))) +
    idCC.op (2 + m + 1) (le_refl 0) contDiff_chiP tsupport_chiP (le_refl 0)
      (frZ G δ h0 hmono m ξ i 1 l)

lemma frVal_X (m : ℕ) (ξ : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (l : Fin (Module.finrank ℝ E)) :
    (H.val (frX G δ h0 hmono m ξ i l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      dtChiP x * H.val (incT δ h0 hmono m (ξ.1 (i, l))) x +
        chiP x * H.val (frZ G δ h0 hmono m ξ i 1 l) x := by
  filter_upwards [val_add_ae (idCC.op (2 + m + 1) (le_refl 0) contDiff_dtChiP tsupport_dtChiP
      (le_refl 0) (incT δ h0 hmono m (ξ.1 (i, l))))
      (idCC.op (2 + m + 1) (le_refl 0) contDiff_chiP tsupport_chiP (le_refl 0)
        (frZ G δ h0 hmono m ξ i 1 l)),
    ChartChange.coeFn_op (D := idCC) contDiff_dtChiP tsupport_dtChiP (le_refl 0)
      (incT δ h0 hmono m (ξ.1 (i, l))),
    ChartChange.coeFn_op (D := idCC) contDiff_chiP tsupport_chiP (le_refl 0)
      (frZ G δ h0 hmono m ξ i 1 l)] with x h1 h2 h3
  rw [frX, h1, h2, h3]
  rfl

/-- The right side of `frBlockEq`:
`2 ε_i y_a + ∑_l C_{al} Z_{i,0,l} + b ∑_l (J(0) C)_{al} ((∂_t χ) w_l + χ Z_{i,1,l})`. -/
def frF (m : ℕ) (v ξ : (blocks A δ h0 hmono) m) (i : Fin A.nd) (b : ℝ)
    (y : Fin (Module.finrank ℝ E) → H (2 + m + 1) (le_refl (0:ℝ)))
    (a : Fin (Module.finrank ℝ E)) : H (2 + m + 1) (le_refl (0:ℝ)) :=
  (2 * A.ε i) • y a + ∑ l, D.frMulC G δ h0 hmono m v i a l (frZ G δ h0 hmono m ξ i 0 l) +
    ∑ l, ∑ j, (b * Jc (D.J0) a j) •
      D.frMulC G δ h0 hmono m v i j l (frX G δ h0 hmono m ξ i l)

lemma frVal_F (m : ℕ) (v ξ : (blocks A δ h0 hmono) m) (i : Fin A.nd) (b : ℝ)
    (y : Fin (Module.finrank ℝ E) → H (2 + m + 1) (le_refl (0:ℝ)))
    (a : Fin (Module.finrank ℝ E)) :
    (H.val (D.frF G δ h0 hmono m v ξ i b y a) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      2 * A.ε i * H.val (y a) x +
        ∑ l, ((if a = l then (1:ℝ) else 0) + H.val (D.frCoef G δ h0 hmono m v i a l) x) *
          H.val (frZ G δ h0 hmono m ξ i 0 l) x +
        ∑ l, ∑ j, b * Jc (D.J0) a j *
          (((if j = l then (1:ℝ) else 0) + H.val (D.frCoef G δ h0 hmono m v i j l) x) *
            (dtChiP x * H.val (incT δ h0 hmono m (ξ.1 (i, l))) x +
              chiP x * H.val (frZ G δ h0 hmono m ξ i 1 l) x)) := by
  rw [frF]
  filter_upwards [val_add_ae _ _, val_add_ae _ _, val_smul_ae _ _, ncFR_val_sum_ae _ _,
    ncFR_val_sum_ae _ _, ae_all_iff.2 fun l => ncFR_val_sum_ae Finset.univ fun j =>
      (b * Jc (D.J0) a j) • D.frMulC G δ h0 hmono m v i j l (frX G δ h0 hmono m ξ i l),
    ae_all_iff.2 fun l => D.frVal_mulC G δ h0 hmono m v i a l (frZ G δ h0 hmono m ξ i 0 l),
    ae_all_iff.2 fun (p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) =>
      val_smul_ae (b * Jc (D.J0) a p.2)
        (D.frMulC G δ h0 hmono m v i p.2 p.1 (frX G δ h0 hmono m ξ i p.1)),
    ae_all_iff.2 fun (p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) =>
      D.frVal_mulC G δ h0 hmono m v i p.2 p.1 (frX G δ h0 hmono m ξ i p.1),
    ae_all_iff.2 fun l => frVal_X G δ h0 hmono m ξ i l] with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rw [h1, h2, h3, h4, h5, smul_eq_mul]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun l _ => h7 l
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [h6 l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h8 (l, j), smul_eq_mul, h9 (l, j), h10 l]

/-! ## 4. The equation in a disc chart -/

/-- **The equation in the disc `i`**: if `L_v ξ` is on level `m + 1`, the disc block
`w = ξ_i` satisfies `C ∂_s w + b J(0) C ∂_t w = F` with `F` of class `H^{(2+m)+1,0}`. -/
theorem frBlockEq (m : ℕ) (v ξ : (secSc A δ h0 hmono) m)
    (hL : (fibreBlocks A δ h0 hmono).toBase m (D.regL G δ h0 hmono m v.1 ξ.1) ∈
      range ((fibreBlocks A δ h0 hmono).toBase (m + 1)))
    (i : Fin A.nd) {b : ℝ}
    (hb : ∀ p, jMat (X := sphere3) (A.center i) (sphere3.discPt (A.center i) (A.ε i) p)
      (EuclideanSpace.single 0 1) = b • EuclideanSpace.single 1 1) :
    ∃ F : Fin (Module.finrank ℝ E) → H (2 + m + 1) (le_refl (0:ℝ)), ∀ a, ∀ᵐ x ∂cyl,
      ∑ l, ((if a = l then (1:ℝ) else 0) + H.val (D.frCoef G δ h0 hmono m v.1 i a l) x) *
          H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) x +
        ∑ l, (∑ j, b * Jc (D.J0) a j *
            ((if j = l then (1:ℝ) else 0) + H.val (D.frCoef G δ h0 hmono m v.1 i j l) x)) *
          H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) x =
        H.val (F a) x := by
  obtain ⟨f', hf'⟩ := hL
  have hξ0 : (blocks A δ h0 hmono).toBase m ξ.1 ∈ sectionSpace A δ h0 hmono := ξ.2
  have hε : A.ε i ≠ 0 := (A.ε_pos i).ne'
  refine ⟨D.frF G δ h0 hmono m v.1 ξ.1 i b fun a => inclH (le_refl 0)
    (Neck.δ_nonneg δ h0 hmono (m + 1)) (by omega) (Neck.δ_nonneg δ h0 hmono (m + 1))
      (f'.1 (i, 0, a)), fun a => ?_⟩
  -- the frozen operator on level `0`
  have hY : H.val (inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono (m + 1)) (by omega)
      (Neck.δ_nonneg δ h0 hmono (m + 1)) (f'.1 (i, 0, a)) :
        H (2 + m + 1) (le_refl (0:ℝ))) =
      H.val ((D.regL G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase m v.1)
        ((blocks A δ h0 hmono).toBase m ξ.1)).1 (i, 0, a) : H 2 (Neck.δ_nonneg δ h0 hmono 0)) := by
    change H.val (f'.1 (i, 0, a)) = _
    rw [← val_fibre_toBase (m + 1) f' (i, 0, a), hf', D.toBase_regL]
  set v0 := (blocks A δ h0 hmono).toBase m v.1 with hv0
  set ξ0 := (blocks A δ h0 hmono).toBase m ξ.1 with hx0
  set R := rOp sphere3_chartsOnto G δ h0 hmono ξ0 with hR
  set mf1 := ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono D.contDiff_M1 D.M1_zero D.lam 0 v0
      R with hmf1
  set mf2 := ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono D.contDiff_M2 D.M2_zero D.lam 0 v0
      (twL δ h0 hmono 0 R) with hmf2
  set PR := fOp δ h0 hmono (fun _ _ => idCC) (aPI A (D.J0))
    (fun _ _ => contDiff_aP sphere3_chartsOnto (D.J0) _ _ _ _ _ _)
    (fun _ _ => tsupport_aP (D.J0) _ _ _ _ _ _) (srcP A) 0 R with hPR
  have hLd : (D.regL G δ h0 hmono 0 v0 ξ0).1 (i, 0, a) =
      (1 / 2 : ℝ) • (R.1 (i, 0, a) + PR.1 (i, 0, a)) +
        (1 / 2 : ℝ) • (mf1.1 (i, 0, a) + mf2.1 (i, 0, a)) := by
    have e : D.regL G δ h0 hmono 0 v0 ξ0 =
        linOp sphere3_chartsOnto G δ h0 hmono (D.J0) ξ0 + (1 / 2 : ℝ) • (mf1 + mf2) := by
      simp only [regL, add_apply, smul_apply, ContinuousLinearMap.comp_apply]
      rw [D.linOpL_zero, rOpL_zero]
    rw [e]
    rfl
  -- the pieces, a.e.
  have hYae : ∀ᵐ x ∂cyl, H.val (inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono (m + 1)) (by omega)
      (Neck.δ_nonneg δ h0 hmono (m + 1)) (f'.1 (i, 0, a)) : H (2 + m + 1) (le_refl (0:ℝ))) x =
      1 / 2 * (H.val (R.1 (i, 0, a)) x + H.val (PR.1 (i, 0, a)) x) +
        1 / 2 * (H.val (mf1.1 (i, 0, a)) x + H.val (mf2.1 (i, 0, a)) x) := by
    rw [hY, hLd]
    filter_upwards [val_add_ae ((1 / 2 : ℝ) • (R.1 (i, 0, a) + PR.1 (i, 0, a)))
        ((1 / 2 : ℝ) • (mf1.1 (i, 0, a) + mf2.1 (i, 0, a))),
      val_smul_ae (1 / 2 : ℝ) (R.1 (i, 0, a) + PR.1 (i, 0, a)),
      val_smul_ae (1 / 2 : ℝ) (mf1.1 (i, 0, a) + mf2.1 (i, 0, a)),
      val_add_ae (R.1 (i, 0, a)) (PR.1 (i, 0, a)),
      val_add_ae (mf1.1 (i, 0, a)) (mf2.1 (i, 0, a))] with x h1 h2 h3 h4 h5
    erw [h1, h2, h3, h4, h5]
    simp only [smul_eq_mul]
  have hPae : ∀ᵐ x ∂cyl, H.val (PR.1 (i, 0, a)) x =
      ∑ l, b * Jc (D.J0) a l * (chiP x * H.val (R.1 (i, 1, l)) x) := by
    rw [frVal_fOp_i0k (D.J0) hb R a]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun l => (b * Jc (D.J0) a l) •
        idCC.compMul chiP (H.val (R.1 (i, 1, l))),
      ae_all_iff.2 fun l => Lp.coeFn_smul (b * Jc (D.J0) a l)
        (idCC.compMul chiP (H.val (R.1 (i, 1, l)))),
      ae_all_iff.2 fun l => idCC.coeFn_compMul contDiff_chiP.continuous tsupport_chiP
        (H.val (R.1 (i, 1, l)))] with x h1 h2 h3
    rw [h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h2 l, Pi.smul_apply, h3 l, smul_eq_mul]
    rfl
  have hTWae : ∀ l, ∀ᵐ x ∂cyl, H.val ((twL δ h0 hmono 0 R).1 (i, 0, l)) x =
      b * (chiP x * H.val (R.1 (i, 1, l)) x) := fun l => by
    have e : H.val ((twL δ h0 hmono 0 R).1 (i, 0, l)) =
        b • idCC.compMul chiP (H.val (R.1 (i, 1, l))) := by
      refine (frVal_fOp_i0k (ContinuousLinearMap.id ℝ E) hb R l).trans ?_
      simp only [ncJ_Jc_id, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [e]
    filter_upwards [Lp.coeFn_smul b (idCC.compMul chiP (H.val (R.1 (i, 1, l)))),
      idCC.coeFn_compMul contDiff_chiP.continuous tsupport_chiP (H.val (R.1 (i, 1, l)))]
      with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    rfl
  have hZ : ∀ d l, H.val (zBlock sphere3_chartsOnto G δ h0 hmono (i, d, l) ξ0) =
      H.val (frZ G δ h0 hmono m ξ.1 i d l) := fun d l => by
    rw [val_zBlock, frVal_Z]
    exact Finset.sum_congr rfl fun j _ => by rw [val_blocks_toBase]
  have hR0 : ∀ l, H.val (R.1 (i, 0, l)) = (A.ε i)⁻¹ •
      (H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) -
        H.val (frZ G δ h0 hmono m ξ.1 i 0 l)) := fun l => by
    change valCLM 2 (Neck.δ_nonneg δ h0 hmono 0) ((A.ε i)⁻¹ • (dH δ h0 hmono 0 (ξ0.1 (i, l)) -
      zBlock sphere3_chartsOnto G δ h0 hmono (i, 0, l) ξ0)) = _
    rw [map_smul, map_sub]
    congr 2
    · exact val_dsH_eq _ _ (val_blocks_toBase m ξ.1 (i, l))
    · exact hZ 0 l
  have hR1 : ∀ l, H.val (R.1 (i, 1, l)) = (A.ε i)⁻¹ •
      (H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) -
        H.val (frZ G δ h0 hmono m ξ.1 i 1 l)) := fun l => by
    change valCLM 2 (Neck.δ_nonneg δ h0 hmono 0) ((A.ε i)⁻¹ • (dH δ h0 hmono 1 (ξ0.1 (i, l)) -
      zBlock sphere3_chartsOnto G δ h0 hmono (i, 1, l) ξ0)) = _
    rw [map_smul, map_sub]
    congr 2
    · exact val_dtH_eq _ _ (val_blocks_toBase m ξ.1 (i, l))
    · exact hZ 1 l
  have hR0ae : ∀ l, ∀ᵐ x ∂cyl, H.val (R.1 (i, 0, l)) x = (A.ε i)⁻¹ *
      (H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) x -
        H.val (frZ G δ h0 hmono m ξ.1 i 0 l) x) := fun l => by
    rw [hR0 l]
    filter_upwards [Lp.coeFn_smul (A.ε i)⁻¹
        (H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) -
          H.val (frZ G δ h0 hmono m ξ.1 i 0 l)),
      Lp.coeFn_sub (H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))))
        (H.val (frZ G δ h0 hmono m ξ.1 i 0 l))] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    rfl
  have hR1ae : ∀ l, ∀ᵐ x ∂cyl, H.val (R.1 (i, 1, l)) x = (A.ε i)⁻¹ *
      (H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) x -
        H.val (frZ G δ h0 hmono m ξ.1 i 1 l) x) := fun l => by
    rw [hR1 l]
    filter_upwards [Lp.coeFn_smul (A.ε i)⁻¹
        (H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) -
          H.val (frZ G δ h0 hmono m ξ.1 i 1 l)),
      Lp.coeFn_sub (H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))))
        (H.val (frZ G δ h0 hmono m ξ.1 i 1 l))] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    rfl
  -- `∂_t w = (∂_t χ) w + χ ∂_t w`, from `w = χ w`
  have hDtae : ∀ l, ∀ᵐ x ∂cyl,
      H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) x =
        dtChiP x * H.val (incT δ h0 hmono m (ξ.1.1 (i, l))) x +
          chiP x * H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) x :=
      fun l => by
    have h := val_dtH_of_chiP (ξ0.1 (i, l)) (chiP_mul_of_mem hξ0 (i, l))
    have e1 : H.val (dtH 2 (Neck.δ_nonneg δ h0 hmono 0) (ξ0.1 (i, l))) =
        H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) :=
      val_dtH_eq _ _ (val_blocks_toBase m ξ.1 (i, l))
    have e2 : H.val (ξ0.1 (i, l)) = H.val (incT δ h0 hmono m (ξ.1.1 (i, l))) :=
      val_blocks_toBase m ξ.1 (i, l)
    rw [e1, e2] at h
    nth_rw 1 [h]
    filter_upwards [Lp.coeFn_add (idCC.compMul dtChiP (H.val (incT δ h0 hmono m (ξ.1.1 (i, l)))))
        (idCC.compMul chiP
          (H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))))),
      idCC.coeFn_compMul contDiff_dtChiP.continuous tsupport_dtChiP
        (H.val (incT δ h0 hmono m (ξ.1.1 (i, l)))),
      idCC.coeFn_compMul contDiff_chiP.continuous tsupport_chiP
        (H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))))] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    rfl
  -- the multiplication terms, with the coordinate `t` read on level `m`
  have hT : H.val (ncBlock_evalL sphere3_chartsOnto G δ h0 hmono 0 D.lam i v0) =
      H.val (D.frTv G δ h0 hmono m v.1 i) :=
    (ncBlock_val_evalL_toBase sphere3_chartsOnto G δ h0 hmono m D.lam i v.1).symm
  have hm1ae := ncBlock_coeFn_mulFormL sphere3_chartsOnto G δ h0 hmono D.contDiff_M1 D.M1_zero
      D.lam 0 v0 R (i, 0, a)
  have hm2ae := ncBlock_coeFn_mulFormL sphere3_chartsOnto G δ h0 hmono D.contDiff_M2 D.M2_zero
      D.lam 0 v0 (twL δ h0 hmono 0 R) (i, 0, a)
  dsimp only at hm1ae hm2ae
  rw [hT] at hm1ae hm2ae
  filter_upwards [hYae, hPae, ae_all_iff.2 hTWae, ae_all_iff.2 hR0ae, ae_all_iff.2 hR1ae,
    ae_all_iff.2 hDtae, hm1ae, hm2ae,
    ae_all_iff.2 fun j => ae_all_iff.2 fun l => D.frCoef_val G δ h0 hmono m v.1 i j l,
    D.frVal_F G δ h0 hmono m v.1 ξ.1 i b (fun a => inclH (le_refl 0)
      (Neck.δ_nonneg δ h0 hmono (m + 1)) (by omega) (Neck.δ_nonneg δ h0 hmono (m + 1))
        (f'.1 (i, 0, a))) a] with x hY' hP' hTW' hR0' hR1' hDt' hm1' hm2' hc' hF'
  rw [hF']
  refine ncFR_alg a
    (fun j l => (if j = l then (1:ℝ) else 0) + H.val (D.frCoef G δ h0 hmono m v.1 i j l) x)
    (Jc (D.J0))
    (fun l => ncBlock_g D.M1 a l (H.val (D.frTv G δ h0 hmono m v.1 i) x))
    (fun l => ncBlock_g D.M2 a l (H.val (D.frTv G δ h0 hmono m v.1 i) x))
    (fun l => H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) x)
    (fun l => H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) x)
    (fun l => H.val (incT δ h0 hmono m (ξ.1.1 (i, l))) x)
    (fun l => H.val (frZ G δ h0 hmono m ξ.1 i 0 l) x)
    (fun l => H.val (frZ G δ h0 hmono m ξ.1 i 1 l) x)
    (fun l => H.val (R.1 (i, 0, l)) x) (fun l => H.val (R.1 (i, 1, l)) x)
    (fun l => H.val ((twL δ h0 hmono 0 R).1 (i, 0, l)) x)
    (A.ε i) b (chiP x) (dtChiP x) _ (H.val (PR.1 (i, 0, a)) x) (H.val (mf1.1 (i, 0, a)) x)
    (H.val (mf2.1 (i, 0, a)) x) hε (fun l => (D.g_M1 _ a l).trans (hc' a l).symm)
    (fun l => by rw [D.g_M2]; simp only [← hc']) hDt' hR0' hR1' hTW' hP' hm1' hm2' hY'




/-- **Each disc block is of class `H^{4+m,0}`** when `L_v ξ` is on level `m + 1`. -/
theorem frDisc_up (m : ℕ) (v ξ : (secSc A δ h0 hmono) m)
    (hL : (fibreBlocks A δ h0 hmono).toBase m (D.regL G δ h0 hmono m v.1 ξ.1) ∈
      range ((fibreBlocks A δ h0 hmono).toBase (m + 1)))
    (i : Fin A.nd) (l : Fin (Module.finrank ℝ E)) :
    ∃ u : H (2 + m + 2) (le_refl (0:ℝ)), H.val u = H.val (ξ.1.1 (i, l)) := by
  obtain ⟨b, hb2, hb⟩ := jMat_disc_const (A.center i) (A.ε i)
  obtain ⟨F, hF⟩ := D.frBlockEq G δ h0 hmono m v ξ hL i hb
  obtain ⟨u, hu⟩ := ncFR_core (k := 2 + m) (by omega) (ncFR_hasMul m)
    (fun a j => b * Jc (D.J0) a j) (isCxMat_Jc D.J0_sq hb2)
    (D.frCoef G δ h0 hmono m v.1 i) (D.frCoefI G δ h0 hmono m v.1 i)
    (D.frCoef_inv G δ h0 hmono m v.1 i) (D.frCoef_inv' G δ h0 hmono m v.1 i)
    (fun l => incT δ h0 hmono m (ξ.1.1 (i, l))) F hF l
  exact ⟨u, hu⟩

/-- **Regularity of the frozen operator at every point** `v` of level `m`: a section `ξ` of class
`(3+m, δ_m)` with `L_v ξ` of class `(3+m, δ_{m+1})` is of class `(4+m, δ_{m+1})`. -/
theorem frozenAt (m : ℕ) (v : (secSc A δ h0 hmono) m) : D.RegFrozenAt G δ h0 hmono m v := by
  intro ξ hL
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  choose u hu using fun il : Fin A.nd × Fin (Module.finrank ℝ E) =>
    D.frDisc_up G δ h0 hmono m v ξ hL il.1 il.2
  set hd := Neck.δ_nonneg δ h0 hmono (m + 1)
  set chiT : H (2 + m + 2) (le_refl (0:ℝ)) →L[ℝ] H (3 + (m + 1)) hd :=
    (inclH hd hd (by omega : 3 + (m + 1) ≤ 2 + m + 2) le_rfl).comp
      (idCC.op (2 + m + 2) (le_refl 0) contDiff_chiP tsupport_chiP hd) with hchiT
  let z : (blocks A δ h0 hmono) (m + 1) :=
    ⟨fun il => chiT (u il), fun jk => hnn.elim jk.1⟩
  have hξ0 : (blocks A δ h0 hmono).toBase m ξ.1 ∈ sectionSpace A δ h0 hmono := ξ.2
  have hz : (blocks A δ h0 hmono).toBase (m + 1) z = (blocks A δ h0 hmono).toBase m ξ.1 := by
    refine Prod.ext (funext fun il => ?_) (funext fun jk => hnn.elim jk.1)
    apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    change H.val (((blocks A δ h0 hmono).toBase (m + 1) z).1 il) =
      H.val (((blocks A δ h0 hmono).toBase m ξ.1).1 il)
    obtain ⟨i, l⟩ := il
    have hc := chiP_mul_of_mem hξ0 (i, l)
    rw [val_blocks_toBase] at hc
    rw [val_blocks_toBase, val_blocks_toBase, ← hc]
    change H.val (idCC.op (2 + m + 2) (le_refl 0) contDiff_chiP tsupport_chiP hd (u (i, l))) = _
    rw [ChartChange.val_op contDiff_chiP tsupport_chiP hd _, hu (i, l)]
  refine (mem_range_toBase_ofSubspace (blocks A δ h0 hmono)
    (sphere3_sectionsDense 0 A δ h0 hmono) (m + 1) _).2 ⟨z, ?_⟩
  rw [hz, secSc_coe_toBase]

/-- **`RegFrozen`** holds: the frozen Cauchy–Riemann operator is regularizing at every point. -/
theorem frozen : D.RegFrozen G δ h0 hmono := fun m v => D.frozenAt G δ h0 hmono m v

/-- **Memoir Proposition 4.7, p. 102, in full memoir form, for the class `NcJData`**: the
section `f = Γ(η, 0)⁻¹ ∂̄_J(η)` of `sphere3`, `Q = E`, `u ≡ 0`, is sc-smooth and regularizing. -/
theorem prop_4_7 : Prop_4_7 univ (D.Fb G δ h0 hmono) :=
  D.prop_4_7_of G δ h0 hmono (D.frozen G δ h0 hmono)


end Frozen

end NcJData

end GWMemoir
