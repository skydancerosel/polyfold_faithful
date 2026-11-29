import GWMemoir.NcAnyProps
import GWMemoir.NcJReg

/-!
# The frozen Cauchy–Riemann operator at an arbitrary smooth almost complex structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102)
and Theorem 4.17 (p. 110), for an arbitrary smooth almost complex structure `J` on a
finite-dimensional `E` with `Γ(w, u)` invertible for all `w, u` (`GWMemoir.NcAnyData`).

With `C(w) = Γ(w, 0)⁻¹`, `J₀ = J(0)`, `F₁(w) = C(w) − 1` and `F₂(w) = C(w) J(w) − J₀`, the frozen
operator at the blocks `v` of `η` is

  `L_v ξ = ½ (R + P_{J₀} R) ξ + ½ (F₁(η) R ξ + F₂(η) P R ξ)`  (`regL`),

whose coefficients are compositions of the `dim E` coordinates of `η` (`GWMemoir.NcAnyBlock`).
It represents `C(η) ∂̄_{J(η)} ξ` (`isFormRep_regL`).  In a disc chart a block `w` of `ξ` solves
`C ∂_s w + b J₀ C ∂_t w = F`: `C(w) J(w) = J₀ C(w)` (`NcAnyData.C_conj`) makes the coefficient of
`∂_t` equal to `b J₀ C`.  The entries of `C` are `1 + H^{3+m}` functions, with inverse `Γ(η, 0)` of
the same kind (`frCoef_inv`), so the difference-quotient argument `ncFR_core` of
`GWMemoir.NcFrozenRegCore` gives one more derivative (`frDisc_up`).

* **`frozenAt`**: for every `v` of class `(3+m, δ_m)`, a section `ξ` of class `(3+m, δ_m)` with
  `L_v ξ` of class `(3+m, δ_{m+1})` is of class `(4+m, δ_{m+1})`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace NcAnyData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (D : NcAnyData E)

/-! ## 1. The coefficients of the frozen operator -/

/-- `F₁(w, u) = C(w, 0) − 1` (independent of `u`). -/
def F1 (w _u : E) : E →L[ℝ] E := D.C w 0 - ContinuousLinearMap.id ℝ E

/-- `F₂(w, u) = C(w, 0) J(w) − J₀` (independent of `u`). -/
def F2 (w _u : E) : E →L[ℝ] E := D.C w 0 ∘L D.acs.J w - D.J0

/-- `F_I(w, u) = Γ(w, 0) − 1` (independent of `u`). -/
def FI (w _u : E) : E →L[ℝ] E := gammaFlat D.acs w 0 - ContinuousLinearMap.id ℝ E

lemma contDiff_F1 : ContDiff ℝ ∞ (Function.uncurry D.F1) :=
  (D.contDiff_C_comp contDiff_fst (contDiff_const (c := (0 : E)))).sub contDiff_const

lemma contDiff_F2 : ContDiff ℝ ∞ (Function.uncurry D.F2) :=
  ((D.contDiff_C_comp contDiff_fst (contDiff_const (c := (0 : E)))).clm_comp
    (D.contDiff_J.comp contDiff_fst)).sub contDiff_const

lemma contDiff_FI : ContDiff ℝ ∞ (Function.uncurry D.FI) :=
  ((contDiff_gammaFlat D.acs).comp (contDiff_fst.prodMk contDiff_const)).sub contDiff_const

lemma F1_zero : D.F1 0 0 = 0 := by rw [F1, C_self, sub_self]

lemma F2_zero : D.F2 0 0 = 0 := by rw [F2, C_self, ContinuousLinearMap.id_comp, J0, sub_self]

lemma FI_zero : D.FI 0 0 = 0 := by rw [FI, gammaFlat_self, sub_self]

lemma g_F1 (c₁ c₂ : Fin (Module.finrank ℝ E) → ℝ) (a l : Fin (Module.finrank ℝ E)) :
    (if a = l then (1 : ℝ) else 0) + ncAny_g D.F1 a l (Sum.elim c₁ c₂) =
      Jc (D.C (ncAny_vec c₁) 0) a l := by
  simp only [ncAny_g, Sum.elim_comp_inl, F1, NcJData.ncJ_Jc_sub,
    NcJData.ncJ_Jc_id]
  ring

lemma g_FI (c₁ c₂ : Fin (Module.finrank ℝ E) → ℝ) (a l : Fin (Module.finrank ℝ E)) :
    (if a = l then (1 : ℝ) else 0) + ncAny_g D.FI a l (Sum.elim c₁ c₂) =
      Jc (gammaFlat D.acs (ncAny_vec c₁) 0) a l := by
  simp only [ncAny_g, Sum.elim_comp_inl, FI, NcJData.ncJ_Jc_sub,
    NcJData.ncJ_Jc_id]
  ring

/-- The coefficient of `P R` in `L_v`: `J₀ + F₂ = J₀ C`. -/
lemma g_F2 (c₁ c₂ : Fin (Module.finrank ℝ E) → ℝ) (a l : Fin (Module.finrank ℝ E)) :
    ncAny_g D.F2 a l (Sum.elim c₁ c₂) =
      ∑ j, Jc (D.J0) a j * Jc (D.C (ncAny_vec c₁) 0) j l - Jc (D.J0) a l := by
  simp only [ncAny_g, Sum.elim_comp_inl, F2, NcJData.ncJ_Jc_sub]
  rw [D.C_conj, NcJData.ncJ_Jc_comp]
  rfl

section Frozen

variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The frozen operator** `L_v ξ = ½ (R + P_{J₀} R) ξ + ½ (F₁(η) R ξ + F₂(η) P R ξ)` on level
`n`: the Cauchy–Riemann operator `Γ(η, 0)⁻¹ ∂̄_{J(η)}` with the coefficients frozen along the
point `v` (the blocks of `η`). -/
def regL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  linOpL sphere3_chartsOnto G δ h0 hmono n (D.J0) + (1 / 2 : ℝ) •
    ((ncAny_mulFormL sphere3_chartsOnto G δ h0 hmono D.contDiff_F1 D.F1_zero
        n v v).comp (rOpL sphere3_chartsOnto G δ h0 hmono n) +
      (ncAny_mulFormL sphere3_chartsOnto G δ h0 hmono D.contDiff_F2 D.F2_zero n v v).comp
          ((NcJData.twL δ h0 hmono n).comp (rOpL sphere3_chartsOnto G δ h0 hmono n)))

/-- **Level `n` of `L` agrees with level `0` along the inclusions**, in both arguments. -/
theorem toBase_regL (n : ℕ) (v w : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (D.regL G δ h0 hmono n v w) =
      D.regL G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v)
        ((blocks A δ h0 hmono).toBase n w) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  simp only [regL, add_apply, smul_apply, ContinuousLinearMap.comp_apply]
  rw [map_add ((fibreBlocks A δ h0 hmono).toBase n),
    map_smul ((fibreBlocks A δ h0 hmono).toBase n), map_add ((fibreBlocks A δ h0 hmono).toBase n),
    toBase_linOpL sphere3_chartsOnto G δ h0 hmono hnn, ← ncAny_linOpL_zero,
    ncAny_toBase_mulFormL _ _ _ _ _ _ _ hnn, ncAny_toBase_mulFormL _ _ _ _ _ _ _ hnn,
    toBase_rOpL sphere3_chartsOnto G δ h0 hmono hnn, ← NcJData.rOpL_zero, NcJData.toBase_twL,
    toBase_rOpL sphere3_chartsOnto G δ h0 hmono hnn, ← NcJData.rOpL_zero]

/-- The decomposition of the frozen Cauchy–Riemann form (`C(0, 0) = 1`):
`C(η, 0) ∂̄_{J(η)} ξ = ½ (dξ + J₀ dξ j) + ½ (F₁(η) dξ + F₂(η) dξ j)`. -/
theorem regForm_eq (η ξ : Section E sphere3) :
    (fun y => D.C (η y) 0 ∘L dbarVar (fun y => D.acs.J (η y)) ξ y) =
      projF D.J0 (dForm ξ) + (1 / 2 : ℝ) •
        ((fun y => (D.F1 (η y) (η y)).comp (dForm ξ y)) +
          fun y => (D.F2 (η y) (η y)).comp
            (twist (ContinuousLinearMap.id ℝ E) (dForm ξ) y)) := by
  funext y
  ext w : 1
  simp only [dbarVar, projF, twist, F1, F2, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, add_apply, smul_apply, sub_apply,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.id_apply, map_add, map_smul]
  module

/-- **`L_v w` represents the frozen Cauchy–Riemann form**: if `v` represents `η` and `w`
represents a continuous `ξ`, then `L_v w` represents `y ↦ Γ(η(y), 0)⁻¹ ∂̄_{J(η(y))} ξ(y)`. -/
theorem isFormRep_regL {η ξ : Section E sphere3}
    (hc : IsContSection (fun _ : sphere3.S => (0 : E)) ξ) {v w : (blocks A δ h0 hmono) 0}
    (hv : IsRep η v) (hw : IsRep ξ w) :
    IsFormRep (fun y => D.C (η y) 0 ∘L dbarVar (fun y => D.acs.J (η y)) ξ y)
      (D.regL G δ h0 hmono 0 v w) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  have h1 := isFormRep_linOp rfl sphere3_chartsOnto (fun _ => rfl) G hc hw (D.J0)
  have hR := isFormRep_rOp rfl sphere3_chartsOnto (fun _ => rfl) G hc hw
  have hW := P_rep sphere3_chartsOnto (fun _ => rfl) hnn (ContinuousLinearMap.id ℝ E)
    (fun _ _ => contDiff_aP sphere3_chartsOnto _ _ _ _ _ _ _)
    (fun _ _ => tsupport_aP _ _ _ _ _ _ _) hR
  have hN1 := ncAny_isFormRep_mulForm sphere3_chartsOnto G δ h0 hmono D.contDiff_F1 D.F1_zero
      hnn (fun _ => rfl) hv hv hR
  have hN2 := ncAny_isFormRep_mulForm sphere3_chartsOnto G δ h0 hmono D.contDiff_F2 D.F2_zero
      hnn (fun _ => rfl) hv hv hW
  have h := h1.add ((hN1.add hN2).smul (1 / 2 : ℝ))
  rw [← D.regForm_eq] at h
  have e : D.regL G δ h0 hmono 0 v w =
      linOp sphere3_chartsOnto G δ h0 hmono (D.J0) w + (1 / 2 : ℝ) •
        (ncAny_mulFormL sphere3_chartsOnto G δ h0 hmono D.contDiff_F1 D.F1_zero 0 v v
            (rOp sphere3_chartsOnto G δ h0 hmono w) +
          ncAny_mulFormL sphere3_chartsOnto G δ h0 hmono D.contDiff_F2 D.F2_zero 0 v v
            (NcJData.twL δ h0 hmono 0 (rOp sphere3_chartsOnto G δ h0 hmono w))) := by
    simp only [regL, add_apply, smul_apply, ContinuousLinearMap.comp_apply]
    rw [ncAny_linOpL_zero, NcJData.rOpL_zero]
  rw [e]
  exact h

/-- **Regularity of the frozen operator at one point** `v` of level `m`: for every `ξ` of class
`(3+m, δ_m)` in `H^{3,δ₀}_c(S², u*TQ)`, if the blocks of `L_v ξ` are of class `(3+m, δ_{m+1})`
then `ξ` is of class `(4+m, δ_{m+1})`. -/
def RegFrozenAt (m : ℕ) (v : (secSc A δ h0 hmono) m) : Prop :=
  ∀ ξ : (secSc A δ h0 hmono) m,
    (fibreBlocks A δ h0 hmono).toBase m (D.regL G δ h0 hmono m v.1 ξ.1) ∈
        range ((fibreBlocks A δ h0 hmono).toBase (m + 1)) →
      (secSc A δ h0 hmono).toBase m ξ ∈ range ((secSc A δ h0 hmono).toBase (m + 1))

/-- **Regularity of the frozen Cauchy–Riemann operator** at every level and every point. -/
def RegFrozen : Prop := ∀ (m : ℕ) (v : (secSc A δ h0 hmono) m), D.RegFrozenAt G δ h0 hmono m v

/-! ## 2. The coefficients in a disc -/

/-- The rebuilt coordinates of `η` in the disc `i` at `x`, on level `m`. -/
def frC (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd) (x : ℝ × ℝ) :
    Fin (Module.finrank ℝ E) → ℝ :=
  fun l => H.val (ncBlock_recL sphere3_chartsOnto G δ h0 hmono m (i, l) v) x

/-- `C − 1 = Γ(η,0)⁻¹ − 1` in the disc `i`, entry `(a, l)`, read in `H^{(2+m)+1,0}`. -/
def frCoef (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono m) (by omega) (Neck.δ_nonneg δ h0 hmono m)
    (ncAny_coefH sphere3_chartsOnto G δ h0 hmono D.contDiff_F1 D.F1_zero m v v i a l)

/-- `C⁻¹ − 1 = Γ(η,0) − 1`, the same way. -/
def frCoefI (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono m) (by omega) (Neck.δ_nonneg δ h0 hmono m)
    (ncAny_coefH sphere3_chartsOnto G δ h0 hmono D.contDiff_FI D.FI_zero m v v i a l)

lemma frCoef_val (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E)) : ∀ᵐ x ∂cyl,
    (if a = l then (1 : ℝ) else 0) + H.val (D.frCoef G δ h0 hmono m v i a l) x =
      Jc (D.C (ncAny_vec (frC G δ h0 hmono m v i x)) 0) a l := by
  filter_upwards [NcAny.val_compHV (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
    (contDiff_ncAny_g D.contDiff_F1 a l) (ncAny_g_zero D.F1_zero a l)
    (ncAny_tup sphere3_chartsOnto G δ h0 hmono m v v i)] with x hx
  rw [ncAny_val_tup] at hx
  rw [← D.g_F1 _ (frC G δ h0 hmono m v i x)]
  exact congrArg _ hx

lemma frCoefI_val (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E)) : ∀ᵐ x ∂cyl,
    (if a = l then (1 : ℝ) else 0) + H.val (D.frCoefI G δ h0 hmono m v i a l) x =
      Jc (gammaFlat D.acs (ncAny_vec (frC G δ h0 hmono m v i x)) 0) a l := by
  filter_upwards [NcAny.val_compHV (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
    (contDiff_ncAny_g D.contDiff_FI a l) (ncAny_g_zero D.FI_zero a l)
    (ncAny_tup sphere3_chartsOnto G δ h0 hmono m v v i)] with x hx
  rw [ncAny_val_tup] at hx
  rw [← D.g_FI _ (frC G δ h0 hmono m v i x)]
  exact congrArg _ hx

theorem frCoef_inv (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a c : Fin (Module.finrank ℝ E)) : ∀ᵐ x ∂cyl,
    ∑ l, ((if a = l then (1 : ℝ) else 0) + H.val (D.frCoef G δ h0 hmono m v i a l) x) *
      ((if l = c then (1 : ℝ) else 0) + H.val (D.frCoefI G δ h0 hmono m v i l c) x) =
        if a = c then 1 else 0 := by
  filter_upwards [ae_all_iff.2 fun l => D.frCoef_val G δ h0 hmono m v i a l,
    ae_all_iff.2 fun l => D.frCoefI_val G δ h0 hmono m v i l c] with x h1 h2
  simp only [h1, h2]
  rw [← NcJData.ncJ_Jc_comp, D.C_gam, NcJData.ncJ_Jc_id]

theorem frCoef_inv' (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a c : Fin (Module.finrank ℝ E)) : ∀ᵐ x ∂cyl,
    ∑ l, ((if a = l then (1 : ℝ) else 0) + H.val (D.frCoefI G δ h0 hmono m v i a l) x) *
      ((if l = c then (1 : ℝ) else 0) + H.val (D.frCoef G δ h0 hmono m v i l c) x) =
        if a = c then 1 else 0 := by
  filter_upwards [ae_all_iff.2 fun l => D.frCoefI_val G δ h0 hmono m v i a l,
    ae_all_iff.2 fun l => D.frCoef_val G δ h0 hmono m v i l c] with x h1 h2
  simp only [h1, h2]
  rw [← NcJData.ncJ_Jc_comp, D.gam_C, NcJData.ncJ_Jc_id]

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
    (l : Fin (Module.finrank ℝ E)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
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
    H (2 + m + 1) (le_refl (0 : ℝ)) →L[ℝ] H (2 + m + 1) (le_refl (0 : ℝ)) :=
  (if a = l then (1 : ℝ) else 0) • ContinuousLinearMap.id ℝ _ +
    ncFR_mulL (by omega) (by omega) le_rfl (D.frCoef G δ h0 hmono m v i a l)

lemma frVal_mulC (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E)) (u : H (2 + m + 1) (le_refl (0 : ℝ))) :
    (H.val (D.frMulC G δ h0 hmono m v i a l u) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ((if a = l then (1 : ℝ) else 0) + H.val (D.frCoef G δ h0 hmono m v i a l) x) * H.val u x := by
  have e : D.frMulC G δ h0 hmono m v i a l u = (if a = l then (1 : ℝ) else 0) • u +
      ncFR_mulL (by omega) (by omega) le_rfl (D.frCoef G δ h0 hmono m v i a l) u := rfl
  rw [e]
  filter_upwards [val_add_ae ((if a = l then (1 : ℝ) else 0) • u)
      (ncFR_mulL (by omega) (by omega) le_rfl (D.frCoef G δ h0 hmono m v i a l) u),
    val_smul_ae (if a = l then (1 : ℝ) else 0) u,
    ncFR_val_mulL (by omega) (by omega) le_rfl (D.frCoef G δ h0 hmono m v i a l) u]
    with x h1 h2 h3
  rw [h1, h2, h3, smul_eq_mul]; ring

/-- `(∂_t χ) w_l + χ Z_{i,1,l}` in `H^{(2+m)+1,0}`. -/
def frX (m : ℕ) (ξ : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (l : Fin (Module.finrank ℝ E)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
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
    (y : Fin (Module.finrank ℝ E) → H (2 + m + 1) (le_refl (0 : ℝ)))
    (a : Fin (Module.finrank ℝ E)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  (2 * A.ε i) • y a + ∑ l, D.frMulC G δ h0 hmono m v i a l (frZ G δ h0 hmono m ξ i 0 l) +
    ∑ l, ∑ j, (b * Jc (D.J0) a j) •
      D.frMulC G δ h0 hmono m v i j l (frX G δ h0 hmono m ξ i l)

lemma frVal_F (m : ℕ) (v ξ : (blocks A δ h0 hmono) m) (i : Fin A.nd) (b : ℝ)
    (y : Fin (Module.finrank ℝ E) → H (2 + m + 1) (le_refl (0 : ℝ)))
    (a : Fin (Module.finrank ℝ E)) :
    (H.val (D.frF G δ h0 hmono m v ξ i b y a) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      2 * A.ε i * H.val (y a) x +
        ∑ l, ((if a = l then (1 : ℝ) else 0) + H.val (D.frCoef G δ h0 hmono m v i a l) x) *
          H.val (frZ G δ h0 hmono m ξ i 0 l) x +
        ∑ l, ∑ j, b * Jc (D.J0) a j *
          (((if j = l then (1 : ℝ) else 0) + H.val (D.frCoef G δ h0 hmono m v i j l) x) *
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
    ∃ F : Fin (Module.finrank ℝ E) → H (2 + m + 1) (le_refl (0 : ℝ)), ∀ a, ∀ᵐ x ∂cyl,
      ∑ l, ((if a = l then (1 : ℝ) else 0) + H.val (D.frCoef G δ h0 hmono m v.1 i a l) x) *
          H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) x +
        ∑ l, (∑ j, b * Jc (D.J0) a j *
            ((if j = l then (1 : ℝ) else 0) + H.val (D.frCoef G δ h0 hmono m v.1 i j l) x)) *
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
        H (2 + m + 1) (le_refl (0 : ℝ))) =
      H.val ((D.regL G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase m v.1)
        ((blocks A δ h0 hmono).toBase m ξ.1)).1 (i, 0, a) : H 2 (Neck.δ_nonneg δ h0 hmono 0)) := by
    change H.val (f'.1 (i, 0, a)) = _
    rw [← val_fibre_toBase (m + 1) f' (i, 0, a), hf', D.toBase_regL]
  set v0 := (blocks A δ h0 hmono).toBase m v.1 with hv0
  set ξ0 := (blocks A δ h0 hmono).toBase m ξ.1 with hx0
  set R := rOp sphere3_chartsOnto G δ h0 hmono ξ0 with hR
  set mf1 := ncAny_mulFormL sphere3_chartsOnto G δ h0 hmono D.contDiff_F1 D.F1_zero 0 v0 v0
      R with hmf1
  set mf2 := ncAny_mulFormL sphere3_chartsOnto G δ h0 hmono D.contDiff_F2 D.F2_zero 0 v0 v0
      (NcJData.twL δ h0 hmono 0 R) with hmf2
  set PR := fOp δ h0 hmono (fun _ _ => idCC) (aPI A (D.J0))
    (fun _ _ => contDiff_aP sphere3_chartsOnto (D.J0) _ _ _ _ _ _)
    (fun _ _ => tsupport_aP (D.J0) _ _ _ _ _ _) (srcP A) 0 R with hPR
  have hLd : (D.regL G δ h0 hmono 0 v0 ξ0).1 (i, 0, a) =
      (1 / 2 : ℝ) • (R.1 (i, 0, a) + PR.1 (i, 0, a)) +
        (1 / 2 : ℝ) • (mf1.1 (i, 0, a) + mf2.1 (i, 0, a)) := by
    have e : D.regL G δ h0 hmono 0 v0 ξ0 =
        linOp sphere3_chartsOnto G δ h0 hmono (D.J0) ξ0 + (1 / 2 : ℝ) • (mf1 + mf2) := by
      simp only [regL, add_apply, smul_apply, ContinuousLinearMap.comp_apply]
      rw [ncAny_linOpL_zero, NcJData.rOpL_zero]
    rw [e]
    rfl
  -- the pieces, a.e.
  have hYae : ∀ᵐ x ∂cyl, H.val (inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono (m + 1)) (by omega)
      (Neck.δ_nonneg δ h0 hmono (m + 1)) (f'.1 (i, 0, a)) : H (2 + m + 1) (le_refl (0 : ℝ))) x =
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
  have hTWae : ∀ l, ∀ᵐ x ∂cyl, H.val ((NcJData.twL δ h0 hmono 0 R).1 (i, 0, l)) x =
      b * (chiP x * H.val (R.1 (i, 1, l)) x) := fun l => by
    have e : H.val ((NcJData.twL δ h0 hmono 0 R).1 (i, 0, l)) =
        b • idCC.compMul chiP (H.val (R.1 (i, 1, l))) := by
      refine (frVal_fOp_i0k (ContinuousLinearMap.id ℝ E) hb R l).trans ?_
      simp only [NcJData.ncJ_Jc_id, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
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
  have hm1ae := ncAny_coeFn_mulFormL sphere3_chartsOnto G δ h0 hmono D.contDiff_F1 D.F1_zero
      0 v0 v0 R (i, 0, a)
  have hm2ae := ncAny_coeFn_mulFormL sphere3_chartsOnto G δ h0 hmono D.contDiff_F2 D.F2_zero
      0 v0 v0 (NcJData.twL δ h0 hmono 0 R) (i, 0, a)
  dsimp only at hm1ae hm2ae
  simp only [hv0, ← ncBlock_val_recL_toBase sphere3_chartsOnto G δ h0 hmono m] at hm1ae hm2ae
  filter_upwards [hYae, hPae, ae_all_iff.2 hTWae, ae_all_iff.2 hR0ae, ae_all_iff.2 hR1ae,
    ae_all_iff.2 hDtae, hm1ae, hm2ae,
    ae_all_iff.2 fun j => ae_all_iff.2 fun l => D.frCoef_val G δ h0 hmono m v.1 i j l,
    D.frVal_F G δ h0 hmono m v.1 ξ.1 i b (fun a => inclH (le_refl 0)
      (Neck.δ_nonneg δ h0 hmono (m + 1)) (by omega) (Neck.δ_nonneg δ h0 hmono (m + 1))
        (f'.1 (i, 0, a))) a] with x hY' hP' hTW' hR0' hR1' hDt' hm1' hm2' hc' hF'
  rw [hF']
  refine ncFR_alg a
    (fun j l => (if j = l then (1 : ℝ) else 0) + H.val (D.frCoef G δ h0 hmono m v.1 i j l) x)
    (Jc (D.J0))
    (fun l => ncAny_g D.F1 a l (Sum.elim (frC G δ h0 hmono m v.1 i x)
      (frC G δ h0 hmono m v.1 i x)))
    (fun l => ncAny_g D.F2 a l (Sum.elim (frC G δ h0 hmono m v.1 i x)
      (frC G δ h0 hmono m v.1 i x)))
    (fun l => H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) x)
    (fun l => H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) x)
    (fun l => H.val (incT δ h0 hmono m (ξ.1.1 (i, l))) x)
    (fun l => H.val (frZ G δ h0 hmono m ξ.1 i 0 l) x)
    (fun l => H.val (frZ G δ h0 hmono m ξ.1 i 1 l) x)
    (fun l => H.val (R.1 (i, 0, l)) x) (fun l => H.val (R.1 (i, 1, l)) x)
    (fun l => H.val ((NcJData.twL δ h0 hmono 0 R).1 (i, 0, l)) x)
    (A.ε i) b (chiP x) (dtChiP x) _ (H.val (PR.1 (i, 0, a)) x) (H.val (mf1.1 (i, 0, a)) x)
    (H.val (mf2.1 (i, 0, a)) x) hε (fun l => (D.g_F1 _ _ a l).trans (hc' a l).symm)
    (fun l => by rw [D.g_F2]; simp only [← hc']) hDt' hR0' hR1' hTW' hP' hm1' hm2' hY'




/-- **Each disc block is of class `H^{4+m,0}`** when `L_v ξ` is on level `m + 1`. -/
theorem frDisc_up (m : ℕ) (v ξ : (secSc A δ h0 hmono) m)
    (hL : (fibreBlocks A δ h0 hmono).toBase m (D.regL G δ h0 hmono m v.1 ξ.1) ∈
      range ((fibreBlocks A δ h0 hmono).toBase (m + 1)))
    (i : Fin A.nd) (l : Fin (Module.finrank ℝ E)) :
    ∃ u : H (2 + m + 2) (le_refl (0 : ℝ)), H.val u = H.val (ξ.1.1 (i, l)) := by
  obtain ⟨b, hb2, hb⟩ := jMat_disc_const (A.center i) (A.ε i)
  obtain ⟨F, hF⟩ := D.frBlockEq G δ h0 hmono m v ξ hL i hb
  obtain ⟨u, hu⟩ := ncFR_core (k := 2 + m) (by omega) (ncFR_hasMul m)
    (fun a j => b * Jc (D.J0) a j) (isCxMat_Jc (D.acs.sq 0) hb2)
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
  set chiT : H (2 + m + 2) (le_refl (0 : ℝ)) →L[ℝ] H (3 + (m + 1)) hd :=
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


end Frozen

end NcAnyData

end GWMemoir
