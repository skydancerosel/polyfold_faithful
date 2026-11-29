import GWMemoir.NcRegular
import GWMemoir.LevelRegularityEstimate
import GWMemoir.NcFrozenRegMul

/-!
# The frozen operator in one disc chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102), in
the instance of `GWMemoir.NonconstSection` (`sphere3`, `Q = ℝ⁴`, the nonconstant `J = jR4`).
The regularity of the frozen operator `L_v` (`ncReg_L`) is proved by difference quotients; this
file supplies the local equation in one disc chart.

Write `w = ξ_i` for the disc block `i` of `ξ`, `t = T_i v` for the coordinate `η₂` rebuilt in the
disc `i`, and `C = Γ(η, 0)⁻¹ = ncGinv t`.

* `ncFR_coef`, `ncFR_coefI`: the entries of `C - 1` and of `C⁻¹ - 1 = ncGam t - 1`, of class
  `H^{(2+m)+1,0}`; `ncFR_coef_inv`, `ncFR_coef_inv'`: the two matrices are inverse to each other
  a.e.
* `ncFR_coef_val`: the entries of `C` are `Jc (ncGinv t)` a.e.; with `J(0) C = C J(t)`
  (`ncGinv_conj`) the coefficient of `P R` in `L_v` is `J(0) C`.
* **`ncFR_blockEq`**: if `L_v ξ` is on level `m + 1`, then
  `C ∂_s w + b J(0) C ∂_t w = F` with `F` of class `H^{(2+m)+1,0}`:
  `F = 2 ε_i (L_v ξ)_{i,0} + C Z_{i,0} + b J(0) C ((∂_t χ) w + χ Z_{i,1})`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Matrix entries -/

lemma ncFR_Jc_id (k k' : Fin (Module.finrank ℝ Euc4)) :
    Jc (ContinuousLinearMap.id ℝ Euc4) k k' = if k = k' then 1 else 0 := by
  simp only [Jc, ContinuousLinearMap.id_apply, crd, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : k = k'
  · subst h; simp
  · simp [h, Ne.symm h]

lemma ncFR_Jc_sub (P Q : Euc4 →L[ℝ] Euc4) (k k' : Fin (Module.finrank ℝ Euc4)) :
    Jc (P - Q) k k' = Jc P k k' - Jc Q k k' := by
  simp [Jc]

lemma ncFR_Jc_comp (P Q : Euc4 →L[ℝ] Euc4) (k k' : Fin (Module.finrank ℝ Euc4)) :
    Jc (P ∘L Q) k k' = ∑ j, Jc P k j * Jc Q j k' := by
  rw [Jc, ContinuousLinearMap.comp_apply, ← sum_Jc]
  rfl

lemma ncFR_ncGam_zero : ncGam 0 = ContinuousLinearMap.id ℝ Euc4 := by
  simp [ncGam]

/-- `C⁻¹(t) - 1 = Γ(t) - 1`. -/
def ncFR_MI (t : ℝ) : Euc4 →L[ℝ] Euc4 := ncGam t - ContinuousLinearMap.id ℝ Euc4

lemma contDiff_ncFR_MI : ContDiff ℝ ∞ ncFR_MI := contDiff_ncGam.sub contDiff_const

lemma ncFR_MI_zero : ncFR_MI 0 = 0 := by rw [ncFR_MI, ncFR_ncGam_zero, sub_self]

lemma ncFR_g_M1 (t : ℝ) (a l : Fin (Module.finrank ℝ Euc4)) :
    (if a = l then (1:ℝ) else 0) + ncBlock_g ncBlock_M1 a l t = Jc (ncGinv t) a l := by
  rw [ncBlock_g, ncBlock_M1, ncFR_Jc_sub, ncGinv_zero, ncFR_Jc_id]; ring

lemma ncFR_g_MI (t : ℝ) (a l : Fin (Module.finrank ℝ Euc4)) :
    (if a = l then (1:ℝ) else 0) + ncBlock_g ncFR_MI a l t = Jc (ncGam t) a l := by
  rw [ncBlock_g, ncFR_MI, ncFR_Jc_sub, ncFR_Jc_id]; ring

/-- The coefficient of `P R` in `L_v`: `J(0) + M₂(t) = J(0) C(t)`. -/
lemma ncFR_g_M2 (t : ℝ) (a l : Fin (Module.finrank ℝ Euc4)) :
    ncBlock_g ncBlock_M2 a l t =
      ∑ j, Jc (jR4.J 0) a j * Jc (ncGinv t) j l - Jc (jR4.J 0) a l := by
  rw [ncBlock_g, ncBlock_M2, ncFR_Jc_sub, ← ncGinv_conj, ncFR_Jc_comp, ncGinv_zero,
    ContinuousLinearMap.id_comp, jR4_J_zero]


/-- The pointwise algebra behind `ncFR_blockEq`: with `R_{0,l} = ε⁻¹ (∂_s w_l - Z_{0,l})`,
`R_{1,l} = ε⁻¹ (∂_t w_l - Z_{1,l})`, `∂_t w = (∂_t χ) w + χ ∂_t w`, and
`2 Y = R_{0,a} + b χ ∑ J_{al} R_{1,l} + ∑ g₁ R_0 + b χ ∑ g₂ R_1`, `δ + g₁ = C`, `g₂ = J C - J`. -/
lemma ncFR_alg {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (C J : ι → ι → ℝ)
    (g1 g2 Ds Dt W Z0 Z1 R0 R1 TW : ι → ℝ) (ε b χ χ' Y P mf1 mf2 : ℝ) (hε : ε ≠ 0)
    (hg1 : ∀ l, (if a = l then (1:ℝ) else 0) + g1 l = C a l)
    (hg2 : ∀ l, g2 l = ∑ j, J a j * C j l - J a l)
    (hDt : ∀ l, Dt l = χ' * W l + χ * Dt l)
    (hR0 : ∀ l, R0 l = ε⁻¹ * (Ds l - Z0 l)) (hR1 : ∀ l, R1 l = ε⁻¹ * (Dt l - Z1 l))
    (hTW : ∀ l, TW l = b * (χ * R1 l))
    (hP : P = ∑ l, b * J a l * (χ * R1 l))
    (hm1 : mf1 = ∑ l, g1 l * R0 l) (hm2 : mf2 = ∑ l, g2 l * TW l)
    (hY : Y = 1 / 2 * (R0 a + P) + 1 / 2 * (mf1 + mf2)) :
    ∑ l, C a l * Ds l + ∑ l, (∑ j, b * J a j * C j l) * Dt l =
      2 * ε * Y + ∑ l, C a l * Z0 l + ∑ l, ∑ j, b * J a j * (C j l * (χ' * W l + χ * Z1 l)) := by
  have hε' : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε
  set K : ι → ℝ := fun l => ∑ j, J a j * C j l with hK
  have h3 : ∀ l, ∑ j, b * J a j * C j l = b * K l := fun l => by
    simp only [hK, Finset.mul_sum, mul_assoc]
  have h4 : ∀ l, ∑ j, b * J a j * (C j l * (χ' * W l + χ * Z1 l)) =
      b * K l * (χ' * W l + χ * Z1 l) := fun l => by
    simp only [hK, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hg1' : ∀ l, g1 l = C a l - if a = l then (1:ℝ) else 0 := fun l => by
    rw [← hg1 l]; ring
  have e1 : R0 a = ∑ l, (if a = l then (1:ℝ) else 0) * R0 l := by
    simp [Finset.sum_ite_eq]
  simp only [h3, h4]
  rw [hY, hP, hm1, hm2, e1]
  simp only [hg1', hg2, hTW]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hR0 l, hR1 l]
  linear_combination (b * K l) * hDt l -
    (C a l * (Ds l - Z0 l) + K l * b * χ * (Dt l - Z1 l)) * hε'

section Block

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-! ## 2. The coefficients -/

/-- `C − 1 = Γ(η,0)⁻¹ − 1` in the disc `i`, entry `(a, l)`, read in `H^{(2+m)+1,0}`. -/
def ncFR_coef (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ Euc4)) : H (2 + m + 1) (le_refl (0:ℝ)) :=
  inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono m) (by omega) (Neck.δ_nonneg δ h0 hmono m)
    (ncBlock_coefH sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M1 ncBlock_M1_zero (pr4 2) m v i a l)

/-- `C⁻¹ − 1 = Γ(η,0) − 1`, the same way. -/
def ncFR_coefI (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ Euc4)) : H (2 + m + 1) (le_refl (0:ℝ)) :=
  inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono m) (by omega) (Neck.δ_nonneg δ h0 hmono m)
    (ncBlock_coefH sphere3_chartsOnto G δ h0 hmono contDiff_ncFR_MI ncFR_MI_zero (pr4 2) m v i a l)

/-- The coordinate `t = T_i v` on level `m`. -/
abbrev ncFR_Tv (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd) :
    H (3 + m) (Neck.δ_nonneg δ h0 hmono m) :=
  ncBlock_evalL sphere3_chartsOnto G δ h0 hmono m (pr4 2) i v

lemma ncFR_coef_val (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ Euc4)) : ∀ᵐ x ∂cyl,
    (if a = l then (1:ℝ) else 0) + H.val (ncFR_coef G δ h0 hmono m v i a l) x =
      Jc (ncGinv (H.val (ncFR_Tv G δ h0 hmono m v i) x)) a l := by
  filter_upwards [SobAlg.val_compH (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
    (contDiff_ncBlock_g contDiff_ncBlock_M1 a l) (ncBlock_g_zero ncBlock_M1_zero a l)
    (ncFR_Tv G δ h0 hmono m v i)] with x hx
  rw [← ncFR_g_M1]
  exact congrArg _ hx

lemma ncFR_coefI_val (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ Euc4)) : ∀ᵐ x ∂cyl,
    (if a = l then (1:ℝ) else 0) + H.val (ncFR_coefI G δ h0 hmono m v i a l) x =
      Jc (ncGam (H.val (ncFR_Tv G δ h0 hmono m v i) x)) a l := by
  filter_upwards [SobAlg.val_compH (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
    (contDiff_ncBlock_g contDiff_ncFR_MI a l) (ncBlock_g_zero ncFR_MI_zero a l)
    (ncFR_Tv G δ h0 hmono m v i)] with x hx
  rw [← ncFR_g_MI]
  exact congrArg _ hx

theorem ncFR_coef_inv (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a c : Fin (Module.finrank ℝ Euc4)) : ∀ᵐ x ∂cyl,
    ∑ l, ((if a = l then (1:ℝ) else 0) + H.val (ncFR_coef G δ h0 hmono m v i a l) x) *
      ((if l = c then (1:ℝ) else 0) + H.val (ncFR_coefI G δ h0 hmono m v i l c) x) =
        if a = c then 1 else 0 := by
  filter_upwards [ae_all_iff.2 fun l => ncFR_coef_val G δ h0 hmono m v i a l,
    ae_all_iff.2 fun l => ncFR_coefI_val G δ h0 hmono m v i l c] with x h1 h2
  simp only [h1, h2]
  rw [← ncFR_Jc_comp, ncGinv_ncGam, ncFR_Jc_id]

theorem ncFR_coef_inv' (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a c : Fin (Module.finrank ℝ Euc4)) : ∀ᵐ x ∂cyl,
    ∑ l, ((if a = l then (1:ℝ) else 0) + H.val (ncFR_coefI G δ h0 hmono m v i a l) x) *
      ((if l = c then (1:ℝ) else 0) + H.val (ncFR_coef G δ h0 hmono m v i l c) x) =
        if a = c then 1 else 0 := by
  filter_upwards [ae_all_iff.2 fun l => ncFR_coefI_val G δ h0 hmono m v i a l,
    ae_all_iff.2 fun l => ncFR_coef_val G δ h0 hmono m v i l c] with x h1 h2
  simp only [h1, h2]
  rw [← ncFR_Jc_comp, ncGam_ncGinv, ncFR_Jc_id]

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
lemma ncFR_val_fOp_i0k (J₀ : Euc4 →L[ℝ] Euc4) {i : Fin A.nd} {b : ℝ}
    (hb : ∀ p, jMat (X := sphere3) (A.center i) (sphere3.discPt (A.center i) (A.ε i) p)
      (EuclideanSpace.single 0 1) = b • EuclideanSpace.single 1 1)
    (y : (fibreBlocks A δ h0 hmono) 0) (k : Fin (Module.finrank ℝ Euc4)) :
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
def ncFR_Z (m : ℕ) (ξ : (blocks A δ h0 hmono) m) (i : Fin A.nd) (d : Fin 2)
    (l : Fin (Module.finrank ℝ Euc4)) : H (2 + m + 1) (le_refl (0:ℝ)) :=
  ∑ j, (G.D i j).op (2 + m + 1) (le_refl 0) (G.hcZ sphere3_chartsOnto d i j)
    (G.hsZ sphere3_chartsOnto d i j) (le_refl 0) (incT δ h0 hmono m (ξ.1 (j, l)))

lemma ncFR_val_Z (m : ℕ) (ξ : (blocks A δ h0 hmono) m) (i : Fin A.nd) (d : Fin 2)
    (l : Fin (Module.finrank ℝ Euc4)) :
    H.val (ncFR_Z G δ h0 hmono m ξ i d l) = ∑ j, (G.D i j).compMul
      (coefZ d (G.ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j)) (H.val (ξ.1 (j, l))) := by
  rw [ncFR_Z]
  refine (map_sum (valCLM (2 + m + 1) (le_refl 0)) _ _).trans
    (Finset.sum_congr rfl fun j _ => ?_)
  exact ChartChange.val_op (G.hcZ sphere3_chartsOnto d i j) (G.hsZ sphere3_chartsOnto d i j)
    (le_refl 0) _

/-- Multiplication by the entry `C_{al} = δ_{al} + (C - 1)_{al}` on `H^{(2+m)+1,0}`. -/
def ncFR_mulC (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ Euc4)) :
    H (2 + m + 1) (le_refl (0:ℝ)) →L[ℝ] H (2 + m + 1) (le_refl (0:ℝ)) :=
  (if a = l then (1:ℝ) else 0) • ContinuousLinearMap.id ℝ _ +
    ncFR_mulL (by omega) (by omega) le_rfl (ncFR_coef G δ h0 hmono m v i a l)

lemma ncFR_val_mulC (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ Euc4)) (u : H (2 + m + 1) (le_refl (0:ℝ))) :
    (H.val (ncFR_mulC G δ h0 hmono m v i a l u) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ((if a = l then (1:ℝ) else 0) + H.val (ncFR_coef G δ h0 hmono m v i a l) x) * H.val u x := by
  have e : ncFR_mulC G δ h0 hmono m v i a l u = (if a = l then (1:ℝ) else 0) • u +
      ncFR_mulL (by omega) (by omega) le_rfl (ncFR_coef G δ h0 hmono m v i a l) u := rfl
  rw [e]
  filter_upwards [val_add_ae ((if a = l then (1:ℝ) else 0) • u)
      (ncFR_mulL (by omega) (by omega) le_rfl (ncFR_coef G δ h0 hmono m v i a l) u),
    val_smul_ae (if a = l then (1:ℝ) else 0) u,
    ncFR_val_mulL (by omega) (by omega) le_rfl (ncFR_coef G δ h0 hmono m v i a l) u]
    with x h1 h2 h3
  rw [h1, h2, h3, smul_eq_mul]; ring

/-- `(∂_t χ) w_l + χ Z_{i,1,l}` in `H^{(2+m)+1,0}`. -/
def ncFR_X (m : ℕ) (ξ : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (l : Fin (Module.finrank ℝ Euc4)) : H (2 + m + 1) (le_refl (0:ℝ)) :=
  idCC.op (2 + m + 1) (le_refl 0) contDiff_dtChiP tsupport_dtChiP (le_refl 0)
      (incT δ h0 hmono m (ξ.1 (i, l))) +
    idCC.op (2 + m + 1) (le_refl 0) contDiff_chiP tsupport_chiP (le_refl 0)
      (ncFR_Z G δ h0 hmono m ξ i 1 l)

lemma ncFR_val_X (m : ℕ) (ξ : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (l : Fin (Module.finrank ℝ Euc4)) :
    (H.val (ncFR_X G δ h0 hmono m ξ i l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      dtChiP x * H.val (incT δ h0 hmono m (ξ.1 (i, l))) x +
        chiP x * H.val (ncFR_Z G δ h0 hmono m ξ i 1 l) x := by
  filter_upwards [val_add_ae (idCC.op (2 + m + 1) (le_refl 0) contDiff_dtChiP tsupport_dtChiP
      (le_refl 0) (incT δ h0 hmono m (ξ.1 (i, l))))
      (idCC.op (2 + m + 1) (le_refl 0) contDiff_chiP tsupport_chiP (le_refl 0)
        (ncFR_Z G δ h0 hmono m ξ i 1 l)),
    ChartChange.coeFn_op (D := idCC) contDiff_dtChiP tsupport_dtChiP (le_refl 0)
      (incT δ h0 hmono m (ξ.1 (i, l))),
    ChartChange.coeFn_op (D := idCC) contDiff_chiP tsupport_chiP (le_refl 0)
      (ncFR_Z G δ h0 hmono m ξ i 1 l)] with x h1 h2 h3
  rw [ncFR_X, h1, h2, h3]
  rfl

/-- The right side of `ncFR_blockEq`:
`2 ε_i y_a + ∑_l C_{al} Z_{i,0,l} + b ∑_l (J(0) C)_{al} ((∂_t χ) w_l + χ Z_{i,1,l})`. -/
def ncFR_F (m : ℕ) (v ξ : (blocks A δ h0 hmono) m) (i : Fin A.nd) (b : ℝ)
    (y : Fin (Module.finrank ℝ Euc4) → H (2 + m + 1) (le_refl (0:ℝ)))
    (a : Fin (Module.finrank ℝ Euc4)) : H (2 + m + 1) (le_refl (0:ℝ)) :=
  (2 * A.ε i) • y a + ∑ l, ncFR_mulC G δ h0 hmono m v i a l (ncFR_Z G δ h0 hmono m ξ i 0 l) +
    ∑ l, ∑ j, (b * Jc (jR4.J 0) a j) •
      ncFR_mulC G δ h0 hmono m v i j l (ncFR_X G δ h0 hmono m ξ i l)

lemma ncFR_val_F (m : ℕ) (v ξ : (blocks A δ h0 hmono) m) (i : Fin A.nd) (b : ℝ)
    (y : Fin (Module.finrank ℝ Euc4) → H (2 + m + 1) (le_refl (0:ℝ)))
    (a : Fin (Module.finrank ℝ Euc4)) :
    (H.val (ncFR_F G δ h0 hmono m v ξ i b y a) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      2 * A.ε i * H.val (y a) x +
        ∑ l, ((if a = l then (1:ℝ) else 0) + H.val (ncFR_coef G δ h0 hmono m v i a l) x) *
          H.val (ncFR_Z G δ h0 hmono m ξ i 0 l) x +
        ∑ l, ∑ j, b * Jc (jR4.J 0) a j *
          (((if j = l then (1:ℝ) else 0) + H.val (ncFR_coef G δ h0 hmono m v i j l) x) *
            (dtChiP x * H.val (incT δ h0 hmono m (ξ.1 (i, l))) x +
              chiP x * H.val (ncFR_Z G δ h0 hmono m ξ i 1 l) x)) := by
  rw [ncFR_F]
  filter_upwards [val_add_ae _ _, val_add_ae _ _, val_smul_ae _ _, ncFR_val_sum_ae _ _,
    ncFR_val_sum_ae _ _, ae_all_iff.2 fun l => ncFR_val_sum_ae Finset.univ fun j =>
      (b * Jc (jR4.J 0) a j) • ncFR_mulC G δ h0 hmono m v i j l (ncFR_X G δ h0 hmono m ξ i l),
    ae_all_iff.2 fun l => ncFR_val_mulC G δ h0 hmono m v i a l (ncFR_Z G δ h0 hmono m ξ i 0 l),
    ae_all_iff.2 fun (p : Fin (Module.finrank ℝ Euc4) × Fin (Module.finrank ℝ Euc4)) =>
      val_smul_ae (b * Jc (jR4.J 0) a p.2)
        (ncFR_mulC G δ h0 hmono m v i p.2 p.1 (ncFR_X G δ h0 hmono m ξ i p.1)),
    ae_all_iff.2 fun (p : Fin (Module.finrank ℝ Euc4) × Fin (Module.finrank ℝ Euc4)) =>
      ncFR_val_mulC G δ h0 hmono m v i p.2 p.1 (ncFR_X G δ h0 hmono m ξ i p.1),
    ae_all_iff.2 fun l => ncFR_val_X G δ h0 hmono m ξ i l] with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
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
theorem ncFR_blockEq (m : ℕ) (v ξ : (secSc A δ h0 hmono) m)
    (hL : (fibreBlocks A δ h0 hmono).toBase m (ncReg_L G δ h0 hmono m v.1 ξ.1) ∈
      range ((fibreBlocks A δ h0 hmono).toBase (m + 1)))
    (i : Fin A.nd) {b : ℝ}
    (hb : ∀ p, jMat (X := sphere3) (A.center i) (sphere3.discPt (A.center i) (A.ε i) p)
      (EuclideanSpace.single 0 1) = b • EuclideanSpace.single 1 1) :
    ∃ F : Fin (Module.finrank ℝ Euc4) → H (2 + m + 1) (le_refl (0:ℝ)), ∀ a, ∀ᵐ x ∂cyl,
      ∑ l, ((if a = l then (1:ℝ) else 0) + H.val (ncFR_coef G δ h0 hmono m v.1 i a l) x) *
          H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) x +
        ∑ l, (∑ j, b * Jc (jR4.J 0) a j *
            ((if j = l then (1:ℝ) else 0) + H.val (ncFR_coef G δ h0 hmono m v.1 i j l) x)) *
          H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) x =
        H.val (F a) x := by
  obtain ⟨f', hf'⟩ := hL
  have hξ0 : (blocks A δ h0 hmono).toBase m ξ.1 ∈ sectionSpace A δ h0 hmono := ξ.2
  have hε : A.ε i ≠ 0 := (A.ε_pos i).ne'
  refine ⟨ncFR_F G δ h0 hmono m v.1 ξ.1 i b fun a => inclH (le_refl 0)
    (Neck.δ_nonneg δ h0 hmono (m + 1)) (by omega) (Neck.δ_nonneg δ h0 hmono (m + 1))
      (f'.1 (i, 0, a)), fun a => ?_⟩
  -- the frozen operator on level `0`
  have hY : H.val (inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono (m + 1)) (by omega)
      (Neck.δ_nonneg δ h0 hmono (m + 1)) (f'.1 (i, 0, a)) :
        H (2 + m + 1) (le_refl (0:ℝ))) =
      H.val ((ncReg_L G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase m v.1)
        ((blocks A δ h0 hmono).toBase m ξ.1)).1 (i, 0, a) : H 2 (Neck.δ_nonneg δ h0 hmono 0)) := by
    change H.val (f'.1 (i, 0, a)) = _
    rw [← val_fibre_toBase (m + 1) f' (i, 0, a), hf', ncReg_toBase_L]
  set v0 := (blocks A δ h0 hmono).toBase m v.1 with hv0
  set ξ0 := (blocks A δ h0 hmono).toBase m ξ.1 with hx0
  set R := rOp sphere3_chartsOnto G δ h0 hmono ξ0 with hR
  set mf1 := ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M1 ncBlock_M1_zero
    (pr4 2) 0 v0 R with hmf1
  set mf2 := ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M2 ncBlock_M2_zero
    (pr4 2) 0 v0 (ncBlock_twL δ h0 hmono 0 R) with hmf2
  set PR := fOp δ h0 hmono (fun _ _ => idCC) (aPI A (jR4.J 0))
    (fun _ _ => contDiff_aP sphere3_chartsOnto (jR4.J 0) _ _ _ _ _ _)
    (fun _ _ => tsupport_aP (jR4.J 0) _ _ _ _ _ _) (srcP A) 0 R with hPR
  have hLd : (ncReg_L G δ h0 hmono 0 v0 ξ0).1 (i, 0, a) =
      (1 / 2 : ℝ) • (R.1 (i, 0, a) + PR.1 (i, 0, a)) +
        (1 / 2 : ℝ) • (mf1.1 (i, 0, a) + mf2.1 (i, 0, a)) := by
    have e : ncReg_L G δ h0 hmono 0 v0 ξ0 =
        linOp sphere3_chartsOnto G δ h0 hmono (jR4.J 0) ξ0 + (1 / 2 : ℝ) • (mf1 + mf2) := by
      simp only [ncReg_L, add_apply, smul_apply, ContinuousLinearMap.comp_apply]
      rw [ncBlock_linOpL_zero, ncBlock_rOpL_zero]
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
      ∑ l, b * Jc (jR4.J 0) a l * (chiP x * H.val (R.1 (i, 1, l)) x) := by
    rw [ncFR_val_fOp_i0k (jR4.J 0) hb R a]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun l => (b * Jc (jR4.J 0) a l) •
        idCC.compMul chiP (H.val (R.1 (i, 1, l))),
      ae_all_iff.2 fun l => Lp.coeFn_smul (b * Jc (jR4.J 0) a l)
        (idCC.compMul chiP (H.val (R.1 (i, 1, l)))),
      ae_all_iff.2 fun l => idCC.coeFn_compMul contDiff_chiP.continuous tsupport_chiP
        (H.val (R.1 (i, 1, l)))] with x h1 h2 h3
    rw [h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h2 l, Pi.smul_apply, h3 l, smul_eq_mul]
    rfl
  have hTWae : ∀ l, ∀ᵐ x ∂cyl, H.val ((ncBlock_twL δ h0 hmono 0 R).1 (i, 0, l)) x =
      b * (chiP x * H.val (R.1 (i, 1, l)) x) := fun l => by
    have e : H.val ((ncBlock_twL δ h0 hmono 0 R).1 (i, 0, l)) =
        b • idCC.compMul chiP (H.val (R.1 (i, 1, l))) := by
      refine (ncFR_val_fOp_i0k (ContinuousLinearMap.id ℝ Euc4) hb R l).trans ?_
      simp only [ncFR_Jc_id, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [e]
    filter_upwards [Lp.coeFn_smul b (idCC.compMul chiP (H.val (R.1 (i, 1, l)))),
      idCC.coeFn_compMul contDiff_chiP.continuous tsupport_chiP (H.val (R.1 (i, 1, l)))]
      with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    rfl
  have hZ : ∀ d l, H.val (zBlock sphere3_chartsOnto G δ h0 hmono (i, d, l) ξ0) =
      H.val (ncFR_Z G δ h0 hmono m ξ.1 i d l) := fun d l => by
    rw [val_zBlock, ncFR_val_Z]
    exact Finset.sum_congr rfl fun j _ => by rw [val_blocks_toBase]
  have hR0 : ∀ l, H.val (R.1 (i, 0, l)) = (A.ε i)⁻¹ •
      (H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) -
        H.val (ncFR_Z G δ h0 hmono m ξ.1 i 0 l)) := fun l => by
    change valCLM 2 (Neck.δ_nonneg δ h0 hmono 0) ((A.ε i)⁻¹ • (dH δ h0 hmono 0 (ξ0.1 (i, l)) -
      zBlock sphere3_chartsOnto G δ h0 hmono (i, 0, l) ξ0)) = _
    rw [map_smul, map_sub]
    congr 2
    · exact val_dsH_eq _ _ (val_blocks_toBase m ξ.1 (i, l))
    · exact hZ 0 l
  have hR1 : ∀ l, H.val (R.1 (i, 1, l)) = (A.ε i)⁻¹ •
      (H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) -
        H.val (ncFR_Z G δ h0 hmono m ξ.1 i 1 l)) := fun l => by
    change valCLM 2 (Neck.δ_nonneg δ h0 hmono 0) ((A.ε i)⁻¹ • (dH δ h0 hmono 1 (ξ0.1 (i, l)) -
      zBlock sphere3_chartsOnto G δ h0 hmono (i, 1, l) ξ0)) = _
    rw [map_smul, map_sub]
    congr 2
    · exact val_dtH_eq _ _ (val_blocks_toBase m ξ.1 (i, l))
    · exact hZ 1 l
  have hR0ae : ∀ l, ∀ᵐ x ∂cyl, H.val (R.1 (i, 0, l)) x = (A.ε i)⁻¹ *
      (H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) x -
        H.val (ncFR_Z G δ h0 hmono m ξ.1 i 0 l) x) := fun l => by
    rw [hR0 l]
    filter_upwards [Lp.coeFn_smul (A.ε i)⁻¹
        (H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) -
          H.val (ncFR_Z G δ h0 hmono m ξ.1 i 0 l)),
      Lp.coeFn_sub (H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))))
        (H.val (ncFR_Z G δ h0 hmono m ξ.1 i 0 l))] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    rfl
  have hR1ae : ∀ l, ∀ᵐ x ∂cyl, H.val (R.1 (i, 1, l)) x = (A.ε i)⁻¹ *
      (H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) x -
        H.val (ncFR_Z G δ h0 hmono m ξ.1 i 1 l) x) := fun l => by
    rw [hR1 l]
    filter_upwards [Lp.coeFn_smul (A.ε i)⁻¹
        (H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) -
          H.val (ncFR_Z G δ h0 hmono m ξ.1 i 1 l)),
      Lp.coeFn_sub (H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))))
        (H.val (ncFR_Z G δ h0 hmono m ξ.1 i 1 l))] with x h1 h2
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
  have hT : H.val (ncBlock_evalL sphere3_chartsOnto G δ h0 hmono 0 (pr4 2) i v0) =
      H.val (ncFR_Tv G δ h0 hmono m v.1 i) :=
    (ncBlock_val_evalL_toBase sphere3_chartsOnto G δ h0 hmono m (pr4 2) i v.1).symm
  have hm1ae := ncBlock_coeFn_mulFormL sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M1
    ncBlock_M1_zero (pr4 2) 0 v0 R (i, 0, a)
  have hm2ae := ncBlock_coeFn_mulFormL sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M2
    ncBlock_M2_zero (pr4 2) 0 v0 (ncBlock_twL δ h0 hmono 0 R) (i, 0, a)
  dsimp only at hm1ae hm2ae
  rw [hT] at hm1ae hm2ae
  filter_upwards [hYae, hPae, ae_all_iff.2 hTWae, ae_all_iff.2 hR0ae, ae_all_iff.2 hR1ae,
    ae_all_iff.2 hDtae, hm1ae, hm2ae,
    ae_all_iff.2 fun j => ae_all_iff.2 fun l => ncFR_coef_val G δ h0 hmono m v.1 i j l,
    ncFR_val_F G δ h0 hmono m v.1 ξ.1 i b (fun a => inclH (le_refl 0)
      (Neck.δ_nonneg δ h0 hmono (m + 1)) (by omega) (Neck.δ_nonneg δ h0 hmono (m + 1))
        (f'.1 (i, 0, a))) a] with x hY' hP' hTW' hR0' hR1' hDt' hm1' hm2' hc' hF'
  rw [hF']
  refine ncFR_alg a
    (fun j l => (if j = l then (1:ℝ) else 0) + H.val (ncFR_coef G δ h0 hmono m v.1 i j l) x)
    (Jc (jR4.J 0))
    (fun l => ncBlock_g ncBlock_M1 a l (H.val (ncFR_Tv G δ h0 hmono m v.1 i) x))
    (fun l => ncBlock_g ncBlock_M2 a l (H.val (ncFR_Tv G δ h0 hmono m v.1 i) x))
    (fun l => H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) x)
    (fun l => H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1.1 (i, l)))) x)
    (fun l => H.val (incT δ h0 hmono m (ξ.1.1 (i, l))) x)
    (fun l => H.val (ncFR_Z G δ h0 hmono m ξ.1 i 0 l) x)
    (fun l => H.val (ncFR_Z G δ h0 hmono m ξ.1 i 1 l) x)
    (fun l => H.val (R.1 (i, 0, l)) x) (fun l => H.val (R.1 (i, 1, l)) x)
    (fun l => H.val ((ncBlock_twL δ h0 hmono 0 R).1 (i, 0, l)) x)
    (A.ε i) b (chiP x) (dtChiP x) _ (H.val (PR.1 (i, 0, a)) x) (H.val (mf1.1 (i, 0, a)) x)
    (H.val (mf2.1 (i, 0, a)) x) hε (fun l => (ncFR_g_M1 _ a l).trans (hc' a l).symm)
    (fun l => by rw [ncFR_g_M2]; simp only [← hc']) hDt' hR0' hR1' hTW' hP' hm1' hm2' hY'

end Block

end GWMemoir
