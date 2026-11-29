import GWMemoir.NcNodeMap
import GWMemoir.NcAnyReg

/-!
# The frozen Cauchy–Riemann operator near the nonconstant nodal map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102)
and Theorem 4.17 (p. 110), for the data of `GWMemoir.NcNodeBase` on two spheres joined at a node.

With the frame `𝒞(a, b)` of `GWMemoir.NcNodeBase`, `M₁ = 𝒞 − 1`, `M₂ = 𝒞 J(a + b) − J₀`, the
frozen operator at the blocks `p, v` is

  `L_{p,v} ξ = ½ (R + P_{J₀} R) ξ + ½ (M₁(p, v) R ξ + M₂(p, v) P R ξ)`  (`nregL`).

On the blocks, `D v + Ñ(v) = L_{p_u, v}(v + p_u)` (`nreg_NL_eq`).  In a disc chart a block `w`
of `ξ` solves `C ∂_s w + b J₀ C ∂_t w = F`, with `C = 𝒞(rec p, rec v)` (`nregBlockEq`):
`𝒞 J(a + b) = J₀ 𝒞` (`frm_conj`) makes the coefficient of `∂_t` equal to `b J₀ C`.  The entries
of `C` are `1 + H^{3+m}` functions with inverse of the same kind (`nregCoef_inv`), so the
difference-quotient argument `ncFR_core` gives one more derivative in every disc
(`nregDisc_up`).  The zeroth-order terms of the disc rows, which also read the neck blocks, are
taken on level `m` and read in `H^{(2+m)+1,0}` (`nregZ`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace NcNodeData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The coefficients of the frame -/

section Coef

variable (D : NcAnyData E)

/-- `𝒞(a, b)⁻¹ − 1`. -/
def nregMI (a b : E) : E →L[ℝ] E := frmInv D a b - ContinuousLinearMap.id ℝ E

lemma contDiff_nregMI : ContDiff ℝ ∞ (Function.uncurry (nregMI D)) := by
  have g1 : ContDiff ℝ ∞ fun p : E × E => (p.1 + p.2, p.1) :=
    (contDiff_fst.add contDiff_snd).prodMk contDiff_fst
  have g2 : ContDiff ℝ ∞ fun p : E × E => (p.1, (0 : E)) := contDiff_fst.prodMk contDiff_const
  have h1 := (contDiff_gammaFlat D.acs).comp g1
  have h2 := (contDiff_gammaFlat D.acs).comp g2
  exact (h1.clm_comp h2).sub contDiff_const

lemma nregMI_zero : nregMI D 0 0 = 0 := by
  simp only [nregMI, frmInv, add_zero, gammaFlat_self, ContinuousLinearMap.id_comp, sub_self]

lemma g_M1 (c₁ c₂ : Fin (Module.finrank ℝ E) → ℝ) (a l : Fin (Module.finrank ℝ E)) :
    (if a = l then (1 : ℝ) else 0) + ncAny_g (M1 D) a l (Sum.elim c₁ c₂) =
      Jc (frm D (ncAny_vec c₁) (ncAny_vec c₂)) a l := by
  simp only [ncAny_g, Sum.elim_comp_inl, Sum.elim_comp_inr, M1, NcJData.ncJ_Jc_sub,
    NcJData.ncJ_Jc_id]
  ring

lemma g_MI (c₁ c₂ : Fin (Module.finrank ℝ E) → ℝ) (a l : Fin (Module.finrank ℝ E)) :
    (if a = l then (1 : ℝ) else 0) + ncAny_g (nregMI D) a l (Sum.elim c₁ c₂) =
      Jc (frmInv D (ncAny_vec c₁) (ncAny_vec c₂)) a l := by
  simp only [ncAny_g, Sum.elim_comp_inl, Sum.elim_comp_inr, nregMI, NcJData.ncJ_Jc_sub,
    NcJData.ncJ_Jc_id]
  ring

/-- The coefficient of `P R`: `J₀ + M₂ = J₀ 𝒞`. -/
lemma g_M2 (c₁ c₂ : Fin (Module.finrank ℝ E) → ℝ) (a l : Fin (Module.finrank ℝ E)) :
    ncAny_g (M2 D) a l (Sum.elim c₁ c₂) =
      ∑ j, Jc D.J0 a j * Jc (frm D (ncAny_vec c₁) (ncAny_vec c₂)) j l - Jc D.J0 a l := by
  simp only [ncAny_g, Sum.elim_comp_inl, Sum.elim_comp_inr, M2, NcJData.ncJ_Jc_sub]
  rw [frm_conj, NcJData.ncJ_Jc_comp]

end Coef

/-! ## 2. The frozen operator -/

section Frozen

variable {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (N : NcNodeData E A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The frozen operator** on level `0` at the blocks `p, v`:
`L_{p,v} ξ = ½ (R + P_{J₀} R) ξ + ½ (M₁(p, v) R ξ + M₂(p, v) P R ξ)`. -/
def nregL (p v : (blocks A δ h0 hmono) 0) :
    (blocks A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 :=
  linOpN twoSpheres_chartsOnto G δ h0 hmono N.J0 + (1 / 2 : ℝ) •
    ((N.mulFormL δ h0 hmono (contDiff_M1 N.D) (M1_zero N.D) 0 p v).comp
        (rOpN twoSpheres_chartsOnto G δ h0 hmono) +
      (N.mulFormL δ h0 hmono (contDiff_M2 N.D) (M2_zero N.D) 0 p v).comp
        ((twN δ h0 hmono 0).comp (rOpN twoSpheres_chartsOnto G δ h0 hmono)))

/-- **`D v + Ñ(v) = L_{p_u, v}(v + p_u)`** on the blocks of level `0`. -/
theorem nreg_NL_eq (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi)
    (v : (blocks A δ h0 hmono) 0) :
    linOpN twoSpheres_chartsOnto G δ h0 hmono N.J0 v + N.NL G δ h0 hmono hA hδ 0 v =
      N.nregL G δ h0 hmono (N.Pu δ h0 hmono hA hδ 0) v (v + N.Pu δ h0 hmono hA hδ 0) := by
  simp only [NL, nregL, add_apply, smul_apply, ContinuousLinearMap.comp_apply, linOpNL_zero,
    rOpNL_zero, map_add, smul_add]
  abel

/-! ### The coefficients in a disc -/

/-- The rebuilt coordinates of `χ q` in the disc `i` at `x`, on level `m`. -/
def nregRec (m : ℕ) (q : (blocks A δ h0 hmono) m) (i : Fin A.nd) (x : ℝ × ℝ) :
    Fin (Module.finrank ℝ E) → ℝ :=
  fun l => H.val (N.recL δ h0 hmono m (i, l) q) x

/-- `C − 1 = 𝒞(rec p, rec v) − 1` in the disc `i`, entry `(a, l)`, read in `H^{(2+m)+1,0}`. -/
def nregCoef (m : ℕ) (p v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono m) (by omega) (Neck.δ_nonneg δ h0 hmono m)
    (N.coefH δ h0 hmono (contDiff_M1 N.D) (M1_zero N.D) m p v i a l)

/-- `C⁻¹ − 1`, the same way. -/
def nregCoefI (m : ℕ) (p v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono m) (by omega) (Neck.δ_nonneg δ h0 hmono m)
    (N.coefH δ h0 hmono (contDiff_nregMI N.D) (nregMI_zero N.D) m p v i a l)

lemma nregCoef_val (m : ℕ) (p v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E)) : ∀ᵐ x ∂cyl,
    (if a = l then (1 : ℝ) else 0) + H.val (N.nregCoef δ h0 hmono m p v i a l) x =
      Jc (frm N.D (ncAny_vec (N.nregRec δ h0 hmono m p i x))
        (ncAny_vec (N.nregRec δ h0 hmono m v i x))) a l := by
  filter_upwards [NcAny.val_compHV (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
    (contDiff_ncAny_g (contDiff_M1 N.D) a l) (ncAny_g_zero (M1_zero N.D) a l)
    (N.tup δ h0 hmono m p v i)] with x hx
  rw [N.val_tup] at hx
  rw [← g_M1 N.D _ _ a l]
  exact congrArg _ hx

lemma nregCoefI_val (m : ℕ) (p v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E)) : ∀ᵐ x ∂cyl,
    (if a = l then (1 : ℝ) else 0) + H.val (N.nregCoefI δ h0 hmono m p v i a l) x =
      Jc (frmInv N.D (ncAny_vec (N.nregRec δ h0 hmono m p i x))
        (ncAny_vec (N.nregRec δ h0 hmono m v i x))) a l := by
  filter_upwards [NcAny.val_compHV (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
    (contDiff_ncAny_g (contDiff_nregMI N.D) a l) (ncAny_g_zero (nregMI_zero N.D) a l)
    (N.tup δ h0 hmono m p v i)] with x hx
  rw [N.val_tup] at hx
  rw [← g_MI N.D _ _ a l]
  exact congrArg _ hx

theorem nregCoef_inv (m : ℕ) (p v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a c : Fin (Module.finrank ℝ E)) : ∀ᵐ x ∂cyl,
    ∑ l, ((if a = l then (1 : ℝ) else 0) + H.val (N.nregCoef δ h0 hmono m p v i a l) x) *
      ((if l = c then (1 : ℝ) else 0) + H.val (N.nregCoefI δ h0 hmono m p v i l c) x) =
        if a = c then 1 else 0 := by
  filter_upwards [ae_all_iff.2 fun l => N.nregCoef_val δ h0 hmono m p v i a l,
    ae_all_iff.2 fun l => N.nregCoefI_val δ h0 hmono m p v i l c] with x h1 h2
  simp only [h1, h2]
  rw [← NcJData.ncJ_Jc_comp, frm_frmInv, NcJData.ncJ_Jc_id]

theorem nregCoef_inv' (m : ℕ) (p v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a c : Fin (Module.finrank ℝ E)) : ∀ᵐ x ∂cyl,
    ∑ l, ((if a = l then (1 : ℝ) else 0) + H.val (N.nregCoefI δ h0 hmono m p v i a l) x) *
      ((if l = c then (1 : ℝ) else 0) + H.val (N.nregCoef δ h0 hmono m p v i l c) x) =
        if a = c then 1 else 0 := by
  filter_upwards [ae_all_iff.2 fun l => N.nregCoefI_val δ h0 hmono m p v i a l,
    ae_all_iff.2 fun l => N.nregCoef_val δ h0 hmono m p v i l c] with x h1 h2
  simp only [h1, h2]
  rw [← NcJData.ncJ_Jc_comp, frmInv_frm, NcJData.ncJ_Jc_id]

/-! ### The terms of the equation -/

variable {δ h0 hmono} in
/-- The projection term on the block `(i, 0, k)` for any `J₀`: `b χ ∑_l J₀_{kl} R_{i,1,l}`. -/
lemma nregVal_fOp_i0k (J₀ : E →L[ℝ] E) {i : Fin A.nd} {b : ℝ}
    (hb : ∀ p, jMat (X := twoSpheres) (A.center i) (twoSpheres.discPt (A.center i) (A.ε i) p)
      (EuclideanSpace.single 0 1) = b • EuclideanSpace.single 1 1)
    (y : (fibreBlocks A δ h0 hmono) 0) (k : Fin (Module.finrank ℝ E)) :
    H.val ((fOp δ h0 hmono (fun _ _ => idCC) (aPI A J₀)
      (fun _ _ => contDiff_aP twoSpheres_chartsOnto J₀ _ _ _ _ _ _)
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

/-- The zeroth-order term of the disc row `o` on the level-`m` blocks, read in `H^{(2+m)+1,0}`:
the disc blocks and the neck remainders through `H^{3+m,δ_m} ⊂ H^{(2+m)+1,0}`, and the neck
constants. -/
def nregZ (m : ℕ) (o : Ix A) : (blocks A δ h0 hmono) m →L[ℝ] H (2 + m + 1) (le_refl (0 : ℝ)) :=
  ∑ i', ((G.D o.1 i').op (2 + m + 1) (le_refl 0)
      (contDiff_coefZ twoSpheres_chartsOnto o.2.1 (G.ρ i') _ _ _ _ (G.hρ i'))
      (G.hsZ twoSpheres_chartsOnto o.2.1 o.1 i') (le_refl 0)).comp
        ((incT δ h0 hmono m).comp (secProjL δ h0 hmono m (i', o.2.2))) +
  ∑ j, ∑ a, ((G.Dn o.1 j a).op (2 + m + 1) (le_refl 0) (G.cN_smooth o.2.1 o.1 j a)
      (G.cN_supp o.2.1 o.1 j a) (le_refl 0)).comp
        ((Neck.shH 0 (G.θ a)).comp ((incT δ h0 hmono m).comp (neckWL δ h0 hmono m (j, o.2.2)))) +
  ∑ j, (neckCL δ h0 hmono m (j, o.2.2)).smulRight
    (toHdisc (contDiff_cstD twoSpheres_chartsOnto G o.2.1 o.1 j) (tsupport_cstD G o.2.1 o.1 j)
      (2 + m + 1) (le_refl 0))

lemma nregZ_valEqB (m : ℕ) (o : Ix A) :
    ValEqB m (nregZ G δ h0 hmono m o) (zBlockN twoSpheres_chartsOnto G δ h0 hmono o) := by
  refine ((ValEqB.sum _ fun i' => ?_).add (ValEqB.sum _ fun j => ValEqB.sum _ fun a => ?_)).add
    (ValEqB.sum _ fun j => ?_)
  · exact (valEq_op _ _ _).compB ((valEq_inclH _ _ _ _).compB (valEqB_secProjL δ h0 hmono m _))
  · exact (valEq_op _ _ _).compB ((valEq_shH _ _).compB
      ((valEq_inclH _ _ _ _).compB (valEqB_neckWL δ h0 hmono m _)))
  · exact valEqB_smulRight (neckCL_eq δ h0 hmono m _) (val_toHdisc_eq _ _)

lemma nregZ_val (m : ℕ) (o : Ix A) (ξ : (blocks A δ h0 hmono) m) :
    H.val (nregZ G δ h0 hmono m o ξ) =
      H.val (zBlockN twoSpheres_chartsOnto G δ h0 hmono o ((blocks A δ h0 hmono).toBase m ξ)) :=
  nregZ_valEqB G δ h0 hmono m o ξ

/-- Multiplication by the entry `C_{al} = δ_{al} + (C - 1)_{al}` on `H^{(2+m)+1,0}`. -/
def nregMulC (m : ℕ) (p v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E)) :
    H (2 + m + 1) (le_refl (0 : ℝ)) →L[ℝ] H (2 + m + 1) (le_refl (0 : ℝ)) :=
  (if a = l then (1 : ℝ) else 0) • ContinuousLinearMap.id ℝ _ +
    ncFR_mulL (by omega) (by omega) le_rfl (N.nregCoef δ h0 hmono m p v i a l)

lemma nregVal_mulC (m : ℕ) (p v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E)) (u : H (2 + m + 1) (le_refl (0 : ℝ))) :
    (H.val (N.nregMulC δ h0 hmono m p v i a l u) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ((if a = l then (1 : ℝ) else 0) + H.val (N.nregCoef δ h0 hmono m p v i a l) x) *
        H.val u x := by
  have e : N.nregMulC δ h0 hmono m p v i a l u = (if a = l then (1 : ℝ) else 0) • u +
      ncFR_mulL (by omega) (by omega) le_rfl (N.nregCoef δ h0 hmono m p v i a l) u := rfl
  rw [e]
  filter_upwards [val_add_ae ((if a = l then (1 : ℝ) else 0) • u)
      (ncFR_mulL (by omega) (by omega) le_rfl (N.nregCoef δ h0 hmono m p v i a l) u),
    val_smul_ae (if a = l then (1 : ℝ) else 0) u,
    ncFR_val_mulL (by omega) (by omega) le_rfl (N.nregCoef δ h0 hmono m p v i a l) u]
    with x h1 h2 h3
  rw [h1, h2, h3, smul_eq_mul]; ring

/-- `(∂_t χ) w_l + χ Z_{i,1,l}` in `H^{(2+m)+1,0}`. -/
def nregX (m : ℕ) (ξ : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (l : Fin (Module.finrank ℝ E)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  idCC.op (2 + m + 1) (le_refl 0) contDiff_dtChiP tsupport_dtChiP (le_refl 0)
      (incT δ h0 hmono m (ξ.1 (i, l))) +
    idCC.op (2 + m + 1) (le_refl 0) contDiff_chiP tsupport_chiP (le_refl 0)
      (nregZ G δ h0 hmono m (i, 1, l) ξ)

lemma nregVal_X (m : ℕ) (ξ : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (l : Fin (Module.finrank ℝ E)) :
    (H.val (nregX G δ h0 hmono m ξ i l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      dtChiP x * H.val (incT δ h0 hmono m (ξ.1 (i, l))) x +
        chiP x * H.val (nregZ G δ h0 hmono m (i, 1, l) ξ) x := by
  filter_upwards [val_add_ae (idCC.op (2 + m + 1) (le_refl 0) contDiff_dtChiP tsupport_dtChiP
      (le_refl 0) (incT δ h0 hmono m (ξ.1 (i, l))))
      (idCC.op (2 + m + 1) (le_refl 0) contDiff_chiP tsupport_chiP (le_refl 0)
        (nregZ G δ h0 hmono m (i, 1, l) ξ)),
    ChartChange.coeFn_op (D := idCC) contDiff_dtChiP tsupport_dtChiP (le_refl 0)
      (incT δ h0 hmono m (ξ.1 (i, l))),
    ChartChange.coeFn_op (D := idCC) contDiff_chiP tsupport_chiP (le_refl 0)
      (nregZ G δ h0 hmono m (i, 1, l) ξ)] with x h1 h2 h3
  rw [nregX, h1, h2, h3]
  rfl

/-- The right side of `nregBlockEq`:
`2 ε_i y_a + ∑_l C_{al} Z_{i,0,l} + b ∑_l (J₀ C)_{al} ((∂_t χ) w_l + χ Z_{i,1,l})`. -/
def nregF (m : ℕ) (p v ξ : (blocks A δ h0 hmono) m) (i : Fin A.nd) (b : ℝ)
    (y : Fin (Module.finrank ℝ E) → H (2 + m + 1) (le_refl (0 : ℝ)))
    (a : Fin (Module.finrank ℝ E)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  (2 * A.ε i) • y a +
    ∑ l, N.nregMulC δ h0 hmono m p v i a l (nregZ G δ h0 hmono m (i, 0, l) ξ) +
    ∑ l, ∑ j, (b * Jc N.J0 a j) •
      N.nregMulC δ h0 hmono m p v i j l (nregX G δ h0 hmono m ξ i l)

lemma nregVal_F (m : ℕ) (p v ξ : (blocks A δ h0 hmono) m) (i : Fin A.nd) (b : ℝ)
    (y : Fin (Module.finrank ℝ E) → H (2 + m + 1) (le_refl (0 : ℝ)))
    (a : Fin (Module.finrank ℝ E)) :
    (H.val (N.nregF G δ h0 hmono m p v ξ i b y a) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      2 * A.ε i * H.val (y a) x +
        ∑ l, ((if a = l then (1 : ℝ) else 0) + H.val (N.nregCoef δ h0 hmono m p v i a l) x) *
          H.val (nregZ G δ h0 hmono m (i, 0, l) ξ) x +
        ∑ l, ∑ j, b * Jc N.J0 a j *
          (((if j = l then (1 : ℝ) else 0) + H.val (N.nregCoef δ h0 hmono m p v i j l) x) *
            (dtChiP x * H.val (incT δ h0 hmono m (ξ.1 (i, l))) x +
              chiP x * H.val (nregZ G δ h0 hmono m (i, 1, l) ξ) x)) := by
  rw [nregF]
  filter_upwards [val_add_ae _ _, val_add_ae _ _, val_smul_ae _ _,
    NcAnyData.ncFR_val_sum_ae _ _, NcAnyData.ncFR_val_sum_ae _ _,
    ae_all_iff.2 fun l => NcAnyData.ncFR_val_sum_ae Finset.univ fun j =>
      (b * Jc N.J0 a j) • N.nregMulC δ h0 hmono m p v i j l (nregX G δ h0 hmono m ξ i l),
    ae_all_iff.2 fun l =>
      N.nregVal_mulC δ h0 hmono m p v i a l (nregZ G δ h0 hmono m (i, 0, l) ξ),
    ae_all_iff.2 fun (q : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) =>
      val_smul_ae (b * Jc N.J0 a q.2)
        (N.nregMulC δ h0 hmono m p v i q.2 q.1 (nregX G δ h0 hmono m ξ i q.1)),
    ae_all_iff.2 fun (q : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) =>
      N.nregVal_mulC δ h0 hmono m p v i q.2 q.1 (nregX G δ h0 hmono m ξ i q.1),
    ae_all_iff.2 fun l => nregVal_X G δ h0 hmono m ξ i l] with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rw [h1, h2, h3, h4, h5, smul_eq_mul]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun l _ => h7 l
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [h6 l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h8 (l, j), smul_eq_mul, h9 (l, j), h10 l]

/-! ### The equation in a disc chart -/

/-- **The equation in the disc `i`**: if `L_{p,v} ξ` is on level `m + 1`, the disc block
`w = ξ_i` satisfies `C ∂_s w + b J₀ C ∂_t w = F` with `F` of class `H^{(2+m)+1,0}`. -/
theorem nregBlockEq (m : ℕ) (p v ξ : (blocks A δ h0 hmono) m)
    (hχ : ∀ jk, idCC.compMul chiP (H.val (((blocks A δ h0 hmono).toBase m ξ).1 jk)) =
      H.val (((blocks A δ h0 hmono).toBase m ξ).1 jk))
    (f' : (fibreBlocks A δ h0 hmono) (m + 1))
    (hf' : (fibreBlocks A δ h0 hmono).toBase (m + 1) f' =
      N.nregL G δ h0 hmono ((blocks A δ h0 hmono).toBase m p) ((blocks A δ h0 hmono).toBase m v)
        ((blocks A δ h0 hmono).toBase m ξ))
    (i : Fin A.nd) {b : ℝ}
    (hb : ∀ q, jMat (X := twoSpheres) (A.center i) (twoSpheres.discPt (A.center i) (A.ε i) q)
      (EuclideanSpace.single 0 1) = b • EuclideanSpace.single 1 1) :
    ∃ F : Fin (Module.finrank ℝ E) → H (2 + m + 1) (le_refl (0 : ℝ)), ∀ a, ∀ᵐ x ∂cyl,
      ∑ l, ((if a = l then (1 : ℝ) else 0) + H.val (N.nregCoef δ h0 hmono m p v i a l) x) *
          H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1 (i, l)))) x +
        ∑ l, (∑ j, b * Jc N.J0 a j *
            ((if j = l then (1 : ℝ) else 0) + H.val (N.nregCoef δ h0 hmono m p v i j l) x)) *
          H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1 (i, l)))) x =
        H.val (F a) x := by
  have hε : A.ε i ≠ 0 := (A.ε_pos i).ne'
  refine ⟨N.nregF G δ h0 hmono m p v ξ i b fun a => inclH (le_refl 0)
    (Neck.δ_nonneg δ h0 hmono (m + 1)) (by omega) (Neck.δ_nonneg δ h0 hmono (m + 1))
      (f'.1 (i, 0, a)), fun a => ?_⟩
  set p0 := (blocks A δ h0 hmono).toBase m p with hp0
  set v0 := (blocks A δ h0 hmono).toBase m v with hv0
  set ξ0 := (blocks A δ h0 hmono).toBase m ξ with hx0
  -- the frozen operator on level `0`
  have hY : H.val (inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono (m + 1)) (by omega)
      (Neck.δ_nonneg δ h0 hmono (m + 1)) (f'.1 (i, 0, a)) :
        H (2 + m + 1) (le_refl (0 : ℝ))) =
      H.val ((N.nregL G δ h0 hmono p0 v0 ξ0).1 (i, 0, a) :
        H 2 (Neck.δ_nonneg δ h0 hmono 0)) := by
    change H.val (f'.1 (i, 0, a)) = _
    rw [← val_fibre_toBase (m + 1) f' (i, 0, a), hf']
  set R := rOpN twoSpheres_chartsOnto G δ h0 hmono ξ0 with hR
  set mf1 := N.mulFormL δ h0 hmono (contDiff_M1 N.D) (M1_zero N.D) 0 p0 v0 R with hmf1
  set mf2 := N.mulFormL δ h0 hmono (contDiff_M2 N.D) (M2_zero N.D) 0 p0 v0
      (twN δ h0 hmono 0 R) with hmf2
  set PR := fOp δ h0 hmono (fun _ _ => idCC) (aPI A N.J0)
    (fun _ _ => contDiff_aP twoSpheres_chartsOnto N.J0 _ _ _ _ _ _)
    (fun _ _ => tsupport_aP N.J0 _ _ _ _ _ _) (srcP A) 0 R with hPR
  have hLd : (N.nregL G δ h0 hmono p0 v0 ξ0).1 (i, 0, a) =
      (1 / 2 : ℝ) • (R.1 (i, 0, a) + PR.1 (i, 0, a)) +
        (1 / 2 : ℝ) • (mf1.1 (i, 0, a) + mf2.1 (i, 0, a)) := rfl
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
      ∑ l, b * Jc N.J0 a l * (chiP x * H.val (R.1 (i, 1, l)) x) := by
    rw [nregVal_fOp_i0k N.J0 hb R a]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun l => (b * Jc N.J0 a l) •
        idCC.compMul chiP (H.val (R.1 (i, 1, l))),
      ae_all_iff.2 fun l => Lp.coeFn_smul (b * Jc N.J0 a l)
        (idCC.compMul chiP (H.val (R.1 (i, 1, l)))),
      ae_all_iff.2 fun l => idCC.coeFn_compMul contDiff_chiP.continuous tsupport_chiP
        (H.val (R.1 (i, 1, l)))] with x h1 h2 h3
    rw [h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h2 l, Pi.smul_apply, h3 l, smul_eq_mul]
    rfl
  have hTWae : ∀ l, ∀ᵐ x ∂cyl, H.val ((twN δ h0 hmono 0 R).1 (i, 0, l)) x =
      b * (chiP x * H.val (R.1 (i, 1, l)) x) := fun l => by
    have e : H.val ((twN δ h0 hmono 0 R).1 (i, 0, l)) =
        b • idCC.compMul chiP (H.val (R.1 (i, 1, l))) := by
      refine (nregVal_fOp_i0k (ContinuousLinearMap.id ℝ E) hb R l).trans ?_
      simp only [NcJData.ncJ_Jc_id, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [e]
    filter_upwards [Lp.coeFn_smul b (idCC.compMul chiP (H.val (R.1 (i, 1, l)))),
      idCC.coeFn_compMul contDiff_chiP.continuous tsupport_chiP (H.val (R.1 (i, 1, l)))]
      with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    rfl
  have hZ : ∀ d l, H.val (zBlockN twoSpheres_chartsOnto G δ h0 hmono (i, d, l) ξ0) =
      H.val (nregZ G δ h0 hmono m (i, d, l) ξ) := fun d l =>
    (nregZ_val G δ h0 hmono m (i, d, l) ξ).symm
  have hR0 : ∀ l, H.val (R.1 (i, 0, l)) = (A.ε i)⁻¹ •
      (H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1 (i, l)))) -
        H.val (nregZ G δ h0 hmono m (i, 0, l) ξ)) := fun l => by
    change valCLM 2 (Neck.δ_nonneg δ h0 hmono 0) ((A.ε i)⁻¹ • (dH δ h0 hmono 0 (ξ0.1 (i, l)) -
      zBlockN twoSpheres_chartsOnto G δ h0 hmono (i, 0, l) ξ0)) = _
    rw [map_smul, map_sub]
    congr 2
    · exact val_dsH_eq _ _ (val_blocks_toBase m ξ (i, l))
    · exact hZ 0 l
  have hR1 : ∀ l, H.val (R.1 (i, 1, l)) = (A.ε i)⁻¹ •
      (H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1 (i, l)))) -
        H.val (nregZ G δ h0 hmono m (i, 1, l) ξ)) := fun l => by
    change valCLM 2 (Neck.δ_nonneg δ h0 hmono 0) ((A.ε i)⁻¹ • (dH δ h0 hmono 1 (ξ0.1 (i, l)) -
      zBlockN twoSpheres_chartsOnto G δ h0 hmono (i, 1, l) ξ0)) = _
    rw [map_smul, map_sub]
    congr 2
    · exact val_dtH_eq _ _ (val_blocks_toBase m ξ (i, l))
    · exact hZ 1 l
  have hR0ae : ∀ l, ∀ᵐ x ∂cyl, H.val (R.1 (i, 0, l)) x = (A.ε i)⁻¹ *
      (H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1 (i, l)))) x -
        H.val (nregZ G δ h0 hmono m (i, 0, l) ξ) x) := fun l => by
    rw [hR0 l]
    filter_upwards [Lp.coeFn_smul (A.ε i)⁻¹
        (H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1 (i, l)))) -
          H.val (nregZ G δ h0 hmono m (i, 0, l) ξ)),
      Lp.coeFn_sub (H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1 (i, l)))))
        (H.val (nregZ G δ h0 hmono m (i, 0, l) ξ))] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    rfl
  have hR1ae : ∀ l, ∀ᵐ x ∂cyl, H.val (R.1 (i, 1, l)) x = (A.ε i)⁻¹ *
      (H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1 (i, l)))) x -
        H.val (nregZ G δ h0 hmono m (i, 1, l) ξ) x) := fun l => by
    rw [hR1 l]
    filter_upwards [Lp.coeFn_smul (A.ε i)⁻¹
        (H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1 (i, l)))) -
          H.val (nregZ G δ h0 hmono m (i, 1, l) ξ)),
      Lp.coeFn_sub (H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1 (i, l)))))
        (H.val (nregZ G δ h0 hmono m (i, 1, l) ξ))] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    rfl
  -- `∂_t w = (∂_t χ) w + χ ∂_t w`, from `w = χ w`
  have hDtae : ∀ l, ∀ᵐ x ∂cyl,
      H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1 (i, l)))) x =
        dtChiP x * H.val (incT δ h0 hmono m (ξ.1 (i, l))) x +
          chiP x * H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1 (i, l)))) x :=
      fun l => by
    have h := val_dtH_of_chiP (ξ0.1 (i, l)) (hχ (i, l))
    have e1 : H.val (dtH 2 (Neck.δ_nonneg δ h0 hmono 0) (ξ0.1 (i, l))) =
        H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1 (i, l)))) :=
      val_dtH_eq _ _ (val_blocks_toBase m ξ (i, l))
    have e2 : H.val (ξ0.1 (i, l)) = H.val (incT δ h0 hmono m (ξ.1 (i, l))) :=
      val_blocks_toBase m ξ (i, l)
    rw [e1, e2] at h
    nth_rw 1 [h]
    filter_upwards [Lp.coeFn_add (idCC.compMul dtChiP (H.val (incT δ h0 hmono m (ξ.1 (i, l)))))
        (idCC.compMul chiP
          (H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1 (i, l)))))),
      idCC.coeFn_compMul contDiff_dtChiP.continuous tsupport_dtChiP
        (H.val (incT δ h0 hmono m (ξ.1 (i, l)))),
      idCC.coeFn_compMul contDiff_chiP.continuous tsupport_chiP
        (H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1 (i, l)))))] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    rfl
  -- the multiplication terms, with the rebuilt coordinates read on level `m`
  have hm1ae := N.coeFn_mulFormL δ h0 hmono (contDiff_M1 N.D) (M1_zero N.D) 0 p0 v0 R (i, 0, a)
  have hm2ae := N.coeFn_mulFormL δ h0 hmono (contDiff_M2 N.D) (M2_zero N.D) 0 p0 v0
    (twN δ h0 hmono 0 R) (i, 0, a)
  dsimp only at hm1ae hm2ae
  simp only [hp0, hv0, ← N.val_recL_toBase δ h0 hmono m] at hm1ae hm2ae
  filter_upwards [hYae, hPae, ae_all_iff.2 hTWae, ae_all_iff.2 hR0ae, ae_all_iff.2 hR1ae,
    ae_all_iff.2 hDtae, hm1ae, hm2ae,
    ae_all_iff.2 fun j => ae_all_iff.2 fun l => N.nregCoef_val δ h0 hmono m p v i j l,
    N.nregVal_F G δ h0 hmono m p v ξ i b (fun a => inclH (le_refl 0)
      (Neck.δ_nonneg δ h0 hmono (m + 1)) (by omega) (Neck.δ_nonneg δ h0 hmono (m + 1))
        (f'.1 (i, 0, a))) a] with x hY' hP' hTW' hR0' hR1' hDt' hm1' hm2' hc' hF'
  rw [hF']
  refine ncFR_alg a
    (fun j l => (if j = l then (1 : ℝ) else 0) + H.val (N.nregCoef δ h0 hmono m p v i j l) x)
    (Jc N.J0)
    (fun l => ncAny_g (M1 N.D) a l (Sum.elim (N.nregRec δ h0 hmono m p i x)
      (N.nregRec δ h0 hmono m v i x)))
    (fun l => ncAny_g (M2 N.D) a l (Sum.elim (N.nregRec δ h0 hmono m p i x)
      (N.nregRec δ h0 hmono m v i x)))
    (fun l => H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1 (i, l)))) x)
    (fun l => H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (ξ.1 (i, l)))) x)
    (fun l => H.val (incT δ h0 hmono m (ξ.1 (i, l))) x)
    (fun l => H.val (nregZ G δ h0 hmono m (i, 0, l) ξ) x)
    (fun l => H.val (nregZ G δ h0 hmono m (i, 1, l) ξ) x)
    (fun l => H.val (R.1 (i, 0, l)) x) (fun l => H.val (R.1 (i, 1, l)) x)
    (fun l => H.val ((twN δ h0 hmono 0 R).1 (i, 0, l)) x)
    (A.ε i) b (chiP x) (dtChiP x) _ (H.val (PR.1 (i, 0, a)) x) (H.val (mf1.1 (i, 0, a)) x)
    (H.val (mf2.1 (i, 0, a)) x) hε (fun l => (g_M1 N.D _ _ a l).trans (hc' a l).symm)
    (fun l => by rw [g_M2]; simp only [← hc']) hDt' hR0' hR1' hTW' hP' hm1' hm2' hY'

/-- **Each disc block is of class `H^{4+m,0}`** when `L_{p,v} ξ` is on level `m + 1`. -/
theorem nregDisc_up (m : ℕ) (p v ξ : (blocks A δ h0 hmono) m)
    (hχ : ∀ jk, idCC.compMul chiP (H.val (((blocks A δ h0 hmono).toBase m ξ).1 jk)) =
      H.val (((blocks A δ h0 hmono).toBase m ξ).1 jk))
    (f' : (fibreBlocks A δ h0 hmono) (m + 1))
    (hf' : (fibreBlocks A δ h0 hmono).toBase (m + 1) f' =
      N.nregL G δ h0 hmono ((blocks A δ h0 hmono).toBase m p) ((blocks A δ h0 hmono).toBase m v)
        ((blocks A δ h0 hmono).toBase m ξ))
    (i : Fin A.nd) (l : Fin (Module.finrank ℝ E)) :
    ∃ u : H (2 + m + 2) (le_refl (0 : ℝ)), H.val u = H.val (ξ.1 (i, l)) := by
  obtain ⟨b, hb2, hb⟩ := jMat_disc_const_two (A.center i) (A.ε i)
  obtain ⟨F, hF⟩ := N.nregBlockEq G δ h0 hmono m p v ξ hχ f' hf' i hb
  obtain ⟨u, hu⟩ := ncFR_core (k := 2 + m) (by omega) (ncFR_hasMul m)
    (fun a j => b * Jc N.J0 a j) (isCxMat_Jc (N.D.acs.sq 0) hb2)
    (N.nregCoef δ h0 hmono m p v i) (N.nregCoefI δ h0 hmono m p v i)
    (N.nregCoef_inv δ h0 hmono m p v i) (N.nregCoef_inv' δ h0 hmono m p v i)
    (fun l => incT δ h0 hmono m (ξ.1 (i, l))) F hF l
  exact ⟨u, hu⟩

/-- On the representative of a section, the disc blocks satisfy `w = χ w`. -/
lemma nreg_chiP_of_rep {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) 0}
    (hr : IsRep η v) (jk : Fin A.nd × Fin (Module.finrank ℝ E)) :
    idCC.compMul chiP (H.val (v.1 jk)) = H.val (v.1 jk) := by
  obtain ⟨i, k⟩ := jk
  refine Lp.ext ?_
  filter_upwards [idCC.coeFn_compMul contDiff_chiP.continuous tsupport_chiP (H.val (v.1 (i, k))),
    hr.1 i k] with x h1 h2
  rw [h1]
  change chiP x * H.val (discBlock v i k) x = H.val (discBlock v i k) x
  rw [h2, discRep, ← mul_assoc, mul_comm (chiP x), discCut_mul_chiP]

end Frozen

end NcNodeData

end GWMemoir
