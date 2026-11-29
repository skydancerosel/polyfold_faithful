import GWMemoir.S2IdxRep

/-!
# The zeroth-order difference `D f_u(0) − D_Z` as a block multiplier on every level

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) and Theorem 4.6 (p. 101) at `u = id` on `sphere3`, `J = jStd`.  In the chart of `S²`
at the centre `zᵢ` of disc `i`, the linearization `D f_u(0)` and the real Cauchy–Riemann
operator `D_Z` have the same first-order part (`GWMemoir.s2_conj_dbar`); their difference is
the multiplication of the rebuilt coordinates `rec_{i,l}` by

  `s2DfCoef i d k l = β · (∂_{c_l} P_{kd}(a, 0) − e_k*(R̃(x)(e_d) b_l))`,
  `R̃(x)(w) e = Z̃(x) e w + Ψ̃⁻¹ Z(φ⁻¹ x)(Ψ̃ e)(T w)`  (`s2RCL`).

These coefficients are smooth with support in `KP`, so the multiplication maps the section
blocks of level `n`, class `(3+n, δ_n)`, to the fibre blocks of level `n + 1`, class
`(3+n, δ_{n+1})` (`s2DfL n`).

* `s2RCL`, `s2RCL_apply`: the chart coefficient `R̃`;
* `contDiff_s2DfCoef`, `tsupport_s2DfCoef`;
* `s2DfL n`, `val_s2DfL`, `s2DfB` (level `0`), `coeFn_s2DfB`, **`toBase_s2DfL`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The chart coefficient -/

section Coef

variable (Z₀ : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2)

/-- **The zeroth-order chart coefficient** `R̃_z(x)(w) e = Z̃(x) e w + Ψ̃⁻¹ Z(y)(Ψ̃ e)(T_{z→y} w)`,
`y = φ_z⁻¹ x`. -/
def s2RCL (z : S2) (x w : E2) : E2 →L[ℝ] E2 :=
  (s2PsiInvC z x).comp (((1 / 2 : ℝ) • (fderiv ℝ (s2PsiC z) x w +
      J0C.comp (fderiv ℝ (s2PsiC z) x (s2J jStd z x w)))) +
    ((Z₀ (s2ci z x)).flip
      (tangentCoordChange 𝓘(ℝ, E2) z (s2ci z x) (s2ci z x) w)).comp (s2PsiC z x))

lemma s2RCL_apply (z : S2) (x w e : E2) :
    s2RCL Z₀ z x w e = s2ZC z x e w + s2PsiInvC z x (Z₀ (s2ci z x) (s2PsiC z x e)
      (tangentCoordChange 𝓘(ℝ, E2) z (s2ci z x) (s2ci z x) w)) := by
  simp only [s2RCL, s2ZC, ContinuousLinearMap.comp_apply, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.flip_apply, map_add, map_smul]

lemma contDiff_s2ZC_place (c : sphere3.S) (ε : ℝ) (e w : E2) :
    ContDiff ℝ ∞ fun p => s2ZC (c : S2) (sphere3.place c ε p) e w := by
  have hP := contDiff_s2PsiC (c : S2)
  have hdP : ContDiff ℝ ∞ (fderiv ℝ (s2PsiC (c : S2))) := hP.fderiv_right le_rfl
  have hpl := contDiff_place (X := sphere3) c ε
  have h1 : ContDiff ℝ ∞ fun x : E2 => fderiv ℝ (s2PsiC (c : S2)) x w e :=
    (hdP.clm_apply contDiff_const).clm_apply contDiff_const
  have h2 : ContDiff ℝ ∞ fun x : E2 =>
      J0C (fderiv ℝ (s2PsiC (c : S2)) x (s2J jStd (c : S2) x w) e) :=
    J0C.contDiff.comp ((hdP.clm_apply ((contDiff_s2J jStd (c : S2)).clm_apply
      contDiff_const)).clm_apply contDiff_const)
  have h3 : ContDiff ℝ ∞ fun x : E2 => s2ZC (c : S2) x e w :=
    (contDiff_s2PsiInvC (c : S2)).clm_apply ((h1.add h2).const_smul (1 / 2 : ℝ))
  exact h3.comp hpl

variable {Z₀}

lemma contDiff_s2Z₀_place (hZ : IsDiscSmooth Z₀) (c : sphere3.S) {ε : ℝ} (hε : 0 < ε)
    (e w : E2) :
    ContDiff ℝ ∞ fun p => s2PsiInvC (c : S2) (sphere3.place c ε p)
      (Z₀ (s2ci (c : S2) (sphere3.place c ε p)) (s2PsiC (c : S2) (sphere3.place c ε p) e)
        (tangentCoordChange 𝓘(ℝ, E2) (c : S2) (s2ci (c : S2) (sphere3.place c ε p))
          (s2ci (c : S2) (sphere3.place c ε p)) w)) := by
  have hpl := contDiff_place (X := sphere3) c ε
  set b := Module.finBasis ℝ C2
  have hsum : ∀ (y : sphere3.S) (c' : C2) (w' : E2),
      Z₀ y c' w' = ∑ m, b.repr c' m • Z₀ y (b m) w' := fun y c' w' => by
    conv_lhs => rw [← b.sum_repr c']
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply]
  have hZm : ∀ m, ContDiff ℝ ∞ fun p => Z₀ (s2ci (c : S2) (sphere3.place c ε p)) (b m)
      (tangentCoordChange 𝓘(ℝ, E2) (c : S2) (s2ci (c : S2) (sphere3.place c ε p))
        (s2ci (c : S2) (sphere3.place c ε p)) w) := fun m => hZ c ε hε (b m) w
  have ham : ∀ m, ContDiff ℝ ∞ fun p =>
      b.repr (s2PsiC (c : S2) (sphere3.place c ε p) e) m := fun m =>
    (b.coord m).toContinuousLinearMap.contDiff.comp
      (((contDiff_s2PsiC (c : S2)).comp hpl).clm_apply contDiff_const)
  have hin : ContDiff ℝ ∞ fun p =>
      Z₀ (s2ci (c : S2) (sphere3.place c ε p)) (s2PsiC (c : S2) (sphere3.place c ε p) e)
        (tangentCoordChange 𝓘(ℝ, E2) (c : S2) (s2ci (c : S2) (sphere3.place c ε p))
          (s2ci (c : S2) (sphere3.place c ε p)) w) := by
    have e1 := funext fun p : ℝ × ℝ => hsum (s2ci (c : S2) (sphere3.place c ε p))
      (s2PsiC (c : S2) (sphere3.place c ε p) e)
      (tangentCoordChange 𝓘(ℝ, E2) (c : S2) (s2ci (c : S2) (sphere3.place c ε p))
        (s2ci (c : S2) (sphere3.place c ε p)) w)
    rw [e1]
    exact ContDiff.sum fun m _ => (ham m).smul (hZm m)
  exact ((contDiff_s2PsiInvC (c : S2)).comp hpl).clm_apply hin

end Coef

/-! ## 2. The block coefficients -/

section Blocks

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {Z₀ : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2} (hZ : IsDiscSmooth Z₀)

variable (A Z₀) in
/-- **The coefficient of the difference** in the block `(i, d, k)` at the rebuilt coordinate `l`:
`β · (∂_{c_l} P_{kd}(a, 0) − e_k*(R̃(place p)(e_d) b_l))`. -/
def s2DfCoef (i : Fin A.nd) (d : Fin 2) (k l : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) : ℝ :=
  discCut p * (NcAny.pG (s2gP jStd (A.center i) (A.ε i) (s2BlkEps jStd A) k d) (Sum.inr l)
      (s2y0 p) -
    crd k (s2RCL Z₀ (A.center i) (sphere3.place (A.center i) (A.ε i) p)
      (EuclideanSpace.single d 1) (Module.finBasis ℝ E2 l)))

lemma contDiff_s2y0 : ContDiff ℝ ∞ s2y0 := by
  refine contDiff_pi.2 fun m => ?_
  cases m with
  | inl m => exact contDiff_s2aPt m
  | inr l => exact contDiff_const

include hZ in
lemma contDiff_s2DfCoef (i : Fin A.nd) (d : Fin 2) (k l : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (s2DfCoef A Z₀ i d k l) := by
  have hG := contDiff_s2gP jStd (A.center i) (A.ε i) _ (s2BlkEps_pos jStd A)
    (s2BlkEps_spec jStd A i) k d
  have h1 : ContDiff ℝ ∞ fun p => NcAny.pG (s2gP jStd (A.center i) (A.ε i) (s2BlkEps jStd A) k d)
      (Sum.inr l) (s2y0 p) := (NcAny.contDiff_pG hG _).comp contDiff_s2y0
  have h2 : ContDiff ℝ ∞ fun p => crd k (s2RCL Z₀ (A.center i)
      (sphere3.place (A.center i) (A.ε i) p) (EuclideanSpace.single d 1)
        (Module.finBasis ℝ E2 l)) := by
    have e : (fun p => crd k (s2RCL Z₀ (A.center i)
        (sphere3.place (A.center i) (A.ε i) p) (EuclideanSpace.single d 1)
          (Module.finBasis ℝ E2 l))) = fun p =>
        crdL k (s2ZC (A.center i) (sphere3.place (A.center i) (A.ε i) p)
          (Module.finBasis ℝ E2 l) (EuclideanSpace.single d 1)) +
        crdL k (s2PsiInvC (A.center i) (sphere3.place (A.center i) (A.ε i) p)
          (Z₀ (s2ci (A.center i) (sphere3.place (A.center i) (A.ε i) p))
            (s2PsiC (A.center i) (sphere3.place (A.center i) (A.ε i) p)
              (Module.finBasis ℝ E2 l))
            (tangentCoordChange 𝓘(ℝ, E2) (A.center i)
              (s2ci (A.center i) (sphere3.place (A.center i) (A.ε i) p))
              (s2ci (A.center i) (sphere3.place (A.center i) (A.ε i) p))
              (EuclideanSpace.single d 1)))) :=
      funext fun p => by erw [s2RCL_apply, map_add]; rfl
    rw [e]
    exact ((crdL k).contDiff.comp (contDiff_s2ZC_place (A.center i) (A.ε i) _ _)).add
      ((crdL k).contDiff.comp (contDiff_s2Z₀_place hZ (A.center i) (A.ε_pos i) _ _))
  exact contDiff_discCut.mul (h1.sub h2)

lemma tsupport_s2DfCoef (i : Fin A.nd) (d : Fin 2) (k l : Fin (Module.finrank ℝ E2)) :
    tsupport (s2DfCoef A Z₀ i d k l) ⊆ idCC.K :=
  (tsupport_mul_subset_left).trans tsupport_discCut_KP

/-! ## 3. The operator on every level -/

/-- The block `(i, d, k)` of the difference on level `n`:
`∑_l s2DfCoef i d k l · rec_{i,l}`, into `H^{3+n, δ_{n+1}}`. -/
def s2DfBlk (n : ℕ) (o : Ix A) :
    (blocks A δ h0 hmono) n →L[ℝ] H (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  ∑ l, ((inclH (Neck.δ_nonneg δ h0 hmono (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1))
      (by omega : 2 + (n + 1) ≤ 3 + n) le_rfl).comp
    (idCC.op (3 + n) (Neck.δ_nonneg δ h0 hmono n) (contDiff_s2DfCoef hZ o.1 o.2.1 o.2.2 l)
      (tsupport_s2DfCoef o.1 o.2.1 o.2.2 l) (Neck.δ_nonneg δ h0 hmono (n + 1)))).comp
        ((secProjL δ h0 hmono n (o.1, l)).comp
          (recOp sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono n))

/-- **The difference on level `n`**, from the section blocks of level `n` to the fibre blocks of
level `n + 1` (`0` on the neck blocks). -/
def s2DfL (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) (n + 1) :=
  (ContinuousLinearMap.pi fun o => s2DfBlk hA G δ h0 hmono hZ n o).prod 0

lemma val_s2DfL (n : ℕ) (v : (blocks A δ h0 hmono) n) (o : Ix A) :
    H.val ((s2DfL hA G δ h0 hmono hZ n v).1 o) =
      ∑ l, idCC.compMul (s2DfCoef A Z₀ o.1 o.2.1 o.2.2 l)
        (H.val ((recOp sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono n v).1 (o.1, l))) := by
  change H.val (s2DfBlk hA G δ h0 hmono hZ n o v) = _
  rw [s2DfBlk, _root_.sum_apply]
  refine (map_sum (valCLM (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1))) _ _).trans
    (Finset.sum_congr rfl fun l _ => ?_)
  exact ChartChange.val_op (contDiff_s2DfCoef hZ o.1 o.2.1 o.2.2 l)
    (tsupport_s2DfCoef o.1 o.2.1 o.2.2 l) (Neck.δ_nonneg δ h0 hmono (n + 1)) _

/-- The difference on level `0`, read in the fibre blocks of level `0`. -/
def s2DfB : (blocks A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 :=
  ((fibreBlocks A δ h0 hmono).incl 0).comp (s2DfL hA G δ h0 hmono hZ 0)

lemma val_s2DfB (v : (blocks A δ h0 hmono) 0) (o : Ix A) :
    H.val ((s2DfB hA G δ h0 hmono hZ v).1 o) =
      ∑ l, idCC.compMul (s2DfCoef A Z₀ o.1 o.2.1 o.2.2 l)
        (H.val ((recOp sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono 0 v).1 (o.1, l))) := by
  change H.val (((fibreBlocks A δ h0 hmono).toBase 1 (s2DfL hA G δ h0 hmono hZ 0 v)).1 o) = _
  rw [val_fibre_toBase, val_s2DfL]

lemma coeFn_s2DfB (v : (blocks A δ h0 hmono) 0) (o : Ix A) :
    (H.val ((s2DfB hA G δ h0 hmono hZ v).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ∑ l, s2DfCoef A Z₀ o.1 o.2.1 o.2.2 l x *
        H.val ((recOp sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono 0 v).1 (o.1, l)) x := by
  rw [val_s2DfB]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun l => idCC.compMul
      (s2DfCoef A Z₀ o.1 o.2.1 o.2.2 l)
        (H.val ((recOp sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono 0 v).1 (o.1, l))),
    ae_all_iff.2 fun l => idCC.coeFn_compMul (contDiff_s2DfCoef hZ o.1 o.2.1 o.2.2 l).continuous
      (tsupport_s2DfCoef o.1 o.2.1 o.2.2 l)
      (H.val ((recOp sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono 0 v).1 (o.1, l)))]
    with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => h2 l

/-- **The difference on level `n` agrees with level `0` along the inclusions.** -/
lemma toBase_s2DfL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase (n + 1) (s2DfL hA G δ h0 hmono hZ n v) =
      s2DfB hA G δ h0 hmono hZ ((blocks A δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_fibre_toBase (n + 1) _ o).trans ?_).trans (val_s2DfB hA G δ h0 hmono hZ _ o).symm
  rw [val_s2DfL]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← toBase_recOp sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono hnn n v,
    val_blocks_toBase]

end Blocks

end GWMemoir
