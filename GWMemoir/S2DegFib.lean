import GWMemoir.S2DegSec
import GWMemoir.S2FrFibIso

/-!
# The fibre at a smooth centre: `(0,1)`-forms with values in `u*TS²` and in `O(k)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118)
and Theorem 4.6 (p. 101), on `sphere3`, `Q = S²`, `J = jStd`.  For a smooth centre `u` with
`P_k = P₂ ∘ u` (for `u = u_d`, `k = 2d`), `ξ ↦ Ψ_u ∘ ξ` carries the `(0,1)`-forms along `u` with
values in `u*TS²` onto the `(0,1)`-forms with values in `ker P_k`, since `Ψ(u y)` is complex
linear and `Ψ(u y)⁻¹` is complex linear and kills `im P₂(u y)`.

* `degKL n`, `degLL n`: the block operators `ξ ↦ Ψ_u ∘ ξ`, `ζ ↦ Ψ_u⁻¹ ∘ ζ` on the fibre blocks,
  with the coefficients of `GWMemoir.S2Deg.degTL`, `degSL`;
* **`degK_isFormRep`**, **`degL_isFormRep`**: they represent `ξ ↦ Ψ_u ∘ ξ`, `ζ ↦ Ψ_u⁻¹ ∘ ζ`;
* **`degFibIso`**: an sc-isomorphism from the fibre at `u` onto the forms with values in
  `ker P_k` of `GWMemoir.iokFib` (the target of `okOp k`); `degFibIso_isFormRep`;
* **`powFibIso`**: the case `u = u_d`, `k = 2d`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Deg

/-! ## 1. The block operators on the fibre -/

section Blocks

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  (A : SectionAtlas (E := E2) sphere3 u) (hA : DiscsInCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

include hu hA

/-- The block `(i, d, k)` of `ξ ↦ Ψ_u ∘ ξ` on level `n`. -/
def degKBlk (n : ℕ) (o : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ C2)) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ l, (idCC.op (2 + n) (Neck.δ_nonneg δ h0 hmono n) (contDiff_degCT hu A hA o.1 o.2.2 l)
      (tsupport_degCT hu A hA o.1 o.2.2 l) (Neck.δ_nonneg δ h0 hmono n)).comp
        ((ContinuousLinearMap.proj ((o.1, o.2.1, l) : Ix A)).comp (ContinuousLinearMap.fst ℝ _ _))

/-- The block `(i, d, l)` of `ζ ↦ Ψ_u⁻¹ ∘ ζ` on level `n`. -/
def degLBlk (n : ℕ) (o : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E2)) :
    (fibreBlocks (cAtlas A) δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ k, (idCC.op (2 + n) (Neck.δ_nonneg δ h0 hmono n) (contDiff_degCS hu A hA o.1 o.2.2 k)
      (tsupport_degCS hu A hA o.1 o.2.2 k) (Neck.δ_nonneg δ h0 hmono n)).comp
        ((ContinuousLinearMap.proj ((o.1, o.2.1, k) : Ix (cAtlas A))).comp
          (ContinuousLinearMap.fst ℝ _ _))

/-- **`ξ ↦ Ψ_u ∘ ξ` on the fibre blocks of level `n`**, `0` on the neck blocks. -/
def degKL (n : ℕ) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks (cAtlas A) δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => degKBlk hu A hA δ h0 hmono n o).prod 0

/-- **`ζ ↦ Ψ_u⁻¹ ∘ ζ` on the fibre blocks of level `n`**, `0` on the neck blocks. -/
def degLL (n : ℕ) :
    (fibreBlocks (cAtlas A) δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => degLBlk hu A hA δ h0 hmono n o).prod 0

lemma val_degKL (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n)
    (o : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ C2)) :
    H.val ((degKL hu A hA δ h0 hmono n v).1 o) =
      ∑ l, idCC.compMul (degCT A o.1 o.2.2 l) (H.val (v.1 (o.1, o.2.1, l))) := by
  change H.val (degKBlk hu A hA δ h0 hmono n o v) = _
  rw [degKBlk, _root_.sum_apply]
  refine (map_sum (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun l _ => ?_)
  exact ChartChange.val_op (contDiff_degCT hu A hA o.1 o.2.2 l)
    (tsupport_degCT hu A hA o.1 o.2.2 l) (Neck.δ_nonneg δ h0 hmono n) _

lemma val_degLL (n : ℕ) (w : (fibreBlocks (cAtlas A) δ h0 hmono) n)
    (o : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E2)) :
    H.val ((degLL hu A hA δ h0 hmono n w).1 o) =
      ∑ k, idCC.compMul (degCS A o.1 o.2.2 k) (H.val (w.1 (o.1, o.2.1, k))) := by
  change H.val (degLBlk hu A hA δ h0 hmono n o w) = _
  rw [degLBlk, _root_.sum_apply]
  refine (map_sum (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun k _ => ?_)
  exact ChartChange.val_op (contDiff_degCS hu A hA o.1 o.2.2 k)
    (tsupport_degCS hu A hA o.1 o.2.2 k) (Neck.δ_nonneg δ h0 hmono n) _

lemma toBase_degKL (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) :
    (fibreBlocks (cAtlas A) δ h0 hmono).toBase n (degKL hu A hA δ h0 hmono n v) =
      degKL hu A hA δ h0 hmono 0 ((fibreBlocks A δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin (cAtlas A).nn) := isEmpty_neck_of_nodes_empty rfl (cAtlas A)
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_fibre_toBase n _ o).trans ?_).trans (val_degKL hu A hA δ h0 hmono 0 _ o).symm
  rw [val_degKL]
  exact Finset.sum_congr rfl fun l _ => by rw [val_fibre_toBase]

lemma toBase_degLL (n : ℕ) (w : (fibreBlocks (cAtlas A) δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (degLL hu A hA δ h0 hmono n w) =
      degLL hu A hA δ h0 hmono 0 ((fibreBlocks (cAtlas A) δ h0 hmono).toBase n w) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_fibre_toBase n _ o).trans ?_).trans (val_degLL hu A hA δ h0 hmono 0 _ o).symm
  rw [val_degLL]
  exact Finset.sum_congr rfl fun k _ => by rw [val_fibre_toBase]

lemma coeFn_degK (v : (fibreBlocks A δ h0 hmono) 0)
    (o : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ C2)) :
    (H.val ((degKL hu A hA δ h0 hmono 0 v).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, degCT A o.1 o.2.2 l x * H.val (v.1 (o.1, o.2.1, l)) x := by
  rw [val_degKL]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun l => idCC.compMul (degCT A o.1 o.2.2 l) (H.val (v.1 (o.1, o.2.1, l))),
    ae_all_iff.2 fun l => idCC.coeFn_compMul (contDiff_degCT hu A hA o.1 o.2.2 l).continuous
      (tsupport_degCT hu A hA o.1 o.2.2 l) (H.val (v.1 (o.1, o.2.1, l)))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => h2 l

lemma coeFn_degL (w : (fibreBlocks (cAtlas A) δ h0 hmono) 0)
    (o : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E2)) :
    (H.val ((degLL hu A hA δ h0 hmono 0 w).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ k, degCS A o.1 o.2.2 k x * H.val (w.1 (o.1, o.2.1, k)) x := by
  rw [val_degLL]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun k => idCC.compMul (degCS A o.1 o.2.2 k) (H.val (w.1 (o.1, o.2.1, k))),
    ae_all_iff.2 fun k => idCC.coeFn_compMul (contDiff_degCS hu A hA o.1 o.2.2 k).continuous
      (tsupport_degCS hu A hA o.1 o.2.2 k) (H.val (w.1 (o.1, o.2.1, k)))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun k _ => h2 k

lemma sum_degCT_form (ξ : Form E2 sphere3) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ C2)) (x : ℝ × ℝ) :
    ∑ l, degCT A i k l x * formDiscRep A i d l ξ x =
      formDiscRep (cAtlas A) i d k (fun y => (s2Psi (u y)).comp (ξ y)) x := by
  set y := sphere3.discPt (A.center i) (A.ε i) x
  set w := ξ y (tangentCoordChange 𝓘(ℝ, E2) (A.center i) y y (EuclideanSpace.single d 1))
  set w' := tangentCoordChange 𝓘(ℝ, E2) (u y) (u (A.center i)) (u y) w
  have hR : formDiscRep (cAtlas A) i d k (fun y => (s2Psi (u y)).comp (ξ y)) x =
      discCut x * crd k (s2Psi (u y) w) := by
    simp only [formDiscRep, formAt_of_const (fun _ => rfl), ContinuousLinearMap.comp_apply]
    rfl
  have hL : ∀ l, formDiscRep A i d l ξ x = discCut x * crd l w' := fun l => by
    simp only [formDiscRep, formAt, ContinuousLinearMap.comp_apply]
    rfl
  have hsum : ∑ l, degCT A i k l x * formDiscRep A i d l ξ x =
      discCut x * crd k (psiM u (A.center i) y w') := by
    rw [← s2_sum_crd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hL]
    simp only [degCT]
    have := discCut_mul_chiP x
    linear_combination (crd k (psiM u (A.center i) y (Module.finBasis ℝ E2 l)) * crd l w') * this
  rw [hsum, hR]
  by_cases hc : discCut x = 0
  · simp [hc]
  · have hy := (A.disc_chart i x (discD_of_discCut_ne hc)).2
    rw [extChartAt_source] at hy
    rw [psiM_tcc hy]

lemma sum_degCS_form (ζ : Form C2 sphere3) (i : Fin A.nd) (d : Fin 2)
    (l : Fin (Module.finrank ℝ E2)) (x : ℝ × ℝ) :
    ∑ k, degCS A i l k x * formDiscRep (cAtlas A) i d k ζ x =
      formDiscRep A i d l (fun y => (s2PsiInv (u y)).comp (ζ y)) x := by
  set y := sphere3.discPt (A.center i) (A.ε i) x
  set w := ζ y (tangentCoordChange 𝓘(ℝ, E2) (A.center i) y y (EuclideanSpace.single d 1))
  have hR : formDiscRep A i d l (fun y => (s2PsiInv (u y)).comp (ζ y)) x =
      discCut x * crd l (tangentCoordChange 𝓘(ℝ, E2) (u y) (u (A.center i)) (u y)
        (s2PsiInv (u y) w)) := by
    simp only [formDiscRep, formAt, ContinuousLinearMap.comp_apply]
    rfl
  have hL : ∀ k, formDiscRep (cAtlas A) i d k ζ x = discCut x * crd k w := fun k => by
    simp only [formDiscRep, formAt_of_const (fun _ => rfl), ContinuousLinearMap.comp_apply]
    rfl
  have hsum : ∑ k, degCS A i l k x * formDiscRep (cAtlas A) i d k ζ x =
      discCut x * crd l (psiInvM u (A.center i) y w) := by
    rw [← s2_sum_crd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hL]
    simp only [degCS]
    have := discCut_mul_chiP x
    linear_combination (crd l (psiInvM u (A.center i) y (Module.finBasis ℝ C2 k)) *
      crd k w) * this
  rw [hsum, hR]
  by_cases hc : discCut x = 0
  · simp [hc]
  · have hy := (A.disc_chart i x (discD_of_discCut_ne hc)).2
    rw [extChartAt_source] at hy
    rw [psiInvM_eq hy]

/-- **`ξ ↦ Ψ_u ∘ ξ` on the blocks represents `ξ ↦ Ψ_u ∘ ξ`.** -/
theorem degK_isFormRep {ξ : Form E2 sphere3} {v : (fibreBlocks A δ h0 hmono) 0}
    (hr : IsFormRep ξ v) :
    IsFormRep (A := cAtlas A) (fun y => (s2Psi (u y)).comp (ξ y))
      (degKL hu A hA δ h0 hmono 0 v) := by
  have hnn : IsEmpty (Fin (cAtlas A).nn) := isEmpty_neck_of_nodes_empty rfl (cAtlas A)
  refine ⟨fun i d k => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_degK hu A hA δ h0 hmono v (i, d, k),
    ae_all_iff.2 fun l => hr.1 i d l] with x h1 h2
  change H.val ((degKL hu A hA δ h0 hmono 0 v).1 (i, d, k)) x = _
  rw [h1, ← sum_degCT_form hu A hA]
  exact Finset.sum_congr rfl fun l _ => by rw [← h2 l]; rfl

/-- **`ζ ↦ Ψ_u⁻¹ ∘ ζ` on the blocks represents `ζ ↦ Ψ_u⁻¹ ∘ ζ`.** -/
theorem degL_isFormRep {ζ : Form C2 sphere3} {w : (fibreBlocks (cAtlas A) δ h0 hmono) 0}
    (hr : IsFormRep ζ w) :
    IsFormRep (fun y => (s2PsiInv (u y)).comp (ζ y)) (degLL hu A hA δ h0 hmono 0 w) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine ⟨fun i d l => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_degL hu A hA δ h0 hmono w (i, d, l),
    ae_all_iff.2 fun k => hr.1 i d k] with x h1 h2
  change H.val ((degLL hu A hA δ h0 hmono 0 w).1 (i, d, l)) x = _
  rw [h1, ← sum_degCS_form hu A hA]
  exact Finset.sum_congr rfl fun k _ => by rw [← h2 k]; rfl

lemma degK_formsSub {v : (fibreBlocks A δ h0 hmono) 0} (hv : v ∈ formsSub jStd A δ h0 hmono) :
    degKL hu A hA δ h0 hmono 0 v ∈ formsSub jC2 (cAtlas A) δ h0 hmono := by
  obtain ⟨ξ, ha, hr⟩ := hv
  refine ⟨fun y => (s2Psi (u y)).comp (ξ y), fun x hx => ?_,
    degK_isFormRep hu A hA δ h0 hmono hr⟩
  have h' : (jStd.J (u x)).comp (ξ x) = -((ξ x).comp (sphere3.j.J x)) := ha x hx
  change (jC2.J 0).comp ((s2Psi (u x)).comp (ξ x)) =
    -(((s2Psi (u x)).comp (ξ x)).comp (sphere3.j.J x))
  ext1 v
  have hv := congrArg (fun L : E2 →L[ℝ] E2 => s2Psi (u x) (L v)) h'
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply, map_neg] at hv ⊢
  rw [← hv]
  exact (s2Psi_j (u x) (ξ x v)).symm

lemma degL_formsSub {w : (fibreBlocks (cAtlas A) δ h0 hmono) 0}
    (hw : w ∈ formsSub jC2 (cAtlas A) δ h0 hmono) :
    degLL hu A hA δ h0 hmono 0 w ∈ formsSub jStd A δ h0 hmono := by
  obtain ⟨ζ, ha, hr⟩ := hw
  refine ⟨fun y => (s2PsiInv (u y)).comp (ζ y), fun x hx => ?_,
    degL_isFormRep hu A hA δ h0 hmono hr⟩
  have h' : (jC2.J 0).comp (ζ x) = -((ζ x).comp (sphere3.j.J x)) := ha x hx
  change (jStd.J (u x)).comp ((s2PsiInv (u x)).comp (ζ x)) =
    -(((s2PsiInv (u x)).comp (ζ x)).comp (sphere3.j.J x))
  ext1 v
  have hv := congrArg (fun L : E2 →L[ℝ] C2 => s2PsiInv (u x) (L v)) h'
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply, map_neg] at hv ⊢
  rw [← hv]
  exact (s2PsiInv_I (u x) (ζ x v)).symm

end Blocks

/-! ## 2. The sc-isomorphism -/

section Sc

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

include hu hA

lemma degK_mem {v : (fibreBlocks A δ h0 hmono) 0} (hv : v ∈ fibreSpace jStd A δ h0 hmono) :
    degKL hu A hA δ h0 hmono 0 v ∈ fibreSpace jC2 (cAtlas A) δ h0 hmono :=
  s2_map_fibre (degKL hu A hA δ h0 hmono 0) (fun _ hw => degK_formsSub hu A hA δ h0 hmono hw) hv

lemma degL_mem {w : (fibreBlocks (cAtlas A) δ h0 hmono) 0}
    (hw : w ∈ fibreSpace jC2 (cAtlas A) δ h0 hmono) :
    degLL hu A hA δ h0 hmono 0 w ∈ fibreSpace jStd A δ h0 hmono :=
  s2_map_fibre (degLL hu A hA δ h0 hmono 0) (fun _ hw => degL_formsSub hu A hA δ h0 hmono hw) hw

/-- `ξ ↦ Ψ_u ∘ ξ` on level `m` of the fibres. -/
def degKLvl (m : ℕ) :
    (degFibSc hu hA δ h0 hmono) m →L[ℝ] (fibSc jC2 (cAtlas A) δ h0 hmono) m :=
  ((degKL hu A hA δ h0 hmono m).comp
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace jStd A δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (fibreBlocks (cAtlas A) δ h0 hmono).toBase m (degKL hu A hA δ h0 hmono m x.1) ∈
        fibreSpace jC2 (cAtlas A) δ h0 hmono
      rw [toBase_degKL]
      exact degK_mem hu hA δ h0 hmono x.2

/-- `ζ ↦ Ψ_u⁻¹ ∘ ζ` on level `m` of the fibres. -/
def degLLvl (m : ℕ) :
    (fibSc jC2 (cAtlas A) δ h0 hmono) m →L[ℝ] (degFibSc hu hA δ h0 hmono) m :=
  ((degLL hu A hA δ h0 hmono m).comp ((fibreBlocks (cAtlas A) δ h0 hmono).levelSub
    (fibreSpace jC2 (cAtlas A) δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (fibreBlocks A δ h0 hmono).toBase m (degLL hu A hA δ h0 hmono m x.1) ∈
        fibreSpace jStd A δ h0 hmono
      rw [toBase_degLL]
      exact degL_mem hu hA δ h0 hmono x.2

/-- **`ξ ↦ Ψ_u ∘ ξ` as an sc-operator** on the fibres. -/
def degKSc : ScOperator (degFibSc hu hA δ h0 hmono) (fibSc jC2 (cAtlas A) δ h0 hmono) where
  lvl m := degKLvl hu hA δ h0 hmono m
  incl_comm m x := Subtype.ext ((fibreBlocks (cAtlas A) δ h0 hmono).toBase_injective m (by
    change (fibreBlocks (cAtlas A) δ h0 hmono).toBase (m + 1)
        (degKL hu A hA δ h0 hmono (m + 1) x.1) =
      (fibreBlocks (cAtlas A) δ h0 hmono).toBase m
        (degKL hu A hA δ h0 hmono m ((fibreBlocks A δ h0 hmono).incl m x.1))
    rw [toBase_degKL, toBase_degKL]
    rfl))

/-- **`ζ ↦ Ψ_u⁻¹ ∘ ζ` as an sc-operator** on the fibres. -/
def degLSc : ScOperator (fibSc jC2 (cAtlas A) δ h0 hmono) (degFibSc hu hA δ h0 hmono) where
  lvl m := degLLvl hu hA δ h0 hmono m
  incl_comm m x := Subtype.ext ((fibreBlocks A δ h0 hmono).toBase_injective m (by
    change (fibreBlocks A δ h0 hmono).toBase (m + 1) (degLL hu A hA δ h0 hmono (m + 1) x.1) =
      (fibreBlocks A δ h0 hmono).toBase m
        (degLL hu A hA δ h0 hmono m ((fibreBlocks (cAtlas A) δ h0 hmono).incl m x.1))
    rw [toBase_degLL, toBase_degLL]
    rfl))

variable {k : ℕ} (hk : ∀ y : sphere3.S, projK k y = P2 (u y))

include hk in
lemma degK_mem_ker (x : (degFibSc hu hA δ h0 hmono) 0) :
    degKSc hu hA δ h0 hmono 0 x ∈ iokFib0 jC2 (cAtlas A) δ h0 hmono (isHoloProj_projK k) := by
  refine LinearMap.mem_ker.2 (Subtype.ext ?_)
  change ncGen_mulF δ h0 hmono (isHoloProj_projK k).smooth 0 (degKL hu A hA δ h0 hmono 0 x.1) = 0
  refine s2_eq_on_fibre (f := fun w => ncGen_mulF δ h0 hmono (isHoloProj_projK k).smooth 0
      (degKL hu A hA δ h0 hmono 0 w)) (g := fun _ => 0)
    ((ncGen_mulF δ h0 hmono (isHoloProj_projK k).smooth 0).continuous.comp
      (degKL hu A hA δ h0 hmono 0).continuous) continuous_const (fun w hw => ?_) x.2
  obtain ⟨ξ, -, hr⟩ := hw
  have h1 := ncGen_isFormRep_mulF δ h0 hmono (isHoloProj_projK k).smooth
    (degK_isFormRep hu A hA δ h0 hmono hr)
  have e : (fun y : sphere3.S => (projK k y).comp ((s2Psi (u y)).comp (ξ y))) = 0 := by
    funext y; ext1 v
    change projK k y (s2Psi (u y) (ξ y v)) = 0
    rw [hk]; exact P2_s2Psi _ (ξ y v)
  rw [e] at h1
  exact h1.unique isFormRep_zero

lemma degLK (x : (degFibSc hu hA δ h0 hmono) 0) :
    degLSc hu hA δ h0 hmono 0 (degKSc hu hA δ h0 hmono 0 x) = x := by
  apply Subtype.ext
  change degLL hu A hA δ h0 hmono 0 (degKL hu A hA δ h0 hmono 0 x.1) = x.1
  refine s2_eq_on_fibre (f := fun w => degLL hu A hA δ h0 hmono 0 (degKL hu A hA δ h0 hmono 0 w))
    (g := id) ((degLL hu A hA δ h0 hmono 0).continuous.comp
      (degKL hu A hA δ h0 hmono 0).continuous) continuous_id (fun w hw => ?_) x.2
  obtain ⟨ξ, -, hr⟩ := hw
  have h1 := degL_isFormRep hu A hA δ h0 hmono (degK_isFormRep hu A hA δ h0 hmono hr)
  have e : (fun y : sphere3.S => (s2PsiInv (u y)).comp ((s2Psi (u y)).comp (ξ y))) = ξ := by
    funext y; ext1 v; exact s2PsiInv_s2Psi _ (ξ y v)
  rw [e] at h1
  exact h1.unique hr

include hk in
lemma degKL_eq (y : (fibSc jC2 (cAtlas A) δ h0 hmono) 0) :
    degKL hu A hA δ h0 hmono 0 (degLL hu A hA δ h0 hmono 0 y.1) =
      y.1 - ncGen_mulF δ h0 hmono (isHoloProj_projK k).smooth 0 y.1 := by
  refine s2_eq_on_fibre (f := fun w => degKL hu A hA δ h0 hmono 0 (degLL hu A hA δ h0 hmono 0 w))
    (g := fun w => w - ncGen_mulF δ h0 hmono (isHoloProj_projK k).smooth 0 w)
    ((degKL hu A hA δ h0 hmono 0).continuous.comp (degLL hu A hA δ h0 hmono 0).continuous)
    (continuous_id.sub (ncGen_mulF δ h0 hmono (isHoloProj_projK k).smooth 0).continuous)
    (fun w hw => ?_) y.2
  obtain ⟨ζ, -, hr⟩ := hw
  have h1 := degK_isFormRep hu A hA δ h0 hmono (degL_isFormRep hu A hA δ h0 hmono hr)
  have h2 := hr.sub (ncGen_isFormRep_mulF δ h0 hmono (isHoloProj_projK k).smooth hr)
  have e : (fun y : sphere3.S => (s2Psi (u y)).comp ((s2PsiInv (u y)).comp (ζ y))) =
      ζ - fun y : sphere3.S => (projK k y).comp (ζ y) := by
    funext y; ext1 v
    change s2Psi (u y) (s2PsiInv (u y) (ζ y v)) = ζ y v - projK k y (ζ y v)
    rw [hk]
    exact (s2Psi_s2PsiInv' (u y) (ζ y v)).trans (by rw [_root_.sub_apply, one_apply_eq_self])
  rw [e] at h1
  exact h1.unique h2

include hk in
lemma degKL' (y : (fibSc jC2 (cAtlas A) δ h0 hmono) 0)
    (hy : y ∈ iokFib0 jC2 (cAtlas A) δ h0 hmono (isHoloProj_projK k)) :
    degKSc hu hA δ h0 hmono 0 (degLSc hu hA δ h0 hmono 0 y) = y := by
  have hy' : iokMulF jC2 (cAtlas A) δ h0 hmono (isHoloProj_projK k) 0 y = 0 := hy
  have h2 : ncGen_mulF δ h0 hmono (isHoloProj_projK k).smooth 0 y.1 = 0 :=
    congrArg Subtype.val hy'
  apply Subtype.ext
  change degKL hu A hA δ h0 hmono 0 (degLL hu A hA δ h0 hmono 0 y.1) = y.1
  rw [degKL_eq hu hA δ h0 hmono hk, h2, sub_zero]

/-- **The fibre at `u` is sc-isomorphic to the forms with values in `O(k)`** (`P_k = P₂ ∘ u`):
`ξ ↦ Ψ_u ∘ ξ` is an sc-isomorphism from the fibre at `u` for `jStd` onto the forms with values
in `ker P_k` (`GWMemoir.iokFib`, the target of `okOp k`). -/
def degFibIso : ScIso (degFibSc hu hA δ h0 hmono)
    (iokFib jC2 (cAtlas A) δ h0 hmono (isHoloProj_projK k)) :=
  s2IsoOf (iok_isScSubspace_fib jC2 (cAtlas A) δ h0 hmono (isHoloProj_projK k))
    (degKSc hu hA δ h0 hmono) (degLSc hu hA δ h0 hmono) (degK_mem_ker hu hA δ h0 hmono hk)
    (degLK hu hA δ h0 hmono) (degKL' hu hA δ h0 hmono hk)

/-- **`degFibIso` maps the representatives of `ξ` to the representatives of `Ψ_u ∘ ξ`.** -/
theorem degFibIso_isFormRep {ξ : Form E2 sphere3} {v : (degFibSc hu hA δ h0 hmono) 0}
    (hr : IsFormRep ξ v.1) :
    IsFormRep (A := cAtlas A) (fun y => (s2Psi (u y)).comp (ξ y))
      (degFibIso hu hA δ h0 hmono hk 0 v).1.1 :=
  degK_isFormRep hu A hA δ h0 hmono hr

end Sc

/-! ## 3. At `u_d` -/

section Pow

variable {d : ℕ} (hd : d ≠ 0) {A : SectionAtlas (E := E2) sphere3 (powS d)}
  (hA : DiscsInCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The fibre at `u_d` is sc-isomorphic to the forms with values in `O(2d)`**, the target of
`okOp (2d)`. -/
def powFibIso : ScIso (degFibSc (contMDiff_powS d hd) hA δ h0 hmono)
    (iokFib jC2 (cAtlas A) δ h0 hmono (isHoloProj_projK (2 * d))) :=
  degFibIso (contMDiff_powS d hd) hA δ h0 hmono (projK_powS d hd)

theorem powFibIso_isFormRep {ξ : Form E2 sphere3}
    {v : (degFibSc (contMDiff_powS d hd) hA δ h0 hmono) 0} (hr : IsFormRep ξ v.1) :
    IsFormRep (A := cAtlas A) (fun y => (degPsi d y).comp (ξ y))
      (powFibIso hd hA δ h0 hmono 0 v).1.1 :=
  degFibIso_isFormRep (contMDiff_powS d hd) hA δ h0 hmono (projK_powS d hd) hr

end Pow

end S2Deg

end GWMemoir
