import GWMemoir.NcAnyCompC1
import GWMemoir.NonconstFullSmooth

/-!
# Multiplication of a form by a matrix function of two sections, on the blocks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and (4.28)
(p. 124): in the chart at a centre `u`, the section `f_u(η) = Γ(u + η, u)⁻¹ ∂̄_J(u + η)` has
coefficients `M(u(y) + η(y), u(y))` which are smooth functions of all coordinates of the two
points `u(y) + η(y)` and `u(y)`.  This file gives the block form of `ξ ↦ M(η₁, η₂) ξ` for a smooth
`M : E → E → End E` with `M 0 0 = 0` and two sections `η₁`, `η₂` given by their blocks `v₁`, `v₂`.

The disc block `(i, d, k)` of `M(η₁, η₂) ξ` is `∑_{k'} g_{kk'}(T_i v₁, T_i v₂) · w_{i,d,k'}`, with

* `T_i v = (rec_{i,l} v)_l` the coordinates of the section rebuilt in the disc `i`
  (`GWMemoir.NonconstBlockRec`, `χ · e_l*(η ∘ z_i)`);
* `g_{kk'}(c₁, c₂)` the matrix entries of `M(∑_l c₁ₗ e_l, ∑_l c₂ₗ e_l)`, a smooth function of
  `2 dim E` variables vanishing at `0` (`ncAny_g`);
* `g_{kk'} ∘ (T_i v₁, T_i v₂) ∈ H^{3+n,δ_n}` the composition of several variables
  (`GWMemoir.NcAnyCompH`, `GWMemoir.NcAnyCompC1`) and the product `H^{3+n} · H^{2+n} ⊂ H^{2+n}`.

## Main results

* `ncAny_mulFormL n v₁ v₂`: the operator on the fibre blocks of level `n`;
* **`ncAny_isFormRep_mulForm`**: it represents `y ↦ M(η₁(y), η₂(y)) ∘ ξ(y)`;
* `ncAny_toBase_mulFormL`: level `n` agrees with level `0` along the inclusions;
* **`ncAny_contDiff_mulForm`**: `x ↦ M(p₁ x, p₂ x)(r x)` is `C^∞` for `C^∞` maps `p₁, p₂, r` into
  the blocks of level `n`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section MulForm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → Q}
  {A : SectionAtlas (E := E) X u} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {M : E → E → E →L[ℝ] E} (hM : ContDiff ℝ ∞ (Function.uncurry M)) (hM0 : M 0 0 = 0)

/-- The vector with coordinates `c` in the basis of `E`. -/
def ncAny_vec (c : Fin (Module.finrank ℝ E) → ℝ) : E := ∑ l, c l • Module.finBasis ℝ E l

lemma contDiff_ncAny_vec : ContDiff ℝ ∞ (ncAny_vec (E := E)) :=
  ContDiff.sum fun l _ => (contDiff_apply ℝ ℝ l).smul contDiff_const

lemma ncAny_vec_zero : ncAny_vec (E := E) 0 = 0 := by simp [ncAny_vec]

lemma ncAny_vec_crd (w : E) : ncAny_vec (fun l => crd l w) = w := by
  conv_rhs => rw [← (Module.finBasis ℝ E).sum_repr w]
  rfl

/-- The matrix entry `(k, k')` of `M(∑ c₁ₗ e_l, ∑ c₂ₗ e_l)`, a function of the `2 dim E` variables
`c = (c₁, c₂)`. -/
def ncAny_g (M : E → E → E →L[ℝ] E) (k k' : Fin (Module.finrank ℝ E))
    (c : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → ℝ) : ℝ :=
  Jc (M (ncAny_vec (c ∘ Sum.inl)) (ncAny_vec (c ∘ Sum.inr))) k k'

include hM in
lemma contDiff_ncAny_g (k k' : Fin (Module.finrank ℝ E)) : ContDiff ℝ ∞ (ncAny_g M k k') := by
  have h1 : ContDiff ℝ ∞ fun c : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → ℝ =>
      ncAny_vec (c ∘ Sum.inl) :=
    contDiff_ncAny_vec.comp (contDiff_pi.2 fun l => contDiff_apply ℝ ℝ (Sum.inl l))
  have h2 : ContDiff ℝ ∞ fun c : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → ℝ =>
      ncAny_vec (c ∘ Sum.inr) :=
    contDiff_ncAny_vec.comp (contDiff_pi.2 fun l => contDiff_apply ℝ ℝ (Sum.inr l))
  have h3 : ContDiff ℝ ∞ fun c : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → ℝ =>
      M (ncAny_vec (c ∘ Sum.inl)) (ncAny_vec (c ∘ Sum.inr)) :=
    hM.comp (h1.prodMk h2)
  exact (crdL k).contDiff.comp (h3.clm_apply contDiff_const)

include hM0 in
lemma ncAny_g_zero (k k' : Fin (Module.finrank ℝ E)) : ncAny_g M k k' 0 = 0 := by
  have e : ((0 : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → ℝ) ∘ Sum.inl) = 0 := rfl
  have e' : ((0 : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → ℝ) ∘ Sum.inr) = 0 := rfl
  simp [ncAny_g, Jc, e, e', ncAny_vec_zero, hM0]

/-- The tuple `(T_i v₁, T_i v₂)` of rebuilt coordinates in the disc `i`, on level `n`. -/
def ncAny_tup (n : ℕ) (v₁ v₂ : (blocks A δ h0 hmono) n) (i : Fin A.nd) :
    Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  Sum.elim (fun l => ncBlock_recL hT G δ h0 hmono n (i, l) v₁)
    (fun l => ncBlock_recL hT G δ h0 hmono n (i, l) v₂)

/-- The coefficient `g_{kk'} ∘ (T_i v₁, T_i v₂) ∈ H^{3+n,δ_n}` on level `n`. -/
def ncAny_coefH (n : ℕ) (v₁ v₂ : (blocks A δ h0 hmono) n) (i : Fin A.nd)
    (k k' : Fin (Module.finrank ℝ E)) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  NcAny.compHV (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n) (contDiff_ncAny_g hM k k')
    (ncAny_g_zero hM0 k k') (ncAny_tup hT G δ h0 hmono n v₁ v₂ i)

/-- The block `o = (i, d, k)` of `w ↦ M(η₁, η₂) w` on level `n`. -/
def ncAny_mulBlock (n : ℕ) (v₁ v₂ : (blocks A δ h0 hmono) n) (o : Ix A) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ k', (ncBlock_mulL δ h0 hmono n
    (ncAny_coefH hT G δ h0 hmono hM hM0 n v₁ v₂ o.1 o.2.2 k')).comp
      ((ContinuousLinearMap.proj (o.1, o.2.1, k')).comp (ContinuousLinearMap.fst ℝ _ _))

/-- **Multiplication of a form by `M(η₁, η₂)` on the blocks of level `n`**:
`(M w)_{i,d,k} = ∑_{k'} g_{kk'}(T_i v₁, T_i v₂) · w_{i,d,k'}`, `0` on the neck blocks. -/
def ncAny_mulFormL (n : ℕ) (v₁ v₂ : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => ncAny_mulBlock hT G δ h0 hmono hM hM0 n v₁ v₂ o).prod 0

lemma ncAny_mulFormL_fst (n : ℕ) (v₁ v₂ : (blocks A δ h0 hmono) n)
    (w : (fibreBlocks A δ h0 hmono) n) (o : Ix A) :
    (ncAny_mulFormL hT G δ h0 hmono hM hM0 n v₁ v₂ w).1 o = ∑ k', ncBlock_mulL δ h0 hmono n
      (ncAny_coefH hT G δ h0 hmono hM hM0 n v₁ v₂ o.1 o.2.2 k') (w.1 (o.1, o.2.1, k')) := by
  change ncAny_mulBlock hT G δ h0 hmono hM hM0 n v₁ v₂ o w = _
  rw [ncAny_mulBlock, _root_.sum_apply]
  rfl

/-- The point `(T_i v₁(x), T_i v₂(x))`. -/
lemma ncAny_val_tup (n : ℕ) (v₁ v₂ : (blocks A δ h0 hmono) n) (i : Fin A.nd) (x : ℝ × ℝ) :
    (fun c => H.val (ncAny_tup hT G δ h0 hmono n v₁ v₂ i c) x) =
      Sum.elim (fun l => H.val (ncBlock_recL hT G δ h0 hmono n (i, l) v₁) x)
        (fun l => H.val (ncBlock_recL hT G δ h0 hmono n (i, l) v₂) x) := by
  funext c; cases c <;> rfl

lemma ncAny_coeFn_mulFormL (n : ℕ) (v₁ v₂ : (blocks A δ h0 hmono) n)
    (w : (fibreBlocks A δ h0 hmono) n) (o : Ix A) :
    (H.val ((ncAny_mulFormL hT G δ h0 hmono hM hM0 n v₁ v₂ w).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ k', ncAny_g M o.2.2 k'
        (Sum.elim (fun l => H.val (ncBlock_recL hT G δ h0 hmono n (o.1, l) v₁) x)
          (fun l => H.val (ncBlock_recL hT G δ h0 hmono n (o.1, l) v₂) x)) *
          H.val (w.1 (o.1, o.2.1, k')) x := by
  rw [ncAny_mulFormL_fst]
  have e : H.val (∑ k', ncBlock_mulL δ h0 hmono n
      (ncAny_coefH hT G δ h0 hmono hM hM0 n v₁ v₂ o.1 o.2.2 k') (w.1 (o.1, o.2.1, k'))) =
      ∑ k', H.val (ncBlock_mulL δ h0 hmono n
        (ncAny_coefH hT G δ h0 hmono hM hM0 n v₁ v₂ o.1 o.2.2 k') (w.1 (o.1, o.2.1, k'))) :=
    map_sum (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _
  rw [e]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun k' => H.val
      (ncBlock_mulL δ h0 hmono n
        (ncAny_coefH hT G δ h0 hmono hM hM0 n v₁ v₂ o.1 o.2.2 k') (w.1 (o.1, o.2.1, k'))),
    ae_all_iff.2 fun k' => ncBlock_val_mulL δ h0 hmono n
      (ncAny_coefH hT G δ h0 hmono hM hM0 n v₁ v₂ o.1 o.2.2 k') (w.1 (o.1, o.2.1, k')),
    ae_all_iff.2 fun k' => NcAny.val_compHV (by omega : 3 ≤ 3 + n)
      (Neck.δ_nonneg δ h0 hmono n) (contDiff_ncAny_g hM o.2.2 k') (ncAny_g_zero hM0 o.2.2 k')
      (ncAny_tup hT G δ h0 hmono n v₁ v₂ o.1)] with x h1 h2 h3
  rw [h1]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [h2 k', ncAny_coefH, h3 k', ncAny_val_tup]

variable (hnn : IsEmpty (Fin A.nn))

include hnn in
/-- **The multiplication on level `n` agrees with level `0` along the inclusions.** -/
lemma ncAny_toBase_mulFormL (n : ℕ) (v₁ v₂ : (blocks A δ h0 hmono) n)
    (w : (fibreBlocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (ncAny_mulFormL hT G δ h0 hmono hM hM0 n v₁ v₂ w) =
      ncAny_mulFormL hT G δ h0 hmono hM hM0 0 ((blocks A δ h0 hmono).toBase n v₁)
        ((blocks A δ h0 hmono).toBase n v₂) ((fibreBlocks A δ h0 hmono).toBase n w) := by
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine (val_fibre_toBase n _ o).trans (Lp.ext ?_)
  filter_upwards [ncAny_coeFn_mulFormL hT G δ h0 hmono hM hM0 n v₁ v₂ w o,
    ncAny_coeFn_mulFormL hT G δ h0 hmono hM hM0 0 ((blocks A δ h0 hmono).toBase n v₁)
      ((blocks A δ h0 hmono).toBase n v₂) ((fibreBlocks A δ h0 hmono).toBase n w) o]
    with x h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  simp only [ncBlock_val_recL_toBase hT G δ h0 hmono n]
  exact Finset.sum_congr rfl fun k' _ => by rw [val_fibre_toBase]

variable {q : Q} (hu : ∀ x, u x = q)

include hu in
/-- The pointwise identity behind `ncAny_isFormRep_mulForm`. -/
lemma ncAny_mulForm_pt (ξ : Form E X) (η₁ η₂ : Section E X) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E)) (x : ℝ × ℝ) :
    ∑ k', ncAny_g M k k'
        (Sum.elim (fun l => chiP x * crd l (η₁ (X.discPt (A.center i) (A.ε i) x)))
          (fun l => chiP x * crd l (η₂ (X.discPt (A.center i) (A.ε i) x)))) *
        formDiscRep A i d k' ξ x =
      formDiscRep A i d k (fun y => (M (η₁ y) (η₂ y)).comp (ξ y)) x := by
  simp only [formDiscRep, formAt_of_const hu, ContinuousLinearMap.comp_apply]
  by_cases hx : discCut x = 0
  · simp [hx]
  · rw [ncBlock_chiP_eq_one hx]
    simp only [one_mul, ncAny_g]
    have e1 : (Sum.elim (fun l => crd l (η₁ (X.discPt (A.center i) (A.ε i) x)))
        (fun l => crd l (η₂ (X.discPt (A.center i) (A.ε i) x))) ∘ Sum.inl) =
        fun l => crd l (η₁ (X.discPt (A.center i) (A.ε i) x)) := rfl
    have e2 : (Sum.elim (fun l => crd l (η₁ (X.discPt (A.center i) (A.ε i) x)))
        (fun l => crd l (η₂ (X.discPt (A.center i) (A.ε i) x))) ∘ Sum.inr) =
        fun l => crd l (η₂ (X.discPt (A.center i) (A.ε i) x)) := rfl
    rw [e1, e2, ncAny_vec_crd, ncAny_vec_crd, ← sum_Jc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k' _ => by ring

include hu hnn in
/-- **`ncAny_mulFormL` represents `y ↦ M(η₁(y), η₂(y)) ∘ ξ(y)`** on the representatives `v₁` of
`η₁`, `v₂` of `η₂` and `w` of `ξ`. -/
theorem ncAny_isFormRep_mulForm {η₁ η₂ : Section E X} {v₁ v₂ : (blocks A δ h0 hmono) 0}
    (hr₁ : IsRep η₁ v₁) (hr₂ : IsRep η₂ v₂) {ξ : Form E X} {w : (fibreBlocks A δ h0 hmono) 0}
    (hw : IsFormRep ξ w) :
    IsFormRep (fun y => (M (η₁ y) (η₂ y)).comp (ξ y))
      (ncAny_mulFormL hT G δ h0 hmono hM hM0 0 v₁ v₂ w) := by
  refine ⟨fun i d k => ?_, fun j => isEmptyElim j⟩
  filter_upwards [ncAny_coeFn_mulFormL hT G δ h0 hmono hM hM0 0 v₁ v₂ w (i, d, k),
    ae_all_iff.2 fun l => ncBlock_recL_rep hT G δ h0 hmono hu hr₁ i l,
    ae_all_iff.2 fun l => ncBlock_recL_rep hT G δ h0 hmono hu hr₂ i l,
    ae_all_iff.2 fun k' => hw.1 i d k'] with x h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ (ncAny_mulForm_pt (M := M) (A := A) hu ξ η₁ η₂ i d k x))
  have h4' : ∀ k', (H.val (w.1 (i, d, k')) : ℝ × ℝ → ℝ) x = formDiscRep A i d k' ξ x := h4
  have e1 : (fun l => H.val (ncBlock_recL hT G δ h0 hmono 0 (i, l) v₁) x) =
      fun l => chiP x * crd l (η₁ (X.discPt (A.center i) (A.ε i) x)) := funext h2
  have e2 : (fun l => H.val (ncBlock_recL hT G δ h0 hmono 0 (i, l) v₂) x) =
      fun l => chiP x * crd l (η₂ (X.discPt (A.center i) (A.ε i) x)) := funext h3
  rw [e1, e2]
  exact Finset.sum_congr rfl fun k' _ => by rw [h4' k']

omit hu

/-- **`x ↦ M(p₁ x, p₂ x)(r x)` is `C^∞`** on every level, for `C^∞` maps `p₁`, `p₂` into the
section blocks and `r` into the fibre blocks. -/
theorem ncAny_contDiff_mulForm {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (n : ℕ)
    {p₁ p₂ : Z → (blocks A δ h0 hmono) n} (hp₁ : ContDiff ℝ ∞ p₁) (hp₂ : ContDiff ℝ ∞ p₂)
    {r : Z → (fibreBlocks A δ h0 hmono) n} (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ fun z => ncAny_mulFormL hT G δ h0 hmono hM hM0 n (p₁ z) (p₂ z) (r z) := by
  have ht : ∀ i, ContDiff ℝ ∞ fun z => ncAny_tup hT G δ h0 hmono n (p₁ z) (p₂ z) i := by
    intro i
    refine contDiff_pi.2 fun c => ?_
    cases c with
    | inl l => exact (ncBlock_recL hT G δ h0 hmono n (i, l)).contDiff.comp hp₁
    | inr l => exact (ncBlock_recL hT G δ h0 hmono n (i, l)).contDiff.comp hp₂
  have hc : ∀ i k k', ContDiff ℝ ∞ fun z =>
      ncAny_coefH hT G δ h0 hmono hM hM0 n (p₁ z) (p₂ z) i k k' := fun i k k' =>
    (NcAny.contDiff_compHV (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
      (contDiff_ncAny_g hM k k') (ncAny_g_zero hM0 k k')).comp (ht i)
  have hb : ∀ o : Ix A, ContDiff ℝ ∞ fun z =>
      ncAny_mulBlock hT G δ h0 hmono hM hM0 n (p₁ z) (p₂ z) o (r z) := by
    intro o
    have e : (fun z => ncAny_mulBlock hT G δ h0 hmono hM hM0 n (p₁ z) (p₂ z) o (r z)) =
        fun z => ∑ k', ncBlock_mulL δ h0 hmono n
          (ncAny_coefH hT G δ h0 hmono hM hM0 n (p₁ z) (p₂ z) o.1 o.2.2 k')
          ((r z).1 (o.1, o.2.1, k')) := by
      funext z
      rw [ncAny_mulBlock, _root_.sum_apply]
      rfl
    rw [e]
    refine ContDiff.sum fun k' _ => ((ncBlock_mulL δ h0 hmono n).contDiff.comp
      (hc o.1 o.2.2 k')).clm_apply ?_
    let L : (fibreBlocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
      (ContinuousLinearMap.proj (o.1, o.2.1, k')).comp (ContinuousLinearMap.fst ℝ _ _)
    exact L.contDiff.comp hr
  have e : (fun z => ncAny_mulFormL hT G δ h0 hmono hM hM0 n (p₁ z) (p₂ z) (r z)) = fun z =>
      ((fun o : Ix A => ncAny_mulBlock hT G δ h0 hmono hM hM0 n (p₁ z) (p₂ z) o (r z)),
        (0 : (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E) =>
          Neck.scCylOff 2 δ h0 hmono) n)) := by
    funext z
    exact Prod.ext (funext fun o => rfl) rfl
  rw [e]
  exact (contDiff_pi.2 hb).prodMk contDiff_const

end MulForm

end GWMemoir
