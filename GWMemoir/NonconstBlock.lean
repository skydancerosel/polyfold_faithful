import GWMemoir.NonconstBlockRec

/-!
# The block representative of the section at a nonconstant complex structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), (4.28)
(p. 124), Proposition 4.23 (p. 118), in the instance of `GWMemoir.NonconstSection`: `sphere3`,
`Q = ℝ⁴` with the non-integrable `J = jR4`, the centre `u ≡ 0`, `ex = +`, and the section
`f(η) = Γ(η, 0)⁻¹ ∂̄_J(η)` (`ncF`).

## The map on the blocks

Write `t = η₂` (the coordinate `pr4 2`), `C(t) = Γ(η, 0)⁻¹ = ncGinv t`, `J(t) = jmat t`.  Then

  `f(η) = ½ (dη + J(0) dη j) + ½ (M₁(t) dη + M₂(t) dη j)`,
  `M₁(t) = C(t) - C(0)`,  `M₂(t) = C(t) J(t) - C(0) J(0)`

(`ncBlock_ncF_eq`; `C(0) = 1`).  The first part is the operator `linOp` of `GWMemoir.LinearCR`
with `J₀ = J(0)`.  For the second, on the blocks of `η`:

* `R v` (`rOpL`) represents `dη` and `P v` (`fOp` with `J₀ = 1`, `ncBlock_twL`) represents `dη j`;
* `T_i v = ∑_l e_l(2) rec_{i,l} v` (`ncBlock_evalL`, `GWMemoir.NonconstBlockRec`) is `t` on the
  support of the cut-off of the disc `i`;
* the disc block `(i, d, k)` of `M(t) ξ` is `∑_{k'} g_{kk'}(T_i v) · w_{i,d,k'}`, with
  `g_{kk'}(t)` the matrix entries of `M(t)` (`g(0) = 0`), `g ∘ T_i` the composition of
  `GWMemoir.SobolevAlgebraCompH` (`H^{3+n,δ_n} → H^{3+n,δ_n}`) and the product
  `H^{3+n} · H^{2+n} ⊂ H^{2+n}` of `GWMemoir.SobolevAlgebraH` (`ncBlock_mulFormL`).

`ncBlock_FL n` is the map on level `n`, `H^{3+n,δ_n}` section blocks to `H^{2+n,δ_n}` fibre blocks.

## Main results

* **`ncBlock_isFormRep`**: `IsFormRep (ncF η) (ncBlock_FL 0 v)` whenever `IsRep η v` and `η` is
  continuous: every section of class `(3, δ₀)`, not only the smooth ones.
* **`ncBlock_FL_mem`**: `ncBlock_FL 0` maps `H^{3,δ₀}_c(S², u*TQ)` into the fibre (`ncF_mem`).
* **`ncBlock_toBase_FL`**: level `n` agrees with level `0` along the inclusions;
  **`ncBlock_continuous_FL`**: each level map is continuous.
* `ncBlock_F : (secSc) 0 → (fibSc) 0` and **`ncBlock_isSc0`**: `f` is sc⁰ (Definition 1.1.13 of the
  book): it maps level `m` into level `m` (sections of class `(3+m, δ_m)` to forms of class
  `(2+m, δ_m)`), continuously on every level.
* `ncBlock_F_rep`, `ncBlock_F_rep_smooth`: `ncBlock_F` is the block representative of `f`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Multiplication of a form by a matrix function of the section -/

section MulForm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → Q}
  {A : SectionAtlas (E := E) X u} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {M : ℝ → E →L[ℝ] E} (hM : ContDiff ℝ ∞ M) (hM0 : M 0 = 0) (lam : E →L[ℝ] ℝ)

/-- The matrix entry `(k, k')` of `M(t)`, in the basis of `E`. -/
def ncBlock_g (M : ℝ → E →L[ℝ] E) (k k' : Fin (Module.finrank ℝ E)) (t : ℝ) : ℝ := Jc (M t) k k'

include hM in
lemma contDiff_ncBlock_g (k k' : Fin (Module.finrank ℝ E)) : ContDiff ℝ ∞ (ncBlock_g M k k') :=
  (crdL k).contDiff.comp (hM.clm_apply contDiff_const)

include hM0 in
lemma ncBlock_g_zero (k k' : Fin (Module.finrank ℝ E)) : ncBlock_g M k k' 0 = 0 := by
  simp [ncBlock_g, Jc, hM0]

/-- The coefficient `g_{kk'} ∘ T_i v ∈ H^{3+n,δ_n}` on level `n`. -/
def ncBlock_coefH (n : ℕ) (v : (blocks A δ h0 hmono) n) (i : Fin A.nd)
    (k k' : Fin (Module.finrank ℝ E)) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  SobAlg.compH (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n) (contDiff_ncBlock_g hM k k')
    (ncBlock_g_zero hM0 k k') (ncBlock_evalL hT G δ h0 hmono n lam i v)

/-- The product `H^{3+n,δ_n} × H^{2+n,δ_n} → H^{2+n,δ_n}`, as a continuous bilinear map. -/
def ncBlock_mulL (n : ℕ) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) →L[ℝ]
    H (2 + n) (Neck.δ_nonneg δ h0 hmono n) →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (ContinuousLinearMap.compL ℝ _ _ _ (inclH (Neck.δ_nonneg δ h0 hmono n)
    (add_nonneg (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n)) le_rfl
    (le_add_of_nonneg_right (Neck.δ_nonneg δ h0 hmono n)))).comp
      (SobAlg.mulL (by omega : 3 ≤ 3 + n) (by omega : 2 ≤ 2 + n) (by omega : 2 + n ≤ 3 + n)
        (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n))

lemma ncBlock_val_mulL (n : ℕ) (a : H (3 + n) (Neck.δ_nonneg δ h0 hmono n))
    (b : H (2 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    (H.val (ncBlock_mulL δ h0 hmono n a b) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => H.val a x * H.val b x :=
  SobAlg.val_mulH (by omega : 3 ≤ 3 + n) (by omega : 2 ≤ 2 + n) (by omega : 2 + n ≤ 3 + n)
    (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n) a b

/-- The block `o = (i, d, k)` of `w ↦ M(T v) w` on level `n`. -/
def ncBlock_mulBlock (n : ℕ) (v : (blocks A δ h0 hmono) n) (o : Ix A) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ k', (ncBlock_mulL δ h0 hmono n (ncBlock_coefH hT G δ h0 hmono hM hM0 lam n v o.1 o.2.2 k')).comp
    ((ContinuousLinearMap.proj (o.1, o.2.1, k')).comp (ContinuousLinearMap.fst ℝ _ _))

/-- **Multiplication of a form by `M(λ ∘ η)` on the blocks of level `n`**:
`(M w)_{i,d,k} = ∑_{k'} g_{kk'}(T_i v) · w_{i,d,k'}`, `0` on the neck blocks. -/
def ncBlock_mulFormL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => ncBlock_mulBlock hT G δ h0 hmono hM hM0 lam n v o).prod 0

lemma ncBlock_mulFormL_fst (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (w : (fibreBlocks A δ h0 hmono) n) (o : Ix A) :
    (ncBlock_mulFormL hT G δ h0 hmono hM hM0 lam n v w).1 o = ∑ k', ncBlock_mulL δ h0 hmono n
      (ncBlock_coefH hT G δ h0 hmono hM hM0 lam n v o.1 o.2.2 k') (w.1 (o.1, o.2.1, k')) := by
  change ncBlock_mulBlock hT G δ h0 hmono hM hM0 lam n v o w = _
  rw [ncBlock_mulBlock, _root_.sum_apply]
  rfl

lemma ncBlock_coeFn_mulFormL (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (w : (fibreBlocks A δ h0 hmono) n) (o : Ix A) :
    (H.val ((ncBlock_mulFormL hT G δ h0 hmono hM hM0 lam n v w).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ k', ncBlock_g M o.2.2 k'
        (H.val (ncBlock_evalL hT G δ h0 hmono n lam o.1 v) x) * H.val (w.1 (o.1, o.2.1, k')) x := by
  rw [ncBlock_mulFormL_fst]
  have e : H.val (∑ k', ncBlock_mulL δ h0 hmono n
      (ncBlock_coefH hT G δ h0 hmono hM hM0 lam n v o.1 o.2.2 k') (w.1 (o.1, o.2.1, k'))) =
      ∑ k', H.val (ncBlock_mulL δ h0 hmono n
        (ncBlock_coefH hT G δ h0 hmono hM hM0 lam n v o.1 o.2.2 k') (w.1 (o.1, o.2.1, k'))) :=
    map_sum (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _
  rw [e]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun k' => H.val
      (ncBlock_mulL δ h0 hmono n
        (ncBlock_coefH hT G δ h0 hmono hM hM0 lam n v o.1 o.2.2 k') (w.1 (o.1, o.2.1, k'))),
    ae_all_iff.2 fun k' => ncBlock_val_mulL δ h0 hmono n
      (ncBlock_coefH hT G δ h0 hmono hM hM0 lam n v o.1 o.2.2 k') (w.1 (o.1, o.2.1, k')),
    ae_all_iff.2 fun k' => SobAlg.val_compH (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
      (contDiff_ncBlock_g hM o.2.2 k') (ncBlock_g_zero hM0 o.2.2 k')
      (ncBlock_evalL hT G δ h0 hmono n lam o.1 v)] with x h1 h2 h3
  rw [h1]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [h2 k', ncBlock_coefH, h3 k']

variable (hnn : IsEmpty (Fin A.nn))

include hnn in
/-- **The multiplication on level `n` agrees with level `0` along the inclusions.** -/
lemma ncBlock_toBase_mulFormL (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (w : (fibreBlocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (ncBlock_mulFormL hT G δ h0 hmono hM hM0 lam n v w) =
      ncBlock_mulFormL hT G δ h0 hmono hM hM0 lam 0 ((blocks A δ h0 hmono).toBase n v)
        ((fibreBlocks A δ h0 hmono).toBase n w) := by
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine (val_fibre_toBase n _ o).trans (Lp.ext ?_)
  filter_upwards [ncBlock_coeFn_mulFormL hT G δ h0 hmono hM hM0 lam n v w o,
    ncBlock_coeFn_mulFormL hT G δ h0 hmono hM hM0 lam 0 ((blocks A δ h0 hmono).toBase n v)
      ((fibreBlocks A δ h0 hmono).toBase n w) o] with x h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [ncBlock_val_evalL_toBase hT G δ h0 hmono n lam o.1 v]
  exact Finset.sum_congr rfl fun k' _ => by rw [val_fibre_toBase]

lemma ncBlock_chiP_eq_one {x : ℝ × ℝ} (hx : discCut x ≠ 0) : chiP x = 1 := by
  have h := discCut_mul_chiP x
  have : discCut x * (chiP x - 1) = 0 := by rw [mul_sub, h]; ring
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 hx
  · linarith

variable {q : Q} (hu : ∀ x, u x = q)

include hu in
/-- The pointwise identity behind `ncBlock_isFormRep_mulForm`. -/
lemma ncBlock_mulForm_pt (ξ : Form E X) (η : Section E X) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E)) (x : ℝ × ℝ) :
    ∑ k', ncBlock_g M k k' (chiP x * lam (η (X.discPt (A.center i) (A.ε i) x))) *
        formDiscRep A i d k' ξ x =
      formDiscRep A i d k (fun y => (M (lam (η y))).comp (ξ y)) x := by
  simp only [formDiscRep, formAt_of_const hu, ContinuousLinearMap.comp_apply]
  by_cases hx : discCut x = 0
  · simp [hx]
  · rw [ncBlock_chiP_eq_one hx, one_mul]
    simp only [ncBlock_g]
    rw [← sum_Jc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k' _ => by ring

include hu hnn in
/-- **`ncBlock_mulFormL` represents `y ↦ M(λ(η(y))) ∘ ξ(y)`** on the representatives `v` of `η`
and `w` of `ξ`. -/
theorem ncBlock_isFormRep_mulForm {η : Section E X} {v : (blocks A δ h0 hmono) 0}
    (hr : IsRep η v) {ξ : Form E X} {w : (fibreBlocks A δ h0 hmono) 0} (hw : IsFormRep ξ w) :
    IsFormRep (fun y => (M (lam (η y))).comp (ξ y))
      (ncBlock_mulFormL hT G δ h0 hmono hM hM0 lam 0 v w) := by
  refine ⟨fun i d k => ?_, fun j => isEmptyElim j⟩
  filter_upwards [ncBlock_coeFn_mulFormL hT G δ h0 hmono hM hM0 lam 0 v w (i, d, k),
    ncBlock_evalL_rep hT G δ h0 hmono hu hr lam i,
    ae_all_iff.2 fun k' => hw.1 i d k'] with x h1 h2 h3
  refine h1.trans (Eq.trans ?_ (ncBlock_mulForm_pt (M := M) (A := A) lam hu ξ η i d k x))
  have h3' : ∀ k', (H.val (w.1 (i, d, k')) : ℝ × ℝ → ℝ) x = formDiscRep A i d k' ξ x := h3
  rw [h2]
  exact Finset.sum_congr rfl fun k' _ => by rw [h3' k']

/-- The map `(v, w) ↦ M(T v) w` is continuous on every level. -/
theorem ncBlock_continuous_mulFormL (n : ℕ) :
    Continuous fun p : (blocks A δ h0 hmono) n × (fibreBlocks A δ h0 hmono) n =>
      ncBlock_mulFormL hT G δ h0 hmono hM hM0 lam n p.1 p.2 := by
  have hc : ∀ i k k', Continuous fun p : (blocks A δ h0 hmono) n × (fibreBlocks A δ h0 hmono) n =>
      ncBlock_coefH hT G δ h0 hmono hM hM0 lam n p.1 i k k' := fun i k k' =>
    (SobAlg.continuous_compH _ _ _ _).comp
      ((ncBlock_evalL hT G δ h0 hmono n lam i).continuous.comp continuous_fst)
  have hb : ∀ o : Ix A, Continuous fun p : (blocks A δ h0 hmono) n × (fibreBlocks A δ h0 hmono) n =>
      ncBlock_mulBlock hT G δ h0 hmono hM hM0 lam n p.1 o := fun o =>
    continuous_finsetSum _ fun k' _ =>
      ((ncBlock_mulL δ h0 hmono n).continuous.comp (hc o.1 o.2.2 k')).clm_comp continuous_const
  have e : (fun p : (blocks A δ h0 hmono) n × (fibreBlocks A δ h0 hmono) n =>
      ncBlock_mulFormL hT G δ h0 hmono hM hM0 lam n p.1 p.2) = fun p =>
        ((fun o : Ix A => ncBlock_mulBlock hT G δ h0 hmono hM hM0 lam n p.1 o p.2),
          (ncBlock_mulFormL hT G δ h0 hmono hM hM0 lam n p.1 p.2).2) := by
    funext p
    exact Prod.ext (funext fun o => rfl) rfl
  rw [e]
  exact Continuous.prodMk (continuous_pi fun o => (hb o).clm_apply continuous_snd)
    continuous_const

end MulForm

/-! ## 2. The section in the blocks -/

section Section

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `M₁(t) = Γ(t)⁻¹ - Γ(0)⁻¹`. -/
def ncBlock_M1 (t : ℝ) : Euc4 →L[ℝ] Euc4 := ncGinv t - ncGinv 0

/-- `M₂(t) = Γ(t)⁻¹ J(t) - Γ(0)⁻¹ J(0)`. -/
def ncBlock_M2 (t : ℝ) : Euc4 →L[ℝ] Euc4 := ncGinv t ∘L jmat t - ncGinv 0 ∘L jmat 0

lemma contDiff_ncBlock_M1 : ContDiff ℝ ∞ ncBlock_M1 := contDiff_ncGinv.sub contDiff_const

lemma contDiff_ncBlock_M2 : ContDiff ℝ ∞ ncBlock_M2 :=
  (contDiff_ncGinv.clm_comp contDiff_jmat).sub contDiff_const

lemma ncBlock_M1_zero : ncBlock_M1 0 = 0 := sub_self _

lemma ncBlock_M2_zero : ncBlock_M2 0 = 0 := sub_self _

lemma ncGinv_zero : ncGinv 0 = ContinuousLinearMap.id ℝ Euc4 := by
  ext v i
  simp [ncGinv, ncDen, ncAdj]

/-- `P = fOp` with `J₀ = 1`: on the representative of `ξ`, the representative of `ξ ∘ j`. -/
def ncBlock_twL (n : ℕ) : (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  fOp δ h0 hmono (fun _ _ => idCC) (aPI A (ContinuousLinearMap.id ℝ Euc4))
    (fun _ _ => contDiff_aP sphere3_chartsOnto _ _ _ _ _ _ _)
    (fun _ _ => tsupport_aP _ _ _ _ _ _ _) (srcP A) n

lemma ncBlock_toBase_twL (n : ℕ) (w : (fibreBlocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (ncBlock_twL δ h0 hmono n w) =
      ncBlock_twL δ h0 hmono 0 ((fibreBlocks A δ h0 hmono).toBase n w) :=
  toBase_fOp _ _ _ _ _ (isEmpty_neck_of_nodes_empty rfl A) n w

/-- **The section `f(η) = Γ(η, 0)⁻¹ ∂̄_J(η)` on the blocks of level `n`**:
`½ (R + P_{J(0)} R) v + ½ (M₁(T v) R v + M₂(T v) P R v)`, from the section blocks of class
`(3+n, δ_n)` to the fibre blocks of class `(2+n, δ_n)`. -/
def ncBlock_FL (n : ℕ) (v : (blocks A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  linOpL sphere3_chartsOnto G δ h0 hmono n (jR4.J 0) v + (1 / 2 : ℝ) •
    (ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M1 ncBlock_M1_zero (pr4 2) n
        v (rOpL sphere3_chartsOnto G δ h0 hmono n v) +
      ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M2 ncBlock_M2_zero (pr4 2) n
        v (ncBlock_twL δ h0 hmono n (rOpL sphere3_chartsOnto G δ h0 hmono n v)))

/-- **The decomposition of the section** (`Γ(0, 0)⁻¹ = 1`): `f(η) = ½ (dη + J(0) dη j) +
½ (M₁(η₂) dη + M₂(η₂) dη j)`. -/
theorem ncBlock_ncF_eq (η : Section Euc4 sphere3) :
    ncF η = projF (jR4.J 0) (dForm η) + (1 / 2 : ℝ) •
      ((fun y => (ncBlock_M1 (pr4 2 (η y))).comp (dForm η y)) +
        fun y => (ncBlock_M2 (pr4 2 (η y))).comp
          (twist (ContinuousLinearMap.id ℝ Euc4) (dForm η) y)) := by
  funext y
  ext w : 1
  rw [ncF_apply, jR4_J_zero]
  simp only [NodalSurface.dbar, tu_eq_dForm, projF, twist, ncBlock_M1, ncBlock_M2, ncGinv_zero,
    jR4_J_apply, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply, map_add, map_smul, PiLp.proj_apply]
  module

lemma ncBlock_linOpL_zero (v : (blocks A δ h0 hmono) 0) :
    linOpL sphere3_chartsOnto G δ h0 hmono 0 (jR4.J 0) v =
      linOp sphere3_chartsOnto G δ h0 hmono (jR4.J 0) v :=
  toBase_linOpL sphere3_chartsOnto G δ h0 hmono (isEmpty_neck_of_nodes_empty rfl A) 0 _ v

lemma ncBlock_rOpL_zero (v : (blocks A δ h0 hmono) 0) :
    rOpL sphere3_chartsOnto G δ h0 hmono 0 v = rOp sphere3_chartsOnto G δ h0 hmono v :=
  toBase_rOpL sphere3_chartsOnto G δ h0 hmono (isEmpty_neck_of_nodes_empty rfl A) 0 v

/-- **`ncBlock_FL 0` is the block representative of `f`**: for every continuous section `η`
with representatives `v` in the blocks (a section of class `(3, δ₀)`),
`IsFormRep (f(η)) (ncBlock_FL 0 v)`. -/
theorem ncBlock_isFormRep {η : Section Euc4 sphere3}
    (hc : IsContSection (fun _ : sphere3.S => (0 : Euc4)) η) {v : (blocks A δ h0 hmono) 0}
    (hr : IsRep η v) : IsFormRep (ncF η) (ncBlock_FL G δ h0 hmono 0 v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  have h1 := isFormRep_linOp rfl sphere3_chartsOnto (fun _ => rfl) G hc hr (jR4.J 0)
  have hR := isFormRep_rOp rfl sphere3_chartsOnto (fun _ => rfl) G hc hr
  have hW := P_rep sphere3_chartsOnto (fun _ => rfl) hnn (ContinuousLinearMap.id ℝ Euc4)
    (fun _ _ => contDiff_aP sphere3_chartsOnto _ _ _ _ _ _ _)
    (fun _ _ => tsupport_aP _ _ _ _ _ _ _) hR
  have hN1 := ncBlock_isFormRep_mulForm sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M1
    ncBlock_M1_zero (pr4 2) hnn (fun _ => rfl) hr hR
  have hN2 := ncBlock_isFormRep_mulForm sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M2
    ncBlock_M2_zero (pr4 2) hnn (fun _ => rfl) hr hW
  have h := h1.add ((hN1.add hN2).smul (1 / 2 : ℝ))
  rw [← ncBlock_ncF_eq] at h
  unfold ncBlock_FL
  rw [ncBlock_linOpL_zero, ncBlock_rOpL_zero]
  exact h

/-- **`ncBlock_FL 0` maps `H^{3,δ₀}_c(S², u*TQ)` into the fibre**: `f(η)` is anti-linear for
`(j, J(0))` (`ncF_mem`). -/
theorem ncBlock_FL_mem {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    ncBlock_FL G δ h0 hmono 0 v ∈ fibreSpace jR4 A δ h0 hmono := by
  rw [sectionSpace_eq_of_nodes_empty continuous_const rfl A δ h0 hmono] at hv
  obtain ⟨η, hc, -, hr⟩ := hv
  exact formsSub_le jR4 A δ h0 hmono
    ⟨ncF η, fun x _ => ncF_mem η x, ncBlock_isFormRep G δ h0 hmono hc hr⟩

/-- **Level `n` agrees with level `0` along the inclusions.** -/
theorem ncBlock_toBase_FL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (ncBlock_FL G δ h0 hmono n v) =
      ncBlock_FL G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  simp only [ncBlock_FL, map_add, map_smul]
  rw [toBase_linOpL sphere3_chartsOnto G δ h0 hmono hnn, ← ncBlock_linOpL_zero,
    ncBlock_toBase_mulFormL _ _ _ _ _ _ _ _ hnn, ncBlock_toBase_mulFormL _ _ _ _ _ _ _ _ hnn,
    toBase_rOpL sphere3_chartsOnto G δ h0 hmono hnn, ← ncBlock_rOpL_zero, ncBlock_toBase_twL,
    toBase_rOpL sphere3_chartsOnto G δ h0 hmono hnn, ← ncBlock_rOpL_zero]

/-- **Each level map is continuous.** -/
theorem ncBlock_continuous_FL (n : ℕ) : Continuous (ncBlock_FL G δ h0 hmono n) := by
  have hR := (rOpL sphere3_chartsOnto G δ h0 hmono n).continuous
  have h1 := (ncBlock_continuous_mulFormL sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M1
    ncBlock_M1_zero (pr4 2) n).comp (continuous_id.prodMk hR)
  have h2 := (ncBlock_continuous_mulFormL sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M2
    ncBlock_M2_zero (pr4 2) n).comp
      (continuous_id.prodMk ((ncBlock_twL δ h0 hmono n).continuous.comp hR))
  exact (linOpL sphere3_chartsOnto G δ h0 hmono n (jR4.J 0)).continuous.add
    ((h1.add h2).const_smul (1 / 2 : ℝ))

/-! ## 3. The map on the sc-Banach spaces -/

/-- **The block representative of `f`** on level `0` of the sc-structures,
`H^{3,δ₀}_c(S², u*TQ) → H^{2,δ₀}`. -/
def ncBlock_F (v : (secSc A δ h0 hmono) 0) : (fibSc jR4 A δ h0 hmono) 0 :=
  ⟨ncBlock_FL G δ h0 hmono 0 v.1, ncBlock_FL_mem G δ h0 hmono v.2⟩

/-- **`ncBlock_F` represents `f`**: `IsFormRep (f(η)) (F v)` whenever `IsRep η v`, `η`
continuous. -/
theorem ncBlock_F_rep {η : Section Euc4 sphere3}
    (hc : IsContSection (fun _ : sphere3.S => (0 : Euc4)) η) (v : (secSc A δ h0 hmono) 0)
    (hr : IsRep η v.1) : IsFormRep (ncF η) (ncBlock_F G δ h0 hmono v).1 :=
  ncBlock_isFormRep G δ h0 hmono hc hr

/-- **For smooth `η`**: `F` of the blocks of `η` represents `f(η)`. -/
theorem ncBlock_F_rep_smooth {η : Section Euc4 sphere3}
    (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ η) :
    IsFormRep (ncF η) (ncBlock_F G δ h0 hmono
      ⟨smoothBlocks A δ h0 hmono hη, smoothBlocks_mem A δ h0 hmono hη⟩).1 := by
  refine ncBlock_F_rep G δ h0 hmono (fun x => ?_) _ (isRep_smoothBlocks A δ h0 hmono hη)
  simp only [tangentCoordChange_self (mem_extChartAt_source (0 : Euc4))]
  exact hη.continuous.continuousAt

/-- The level map of `F` on level `n`, in the sc-subspaces. -/
lemma ncBlock_FL_mem_level (n : ℕ) (x : (secSc A δ h0 hmono) n) :
    ncBlock_FL G δ h0 hmono n x.1 ∈
      (fibreBlocks A δ h0 hmono).levelSub (fibreSpace jR4 A δ h0 hmono) n := by
  rw [ScBanach.mem_levelSub, ncBlock_toBase_FL]
  exact ncBlock_FL_mem G δ h0 hmono x.2

/-- `F` on level `n`. -/
def ncBlock_Fn (n : ℕ) (x : (secSc A δ h0 hmono) n) : (fibSc jR4 A δ h0 hmono) n :=
  ⟨ncBlock_FL G δ h0 hmono n x.1, ncBlock_FL_mem_level G δ h0 hmono n x⟩

lemma ncBlock_toBase_Fn (n : ℕ) (x : (secSc A δ h0 hmono) n) :
    (fibSc jR4 A δ h0 hmono).toBase n (ncBlock_Fn G δ h0 hmono n x) =
      ncBlock_F G δ h0 hmono ((secSc A δ h0 hmono).toBase n x) := by
  apply Subtype.ext
  refine ((fibreBlocks A δ h0 hmono).ofSubspaceScale_coe_toBase
    (isClosed_fibreSpace jR4 A δ h0 hmono) n _).trans ?_
  change (fibreBlocks A δ h0 hmono).toBase n (ncBlock_FL G δ h0 hmono n x.1) =
    ncBlock_FL G δ h0 hmono 0 ((secSc A δ h0 hmono).toBase n x).1
  rw [ncBlock_toBase_FL]
  congr 1
  exact ((blocks A δ h0 hmono).ofSubspaceScale_coe_toBase
    (isClosed_sectionSpace A δ h0 hmono) n x).symm

lemma ncBlock_levelMap_eq (n : ℕ) (x : (secSc A δ h0 hmono) n) :
    levelMap (ncBlock_F G δ h0 hmono) n x = ncBlock_Fn G δ h0 hmono n x :=
  levelMap_eq_of_toBase_eq (ncBlock_toBase_Fn G δ h0 hmono n x)

/-- **`f` is sc⁰** (Definition 1.1.13 of the book, 2021): it maps level `m` of
`H^{3,δ₀}_c(S², u*TQ)` (class `(3+m, δ_m)`) into level `m` of the fibre (class `(2+m, δ_m)`), and
each level map is continuous. -/
theorem ncBlock_isSc0 : IsSc0 (secSc A δ h0 hmono) (fibSc jR4 A δ h0 hmono) univ
    (ncBlock_F G δ h0 hmono) where
  mem_range m x _ := ⟨ncBlock_Fn G δ h0 hmono m x, ncBlock_toBase_Fn G δ h0 hmono m x⟩
  continuousOn m := by
    refine Continuous.continuousOn ?_
    rw [funext (ncBlock_levelMap_eq G δ h0 hmono m)]
    exact ((ncBlock_continuous_FL G δ h0 hmono m).comp continuous_subtype_val).subtype_mk _

/-- **`f` preserves the levels**: a section of class `(3+m, δ_m)` is sent to a form of class
`(2+m, δ_m)`. -/
theorem ncBlock_mapsTo_level (m : ℕ) (x : (secSc A δ h0 hmono) m) :
    ncBlock_F G δ h0 hmono ((secSc A δ h0 hmono).toBase m x) ∈
      range ((fibSc jR4 A δ h0 hmono).toBase m) :=
  ⟨ncBlock_Fn G δ h0 hmono m x, ncBlock_toBase_Fn G δ h0 hmono m x⟩

/-- At the centre, `F(0) = 0`. -/
theorem ncBlock_F_zero : ncBlock_F G δ h0 hmono 0 = 0 := by
  have h := ncBlock_F_rep G δ h0 hmono (η := 0) isContSection_zero 0 isRep_zero
  rw [ncF_zero] at h
  exact Subtype.ext (h.unique isFormRep_zero)

end Section

end GWMemoir
