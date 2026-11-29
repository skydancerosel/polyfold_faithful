import GWMemoir.NcNodeBase
import GWMemoir.NonconstBlockRec

/-!
# Multiplication by the coefficients of the section on the core, on the blocks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and (4.28)
(p. 124), for the data of `GWMemoir.NcNodeBase`: the coefficients `M(u(y), χ(y) η(y))` of the
section are needed on the support of the fibre cut-off of each disc, and there only through `χ η`
and `u = χ u`, which live in the disc `i₀` carrying `χ`.

## The rebuilt coordinates

`rec_{i,l} v = χ_P · (χ ∘ z_i)/(β ∘ ψ_i) · (v_{i₀,l} ∘ ψ_i)`, with `ψ_i` a change of charts from
the disc `i` to the disc `i₀` on `{r² ≤ 3/16} ∩ z_i⁻¹(supp χ)` (`ncBlock_exists_cc`).  On the
representative `v` of a section `η`, `rec_{i,l} v = χ_P · e_l*(χ η) ∘ z_i` (`NcNodeData.recL_rep`),
with no condition on the necks: only the disc `i₀` is read.

## The multiplication

For a smooth `M : E → E → End E` with `M 0 0 = 0`, `NcNodeData.mulFormL n v₁ v₂` multiplies the disc
blocks of a form by the matrix of `M(χ η₁, χ η₂)`, computed from `(rec v₁, rec v₂)` by the
composition of several variables (`NcAny.compHV`), and is `0` on the neck blocks.

* **`NcNodeData.isFormRep_mulForm`**: on representatives, it represents `y ↦ M(χη₁, χη₂) ∘ ξ(y)`,
  neck blocks included (the form vanishes on the polar regions, where `χ = 0`);
* `NcNodeData.toBase_mulFormL`: level `n` agrees with level `0`;
* `NcNodeData.contDiff_mulForm`: it is `C^∞` in all its arguments on every level.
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
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (N : NcNodeData E A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-! ## 1. The rebuilt coordinates -/

section Rec

/-- The change of charts from the disc `i` to the disc `i₀` on the piece of `supp χ`. -/
def recD (i : Fin A.nd) : ChartChange :=
  (ncBlock_exists_cc twoSpheres_chartsOnto (ρ := N.chi) (z := A.center i) (ε := A.ε i)
    (A.ε_pos i).ne' (A.ε_pos N.i0).ne' N.chi_disc).choose

lemma recD_K (i : Fin A.nd) : (N.recD i).K = ncBlock_pK N.chi (A.center i) (A.ε i) :=
  (ncBlock_exists_cc twoSpheres_chartsOnto (ρ := N.chi) (z := A.center i) (ε := A.ε i)
    (A.ε_pos i).ne' (A.ε_pos N.i0).ne' N.chi_disc).choose_spec.1

lemma recD_ψ (i : Fin A.nd) : ∀ p ∈ (N.recD i).K,
    (N.recD i).ψ p = dtrans (A.center i) (A.ε i) (A.center N.i0) (A.ε N.i0) p :=
  (ncBlock_exists_cc twoSpheres_chartsOnto (ρ := N.chi) (z := A.center i) (ε := A.ε i)
    (A.ε_pos i).ne' (A.ε_pos N.i0).ne' N.chi_disc).choose_spec.2

/-- The coefficient `χ_P · (χ ∘ z_i)/(β ∘ dtrans)`. -/
abbrev recC (i : Fin A.nd) : ℝ × ℝ → ℝ :=
  ncBlock_coefR N.chi (A.center i) (A.ε i) (A.center N.i0) (A.ε N.i0)

lemma recC_smooth (i : Fin A.nd) : ContDiff ℝ ∞ (N.recC i) :=
  contDiff_ncBlock_coefR twoSpheres_chartsOnto N.chi _ _ _ _ N.chi_disc

lemma recC_supp (i : Fin A.nd) : tsupport (N.recC i) ⊆ (N.recD i).K :=
  (N.recD_K i).symm ▸ tsupport_ncBlock_coefR twoSpheres_chartsOnto _ _ _ _ _

/-- **The coordinate `l` of `χ η` rebuilt in the disc `i`, on level `n`**. -/
def recL (n : ℕ) (il : Fin A.nd × Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ((N.recD il.1).op (3 + n) (Neck.δ_nonneg δ h0 hmono n) (N.recC_smooth il.1)
      (N.recC_supp il.1) (Neck.δ_nonneg δ h0 hmono n)).comp
    (secProjL δ h0 hmono n (N.i0, il.2))

lemma val_recL (n : ℕ) (il : Fin A.nd × Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    H.val (N.recL δ h0 hmono n il v) =
      (N.recD il.1).compMul (N.recC il.1) (H.val (v.1 (N.i0, il.2))) :=
  ChartChange.val_op (N.recC_smooth il.1) (N.recC_supp il.1) (Neck.δ_nonneg δ h0 hmono n) _

/-- **The rebuilt coordinate on level `n` agrees with level `0` along the inclusions.** -/
lemma val_recL_toBase (n : ℕ) (il : Fin A.nd × Fin (Module.finrank ℝ E))
    (v : (blocks A δ h0 hmono) n) :
    H.val (N.recL δ h0 hmono n il v) =
      H.val (N.recL δ h0 hmono 0 il ((blocks A δ h0 hmono).toBase n v)) := by
  rw [val_recL, val_recL, val_blocks_toBase]

lemma recC_mul_eq {i : Fin A.nd} (l : Fin (Module.finrank ℝ E)) (η : Section E twoSpheres)
    (p : ℝ × ℝ) :
    N.recC i p * discRep A N.i0 l η ((N.recD i).ψ p) =
      chiP p * crd l (N.chiEta η (twoSpheres.discPt (A.center i) (A.ε i) p)) := by
  by_cases hp : p ∈ ncBlock_pK N.chi (A.center i) (A.ε i)
  · have hpD := ncBlock_pK_sub N.chi_disc hp
    rw [N.recD_ψ i p ((N.recD_K i) ▸ hp), discRep_const (fun _ => rfl),
      discPt_trans (A.ε_pos N.i0).ne' (pieceDom_sub hpD).1]
    have hne := (discCut_pos (pieceDom_sub hpD).2).ne'
    rw [recC, ncBlock_coefR, chiEta, map_smul, smul_eq_mul]
    field_simp
  · have h0' : N.recC i p = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_ncBlock_coefR
        twoSpheres_chartsOnto _ _ _ _ _ h)
    have h1 := ncBlock_pieceR_zero hp
    rw [h0', zero_mul, chiEta, map_smul, smul_eq_mul, ← mul_assoc, h1, zero_mul]

/-- **On the representative of a section, the rebuilt coordinate is `χ_P · e_l*(χ η) ∘ z_i`.** -/
theorem recL_rep {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (i : Fin A.nd) (l : Fin (Module.finrank ℝ E)) :
    (H.val (N.recL δ h0 hmono 0 (i, l) v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      chiP x * crd l (N.chiEta η (twoSpheres.discPt (A.center i) (A.ε i) x)) := by
  rw [val_recL]
  filter_upwards [(N.recD i).coeFn_compMul (N.recC_smooth i).continuous (N.recC_supp i)
      (H.val (v.1 (N.i0, l))),
    ChartChange.comp_congr (N.recC_supp i) (hr.1 N.i0 l)] with x h1 h2
  rw [h1]
  exact h2.trans (N.recC_mul_eq l η x)

end Rec

/-! ## 2. The multiplication -/

section MulForm

variable {M : E → E → E →L[ℝ] E} (hM : ContDiff ℝ ∞ (Function.uncurry M)) (hM0 : M 0 0 = 0)

/-- The tuple `(rec v₁, rec v₂)` in the disc `i`, on level `n`. -/
def tup (n : ℕ) (v₁ v₂ : (blocks A δ h0 hmono) n) (i : Fin A.nd) :
    Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) → H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  Sum.elim (fun l => N.recL δ h0 hmono n (i, l) v₁) (fun l => N.recL δ h0 hmono n (i, l) v₂)

/-- The coefficient `g_{kk'}(rec v₁, rec v₂) ∈ H^{3+n,δ_n}`. -/
def coefH (n : ℕ) (v₁ v₂ : (blocks A δ h0 hmono) n) (i : Fin A.nd)
    (k k' : Fin (Module.finrank ℝ E)) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  NcAny.compHV (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n) (contDiff_ncAny_g hM k k')
    (ncAny_g_zero hM0 k k') (N.tup δ h0 hmono n v₁ v₂ i)

/-- The block `o = (i, d, k)` of the multiplication. -/
def mulBlock (n : ℕ) (v₁ v₂ : (blocks A δ h0 hmono) n) (o : Ix A) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ k', (ncBlock_mulL δ h0 hmono n (N.coefH δ h0 hmono hM hM0 n v₁ v₂ o.1 o.2.2 k')).comp
    ((ContinuousLinearMap.proj (o.1, o.2.1, k')).comp (ContinuousLinearMap.fst ℝ _ _))

/-- **Multiplication of a form by `M(χη₁, χη₂)` on the blocks of level `n`**: the disc blocks
`∑_{k'} g_{kk'}(rec v₁, rec v₂) · w_{i,d,k'}`, `0` on the neck blocks. -/
def mulFormL (n : ℕ) (v₁ v₂ : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => N.mulBlock δ h0 hmono hM hM0 n v₁ v₂ o).prod 0

lemma mulFormL_fst (n : ℕ) (v₁ v₂ : (blocks A δ h0 hmono) n) (w : (fibreBlocks A δ h0 hmono) n)
    (o : Ix A) :
    (N.mulFormL δ h0 hmono hM hM0 n v₁ v₂ w).1 o = ∑ k', ncBlock_mulL δ h0 hmono n
      (N.coefH δ h0 hmono hM hM0 n v₁ v₂ o.1 o.2.2 k') (w.1 (o.1, o.2.1, k')) := by
  change N.mulBlock δ h0 hmono hM hM0 n v₁ v₂ o w = _
  rw [mulBlock, _root_.sum_apply]
  rfl

lemma mulFormL_snd (n : ℕ) (v₁ v₂ : (blocks A δ h0 hmono) n) (w : (fibreBlocks A δ h0 hmono) n) :
    (N.mulFormL δ h0 hmono hM hM0 n v₁ v₂ w).2 = 0 := rfl

lemma val_tup (n : ℕ) (v₁ v₂ : (blocks A δ h0 hmono) n) (i : Fin A.nd) (x : ℝ × ℝ) :
    (fun c => H.val (N.tup δ h0 hmono n v₁ v₂ i c) x) =
      Sum.elim (fun l => H.val (N.recL δ h0 hmono n (i, l) v₁) x)
        (fun l => H.val (N.recL δ h0 hmono n (i, l) v₂) x) := by
  funext c; cases c <;> rfl

lemma coeFn_mulFormL (n : ℕ) (v₁ v₂ : (blocks A δ h0 hmono) n)
    (w : (fibreBlocks A δ h0 hmono) n) (o : Ix A) :
    (H.val ((N.mulFormL δ h0 hmono hM hM0 n v₁ v₂ w).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ k', ncAny_g M o.2.2 k'
        (Sum.elim (fun l => H.val (N.recL δ h0 hmono n (o.1, l) v₁) x)
          (fun l => H.val (N.recL δ h0 hmono n (o.1, l) v₂) x)) *
          H.val (w.1 (o.1, o.2.1, k')) x := by
  rw [mulFormL_fst]
  have e : H.val (∑ k', ncBlock_mulL δ h0 hmono n
      (N.coefH δ h0 hmono hM hM0 n v₁ v₂ o.1 o.2.2 k') (w.1 (o.1, o.2.1, k'))) =
      ∑ k', H.val (ncBlock_mulL δ h0 hmono n
        (N.coefH δ h0 hmono hM hM0 n v₁ v₂ o.1 o.2.2 k') (w.1 (o.1, o.2.1, k'))) :=
    map_sum (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _
  rw [e]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun k' => H.val
      (ncBlock_mulL δ h0 hmono n
        (N.coefH δ h0 hmono hM hM0 n v₁ v₂ o.1 o.2.2 k') (w.1 (o.1, o.2.1, k'))),
    ae_all_iff.2 fun k' => ncBlock_val_mulL δ h0 hmono n
      (N.coefH δ h0 hmono hM hM0 n v₁ v₂ o.1 o.2.2 k') (w.1 (o.1, o.2.1, k')),
    ae_all_iff.2 fun k' => NcAny.val_compHV (by omega : 3 ≤ 3 + n)
      (Neck.δ_nonneg δ h0 hmono n) (contDiff_ncAny_g hM o.2.2 k') (ncAny_g_zero hM0 o.2.2 k')
      (N.tup δ h0 hmono n v₁ v₂ o.1)] with x h1 h2 h3
  rw [h1]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [h2 k', coefH, h3 k', val_tup]

/-- **The multiplication on level `n` agrees with level `0` along the inclusions.** -/
lemma toBase_mulFormL (n : ℕ) (v₁ v₂ : (blocks A δ h0 hmono) n)
    (w : (fibreBlocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (N.mulFormL δ h0 hmono hM hM0 n v₁ v₂ w) =
      N.mulFormL δ h0 hmono hM hM0 0 ((blocks A δ h0 hmono).toBase n v₁)
        ((blocks A δ h0 hmono).toBase n v₂) ((fibreBlocks A δ h0 hmono).toBase n w) := by
  refine fibre_ext_val δ h0 hmono (fun o => ?_) (fun jk => ?_)
  · rw [fibre_toBase_fst]
    apply Lp.ext
    filter_upwards [N.coeFn_mulFormL δ h0 hmono hM hM0 n v₁ v₂ w o,
      N.coeFn_mulFormL δ h0 hmono hM hM0 0 ((blocks A δ h0 hmono).toBase n v₁)
        ((blocks A δ h0 hmono).toBase n v₂) ((fibreBlocks A δ h0 hmono).toBase n w) o]
      with x h1 h2
    refine h1.trans (Eq.trans ?_ h2.symm)
    simp only [N.val_recL_toBase δ h0 hmono n]
    exact Finset.sum_congr rfl fun k' _ => by rw [fibre_toBase_fst]
  · rw [val_fibreNeck_toBase]
    exact (map_zero (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n))).trans
      (map_zero (valCLM 2 (Neck.δ_nonneg δ h0 hmono 0))).symm

/-- The disc blocks of `w` represent `ξ` (no condition on the neck blocks). -/
def IsDiscRep (ξ : Form E twoSpheres) (w : (fibreBlocks A δ h0 hmono) 0) : Prop :=
  ∀ i d k, (H.val (fDiscBlock w i d k) : ℝ × ℝ → ℝ) =ᵐ[cyl] formDiscRep A i d k ξ

include hM0 in
/-- The form `M(χη₁, χη₂) ∘ ξ` vanishes on the polar regions of the necks. -/
lemma formNeckRep_mul (η₁ η₂ : Section E twoSpheres) (ξ : Form E twoSpheres) (j : Fin A.nn)
    (k : Fin (Module.finrank ℝ E)) :
    formNeckRep A j k (fun y => (M (N.chiEta η₁ y) (N.chiEta η₂ y)).comp (ξ y)) = 0 := by
  funext p
  by_cases hp : A.s0 j ≤ p.1
  · have hc := N.chi_polar j p hp
    have e1 : N.chiEta η₁ (twoSpheres.polar (A.hol j) p) = 0 := by rw [chiEta, hc, zero_smul]
    have e2 : N.chiEta η₂ (twoSpheres.polar (A.hol j) p) = 0 := by rw [chiEta, hc, zero_smul]
    simp only [formNeckRep, NodalSurface.formInPolar, e1, e2, hM0, ContinuousLinearMap.zero_comp,
      Pi.zero_apply]
    refine mul_eq_zero_of_right _ ?_
    erw [_root_.zero_apply, map_zero]
    exact map_zero (crd k)
  · have h : Real.smoothTransition (p.1 - A.s0 j) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 hp])
    simp [formNeckRep, h]

include hM0 in
/-- **`mulFormL` represents `y ↦ M(χη₁, χη₂) ∘ ξ(y)`** on the representatives `v₁` of `η₁`,
`v₂` of `η₂` and a tuple `w` whose disc blocks represent `ξ`. -/
theorem isFormRep_mulForm {η₁ η₂ : Section E twoSpheres} {v₁ v₂ : (blocks A δ h0 hmono) 0}
    (hr₁ : IsRep η₁ v₁) (hr₂ : IsRep η₂ v₂) {ξ : Form E twoSpheres}
    {w : (fibreBlocks A δ h0 hmono) 0} (hw : IsDiscRep δ h0 hmono ξ w) :
    IsFormRep (fun y => (M (N.chiEta η₁ y) (N.chiEta η₂ y)).comp (ξ y))
      (N.mulFormL δ h0 hmono hM hM0 0 v₁ v₂ w) := by
  refine ⟨fun i d k => ?_, fun j k => ?_⟩
  · filter_upwards [N.coeFn_mulFormL δ h0 hmono hM hM0 0 v₁ v₂ w (i, d, k),
      ae_all_iff.2 fun l => N.recL_rep δ h0 hmono hr₁ i l,
      ae_all_iff.2 fun l => N.recL_rep δ h0 hmono hr₂ i l,
      ae_all_iff.2 fun k' => hw i d k'] with x h1 h2 h3 h4
    refine h1.trans (Eq.trans ?_ (ncAny_mulForm_pt (M := M) (A := A) (fun _ => rfl) ξ
      (N.chiEta η₁) (N.chiEta η₂) i d k x))
    have h4' : ∀ k', (H.val (w.1 (i, d, k')) : ℝ × ℝ → ℝ) x = formDiscRep A i d k' ξ x := h4
    have e1 : (fun l => H.val (N.recL δ h0 hmono 0 (i, l) v₁) x) =
        fun l => chiP x * crd l (N.chiEta η₁ (twoSpheres.discPt (A.center i) (A.ε i) x)) :=
      funext h2
    have e2 : (fun l => H.val (N.recL δ h0 hmono 0 (i, l) v₂) x) =
        fun l => chiP x * crd l (N.chiEta η₂ (twoSpheres.discPt (A.center i) (A.ε i) x)) :=
      funext h3
    rw [e1, e2]
    exact Finset.sum_congr rfl fun k' _ => by rw [h4' k']
  · rw [N.formNeckRep_mul hM0 η₁ η₂ ξ j k]
    filter_upwards [val_zero_ae (k := 2) (hd := Neck.δ_nonneg δ h0 hmono 0)] with x hx
    exact hx

/-- **`x ↦ M(p₁ x, p₂ x)(r x)` on the blocks is `C^∞`** on every level. -/
theorem contDiff_mulForm {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (n : ℕ)
    {p₁ p₂ : Z → (blocks A δ h0 hmono) n} (hp₁ : ContDiff ℝ ∞ p₁) (hp₂ : ContDiff ℝ ∞ p₂)
    {r : Z → (fibreBlocks A δ h0 hmono) n} (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ fun z => N.mulFormL δ h0 hmono hM hM0 n (p₁ z) (p₂ z) (r z) := by
  have ht : ∀ i, ContDiff ℝ ∞ fun z => N.tup δ h0 hmono n (p₁ z) (p₂ z) i := by
    intro i
    refine contDiff_pi.2 fun c => ?_
    cases c with
    | inl l => exact (N.recL δ h0 hmono n (i, l)).contDiff.comp hp₁
    | inr l => exact (N.recL δ h0 hmono n (i, l)).contDiff.comp hp₂
  have hc : ∀ i k k', ContDiff ℝ ∞ fun z =>
      N.coefH δ h0 hmono hM hM0 n (p₁ z) (p₂ z) i k k' := fun i k k' =>
    (NcAny.contDiff_compHV (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
      (contDiff_ncAny_g hM k k') (ncAny_g_zero hM0 k k')).comp (ht i)
  have hb : ∀ o : Ix A, ContDiff ℝ ∞ fun z =>
      N.mulBlock δ h0 hmono hM hM0 n (p₁ z) (p₂ z) o (r z) := by
    intro o
    have e : (fun z => N.mulBlock δ h0 hmono hM hM0 n (p₁ z) (p₂ z) o (r z)) =
        fun z => ∑ k', ncBlock_mulL δ h0 hmono n
          (N.coefH δ h0 hmono hM hM0 n (p₁ z) (p₂ z) o.1 o.2.2 k')
          ((r z).1 (o.1, o.2.1, k')) := by
      funext z
      rw [mulBlock, _root_.sum_apply]
      rfl
    rw [e]
    refine ContDiff.sum fun k' _ => ((ncBlock_mulL δ h0 hmono n).contDiff.comp
      (hc o.1 o.2.2 k')).clm_apply ?_
    let L : (fibreBlocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
      (ContinuousLinearMap.proj (o.1, o.2.1, k')).comp (ContinuousLinearMap.fst ℝ _ _)
    exact L.contDiff.comp hr
  have e : (fun z => N.mulFormL δ h0 hmono hM hM0 n (p₁ z) (p₂ z) (r z)) = fun z =>
      ((fun o : Ix A => N.mulBlock δ h0 hmono hM hM0 n (p₁ z) (p₂ z) o (r z)),
        (0 : (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E) =>
          Neck.scCylOff 2 δ h0 hmono) n)) := by
    funext z
    exact Prod.ext (funext fun o => rfl) rfl
  rw [e]
  exact (contDiff_pi.2 hb).prodMk contDiff_const

end MulForm

end NcNodeData

end GWMemoir
