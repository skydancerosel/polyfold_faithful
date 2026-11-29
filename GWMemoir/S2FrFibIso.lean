import GWMemoir.S2FrSecIso

/-!
# The fibre at `u = id`: `(0,1)`-forms with values in `TS²` and in `O(2)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118)
at `u = id` on `sphere3`, for the standard complex structure `J = jStd` of `S²`.  Since `Ψ` is
complex linear (`GWMemoir.s2Psi_j`) and `Ψ⁻¹` is complex linear and kills `im P₂`
(`s2PsiInv_I`, `s2PsiInv_P2`), `ξ ↦ Ψ ∘ ξ` carries the `(0,1)`-forms with values in `TS²` onto
the `(0,1)`-forms with values in `ker P₂`.

* `s2KL n`, `s2LL n`: the block operators `ξ ↦ Ψ ∘ ξ`, `ζ ↦ Ψ⁻¹ ∘ ζ` on the fibre blocks of
  level `n`, with the coefficients of `GWMemoir.s2TL`, `GWMemoir.s2SL`;
* **`s2K_isFormRep`**, **`s2L_isFormRep`**: they represent `ξ ↦ Ψ ∘ ξ`, `ζ ↦ Ψ⁻¹ ∘ ζ`;
* **`s2FibIso`**: an sc-isomorphism from the fibre at `u = id` (for `jStd`) onto the forms with
  values in `ker P₂` of `GWMemoir.iokFib` (the target of `okOp 2`), which maps the
  representatives of `ξ` to the representatives of `Ψ ∘ ξ` (`s2FibIso_isFormRep`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. `Ψ⁻¹` on all of `ℂ²` -/

section Inv

/-- **`Ψ⁻¹` kills `im P₂`.** -/
theorem s2PsiInv_P2 (y : S2) (x : C2) : s2PsiInv y (P2 y x) = 0 := by
  by_cases hy2 : y = pt 2
  · have hy : y ∈ tauC.source := hy2 ▸ pt2_mem_tauC
    rw [s2PsiInv_tau hy, P2_tau hy, ContinuousLinearMap.comp_apply, s2piM_prj, map_zero]
  · rw [s2PsiInv_sig hy2, P2_sig hy2, ContinuousLinearMap.comp_apply, s2piP_prj, map_zero]

lemma s2PsiInv_one_sub (y : S2) (x : C2) : s2PsiInv y ((1 - P2 y) x) = s2PsiInv y x := by
  rw [_root_.sub_apply, one_apply_eq_self, map_sub, s2PsiInv_P2, sub_zero]

lemma P2_one_sub (y : S2) (x : C2) : P2 y ((1 - P2 y) x) = 0 := by
  rw [_root_.sub_apply, one_apply_eq_self, map_sub, P2, projK_idem, sub_self]

/-- **`Ψ Ψ⁻¹ = 1 − P₂`.** -/
theorem s2Psi_s2PsiInv' (y : S2) (x : C2) : s2Psi y (s2PsiInv y x) = (1 - P2 y) x := by
  rw [← s2PsiInv_one_sub]
  exact s2Psi_s2PsiInv y (P2_one_sub y x)

/-- **`Ψ⁻¹` is complex linear**: `Ψ⁻¹(y)(i x) = j_y Ψ⁻¹(y) x`. -/
theorem s2PsiInv_I (y : S2) (x : C2) :
    s2PsiInv y (Complex.I • x) = jStdMap y (s2PsiInv y x) := by
  have h := congrArg (s2PsiInv y) (s2Psi_j y (s2PsiInv y x))
  rw [s2PsiInv_s2Psi, s2Psi_s2PsiInv', ← one_sub_P2_smul, s2PsiInv_one_sub] at h
  exact h.symm

end Inv

/-! ## 2. Closures -/

section Closure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {u : sphere3.S → Q} {A : SectionAtlas (E := E) sphere3 u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {J : AlmostComplexStructure E Q}

lemma s2_eq_on_fibre {F : Type} [TopologicalSpace F] [T2Space F]
    {f g : (fibreBlocks A δ h0 hmono) 0 → F} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ w ∈ formsSub J A δ h0 hmono, f w = g w) {w : (fibreBlocks A δ h0 hmono) 0}
    (hw : w ∈ fibreSpace J A δ h0 hmono) : f w = g w := by
  have hw' : w ∈ closure (formsSub J A δ h0 hmono : Set _) := by
    rw [← Submodule.topologicalClosure_coe]; exact hw
  exact Set.EqOn.closure h hf hg hw'

lemma s2_map_fibre {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E' Q']
    [IsManifold 𝓘(ℝ, E') ∞ Q'] {u' : sphere3.S → Q'} {B : SectionAtlas (E := E') sphere3 u'}
    {J' : AlmostComplexStructure E' Q'}
    (f : (fibreBlocks A δ h0 hmono) 0 →L[ℝ] (fibreBlocks B δ h0 hmono) 0)
    (h : ∀ w ∈ formsSub J A δ h0 hmono, f w ∈ formsSub J' B δ h0 hmono)
    {w : (fibreBlocks A δ h0 hmono) 0} (hw : w ∈ fibreSpace J A δ h0 hmono) :
    f w ∈ fibreSpace J' B δ h0 hmono := by
  have hw' : w ∈ closure (formsSub J A δ h0 hmono : Set _) := by
    rw [← Submodule.topologicalClosure_coe]; exact hw
  have := map_mem_closure f.continuous hw' h
  change _ ∈ (((formsSub J' B δ h0 hmono).topologicalClosure :
    Submodule ℝ ((fibreBlocks B δ h0 hmono) 0)) : Set ((fibreBlocks B δ h0 hmono) 0))
  rw [Submodule.topologicalClosure_coe]; exact this

end Closure

/-! ## 3. The block operators on the fibre -/

section Blocks

variable (A : SectionAtlas (E := E2) sphere3 ncMU) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- The block `(i, d, k)` of `ξ ↦ Ψ ∘ ξ` on level `n`. -/
def s2KBlk (n : ℕ) (o : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ C2)) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ l, (idCC.op (2 + n) (Neck.δ_nonneg δ h0 hmono n) (contDiff_s2cT A o.1 o.2.2 l)
      (tsupport_s2cT A o.1 o.2.2 l) (Neck.δ_nonneg δ h0 hmono n)).comp
        ((ContinuousLinearMap.proj ((o.1, o.2.1, l) : Ix A)).comp (ContinuousLinearMap.fst ℝ _ _))

/-- The block `(i, d, l)` of `ζ ↦ Ψ⁻¹ ∘ ζ` on level `n`. -/
def s2LBlk (n : ℕ) (o : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E2)) :
    (fibreBlocks (s2AtlasC A) δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ k, (idCC.op (2 + n) (Neck.δ_nonneg δ h0 hmono n) (contDiff_s2cS A o.1 o.2.2 k)
      (tsupport_s2cS A o.1 o.2.2 k) (Neck.δ_nonneg δ h0 hmono n)).comp
        ((ContinuousLinearMap.proj ((o.1, o.2.1, k) : Ix (s2AtlasC A))).comp
          (ContinuousLinearMap.fst ℝ _ _))

/-- **`ξ ↦ Ψ ∘ ξ` on the fibre blocks of level `n`**, `0` on the neck blocks. -/
def s2KL (n : ℕ) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks (s2AtlasC A) δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => s2KBlk A δ h0 hmono n o).prod 0

/-- **`ζ ↦ Ψ⁻¹ ∘ ζ` on the fibre blocks of level `n`**, `0` on the neck blocks. -/
def s2LL (n : ℕ) :
    (fibreBlocks (s2AtlasC A) δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => s2LBlk A δ h0 hmono n o).prod 0

lemma val_s2KL (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n)
    (o : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ C2)) :
    H.val ((s2KL A δ h0 hmono n v).1 o) =
      ∑ l, idCC.compMul (s2cT A o.1 o.2.2 l) (H.val (v.1 (o.1, o.2.1, l))) := by
  change H.val (s2KBlk A δ h0 hmono n o v) = _
  rw [s2KBlk, _root_.sum_apply]
  refine (map_sum (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun l _ => ?_)
  exact ChartChange.val_op (contDiff_s2cT A o.1 o.2.2 l) (tsupport_s2cT A o.1 o.2.2 l)
    (Neck.δ_nonneg δ h0 hmono n) _

lemma val_s2LL (n : ℕ) (w : (fibreBlocks (s2AtlasC A) δ h0 hmono) n)
    (o : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E2)) :
    H.val ((s2LL A δ h0 hmono n w).1 o) =
      ∑ k, idCC.compMul (s2cS A o.1 o.2.2 k) (H.val (w.1 (o.1, o.2.1, k))) := by
  change H.val (s2LBlk A δ h0 hmono n o w) = _
  rw [s2LBlk, _root_.sum_apply]
  refine (map_sum (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun k _ => ?_)
  exact ChartChange.val_op (contDiff_s2cS A o.1 o.2.2 k) (tsupport_s2cS A o.1 o.2.2 k)
    (Neck.δ_nonneg δ h0 hmono n) _

lemma toBase_s2KL (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) :
    (fibreBlocks (s2AtlasC A) δ h0 hmono).toBase n (s2KL A δ h0 hmono n v) =
      s2KL A δ h0 hmono 0 ((fibreBlocks A δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin (s2AtlasC A).nn) := isEmpty_neck_of_nodes_empty rfl (s2AtlasC A)
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_fibre_toBase n _ o).trans ?_).trans (val_s2KL A δ h0 hmono 0 _ o).symm
  rw [val_s2KL]
  exact Finset.sum_congr rfl fun l _ => by rw [val_fibre_toBase]

lemma toBase_s2LL (n : ℕ) (w : (fibreBlocks (s2AtlasC A) δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (s2LL A δ h0 hmono n w) =
      s2LL A δ h0 hmono 0 ((fibreBlocks (s2AtlasC A) δ h0 hmono).toBase n w) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_fibre_toBase n _ o).trans ?_).trans (val_s2LL A δ h0 hmono 0 _ o).symm
  rw [val_s2LL]
  exact Finset.sum_congr rfl fun k _ => by rw [val_fibre_toBase]

lemma coeFn_s2K (v : (fibreBlocks A δ h0 hmono) 0)
    (o : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ C2)) :
    (H.val ((s2KL A δ h0 hmono 0 v).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, s2cT A o.1 o.2.2 l x * H.val (v.1 (o.1, o.2.1, l)) x := by
  rw [val_s2KL]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun l => idCC.compMul (s2cT A o.1 o.2.2 l) (H.val (v.1 (o.1, o.2.1, l))),
    ae_all_iff.2 fun l => idCC.coeFn_compMul (contDiff_s2cT A o.1 o.2.2 l).continuous
      (tsupport_s2cT A o.1 o.2.2 l) (H.val (v.1 (o.1, o.2.1, l)))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => h2 l

lemma coeFn_s2L (w : (fibreBlocks (s2AtlasC A) δ h0 hmono) 0)
    (o : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E2)) :
    (H.val ((s2LL A δ h0 hmono 0 w).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ k, s2cS A o.1 o.2.2 k x * H.val (w.1 (o.1, o.2.1, k)) x := by
  rw [val_s2LL]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun k => idCC.compMul (s2cS A o.1 o.2.2 k) (H.val (w.1 (o.1, o.2.1, k))),
    ae_all_iff.2 fun k => idCC.coeFn_compMul (contDiff_s2cS A o.1 o.2.2 k).continuous
      (tsupport_s2cS A o.1 o.2.2 k) (H.val (w.1 (o.1, o.2.1, k)))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun k _ => h2 k

lemma sum_s2cT_form (ξ : Form E2 sphere3) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ C2)) (x : ℝ × ℝ) :
    ∑ l, s2cT A i k l x * formDiscRep A i d l ξ x =
      formDiscRep (s2AtlasC A) i d k (fun y => (s2Psi y).comp (ξ y)) x := by
  set y := sphere3.discPt (A.center i) (A.ε i) x
  set w := ξ y (tangentCoordChange 𝓘(ℝ, E2) (A.center i) y y (EuclideanSpace.single d 1))
  have e : s2PsiC (A.center i) (sphere3.place (A.center i) (A.ε i) x)
      (tangentCoordChange 𝓘(ℝ, E2) y (A.center i) y w) = s2Psi y w :=
    s2PsiC_tcc (A.center i) (sphere3.place (A.center i) (A.ε i) x) w
  have hR : formDiscRep (s2AtlasC A) i d k (fun y => (s2Psi y).comp (ξ y)) x =
      discCut x * crd k (s2Psi y w) := by
    simp only [formDiscRep, formAt_of_const (fun _ => rfl), ContinuousLinearMap.comp_apply]
    rfl
  have hL : ∀ l, formDiscRep A i d l ξ x =
      discCut x * crd l (tangentCoordChange 𝓘(ℝ, E2) y (A.center i) y w) := fun l => by
    simp only [formDiscRep, formAt, ContinuousLinearMap.comp_apply, s2_ncMU_tcc]
    rfl
  rw [hR, ← e, ← s2_sum_crd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hL]
  simp only [s2cT]
  have := discCut_mul_chiP x
  linear_combination (crd k (s2PsiC (A.center i) (sphere3.place (A.center i) (A.ε i) x)
    (Module.finBasis ℝ E2 l)) * crd l (tangentCoordChange 𝓘(ℝ, E2) y (A.center i) y w)) * this

lemma sum_s2cS_form (ζ : Form C2 sphere3) (i : Fin A.nd) (d : Fin 2)
    (l : Fin (Module.finrank ℝ E2)) (x : ℝ × ℝ) :
    ∑ k, s2cS A i l k x * formDiscRep (s2AtlasC A) i d k ζ x =
      formDiscRep A i d l (fun y => (s2PsiInv y).comp (ζ y)) x := by
  set y := sphere3.discPt (A.center i) (A.ε i) x
  set w := ζ y (tangentCoordChange 𝓘(ℝ, E2) (A.center i) y y (EuclideanSpace.single d 1))
  have hR : formDiscRep A i d l (fun y => (s2PsiInv y).comp (ζ y)) x =
      discCut x * crd l (s2PsiInvC (A.center i) (sphere3.place (A.center i) (A.ε i) x) w) := by
    simp only [formDiscRep, formAt, ContinuousLinearMap.comp_apply, s2_ncMU_tcc]
    rfl
  have hL : ∀ k, formDiscRep (s2AtlasC A) i d k ζ x = discCut x * crd k w := fun k => by
    simp only [formDiscRep, formAt_of_const (fun _ => rfl), ContinuousLinearMap.comp_apply]
    rfl
  rw [hR, ← s2_sum_crd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hL]
  simp only [s2cS]
  have := discCut_mul_chiP x
  linear_combination (crd l (s2PsiInvC (A.center i) (sphere3.place (A.center i) (A.ε i) x)
    (Module.finBasis ℝ C2 k)) * crd k w) * this

/-- **`ξ ↦ Ψ ∘ ξ` on the blocks represents `ξ ↦ Ψ ∘ ξ`.** -/
theorem s2K_isFormRep {ξ : Form E2 sphere3} {v : (fibreBlocks A δ h0 hmono) 0}
    (hr : IsFormRep ξ v) :
    IsFormRep (A := s2AtlasC A) (fun y => (s2Psi y).comp (ξ y)) (s2KL A δ h0 hmono 0 v) := by
  have hnn : IsEmpty (Fin (s2AtlasC A).nn) := isEmpty_neck_of_nodes_empty rfl (s2AtlasC A)
  refine ⟨fun i d k => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_s2K A δ h0 hmono v (i, d, k),
    ae_all_iff.2 fun l => hr.1 i d l] with x h1 h2
  change H.val ((s2KL A δ h0 hmono 0 v).1 (i, d, k)) x = _
  rw [h1, ← sum_s2cT_form A]
  exact Finset.sum_congr rfl fun l _ => by rw [← h2 l]; rfl

/-- **`ζ ↦ Ψ⁻¹ ∘ ζ` on the blocks represents `ζ ↦ Ψ⁻¹ ∘ ζ`.** -/
theorem s2L_isFormRep {ζ : Form C2 sphere3} {w : (fibreBlocks (s2AtlasC A) δ h0 hmono) 0}
    (hr : IsFormRep ζ w) :
    IsFormRep (fun y => (s2PsiInv y).comp (ζ y)) (s2LL A δ h0 hmono 0 w) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine ⟨fun i d l => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_s2L A δ h0 hmono w (i, d, l),
    ae_all_iff.2 fun k => hr.1 i d k] with x h1 h2
  change H.val ((s2LL A δ h0 hmono 0 w).1 (i, d, l)) x = _
  rw [h1, ← sum_s2cS_form A]
  exact Finset.sum_congr rfl fun k _ => by rw [← h2 k]; rfl

lemma s2K_formsSub {v : (fibreBlocks A δ h0 hmono) 0} (hv : v ∈ formsSub jStd A δ h0 hmono) :
    s2KL A δ h0 hmono 0 v ∈ formsSub jC2 (s2AtlasC A) δ h0 hmono := by
  obtain ⟨ξ, ha, hr⟩ := hv
  refine ⟨fun y => (s2Psi y).comp (ξ y), fun x hx => ?_, s2K_isFormRep A δ h0 hmono hr⟩
  have h' : (jStd.J (ncMU x)).comp (ξ x) = -((ξ x).comp (sphere3.j.J x)) := ha x hx
  change (jC2.J 0).comp ((s2Psi x).comp (ξ x)) = -(((s2Psi x).comp (ξ x)).comp (sphere3.j.J x))
  ext1 v
  have hv := congrArg (fun L : E2 →L[ℝ] E2 => s2Psi x (L v)) h'
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply, map_neg] at hv ⊢
  rw [← hv]
  exact (s2Psi_j x (ξ x v)).symm

lemma s2L_formsSub {w : (fibreBlocks (s2AtlasC A) δ h0 hmono) 0}
    (hw : w ∈ formsSub jC2 (s2AtlasC A) δ h0 hmono) :
    s2LL A δ h0 hmono 0 w ∈ formsSub jStd A δ h0 hmono := by
  obtain ⟨ζ, ha, hr⟩ := hw
  refine ⟨fun y => (s2PsiInv y).comp (ζ y), fun x hx => ?_, s2L_isFormRep A δ h0 hmono hr⟩
  have h' : (jC2.J 0).comp (ζ x) = -((ζ x).comp (sphere3.j.J x)) := ha x hx
  change (jStd.J (ncMU x)).comp ((s2PsiInv x).comp (ζ x)) =
    -(((s2PsiInv x).comp (ζ x)).comp (sphere3.j.J x))
  ext1 v
  have hv := congrArg (fun L : E2 →L[ℝ] C2 => s2PsiInv x (L v)) h'
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply, map_neg] at hv ⊢
  rw [← hv]
  exact (s2PsiInv_I x (ζ x v)).symm

end Blocks

/-! ## 4. The sc-isomorphism -/

section Sc

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

lemma s2K_mem {v : (fibreBlocks A δ h0 hmono) 0} (hv : v ∈ fibreSpace jStd A δ h0 hmono) :
    s2KL A δ h0 hmono 0 v ∈ fibreSpace jC2 (s2AtlasC A) δ h0 hmono :=
  s2_map_fibre (s2KL A δ h0 hmono 0) (fun _ hw => s2K_formsSub A δ h0 hmono hw) hv

lemma s2L_mem {w : (fibreBlocks (s2AtlasC A) δ h0 hmono) 0}
    (hw : w ∈ fibreSpace jC2 (s2AtlasC A) δ h0 hmono) :
    s2LL A δ h0 hmono 0 w ∈ fibreSpace jStd A δ h0 hmono :=
  s2_map_fibre (s2LL A δ h0 hmono 0) (fun _ hw => s2L_formsSub A δ h0 hmono hw) hw

/-- `ξ ↦ Ψ ∘ ξ` on level `m` of the fibres. -/
def s2KLvl (m : ℕ) :
    (s2FibSc jStd hA δ h0 hmono) m →L[ℝ] (fibSc jC2 (s2AtlasC A) δ h0 hmono) m :=
  ((s2KL A δ h0 hmono m).comp
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace jStd A δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (fibreBlocks (s2AtlasC A) δ h0 hmono).toBase m (s2KL A δ h0 hmono m x.1) ∈
        fibreSpace jC2 (s2AtlasC A) δ h0 hmono
      rw [toBase_s2KL]
      exact s2K_mem δ h0 hmono x.2

/-- `ζ ↦ Ψ⁻¹ ∘ ζ` on level `m` of the fibres. -/
def s2LLvl (m : ℕ) :
    (fibSc jC2 (s2AtlasC A) δ h0 hmono) m →L[ℝ] (s2FibSc jStd hA δ h0 hmono) m :=
  ((s2LL A δ h0 hmono m).comp ((fibreBlocks (s2AtlasC A) δ h0 hmono).levelSub
    (fibreSpace jC2 (s2AtlasC A) δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (fibreBlocks A δ h0 hmono).toBase m (s2LL A δ h0 hmono m x.1) ∈
        fibreSpace jStd A δ h0 hmono
      rw [toBase_s2LL]
      exact s2L_mem δ h0 hmono x.2

/-- **`ξ ↦ Ψ ∘ ξ` as an sc-operator** on the fibres. -/
def s2KSc : ScOperator (s2FibSc jStd hA δ h0 hmono) (fibSc jC2 (s2AtlasC A) δ h0 hmono) where
  lvl m := s2KLvl hA δ h0 hmono m
  incl_comm m x := Subtype.ext ((fibreBlocks (s2AtlasC A) δ h0 hmono).toBase_injective m (by
    change (fibreBlocks (s2AtlasC A) δ h0 hmono).toBase (m + 1) (s2KL A δ h0 hmono (m + 1) x.1) =
      (fibreBlocks (s2AtlasC A) δ h0 hmono).toBase m
        (s2KL A δ h0 hmono m ((fibreBlocks A δ h0 hmono).incl m x.1))
    rw [toBase_s2KL, toBase_s2KL]
    rfl))

/-- **`ζ ↦ Ψ⁻¹ ∘ ζ` as an sc-operator** on the fibres. -/
def s2LSc : ScOperator (fibSc jC2 (s2AtlasC A) δ h0 hmono) (s2FibSc jStd hA δ h0 hmono) where
  lvl m := s2LLvl hA δ h0 hmono m
  incl_comm m x := Subtype.ext ((fibreBlocks A δ h0 hmono).toBase_injective m (by
    change (fibreBlocks A δ h0 hmono).toBase (m + 1) (s2LL A δ h0 hmono (m + 1) x.1) =
      (fibreBlocks A δ h0 hmono).toBase m
        (s2LL A δ h0 hmono m ((fibreBlocks (s2AtlasC A) δ h0 hmono).incl m x.1))
    rw [toBase_s2LL, toBase_s2LL]
    rfl))

lemma s2K_mem_ker (x : (s2FibSc jStd hA δ h0 hmono) 0) :
    s2KSc hA δ h0 hmono 0 x ∈ iokFib0 jC2 (s2AtlasC A) δ h0 hmono (isHoloProj_projK 2) := by
  refine LinearMap.mem_ker.2 (Subtype.ext ?_)
  change ncGen_mulF δ h0 hmono (isHoloProj_projK 2).smooth 0 (s2KL A δ h0 hmono 0 x.1) = 0
  refine s2_eq_on_fibre (f := fun w => ncGen_mulF δ h0 hmono (isHoloProj_projK 2).smooth 0
      (s2KL A δ h0 hmono 0 w)) (g := fun _ => 0)
    ((ncGen_mulF δ h0 hmono (isHoloProj_projK 2).smooth 0).continuous.comp
      (s2KL A δ h0 hmono 0).continuous) continuous_const (fun w hw => ?_) x.2
  obtain ⟨ξ, -, hr⟩ := hw
  have h1 := ncGen_isFormRep_mulF δ h0 hmono (isHoloProj_projK 2).smooth
    (s2K_isFormRep A δ h0 hmono hr)
  have e : (fun y : sphere3.S => (projK 2 y).comp ((s2Psi y).comp (ξ y))) = 0 := by
    funext y; ext1 v; exact P2_s2Psi y (ξ y v)
  rw [e] at h1
  exact h1.unique isFormRep_zero

lemma s2LK (x : (s2FibSc jStd hA δ h0 hmono) 0) :
    s2LSc hA δ h0 hmono 0 (s2KSc hA δ h0 hmono 0 x) = x := by
  apply Subtype.ext
  change s2LL A δ h0 hmono 0 (s2KL A δ h0 hmono 0 x.1) = x.1
  refine s2_eq_on_fibre (f := fun w => s2LL A δ h0 hmono 0 (s2KL A δ h0 hmono 0 w))
    (g := id) ((s2LL A δ h0 hmono 0).continuous.comp (s2KL A δ h0 hmono 0).continuous)
    continuous_id (fun w hw => ?_) x.2
  obtain ⟨ξ, -, hr⟩ := hw
  have h1 := s2L_isFormRep A δ h0 hmono (s2K_isFormRep A δ h0 hmono hr)
  have e : (fun y : sphere3.S => (s2PsiInv y).comp ((s2Psi y).comp (ξ y))) = ξ := by
    funext y; ext1 v; exact s2PsiInv_s2Psi y (ξ y v)
  rw [e] at h1
  exact h1.unique hr

lemma s2KL_eq (y : (fibSc jC2 (s2AtlasC A) δ h0 hmono) 0) :
    s2KL A δ h0 hmono 0 (s2LL A δ h0 hmono 0 y.1) =
      y.1 - ncGen_mulF δ h0 hmono (isHoloProj_projK 2).smooth 0 y.1 := by
  refine s2_eq_on_fibre (f := fun w => s2KL A δ h0 hmono 0 (s2LL A δ h0 hmono 0 w))
    (g := fun w => w - ncGen_mulF δ h0 hmono (isHoloProj_projK 2).smooth 0 w)
    ((s2KL A δ h0 hmono 0).continuous.comp (s2LL A δ h0 hmono 0).continuous)
    (continuous_id.sub (ncGen_mulF δ h0 hmono (isHoloProj_projK 2).smooth 0).continuous)
    (fun w hw => ?_) y.2
  obtain ⟨ζ, -, hr⟩ := hw
  have h1 := s2K_isFormRep A δ h0 hmono (s2L_isFormRep A δ h0 hmono hr)
  have h2 := hr.sub (ncGen_isFormRep_mulF δ h0 hmono (isHoloProj_projK 2).smooth hr)
  have e : (fun y : sphere3.S => (s2Psi y).comp ((s2PsiInv y).comp (ζ y))) =
      ζ - fun y : sphere3.S => (projK 2 y).comp (ζ y) := by
    funext y; ext1 v
    change s2Psi y (s2PsiInv y (ζ y v)) = ζ y v - projK 2 y (ζ y v)
    exact (s2Psi_s2PsiInv' y (ζ y v)).trans (by rw [_root_.sub_apply, one_apply_eq_self])
  rw [e] at h1
  exact h1.unique h2

lemma s2KL' (y : (fibSc jC2 (s2AtlasC A) δ h0 hmono) 0)
    (hy : y ∈ iokFib0 jC2 (s2AtlasC A) δ h0 hmono (isHoloProj_projK 2)) :
    s2KSc hA δ h0 hmono 0 (s2LSc hA δ h0 hmono 0 y) = y := by
  have hy' : iokMulF jC2 (s2AtlasC A) δ h0 hmono (isHoloProj_projK 2) 0 y = 0 := hy
  have h2 : ncGen_mulF δ h0 hmono (isHoloProj_projK 2).smooth 0 y.1 = 0 :=
    congrArg Subtype.val hy'
  apply Subtype.ext
  change s2KL A δ h0 hmono 0 (s2LL A δ h0 hmono 0 y.1) = y.1
  rw [s2KL_eq, h2, sub_zero]

/-- **The fibre at `u = id` is sc-isomorphic to the forms with values in `O(2)`**: for the
standard complex structure of `S²`, `ξ ↦ Ψ ∘ ξ` is an sc-isomorphism from the fibre at `u = id`
onto the forms with values in `ker P₂` (`GWMemoir.iokFib`, the target of `okOp 2`). -/
def s2FibIso : ScIso (s2FibSc jStd hA δ h0 hmono)
    (iokFib jC2 (s2AtlasC A) δ h0 hmono (isHoloProj_projK 2)) :=
  s2IsoOf (iok_isScSubspace_fib jC2 (s2AtlasC A) δ h0 hmono (isHoloProj_projK 2))
    (s2KSc hA δ h0 hmono) (s2LSc hA δ h0 hmono) (s2K_mem_ker hA δ h0 hmono)
    (s2LK hA δ h0 hmono) (s2KL' hA δ h0 hmono)

/-- **`s2FibIso` maps the representatives of `ξ` to the representatives of `Ψ ∘ ξ`.** -/
theorem s2FibIso_isFormRep {ξ : Form E2 sphere3} {v : (s2FibSc jStd hA δ h0 hmono) 0}
    (hr : IsFormRep ξ v.1) :
    IsFormRep (A := s2AtlasC A) (fun y => (s2Psi y).comp (ξ y))
      (s2FibIso hA δ h0 hmono 0 v).1.1 :=
  s2K_isFormRep A δ h0 hmono hr

end Sc

end GWMemoir
