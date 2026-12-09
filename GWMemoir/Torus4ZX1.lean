import GWMemoir.Torus4ZW3

/-!
# The transfer of forms from the two spheres to the sphere, I: sides, disc pieces, assembly

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and §3.1 (p. 66).

The form version of `GWMemoir.Torus4GlobK5`, first part.  For an atlas `A` of `twoSpheres` and an
atlas `As` of `sphere3`, the form `φ ν_b` (`ν_b = zwSide (t4kkι b) ν` the side `b` of `ν`) on a
disc `(z, ε)` of `As` is a sum of pieces read from the blocks of `A`.  This file gives:

* `zx_tcc_side`, `zx_formAt_side`: the changes of tangent coordinates and the disc forms of
  `twoSpheres` at the sphere `b` are those of `sphere3`;
* `zx_piece_sum`: the change of disc charts on forms (`GWMemoir.ChartChangeInstances.piece_sum_eq`)
  with explicit centres and radii;
* `zx_out_disc`: the disc pieces `φ (ρ_{i'} ∘ ι_b) ν_b` from the disc blocks `i'` of `A`;
* `zx_assembleF`: disc blocks on every level, agreeing along the inclusions, are the disc blocks
  of an sc-operator into the fibre blocks of an atlas without necks.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The two sides on forms -/

section Side

lemma zx_tcc_side (b : Bool) (x y z : S2) :
    tangentCoordChange 𝓘(ℝ, E2) (t4kkι b x : twoSpheres.S) (t4kkι b y) (t4kkι b z) =
      tangentCoordChange 𝓘(ℝ, E2) x y z := by
  cases b
  · change tangentCoordChange 𝓘(ℝ, E2) (Sum.inr x : S22) (Sum.inr y) (Sum.inr z) = _
    have h1 : (extChartAt 𝓘(ℝ, E2) (Sum.inr y : S22)) ∘ (extChartAt 𝓘(ℝ, E2) (Sum.inr x : S22)).symm
        = (extChartAt 𝓘(ℝ, E2) y) ∘ (extChartAt 𝓘(ℝ, E2) x).symm := funext fun v => by
      simp only [Function.comp_apply, t4kk_extChartAt_inr_symm, t4kk_extChartAt_inr]
    rw [tangentCoordChange_def, tangentCoordChange_def, h1, t4kk_extChartAt_inr]
  · change tangentCoordChange 𝓘(ℝ, E2) (Sum.inl x : S22) (Sum.inl y) (Sum.inl z) = _
    have h1 : (extChartAt 𝓘(ℝ, E2) (Sum.inl y : S22)) ∘ (extChartAt 𝓘(ℝ, E2) (Sum.inl x : S22)).symm
        = (extChartAt 𝓘(ℝ, E2) y) ∘ (extChartAt 𝓘(ℝ, E2) x).symm := funext fun v => by
      simp only [Function.comp_apply, t4kk_extChartAt_inl_symm, t4kk_extChartAt_inl]
    rw [tangentCoordChange_def, tangentCoordChange_def, h1, t4kk_extChartAt_inl]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q']

/-- **The disc forms of `twoSpheres` at the sphere `b`** are those of the side `ν_b`. -/
lemma zx_formAt_side (b : Bool) (c : E) (q' : Q') (ν : Form E twoSpheres) (z y : S2) :
    formAt (X := twoSpheres) (fun _ => c) (t4kkι b z) ν (t4kkι b y) =
      formAt (X := sphere3) (fun _ => q') z (zwSide (t4kkι b) ν) y := by
  ext v
  simp only [formAt, ContinuousLinearMap.comp_apply]
  rw [zx_tcc_side, tcc_const (q := c), tangentCoordChange_self (mem_extChartAt_source q')]
  rfl

end Side

/-! ## 2. The change of disc charts on forms, explicit centres -/

section Piece

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {q : Q}

include hT in
/-- **The pieces of one disc `(z', ε')`, summed over the directions `d'`**, for a constant map:
`∑_{d'} c_{d d'} · (ξ(∂_{d'}) in (z', ε')) ∘ ψ = ρ · (ξ(∂_d) in (z, ε))`. -/
lemma zx_piece_sum {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ} (hε' : ε' ≠ 0) {ρ : X.S → ℝ}
    (hρ : tsupport ρ ⊆ discSet z' ε') {D : ChartChange} (hDK : D.K = pieceK ρ z ε)
    (hDψ : ∀ p ∈ D.K, D.ψ p = dtrans z ε z' ε' p)
    (d : Fin 2) (k : Fin (Module.finrank ℝ E)) (ξ : Form E X) (p : ℝ × ℝ) :
    ∑ d' : Fin 2, coef ρ z ε z' ε' d d' p *
        (discCut (D.ψ p) * crd k (formAt (fun _ : X.S => q) z' ξ (X.discPt z' ε' (D.ψ p))
          (EuclideanSpace.single d' 1))) =
      ρ (X.discPt z ε p) * (discCut p * crd k (formAt (fun _ : X.S => q) z ξ
        (X.discPt z ε p) (EuclideanSpace.single d 1))) := by
  by_cases hp : p ∈ pieceK ρ z ε
  · have hpD : p ∈ pieceDom z ε z' ε' := pieceK_sub hρ hp
    rw [hDψ p (hDK ▸ hp)]
    have hy := discPt_trans hε' (pieceDom_sub hpD).1
    have hne := (discCut_pos (pieceDom_sub hpD).2).ne'
    set y := X.discPt z ε p with hydef
    have hys : y ∈ (extChartAt 𝓘(ℝ, E2) z').source := (hρ hp.2).1
    have e1 : ∀ d' : Fin 2, coef ρ z ε z' ε' d d' p *
        (discCut (dtrans z ε z' ε' p) * crd k (formAt (fun _ : X.S => q) z' ξ
          (X.discPt z' ε' (dtrans z ε z' ε' p)) (EuclideanSpace.single d' 1))) =
        discCut p * ρ y * ((tangentCoordChange 𝓘(ℝ, E2) z z' y (EuclideanSpace.single d 1)) d' *
          ((crd k).toContinuousLinearMap.comp ((ξ y).comp (tangentCoordChange 𝓘(ℝ, E2) z' y y)))
            (EuclideanSpace.single d' 1)) := fun d' => by
      simp only [coef, hy, formAt_of_const (fun _ => rfl), ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap']
      rw [tcc_eq hT z z' ε p]
      field_simp
      rw [hydef]; ring
    rw [Finset.sum_congr rfl fun d' _ => e1 d', ← Finset.mul_sum, sum_fin2_coord]
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
    rw [tangentCoordChange_comp ⟨⟨discPt_mem_source hT z ε p, hys⟩, mem_extChartAt_source _⟩,
      formAt_of_const (fun _ => rfl)]
    simp only [ContinuousLinearMap.comp_apply]
    ring
  · have h0 : ∀ d', coef ρ z ε z' ε' d d' p = 0 := fun d' =>
      image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_coef_sub hT _ _ _ _ _ _ _ h)
    have h1 := piece_zero (X := X) hp
    simp only [h0, zero_mul, Finset.sum_const_zero]
    linear_combination (-(crd k (formAt (fun _ : X.S => q) z ξ (X.discPt z ε p)
      (EuclideanSpace.single d 1)))) * h1

end Piece

/-! ## 3. Assembly and the disc pieces -/

section Disc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}
variable {c0 : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => c0)} {δ : ℕ → ℝ}
  {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **Assembly**: disc blocks on every level, agreeing along the inclusions, are the disc blocks of
an sc-operator into the fibre blocks of an atlas without necks. -/
theorem zx_assembleF (hE : IsEmpty (Fin As.nn))
    (Td : ∀ n, Ix As →
      (fibreBlocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δs h0s hmonos n))
    (hTd : ∀ n o, ValEqF n (Td n o) (Td 0 o)) :
    ∃ G : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks As δs h0s hmonos),
      ∀ v o, (G 0 v).1 o = Td 0 o v := by
  let T : ∀ n, (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks As δs h0s hmonos) n := fun n =>
    (ContinuousLinearMap.pi fun o => Td n o).prod 0
  have hop : IsScOperator (T 0) := fun n => ⟨T n, fun v => by
    refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
    apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δs h0s hmonos 0)
    refine (val_fibre_toBase n _ o).trans ?_
    exact hTd n o v⟩
  exact ⟨hop.toScOperator, fun v o => by rw [IsScOperator.toScOperator_zero]; rfl⟩

lemma zx_rep_disc_side {ν : Form E twoSpheres} {w : (fibreBlocks A δ h0 hmono) 0}
    (hr : IsFormRep (A := A) ν w) {i' : Fin A.nd} {b : Bool} {z' : S2}
    (hz : A.center i' = t4kkι b z') (d' : Fin 2) (k : Fin (Module.finrank ℝ E)) :
    (H.val (w.1 (i', d', k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun q => discCut q *
      crd k (formAt (X := sphere3) (fun _ => q') z' (zwSide (t4kkι b) ν)
        (sphere3.discPt z' (A.ε i') q) (EuclideanSpace.single d' 1)) :=
  (hr.1 i' d' k).trans (Eventually.of_forall fun q => by
    simp only [formDiscRep, hz, t4kk_discPt_side]
    erw [zx_formAt_side b c0 q'])

variable (δs h0s hmonos δ h0 hmono) in
/-- **The disc pieces**: `φ (ρ ∘ ι_b) ν_b` on the disc `i` of `As` from the disc blocks `i'` of
`A`. -/
theorem zx_out_disc (b : Bool) (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (i : Fin As.nd)
    {ρ : C^∞⟮𝓘(ℝ, E2), twoSpheres.S; 𝓘(ℝ), ℝ⟯} (i' : Fin A.nd)
    (hρ : tsupport ρ ⊆ discSet (X := twoSpheres) (A.center i') (A.ε i')) :
    ∃ T : ∀ n, Fin 2 → Fin (Module.finrank ℝ E) →
        (fibreBlocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δs h0s hmonos n),
      (∀ n d k, ValEqF n (T n d k) (T 0 d k)) ∧
      ∀ (ν : Form E twoSpheres) (w : (fibreBlocks A δ h0 hmono) 0), IsFormRep (A := A) ν w →
        ∀ d k, (H.val (T 0 d k w) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
          t4kkMulA φ b ρ (sphere3.discPt (As.center i) (As.ε i) p) *
            formDiscRep As i d k (zwSide (t4kkι b) ν) p := by
  obtain ⟨b', z', hz⟩ := t4kk_exists_side (A.center i')
  by_cases hb : b' = b
  · subst hb
    have hρ' : tsupport (t4kkMulA φ b' ρ) ⊆ discSet (X := sphere3) z' (A.ε i') :=
      t4kk_tsupport_mulA φ b' (by rw [hz] at hρ; exact hρ)
    obtain ⟨D, hDK, hDψ⟩ := exists_chartChange sphere3_chartsOnto (ρ := t4kkMulA φ b' ρ)
      (z := As.center i) (As.ε_pos i).ne' (A.ε_pos i').ne' hρ'
    have hc : ∀ d d', ContDiff ℝ ∞
        (coef (t4kkMulA φ b' ρ) (As.center i) (As.ε i) z' (A.ε i') d d') := fun d d' =>
      contDiff_coef sphere3_chartsOnto _ _ _ _ _ hρ' d d'
    have hs : ∀ d d', tsupport (coef (t4kkMulA φ b' ρ) (As.center i) (As.ε i) z' (A.ε i') d d')
        ⊆ D.K := fun d d' => by
      rw [hDK]; exact tsupport_coef_sub sphere3_chartsOnto _ _ _ _ _ _ _
    refine ⟨fun n d k => ∑ d', (D.op (2 + n) (Neck.δ_nonneg δ h0 hmono n) (hc d d') (hs d d')
        (Neck.δ_nonneg δs h0s hmonos n)).comp
          ((ContinuousLinearMap.proj (i', d', k)).comp (ContinuousLinearMap.fst ℝ _ _)),
      fun n d k => ValEqF.sum _ fun d' =>
        (valEq_op _ _ _).compF (valEqF_projFst δ h0 hmono n _),
      fun ν w hr d k => ?_⟩
    have e : (∑ d', (D.op (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hc d d') (hs d d')
        (Neck.δ_nonneg δs h0s hmonos 0)).comp
          ((ContinuousLinearMap.proj (i', d', k)).comp (ContinuousLinearMap.fst ℝ _ _)) :
            (fibreBlocks A δ h0 hmono) 0 →L[ℝ] H (2 + 0) (Neck.δ_nonneg δs h0s hmonos 0)) w =
        ∑ d', D.op (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hc d d') (hs d d')
          (Neck.δ_nonneg δs h0s hmonos 0) (w.1 (i', d', k)) := by
      simp only [_root_.sum_apply]
      rfl
    beta_reduce
    rw [e]
    have h1 : ∀ d', (H.val (D.op (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hc d d') (hs d d')
        (Neck.δ_nonneg δs h0s hmonos 0) (w.1 (i', d', k))) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
          coef (t4kkMulA φ b' ρ) (As.center i) (As.ε i) z' (A.ε i') d d' p *
            (discCut (D.ψ p) * crd k (formAt (X := sphere3) (fun _ => q') z'
              (zwSide (t4kkι b') ν) (sphere3.discPt z' (A.ε i') (D.ψ p))
              (EuclideanSpace.single d' 1))) := fun d' =>
      (ChartChange.coeFn_op (hc d d') (hs d d') (Neck.δ_nonneg δs h0s hmonos 0) _).trans
        (D.comp_congr (hs d d') (zx_rep_disc_side hr hz d' k))
    filter_upwards [coeFn_sumH _ _, ae_all_iff.2 h1] with p hp1 hp2
    rw [hp1, Finset.sum_congr rfl fun d' _ => hp2 d']
    exact zx_piece_sum sphere3_chartsOnto (A.ε_pos i').ne' hρ' hDK hDψ d k _ p
  · refine ⟨fun _ _ _ => 0, fun n d k v => by
      rw [_root_.zero_apply, _root_.zero_apply, map_zero, map_zero],
      fun ν w _ d k => ?_⟩
    refine (val_zero_ae (k := 2 + 0)).trans (Eventually.of_forall fun p => ?_)
    have h0 : ρ (t4kkι b (sphere3.discPt (As.center i) (As.ε i) p)) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h =>
        t4kk_not_mem_discSet_side hb _ _ _ (by have h' := hρ h; rw [hz] at h'; exact h')
    have h0' : t4kkMulA φ b ρ (sphere3.discPt (As.center i) (As.ε i) p) = 0 := by
      change φ (sphere3.discPt (As.center i) (As.ε i) p) *
        ρ (t4kkι b (sphere3.discPt (As.center i) (As.ε i) p)) = 0
      rw [h0, mul_zero]
    simp only [Pi.zero_apply]
    rw [h0', zero_mul]

end Disc

end GWMemoir
