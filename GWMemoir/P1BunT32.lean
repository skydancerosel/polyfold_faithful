import GWMemoir.P1BunT13

/-!
# The change of atlas and weights for forms on `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and §3.1 (p. 66: the level norms do not depend on the choices), for forms on a sphere without
nodes with values in a constant space `E`.

* **`p1bv_exists_transfer`**: for two atlases of `sphere3` over constant maps, with arbitrary
  weights, an sc-operator between the fibre blocks which maps the representatives of a form to
  those of the same form.  No linearity of the form over a complex structure is used.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
variable {Q'' : Type} [TopologicalSpace Q''] [ChartedSpace E Q''] [IsManifold 𝓘(ℝ, E) ∞ Q'']
  {q'' : Q''}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  (A : SectionAtlas (E := E) sphere3 (fun _ => q'')) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- **The disc blocks** of a form in one atlas from those in another. -/
theorem p1bv_transfer_disc (i : Fin A.nd) :
    ∃ T : ∀ n, Fin 2 → Fin (Module.finrank ℝ E) →
        (fibreBlocks As δs h0s hmonos) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n),
      (∀ n d k, ValEqF n (T n d k) (T 0 d k)) ∧
      ∀ (ϖ : Form E sphere3) (x : (fibreBlocks As δs h0s hmonos) 0), IsFormRep (A := As) ϖ x →
        ∀ d k, (H.val (T 0 d k x) : ℝ × ℝ → ℝ) =ᵐ[cyl] formDiscRep A i d k ϖ := by
  let φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ := 1
  let z : S2 := A.center i
  obtain ⟨ρ, hρ⟩ := t4kk_partition As
  have hρ' : ∀ j, tsupport (t4kkMulρ φ ρ j) ⊆ discSet (X := sphere3) (As.center j) (As.ε j) :=
    fun j => (t4kk_tsupport_mulρ φ ρ j).trans (hρ j)
  choose D hDK hDψ using fun j : Fin As.nd =>
    exists_chartChange sphere3_chartsOnto (ρ := t4kkMulρ φ ρ j) (z := z) (A.ε_pos i).ne'
      (As.ε_pos j).ne' (hρ' j)
  have hc : ∀ j d e, ContDiff ℝ ∞
      (coef (t4kkMulρ φ ρ j) z (A.ε i) (As.center j) (As.ε j) d e) := fun j d e =>
    contDiff_coef sphere3_chartsOnto _ _ _ _ _ (hρ' j) d e
  have hs : ∀ j d e, tsupport (coef (t4kkMulρ φ ρ j) z (A.ε i) (As.center j) (As.ε j) d e)
      ⊆ (D j).K := fun j d e => by
    rw [hDK]; exact tsupport_coef_sub sphere3_chartsOnto _ _ _ _ _ _ _
  refine ⟨fun n d k => ∑ j, ∑ e, ((D j).op (2 + n) (Neck.δ_nonneg δs h0s hmonos n) (hc j d e)
      (hs j d e) (Neck.δ_nonneg δ h0 hmono n)).comp
        ((ContinuousLinearMap.proj (j, e, k)).comp (ContinuousLinearMap.fst ℝ _ _)),
    fun n d k => ValEqF.sum _ fun j => ValEqF.sum _ fun e =>
      (valEq_op _ _ _).compF (valEqF_projFst δs h0s hmonos n _),
    fun ϖ x hr d k => ?_⟩
  have e0 : (∑ j, ∑ e, ((D j).op (2 + 0) (Neck.δ_nonneg δs h0s hmonos 0) (hc j d e)
      (hs j d e) (Neck.δ_nonneg δ h0 hmono 0)).comp
        ((ContinuousLinearMap.proj (j, e, k)).comp (ContinuousLinearMap.fst ℝ _ _)) :
          (fibreBlocks As δs h0s hmonos) 0 →L[ℝ] H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)) x =
      ∑ j, ∑ e, (D j).op (2 + 0) (Neck.δ_nonneg δs h0s hmonos 0) (hc j d e) (hs j d e)
        (Neck.δ_nonneg δ h0 hmono 0) (x.1 (j, e, k)) := by
    simp only [_root_.sum_apply]
    rfl
  beta_reduce
  rw [e0]
  have h1 : ∀ j e, (H.val ((D j).op (2 + 0) (Neck.δ_nonneg δs h0s hmonos 0) (hc j d e)
      (hs j d e) (Neck.δ_nonneg δ h0 hmono 0) (x.1 (j, e, k))) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
        coef (t4kkMulρ φ ρ j) z (A.ε i) (As.center j) (As.ε j) d e p *
          (discCut ((D j).ψ p) * crd k (formAt (X := sphere3) (fun _ => q') (As.center j) ϖ
            (sphere3.discPt (As.center j) (As.ε j) ((D j).ψ p))
            (EuclideanSpace.single e 1))) := fun j e =>
    (ChartChange.coeFn_op (hc j d e) (hs j d e) (Neck.δ_nonneg δ h0 hmono 0) _).trans
      ((D j).comp_congr (hs j d e) (hr.1 j e k))
  have h2 : ∀ j, (H.val (∑ e, (D j).op (2 + 0) (Neck.δ_nonneg δs h0s hmonos 0) (hc j d e)
      (hs j d e) (Neck.δ_nonneg δ h0 hmono 0) (x.1 (j, e, k))) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
        t4kkMulρ φ ρ j (sphere3.discPt z (A.ε i) p) * (discCut p * crd k (formAt (X := sphere3)
          (fun _ => q') z ϖ (sphere3.discPt z (A.ε i) p) (EuclideanSpace.single d 1))) := by
    intro j
    filter_upwards [coeFn_sumH _ _, ae_all_iff.2 (h1 j)] with p hp1 hp2
    rw [hp1, Finset.sum_congr rfl fun e _ => hp2 e]
    exact zx_piece_sum sphere3_chartsOnto (As.ε_pos j).ne' (hρ' j) (hDK j) (hDψ j) d k ϖ p
  filter_upwards [coeFn_sumH _ _, ae_all_iff.2 h2] with p hp1 hp2
  rw [hp1, Finset.sum_congr rfl fun j _ => hp2 j, ← Finset.sum_mul]
  erw [t4kk_sum_mulρ]
  refine (one_mul _).trans ?_
  change discCut p * crd k _ = discCut p * crd k _
  rw [p1bt8_formAt_const (fun _ => rfl), p1bt8_formAt_const (fun _ => rfl)]

/-- **The change of atlas and weights.** -/
theorem p1bv_exists_transfer :
    ∃ G : ScOperator (fibreBlocks As δs h0s hmonos) (fibreBlocks A δ h0 hmono),
      ∀ (ϖ : Form E sphere3) (x : (fibreBlocks As δs h0s hmonos) 0), IsFormRep (A := As) ϖ x →
        IsFormRep (A := A) ϖ (G 0 x) := by
  have hE : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  choose T hT hTr using fun i => p1bv_transfer_disc As δs h0s hmonos A δ h0 hmono i
  let T' : ∀ n, (fibreBlocks As δs h0s hmonos) n →L[ℝ] (fibreBlocks A δ h0 hmono) n := fun n =>
    (ContinuousLinearMap.pi fun o : Ix A => T o.1 n o.2.1 o.2.2).prod 0
  have hop : IsScOperator (T' 0) := fun n => ⟨T' n, fun v => by
    refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
    apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    refine (val_fibre_toBase n _ o).trans ?_
    exact hT o.1 n o.2.1 o.2.2 v⟩
  obtain ⟨G, hG⟩ : ∃ G : ScOperator (fibreBlocks As δs h0s hmonos) (fibreBlocks A δ h0 hmono),
      ∀ v o, (G 0 v).1 o = T o.1 0 o.2.1 o.2.2 v :=
    ⟨hop.toScOperator, fun v o => by rw [IsScOperator.toScOperator_zero]; rfl⟩
  refine ⟨G, fun ϖ x hr => ⟨fun i d k => ?_, fun j => isEmptyElim j⟩⟩
  change (H.val ((G 0 x).1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
  rw [hG x (i, d, k)]
  exact hTr i ϖ x hr d k

end GWMemoir
