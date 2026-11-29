import GWMemoir.AtlasIndForm

/-!
# A projection of the fibre blocks onto the fibre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (p. 51).  On a surface
without nodes whose charts are onto `ℝ²`, for a smooth `u` and an atlas whose discs lie in the
charts of `Q`, the proof of `GWMemoir.formsDense_of_discsInCharts` builds a continuous linear map
`Φ = ½ (G + P G)` of the fibre blocks (`G` the change of atlas from `A` to itself through a
partition of unity, `P` the pointwise projection to the anti-linear forms) which commutes with the
inclusions of the levels, maps everything into the fibre and is the identity on the fibre.

* **`exists_fibreProj`**: such a `Φ` exists.

It is used to make a map into the fibre blocks a map into the fibre without changing it on the
fibre (`GWMemoir.S2BlkSc`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q}
variable (hX : X.nodes = ∅) (hT : ChartsOnto X) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

include hX hT hu in
/-- **A projection onto the fibre**: a family `Φ n` of continuous linear maps of the fibre blocks
commuting with the inclusions of the levels, with values in the fibre on level `0`, and the
identity on the fibre. -/
theorem exists_fibreProj (J : AlmostComplexStructure E Q)
    (A : SectionAtlas (E := E) X u) (hA : DiscsInCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) :
    ∃ Φ : ∀ n, (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n,
      (∀ n v, (fibreBlocks A δ h0 hmono).toBase n (Φ n v) =
        Φ 0 ((fibreBlocks A δ h0 hmono).toBase n v)) ∧
      (∀ w, Φ 0 w ∈ fibreSpace J A δ h0 hmono) ∧
      (∀ v ∈ (fibreSpace J A δ h0 hmono : Set ((fibreBlocks A δ h0 hmono) 0)), Φ 0 v = v) := by
  obtain ⟨ρ, hρ⟩ := exists_partition hX hT A
  have hρ' : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j) := hρ
  choose D hDK hDψ using fun (i j : Fin A.nd) =>
    exists_chartChange hT (ρ := ρ j) (z := A.center i) (A.ε_pos i).ne' (A.ε_pos j).ne' (hρ' j)
  have hcG : ∀ o t, ContDiff ℝ ∞ (aForm A A (fun j => ρ j) o t) :=
    fun o t => contDiff_aForm hT hu hA (fun j => ρ j) hρ' o t
  have hsG : ∀ o t, tsupport (aForm A A (fun j => ρ j) o t) ⊆ (D o.1 t.1).K :=
    fun o t => (tsupport_aForm hT (fun j => ρ j) o t).trans (hDK o.1 t.1).symm.subset
  have hcP : ∀ o t, ContDiff ℝ ∞ (aPU J A o t) := fun o t => contDiff_aPU J hT hu hA o t
  have hsP : ∀ o t, tsupport (aPU J A o t) ⊆ ((fun _ _ => idCC) o t : ChartChange).K :=
    fun o t => tsupport_aPU J o t
  have hnn := isEmpty_neck_of_nodes_empty hX A
  set G := fTOp δ h0 hmono D (aForm A A fun j => ρ j) hcG hsG with hG
  set P := fOp δ h0 hmono (fun _ _ => idCC) (aPU J A) hcP hsP (srcP A) with hP
  set Φ : ∀ n, (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
    fun n => (1 / 2 : ℝ) • (G n + (P n).comp (G n)) with hΦ
  have hΦb : ∀ n v, (fibreBlocks A δ h0 hmono).toBase n (Φ n v) =
      Φ 0 ((fibreBlocks A δ h0 hmono).toBase n v) := by
    intro n v
    simp only [hΦ, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      ContinuousLinearMap.comp_apply, map_smul, map_add, hG, hP, toBase_fOp _ _ _ _ _ hnn,
      toBase_fTOp _ _ _ _ hnn]
  have hrep : ∀ ξ v, IsFormRep ξ (G 0 v) → IsFormRep (projU J u ξ) (Φ 0 v) := fun ξ v hv =>
    (hv.add (PU_rep J hT hnn hcP hsP hv)).smul (1 / 2 : ℝ)
  have hfix : ∀ v ∈ formsSub J A δ h0 hmono, Φ 0 v = v := by
    rintro v ⟨ξ, ha, hv⟩
    have hp : projU J u ξ = ξ := funext fun y => projU_of_mem J (ha y (by rw [hX]; simp))
    have h := hrep ξ v (fTOp_isFormRep hT hρ' hDK hDψ hcG hsG hnn hv)
    rw [hp] at h
    exact h.unique hv
  have htest : ∀ w : (fibreBlocks A δ h0 hmono) 0,
      (∀ o, ∃ φ, ∃ hφ : IsTest φ, w.1 o = toH (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ) →
        Φ 0 w ∈ formsSub J A δ h0 hmono := by
    intro w hw
    choose φ hφ hwφ using hw
    have hG' : IsFormRep (fun y => ∑ j, ρ j y • testFormU A φ j y) (G 0 w) := by
      refine ⟨fun i d k => ?_, fun j => isEmptyElim j⟩
      refine (fT_ae hT hρ' hDK hDψ hcG hsG (fun j => testFormU A φ j) (fun o t => ?_)
        (i, d, k)).trans (Eventually.of_forall fun x =>
          (formDiscRep_sumU (fun j => ρ j) _ i d k x).symm)
      refine (ChartChange.comp_congr (hsG o t) (f' := φ t) (by
        rw [hwφ t]; exact MemLp.coeFn_toLp ((hφ _).memLp 2))).trans
        (Eventually.of_forall fun x => ?_)
      change aForm A A (fun j => ρ j) o t x * φ t ((D o.1 t.1).ψ x) =
        aForm A A (fun j => ρ j) o t x *
          formDiscRep A t.1 t.2.1 t.2.2 (testFormU A φ t.1) ((D o.1 t.1).ψ x)
      by_cases hx : aForm A A (fun j => ρ j) o t x = 0
      · rw [hx, zero_mul, zero_mul]
      have hxK : x ∈ pieceK (ρ t.1) (A.center o.1) (A.ε o.1) :=
        tsupport_aForm hT _ o t (subset_tsupport _ hx)
      have hxD := pieceK_sub (hρ' t.1) hxK
      rw [hDψ o.1 t.1 x ((hDK o.1 t.1).symm ▸ hxK),
        formDiscRep_testFormU hT φ t.1 t.2.1 t.2.2 (discCut_pos (pieceDom_sub hxD).2).ne']
    exact ⟨projU J u _, fun y _ => projU_mem J _ y, hrep _ w hG'⟩
  let T : Set ((fibreBlocks A δ h0 hmono) 0) :=
    (univ.pi fun _ => {g : (Neck.scCylOff 2 δ h0 hmono) 0 |
      ∃ φ, ∃ hφ : IsTest φ, g = toH (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ}) ×ˢ univ
  have hd : Dense T :=
    (dense_pi univ fun _ _ => dense_test (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)).prod dense_univ
  have hmem : ∀ w, Φ 0 w ∈ fibreSpace J A δ h0 hmono := by
    intro w
    have h1 : Φ 0 w ∈ closure (Φ 0 '' T) :=
      image_closure_subset_closure_image (Φ 0).continuous ⟨w, hd w, rfl⟩
    refine closure_minimal (image_subset_iff.2 fun w hw => ?_)
      (isClosed_fibreSpace J A δ h0 hmono) h1
    exact formsSub_le J A δ h0 hmono (htest w fun o => hw.1 o (mem_univ _))
  have hfixF : ∀ v ∈ (fibreSpace J A δ h0 hmono : Set ((fibreBlocks A δ h0 hmono) 0)),
      Φ 0 v = v := by
    intro v hv
    rw [fibreSpace, Submodule.topologicalClosure_coe] at hv
    exact (show EqOn (Φ 0) id (formsSub J A δ h0 hmono : Set _) from fun v hv => hfix v hv).closure
      (Φ 0).continuous continuous_id hv
  exact ⟨Φ, hΦb, hmem, hfixF⟩

end GWMemoir
