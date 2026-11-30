import GWMemoir.AtlasIndSec

/-!
# A projection of the section blocks onto the section space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66).  On a surface
without nodes whose charts are onto `ℝ²`, for a smooth `u` and an atlas whose discs lie in the
charts of `Q`, the change of atlas `Φ` from `A` to itself through a partition of unity (the
operator of `GWMemoir.sectionsDense_of_discsInCharts`) commutes with the inclusions of the levels,
maps all blocks into `sectionSpace` and is the identity there.

* **`exists_secProj`**: such a `Φ` exists.

It turns a map into the section blocks into a map into the section space without changing it on
the section space, as `GWMemoir.exists_fibreProj` does for the fibre.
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
/-- **A projection onto the section space**: a family `Φ n` of continuous linear maps of the
section blocks commuting with the inclusions of the levels, with values in `sectionSpace` on
level `0`, and the identity on `sectionSpace`. -/
theorem exists_secProj (A : SectionAtlas (E := E) X u) (hA : DiscsInCharts A) (δ : ℕ → ℝ)
    (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ∃ Φ : ∀ n, (blocks A δ h0 hmono) n →L[ℝ] (blocks A δ h0 hmono) n,
      (∀ n v, (blocks A δ h0 hmono).toBase n (Φ n v) =
        Φ 0 ((blocks A δ h0 hmono).toBase n v)) ∧
      (∀ w, Φ 0 w ∈ sectionSpace A δ h0 hmono) ∧
      (∀ v ∈ (sectionSpace A δ h0 hmono : Set ((blocks A δ h0 hmono) 0)), Φ 0 v = v) := by
  obtain ⟨ρ, hρ⟩ := exists_partition hX hT A
  have hρ' : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j) := hρ
  choose D hDK hDψ using fun (i j : Fin A.nd) =>
    exists_chartChange hT (ρ := ρ j) (z := A.center i) (A.ε_pos i).ne' (A.ε_pos j).ne' (hρ' j)
  have hc : ∀ o t, ContDiff ℝ ∞ (aSec A A (fun j => ρ j) o t) :=
    fun o t => contDiff_aSec hT hu hA (fun j => ρ j) hρ' o t
  have hs : ∀ o t, tsupport (aSec A A (fun j => ρ j) o t) ⊆ (D o.1 t.1).K :=
    fun o t => (tsupport_aSec hT (fun j => ρ j) o t).trans (hDK o.1 t.1).symm.subset
  have hnn := isEmpty_neck_of_nodes_empty hX A
  set Φ := tOp δ h0 hmono D (aSec A A fun j => ρ j) hc hs with hΦ
  have hfix0 : ∀ v ∈ sectionsSub A δ h0 hmono, Φ 0 v = v := by
    rintro v ⟨η, -, -, hr⟩
    exact secRep_unique (tOp_isRep hT hρ' hDK hDψ hc hs hnn hr) hr
  have hfix : ∀ v ∈ (sectionSpace A δ h0 hmono : Set ((blocks A δ h0 hmono) 0)), Φ 0 v = v := by
    intro v hv
    rw [sectionSpace, Submodule.topologicalClosure_coe] at hv
    exact (show EqOn (Φ 0) id (sectionsSub A δ h0 hmono : Set _) from fun v hv => hfix0 v hv
      ).closure (Φ 0).continuous continuous_id hv
  let T : Set ((blocks A δ h0 hmono) 0) :=
    (univ.pi fun _ => {g : (Neck.scCyl δ h0 hmono) 0 |
      ∃ φ, ∃ hφ : IsTest φ, g = toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ}) ×ˢ univ
  have hd : Dense T :=
    (dense_pi univ fun _ _ => dense_test (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)).prod dense_univ
  have hmem : ∀ w, Φ 0 w ∈ sectionSpace A δ h0 hmono := by
    intro w
    have h1 : Φ 0 w ∈ closure (Φ 0 '' T) :=
      image_closure_subset_closure_image (Φ 0).continuous ⟨w, hd w, rfl⟩
    refine closure_minimal (image_subset_iff.2 fun w hw => ?_)
      (isClosed_sectionSpace A δ h0 hmono) h1
    choose φ hφ hwφ using fun t => hw.1 t (mem_univ _)
    refine Submodule.le_topologicalClosure _ ⟨testSec A (fun j => ρ j) φ,
      isContSection_testSec hu.continuous (fun j => (ρ j).2.continuous) hρ'
        (fun t => (hφ t).smooth.continuous), fun x y hxy => ?_,
      tOp_test_isRep hT hρ' hDK hDψ hc hs hnn hφ hwφ⟩
    rw [hX] at hxy; exact absurd hxy (notMem_empty _)
  exact ⟨Φ, fun n v => by rw [hΦ, toBase_tOp _ _ _ _ hnn], hmem, hfix⟩

end GWMemoir
