import SFT.MarkedInvariance.FormCuts

/-!
# The form of a block on the floors of a building

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; HWZ, *Polyfold and Fredholm Theory* (2021), Definition 2.3.8.

The splitting of `τ ∧ Ω_w(b)` on the faces is stated in `FormFloors` for joined buildings. Here it is stated for all buildings with two floors and their floors `floorBlock`, also if the trivial cylinders are not standard.

* **`Building.blockMultiset_floors_upper`**, **`Building.blockMultiset_floors_lower`**: the values with heights of a building with two floors, where the sphere lies on the upper or on the lower floor.
* `sphereBlockForm_of_values_upper`, `sphereBlockForm_of_values_lower`: the splitting of the form, if the values are the sum of the values at the floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation

noncomputable section

namespace SFT

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q] {J : H.CompatibleJ} {δ : WeightSequence J}

namespace Building

variable {α : Building H 3 (δ.δ 0).δ} {ρ : ℝ → ℝ}

/-- The two floors of a building with two floors are disjoint and contain all marked points. -/
theorem floors_cover (ht : α.data.top = 1) : (∀ (x : (α.floorBlock (Nat.zero_le _)).dom.S) (y : (α.floorBlock ht.ge).dom.S), partIncl (α.isPart_floorPart (Nat.zero_le _)) x ≠ partIncl (α.isPart_floorPart ht.ge) y) ∧
    ∀ z ∈ α.data.mark, z ∈ range (partIncl (α.isPart_floorPart (Nat.zero_le _))) ∨ z ∈ range (partIncl (α.isPart_floorPart ht.ge)) := by
  refine ⟨fun x y h => ?_, fun z hz => ?_⟩
  · have h1 := (α.dom.incl_mem (α.isPart_floorPart (Nat.zero_le _)).clopen x).1
    have h2 := (α.dom.incl_mem (α.isPart_floorPart ht.ge).clopen y).1
    have h3 : α.data.floor (partIncl (α.isPart_floorPart (Nat.zero_le _)) x) = 0 := h1
    have h4 : α.data.floor (partIncl (α.isPart_floorPart ht.ge) y) = 1 := h2
    rw [h, h4] at h3
    exact one_ne_zero h3
  · have h1 : ¬ α.data.IsTrivialCyl z := fun h => α.notMem_mark_cyl h hz
    have h2 := α.isBuilding.floor_le z
    have h3 : α.data.floor z = 0 ∨ α.data.floor z = 1 := by omega
    exact h3.imp (fun h => (α.dom.range_incl (α.isPart_floorPart (Nat.zero_le _)).clopen).symm.subset ⟨h, h1⟩) fun h => (α.dom.range_incl (α.isPart_floorPart ht.ge).clopen).symm.subset ⟨h, h1⟩

/-- **The values for a sphere on the upper floor**: those of the upper floor, and `(0, u(z))` at the marked points of the lower floor. -/
theorem blockMultiset_floors_upper (ht : α.data.top = 1) (hj : α.HasSphere) (h : (α.floorBlock ht.ge).HasSphere) :
    α.blockMultiset ρ = (α.floorBlock ht.ge).blockMultiset ρ + (α.floorBlock (Nat.zero_le _)).markMultiset.map (fun q => ((0 : ℝ), q)) ∧ α.sphereMultiset = (α.floorBlock ht.ge).sphereMultiset := by
  have h1 := agree_part (α.isPart_floorPart (Nat.zero_le _))
  have h2 := agree_part (α.isPart_floorPart ht.ge)
  obtain ⟨h3, h4⟩ := floors_cover ht
  have h5 : ∀ x y, partIncl (α.isPart_floorPart ht.ge) x ≠ partIncl (α.isPart_floorPart (Nat.zero_le _)) y := fun x y => (h3 y x).symm
  have h6 := fun z hz => (h4 z hz).symm
  refine ⟨blockMultiset_of_parts le_rfl (δ.δ 0).pos hj h h2 h1 h5 h6 fun y _ => if_pos ?_, sphereMultiset_of_parts le_rfl (δ.δ 0).pos hj h h2 h1 h5 h6⟩
  rw [h1.floor, sphereMarkFloor_of_parts le_rfl (δ.δ 0).pos hj h h2 h1 h5 h6]
  have h7 : (α.floorBlock (Nat.zero_le _)).data.floor y ≤ 0 := ((α.floorBlock (Nat.zero_le _)).isBuilding.floor_le y).trans (top_floorBlock _).le
  exact (Nat.add_le_add_right h7 0).trans_lt (Nat.succ_pos _)

/-- **The values for a sphere on the lower floor**: those of the lower floor, and `(1, u(z))` at the marked points of the upper floor. -/
theorem blockMultiset_floors_lower (ht : α.data.top = 1) (hj : α.HasSphere) (h : (α.floorBlock (Nat.zero_le _)).HasSphere) :
    α.blockMultiset ρ = (α.floorBlock ht.ge).markMultiset.map (fun q => ((1 : ℝ), q)) + (α.floorBlock (Nat.zero_le _)).blockMultiset ρ ∧ α.sphereMultiset = (α.floorBlock (Nat.zero_le _)).sphereMultiset := by
  have h1 := agree_part (α.isPart_floorPart (Nat.zero_le _))
  have h2 := agree_part (α.isPart_floorPart ht.ge)
  obtain ⟨h3, h4⟩ := floors_cover ht
  refine ⟨(blockMultiset_of_parts le_rfl (δ.δ 0).pos hj h h1 h2 h3 h4 fun y _ => ?_).trans (add_comm _ _), sphereMultiset_of_parts le_rfl (δ.δ 0).pos hj h h1 h2 h3 h4⟩
  obtain ⟨x, hx, -⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  have h5 := h.floor_sphereMark le_rfl (δ.δ 0).pos hx
  have h6 := (α.floorBlock (Nat.zero_le _)).isBuilding.floor_le x
  have h8 : (α.floorBlock (Nat.zero_le _)).data.top = 0 := top_floorBlock _
  have h7 : α.sphereMarkFloor < α.data.floor (partIncl (α.isPart_floorPart ht.ge) y) := by
    rw [h2.floor, sphereMarkFloor_of_parts le_rfl (δ.δ 0).pos hj h h1 h2 h3 h4]; omega
  exact (if_neg h7.not_gt).trans (if_pos h7)

end Building

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {ρ : ℝ → ℝ} (hρ : IsRise ρ)
  {ι : Type*} {d : ι → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i))
  {k l : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q k) {N O : Set R.S.A.Obj} {fu fv : R.S.A.Obj → R.S.A.Obj} (hfu : R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj fu O) (hfv : R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj fv O)
  {w : List ι} (hN : R.S.A.X.PObj.IsSubmanifoldOfDim N l) (x : R.S.A.X.PObj.Level 1) (hx : R.S.A.X.PObj.levelVal 1 x ∈ O) (hy : R.S.A.X.PObj.levelVal 1 x ∈ N)
  (hred : ∀ α ∈ R.S.A.X.PObj.submanifoldTangent N (R.S.A.X.PObj.levelVal 1 x), R.S.A.X.PObj.IsReducedVec (R.S.A.X.PObj.levelVal 1 x) α)
include hβ hN hy hred

/-- **The form `τ ∧ Ω_w(b)` with the sphere on the upper floor**, if the values on `N` are those of the upper floor and the values with height `0` of the lower floor. -/
theorem sphereBlockForm_of_values_upper (h : ∀ z ∈ N ∩ O, blockValues ρ R z = blockValues ρ R (fu z) + sliceValues R 0 (fv z) ∧ sphereValues R z = sphereValues R (fu z)) (α : Fin (k + wordDeg d w) → R.S.A.X.PObj.tangentFiber x) (hα : ∀ i, (α i).1 ∈ R.S.A.X.PObj.submanifoldTangent N (R.S.A.X.PObj.levelVal 1 x)) :
    sphereBlockForm R hρ Θ β η w x α = ∑ S : Finset (Fin w.length), (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) *
      ((altWedge (pullOn hfu (sphereBlockForm R hρ Θ β η (Weyl.restrictWord w Sᶜ)) x hx) (pullOn hfv (evalForm R Θ (Weyl.restrictWord w S)) x hx)).domDomCongr
        (finCongr ((Nat.add_assoc _ _ _).trans (congrArg (k + ·) (wordDeg_restrictWord_add d w S))))) α := by
  obtain ⟨V, hV⟩ := exists_submodule_tangentFiber hN x hy
  have h1 := sphereForm_eq_along η hN x hx hy hred hfu (fun z hz => (h z hz).2) V fun v hv => (hV v).1 hv
  have h2 : (fun i => Θ i + (0 : ℝ) • primD (β i)) = Θ := funext fun i => by rw [zero_smul, add_zero]
  have h3 := fun (α : Fin (wordDeg d w) → R.S.A.X.PObj.tangentFiber x) (hα : ∀ i, α i ∈ V) => wordForm_split_finset (isFiniteValued_blockValues R hρ) (isFiniteValued_blockValues R hρ) (isFiniteValued_sliceValues R 0) hfu hfv
    (fun z hz => (h z hz).1) (fun i => formFamily Homeomorph.ulift.{1} (heightForm (Θ i) (β i))) w x hx hN hy hred α fun i => (hV _).1 (hα i)
  simp only [wordForm_slice R Θ β hβ 0, h2] at h3
  refine (altWedge_sum_left h3 h1 (fun S => (Nat.add_assoc _ _ _).trans (congrArg (k + ·) (wordDeg_restrictWord_add d w S))) α fun i => (hV _).2 (hα i)).trans ?_
  exact Finset.sum_congr rfl fun S _ => by rw [pullOn_sphereBlockForm]; rfl

/-- **The form `τ ∧ Ω_w(b)` with the sphere on the lower floor**, if the values on `N` are the values with height `1` of the upper floor and those of the lower floor. -/
theorem sphereBlockForm_of_values_lower (h : ∀ z ∈ N ∩ O, blockValues ρ R z = sliceValues R 1 (fu z) + blockValues ρ R (fv z) ∧ sphereValues R z = sphereValues R (fv z)) (α : Fin (k + wordDeg d w) → R.S.A.X.PObj.tangentFiber x) (hα : ∀ i, (α i).1 ∈ R.S.A.X.PObj.submanifoldTangent N (R.S.A.X.PObj.levelVal 1 x)) :
    sphereBlockForm R hρ Θ β η w x α = ∑ S : Finset (Fin w.length), (-1 : ℝ) ^ (k * wordDeg d (Weyl.restrictWord w Sᶜ)) * (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) *
      ((altWedge (pullOn hfu (evalForm R (fun i => Θ i + primD (β i)) (Weyl.restrictWord w Sᶜ)) x hx) (pullOn hfv (sphereBlockForm R hρ Θ β η (Weyl.restrictWord w S)) x hx)).domDomCongr
        (finCongr ((Nat.add_left_comm _ _ _).trans (congrArg (k + ·) (wordDeg_restrictWord_add d w S))))) α := by
  obtain ⟨V, hV⟩ := exists_submodule_tangentFiber hN x hy
  have h1 := sphereForm_eq_along η hN x hx hy hred hfv (fun z hz => (h z hz).2) V fun v hv => (hV v).1 hv
  have h2 : (fun i => Θ i + (1 : ℝ) • primD (β i)) = fun i => Θ i + primD (β i) := funext fun i => by rw [one_smul]
  have h3 := fun (α : Fin (wordDeg d w) → R.S.A.X.PObj.tangentFiber x) (hα : ∀ i, α i ∈ V) => wordForm_split_finset (isFiniteValued_blockValues R hρ) (isFiniteValued_sliceValues R 1) (isFiniteValued_blockValues R hρ) hfu hfv
    (fun z hz => (h z hz).1) (fun i => formFamily Homeomorph.ulift.{1} (heightForm (Θ i) (β i))) w x hx hN hy hred α fun i => (hV _).1 (hα i)
  simp only [wordForm_slice R Θ β hβ 1, h2] at h3
  refine (altWedge_sum_right h3 h1 (fun S => (Nat.add_left_comm _ _ _).trans (congrArg (k + ·) (wordDeg_restrictWord_add d w S))) α fun i => (hV _).2 (hα i)).trans ?_
  exact Finset.sum_congr rfl fun S _ => by rw [pullOn_sphereBlockForm]; rfl

end SFT
