import SFT.MarkedInvariance.UnionNearby
import SFT.MarkedInvariance.ConstantSpheres
import SFT.MarkedInvariance.BlockEmpty
import SFT.Marked.FaceIndex

/-!
# The dimensions at a union and at its constant sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.7 and 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 17.

* `hasInd_sphere`: a building which consists of one constant marked sphere has the index `2 n = dim Q + 1`, and `cls_sphere`: its class is `blockSphereCls`.
* **`UnionCuts.mem_indexClassPart`**: if the solutions near the two parts `x₁ ⊔ c`, `x₂ ⊔ c` have the dimensions `k + p`, `k + p'` with `k = dim Q`, then those near the union have the dimension `k + p' + p`, and those near `c` the dimension `k`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ}

/-- **A building which consists of one constant marked sphere is isomorphic to `constSphere`.** -/
theorem exists_iso_sphere {γ : Building H 3 (δ.δ 0).δ} (hi : γ.inv = sphereInv) (hz : SphereZero γ.cr) {P : Set S2} (hP : P.ncard = 3) : ∃ q, Nonempty (Building.Iso (constSphere q hP (δ.δ 0).δ) γ) := by
  obtain ⟨x, hx, -, hu, -⟩ := exists_sphere_of_inv hi le_rfl (δ.δ 0).pos
  have hx : x ∈ γ.data.sphereMark := ⟨hx, by rw [hu]; exact congrArg (fun t => t.1) hi⟩
  have h1 : γ.IsHolomorphic := Building.cr_eq_zero_iff.1 (Building.Forms.ext_eval fun y v => hz x hx y (hu ▸ mem_univ y) v)
  obtain ⟨f⟩ := h1.exists_iso_constSphere hi hP x
  exact ⟨_, ⟨f.symm⟩⟩

theorem cls_sphere {γ : Building H 3 (δ.δ 0).δ} (hi : γ.inv = sphereInv) (hz : SphereZero γ.cr) : γ.cls = blockSphereCls := by
  obtain ⟨P, hP⟩ := exists_ncard_three
  obtain ⟨q, ⟨f⟩⟩ := exists_iso_sphere hi hz hP
  exact (cls_eq_of_iso f).trans (cls_constSphere hP q)

variable (h : PerturbationOver R 𝒰 Λ) (hP : UnionPerturbation 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)

include hn hR in
/-- The index of the constant sphere is `dim Q + 1`. -/
theorem hasInd_sphere {γ : Building H 3 (δ.δ 0).δ} (hi : γ.inv = sphereInv) (hz : SphereZero γ.cr) (e : E ≃L[ℝ] Par k) : HasInd R γ ((k : ℤ) + 1) := by
  obtain ⟨P, hP⟩ := exists_ncard_three
  obtain ⟨q, hf⟩ := exists_iso_sphere hi hz hP
  have h1 : k = 2 * n - 1 := by
    rw [← H.dim, e.toLinearEquiv.finrank_eq]; exact (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k)).symm
  have h2 : (k : ℤ) + 1 = 2 * n := by omega
  rw [h2]
  exact (hasInd_constSphere q hP δ hn hR).congr hf

variable {α : Building H 3 (δ.δ 0).δ} {ha : α.IsMarked} {W₁ W₂ : Set α.dom.S} {hW : α.IsSplit ha W₁ W₂} {x : R.S.A.X.PObj.Level 1} (C : UnionCuts R hW x)
include h hP hn hR

/-- The common part of a union is the constant sphere. -/
theorem UnionCuts.inv_common : (Building.part (hW.isPart_inter C.top)).inv = sphereInv := by
  refine (BuildingData.inv_restrict (hW.isPart_inter C.top) le_rfl (δ.δ 0).pos).trans ?_
  rw [hW.inter]; exact slab_sphereIdx ha C.top

/-- **The dimensions at a union and at its constant sphere.** -/
theorem UnionCuts.mem_indexClassPart (hα : IsSolutionFor 𝒰 Λ α) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) (e : E ≃L[ℝ] Par k) {p p' m : ℕ} (hm : p' + p = m)
    (h0 : R.S.A.X.PObj.levelVal 1 (C.F.xb 0) ∈ indexClassPart R 𝒰 (Building.part hW.left).cls (k + p : ℕ)) (h1 : R.S.A.X.PObj.levelVal 1 (C.F.xb 1) ∈ indexClassPart R 𝒰 (Building.part hW.right).cls (k + p' : ℕ)) :
    R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 α.cls (k + m : ℕ) ∧ R.S.A.X.PObj.levelVal 1 (C.F.xb 2) ∈ indexClassPart R 𝒰 (blockSphereCls (H := H)) k ∧ (Building.part (hW.isPart_inter C.top)).cls = blockSphereCls := by
  obtain ⟨s₁, s₂⟩ := (hP.parts C.top hW).1 hα
  have sc := hP.inter C.top hW hα
  have hi := C.inv_common h hP hn hR
  have hc := hasInd_sphere (R := R) hn hR hi (hz _ sc) e
  obtain ⟨a, ha'⟩ := h.exists_dim hn hR hα
  obtain ⟨a₀, ha₀⟩ := h.exists_dim hn hR s₁
  obtain ⟨a₁, ha₁⟩ := h.exists_dim hn hR s₂
  have e0 := h.dim_eq_of_mem hn hR s₁ ha₀ C.left h0
  have e1 := h.dim_eq_of_mem hn hR s₂ ha₁ C.right h1
  have h2 := hW.hasInd_add hn hR C.top ha' ha₀ ha₁ hc
  have h3 : a = k + m := by omega
  have h4 := cls_sphere hi (hz _ sc)
  refine ⟨h.mem_indexClassPart_of_solution hn hR hα (h3 ▸ ha') hx, ?_, h4⟩
  rw [← h4]
  exact h.mem_indexClassPart_of_solution hn hR sc hc C.common

end SFT
