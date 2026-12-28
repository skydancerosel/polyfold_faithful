import SFT.Invariance.BlockInvariants

/-!
# The conditions of the recursion for one component besides the marked sphere, and for none

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 16 and 18.

* `hasBlockProduct_of_isBlockProduct`: if the product formula holds on all of `D.U`, then `HasBlockProduct` holds.
* `hasBlockProduct_of_one`, `hasBlockSols_of_one`: for a class of buildings with one component besides the marked sphere both conditions hold at the key itself, if the data do not perturb on the marked sphere.
* `hasBlockProduct_of_none`, `hasBlockSols_of_none`: for the marked sphere alone the product is empty, and the solutions are the constant spheres, for all `t ∈ [0, 1]`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.SBLocalization Polyfold.GroupoidalCategory StrongBundle

noncomputable section

namespace SFT

open NodedSurface ChartData SFT.Perturbation StrongPolyfoldBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J} {𝒟 : Position × BClass H → ClassData δ}

theorem hasBlockProduct_of_isBlockProduct {D : ClassData δ} (h : IsBlockProduct 𝒟 D) (hU : IsOpen D.U) : HasBlockProduct 𝒟 D :=
  ⟨D.U, hU, fun _ hα => let ⟨_, hq, h1⟩ := hα.2; h1 ▸ hq.1, h⟩

/-- **One component besides the sphere: the invariant on the values** for the data at the key `(block, b)`, if all their buildings are of the class `b` with one component besides `c`. -/
theorem hasBlockProduct_of_one {b : BClass H} {𝒟 : Position × BClass H → ClassData δ} (hU : IsOpen (𝒟 (.block, b)).U) (hUp : (𝒟 (.block, b)).U ⊆ (𝒟 (.block, b)).Up) (hb : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ (𝒟 (.block, b)).U → α.cls = b)
    (hv : (𝒟 (.block, b)).SphereVanish) (h1 : ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked), α.cls = b → ∃ i₀, i₀ ≠ sphereIdx h ∧ ∀ i, i = i₀ ∨ i = sphereIdx h) : HasBlockProduct 𝒟 (𝒟 (.block, b)) := by
  refine hasBlockProduct_of_isBlockProduct (fun α h ht hα _ => ?_) hU
  obtain rfl := hb α hα
  obtain ⟨i₀, h0, hi⟩ := h1 α h rfl
  exact isBlockProductFor_of_one h ht h0 hi hv (hUp hα)

/-- **No component besides the sphere: the invariant on the values.** -/
theorem hasBlockProduct_of_none {R : CRRep δ} {D : ClassData δ} (hU : IsOpen D.U) (hUp : D.U ⊆ D.Up) (hD : (ebClass R).IsOver (R.over D.Up) (pullΛ R D.Λ)) (hv : D.SphereVanish)
    (h1 : ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked), buildingClass δ α ∈ D.U → ∀ i, i = sphereIdx h) : HasBlockProduct 𝒟 D :=
  hasBlockProduct_of_isBlockProduct (fun α h ht hα _ => isBlockProductFor_of_none h ht (h1 α h hα) hD hv (hUp hα)) hU

/-- **One component besides the sphere: the invariant on the solutions is the identity**, if the data do not perturb on the marked sphere. -/
theorem hasBlockSols_of_one {b : BClass H} (hUp : (𝒟 (.block, b)).U ⊆ (𝒟 (.block, b)).Up) (hv : (𝒟 (.block, b)).SphereVanish)
    (h1 : ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked), α.cls = b → ∃ i₀, i₀ ≠ sphereIdx h ∧ ∀ i, i = i₀ ∨ i = sphereIdx h) : HasBlockSols 𝒟 b := by
  rintro α h ht t rfl
  obtain ⟨i₀, h0, hi⟩ := h1 α h rfl
  obtain ⟨f, -⟩ := exists_iso_part (isPart_withSphere h ht i₀) (withSphere_eq_univ h hi)
  have e1 : buildingClass δ (comp h ht i₀) = buildingClass δ α := buildingClass_eq.2 ⟨f⟩
  have e2 : (comp h ht i₀).cls = α.cls := (cls_eq_of_iso f).symm
  constructor
  · intro hα
    obtain ⟨h2, h3, e, h4, h5⟩ := ClassData.mem_sols.1 hα
    refine ⟨h3, h5 ▸ (hv α (hUp h2) e h4).smul t, fun i hi' => ?_⟩
    obtain rfl := (hi i).resolve_right hi'
    rw [e1, e2]; exact hα
  · intro hα
    have h2 := hα.2.2 i₀ h0
    rwa [e1, e2] at h2

/-- **No component besides the sphere: the solutions are the constant spheres**, for all `t ∈ [0, 1]`, if the data are defined at them and do not perturb on the marked sphere. -/
theorem hasBlockSols_of_none {R : CRRep δ} {b : BClass H} (hUp : (𝒟 (.block, b)).U ⊆ (𝒟 (.block, b)).Up) (hD : (ebClass R).IsOver (R.over (𝒟 (.block, b)).Up) (pullΛ R (𝒟 (.block, b)).Λ)) (hv : (𝒟 (.block, b)).SphereVanish)
    (hs : ∀ α : Building H 3 (δ.δ 0).δ, α.IsMarked → α.data.top = 0 → α.cls = b → α.IsHolomorphic → buildingClass δ α ∈ (𝒟 (.block, b)).U)
    (h1 : ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked), α.cls = b → ∀ i, i = sphereIdx h) : HasBlockSols 𝒟 b := by
  rintro α h ht t rfl
  have hi := h1 α h rfl
  constructor
  · intro hα
    obtain ⟨h2, h3, e, h4, h5⟩ := ClassData.mem_sols.1 hα
    exact ⟨h3, h5 ▸ (hv α (hUp h2) e h4).smul t, fun i hi' => absurd (hi i) hi'⟩
  · rintro ⟨h2, h3, -⟩
    have h4 : α.cr = 0 := Building.Forms.ext_eval fun x v => congrArg (fun L : E2 →L[ℝ] _ => L v) ((sphereZero_iff_connSet h).1 h3 x (hi (α.dom.pieceOf x)))
    have hU := hs α h ht rfl (cr_eq_zero_iff.1 h4)
    refine ClassData.mem_sols.2 ⟨hU, h2, 0, ?_, by rw [h4, smul_zero]⟩
    have hE : IsEmpty {i : α.dom.PieceIdx // i ≠ sphereIdx h} := ⟨fun j => j.2 (hi j.1)⟩
    classical
    rw [isBlockProductFor_of_none h ht (𝒟 := 𝒟) hi hD hv (hUp hU) 0, if_pos sphereZero_zero, Finset.prod_eq_one fun j _ => hE.elim j]
    exact zero_lt_one

end SFT
