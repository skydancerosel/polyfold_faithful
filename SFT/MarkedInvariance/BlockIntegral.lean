import SFT.MarkedInvariance.EndsValue
import SFT.MarkedInvariance.FormBlocks
import SFT.MarkedInvariance.SpherePerturbation
import SFT.Marked.PerturbationOver

/-!
# The integrals over the blocks

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 16, 18.

Let `Λ` be a perturbation of `∂̄_J̃` for the buildings `b ⊔ c`, where `c` is a constant sphere with three marked points, `η` a form on `Q`, `τ = ∑_z ev_z^*η` over the three points of `c`, and `Ω_w(b)` the form of a word `w` with the letters `Θ_i + d(s β_i)`, where `s` is the function of the height above `c`.

* `SpherePerturbation.over`: the solutions satisfy the hypotheses for the integration.
* **`PerturbationOver.blockIntegral`**: the integral `∫ τ ∧ Ω_w(b)` over the solutions in the class `a` of buildings `b ⊔ c`, for lists of the negative and positive ends. `b` need not be connected and can be empty. The solutions are taken up to the common translation, so the class contributes if `ind D(b ⊔ c) = deg η + deg w + 1`.
  `blockIntegral_eq`: it is the value `partValue` for every orientation which belongs to the lists.
* **`blockIntegral_swap`**: the exchange of two neighbours in `w` has the sign `(-1)^{d_i d_j}`.
* **`exists_solution_of_blockIntegral`**: if the integral is not `0`, there is a solution in the class with a sphere, with `|w|` marked points off the sphere and with the index `deg η + deg w + 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

variable {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0}

/-! ## 1. The perturbation -/

namespace SpherePerturbation

/-- A solution has a marked sphere. -/
theorem isMarked (h : SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) : α.IsMarked := mem_markedSet.1 (h.sub hα.1)

/-- **The perturbation satisfies the hypotheses for the integration.** -/
theorem _root_.SFT.SpherePerturbation.over (h : SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) : PerturbationOver R 𝒰 Λ where
  isOpen := h.isOpen
  multi := h.multi
  compact a := by
    convert h.compact a using 1
    ext z
    constructor
    · rintro ⟨α, rfl, h1, h2, h3⟩; exact ⟨α, rfl, h1, h2, h3⟩
    · rintro ⟨α, rfl, h1, h2, h3⟩; exact ⟨α, rfl, h1, h2, h3⟩
  generalPos := h.generalPos

end SpherePerturbation

/-! ## 2. The form at a building -/

section Form

variable {ρ : ℝ → ℝ} (hρ : IsRise ρ) {ι : Type*} {d : ι → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1)) {k : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q k)

/-- **The exchange of two neighbours** in the word. -/
theorem sphereBlockForm_swap (i j : ι) (w w' : List ι) : sphereBlockForm R hρ Θ β η (w ++ i :: j :: w') =
    (-1 : ℝ) ^ (d i * d j) • formCast (congrArg (k + ·) (wordDeg_swap d i j w w')) (sphereBlockForm R hρ Θ β η (w ++ j :: i :: w')) := by
  funext x
  refine ofAlt_injective _ ?_
  refine Eq.trans ?_ ((map_smul _ _ _).trans (congrArg _ (ofAlt_formCast _ _ x))).symm
  refine (ofAlt_mul_ofAlt _ _).symm.trans (Eq.trans ?_ (congrArg _ (ofAlt_mul_ofAlt _ _)))
  have h1 := congrFun (wordForm_swap (isFiniteValued_blockValues R hρ) (fun i => formFamily Homeomorph.ulift.{1} (heightForm (Θ i) (β i))) i j w w') x
  have h2 := (congrArg (ofAlt _) h1).trans ((map_smul _ _ _).trans (congrArg _ (ofAlt_formCast _ _ x)))
  exact (congrArg (_ * ·) h2).trans (mul_smul_comm _ _ _)

/-- **If the form is not `0` at a building**, then the building has a sphere, and the word has one letter for each marked point off the sphere. -/
theorem of_sphereBlockForm_ne {w : List ι} {x : R.S.A.X.PObj.Level 1} {α : Building H 3 (δ.δ 0).δ} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (h : sphereBlockForm R hρ Θ β η w x ≠ 0) :
    α.HasSphere ∧ w.length = α.restMark.ncard := by
  have key : ∀ {a b : ℕ} (u : R.S.A.X.PObj.tangentFiber x [⋀^Fin a]→ₗ[ℝ] ℝ) (v : R.S.A.X.PObj.tangentFiber x [⋀^Fin b]→ₗ[ℝ] ℝ), (u = 0 ∨ v = 0) → altWedge u v = 0 := fun u v h0 => by
    refine ofAlt_injective _ ((ofAlt_mul_ofAlt _ _).symm.trans ?_)
    rcases h0 with rfl | rfl
    · exact (congrArg (· * _) (map_zero _)).trans ((zero_mul _).trans (map_zero _).symm)
    · exact (congrArg (_ * ·) (map_zero _)).trans ((mul_zero _).trans (map_zero _).symm)
  have hs : α.HasSphere := by
    by_contra h0
    refine h (key _ _ (Or.inl ?_))
    refine (congrArg ((2 : ℝ)⁻¹ • ·) (wordForm_eq_zero_of_card _ _ _ x ?_)).trans (smul_zero _)
    rw [sphereValues_eq_zero hx h0]; exact fun h1 => absurd h1 (by simp)
  refine ⟨hs, by_contra fun h0 => h (key _ _ (Or.inr (wordForm_eq_zero_of_card _ _ w x ?_)))⟩
  rwa [blockValues_eq ρ hx hs, Multiset.card_map, blockMultiset, Multiset.card_map, Finset.card_val, ← ncard_eq_toFinset_card _ α.finite_restMark]

end Form

/-- The marked points of a building with a sphere. -/
theorem Building.HasSphere.ncard_mark {α : Building H 3 (δ.δ 0).δ} (h : α.HasSphere) : α.data.mark.ncard = α.restMark.ncard + 3 := by
  exact (ncard_sdiff_add_ncard_of_subset α.sphereMark_subset α.isBuilding.finite_mark).symm.trans (congrArg (α.restMark.ncard + ·) (h.ncard_sphereMark le_rfl (δ.δ 0).pos))

/-! ## 3. The integrals -/

namespace PerturbationOver

variable (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) {k : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η)

/-- **The integral `∫ τ ∧ Ω_w(b)` over the solutions in the class `a`** of buildings `b ⊔ c`, for the lists `LN`, `LP` of the ends. It is `0` if an end is bad or an odd orbit occurs twice at the ends of one sign. -/
def blockIntegral (a : BClass H) (LN LP : List (OrbitsStar H)) (w : List τ) : ℝ := h.endsValue hn hR 𝔉 a LN LP ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩

variable {a : BClass H} {LN LP : List (OrbitsStar H)}

/-- **The integral does not depend on the choice of the orientation.** -/
theorem blockIntegral_eq (hl : a.HasGoodEnds 𝔉.orbPar LN LP) (w : List τ) {o : PtOrientation R hn hR} (ho : IsOrOver (indexClassPart R 𝒰 a ((k + wordDeg d w : ℕ) : ℤ)) o) (ho' : IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 a ((k + wordDeg d w : ℕ) : ℤ)) LN LP o) :
    h.blockIntegral hn hR 𝔉 hρ Θ β hΘ hβ η hη a LN LP w = h.partValue ho ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩ := h.endsValue_eq hn hR 𝔉 hl ho ho' _

/-- **The exchange of two neighbours in the word** has the sign `(-1)^{d_i d_j}`. -/
theorem blockIntegral_swap (w w' : List τ) (i j : τ) : h.blockIntegral hn hR 𝔉 hρ Θ β hΘ hβ η hη a LN LP (w ++ i :: j :: w') = (-1) ^ (d i * d j) * h.blockIntegral hn hR 𝔉 hρ Θ β hΘ hβ η hη a LN LP (w ++ j :: i :: w') := by
  unfold blockIntegral
  rw [← h.endsValue_smul]
  exact h.endsValue_cast hn hR 𝔉 (congrArg (k + ·) (wordDeg_swap d i j w w')) _ _ (sphereBlockForm_swap hρ Θ β η i j w w')

/-- **An integral which is not zero** belongs to a class with good ends and a solution with a sphere, one marked point off the sphere for each letter, and `ind D = deg η + deg w + 1`. -/
theorem exists_solution_of_blockIntegral {w : List τ} (hv : h.blockIntegral hn hR 𝔉 hρ Θ β hΘ hβ η hη a LN LP w ≠ 0) : a.HasGoodEnds 𝔉.orbPar LN LP ∧
    ∃ α : Building H 3 (δ.δ 0).δ, α.cls = a ∧ IsSolutionFor 𝒰 Λ α ∧ HasInd R α ((k + wordDeg d w : ℕ) + 1) ∧ α.HasSphere ∧ α.data.mark.ncard = w.length + 3 := by
  obtain ⟨h1, x, α, h2, h3, h4, h5, h6⟩ := h.exists_solution_of_endsValue hn hR 𝔉 hv
  obtain ⟨h7, h8⟩ := of_sphereBlockForm_ne hρ Θ β η h2 h6
  exact ⟨h1, α, h3, h4, h5, h7, h8 ▸ h7.ncard_mark⟩

end PerturbationOver

end SFT
