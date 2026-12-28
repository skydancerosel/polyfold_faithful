import SFT.MarkedInvariance.UnionGermPoint
import SFT.MarkedInvariance.UnionCutInjective
import SFT.MarkedInvariance.SheetValueSwap

/-!
# The coordinates near a union are injective on the solutions

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3.

Let `x` lie over a union `x₁ ⊔ x₂ ⊔ c`, with coordinates (value of the sphere, rest) at the objects over the parts.

* `UnionCuts.exists_injOn`: the coordinates `UnionCuts.F'` are injective on the solutions near `x`: they determine both parts, and an object near `x` is determined by its parts.
* `SphereCoords.exists_tangent_shift`: if the sheets are invariant under changes of the value of the sphere, their tangent spaces contain the directions of this value.
* `PerturbationOver.exists_sheet_mem`: through every solution in the domain of a branching structure there is a sheet.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory Module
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
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ} {e : E ≃L[ℝ] Par k} {q₁ q₀ : Q}

variable {α : Building H 3 (δ.δ 0).δ} {ha : α.IsMarked} {W₁ W₂ : Set α.dom.S} {hW : α.IsSplit ha W₁ W₂} {x : R.S.A.X.PObj.Level 1} (C : UnionCuts R hW x) (K : ∀ b : Fin 3, SphereCoords R 𝒰 Λ e q₁ q₀ (C.F.xb b))

variable (h : PerturbationOver R 𝒰 Λ) (hP : UnionPerturbation 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hm : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → γ.IsMarked)
  (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr)

include h hP hn hR hm hz in
/-- The value of the sphere is the first coordinate of all three parts. -/
theorem UnionCuts.eventually_fst_eq : ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), IsOneSol R 𝒰 Λ a → ∀ b, ((K b).F (C.cut b a)).1 = ((K 1).F (C.cut 1 a)).1 := by
  filter_upwards [C.eventually_values h hP hn hR hm K] with a h1 hsol b
  obtain ⟨-, -, -, -, h2⟩ := h1 hsol
  obtain ⟨γ, g1, g2, g3⟩ := hsol
  obtain ⟨c, q, -, g4⟩ := (hm γ g3).exists_const (hz γ g3)
  have g5 := (h2 γ q g1 fun x hx => (g4 x (mark_subset_sphereSet hx))).2
  exact (g5 b).1.trans (g5 1).1.symm

include h hP hn hR hm hz in
/-- **The coordinates near a union are injective on the solutions.** -/
theorem UnionCuts.exists_injOn : ∃ V : Set R.S.A.Obj, IsOpen V ∧ R.S.A.X.PObj.levelVal 1 x ∈ V ∧ ∀ a ∈ V, ∀ a' ∈ V, IsOneSol R 𝒰 Λ a → IsOneSol R 𝒰 Λ a' → C.F' K a = C.F' K a' → a = a' := by
  obtain ⟨V₀, h1, h2, h3⟩ := C.eventually_eq_of_cuts
  obtain ⟨V₁, h4, h5, h6⟩ := _root_.eventually_nhds_iff.1 ((C.eventually_values h hP hn hR hm K).and (C.eventually_fst_eq K h hP hn hR hm hz))
  refine ⟨V₀ ∩ V₁, h1.inter h5, ⟨h2, h6⟩, fun a ha a' ha' sa sa' hF => ?_⟩
  obtain ⟨k1, k2⟩ := h4 a ha.2
  obtain ⟨k1', k2'⟩ := h4 a' ha'.2
  obtain ⟨-, -, v1, v2, -⟩ := k1 sa
  obtain ⟨-, -, v1', v2', -⟩ := k1' sa'
  have e1 : (K 1).F (C.cut 1 a) = (K 1).F (C.cut 1 a') := congrArg Prod.fst hF
  have e0 : (K 0).F (C.cut 0 a) = (K 0).F (C.cut 0 a') := Prod.ext ((k2 sa 0).trans ((congrArg Prod.fst e1).trans (k2' sa' 0).symm)) (congrArg (fun z : (Par k × (K 1).G) × (K 0).G => z.2) hF)
  exact h3 a ha.1 a' ha'.1 ((K 0).inj _ (v1 0).1 (v1 0).2 _ (v1' 0).1 (v1' 0).2 (v2 0) (v2' 0) e0) ((K 1).inj _ (v1 1).1 (v1 1).2 _ (v1' 1).1 (v1' 1).2 (v2 1) (v2' 1) e1)

variable {x₀ : R.S.A.X.PObj.Level 1}

/-- **The tangent spaces of the sheets contain the directions of the value of the sphere**, if the sheets are invariant under changes of this value. -/
theorem SphereCoords.exists_tangent_shift (K : SphereCoords R 𝒰 Λ e q₁ q₀ x₀) {p : ℕ} {N : Set R.S.A.Obj} {c : R.S.A.X.PObj.GraphChart p N} (hc : IsSheetMap c K.F K.T) (g : R.S.A.Obj → R.S.A.X.PObj.OrTangent) {W₁ : Set (Par k)} {W₂ : Set K.G} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hsh : ∀ t ∈ W₁, ∀ t' ∈ W₁, ∀ v ∈ W₂, (t, v) ∈ (hc.imageSheet g).carrier → (t', v) ∈ (hc.imageSheet g).carrier) {a : R.S.A.Obj} (ha : a ∈ N) (haW : K.F a ∈ W₁ ×ˢ W₂) (hreg : (hc.imageSheet g).RegularAt (K.F a)) (t : Par k) :
    ∃ β ∈ R.S.A.X.PObj.submanifoldTangent N a, K.T β = (t, 0) := by
  let _ : MeasurableSpace (Par k × K.G) := borel _
  have : BorelSpace (Par k × K.G) := ⟨rfl⟩
  obtain ⟨u, hu, h1, hd, hct⟩ := hreg
  obtain ⟨x, hx⟩ := (hc.imageSheet g).exists_shift_preimage hW₁ hW₂ hsh (by rw [h1]; exact haW) hu hd hct t
  have hu' : u = c.coord a := by
    rw [← (hc.imageSheet g).inv_φ u hu, ← (hc.imageSheet g).inv_φ _ (c.coord_mem_dom ha)]
    exact congrArg (hc.imageSheet g).inv (h1.trans (hc.φ_imageSheet _ ha).symm)
  exact (hc.mem_range_iff _ ha ((t, 0) : Par k × K.G)).1 ⟨x, by rw [← hu']; exact hx⟩

include h hn hR in
/-- **Through every solution in the domain of a branching structure there is a sheet.** -/
theorem PerturbationOver.exists_sheet_mem {a : BClass H} {p : ℕ} {x₁ : R.S.A.Obj} (S : R.S.A.X.OrientedTameStructure p ((indexClassPart R 𝒰 a p).indicator (modelTheta R Λ)) x₁) {y : R.S.A.Obj} (hyU : y ∈ S.U) (hya : y ∈ indexClassPart R 𝒰 a p) (hsol : IsOneSol R 𝒰 Λ y) : ∃ i, y ∈ S.M i := by
  have hpos : (0 : ℚ) < (indexClassPart R 𝒰 a p).indicator (modelTheta R Λ) y := by
    rw [indicator_of_mem hya]
    change (0 : ℚ) < ((pullΛ R Λ (R.F _) : ℚ≥0) : ℚ)
    exact_mod_cast h.pos_of_isOneSol hn hR hsol
  exact (LocalBranchingStructure.mem_supp_iff S.toLocalBranchingStructure hyU).1 hpos

end SFT
