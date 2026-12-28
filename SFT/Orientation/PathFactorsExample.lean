import SFT.Orientation.PathOr

/-!
# The factors at the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §6.4.

* `CentreSetup.exists_isFactors_centre`: the conditions of `CentreSetup.IsFactors` can be satisfied: at the centre of every chart there are such factors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open Fredholm EndSystem EndSystem.EndBundle Orientation SFT.Glue BuildingDisks NodedSurface ChartData Filler SecCoord Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype Shifted.dec Shifted.fin

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx)

/-- **There are factors at the centre.** -/
theorem exists_isFactors_centre : ∃ (hp : S.pt (kcen S.T.i.X S.𝒜 S.h) ∈ S.T.i.X.O) (R N : S.Sec₀ ≃L[ℝ] S.Sec₀) (R' M : S.Frm₀ ≃L[ℝ] S.Frm₀) (De : S.T.i.X.Srf.S → E2 →L[ℝ] E2), S.IsFactors (kcen S.T.i.X S.𝒜 S.h) (uAt hp) R N R' M De := by
  obtain ⟨B⟩ := S.nonempty_jBall
  have h := S.exists_factors_seg
  have h₀ : S.IsNearPt B.r h.choose (kcen S.T.i.X S.𝒜 S.h) := (S.eventually_isNearPt B.pos h.choose_spec.1).self_of_nhds
  have e : ∀ t, S.seg (kcen S.T.i.X S.𝒜 S.h) (kcen S.T.i.X S.𝒜 S.h) t = kcen S.T.i.X S.𝒜 S.h := fun t => by rw [seg, sub_self, smul_zero, add_zero]
  have hz : ∀ t, S.IsNearPt B.r h.choose (S.seg (kcen S.T.i.X S.𝒜 S.h) (kcen S.T.i.X S.𝒜 S.h) t) := fun t => by rw [e t]; exact h₀
  have k := h.choose_spec.2 B.fam kcen_mem_smooth kcen_mem_smooth hz (T := fun t => (B.opJ ⟨S.wAtP (S.seg (kcen S.T.i.X S.𝒜 S.h) (kcen S.T.i.X S.𝒜 S.h) t), (hz t).w⟩).1) fun t v y hy w => Shifted.ev_op (B.shifted ⟨S.wAtP (S.seg (kcen S.T.i.X S.𝒜 S.h) (kcen S.T.i.X S.𝒜 S.h) t), (hz t).w⟩) v hy w
  have k' := k.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1 0
  have key : ∀ p, p = kcen S.T.i.X S.𝒜 S.h → ∀ (hp : S.pt p ∈ S.T.i.X.O) (R N : S.Sec₀ ≃L[ℝ] S.Sec₀) (R' M : S.Frm₀ ≃L[ℝ] S.Frm₀) (De : S.T.i.X.Srf.S → E2 →L[ℝ] E2), S.IsFactors p (uAt hp) R N R' M De →
      ∃ (hp : S.pt (kcen S.T.i.X S.𝒜 S.h) ∈ S.T.i.X.O) (R N : S.Sec₀ ≃L[ℝ] S.Sec₀) (R' M : S.Frm₀ ≃L[ℝ] S.Frm₀) (De : S.T.i.X.Srf.S → E2 →L[ℝ] E2), S.IsFactors (kcen S.T.i.X S.𝒜 S.h) (uAt hp) R N R' M De := by
    rintro p rfl hp R N R' M De hf
    exact ⟨hp, R, N, R', M, De, hf⟩
  exact key _ (e 0) (hz 0).mem _ _ _ _ _ k'

end CentreSetup

end SFT
