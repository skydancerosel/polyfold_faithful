import SFT.Orientation.NeckFit
import SFT.Orientation.NeckCoef

/-!
# The two descriptions of the asymptotic operator and of the frame at an orbit

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lemma 18.13, Definition 18.15 and §18.3.

Along a periodic orbit the asymptotic operator and the frame are used twice: in a chart along the orbit, for the splicing and the filler, and in the ambient space `ℝ × ℝ^N`, for the bundle over the building. Both come from the same special coordinates `ψ`.

* **`orbLoop_eq`**: the loops of the two operators are equal.
* **`frame_of_oG`**: a linear map which is `T(id × Φ)` on the tangent vectors takes the frame in the ambient space to the frame in the chart.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Orbit (vecE)
open SFT.Fredholm SFT.Fredholm.SmLoop SFT.Glue

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P : PeriodicOrbit E Q} {ψ : SpecialCoord J (stdCS (n - 1))}

/-- **The loops of the asymptotic operators are equal.** -/
theorem orbLoop_eq (hP : IsReebOrbit H P) (hψ : ψ.IsFor P) : orbLoop hP hψ = sumSmLoop (orbS hP hψ) :=
  Subtype.ext (congrArg sumS (orbS_eq hP hψ).symm)

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] {Φ : Q → κ → ℝ} (𝒜 : Ambient J Φ)

/-- **The two frames.** -/
theorem frame_of_oG (hP : IsReebOrbit H P) (hψ : ψ.IsFor P) (c : OrbitChart E ψ.loop ι) (r : ℝ) {Λ : ℝ × (κ → ℝ) →L[ℝ] SFT.Orbit.Tgt ι}
    (hΛ : ∀ (a : ℝ) (v : E), Λ (a, tanMap E Φ (ψ.loop (r : S¹)) v) = (a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) c.Φ (ψ.loop (r : S¹)) v)) (z : SumV (GWMemoir.StdE (n - 1))) :
    Λ (oG 𝒜 P ψ r z) = c.frame P.minPeriod r z := by
  rw [oG, orbG_apply 𝒜 hP hψ, mul_zero, zero_add, hΛ, c.frame_eq, frameQ_eq (hψ.solves hP) P.minPeriod_pos.ne']

/-- The frame in the chart along `t ↦ γ(kt)`. -/
theorem frameK_of_oG (hP : IsReebOrbit H P) (hψ : ψ.IsFor P) (c : OrbitChart E ψ.loop ι) (t : ℝ) {Λ : ℝ × (κ → ℝ) →L[ℝ] SFT.Orbit.Tgt ι}
    (hΛ : ∀ (a : ℝ) (v : E), Λ (a, tanMap E Φ (ψ.loop ((P.k * t : ℝ) : S¹)) v) = (a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) c.Φ (ψ.loop ((P.k * t : ℝ) : S¹)) v)) (z : SumV (GWMemoir.StdE (n - 1))) :
    Λ (oG 𝒜 P ψ (P.k * t) z) = vecE ι (c.frameK P t z) := by
  rw [frame_of_oG 𝒜 hP hψ c _ hΛ, c.vecE_frameK]

end SFT.Orientation
