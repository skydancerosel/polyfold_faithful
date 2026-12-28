import SFT.Compactness.LargeDiscs
import SFT.Building.BreakingSequence

/-!
# Discs of large area in a noded surface

The statements of `AvoidingDiscs` and `LargeDiscs` for the holomorphic charts of a noded surface: the change of two holomorphic charts is holomorphic, so for a measure on the surface finitely many points meet all holomorphic discs of large area.  The source is
Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.1; the form of the statement is ours.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory GWMemoir GWMemoir.General
open scoped Real ENNReal

noncomputable section

namespace SFT.Compactness

variable {X : NodedSurface}

/-- The change of two holomorphic charts of a noded surface is holomorphic. -/
theorem holChange_of_holChart {φ ψ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart X.j φ) (hψ : HolChart X.j ψ) : HolChange φ ψ := fun z hz hz' => by
  obtain ⟨h1, h2, -⟩ := holChart_change hφ hψ hz hz'
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h1.differentiableAt (by simp), ?_⟩
  have h3 := h2 1
  rwa [mul_one, ← smul_eq_mul] at h3

/-- **Finitely many points which meet all holomorphic discs of large area.**  There are at most `K(ħ, Λ)` points outside `P` such that every holomorphic disc of the noded surface `X` which avoids `P`, and has `ν`-area at least `ħ` on `D(1/2)`, contains one of them. -/
theorem exists_points_meeting_large_holDiscs {ħ : ℝ} (hħ : 0 < ħ) (Λ : ℝ) : ∃ K : ℕ, ∀ (X : NodedSurface) [MeasurableSpace X.S] [BorelSpace X.S] (ν : Measure X.S) [NullSingletonClass ν], ν univ ≤ ENNReal.ofReal Λ → ∀ P : Set X.S,
    ∃ T : Finset X.S, T.card ≤ K ∧ (∀ x ∈ T, x ∉ P) ∧ ∀ φ : OpenPartialHomeomorph X.S ℂ, HolChart X.j φ → ball 0 1 ⊆ φ.target → (∀ x ∈ P, x ∉ φ.symm '' ball 0 1) → ENNReal.ofReal ħ ≤ ν (φ.symm '' ball 0 (1 / 2)) →
      ∃ x ∈ T, x ∈ φ.symm '' ball 0 1 := by
  obtain ⟨K, hK⟩ := exists_points_meeting_large_discs hħ Λ
  refine ⟨K, fun X _ _ ν _ hν P => ?_⟩
  obtain ⟨T, hT, hTP, h⟩ := hK X.S ν hν {φ | HolChart X.j φ ∧ ball 0 1 ⊆ φ.target ∧ ∀ x ∈ P, x ∉ φ.symm '' ball 0 1} (fun φ hφ => hφ.2.1) fun φ hφ ψ hψ => holChange_of_holChart hφ.1 hψ.1
  refine ⟨T, hT, fun x hx hxP => ?_, fun φ h1 h2 h3 h4 => h φ ⟨h1, h2, h3⟩ h4⟩
  obtain ⟨φ, hφ, hx'⟩ := hTP x hx
  exact hφ.2.2 x hxP hx'

end SFT.Compactness
