import SFT.Orbit.StandardMapsExample

/-!
# Periodic orbits with weights

* **`PeriodicOrbit.weighted`**: a periodic orbit `([γ], T, k)` in the sense of `SFT.PeriodicOrbit` (Fish–Hofer, *Lectures on Polyfolds and
  Symplectic Field Theory*, Definition 18.6) with weights `0 < δ₀ < δ₁ < …`, as a weighted periodic orbit of *Polyfold and SFT Notes II*,
  Definition 3.27, by `PeriodicOrbit.toEmbeddedOrbit`.
-/

set_option autoImplicit false

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace SFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]

/-- **The weighted periodic orbit** `(([γ], T, k), δ)`. -/
def PeriodicOrbit.weighted (P : PeriodicOrbit E Q) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hδ : StrictMono δ) : WeightedOrbit 𝓘(ℝ, E) Q where
  toEmbeddedOrbit := P.toEmbeddedOrbit
  δ := δ
  δ_pos := h0
  δ_mono := hδ

end SFT
