import SFT.Perturbation.DiscField

/-!
# Coordinates at the nodal points with the leading coefficient of the field of discs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13–16.

The families of coordinates of `exists_nodalDiscs` have the leading coefficient `1` for all parameters `w`. The depth of a straightening refers to the coordinate: `s` for `e^g h` is `s - Re g / 2π` for `h`. So for a field of discs
`ζ exp G_x(w, ζ)` one prefers coordinates which differ from it by a constant factor which does not depend on `w`; then a fixed depth remains a fixed depth.

* **`exists_nodalDiscs_const`**: `NodalDiscs` with `h_x = ζ exp(G_x(w, ζ) - G_x(w₀, 0))`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Perturbation

open SFT

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The coordinates `z exp G(w, z)`, `G(w₀, 0) = 0`, near `0`. -/
theorem IsHolFam.exists_discFamily_of_zero {G : W × ℂ → ℂ} {w₀ : W} (h : IsHolFam G w₀) (hG : G (w₀, 0) = 0) : ∃ (O : Set W) (Γ Γ' : DiscFamily W O) (r : ℝ), IsOpen O ∧ w₀ ∈ O ∧ 0 < r ∧
    (∀ w ∈ O, ∀ z, Γ.G (w, Γ'.G (w, z)) = z) ∧ (∀ w ∈ O, ∀ z, Γ'.G (w, Γ.G (w, z)) = z) ∧ ∀ w ∈ O, ∀ z, ‖z‖ ≤ r → Γ.G (w, z) = z * Complex.exp (G (w, z)) := by
  have t : Tendsto (fun y : W × (ℂ × ℂ) => (y.1, y.2.1)) (𝓝 (w₀, (0, 0))) (𝓝 (w₀, 0)) := by
    have : Continuous fun y : W × (ℂ × ℂ) => (y.1, y.2.1) := by fun_prop
    exact this.tendsto _
  obtain ⟨ε, g₀, hε, H⟩ := SFT.exists_discFamily (U := fun y : W × (ℂ × ℂ) => G (y.1, y.2.1)) (w₀ := w₀)
    ((t.eventually h.smooth).mono fun y a => ContDiffAt.comp y (g := G) (f := fun y : W × (ℂ × ℂ) => (y.1, y.2.1)) a (contDiffAt_fst.prodMk (contDiffAt_fst.comp y contDiffAt_snd))) h.holo hG
  obtain ⟨O, Γ, Γ', hO, h0, -, h2, -, h3⟩ := H (ε / 2) (half_pos hε) (half_lt_self hε)
  have hc : Continuous fun w : W => (w, (0 : ℂ)) := by fun_prop
  have hO' := hO.preimage hc
  have hπ : ContDiffOn ℝ ∞ (fun w : W => (w, (0 : ℂ))) ((fun w : W => (w, (0 : ℂ))) ⁻¹' O) := (contDiff_id.prodMk contDiff_const).contDiffOn
  exact ⟨_, Γ.compPar _ hO' hπ fun _ hw => hw, Γ'.compPar _ hO' hπ fun _ hw => hw, ε / 2 / 2, hO', h0, by positivity, fun w hw z => (h2 _ hw z).1, fun w hw z => (h2 _ hw z).2, fun w hw z hz => h3 _ hw z hz⟩

/-- **Coordinates at the nodal points which differ from the field of discs by a fixed factor**: `h_x = exp(-G_x(w₀, 0)) · ζ exp G_x(w, ζ)` near `0`. -/
theorem exists_nodalDiscs_const {Y : NodalSurface 0} {G : nodalPts Y → W × ℂ → ℂ} {w₀ : W} (h : ∀ x, IsHolFam (G x) w₀) :
    ∃ (O : Set W) (N : NodalDiscs Y W O) (r : ℝ), IsOpen O ∧ w₀ ∈ O ∧ 0 < r ∧ ∀ x, ∀ w ∈ O, ∀ ζ, ‖ζ‖ ≤ r → (N.Γ x).G (w, ζ) = Complex.exp (-G x (w₀, 0)) * (ζ * Complex.exp (G x (w, ζ))) := by
  have hc : ∀ x, IsHolFam (fun q => G x q - G x (w₀, 0)) w₀ := fun x => (h x).sub ⟨Eventually.of_forall fun _ => contDiffAt_const, Eventually.of_forall fun _ => differentiableAt_const _⟩
  choose O Γ Γ' r hO h0 hr h1 h2 h3 using fun x => (hc x).exists_discFamily_of_zero (sub_self _)
  have hO' : IsOpen (⋂ x, O x) := isOpen_iInter_of_finite hO
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ > 0, ∀ x, ρ ≤ r x := by
    have : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x, ρ ≤ r x := eventually_all.2 fun x => nhdsWithin_le_nhds ((eventually_lt_nhds (hr x)).mono fun _ a => a.le)
    obtain ⟨ρ, a, b⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ρ, b, a⟩
  have hm : ∀ x, MapsTo (id : W → W) (⋂ x, O x) (O x) := fun x w hw => mem_iInter.1 hw x
  refine ⟨_, ⟨fun x => (Γ x).compPar id hO' contDiffOn_id (hm x), fun x => (Γ' x).compPar id hO' contDiffOn_id (hm x), fun x w hw => h1 x w (hm x hw), fun x w hw => h2 x w (hm x hw)⟩, ρ, hO', mem_iInter.2 h0, hρ, fun x w hw ζ hζ => ?_⟩
  refine (h3 x w (hm x hw) ζ (hζ.trans (hρr x))).trans ?_
  rw [Complex.exp_sub, Complex.exp_neg]; ring

end SFT.Perturbation
