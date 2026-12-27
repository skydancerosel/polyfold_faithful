import SFT.Perturbation.PieceFormsSide
import SFT.Building.SideTransport
import SFT.Building.BundleChart

/-!
# Vectors which read a form along a glued building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2, 11.3 and 14; blueprint for the consistent perturbations, D1.7 (κ4).

A form along the glued building `Ψ(p)` is represented by forms `v` on the surface before gluing, with values in `(ℝ × ℝᴺ) ⊗ ℂ`.

* **`ReadsAt A h emb v θ y`**: at the point `y` the form `v` has the value `v(χ w) = Φ_u(θ(Tπ w))`, where `π(y) = [y]`, `u = u([y])`, and `Φ_u : T(ℝ × Q) → (ℝ × ℝᴺ) ⊗ ℂ` is the complex linear embedding given by `emb`.
* `ReadsOn A h emb K₁ v θ`: this holds at the points of `K₁` which are used for the glued surface, except the punctures and nodal points.
* `ReadsAt.eq`: the value of `θ` at `[y]` is determined by `v`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- **The form `v` reads `θ` at the point `y`** of the surface before gluing: `v(χ w) = Φ_u(θ_{[y]}(Tπ w))` for all vectors `w` at `y`. Here `θ` is a function on the glued surface with values in the linear maps into `T(ℝ × Q) = ℝ × E`; no regularity is asked. -/
def ReadsAt (A : CenterFam δ) {p : A.Sp 0} (h : A.Nice p) {N : ℕ} (emb : Q → RN N) (v : (A.Wt.cform (mulI_mulI (V := RN N)) 2 le_rfl) 0) (θ : (A.glued p h.mem).dom.S → E2 →L[ℝ] ℝ × E) (y : A.Srf.S) : Prop :=
  ∀ w, evLin mulI_mulI A.Wt 2 le_rfl 0 v y (shiftJ A.Srf.j (A.side p h).κ y w) = embC emb J.Jtilde ((A.glued p h.mem).data.u (A.pr p y)) (θ (A.pr p y) ((A.side p h).Dπ y w))

/-- **The value of `θ` is determined by `v`** at the images of the points with `s < R/2 + 1`. -/
theorem ReadsAt.eq {A : CenterFam δ} {p : A.Sp 0} {h : A.Nice p} {N : ℕ} {emb : Q → RN N} (he : IsProperEmbedding E emb) {v : (A.Wt.cform (mulI_mulI (V := RN N)) 2 le_rfl) 0} {θ θ' : (A.glued p h.mem).dom.S → E2 →L[ℝ] ℝ × E} {y : A.Srf.S}
    (hy : y ∈ (A.side p h).mid) (h1 : ReadsAt A h emb v θ y) (h2 : ReadsAt A h emb v θ' y) : θ (A.pr p y) = θ' (A.pr p y) := by
  ext1 w
  obtain ⟨u, rfl⟩ := (((A.side p h).G.cover_mid (A.side p h).ha).tm_bijective hy).2 w
  exact embC_injective he _ _ ((h1 u).symm.trans (h2 u))

/-- **The form `v` reads `θ` on the set `K₁`**: at all points of `K₁` with `s < R/2 + 1` which are not punctures or nodal points. -/
def ReadsOn (A : CenterFam δ) {p : A.Sp 0} (h : A.Nice p) {N : ℕ} (emb : Q → RN N) (K₁ : Set A.Srf.S) (v : (A.Wt.cform (mulI_mulI (V := RN N)) 2 le_rfl) 0) (θ : (A.glued p h.mem).dom.S → E2 →L[ℝ] ℝ × E) : Prop :=
  ∀ y ∈ K₁, y ∉ A.Wt.pts → y ∈ (A.side p h).mid → ReadsAt A h emb v θ y

theorem ReadsOn.mono {A : CenterFam δ} {p : A.Sp 0} {h : A.Nice p} {N : ℕ} {emb : Q → RN N} {K₁ K₂ : Set A.Srf.S} {v : (A.Wt.cform (mulI_mulI (V := RN N)) 2 le_rfl) 0} {θ : (A.glued p h.mem).dom.S → E2 →L[ℝ] ℝ × E} (h1 : ReadsOn A h emb K₁ v θ)
    (hK : K₂ ⊆ K₁) : ReadsOn A h emb K₂ v θ := fun y hy => h1 y (hK hy)

end SFT.Perturbation
