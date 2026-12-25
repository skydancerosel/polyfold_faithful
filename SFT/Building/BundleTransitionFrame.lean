import SFT.Building.BundleUniformizer
import SFT.Building.CoreSmoothUnique

/-!
# The transitions of the strong bundles over the charts at buildings: the statement

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2, 11.3 and 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6,
Proposition 3.39; blueprint for the stable buildings, 14.5.

Let `K → O` and `K' → O'` be the strong bundles over two charts, and `Φ_p : Ψ(p) → Ψ'(f(p))` a core-smooth family of isomorphisms over an sc-smooth map `f`, as in 12.1.

* **`FormData.Represents`**: an operator `A : F → F'` represents an isomorphism `Φ : Ψ(p) → Ψ'(p')` on the fibres: it maps the fibre over `p` to the fibre over `p'`, and `Ψ̄'(p', A ξ) = Ψ̄(p, ξ) ∘ TΦ⁻¹`.
* **`FormData.HasFibreMaps`**: for every family as in 12.1 there are near every point sc-smooth families `A(p)` of operators, for both filtrations, which represent `Φ_p`. This is the statement on
  the transitions of the bundle; it is a definition here; it is proved in `BundleTransitionFibres.lean` (`FormData.hasFibreMaps`).
* `FormData.Represents.trans`, `FormData.Represents.eq_of`: composition, and uniqueness on the fibre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable {X X' X'' : ChartData δ}

namespace FormData

/-- **The operator `A : F → F'` represents `Φ : Ψ(p) → Ψ'(p')` on the fibres**: for `ξ` in the fibre of `K` over `p` the element `A ξ` lies in the fibre of `K'` over `p'`, and its form along `Ψ'(p')`
is `Ψ̄(p, ξ) ∘ TΦ⁻¹`. -/
def Represents (D : X.FormData) (D' : X'.FormData) {p : X.Sp 0} {p' : X'.Sp 0} {hp : p ∈ X.O} {hp' : p' ∈ X'.O} (Φ : Building.Iso (glued p hp) (glued p' hp')) (A : X.Fm 0 →L[ℝ] X'.Fm 0) : Prop :=
  ∀ ξ : X.Fm.levelSub (D.model.fib ⟨p, hp⟩) 0, ∃ h : A ξ.1 ∈ X'.Fm.levelSub (D'.model.fib ⟨p', hp'⟩) 0,
    D'.fibreEquiv₀ ⟨p', hp'⟩ (m := 0) (Nat.zero_le 1) ⟨A ξ.1, h⟩ = Φ.act 0 (D.fibreEquiv₀ ⟨p, hp⟩ (m := 0) (Nat.zero_le 1) ξ)

/-- **The transitions of the bundles are sc-smooth on the fibres** (14.5, over 12.1). Let `f` be sc-smooth on a neighbourhood `N`, and `Φ_p : Ψ(p) → Ψ'(f(p))`, `p ∈ O ∩ N`, a core-smooth family of
isomorphisms in the sc-smooth parameters `θ(p)`, as in `HasTransition`. Then near every `p₀ ∈ O ∩ N` there is a family of operators `A(p) : F → F'`, sc-smooth in `(p, ξ)` on the levels `(m, m)` and
`(m, m + 1)`, which represent the isomorphisms `Φ_p`. -/
def HasFibreMaps (D : X.FormData) (D' : X'.FormData) : Prop :=
  ∀ (N : Set (X.Sp 0)) (f : X.Sp 0 → X'.Sp 0) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (θ : X.Sp 0 → P), IsOpen N →
    IsScSmooth (N ∩ {p | ∀ m, 0 ≤ p.1.1 m}) f → IsScSmooth (F := ScBanach.const P) (N ∩ {p | ∀ m, 0 ≤ p.1.1 m}) θ →
    ∀ (hf : ∀ p ∈ X.O ∩ N, f p ∈ X'.O) (Φ : ∀ p : ↥(X.O ∩ N), Building.Iso (glued p.1 p.2.1) (glued (f p.1) (hf p.1 p.2))),
      (∀ p : ↥(X.O ∩ N), SmoothFamilyAt (fun p : ↥(X.O ∩ N) => θ p.1) (fun p => p.1) (fun p => f p.1) (fun p y y' => (Φ p).φ.φ (pr p.1 y) = pr (f p.1) y') p) →
      ∀ p₀ ∈ X.O ∩ N, ∃ N' : Set (X.Sp 0), IsOpen N' ∧ p₀ ∈ N' ∧ ∃ A : X.Sp 0 → X.Fm 0 →L[ℝ] X'.Fm 0,
        ScFibMap (E := X.Sp) (F := X.Fm) (F' := X'.Fm) (N' ∩ {p | ∀ m, 0 ≤ p.1.1 m}) A ∧ ∀ p : ↥(X.O ∩ N), p.1 ∈ N' → Represents D D' (Φ p) (A p.1)

variable {D : X.FormData} {D' : X'.FormData} {D'' : X''.FormData} {p : X.Sp 0} {p' : X'.Sp 0} {p'' : X''.Sp 0} {hp : p ∈ X.O} {hp' : p' ∈ X'.O} {hp'' : p'' ∈ X''.O}

/-- On the fibre an operator which represents `Φ` is determined by `Φ`. -/
theorem Represents.eq_of {Φ : Building.Iso (glued p hp) (glued p' hp')} {A B : X.Fm 0 →L[ℝ] X'.Fm 0} (hA : Represents D D' Φ A) (hB : Represents D D' Φ B) {ξ : X.Fm 0}
    (hξ : ξ ∈ X.Fm.levelSub (D.model.fib ⟨p, hp⟩) 0) : A ξ = B ξ := by
  obtain ⟨h1, h2⟩ := hA ⟨ξ, hξ⟩
  obtain ⟨h3, h4⟩ := hB ⟨ξ, hξ⟩
  exact congrArg Subtype.val ((D'.fibreEquiv₀ ⟨p', hp'⟩ (m := 0) (Nat.zero_le 1)).injective (h2.trans h4.symm))

/-- **Composition.** -/
theorem Represents.trans {Φ : Building.Iso (glued p hp) (glued p' hp')} {Φ' : Building.Iso (glued p' hp') (glued p'' hp'')} {A : X.Fm 0 →L[ℝ] X'.Fm 0} {B : X'.Fm 0 →L[ℝ] X''.Fm 0}
    (hA : Represents D D' Φ A) (hB : Represents D' D'' Φ' B) : Represents D D'' (Φ.trans Φ') (B.comp A) := fun ξ => by
  obtain ⟨h1, h2⟩ := hA ξ
  obtain ⟨h3, h4⟩ := hB ⟨_, h1⟩
  refine ⟨h3, h4.trans ?_⟩
  rw [h2]
  exact (Building.Iso.act_trans Φ Φ' _).symm

end FormData

end ChartData

end SFT
