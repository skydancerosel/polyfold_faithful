import SFT.Building.AreaZeroStable
import SFT.Building.BuildingInvariants
import SFT.Building.PubLim

/-!
# The compactness theorem for buildings with ordered points and bounded energy: the statement

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), Theorem 10.1, with the definitions of 5.3, 7.1, 7.2 and 7.3.  This file contains definitions only; the theorem is `orderedCompactness` in `SFT/Compactness/CompactnessTheorem.lean`, for `2 ≤ n`.

Theorem 10.1, in our words: for a symmetric cylindrical `J` on `ℝ × V`, adjusted to `ω`, and for `g`, `μ` and `E`, the space of the stable holomorphic buildings of genus `g` with `μ` marked points, of any height and with any numbers of positive and
negative punctures, and of energy at most `E`, is compact.  The space is metrizable, so this is a statement on sequences, as at the beginning of the proof in 10.1.

* `IsEnergyDensity`, `lamDens`, `BuildingData.EnergyLE`: the energy of 5.3.
* `OrderedBuilding`: holomorphic buildings with ordered marked points and ordered free punctures, 7.1 and 7.2.
* `OrderedBuilding.IsStable`: Stab 1 on each level, and Stab 2.
* `OrderedBuilding.HasSignature g μ`: the stable connected buildings of genus `g` with `μ` marked points.
* `OrderedBuilding.LimitOf`: the convergence of 7.3 for ordered buildings.
* **`OrderedCompactness J`**: the statement of Theorem 10.1 for non-degenerate periodic orbits.

**How the definitions are related to the text.**

* *Orbits.*  The text treats the Morse and the Morse–Bott case.  Here all periodic orbits are non-degenerate, which is the Morse case.
* *Punctures.*  In 7.1 a curve is a proper map of finite energy, and Proposition 5.6 gives the periodic orbits at the punctures.  Here the asymptotics of Proposition 5.6 is a part of `IsCurveBuilding`, for the given buildings and for the limit.  So the
  statement contains Proposition 5.6 for the limit.
* *Orders.*  The marked points of all levels have one common order, and so have the negative punctures of the lowest and the positive punctures of the highest level.  They are lists without repetition.  The matched punctures between two levels have no order, since
  7.2 identifies buildings which differ by a common change of it.
* *Genus.*  It is the arithmetic genus of the surface in which the nodal points and the matched punctures are identified, as in 7.2, and the building is connected: `genera = {g}` says both.
* *Stability.*  Stab 1 of 7.1 is asked for each level, by 7.2, with `IsVertCyl` for the trivial cylinders.  In Stab 2 marked points, nodal points and punctures are counted.
* *Energy.*  In 5.3 the energy of a map is `∫ f^*ω + sup_φ ∫ (φ ∘ a) da ∧ f^*λ`.  For a building with several levels we found no formula in the text.  The hypothesis on the sequence uses the `ω`-energy of all levels and the largest `λ`-energy of
  one level.  For height one this is the energy of 5.3.  The `λ`-energies are not negative (Lemma 5.4), so a sequence with a bound for the sum of the `λ`-energies satisfies the hypothesis too.  The sum is not used, because a bound for it need not
  pass to a limit in which one level breaks into several: by the remark in 5.3 the `ω`-energy is additive and the `λ`-energy is not.
* *Height.*  The heights of the buildings of the sequence are bounded by hypothesis, as in the definition of the convergence in 7.3, which is for sequences of buildings of height at most `k`.  For bounded heights a bound of the largest `λ`-energy of a level
  bounds the sum too, so the statement asks for no more than the text for either choice of the energy.
* *The limit.*  The text states that the set of the buildings with energy at most `E` is compact, so the limit satisfies the same bound.  This is not a part of the conclusion here, since it is not used: the bound of the `ω`-area of the limit follows from the
  convergence (`Building.ConvergesTo.type_area`).
* *Convergence.*  `PubLim` asks for less than 7.3, except for its map `g` of the levels, which is explained there; the orders are respected by the maps `φ_n`.  Since the numbers of the punctures are not fixed, they are constant for large `n` as a part of the
  convergence.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. The energy -/

/-- **The class `𝒞` of 5.3**: smooth functions `φ ≥ 0` on `ℝ` with compact support and `∫ φ = 1`. -/
structure IsEnergyDensity (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  nonneg : ∀ s, 0 ≤ φ s
  integral : ∫ s, φ s = 1

section Forms

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]

/-- The form `da` on a surface. -/
def dReal (a : S → ℝ) (y : S) : E2 →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a y

/-- The form `u^*λ` on a surface. -/
def pullLam (lam : Form E Q 1) (u : S → Q) (y : S) : E2 →L[ℝ] ℝ := (oneL E (lam (u y))).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E)

/-- **The form `(φ ∘ a) da ∧ u^*λ`** on a surface. -/
def lamDens (lam : Form E Q 1) (φ : ℝ → ℝ) (a : S → ℝ) (u : S → Q) (y : S) : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  φ (a y) • ((dReal a y).smulRight (pullLam lam u y) - (pullLam lam u y).smulRight (dReal a y))

theorem lamDens_apply (lam : Form E Q 1) (φ : ℝ → ℝ) (a : S → ℝ) (u : S → Q) (y : S) (v w : E2) :
    lamDens lam φ a u y v w = φ (a y) * (dReal a y v * pullLam lam u y w - pullLam lam u y v * dReal a y w) := rfl

end Forms

/-- **`E(F) ≤ Λ`**: `∫ u^*ω`, over all levels, plus `∫ (φ ∘ a) da ∧ u^*λ` over one level is at most `Λ`, for every level and every `φ ∈ 𝒞`.  For the buildings `IsCurveBuilding` the first form is integrable, and the second one is
zero near the punctures, up to the values at finitely many points, and smooth elsewhere; so the integrals have their usual meaning. -/
def BuildingData.EnergyLE {X : NodedSurface} (B : BuildingData H X) (Λ : ℝ) : Prop :=
  ∀ i ≤ B.top, ∀ φ, IsEnergyDensity φ → X.surfaceIntegral (pullOm H.om B.u) + X.surfaceIntegral ({x | B.floor x = i}.indicator (lamDens H.lam φ B.a B.u)) ≤ Λ

/-! ## 2. Ordered buildings -/

variable (H) in
/-- **Holomorphic buildings with ordered points**, 7.1 and 7.2, not necessarily stable: the lists of the marked points, of the negative punctures of the lowest level and of the positive punctures of the highest level. -/
structure OrderedBuilding (J : H.CompatibleJ) where
  X : NodedSurface
  B : BuildingData H X
  curve : B.IsCurveBuilding J
  marks : List X.S
  negs : List X.S
  poss : List X.S
  nodup_marks : marks.Nodup
  nodup_negs : negs.Nodup
  nodup_poss : poss.Nodup
  mem_marks : ∀ x, x ∈ marks ↔ x ∈ B.mark
  mem_negs : ∀ x, x ∈ negs ↔ x ∈ B.neg
  mem_poss : ∀ x, x ∈ poss ↔ x ∈ B.pos

namespace OrderedBuilding

variable {J : H.CompatibleJ}

/-- **Stability**, 7.1 and 7.2: on each level there is a component which is not a trivial cylinder (Stab 1), and a component on which the map is constant is stable (Stab 2). -/
def IsStable (F : OrderedBuilding H J) : Prop :=
  (∀ i ≤ F.B.top, ∃ x, F.B.floor x = i ∧ ¬ F.B.IsVertCyl x) ∧ ∀ x, F.B.IsConstOn x → ¬ F.B.IsUnstable x

/-- **The stable connected buildings of genus `g` with `μ` marked points**, of any height and with any numbers of free punctures. -/
structure HasSignature (F : OrderedBuilding H J) (g : ℤ) (μ : ℕ) : Prop where
  stable : F.IsStable
  genus : F.X.genera = {g}
  marked : F.marks.length = μ

/-- **`F_n → F`** in the sense of 7.3: there are maps `φ_n` as in `PubLim` which respect the orders of the marked points and of the free punctures. -/
def LimitOf (F : OrderedBuilding H J) (Fn : ℕ → OrderedBuilding H J) : Prop :=
  ∃ L : PubLim F.B fun n => (Fn n).B, ∀ᶠ n in atTop, (Fn n).marks = F.marks.map (L.φ n) ∧ (Fn n).negs = F.negs.map (L.φ n) ∧ (Fn n).poss = F.poss.map (L.φ n)

end OrderedBuilding

/-! ## 3. The statement -/

/-- **The compactness theorem**, [BEHWZ], Theorem 10.1, for non-degenerate periodic orbits, as a statement: each sequence of stable connected holomorphic buildings of genus `g` with `μ` ordered marked points, ordered free punctures, energy at
most `Λ` and bounded height has a subsequence which converges to a stable connected holomorphic building of genus `g` with `μ` marked points.  The relation to the text is explained at the beginning of the file.
The statement is proved for `2 ≤ n`, `orderedCompactness` in `SFT/Compactness/CompactnessTheorem.lean`. -/
def OrderedCompactness [T2Space Q] [CompactSpace Q] (J : H.CompatibleJ) : Prop :=
  H.IsNondegenerate → ∀ (g : ℤ) (μ : ℕ) (Λ : ℝ) (F : ℕ → OrderedBuilding H J), (∀ n, (F n).HasSignature g μ ∧ (F n).B.EnergyLE Λ) → (∃ N : ℕ, ∀ n, (F n).B.top ≤ N) →
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ F₀ : OrderedBuilding H J, F₀.HasSignature g μ ∧ F₀.LimitOf fun n => F (κ n)

end SFT
