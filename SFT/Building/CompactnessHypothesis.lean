import SFT.Building.BuildingInvariants
import SFT.Building.CRSection
import SFT.Building.LimitFamily

/-!
# Compactness for holomorphic buildings: the statement

F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in Symplectic Field Theory*, Geometry & Topology 7 (2003), 799–888, cited as [BEHWZ]: Theorem 10.1,
with the definitions of Sections 2, 4.4, 4.5, 5.3, 7.1 to 7.3. Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 3.4, last sentence.

This file contains definitions and remarks. The statement `SFTCompactness δ` is proved for `2 ≤ n` in `SFT/Compactness/CompactnessTheorem.lean` (`sftCompactness`).

* **`GeometricLim`**, **`Building.ConvergesTo`**: convergence of buildings as in [BEHWZ], 7.3, along an ultrafilter.
* **`CompactForType δ τ A`**: every sequence of `J̃`-holomorphic buildings of type `τ` and area at most `A` has a subsequence which converges to a `J̃`-holomorphic building of type `τ`.
* **`SFTCompactness δ`**: this for all types of connected buildings. `SFTCompactnessAll δ`: for all types.

Remarks: `BuildingLim.toGeometricLim`, `GlueSeq.convergesTo`: the convergence of glued buildings is stronger; `exists_convergesTo_ellipsoid`: an example in which a floor breaks;
`WeightSequence.isNondegenerate`; `SFTCompactnessAll.connected`; `CompactForType.exists_ultrafilter`.

**How the statement is related to [BEHWZ], Theorem 10.1.** `SFTCompactness δ` follows from compactness with the convergence of [BEHWZ], 4.5 and 7.3, `PubCompactness J`; this is `sftCompactness_of` in
`SFT/Building/PubCompactness.lean`. `PubCompactness J` follows from the statement `OrderedCompactness J`, Theorem 10.1 with ordered marked points and punctures, bounded energy and bounded height
(`SFT/Building/OrderedCompactness.lean`); this is `pubCompactness_of_ordered` in `SFT/Building/PubFromOrdered.lean`, and `sftCompactness_of_ordered` is the composition, for `2 ≤ n`.
`OrderedCompactness J` is proved for `2 ≤ n` in `SFT/Compactness/CompactnessTheorem.lean` (`orderedCompactness`). The points in detail:

* c1. `(Q, λ, ω)` is a closed manifold with a stable Hamiltonian structure and `J` is compatible with `ω` on `ker λ`. This is a symmetric cylindrical `J̃` adjusted to `ω` (2.1, 2.2). All periodic orbits
  are non-degenerate, since there is a weight sequence (`WeightSequence.isNondegenerate`): the Morse case of 2.3.
* c2. In [BEHWZ] the energy `E = E_ω + E_λ` and the height are bounded. Here the periodic orbits at the free punctures are fixed and `∫ u*ω ≤ A`. This bounds `E`, as in Proposition 5.13 there
  (`exists_energyLE_bound`), and also the height (`OrderedCompactness.exists_height_bound`, from `OrderedCompactness J` for height one).
* c3. The marked points and free punctures are ordered there and not ordered here. One orders them for each member of the sequence and forgets the orders in the limit, `OrderedCompactness.exists_pubLim`.
* c4. Connected buildings: in [BEHWZ] the moduli spaces are introduced for connected curves in height one, and the genus, formula (6), is that of a connected surface; the single floors of a building may be
  disconnected. `SFTCompactness` is stated for buildings whose underlying noded surface is connected. For several connected pieces the floors of the limits have to be ordered in common, as in Step 4 of
  10.2; this is `SFTCompactnessAll`.
* c5. For holomorphic maps the stability conditions agree: `BuildingData.isPubBuilding_iff_stab`. An unstable component with `∫ u*ω = 0` is constant or a trivial cylinder.
* c6. The limit is a building of class `(3, δ₀)`, so the ends converge exponentially with the rates `δ₀`, which are below the spectral gap. [BEHWZ], Proposition 5.6, states the convergence in `C^∞(S¹)` without a rate.
  The rate is proved, `BuildingData.isPubBuilding_iff`; it is not part of `OrderedCompactness J`.
* c7. Nodes inside a floor carry no decoration, here and in [BEHWZ]. The decorations used there for the convergence of the domains are forgotten.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {N : ℕ} {H : StableHamiltonian E Q N}

/-! ## 1. Convergence -/

section Lim

open BuildingData

variable {ι : Type} {𝒰 : Ultrafilter ι} {I : Type} [Finite I] {X : I → NodalSurface 0} {𝒟 : ∀ c, SmallDiskStructure (X c)}
  {Z : ι → I → NodalSurface 0}

/-- **Convergence of the maps, `B_n → B`**, along degenerating domains `Φ`, as in [BEHWZ], 7.3.

* `Φ` is the convergence of the domains, CRS1 and CRS2 of 4.5; the third condition CRS3, on the decorations, is `AngleLim`, for the interfaces only.
* `tr`: the marked points and the free punctures of `B_n` correspond to those of `B` and converge to them.
* `g`: the floor `j` of `B` is a part of the floor `g j` of `B_n`. `s`: the shifts `c_n^j` of CHC2. `s_succ`: floors of `B` which are parts of one floor of `B_n` move apart, by the definition of the levels in 10.2, Step 4.
* `a_near`: CHC2, `a_n - s_j(n) → a` on the floor `j`, locally uniformly off the punctures and also across the nodes inside the floor (10.2, Step 3, Case C1 for points).
* `u_near`, `u_punct`: CHC1, `u_n → u` uniformly. Of the convergence near the punctures and on the necks at the interfaces only this is recorded: `u_n` comes close to the periodic orbit.
* `punct_near`: punctures of `B_n` converge to punctures of `B`, with the same sign and the same periodic orbit; the orbits are isolated for bounded periods.
* `glue`: an interface of `B` between parts of one floor of `B_n` is glued in `B_n`.

`BuildingLim` has in addition the convergence of `a_n + ε (T/2π) log |V_n| - s_j(n)` on the necks and at the punctures. That is a statement on the decay of long cylinders of small area and is not contained in
the definition of [BEHWZ], 7.3. -/
structure GeometricLim (Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c) (B : BuildingData H (NodedSurface.sigma X))
    (Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))) where
  /-- the free special points of `B_n` -/
  tr : ∀ n c, (X c).S → (Z n c).S
  free_disc : ∀ c x z, inc X c z ∈ B.free → z ∉ (𝒟 c).cdisk x 1
  tr_inj : ∀ n c, InjOn (tr n c) {z | inc X c z ∈ B.free}
  tr_nodal : ∀ n c z, inc X c z ∈ B.free → tr n c z ∉ General.nodalPts (Z n c)
  tr_lim : ∀ c z, inc X c z ∈ B.free → (Φ c).Lim (fun n => tr n c z) z
  neg_iff : ∀ n c y, inc (Z n) c y ∈ (Bn n).neg ↔ ∃ z, inc X c z ∈ B.neg ∧ tr n c z = y
  mark_iff : ∀ n c y, inc (Z n) c y ∈ (Bn n).mark ↔ ∃ z, inc X c z ∈ B.mark ∧ tr n c z = y
  pos_iff : ∀ n c y, inc (Z n) c y ∈ (Bn n).pos ↔ ∃ z, inc X c z ∈ B.pos ∧ tr n c z = y
  /-- the floor `j` of `B` is a part of the floor `g j` of `B_n` -/
  g : ℕ → ℕ
  g_zero : g 0 = 0
  g_succ : ∀ j < B.top, g (j + 1) = g j ∨ g (j + 1) = g j + 1
  g_top : ∀ᶠ n in 𝒰, (Bn n).top = g B.top
  /-- the level of the floor `j` -/
  s : ℕ → ι → ℝ
  s_succ : ∀ j < B.top, g (j + 1) = g j → Tendsto (fun n => s (j + 1) n - s j n) 𝒰 atTop
  floor_near : ∀ c t x, Near (Φ c) t x → ∀ᶠ n in 𝒰, (Bn n).floor (inc (Z n) c (t n)) = g (B.floor (inc X c x))
  a_near : ∀ c t x, inc X c x ∉ B.punct → Near (Φ c) t x →
    Tendsto (fun n => (Bn n).a (inc (Z n) c (t n)) - s (B.floor (inc X c x)) n) 𝒰 (𝓝 (B.a (inc X c x)))
  u_near : ∀ c t x, inc X c x ∉ B.punct → Near (Φ c) t x →
    Tendsto (fun n => (Bn n).u (inc (Z n) c (t n))) 𝒰 (𝓝 (B.u (inc X c x)))
  punct_near : ∀ c t x, Near (Φ c) t x → (∀ᶠ n in 𝒰, inc (Z n) c (t n) ∈ (Bn n).punct) → inc X c x ∈ B.punct ∧
    (∀ ε, B.IsSign (inc X c x) ε → ∀ᶠ n in 𝒰, (Bn n).IsSign (inc (Z n) c (t n)) ε) ∧
    ∀ᶠ n in 𝒰, (Bn n).orbit (inc (Z n) c (t n)) = B.orbit (inc X c x)
  /-- an interface pair which is not glued separates floors of `B_n` -/
  glue : ∀ c (x : General.nodalPts (X c)), B.IsIface (inc X c x.1) (inc X c (partner x).1) →
    g (B.floor (inc X c x.1) + 1) = g (B.floor (inc X c x.1)) → ∀ᶠ n in 𝒰, (Φ c).c x n ≠ 0
  u_punct : ∀ c x, inc X c x ∈ B.punct → ∀ P : orbits H, B.orbit (inc X c x) = some P → ∀ γ ∈ P.1.reps, ∀ U, IsOpen U → range γ.1 ⊆ U →
    ∀ t, Near (Φ c) t x → (∀ᶠ n in 𝒰, inc (Z n) c (t n) ∉ (Bn n).punct) → ∀ᶠ n in 𝒰, (Bn n).u (inc (Z n) c (t n)) ∈ U

/-- **`BuildingLim` is stronger than `GeometricLim`.** -/
def BuildingLim.toGeometricLim {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {B : BuildingData H (NodedSurface.sigma X)}
    {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))} (L : BuildingLim Φ B Bn) : GeometricLim Φ B Bn where
  tr := L.tr
  free_disc := L.free_disc
  tr_inj := L.tr_inj
  tr_nodal := L.tr_nodal
  tr_lim := L.tr_lim
  neg_iff := L.neg_iff
  mark_iff := L.mark_iff
  pos_iff := L.pos_iff
  g := L.g
  g_zero := L.g_zero
  g_succ := L.g_succ
  g_top := L.g_top
  s := L.s
  s_succ := L.s_succ
  floor_near := L.floor_near
  a_near := L.a_near
  u_near := L.u_near
  punct_near := L.punct_near
  glue := L.glue
  u_punct := L.u_punct

end Lim

namespace Building

variable {ι : Type} {k : ℕ} {δ : OrbitsStar H → ℝ}

/-- **The buildings `α_n` converge to `α`** along the ultrafilter `𝒰`: up to isomorphisms, they are given on disjoint unions of connected noded surfaces `Z_n c`, `X c`, `c ∈ I`, the `Z_n c` degenerate to
`X c`, the maps converge (`GeometricLim`), and the angles at the interfaces are the limits of the directions of the necks, or of the angles of the `α_n` (`AngleLim`). -/
def ConvergesTo (𝒰 : Ultrafilter ι) (α : ι → Building H k δ) (α₀ : Building H k δ) : Prop :=
  ∃ (I : Type) (_ : Finite I) (X : I → NodalSurface 0) (𝒟 : ∀ c, SmallDiskStructure (X c)) (Z : ι → I → NodalSurface 0)
    (Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c) (B : BuildingData H (NodedSurface.sigma X)) (hB : B.IsBuilding k δ)
    (Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))) (hBn : ∀ n, (Bn n).IsBuilding k δ),
    Nonempty (Building.Iso (⟨_, B, hB⟩ : Building H k δ) α₀) ∧ (∀ n, Nonempty (Building.Iso (⟨_, Bn n, hBn n⟩ : Building H k δ) (α n))) ∧
      Nonempty (GeometricLim Φ B Bn) ∧ Nonempty (AngleLim Φ B Bn)

/-- **The area `∫ u*ω`** of the whole building, the `ω`-energy of [BEHWZ], 5.3. -/
def totalArea (α : Building H k δ) : ℝ := α.dom.surfaceIntegral (pullOm H.om α.data.u)

end Building

/-! ## 2. The statement -/

section Hypothesis

variable [T2Space Q] {J : H.CompatibleJ}

/-- **Compactness for the type `τ` and the area `A`**: every sequence of `J̃`-holomorphic stable buildings of type `τ` with `∫ u*ω ≤ A` has a subsequence which converges to a `J̃`-holomorphic stable building
of type `τ` with `∫ u*ω ≤ A`. The type consists of the arithmetic genera of the connected pieces, the number of marked points, and the periodic orbits at the free punctures. -/
def CompactForType (δ : WeightSequence J) (τ : Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H)) (A : ℝ) : Prop :=
  ∀ α : ℕ → Building H 3 (δ.δ 0).δ, (∀ n, (α n).IsHolomorphic ∧ (α n).type = τ ∧ (α n).totalArea ≤ A) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ α₀ : Building H 3 (δ.δ 0).δ, (α₀.IsHolomorphic ∧ α₀.type = τ ∧ α₀.totalArea ≤ A) ∧
      ∀ 𝒰 : Ultrafilter ℕ, ↑𝒰 ≤ (atTop : Filter ℕ) → Building.ConvergesTo 𝒰 (fun n => α (φ n)) α₀

/-- **Compactness in symplectic field theory**, as a statement: for a closed manifold `Q` and non-degenerate periodic orbits, for connected buildings with fixed periodic orbits at the free punctures and
bounded area. It is a consequence of [BEHWZ], Theorem 10.1, in the form `PubCompactness J`, by `sftCompactness_of`: in [BEHWZ], 4.5 and 7.3, the domains are compared by diffeomorphisms, and here by
coordinates in which the necks are `z w = c_n` (`Degeneration`). The other differences are c1 to c7 at the beginning of this file.
The statement is proved for `2 ≤ n`, `sftCompactness` in `SFT/Compactness/CompactnessTheorem.lean`. -/
def SFTCompactness [CompactSpace Q] (δ : WeightSequence J) : Prop :=
  ∀ (τ : Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H)) (A : ℝ), τ.1.card = 1 → CompactForType δ τ A

/-- **Compactness for all buildings**, connected or not. The proof of [BEHWZ], 10.2, treats disconnected surfaces in Step 4; the text of Theorem 10.1 refers to the moduli spaces `M_{g,μ}`, see c4.
The spaces of the holomorphic buildings of all types are compact by `moduliCompact` in `SFT/Compactness/CompactnessTheorem.lean`, for `2 ≤ n`. -/
def SFTCompactnessAll [CompactSpace Q] (δ : WeightSequence J) : Prop :=
  ∀ (τ : Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H)) (A : ℝ), CompactForType δ τ A

/-! ## 3. Remarks -/

theorem SFTCompactnessAll.connected [CompactSpace Q] {δ : WeightSequence J} (h : SFTCompactnessAll δ) : SFTCompactness δ := fun τ A _ => h τ A

/-- The weights exist only if all periodic orbits are non-degenerate, so this need not be a hypothesis of `SFTCompactness`. -/
theorem WeightSequence.isNondegenerate (δ : WeightSequence J) : H.IsNondegenerate := fun P hP =>
  ((δ.δ 0).admissible ⟨P, hP⟩).isNondegenerate hP

/-- The form with one ultrafilter. -/
theorem CompactForType.exists_ultrafilter {δ : WeightSequence J} {τ : Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H)} {A : ℝ} (h : CompactForType δ τ A)
    {α : ℕ → Building H 3 (δ.δ 0).δ} (hα : ∀ n, (α n).IsHolomorphic ∧ (α n).type = τ ∧ (α n).totalArea ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (𝒰 : Ultrafilter ℕ) (α₀ : Building H 3 (δ.δ 0).δ), ↑𝒰 ≤ (atTop : Filter ℕ) ∧ α₀.IsHolomorphic ∧
      Building.ConvergesTo 𝒰 (fun n => α (φ n)) α₀ := by
  obtain ⟨φ, hφ, α₀, h1, h2⟩ := h α hα
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  exact ⟨φ, hφ, 𝒰, α₀, h𝒰, h1.1, h2 𝒰 h𝒰⟩

end Hypothesis

section Glued

open BuildingDisks NodedSurface

variable [T2Space Q] {J : H.CompatibleJ} {δ : WeightSequence J} {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {M : ℕ} {𝔅 : BuildingDisks B} {β : ℝ → ℝ} {L : BaseLoops B M} {ι : Type} {𝒰 : Ultrafilter ι}
  {k₀ : ∀ c, AlmostComplexStructure E2 (Y c).S} {hk₀ : ∀ c, (𝔅.𝒟 c).AgreesOn (k₀ c)}
  {kk : ι → ∀ c, AlmostComplexStructure E2 (Y c).S} {hkk : ∀ n c, (𝔅.𝒟 c).AgreesOn (kk n c)} {x : ι → (GSp δ hB M) 0} {x₀ : (GSp δ hB M) 0}

/-- **Glued buildings converge** in the sense of `Building.ConvergesTo`. -/
theorem GlueSeq.convergesTo (S : GlueSeq β L 𝒰 hk₀ hkk x x₀) (hβ : IsCutoff β) (h₀ : (glueBuilding β 𝔅 L hk₀ x₀).IsBuilding 3 (δ.δ 0).δ)
    (h : ∀ n, (glueBuilding β 𝔅 L (hkk n) (x n)).IsBuilding 3 (δ.δ 0).δ) :
    Building.ConvergesTo 𝒰 (fun n => (⟨_, _, h n⟩ : Building H 3 (δ.δ 0).δ)) ⟨_, _, h₀⟩ := by
  obtain ⟨Φ, Λ, -, -, -, h1, h2⟩ := S.exists_buildingLim hβ
  exact ⟨I, inferInstance, _, _, _, Φ, _, h₀, _, h, ⟨Building.Iso.refl _⟩, fun n => ⟨Building.Iso.refl _⟩, ⟨Λ.toGeometricLim⟩, ⟨S.angleLim Φ h1 h2⟩⟩

end Glued

open Ellipsoid in
/-- **An example of the convergence**: over the ellipsoid `S³` with an irrational parameter there are stable buildings of height one which converge to a stable building of height two. -/
theorem exists_convergesTo_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (α : ℕ → Building (ellSH hb) 3 (δ.δ 0).δ) (α₀ : Building (ellSH hb) 3 (δ.δ 0).δ), (∀ n, (α n).data.top = 0) ∧ α₀.data.top = 1 ∧
      ∀ 𝒰 : Ultrafilter ℕ, ↑𝒰 ≤ (atTop : Filter ℕ) → Building.ConvergesTo 𝒰 α α₀ := by
  obtain ⟨δ, I, hI, Y, B, hB, M, 𝔅, L, x, x₀, hk, h1, -, -, h2, h3, h4⟩ := exists_breaking_ellipsoid hb hirr
  exact ⟨δ, fun n => ⟨_, _, (h2 n).1⟩, ⟨_, _, h3⟩, fun n => (h2 n).2, h4, fun 𝒰 h𝒰 => (h1 𝒰 h𝒰).convergesTo Neck.isCutoff_stdCutoff h3 fun n => (h2 n).1⟩

end SFT
