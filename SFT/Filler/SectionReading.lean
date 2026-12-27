import SFT.Filler.SectionFibreNeck
import SFT.Filler.SectionFixed
import SFT.Building.NodeEstimate

/-!
# The form of the filled section on the necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.7.

This file fixes the form of the filled section over the retract of `SecCoord.exists_bundle_hat` in which the estimates are proved, before the shear at the interface pairs and after a change of the target on the necks.

* `pairSide`: `±Dκ_j(u₀) η(∂_s)` on the two half-cylinders of the pair `j`; `ReadsPair`: these functions are given by an element of the pair space, for `s ≥ s₂`.
* `ReadsIface`: at an interface pair the map `f` is read as the filled operator `fillLvl` of the orbit, at the parameters `(r, c^x, c^y, m, ϑ)` and the element `h_z = κ_z ũ₀ + Dκ_z(E_n + h)` minus the asymptotic cylinder.
* `ReadsNode`: the same at a node of a floor, at the parameters `(a, w)`, `w` the value in the chart.
* `IsReadSection`: `f` is sc-smooth, for `s ≤ R/2 - 1` and off the necks it is the Cauchy–Riemann section at the retracted parameter, and it has the two forms above on the necks.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient OrbitChart k_ne_zero)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (C : SecCoord X 𝒜 h)

/-- **The function `±Dκ_j(u₀) η(∂_s)` on the half-cylinder `b` of the pair `j`**; the first half (`b = false`) is the one at `x`, with the sign `1`; on the second half the function is the value on `∂_{s'}` at `(s', t') = -(s, t)`. -/
def pairSide (j : Pr X.B) (b : Bool) (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (z : ℝ × ℝ) : SFT.Orbit.Tgt (Fin (finrank ℝ E)) :=
  sideSgn (!b) • SFT.idProd (C.Λ.Θ j (emC X.L (X.B.u ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (j, b))) z))))
    (evM 𝒜 h ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (j, b))) z) η ((NodedSurface.sigma X.Y).ds (X.𝓕.𝔅.chart (pairPt (j, b))) ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (j, b))) z)))

/-- **`η` is read at the pair `j` as the element `x` of the pair space**, for `s ≥ s₂`. -/
def ReadsPair (j : Pr X.B) (s₂ : ℝ) (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) {δ' : ℕ → ℝ} {h0 : 0 ≤ δ' 0} {hmono : StrictMono δ'} (x : (pairSc 2 δ' h0 hmono (Option (Fin (finrank ℝ E)))) 0) : Prop :=
  ∀ (hk : 2 ≤ 2 + 0) g, IsRep hk x g → ∀ b (s t : ℝ), s₂ ≤ s → pairSide C j b η (s, t) = g (!b) (s, t)

/-- The reading `h_j` at the pair `j` of the section with the parameters `p`. -/
abbrev readK (j : Pr X.B) (p : (KSrc X 𝒜 h) 0) : El C.Λ (toRN (finrank ℝ E)) j := C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2)

/-- **The form at an interface pair `z`**: `f(p)` is the filled operator at `v = (r, c^x, c^y, m, ϑ)`, applied to the reading of the section. `r = r_m` is the parameter of the interface of `z`; it is the same for all pairs of this interface. -/
def ReadsIface (f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (W : Set ((KSrc X 𝒜 h) 0)) (s₂ : ℝ) (z : IfacePair X.B) : Prop :=
  ∃ (P : orbits H) (γ : EmbeddedLoop E Q) (c : OrbitChart E (γ.1 : S¹ → Q) (Fin (finrank ℝ E))) (A : (Fin (finrank ℝ E) → ℝ) → SFT.Orbit.Tgt (Fin (finrank ℝ E)) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))) (hA : ContDiff ℝ ∞ A),
    X.B.orbit z.1.1 = some P ∧ γ ∈ P.1.reps ∧ X.L.γ z.1.1 = γ.1 ∧ ⇑(C.κ z.1.1) = c.Φ ∧ c.Extends J A ∧
      ∀ p₀ : Par4, ∀ p ∈ W ∩ kquad X 𝒜 h, ∀ v : ℝ × Par4, cenPar p₀ v = (p.1.1 (ifaceIdx X.hB z), (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) p).1) →
        ReadsPair C (.inl z) s₂ (f p) (fillLvl (c.neck γ.2 hA (k_ne_zero P.1) P.1.T p₀) (c.dataAt γ.2 hA P.1.k (contDiff_phX p₀)) (c.dataAt γ.2 hA P.1.k (contDiff_phY P.1.k p₀)) le_rfl (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _) (δ.wt_mono _) X.hβ 0 v
          (unswapSc (finrank ℝ E) _ _ _ 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) p).2))

/-- **The form at a node `e` of a floor**: `f(p)` is the filled operator at `(a_e, w)`, where `w` is the value at the node in the chart, applied to the reading of the section. The value in the `ℝ`-direction does not occur. -/
def ReadsNode (f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (W : Set ((KSrc X 𝒜 h) 0)) (s₂ : ℝ) (e : FloorNode X.B) : Prop :=
  ∃ (A : ℂ × (Fin (finrank ℝ E) → ℝ) → SFT.Orbit.Tgt (Fin (finrank ℝ E)) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))) (hA : ContDiff ℝ ∞ A),
    (∀ᶠ q in 𝓝 (X.B.u (nodeL e)), ∀ a, IsChartJ J (C.κ (nodeL e)) (fun z => A (a, z)) q) ∧ (∀ a z, A (a, z) = A (0, z)) ∧
      ∀ p ∈ W ∩ kquad X 𝒜 h, ReadsPair C (.inr e) s₂ (f p) (fillLvl (nodeVarNeck hA 0) (nodeVarData hA 0) (nodeVarData hA 0) le_rfl (δ.wt none) (δ.wt_pos _) (δ.wt_mono _) X.hβ 0
        (p.1.2.1 e, (toRN (finrank ℝ E)).symm (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from readK C (.inr e) p).1.2) (unswapSc (finrank ℝ E) _ _ _ 0 (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from readK C (.inr e) p).2))

/-- **The conditions on the filled section which are used for the estimates**, on a neighbourhood `W` of the centre in `{r ≥ 0}`. `F = fwd ∘ inclK` is the chart by sections, `kfix` the retraction with fixed parameters, `A(w)` the change of the fibres, `s` the Cauchy–Riemann section. On the necks `f` is read as `fillLvl`.
The filled section itself is read as `Θ_a (fillLvl)`, with an isomorphism `Θ_a` of the target (`IsFilledSection`, `gaugeOp`); so the conditions here are those on the filled section after the change of the target by `Θ_a⁻¹`. -/
structure IsReadSection {C : SecCoord X 𝒜 h} (Fc : FibreChange C) (D : X.CRData) (f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (W : Set ((KSrc X 𝒜 h) 0)) (s₂ : ℝ) : Prop where
  isOpen : IsOpen W
  cen_mem : kcen X 𝒜 h ∈ W
  smooth : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (W ∩ kquad X 𝒜 h) f
  /-- off the middle parts of the necks it is the section at the retracted parameter -/
  eq_core : ∀ p ∈ W ∩ kquad X 𝒜 h, ∀ y ∉ (endSystem δ X.hB).pts, (∀ i b, ∀ z : ℝ × ℝ, y = neckPt X i b z → hatPar (C.fwd (inclK p)).1 i ≠ 0 → z.1 ≤ glLength (hatPar (C.fwd (inclK p)).1 i) / 2 - 1) →
    evM 𝒜 h y (f p) = evM 𝒜 h y (Fc.A (C.fwd (inclK (kfix C p))) (D.s (C.fwd (inclK (kfix C p)))))
  iface : ∀ z, ReadsIface C f W s₂ z
  node : ∀ e, ReadsNode C f W s₂ e

end SFT.Filler
