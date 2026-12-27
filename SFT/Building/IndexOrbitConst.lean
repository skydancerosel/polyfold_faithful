import SFT.Building.IndexOrbit
import SFT.Building.BuildingConstants
import SFT.Building.BuildingLinearized

/-!
# The index with the asymptotic constants

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3 and Definitions 18.19 and 18.21.

* `index_add_const`: `(c, x) ↦ T x + K c`, `c` in a space `C` of finite dimension, has the index `ind T + dim C`, on every level.
* `EndFields.index_crFull`: the operator with asymptotic constants.
* **`OrbitData.index_const`**: the linearized operator of `isScFredholm_map`, with the constants `C`: `ind = 2n (1 + #N - g_a - #W.D) - (n + 1) #Γ + dim C + Σ_x ε_x μ(P_x) + 2 c₁`.
* **`OrbitData.index_full`**: with all constants, `ℝ × ℝ` at every puncture, the change of the constant of `a` and the shift along the orbit:
  `ind = 2n (1 + #N - g_a - #W.D) - (n - 1) #Γ + Σ_x ε_x μ(P_x) + 2 c₁`.
* **`Building.index_linearized`**: the same for the linearized operator of a building.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient ConstPert sndSc fstSc)

noncomputable section

namespace SFT

/-- **A summand of finite dimension**: `(c, x) ↦ T x + K c` has the index `ind T + dim C`. -/
theorem index_add_const {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] {E F : ScBanach} {T : ScOperator E F} (hT : IsScFredholm T) (K : ScOperator (ScBanach.const C) F)
    {S : ScOperator ((ScBanach.const C).prod E) F} (hS : ∀ m (c : C) (x : E m), S m (c, x) = T m x + K m c) :
    IsScFredholm S ∧ ∀ m, (S m).IsFredholm ∧ fredholmIndex (S m) = fredholmIndex (T m) + finrank ℝ C := by
  have h0 : ∀ m (x : E m), ScPlus.toScOperator (F := F) (E := E) ⟨fun _ => 0, fun _ _ => map_zero _⟩ m x = 0 := fun m x => map_zero (F.incl m)
  have h : ConstPert (P := Unit) (fun _ => T) ⟨fun _ => 0, fun _ _ => map_zero _⟩ (fun _ => K) (fun _ => S) () := ⟨fun m c => tendsto_const_nhds, fun m c x => by rw [hS, h0, add_zero], fun m => ⟨fun _ => 0, tendsto_const_nhds,
    Eventually.of_forall fun p c x => by rw [hS, h0, add_zero, sub_self, norm_zero, zero_mul]⟩⟩
  exact h.isScFredholm hT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q}

namespace OrbitData

variable (𝒪 : OrbitData W J a u) (h : W.IsSmoothCylMap J.Jtilde a u)
include 𝒪

lemma hasOrbitEnds : HasOrbitEnds W J a u := fun x hx => ⟨_, _, _, _, _, 𝒪.end_ ⟨x, hx⟩⟩

/-- **The index with asymptotic constants**, for all fields `Z`, `C → sections`. -/
theorem index_crFull [Nonempty X.S] [Fintype W.Γ] (hc : ∀ z : X.S, ∃ x ∈ W.Γ, z ∈ connectedComponent x) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    (Z : (mapBundle 𝒜 h).EndFields (mapTerm 𝒜 a u) C) (m : ℕ) :
    (Z.crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m).IsFredholm ∧ fredholmIndex (Z.crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m) =
      2 * n * (1 + X.conn.nodes.ncard - X.conn.arithGenus - W.D.ncard) - (n + 1) * W.Γ.ncard + finrank ℝ C + ∑ x, 𝒪.sgn x * 𝒪.mu x + 2 * 𝒪.chern 𝒜 h hc := by
  obtain ⟨D, hD⟩ := EndSystem.EndBundle.exists_crOp (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ
  have hF := (EndSystem.EndBundle.isScFredholm_cr (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ ((isAsymptotic_mapBundle 𝒜 h 𝒪.hasOrbitEnds).exists_frame (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h)) hD).1
  have h1 := (index_add_const hF (Z.constOp (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ) fun m c x => Z.crFull_eq (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ hD m c x).2 m
  refine ⟨h1.1, h1.2.trans ?_⟩
  rw [(𝒪.index_orbits 𝒜 h hc m hD).2]
  ring

/-- **The index of the linearized operator of a map with ends at periodic orbits**, with a space `C` of constants, `R : C → (ℝ × ℝ)^Γ`. The operator is that of `isScFredholm_map`. -/
theorem index_const [Nonempty X.S] [Fintype W.Γ] (hc : ∀ z : X.S, ∃ x ∈ W.Γ, z ∈ connectedComponent x) (D : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]
    [FiniteDimensional ℝ C] (R : C →ₗ[ℝ] W.Γ → ℝ × ℝ) (m : ℕ) :
    fredholmIndex (((D.fields 𝒜 h).compLin R).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m) =
      2 * n * (1 + X.conn.nodes.ncard - X.conn.arithGenus - W.D.ncard) - (n + 1) * W.Γ.ncard + finrank ℝ C + ∑ x, 𝒪.sgn x * 𝒪.mu x + 2 * 𝒪.chern 𝒜 h hc :=
  (𝒪.index_crFull 𝒜 h hc hℓ _ m).2

/-- **The index with all asymptotic constants.** -/
theorem index_full [Nonempty X.S] [Fintype W.Γ] (hc : ∀ z : X.S, ∃ x ∈ W.Γ, z ∈ connectedComponent x) (D : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    fredholmIndex ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m) =
      2 * n * (1 + X.conn.nodes.ncard - X.conn.arithGenus - W.D.ncard) - (n - 1) * W.Γ.ncard + ∑ x, 𝒪.sgn x * 𝒪.mu x + 2 * 𝒪.chern 𝒜 h hc := by
  rw [(𝒪.index_crFull 𝒜 h hc hℓ _ m).2]
  have e : (finrank ℝ (W.Γ → ℝ × ℝ) : ℤ) = 2 * W.Γ.ncard := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Module.finrank_prod, Module.finrank_self]
    push_cast; rw [smul_eq_mul]; push_cast; ring
  rw [e]; ring

end OrbitData

namespace Building

variable {d : WeightSequence J} {α : Building H 3 (d.δ 0).δ}

/-- **The index of the linearized operator of a building** of all classes, with all constants at the punctures; at an interface pair the constants of both punctures are independent. Every component has a puncture. -/
theorem index_linearized [Nonempty α.dom.S] (hl : ∀ m, α.IsLevel d m) [Fintype (α.ends d).Γ] (𝒪 : OrbitData (α.ends d) J α.data.a α.data.u) (D : PunctChoice (α.ends d) J α.data.a α.data.u)
    (hc : ∀ z : α.dom.S, ∃ x ∈ (α.ends d).Γ, z ∈ connectedComponent x) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    fredholmIndex ((D.fields 𝒜 (isSmoothCylMap hl)).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m) =
      2 * n * (1 + α.dom.conn.nodes.ncard - α.dom.conn.arithGenus - (α.ends d).D.ncard) - (n - 1) * (α.ends d).Γ.ncard + ∑ x, 𝒪.sgn x * 𝒪.mu x + 2 * 𝒪.chern 𝒜 (isSmoothCylMap hl) hc :=
  𝒪.index_full 𝒜 _ hc D hℓ m

/-- The data at the punctures exist for a building of all classes. -/
theorem nonempty_orbitData (hl : ∀ m, α.IsLevel d m) : Nonempty (OrbitData (α.ends d) J α.data.a α.data.u) := OrbitData.exists_of_ends (hasOrbitEnds hl)

end Building

end SFT
