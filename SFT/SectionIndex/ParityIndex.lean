import SFT.SectionIndex.BuildingIndex
import SFT.Hamiltonian.RigidCount
import SFT.Index.Grading

/-!
# The parity of the index

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), Section 1.7 and 1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definition 15.4.

* `czParity J P`: the parity `CZ(P) + n - 3 mod 2` of a periodic orbit as a function on all orbits; `czParity_eq`: it is `orbitParity` for all special coordinates.
* `Building.ptPar_czParity`: the parity of a puncture is `μ + n - 3 mod 2`, for every trivialization.
* **`Building.indNum_parity`**: the number of the index formula is congruent modulo `2` to the sum of the parities of the free punctures.
* **`hasInd_parity`**, `hasInd_one_parity`: the parity of `ind D_α`, in the form of the field `odd` of `RigidCount`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.MPolyfold
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle EndSystem.EndBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. The parity of the orbits -/

open Classical in
variable (J) in
/-- **The parity** `CZ(P) + n - 3 mod 2` of a non-degenerate periodic orbit (Definition 15.4); `0` for the other orbits. -/
def czParity (P : orbits H) : ZMod 2 :=
  if h : ∃ φ : SpecialCoord J (stdCS (n - 1)), φ.IsFor P.1 ∧ P.1.IsNondegenerate H then orbitParity P.2 h.choose_spec.1 h.choose_spec.2 else 0

theorem czParity_eq {P : orbits H} {φ : SpecialCoord J (stdCS (n - 1))} (h1 : φ.IsFor P.1) (h2 : P.1.IsNondegenerate H) : czParity J P = orbitParity P.2 h1 h2 := by
  have h : ∃ φ : SpecialCoord J (stdCS (n - 1)), φ.IsFor P.1 ∧ P.1.IsNondegenerate H := ⟨φ, h1, h2⟩
  rw [czParity, dif_pos h]
  exact orbitParity_eq P.2 h.choose_spec.1 h2 h1

namespace Building

variable {α : Building H 3 (δ.δ 0).δ} {ψ : orbits H → SpecialCoord J (stdCS (n - 1))} {𝒪 : OrbitData (α.ends δ) J α.data.a α.data.u}

/-! ## 2. The parity of a building -/

/-- **The parity of a puncture** is `μ + n - 3 mod 2`. -/
theorem ptPar_czParity {x : α.dom.S} (hx : x ∈ (α.ends δ).Γ) : ptPar (czParity J) α x = ((muF 𝒪 x + n - 3 : ℤ) : ZMod 2) := by
  obtain ⟨P, hP⟩ := α.isBuilding.exists_orbit hx
  have h1 : 𝒪.P ⟨x, hx⟩ = P.1 := orbit_eq 𝒪 ⟨x, hx⟩ hP
  have h2 : (𝒪.ψ ⟨x, hx⟩).IsFor P.1 := h1 ▸ 𝒪.isFor ⟨x, hx⟩
  have h3 : P.1.IsNondegenerate H := h1 ▸ 𝒪.nondeg ⟨x, hx⟩
  have key : ∀ (P₁ P₂ : PeriodicOrbit E Q) (φ : SpecialCoord J (stdCS (n - 1))) (_ : P₁ = P₂) (a1 : IsReebOrbit H P₁) (a2 : IsReebOrbit H P₂) (b1 : φ.IsFor P₁) (b2 : φ.IsFor P₂) (c1 : P₁.IsNondegenerate H) (c2 : P₂.IsNondegenerate H),
      orbitIndex a1 b1 c1 = orbitIndex a2 b2 c2 := by
    rintro P₁ _ φ rfl _ _ _ _ _ _; rfl
  have h4 : muF 𝒪 x = orbitIndex P.2 h2 h3 := by
    rw [muF, dif_pos hx]
    exact key _ _ _ h1 _ _ _ _ _ _
  rw [ptPar, hP, h4]
  exact czParity_eq h2 h3

/-- The sum of the parities over a list of punctures. -/
theorem wpar_eq {L : List α.dom.S} (hL : L.Nodup) {s : Set α.dom.S} (hs : ∀ x, x ∈ L ↔ x ∈ s) (hΓ : s ⊆ (α.ends δ).Γ) :
    Weyl.wpar (ptPar (czParity J) α) L = ((∑ᶠ x ∈ s, muF 𝒪 x + s.ncard * ((n : ℤ) - 3) : ℤ) : ZMod 2) := by
  classical
  have h1 : s = ((L.toFinset : Finset α.dom.S) : Set α.dom.S) := by
    ext x; rw [Finset.mem_coe, List.mem_toFinset, hs]
  have h2 : ∑ᶠ x ∈ s, muF 𝒪 x + s.ncard * ((n : ℤ) - 3) = ∑ x ∈ L.toFinset, (muF 𝒪 x + n - 3) := by
    rw [h1, finsum_mem_coe_finset, ncard_coe_finset, Finset.sum_congr rfl fun x _ => show muF 𝒪 x + n - 3 = muF 𝒪 x + ((n : ℤ) - 3) by ring, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [h2, Int.cast_sum, Weyl.wpar, ← List.sum_toFinset _ hL]
  exact Finset.sum_congr rfl fun x hx => ptPar_czParity (hΓ ((hs x).1 (List.mem_toFinset.1 hx)))

/-- **The number of the index formula modulo `2`** is the sum of the parities of the free punctures. -/
theorem indNum_parity (c : ℤ) {P N : List α.dom.S} (hP : P.Nodup) (hN : N.Nodup) (memP : ∀ x, x ∈ P ↔ x ∈ α.data.pos) (memN : ∀ x, x ∈ N ↔ x ∈ α.data.neg) :
    Weyl.wpar (ptPar (czParity J) α) (P ++ N) = ((α.indNum 𝒪 c : ℤ) : ZMod 2) := by
  have e : α.dom.nodalEuler univ = 2 * (halfEuler (univ : Set α.dom.S) - α.dom.nodes.ncard) := by
    rw [NodedSurface.nodalEuler, inter_univ, ncard_nodalPts_eq]; push_cast; ring
  rw [Weyl.wpar_append, wpar_eq (𝒪 := 𝒪) hP memP fun x hx => Or.inl (Or.inl hx), wpar_eq (𝒪 := 𝒪) hN memN fun x hx => Or.inr (Or.inl hx), ← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub, indNum, e]
  refine ⟨((n : ℤ) - 3) * (halfEuler (univ : Set α.dom.S) - α.dom.nodes.ncard - α.data.pos.ncard - α.data.neg.ncard) - ∑ᶠ x ∈ α.data.neg, muF 𝒪 x + c + α.data.mark.ncard, ?_⟩
  push_cast; ring

end Building

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {α : Building H 3 (δ.δ 0).δ}

/-- **The parity of the index**: `ind D_α` is congruent modulo `2` to the sum of the parities of the periodic orbits at the free punctures. -/
theorem hasInd_parity (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {i : ℤ} (hi : HasInd R α i)
    {bp : orbits H → Q} (d : Deco bp α) : Weyl.wpar (Building.ptPar (czParity J) α) (d.P ++ d.N) = (i : ZMod 2) := by
  have hl := hi.isLevel hF
  obtain ⟨γ, ψ, hψ⟩ := SFT.Glue.exists_trivs J
  obtain ⟨N, φ, ⟨𝒜⟩⟩ := exists_ambient_some J
  obtain ⟨𝒪, h𝒪⟩ := Building.exists_hasTriv hl hψ
  rw [(hasInd_iff hn hR hF hl hψ h𝒪 𝒜).1 hi]
  exact indNum_parity _ d.nodupP d.nodupN d.memP d.memN

/-- The buildings of index one, in the form of `RigidCount.odd`. -/
theorem hasInd_one_parity (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hi : HasInd R α 1)
    {bp : orbits H → Q} (d : Deco bp α) : Weyl.wpar (Building.ptPar (czParity J) α) (d.P ++ d.N) = 1 := (hasInd_parity hn hR hF hi d).trans (by norm_num)

end SFT
