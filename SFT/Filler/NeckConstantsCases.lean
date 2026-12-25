import SFT.Filler.NeckConstants
import SFT.Filler.NeckLocality
import SFT.Filler.OrbitNeckFrame
import SFT.Filler.NodeNeckFrame

/-!
# The operators with the constants at an orbit and at a node

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11, Theorem 11.3, §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4–§4.5.

* **`exists_localPar_orbit_const`**: at a periodic orbit, the uniform local parametrix of `(z, h) ↦ 𝓛_v h + ∂_{R z} 𝐟(v, 0)`.  The parameters are `v = (r, p)`, `p` the pair of the asymptotic constants
  `(c, m)` of the two ends; for `R z = (0, z)` this is the derivative in `(h, c, m)` at fixed `r`.
* **`exists_localPar_node_const`**: the same at a node; if the value `b(p)` at the node is a part of the parameters, `R` can be the inclusion of these directions.
* `exists_tendsto_ell`: the multiplications with `1 - χ(s - σ)`, for which `‖θ (𝓛_v - 𝓛_0)‖ → 0`, at the orbits of an irrational ellipsoid.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Manifold
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.General SFT.Fredholm
open GWMemoir.Neck (IsCutoff glTwist glLength)
open SFT.Orbit (vecE CRData)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

/-- `(z, h) ↦ (0, c h)`. -/
def cutSnd {C X : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup X] [NormedSpace ℝ X] (c : X →L[ℝ] X) : C × X →L[ℝ] C × X :=
  (0 : C × X →L[ℝ] C).prod (c.comp (ContinuousLinearMap.snd ℝ C X))

section Orbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι]
  [T2Space Q] {P : PeriodicOrbit E Q} {γ : S¹ → Q} (c : OrbitChart E γ ι) (hι : Fintype.card ι = finrank ℝ E)
  {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A) {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

include hι in
/-- **The uniform local parametrix at a periodic orbit, with the constants.** -/
theorem exists_localPar_orbit_const (hP : IsReebOrbit H P) (hγ : IsEmbeddedLoop E γ) (hr : (⟨γ, hγ⟩ : EmbeddedLoop E Q) ∈ P.reps) (hE : c.Extends J A) (p₀ : Par4)
    {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ) (hδ : ∀ m, IsAdmissibleWeight J P (δ m) ∧ δ m < 2 * Real.pi)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ} (hβ : IsCutoff β)
    {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)) (R : C →L[ℝ] ℝ × Par4) (m : ℕ) :
    ∃ σ₀ : ℝ, 0 ≤ σ₀ ∧ ∀ σ, σ₀ ≤ σ → ∀ (b : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m)
      (b' : (pairSc ℓ δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m), IsCutOp σ b → IsCutOp σ b' →
      Nonempty (LocalPar (fun v : ↥((c.neck hγ hA (k_ne_zero P) P.T p₀).D ∩ (c.neck hγ hA (k_ne_zero P) P.T p₀).C) =>
        fullFill (c.neck hγ hA (k_ne_zero P) P.T p₀) (c.dataAt hγ hA P.k (contDiff_phX p₀)) (c.dataAt hγ hA P.k (contDiff_phY P.k p₀)) hℓ δ h0 hmono hβ h₀ hh R ⟨v, v.2.1⟩)
        ⟨0, zero_mem_neck c hγ hA (k_ne_zero P) P.T_pos p₀⟩ m (fun _ => cutSnd b) fun _ => b') := by
  obtain ⟨σ₀, a1, a2⟩ := exists_localPar_orbit (J := J) c hι hA hP hγ hr hE p₀ h0 hmono hδ hℓ hβ hh m
  exact ⟨σ₀, a1, fun σ hσ b b' hb hb' => localPar_fullFill _ _ _ hℓ δ h0 hmono hβ h₀ hh R inter_subset_left _ m (a2 σ hσ b b' hb hb').some⟩

end Orbit

section Node

open SFT.Node

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι : Type} [Fintype ι] [DecidableEq ι]
  {J : P × (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hJ : ContDiff ℝ ∞ J) {b : P → ι → ℝ} (hb : ContDiff ℝ ∞ b)
  {O : Set P} (hO : IsOpen O) {a : P → ℂ} (ha : ContDiffOn ℝ ∞ a O) (ha4 : ∀ p ∈ O, ‖a p‖ < 1 / 4)
  {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

/-- **The uniform local parametrix at a node, with the constants.** -/
theorem exists_localPar_node_const (hJ2 : ∀ᶠ x in 𝓝 ((0 : P), b 0), ∀ v, J x (J x v) = -v) (h2 : ∀ m, δ m < 2 * Real.pi)
    {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)) (hO0 : (0 : P) ∈ O) (ha0 : a 0 = 0)
    (R : C →L[ℝ] P) (m : ℕ) :
    ∃ σ₀ : ℝ, 0 ≤ σ₀ ∧ ∀ σ, σ₀ ≤ σ → ∀ (c : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m)
      (c' : (pairSc ℓ δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m), IsCutOp σ c → IsCutOp σ c' →
      Nonempty (LocalPar (fun v : ↥((neck hJ hb hO ha ha4).D ∩ (neck hJ hb hO ha ha4).C) =>
        fullFill (neck hJ hb hO ha ha4) (crData hJ hb) (crData hJ hb) hℓ δ h0 hmono hβ h₀ hh R ⟨v, v.2.1⟩) ⟨0, hO0, mem_univ _⟩ m (fun _ => cutSnd c) fun _ => c') := by
  obtain ⟨σ₀, a1, a2⟩ := exists_localPar_node hJ hb hO ha ha4 hℓ h0 hmono hβ hJ2 h2 hh hO0 ha0 m
  exact ⟨σ₀, a1, fun σ hσ c c' hc hc' => localPar_fullFill _ _ _ hℓ δ h0 hmono hβ h₀ hh R inter_subset_left _ m (a2 σ hσ c c' hc hc').some⟩

end Node

section Example

open SFT.Ellipsoid

/-- **The locality at the orbits `γ₁^k` of an irrational ellipsoid**: for every `σ` there is the multiplication `θ` with `1 - χ(s - σ)`, and `‖θ (𝓛_v - 𝓛_0)‖ → 0`. -/
theorem exists_tendsto_ell {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) (k : ℕ) (hk : 1 ≤ k) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ) (m : ℕ) (σ : ℝ) :
    ∃ (c : OrbitChart R3 (circ b) (Fin 3)) (A : (Fin 3 → ℝ) → SFT.Orbit.Tgt (Fin 3) →L[ℝ] SFT.Orbit.Tgt (Fin 3)) (hA : ContDiff ℝ ∞ A), c.Extends (ellCJ hb) A ∧ ∀ p₀ : Par4,
        let P := circOrb hb k hk
        let hγ := isEmbeddedLoop_circ hb
        let N := c.neck hγ hA (k_ne_zero P) P.T p₀
        ∀ {h₀ : (pairSc 3 δ h0.le hmono (Option (Fin 3))) 0} (hh : ∀ m, h₀ ∈ range ((pairSc 3 δ h0.le hmono (Option (Fin 3))).toBase m)),
          ∃ θ : (pairSc 2 δ h0.le hmono (Option (Fin 3))) m →L[ℝ] (pairSc 2 δ h0.le hmono (Option (Fin 3))) m, IsMulOp (fun _ y => 1 - cutAt 3 (y.1 - σ)) θ ∧
            Tendsto (fun v : ↥(N.D ∩ N.C) => ‖θ.comp
              (linFill N (c.dataAt hγ hA P.k (contDiff_phX p₀)) (c.dataAt hγ hA P.k (contDiff_phY P.k p₀)) le_rfl δ h0 hmono GWMemoir.Neck.isCutoff_stdCutoff hh v m -
                linFill N (c.dataAt hγ hA P.k (contDiff_phX p₀)) (c.dataAt hγ hA P.k (contDiff_phY P.k p₀)) le_rfl δ h0 hmono GWMemoir.Neck.isCutoff_stdCutoff hh 0 m)‖)
              (𝓝 ⟨0, zero_mem_neck c hγ hA (k_ne_zero P) P.T_pos p₀⟩) (𝓝 0) := by
  obtain ⟨c, A, hA, hE, hN⟩ := exists_isCRNeck_ell hb hirr k hk
  refine ⟨c, A, hA, hE, ?_⟩
  intro p₀ P hγ N h₀ hh
  obtain ⟨a, ha⟩ := exists_cutOp 2 (by omega) (h0 := h0.le) (hmono := hmono) (ι := Fin 3) (m := m) σ
  have hθ := isMulOp_one_sub (σ := σ) (c := a) fun _ => ha
  exact ⟨_, hθ, tendsto_mulOp_linFill (hN p₀) le_rfl δ h0 hmono _ hh (s₁ := σ + 4) (fun _ y hy => by rw [cutAt_one (by linarith), sub_self])
    (zero_mem_neck c hγ hA (k_ne_zero P) P.T_pos p₀) (coreGl_zero P.T (p₀ + 0)) hθ⟩

end Example

end SFT.Filler
