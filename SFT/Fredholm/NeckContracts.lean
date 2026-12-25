import SFT.Fredholm.ContractionForm
import SFT.Filler.NeckContraction

/-!
# The filled operators of a neck as a piece of the family of a surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.23, 4.25 (nodes); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*,
Definition 3.35, Theorem 11.3 (stated there without proof).

For the data `N`, `Dx`, `Dy` of a neck at a node or at an orbit let `𝐟(v, ·)` be the filled Cauchy–Riemann operator near the pair `h₀`, and `𝓛_v` the operators `linFill`.

* **`fillLvl`**: `𝐟(v, ·)` on the level `m`; `toBase_fillLvl`.
* **`contracts_fillLvl`**: the estimate `Contracts` for `𝐟` and `𝓛_v` on every level, near a parameter `v = 0` with `a(0) = 0`, on the partial quadrant.
* **`strongly_linFill`**: `𝓛_v` is strongly continuous there, on every level.

These are the two assumptions about the necks in `Necks.contraction_form`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT.Fredholm

/-- A family which is sc-continuous on an open set is strongly continuous at every point, also on subsets. -/
theorem strongly_of_famC {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {X Y : ScBanach} {O S : Set P} {T : P → ScOperator X Y} (h : FamC O T) (hO : IsOpen O)
    (hS : S ⊆ O) (v₀ : S) (m : ℕ) : StronglyContAt (fun v : S => T v m) v₀ := fun k => by
  have h3 := ((h m).continuousAt ((hO.prod isOpen_univ).mem_nhds (x := ((v₀ : P), k)) ⟨hS v₀.2, mem_univ _⟩)).tendsto
  have h4 : Continuous fun q : S × X m => ((q.1 : P), q.2) := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact h3.comp (h4.tendsto (v₀, k))

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (N : NeckData P (Option ι) κ) (Dx Dy : CRData P ι) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m))

/-- **`𝓛_v` is strongly continuous on the partial quadrant**, on every level. -/
theorem strongly_linFill (v₀ : ↥(N.D ∩ N.C)) (m : ℕ) : StronglyContAt (fun v : ↥(N.D ∩ N.C) => linFill N Dx Dy hℓ δ h0 hmono hβ hh v m) v₀ :=
  strongly_of_famC (isScFam_linFill N Dx Dy hℓ δ h0 hmono hβ hh 0).famC N.isOpen_D inter_subset_left v₀ m

/-- **The filled operator of the neck on the level `m`**, `k ↦ 𝐟(v, k)`. -/
def fillLvl (m : ℕ) (v : P) (k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) : (pairSc ℓ δ h0.le hmono (Option ι)) m :=
  rhoOp ℓ δ h0.le hmono hβ (N.a v) m (crPair Dx Dy hℓ δ h0 hmono m (v, gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a v) m
    (N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ v m ((hh m).choose + k)))) + N.fillOp hℓ δ h0.le hmono hβ v m ((hh m).choose + k)

/-- It is the filled operator. -/
theorem toBase_fillLvl (hF : ∀ p ∈ N.D ∩ N.C, N.a p ≠ 0 → N.IsoAt hℓ δ h0.le hmono hβ p) (m : ℕ) (v : P) (k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) :
    (pairSc ℓ δ h0.le hmono (Option ι)).toBase m (fillLvl N Dx Dy hℓ δ h0 hmono hβ hh m v k) =
      (N.spliceFiller hℓ δ h0 hmono hβ hF).fill (N.crSec Dx Dy hℓ δ h0 hmono hβ) h₀ (v, (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m k) := by
  have e : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m ((hh m).choose + k) = h₀ + (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m k := by
    rw [map_add, (hh m).choose_spec]
  rw [fillLvl, map_add, ScOperator.toBase_comm, toBase_crPair, ScOperator.toBase_comm, ScOperator.toBase_comm, ScOperator.toBase_comm, e]
  rfl

/-- **The estimate for the filled operator of the neck**, on every level, on the partial quadrant near a parameter `0` with `a(0) = 0`. -/
theorem contracts_fillLvl (hF : ∀ p ∈ N.D ∩ N.C, N.a p ≠ 0 → N.IsoAt hℓ δ h0.le hmono hβ p) (h1 : (0 : P) ∈ N.D ∩ N.C) (ha : N.a 0 = 0) (m : ℕ) :
    Contracts (fun v : ↥(N.D ∩ N.C) => fillLvl N Dx Dy hℓ δ h0 hmono hβ hh m v) (fun v => linFill N Dx Dy hℓ δ h0 hmono hβ hh v m) ⟨0, h1⟩ := by
  intro ε hε
  obtain ⟨r, hr, h2⟩ := fill_contraction N Dx Dy hℓ δ h0 hmono hβ hh hF h1.1 ha m hε
  refine ⟨r, hr, ?_⟩
  have hev : ∀ᶠ v : ↥(N.D ∩ N.C) in 𝓝 ⟨0, h1⟩, ‖v.1‖ < r := (continuous_subtype_val.norm.tendsto _).eventually (gt_mem_nhds (by simpa using hr))
  filter_upwards [hev] with v hv k k' hk hk'
  obtain ⟨e, he, h3⟩ := h2 v.1 hv k k' hk hk'
  have h4 : fillLvl N Dx Dy hℓ δ h0 hmono hβ hh m v k - fillLvl N Dx Dy hℓ δ h0 hmono hβ hh m v k' - linFill N Dx Dy hℓ δ h0 hmono hβ hh v m (k - k') = e := by
    refine (pairSc ℓ δ h0.le hmono (Option ι)).toBase_injective m ?_
    rw [map_sub, map_sub, toBase_fillLvl N Dx Dy hℓ δ h0 hmono hβ hh hF, toBase_fillLvl N Dx Dy hℓ δ h0 hmono hβ hh hF, h3, ScOperator.toBase_comm]
    abel
  rw [h4]; exact he

end SFT.Fredholm
