import SFT.Hamiltonian.HbarHomology
import SFT.Invariance.HamiltonianHat

/-!
# The Hamiltonian over `ħ`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2. The generating series `H` of the rigid curves has the power `ħ^{g-1}` for a curve of the arithmetic genus `g ≥ 0`, so it lies in `ħ⁻¹ W₊`. If `H H = 0`, then `[H, ·]` is a differential of `W₊`, the algebra with the powers `ħ^g`, `g ≥ 0`, only.

* **`Building.RigidCount.hamiltonian_mem_hGe`**: `H ∈ ħ⁻¹ W₊`.
* **`Building.RigidCount.hbarHam`**: `H` as a Hamiltonian over `ħ`; its homology is `(C.hbarHam hN dec hs).hbarHomology`.
* `Building.RigidCount.hbarHam_toHat`: in the second completion the Hamiltonian with `ħ` inverted is `hamiltonianHat`, the one in the theorem on the invariance.

The invariance of `hbarHomology` under a change of the perturbation is not proved.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set
open scoped Manifold ContDiff NNReal
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT.Building.RigidCount

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J} {par : orbits H → ZMod 2} {bp : orbits H → Q} (C : RigidCount δ par bp) (hN : H.IsNondegenerate)

/-- **`H ∈ ħ⁻¹ W₊`**: the Hamiltonian contains only the powers `ħ^h` with `h ≥ -1`, since the genera are not negative. -/
theorem hamiltonian_mem_hGe (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) : C.hamiltonian hN dec ∈ Weyl.W.hGe (vars hN par) (-1) :=
  (C.pieces hN dec).H_mem_hGe fun x _ => Multiset.sum_nonneg x.1.out.genera_nonneg

/-- `ħ H` contains only the powers `ħ^g` with `g ≥ 0`. -/
theorem hbar_mul_hamiltonian_mem (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) : Weyl.W.ħ (vars hN par) * C.hamiltonian hN dec ∈ Weyl.WPos (vars hN par) :=
  Weyl.W.ħ_mul_mem_iff.2 (C.hamiltonian_mem_hGe hN dec)

/-- **The Hamiltonian over `ħ`.** Its differential `[H, ·]` on `W₊` is `HbarHam.D`, and the homology of `(W₊, [H, ·])` is `HbarHam.hbarHomology`. The invariance of this homology is not proved. -/
def hbarHam (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (hs : C.hamiltonian hN dec * C.hamiltonian hN dec = 0) : Weyl.HbarHam (Weyl.hbarPartW (vars hN par)) where
  H := C.hamiltonian hN dec
  odd := C.isOdd_hamiltonian hN dec
  sq := hs
  mem := C.hbar_mul_hamiltonian_mem hN dec

/-- In the second completion, with `ħ` inverted, the Hamiltonian is `hamiltonianHat`. So `HbarHam.toInverted` goes from the homology over `ħ` to the homology in the theorem on the invariance. -/
theorem hbarHam_toHat {K : ℝ≥0} (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (hK : C.hamiltonian hN dec ∈ Weyl.hatSub (vars hN par) K) (hb : BoundaryIdentity hN C) :
    ((C.hbarHam hN dec (C.hamiltonian_mul_self hN hb dec)).toHat hK).toHam = C.hamiltonianHat hN dec hK hb := rfl

end SFT.Building.RigidCount
