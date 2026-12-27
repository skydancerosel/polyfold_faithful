import SFT.Hamiltonian.Hamiltonian
import SFT.Invariance.CompletedHat

/-!
# The Hamiltonian in the second completion

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2. The generating series `H` of the rigid curves of `SFT/Hamiltonian/Hamiltonian.lean` lies in the second completion `WHat` of the Weyl algebra (`SFT/Invariance/CompletedHat.lean`), and `H H = 0` holds there. `ħ` is invertible in this algebra.

* **`exists_hamiltonian_mem_hatSub`**: there is a constant `K`, which depends only on `Q`, `λ`, `ω`, `J`, such that `H` satisfies the condition on the supports with `K`, for all weights and all signed weights of rigid curves which live only in classes with holomorphic buildings. For the solutions of a consistent perturbation this condition is `ConsistentPerturbation.maxHeight_ne_zero`.
* **`hamiltonianHat`**: `H` as an odd element of `WHat` with `H H = 0`, from the boundary identity.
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
  [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ}

/-- **The Hamiltonian lies in the second completion**, with a constant `K` which depends only on `J`. -/
theorem exists_hamiltonian_mem_hatSub (J : H.CompatibleJ) : ∃ K : ℝ≥0, ∀ {δ : WeightSequence J} {par : orbits H → ZMod 2} {bp : orbits H → Q} (C : RigidCount δ par bp) (hN : H.IsNondegenerate)
    (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α), (∀ α d, C.σ α d ≠ 0 → maxHeight δ α.inv ≠ 0) → C.hamiltonian hN dec ∈ Weyl.hatSub (vars hN par) K := by
  classical
  obtain ⟨K, hK0, hK⟩ := exists_period_bound J
  refine ⟨⟨K, hK0⟩, fun {δ par bp} C hN dec h => Weyl.Pieces.H_mem_hatSub (C.pieces hN dec) 0 fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hx
  obtain ⟨γ, h3, h4⟩ := maxHeight_ne_zero_iff.1 (h _ _ (right_ne_zero_of_mul h2))
  have h5 := hK δ γ h3
  rw [h4] at h5
  have e1 : (((C.pieces hN dec).N x).map (vars hN par).T).sum = totalPeriod x.1.out.inv.2.1 := by
    change ((goodWord x.1.out (dec _).N).map (vars hN par).T).sum = _
    rw [sumT_goodWord hN par fun y hy => h1 y (Or.inr (((dec _).memN y).1 hy)), ← labels_eq_coe (dec _).nodupN (dec _).memN]; rfl
  have e2 : (((C.pieces hN dec).P x).map (vars hN par).T).sum = totalPeriod x.1.out.inv.2.2 := by
    change ((goodWord x.1.out (dec _).P).map (vars hN par).T).sum = _
    rw [sumT_goodWord hN par fun y hy => h1 y (Or.inl (((dec _).memP y).1 hy)), ← labels_eq_coe (dec _).nodupP (dec _).memP]; rfl
  rw [e1, e2]
  change _ ≤ _ + K * x.1.out.inv.1.1 + 0
  linarith [(abs_le.1 h5).1]

variable {δ : WeightSequence J} {par : orbits H → ZMod 2} {bp : orbits H → Q} (C : RigidCount δ par bp) (hN : H.IsNondegenerate)

/-- **The Hamiltonian as an odd element of the second completion with `H H = 0`.** -/
def hamiltonianHat {K : ℝ≥0} (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (hK : C.hamiltonian hN dec ∈ Weyl.hatSub (vars hN par) K) (hb : BoundaryIdentity hN C) : Weyl.Ham (Weyl.parityHat (vars hN par) K) :=
  Weyl.hamHat ⟨_, hK⟩ (C.isOdd_hamiltonian hN dec) (C.hamiltonian_mul_self hN hb dec)

end SFT.Building.RigidCount
