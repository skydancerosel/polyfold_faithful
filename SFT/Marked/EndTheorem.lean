import SFT.Marked.ZeroPart
import SFT.Marked.DegreeZeroFaces
import SFT.Marked.FaceIdentity
import SFT.Marked.FaceAssembly
import SFT.Invariance.HamiltonianTheorem

/-!
# The Hamiltonian with closed forms: `H(t) H(t) = 0`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.2, 2.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 16, 18.

Let `Q` be a closed manifold of dimension `2n - 1`, `2 ≤ n`, with a stable Hamiltonian structure whose periodic orbits are non-degenerate, `(𝒰, Λ)` a consistent perturbation of `∂̄_J̃`, and `Θ_i`, `i ∈ τ`, finitely many closed forms on `Q`.

* `ConsistentPerturbation.markedPieces`, **`ConsistentPerturbation.markedHamiltonian`**: the integrals of the forms over the classes of curves, and their series `H(t)`. It lies in the algebra with coefficients in `ℝ` and the parity `CZ + n - 3 mod 2` of the orbits, which does not depend on the frames `𝔉`.
* `HasLocalProducts`: the product formula `LocalProduct` for all classes and all words of positive degree; **`ConsistentPerturbation.hasLocalProducts`**: it holds.
* **`ConsistentPerturbation.faceIdentity_closedForms`**: the identity of the faces for all words.
* **`ConsistentPerturbation.markedHamiltonian_mul_self`**: `H(t) H(t) = 0`; **`ConsistentPerturbation.markedDifferential_sq`**: `D D = 0` for the graded commutator `D` with `H(t)`.
* **`ConsistentPerturbation.evalZero_markedHamiltonian`**: `H(0)` is the image over `ℝ` of the Hamiltonian without marked points of the same perturbation. `markedHamiltonian_ne_zero`: so `H(t) ≠ 0` if this Hamiltonian is not `0`.
* **`exists_markedHamiltonian_mul_self_eq_zero`**: the data exist.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q]

section

variable {δ : WeightSequence J} {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

/-! ## 1. The product formula for all classes -/

/-- **The product formula near the pairs of interior solutions, for all words of positive degree.** For all integrals `I` over the classes and all orientations for the lists of `I`, each connected class `b` with good ends and each word `w` with one letter for each marked point there is one number `e ≠ 0` such that `LocalProduct` holds with `e` at all faces of `b`. -/
def HasLocalProducts (h : ConsistentPerturbation R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hN : H.IsNondegenerate) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
    {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) : Prop :=
  ∀ (I : ClassIntegrals hN 𝔉.orbPar (fun i => Odd (d i)) ℝ) (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 I.L) (b : BClass H), b.IsConn → ∀ (eN : GoodEnds 𝔉.orbPar b.1.2.2.1) (eP : GoodEnds 𝔉.orbPar b.1.2.2.2) (w : List τ), b.1.2.1 = w.length → ∀ hm : 0 < wordDeg d w,
    ∃ e : ℝ, e ≠ 0 ∧ ∀ a a', LocalProduct h Θ hΘ I 𝒪 b eN eP w hm e a a'

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
  (L : Multiset (OrbitsStar H) → List (Good H)) (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (hN : H.IsNondegenerate)
  {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i))

/-- **The product formula holds** for every consistent perturbation and all smooth forms. The number `e` is the sign of the word of the ends of `b`. -/
theorem hasLocalProducts : HasLocalProducts h hn hR hN 𝔉 Θ hΘ := fun I _ _ _ eN eP w _ hm => ⟨_, ConsistentPerturbation.endSign_cast_ne_zero I eN eP, fun a a' => h.localProduct _ eN eP w hm a a'⟩

/-- **The identity of the faces for the integrals of closed forms**, for all words: `faceIdentity_degree_zero` for the words of degree `0`, and the product formula for the others. -/
theorem faceIdentity_closedForms (hcl : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) : (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).FaceIdentity d := by
  obtain ⟨𝒪⟩ := h.nonempty_classOrientations (hn := hn) (hR := hR) 𝔉 L
  exact h.faceIdentity_classIntegrals hL hN 𝒪 Θ hΘ hcl (fun b hb eN eP w hw _ hm => h.hasLocalProducts hn hR 𝔉 hN Θ hΘ (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ) 𝒪 b hb eN eP w hw hm)
    fun _ hb eN eP _ _ _ hw => h.faceIdentity_degree_zero hn hR 𝔉 Θ hΘ L hL hN hcl hb eN eP hw

/-! ## 2. The Hamiltonian `H(t)` -/

/-- **The integrals over the classes as the data of a series**, in the algebra with the parity `czParity J` of the orbits. -/
def markedPieces : Weyl.MarkedPieces (vars hN (czParity J)) (fun i => Odd (d i)) ℝ (BClass H) := ((h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).withPar 𝔉.orbPar_eq).toPieces

variable [Finite τ]

/-- **The Hamiltonian `H(t)` with the closed forms `Θ_i`**: the sum over the classes `x` of connected curves and the numbers `k = (k_i)` of the letters of `± (1/k!) c(x; t^k) q^N p^P t^k ħ^{g-1} T^A`. Here `c(x; w)` is the integral of `ev^*Θ_{i₁} ∧ … ∧ ev^*Θ_{i_r}`, summed over the orders of the marked points, over the solutions of index `deg w` in the class `x` with `r` marked points (`ConsistentPerturbation.coefficient`); the translations are divided out. -/
def markedHamiltonian : (((vars hN (czParity J)).withForms τ fun i => Odd (d i)).data).over ℝ := (h.markedPieces hn hR 𝔉 L hL hN Θ hΘ).H

/-- **The graded commutator with `H(t)`.** -/
def markedDifferential (f : (((vars hN (czParity J)).withForms τ fun i => Odd (d i)).data).over ℝ) : (((vars hN (czParity J)).withForms τ fun i => Odd (d i)).data).over ℝ := (h.markedPieces hn hR 𝔉 L hL hN Θ hΘ).D f

theorem boundary_markedPieces (hcl : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) : (h.markedPieces hn hR 𝔉 L hL hN Θ hΘ).Boundary :=
  (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).withPar_boundary 𝔉.orbPar_eq (formPar_odd d) (h.faceIdentity_closedForms hn hR 𝔉 L hL hN Θ hΘ hcl)

/-- **`H(t) H(t) = 0`** for every consistent perturbation of `∂̄_J̃` and finitely many closed forms `Θ_i`, if `Q` is closed, `2 ≤ n`, and the periodic orbits are non-degenerate.

*What the theorem shows.* The coefficients of `H(t)` are integrals of the forms `ev^*Θ` over the branched solution spaces, with real values. The forms are closed, of any degrees, and there are finitely many. For each class of curves, each word of the forms and each type of the ends the sum of the products of two such integrals over the faces vanishes, with the signs of the orientations.

*What it does not show.*
* `H(t)` may depend on all choices: on `J`, the weight sequence, `R`, the perturbation, the frames `𝔉`, the order `L` of the ends, and on the forms `Θ_i` themselves, not only on their classes in the cohomology. No invariance is stated.
* The coefficients are real, and there are no statements on infinitely many forms.
* `H(t)` may be `0`; see `markedHamiltonian_ne_zero` for a condition. -/
theorem markedHamiltonian_mul_self (hcl : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) : h.markedHamiltonian hn hR 𝔉 L hL hN Θ hΘ * h.markedHamiltonian hn hR 𝔉 L hL hN Θ hΘ = 0 :=
  (h.markedPieces hn hR 𝔉 L hL hN Θ hΘ).H_mul_H (h.boundary_markedPieces hn hR 𝔉 L hL hN Θ hΘ hcl)

/-- **`D D = 0`** for the graded commutator with `H(t)`. -/
theorem markedDifferential_sq (hcl : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) (f : (((vars hN (czParity J)).withForms τ fun i => Odd (d i)).data).over ℝ) :
    h.markedDifferential hn hR 𝔉 L hL hN Θ hΘ (h.markedDifferential hn hR 𝔉 L hL hN Θ hΘ f) = 0 :=
  (h.markedPieces hn hR 𝔉 L hL hN Θ hΘ).D_D (h.boundary_markedPieces hn hR 𝔉 L hL hN Θ hΘ hcl) f

/-! ## 3. `H(0)` -/

theorem markedHamiltonian_mem_noQ : h.markedHamiltonian hn hR 𝔉 L hL hN Θ hΘ ∈ Weyl.noQ (vars hN (czParity J)) (fun i => Odd (d i)) ℝ := (h.markedPieces hn hR 𝔉 L hL hN Θ hΘ).H_mem_noQ

/-- **`H(0)` is the Hamiltonian without marked points** of the same perturbation, with coefficients in `ℝ`, as a whole series. `S` are the signs of the orientations `repOr hn hR 𝔉`, as in `ConsistentPerturbation.exists_countSigns_hamiltonian_mul_self_eq_zero`. The forms need not be closed. -/
theorem evalZero_markedHamiltonian {S : CountSigns R 𝒰 Λ (czParity J) 𝔉.basePoint} (hS : S.sgn = signOf (repOr hn hR 𝔉)) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α) :
    Weyl.evalZero (vars hN (czParity J)) (fun i => Odd (d i)) ℝ ⟨h.markedHamiltonian hn hR 𝔉 L hL hN Θ hΘ, h.markedHamiltonian_mem_noQ hn hR 𝔉 L hL hN Θ hΘ⟩ =
      (vars hN (czParity J)).data.cast ℝ (S.hamiltonian h hn hR (moduliCompact hn δ) hN dec) := by
  refine ((h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).withPar 𝔉.orbPar_eq).evalZero_eq_hamiltonian (S.rigidCount h hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)) dec (fun a hl ha D hD => ?_) fun a ha => ?_
  · exact h.coefficient_nil hn hR 𝔉 Θ hΘ hN hS ⟨hl.conn, by rw [𝔉.orbPar_eq]; exact hl.goodN, by rw [𝔉.orbPar_eq]; exact hl.goodP, hl.eqN, hl.eqP⟩ ha D hD
  · rw [← 𝔉.orbPar_eq]
    exact ⟨(h.exists_solution_of_coefficient hn hR 𝔉 Θ hΘ ha).1.goodN, (h.exists_solution_of_coefficient hn hR 𝔉 Θ hΘ ha).1.goodP⟩

/-- **`H(t) ≠ 0`** if the Hamiltonian without marked points is not `0`. -/
theorem markedHamiltonian_ne_zero {S : CountSigns R 𝒰 Λ (czParity J) 𝔉.basePoint} (hS : S.sgn = signOf (repOr hn hR 𝔉)) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α)
    (h0 : S.hamiltonian h hn hR (moduliCompact hn δ) hN dec ≠ 0) : h.markedHamiltonian hn hR 𝔉 L hL hN Θ hΘ ≠ 0 := fun e => h0 <| by
  have h1 := h.evalZero_markedHamiltonian hn hR 𝔉 L hL hN Θ hΘ hS dec
  have h2 : (⟨h.markedHamiltonian hn hR 𝔉 L hL hN Θ hΘ, h.markedHamiltonian_mem_noQ hn hR 𝔉 L hL hN Θ hΘ⟩ : Weyl.noQ (vars hN (czParity J)) (fun i => Odd (d i)) ℝ) = 0 := Subtype.ext e
  rw [h2, map_zero] at h1
  exact Weyl.ProductData.cast_injective (h1.symm.trans (map_zero _).symm)

end ConsistentPerturbation

end

/-! ## 4. Existence -/

/-- **There are data with `H(t) H(t) = 0`**, for each weight sequence `δ`, if `Q` is closed, `2 ≤ n`, and the periodic orbits are non-degenerate: a representative `R` of `∂̄_J̃`, a consistent perturbation `(𝒰, Λ)`, frames `𝔉`, decorations and signs `S`, one choice for all families of forms. For all finite families of closed forms `Θ_i` on `Q`

* `H(t) H(t) = 0`, and `D D = 0` for the graded commutator `D` with `H(t)`;
* `H(0)` is the image over `ℝ` of the Hamiltonian without marked points of these data, for which `H H = 0`.

The order of the ends is `goodList`. See `ConsistentPerturbation.markedHamiltonian_mul_self` for what is not stated. -/
theorem exists_markedHamiltonian_mul_self_eq_zero.{u} (hn : 2 ≤ n) (hN : H.IsNondegenerate) (δ : WeightSequence J) :
    ∃ (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (h : ConsistentPerturbation R 𝒰 Λ) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α)
      (S : CountSigns R 𝒰 Λ (czParity J) 𝔉.basePoint), S.sgn = signOf (repOr hn hR 𝔉) ∧ S.hamiltonian h hn hR (moduliCompact hn δ) hN dec * S.hamiltonian h hn hR (moduliCompact hn δ) hN dec = 0 ∧
      ∀ (τ : Type u) [Finite τ] (d : τ → ℕ) (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)), (∀ i, ManifoldForm.extDeriv (Θ i) = 0) →
        h.markedHamiltonian hn hR 𝔉 goodList (fun _ => coe_goodList) hN Θ hΘ * h.markedHamiltonian hn hR 𝔉 goodList (fun _ => coe_goodList) hN Θ hΘ = 0 ∧
        (∀ f, h.markedDifferential hn hR 𝔉 goodList (fun _ => coe_goodList) hN Θ hΘ (h.markedDifferential hn hR 𝔉 goodList (fun _ => coe_goodList) hN Θ hΘ f) = 0) ∧
        Weyl.evalZero (vars hN (czParity J)) (fun i => Odd (d i)) ℝ ⟨h.markedHamiltonian hn hR 𝔉 goodList (fun _ => coe_goodList) hN Θ hΘ, h.markedHamiltonian_mem_noQ hn hR 𝔉 goodList (fun _ => coe_goodList) hN Θ hΘ⟩ =
          (vars hN (czParity J)).data.cast ℝ (S.hamiltonian h hn hR (moduliCompact hn δ) hN dec) := by
  obtain ⟨R, hR, 𝒟, 𝔉, h𝒟, ⟨dec⟩⟩ := exists_homologyData hn δ
  have h := h𝒟.consistent hn hR
  obtain ⟨S, hS, hH⟩ := h.exists_countSigns_hamiltonian_mul_self_eq_zero hn hR hN 𝔉 dec
  refine ⟨R, hR, _, _, h, 𝔉, dec, S, hS, hH, fun τ _ d Θ hΘ hcl => ⟨?_, fun f => ?_, ?_⟩⟩
  · exact h.markedHamiltonian_mul_self hn hR 𝔉 _ _ hN Θ hΘ hcl
  · exact h.markedDifferential_sq hn hR 𝔉 _ _ hN Θ hΘ hcl f
  · exact h.evalZero_markedHamiltonian hn hR 𝔉 _ _ hN Θ hΘ hS dec

end SFT
