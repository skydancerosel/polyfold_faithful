import SFT.Marked.EndTheorem

/-!
# The differential of `H(t)` on the algebra without partners of the letters `t_i`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3.

In the Weyl algebra each letter `t_i` has a partner. The partners do not occur in the source: there `t_i` is a variable which commutes, up to signs, with all other letters. The series without the partners form the subring `Weyl.noQ`.

* `Weyl.overGrade_mem_noQ`, **`Weyl.MarkedPieces.D_mem_noQ`**: the grading and the graded commutator `D` with `H(t)` preserve this subring.
* **`Weyl.MarkedPieces.noQD`**: `D` as an additive map of the subring; `noQD_mul`: the graded Leibniz rule; `noQD_noQD`: its square is `0` if the integrals satisfy the identity of the boundary.
* `Weyl.evalZero_noQD`: at `t = 0` it is the graded commutator with `H(0)`.
* **`ConsistentPerturbation.markedDifferential_mem_noQ`**, `ConsistentPerturbation.markedDifferentialNoQ`, **`ConsistentPerturbation.markedDifferentialNoQ_sq`**: this for the Hamiltonian with closed forms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

noncomputable section

namespace SFT

/-! ## 1. In the Weyl algebra -/

namespace Weyl

open Function

variable {O τ : Type*} {V : Vars O} [Finite τ] {odd : τ → Prop} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {X : Type*}

theorem overGrade_mem_noQ {f : (V.withForms τ odd).data.over 𝕜} (hf : f ∈ noQ V odd 𝕜) : overGrade f ∈ noQ V odd 𝕜 :=
  fun m hm => hf m (right_ne_zero_of_mul hm)

theorem overGrade_add (f g : V.data.over 𝕜) : overGrade (f + g) = overGrade f + overGrade g := Subtype.ext (funext fun _ => mul_add _ _ _)

namespace MarkedPieces

variable (S : MarkedPieces V odd 𝕜 X)

/-- **The graded commutator with `H(t)` preserves the series without partners of the letters `t_i`.** -/
theorem D_mem_noQ {f : (V.withForms τ odd).data.over 𝕜} (hf : f ∈ noQ V odd 𝕜) : S.D f ∈ noQ V odd 𝕜 :=
  sub_mem (mul_mem S.H_mem_noQ hf) (mul_mem (overGrade_mem_noQ hf) S.H_mem_noQ)

/-- **The graded commutator with `H(t)`** on the series without partners of the letters `t_i`. -/
def noQD : noQ V odd 𝕜 →+ noQ V odd 𝕜 where
  toFun f := ⟨S.D f.1, S.D_mem_noQ f.2⟩
  map_zero' := Subtype.ext (show S.H * 0 - overGrade 0 * S.H = 0 by
    rw [show overGrade (0 : (V.withForms τ odd).data.over 𝕜) = 0 from Subtype.ext (funext fun _ => mul_zero _), mul_zero, zero_mul, sub_zero])
  map_add' f g := Subtype.ext (show S.H * (f.1 + g.1) - overGrade (f.1 + g.1) * S.H = (S.H * f.1 - overGrade f.1 * S.H) + (S.H * g.1 - overGrade g.1 * S.H) by
    rw [overGrade_add]; noncomm_ring)

theorem coe_noQD (f : noQ V odd 𝕜) : (S.noQD f).1 = S.D f.1 := rfl

/-- **The graded Leibniz rule**: `D(fg) = D(f) g + f' D(g)`, where `f'` is `f` with the signs of the degrees. -/
theorem noQD_mul (f g : noQ V odd 𝕜) : S.noQD (f * g) = S.noQD f * g + ⟨overGrade f.1, overGrade_mem_noQ f.2⟩ * S.noQD g :=
  Subtype.ext (show S.H * (f.1 * g.1) - overGrade (f.1 * g.1) * S.H = (S.H * f.1 - overGrade f.1 * S.H) * g.1 + overGrade f.1 * (S.H * g.1 - overGrade g.1 * S.H) by
    rw [overGrade_mul]; noncomm_ring)

/-- **`D D = 0`** on the series without partners of the letters `t_i`. -/
theorem noQD_noQD (h : S.Boundary) (f : noQ V odd 𝕜) : S.noQD (S.noQD f) = 0 := Subtype.ext (S.D_D h f.1)

/-- **At `t = 0` the differential is the graded commutator with `H(0)`.** -/
theorem evalZero_noQD (f : noQ V odd 𝕜) : evalZero V odd 𝕜 (S.noQD f) =
    evalZero V odd 𝕜 ⟨S.H, S.H_mem_noQ⟩ * evalZero V odd 𝕜 f - evalZero V odd 𝕜 ⟨overGrade f.1, overGrade_mem_noQ f.2⟩ * evalZero V odd 𝕜 ⟨S.H, S.H_mem_noQ⟩ := by
  rw [← map_mul, ← map_mul, ← map_sub]
  rfl

end MarkedPieces

end Weyl

/-! ## 2. For the Hamiltonian with closed forms -/

open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q]
  {δ : WeightSequence J} {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
  (L : Multiset (OrbitsStar H) → List (Good H)) (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (hN : H.IsNondegenerate)
  {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) [Finite τ]

/-- **The differential preserves the series without partners of the letters `t_i`.** The forms need not be closed. -/
theorem markedDifferential_mem_noQ {f : (((vars hN (czParity J)).withForms τ fun i => Odd (d i)).data).over ℝ} (hf : f ∈ Weyl.noQ (vars hN (czParity J)) (fun i => Odd (d i)) ℝ) :
    h.markedDifferential hn hR 𝔉 L hL hN Θ hΘ f ∈ Weyl.noQ (vars hN (czParity J)) (fun i => Odd (d i)) ℝ := (h.markedPieces hn hR 𝔉 L hL hN Θ hΘ).D_mem_noQ hf

/-- **The differential of `H(t)`** on the series in `t_i`, `q_γ`, `p_γ`, `ħ`, without partners of the `t_i`. -/
def markedDifferentialNoQ : Weyl.noQ (vars hN (czParity J)) (fun i => Odd (d i)) ℝ →+ Weyl.noQ (vars hN (czParity J)) (fun i => Odd (d i)) ℝ := (h.markedPieces hn hR 𝔉 L hL hN Θ hΘ).noQD

theorem coe_markedDifferentialNoQ (f : Weyl.noQ (vars hN (czParity J)) (fun i => Odd (d i)) ℝ) :
    (h.markedDifferentialNoQ hn hR 𝔉 L hL hN Θ hΘ f).1 = h.markedDifferential hn hR 𝔉 L hL hN Θ hΘ f.1 := rfl

/-- **`D D = 0`** on the series without partners of the letters `t_i`, for finitely many closed forms. -/
theorem markedDifferentialNoQ_sq (hcl : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) (f : Weyl.noQ (vars hN (czParity J)) (fun i => Odd (d i)) ℝ) :
    h.markedDifferentialNoQ hn hR 𝔉 L hL hN Θ hΘ (h.markedDifferentialNoQ hn hR 𝔉 L hL hN Θ hΘ f) = 0 :=
  (h.markedPieces hn hR 𝔉 L hL hN Θ hΘ).noQD_noQD (h.boundary_markedPieces hn hR 𝔉 L hL hN Θ hΘ hcl) f

end ConsistentPerturbation

end SFT
