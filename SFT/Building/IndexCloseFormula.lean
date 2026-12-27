import SFT.Building.IndexClose
import SFT.Building.IndexNormalExample

/-!
# The index formula for the trivial bundle with prescribed loops at the punctures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

`F` is a complex vector space of complex dimension `n`. For the trivial bundle over the punctured surface and loops `S_x` of symmetric maps at the punctures, without eigenvalues of `-J ∂_t - S_x`
between `-w_m(x)` and `0`, there is a term of order zero `A` with these loops, and

  `ind (∂̄ + A) = 2n (1 + #N - g_a - #D) - n #Γ + Σ_x μ(Φ_{S_x - ε})`,

where `N` and `g_a` are the nodal pairs and the arithmetic genus of the connected closed surface `X.conn` and `D` are the nodal pairs with weights. For a connected surface without nodal pairs this is
`n (2 - 2g - #Γ) + Σ_x μ(Φ_{S_x - ε})`.

* **`exists_index_formula`**: this statement.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (SmLoop)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.EndSystem.EndBundle

variable {X : NodedSurface} [Nonempty X.S] {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The index formula for the trivial bundle with prescribed loops at the punctures.** `𝓕` are frames of the trivial bundle at the punctures in which the loop of `∂̄` is `0`; they exist by
`exists_punctureFrames_const`. -/
theorem exists_index_formula [Fintype W.Γ] (𝓕 : (triv W F).PunctureFrames 0) (h0 : ∀ x, (𝓕.Φ x).loop = Mdl.zeroLoop (𝓕.V x)) (S : ∀ x, SmLoop (𝓕.V x)) (hS : 𝓕.Adm S) {N : Set X.S}
    (hN : ∀ x ∈ W.Γ, N ∈ 𝓝 x) :
    ∃ A : X.S → F →L[ℝ] E2 →L[ℝ] F, (triv W F).IsZeroOrder A ∧ (∀ y ∉ N, A y = 0) ∧
      (∀ x k m, P1WiEnd k (W.w m (𝓕.Φ x).x) fun p => zoOf (triv W F) A (𝓕.Φ x).φ (𝓕.Φ x).Λ (𝓕.Φ x).Λ' (X.polar (𝓕.Φ x).φ p) - (S x).1 (p.2 : S¹)) ∧
      ∀ {ℓ : ℕ} {hℓ : 2 ≤ ℓ} (m : ℕ) {D : ScOperator (sec (isMatched_triv W F) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) ((triv W F).sp ℓ hℓ)},
        (∀ m v y, (triv W F).ev hℓ m y (D m v) = (triv W F).cr A (fun z => sev (isMatched_triv W F) (hℓ.trans (Nat.le_succ ℓ)) m z v) y) → ∀ ε, 0 < ε → (∀ x ∈ W.Γ, ε < W.w (m + 1) x) →
        (D m).IsFredholm ∧ fredholmIndex (D m) =
          2 * finrank ℂ F * (1 + X.conn.nodes.ncard - X.conn.arithGenus - W.D.ncard) - finrank ℂ F * W.Γ.ncard + ∑ x, czE (𝓕.Φ x).J₀ (S x) ε := by
  classical
  have hA := isZeroOrder_zero (triv W F)
  have hE := (isAsymptotic_const W (frameMulI F) frameMulI_sq).exists_frame (isMatched_const W _ _) hA
  obtain ⟨A, a1, a2, -, a4, a5⟩ := 𝓕.exists_exchange_all S hS hA hE hN
  refine ⟨A, a1, a2, a4, fun {ℓ hℓ} m D hD ε hε hε' => ?_⟩
  obtain ⟨D₀, hD₀⟩ := exists_crOp (isMatched_triv W F) hA hℓ
  obtain ⟨h1, h2⟩ := a5 (isMatched_triv W F) m hD₀ hD ε hε hε'
  refine ⟨h1, h2.trans ?_⟩
  have h3 : ∀ x : W.Γ, czE (𝓕.Φ x).J₀ (𝓕.Φ x).loop ε = -(finrank ℂ F : ℤ) := fun x => by
    rw [h0, czE_zero _ hε ((hε' x.1 x.2).trans (W.lt _ _))]
    have h4 := (𝓕.Φ x).J₀.finrank_eq
    rw [finrank_const (𝓕.Φ x) (𝓕.mem x), finrank_real_of_complex] at h4
    have h5 : (𝓕.Φ x).J₀.cdim = finrank ℂ F := by omega
    rw [h5]
  have h6 : (finrank ℝ F : ℤ) = 2 * finrank ℂ F := by rw [finrank_real_of_complex]; push_cast; ring
  have h7 : (W.Γ.ncard : ℤ) = Fintype.card W.Γ := by rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  simp only [h3]
  rw [(index_triv hD₀ m).2, h6, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, h7]
  simp only [nsmul_eq_mul]
  ring

end SFT.EndSystem.EndBundle
