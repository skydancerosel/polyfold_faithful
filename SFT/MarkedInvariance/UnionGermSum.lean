import SFT.MarkedInvariance.UnionGermBranch

/-!
# Sums over the branches at a union

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.1, 9.3 and 9.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.3.

* `sum_fibre`: sums over the branches at a union are sums over the pairs of branches at its two parts, if there is one branch of weight `1` at the common sphere.
* **`sum_sets_union`**: the same for the sheets, whose oriented tangent spaces are the oriented kernels of the branches.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Module Polyfold Polyfold.MPolyfold Polyfold.EpGroupoid Polyfold.SBLocalization Polyfold.Linearization15 Polyfold.StrongBundle SFT.Orientation
open scoped NNRat

noncomputable section

universe u

namespace SFT

open Classical in
/-- **Sums over the branches of a fibre product** over one branch of weight `1`. -/
theorem sum_fibre {ℒ : Type*} {𝒦 : Fin 3 → Type*} (l : ℒ →₀ ℚ≥0) (lb : ∀ b, 𝒦 b →₀ ℚ≥0) (κ : ℒ → ∀ b, 𝒦 b) (hκ : ∀ L ∈ l.support, ∀ b, κ L b ∈ (lb b).support)
    (hw : ∀ K : ∀ b, 𝒦 b, (∀ b, K b ∈ (lb b).support) → (∑ L ∈ l.support, if κ L = K then l L else 0) = ∏ b, lb b (K b)) {K₂ : 𝒦 2} (h1 : lb 2 K₂ = 1) (h2 : ∀ K ∈ (lb 2).support, K = K₂) (φ : 𝒦 1 → 𝒦 0 → ℚ) :
    ∑ L ∈ l.support, (l L : ℚ) * φ (κ L 1) (κ L 0) = ∑ K₁ ∈ (lb 1).support, ∑ K₀ ∈ (lb 0).support, (lb 1 K₁ : ℚ) * (lb 0 K₀ : ℚ) * φ K₁ K₀ := by
  let K : 𝒦 0 → 𝒦 1 → ∀ b, 𝒦 b := fun K₀ K₁ => fun | 0 => K₀ | 1 => K₁ | 2 => K₂
  have hK₂ : K₂ ∈ (lb 2).support := Finsupp.mem_support_iff.2 (by rw [h1]; exact one_ne_zero)
  have e1 : ∀ K₁ ∈ (lb 1).support, ∀ K₀ ∈ (lb 0).support, (lb 1 K₁ : ℚ) * (lb 0 K₀ : ℚ) * φ K₁ K₀ = ∑ L ∈ l.support, if κ L 1 = K₁ ∧ κ L 0 = K₀ then (l L : ℚ) * φ (κ L 1) (κ L 0) else 0 := fun K₁ m1 K₀ m0 => by
    have h3 := hw (K K₀ K₁) (fun | 0 => m0 | 1 => m1 | 2 => hK₂)
    rw [Fin.prod_univ_three] at h3
    change _ = lb 0 K₀ * lb 1 K₁ * lb 2 K₂ at h3
    rw [h1, mul_one] at h3
    rw [mul_comm (lb 1 K₁ : ℚ), ← NNRat.cast_mul, ← h3, NNRat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun L hL => ?_
    have h4 : κ L = K K₀ K₁ ↔ κ L 1 = K₁ ∧ κ L 0 = K₀ := by
      constructor
      · intro h; exact ⟨congrFun h 1, congrFun h 0⟩
      · rintro ⟨h5, h6⟩
        funext b
        match b with
        | 0 => exact h6
        | 1 => exact h5
        | 2 => exact h2 _ (hκ L hL 2)
    by_cases h5 : κ L = K K₀ K₁
    · rw [if_pos h5, if_pos (h4.1 h5), (h4.1 h5).1, (h4.1 h5).2]
    · rw [if_neg h5, if_neg fun h => h5 (h4.2 h), NNRat.cast_zero, zero_mul]
  rw [Finset.sum_congr rfl fun K₁ m1 => (Finset.sum_congr rfl fun K₀ m0 => e1 K₁ m1 K₀ m0).trans Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun L hL => ?_
  rw [Finset.sum_eq_single_of_mem _ (hκ L hL 1) fun K₁ _ hne => Finset.sum_eq_zero fun K₀ _ => if_neg fun h => hne h.1.symm,
    Finset.sum_eq_single_of_mem _ (hκ L hL 0) fun K₀ _ hne => if_neg fun h => hne h.2.symm, if_pos ⟨rfl, rfl⟩]

variable {A : SEP.{u}} {f : A.Obj → A.W} {hf : A.B.IsScFredholmSection f} {Λ : A.W → ℚ≥0}

open Classical in
/-- **From the weights of the branches to those of the frames of the sheets**, for a fibre product: `Φᵢ` and `Ψ_z` are sets of frames which depend on the oriented tangent spaces only. -/
theorem sum_sets_union {ι κ κ' X : Type*} [Fintype ι] [Fintype κ] [Fintype κ'] {x : A.X.PObj.Level 1} {xb : Fin 3 → A.X.PObj.Level 1} {N : ι → Set A.Obj} {M₁ : κ → Set A.Obj} {M₀ : κ' → Set A.Obj} {σ : ι → ℚ} {τ₁ : κ → ℚ} {τ₀ : κ' → ℚ}
    {t : ι → A.X.PObj.OrTangent} {t₁ : κ → A.X.PObj.OrTangent} {t₀ : κ' → A.X.PObj.OrTangent} {g : OpAt A x → A.X.PObj.OrTangent} {g₁ : OpAt A (xb 1) → A.X.PObj.OrTangent} {g₀ : OpAt A (xb 0) → A.X.PObj.OrTangent}
    (sN : ∀ F : A.X.PObj.OrTangent → ℚ, (∑ i, if A.X.PObj.levelVal 1 x ∈ N i then σ i * F (t i) else 0) = (linearization f Λ x).sum fun L q => (q : ℚ) * F (g L))
    (sM₁ : ∀ F : A.X.PObj.OrTangent → ℚ, (∑ i, if A.X.PObj.levelVal 1 (xb 1) ∈ M₁ i then τ₁ i * F (t₁ i) else 0) = (linearization f Λ (xb 1)).sum fun L q => (q : ℚ) * F (g₁ L))
    (sM₀ : ∀ F : A.X.PObj.OrTangent → ℚ, (∑ i, if A.X.PObj.levelVal 1 (xb 0) ∈ M₀ i then τ₀ i * F (t₀ i) else 0) = (linearization f Λ (xb 0)).sum fun L q => (q : ℚ) * F (g₀ L))
    (κb : OpAt A x → ∀ b, OpAt A (xb b)) (hκ : ∀ L ∈ (linearization f Λ x).support, ∀ b, κb L b ∈ (linearization f Λ (xb b)).support)
    (hw : ∀ K : ∀ b, OpAt A (xb b), (∀ b, K b ∈ (linearization f Λ (xb b)).support) → (∑ L ∈ (linearization f Λ x).support, if κb L = K then linearization f Λ x L else 0) = ∏ b, linearization f Λ (xb b) (K b))
    {K₂ : OpAt A (xb 2)} (h1 : linearization f Λ (xb 2) K₂ = 1) (h2 : ∀ K ∈ (linearization f Λ (xb 2)).support, K = K₂)
    {Φ : ι → Set X} {Ψ : κ → κ' → Set X} (hΦ : ∀ i j, A.X.PObj.levelVal 1 x ∈ N i → A.X.PObj.levelVal 1 x ∈ N j → t i = t j → Φ i = Φ j)
    (hΨ : ∀ i j i' j', A.X.PObj.levelVal 1 (xb 1) ∈ M₁ i → A.X.PObj.levelVal 1 (xb 1) ∈ M₁ j → t₁ i = t₁ j → A.X.PObj.levelVal 1 (xb 0) ∈ M₀ i' → A.X.PObj.levelVal 1 (xb 0) ∈ M₀ j' → t₀ i' = t₀ j' → Ψ i i' = Ψ j j')
    (hΦΨ : ∀ L ∈ (linearization f Λ x).support, ∀ i j j', A.X.PObj.levelVal 1 x ∈ N i → t i = g L → A.X.PObj.levelVal 1 (xb 1) ∈ M₁ j → t₁ j = g₁ (κb L 1) → A.X.PObj.levelVal 1 (xb 0) ∈ M₀ j' → t₀ j' = g₀ (κb L 0) → Φ i = Ψ j j') (S : Set X) :
    (∑ i, if A.X.PObj.levelVal 1 x ∈ N i ∧ Φ i = S then (σ i : ℝ) else 0) = ∑ z : κ × κ', if (A.X.PObj.levelVal 1 (xb 1) ∈ M₁ z.1 ∧ A.X.PObj.levelVal 1 (xb 0) ∈ M₀ z.2) ∧ Ψ z.1 z.2 = S then (τ₁ z.1 : ℝ) * (τ₀ z.2 : ℝ) else 0 := by
  let φ : A.X.PObj.OrTangent → ℚ := fun a => if {v | ∃ i, A.X.PObj.levelVal 1 x ∈ N i ∧ t i = a ∧ v ∈ Φ i} = S then 1 else 0
  let ψ : A.X.PObj.OrTangent → A.X.PObj.OrTangent → ℚ := fun a b => if {v | ∃ i j, A.X.PObj.levelVal 1 (xb 1) ∈ M₁ i ∧ t₁ i = a ∧ A.X.PObj.levelVal 1 (xb 0) ∈ M₀ j ∧ t₀ j = b ∧ v ∈ Ψ i j} = S then 1 else 0
  have hφ : ∀ i, A.X.PObj.levelVal 1 x ∈ N i → φ (t i) = if Φ i = S then 1 else 0 := fun i hi => by
    simp only [φ]
    rw [show {v | ∃ j, A.X.PObj.levelVal 1 x ∈ N j ∧ t j = t i ∧ v ∈ Φ j} = Φ i from ext fun v => ⟨fun ⟨j, hj, e, hv⟩ => hΦ j i hj hi e ▸ hv, fun hv => ⟨i, hi, rfl, hv⟩⟩]
  have hψ : ∀ i j, A.X.PObj.levelVal 1 (xb 1) ∈ M₁ i → A.X.PObj.levelVal 1 (xb 0) ∈ M₀ j → ψ (t₁ i) (t₀ j) = if Ψ i j = S then 1 else 0 := fun i j hi hj => by
    simp only [ψ]
    rw [show {v | ∃ i' j', A.X.PObj.levelVal 1 (xb 1) ∈ M₁ i' ∧ t₁ i' = t₁ i ∧ A.X.PObj.levelVal 1 (xb 0) ∈ M₀ j' ∧ t₀ j' = t₀ j ∧ v ∈ Ψ i' j'} = Ψ i j from
      ext fun v => ⟨fun ⟨i', j', a1, a2, a3, a4, hv⟩ => hΨ i' i j' j a1 hi a2 a3 hj a4 ▸ hv, fun hv => ⟨i, j, hi, rfl, hj, rfl, hv⟩⟩]
  have key : ∀ L ∈ (linearization f Λ x).support, φ (g L) = ψ (g₁ (κb L 1)) (g₀ (κb L 0)) := fun L hL => by
    obtain ⟨i, hi, e⟩ := exists_sheet_of_sum sN hL
    obtain ⟨j, hj, e₁⟩ := exists_sheet_of_sum sM₁ (hκ L hL 1)
    obtain ⟨j', hj', e₀⟩ := exists_sheet_of_sum sM₀ (hκ L hL 0)
    have h3 := hΦΨ L hL i j j' hi e hj e₁ hj' e₀
    rw [← e, ← e₁, ← e₀, hφ i hi, hψ j j' hj hj', h3]
  have e1 : (∑ i, if A.X.PObj.levelVal 1 x ∈ N i ∧ Φ i = S then σ i else 0) = ∑ L ∈ (linearization f Λ x).support, ((linearization f Λ x L : ℚ≥0) : ℚ) * ψ (g₁ (κb L 1)) (g₀ (κb L 0)) := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((sN φ).trans (Finset.sum_congr rfl fun L hL => congrArg _ (key L hL)))
    by_cases h3 : A.X.PObj.levelVal 1 x ∈ N i
    · rw [if_pos h3, hφ i h3]
      by_cases h4 : Φ i = S <;> simp [h3, h4]
    · rw [if_neg h3, if_neg fun h => h3 h.1]
  have e2 : (∑ z : κ × κ', if (A.X.PObj.levelVal 1 (xb 1) ∈ M₁ z.1 ∧ A.X.PObj.levelVal 1 (xb 0) ∈ M₀ z.2) ∧ Ψ z.1 z.2 = S then τ₁ z.1 * τ₀ z.2 else 0) =
      ∑ K₁ ∈ (linearization f Λ (xb 1)).support, ∑ K₀ ∈ (linearization f Λ (xb 0)).support, ((linearization f Λ (xb 1) K₁ : ℚ≥0) : ℚ) * ((linearization f Λ (xb 0) K₀ : ℚ≥0) : ℚ) * ψ (g₁ K₁) (g₀ K₀) := by
    rw [Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((sM₁ fun a => (linearization f Λ (xb 0)).sum fun K q => (q : ℚ) * ψ a (g₀ K)).trans (Finset.sum_congr rfl fun K₁ _ => ?_))
    · rw [← sM₀ fun b => ψ (t₁ j) b]
      by_cases h3 : A.X.PObj.levelVal 1 (xb 1) ∈ M₁ j
      · rw [if_pos h3, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        by_cases h4 : A.X.PObj.levelVal 1 (xb 0) ∈ M₀ j'
        · rw [if_pos h4, hψ j j' h3 h4]
          by_cases h5 : Ψ j j' = S <;> simp [h3, h4, h5]
        · rw [if_neg h4, mul_zero, if_neg fun h => h4 h.1.2]
      · rw [if_neg h3]
        exact Finset.sum_eq_zero fun k _ => if_neg fun h => h3 h.1.1
    · change _ * Finset.sum _ _ = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun K₀ _ => (mul_assoc _ _ _).symm
  have e3 := sum_fibre (linearization f Λ x) (fun b => linearization f Λ (xb b)) κb hκ hw h1 h2 fun K₁ K₀ => ψ (g₁ K₁) (g₀ K₀)
  have e4 := congrArg (fun t : ℚ => (t : ℝ)) (e1.trans (e3.trans e2.symm))
  simpa only [Rat.cast_sum, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_mul, Rat.cast_zero] using e4

end SFT
