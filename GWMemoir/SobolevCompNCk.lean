import GWMemoir.SobolevCompNC1JC

/-!
# Composition with smooth functions of several variables is `C^∞`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (2), (3)
(pp. 107, 165–169).  For `k ≥ 3`, `δ ≥ 0` and `G : ℝⁿ → ℝ` smooth:

* **`sobCompNCk_contDiff`**: if `G 0 = 0`, then `u ↦ G(u₁, …, uₙ)` is `C^∞` on `(H^{k,δ})ⁿ`.
  The derivative is `h ↦ Σ_l ∂_l G(0) h_l + Σ_l (∂_l G - ∂_l G(0))(u) · h_l`
  (`sobCompNC1_fderiv`): a continuous linear function of the compositions with
  `∂_l G - ∂_l G(0)`, through the product `mulB` of Thm 5.7.  Induction on `m` over all smooth
  `G` at once gives `C^m` for every `m` (`sobCompNCk_contDiff_nat`).
* **`sobCompNCk_shift_contDiff`**: `(c, r) ↦ G(c + r) - G(c)` is `C^∞` on `ℝⁿ × (H^{k,δ})ⁿ`.
  Its derivative `(ĉ, r̂) ↦ Σ_l ĉ_l S_l(c, r) + Σ_l ∂_l G(c) r̂_l + Σ_l S_l(c, r) · r̂_l`
  (`sobCompNC1J_hasStrictFDerivAt`) is a continuous linear function of the blocks
  `S_l(c, r) = ∂_l G(c + r) - ∂_l G(c)` and of the smooth `∂_l G(c)`; the blocks are the
  shifted compositions with `∂_l G`, so the same induction applies
  (`sobCompNCk_shift_contDiff_nat`).
* For fixed `c`, `r ↦ G(c + r) - G(c)` is `C^∞` (`sobCompNCk_compShift_contDiff`).

No hypothesis on `G` beyond smoothness (and `G 0 = 0` for the unshifted map) is used.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory Finset
open Polyfold Polyfold.CylinderSobolev GWMemoir.SobAlg GWMemoir.SobCompN
open GWMemoir.SobAlg.CompC1 (mulB)

noncomputable section

namespace GWMemoir.SobCompNC1

variable {n : ℕ}

/-! ## 1. `u ↦ G(u)` -/

section Comp

variable {δ : ℝ} {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ)

lemma sobCompNCk_natCast_succ (m : ℕ) : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by
  push_cast; rfl

/-- The derivative `u ↦ Σ_l ∂_l G(u) (·)_l`, written through the compositions with
`∂_l G - ∂_l G(0)`. -/
lemma sobCompNCk_dComp_eq {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) :
    sobCompNC1_dComp hk hδ hG = fun u => ∑ l,
      (ContinuousLinearMap.compL ℝ (Fin n → H k hδ) (H k hδ) (H k hδ)).flip
        (ContinuousLinearMap.proj l)
        (sobCompNC1_pd G l 0 • ContinuousLinearMap.id ℝ (H k hδ) +
          mulB hk hδ (sobCompN_compH0 hk hδ (sobCompNC1_contDiff_pdS hG l)
            (sobCompNC1_pdS_zero G l) u)) := rfl

/-- **`u ↦ G(u)` is `C^m` on `(H^{k,δ})ⁿ` for every `m`**, for all smooth `G` with `G 0 = 0`. -/
theorem sobCompNCk_contDiff_nat (m : ℕ) : ∀ {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G)
    (hG0 : G 0 = 0), ContDiff ℝ m (sobCompN_compH0 hk hδ hG hG0) := by
  induction m with
  | zero =>
    intro G hG hG0
    exact contDiff_zero.2 (sobCompN_continuous_compH0 hk hδ hG hG0)
  | succ m ih =>
    intro G hG hG0
    rw [sobCompNCk_natCast_succ, contDiff_succ_iff_fderiv]
    refine ⟨sobCompNC1_differentiable hk hδ hG hG0, by simp, ?_⟩
    rw [sobCompNC1_fderiv, sobCompNCk_dComp_eq]
    refine ContDiff.sum fun l _ => (ContinuousLinearMap.contDiff _).comp ?_
    exact contDiff_const.add ((mulB hk hδ).contDiff.comp
      (ih (sobCompNC1_contDiff_pdS hG l) (sobCompNC1_pdS_zero G l)))

/-- **`u ↦ G(u₁, …, uₙ)` is `C^∞` on `(H^{k,δ})ⁿ`**, `k ≥ 3`, `δ ≥ 0`, for `G : ℝⁿ → ℝ` smooth
with `G 0 = 0`. -/
theorem sobCompNCk_contDiff {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (hG0 : G 0 = 0) :
    ContDiff ℝ ∞ (sobCompN_compH0 hk hδ hG hG0) :=
  contDiff_infty.2 fun m => sobCompNCk_contDiff_nat hk hδ m hG hG0

end Comp

/-! ## 2. `(c, r) ↦ G(c + r) - G(c)` -/

section Shift

variable {δ : ℝ} {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ)

/-- The `r`-partial `h ↦ Σ_l ∂_l G(c + r) h_l`, written through `∂_l G(c)` and the blocks
`S_l(c, r)`. -/
lemma sobCompNCk_Dr_eq {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G)
    (z : (Fin n → ℝ) × (Fin n → H k hδ)) :
    sobCompNC1_dComp hk hδ (sobCompNC1_contDiff_Gc hG z.1) z.2 =
      ∑ l, (ContinuousLinearMap.compL ℝ (Fin n → H k hδ) (H k hδ) (H k hδ)).flip
        (ContinuousLinearMap.proj l) (sobCompNC1_pd G l z.1 • ContinuousLinearMap.id ℝ (H k hδ) +
          mulB hk hδ (sobCompN_compShift hk hδ (sobCompNC1_contDiff_pd hG l) z.1 z.2)) := by
  simp only [sobCompNC1_dComp, sobCompNC1_dCompL, sobCompNC1_pd_Gc, add_zero,
    sobCompNC1_dG1_Gc hk hδ hG]

/-- The `c`-partial `ĉ ↦ Σ_l ĉ_l S_l(c, r)`, written through the blocks. -/
lemma sobCompNCk_Dc_eq {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G)
    (z : (Fin n → ℝ) × (Fin n → H k hδ)) :
    sobCompNC1J_Dc hk hδ hG z.1 z.2 = ∑ l, ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) (H k hδ)
      (ContinuousLinearMap.proj l) (sobCompN_compShift hk hδ (sobCompNC1_contDiff_pd hG l)
        z.1 z.2) := rfl

/-- The joint derivative of `(c, r) ↦ G(c + r) - G(c)`. -/
theorem sobCompNCk_shift_fderiv {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) :
    fderiv ℝ (fun z : (Fin n → ℝ) × (Fin n → H k hδ) => sobCompN_compShift hk hδ hG z.1 z.2) =
      fun z => (sobCompNC1J_Dc hk hδ hG z.1 z.2).comp (ContinuousLinearMap.fst ℝ _ _) +
        (sobCompNC1_dComp hk hδ (sobCompNC1_contDiff_Gc hG z.1) z.2).comp
          (ContinuousLinearMap.snd ℝ _ _) :=
  funext fun z => (sobCompNC1J_hasStrictFDerivAt hk hδ hG z).hasFDerivAt.fderiv

/-- **`(c, r) ↦ G(c + r) - G(c)` is `C^m` on `ℝⁿ × (H^{k,δ})ⁿ` for every `m`**, for all
smooth `G`. -/
theorem sobCompNCk_shift_contDiff_nat (m : ℕ) : ∀ {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G),
    ContDiff ℝ m (fun z : (Fin n → ℝ) × (Fin n → H k hδ) =>
      sobCompN_compShift hk hδ hG z.1 z.2) := by
  induction m with
  | zero =>
    intro G hG
    exact contDiff_zero.2 (sobCompNC1J_contDiff_one hk hδ hG).continuous
  | succ m ih =>
    intro G hG
    rw [sobCompNCk_natCast_succ, contDiff_succ_iff_fderiv]
    refine ⟨(sobCompNC1J_contDiff_one hk hδ hG).differentiable one_ne_zero, by simp, ?_⟩
    rw [sobCompNCk_shift_fderiv]
    have hS : ∀ l, ContDiff ℝ m fun z : (Fin n → ℝ) × (Fin n → H k hδ) =>
        sobCompN_compShift hk hδ (sobCompNC1_contDiff_pd hG l) z.1 z.2 := fun l =>
      ih (sobCompNC1_contDiff_pd hG l)
    have hDc : ContDiff ℝ m fun z : (Fin n → ℝ) × (Fin n → H k hδ) =>
        sobCompNC1J_Dc hk hδ hG z.1 z.2 := by
      simp only [sobCompNCk_Dc_eq]
      exact ContDiff.sum fun l _ => (ContinuousLinearMap.contDiff _).comp (hS l)
    have hDr : ContDiff ℝ m fun z : (Fin n → ℝ) × (Fin n → H k hδ) =>
        sobCompNC1_dComp hk hδ (sobCompNC1_contDiff_Gc hG z.1) z.2 := by
      simp only [sobCompNCk_Dr_eq hk hδ hG]
      refine ContDiff.sum fun l _ => (ContinuousLinearMap.contDiff _).comp ?_
      have hp : ContDiff ℝ m fun z : (Fin n → ℝ) × (Fin n → H k hδ) => sobCompNC1_pd G l z.1 :=
        ((sobCompNC1_contDiff_pd hG l).comp contDiff_fst).of_le (by exact_mod_cast le_top)
      exact (hp.smul contDiff_const).add ((mulB hk hδ).contDiff.comp (hS l))
    exact (hDc.clm_comp contDiff_const).add (hDr.clm_comp contDiff_const)

/-- **`(c, r) ↦ G(c + r) - G(c)` is `C^∞` on `ℝⁿ × (H^{k,δ})ⁿ`**, `k ≥ 3`, `δ ≥ 0`, for
`G : ℝⁿ → ℝ` smooth. -/
theorem sobCompNCk_shift_contDiff {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun z : (Fin n → ℝ) × (Fin n → H k hδ) =>
      sobCompN_compShift hk hδ hG z.1 z.2) :=
  contDiff_infty.2 fun m => sobCompNCk_shift_contDiff_nat hk hδ m hG

/-- **`r ↦ G(c + r) - G(c)` is `C^∞` on `(H^{k,δ})ⁿ`** for each `c ∈ ℝⁿ`. -/
theorem sobCompNCk_compShift_contDiff {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G)
    (c : Fin n → ℝ) : ContDiff ℝ ∞ (sobCompN_compShift hk hδ hG c) := by
  have hi : ContDiff ℝ ∞ fun r : Fin n → H k hδ => (c, r) :=
    (contDiff_const (c := c)).prodMk contDiff_id
  have e : sobCompN_compShift hk hδ hG c = (fun z : (Fin n → ℝ) × (Fin n → H k hδ) =>
      sobCompN_compShift hk hδ hG z.1 z.2) ∘ fun r => (c, r) := funext fun r => rfl
  rw [e]
  exact (sobCompNCk_shift_contDiff hk hδ hG).comp hi

end Shift

/-! ## 3. Witness -/

/-- The product `G(y) = y₀ y₁` on `ℝ²`: smooth, `G 0 = 0`, and `∂_0 G(y) = y₁` is not constant,
so the derivative genuinely involves the compositions with `∂_l G`. -/
def sobCompNCk_wit (y : Fin 2 → ℝ) : ℝ := y 0 * y 1

lemma sobCompNCk_contDiff_wit : ContDiff ℝ ∞ sobCompNCk_wit := by
  unfold sobCompNCk_wit; fun_prop

lemma sobCompNCk_wit_zero : sobCompNCk_wit 0 = 0 := by simp [sobCompNCk_wit]

/-- `u ↦ u₀ u₁` is `C^∞` on `(H^{k,δ})²`. -/
theorem sobCompNCk_contDiff_wit_comp {δ : ℝ} {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ) :
    ContDiff ℝ ∞ (sobCompN_compH0 hk hδ sobCompNCk_contDiff_wit sobCompNCk_wit_zero) :=
  sobCompNCk_contDiff hk hδ sobCompNCk_contDiff_wit sobCompNCk_wit_zero

end GWMemoir.SobCompNC1
