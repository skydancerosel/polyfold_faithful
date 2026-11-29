import GWMemoir.IndexNegLine
import GWMemoir.IndexOkSum
import Polyfold.Chapter6.DirectSumDet

/-!
# Direct sums `O(d₁) ⊕ ⋯ ⊕ O(dₙ)` over the sphere, of any degrees

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101), for
the split bundles `O(d₁) ⊕ ⋯ ⊕ O(dₙ)` over `S²` (`g = 0`, `c₁ = d₁ + ⋯ + dₙ`, `dᵢ ∈ ℤ`): the
index of the direct sum of the Cauchy–Riemann operators is `2n + 2(d₁ + ⋯ + dₙ)`.

By Grothendieck's theorem every holomorphic vector bundle over `S²` is of this form; that theorem
is not part of this file, which treats the direct sums themselves.

* `ineg_prodMap_isScFredholm`: the direct sum of two sc-Fredholm operators is sc-Fredholm, and the
  indices add (Fredholm theory of `GWMemoir`, `Polyfold.isFredholm_prodMap`).
* `lineCR d`: the operator `D_d` of `O(d)`, `d ∈ ℤ`: `GWMemoir.okOp d` for `d ≥ 0` and
  `GWMemoir.negOp (−d)` for `d < 0`; **`lineCR_index`**: sc-Fredholm of index `2 + 2d`.
* `splitCR d ds`: the direct sum `D_d ⊕ D_{d'} ⊕ ⋯` over the list `d :: ds` of degrees;
  **`splitCR_index`**: sc-Fredholm of index `2n + 2(d + Σ ds)`, `n = 1 + length ds`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

section ProdMap

variable {E F E' F' : ScBanach}

/-- **The direct sum of two sc-Fredholm operators is sc-Fredholm, and the indices add.** -/
theorem ineg_prodMap_isScFredholm {S : ScOperator E E'} {T : ScOperator F F'}
    (hS : IsScFredholm S) (hT : IsScFredholm T) :
    IsScFredholm (S.prodMap T) ∧ scIndex (S.prodMap T) = scIndex S + scIndex T := by
  obtain ⟨hS0, hSr⟩ := isScFredholm_iff.1 hS
  obtain ⟨hT0, hTr⟩ := isScFredholm_iff.1 hT
  have hreg : (S.prodMap T).IsRegularizing := by
    intro m e he
    obtain ⟨y, hy⟩ := he
    rw [ScBanach.prod_toBase] at hy
    obtain ⟨a, ha⟩ := hSr m e.1 ⟨y.1, congrArg Prod.fst hy⟩
    obtain ⟨b, hb⟩ := hTr m e.2 ⟨y.2, congrArg Prod.snd hy⟩
    exact ⟨(a, b), by rw [ScBanach.prod_toBase, ha, hb]⟩
  have hF : ((S.prodMap T) 0).IsFredholm := isFredholm_prodMap _ _ hS0 hT0
  refine ⟨isScFredholm_iff.2 ⟨hF, hreg⟩, ?_⟩
  have hk := finrank_ker_prodMap _ _ hS0 hT0
  have hc := finrank_coker_prodMap _ _ hS0 hT0
  unfold scIndex
  change (Module.finrank ℝ (LinearMap.ker (((S 0).prodMap (T 0) : E 0 × F 0 →L[ℝ] E' 0 × F' 0) :
      E 0 × F 0 →ₗ[ℝ] E' 0 × F' 0)) : ℤ) -
    Module.finrank ℝ ((E' 0 × F' 0) ⧸ LinearMap.range (((S 0).prodMap (T 0) :
      E 0 × F 0 →L[ℝ] E' 0 × F' 0) : E 0 × F 0 →ₗ[ℝ] E' 0 × F' 0)) = _
  rw [← hk, ← hc]
  push_cast
  ring

end ProdMap

section Split

variable (A : SectionAtlas (E := C2) sphere3 (fun _ => (0 : C2))) (G : GlueData A) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- A real Cauchy–Riemann operator together with its sc-spaces of sections and of forms. -/
structure SplitCROp where
  /-- The sections. -/
  X : ScBanach
  /-- The `(0,1)`-forms. -/
  Y : ScBanach
  /-- The operator. -/
  T : ScOperator X Y

/-- The direct sum of two operators. -/
def SplitCROp.sum (S S' : SplitCROp) : SplitCROp := ⟨S.X.prod S'.X, S.Y.prod S'.Y, S.T.prodMap S'.T⟩

/-- **The operator `D_d` of `O(d)`, `d ∈ ℤ`**: `D_d = (1 − projK) ∂̄` on `ker projK_d ≅ O(d)` for
`d ≥ 0`, and `D_d = ∂̄` on `im projK_{−d} ≅ O(d)` for `d < 0`. -/
def lineCR (d : ℤ) : SplitCROp :=
  if 0 ≤ d then ⟨_, _, okOp d.toNat A G δ h0 hmono⟩ else ⟨_, _, negOp (-d).toNat A G δ h0 hmono⟩

/-- `D_d` for `d ≥ 0`. -/
lemma lineCR_of_nonneg {d : ℤ} (hd : 0 ≤ d) :
    lineCR A G δ h0 hmono d = ⟨_, _, okOp d.toNat A G δ h0 hmono⟩ := if_pos hd

/-- `D_d` for `d < 0`. -/
lemma lineCR_of_neg {d : ℤ} (hd : ¬ 0 ≤ d) :
    lineCR A G δ h0 hmono d = ⟨_, _, negOp (-d).toNat A G δ h0 hmono⟩ := if_neg hd

/-- **The index on `O(d)` is `2 + 2d`, for every `d ∈ ℤ`** (Memoir Theorem 4.6, p. 101, for the
line bundle `O(d)` over `S²`: `n(2 − 2g) + 2c₁ = 2 + 2d`), `0 < δ₀`. -/
theorem lineCR_index (hδ : 0 < δ 0) (d : ℤ) :
    IsScFredholm (lineCR A G δ h0 hmono d).T ∧ scIndex (lineCR A G δ h0 hmono d).T = 2 + 2 * d := by
  by_cases hd : 0 ≤ d
  · rw [lineCR_of_nonneg A G δ h0 hmono hd]
    obtain ⟨h1, h2, -⟩ := okOp_index d.toNat A G δ h0 hmono hδ
    refine ⟨h1, ?_⟩
    change scIndex (okOp d.toNat A G δ h0 hmono) = _
    rw [h2, Int.toNat_of_nonneg hd]
  · rw [lineCR_of_neg A G δ h0 hmono hd]
    obtain ⟨h1, h2, -⟩ := negOp_index (-d).toNat A G δ h0 hmono hδ
    refine ⟨h1, ?_⟩
    change scIndex (negOp (-d).toNat A G δ h0 hmono) = _
    rw [h2, Int.toNat_of_nonneg (by omega)]
    ring

/-- **The operator of `O(d) ⊕ O(d₁) ⊕ ⋯ ⊕ O(dₗ)`**, for the list `d :: ds` of degrees. -/
def splitCR : ℤ → List ℤ → SplitCROp
  | d, [] => lineCR A G δ h0 hmono d
  | d, d' :: ds => (lineCR A G δ h0 hmono d).sum (splitCR d' ds)

/-- **The index on a split bundle `O(d) ⊕ O(d₁) ⊕ ⋯ ⊕ O(dₗ)` is `2n + 2c₁`** (Memoir Theorem 4.6,
p. 101, for `g = 0`, rank `n = l + 1`, `c₁ = d + d₁ + ⋯ + dₗ`, `dᵢ ∈ ℤ`), `0 < δ₀`: the direct sum
of the operators `D_{dᵢ}` is sc-Fredholm of this index. -/
theorem splitCR_index (hδ : 0 < δ 0) (d : ℤ) (ds : List ℤ) :
    IsScFredholm (splitCR A G δ h0 hmono d ds).T ∧
      scIndex (splitCR A G δ h0 hmono d ds).T =
        2 * ((ds.length : ℤ) + 1) + 2 * (d + ds.sum) := by
  induction ds generalizing d with
  | nil =>
    obtain ⟨h1, h2⟩ := lineCR_index A G δ h0 hmono hδ d
    exact ⟨h1, by rw [splitCR, h2]; simp⟩
  | cons d' ds ih =>
    obtain ⟨h1, h2⟩ := lineCR_index A G δ h0 hmono hδ d
    obtain ⟨h3, h4⟩ := ih d'
    obtain ⟨h5, h6⟩ := ineg_prodMap_isScFredholm h1 h3
    refine ⟨h5, ?_⟩
    change scIndex ((lineCR A G δ h0 hmono d).T.prodMap (splitCR A G δ h0 hmono d' ds).T) = _
    rw [h6, h2, h4]
    simp only [List.length_cons, List.sum_cons]
    push_cast
    ring

/-- **Examples**: `O(−1) ⊕ O(−1)` (index `0`, the normal bundle of a rigid rational curve in a
Calabi–Yau threefold), `O(2) ⊕ O(−2)` (index `4`), and `O(1) ⊕ O(−3) ⊕ O(0)` (index `2`). -/
theorem splitCR_index_examples (hδ : 0 < δ 0) :
    scIndex (splitCR A G δ h0 hmono (-1) [-1]).T = 0 ∧
      scIndex (splitCR A G δ h0 hmono 2 [-2]).T = 4 ∧
      scIndex (splitCR A G δ h0 hmono 1 [-3, 0]).T = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(splitCR_index A G δ h0 hmono hδ _ _).2]; norm_num
  · rw [(splitCR_index A G δ h0 hmono hδ _ _).2]; norm_num
  · rw [(splitCR_index A G δ h0 hmono hδ _ _).2]; norm_num

end Split

/-- **The hypotheses are satisfiable**: there are an atlas and gluing data, and with
`δ_n = n + 1` every split operator is sc-Fredholm of index `2n + 2c₁`. -/
theorem splitCR_index_witness :
    ∃ (A : SectionAtlas (E := C2) sphere3 (fun _ => (0 : C2))) (G : GlueData A),
      ∀ (d : ℤ) (ds : List ℤ),
        IsScFredholm (splitCR A G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
          (fun a b h => by simpa using h) d ds).T ∧
        scIndex (splitCR A G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
          (fun a b h => by simpa using h) d ds).T =
            2 * ((ds.length : ℤ) + 1) + 2 * (d + ds.sum) := by
  obtain ⟨A⟩ := sphere3_sectionAtlas (E := C2) (0 : C2)
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  exact ⟨A, G, fun d ds => splitCR_index A G _ _ _ (by norm_num) d ds⟩

end GWMemoir
