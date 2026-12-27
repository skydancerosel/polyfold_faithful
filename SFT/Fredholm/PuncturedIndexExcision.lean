import SFT.Fredholm.IndexFormula

/-!
# The change of the index at one end of a punctured surface

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, Proposition 1.7.1 (the dimension of the moduli spaces); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*
(arXiv 1808.07147), §18.4.

Let `D₁`, `D₃` be Cauchy–Riemann operators on a punctured surface which agree off one end, with the asymptotic loops `S`, `S'` there; let `D₂` be an operator on the cylinder from `S` to `S'`, and `D₀` one from
`S` to `S`. The elements of the four spaces are cut in the end by functions `c`, `s` with `c² + s² = 1` and put together again: `(x, y) ↦ (c x - s y, s x + c y)`. This is a rotation, so it is invertible, and it
commutes with the operators up to the derivatives of `c` and `s`, which are compact terms. Hence `ind D₁ + ind D₂ = ind D₃ + ind D₀`. For four operators on the cylinder this is `index_concat`; here the spaces are arbitrary.

* `Splice`: the eight maps between four Banach spaces, with the relations of the rotation; `Splice.equiv`: the isomorphism `X₁ × X₂ ≃ X₃ × X₀`; `Splice.rot`: an example, the rotation by an angle.
* **`Splice.index_add`**: the relation of the four indices.
* **`Splice.index_change_end`**: `ind D₃ = ind D₁ + μ(Φ_{S' - ε}) - μ(Φ_{S - ε})`, if `D₂`, `D₀` are the operators on the cylinder; `0` may be an eigenvalue of `A_S`, `A_{S'}`.
* `cz_scalar_neg`: the index `-dim_ℂ V` of an end with `S = 0`, on which the sections decay.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg GWMemoir.NegWeight GWMemoir.General

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

/-! ## 1. The rotation of two pairs of spaces -/

/-- **Cutting and exchanging.** `cᵢⱼ : Xᵢ → Xⱼ` is the multiplication by `c`, for `(i, j) = (1, 3), (2, 0)` and back, and `sᵢⱼ` the multiplication by `s`, for `(i, j) = (2, 3), (1, 0)` and back. The relations are
`c² + s² = 1` and `c s = s c`. -/
structure Splice (X₁ X₂ X₃ X₀ : Type*) [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] where
  c₁₃ : X₁ →L[ℝ] X₃
  s₂₃ : X₂ →L[ℝ] X₃
  s₁₀ : X₁ →L[ℝ] X₀
  c₂₀ : X₂ →L[ℝ] X₀
  c₃₁ : X₃ →L[ℝ] X₁
  s₀₁ : X₀ →L[ℝ] X₁
  s₃₂ : X₃ →L[ℝ] X₂
  c₀₂ : X₀ →L[ℝ] X₂
  one₁ : ∀ x, c₃₁ (c₁₃ x) + s₀₁ (s₁₀ x) = x
  one₂ : ∀ y, s₃₂ (s₂₃ y) + c₀₂ (c₂₀ y) = y
  one₃ : ∀ z, c₁₃ (c₃₁ z) + s₂₃ (s₃₂ z) = z
  one₀ : ∀ w, s₁₀ (s₀₁ w) + c₂₀ (c₀₂ w) = w
  comm₂₁ : ∀ y, c₃₁ (s₂₃ y) = s₀₁ (c₂₀ y)
  comm₁₂ : ∀ x, s₃₂ (c₁₃ x) = c₀₂ (s₁₀ x)
  comm₀₃ : ∀ w, c₁₃ (s₀₁ w) = s₂₃ (c₀₂ w)
  comm₃₀ : ∀ z, s₁₀ (c₃₁ z) = c₂₀ (s₃₂ z)

namespace Splice

variable {X₁ X₂ X₃ X₀ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃]
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]

/-- **The isomorphism** `(x, y) ↦ (c x - s y, s x + c y)`. -/
def equiv (R : Splice X₁ X₂ X₃ X₀) : (X₁ × X₂) ≃L[ℝ] (X₃ × X₀) :=
  ContinuousLinearEquiv.equivOfInverse
    ((R.c₁₃.comp (.fst ℝ X₁ X₂) - R.s₂₃.comp (.snd ℝ X₁ X₂)).prod (R.s₁₀.comp (.fst ℝ X₁ X₂) + R.c₂₀.comp (.snd ℝ X₁ X₂)))
    ((R.c₃₁.comp (.fst ℝ X₃ X₀) + R.s₀₁.comp (.snd ℝ X₃ X₀)).prod (R.c₀₂.comp (.snd ℝ X₃ X₀) - R.s₃₂.comp (.fst ℝ X₃ X₀)))
    (fun p => Prod.ext (by
        change R.c₃₁ (R.c₁₃ p.1 - R.s₂₃ p.2) + R.s₀₁ (R.s₁₀ p.1 + R.c₂₀ p.2) = p.1
        rw [map_sub, map_add, R.comm₂₁]
        exact (by abel : _ = R.c₃₁ (R.c₁₃ p.1) + R.s₀₁ (R.s₁₀ p.1)).trans (R.one₁ p.1)) (by
        change R.c₀₂ (R.s₁₀ p.1 + R.c₂₀ p.2) - R.s₃₂ (R.c₁₃ p.1 - R.s₂₃ p.2) = p.2
        rw [map_sub, map_add, R.comm₁₂]
        exact (by abel : _ = R.s₃₂ (R.s₂₃ p.2) + R.c₀₂ (R.c₂₀ p.2)).trans (R.one₂ p.2)))
    (fun p => Prod.ext (by
        change R.c₁₃ (R.c₃₁ p.1 + R.s₀₁ p.2) - R.s₂₃ (R.c₀₂ p.2 - R.s₃₂ p.1) = p.1
        rw [map_sub, map_add, R.comm₀₃]
        exact (by abel : _ = R.c₁₃ (R.c₃₁ p.1) + R.s₂₃ (R.s₃₂ p.1)).trans (R.one₃ p.1)) (by
        change R.s₁₀ (R.c₃₁ p.1 + R.s₀₁ p.2) + R.c₂₀ (R.c₀₂ p.2 - R.s₃₂ p.1) = p.2
        rw [map_sub, map_add, R.comm₃₀]
        exact (by abel : _ = R.s₁₀ (R.s₀₁ p.2) + R.c₂₀ (R.c₀₂ p.2)).trans (R.one₀ p.2)))

theorem equiv_apply (R : Splice X₁ X₂ X₃ X₀) (p : X₁ × X₂) : R.equiv p = (R.c₁₃ p.1 - R.s₂₃ p.2, R.s₁₀ p.1 + R.c₂₀ p.2) := rfl

/-- **An example**: the rotation by the angle `θ`, all spaces equal. -/
def rot (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (θ : ℝ) : Splice X X X X where
  c₁₃ := Real.cos θ • .id ℝ X
  s₂₃ := Real.sin θ • .id ℝ X
  s₁₀ := Real.sin θ • .id ℝ X
  c₂₀ := Real.cos θ • .id ℝ X
  c₃₁ := Real.cos θ • .id ℝ X
  s₀₁ := Real.sin θ • .id ℝ X
  s₃₂ := Real.sin θ • .id ℝ X
  c₀₂ := Real.cos θ • .id ℝ X
  one₁ x := (by module : Real.cos θ • Real.cos θ • x + Real.sin θ • Real.sin θ • x = (Real.cos θ ^ 2 + Real.sin θ ^ 2) • x).trans (by rw [Real.cos_sq_add_sin_sq, one_smul])
  one₂ x := (by module : Real.sin θ • Real.sin θ • x + Real.cos θ • Real.cos θ • x = (Real.cos θ ^ 2 + Real.sin θ ^ 2) • x).trans (by rw [Real.cos_sq_add_sin_sq, one_smul])
  one₃ x := (by module : Real.cos θ • Real.cos θ • x + Real.sin θ • Real.sin θ • x = (Real.cos θ ^ 2 + Real.sin θ ^ 2) • x).trans (by rw [Real.cos_sq_add_sin_sq, one_smul])
  one₀ x := (by module : Real.sin θ • Real.sin θ • x + Real.cos θ • Real.cos θ • x = (Real.cos θ ^ 2 + Real.sin θ ^ 2) • x).trans (by rw [Real.cos_sq_add_sin_sq, one_smul])
  comm₂₁ x := by
    change Real.cos θ • Real.sin θ • x = Real.sin θ • Real.cos θ • x
    exact smul_comm _ _ x
  comm₁₂ x := by
    change Real.sin θ • Real.cos θ • x = Real.cos θ • Real.sin θ • x
    exact smul_comm _ _ x
  comm₀₃ x := by
    change Real.cos θ • Real.sin θ • x = Real.sin θ • Real.cos θ • x
    exact smul_comm _ _ x
  comm₃₀ x := by
    change Real.sin θ • Real.cos θ • x = Real.cos θ • Real.sin θ • x
    exact smul_comm _ _ x

/-! ## 2. The indices -/

variable {Y₁ Y₂ Y₃ Y₀ : Type*} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃]
  [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace X₃] [CompleteSpace X₀] [CompleteSpace Y₁] [CompleteSpace Y₂] [CompleteSpace Y₃] [CompleteSpace Y₀]

/-- **The exchange of an end.** Four Fredholm operators `Tᵢ : Xᵢ → Yᵢ` commute with the four cut-off maps `X₁ × X₂ → X₃ × X₀` up to compact operators. Then `ind T₁ + ind T₂ = ind T₃ + ind T₀`. -/
theorem index_add (R : Splice X₁ X₂ X₃ X₀) (R' : Splice Y₁ Y₂ Y₃ Y₀) {T₁ : X₁ →L[ℝ] Y₁} {T₂ : X₂ →L[ℝ] Y₂} {T₃ : X₃ →L[ℝ] Y₃} {T₀ : X₀ →L[ℝ] Y₀}
    (F₁ : T₁.IsFredholm) (F₂ : T₂.IsFredholm) (F₃ : T₃.IsFredholm) (F₀ : T₀.IsFredholm)
    (k₁₃ : IsCompactOperator (T₃.comp R.c₁₃ - R'.c₁₃.comp T₁)) (k₂₃ : IsCompactOperator (T₃.comp R.s₂₃ - R'.s₂₃.comp T₂))
    (k₁₀ : IsCompactOperator (T₀.comp R.s₁₀ - R'.s₁₀.comp T₁)) (k₂₀ : IsCompactOperator (T₀.comp R.c₂₀ - R'.c₂₀.comp T₂)) :
    fredholmIndex T₁ + fredholmIndex T₂ = fredholmIndex T₃ + fredholmIndex T₀ := by
  set p₁ := ContinuousLinearMap.fst ℝ X₁ X₂
  set p₂ := ContinuousLinearMap.snd ℝ X₁ X₂
  have a1 : IsCompactOperator ((T₃.comp R.c₁₃ - R'.c₁₃.comp T₁).comp p₁ - (T₃.comp R.s₂₃ - R'.s₂₃.comp T₂).comp p₂) := (k₁₃.comp_clm p₁).sub (k₂₃.comp_clm p₂)
  have a2 : IsCompactOperator ((T₀.comp R.s₁₀ - R'.s₁₀.comp T₁).comp p₁ + (T₀.comp R.c₂₀ - R'.c₂₀.comp T₂).comp p₂) := (k₁₀.comp_clm p₁).add (k₂₀.comp_clm p₂)
  have hK : IsCompactOperator (((T₃.comp R.c₁₃ - R'.c₁₃.comp T₁).comp p₁ - (T₃.comp R.s₂₃ - R'.s₂₃.comp T₂).comp p₂).prod
      ((T₀.comp R.s₁₀ - R'.s₁₀.comp T₁).comp p₁ + (T₀.comp R.c₂₀ - R'.c₂₀.comp T₂).comp p₂)) := by
    obtain ⟨C, hC, hC'⟩ := a1
    obtain ⟨C', hD, hD'⟩ := a2
    exact ⟨C ×ˢ C', hC.prod hD, by filter_upwards [hC', hD'] with x h1 h2 using ⟨h1, h2⟩⟩
  rw [← index_prodMap F₁ F₂, ← index_prodMap F₃ F₀]
  refine (index_intertwine R.equiv R'.equiv (isFredholm_prodMap _ _ F₃ F₀) (isFredholm_prodMap _ _ F₁ F₂) hK fun w => ?_).symm
  rw [equiv_apply, equiv_apply]
  refine Prod.ext ?_ ?_
  · change T₃ (R.c₁₃ w.1 - R.s₂₃ w.2) = (R'.c₁₃ (T₁ w.1) - R'.s₂₃ (T₂ w.2)) + ((T₃ (R.c₁₃ w.1) - R'.c₁₃ (T₁ w.1)) - (T₃ (R.s₂₃ w.2) - R'.s₂₃ (T₂ w.2)))
    rw [map_sub]; abel
  · change T₀ (R.s₁₀ w.1 + R.c₂₀ w.2) = (R'.s₁₀ (T₁ w.1) + R'.c₂₀ (T₂ w.2)) + ((T₀ (R.s₁₀ w.1) - R'.s₁₀ (T₁ w.1)) + (T₀ (R.c₂₀ w.2) - R'.c₂₀ (T₂ w.2)))
    rw [map_add]; abel

/-! ## 3. The change of the asymptotic loop -/

universe v

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V}

/-- **The change of the asymptotic loop at one end.** `T₁`, `T₃` are Fredholm operators, for example Cauchy–Riemann operators on a punctured surface with the loops `S`, `S'` at one positive end and equal elsewhere; the others are the
operators `∂_s + J ∂_t + Z` on the cylinder with the ends `S`, `S'` and `S`, `S`, with the weight `e^{δ|s|}`. Then `ind T₃ = ind T₁ + μ(Φ_{S' - ε}) - μ(Φ_{S - ε})`, for `0 < ε < Δ`. -/
theorem index_change_end {S S' : SmLoop V} {Z₂ Z₀ : Fin n → Fin n → ℝ × ℝ → ℝ} (h₂ : HasEnds b S.1 S'.1 Z₂) (h₀ : HasEnds b S.1 S.1 Z₀) {Δ : ℝ} (g₂ : GapEnds J Δ S.1 S'.1)
    (g₀ : GapEnds J Δ S.1 S.1) (ℓ : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < Δ) {ε : ℝ} (hε : 0 < ε) (hε' : ε < Δ)
    (R : Splice X₁ (Fin n → H (ℓ + 1) hδ.le) X₃ (Fin n → H (ℓ + 1) hδ.le)) (R' : Splice Y₁ (Fin n → H ℓ hδ.le) Y₃ (Fin n → H ℓ hδ.le)) {T₁ : X₁ →L[ℝ] Y₁} {T₃ : X₃ →L[ℝ] Y₃}
    (F₁ : T₁.IsFredholm) (F₃ : T₃.IsFredholm) (k₁₃ : IsCompactOperator (T₃.comp R.c₁₃ - R'.c₁₃.comp T₁))
    (k₂₃ : IsCompactOperator (T₃.comp R.s₂₃ - R'.s₂₃.comp (dOp ℓ hδ.le (matJ b J) Z₂ h₂.coef))) (k₁₀ : IsCompactOperator ((dOp ℓ hδ.le (matJ b J) Z₀ h₀.coef).comp R.s₁₀ - R'.s₁₀.comp T₁))
    (k₂₀ : IsCompactOperator ((dOp ℓ hδ.le (matJ b J) Z₀ h₀.coef).comp R.c₂₀ - R'.c₂₀.comp (dOp ℓ hδ.le (matJ b J) Z₂ h₂.coef))) :
    ∃ (a : (S.shift (-ε)).Nd J) (a' : (S'.shift (-ε)).Nd J), fredholmIndex T₃ = fredholmIndex T₁ + ((S'.shift (-ε)).cz a' - (S.shift (-ε)).cz a) := by
  obtain ⟨_, a', e₂⟩ := index_eq_cz_of_gap h₂ g₂ ℓ hδ hδ' hε hε'
  obtain ⟨_, a, e₀⟩ := index_eq_cz_of_gap h₀ g₀ ℓ hδ hδ' hε hε'
  have F₂ := (h₂.fredholm g₂ ℓ ℓ hδ hδ' hδ hδ').1
  have F₀ := (h₀.fredholm g₀ ℓ ℓ hδ hδ' hδ hδ').1
  have key := R.index_add R' F₁ F₂ F₃ F₀ k₁₃ k₂₃ k₁₀ k₂₀
  exact ⟨a, a', by rw [e₂, e₀] at key; linarith⟩

end Splice

/-! ## 4. The contribution of a removable end -/

/-- **An end with `S = 0`**, where the sections decay: for `0 < ε < 2π` the loop `-ε` has the index `-dim_ℂ V`. So a point of a closed surface at which the sections have to vanish counts like an end with this index. -/
theorem cz_scalar_neg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (J : ComplexStr V) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 2 * Real.pi) :
    ∃ hc : ∀ k : ℤ, -ε ≠ k * (2 * Real.pi), SFT.cz (rotArc J (-ε / Real.pi) (scalar_ne hc)) = -(J.cdim : ℤ) := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hf : ⌊-ε / (2 * Real.pi)⌋ = -1 := by
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨by rw [le_div_iff₀ hπ]; linarith, by rw [neg_add_cancel]; exact div_neg_of_neg_of_pos (by linarith) hπ⟩
  have hc : ∀ k : ℤ, -ε ≠ k * (2 * Real.pi) := fun k hk => by
    have h1 : (k : ℝ) < 0 := not_le.1 fun h => by nlinarith
    have h2 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (by exact_mod_cast h1 : k < 0)
    nlinarith
  exact ⟨hc, by rw [cz_scalar J hc, hf]; ring⟩

end SFT.Fredholm
