import GWMemoir.P1Frm1

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold

/-!
# The form `pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃` on `(S²)³` for arbitrary `2`-forms, and its primitives

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Q = ℙ¹ = S²`, genus `0`, `m = 3`: the integrand is `ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃`.
`GWMemoir.P1Tau` treats `αᵢ` supported in small discs; here the `αᵢ` are any `2`-forms on `S²`.

## What is formalized

* `p1fm_extDeriv_curryLeft`: `d(ι_X det_b) = (div X) det_b` on a finite-dimensional space.
* `p1fmForm α`: the `6`-form on `(S²)³` which on a block frame is `∏ᵢ αᵢ(uᵢ₀, uᵢ₁)`
  (**`p1fm_form_block`**; a `6`-form is determined by one such value, `p1fm_form6_ext`);
  **`p1fm_form_contMDiff`**: it is smooth; **`p1fm_form_alpha`**: for disc data it is the form
  of `p1Tau`.
* `p1fmForm5 i β α`: the `5`-form with a `1`-form `pr_i^*β` in the place of `pr_i^*αᵢ`, smooth by
  `p1fm_form5_contMDiff`.
* **`p1fm_extDeriv_form5`**: `d(… ∧ pr_i^*β ∧ …) = … ∧ pr_i^*dβ ∧ …` (the other factors are closed
  and of even degree, so there is no sign).

## Readings

A `1`-form `β` on `ℝ²` is `ι_X det` for one vector `X = p1fmVec β`, and `pr_i^*β ∧ ⋯` is the
contraction of `det_B` with `ι_i X` times the coefficients of the other factors.
-/

noncomputable section

namespace GWMemoir

/-! ## 1. The divergence formula -/

section Div

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}

/-- `det_b` with the `j`-th basis vector replaced by `x` is the `j`-th coordinate of `x`. -/
lemma p1fm_det_update (b : Basis (Fin n) ℝ F) (j : Fin n) (x : F) :
    b.det (update b j x) = b.repr x j := by
  classical
  have h := b.det.map_update_sum (t := Finset.univ) j (fun i => b.repr x i • b i) b
  rw [b.sum_repr] at h
  rw [h, Finset.sum_eq_single j]
  · rw [AlternatingMap.map_update_smul, update_eq_self, b.det_self, smul_eq_mul, mul_one]
  · intro i _ hij
    rw [AlternatingMap.map_update_smul, b.det.map_update_self b (Ne.symm hij), smul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- **`d(ι_X det_b) = (div X) det_b`** in the coordinates of a basis `b`. -/
theorem p1fm_extDeriv_curryLeft (b : Basis (Fin (n + 1)) ℝ F) {X : F → F} {y : F}
    (hX : DifferentiableAt ℝ X y) :
    extDeriv (fun y => (p1Det b).curryLeft (X y)) y b =
      ∑ j, b.repr (fderiv ℝ X y (b j)) j := by
  have hd : DifferentiableAt ℝ (fun y => (p1Det b).curryLeft (X y)) y :=
    (p1Det b).curryLeft.differentiableAt.comp y hX
  rw [extDeriv_apply hd]
  refine Finset.sum_congr rfl fun j _ => ?_
  set L : F →L[ℝ] ℝ := (ContinuousAlternatingMap.apply ℝ F ℝ (j.removeNth b)).comp (p1Det b).curryLeft
  have h1 : (fun y => ((p1Det b).curryLeft (X y)) (j.removeNth b)) = fun y => L (X y) := rfl
  rw [h1, show fderiv ℝ (fun y => L (X y)) y = L.comp (fderiv ℝ X y) from
    (L.hasFDerivAt.comp y hX.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  set x := fderiv ℝ X y (b j)
  change _ • b.det (Matrix.vecCons x (j.removeNth b)) = _
  have h2 := b.det.map_insertNth j x (j.removeNth b)
  rw [Fin.insertNth_removeNth, p1fm_det_update] at h2
  rw [h2]

lemma p1fm_curryLeft_apply (b : Basis (Fin (n + 1)) ℝ F) (c : ℝ) (x : F) (v : Fin n → F) :
    (c • (p1Det b).curryLeft x) v = c * b.det (Matrix.vecCons x v) := rfl

end Div

/-! ## 2. The plane -/

/-- The vector `X` of `ℝ²` with `det(X, ·) = β`. -/
def p1fmVec (β : E2 [⋀^Fin 1]→L[ℝ] ℝ) : E2 :=
  β (fun _ => p1Basis2 1) • p1Basis2 0 - β (fun _ => p1Basis2 0) • p1Basis2 1

lemma p1fm_one_apply (β : E2 [⋀^Fin 1]→L[ℝ] ℝ) (v : Fin 1 → E2) :
    β v = v 0 0 * β (fun _ => p1Basis2 0) + v 0 1 * β (fun _ => p1Basis2 1) := by
  have hv : v = fun _ => v 0 0 • p1Basis2 0 + v 0 1 • p1Basis2 1 := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    ext a; fin_cases a <;> simp [p1Basis2_apply]
  have h1 : ∀ x : E2, (fun _ : Fin 1 => x) = update (fun _ : Fin 1 => (0 : E2)) 0 x := fun x => by
    funext i; obtain rfl : i = 0 := Subsingleton.elim _ _; simp
  conv_lhs => rw [hv, h1, β.map_update_add, β.map_update_smul, β.map_update_smul, ← h1, ← h1]
  simp only [smul_eq_mul]

/-- **`ι_X det = β`** for `X = p1fmVec β`. -/
theorem p1fm_curryLeft_vec (β : E2 [⋀^Fin 1]→L[ℝ] ℝ) :
    (p1Det p1Basis2).curryLeft (p1fmVec β) = β := by
  ext v
  change p1Basis2.det (Matrix.vecCons (p1fmVec β) v) = _
  rw [p1Basis2_det_apply, p1fm_one_apply β v]
  simp only [p1fmVec, Matrix.cons_val_zero, Matrix.cons_val_one, p1Basis2_apply]
  simp
  ring

/-- **The change of `p1fmVec` under a linear map**: `A X' = det A · X`, for `X'` the vector of the
pull-back of `β` by `A`. -/
theorem p1fm_vec_comp (β : E2 [⋀^Fin 1]→L[ℝ] ℝ) (A : E2 →L[ℝ] E2) :
    A (p1fmVec (β.compContinuousLinearMap A)) = A.det • p1fmVec β := by
  have hdet : A.det = A (p1Basis2 0) 0 * A (p1Basis2 1) 1 - A (p1Basis2 1) 0 * A (p1Basis2 0) 1 := by
    have h := alternatingMap_comp_eq_det_mul p1Basis2 (p1Det p1Basis2) A p1Basis2
    rw [p1Det_apply, p1Det_apply, p1Basis2.det_self, mul_one, p1Basis2_det_apply] at h
    exact h.symm
  have h0 : ∀ v : E2, (β.compContinuousLinearMap A) (fun _ => v) = β (fun _ => A v) := fun _ => rfl
  rw [p1fmVec, h0, h0, p1fm_one_apply β, p1fm_one_apply β (fun _ => A (p1Basis2 0)), hdet, p1fmVec]
  simp only [map_sub, map_smul]
  ext a
  fin_cases a <;> simp [p1Basis2_apply] <;> ring

/-! ## 3. The forms on `(S²)³` -/

/-- The coefficient `α_w(e₀, e₁)` of a `2`-form on `S²` in the chart at `w`. -/
def p1fmCo (α : ManifoldForm 𝓘(ℝ, E2) S2 2) (w : S2) : ℝ :=
  (show E2 [⋀^Fin 2]→L[ℝ] ℝ from α w) p1Basis2

/-- `α_w = α_w(e₀, e₁) · det`. -/
lemma p1fm_eq_co_det (f : E2 [⋀^Fin 2]→L[ℝ] ℝ) : f = f p1Basis2 • p1Det p1Basis2 := by
  ext v
  have h := congrArg (fun g => g v) (f.toAlternatingMap.eq_smul_basis_det p1Basis2)
  exact h

/-- **The form `pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃` on `(S²)³`** (`p1fm_form_block`). -/
def p1fmForm (α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2) :
    ManifoldForm (powModel E2 3) (Fin 3 → S2) 6 :=
  fun w => ((∏ i, p1fmCo (α i) (w i)) • p1Det p1Basis : (Fin 3 → E2) [⋀^Fin 6]→L[ℝ] ℝ)

/-- **`(pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃)(ι₀u₀₀, ι₀u₀₁, ι₁u₁₀, ι₁u₁₁, ι₂u₂₀, ι₂u₂₁) = ∏ᵢ αᵢ(uᵢ₀, uᵢ₁)`.** -/
theorem p1fm_form_block (α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2) (w : Fin 3 → S2)
    (u : Fin 3 → Fin 2 → E2) :
    p1fmForm α w (fun j => Pi.single (p1Idx.symm j).1 (u (p1Idx.symm j).1 (p1Idx.symm j).2)) =
      ∏ i, α i (w i) (u i) := by
  change (∏ i, p1fmCo (α i) (w i)) * p1Basis.det _ = _
  rw [p1Basis_det_block, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (congrArg (fun f => f (u i)) (p1fm_eq_co_det (α i (w i)))).symm

/-- A `6`-form on `(ℝ²)³` is determined by its value on `B`. -/
lemma p1fm_form6_ext {f g : (Fin 3 → E2) [⋀^Fin 6]→L[ℝ] ℝ} (h : f p1Basis = g p1Basis) : f = g := by
  have e : ∀ f : (Fin 3 → E2) [⋀^Fin 6]→L[ℝ] ℝ, f = f p1Basis • p1Det p1Basis := fun f => by
    ext v
    exact congrArg (fun g => g v) (f.toAlternatingMap.eq_smul_basis_det p1Basis)
  rw [e f, e g, h]

lemma p1fm_form_basis (α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2) (w : Fin 3 → S2) :
    (show (Fin 3 → E2) [⋀^Fin 6]→L[ℝ] ℝ from p1fmForm α w) p1Basis = ∏ i, p1fmCo (α i) (w i) := by
  change (∏ i, p1fmCo (α i) (w i)) * p1Basis.det p1Basis = _
  rw [p1Basis.det_self, mul_one]

/-- **`p1Tau` is the case of the disc data.** -/
theorem p1fm_form_alpha (D : P1DiscData) : p1fmForm D.alpha = D.form := by
  funext w
  refine p1fm_form6_ext ?_
  rw [p1fm_form_basis]
  have h := D.form_block w (fun _ a => p1Basis2 a)
  have e : (fun j => Pi.single (p1Idx.symm j).1 (p1Basis2 (p1Idx.symm j).2)) = ⇑p1Basis :=
    funext fun j => (p1Basis_eq_block j).symm
  rw [e] at h
  exact h.symm

/-- The chart of `(S²)³` at `x`. -/
local notation "chart3" x => chartAt (ModelPi fun _ : Fin 3 => E2) x

/-- The coefficient of `αᵢ` in the chart at `x`. -/
def p1fmChCo (α : ManifoldForm 𝓘(ℝ, E2) S2 2) (x : S2) (y : E2) : ℝ :=
  ManifoldForm.chartForm 𝓘(ℝ, E2) (chartAt E2 x) α y p1Basis2

lemma p1fm_chCo_center (α : ManifoldForm 𝓘(ℝ, E2) S2 2) (x : S2) :
    p1fmChCo α x (extChartAt 𝓘(ℝ, E2) x x) = p1fmCo α x := by
  rw [p1fmChCo, ManifoldForm.chartForm_extChartAt_self]; rfl

/-- The derivative of the chart change from the chart at `x` to the chart at `p`. -/
abbrev p1fmA (x p : S2) : E2 →L[ℝ] E2 :=
  chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 x) (chartAt E2 p) p

lemma p1fm_chCo_eq (α : ManifoldForm 𝓘(ℝ, E2) S2 2) (x : S2) (y : E2) :
    p1fmChCo α x y = (p1fmA x ((extChartAt 𝓘(ℝ, E2) x).symm y)).det *
      p1fmCo α ((extChartAt 𝓘(ℝ, E2) x).symm y) :=
  alternatingMap_comp_eq_det_mul p1Basis2 _ _ _

lemma p1fm_det_piMap (A : Fin 3 → E2 →L[ℝ] E2) :
    (ContinuousLinearMap.piMap A).det = ∏ i, (A i).det := by
  have h := alternatingMap_comp_eq_det_mul p1Basis (p1Det p1Basis) (ContinuousLinearMap.piMap A)
    p1Basis
  rw [p1Det_apply, p1Det_apply, p1Basis.det_self, mul_one] at h
  rw [← h]
  have e : ⇑(ContinuousLinearMap.piMap A) ∘ ⇑p1Basis = fun j => Pi.single (p1Idx.symm j).1
      ((fun i a => A i (p1Basis2 a)) (p1Idx.symm j).1 (p1Idx.symm j).2) := by
    funext j
    rw [Function.comp_apply, p1Basis_eq_block, P1DiscData.piMap_single]
  rw [e]
  refine (p1Basis_det_block fun i a => A i (p1Basis2 a)).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := alternatingMap_comp_eq_det_mul p1Basis2 (p1Det p1Basis2) (A i) p1Basis2
  rw [p1Det_apply, p1Det_apply, p1Basis2.det_self, mul_one] at h
  exact h

/-- **The expression of `pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃` in a product chart** is
`a₁(y₁) a₂(y₂) a₃(y₃) · det_B`, `aᵢ` the coefficients of the `αᵢ` in the charts of the factors. -/
theorem p1fm_chartForm_form (α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2) (x₀ : Fin 3 → S2)
    {y : Fin 3 → E2} (hy : y ∈ (extChartAt (powModel E2 3) x₀).target) :
    ManifoldForm.chartForm (powModel E2 3) (chart3 x₀) (p1fmForm α) y =
      (∏ i, p1fmChCo (α i) (x₀ i) (y i)) • p1Det p1Basis := by
  set p := (extChartAt (powModel E2 3) x₀).symm y with hp
  have hps : p ∈ (chart3 x₀).source := by
    rw [← extChartAt_source (I := powModel E2 3)]
    exact (extChartAt (powModel E2 3) x₀).map_target hy
  have hcc := p1_chartChangeDeriv_pi hps (mem_chart_source _ p)
  refine p1fm_form6_ext ?_
  have h1 : ManifoldForm.chartForm (powModel E2 3) (chart3 x₀) (p1fmForm α) y p1Basis =
      (chartChangeDeriv (powModel E2 3) (chart3 x₀) (chart3 p) p).det *
        (show (Fin 3 → E2) [⋀^Fin 6]→L[ℝ] ℝ from p1fmForm α p) p1Basis :=
    alternatingMap_comp_eq_det_mul p1Basis
      (show (Fin 3 → E2) [⋀^Fin 6]→L[ℝ] ℝ from p1fmForm α p)
      (chartChangeDeriv (powModel E2 3) (chart3 x₀) (chart3 p) p) p1Basis
  rw [h1, p1fm_form_basis, hcc, p1fm_det_piMap, ← Finset.prod_mul_distrib]
  change _ = _ * p1Basis.det p1Basis
  rw [p1Basis.det_self, mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [p1fm_chCo_eq]
  rfl

lemma p1fm_proj_target {x₀ : Fin 3 → S2} {y : Fin 3 → E2}
    (hy : y ∈ (extChartAt (powModel E2 3) x₀).target) (i : Fin 3) :
    y i ∈ (extChartAt 𝓘(ℝ, E2) (x₀ i)).target := by
  simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.trans_target] at hy
  exact ⟨by simp, hy.2 i (mem_univ i)⟩

lemma p1fm_contDiffOn_chCo {α : ManifoldForm 𝓘(ℝ, E2) S2 2}
    (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α) (x : S2) :
    ContDiffOn ℝ ∞ (p1fmChCo α x) (extChartAt 𝓘(ℝ, E2) x).target :=
  (ContinuousAlternatingMap.apply ℝ E2 ℝ p1Basis2).contDiff.comp_contDiffOn (hα x)

lemma p1fm_contDiffOn_chCo_proj {α : ManifoldForm 𝓘(ℝ, E2) S2 2}
    (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α) (x₀ : Fin 3 → S2) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun y : Fin 3 → E2 => p1fmChCo α (x₀ i) (y i))
      (extChartAt (powModel E2 3) x₀).target :=
  (p1fm_contDiffOn_chCo hα (x₀ i)).comp (contDiff_apply ℝ E2 i).contDiffOn
    fun _ hy => p1fm_proj_target hy i

/-- **`pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃` is smooth.** -/
theorem p1fm_form_contMDiff {α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2}
    (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)) :
    ManifoldForm.ContMDiffForm (powModel E2 3) ∞ (p1fmForm α) := fun x₀ => by
  refine ContDiffOn.congr ?_ (fun y hy => p1fm_chartForm_form α x₀ hy)
  exact (contDiffOn_prod fun i _ => p1fm_contDiffOn_chCo_proj (hα i) x₀ i).smul contDiffOn_const

/-! ## 4. The `5`-form with a `1`-form in one factor -/

/-- The product of the coefficients of the `αⱼ`, `j ≠ i`. -/
def p1fmCoErase (i : Fin 3) (α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2) (w : Fin 3 → S2) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, p1fmCo (α j) (w j)

/-- **The `5`-form on `(S²)³` with `pr_i^*β` in the place of `pr_i^*αᵢ`**, `β` a `1`-form on `S²`:
the contraction of `det_B` with the vector of `β` in the `i`-th factor. -/
def p1fmForm5 (i : Fin 3) (β : ManifoldForm 𝓘(ℝ, E2) S2 1)
    (α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2) : ManifoldForm (powModel E2 3) (Fin 3 → S2) 5 :=
  fun w => (p1fmCoErase i α w • (p1Det p1Basis).curryLeft
    (Pi.single i (p1fmVec (β (w i)))) : (Fin 3 → E2) [⋀^Fin 5]→L[ℝ] ℝ)

lemma p1fm_form5_apply (i : Fin 3) (β : ManifoldForm 𝓘(ℝ, E2) S2 1)
    (α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2) (w : Fin 3 → S2) (v : Fin 5 → Fin 3 → E2) :
    p1fmForm5 i β α w v = p1fmCoErase i α w *
      p1Basis.det (Matrix.vecCons (Pi.single i (p1fmVec (β (w i)))) v) :=
  p1fm_curryLeft_apply p1Basis _ _ _

/-- The vector of `β` in the chart at `x`. -/
def p1fmChVec (β : ManifoldForm 𝓘(ℝ, E2) S2 1) (x : S2) (y : E2) : E2 :=
  p1fmVec (ManifoldForm.chartForm 𝓘(ℝ, E2) (chartAt E2 x) β y)

/-- The product of the coefficients of the `αⱼ`, `j ≠ i`, in the chart at `x₀`. -/
def p1fmChErase (i : Fin 3) (α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2) (x₀ : Fin 3 → S2)
    (y : Fin 3 → E2) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, p1fmChCo (α j) (x₀ j) (y j)

/-- **The expression of the `5`-form in a product chart.** -/
theorem p1fm_chartForm_form5 (i : Fin 3) (β : ManifoldForm 𝓘(ℝ, E2) S2 1)
    (α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2) (x₀ : Fin 3 → S2)
    {y : Fin 3 → E2} (hy : y ∈ (extChartAt (powModel E2 3) x₀).target) :
    ManifoldForm.chartForm (powModel E2 3) (chart3 x₀) (p1fmForm5 i β α) y =
      (p1Det p1Basis).curryLeft
        (p1fmChErase i α x₀ y • (Pi.single i (p1fmChVec β (x₀ i) (y i)) : Fin 3 → E2)) := by
  set p := (extChartAt (powModel E2 3) x₀).symm y with hp
  have hps : p ∈ (chart3 x₀).source := by
    rw [← extChartAt_source (I := powModel E2 3)]
    exact (extChartAt (powModel E2 3) x₀).map_target hy
  have hcc := p1_chartChangeDeriv_pi hps (mem_chart_source _ p)
  set A : Fin 3 → E2 →L[ℝ] E2 := fun i => p1fmA (x₀ i) (p i) with hA
  set P := ContinuousLinearMap.piMap A with hP
  have hdet : ∀ j, (A j).det ≠ 0 := fun j => det_chartChangeDeriv_ne_zero (n := ∞) (by simp)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E2)) (x₀ j))
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E2)) (p j)) (hps j (mem_univ j))
    (mem_chart_source E2 (p j))
  have hv : A i (p1fmChVec β (x₀ i) (y i)) = (A i).det • p1fmVec (β (p i)) :=
    p1fm_vec_comp (β (p i)) (A i)
  ext v
  have h1 : ManifoldForm.chartForm (powModel E2 3) (chart3 x₀) (p1fmForm5 i β α) y v =
      p1fmCoErase i α p * p1Basis.det (Matrix.vecCons (Pi.single i (p1fmVec (β (p i)))) (P ∘ v)) := by
    rw [ManifoldForm.chartForm_apply]
    change p1fmForm5 i β α p (chartChangeDeriv (powModel E2 3) (chart3 x₀) (chart3 p) p ∘ v) = _
    rw [hcc]
    exact p1fm_form5_apply i β α p (P ∘ v)
  have h2 : p1fmChErase i α x₀ y =
      (∏ j ∈ Finset.univ.erase i, (A j).det) * p1fmCoErase i α p := by
    rw [p1fmChErase, p1fmCoErase, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => p1fm_chCo_eq (α j) (x₀ j) (y j)
  have h3 : (A i).det * p1Basis.det (Matrix.vecCons (Pi.single i (p1fmVec (β (p i)))) (P ∘ v)) =
      (∏ j, (A j).det) *
        p1Basis.det (Matrix.vecCons (Pi.single i (p1fmChVec β (x₀ i) (y i))) v) := by
    rw [← p1fm_det_piMap, ← hP]
    have h4 := alternatingMap_comp_eq_det_mul p1Basis (p1Det p1Basis) P
      (Matrix.vecCons (Pi.single i (p1fmChVec β (x₀ i) (y i))) v)
    rw [p1Det_apply, p1Det_apply] at h4
    rw [← h4]
    have h5 : ⇑P ∘ Matrix.vecCons (Pi.single i (p1fmChVec β (x₀ i) (y i))) v =
        Matrix.vecCons ((A i).det • Pi.single i (p1fmVec (β (p i)))) (P ∘ v) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Function.comp_apply, Matrix.cons_val_zero]
        rw [hP, P1DiscData.piMap_single, hv, Pi.single_smul]
      · rfl
    rw [h5]
    exact (p1Basis.det.map_vecCons_smul (P ∘ v) (A i).det _).symm
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_assoc] at h3
  have h6 := mul_left_cancel₀ (hdet i) h3
  rw [h1, h6, map_smul, p1fm_curryLeft_apply, h2]
  ring

/-- `ℝ²`-valued readings of `β`. -/
lemma p1fm_vec_eq (β : E2 [⋀^Fin 1]→L[ℝ] ℝ) : p1fmVec β =
    (((ContinuousAlternatingMap.apply ℝ E2 ℝ (fun _ : Fin 1 => p1Basis2 1)).smulRight
        (p1Basis2 0)) - (ContinuousAlternatingMap.apply ℝ E2 ℝ (fun _ : Fin 1 => p1Basis2 0)).smulRight
        (p1Basis2 1)) β := rfl

lemma p1fm_contDiffOn_chVec {β : ManifoldForm 𝓘(ℝ, E2) S2 1}
    (hβ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ β) (x : S2) :
    ContDiffOn ℝ ∞ (p1fmChVec β x) (extChartAt 𝓘(ℝ, E2) x).target :=
  (((ContinuousAlternatingMap.apply ℝ E2 ℝ (fun _ : Fin 1 => p1Basis2 1)).smulRight
        (p1Basis2 0)) - (ContinuousAlternatingMap.apply ℝ E2 ℝ (fun _ : Fin 1 => p1Basis2 0)).smulRight
        (p1Basis2 1)).contDiff.comp_contDiffOn (hβ x)

lemma p1fm_contDiffOn_field (i : Fin 3) {β : ManifoldForm 𝓘(ℝ, E2) S2 1}
    (hβ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ β) {α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2}
    (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)) (x₀ : Fin 3 → S2) :
    ContDiffOn ℝ ∞ (fun y : Fin 3 → E2 =>
      p1fmChErase i α x₀ y • (Pi.single i (p1fmChVec β (x₀ i) (y i)) : Fin 3 → E2))
      (extChartAt (powModel E2 3) x₀).target := by
  refine (contDiffOn_prod fun j _ => p1fm_contDiffOn_chCo_proj (hα j) x₀ j).smul ?_
  exact (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => E2) i).contDiff.comp_contDiffOn
    ((p1fm_contDiffOn_chVec hβ (x₀ i)).comp (contDiff_apply ℝ E2 i).contDiffOn
      fun _ hy => p1fm_proj_target hy i)

/-- **The `5`-form is smooth.** -/
theorem p1fm_form5_contMDiff (i : Fin 3) {β : ManifoldForm 𝓘(ℝ, E2) S2 1}
    (hβ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ β) {α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2}
    (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)) :
    ManifoldForm.ContMDiffForm (powModel E2 3) ∞ (p1fmForm5 i β α) := fun x₀ => by
  refine ContDiffOn.congr ?_ (fun y hy => p1fm_chartForm_form5 i β α x₀ hy)
  exact (p1Det p1Basis).curryLeft.contDiff.comp_contDiffOn (p1fm_contDiffOn_field i hβ hα x₀)

/-! ## 5. The exterior derivative of the `5`-form -/

/-- The coefficient of `dβ` at `x` is the divergence of the vector of `β` in the chart at `x`. -/
lemma p1fm_co_extDeriv {β : ManifoldForm 𝓘(ℝ, E2) S2 1}
    (hβ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ β) (x : S2) :
    p1fmCo (ManifoldForm.extDeriv β) x = ∑ a, p1Basis2.repr
      (fderiv ℝ (p1fmChVec β x) (extChartAt 𝓘(ℝ, E2) x x) (p1Basis2 a)) a := by
  rw [p1fmCo, ManifoldForm.extDeriv_apply, ModelWithCorners.range_eq_univ, extDerivWithin_univ,
    ← p1fm_extDeriv_curryLeft]
  · congr 1
    exact congrArg (fun f => extDeriv f (extChartAt 𝓘(ℝ, E2) x x))
      (funext fun y => (p1fm_curryLeft_vec _).symm)
  · exact ((p1fm_contDiffOn_chVec hβ x).differentiableOn (by simp) _
      (mem_extChartAt_target x)).differentiableAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))

lemma p1fm_repr_p1Basis (v : Fin 3 → E2) (j : Fin 6) :
    p1Basis.repr v j = v (p1Idx.symm j).1 (p1Idx.symm j).2 := by
  simp [p1Basis]

/-- **`d(… ∧ pr_i^*β ∧ …) = … ∧ pr_i^*dβ ∧ …`.** -/
theorem p1fm_extDeriv_form5 (i : Fin 3) {β : ManifoldForm 𝓘(ℝ, E2) S2 1}
    (hβ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ β) {α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2}
    (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)) :
    ManifoldForm.extDeriv (p1fmForm5 i β α) =
      p1fmForm (update α i (ManifoldForm.extDeriv β)) := by
  funext x₀
  refine p1fm_form6_ext ?_
  rw [p1fm_form_basis]
  set y₀ : Fin 3 → E2 := extChartAt (powModel E2 3) x₀ x₀ with hy₀
  have hyi : ∀ j, y₀ j = extChartAt 𝓘(ℝ, E2) (x₀ j) (x₀ j) := fun _ => rfl
  have hT : (extChartAt (powModel E2 3) x₀).target ∈ 𝓝 y₀ :=
    (isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀)
  set X : (Fin 3 → E2) → (Fin 3 → E2) := fun y =>
    p1fmChErase i α x₀ y • (Pi.single i (p1fmChVec β (x₀ i) (y i)) : Fin 3 → E2) with hX
  have hXd : DifferentiableAt ℝ X y₀ :=
    ((p1fm_contDiffOn_field i hβ hα x₀).differentiableOn (by simp) _
      (mem_extChartAt_target x₀)).differentiableAt hT
  have h1 : ManifoldForm.extDeriv (p1fmForm5 i β α) x₀ =
      extDeriv (fun y => (p1Det p1Basis).curryLeft (X y)) y₀ := by
    rw [ManifoldForm.extDeriv_apply, ModelWithCorners.range_eq_univ, extDerivWithin_univ]
    refine Filter.EventuallyEq.extDeriv_eq ?_
    filter_upwards [hT] with y hy
    exact p1fm_chartForm_form5 i β α x₀ hy
  have h2 := (congrArg (fun f : (Fin 3 → E2) [⋀^Fin 6]→L[ℝ] ℝ => f p1Basis) h1).trans
    (p1fm_extDeriv_curryLeft p1Basis hXd)
  refine h2.trans ?_
  have hg : DifferentiableAt ℝ (p1fmChErase i α x₀) y₀ :=
    ((contDiffOn_prod fun j _ => p1fm_contDiffOn_chCo_proj (hα j) x₀ j).differentiableOn
      (by simp) _ (mem_extChartAt_target x₀)).differentiableAt hT
  have hk : DifferentiableAt ℝ (p1fmChVec β (x₀ i)) (y₀ i) :=
    ((p1fm_contDiffOn_chVec hβ (x₀ i)).differentiableOn (by simp) _
      (mem_extChartAt_target (x₀ i))).differentiableAt
      ((isOpen_extChartAt_target (x₀ i)).mem_nhds (mem_extChartAt_target (x₀ i)))
  -- the components of `DX`
  have hcomp : ∀ (l : Fin 3) (v : Fin 3 → E2), (fderiv ℝ X y₀ v) l =
      if l = i then p1fmChErase i α x₀ y₀ • fderiv ℝ (p1fmChVec β (x₀ i)) (y₀ i) (v i) +
        fderiv ℝ (p1fmChErase i α x₀) y₀ v • p1fmChVec β (x₀ i) (y₀ i) else 0 := by
    intro l v
    have hk' : HasFDerivAt (fun y : Fin 3 → E2 => p1fmChVec β (x₀ i) (y i))
        ((fderiv ℝ (p1fmChVec β (x₀ i)) (y₀ i)).comp (ContinuousLinearMap.proj i)) y₀ :=
      HasFDerivAt.comp (g := p1fmChVec β (x₀ i)) y₀ hk.hasFDerivAt (hasFDerivAt_apply i y₀)
    have hD : HasFDerivAt X _ y₀ := hg.hasFDerivAt.smul
      (HasFDerivAt.comp (g := ContinuousLinearMap.single ℝ (fun _ : Fin 3 => E2) i) y₀
        (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => E2) i).hasFDerivAt hk')
    rw [hD.fderiv]
    by_cases hl : l = i
    · subst hl; simp
    · simp [hl]
  have hg0 : ∀ u : E2, fderiv ℝ (p1fmChErase i α x₀) y₀ (Pi.single i u) = 0 := fun u => by
    rw [← hg.lineDeriv_eq_fderiv, lineDeriv]
    have hc : (fun t : ℝ => p1fmChErase i α x₀ (y₀ + t • (Pi.single i u : Fin 3 → E2))) =
        fun _ => p1fmChErase i α x₀ y₀ := by
      funext t
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji := Finset.ne_of_mem_erase hj
      simp [hji]
    rw [hc, deriv_const]
  have h3 : ∀ j : Fin 6, p1Basis.repr (fderiv ℝ X y₀ (p1Basis j)) j =
      (fun s : (Σ _ : Fin 3, Fin 2) => if s.1 = i then p1fmChErase i α x₀ y₀ *
        (fderiv ℝ (p1fmChVec β (x₀ i)) (y₀ i) (p1Basis2 s.2)) s.2 else 0) (p1Idx.symm j) := by
    intro j
    rw [p1fm_repr_p1Basis, hcomp, p1Basis_eq_block]
    by_cases hl : (p1Idx.symm j).1 = i
    · simp only [hl, if_true]
      rw [hg0]
      simp
    · simp [hl]
  rw [Finset.sum_congr rfl fun j _ => h3 j]
  refine (Equiv.sum_comp p1Idx.symm (fun s : (Σ _ : Fin 3, Fin 2) =>
    if s.1 = i then p1fmChErase i α x₀ y₀ *
        (fderiv ℝ (p1fmChVec β (x₀ i)) (y₀ i) (p1Basis2 s.2)) s.2 else 0)).trans ?_
  rw [Fintype.sum_sigma,
    Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (fun h => absurd (Finset.mem_univ i) h),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self, p1fm_co_extDeriv hβ]
  simp only [if_true]
  rw [← Finset.mul_sum, mul_comm]
  congr 1
  · rw [p1fmChErase]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [update_of_ne (Finset.ne_of_mem_erase hj), hyi, p1fm_chCo_center]

end GWMemoir
