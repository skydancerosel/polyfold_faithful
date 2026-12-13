import GWMemoir.P1NCUAbs

/-!
# Linear algebra on a finite rooted tree of components

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 4 (pp. 101–128):
the kernel of the linearized Cauchy–Riemann operator along a nodal map is assembled from the
kernels on the components, matched at the nodal points; and the filled section at a parameter
`a = (a_j)_j` with several nodes uses the sum of the idempotents of the nodes.

## Trees

A rooted tree with `k` edges has the vertices `Fin (k + 1)`, the root `0`, and for the edge
`j : Fin k` the child `j.succ` and the parent `par j`.  It is a tree when there is a function
`rk` on the vertices with `rk (par j) < rk j.succ` (every labelling of a finite rooted tree has
one, the distance to the root).  Every vertex `v` carries a module `K v`, every edge `j` a module
`F j` and two maps `evC j : K j.succ → F j`, `evP j : K (par j) → F j`; the jump at `j` of
`c : ∀ v, K v` is `evC j (c j.succ) − evP j (c (par j))` (`ntJump`).

* **`nt_tree_match`**: if every `evC j` is onto, then for every value `c₀` at the root and every
  family of jumps `w` there is `c` with `c 0 = c₀` and jumps `w`.
* `ntTreeKer C`: the families with vanishing jumps and value at the root in `C ⊆ K 0`;
  **`nt_tree_finrank`**: `dim ntTreeKer C = dim C + ∑_j dim ker evC j`;
  **`nt_tree_finrank_of_injective`**: `dim ntTreeKer C = dim C` when every `evC j` is bijective.

## Sums of orthogonal idempotents

For idempotents `Θ_i` with `Θ_i Θ_j = 0` (`i ≠ j`), **`nt_sum_idem`**: `Θ = ∑_i Θ_i` is an
idempotent; **`nt_fredholm_factor_sum`**: the form of `p1ncu_fredholm_factor` for
`P = P₀ + ∑_i U_i Θ_i Q_i P₀ + C`, under `Q_i U_i Θ_i = Θ_i` and `Θ_i Q_i U_j Θ_j = 0` (`i ≠ j`),
through `U = ∑_i U_i Θ_i`, `Q = ∑_i Θ_i Q_i`.
-/

set_option linter.unusedSectionVars false

open Function Module
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. Matching across a rooted tree -/

section Tree

variable {k : ℕ} {K : Fin (k + 1) → Type*} [∀ v, AddCommGroup (K v)] [∀ v, Module ℝ (K v)]
  {F : Fin k → Type*} [∀ j, AddCommGroup (F j)] [∀ j, Module ℝ (F j)]
  (par : Fin k → Fin (k + 1))
  (evC : ∀ j, K j.succ →ₗ[ℝ] F j) (evP : ∀ j, K (par j) →ₗ[ℝ] F j)

/-- The jumps at the edges: `c ↦ (evC j (c j.succ) − evP j (c (par j)))_j`. -/
def ntJump : (∀ v, K v) →ₗ[ℝ] (∀ j, F j) where
  toFun c j := evC j (c j.succ) - evP j (c (par j))
  map_add' c d := by
    funext j
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' r c := by
    funext j
    simp [smul_sub]

lemma ntJump_apply (c : ∀ v, K v) (j : Fin k) :
    ntJump par evC evP c j = evC j (c j.succ) - evP j (c (par j)) := rfl

/-- **Matching across a rooted tree.** If every child evaluation `evC j` is onto, then every
value `c₀` at the root extends to a family `c` with prescribed jumps `w`. -/
theorem nt_tree_match (rk : Fin (k + 1) → ℕ) (hrk : ∀ j, rk (par j) < rk j.succ)
    (hev : ∀ j, Surjective (evC j)) (c₀ : K 0) (w : ∀ j, F j) :
    ∃ c : ∀ v, K v, c 0 = c₀ ∧ ∀ j, evC j (c j.succ) - evP j (c (par j)) = w j := by
  classical
  have key : ∀ N : ℕ, ∃ c : ∀ v, K v, c 0 = c₀ ∧
      ∀ j, rk j.succ ≤ N → evC j (c j.succ) - evP j (c (par j)) = w j := by
    intro N
    induction N with
    | zero =>
      exact ⟨Fin.cons c₀ (fun _ => 0), rfl, fun j hj => absurd (hrk j) (by omega)⟩
    | succ N ih =>
      obtain ⟨c, hc0, hc⟩ := ih
      choose x hx using fun j => hev j (w j + evP j (c (par j)))
      let c' : ∀ v, K v :=
        Fin.cons c₀ (fun j => if rk j.succ = N + 1 then x j else c j.succ)
      have hc' : ∀ v, rk v ≠ N + 1 → c' v = c v := by
        intro v
        cases v using Fin.cases with
        | zero => intro _; simp [c', hc0]
        | succ i => intro hi; simp [c', if_neg hi]
      refine ⟨c', rfl, fun j hj => ?_⟩
      rw [hc' (par j) (by have := hrk j; omega)]
      by_cases h : rk j.succ = N + 1
      · have e : c' j.succ = x j := by simp [c', h]
        rw [e, hx]
        exact add_sub_cancel_right _ _
      · rw [hc' _ h]
        exact hc j (by omega)
  obtain ⟨c, h0, h⟩ := key (Finset.univ.sup fun j : Fin k => rk j.succ)
  exact ⟨c, h0, fun j => h j (Finset.le_sup (f := fun j : Fin k => rk j.succ) (Finset.mem_univ j))⟩

/-- The root value modulo `C` and the jumps. -/
def ntTreeMap (C : Submodule ℝ (K 0)) : (∀ v, K v) →ₗ[ℝ] (K 0 ⧸ C) × (∀ j, F j) :=
  (C.mkQ.comp (LinearMap.proj 0)).prod (ntJump par evC evP)

/-- The matching kernel with root constraint `C`: families with vanishing jumps and value at
the root in `C`. -/
def ntTreeKer (C : Submodule ℝ (K 0)) : Submodule ℝ (∀ v, K v) :=
  LinearMap.ker (ntTreeMap par evC evP C)

lemma mem_ntTreeKer (C : Submodule ℝ (K 0)) (c : ∀ v, K v) :
    c ∈ ntTreeKer par evC evP C ↔
      c 0 ∈ C ∧ ∀ j, evC j (c j.succ) = evP j (c (par j)) := by
  change ((C.mkQ (c 0), ntJump par evC evP c) : (K 0 ⧸ C) × (∀ j, F j)) = 0 ↔ _
  rw [Prod.mk_eq_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, funext_iff]
  simp only [ntJump_apply, Pi.zero_apply, sub_eq_zero]

lemma ntTreeMap_surjective (rk : Fin (k + 1) → ℕ) (hrk : ∀ j, rk (par j) < rk j.succ)
    (hev : ∀ j, Surjective (evC j)) (C : Submodule ℝ (K 0)) :
    Surjective (ntTreeMap par evC evP C) := by
  rintro ⟨q, w⟩
  obtain ⟨c₀, rfl⟩ := Submodule.mkQ_surjective C q
  obtain ⟨c, h0, hc⟩ := nt_tree_match par evC evP rk hrk hev c₀ w
  refine ⟨c, ?_⟩
  change ((C.mkQ (c 0), ntJump par evC evP c) : (K 0 ⧸ C) × (∀ j, F j)) = (C.mkQ c₀, w)
  rw [h0]
  congr 1
  funext j
  exact hc j

/-- **The dimension of the matching kernel**: `dim C + ∑_j dim ker evC j`. -/
theorem nt_tree_finrank [∀ v, FiniteDimensional ℝ (K v)] [∀ j, FiniteDimensional ℝ (F j)]
    (rk : Fin (k + 1) → ℕ) (hrk : ∀ j, rk (par j) < rk j.succ)
    (hev : ∀ j, Surjective (evC j)) (C : Submodule ℝ (K 0)) :
    finrank ℝ (ntTreeKer par evC evP C) =
      finrank ℝ C + ∑ j, finrank ℝ (LinearMap.ker (evC j)) := by
  have hs := ntTreeMap_surjective par evC evP rk hrk hev C
  have h1 := LinearMap.finrank_range_add_finrank_ker (ntTreeMap par evC evP C)
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_prod,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype, Fin.sum_univ_succ] at h1
  have h2 := Submodule.finrank_quotient_add_finrank C
  have h3 : ∀ j, finrank ℝ (F j) + finrank ℝ (LinearMap.ker (evC j)) = finrank ℝ (K j.succ) :=
    fun j => by
      have := LinearMap.finrank_range_add_finrank_ker (evC j)
      rwa [LinearMap.range_eq_top.2 (hev j), finrank_top] at this
  have h4 : ∑ j, finrank ℝ (F j) + ∑ j, finrank ℝ (LinearMap.ker (evC j)) =
      ∑ j : Fin k, finrank ℝ (K j.succ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => h3 j
  change finrank ℝ (LinearMap.ker (ntTreeMap par evC evP C)) = _
  omega

/-- **The matching kernel for bijective child evaluations** has the dimension of `C`. -/
theorem nt_tree_finrank_of_injective [∀ v, FiniteDimensional ℝ (K v)]
    [∀ j, FiniteDimensional ℝ (F j)] (rk : Fin (k + 1) → ℕ) (hrk : ∀ j, rk (par j) < rk j.succ)
    (hev : ∀ j, Surjective (evC j)) (hinj : ∀ j, Injective (evC j)) (C : Submodule ℝ (K 0)) :
    finrank ℝ (ntTreeKer par evC evP C) = finrank ℝ C := by
  rw [nt_tree_finrank par evC evP rk hrk hev C]
  simp [LinearMap.ker_eq_bot.2 (hinj _)]

end Tree

/-! ## 2. Sums of orthogonal idempotents -/

section Sum

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {ι : Type*} (s : Finset ι) (Θ : ι → Z →L[ℝ] Z)

lemma nt_sum_left (hΘ : ∀ i z, Θ i (Θ i z) = Θ i z)
    (horth : ∀ i j, i ≠ j → ∀ z, Θ i (Θ j z) = 0) {i : ι} (hi : i ∈ s) (z : Z) :
    Θ i ((∑ j ∈ s, Θ j) z) = Θ i z := by
  rw [_root_.sum_apply, map_sum,
    Finset.sum_eq_single_of_mem i hi fun j _ hji => horth i j (Ne.symm hji) z, hΘ]

/-- **A sum of orthogonal idempotents is an idempotent.** -/
lemma nt_sum_idem (hΘ : ∀ i z, Θ i (Θ i z) = Θ i z)
    (horth : ∀ i j, i ≠ j → ∀ z, Θ i (Θ j z) = 0) (z : Z) :
    (∑ i ∈ s, Θ i) ((∑ i ∈ s, Θ i) z) = (∑ i ∈ s, Θ i) z := by
  conv_lhs => rw [_root_.sum_apply]
  rw [Finset.sum_congr rfl fun i hi => nt_sum_left s Θ hΘ horth hi z,
    ← _root_.sum_apply]

/-- **The factorization of `p1ncu_fredholm_factor` for several nodes**: for orthogonal
idempotents `Θ_i` with `Q_i U_i Θ_i = Θ_i` and `Θ_i Q_i U_j Θ_j = 0` (`i ≠ j`), an operator
`P = P₀ + ∑_i U_i Θ_i Q_i P₀ + C` with `P₀` Fredholm and `C` compact is Fredholm of index
`ind P₀`. -/
theorem nt_fredholm_factor_sum {P₀ P : X →L[ℝ] Y} (hP₀ : P₀.IsFredholm)
    (U : ι → Z →L[ℝ] Y) (Q : ι → Y →L[ℝ] Z) (hΘ : ∀ i z, Θ i (Θ i z) = Θ i z)
    (horth : ∀ i j, i ≠ j → ∀ z, Θ i (Θ j z) = 0)
    (hQU : ∀ i z, Q i (U i (Θ i z)) = Θ i z)
    (hcross : ∀ i j, i ≠ j → ∀ z, Θ i (Q i (U j (Θ j z))) = 0)
    {C : X →L[ℝ] Y} (hC : IsCompactOperator C)
    (hP : ∀ h, P h = P₀ h + ∑ i ∈ s, U i (Θ i (Q i (P₀ h))) + C h) :
    P.IsFredholm ∧ fredholmIndex P = fredholmIndex P₀ := by
  set T : Z →L[ℝ] Z := ∑ i ∈ s, Θ i with hT
  set U' : Z →L[ℝ] Y := ∑ i ∈ s, U i ∘L Θ i with hU'd
  set Q' : Y →L[ℝ] Z := ∑ i ∈ s, Θ i ∘L Q i with hQ'd
  have hU' : ∀ z, U' (T z) = ∑ j ∈ s, U j (Θ j z) := fun z => by
    rw [hU'd, _root_.sum_apply]
    exact Finset.sum_congr rfl fun j hj => by
      rw [ContinuousLinearMap.comp_apply, hT, nt_sum_left s Θ hΘ horth hj]
  refine p1ncu_fredholm_factor hP₀ U' Q' T (nt_sum_idem s Θ hΘ horth) (fun z => ?_) hC
    (fun h => ?_)
  · rw [hU', hQ'd, hT, _root_.sum_apply, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ContinuousLinearMap.comp_apply, map_sum, map_sum,
      Finset.sum_eq_single_of_mem i hi fun j _ hji => hcross i j (Ne.symm hji) z, hQU, hΘ]
  · rw [hP h, hU']
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hQ'd, _root_.sum_apply, map_sum,
      Finset.sum_eq_single_of_mem j hj fun i _ hij => by
        rw [ContinuousLinearMap.comp_apply, horth j i (Ne.symm hij)],
      ContinuousLinearMap.comp_apply, hΘ]

end Sum

end GWMemoir
