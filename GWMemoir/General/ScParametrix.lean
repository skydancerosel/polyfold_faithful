import Polyfold.Chapter1.ScFredholmCriterion
import Polyfold.Chapter1.FredholmIndex

/-!
# Parametrices and sc-Fredholm operators

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Chapter 4: the linearized
Cauchy–Riemann operator is shown to be sc-Fredholm by means of local inverses.  This file contains
the functional analysis of this step.

* `exists_clm_of_relation`: a linear relation between Banach spaces which is total, single-valued and
  closed is the graph of a bounded operator.
* **`ScOperator.isScFredholm_of_parametrix`**: let `D : E → F` and `P : F → E` be sc-operators such
  that `D P - 1` and `P D - 1` map level `m` into level `m + 1`.  Then `D` is sc-Fredholm, `D : E_m → F_m`
  is Fredholm with the same index for every `m`, and `D e ∈ F_m` implies `e ∈ E_m`.
* `ScOperator.exists_smooth_cokernel`: under these assumptions the cokernel of `D` is spanned by
  smooth points.
-/

set_option autoImplicit false

open Set Function Filter Topology

noncomputable section

namespace Polyfold

section Relation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The closed graph theorem for relations.** -/
theorem exists_clm_of_relation (R : E → F → Prop) (htot : ∀ x, ∃ y, R x y)
    (huniq : ∀ x y y', R x y → R x y' → y = y')
    (hadd : ∀ x x' y y', R x y → R x' y' → R (x + x') (y + y'))
    (hsmul : ∀ (c : ℝ) x y, R x y → R (c • x) (c • y))
    (hcl : ∀ (x : ℕ → E) (y : ℕ → F) a b, (∀ n, R (x n) (y n)) → Tendsto x atTop (𝓝 a) →
      Tendsto y atTop (𝓝 b) → R a b) :
    ∃ T : E →L[ℝ] F, ∀ x, R x (T x) := by
  choose g hg using htot
  let gl : E →ₗ[ℝ] F := ⟨⟨g, fun x y => huniq _ _ _ (hg _) (hadd _ _ _ _ (hg x) (hg y))⟩,
    fun c x => huniq _ _ _ (hg _) (hsmul c _ _ (hg x))⟩
  have hcont : Continuous gl := gl.continuous_of_seq_closed_graph fun u x y hu hgu =>
    huniq _ _ _ (hcl u (fun n => g (u n)) x y (fun n => hg _) hu hgu) (hg x)
  exact ⟨⟨gl, hcont⟩, hg⟩

end Relation

namespace ScOperator

variable {E F : ScBanach}

lemma range_toBase_succ_le (E : ScBanach) (m : ℕ) :
    range (E.toBase (m + 1)) ⊆ range (E.toBase m) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨E.incl m x, rfl⟩

lemma range_toBase_mono (E : ScBanach) {m m' : ℕ} (h : m ≤ m') :
    range (E.toBase m') ⊆ range (E.toBase m) := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact (range_toBase_succ_le E _).trans ih

/-- A bounded operator on level `0` with values in level `1` is compact. -/
lemma isCompact_of_raise {K : E 0 →L[ℝ] F 0} (h : ∀ x, K x ∈ range (F.toBase 1)) :
    IsCompactOperator K := by
  obtain ⟨T, hT⟩ := exists_clm_of_relation (E := E 0) (F := F 1) (fun x y => F.toBase 1 y = K x)
    (fun x => h x) (fun x y y' h1 h2 => F.toBase_injective 1 (h1.trans h2.symm))
    (fun x x' y y' h1 h2 => by rw [map_add, map_add, h1, h2])
    (fun c x y h1 => by rw [map_smul, map_smul, h1])
    (fun x y a b h1 h2 h3 => tendsto_nhds_unique (((F.toBase 1).continuous.tendsto b).comp h3)
      ((((K.continuous.tendsto a).comp h2)).congr fun n => (h1 n).symm))
  have hc : IsCompactOperator (F.toBase 1) := F.incl_isCompactOperator 0
  have := hc.comp_clm T
  rwa [show ⇑(F.toBase 1) ∘ ⇑T = ⇑K from funext hT] at this

variable (D : ScOperator E F) (P : ScOperator F E)

/-- **A parametrix with level-raising remainders makes `D` regularizing.** -/
theorem isRegularizing_of_parametrix
    (hPD : ∀ m, ∀ x ∈ range (E.toBase m), P 0 (D 0 x) - x ∈ range (E.toBase (m + 1))) :
    D.IsRegularizing := by
  intro m e he
  have hP : P 0 (D 0 e) ∈ range (E.toBase m) := by
    obtain ⟨y, hy⟩ := he
    exact ⟨P m y, by rw [P.toBase_comm, hy]⟩
  have key : ∀ j ≤ m, e ∈ range (E.toBase j) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨e, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨a, ha⟩ := hPD j e (ih (by omega))
      obtain ⟨b, hb⟩ := range_toBase_mono E hj hP
      exact ⟨b - a, by rw [map_sub, ha, hb]; abel⟩
  exact key m le_rfl

/-- **`D` is Fredholm on level `0`.** -/
theorem isFredholm_of_parametrix
    (hDP : ∀ y, D 0 (P 0 y) - y ∈ range (F.toBase 1))
    (hPD : ∀ x, P 0 (D 0 x) - x ∈ range (E.toBase 1)) : (D 0).IsFredholm := by
  have c1 : IsCompactOperator ((P 0).comp (D 0) - 1 : E 0 →L[ℝ] E 0) :=
    isCompact_of_raise fun x => hPD x
  have c2 : IsCompactOperator ((D 0).comp (P 0) - 1 : F 0 →L[ℝ] F 0) :=
    isCompact_of_raise fun x => hDP x
  have e1 : (P 0).comp (D 0) = 1 + ((P 0).comp (D 0) - 1) := by abel
  have e2 : (D 0).comp (P 0) = 1 + ((D 0).comp (P 0) - 1) := by abel
  have hker : FiniteDimensional ℝ (D 0).ker := by
    have : FiniteDimensional ℝ ((P 0).comp (D 0)).ker := by
      rw [e1]; exact finiteDimensional_ker_one_add c1
    refine Submodule.finiteDimensional_of_le (S₂ := ((P 0).comp (D 0)).ker) fun x hx => ?_
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
    change P 0 (D 0 x) = 0
    rw [hx, map_zero]
  have hle : ((D 0).comp (P 0)).range ≤ (D 0).range := by
    rintro _ ⟨y, rfl⟩
    exact ⟨P 0 y, rfl⟩
  have hcl₂ : IsClosed (((D 0).comp (P 0)).range : Set (F 0)) := by
    rw [e2]; exact isClosed_range_one_add c2
  have hcofg₂ : ((D 0).comp (P 0)).range.CoFG := by
    rw [e2]; exact coFG_range_one_add c2
  exact isFredholm_of_banach _ hker
    (Submodule.isClosed_mono_of_finiteDimensional_quotient hcl₂ hle) (hcofg₂.of_le hle)

/-- **Operators with a parametrix are sc-Fredholm**, with the same index on all levels, and
regularizing. -/
theorem isScFredholm_of_parametrix
    (hDP : ∀ y, D 0 (P 0 y) - y ∈ range (F.toBase 1))
    (hPD : ∀ m, ∀ x ∈ range (E.toBase m), P 0 (D 0 x) - x ∈ range (E.toBase (m + 1))) :
    IsScFredholm D ∧ (∀ m, (D m).IsFredholm ∧ fredholmIndex (D m) = fredholmIndex (D 0)) ∧
      D.IsRegularizing := by
  have h1 := D.isRegularizing_of_parametrix P hPD
  have h2 := D.isFredholm_of_parametrix P hDP fun x => hPD 0 x ⟨x, rfl⟩
  exact ⟨(isScFredholm_of_isRegularizing_index h2 h1).1,
    (isScFredholm_of_isRegularizing_index h2 h1).2, h1⟩

/-- **The cokernel is spanned by smooth points**: for an sc-Fredholm operator there is a
finite-dimensional space of smooth points complementary to the range on level `0`. -/
theorem exists_smooth_cokernel {D : ScOperator E F} (h : IsScFredholm D) :
    ∃ C : Submodule ℝ (F 0), FiniteDimensional ℝ C ∧ C ≤ F.smooth ∧
      IsCompl (LinearMap.range (D 0 : E 0 →ₗ[ℝ] F 0)) C := by
  obtain ⟨s⟩ := h
  have e : ∀ A : Submodule ℝ (F 0), F.levelSub A 0 = A := fun A => Submodule.ext fun _ => Iff.rfl
  have h := (s.splitF.2.2 0).symm
  rw [e, e] at h
  exact ⟨s.C, s.finite_C, s.C_le_smooth, s.range_eq ▸ h⟩

end ScOperator

end Polyfold
