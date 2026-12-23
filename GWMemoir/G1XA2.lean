import GWMemoir.G1XA1
import GWMemoir.NTPatchAbs

/-!
# sc-operators with a finite-dimensional complement of the range

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.23 and 5.5,
in the abstract form used at a node of a surface of positive genus.  In genus `0` the operator
`D` is onto and `GWMemoir.GlueCompactZeroAbs` applies.  Here `T : E → F` is an sc-operator with

* a finite-dimensional space of constants `c(C)`, on every level, which is the kernel, with a
  left inverse `ℓ`;
* a finite-dimensional space of smooth points `W(V)` of `F`, such that `(x, v) ↦ T x + W v` is
  onto on every level, and `T x + W v = 0` only for `v = 0` and `x` constant

(`G1xaCok T C V`).  Then:

* `G1xaCok.isScFredholm`, `isRegularizing`, `scIndex_eq`: `T` is sc-Fredholm and regularizing of
  index `dim C - dim V`;
* `G1xaCok.exists_estimate`: `‖x‖ + ‖v‖ ≤ K (‖T x + W v‖ + ‖ℓ x‖)` on every level;
* `G1xaCok.exists_proj`: the bounded projection `lam : F_n → V` with `lam (T x + W v) = v`;
* **`G1xaCok.uniform_estimate`**: if
  `‖K_a x‖ ≤ C ‖(T + K_a) x‖ + ε ‖x‖` and `‖lam (K_a x)‖ ≤ ε ‖K_a x‖` with `ε` small, then
  `‖x‖ + ‖v‖ ≤ K (‖(T + K_a) x + W v‖ + ‖ℓ x‖)` with `K` independent of `a`;
* **`G1xaCok.exists_subseq`**: the compactness property of Proposition 4.23 (3) along a
  sequence `T + K_j` with this estimate on the levels `m`, `m + 1`: apply
  `exists_subseq_of_uniform_estimate` to `(x, v) ↦ (T + K_j) x + W v`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module

noncomputable section

namespace GWMemoir

open Polyfold

/-- **An sc-operator with kernel the constants `c(C)` and `W(V)` a complement of the range**, on
every level. -/
structure G1xaCok {E F : ScBanach} (T : ScOperator E F) (C V : Type)
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] where
  /-- the constants on level `n` -/
  c : ∀ n, C →ₗ[ℝ] E n
  /-- the complement of the range on level `n` -/
  W : ∀ n, V →ₗ[ℝ] F n
  /-- the left inverse of the constants -/
  ell : E 0 →L[ℝ] C
  c_incl : ∀ n e, E.incl n (c (n + 1) e) = c n e
  W_incl : ∀ n v, F.incl n (W (n + 1) v) = W n v
  ell_c : ∀ e, ell (c 0 e) = e
  T_c : ∀ e, T 0 (c 0 e) = 0
  onto : ∀ n (y : F n), ∃ x v, T n x + W n v = y
  ker : ∀ x v, T 0 x + W 0 v = 0 → v = 0 ∧ ∃ e, x = c 0 e

namespace G1xaCok

variable {E F : ScBanach} {T : ScOperator E F} {C V : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (S : G1xaCok T C V)

/-! ## 1. Levels -/

lemma toBase_c (n : ℕ) (e : C) : E.toBase n (S.c n e) = S.c 0 e := by
  induction n with
  | zero => rfl
  | succ n ih => rw [E.toBase_succ, S.c_incl, ih]

lemma toBase_W (n : ℕ) (v : V) : F.toBase n (S.W n v) = S.W 0 v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [F.toBase_succ, S.W_incl, ih]

lemma T_c_lvl (n : ℕ) (e : C) : T n (S.c n e) = 0 := by
  apply F.toBase_injective n
  rw [T.toBase_comm, S.toBase_c, S.T_c, map_zero]

lemma ker_lvl (n : ℕ) (x : E n) (v : V) (h : T n x + S.W n v = 0) :
    v = 0 ∧ ∃ e, x = S.c n e := by
  have h0 := congrArg (F.toBase n) h
  rw [map_add, T.toBase_comm, S.toBase_W, map_zero] at h0
  obtain ⟨hv, e, he⟩ := S.ker _ _ h0
  exact ⟨hv, e, E.toBase_injective n (by rw [he, S.toBase_c])⟩

/-- `ℓ` on level `n`. -/
def ellL (n : ℕ) : E n →L[ℝ] C := S.ell.comp (E.toBase n)

lemma ellL_c (n : ℕ) (e : C) : S.ellL n (S.c n e) = e := by
  rw [ellL, ContinuousLinearMap.comp_apply, S.toBase_c, S.ell_c]

lemma ellL_succ (n : ℕ) (x : E (n + 1)) : S.ellL (n + 1) x = S.ellL n (E.incl n x) := rfl

/-- The constants on level `n`, bounded. -/
def cL (n : ℕ) : C →L[ℝ] E n := LinearMap.toContinuousLinearMap (S.c n)

/-- The complement on level `n`, bounded. -/
def WL (n : ℕ) : V →L[ℝ] F n := LinearMap.toContinuousLinearMap (S.W n)

lemma cL_apply (n : ℕ) (e : C) : S.cL n e = S.c n e := rfl

lemma WL_apply (n : ℕ) (v : V) : S.WL n v = S.W n v := rfl

/-! ## 2. `T` is sc-Fredholm -/

lemma c_injective (n : ℕ) : Injective (S.c n) := fun e e' h => by
  have := congrArg (S.ellL n) h
  rwa [S.ellL_c, S.ellL_c] at this

include S in
/-- **`T` is regularizing.** -/
theorem isRegularizing : T.IsRegularizing := by
  intro m x hx
  obtain ⟨y, hy⟩ := hx
  obtain ⟨x', v, h⟩ := S.onto m y
  have h0 : T 0 (E.toBase m x' - x) + S.W 0 v = 0 := by
    have := congrArg (F.toBase m) h
    rw [map_add, T.toBase_comm, S.toBase_W, hy] at this
    rw [map_sub, sub_add_eq_add_sub, this, sub_self]
  obtain ⟨-, e, he⟩ := S.ker _ _ h0
  refine ⟨x' - S.c m e, ?_⟩
  rw [map_sub, S.toBase_c, ← he, sub_sub_cancel]

/-- `T⁺ (x, v) = T x + W v` on level `n`. -/
def plus (n : ℕ) : E n × V →L[ℝ] F n :=
  (T n).comp (ContinuousLinearMap.fst ℝ _ _) + (S.WL n).comp (ContinuousLinearMap.snd ℝ _ _)

lemma plus_apply (n : ℕ) (p : E n × V) : S.plus n p = T n p.1 + S.W n p.2 := rfl

lemma plus_surjective (n : ℕ) : Surjective (S.plus n) := fun y => by
  obtain ⟨x, v, h⟩ := S.onto n y
  exact ⟨(x, v), h⟩

include S in
/-- The range of `T` is closed: its preimage under the open map `T⁺` is `v = 0`. -/
theorem isClosed_range (n : ℕ) : IsClosed (LinearMap.range (T n : E n →ₗ[ℝ] F n) : Set (F n)) := by
  have hq := ((S.plus n).isOpenMap (S.plus_surjective n)).isQuotientMap (S.plus n).continuous
    (S.plus_surjective n)
  rw [← hq.isClosed_preimage]
  have e : S.plus n ⁻¹' (LinearMap.range (T n : E n →ₗ[ℝ] F n) : Set (F n)) = {p | p.2 = 0} := by
    ext p
    simp only [mem_preimage, SetLike.mem_coe, LinearMap.mem_range, mem_ofPred_eq,
      ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨x, hx⟩
      refine (S.ker_lvl n (p.1 - x) p.2 ?_).1
      rw [map_sub, hx, plus_apply]; abel
    · intro h
      exact ⟨p.1, by rw [plus_apply, h, map_zero, add_zero]⟩
  rw [e]
  exact isClosed_eq continuous_snd continuous_const

/-- **`W` is an isomorphism of `V` onto the cokernel of `T`**, on every level. -/
def cokEquiv (n : ℕ) : V ≃ₗ[ℝ] F n ⧸ LinearMap.range (T n : E n →ₗ[ℝ] F n) :=
  LinearEquiv.ofBijective ((LinearMap.range (T n : E n →ₗ[ℝ] F n)).mkQ ∘ₗ S.W n) (by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have h1 : S.W n v ∈ LinearMap.range (T n : E n →ₗ[ℝ] F n) :=
        (Submodule.Quotient.mk_eq_zero _).1 hv
      obtain ⟨x, hx⟩ := h1
      refine (S.ker_lvl n (-x) v ?_).1
      rw [map_neg]
      exact neg_add_eq_zero.2 hx
    · intro y
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨x, v, h⟩ := S.onto n y
      refine ⟨v, ?_⟩
      refine (Submodule.Quotient.eq _).2 ⟨-x, ?_⟩
      rw [map_neg, ContinuousLinearMap.coe_coe, ← h]
      abel)

lemma ker_eq (n : ℕ) : LinearMap.ker (T n : E n →ₗ[ℝ] F n) = LinearMap.range (S.c n) := by
  ext x
  constructor
  · intro hx
    obtain ⟨-, e, he⟩ := S.ker_lvl n x 0 (by rw [map_zero, add_zero]; exact hx)
    exact ⟨e, he.symm⟩
  · rintro ⟨e, rfl⟩
    exact S.T_c_lvl n e

include S in
theorem isFredholm (n : ℕ) : (T n).IsFredholm := by
  refine isFredholm_of_banach _ ?_ (S.isClosed_range n) ?_
  · rw [S.ker_eq]; infer_instance
  · exact Module.Finite.equiv (S.cokEquiv n)

include S in
/-- **`T` is sc-Fredholm.** -/
theorem isScFredholm : IsScFredholm T :=
  isScFredholm_of_isRegularizing (S.isFredholm 0) S.isRegularizing

include S in
/-- **The index of `T` is `dim C - dim V`.** -/
theorem scIndex_eq : scIndex T = (finrank ℝ C : ℤ) - finrank ℝ V := by
  unfold scIndex
  rw [S.ker_eq, LinearMap.finrank_range_of_inj (S.c_injective 0), (S.cokEquiv 0).finrank_eq]

/-! ## 3. The estimate for `T⁺` and the projection to `V` -/

/-- The constants of `T⁺`: `e ↦ (c(e), 0)`. -/
def cPlus (n : ℕ) : C →L[ℝ] E n × V := (S.cL n).prod 0

/-- `ℓ(x, v) = ℓ(x)`. -/
def ellPlus (n : ℕ) : E n × V →L[ℝ] C := (S.ellL n).comp (ContinuousLinearMap.fst ℝ _ _)

lemma plus_cPlus (n : ℕ) (e : C) : S.plus n (S.cPlus n e) = 0 := by
  rw [plus_apply]
  change T n (S.c n e) + S.W n 0 = 0
  rw [S.T_c_lvl, map_zero, add_zero]

lemma ellPlus_cPlus (n : ℕ) (e : C) : S.ellPlus n (S.cPlus n e) = e := S.ellL_c n e

lemma plus_ker (n : ℕ) (p : E n × V) (h : S.plus n p = 0) : ∃ e, p = S.cPlus n e := by
  obtain ⟨hv, e, he⟩ := S.ker_lvl n p.1 p.2 h
  exact ⟨e, Prod.ext he hv⟩

/-- **The estimate for `T⁺` modulo the constants**, on every level. -/
theorem exists_estimate (n : ℕ) : ∃ K, 0 ≤ K ∧ ∀ (x : E n) (v : V),
    ‖x‖ ≤ K * (‖T n x + S.W n v‖ + ‖S.ellL n x‖) ∧
      ‖v‖ ≤ K * ‖T n x + S.W n v‖ := by
  obtain ⟨K, hK, h⟩ := exists_estimate_of_surjective (S.plus_surjective n) (S.plus_cPlus n)
    (S.ellPlus_cPlus n) (S.plus_ker n)
  refine ⟨K, hK, fun x v => ⟨(norm_fst_le (x, v)).trans (h (x, v)), ?_⟩⟩
  have h1 := (norm_snd_le (x - S.c n (S.ellL n x), v)).trans (h (x - S.c n (S.ellL n x), v))
  have e1 : S.plus n (x - S.c n (S.ellL n x), v) = T n x + S.W n v := by
    rw [plus_apply, map_sub, S.T_c_lvl, sub_zero]
  have e2 : S.ellPlus n (x - S.c n (S.ellL n x), v) = 0 := by
    change S.ellL n (x - S.c n (S.ellL n x)) = 0
    rw [map_sub, S.ellL_c, sub_self]
  rwa [e1, e2, norm_zero, add_zero] at h1

/-- **The bounded projection to the complement**: `lam (T x + W v) = v`. -/
theorem exists_proj (n : ℕ) : ∃ lam : F n →L[ℝ] V, ∀ x v, lam (T n x + S.W n v) = v := by
  obtain ⟨K, hK, h⟩ := S.exists_estimate n
  set lam0 : F n →ₗ[ℝ] V := (S.cokEquiv n).symm.toLinearMap ∘ₗ
    (LinearMap.range (T n : E n →ₗ[ℝ] F n)).mkQ
  have h0 : ∀ x v, lam0 (T n x + S.W n v) = v := fun x v => by
    change (S.cokEquiv n).symm (Submodule.Quotient.mk (T n x + S.W n v)) = v
    rw [LinearEquiv.symm_apply_eq]
    refine ((Submodule.Quotient.eq _).2 ⟨x, ?_⟩)
    rw [ContinuousLinearMap.coe_coe, add_sub_cancel_right]
  refine ⟨lam0.mkContinuous K fun y => ?_, fun x v => h0 x v⟩
  obtain ⟨x, v, rfl⟩ := S.onto n y
  rw [h0]
  exact (h x v).2

/-! ## 4. The uniform estimate for `T + K` -/

/-- **The uniform estimate.**  With `lam` the projection to the complement: there are `K` and
`ε₀ > 0` such that for every `A : E_n → F_n` with `‖A x‖ ≤ M ‖(T + A) x‖ + ε₀ ‖x‖` and
`‖lam (A x)‖ ≤ ε₀ ‖A x‖`,
`‖x‖ + ‖v‖ ≤ K (‖(T + A) x + W v‖ + ‖ℓ x‖)`. -/
theorem uniform_estimate (n : ℕ) {lam : F n →L[ℝ] V} (hlam : ∀ x v, lam (T n x + S.W n v) = v)
    {M : ℝ} (hM : 0 ≤ M) : ∃ K eps : ℝ, 0 ≤ K ∧ 0 < eps ∧ ∀ A : E n →L[ℝ] F n,
      (∀ x, ‖A x‖ ≤ M * ‖T n x + A x‖ + eps * ‖x‖) → (∀ x, ‖lam (A x)‖ ≤ eps * ‖A x‖) →
      ∀ (x : E n) (v : V), ‖x‖ + ‖v‖ ≤ K * (‖T n x + A x + S.W n v‖ + ‖S.ellL n x‖) := by
  obtain ⟨K0, hK0, h0⟩ := S.exists_estimate n
  set w := ‖S.WL n‖
  set l := 2 * (‖lam‖ + M)
  have hw : 0 ≤ w := norm_nonneg _
  have hl : 0 ≤ l := by positivity
  set a1 := K0 * ((1 + M) * (1 + w * l))
  set a2 := K0 * ((1 + M) * w + 1)
  have ha1 : 0 ≤ a1 := by positivity
  have ha2 : 0 ≤ a2 := by positivity
  set eps := 1 / (2 * (a2 + 1))
  have heps : 0 < eps := by positivity
  have he1 : a2 * eps ≤ 1 / 2 := by
    simp only [eps]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have he2 : eps ≤ 1 := by
    simp only [eps]
    rw [div_le_iff₀ (by positivity)]
    linarith
  set e := min (eps / 2) (1 / (2 * (M * w + 1)))
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have hee : 2 * e ≤ eps := by linarith [min_le_left (eps / 2) (1 / (2 * (M * w + 1)))]
  have heM : e * (M * w) ≤ 1 / 2 := by
    have h1 : e * (M * w) ≤ 1 / (2 * (M * w + 1)) * (M * w) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    refine h1.trans ?_
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨2 * (a1 + K0) + l + 2 * (a1 + K0), e, by positivity, he, fun A hA' hAl x v => ?_⟩
  have hA : ∀ x, ‖A x‖ ≤ M * ‖T n x + A x‖ + eps * ‖x‖ := fun x =>
    (hA' x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
  set p := ‖T n x + A x + S.W n v‖
  set q := ‖S.ellL n x‖
  have hp : 0 ≤ p := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have hx : 0 ≤ ‖x‖ := norm_nonneg _
  have hWv : ‖S.W n v‖ ≤ w * ‖v‖ := (S.WL n).le_opNorm v
  -- the bound on `(T + A) x`
  have h1 : ‖T n x + A x‖ ≤ p + w * ‖v‖ := by
    have e : T n x + A x = T n x + A x + S.W n v - S.W n v := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hWv)
  -- the bound on `v`
  have hv : ‖v‖ ≤ l * p + eps * ‖x‖ := by
    have e0 : v = lam (T n x + A x + S.W n v) - lam (A x) := by
      rw [← map_sub, show T n x + A x + S.W n v - A x = T n x + S.W n v by abel, hlam]
    have h2 : ‖v‖ ≤ ‖lam‖ * p + e * ‖A x‖ :=
      calc ‖v‖ = ‖lam (T n x + A x + S.W n v) - lam (A x)‖ := congrArg _ e0
        _ ≤ ‖lam (T n x + A x + S.W n v)‖ + ‖lam (A x)‖ := norm_sub_le _ _
        _ ≤ ‖lam‖ * p + e * ‖A x‖ := add_le_add (lam.le_opNorm _) (hAl x)
    have h3 : ‖A x‖ ≤ M * (p + w * ‖v‖) + e * ‖x‖ :=
      (hA' x).trans (add_le_add (mul_le_mul_of_nonneg_left h1 hM) le_rfl)
    have h4 : e * ‖A x‖ ≤ e * (M * p) + e * (M * w) * ‖v‖ + e * (e * ‖x‖) := by
      refine (mul_le_mul_of_nonneg_left h3 he.le).trans (le_of_eq (by ring))
    have h5 : e * (M * w) * ‖v‖ ≤ 1 / 2 * ‖v‖ := mul_le_mul_of_nonneg_right heM (norm_nonneg _)
    have he1' : e ≤ 1 := by linarith
    have h6 : e * (M * p) ≤ 1 * (M * p) := mul_le_mul_of_nonneg_right he1' (by positivity)
    have h7 : e * (e * ‖x‖) ≤ 1 * (e * ‖x‖) := mul_le_mul_of_nonneg_right he1' (by positivity)
    have h8 : 2 * e * ‖x‖ ≤ eps * ‖x‖ := mul_le_mul_of_nonneg_right hee hx
    have h9 : l * p = 2 * (‖lam‖ * p) + 2 * (M * p) := by simp only [l]; ring
    linarith
  have h1' : ‖T n x + A x‖ ≤ (1 + w * l) * p + w * (eps * ‖x‖) := by
    have := mul_le_mul_of_nonneg_left hv hw
    calc _ ≤ p + w * ‖v‖ := h1
      _ ≤ p + w * (l * p + eps * ‖x‖) := by linarith
      _ = _ := by ring
  -- the bound on `T x`
  have h2 : ‖T n x‖ ≤ (1 + M) * ‖T n x + A x‖ + eps * ‖x‖ := by
    have e : T n x = T n x + A x - A x := by abel
    calc ‖T n x‖ = ‖T n x + A x - A x‖ := congrArg _ e
      _ ≤ ‖T n x + A x‖ + ‖A x‖ := norm_sub_le _ _
      _ ≤ ‖T n x + A x‖ + (M * ‖T n x + A x‖ + eps * ‖x‖) := add_le_add le_rfl (hA x)
      _ = _ := by ring
  have h2' : ‖T n x‖ ≤ (1 + M) * ((1 + w * l) * p) + ((1 + M) * w + 1) * (eps * ‖x‖) := by
    have := mul_le_mul_of_nonneg_left h1' (show 0 ≤ 1 + M by linarith)
    calc _ ≤ _ := h2
      _ ≤ (1 + M) * ((1 + w * l) * p + w * (eps * ‖x‖)) + eps * ‖x‖ := by linarith
      _ = _ := by ring
  have h3 := (h0 x 0).1
  rw [map_zero, add_zero] at h3
  have h4 : ‖x‖ ≤ a1 * p + a2 * eps * ‖x‖ + K0 * q := by
    calc ‖x‖ ≤ K0 * (‖T n x‖ + q) := h3
      _ ≤ K0 * ((1 + M) * ((1 + w * l) * p) + ((1 + M) * w + 1) * (eps * ‖x‖) + q) := by
          gcongr
      _ = _ := by simp only [a1, a2]; ring
  have h5 : a2 * eps * ‖x‖ ≤ 1 / 2 * ‖x‖ := mul_le_mul_of_nonneg_right he1 hx
  have h6 : ‖x‖ ≤ 2 * (a1 + K0) * (p + q) := by
    have := mul_nonneg ha1 hq
    have := mul_nonneg hK0 hp
    nlinarith
  have h7 : eps * ‖x‖ ≤ ‖x‖ := by
    have := mul_le_mul_of_nonneg_right he2 hx
    linarith
  have h8 := mul_nonneg hl hq
  nlinarith

/-! ## 5. The compactness property -/

/-- The complement as an sc-operator on the constant space `V`. -/
def WOp : ScOperator (ScBanach.const V) F where
  lvl n := S.WL n
  incl_comm n v := (S.W_incl n v)

/-- `(x, v) ↦ (T + K) x + W v` for an sc⁺-operator `K`. -/
def plusOp (K : ScPlus E F) : ScOperator (E.prod (ScBanach.const V)) F :=
  (T + K.toScOperator).comp (E.prodFstOp (ScBanach.const V)) +
    S.WOp.comp (E.prodSndOp (ScBanach.const V))

lemma plusOp_apply (K : ScPlus E F) (n : ℕ) (p : E n × V) :
    S.plusOp K n p = T n p.1 + K.toScOperator n p.1 + S.W n p.2 := rfl

/-- **`(x, v) ↦ (T + K) x + W v` is Fredholm of index `dim C` on every level.** -/
theorem plusOp_isFredholm (K : ScPlus E F) (n : ℕ) :
    (S.plusOp K n).IsFredholm ∧ fredholmIndex (S.plusOp K n) = finrank ℝ C := by
  have hker : LinearMap.ker (S.plus n : E n × V →ₗ[ℝ] F n) =
      LinearMap.range (S.cPlus n : C →ₗ[ℝ] E n × V) := by
    ext p
    constructor
    · intro hp
      obtain ⟨e, he⟩ := S.plus_ker n p hp
      exact ⟨e, he.symm⟩
    · rintro ⟨e, rfl⟩
      exact S.plus_cPlus n e
  have htop : LinearMap.range (S.plus n : E n × V →ₗ[ℝ] F n) = ⊤ :=
    LinearMap.range_eq_top.2 (S.plus_surjective n)
  have hF : (S.plus n).IsFredholm := by
    refine isFredholm_of_banach _ ?_ ?_ ?_
    · change FiniteDimensional ℝ (LinearMap.ker (S.plus n : E n × V →ₗ[ℝ] F n))
      rw [hker]; infer_instance
    · change IsClosed (LinearMap.range (S.plus n : E n × V →ₗ[ℝ] F n) : Set (F n))
      rw [htop]; exact isClosed_univ
    · change (LinearMap.range (S.plus n : E n × V →ₗ[ℝ] F n)).CoFG
      rw [htop]; exact Submodule.CoFG.top
  have hinj : Injective (S.cPlus n : C →ₗ[ℝ] E n × V) := fun e e' h => by
    have := congrArg (S.ellPlus n) h
    simp only [ContinuousLinearMap.coe_coe, S.ellPlus_cPlus] at this
    exact this
  have hI : fredholmIndex (S.plus n) = finrank ℝ C := by
    unfold fredholmIndex linIndex
    rw [hker, LinearMap.finrank_range_of_inj hinj, htop]
    have : Subsingleton (F n ⧸ (⊤ : Submodule ℝ (F n))) := Submodule.Quotient.subsingleton_iff.2 rfl
    rw [Module.finrank_zero_of_subsingleton (R := ℝ) (M := F n ⧸ (⊤ : Submodule ℝ (F n)))]
    simp
  have hc : IsCompactOperator
      ((K.toScOperator n).comp (ContinuousLinearMap.fst ℝ (E n) V)) :=
    (K.isCompactOperator n).comp_clm _
  have e : S.plusOp K n =
      S.plus n + (K.toScOperator n).comp (ContinuousLinearMap.fst ℝ (E n) V) := by
    refine ContinuousLinearMap.ext fun p => ?_
    rw [plusOp_apply]
    change _ = T n p.1 + S.W n p.2 + K.toScOperator n p.1
    abel
  rw [e]
  exact ⟨isFredholm_add_isCompactOperator hF hc,
    (fredholmIndex_add_isCompactOperator hF hc).trans hI⟩

/-- **The compactness property from the uniform estimate**: the operators `T + K_j` vanish on
the constants, and `‖x‖ + ‖v‖ ≤ B (‖(T + K_j) x + W v‖ + ‖ℓ x‖)` on the levels `m`, `m + 1`.
Then `(T + K_j) h_j = y_j + z_j` with `h_j` bounded in `E_m`, `y_j → 0` in `F_m` and `z_j`
bounded in `F_{m+1}` gives a convergent subsequence of `h_j`. -/
theorem exists_subseq (K : ℕ → ScPlus E F) {m : ℕ}
    (hKc : ∀ j e, (K j).toScOperator m (S.c m e) = 0) {B : ℝ}
    (hB0 : ∀ j (x : E m) (v : V), ‖x‖ + ‖v‖ ≤
      B * (‖T m x + (K j).toScOperator m x + S.W m v‖ + ‖S.ellL m x‖))
    (hB1 : ∀ j (x : E (m + 1)) (v : V), ‖x‖ + ‖v‖ ≤
      B * (‖T (m + 1) x + (K j).toScOperator (m + 1) x + S.W (m + 1) v‖ + ‖S.ellL (m + 1) x‖))
    {h : ℕ → E m} {y : ℕ → F m} {z : ℕ → F (m + 1)} (hhb : ∃ M : ℝ, ∀ j, ‖h j‖ ≤ M)
    (hTh : ∀ j, T m (h j) + (K j).toScOperator m (h j) = y j + F.incl m (z j))
    (hy : Tendsto y atTop (𝓝 0)) (hz : ∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) :
    ∃ (h₀ : E m) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 h₀) := by
  have hle : ∀ {n : ℕ} (p : E n × V), ‖p‖ ≤ ‖p.1‖ + ‖p.2‖ := fun p =>
    max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  obtain ⟨M, hM⟩ := hhb
  obtain ⟨g₀, φ, hφ, hlim⟩ := exists_subseq_of_uniform_estimate
    (E := E.prod (ScBanach.const V)) (F := F) (V := C) (fun j => S.plusOp (K j))
    (S.cPlus m) (S.cPlus (m + 1))
    (fun e => Prod.ext (S.c_incl m e) rfl) (S.ellPlus m) (S.ellPlus_cPlus m)
    (fun j e => by
      rw [plusOp_apply]
      change T m (S.c m e) + (K j).toScOperator m (S.c m e) + S.W m 0 = 0
      rw [S.T_c_lvl, hKc, map_zero, add_zero, add_zero])
    (fun j => S.plusOp_isFredholm (K j) m) (fun j => S.plusOp_isFredholm (K j) (m + 1))
    (C := B) (fun j p => (hle p).trans (hB0 j p.1 p.2))
    (fun j p => (hle p).trans (hB1 j p.1 p.2))
    (h := fun j => (h j, (0 : V))) (y := y) (z := z)
    ⟨M, fun j => by
      have := hle (h j, (0 : V))
      rw [norm_zero, add_zero] at this
      exact this.trans (hM j)⟩
    (fun j => by rw [plusOp_apply, map_zero, add_zero]; exact hTh j) hy hz
  exact ⟨g₀.1, φ, hφ, (continuous_fst.tendsto g₀).comp hlim⟩

end G1xaCok

end GWMemoir
