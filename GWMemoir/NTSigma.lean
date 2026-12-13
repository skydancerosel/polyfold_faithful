import GWMemoir.P1NCRKer

/-!
# Holomorphic vector fields on `S²` with prescribed values at up to three points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 4 (pp. 101–128):
the stabilization points `σ` of a chart are removed with the holomorphic vector fields of the
main components, which needs the evaluation of these fields at the points of `σ` to be onto.

The holomorphic vector fields on `S²` are the quadratic fields `p1ncPoly a b c`
(`(a + b z + c z²) ∂_z` in the chart `z = σ`, `-c` at `pt 2` in the chart `w = 1/z`,
`GWMemoir.P1NCRKer`).

## Main results

* `ntEv y : ℂ³ → (E2)^m`: the values of `p1ncPoly a b c` at the points `y i`; it is `ℝ`-linear.
* **`nt_sl2_onto`**: for `m ≤ 3` distinct points `y i ∈ S²` (any of them may be `pt 2`) and any
  values `v i`, some quadratic field takes the value `v i` at `y i` (Lagrange interpolation in
  the chart `σ`, the value at `pt 2` determining the coefficient `c`).
* **`nt_sl2_finrank`**: the fields vanishing at the points `y i` form a real subspace of
  dimension `6 − 2 m`.
-/

set_option linter.unusedSectionVars false

open Function Module Polynomial

noncomputable section

namespace GWMemoir

lemma nt_p1ncPoly_add (a b c a' b' c' : ℂ) (y : S2) :
    p1ncPoly (a + a') (b + b') (c + c') y = p1ncPoly a b c y + p1ncPoly a' b' c' y := by
  by_cases hy : y = pt 2
  · subst hy
    simp only [p1ncPoly_pt2, neg_add, map_add]
  · rw [p1ncPoly_of_ne _ _ _ hy, p1ncPoly_of_ne _ _ _ hy, p1ncPoly_of_ne _ _ _ hy, ← map_add]
    congr 1
    ring

lemma nt_p1ncPoly_smul (r : ℝ) (a b c : ℂ) (y : S2) :
    p1ncPoly (r • a) (r • b) (r • c) y = r • p1ncPoly a b c y := by
  by_cases hy : y = pt 2
  · subst hy
    rw [p1ncPoly_pt2, p1ncPoly_pt2, ← map_smul, smul_neg]
  · rw [p1ncPoly_of_ne _ _ _ hy, p1ncPoly_of_ne _ _ _ hy, ← map_smul]
    congr 1
    simp only [Complex.real_smul]
    ring

/-- The values of the quadratic field `p1ncPoly a b c` at the points `y i`. -/
def ntEv {m : ℕ} (y : Fin m → S2) : (ℂ × ℂ × ℂ) →ₗ[ℝ] (Fin m → E2) where
  toFun p i := p1ncPoly p.1 p.2.1 p.2.2 (y i)
  map_add' _ _ := funext fun i => nt_p1ncPoly_add _ _ _ _ _ _ (y i)
  map_smul' r _ := funext fun i => nt_p1ncPoly_smul r _ _ _ (y i)

lemma ntEv_apply {m : ℕ} (y : Fin m → S2) (a b c : ℂ) (i : Fin m) :
    ntEv y (a, b, c) i = p1ncPoly a b c (y i) := rfl

/-- The value at a point `y ≠ pt 2` from its reading in the chart `σ`. -/
lemma nt_p1ncPoly_eq_of_ne {y : S2} (hy : y ≠ pt 2) {v : E2} {a b c : ℂ}
    (h : a + b * sig y + c * sig y ^ 2 = DsigS 1 (by norm_num) y v) : p1ncPoly a b c y = v := by
  rw [p1ncPoly_of_ne a b c hy, h]
  exact DtauS_DsigS' (s := 1) (by norm_num) ((mem_sig_source_iff _).2 hy) v

/-- The value at `pt 2` from its reading in the chart `1/σ`. -/
lemma nt_p1ncPoly_eq_pt2 {v : E2} {a b c : ℂ} (h : -c = DsigS (-1) (by norm_num) (pt 2) v) :
    p1ncPoly a b c (pt 2) = v := by
  rw [p1ncPoly_pt2, h]
  have e := DtauS_DsigS (-1) (by norm_num) 0 v
  rwa [holChart_neg_symm_zero] at e

lemma nt_natDegree_lt {P : ℂ[X]} {n : ℕ} (hn : 0 < n) (h : P.degree < n) : P.natDegree < n := by
  by_cases hP : P = 0
  · simpa [hP] using hn
  · exact (natDegree_lt_iff_degree_lt hP).2 h

/-- **The evaluation of the holomorphic vector fields at `m ≤ 3` distinct points of `S²` is
onto**: some quadratic field `p1ncPoly a b c` takes the prescribed values `v i` at `y i`. -/
theorem nt_sl2_onto {m : ℕ} (hm : m ≤ 3) {y : Fin m → S2} (hy : Injective y) (v : Fin m → E2) :
    ∃ a b c : ℂ, ∀ i, p1ncPoly a b c (y i) = v i := by
  classical
  set z : Fin m → ℂ := fun i => sig (y i) with hz
  have hinj : ∀ s : Finset (Fin m), (∀ i ∈ s, y i ≠ pt 2) → Set.InjOn z s := by
    intro s hs i hi j hj hij
    exact hy (sig.injOn ((mem_sig_source_iff _).2 (hs i hi)) ((mem_sig_source_iff _).2 (hs j hj))
      hij)
  by_cases h2 : ∃ i₀, y i₀ = pt 2
  · obtain ⟨i₀, hi₀⟩ := h2
    have hne : ∀ i, i ≠ i₀ → y i ≠ pt 2 := fun i hi h => hi (hy (h.trans hi₀.symm))
    set s := Finset.univ.erase i₀
    have hzs : Set.InjOn z s :=
      hinj s fun i hi => hne i (Finset.mem_erase.1 hi).1
    set c : ℂ := -DsigS (-1) (by norm_num) (pt 2) (v i₀)
    set r : Fin m → ℂ := fun i => DsigS 1 (by norm_num) (y i) (v i) - c * z i ^ 2
    set P := Lagrange.interpolate s z r
    have hs : s.card ≤ 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hdeg : P.natDegree < 2 := by
      refine nt_natDegree_lt (by norm_num) ((Lagrange.degree_interpolate_lt r hzs).trans_le ?_)
      exact_mod_cast hs
    refine ⟨P.coeff 0, P.coeff 1, c, fun i => ?_⟩
    by_cases hi : i = i₀
    · subst hi
      rw [hi₀]
      exact nt_p1ncPoly_eq_pt2 (neg_neg _)
    · apply nt_p1ncPoly_eq_of_ne (hne i hi)
      have he := Lagrange.eval_interpolate_at_node r hzs
        (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)
      rw [eval_eq_sum_range' hdeg] at he
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one,
        zero_add, r] at he
      change P.coeff 0 + P.coeff 1 * z i + c * z i ^ 2 = _
      linear_combination he
  · push Not at h2
    have hzs : Set.InjOn z (Finset.univ : Finset (Fin m)) := hinj _ fun i _ => h2 i
    set r : Fin m → ℂ := fun i => DsigS 1 (by norm_num) (y i) (v i)
    set P := Lagrange.interpolate Finset.univ z r
    have hdeg : P.natDegree < 3 := by
      refine nt_natDegree_lt (by norm_num) ((Lagrange.degree_interpolate_lt r hzs).trans_le ?_)
      rw [Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hm
    refine ⟨P.coeff 0, P.coeff 1, P.coeff 2, fun i => ?_⟩
    apply nt_p1ncPoly_eq_of_ne (h2 i)
    have he := Lagrange.eval_interpolate_at_node r hzs (Finset.mem_univ i)
    rw [eval_eq_sum_range' hdeg] at he
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one,
      zero_add, r] at he
    change P.coeff 0 + P.coeff 1 * z i + P.coeff 2 * z i ^ 2 = _
    linear_combination he

/-- The same with the smoothness of the field (`P1NCSm`, `p1ncPoly_sm`) and its
holomorphy along `u₀` (`P1NCHol`, `p1ncPoly_hol`). -/
theorem nt_sl2_onto' {m : ℕ} (hm : m ≤ 3) {y : Fin m → S2} (hy : Injective y)
    (v : Fin m → E2) :
    ∃ a b c : ℂ, P1NCSm (p1ncPoly a b c) ∧ P1NCHol (p1ncExt (p1ncPoly a b c)) ∧
      ∀ i, p1ncPoly a b c (y i) = v i := by
  obtain ⟨a, b, c, h⟩ := nt_sl2_onto hm hy v
  exact ⟨a, b, c, p1ncPoly_sm a b c, p1ncPoly_hol a b c, h⟩

lemma ntEv_surjective {m : ℕ} (hm : m ≤ 3) {y : Fin m → S2} (hy : Injective y) :
    Surjective (ntEv y) := fun v => by
  obtain ⟨a, b, c, h⟩ := nt_sl2_onto hm hy v
  exact ⟨(a, b, c), funext h⟩

lemma mem_ker_ntEv {m : ℕ} (y : Fin m → S2) (a b c : ℂ) :
    (a, b, c) ∈ LinearMap.ker (ntEv y) ↔ ∀ i, p1ncPoly a b c (y i) = 0 := by
  rw [LinearMap.mem_ker, funext_iff]
  rfl

/-- **The fields vanishing at `m ≤ 3` distinct points** form a real subspace of dimension
`6 − 2 m`. -/
theorem nt_sl2_finrank {m : ℕ} (hm : m ≤ 3) {y : Fin m → S2} (hy : Injective y) :
    finrank ℝ (LinearMap.ker (ntEv y)) = 6 - 2 * m := by
  have h := LinearMap.finrank_range_add_finrank_ker (ntEv y)
  rw [LinearMap.range_eq_top.2 (ntEv_surjective hm hy), finrank_top, Module.finrank_pi_fintype,
    finrank_euclideanSpace_fin, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Module.finrank_prod, Module.finrank_prod, Complex.finrank_real_complex] at h
  omega

end GWMemoir
