import GWMemoir.G1WB2
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.RingTheory.Complex
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Local smooth branches of the weight function on the slices of `P(4, 6)`

On the slices `s₀(z) = (1, z)` and `s₁(z) = (z, 1)` the weight function `g1wLam` is, near every
point, the sum of `24` smooth branches of weight `1/24`.  Where a branch vanishes its real
derivative is `v ↦ conj(c v)`, `c ≠ 0`.

## Main definitions

* `g1wbConjMul c`: the real-linear map `v ↦ conj(c v)` of `ℂ`; `g1wbConjProd c`: the map
  `(v, w) ↦ (conj(c v), w)` of `ℂ²`.
* `G1wbRep i V σ`: the functions `σ_l`, smooth on `ℂ`, represent `g1wLam` along the slice `i` on
  the open set `V`, with weights `1/24`, and have the derivatives above at their zeros in `V`.

## Main results

* `det_g1wbConjMul`, `det_g1wbConjProd`: the determinants are `-|c|²`.
* `exists_g1wbRep`, `exists_g1wbRep_fin`: near every `z₀` there is such a representation, indexed
  by `Fin 4 × Fin 6` or by `Fin 24`.
* `G1wbRep.exists_zero_iff`, `G1wbRep.card_zero`: a branch vanishes at `z ∈ V` iff `z² = 1`
  (`i = 0`), `z³ = 1` (`i = 1`); then exactly two of the branches vanish at `z`.
* `G1wbRep.fderiv_zero`, `G1wbRep.fderiv_prod_zero`: the derivatives of `σ_l` and of
  `(z, w) ↦ (σ_l(z), w)` at a zero are bijective with negative determinant.
-/

open Set Function Topology Filter ComplexConjugate

open scoped ContDiff

noncomputable section

namespace GWMemoir

/-! ### The map `v ↦ conj(c v)` -/

/-- The real-linear map `v ↦ conj(c v)` of `ℂ`. -/
def g1wbConjMul (c : ℂ) : ℂ →L[ℝ] ℂ :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.mul ℝ ℂ c)

@[simp] theorem g1wbConjMul_apply (c v : ℂ) : g1wbConjMul c v = conj (c * v) := rfl

theorem neg_g1wbConjMul (c : ℂ) : -g1wbConjMul c = g1wbConjMul (-c) := by
  ext v
  simp

/-- **The determinant of `v ↦ conj(c v)` is `-|c|²`.** -/
theorem det_g1wbConjMul (c : ℂ) :
    LinearMap.det (g1wbConjMul c : ℂ →ₗ[ℝ] ℂ) = -‖c‖ ^ 2 := by
  have h : (g1wbConjMul c : ℂ →ₗ[ℝ] ℂ) =
      Complex.conjAe.toLinearMap ∘ₗ (Algebra.lmul ℝ ℂ c) := rfl
  rw [h, LinearMap.det_comp, Complex.det_conjAe]
  change -1 * Algebra.norm ℝ c = _
  rw [Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  ring

theorem det_g1wbConjMul_neg {c : ℂ} (hc : c ≠ 0) :
    LinearMap.det (g1wbConjMul c : ℂ →ₗ[ℝ] ℂ) < 0 := by
  rw [det_g1wbConjMul]
  have := norm_pos_iff.2 hc
  have : 0 < ‖c‖ ^ 2 := by positivity
  linarith

theorem bijective_g1wbConjMul {c : ℂ} (hc : c ≠ 0) : Bijective (g1wbConjMul c) :=
  (starRingAut (R := ℂ)).bijective.comp (mulLeft_bijective₀ c hc)

/-- The real-linear map `(v, w) ↦ (conj(c v), w)` of `ℂ²`. -/
def g1wbConjProd (c : ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (g1wbConjMul c).prodMap (ContinuousLinearMap.id ℝ ℂ)

@[simp] theorem g1wbConjProd_apply (c : ℂ) (p : ℂ × ℂ) :
    g1wbConjProd c p = (conj (c * p.1), p.2) := rfl

/-- **The determinant of `(v, w) ↦ (conj(c v), w)` is `-|c|²`.** -/
theorem det_g1wbConjProd (c : ℂ) :
    LinearMap.det (g1wbConjProd c : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) = -‖c‖ ^ 2 := by
  have h : (g1wbConjProd c : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) =
      (g1wbConjMul c : ℂ →ₗ[ℝ] ℂ).prodMap LinearMap.id := rfl
  rw [h, LinearMap.det_prodMap, det_g1wbConjMul, LinearMap.det_id, mul_one]

theorem det_g1wbConjProd_neg {c : ℂ} (hc : c ≠ 0) :
    LinearMap.det (g1wbConjProd c : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) < 0 := by
  rw [det_g1wbConjProd, ← det_g1wbConjMul]
  exact det_g1wbConjMul_neg hc

theorem bijective_g1wbConjProd {c : ℂ} (hc : c ≠ 0) : Bijective (g1wbConjProd c) :=
  (bijective_g1wbConjMul hc).prodMap bijective_id

/-! ### Local lists of roots along a slice -/

theorem g1wbRSl_of_pow_eq_one {i : Fin 2} {z : ℂ} (h : z ^ g1wbExp i = 1) :
    g1wbRSl i z = 1 / 2 := by
  have hz : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h (by fin_cases i <;> decide)
  fin_cases i
  · change ‖(1 : ℂ)‖ ^ 6 / (‖(1 : ℂ)‖ ^ 6 + ‖z‖ ^ 4) = 1 / 2
    rw [hz, norm_one]; norm_num
  · change ‖z‖ ^ 6 / (‖z‖ ^ 6 + ‖(1 : ℂ)‖ ^ 4) = 1 / 2
    rw [hz, norm_one]; norm_num

/-- The roots of unity listed as constant functions. -/
theorem g1wbEnum_one {n : ℕ} (hn : 0 < n) : ∃ U : Fin n → ℂ, G1wbEnum n 1 U := by
  have h := g1wbEnum_pow hn (one_ne_zero (α := ℂ))
  rw [one_pow] at h
  exact ⟨_, h⟩

/-- **Local lists of the roots along a slice.**  Near `z₀` there are smooth `U_k`, `T_j` listing
the fourth roots of `x` and the sixth roots of `y`, `(x, y) = s_i(z)`, except that no list is
needed where the cut-off vanishes; at the zeros `(U_k + T_j)/2` has a nonzero complex
derivative. -/
theorem g1wb_local_lists (i : Fin 2) (z₀ : ℂ) :
    ∃ (V : Set ℂ) (U : Fin 4 → ℂ → ℂ) (T : Fin 6 → ℂ → ℂ), IsOpen V ∧ z₀ ∈ V ∧
      (∀ k, ∀ z ∈ V, ContDiffAt ℝ ∞ (U k) z) ∧ (∀ j, ∀ z ∈ V, ContDiffAt ℝ ∞ (T j) z) ∧
      (∀ z ∈ V, G1wbEnum 4 (g1wbSl i z).1 (fun k => U k z) ∨ g1wbChi (g1wbRSl i z) = 0) ∧
      (∀ z ∈ V, G1wbEnum 6 (g1wbSl i z).2 (fun j => T j z) ∨ g1wbPsi (g1wbRSl i z) = 0) ∧
      ∀ z ∈ V, z ^ g1wbExp i = 1 → ∀ k j,
        ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt (fun w => (U k w + T j w) / 2) c z := by
  obtain ⟨A, hA⟩ := g1wbEnum_one (n := 4) (by norm_num)
  obtain ⟨B, hB⟩ := g1wbEnum_one (n := 6) (by norm_num)
  have hcont := (contDiff_g1wbRSl i).continuous
  fin_cases i
  · rcases eq_or_ne z₀ 0 with rfl | h0
    · refine ⟨{z | 3 / 4 < g1wbRSl 0 z}, fun k _ => A k, fun _ _ => 0,
        isOpen_lt continuous_const hcont, ?_, fun _ _ _ => contDiffAt_const,
        fun _ _ _ => contDiffAt_const, fun _ _ => Or.inl hA,
        fun z hz => Or.inr (g1wbPsi_eq_zero (le_of_lt hz)), fun z hz h => ?_⟩
      · change 3 / 4 < ‖(1 : ℂ)‖ ^ 6 / (‖(1 : ℂ)‖ ^ 6 + ‖(0 : ℂ)‖ ^ 4)
        rw [norm_one, norm_zero]; norm_num
      · have h1 : 3 / 4 < g1wbRSl 0 z := hz
        rw [g1wbRSl_of_pow_eq_one (i := 0) h] at h1
        norm_num at h1
    · obtain ⟨V, T, hV, hz₀, hV0, hTs, hTe, hTd⟩ := g1wb_local_root (n := 6) (by norm_num) h0
      refine ⟨V, fun k _ => A k, T, hV, hz₀, fun _ _ _ => contDiffAt_const, hTs,
        fun _ _ => Or.inl hA, fun z hz => Or.inl (hTe z hz), fun z hz _ k j =>
          ⟨_, ?_, ((hTd j z hz).const_add (A k)).div_const 2⟩⟩
      have hT0 : T j z ≠ 0 := fun h => hV0 z hz (by
        rw [← ((hTe z hz).2 (T j z)).2 ⟨j, rfl⟩, h]; norm_num)
      exact div_ne_zero (div_ne_zero hT0 (mul_ne_zero (by norm_num) (hV0 z hz))) two_ne_zero
  · rcases eq_or_ne z₀ 0 with rfl | h0
    · refine ⟨{z | g1wbRSl 1 z < 1 / 4}, fun _ _ => 0, fun j _ => B j,
        isOpen_lt hcont continuous_const, ?_, fun _ _ _ => contDiffAt_const,
        fun _ _ _ => contDiffAt_const, fun z hz => Or.inr (g1wbChi_eq_zero (le_of_lt hz)),
        fun _ _ => Or.inl hB, fun z hz h => ?_⟩
      · change ‖(0 : ℂ)‖ ^ 6 / (‖(0 : ℂ)‖ ^ 6 + ‖(1 : ℂ)‖ ^ 4) < 1 / 4
        rw [norm_one, norm_zero]; norm_num
      · have h1 : g1wbRSl 1 z < 1 / 4 := hz
        rw [g1wbRSl_of_pow_eq_one (i := 1) h] at h1
        norm_num at h1
    · obtain ⟨V, U, hV, hz₀, hV0, hUs, hUe, hUd⟩ := g1wb_local_root (n := 4) (by norm_num) h0
      refine ⟨V, U, fun j _ => B j, hV, hz₀, hUs, fun _ _ _ => contDiffAt_const,
        fun z hz => Or.inl (hUe z hz), fun _ _ => Or.inl hB, fun z hz _ k j =>
          ⟨_, ?_, ((hUd k z hz).add_const (B j)).div_const 2⟩⟩
      have hU0 : U k z ≠ 0 := fun h => hV0 z hz (by
        rw [← ((hUe z hz).2 (U k z)).2 ⟨k, rfl⟩, h]; norm_num)
      exact div_ne_zero (div_ne_zero hU0 (mul_ne_zero (by norm_num) (hV0 z hz))) two_ne_zero

/-! ### Extension by a cut-off -/

/-- Near a point of an open set `V` there is a smooth factor equal to `1` near the point which makes
every function smooth on `V` smooth on `ℂ`. -/
theorem g1wb_cutoff {V : Set ℂ} (hV : IsOpen V) {z₀ : ℂ} (h0 : z₀ ∈ V) :
    ∃ (b : ℂ → ℝ) (W : Set ℂ), IsOpen W ∧ z₀ ∈ W ∧ W ⊆ V ∧ (∀ z ∈ W, b z = 1) ∧
      ∀ f : ℂ → ℂ, (∀ z ∈ V, ContDiffAt ℝ ∞ f z) → ContDiff ℝ ∞ fun z => (b z : ℂ) * f z := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV z₀ h0
  let B : ContDiffBump z₀ := ⟨ε / 3, ε / 2, by positivity, by linarith⟩
  have hB : ContDiff ℝ ∞ B := B.contDiff
  refine ⟨B, Metric.ball z₀ (ε / 3), Metric.isOpen_ball, Metric.mem_ball_self (by positivity),
    (Metric.ball_subset_ball (by linarith)).trans hball,
    fun z hz => B.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), fun f hf => ?_⟩
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ V
  · exact (Complex.ofRealCLM.contDiff.comp hB).contDiffAt.mul (hf z hz)
  · have h1 : z ∉ tsupport B := fun h => hz (hball (by
      rw [B.tsupport_eq] at h
      exact Metric.closedBall_subset_ball (show ε / 2 < ε by linarith) h))
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1] with w hw
    rw [hw]
    simp

/-! ### Representations by smooth branches -/

open scoped Classical in
/-- **A local representation of the weight function along the slice `i`** on the open set `V` by
functions `σ_l`, smooth on `ℂ`, of weight `1/24` each; at a zero in `V` the real derivative of
`σ_l` is `v ↦ conj(c v)` with `c ≠ 0`. -/
structure G1wbRep {ι : Type*} [Fintype ι] (i : Fin 2) (V : Set ℂ) (σ : ι → ℂ → ℂ) : Prop where
  isOpen : IsOpen V
  smooth : ∀ l, ContDiff ℝ ∞ (σ l)
  rep : ∀ z ∈ V, ∀ v, g1wLam (g1wbSl i z).1 (g1wbSl i z).2 v =
    ∑ l, if v = σ l z then (1 / 24 : ℚ≥0) else 0
  deriv : ∀ z ∈ V, ∀ l, σ l z = 0 → ∃ c : ℂ, c ≠ 0 ∧ HasFDerivAt (σ l) (g1wbConjMul c) z

/-- **Local smooth branches**: near every point of a slice the weight function has a
representation by `24` smooth branches of weight `1/24`. -/
theorem exists_g1wbRep (i : Fin 2) (z₀ : ℂ) :
    ∃ (V : Set ℂ) (σ : Fin 4 × Fin 6 → ℂ → ℂ), z₀ ∈ V ∧ G1wbRep i V σ := by
  obtain ⟨V, U, T, hV, hz₀, hUs, hTs, hUe, hTe, hd⟩ := g1wb_local_lists i z₀
  obtain ⟨b, W, hW, hzW, hWV, hb, hbs⟩ := g1wb_cutoff hV hz₀
  let s : Fin 4 × Fin 6 → ℂ → ℂ := fun l z =>
    g1wS (g1wbSl i z).1 (g1wbSl i z).2 (U l.1 z) (T l.2 z)
  have hs : ∀ l, ∀ z ∈ V, ContDiffAt ℝ ∞ (s l) z := fun l z hz => by
    have h1 : ContDiffAt ℝ ∞ (fun z => (g1wbChi (g1wbRSl i z) : ℂ)) z :=
      (Complex.ofRealCLM.contDiff.comp
        (contDiff_g1wbChi.comp (contDiff_g1wbRSl i))).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun z => (g1wbPsi (g1wbRSl i z) : ℂ)) z :=
      (Complex.ofRealCLM.contDiff.comp
        (contDiff_g1wbPsi.comp (contDiff_g1wbRSl i))).contDiffAt
    have h3 := (h1.mul (hUs l.1 z hz)).add (h2.mul (hTs l.2 z hz))
    exact contDiffAt_const.mul (Complex.conjCLE.contDiff.contDiffAt.comp z h3)
  have hσ : ∀ l, ∀ z ∈ W, (b z : ℂ) * s l z = s l z := fun l z hz => by
    rw [hb z hz, Complex.ofReal_one, one_mul]
  refine ⟨W, fun l z => (b z : ℂ) * s l z, hzW, hW, fun l => hbs _ (hs l), fun z hz v => ?_,
    fun z hz l h0 => ?_⟩
  · rw [g1wLam_eq_sum (hUe z (hWV hz)) (hTe z (hWV hz)) v]
    exact Finset.sum_congr rfl fun l _ => by rw [hσ l z hz]
  · -- the point is a zero of the weight function
    change (b z : ℂ) * s l z = 0 at h0
    rw [hσ l z hz] at h0
    have hpos : 0 < g1wLam (g1wbSl i z).1 (g1wbSl i z).2 0 := by
      rw [g1wLam_eq_sum (hUe z (hWV hz)) (hTe z (hWV hz)) 0, Finset.sum_pos_iff]
      refine ⟨l, Finset.mem_univ l, ?_⟩
      rw [if_pos h0.symm]; norm_num
    have hz1 := (g1wLam_zero_pos_slice_iff i z).1 hpos
    obtain ⟨c, hc, hcd⟩ := hd z (hWV hz) hz1 l.1 l.2
    refine ⟨c, hc, ?_⟩
    have hr : g1wbRSl i z = 1 / 2 := g1wbRSl_of_pow_eq_one hz1
    have hcont := (contDiff_g1wbRSl i).continuous.continuousAt (x := z)
    have hr1 : ∀ᶠ w in 𝓝 z, 1 / 3 < g1wbRSl i w :=
      hcont.eventually (lt_mem_nhds (by rw [hr]; norm_num))
    have hr2 : ∀ᶠ w in 𝓝 z, g1wbRSl i w < 2 / 3 :=
      hcont.eventually (gt_mem_nhds (by rw [hr]; norm_num))
    have h1 : HasFDerivAt (fun w => conj ((U l.1 w + T l.2 w) / 2)) (g1wbConjMul c) z := by
      have h2 := Complex.conjCLE.hasFDerivAt.comp z hcd.complexToReal_fderiv
      refine h2.congr_fderiv ?_
      ext v
      simp
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hr1, hr2, hW.mem_nhds hz] with w hw1 hw2 hw3
    rw [hσ l w hw3]
    change 1 / 2 * conj ((g1wbChi (g1wbRSl i w) : ℂ) * U l.1 w +
      (g1wbPsi (g1wbRSl i w) : ℂ) * T l.2 w) = _
    rw [g1wbChi_eq_one hw1.le, g1wbPsi_eq_one hw2.le, Complex.ofReal_one, one_mul, one_mul,
      map_div₀, Complex.conj_ofNat]
    ring

namespace G1wbRep

variable {ι : Type*} [Fintype ι] {i : Fin 2} {V : Set ℂ} {σ : ι → ℂ → ℂ}

/-- Restriction to a smaller open set. -/
theorem mono (h : G1wbRep i V σ) {V' : Set ℂ} (hV' : IsOpen V') (hsub : V' ⊆ V) :
    G1wbRep i V' σ :=
  ⟨hV', h.smooth, fun z hz => h.rep z (hsub hz), fun z hz => h.deriv z (hsub hz)⟩

/-- Change of the index set. -/
theorem reindex {κ : Type*} [Fintype κ] (h : G1wbRep i V σ) (e : κ ≃ ι) :
    G1wbRep i V fun k => σ (e k) :=
  ⟨h.isOpen, fun k => h.smooth (e k), fun z hz v => by
    rw [h.rep z hz v]
    exact (Equiv.sum_comp e fun l => if v = σ l z then (1 / 24 : ℚ≥0) else 0).symm,
    fun z hz k => h.deriv z hz (e k)⟩

/-- The values of the branches have positive weight. -/
theorem pos (h : G1wbRep i V σ) {z : ℂ} (hz : z ∈ V) (l : ι) :
    0 < g1wLam (g1wbSl i z).1 (g1wbSl i z).2 (σ l z) := by
  classical
  rw [h.rep z hz, Finset.sum_pos_iff]
  exact ⟨l, Finset.mem_univ l, by rw [if_pos rfl]; norm_num⟩

/-- A value has positive weight iff it is the value of a branch. -/
theorem pos_iff (h : G1wbRep i V σ) {z : ℂ} (hz : z ∈ V) (v : ℂ) :
    0 < g1wLam (g1wbSl i z).1 (g1wbSl i z).2 v ↔ ∃ l, v = σ l z := by
  classical
  constructor
  · intro hv
    rw [h.rep z hz, Finset.sum_pos_iff] at hv
    obtain ⟨l, -, hl⟩ := hv
    refine ⟨l, by_contra fun hne => ?_⟩
    rw [if_neg hne] at hl
    exact lt_irrefl _ hl
  · rintro ⟨l, rfl⟩
    exact h.pos hz l

/-- **`ρ |σ_l| ≤ 1` on `V`.** -/
theorem rho_mul_norm_le (h : G1wbRep i V σ) {z : ℂ} (hz : z ∈ V) (l : ι) :
    g1wbRho (g1wbSl i z).1 (g1wbSl i z).2 * ‖σ l z‖ ≤ 1 :=
  g1wbRho_mul_norm_le_of_g1wLam_pos (h.pos hz l)

/-- **The zeros of the branches in `V`**: some branch vanishes at `z` iff `z² = 1` (`i = 0`),
`z³ = 1` (`i = 1`). -/
theorem exists_zero_iff (h : G1wbRep i V σ) {z : ℂ} (hz : z ∈ V) :
    (∃ l, σ l z = 0) ↔ z ^ g1wbExp i = 1 := by
  rw [← g1wLam_zero_pos_slice_iff i z, h.pos_iff hz]
  exact exists_congr fun l => eq_comm

open scoped Classical in
/-- **The number of vanishing branches is `2` at a zero.** -/
theorem card_zero {z : ℂ} (h : G1wbRep i V σ) (hz : z ∈ V)
    (h1 : z ^ g1wbExp i = 1) : (Finset.univ.filter fun l => σ l z = 0).card = 2 := by
  classical
  have h2 := h.rep z hz 0
  rw [g1wLam_zero_slice, if_pos h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h2
  have h3 : (((Finset.univ.filter fun l => (0 : ℂ) = σ l z).card : ℕ) : ℚ≥0) = (2 : ℕ) := by
    have h4 : (2 / 24 : ℚ≥0) * 24 = _ * (1 / 24) * 24 := congrArg (fun q : ℚ≥0 => q * 24) h2
    rw [div_mul_cancel₀ _ (by norm_num), mul_assoc, div_mul_cancel₀ _ (by norm_num), mul_one] at h4
    exact h4.symm
  rw [← Nat.cast_injective h3]
  exact congrArg Finset.card (Finset.filter_congr fun l _ => eq_comm)

/-- **The derivative of a vanishing branch** is bijective with negative determinant. -/
theorem fderiv_zero (h : G1wbRep i V σ) {z : ℂ} (hz : z ∈ V) {l : ι} (h0 : σ l z = 0) :
    Bijective (fderiv ℝ (σ l) z) ∧
      LinearMap.det (fderiv ℝ (σ l) z : ℂ →ₗ[ℝ] ℂ) < 0 := by
  obtain ⟨c, hc, hd⟩ := h.deriv z hz l h0
  rw [hd.fderiv]
  exact ⟨bijective_g1wbConjMul hc, det_g1wbConjMul_neg hc⟩

/-- The derivative of `(z, w) ↦ (σ_l(z), w)` at a zero of `σ_l`. -/
theorem hasFDerivAt_prod (h : G1wbRep i V σ) {z : ℂ} (hz : z ∈ V) {l : ι} (h0 : σ l z = 0)
    (w : ℂ) : ∃ c : ℂ, c ≠ 0 ∧
      HasFDerivAt (fun p : ℂ × ℂ => (σ l p.1, p.2)) (g1wbConjProd c) (z, w) := by
  obtain ⟨c, hc, hd⟩ := h.deriv z hz l h0
  exact ⟨c, hc, HasFDerivAt.prodMap (z, w) hd (hasFDerivAt_id w)⟩

/-- The derivative of `(z, w) ↦ (-σ_l(z), w)`, the difference of `(z, w) ↦ (0, w)` and the branch
`(σ_l, 0)`, at a zero of `σ_l`. -/
theorem hasFDerivAt_prod_neg (h : G1wbRep i V σ) {z : ℂ} (hz : z ∈ V) {l : ι} (h0 : σ l z = 0)
    (w : ℂ) : ∃ c : ℂ, c ≠ 0 ∧
      HasFDerivAt (fun p : ℂ × ℂ => (-σ l p.1, p.2)) (g1wbConjProd c) (z, w) := by
  obtain ⟨c, hc, hd⟩ := h.deriv z hz l h0
  have h1 : HasFDerivAt (fun z => -σ l z) (g1wbConjMul (-c)) z := by
    rw [← neg_g1wbConjMul]
    exact hd.neg
  exact ⟨-c, neg_ne_zero.2 hc, HasFDerivAt.prodMap (z, w) h1 (hasFDerivAt_id w)⟩

/-- **The map `(z, w) ↦ (σ_l(z), w)`** at a zero of `σ_l`: the derivative is bijective with
negative determinant. -/
theorem fderiv_prod_zero (h : G1wbRep i V σ) {z : ℂ} (hz : z ∈ V) {l : ι} (h0 : σ l z = 0)
    (w : ℂ) : Bijective (fderiv ℝ (fun p : ℂ × ℂ => (σ l p.1, p.2)) (z, w)) ∧
      LinearMap.det (fderiv ℝ (fun p : ℂ × ℂ => (σ l p.1, p.2)) (z, w) :
        ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) < 0 := by
  obtain ⟨c, hc, hd⟩ := h.hasFDerivAt_prod hz h0 w
  rw [hd.fderiv]
  exact ⟨bijective_g1wbConjProd hc, det_g1wbConjProd_neg hc⟩

/-- **The map `(z, w) ↦ (-σ_l(z), w)`** at a zero of `σ_l`: the derivative is bijective with
negative determinant. -/
theorem fderiv_prod_neg_zero (h : G1wbRep i V σ) {z : ℂ} (hz : z ∈ V) {l : ι} (h0 : σ l z = 0)
    (w : ℂ) : Bijective (fderiv ℝ (fun p : ℂ × ℂ => (-σ l p.1, p.2)) (z, w)) ∧
      LinearMap.det (fderiv ℝ (fun p : ℂ × ℂ => (-σ l p.1, p.2)) (z, w) :
        ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) < 0 := by
  obtain ⟨c, hc, hd⟩ := h.hasFDerivAt_prod_neg hz h0 w
  rw [hd.fderiv]
  exact ⟨bijective_g1wbConjProd hc, det_g1wbConjProd_neg hc⟩

end G1wbRep

/-- **Local smooth branches**, indexed by `Fin 24`. -/
theorem exists_g1wbRep_fin (i : Fin 2) (z₀ : ℂ) :
    ∃ (V : Set ℂ) (σ : Fin 24 → ℂ → ℂ), z₀ ∈ V ∧ G1wbRep i V σ := by
  obtain ⟨V, σ, hz, h⟩ := exists_g1wbRep i z₀
  exact ⟨V, _, hz, h.reindex (finProdFinEquiv (m := 4) (n := 6)).symm⟩

/-- The weights `1/24` add up to `1`. -/
theorem sum_g1wb_weights : ∑ _l : Fin 24, (1 / 24 : ℚ≥0) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

end GWMemoir
