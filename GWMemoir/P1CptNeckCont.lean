import GWMemoir.P1CptNeck
import GWMemoir.NTSec
import GWMemoir.LevelsNodesFredholm

/-!
# Continuity of the cut-off neck reading, `a = 0` included

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the splicing and the
cut-off `β_a` of (2.2)) and §3.1 (p. 66: the neck blocks of `H^{3,δ₀}_c`), for the nodal charts on
trees of spheres (`NTChart`, neck blocks `neckBlock` of `blocks`, weights `δ` with `δ₀ < 2π`, e.g.
`nodeWeights`).

For a smooth family `Φ : P × ℂ → ℝ` (a coordinate of a family of maps of the main component read
in a chart, `P` finite-dimensional), the neck block of its reading on a ghost component,

  `(c, p) ↦ ρ_{c, Φ(p,·)} = (Φ(p, c e^{2π(s+it)}) - Φ(p, 0)) st(s) β(s - m(c))`,

`m(c) = -log|c| / 4π + m₀` (`= R/2 + m₀` for `|c| = e^{-2πR}`), is continuous into
`H^{3,δ₀}(ℝ × S¹)` on all of `ℂ × P`, with value `0` at `c = 0`.

## Contents

* `dirJ`, `ntDirJ`, **`ntDirBound_of_family`**: a smooth family `Φ(p, ·)`, `p` in a compact `K`,
  satisfies `NTDirBound r M` with one `M`; `exists_ntDirBound` (witness).
* **`nt_neck_tail_tendsto`**: `sup_{p ∈ K} ‖ρ_{c, Φ(p,·)}‖_{H^{3,δ}} → 0` as `c → 0`
  (`TendstoUniformlyOn`), `0 ≤ δ < 2π`, cut-off centred at `m(c) = -log|c| / 4π + m₀` (`ntM`);
  the rate is `|c|^{(2π - δ)/4π}`, i.e. `e^{(δ-2π)R/2}`.
* `DvJ`, `pD_slice`, **`continuous_pD_slice`**: for `Ξ` smooth on `Q × ℝ²`, the derivatives
  `∂_s^a ∂_t^b` of the slices `Ξ(q, ·)` are jointly continuous in `(q, x)`.
* `pD_eq_zero_of_bdd`, `En_le_of_sup`, **`continuousAt_toH_param`**: a family of test functions
  with locally uniformly bounded supports and jointly continuous derivatives up to order `k` is
  continuous into `H^{k,δ}`.
* **`nt_cutoff_reading_continuous`**: the continuity of `(c, p) ↦ ρ_{c, Φ(p,·)}` into
  `H^{3,δ₀}`, `0 ≤ δ₀ < 2π`, at `c = 0` by the neck tail lemma `nt_neck_tail_tendsto`.
* For a chart `C : NTChart T c` (neck block space `H^{3, C.δ 0}`) and for `nodeWeights`:
  `nt_neck_tail_tendsto_chart`, `nt_cutoff_reading_continuous_chart`,
  `nt_neck_tail_tendsto_nodeWeights`; `continuous_blocks_iff`: a map into the block space is
  continuous iff all its disc and neck blocks are.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Uniformity Manifold
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open SobAlg Neck

/-! ## 1. Compact families and the neck tail lemma -/

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The joint form of `dirH`: `(p, w) ↦ dΦ(p, w)(0, c w)`. -/
def dirJ (c : ℂ) (Φ : P × ℂ → ℝ) (x : P × ℂ) : ℝ := fderiv ℝ Φ x (0, c * x.2)

lemma contDiff_dirJ {Φ : P × ℂ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (c : ℂ) : ContDiff ℝ ∞ (dirJ c Φ) :=
  (hΦ.fderiv_right (m := ∞) le_rfl).clm_apply
    (contDiff_const.prodMk (contDiff_const.mul contDiff_snd))

lemma dirJ_zero (c : ℂ) (Φ : P × ℂ → ℝ) (p : P) : dirJ c Φ (p, 0) = 0 := by
  simp only [dirJ, mul_zero]
  rw [Prod.mk_zero_zero, map_zero]

/-- `dirH` on the slice `w ↦ Φ(p, w)` is `dirJ` restricted to the slice. -/
lemma dirH_slice {Φ : P × ℂ → ℝ} (hΦ : Differentiable ℝ Φ) (c : ℂ) (p : P) :
    dirH c (fun w => Φ (p, w)) = fun w => dirJ c Φ (p, w) := by
  funext w
  simp only [dirH, dirJ]
  have h : HasFDerivAt (fun w => Φ (p, w)) ((fderiv ℝ Φ (p, w)).comp
      ((0 : ℂ →L[ℝ] P).prod (ContinuousLinearMap.id ℝ ℂ))) w :=
    (hΦ (p, w)).hasFDerivAt.comp w ((hasFDerivAt_const p w).prodMk (hasFDerivAt_id w))
  rw [h.fderiv]
  rfl

/-- The joint form of `ntDir`. -/
def ntDirJ (a b : ℕ) (Φ : P × ℂ → ℝ) : P × ℂ → ℝ :=
  (dirJ (2 * Real.pi))^[a] ((dirJ (2 * Real.pi * Complex.I))^[b] Φ)

lemma contDiff_iterate_dirJ {Φ : P × ℂ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (c : ℂ) :
    ∀ n, ContDiff ℝ ∞ ((dirJ c)^[n] Φ)
  | 0 => hΦ
  | n + 1 => by
    rw [Function.iterate_succ_apply']; exact contDiff_dirJ (contDiff_iterate_dirJ hΦ c n) c

lemma contDiff_ntDirJ {Φ : P × ℂ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (a b : ℕ) :
    ContDiff ℝ ∞ (ntDirJ a b Φ) :=
  contDiff_iterate_dirJ (contDiff_iterate_dirJ hΦ _ b) _ a

lemma iterate_dirH_slice {Φ : P × ℂ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (c : ℂ) (p : P) :
    ∀ n, (dirH c)^[n] (fun w => Φ (p, w)) = fun w => (dirJ c)^[n] Φ (p, w)
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', iterate_dirH_slice hΦ c p n,
      dirH_slice ((contDiff_iterate_dirJ hΦ c n).differentiable (by simp)),
      Function.iterate_succ_apply']

lemma ntDir_slice {Φ : P × ℂ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (a b : ℕ) (p : P) :
    ntDir a b (fun w => Φ (p, w)) = fun w => ntDirJ a b Φ (p, w) := by
  rw [ntDir, iterate_dirH_slice hΦ, iterate_dirH_slice (contDiff_iterate_dirJ hΦ _ b)]
  rfl

lemma contDiff_slice {Φ : P × ℂ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (p : P) :
    ContDiff ℝ ∞ fun w => Φ (p, w) :=
  hΦ.comp (contDiff_const.prodMk contDiff_id)

/-- **A compact family satisfies `NTDirBound` uniformly**: for `Φ` smooth on `P × ℂ` and `K ⊆ P`
compact there is one `M` with `NTDirBound r M (Φ(p, ·))` for all `p ∈ K`. -/
theorem ntDirBound_of_family {Φ : P × ℂ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {K : Set P}
    (hK : IsCompact K) (r : ℝ) : ∃ M, 0 ≤ M ∧ ∀ p ∈ K, NTDirBound r M fun w => Φ (p, w) := by
  set Φ₀ : P × ℂ → ℝ := fun x => Φ x - Φ (x.1, 0) with hΦ₀def
  have hΦ₀ : ContDiff ℝ ∞ Φ₀ :=
    hΦ.sub (hΦ.comp (contDiff_fst.prodMk contDiff_const))
  have hcont : Continuous fun x =>
      ∑ q ∈ Polyfold.CylinderSobolev.idx 3, ‖fderiv ℝ (ntDirJ q.1 q.2 Φ₀) x‖ :=
    continuous_finsetSum _ fun q _ =>
      ((contDiff_ntDirJ hΦ₀ q.1 q.2).continuous_fderiv (by simp)).norm
  obtain ⟨M', hM'⟩ := (hK.prod (isCompact_closedBall (0 : ℂ) r)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M' 0, le_max_right _ _, fun p hp a b hab w hw => ?_⟩
  have hslice : (fun w => (fun w => Φ (p, w)) w - (fun w => Φ (p, w)) 0) =
      fun w => Φ₀ (p, w) := rfl
  rw [hslice, ntDir_slice hΦ₀]
  have hz : ntDirJ a b Φ₀ (p, 0) = 0 := by
    rcases a with _ | a
    · rcases b with _ | b
      · simp [ntDirJ, hΦ₀def]
      · simp only [ntDirJ, Function.iterate_zero, id, Function.iterate_succ_apply']
        exact dirJ_zero _ _ p
    · simp only [ntDirJ, Function.iterate_succ_apply']
      exact dirJ_zero _ _ p
  have hsub : ({p} ×ˢ Metric.closedBall (0 : ℂ) r) ⊆ K ×ˢ Metric.closedBall (0 : ℂ) r :=
    prod_mono (singleton_subset_iff.2 hp) le_rfl
  have hbd : ∀ x ∈ ({p} ×ˢ Metric.closedBall (0 : ℂ) r),
      ‖fderiv ℝ (ntDirJ a b Φ₀) x‖ ≤ max M' 0 := by
    intro x hx
    have h1 := hM' x (hsub hx)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h1
    have h2 : ‖fderiv ℝ (ntDirJ a b Φ₀) x‖ ≤
        ∑ q ∈ Polyfold.CylinderSobolev.idx 3, ‖fderiv ℝ (ntDirJ q.1 q.2 Φ₀) x‖ :=
      Finset.single_le_sum (f := fun q : ℕ × ℕ => ‖fderiv ℝ (ntDirJ q.1 q.2 Φ₀) x‖)
        (fun _ _ => norm_nonneg _)
        (mem_idx.2 hab : (a, b) ∈ Polyfold.CylinderSobolev.idx 3)
    exact (h2.trans h1).trans (le_max_left _ _)
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := ntDirJ a b Φ₀) (s := {p} ×ˢ Metric.closedBall (0 : ℂ) r) (x := (p, 0)) (y := (p, w))
    (fun x _ => ((contDiff_ntDirJ hΦ₀ a b).differentiable (by simp)).differentiableAt) hbd
    ((convex_singleton p).prod (convex_closedBall 0 r))
    ⟨rfl, by simpa using (norm_nonneg w).trans hw⟩ ⟨rfl, by simpa using hw⟩
  rw [hz, sub_zero, Real.norm_eq_abs] at hmv
  refine hmv.trans (le_of_eq ?_)
  congr 1
  simp

/-- **Every smooth `g` satisfies `NTDirBound r M g` for some `M`** (witness for `NTDirBound`). -/
theorem exists_ntDirBound {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (r : ℝ) :
    ∃ M, 0 ≤ M ∧ NTDirBound r M g := by
  obtain ⟨M, hM0, hM⟩ := ntDirBound_of_family (P := ℝ) (Φ := fun x => g x.2)
    (hg.comp contDiff_snd) (isCompact_singleton (x := (0 : ℝ))) r
  exact ⟨M, hM0, hM 0 rfl⟩

/-- The cut-off centre for `|c| = e^{-2πR}`: `m = R/2 + m₀ = -log|c| / 4π + m₀`. -/
def ntM (m₀ : ℝ) (c : ℂ) : ℝ := -Real.log ‖c‖ / (4 * Real.pi) + m₀

lemma ntM_of_norm {m₀ R : ℝ} {c : ℂ} (hc : ‖c‖ = Real.exp (-2 * Real.pi * R)) :
    ntM m₀ c = R / 2 + m₀ := by
  rw [ntM, hc, Real.log_exp]
  have := Real.pi_pos
  field_simp
  ring

variable {β : ℝ → ℝ}

/-- **The neck tail lemma** (`nt_neck_tail_tendsto`): for a smooth family `Φ` on `P × ℂ`, a compact
`K ⊆ P`, `0 ≤ δ < 2π` and the cut-off centred at `m = -log|c| / 4π + m₀` (`R/2 + m₀` for
`|c| = e^{-2πR}`), `sup_{p ∈ K} ‖ρ_{c, Φ(p,·)}‖_{H^{3,δ}} → 0` as `c → 0`. -/
theorem nt_neck_tail_tendsto (hβ : IsCutoff β) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 2 * Real.pi)
    {Φ : P × ℂ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {K : Set P} (hK : IsCompact K) (m₀ : ℝ) :
    TendstoUniformlyOn (fun c p => ntTailH hδ0 hβ (contDiff_slice hΦ p) (ntM m₀ c) c)
      (fun _ => 0) (𝓝 0) K := by
  obtain ⟨C, hC0, hC⟩ := nt_neck_tail_bound hβ hδ0
  obtain ⟨M, hM0, hM⟩ := ntDirBound_of_family hΦ hK 1
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hπ := Real.pi_pos
  set α := (2 * Real.pi - δ) / (4 * Real.pi) with hαdef
  have hα : 0 < α := div_pos (by linarith) (by linarith)
  set A := C * M * Real.exp ((δ + 2 * Real.pi) * (m₀ + 1)) with hAdef
  have hA : 0 ≤ A := by positivity
  -- the conditions on `L = -log|c|`
  have hev : ∀ᶠ L in atTop, -1 ≤ L / (4 * Real.pi) + m₀ ∧
      Real.exp (2 * Real.pi * (m₀ + 1)) * Real.exp (-(L / 2)) ≤ 1 ∧
      A * Real.exp (-(α * L)) < ε := by
    have h1 : ∀ᶠ L in atTop, -1 ≤ L / (4 * Real.pi) + m₀ := by
      filter_upwards [eventually_ge_atTop (4 * Real.pi * (-1 - m₀))] with L hL
      have : -1 - m₀ ≤ L / (4 * Real.pi) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      linarith
    have hT : Tendsto (fun L : ℝ => Real.exp (-(L / 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const (by norm_num))
    have hT' : Tendsto (fun L : ℝ => Real.exp (-(α * L))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)
    have h2 : ∀ᶠ L in atTop,
        Real.exp (2 * Real.pi * (m₀ + 1)) * Real.exp (-(L / 2)) ≤ 1 := by
      have := (hT.const_mul (Real.exp (2 * Real.pi * (m₀ + 1)))).eventually
        (ge_mem_nhds (show Real.exp (2 * Real.pi * (m₀ + 1)) * 0 < 1 by simp))
      exact this
    have h3 : ∀ᶠ L in atTop, A * Real.exp (-(α * L)) < ε :=
      (hT'.const_mul A).eventually (gt_mem_nhds (by simpa using hε))
    filter_upwards [h1, h2, h3] with L a b c using ⟨a, b, c⟩
  have hlog : Tendsto (fun c : ℂ => -Real.log ‖c‖) (𝓝[≠] 0) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)
  have hev' := eventually_nhdsWithin_iff.1 (hlog.eventually hev)
  filter_upwards [hev'] with c hc p hp
  rw [dist_zero_left]
  by_cases hc0 : c = 0
  · rw [hc0, ntTailH_zero, norm_zero]; exact hε
  obtain ⟨h1, h2, h3⟩ := hc hc0
  set L := -Real.log ‖c‖ with hLdef
  have hnc : ‖c‖ = Real.exp (-L) := by
    rw [hLdef, neg_neg, Real.exp_log (norm_pos_iff.2 hc0)]
  have hm : ntM m₀ c = L / (4 * Real.pi) + m₀ := by rw [ntM, hLdef]
  have hcr : ‖c‖ * Real.exp (2 * Real.pi * (ntM m₀ c + 1)) ≤ 1 := by
    rw [hnc, hm, ← Real.exp_add]
    calc Real.exp (-L + 2 * Real.pi * (L / (4 * Real.pi) + m₀ + 1))
        = Real.exp (2 * Real.pi * (m₀ + 1)) * Real.exp (-(L / 2)) := by
          rw [← Real.exp_add]; congr 1; field_simp; ring
      _ ≤ 1 := h2
  have hb := hC _ (contDiff_slice hΦ p) 1 M (ntM m₀ c) c hM0 (by rw [hm]; exact h1) (hM p hp) hcr
  refine lt_of_le_of_lt (hb.trans (le_of_eq ?_)) h3
  have he : Real.exp (-L) * Real.exp ((δ + 2 * Real.pi) * (L / (4 * Real.pi) + m₀ + 1)) =
      Real.exp ((δ + 2 * Real.pi) * (m₀ + 1)) * Real.exp (-(α * L)) := by
    rw [← Real.exp_add, ← Real.exp_add, hαdef]; congr 1; field_simp; ring
  calc C * M * ‖c‖ * Real.exp ((δ + 2 * Real.pi) * (ntM m₀ c + 1))
      = C * M * (Real.exp (-L) *
          Real.exp ((δ + 2 * Real.pi) * (L / (4 * Real.pi) + m₀ + 1))) := by
        rw [hnc, hm]; ring
    _ = A * Real.exp (-(α * L)) := by rw [he, hAdef]; ring

end Family

/-! ## 2. Derivatives of the slices of a smooth function -/

section Slice

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The joint form of `Dv v`: `(q, y) ↦ dΞ(q, y)(0, v)`. -/
def DvJ (v : ℝ × ℝ) (Ξ : Q × (ℝ × ℝ) → ℝ) (z : Q × (ℝ × ℝ)) : ℝ := fderiv ℝ Ξ z (0, v)

lemma contDiff_DvJ {Ξ : Q × (ℝ × ℝ) → ℝ} (hΞ : ContDiff ℝ ∞ Ξ) (v : ℝ × ℝ) :
    ContDiff ℝ ∞ (DvJ v Ξ) :=
  (hΞ.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

lemma contDiff_iterate_DvJ {Ξ : Q × (ℝ × ℝ) → ℝ} (hΞ : ContDiff ℝ ∞ Ξ) (v : ℝ × ℝ) :
    ∀ n, ContDiff ℝ ∞ ((DvJ v)^[n] Ξ)
  | 0 => hΞ
  | n + 1 => by
    rw [Function.iterate_succ_apply']; exact contDiff_DvJ (contDiff_iterate_DvJ hΞ v n) v

lemma Dv_slice {Ξ : Q × (ℝ × ℝ) → ℝ} (hΞ : Differentiable ℝ Ξ) (v : ℝ × ℝ) (q : Q) :
    Dv v (fun y => Ξ (q, y)) = fun y => DvJ v Ξ (q, y) := by
  funext y
  simp only [Dv, DvJ]
  have h : HasFDerivAt (fun y => Ξ (q, y)) ((fderiv ℝ Ξ (q, y)).comp
      ((0 : (ℝ × ℝ) →L[ℝ] Q).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ)))) y :=
    (hΞ (q, y)).hasFDerivAt.comp y ((hasFDerivAt_const q y).prodMk (hasFDerivAt_id y))
  rw [h.fderiv]
  rfl

lemma iterate_Dv_slice {Ξ : Q × (ℝ × ℝ) → ℝ} (hΞ : ContDiff ℝ ∞ Ξ) (v : ℝ × ℝ) (q : Q) :
    ∀ n, (Dv v)^[n] (fun y => Ξ (q, y)) = fun y => (DvJ v)^[n] Ξ (q, y)
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', iterate_Dv_slice hΞ v q n,
      Dv_slice ((contDiff_iterate_DvJ hΞ v n).differentiable (by simp)),
      Function.iterate_succ_apply']

lemma pD_slice {Ξ : Q × (ℝ × ℝ) → ℝ} (hΞ : ContDiff ℝ ∞ Ξ) (a b : ℕ) (q : Q) :
    pD a b (fun y => Ξ (q, y)) =
      fun y => (DvJ (1, 0))^[a] ((DvJ (0, 1))^[b] Ξ) (q, y) := by
  change (Dv (1, 0))^[a] ((Dv (0, 1))^[b] (fun y => Ξ (q, y))) = _
  rw [iterate_Dv_slice hΞ, iterate_Dv_slice (contDiff_iterate_DvJ hΞ _ b)]

/-- **The derivatives of the slices are jointly continuous.** -/
theorem continuous_pD_slice {Ξ : Q × (ℝ × ℝ) → ℝ} (hΞ : ContDiff ℝ ∞ Ξ) (a b : ℕ) :
    Continuous fun z : Q × (ℝ × ℝ) => pD a b (fun y => Ξ (z.1, y)) z.2 := by
  simp_rw [pD_slice hΞ]
  exact (contDiff_iterate_DvJ (contDiff_iterate_DvJ hΞ _ b) _ a).continuous

end Slice

/-! ## 3. Continuity into `H^{k,δ}` of a family of test functions -/

section Param

lemma Dv_eq_zero_of_bdd {φ : ℝ × ℝ → ℝ} {L : ℝ} (hL : ∀ x : ℝ × ℝ, L < |x.1| → φ x = 0)
    (v : ℝ × ℝ) : ∀ x : ℝ × ℝ, L < |x.1| → Dv v φ x = 0 := by
  intro x hx
  simp [Dv, fderiv_eq_zero_of_bdd (fun s t h => hL (s, t) h) hx]

lemma iterate_Dv_eq_zero_of_bdd {φ : ℝ × ℝ → ℝ} {L : ℝ}
    (hL : ∀ x : ℝ × ℝ, L < |x.1| → φ x = 0) (v : ℝ × ℝ) :
    ∀ n, ∀ x : ℝ × ℝ, L < |x.1| → (Dv v)^[n] φ x = 0
  | 0 => hL
  | n + 1 => by
    rw [Function.iterate_succ']
    exact Dv_eq_zero_of_bdd (iterate_Dv_eq_zero_of_bdd hL v n) v

/-- The derivatives of a function vanishing for `|s| > L` vanish there. -/
lemma pD_eq_zero_of_bdd {φ : ℝ × ℝ → ℝ} {L : ℝ} (hL : ∀ x : ℝ × ℝ, L < |x.1| → φ x = 0)
    (a b : ℕ) : ∀ x : ℝ × ℝ, L < |x.1| → pD a b φ x = 0 :=
  iterate_Dv_eq_zero_of_bdd (iterate_Dv_eq_zero_of_bdd hL (0, 1) b) (1, 0) a

/-- `∫ (e^{ν|s|} f)² ≤ e^{2νL} η² · 2L` if `|f| ≤ η` and `f = 0` for `|s| > L`. -/
theorem En_le_of_sup {ν L η : ℝ} (hν : 0 ≤ ν) (hL : 0 ≤ L) {f : ℝ × ℝ → ℝ}
    (h0 : ∀ x : ℝ × ℝ, L < |x.1| → f x = 0) (hb : ∀ x, |f x| ≤ η) :
    En ν f ≤ Real.exp (2 * ν * L) * η ^ 2 * (2 * L) := by
  set g : ℝ → ℝ := (Icc (-L) L).indicator (fun _ => Real.exp (2 * ν * L) * η ^ 2) with hgdef
  have hg : Integrable g volume :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hpt : ∀ x : ℝ × ℝ, (wt ν x * f x) ^ 2 ≤ g x.1 := by
    intro x
    by_cases hx : x.1 ∈ Icc (-L) L
    · rw [hgdef, indicator_of_mem hx, mul_pow]
      have hw : wt ν x ^ 2 ≤ Real.exp (2 * ν * L) := by
        rw [wt, ← Real.exp_nat_mul, Real.exp_le_exp]
        have : |x.1| ≤ L := abs_le.2 hx
        push_cast; nlinarith
      have hf : f x ^ 2 ≤ η ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
      exact mul_le_mul hw hf (sq_nonneg _) (Real.exp_pos _).le
    · rw [hgdef, indicator_of_notMem hx]
      have : f x = 0 := h0 x (by
        rw [mem_Icc, ← abs_le] at hx; exact not_le.1 hx)
      simp [this]
  have hfst : Integrable (fun x : ℝ × ℝ => g x.1) cyl := by
    unfold cyl; exact hg.comp_fst _
  calc En ν f ≤ ∫ x, g x.1 ∂cyl :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hfst (ae_of_all _ hpt)
    _ = ∫ s, g s := by
        rw [cyl, integral_fun_fst]
        simp [Measure.real]
    _ = Real.exp (2 * ν * L) * η ^ 2 * (2 * L) := by
        rw [hgdef, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le
          (by linarith), smul_eq_mul]
        ring

/-- **A family of test functions with locally uniformly bounded supports and jointly continuous
derivatives up to order `k` is continuous into `H^{k,δ}`.** -/
theorem continuousAt_toH_param {Q : Type*} [TopologicalSpace Q] {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {φ : Q → ℝ × ℝ → ℝ} (hφ : ∀ q, IsTest (φ q)) {q₀ : Q} {U : Set Q} (hU : U ∈ 𝓝 q₀) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ q ∈ U, ∀ x : ℝ × ℝ, L < |x.1| → φ q x = 0)
    (hc : ∀ a b, a + b ≤ k →
      ContinuousOn (fun z : Q × (ℝ × ℝ) => pD a b (φ z.1) z.2) (U ×ˢ univ)) :
    ContinuousAt (fun q => toH k hδ (hφ q)) q₀ := by
  have hq₀ : q₀ ∈ U := mem_of_mem_nhds hU
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set X := ((Polyfold.CylinderSobolev.idx k).card : ℝ) * (Real.exp (2 * δ * L) * (2 * L)) with hX
  have hX0 : 0 ≤ X := by positivity
  set η := ε / Real.sqrt (X + 1) with hηdef
  have hη : 0 < η := div_pos hε (Real.sqrt_pos.2 (by linarith))
  have hev : ∀ p ∈ Polyfold.CylinderSobolev.idx k, ∀ᶠ q in 𝓝 q₀, ∀ x ∈ Icc (-L) L ×ˢ Icc (0 : ℝ) 1,
      dist (pD p.1 p.2 (φ q) x) (pD p.1 p.2 (φ q₀) x) < η := by
    intro p hp
    obtain ⟨v, hv, hvp⟩ := (isCompact_Icc.prod isCompact_Icc).mem_uniformity_of_prod
      (f := fun q x => pD p.1 p.2 (φ q) x) (s := U) (q := q₀)
      ((hc p.1 p.2 (mem_idx.1 hp)).mono (prod_mono le_rfl (subset_univ _))) hq₀
      (Metric.dist_mem_uniformity hη)
    rw [nhdsWithin_eq_nhds.2 hU] at hv
    filter_upwards [hv] with q hq x hx
    exact hvp q hq x hx
  filter_upwards [(eventually_all_finset (Polyfold.CylinderSobolev.idx k)).2 hev, hU] with q hq hqU
  rw [dist_eq_norm, ← toH_sub_eq hδ (hφ q) (hφ q₀)]
  have hN := norm_sq_toH k hδ (isTest_sub (hφ q) (hφ q₀))
  have hterm : ∀ p ∈ Polyfold.CylinderSobolev.idx k, En δ (pD p.1 p.2 (fun x => φ q x - φ q₀ x)) ≤
      Real.exp (2 * δ * L) * η ^ 2 * (2 * L) := by
    intro p hp
    rw [pD_sub (hφ q).smooth (hφ q₀).smooth]
    refine En_le_of_sup hδ hL0 (fun x hx => ?_) (fun x => ?_)
    · rw [pD_eq_zero_of_bdd (hL q hqU) _ _ x hx, pD_eq_zero_of_bdd (hL q₀ hq₀) _ _ x hx,
        sub_self]
    · by_cases hx : L < |x.1|
      · rw [pD_eq_zero_of_bdd (hL q hqU) _ _ x hx, pD_eq_zero_of_bdd (hL q₀ hq₀) _ _ x hx,
          sub_self, abs_zero]
        exact hη.le
      obtain ⟨s, t⟩ := x
      have hper : ∀ ψ : ℝ × ℝ → ℝ, IsTest ψ → ψ (s, t - ⌊t⌋) = ψ (s, t) := by
        intro ψ hψ
        have hP : Function.Periodic (fun t => ψ (s, t)) 1 := fun t => hψ.periodic s t
        have := hP.sub_int_mul_eq (x := t) ⌊t⌋
        simpa using this
      have hmem : ((s, t - ⌊t⌋) : ℝ × ℝ) ∈ Icc (-L) L ×ˢ Icc (0 : ℝ) 1 :=
        ⟨abs_le.1 (not_lt.1 hx), Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      have h := hq p hp _ hmem
      rw [hper _ ((hφ q).pD _ _), hper _ ((hφ q₀).pD _ _), Real.dist_eq] at h
      exact h.le
  have hsum : Nsq k δ (fun x => φ q x - φ q₀ x) ≤ X * η ^ 2 := by
    rw [Nsq]
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hX]
    ring
  have hη2 : η ^ 2 = ε ^ 2 / (X + 1) := by
    rw [hηdef, div_pow, Real.sq_sqrt (by linarith)]
  have hlt : X * η ^ 2 < ε ^ 2 := by
    rw [hη2, mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith [sq_pos_of_pos hε]
  have h2 : ‖toH k hδ (isTest_sub (hφ q) (hφ q₀))‖ ^ 2 < ε ^ 2 := by
    rw [hN]; exact hsum.trans_lt hlt
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 h2

end Param

/-! ## 4. The cut-off neck reading of a family -/

section Reading

variable {β : ℝ → ℝ}

lemma ntTail_eq_zero_of_abs (hβ : IsCutoff β) (m : ℝ) (c : ℂ) (g : ℂ → ℝ) {x : ℝ × ℝ}
    (hx : |m| + 1 < |x.1|) : ntTail β m c g x = 0 := by
  simp only [ntTail]
  rcases lt_abs.1 hx with h | h
  · rw [ntTailCut_of_gt hβ (by linarith [le_abs_self m])]; ring
  · rw [ntTailCut_of_neg m (by linarith [abs_nonneg m])]; ring

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The neck tail of a family as one function of `((m, c, p), x)`. -/
def ntTailJ (β : ℝ → ℝ) (Φ : P × ℂ → ℝ) (z : (ℝ × ℂ × P) × (ℝ × ℝ)) : ℝ :=
  ntTail β z.1.1 z.1.2.1 (fun w => Φ (z.1.2.2, w)) z.2

lemma contDiff_ntTailJ (hβ : IsCutoff β) {Φ : P × ℂ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (ntTailJ β Φ) := by
  have hE : ContDiff ℝ ∞ fun z : (ℝ × ℂ × P) × (ℝ × ℝ) => ntE z.1.2.1 z.2 :=
    contDiff_fst.snd.fst.mul (Complex.contDiff_exp.comp (contDiff_const.mul
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd.snd).mul contDiff_const))))
  have h1 : ContDiff ℝ ∞ fun z : (ℝ × ℂ × P) × (ℝ × ℝ) => Φ (z.1.2.2, ntE z.1.2.1 z.2) :=
    hΦ.comp (contDiff_fst.snd.snd.prodMk hE)
  have h2 : ContDiff ℝ ∞ fun z : (ℝ × ℂ × P) × (ℝ × ℝ) => Φ (z.1.2.2, 0) :=
    hΦ.comp (contDiff_fst.snd.snd.prodMk contDiff_const)
  have h3 : ContDiff ℝ ∞ fun z : (ℝ × ℂ × P) × (ℝ × ℝ) => ntTailCut β z.1.1 z.2.1 :=
    ((Real.smoothTransition.contDiff (n := ⊤)).comp contDiff_snd.fst).mul
      (hβ.smooth.comp (contDiff_snd.fst.sub contDiff_fst.fst))
  exact (h1.sub h2).mul h3

lemma continuousAt_ntM {m₀ : ℝ} {c : ℂ} (hc : c ≠ 0) : ContinuousAt (ntM m₀) c :=
  (((Real.continuousAt_log (norm_ne_zero_iff.2 hc)).comp
    continuous_norm.continuousAt).neg.div_const _).add continuousAt_const

/-- **The cut-off neck reading is continuous, `c = 0` included** (`nt_cutoff_reading_continuous`):
for a smooth family `Φ` on `P × ℂ`, `P` finite-dimensional, and `0 ≤ δ₀ < 2π`, the map
`(c, p) ↦ ρ_{c, Φ(p,·)} ∈ H^{3,δ₀}`, with the cut-off centred at `m(c) = -log|c| / 4π + m₀`, is
continuous on `ℂ × P`; its value at `c = 0` is `0` (`ntTailH_zero`). -/
theorem nt_cutoff_reading_continuous [FiniteDimensional ℝ P] (hβ : IsCutoff β) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 2 * Real.pi) {Φ : P × ℂ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (m₀ : ℝ) :
    Continuous fun q : ℂ × P => ntTailH hδ0 hβ (contDiff_slice hΦ q.2) (ntM m₀ q.1) q.1 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨c₀, p₀⟩
  by_cases hc₀ : c₀ = 0
  · subst hc₀
    have hK : IsCompact (Metric.closedBall p₀ 1) := isCompact_closedBall _ _
    have ht := nt_neck_tail_tendsto hβ hδ0 hδ hΦ hK m₀
    rw [Metric.tendstoUniformlyOn_iff] at ht
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have h1 := (continuous_fst.tendsto ((0 : ℂ), p₀)).eventually (ht ε hε)
    have h2 := (continuous_snd.tendsto ((0 : ℂ), p₀)).eventually
      (Metric.closedBall_mem_nhds p₀ one_pos)
    filter_upwards [h1, h2] with q hq1 hq2
    have := hq1 q.2 hq2
    rw [dist_comm] at this
    simpa only [ntTailH_zero] using this
  · set φ : ℂ × P → ℝ × ℝ → ℝ := fun q => ntTail β (ntM m₀ q.1) q.1 (fun w => Φ (q.2, w))
      with hφdef
    have hφ : ∀ q, IsTest (φ q) := fun q => ntTail_isTest hβ (contDiff_slice hΦ q.2) _ _
    change ContinuousAt (fun q => toH 3 hδ0 (hφ q)) (c₀, p₀)
    set L := |ntM m₀ c₀| + 2 with hLdef
    set U : Set (ℂ × P) := {q | q.1 ≠ 0 ∧ |ntM m₀ q.1| < |ntM m₀ c₀| + 1} with hUdef
    have hcont : ContinuousAt (fun q : ℂ × P => ntM m₀ q.1) (c₀, p₀) :=
      ContinuousAt.comp (x := (c₀, p₀)) (g := ntM m₀) (continuousAt_ntM hc₀)
        continuous_fst.continuousAt
    have hU : U ∈ 𝓝 (c₀, p₀) := by
      have e1 : ∀ᶠ q : ℂ × P in 𝓝 (c₀, p₀), q.1 ≠ 0 :=
        (continuous_fst.tendsto ((c₀, p₀))).eventually (isOpen_ne.mem_nhds hc₀)
      have e2 : ∀ᶠ q : ℂ × P in 𝓝 (c₀, p₀), |ntM m₀ q.1| < |ntM m₀ c₀| + 1 :=
        (continuous_abs.continuousAt.comp hcont).eventually (gt_mem_nhds (by simp))
      filter_upwards [e1, e2] with q h1 h2 using ⟨h1, h2⟩
    refine continuousAt_toH_param hδ0 hφ hU (L := L) (by positivity) (fun q hq x hx => ?_)
      (fun a b _ => ?_)
    · exact ntTail_eq_zero_of_abs hβ _ _ _ (by linarith [hq.2])
    · have hJ := continuous_pD_slice (contDiff_ntTailJ hβ hΦ) a b
      have heq : (fun z : (ℂ × P) × (ℝ × ℝ) => pD a b (φ z.1) z.2) =
          (fun z' : (ℝ × ℂ × P) × (ℝ × ℝ) => pD a b (fun y => ntTailJ β Φ (z'.1, y)) z'.2) ∘
            (fun z : (ℂ × P) × (ℝ × ℝ) => ((ntM m₀ z.1.1, z.1.1, z.1.2), z.2)) := rfl
      rw [heq]
      refine hJ.comp_continuousOn (fun z hz => ?_)
      have hm : ContinuousAt (fun z : (ℂ × P) × (ℝ × ℝ) => ntM m₀ z.1.1) z :=
        ContinuousAt.comp (x := z) (g := ntM m₀) (continuousAt_ntM hz.1.1)
          continuous_fst.fst.continuousAt
      exact ((hm.prodMk (continuous_fst.fst.continuousAt.prodMk
        continuous_fst.snd.continuousAt)).prodMk continuous_snd.continuousAt).continuousWithinAt

end Reading

/-! ## 5. The charts on trees of spheres and the weights `nodeWeights` -/

section Charts

variable {β : ℝ → ℝ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **The neck tail lemma for the neck blocks of a chart on a tree of spheres**: the weight
`δ₀ = C.δ 0 < 2π`, values in the neck block space `H^{3, C.δ 0}` of `blocks C.A C.δ`. -/
theorem nt_neck_tail_tendsto_chart {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)
    (hβ : IsCutoff β) {Φ : P × ℂ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {K : Set P} (hK : IsCompact K)
    (m₀ : ℝ) :
    TendstoUniformlyOn (fun c p => ntTailH (Neck.δ_nonneg C.δ C.h0 C.hmono 0) hβ
      (contDiff_slice hΦ p) (ntM m₀ c) c) (fun _ => 0) (𝓝 0) K :=
  nt_neck_tail_tendsto hβ _ (C.hδ 0) hΦ hK m₀

/-- **The cut-off neck reading is continuous into the neck block space of a chart.** -/
theorem nt_cutoff_reading_continuous_chart [FiniteDimensional ℝ P] {m : ℕ} {T : SphTree m}
    {c : NTCentre T} (C : NTChart T c) (hβ : IsCutoff β) {Φ : P × ℂ → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (m₀ : ℝ) :
    Continuous fun q : ℂ × P => ntTailH (Neck.δ_nonneg C.δ C.h0 C.hmono 0) hβ
      (contDiff_slice hΦ q.2) (ntM m₀ q.1) q.1 :=
  nt_cutoff_reading_continuous hβ _ (C.hδ 0) hΦ m₀

/-- **The neck tail lemma for the weights `nodeWeights`** (`δ₀ = π - 1/2`). -/
theorem nt_neck_tail_tendsto_nodeWeights (hβ : IsCutoff β) {Φ : P × ℂ → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) {K : Set P} (hK : IsCompact K) (m₀ : ℝ) :
    TendstoUniformlyOn (fun c p => ntTailH (Neck.δ_nonneg nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1 0) hβ (contDiff_slice hΦ p) (ntM m₀ c) c) (fun _ => 0) (𝓝 0) K :=
  nt_neck_tail_tendsto hβ _ (nodeWeights_spec.2.2 0) hΦ hK m₀

/-- `nt_cutoff_reading_continuous` for the weights `nodeWeights`. -/
theorem nt_cutoff_reading_continuous_nodeWeights [FiniteDimensional ℝ P] (hβ : IsCutoff β)
    {Φ : P × ℂ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (m₀ : ℝ) :
    Continuous fun q : ℂ × P => ntTailH (Neck.δ_nonneg nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1 0) hβ (contDiff_slice hΦ q.2) (ntM m₀ q.1) q.1 :=
  nt_cutoff_reading_continuous hβ _ (nodeWeights_spec.2.2 0) hΦ m₀

/-- The quantitative neck tail lemma for the weight `δ₀ = C.δ 0` of a chart:
`‖ρ_{c,g}‖ ≤ C' M e^{(δ₀ - 2π)R/2}` for `|c| = e^{-2πR}`, `m = R/2`. -/
theorem nt_neck_tail_bound_chart {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)
    (hβ : IsCutoff β) :
    ∃ K, 0 ≤ K ∧ ∀ (g : ℂ → ℝ) (hg : ContDiff ℝ ∞ g) (r M R : ℝ) (a : ℂ), 0 ≤ M → 0 ≤ R →
      NTDirBound r M g → ‖a‖ = Real.exp (-2 * Real.pi * R) →
      Real.exp (-Real.pi * R + 2 * Real.pi) ≤ r →
      ‖ntTailH (Neck.δ_nonneg C.δ C.h0 C.hmono 0) hβ hg (R / 2) a‖ ≤
        K * M * Real.exp ((C.δ 0 - 2 * Real.pi) * R / 2) :=
  nt_neck_tail_bound_R hβ _

end Charts

/-! ## 6. Maps into the block space -/

section Blocks

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q']
variable {k : ℕ} {X : NodalSurface k} {u : X.S → Q'} {A : SectionAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **A map into the block space is continuous iff all its disc and neck blocks are.** -/
theorem continuous_blocks_iff {Y : Type*} [TopologicalSpace Y]
    {f : Y → (blocks A δ h0 hmono) 0} :
    Continuous f ↔ (∀ i k, Continuous fun y => discBlock (f y) i k) ∧
      ∀ j k, Continuous fun y => neckBlock (f y) j k := by
  constructor
  · intro hf
    exact ⟨fun i k => (continuous_apply (i, k)).comp (continuous_fst.comp hf),
      fun j k => (continuous_apply (j, k)).comp (continuous_snd.comp hf)⟩
  · rintro ⟨h1, h2⟩
    have hf : f = fun y => ((f y).1, (f y).2) := rfl
    rw [hf]
    exact (continuous_pi fun ik : Fin A.nd × Fin (Module.finrank ℝ E) => h1 ik.1 ik.2).prodMk
      (continuous_pi fun jk : Fin A.nn × Fin (Module.finrank ℝ E) => h2 jk.1 jk.2)

end Blocks

end GWMemoir
