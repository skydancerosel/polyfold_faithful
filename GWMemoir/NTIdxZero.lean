import GWMemoir.NTPtd
import GWMemoir.NTDer
import GWMemoir.NTKerDim
import GWMemoir.NTOnto4
import GWMemoir.P1NCUAbs

/-!
# The level-`0` operators of the filled section of a tree chart at `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.23 (1)
(p. 118) and 4.25 (p. 121), for the filled section `f̃(a, x) = S_a x + N(x) + c(a)` of a tree
chart `C : NTChart T c` (`GWMemoir.nt_fill_eq`, `S = ntS C`, `N = ntDiscN C hcap`); the
generalization of `GWMemoir.P1NCUFill` §1 from one node to the nodes of a tree.

Write `P_a(x) = S_a + D N(x)` on level `0` (`ppOp (ntS C) (ntDiscN C hcap) 0 a x`).

* `P_0(0) = D' = ntD C 0` (`GWMemoir.nt_P00`).  At the centre `NTCentre.std T {v₀} hmn` with
  `s ≤ 3` stabilization points and the point `e₂` of `v₀` nodal, `D'` is onto
  (`GWMemoir.nt_onto_std`) with kernel of dimension `6 − 2s` (`GWMemoir.nt_finrank_ker`), hence
  Fredholm of index `6 − 2s` (**`ntIdx_D_fredholm`**).
* `N` has `C^∞` level maps (`GWMemoir.ntPtd_lacLvl_N`), so `x ↦ P_0(x)` is continuous in the
  operator norm; whenever `D'` is Fredholm, `P_0(x)` is Fredholm of index `ind D'` on a ball
  `‖x‖ < ntIdxRad C hcap ≤ ntPtdRad C hcap` (**`ntIdx_P0_fredholm`**).
* `NTCapBall` gives `Q₂ⱼ ntN = Q₂ⱼ D'` on the ball (`GWMemoir.ntPtd_Q₂_N`); differentiating,
  `Q₂ⱼ P_0(x) = Q₂ⱼ D'` (**`ntIdx_Q₂_P0`**), and the second identity of the patching on level
  `0` at `a = 0`: `T⁽ʲ⁾_0 R₂ⱼ = Q₂ⱼ P_0(x) + K₂ⱼ` (**`ntIdx_DR₂`**).

## A factorization over several nodes

**`ntIdx_fredholm_factor`**: if `P₀` is Fredholm, `Θᵢ` are idempotents with
`Qᵢ Uⱼ Θⱼ = δᵢⱼ Θⱼ`, and `P = P₀ + Σⱼ Uⱼ Θⱼ Qⱼ P₀ + C` with `C` compact, then `P` is Fredholm
with `ind P = ind P₀` (from `GWMemoir.p1ncu_fredholm_factor` on the product of the `Z`'s).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter Metric Module
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. A factorization over several nodes -/

section Banach

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A finite sum of compact operators is compact. -/
lemma ntIdx_isCompactOperator_sum {ι : Type*} (s : Finset ι) {C : ι → X →L[ℝ] Y}
    (hC : ∀ i ∈ s, IsCompactOperator (C i)) :
    IsCompactOperator ((∑ i ∈ s, C i : X →L[ℝ] Y)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hC i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hC j (Finset.mem_insert_of_mem hj))

/-- **A factorization through an isomorphism, over several nodes**: if `P₀` is Fredholm, the
`Θᵢ` are idempotents with `Qᵢ Uⱼ Θⱼ = δᵢⱼ Θⱼ` and `P = P₀ + Σⱼ Uⱼ Θⱼ Qⱼ P₀ + C` with `C`
compact, then `P` is Fredholm and `ind P = ind P₀`. -/
theorem ntIdx_fredholm_factor {ι : Type} [Fintype ι] [DecidableEq ι] {P₀ P : X →L[ℝ] Y}
    (hP₀ : P₀.IsFredholm) (U : ι → Z →L[ℝ] Y) (Q : ι → Y →L[ℝ] Z) (Θ : ι → Z →L[ℝ] Z)
    (hΘ : ∀ i z, Θ i (Θ i z) = Θ i z)
    (hQU : ∀ i j z, Q i (U j (Θ j z)) = if i = j then Θ j z else 0)
    {C : X →L[ℝ] Y} (hC : IsCompactOperator C)
    (hP : ∀ h, P h = P₀ h + ∑ j, U j (Θ j (Q j (P₀ h))) + C h) :
    P.IsFredholm ∧ fredholmIndex P = fredholmIndex P₀ := by
  set U' : (ι → Z) →L[ℝ] Y := ∑ j, (U j).comp (ContinuousLinearMap.proj j) with hU'
  set Q' : Y →L[ℝ] (ι → Z) := ContinuousLinearMap.pi Q with hQ'
  set Θ' : (ι → Z) →L[ℝ] (ι → Z) :=
    ContinuousLinearMap.pi fun i => (Θ i).comp (ContinuousLinearMap.proj i) with hΘ'
  have hU'a : ∀ z, U' z = ∑ j, U j (z j) := fun z => by
    rw [hU', _root_.sum_apply]
    rfl
  refine p1ncu_fredholm_factor hP₀ U' Q' Θ' (fun z => funext fun i => hΘ i (z i))
    (fun z => funext fun i => ?_) hC fun h => ?_
  · change Q i (U' (Θ' z)) = Θ i (z i)
    rw [hU'a, map_sum, Finset.sum_eq_single i]
    · change Q i (U i (Θ i (z i))) = _
      rw [hQU, if_pos rfl]
    · intro j _ hji
      change Q i (U j (Θ j (z j))) = 0
      rw [hQU, if_neg (Ne.symm hji)]
    · exact fun h => absurd (Finset.mem_univ i) h
  · rw [hP h, hU'a]
    rfl

end Banach

/-! ## 2. `D'` at a centre with one main component -/

section Std

variable {m : ℕ} {T : SphTree m} {v₀ : Fin (T.k + 1)}
  {hmn : ∀ v ∈ ({v₀} : Finset (Fin (T.k + 1))), T.endPt (v, false) ∉ T.X.nodalPts}
  (C : NTChart T (NTCentre.std T {v₀} hmn))

/-- **`D'` is Fredholm of index `6 − 2s`** at a centre with one main component `v₀` whose point
`e₂` is nodal, with `s ≤ 3` stabilization points: it is onto (`GWMemoir.nt_onto_std`) and its
kernel has dimension `6 − 2s` (`GWMemoir.nt_finrank_ker`). -/
theorem ntIdx_D_fredholm (hs : C.s ≤ 3) (hend : T.endPt (v₀, true) ∈ T.X.nodalPts) :
    (ntD C 0).IsFredholm ∧ fredholmIndex (ntD C 0) = ((6 - 2 * C.s : ℕ) : ℤ) := by
  have hsurj : Surjective (ntD C 0) := nt_onto_std C hs hend 0
  have hfin : FiniteDimensional ℝ (ntKerSp C) :=
    Module.Finite.of_injective (ntKerEv3 C) (ntKerEv3_injective C)
  have hF : (ntD C 0).IsFredholm := by
    have hr : (ntD C 0).range = ⊤ := LinearMap.range_eq_top.2 hsurj
    refine isFredholm_of_banach _ hfin ?_ ?_
    · rw [hr]; exact isClosed_univ
    · rw [hr]; exact Submodule.CoFG.top
  refine ⟨hF, ?_⟩
  rw [← finrank_ker_eq_fredholmIndex_of_surjective hF hsurj]
  exact congrArg _ (nt_finrank_ker C hs)

end Std

/-! ## 3. `P_0(x)` near `0` -/

section Zero

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

local notation "VV" => Fin T.k → ℂ
local notation "PP" => ppOp (ntS C) (ntDiscN C hcap) 0

/-- `x ↦ P_0(x)` is continuous on level `0` in the operator norm. -/
theorem ntIdx_continuous_P0 : Continuous fun x : (ntEuSc C) 0 => PP (0 : VV) x :=
  continuous_const.add (((ntPtd_lacLvl_N C hcap).cd 0).continuous_fderiv (by simp))

/-- **`P_0(x)` is Fredholm of index `ind D'` near `0`** when `D'` is Fredholm, on a ball inside
the ball of the patching data. -/
theorem ntIdx_exists_rad (hF : (ntD C 0).IsFredholm) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ntPtdRad C hcap ∧ ∀ x : (ntEuSc C) 0, ‖x‖ < ρ →
      (PP (0 : VV) x).IsFredholm ∧ fredholmIndex (PP (0 : VV) x) = fredholmIndex (ntD C 0) := by
  have h0 : PP (0 : VV) 0 = ntD C 0 := nt_P00 C hcap
  have hev := p1ncu_eventually_fredholm (ntIdx_continuous_P0 C hcap).continuousAt
    (h0 ▸ hF : (PP (0 : VV) 0).IsFredholm)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min ε (ntPtdRad C hcap), lt_min hε (ntPtdRad_pos C hcap), min_le_right _ _,
    fun x hx => ?_⟩
  have hx' : dist x 0 < ε := by
    rw [dist_zero_right]; exact hx.trans_le (min_le_left _ _)
  obtain ⟨h1, h2⟩ := hball hx'
  exact ⟨h1, h2.trans (by rw [h0])⟩

open scoped Classical in
/-- **The radius of the ball of sections for the index**: `P_0(x)` is Fredholm of index
`ind D'` for `‖x‖ < ntIdxRad C hcap` when `D'` is Fredholm; `ntPtdRad C hcap` otherwise. -/
def ntIdxRad : ℝ :=
  if h : (ntD C 0).IsFredholm then (ntIdx_exists_rad C hcap h).choose else ntPtdRad C hcap

theorem ntIdxRad_pos : 0 < ntIdxRad C hcap := by
  unfold ntIdxRad
  split_ifs with h
  · exact (ntIdx_exists_rad C hcap h).choose_spec.1
  · exact ntPtdRad_pos C hcap

theorem ntIdxRad_le : ntIdxRad C hcap ≤ ntPtdRad C hcap := by
  unfold ntIdxRad
  split_ifs with h
  · exact (ntIdx_exists_rad C hcap h).choose_spec.2.1
  · exact le_rfl

/-- **`P_0(x)` is Fredholm of index `ind D'`** for `‖x‖ < ntIdxRad C hcap`, when `D'` is
Fredholm. -/
theorem ntIdx_P0_fredholm (hF : (ntD C 0).IsFredholm) {x : (ntEuSc C) 0}
    (hx : ‖x‖ < ntIdxRad C hcap) :
    (PP (0 : VV) x).IsFredholm ∧ fredholmIndex (PP (0 : VV) x) = fredholmIndex (ntD C 0) := by
  unfold ntIdxRad at hx
  rw [dif_pos hF] at hx
  exact (ntIdx_exists_rad C hcap hF).choose_spec.2.2 x hx

end Zero

/-! ## 4. The second identity on level `0` at `a = 0` -/

section Second

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

local notation "VV" => Fin T.k → ℂ
local notation "PP" => ppOp (ntS C) (ntDiscN C hcap) 0

set_option quotPrecheck false in
local notation "TT" j => (ntFiMod C j).M.T

/-- **`Q₂ⱼ P_0(x) = Q₂ⱼ D'`** on the ball, under `NTCapBall`: the derivative at `x` of the
identity `Q₂ⱼ ntN = Q₂ⱼ D'` of `GWMemoir.ntPtd_Q₂_N`. -/
theorem ntIdx_Q₂_P0 (hb : NTCapBall C (ntPtdRad C hcap)) (j : Fin T.k) {x : (ntEuSc C) 0}
    (hx : ‖x‖ < ntPtdRad C hcap) (h : (ntEuSc C) 0) :
    ntRegQ₂ C j 0 (PP (0 : VV) x h) = ntRegQ₂ C j 0 (ntD C 0 h) := by
  have hl : levelMap (ntDiscN C hcap) 0 = ntDiscN C hcap := funext (levelMap_zero _)
  have hd : DifferentiableAt ℝ (ntDiscN C hcap) x := by
    have := ((ntPtd_lacLvl_N C hcap).cd 0).differentiable (by simp) x
    rwa [hl] at this
  have h1 : HasFDerivAt (fun y => ntRegQ₂ C j 0 (ntN C hcap y))
      ((ntRegQ₂ C j 0).comp (ntNodeLin C 0 + fderiv ℝ (ntDiscN C hcap) x)) x :=
    (ntRegQ₂ C j 0).hasFDerivAt.comp x
      (((ntNodeLin C 0).hasFDerivAt.add hd.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun y => rfl))
  have h2 : HasFDerivAt (fun y => ntRegQ₂ C j 0 (ntD C 0 y))
      ((ntRegQ₂ C j 0).comp (ntD C 0)) x :=
    (ntRegQ₂ C j 0).hasFDerivAt.comp x (ntD C 0).hasFDerivAt
  have hev : (fun y => ntRegQ₂ C j 0 (ntN C hcap y)) =ᶠ[𝓝 x]
      fun y => ntRegQ₂ C j 0 (ntD C 0 y) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    exact ntPtd_Q₂_N C hcap hb j hy
  have e := h1.unique (h2.congr_of_eventuallyEq hev)
  have e' := congrArg (fun L : (ntEuSc C) 0 →L[ℝ] _ => L h) e
  simp only [ContinuousLinearMap.comp_apply] at e'
  unfold ppOp
  rw [hl, ntS_zero]
  exact e'

/-- **The second identity of the patching on level `0` at `a = 0`**:
`T⁽ʲ⁾_0 (R₂ⱼ h) = Q₂ⱼ P_0(x) h + K₂ⱼ h` on the ball, under `NTCapBall`. -/
theorem ntIdx_DR₂ (hb : NTCapBall C (ntPtdRad C hcap)) (j : Fin T.k) {x : (ntEuSc C) 0}
    (hx : ‖x‖ < ntPtdRad C hcap) (h : (ntEuSc C) 0) :
    (TT j) 0 0 (ntFiDn C j 0 h) =
      ntRegQ₂ C j 0 (PP (0 : VV) x h) + (ntPtdK₂j C j).toScOperator 0 h := by
  rw [ntPtdK₂j_apply, ntIdx_Q₂_P0 C hcap hb j hx, add_sub_cancel]
  exact (ntFiMod C j).zero 0 _

end Second

end GWMemoir
