import SFT.CoordinateChange

/-!
# The linearized return map in special coordinates

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Remark 18.20: the return map
`Tφ_T : ξ → ξ` of `([γ], T, k)` read in special coordinates is `Φ(1)`, where `Φ' = k B(kt) Φ`, `Φ(0) = 1`.

## Main definitions

* `coverLoop k B`: the loop `t ↦ k B(k t)`.

## Main results

* `exists_loop_of_solution`: a solution of `w' = A(t) w` on `[0, 1]` with `w(0) = w(1)` closes up.
* `exists_periodic_iff`: `u' = A u` has a periodic solution `u ≠ 0` iff `Φ(1) v = v` for some `v ≠ 0`.
* **`linReturn_special`**: `Tφ_T (Tφ⁻¹(0, v)) = Tφ⁻¹(0, Φ(1) v)`.
* `linReturn_conj_special`: `Tφ_T : ξ → ξ` is conjugate to `Φ(1)`.
* **`isNondegenerate_iff_special`**: `([γ], T, k)` is non-degenerate iff `Φ(1) v = v` only for `v = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped Manifold RealInnerProductSpace

/-- Smoothness `C^∞`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

section Loops

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The loop `t ↦ k B(k t)`. -/
def coverLoop (k : ℕ) (B : C(S¹, F →L[ℝ] F)) : C(S¹, F →L[ℝ] F) :=
  ⟨fun x => (k : ℝ) • B (k • x),
    (B.continuous.comp (continuous_nsmul k)).const_smul (k : ℝ)⟩

theorem coverLoop_apply (k : ℕ) (B : C(S¹, F →L[ℝ] F)) (x : S¹) :
    coverLoop k B x = (k : ℝ) • B (k • x) := rfl

theorem coverLoop_coe (k : ℕ) (B : C(S¹, F →L[ℝ] F)) (t : ℝ) :
    coverLoop k B (t : S¹) = (k : ℝ) • B ((k * t : ℝ) : S¹) := by
  rw [coverLoop_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul]

theorem coverLoop_one (B : C(S¹, F →L[ℝ] F)) : coverLoop 1 B = B := by
  ext1 x; rw [coverLoop_apply, Nat.cast_one, one_smul, one_smul]

theorem coe_int_eq_zero (m : ℤ) : (((m : ℝ)) : S¹) = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨m, by simp⟩

/-- A solution of `w' = A(t) w` on `[0, 1]` with `w(0) = w(1)` defines a loop. -/
theorem exists_loop_of_solution {A : C(S¹, F →L[ℝ] F)} {w : ℝ → F}
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w (A (t : S¹) (w t)) (Icc 0 1) t) (h : w 0 = w 1) :
    ∃ u : C(S¹, F), (∀ t ∈ Icc (0 : ℝ) 1, u (t : S¹) = w t) ∧
      ∀ t : ℝ, HasDerivAt (fun t : ℝ => u (t : S¹)) (A (t : S¹) (u (t : S¹))) t := by
  have hwc : ContinuousOn w (Icc 0 1) := fun t ht => (hw t ht).continuousWithinAt
  let u : C(S¹, F) := ⟨AddCircle.liftIco 1 0 w, AddCircle.liftIco_zero_continuous h hwc⟩
  have hone : ((1 : ℝ) : S¹) = ((0 : ℝ) : S¹) := by simp
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, u (t : S¹) = w t := fun t ht => by
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · rw [hone, ← h]; exact AddCircle.liftIco_zero_coe_apply (by simp)
    · exact AddCircle.liftIco_zero_coe_apply ⟨ht.1, h1⟩
  refine ⟨u, hu, ?_⟩
  set y : ℝ → F := fun t => u (t : S¹) with hy
  have hyw : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (A (t : S¹) (y t)) (Icc 0 1) t := fun t ht => by
    have h1 := (hw t ht).congr (f₁ := y) (fun s hs => hu s hs) (hu t ht)
    rwa [← hu t ht] at h1
  have hper : ∀ (m : ℤ) (t : ℝ), ((t + m : ℝ) : S¹) = (t : S¹) := fun m t => by
    rw [AddCircle.coe_add, coe_int_eq_zero, add_zero]
  have key : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt y (A (t : S¹) (y t)) t := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      have hr : HasDerivWithinAt y (A ((0 : ℝ) : S¹) (y 0)) (Ici 0) 0 :=
        (hyw 0 (by simp)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE one_pos)
      have hl1 : HasDerivWithinAt y (A ((1 : ℝ) : S¹) (y 1)) (Iic 1) 1 :=
        (hyw 1 (by simp)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE one_pos)
      have hl : HasDerivWithinAt y (A ((0 : ℝ) : S¹) (y 0)) (Iic 0) 0 := by
        have h2 : HasDerivWithinAt (fun s : ℝ => s + 1) 1 (Iic 0) 0 :=
          ((hasDerivAt_id (0 : ℝ)).add_const 1).hasDerivWithinAt
        have h3 := HasDerivWithinAt.scomp (0 : ℝ) (h := fun s : ℝ => s + 1) (t' := Iic 1)
          (g₁ := y) (by simpa using hl1) h2 fun s hs => by simpa using hs
        have h4 : y ∘ (fun s : ℝ => s + 1) = y := by
          funext s
          have := hper 1 s
          rw [Int.cast_one] at this
          exact congrArg u this
        rw [h4, one_smul] at h3
        have h5 : y 1 = y 0 := congrArg u hone
        rwa [hone, h5] at h3
      have := hl.union hr
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    · exact (hyw t ⟨ht.1, ht.2.le⟩).hasDerivAt (Icc_mem_nhds h0 ht.2)
  intro t
  have h1 := key (Int.fract t) ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  have e : Int.fract t = t - ⌊t⌋ := rfl
  have h2 : HasDerivAt (fun s : ℝ => y (s - ⌊t⌋)) (A ((Int.fract t : ℝ) : S¹) (y (Int.fract t))) t := by
    rw [e] at h1 ⊢
    exact HasDerivAt.comp_sub_const t (⌊t⌋ : ℝ) h1
  have e2 : ∀ s : ℝ, ((s - ⌊t⌋ : ℝ) : S¹) = (s : S¹) := fun s => by
    have := hper (-⌊t⌋) s
    rwa [Int.cast_neg, ← sub_eq_add_neg] at this
  have e3 : (fun s : ℝ => y (s - ⌊t⌋)) = y := funext fun s => congrArg u (e2 s)
  rw [e3, e, e2] at h2
  have e4 : y (t - ⌊t⌋) = y t := congrArg u (e2 t)
  rwa [e4] at h2

/-- The fundamental solution `Φ' = A(t) Φ`, `Φ(0) = 1` on `[0, 1]`. -/
theorem exists_fundamental (A : C(S¹, F →L[ℝ] F)) : ∃ Φ : ℝ → F →L[ℝ] F,
    Φ 0 = ContinuousLinearMap.id ℝ F ∧
    ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Φ ((A (t : S¹)).comp (Φ t)) (Icc 0 1) t := by
  have hc : Continuous fun t : ℝ => ContinuousLinearMap.compL ℝ F F F (A (t : S¹)) :=
    (ContinuousLinearMap.compL ℝ F F F).continuous.comp
      (A.continuous.comp (AddCircle.continuous_mk' 1))
  exact exists_linear_solution zero_le_one hc.continuousOn _

/-- Solutions of `w' = A(t) w` on `[0, 1]` are determined by `w(0)`. -/
theorem eq_of_solutions (A : C(S¹, F →L[ℝ] F)) {f g : ℝ → F}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (A (t : S¹) (f t)) (Icc 0 1) t)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (A (t : S¹) (g t)) (Icc 0 1) t) (h : f 0 = g 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : f t = g t := by
  have h1 := dist_le_of_solutions (v := fun t y => A (t : S¹) y) (K := ‖A‖₊)
    (fun t => (A (t : S¹)).lipschitz.weaken (ContinuousMap.norm_coe_le_norm A _)) hf hg le_rfl
    zero_le_one ht
  rw [h, dist_self, zero_mul] at h1
  exact dist_le_zero.1 h1

/-- `u' = A u` has a solution `u ≠ 0` on `S¹` if and only if `1` is an eigenvalue of `Φ(1)`. -/
theorem exists_periodic_iff {A : C(S¹, F →L[ℝ] F)} {Φ : ℝ → F →L[ℝ] F}
    (h0 : Φ 0 = ContinuousLinearMap.id ℝ F)
    (hΦ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Φ ((A (t : S¹)).comp (Φ t)) (Icc 0 1) t) :
    (∃ u : C(S¹, F), u ≠ 0 ∧
      ∀ t : ℝ, HasDerivAt (fun t : ℝ => u (t : S¹)) (A (t : S¹) (u (t : S¹))) t) ↔
    ∃ v : F, v ≠ 0 ∧ Φ 1 v = v := by
  have hΦv : ∀ v : F, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => Φ t v) (A (t : S¹) (Φ t v)) (Icc 0 1) t := fun v t ht => by
    have := (hΦ t ht).clm_apply (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) v)
    simpa using! this
  have hone : ((1 : ℝ) : S¹) = ((0 : ℝ) : S¹) := by simp
  constructor
  · rintro ⟨u, hu0, hu⟩
    have h1 : ∀ t ∈ Icc (0 : ℝ) 1, u (t : S¹) = Φ t (u ((0 : ℝ) : S¹)) := fun t ht =>
      eq_of_solutions A (f := fun t : ℝ => u (t : S¹)) (fun t _ => (hu t).hasDerivWithinAt)
        (hΦv (u ((0 : ℝ) : S¹))) (by rw [h0]; rfl) ht
    refine ⟨u ((0 : ℝ) : S¹), fun h2 => hu0 ?_, ?_⟩
    · ext1 x
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      have e2 : ((t : ℝ) : S¹) = ((Int.fract t : ℝ) : S¹) := by
        have : t = Int.fract t + ⌊t⌋ := (Int.fract_add_floor t).symm
        conv_lhs => rw [this]
        rw [AddCircle.coe_add, coe_int_eq_zero, add_zero]
      change u ((t : ℝ) : S¹) = 0
      rw [e2, h1 _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, h2, map_zero]
    · rw [← h1 1 (by simp), hone]
  · rintro ⟨v, hv0, hv⟩
    obtain ⟨u, hu, hu'⟩ := exists_loop_of_solution (hΦv v) (by rw [h0, hv]; rfl)
    refine ⟨u, fun h1 => hv0 ?_, hu'⟩
    have h2 := hu 0 (by simp)
    rw [h1, h0] at h2
    exact h2.symm

end Loops

/-! ### The return map -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {J : H.CompatibleJ} {J₀ : ComplexStr F}

namespace SpecialCoord

variable {φ : SpecialCoord J J₀} {τ : ℝ}

theorem lift_nat (φ : SpecialCoord J J₀) (k : ℕ) : φ.lift ((k : ℝ), 0) = φ.lift (0, 0) ∧
    φ.D ((k : ℝ), 0) = φ.D (0, 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (((k + 1 : ℕ) : ℝ), (0 : F)) = ((k : ℝ), 0) + (1, 0) := by simp
    rw [e, φ.lift_add_one, φ.D_add_one (φ.axis_mem _)]
    exact ih

/-- **The flow of `R` in special coordinates**: near `γ(0)` the flow `φ_{kτ}` is `x ↦ α(x, k)` with
derivative `(h, v) ↦ (h, Φ(1) v)` at `0`. -/
theorem exists_flow_special (hγ : SolvesReeb H φ.loop τ) (hτ : 0 < τ) {k : ℕ} (hk : 1 ≤ k)
    {Φ : ℝ → F →L[ℝ] F} (h0 : Φ 0 = ContinuousLinearMap.id ℝ F)
    (hΦ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt Φ ((coverLoop k (φ.B τ) (t : S¹)).comp (Φ t)) (Icc 0 1) t) :
    ∃ β : ℝ × F → ℝ × F, β (0, 0) = ((k : ℝ), 0) ∧
      HasFDerivAt β ((ContinuousLinearMap.id ℝ ℝ).prodMap (Φ 1)) (0, 0) ∧
      ∀ᶠ x in 𝓝 ((0 : ℝ), (0 : F)), IsTraj H.reeb (k * τ) (φ.lift x) (φ.lift (β x)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨α, h1, h2, h3⟩ := exists_flow_along φ.isOpen_dom (f := φ.field τ)
    (fun y hy => (φ.contDiffAt_field τ hy).contDiffWithinAt) (a := -1) (b := k + 1) (by simp)
    (by positivity) (c := fun t => (t, 0)) (fun t _ => φ.axis_mem t) (fun t _ => by
      rw [field_axis hγ]
      exact ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : F))).hasDerivWithinAt)
  have hkI : (k : ℝ) ∈ Icc (-1 : ℝ) (k + 1) := ⟨by linarith, by linarith⟩
  refine ⟨fun x => α x k, h2 k hkI, ?_, ?_⟩
  · -- the linearized equation on `[0, k + 1]`
    have hAc : Continuous fun t : ℝ =>
        ContinuousLinearMap.compL ℝ (ℝ × F) (ℝ × F) (ℝ × F) (φ.Bhat τ t) :=
      (ContinuousLinearMap.compL ℝ (ℝ × F) (ℝ × F) (ℝ × F)).continuous.comp (φ.continuous_Bhat τ)
    obtain ⟨D', hD'0, hD'⟩ := exists_linear_solution (b := (k : ℝ) + 1) (by positivity)
      hAc.continuousOn (ContinuousLinearMap.id ℝ (ℝ × F))
    -- `D(t) = 1 × Φ(t / k)` on `[0, k]`
    let I₁ : (F →L[ℝ] F) →L[ℝ] (ℝ × F →L[ℝ] ℝ × F) :=
      (ContinuousLinearMap.compL ℝ (ℝ × F) F (ℝ × F) (ContinuousLinearMap.inr ℝ ℝ F)).comp
        ((ContinuousLinearMap.compL ℝ (ℝ × F) F F).flip (ContinuousLinearMap.snd ℝ ℝ F))
    let D : ℝ → ℝ × F →L[ℝ] ℝ × F := fun t =>
      (ContinuousLinearMap.inl ℝ ℝ F).comp (ContinuousLinearMap.fst ℝ ℝ F) + I₁ (Φ (t / k))
    have hDa : ∀ t (x : ℝ × F), D t x = (x.1, Φ (t / k) x.2) := fun t x => by
      change ((x.1, (0 : F)) + ((0 : ℝ), Φ (t / k) x.2)) = _
      simp
    have hD0 : D 0 = ContinuousLinearMap.id ℝ (ℝ × F) := ContinuousLinearMap.ext fun x => by
      rw [hDa, zero_div, h0]; rfl
    have hD : ∀ t ∈ Icc (0 : ℝ) k, HasDerivWithinAt D ((φ.Bhat τ t).comp (D t)) (Icc 0 k) t :=
        fun t ht => by
      have ht' : t / k ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hk0.le, (div_le_one hk0).2 ht.2⟩
      have a1 : HasDerivWithinAt (fun t : ℝ => t / k) (1 / k) (Icc 0 (k : ℝ)) t :=
        ((hasDerivAt_id t).div_const (k : ℝ)).hasDerivWithinAt
      have a2 := HasDerivWithinAt.scomp t (hΦ _ ht') a1 (fun s hs =>
        (⟨div_nonneg hs.1 hk0.le, (div_le_one hk0).2 hs.2⟩ : s / k ∈ Icc (0 : ℝ) 1))
      have a3 := (I₁.hasFDerivAt.comp_hasDerivWithinAt t a2).const_add
        ((ContinuousLinearMap.inl ℝ ℝ F).comp (ContinuousLinearMap.fst ℝ ℝ F))
      refine a3.congr_deriv (ContinuousLinearMap.ext fun x => ?_)
      change ((0 : ℝ), ((1 / k : ℝ) • (coverLoop k (φ.B τ) ((t / k : ℝ) : S¹)).comp (Φ (t / k))) x.2) =
        φ.Bhat τ t (D t x)
      rw [hDa, Bhat_apply hγ hτ.ne', coverLoop_coe, mul_div_cancel₀ _ hk0.ne']
      refine Prod.ext rfl ?_
      change (1 / k : ℝ) • (k : ℝ) • φ.B τ (t : S¹) (Φ (t / k) x.2) = _
      rw [smul_smul, one_div, inv_mul_cancel₀ hk0.ne', one_smul]
    -- the two solutions agree
    let M : C(S¹, ℝ × F →L[ℝ] ℝ × F) := loopLift (φ.Bhat τ) (φ.Bhat_add_one τ) (φ.continuous_Bhat τ)
    have hDD : D k = D' k := by
      have b1 := dist_le_of_solutions (v := fun t (y : ℝ × F →L[ℝ] ℝ × F) => (φ.Bhat τ t).comp y)
        (K := ‖M‖₊) (fun t => LipschitzWith.of_dist_le_mul fun y z => by
          rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (M.norm_coe_le_norm (t : S¹)) (norm_nonneg _)))
        hD (fun t ht => (hD' t ⟨ht.1, by linarith [ht.2]⟩).mono
          (Icc_subset_Icc_right (by linarith))) le_rfl hk0.le (t := k) ⟨hk0.le, le_rfl⟩
      rw [hD0, hD'0, dist_self, zero_mul] at b1
      exact dist_le_zero.1 b1
    have h4 := h3 D' hD'0 hD' k ⟨hk0.le, by linarith⟩
    have h5 : D' k = (ContinuousLinearMap.id ℝ ℝ).prodMap (Φ 1) := ContinuousLinearMap.ext fun x => by
      rw [← hDD, hDa, div_self hk0.ne']; rfl
    rw [h5] at h4
    exact h4
  · filter_upwards [h1] with x hx
    refine ⟨fun s => φ.lift (α x (s / τ)), τ, hτ, ?_, ?_, fun s hs => ?_⟩
    · change φ.lift (α x (0 / τ)) = _; rw [zero_div, hx.1]
    · change φ.lift (α x (k * τ / τ)) = _; rw [mul_div_cancel_right₀ _ hτ.ne']
    · have hs1 : -1 < s / τ := by rw [lt_div_iff₀ hτ]; linarith [hs.1]
      have hs2 : s / τ < k + 1 := by rw [div_lt_iff₀ hτ]; linarith [hs.2]
      obtain ⟨hU, hd⟩ := hx.2 (s / τ) ⟨hs1.le, hs2.le⟩
      have h4 := hd.hasDerivAt (Icc_mem_nhds hs1 hs2)
      have h5 : HasDerivAt (fun s : ℝ => s / τ) (1 / τ) s := (hasDerivAt_id s).div_const τ
      have h6 := HasDerivAt.scomp s h4 h5
      have h7 := HasMFDerivAt.comp s (φ.hasMFDerivAt hU) h6.hasFDerivAt.hasMFDerivAt
      refine (h7.congr_mfderiv ?_).hasMFDerivWithinAt
      refine ContinuousLinearMap.ext_ring ?_
      change φ.D (α x (s / τ)) ((1 : ℝ) • (1 / τ) • φ.field τ (α x (s / τ))) =
        (1 : ℝ) • H.reeb (φ.lift (α x (s / τ)))
      rw [one_smul, one_smul, map_smul, φ.D_field τ hU, smul_smul, one_div,
        inv_mul_cancel₀ hτ.ne', one_smul]

variable [T2Space Q]

/-- **The linearized return map in special coordinates**: `Tφ_T(Tφ⁻¹(0, v)) = Tφ⁻¹(0, Φ(1) v)`. -/
theorem linReturn_special {P : PeriodicOrbit E Q} (hP : IsReebOrbit H P) (hφ : φ.IsFor P)
    {Φ : ℝ → F →L[ℝ] F} (h0 : Φ 0 = ContinuousLinearMap.id ℝ F)
    (hΦ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt Φ ((coverLoop P.k (φ.B P.minPeriod) (t : S¹)).comp (Φ t)) (Icc 0 1) t)
    (v : F) (hv : φ.D (0, 0) (0, v) ∈ H.xi (φ.loop ((0 : ℝ) : S¹))) :
    (linReturn H P φ.loop ((0 : ℝ) : S¹) ⟨φ.D (0, 0) (0, v), hv⟩ : E) =
      φ.D (0, 0) (0, Φ 1 v) := by
  obtain ⟨γ, hγP, e⟩ := hφ
  have hγ : SolvesReeb H φ.loop P.minPeriod := by rw [e]; exact hP γ hγP
  obtain ⟨A, hA⟩ := hP.exists_germ hγP ((0 : ℝ) : S¹)
  rw [← e] at hA
  obtain ⟨β, hβ0, hβ, hβt⟩ := exists_flow_special hγ P.minPeriod_pos P.one_le h0 hΦ
  rw [P.k_mul_minPeriod] at hβt
  -- the two expressions of the flow
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) (flowMap H.reeb P.T ∘ φ.lift) ((0 : ℝ), (0 : F))
      (A.comp (φ.D (0, 0))) := HasMFDerivAt.comp _ hA.deriv (φ.hasMFDerivAt (φ.axis_mem 0))
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) (φ.lift ∘ β) ((0 : ℝ), (0 : F))
      ((φ.D ((P.k : ℝ), 0)).comp ((ContinuousLinearMap.id ℝ ℝ).prodMap (Φ 1))) :=
    HasMFDerivAt.comp _ (by rw [hβ0]; exact φ.hasMFDerivAt (φ.axis_mem _)) hβ.hasMFDerivAt
  have h3 : flowMap H.reeb P.T ∘ φ.lift =ᶠ[𝓝 ((0 : ℝ), (0 : F))] φ.lift ∘ β := by
    filter_upwards [hβt] with x hx
    exact hx.flowMap_eq H.isSmoothField_reeb P.T_pos.le
  have h4 := hasMFDerivAt_unique (h1.congr_of_eventuallyEq h3.symm) h2
  rw [(φ.lift_nat P.k).2] at h4
  rw [linReturn_eq hA, xiMap_apply hA.preserves]
  have h5 := congrArg (fun L : ℝ × F →L[ℝ] E => L (0, v)) h4
  exact h5

/-- **The linearized return map is conjugate to `Φ(1)`.** -/
theorem linReturn_conj_special {P : PeriodicOrbit E Q} (hP : IsReebOrbit H P) (hφ : φ.IsFor P)
    {Φ : ℝ → F →L[ℝ] F} (h0 : Φ 0 = ContinuousLinearMap.id ℝ F)
    (hΦ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt Φ ((coverLoop P.k (φ.B P.minPeriod) (t : S¹)).comp (Φ t)) (Icc 0 1) t) :
    ∃ e : F ≃ₗ[ℝ] H.xi (φ.loop ((0 : ℝ) : S¹)),
      linReturn H P φ.loop ((0 : ℝ) : S¹) = e.conj (Φ 1).toLinearMap := by
  obtain ⟨γ, hγP, e⟩ := id hφ
  have hγ : SolvesReeb H φ.loop P.minPeriod := by rw [e]; exact hP γ hγP
  have hxi : ∀ v : F, φ.D (0, 0) (0, v) ∈ H.xi (φ.loop ((0 : ℝ) : S¹)) := fun v => φ.xi 0 v
  let e₀ : F →ₗ[ℝ] H.xi (φ.loop ((0 : ℝ) : S¹)) :=
    LinearMap.codRestrict _ ((φ.D (0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ F)).toLinearMap hxi
  have he₀ : Bijective e₀ := by
    refine ⟨fun v w hvw => inr_injective (ψ := φ) 0 (congrArg Subtype.val hvw), fun x => ?_⟩
    set w := (φ.D (0, 0)).inverse (x : E) with hw
    have h3 : φ.D (0, 0) w = x := φ.D_inverse (φ.axis_mem 0) _
    have h4 := lam_axis hγ 0 w
    rw [pullV_one] at h4
    change H.lam (φ.loop ((0 : ℝ) : S¹)) ![φ.D (0, 0) w] = _ at h4
    rw [h3, H.mem_xi.1 x.2] at h4
    have h5 : w = (0, w.2) :=
      Prod.ext ((mul_eq_zero.1 h4.symm).resolve_right P.minPeriod_pos.ne') rfl
    rw [h5] at h3
    exact ⟨w.2, Subtype.ext h3⟩
  refine ⟨LinearEquiv.ofBijective e₀ he₀, LinearMap.ext fun x => ?_⟩
  obtain ⟨v, rfl⟩ := he₀.2 x
  rw [LinearEquiv.conj_apply_apply]
  have h6 : (LinearEquiv.ofBijective e₀ he₀).symm (e₀ v) = v :=
    (LinearEquiv.ofBijective e₀ he₀).symm_apply_apply v
  rw [h6]
  exact Subtype.ext (linReturn_special hP hφ h0 hΦ v (hxi v))

/-- **Non-degeneracy in special coordinates**: `([γ], T, k)` is non-degenerate if and only if `1` is not
an eigenvalue of `Φ(1)`. -/
theorem isNondegenerate_iff_special {P : PeriodicOrbit E Q} (hP : IsReebOrbit H P) (hφ : φ.IsFor P)
    {Φ : ℝ → F →L[ℝ] F} (h0 : Φ 0 = ContinuousLinearMap.id ℝ F)
    (hΦ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt Φ ((coverLoop P.k (φ.B P.minPeriod) (t : S¹)).comp (Φ t)) (Icc 0 1) t) :
    P.IsNondegenerate H ↔ ∀ v : F, Φ 1 v = v → v = 0 := by
  obtain ⟨γ, hγP, e⟩ := id hφ
  have hγ : SolvesReeb H φ.loop P.minPeriod := by rw [e]; exact hP γ hγP
  have hxi : ∀ v : F, φ.D (0, 0) (0, v) ∈ H.xi (φ.loop ((0 : ℝ) : S¹)) := fun v => φ.xi 0 v
  have hR := linReturn_special hP hφ h0 hΦ
  rw [isNondegenerate_iff hP hγP ((0 : ℝ) : S¹), ← e, ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h1 v hv
    by_contra hv0
    refine h1 (Module.End.hasEigenvalue_of_hasEigenvector
      (x := (⟨φ.D (0, 0) (0, v), hxi v⟩ : H.xi (φ.loop ((0 : ℝ) : S¹))))
      ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h2 => hv0 ?_⟩)
    · rw [one_smul]
      exact Subtype.ext ((hR v (hxi v)).trans (by rw [hv]))
    · refine inr_injective (ψ := φ) 0 ?_
      refine (congrArg Subtype.val h2).trans ?_
      exact (map_zero (φ.D (0, 0))).symm
  · intro h1 h2
    obtain ⟨x, hx, hx0⟩ := h2.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, one_smul] at hx
    -- `x = Tφ⁻¹(0, v)`
    set w := (φ.D (0, 0)).inverse (x : E) with hw
    have h3 : φ.D (0, 0) w = x := φ.D_inverse (φ.axis_mem 0) _
    have h4 := lam_axis hγ 0 w
    rw [pullV_one] at h4
    change H.lam (φ.loop ((0 : ℝ) : S¹)) ![φ.D (0, 0) w] = _ at h4
    rw [h3, H.mem_xi.1 x.2] at h4
    have h5 : w = (0, w.2) :=
      Prod.ext ((mul_eq_zero.1 h4.symm).resolve_right P.minPeriod_pos.ne') rfl
    rw [h5] at h3
    have h6 : x = ⟨φ.D (0, 0) (0, w.2), hxi w.2⟩ := Subtype.ext h3.symm
    have h7 : Φ 1 w.2 = w.2 := by
      refine inr_injective (ψ := φ) 0 ?_
      rw [← hR w.2 (hxi w.2), ← h6, hx, h6]
    refine hx0 (Subtype.ext ?_)
    rw [← h3, h1 _ h7]
    exact map_zero (φ.D (0, 0))

end SpecialCoord

end SFT
