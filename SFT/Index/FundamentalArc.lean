import SFT.Index.LoopClasses
import SFT.PeriodMap

/-!
# The arcs of the linear equations `Φ' = k B(kt) Φ`

**Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, 18.18–18.20.**  If `J₀ B(t)` is symmetric the solution
of `Φ' = B(t) Φ`, `Φ(0) = 1` is symplectic.

## Main definitions

* `IsFlow B b X`: `X' = B(t) X` on `[0, b]`, `X(0) = 1`.
* **`IsFundamental A Φ`**: the arc `Φ ∈ Σ(n)` is the fundamental solution of `Φ' = A(t) Φ` on `[0, 1]`.
* `shiftArcLoop k B c`: the loop `t ↦ k B(kt - c)`; `spLoop`: a unitary loop as a loop in `Sp(n)`.

## Main results

* `mem_Sp_of_solution`, `exists_flow`, **`exists_fundamental_arc`**, `IsFundamental.unique`.
* **`cz_shift`**: the index does not depend on the phase `c`.
* **`cz_transform`**: if `U' = B'(t - c) U - U B(t)`, `U` a unitary loop, the indices of `kB'(kt)` and `kB(kt)` differ by
  `2 k μ_M(U)`.
* `maslov_cover`: the index of `t ↦ α(k t)` is `k μ_M(α)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped RealInnerProductSpace unitInterval

noncomputable section

namespace SFT

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => UnitAddCircle

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J : ComplexStr F}

/-! ### Solutions are symplectic -/

/-- **The solution of `X' = A(t) X`, `X(0) = 1` is symplectic if `J₀ A(t)` is symmetric.** -/
theorem mem_Sp_of_solution {A X : ℝ → F →L[ℝ] F} {b : ℝ} (hA : ∀ t u v, ⟪J.J (A t u), v⟫ = ⟪u, J.J (A t v)⟫)
    (h0 : X 0 = 1) (hX : ∀ t ∈ Icc 0 b, HasDerivWithinAt X ((A t).comp (X t)) (Icc 0 b) t) {t : ℝ} (ht : t ∈ Icc 0 b) :
    X t ∈ Sp J := mem_Sp_iff.2 fun u v => by
  have hXv : ∀ v : F, ∀ t ∈ Icc 0 b, HasDerivWithinAt (fun t => X t v) (A t (X t v)) (Icc 0 b) t := fun v t ht => by
    have := (hX t ht).clm_apply (hasDerivWithinAt_const t (Icc 0 b) v)
    simpa using! this
  have h1 : ∀ t ∈ Icc 0 b, HasDerivWithinAt (fun t => ⟪J.J (X t u), X t v⟫) 0 (Icc 0 b) t := fun t ht => by
    have h2 := (J.J.hasFDerivAt.comp_hasDerivWithinAt t (hXv u t ht)).inner ℝ (hXv v t ht)
    refine h2.congr_deriv ?_
    change ⟪J.J (X t u), A t (X t v)⟫ + ⟪J.J (A t (X t u)), X t v⟫ = 0
    rw [hA, J.skew]; ring
  have h2 := constant_of_has_deriv_right_zero (fun t ht => (h1 t ht).continuousWithinAt)
    (fun t ht => (h1 t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)) t ht
  rw [h2, h0]; rfl

/-- `X' = B(t) X` on `[0, b]`, `X(0) = 1`. -/
structure IsFlow (B : C(S¹, F →L[ℝ] F)) (b : ℝ) (X : C(ℝ, Sp J)) : Prop where
  zero : X 0 = 1
  deriv : ∀ t ∈ Icc 0 b, HasDerivWithinAt (fun t => (X t : F →L[ℝ] F)) ((B (t : S¹)).comp (X t : F →L[ℝ] F)) (Icc 0 b) t

theorem exists_flow {B : C(S¹, F →L[ℝ] F)} (hB : IsSymmLoop J B) {b : ℝ} (hb : 0 ≤ b) :
    ∃ X : C(ℝ, Sp J), IsFlow B b X := by
  have hc : Continuous fun t : ℝ => ContinuousLinearMap.compL ℝ F F F (B (t : S¹)) :=
    (ContinuousLinearMap.compL ℝ F F F).continuous.comp (B.continuous.comp continuous_coeCircle)
  obtain ⟨D, h0, hD⟩ := exists_linear_solution hb hc.continuousOn (1 : F →L[ℝ] F)
  have hs : ∀ t ∈ Icc 0 b, D t ∈ Sp J := fun t ht =>
    mem_Sp_of_solution (A := fun t => B (t : S¹)) (fun t => hB t) h0 hD ht
  have hDc : ContinuousOn D (Icc 0 b) := fun t ht => (hD t ht).continuousWithinAt
  let X : C(ℝ, Sp J) := ⟨fun t => ⟨D (projIcc 0 b hb t), hs _ (projIcc 0 b hb t).2⟩, Continuous.subtype_mk
    ((continuousOn_iff_continuous_domRestrict.1 hDc).comp continuous_projIcc) _⟩
  have hX : ∀ t ∈ Icc 0 b, (X t : F →L[ℝ] F) = D t := fun t ht => by
    change D (projIcc 0 b hb t) = D t; rw [projIcc_of_mem hb ht]
  refine ⟨X, Subtype.ext ((hX 0 ⟨le_rfl, hb⟩).trans h0), fun t ht => ?_⟩
  rw [hX t ht]
  exact (hD t ht).congr (fun s hs => hX s hs) (hX t ht)

theorem IsFlow.mono {B : C(S¹, F →L[ℝ] F)} {b b' : ℝ} {X : C(ℝ, Sp J)} (h : IsFlow B b X) (hb : b' ≤ b) : IsFlow B b' X :=
  ⟨h.zero, fun t ht => (h.deriv t ⟨ht.1, ht.2.trans hb⟩).mono (Icc_subset_Icc_right hb)⟩

/-- Every solution of `Y' = B(t) Y` is `Y(t) = X(t) Y(0)`. -/
theorem IsFlow.eq_comp {B : C(S¹, F →L[ℝ] F)} {b : ℝ} {X : C(ℝ, Sp J)} (h : IsFlow B b X) {Y : ℝ → F →L[ℝ] F}
    (hY : ∀ t ∈ Icc 0 b, HasDerivWithinAt Y ((B (t : S¹)).comp (Y t)) (Icc 0 b) t) {t : ℝ} (ht : t ∈ Icc 0 b) :
    Y t = (X t : F →L[ℝ] F).comp (Y 0) := by
  have hZ : ∀ t ∈ Icc 0 b, HasDerivWithinAt (fun t => (X t : F →L[ℝ] F).comp (Y 0))
      ((B (t : S¹)).comp ((X t : F →L[ℝ] F).comp (Y 0))) (Icc 0 b) t := fun t ht => by
    have h1 := (h.deriv t ht).clm_comp (hasDerivWithinAt_const t (Icc 0 b) (Y 0))
    refine h1.congr_deriv ?_
    rw [ContinuousLinearMap.comp_zero, add_zero, ContinuousLinearMap.comp_assoc]
  have h1 := dist_le_of_solutions (v := fun t (y : F →L[ℝ] F) => (B (t : S¹)).comp y) (K := ‖B‖₊)
    (fun t => LipschitzWith.of_dist_le_mul fun y z => by
      rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (B.norm_coe_le_norm (t : S¹)) (norm_nonneg _)))
    hY hZ le_rfl (ht.1.trans ht.2) ht
  have h2 : (X 0 : F →L[ℝ] F).comp (Y 0) = Y 0 := by rw [h.zero]; exact ContinuousLinearMap.id_comp _
  rw [h2, dist_self, zero_mul] at h1
  exact dist_le_zero.1 h1

theorem coe_nat_circle (m : ℕ) : ((m : ℝ) : S¹) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨m, by simp⟩

/-- `X(t + m) = X(t) X(m)` for `m ∈ ℕ`. -/
theorem IsFlow.add_nat {B : C(S¹, F →L[ℝ] F)} {b : ℝ} {X : C(ℝ, Sp J)} (h : IsFlow B b X) (m : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (htm : t + m ≤ b) : X (t + m) = X t * X m := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hY : ∀ t ∈ Icc 0 (b - m), HasDerivWithinAt (fun t => (X (t + m) : F →L[ℝ] F))
      ((B (t : S¹)).comp (X (t + m) : F →L[ℝ] F)) (Icc 0 (b - m)) t := fun t ht => by
    have hmaps : MapsTo (fun t : ℝ => t + m) (Icc 0 (b - m)) (Icc 0 b) := fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 := HasDerivWithinAt.scomp t (h.deriv _ (hmaps ht)) ((hasDerivAt_id t).add_const (m : ℝ)).hasDerivWithinAt hmaps
    rw [one_smul, AddCircle.coe_add, coe_nat_circle, add_zero] at h1
    exact h1
  have h2 := (h.mono (by linarith)).eq_comp hY ⟨ht, by linarith⟩
  rw [zero_add] at h2
  exact Subtype.ext h2

/-! ### Fundamental arcs -/

/-- **`Φ` is the fundamental solution of `Φ' = A(t) Φ`, `Φ(0) = 1` on `[0, 1]`.** -/
def IsFundamental (A : C(S¹, F →L[ℝ] F)) (Φ : SpArc J) : Prop := ∃ X : ℝ → F →L[ℝ] F,
  (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt X ((A (t : S¹)).comp (X t)) (Icc 0 1) t) ∧ ∀ t : I, (Φ.path t : F →L[ℝ] F) = X t

/-- The fundamental arc has the values of any solution with `X(0) = 1`. -/
theorem IsFundamental.eq {A : C(S¹, F →L[ℝ] F)} {Φ : SpArc J} (h : IsFundamental A Φ) {X : ℝ → F →L[ℝ] F} (h0 : X 0 = 1)
    (hX : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt X ((A (t : S¹)).comp (X t)) (Icc 0 1) t) (t : I) :
    (Φ.path t : F →L[ℝ] F) = X t := by
  obtain ⟨Y, hY, hY'⟩ := h
  have hY0 : Y 0 = 1 := by
    have := hY' 0
    rw [Φ.zero, Icc.coe_zero] at this; exact this.symm
  rw [hY' t]
  have hv : ∀ {X : ℝ → F →L[ℝ] F}, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt X ((A (t : S¹)).comp (X t)) (Icc 0 1) t) →
      ∀ v : F, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => X t v) (A (t : S¹) (X t v)) (Icc 0 1) t :=
    fun hX v t ht => by
      have := (hX t ht).clm_apply (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) v)
      simpa using! this
  exact ContinuousLinearMap.ext fun v => eq_of_solutions A (hv hY v) (hv hX v) (by rw [hY0, h0]) t.2

theorem IsFundamental.unique {A : C(S¹, F →L[ℝ] F)} {Φ Ψ : SpArc J} (h : IsFundamental A Φ) (h' : IsFundamental A Ψ) :
    Φ = Ψ := by
  obtain ⟨Y, hY, hY'⟩ := h'
  have hY0 : Y 0 = 1 := by
    have := hY' 0
    rw [Ψ.zero, Icc.coe_zero] at this; exact this.symm
  exact SpArc.ext fun t => Subtype.ext ((h.eq hY0 hY t).trans (hY' t).symm)

/-- **The arc of the equation**, if `J₀ A(t)` is symmetric and `Φ(1)` has no eigenvalue `1`. -/
theorem exists_fundamental_arc {A : C(S¹, F →L[ℝ] F)} (hA : IsSymmLoop J A)
    (h : ∀ X : ℝ → F →L[ℝ] F, X 0 = 1 → (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt X ((A (t : S¹)).comp (X t)) (Icc 0 1) t) →
      ∀ v, X 1 v = v → v = 0) : ∃ Φ : SpArc J, IsFundamental A Φ := by
  obtain ⟨X, hX⟩ := exists_flow hA zero_le_one
  have h0 : ((X 0 : Sp J) : F →L[ℝ] F) = 1 := by rw [hX.zero]; rfl
  refine ⟨⟨⟨fun t => X t, X.continuous.comp continuous_subtype_val⟩, hX.zero, h (fun t => X t) h0 hX.deriv⟩,
    fun t => X t, hX.deriv, fun _ => rfl⟩

/-! ### The phase -/

/-- The loop `t ↦ k B(k t - c)`. -/
def shiftArcLoop (k : ℕ) (B : C(S¹, F →L[ℝ] F)) (c : ℝ) : C(S¹, F →L[ℝ] F) :=
  ⟨fun x => (k : ℝ) • B (k • x - (c : S¹)),
    (B.continuous.comp ((continuous_nsmul k).sub continuous_const)).const_smul (k : ℝ)⟩

theorem shiftArcLoop_coe (k : ℕ) (B : C(S¹, F →L[ℝ] F)) (c t : ℝ) :
    shiftArcLoop k B c (t : S¹) = (k : ℝ) • B ((k * t - c : ℝ) : S¹) := by
  change (k : ℝ) • B (k • (t : S¹) - (c : S¹)) = _
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_sub]

theorem shiftArcLoop_zero (k : ℕ) (B : C(S¹, F →L[ℝ] F)) : shiftArcLoop k B 0 = coverLoop k B := ContinuousMap.ext fun x => by
  change (k : ℝ) • B (k • x - ((0 : ℝ) : S¹)) = _
  rw [AddCircle.coe_zero, sub_zero]; rfl

theorem isSymmLoop_cover {B : C(S¹, F →L[ℝ] F)} (hB : IsSymmLoop J B) (k : ℕ) : IsSymmLoop J (coverLoop k B) :=
  fun x u v => by
    change ⟪J.J ((k : ℝ) • (B (k • x) : F →L[ℝ] F) u), v⟫ = ⟪u, J.J ((k : ℝ) • (B (k • x) : F →L[ℝ] F) v)⟫
    rw [J.J.map_smul, J.J.map_smul, real_inner_smul_left, real_inner_smul_right, hB]

/-- **The index does not depend on the phase.** -/
theorem cz_shift {B : C(S¹, F →L[ℝ] F)} (hB : IsSymmLoop J B) (k : ℕ) (c : ℝ) {Φ Ψ : SpArc J}
    (hΦ : IsFundamental (coverLoop k B) Φ) (hΨ : IsFundamental (shiftArcLoop k B c) Ψ) : cz Φ = cz Ψ := by
  obtain ⟨N, hN⟩ := exists_nat_ge |c|
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN0 : (0 : ℝ) ≤ N := (abs_nonneg c).trans hN
  obtain ⟨X, hX⟩ := exists_flow hB (b := k + 2 * N) (by positivity)
  let r : I → ℝ := fun s => N - s * c
  have hr : ∀ s, 0 ≤ r s ∧ r s ≤ 2 * N := fun s => by
    have h1 : |(s : ℝ) * c| ≤ N := by
      rw [abs_mul, abs_of_nonneg s.2.1]
      exact (mul_le_of_le_one_left (abs_nonneg c) s.2.2).trans hN
    have h2 := abs_le.1 h1
    exact ⟨by simp only [r]; linarith, by simp only [r]; linarith⟩
  -- the solution for the phase `s c`
  let Y : I → ℝ → F →L[ℝ] F := fun s t => (X (k * t + r s) * (X (r s))⁻¹ : Sp J)
  have hY : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (Y s) ((shiftArcLoop k B (s * c) (t : S¹)).comp (Y s t)) (Icc 0 1) t :=
      fun s t ht => by
    have hmaps : MapsTo (fun t : ℝ => k * t + r s) (Icc 0 1) (Icc 0 (k + 2 * N)) := fun t ht =>
      ⟨add_nonneg (mul_nonneg hk0 ht.1) (hr s).1, add_le_add (mul_le_of_le_one_right hk0 ht.2) (hr s).2⟩
    have h1 : HasDerivWithinAt (fun t : ℝ => k * t + r s) (k : ℝ) (Icc 0 1) t := by
      simpa using (((hasDerivAt_id t).const_mul (k : ℝ)).add_const (r s)).hasDerivWithinAt
    have h2 := HasDerivWithinAt.scomp t (hX.deriv _ (hmaps ht)) h1 hmaps
    have h3 := h2.clm_comp (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (((X (r s))⁻¹ : Sp J) : F →L[ℝ] F))
    refine h3.congr_deriv ?_
    have e : ((k * t + r s : ℝ) : S¹) = ((k * t - s * c : ℝ) : S¹) := by
      rw [show k * t + r s = (k * t - s * c) + N by simp only [r]; ring, AddCircle.coe_add, coe_nat_circle, add_zero]
    rw [ContinuousLinearMap.comp_zero, add_zero, shiftArcLoop_coe, e]
    rfl
  have hY0 : ∀ s, Y s 0 = 1 := fun s => by
    simp only [Y]; rw [mul_zero, zero_add, mul_inv_cancel]; rfl
  -- the end points
  have hΦ1 : Φ.path 1 = X k := by
    have h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => (X (k * t) : F →L[ℝ] F))
        ((coverLoop k B (t : S¹)).comp (X (k * t) : F →L[ℝ] F)) (Icc 0 1) t := fun t ht => by
      have hmaps : MapsTo (fun t : ℝ => k * t) (Icc 0 1) (Icc 0 (k + 2 * N)) := fun t ht =>
        ⟨mul_nonneg hk0 ht.1, by have := mul_le_of_le_one_right hk0 ht.2; linarith⟩
      have h2 : HasDerivWithinAt (fun t : ℝ => k * t) (k : ℝ) (Icc 0 1) t := by
        simpa using ((hasDerivAt_id t).const_mul (k : ℝ)).hasDerivWithinAt
      have h3 := HasDerivWithinAt.scomp t (hX.deriv _ (hmaps ht)) h2 hmaps
      rw [coverLoop_coe]; exact h3
    have h2 := hΦ.eq (X := fun t => X (k * t)) (by rw [mul_zero, hX.zero]; rfl) h1 1
    rw [Icc.coe_one, mul_one] at h2
    exact Subtype.ext h2
  have hnd : Nondeg (X k) := hΦ1 ▸ Φ.nondeg
  have hend : ∀ s, X (k * ((1 : I) : ℝ) + r s) * (X (r s))⁻¹ = X (r s) * X k * (X (r s))⁻¹ := fun s => by
    rw [Icc.coe_one, mul_one, add_comm, hX.add_nat k (hr s).1 (by linarith [(hr s).2])]
  have hYc : Continuous fun p : I × I => X (k * (p.2 : ℝ) + r p.1) * (X (r p.1))⁻¹ := by
    have hrc : Continuous r := by fun_prop
    exact (X.continuous.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).add
      (hrc.comp continuous_fst))).mul (X.continuous.comp (hrc.comp continuous_fst)).inv
  let Θ : I → SpArc J := fun s =>
    { path := ⟨fun t => X (k * (t : ℝ) + r s) * (X (r s))⁻¹, hYc.comp (continuous_const.prodMk continuous_id)⟩
      zero := by
        change X (k * ((0 : I) : ℝ) + r s) * (X (r s))⁻¹ = 1
        rw [Icc.coe_zero, mul_zero, zero_add, mul_inv_cancel]
      nondeg := by
        change Nondeg (X (k * ((1 : I) : ℝ) + r s) * (X (r s))⁻¹)
        rw [hend]; exact hnd.conj _ }
  have hΘ : ∀ s : I, IsFundamental (shiftArcLoop k B (s * c)) (Θ s) := fun s => ⟨Y s, hY s, fun _ => rfl⟩
  have h0 := hΘ 0
  have h1 := hΘ 1
  rw [Icc.coe_zero, zero_mul, shiftArcLoop_zero] at h0
  rw [Icc.coe_one, one_mul] at h1
  rw [hΦ.unique h0, hΨ.unique h1]
  exact cz_eq_of_homotopy (continuous_arc_family hYc) 0 1

/-! ### Covers of loops -/

/-- The loop `t ↦ α(k t)`. -/
def coverSp (k : ℕ) (α : C(S¹, Sp J)) : C(S¹, Sp J) := α.comp ⟨fun x => k • x, continuous_nsmul k⟩

/-- **The index of `t ↦ α(kt)` is `k μ_M(α)`.** -/
theorem maslov_cover (k : ℕ) (α : C(S¹, Sp J)) : maslov (coverSp k α) = k * maslov α := by
  obtain ⟨ℓ, h1, h2, h3⟩ := hasDegree_maslov α
  have h4 : ∀ (m : ℕ) t, ℓ (t + m) = ℓ t + m * maslov α := fun m t => by
    induction m with
    | zero => simp
    | succ m ih => push_cast; rw [← add_assoc, h3, ih]; ring
  refine HasDegree.circleDegree_eq ⟨fun t => ℓ (k * t), h1.comp (by fun_prop), fun t => ?_, fun t => ?_⟩
  · rw [h2]
    change rho (α ((k * t : ℝ) : S¹)) = rho (α (k • (t : S¹)))
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  · change ℓ (k * (t + 1)) = ℓ (k * t) + _
    rw [mul_add, mul_one, h4]; push_cast; ring

/-- A unitary loop as a loop in `Sp(n)`. -/
def spLoop (𝒰 : UnitaryLoop J) : C(S¹, Sp J) :=
  ⟨fun t => Sp.ofUnitary (𝒰.U t) (𝒰.complex t) (𝒰.isom t), Continuous.subtype_mk 𝒰.U.continuous _⟩

theorem coe_spLoop (𝒰 : UnitaryLoop J) (t : S¹) : (spLoop 𝒰 t : F →L[ℝ] F) = 𝒰.U t := rfl

/-! ### The transformation -/

/-- **The change of the index**: let `U` be a unitary loop with `U'(t) = B'(t - c) U(t) - U(t) B(t)`.  Then the arcs of
`k B'(kt)` and `k B(kt)` satisfy `μ(Φ') = μ(Φ) + 2 k μ_M(U)`. -/
theorem cz_transform {B B' : C(S¹, F →L[ℝ] F)} (hB' : IsSymmLoop J B') (𝒰 : UnitaryLoop J) {c : ℝ}
    (hU : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 𝒰.U (t : S¹))
      ((B' ((t - c : ℝ) : S¹)).comp (𝒰.U (t : S¹)) - (𝒰.U (t : S¹)).comp (B (t : S¹))) t) (k : ℕ)
    {Φ Φ' : SpArc J} (hΦ : IsFundamental (coverLoop k B) Φ) (hΦ' : IsFundamental (coverLoop k B') Φ') :
    cz Φ' = cz Φ + 2 * (k * maslov (spLoop 𝒰)) := by
  let u₀ := spLoop 𝒰 0
  let α : C(S¹, Sp J) := coverSp k (spLoop 𝒰) * ContinuousMap.const S¹ u₀⁻¹
  have hα0 : α 0 = 1 := by
    change spLoop 𝒰 (k • (0 : S¹)) * u₀⁻¹ = 1
    rw [smul_zero, mul_inv_cancel]
  have hm : maslov α = k * maslov (spLoop 𝒰) := by
    change maslov (coverSp k (spLoop 𝒰) * ContinuousMap.const S¹ u₀⁻¹) = _
    rw [maslov_mul, maslov_const, add_zero, maslov_cover]
  let Ψ := loopMul α hα0 (Φ.conj u₀)
  have hΨp : ∀ t : I, Ψ.path t = spLoop 𝒰 ((k * (t : ℝ) : ℝ) : S¹) * Φ.path t * u₀⁻¹ := fun t => by
    change spLoop 𝒰 (k • ((t : ℝ) : S¹)) * u₀⁻¹ * (u₀ * Φ.path t * u₀⁻¹) = _
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]; group
  have hΨ : IsFundamental (shiftArcLoop k B' c) Ψ := by
    obtain ⟨X, hX, hX'⟩ := hΦ
    let v₀ : F →L[ℝ] F := ((u₀⁻¹ : Sp J) : F →L[ℝ] F)
    refine ⟨fun t => ((𝒰.U ((k * t : ℝ) : S¹)).comp (X t)).comp v₀, fun t ht => ?_, fun t => ?_⟩
    · have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) t := by simpa using (hasDerivAt_id t).const_mul (k : ℝ)
      have h2 := (HasDerivAt.scomp t (hU (k * t)) h1).hasDerivWithinAt (s := Icc 0 1)
      have h3 := (h2.clm_comp (hX t ht)).clm_comp (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) v₀)
      refine h3.congr_deriv (ContinuousLinearMap.ext fun v => ?_)
      rw [coverLoop_coe, shiftArcLoop_coe]
      change ((k : ℝ) • (B' ((k * t - c : ℝ) : S¹) (𝒰.U ((k * t : ℝ) : S¹) (X t (v₀ v))) -
        𝒰.U ((k * t : ℝ) : S¹) (B ((k * t : ℝ) : S¹) (X t (v₀ v)))) +
          𝒰.U ((k * t : ℝ) : S¹) ((k : ℝ) • B ((k * t : ℝ) : S¹) (X t (v₀ v)))) + 𝒰.U ((k * t : ℝ) : S¹) (X t 0) = 
        (k : ℝ) • B' ((k * t - c : ℝ) : S¹) (𝒰.U ((k * t : ℝ) : S¹) (X t (v₀ v)))
      rw [map_smul, map_zero, map_zero]; module
    · change _ = ((𝒰.U ((k * (t : ℝ) : ℝ) : S¹)).comp (X t)).comp v₀
      rw [hΨp, ← hX' t]; rfl
  rw [cz_shift hB' k c hΦ' hΨ, cz_loop_mul, cz_conj, hm]

end SFT
