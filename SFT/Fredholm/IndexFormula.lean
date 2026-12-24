import SFT.Fredholm.CylinderIndex
import SFT.Index.FundamentalFamily

/-!
# The index of `∂_s + J ∂_t + Z` on `ℝ × S¹` and the Conley–Zehnder index

**Sources.**  Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §18.4, say that the Conley–Zehnder index plays an important role
in the index theory of the Cauchy–Riemann operator; we found no formula there.  The formula is in Eliashberg–Givental–Hofer, *Introduction to
Symplectic Field Theory*, Proposition 1.7.1 (the dimension of the moduli spaces) and in the discussion of `∂_s - A(s)` in §1.8; for a cylinder
with one positive and one negative puncture it reads `μ(γ₊) - μ(γ₋)`.  The index of the periodic orbits is that of Lectures 18.3 and 15.3.

**Conventions.**  `D = ∂_s + J ∂_t + Z(s,t)`, `Z → S_±(t)` for `s → ±∞`.  So `D = ∂_s - A_±` near the ends with `A_± = -J ∂_t - S_±`
(`asymOp J S_±`), and the loops in the kernel of `A_±` solve `u' = J S_± u`.  `Φ_S` is the solution of `Φ' = J S(t) Φ`, `Φ(0) = 1`; it is
the arc whose index appears.  `μ` is normalized by `μ(e^{πit}) = 1` (`SFT.cz`).

**Results.**
* **`index_eq_cz`**: if `0 ∉ σ(A_±)`, `ind D = μ(Φ_{S_+}) - μ(Φ_{S_-})`.
* **`index_eq_cz_of_gap`**: if `0` may be an eigenvalue of `A_±`, on the weight `e^{δ|s|}`, for all `0 < ε < Δ`:
  `ind D = μ(Φ_{S_+ - ε}) - μ(Φ_{S_- + ε})`.
* **`TwoEnds.index_eq_cz`**, **`TwoEnds.index_constants_eq_cz`**: the same for the sc-operators of `SFT.Fredholm.TwoEnds`; with the asymptotic
  constants `ker A_+ ⊕ ker A_-` the index is `μ(Φ_{S_+ + ε}) - μ(Φ_{S_- - ε})`.
* **`index_scalar`**: constant scalars `Z → c_±`; it shows the sign: for `-2π < c_- < 0 < c_+ < 2π` the index is `+dim V`.

**Proof.**  The number `idx S S'` attached to the ends is additive (`idx_add`), locally constant (`idx_near`) and jumps by `dim ker A_S`
between `S - ε` and `S + ε` (`idx_crossing`); so does the Conley–Zehnder index (`SFT.loopCz_crossing`).  Any two loops are joined by a
path, on which finitely many such steps are enough.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg GWMemoir.NegWeight GWMemoir.General

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

universe v

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V}

/-! ### Smooth symmetric loops -/

variable (V) in
/-- The smooth loops of symmetric maps, with the `C⁰`-topology. -/
abbrev SmLoop : Type v := {S : C(S¹, V →L[ℝ] V) // IsSymm S ∧ IsLoopSmooth S}

namespace SmLoop

variable (J) in
/-- `0` is not in the spectrum of `A_S = -J ∂_t - S`. -/
def Nd (S : SmLoop V) : Prop := (0 : ℝ) ∉ specSet (asymOp J S.1)

/-- The loop `S + ε`. -/
def shift (S : SmLoop V) (ε : ℝ) : SmLoop V := ⟨shiftS S.1 (-ε), S.2.1.shift _, S.2.2.shift _⟩

/-- `(1 - τ) S + τ S'`. -/
def mix (τ : ℝ) (S S' : SmLoop V) : SmLoop V := ⟨mixS τ S.1 S'.1, S.2.1.mix S'.2.1 τ, S.2.2.mix S'.2.2 τ⟩

theorem mem_spec_shift {S : SmLoop V} {ε μ : ℝ} : μ ∈ specSet (asymOp J (S.shift ε).1) ↔ μ + ε ∈ specSet (asymOp J S.1) := by
  rw [shift, mem_specSet_shiftS, sub_neg_eq_add]

theorem nd_shift {S : SmLoop V} {ε : ℝ} : (S.shift ε).Nd J ↔ ε ∉ specSet (asymOp J S.1) := by
  rw [Nd, mem_spec_shift, zero_add]

theorem shift_zero (S : SmLoop V) : S.shift 0 = S := Subtype.ext (by ext x v; simp [shift, shiftS_apply])

theorem shift_shift (S : SmLoop V) (ε ε' : ℝ) : (S.shift ε).shift ε' = S.shift (ε + ε') := Subtype.ext (by
  ext x v; simp only [shift, shiftS_apply]; module)

theorem mix_shift (S : SmLoop V) (τ ε : ℝ) : mix τ S (S.shift ε) = S.shift (τ * ε) := Subtype.ext (by
  ext x v; simp only [mix, shift, mixS_apply, shiftS_apply]; module)

theorem mix_shift_shift (S S' : SmLoop V) (τ ε : ℝ) : mix τ (S.shift ε) (S'.shift ε) = (mix τ S S').shift ε := Subtype.ext (by
  ext x v; simp only [mix, shift, mixS_apply, shiftS_apply]; module)

theorem continuous_shift : Continuous fun p : SmLoop V × ℝ => p.1.shift p.2 := by
  have h1 : Continuous fun ε : ℝ => ContinuousMap.const S¹ ((-ε) • ContinuousLinearMap.id ℝ V) :=
    ContinuousMap.continuous_const'.comp (continuous_neg.smul continuous_const)
  exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).sub (h1.comp continuous_snd)) _

theorem continuous_mix (S S' : SmLoop V) : Continuous fun τ => mix τ S S' :=
  Continuous.subtype_mk (((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)) _

/-! ### The index of the fundamental solution -/

variable (J) in
/-- The loop `J S`. -/
def symm (S : SmLoop V) : SymmLoop J := ⟨jLoop J S.1, isSymmLoop_jLoop S.2.1⟩

theorem continuous_symm : Continuous (symm J : SmLoop V → SymmLoop J) := by
  refine Continuous.subtype_mk ?_ _
  let L : C(V →L[ℝ] V, V →L[ℝ] V) := ⟨fun A => J.J.comp A, continuous_const.clm_comp continuous_id⟩
  exact (ContinuousMap.continuous_postcomp L).comp continuous_subtype_val

theorem symm_shift (S : SmLoop V) (ε : ℝ) : (S.shift ε).symm J = (S.symm J).shift ε := Subtype.ext (by
  ext x v
  change J.J (shiftS S.1 (-ε) x v) = J.J (S.1 x v) + ε • J.J v
  rw [shiftS_apply, map_sub, map_smul]; module)

/-- `ker A_S` and `ker(Φ_S(1) - 1)`. -/
def kerEquiv (S : SmLoop V) : kerLoops J S.1 ≃ₗ[ℝ] LinearMap.ker ((flowArc (S.symm J) 1 : V →L[ℝ] V) - 1).toLinearMap := by
  have hflow := isFlow_flowR (S.symm J)
  have e1 : (flowR (S.symm J) 1 : V →L[ℝ] V) = flowArc (S.symm J) 1 := congrArg Subtype.val (flowR_coe (S.symm J) 1)
  have hv : ∀ v : V, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => (flowR (S.symm J) t : V →L[ℝ] V) v)
      (jLoop J S.1 (t : S¹) ((flowR (S.symm J) t : V →L[ℝ] V) v)) (Icc 0 1) t := fun v t ht => by
    have := (hflow.deriv t ht).clm_apply (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) v)
    simpa using! this
  have h0 : ∀ v : V, (flowR (S.symm J) 0 : V →L[ℝ] V) v = v := fun v => by rw [hflow.zero]; rfl
  have hker : ∀ k : kerLoops J S.1, ∀ t : ℝ, HasDerivAt (fun t : ℝ => (k : C(S¹, V)) (t : S¹)) (jLoop J S.1 (t : S¹) ((k : C(S¹, V)) (t : S¹))) t :=
    fun k t => (mem_kerLoops.1 k.2 t).congr_deriv (by rw [zero_smul, add_zero]; rfl)
  have hk : ∀ k : kerLoops J S.1, ∀ t ∈ Icc (0 : ℝ) 1, (k : C(S¹, V)) (t : S¹) = (flowR (S.symm J) t : V →L[ℝ] V) ((k : C(S¹, V)) ((0 : ℝ) : S¹)) :=
    fun k t ht => eq_of_solutions (jLoop J S.1) (f := fun t : ℝ => (k : C(S¹, V)) (t : S¹)) (fun t _ => (hker k t).hasDerivWithinAt)
      (hv _) (h0 _).symm ht
  have hone : ((1 : ℝ) : S¹) = ((0 : ℝ) : S¹) := by simp
  refine LinearEquiv.ofBijective (LinearMap.codRestrict _
    ({ toFun := fun k => (k : C(S¹, V)) ((0 : ℝ) : S¹), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : kerLoops J S.1 →ₗ[ℝ] V)
      fun k => ?_) ⟨(injective_iff_map_eq_zero _).2 fun k h => ?_, fun v => ?_⟩
  · change (flowArc (S.symm J) 1 : V →L[ℝ] V) ((k : C(S¹, V)) ((0 : ℝ) : S¹)) - (k : C(S¹, V)) ((0 : ℝ) : S¹) = 0
    rw [← e1, ← hk k 1 ⟨zero_le_one, le_rfl⟩, hone, sub_self]
  · have h1 : (k : C(S¹, V)) ((0 : ℝ) : S¹) = 0 := congrArg Subtype.val h
    refine Subtype.ext (ContinuousMap.ext fun y => ?_)
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Icc (0 : ℝ) 1, (t : S¹) = y := by
      obtain ⟨t, ht⟩ := (AddCircle.equivIco 1 0).symm.surjective y
      exact ⟨t, ⟨t.2.1, by simpa using t.2.2.le⟩, ht⟩
    rw [hk k t ht, h1, map_zero]; rfl
  · have h1 : (flowArc (S.symm J) 1 : V →L[ℝ] V) v = v := sub_eq_zero.1 v.2
    obtain ⟨u, hu, hu'⟩ := exists_loop_of_solution (hv v) (by rw [h0, e1, h1])
    refine ⟨⟨u, mem_kerLoops.2 fun t => (hu' t).congr_deriv (by rw [zero_smul, add_zero]; rfl)⟩, Subtype.ext ?_⟩
    exact (hu 0 ⟨le_rfl, zero_le_one⟩).trans (h0 _)

theorem nd_iff_ker {S : SmLoop V} : S.Nd J ↔ kerLoops J S.1 = ⊥ := by
  refine ⟨kerLoops_eq_bot, fun h h0 => ?_⟩
  obtain ⟨u, hu, hu'⟩ := mem_specSet_iff_loop.1 h0
  have : u ∈ kerLoops J S.1 := mem_kerLoops.2 hu'
  rw [h] at this; exact hu this

/-- `0 ∉ σ(A_S)` if and only if `1` is not an eigenvalue of `Φ_S(1)`. -/
theorem nondeg_iff {S : SmLoop V} : (S.symm J).Nondeg ↔ S.Nd J := by
  rw [nd_iff_ker]
  have h1 : (S.symm J).Nondeg ↔ LinearMap.ker ((flowArc (S.symm J) 1 : V →L[ℝ] V) - 1).toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    exact ⟨fun h v hv => h v (sub_eq_zero.1 hv), fun h v hv => h v (sub_eq_zero.2 hv)⟩
  rw [h1]
  have e := kerEquiv (J := J) S
  rw [← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  exact e.toEquiv.subsingleton_congr.symm

/-- **The index `μ(Φ_S)`** of the solution of `Φ' = J S(t) Φ`. -/
def cz (S : SmLoop V) (h : S.Nd J) : ℤ := (S.symm J).cz (nondeg_iff.2 h)

/-- `μ(Φ_S)` is the index of every arc which is the fundamental solution. -/
theorem cz_eq {S : SmLoop V} (h : S.Nd J) {Φ : SpArc J} (hΦ : IsFundamental (jLoop J S.1) Φ) : S.cz h = SFT.cz Φ :=
  (IsFundamental.cz_eq (A := S.symm J) hΦ).symm

theorem cz_congr {S S' : SmLoop V} (h : S = S') (hS : S.Nd J) : S.cz hS = S'.cz (h ▸ hS) := by subst h; rfl

theorem cz_eq_of_family {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {S : X → SmLoop V} (hc : Continuous S)
    (h : ∀ x, (S x).Nd J) (x y : X) : (S x).cz (h x) = (S y).cz (h y) :=
  loopCz_eq_of_family (continuous_symm.comp hc) (fun x => nondeg_iff.2 (h x)) x y

/-! ### Gaps -/

variable (J) in
/-- `0` is the only possible point of `σ(A_S)` in `[-gap, gap]`. -/
def gap (S : SmLoop V) : ℝ := (exists_admissible J S.2.1).choose

theorem gap_pos (S : SmLoop V) : 0 < S.gap J := (exists_admissible J S.2.1).choose_spec.1

theorem gap_spec (S : SmLoop V) : ∀ μ ∈ specSet (asymOp J S.1), |μ| ≤ S.gap J → μ = 0 := (exists_admissible J S.2.1).choose_spec.2

/-- **The gap is uniform near a loop without kernel.** -/
theorem exists_uniform_gap {S : SmLoop V} (h : S.Nd J) : ∃ r > 0, ∀ S' : SmLoop V, dist S'.1 S.1 ≤ r → ∀ μ ∈ specSet (asymOp J S'.1), r ≤ |μ| := by
  have hc : ∀ μ ∈ specSet (asymOp J S.1), S.gap J ≤ |μ| := fun μ hμ => by
    by_contra hlt
    exact h (by rw [← S.gap_spec μ hμ (not_le.1 hlt).le]; exact hμ)
  have hg : 0 < S.gap J := S.gap_pos
  refine ⟨S.gap J / 3, by linarith, fun S' hS' μ hμ => ?_⟩
  by_contra hlt
  have hlt := not_le.1 hlt
  obtain ⟨u, hu0, hu⟩ := mem_specSet_iff_loop.1 hμ
  have huc : Continuous fun t : ℝ => u (t : S¹) := u.continuous.comp (AddCircle.continuous_mk' 1)
  have hSc : ∀ R : C(S¹, V →L[ℝ] V), Continuous fun t : ℝ => R (t : S¹) := fun R => R.continuous.comp (AddCircle.continuous_mk' 1)
  have hc' : Continuous fun t : ℝ => J.J (S'.1 t (u (t : S¹)) + μ • u (t : S¹)) :=
    J.J.continuous.comp (((hSc S'.1).clm_apply huc).add (huc.const_smul μ))
  have key := gap_loop (J := J) S.2.1 hg.le hc hu hc' fun t => by
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  have hb : ∀ t : ℝ, ‖J.J (J.J (S'.1 t (u (t : S¹)) + μ • u (t : S¹))) + S.1 t (u (t : S¹))‖ ^ 2 ≤ (2 / 3 * S.gap J) ^ 2 * ‖u (t : S¹)‖ ^ 2 := fun t => by
    have e1 : J.J (J.J (S'.1 t (u (t : S¹)) + μ • u (t : S¹))) + S.1 t (u (t : S¹)) = -((S'.1 - S.1) t (u (t : S¹)) + μ • u (t : S¹)) := by
      rw [J.sq]
      change _ = -((S'.1 t (u (t : S¹)) - S.1 t (u (t : S¹))) + μ • u (t : S¹))
      abel
    rw [e1, norm_neg, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have e2 : ‖(S'.1 - S.1) t (u (t : S¹))‖ ≤ S.gap J / 3 * ‖u (t : S¹)‖ := (((S'.1 - S.1) (t : S¹)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (((S'.1 - S.1).norm_coe_le_norm _).trans (by rw [← dist_eq_norm]; exact hS')) (norm_nonneg _))
    have e3 : ‖μ • u (t : S¹)‖ ≤ S.gap J / 3 * ‖u (t : S¹)‖ := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    linarith
  have hi : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 1 := fun hf => hf.intervalIntegrable _ _
  have c1 : Continuous fun t : ℝ => ‖u (t : S¹)‖ ^ 2 := huc.norm.pow 2
  have c2 : Continuous fun t : ℝ => ‖J.J (J.J (S'.1 t (u (t : S¹)) + μ • u (t : S¹))) + S.1 t (u (t : S¹))‖ ^ 2 :=
    ((J.J.continuous.comp hc').add ((hSc S.1).clm_apply huc)).norm.pow 2
  have h1 := intervalIntegral.integral_mono (a := 0) (b := 1) (μ := volume) zero_le_one (hi c2) (hi (c1.const_mul _)) hb
  rw [intervalIntegral.integral_const_mul] at h1
  have h2 : 0 < ∫ t in (0 : ℝ)..1, ‖u (t : S¹)‖ ^ 2 := by
    obtain ⟨y, hy⟩ : ∃ y, u y ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hu0 (ContinuousMap.ext hn)
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Icc (0 : ℝ) 1, (t : S¹) = y := by
      obtain ⟨t, ht⟩ := (AddCircle.equivIco 1 0).symm.surjective y
      exact ⟨t, ⟨t.2.1, by simpa using t.2.2.le⟩, ht⟩
    exact intervalIntegral.integral_pos zero_lt_one c1.continuousOn (fun _ _ => sq_nonneg _) ⟨t, ht, by positivity⟩
  have h3 := key.trans h1
  have h4 : S.gap J ^ 2 * ∫ t in (0 : ℝ)..1, ‖u (t : S¹)‖ ^ 2 ≤ (2 / 3 * S.gap J) ^ 2 * ∫ t in (0 : ℝ)..1, ‖u (t : S¹)‖ ^ 2 := h3
  have h5 := le_of_mul_le_mul_right h4 h2
  nlinarith

theorem gapEnds {S S' : SmLoop V} {Δ : ℝ} (h : ∀ μ ∈ specSet (asymOp J S.1), μ ∉ Ioo 0 Δ) (h' : ∀ μ ∈ specSet (asymOp J S'.1), μ ∉ Ioo (-Δ) 0) :
    GapEnds J Δ S.1 S'.1 := ⟨S.2.1, S'.2.1, S.2.2, S'.2.2, h, h'⟩

theorem gapEnds_gap (S S' : SmLoop V) : GapEnds J (min (S.gap J) (S'.gap J)) S.1 S'.1 :=
  gapEnds (fun μ hμ h => h.1.ne' (S.gap_spec μ hμ (by rw [abs_of_pos h.1]; exact h.2.le.trans (min_le_left _ _))))
    fun μ hμ h => h.2.ne (S'.gap_spec μ hμ (by rw [abs_of_neg h.2]; linarith [h.1, min_le_right (S.gap J) (S'.gap J)]))

/-! ### The number attached to two loops -/

variable (b) in
/-- The matrix which is `S` for `s ≤ c - 1` and `S'` for `s ≥ c + 1`. -/
def canZ (S S' : SmLoop V) (c : ℝ) (i l : Fin n) (x : ℝ × ℝ) : ℝ :=
  stdCutoff (-c + x.1) * matS b S.1 i l x + stdCutoff (c - x.1) * matS b S'.1 i l x

theorem isCoef_canZ (S S' : SmLoop V) (c : ℝ) : IsCoefMat (canZ b S S' c) := fun i l =>
  ((isCoef_of_s (mult_cutM isCutoff_stdCutoff (-c))).mul (isCoef_matS S.2.2 i l)).add
    ((isCoef_of_s (mult_cutP isCutoff_stdCutoff c)).mul (isCoef_matS S'.2.2 i l))

theorem canZ_left (S S' : SmLoop V) {c : ℝ} (i l : Fin n) {x : ℝ × ℝ} (hx : x.1 ≤ c - 1) : canZ b S S' c i l x = matS b S.1 i l x := by
  rw [canZ, isCutoff_stdCutoff.one_of_le _ (by linarith), isCutoff_stdCutoff.zero_of_ge (by linarith)]; ring

theorem canZ_right (S S' : SmLoop V) {c : ℝ} (i l : Fin n) {x : ℝ × ℝ} (hx : c + 1 ≤ x.1) : canZ b S S' c i l x = matS b S'.1 i l x := by
  rw [canZ, isCutoff_stdCutoff.zero_of_ge (by linarith), isCutoff_stdCutoff.one_of_le _ (by linarith)]; ring

theorem hasEnds_canZ (S S' : SmLoop V) (c : ℝ) : HasEnds b S.1 S'.1 (canZ b S S' c) :=
  hasEnds_of_eq (L := |c| + 1) (isCoef_canZ S S' c) (fun i l x hx => canZ_left S S' i l (by linarith [neg_abs_le c]))
    fun i l x hx => canZ_right S S' i l (by linarith [le_abs_self c])

theorem half_gap_pos (S S' : SmLoop V) : 0 < min (S.gap J) (S'.gap J) / 2 := half_pos (lt_min S.gap_pos S'.gap_pos)

variable (b J) in
/-- **The index of an operator with the ends `S` for `s → -∞` and `S'` for `s → +∞`.** -/
def idx (S S' : SmLoop V) : ℤ := fredholmIndex (dOp 0 (half_gap_pos (J := J) S S').le (matJ b J) (canZ b S S' 0) (isCoef_canZ S S' 0))

/-- The index depends only on the ends. -/
theorem index_eq_idx {S S' : SmLoop V} {Z : Fin n → Fin n → ℝ × ℝ → ℝ} (h : HasEnds b S.1 S'.1 Z) {Δ : ℝ} (hg : GapEnds J Δ S.1 S'.1)
    (ℓ : ℕ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < Δ) : fredholmIndex (dOp ℓ h0.le (matJ b J) Z h.coef) = idx b J S S' := by
  have g0 := half_gap_pos (J := J) S S'
  set g := min (S.gap J) (S'.gap J) with hgdef
  have hΔ : 0 < Δ := h0.trans h1
  have hm : 0 < min Δ g / 2 := half_pos (lt_min hΔ (by linarith))
  have k1 := (h.fredholm hg ℓ 0 h0 h1 hm (by linarith [min_le_left Δ g])).2
  have k2 := ((hasEnds_canZ (b := b) S S' 0).fredholm (gapEnds_gap (J := J) S S') 0 0 g0 (by linarith) hm (by linarith [min_le_right Δ g])).2
  rw [k1, idx, k2]
  exact index_homotopy h (hasEnds_canZ S S' 0) (fun τ _ => by rw [mixS_self, mixS_self]; exact hg) 0 hm (by linarith [min_le_left Δ g])

theorem idx_self {S : SmLoop V} (h : S.Nd J) : idx b J S S = 0 := by
  have h1 := index_eq_idx (J := J) (S := S) (S' := S) (hasEnds_const (b := b) S.2.2) (gapEnds_gap (J := J) S S) 0 (half_gap_pos (J := J) S S)
    (by linarith [half_gap_pos (J := J) S S])
  rw [← h1]
  have h2 := index_const (b := b) (J := J) (S := S.1) 0 (half_gap_pos (J := J) S S) (fun μ hμ hle => S.gap_spec μ hμ (by
    have := half_gap_pos (J := J) S S
    rw [min_self] at hle this; linarith)) S.2.1 S.2.2
  rw [h2, nd_iff_ker.1 h, finrank_bot]; rfl

/-- **Additivity.** -/
theorem idx_add (S₀ : SmLoop V) {S₁ : SmLoop V} (S₂ : SmLoop V) (h : S₁.Nd J) : idx b J S₀ S₁ + idx b J S₁ S₂ = idx b J S₀ S₂ := by
  set Z₃ : Fin n → Fin n → ℝ × ℝ → ℝ := fun i l x => canZ b S₀ S₁ (-2) i l x + canZ b S₁ S₂ 2 i l x + -1 * matS b S₁.1 i l x with hZ₃
  have hZ₃c : IsCoefMat Z₃ := fun i l => ((isCoef_canZ S₀ S₁ (-2) i l).add (isCoef_canZ S₁ S₂ 2 i l)).add ((IsCoef.const _).mul (isCoef_matS S₁.2.2 i l))
  have h3 : HasEnds b S₀.1 S₂.1 Z₃ := hasEnds_of_eq (L := 3) hZ₃c (fun i l x hx => by
      rw [hZ₃]; simp only
      rw [canZ_left S₀ S₁ i l (by linarith), canZ_left S₁ S₂ i l (by linarith)]; ring) fun i l x hx => by
      rw [hZ₃]; simp only
      rw [canZ_right S₀ S₁ i l (by linarith), canZ_right S₁ S₂ i l (by linarith)]; ring
  set d := min (S₀.gap J) (min (S₁.gap J) (S₂.gap J))
  have hd : 0 < d := lt_min S₀.gap_pos (lt_min S₁.gap_pos S₂.gap_pos)
  have d0 : d ≤ S₀.gap J := min_le_left _ _
  have d1 : d ≤ S₁.gap J := (min_le_right _ _).trans (min_le_left _ _)
  have d2 : d ≤ S₂.gap J := (min_le_right _ _).trans (min_le_right _ _)
  have g : ∀ {S S' : SmLoop V}, d ≤ S.gap J → d ≤ S'.gap J → GapEnds J d S.1 S'.1 := fun h h' => (gapEnds_gap _ _).mono (le_min h h')
  have hh : 0 < d / 2 := half_pos hd
  have hlt : d / 2 < d := by linarith
  have q01 := hasEnds_canZ (b := b) S₀ S₁ (-2)
  have q12 := hasEnds_canZ (b := b) S₁ S₂ 2
  have q11 := hasEnds_const (b := b) S₁.2.2
  have key := index_concat (k := 0) hh.le (matJ b J) q11.coef q01.coef q12.coef h3.coef (fun i l x hx => canZ_right S₀ S₁ i l (by linarith))
    (fun i l x hx => canZ_left S₁ S₂ i l (by linarith)) (fun i l x => by rw [hZ₃]; ring) (q11.fredholm (g d1 d1) 0 0 hh hlt hh hlt).1
    (q01.fredholm (g d0 d1) 0 0 hh hlt hh hlt).1 (q12.fredholm (g d1 d2) 0 0 hh hlt hh hlt).1 (h3.fredholm (g d0 d2) 0 0 hh hlt hh hlt).1
  rw [index_eq_idx q01 (g d0 d1) 0 hh hlt, index_eq_idx q12 (g d1 d2) 0 hh hlt, index_eq_idx h3 (g d0 d2) 0 hh hlt,
    index_eq_idx (S := S₁) (S' := S₁) q11 (g d1 d1) 0 hh hlt, idx_self h, add_zero] at key
  exact key

/-- **Local constancy.** -/
theorem idx_near {S : SmLoop V} (h : S.Nd J) : ∀ᶠ S' in 𝓝 S, idx b J S S' = 0 := by
  obtain ⟨r, hr, hr'⟩ := exists_uniform_gap h
  filter_upwards [Metric.closedBall_mem_nhds S hr] with S' hS'
  have hS' : dist S'.1 S.1 ≤ r := hS'
  have g : ∀ {R R' : SmLoop V}, dist R.1 S.1 ≤ r → dist R'.1 S.1 ≤ r → GapEnds J r R.1 R'.1 := fun {R R'} h h' =>
    gapEnds (fun μ hμ hm => absurd (hr' R h μ hμ) (not_le.2 (by rw [abs_of_pos hm.1]; exact hm.2)))
      fun μ hμ hm => absurd (hr' R' h' μ hμ) (not_le.2 (by rw [abs_of_neg hm.2]; linarith [hm.1]))
  have d0 : dist S.1 S.1 ≤ r := by rw [dist_self]; exact hr.le
  have hh : 0 < r / 2 := half_pos hr
  have hlt : r / 2 < r := by linarith
  have k1 := index_homotopy (J := J) (hasEnds_canZ (b := b) S S 0) (hasEnds_canZ (b := b) S S' 0) (Δ := r) (fun τ hτ => by
    refine g (R := mix τ S S) (R' := mix τ S S') ?_ ?_
    · change dist (mixS τ S.1 S.1) S.1 ≤ r
      rw [mixS_self]; exact d0
    · change dist (mixS τ S.1 S'.1) S.1 ≤ r
      have e : mixS τ S.1 S'.1 - S.1 = τ • (S'.1 - S.1) := by ext x v; simp only [mixS]; simp; module
      rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hτ.1, ← dist_eq_norm]
      nlinarith [dist_nonneg (x := S'.1) (y := S.1), hτ.2]) 0 hh hlt
  rw [index_eq_idx (hasEnds_canZ S S 0) (g d0 d0) 0 hh hlt, index_eq_idx (hasEnds_canZ S S' 0) (g d0 hS') 0 hh hlt, idx_self h] at k1
  exact k1.symm

/-- **Ends with eigenvalue `0`**: the weight `e^{δ|s|}` has the effect of the shifts `S_- + ε`, `S_+ - ε`. -/
theorem index_eq_idx_shift {S S' : SmLoop V} {Z : Fin n → Fin n → ℝ × ℝ → ℝ} (h : HasEnds b S.1 S'.1 Z) {Δ : ℝ} (hg : GapEnds J Δ S.1 S'.1)
    (ℓ : ℕ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < Δ) {ε : ℝ} (hε : 0 < ε) (hε' : ε < Δ) :
    fredholmIndex (dOp ℓ h0.le (matJ b J) Z h.coef) = idx b J (S.shift ε) (S'.shift (-ε)) := by
  have hq : 0 < Δ - ε := by linarith
  have hh : 0 < (Δ - ε) / 2 := half_pos hq
  have hlt : (Δ - ε) / 2 < Δ - ε := by linarith
  have g : ∀ τ ∈ Icc (0 : ℝ) 1, GapEnds J (Δ - ε) (S.shift (τ * ε)).1 (S'.shift (τ * -ε)).1 := fun τ hτ => by
    have e1 : 0 ≤ τ * ε := mul_nonneg hτ.1 hε.le
    have e2 : τ * ε ≤ ε := mul_le_of_le_one_left hε.le hτ.2
    refine gapEnds (fun μ hμ hm => hg.gap_m _ (mem_spec_shift.1 hμ) ⟨by linarith [hm.1], by linarith [hm.2]⟩)
      fun μ hμ hm => hg.gap_p _ (mem_spec_shift.1 hμ) ⟨by linarith [hm.1], by linarith [hm.2]⟩
  rw [(h.fredholm hg ℓ 0 h0 h1 hh (by linarith)).2]
  rw [index_homotopy (J := J) h (hasEnds_canZ (b := b) (S.shift ε) (S'.shift (-ε)) 0) (Δ := Δ - ε) (fun τ hτ => by
    have := g τ hτ
    rwa [← mix_shift, ← mix_shift] at this) 0 hh hlt]
  refine index_eq_idx (hasEnds_canZ _ _ 0) (Δ := Δ - ε) ?_ 0 hh hlt
  have := g 1 ⟨zero_le_one, le_rfl⟩
  rwa [one_mul, one_mul] at this

theorem nd_shift_of_lt {S : SmLoop V} {ε : ℝ} (h0 : ε ≠ 0) (h : |ε| ≤ S.gap J) : (S.shift ε).Nd J :=
  nd_shift.2 fun hm => h0 (S.gap_spec ε hm h)

/-- **Crossing**: `idx (S - ε) (S + ε) = dim ker A_S`. -/
theorem idx_crossing (S : SmLoop V) {ε : ℝ} (hε : 0 < ε) (hε' : ε < S.gap J) :
    idx b J (S.shift (-ε)) (S.shift ε) = finrank ℝ (kerLoops J S.1) := by
  have n1 : (S.shift ε).Nd J := nd_shift_of_lt hε.ne' (by rw [abs_of_pos hε]; exact hε'.le)
  have n2 : (S.shift (-ε)).Nd J := nd_shift_of_lt (neg_ne_zero.2 hε.ne') (by rw [abs_neg, abs_of_pos hε]; exact hε'.le)
  have hg := gapEnds_gap (J := J) S S
  rw [min_self] at hg
  have hh : 0 < S.gap J / 2 := half_pos S.gap_pos
  have hlt : S.gap J / 2 < S.gap J := by linarith
  have k1 := index_eq_idx_shift (S := S) (S' := S) (hasEnds_const (b := b) S.2.2) hg 0 hh hlt hε hε'
  rw [index_const (b := b) (J := J) (S := S.1) 0 hh (fun μ hμ hle => S.gap_spec μ hμ (hle.trans hlt.le)) S.2.1 S.2.2] at k1
  have k2 := idx_add (b := b) (S.shift (-ε)) (S.shift (-ε)) n1
  rw [idx_self n2] at k2
  linarith

/-! ### The two indices agree -/

variable (b J) in
/-- The formula for the pair `S`, `S'`. -/
def Rel (S S' : SmLoop V) : Prop := ∃ (h : S.Nd J) (h' : S'.Nd J), idx b J S S' = S'.cz h' - S.cz h

theorem Rel.refl {S : SmLoop V} (h : S.Nd J) : Rel b J S S := ⟨h, h, by rw [idx_self h, sub_self]⟩

theorem Rel.trans {S₀ S₁ S₂ : SmLoop V} (h : Rel b J S₀ S₁) (h' : Rel b J S₁ S₂) : Rel b J S₀ S₂ := by
  obtain ⟨a0, a1, e⟩ := h
  obtain ⟨b1, b2, e'⟩ := h'
  exact ⟨a0, b2, by rw [← idx_add S₀ S₂ a1, e, e']; ring⟩

theorem Rel.symm {S₀ S₁ : SmLoop V} (h : Rel b J S₀ S₁) : Rel b J S₁ S₀ := by
  obtain ⟨a0, a1, e⟩ := h
  have := idx_add (b := b) S₀ S₀ a1
  rw [idx_self a0] at this
  exact ⟨a1, a0, by linarith⟩

/-- Along a connected family without eigenvalue `0`. -/
theorem rel_of_family {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {S : X → SmLoop V} (hc : Continuous S)
    (h : ∀ x, (S x).Nd J) (x y : X) : Rel b J (S x) (S y) := by
  refine ⟨h x, h y, ?_⟩
  rw [cz_eq_of_family hc h x y, sub_self]
  have h1 : IsLocallyConstant fun y => idx b J (S x) (S y) := (IsLocallyConstant.iff_eventually_eq _).2 fun y => by
    filter_upwards [hc.continuousAt.eventually (idx_near (b := b) (h y))] with z hz
    rw [← idx_add (S x) (S z) (h y), hz, add_zero]
  exact (h1.apply_eq_of_preconnectedSpace y x).trans (idx_self (h x))

theorem rel_shift {S : SmLoop V} {ε ε' : ℝ} (h : ∀ c ∈ uIcc ε ε', (S.shift c).Nd J) : Rel b J (S.shift ε) (S.shift ε') := by
  have : PreconnectedSpace (uIcc ε ε') := isPreconnected_iff_preconnectedSpace.1 isPreconnected_uIcc
  exact rel_of_family (X := uIcc ε ε') (S := fun c => S.shift c) (continuous_shift.comp (continuous_const.prodMk continuous_subtype_val)) (fun c => h c c.2)
    ⟨ε, left_mem_uIcc⟩ ⟨ε', right_mem_uIcc⟩

/-- The jump of the index of the fundamental solution. -/
theorem cz_crossing (S : SmLoop V) {ε : ℝ} (hε : 0 < ε) (hε' : ε < S.gap J) (h : (S.shift ε).Nd J) (h' : (S.shift (-ε)).Nd J) :
    (S.shift ε).cz h - (S.shift (-ε)).cz h' = finrank ℝ (kerLoops J S.1) := by
  obtain ⟨ε₁, h1, h2, h3⟩ := ((loopCz_crossing (S.symm J)).and (Ioo_mem_nhdsGT hε)).exists
  have ho : ∀ {c c' : ℝ} (hc : 0 < c ∧ c < S.gap J ∨ -(S.gap J) < c ∧ c < 0) (hc' : 0 < c' ∧ c' < S.gap J ∨ -(S.gap J) < c' ∧ c' < 0),
      (0 < c ↔ 0 < c') → ∀ (a : (S.shift c).Nd J) (a' : (S.shift c').Nd J), (S.shift c).cz a = (S.shift c').cz a' := fun {c c'} hc hc' hs a a' => by
    have hnd : ∀ d ∈ uIcc c c', (S.shift d).Nd J := fun d hd => by
      rcases hc with hc | hc <;> rcases hc' with hc' | hc'
      · have e1 : 0 < d := (lt_min hc.1 hc'.1).trans_le hd.1
        have e2 : d < S.gap J := hd.2.trans_lt (max_lt hc.2 hc'.2)
        exact nd_shift_of_lt e1.ne' (by rw [abs_of_pos e1]; exact e2.le)
      · exact absurd (hs.1 hc.1) (not_lt.2 hc'.2.le)
      · exact absurd (hs.2 hc'.1) (not_lt.2 hc.2.le)
      · have e1 : d < 0 := hd.2.trans_lt (max_lt hc.2 hc'.2)
        have e2 : -(S.gap J) < d := (lt_min hc.1 hc'.1).trans_le hd.1
        exact nd_shift_of_lt e1.ne (by rw [abs_of_neg e1]; linarith)
    have : PreconnectedSpace (uIcc c c') := isPreconnected_iff_preconnectedSpace.1 isPreconnected_uIcc
    exact cz_eq_of_family (X := uIcc c c') (S := fun c => S.shift c) (continuous_shift.comp (continuous_const.prodMk continuous_subtype_val))
      (fun d => hnd d d.2) ⟨c, left_mem_uIcc⟩ ⟨c', right_mem_uIcc⟩
  have hg : ε₁ < S.gap J := h3.trans hε'
  have n1 : (S.shift ε₁).Nd J := nd_shift_of_lt h2.ne' (by rw [abs_of_pos h2]; exact hg.le)
  have n2 : (S.shift (-ε₁)).Nd J := nd_shift_of_lt (neg_ne_zero.2 h2.ne') (by rw [abs_neg, abs_of_pos h2]; exact hg.le)
  rw [ho (Or.inl ⟨hε, hε'⟩) (Or.inl ⟨h2, hg⟩) (iff_of_true hε h2) h n1,
    ho (Or.inr ⟨by linarith, by linarith⟩) (Or.inr ⟨by linarith, by linarith⟩) (iff_of_false (by linarith) (by linarith)) h' n2]
  have e : ∀ (c : ℝ) (a : (S.shift c).Nd J) (a' : ((S.symm J).shift c).Nondeg), (S.shift c).cz a = ((S.symm J).shift c).cz a' := fun c a a' => by
    have key : ∀ {A B : SymmLoop J} (_ : A = B) (hA : A.Nondeg) (hB : B.Nondeg), A.cz hA = B.cz hB := fun hAB _ _ => by subst hAB; rfl
    exact key (symm_shift S c) _ _
  have m1 : ((S.symm J).shift ε₁).Nondeg := by rw [← symm_shift]; exact nondeg_iff.2 n1
  have m2 : ((S.symm J).shift (-ε₁)).Nondeg := by rw [← symm_shift]; exact nondeg_iff.2 n2
  rw [e _ n1 m1, e _ n2 m2, h1 m1 m2, (kerEquiv (J := J) S).finrank_eq]

/-- All shifts of a loop are related. -/
theorem rel_shifts (S : SmLoop V) {c c' : ℝ} (h : (S.shift c).Nd J) (h' : (S.shift c').Nd J) : Rel b J (S.shift c) (S.shift c') := by
  -- near every `d` all shifts without eigenvalue `0` are related
  have loc : ∀ d : ℝ, ∃ r > 0, ∀ x y : ℝ, |x - d| < r → |y - d| < r → (S.shift x).Nd J → (S.shift y).Nd J → Rel b J (S.shift x) (S.shift y) := by
    intro d
    set T := S.shift d
    have hT : ∀ x, S.shift x = T.shift (x - d) := fun x => by rw [shift_shift]; congr 1; ring
    refine ⟨T.gap J, T.gap_pos, fun x y hx hy nx ny => ?_⟩
    rw [hT] at nx ny ⊢
    rw [hT y]
    have base : ∀ z : ℝ, |z| < T.gap J → (T.shift z).Nd J → Rel b J (T.shift (-(T.gap J / 2))) (T.shift z) := by
      intro z hz nz
      have hg : 0 < T.gap J := T.gap_pos
      have hz' := abs_lt.1 hz
      have hneg : ∀ q, -(T.gap J) < q → q < 0 → Rel b J (T.shift (-(T.gap J / 2))) (T.shift q) := fun q h1 h2 => rel_shift fun e he => by
        have e1 : e < 0 := he.2.trans_lt (max_lt (by linarith) h2)
        have e2 : -(T.gap J) < e := (lt_min (by linarith) h1).trans_le he.1
        exact nd_shift_of_lt e1.ne (by rw [abs_of_neg e1]; linarith)
      rcases lt_trichotomy z 0 with h1 | h1 | h1
      · exact hneg z hz'.1 h1
      · subst h1
        refine rel_shift fun e he => ?_
        rcases eq_or_lt_of_le (he.2.trans (max_le (by linarith) le_rfl)) with h2 | h2
        · rwa [h2]
        · have e2 : -(T.gap J) < e := (lt_min (by linarith) (by linarith)).trans_le he.1
          exact nd_shift_of_lt h2.ne (by rw [abs_of_neg h2]; linarith)
      · have nz' : (T.shift (-z)).Nd J := nd_shift_of_lt (by linarith) (by rw [abs_neg]; exact hz.le)
        exact (hneg (-z) (by linarith) (by linarith)).trans ⟨nz', nz, by rw [idx_crossing T h1 hz'.2, cz_crossing T h1 hz'.2 nz nz']⟩
    exact (base _ hx nx).symm.trans (base _ hy ny)
  -- points without eigenvalue `0` are dense
  have dns : ∀ (d r : ℝ), 0 < r → ∃ x, |x - d| < r ∧ (S.shift x).Nd J := fun d r hr => by
    set T := S.shift d
    have hg : 0 < min (T.gap J) r / 2 := half_pos (lt_min T.gap_pos hr)
    refine ⟨d + min (T.gap J) r / 2, ?_, ?_⟩
    · rw [add_sub_cancel_left, abs_of_pos hg]; linarith [min_le_right (T.gap J) r]
    · rw [← shift_shift]
      exact nd_shift_of_lt hg.ne' (by rw [abs_of_pos hg]; linarith [min_le_left (T.gap J) r])
  set P : ℝ → Prop := fun d => ∃ r > 0, ∀ x, |x - d| < r → (S.shift x).Nd J → Rel b J (S.shift c) (S.shift x)
  have hP : IsLocallyConstant P := (IsLocallyConstant.iff_eventually_eq _).2 fun d => by
    obtain ⟨r, hr, hr'⟩ := loc d
    filter_upwards [Metric.ball_mem_nhds d (half_pos hr)] with d' hd'
    rw [Metric.mem_ball, Real.dist_eq] at hd'
    refine propext ⟨fun ⟨q, hq, hq'⟩ => ⟨r, hr, fun x hx nx => ?_⟩, fun ⟨q, hq, hq'⟩ => ⟨r / 2, half_pos hr, fun x hx nx => ?_⟩⟩
    · obtain ⟨y, hy, ny⟩ := dns d' (min q (r / 2)) (lt_min hq (half_pos hr))
      have hy' : |y - d| < r := by
        have := abs_sub_le y d' d
        linarith [hy.trans_le (min_le_right q (r / 2))]
      exact (hq' y (hy.trans_le (min_le_left _ _)) ny).trans (hr' y x hy' hx ny nx)
    · obtain ⟨y, hy, ny⟩ := dns d (min q r) (lt_min hq hr)
      have hx' : |x - d| < r := by
        have := abs_sub_le x d' d
        linarith
      exact (hq' y (hy.trans_le (min_le_left _ _)) ny).trans (hr' y x (hy.trans_le (min_le_right _ _)) hx' ny nx)
  have h1 : P c := by
    obtain ⟨r, hr, hr'⟩ := loc c
    exact ⟨r, hr, fun x hx nx => hr' c x (by rw [sub_self, abs_zero]; exact hr) hx h nx⟩
  have h2 : P c' := by rw [hP.apply_eq_of_preconnectedSpace c' c]; exact h1
  obtain ⟨r, hr, hr'⟩ := h2
  exact hr' c' (by rw [sub_self, abs_zero]; exact hr) h'

/-- **Any two loops without eigenvalue `0` are related.** -/
theorem rel_all {S S' : SmLoop V} (h : S.Nd J) (h' : S'.Nd J) : Rel b J S S' := by
  set P : ℝ → Prop := fun τ => ∀ c, ((mix τ S S').shift c).Nd J → Rel b J S ((mix τ S S').shift c)
  have hP : IsLocallyConstant P := (IsLocallyConstant.iff_eventually_eq _).2 fun τ => by
    set T := mix τ S S'
    set ε := T.gap J / 2
    have hε : 0 < ε := half_pos T.gap_pos
    have nT : (T.shift ε).Nd J := nd_shift_of_lt hε.ne' (by rw [abs_of_pos hε]; exact half_le_self T.gap_pos.le)
    obtain ⟨r, hr, hr'⟩ := exists_uniform_gap nT
    have hc : Continuous fun σ => (mix σ S S').shift ε := continuous_shift.comp ((continuous_mix S S').prodMk continuous_const)
    obtain ⟨q, hq, hq'⟩ := Metric.eventually_nhds_iff_ball.1 (hc.continuousAt.eventually (Metric.closedBall_mem_nhds (T.shift ε) hr))
    filter_upwards [Metric.ball_mem_nhds τ hq] with σ hσ
    have key : ∀ x ∈ Metric.ball τ q, ((mix x S S').shift ε).Nd J := fun x hx h0 => by
      have := hr' _ (hq' x hx) 0 h0
      rw [abs_zero] at this; linarith
    have : PreconnectedSpace (Metric.ball τ q) := isPreconnected_iff_preconnectedSpace.1 (convex_ball τ q).isPreconnected
    have h1 : Rel b J (T.shift ε) ((mix σ S S').shift ε) := rel_of_family (X := Metric.ball τ q) (S := fun x => (mix x S S').shift ε)
      (hc.comp continuous_subtype_val) (fun x => key x x.2) ⟨τ, Metric.mem_ball_self hq⟩ ⟨σ, hσ⟩
    refine propext ⟨fun hs c nc => ?_, fun hs c nc => ?_⟩
    · exact ((hs ε (key σ hσ)).trans h1.symm).trans (rel_shifts T nT nc)
    · exact ((hs ε nT).trans h1).trans (rel_shifts _ (key σ hσ) nc)
  have e0 : mix 0 S S' = S := Subtype.ext (mixS_zero _ _)
  have e1 : mix 1 S S' = S' := Subtype.ext (mixS_one _ _)
  have h0 : P 0 := fun c nc => by
    rw [e0] at nc ⊢
    have := rel_shifts (b := b) S (c := 0) (by rw [shift_zero]; exact h) nc
    rwa [shift_zero] at this
  have h1 : P 1 := by rw [hP.apply_eq_of_preconnectedSpace 1 0]; exact h0
  have h2 := h1 0
  rw [e1, shift_zero] at h2
  exact h2 h'

theorem idx_eq_cz {S S' : SmLoop V} (h : S.Nd J) (h' : S'.Nd J) : idx b J S S' = S'.cz h' - S.cz h := by
  obtain ⟨_, _, e⟩ := rel_all (b := b) h h'
  exact e

/-- **The index depends only on the component** of `c` in the complement of `σ(A_S)`. -/
theorem cz_shift_eq (S : SmLoop V) {c c' : ℝ} (h : ∀ d ∈ uIcc c c', (S.shift d).Nd J) :
    (S.shift c).cz (h c left_mem_uIcc) = (S.shift c').cz (h c' right_mem_uIcc) := by
  have : PreconnectedSpace (uIcc c c') := isPreconnected_iff_preconnectedSpace.1 isPreconnected_uIcc
  exact cz_eq_of_family (X := uIcc c c') (S := fun c => S.shift c) (continuous_shift.comp (continuous_const.prodMk continuous_subtype_val))
    (fun d => h d d.2) ⟨c, left_mem_uIcc⟩ ⟨c', right_mem_uIcc⟩

/-- **The jump of the index**: `μ(Φ_{S + ε}) - μ(Φ_{S - ε}) = dim ker A_S`, if `0` is the only possible eigenvalue of `A_S` in `[-ε, ε]`. -/
theorem cz_shift_sub (S : SmLoop V) {ε : ℝ} (hε : 0 < ε) (hs : ∀ μ ∈ specSet (asymOp J S.1), |μ| ≤ ε → μ = 0) (h : (S.shift ε).Nd J)
    (h' : (S.shift (-ε)).Nd J) : (S.shift ε).cz h - (S.shift (-ε)).cz h' = finrank ℝ (kerLoops J S.1) := by
  have hg : 0 < S.gap J := S.gap_pos
  set q := min ε (S.gap J / 2)
  have hq : 0 < q := lt_min hε (half_pos hg)
  have q1 : q ≤ ε := min_le_left _ _
  have q2 : q < S.gap J := (min_le_right _ _).trans_lt (by linarith)
  have hnd : ∀ d, d ≠ 0 → |d| ≤ ε → (S.shift d).Nd J := fun d hd hle => nd_shift.2 fun hm => hd (hs d hm hle)
  have e1 := cz_shift_eq (J := J) S (c := ε) (c' := q) fun d hd => by
    rw [uIcc_of_ge q1] at hd
    exact hnd d (hq.trans_le hd.1).ne' (by rw [abs_of_pos (hq.trans_le hd.1)]; exact hd.2)
  have e2 := cz_shift_eq (J := J) S (c := -ε) (c' := -q) fun d hd => by
    rw [uIcc_of_le (neg_le_neg q1)] at hd
    have hd0 : d < 0 := by linarith [hd.2]
    exact hnd d hd0.ne (by rw [abs_of_neg hd0]; linarith [hd.1])
  rw [e1, e2]
  exact cz_crossing S hq q2 _ _

/-- The two sides of `0`, if `0` is the only possible eigenvalue in `[-ε, ε]`. -/
theorem cz_shift_small (S : SmLoop V) {ε q : ℝ} (hq : 0 < q) (hqε : q ≤ ε) (hs : ∀ μ ∈ specSet (asymOp J S.1), |μ| ≤ ε → μ = 0) :
    ∃ (h1 : (S.shift ε).Nd J) (h2 : (S.shift (-ε)).Nd J) (h3 : (S.shift q).Nd J) (h4 : (S.shift (-q)).Nd J),
      (S.shift q).cz h3 = (S.shift ε).cz h1 ∧ (S.shift (-q)).cz h4 = (S.shift (-ε)).cz h2 ∧
        (S.shift ε).cz h1 - (S.shift (-ε)).cz h2 = finrank ℝ (kerLoops J S.1) := by
  have hε : 0 < ε := hq.trans_le hqε
  have hnd : ∀ d, d ≠ 0 → |d| ≤ ε → (S.shift d).Nd J := fun d hd hle => nd_shift.2 fun hm => hd (hs d hm hle)
  have e1 := cz_shift_eq (J := J) S (c := q) (c' := ε) fun d hd => by
    rw [uIcc_of_le hqε] at hd
    exact hnd d (hq.trans_le hd.1).ne' (by rw [abs_of_pos (hq.trans_le hd.1)]; exact hd.2)
  have e2 := cz_shift_eq (J := J) S (c := -q) (c' := -ε) fun d hd => by
    rw [uIcc_of_ge (neg_le_neg hqε)] at hd
    have hd0 : d < 0 := by linarith [hd.2]
    exact hnd d hd0.ne (by rw [abs_of_neg hd0]; linarith [hd.1])
  exact ⟨_, _, _, _, e1, e2, cz_shift_sub S hε hs _ _⟩

/-- For `0 ∉ σ(A_S)` a small shift does not change the index. -/
theorem cz_shift_of_gap (S : SmLoop V) (h : S.Nd J) {c : ℝ} (hs : ∀ μ ∈ specSet (asymOp J S.1), |c| < |μ|) (h' : (S.shift c).Nd J) :
    (S.shift c).cz h' = S.cz h := by
  have e := cz_shift_eq (J := J) S (c := c) (c' := 0) fun d hd => nd_shift.2 fun hm => by
    have h1 := hs d hm
    have h2 : |d| ≤ |c| := by simpa using abs_sub_right_of_mem_uIcc hd
    exact absurd h1 (not_lt.2 h2)
  rw [e]
  exact cz_congr (shift_zero S) _

/-- Fundamental solutions exist. -/
theorem exists_arc {S : SmLoop V} (h : S.Nd J) : ∃ Φ : SpArc J, IsFundamental (jLoop J S.1) Φ :=
  ⟨(S.symm J).arc (nondeg_iff.2 h), (S.symm J).isFundamental_arc _⟩

theorem nd_of_arc {S : SmLoop V} {Φ : SpArc J} (h : IsFundamental (jLoop J S.1) Φ) : S.Nd J :=
  nondeg_iff.1 (IsFundamental.nondeg (A := S.symm J) h)

end SmLoop

/-! ### The formula -/

open SmLoop

/-- **The index formula**, ends without eigenvalue `0`: for `D = ∂_s + J ∂_t + Z`, `Z → S_±`, in the Sobolev spaces `H^{ℓ+1} → H^ℓ` with weight
`e^{δ|s|}`, `δ` below the gap `Δ`, `ind D = μ(Φ_{S_+}) - μ(Φ_{S_-})`. -/
theorem index_eq_cz {S S' : SmLoop V} {Z : Fin n → Fin n → ℝ × ℝ → ℝ} (h : HasEnds b S.1 S'.1 Z) {Δ : ℝ} (hg : GapEnds J Δ S.1 S'.1)
    (ℓ : ℕ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < Δ) {Φm Φp : SpArc J} (hm : IsFundamental (jLoop J S.1) Φm) (hp : IsFundamental (jLoop J S'.1) Φp) :
    fredholmIndex (dOp ℓ h0.le (matJ b J) Z h.coef) = SFT.cz Φp - SFT.cz Φm := by
  rw [index_eq_idx h hg ℓ h0 h1, idx_eq_cz (nd_of_arc hm) (nd_of_arc hp), cz_eq _ hm, cz_eq _ hp]

/-- **The index formula, `0` allowed as an eigenvalue** of `A_±`: for every `0 < ε < Δ`, `ind D = μ(Φ_{S_+ - ε}) - μ(Φ_{S_- + ε})`. -/
theorem index_eq_cz_of_gap {S S' : SmLoop V} {Z : Fin n → Fin n → ℝ × ℝ → ℝ} (h : HasEnds b S.1 S'.1 Z) {Δ : ℝ} (hg : GapEnds J Δ S.1 S'.1)
    (ℓ : ℕ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < Δ) {ε : ℝ} (hε : 0 < ε) (hε' : ε < Δ) : ∃ (nm : (S.shift ε).Nd J) (np : (S'.shift (-ε)).Nd J),
    fredholmIndex (dOp ℓ h0.le (matJ b J) Z h.coef) = (S'.shift (-ε)).cz np - (S.shift ε).cz nm := by
  have nm : (S.shift ε).Nd J := nd_shift.2 fun hm => hg.gap_m _ hm ⟨hε, hε'⟩
  have np : (S'.shift (-ε)).Nd J := nd_shift.2 fun hm => hg.gap_p _ hm ⟨by linarith, by linarith⟩
  exact ⟨nm, np, by rw [index_eq_idx_shift h hg ℓ h0 h1 hε hε', idx_eq_cz nm np]⟩

namespace TwoEnds

variable {P : Type*} [TopologicalSpace P] {δ : ℕ → ℝ} (D : TwoEnds J b P δ)

/-- The loop at the negative end. -/
def loopM : SmLoop V := ⟨D.Sm, D.symm_m, D.smooth_m⟩
/-- The loop at the positive end. -/
def loopP : SmLoop V := ⟨D.Sp, D.symm_p, D.smooth_p⟩

/-- **The index of the sc-Fredholm operator `∂_s + J ∂_t + Z_p`** with ends without eigenvalue `0`, on every level:
`ind = μ(Φ_{S_+}) - μ(Φ_{S_-})`, `Φ_S` the solution of `Φ' = J S(t) Φ`, `Φ(0) = 1`. -/
theorem index_eq_cz (ℓ : ℕ) (hmono : StrictMono δ) (p : P) (m : ℕ) {Φm Φp : SpArc J} (hm : IsFundamental (jLoop J D.Sm) Φm)
    (hp : IsFundamental (jLoop J D.Sp) Φp) : fredholmIndex (D.op ℓ hmono p m) = SFT.cz Φp - SFT.cz Φm :=
  Fredholm.index_eq_cz (S := D.loopM) (S' := D.loopP) (D.hasEnds p) D.gapEnds (ℓ + m) (D.pos m) (D.lt m) hm hp

/-- **The index with eigenvalue `0` at the ends**, without the asymptotic constants: `μ(Φ_{S_+ - ε}) - μ(Φ_{S_- + ε})`. -/
theorem index_eq_cz_of_gap (ℓ : ℕ) (hmono : StrictMono δ) (p : P) (m : ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ε < D.Δ) :
    ∃ (nm : (D.loopM.shift ε).Nd J) (np : (D.loopP.shift (-ε)).Nd J),
      fredholmIndex (D.op ℓ hmono p m) = (D.loopP.shift (-ε)).cz np - (D.loopM.shift ε).cz nm :=
  Fredholm.index_eq_cz_of_gap (S := D.loopM) (S' := D.loopP) (D.hasEnds p) D.gapEnds (ℓ + m) (D.pos m) (D.lt m) hε hε'

/-- The index and the dimensions of the kernels at the ends. -/
theorem index_add_ker (ℓ : ℕ) (hmono : StrictMono δ) (p : P) {ε : ℝ} (hε : 0 < ε)
    (hsp : ∀ μ ∈ specSet (asymOp J D.Sp), |μ| ≤ ε → μ = 0) (hsm : ∀ μ ∈ specSet (asymOp J D.Sm), |μ| ≤ ε → μ = 0) :
    ∃ (nm : (D.loopM.shift (-ε)).Nd J) (np : (D.loopP.shift ε).Nd J),
      fredholmIndex (D.op ℓ hmono p 0) + (finrank ℝ (kerLoops J D.Sp) + finrank ℝ (kerLoops J D.Sm)) =
          (D.loopP.shift ε).cz np - (D.loopM.shift (-ε)).cz nm := by
  have hΔ : 0 < D.Δ := (D.pos 0).trans (D.lt 0)
  have hq : 0 < min ε (D.Δ / 2) := lt_min hε (half_pos hΔ)
  obtain ⟨p1, p2, p3, p4, -, p6, p7⟩ := cz_shift_small (J := J) D.loopP hq (min_le_left _ _) hsp
  obtain ⟨m1, m2, m3, m4, m5, -, m7⟩ := cz_shift_small (J := J) D.loopM hq (min_le_left _ _) hsm
  obtain ⟨a1, a2, e⟩ := D.index_eq_cz_of_gap ℓ hmono p 0 hq ((min_le_right _ _).trans_lt (half_lt_self hΔ))
  have key : ∀ {i a b c d x y : ℤ}, i = b - c → a - b = x → c - d = y → i + (x + y) = a - d := by omega
  exact ⟨m2, p1, key (e.trans (congrArg₂ (· - ·) p6 m5)) p7 m7⟩

/-- **The index with the asymptotic constants**: `C` of dimension `dim ker A_+ + dim ker A_-`.  Then the index of `(h, c) ↦ D_p h + λ c` is
`μ(Φ_{S_+ + ε}) - μ(Φ_{S_- - ε})` on every level, `ε > 0` small. -/
theorem index_constants_eq_cz (ℓ : ℕ) (hmono : StrictMono δ) (p : P) (m : ℕ) {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]
    [FiniteDimensional ℝ C] (hC : finrank ℝ C = finrank ℝ (kerLoops J D.Sp) + finrank ℝ (kerLoops J D.Sm))
    (lam : ScOperator (ScBanach.const C) (scDnN n ℓ δ (D.pos 0).le hmono)) {ε : ℝ} (hε : 0 < ε)
    (hsp : ∀ μ ∈ specSet (asymOp J D.Sp), |μ| ≤ ε → μ = 0) (hsm : ∀ μ ∈ specSet (asymOp J D.Sm), |μ| ≤ ε → μ = 0) :
    ∃ (nm : (D.loopM.shift (-ε)).Nd J) (np : (D.loopP.shift ε).Nd J),
      fredholmIndex (((D.op ℓ hmono p).comp (ScBanach.prodFstOp (scUpN n ℓ δ (D.pos 0).le hmono) (ScBanach.const C)) +
        lam.comp (ScBanach.prodSndOp (scUpN n ℓ δ (D.pos 0).le hmono) (ScBanach.const C))) m) =
          (D.loopP.shift ε).cz np - (D.loopM.shift (-ε)).cz nm := by
  obtain ⟨nm, np, e⟩ := D.index_add_ker ℓ hmono p hε hsp hsm
  refine ⟨nm, np, ((D.isScFredholm_constants ℓ hmono p lam).2 m).trans ?_⟩
  rw [← e, hC, Nat.cast_add]

end TwoEnds

/-! ### Constant scalars, and the sign -/

/-- `S = c Id`. -/
def scalarLoop (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (c : ℝ) : SmLoop V :=
  ⟨ContinuousMap.const _ (c • ContinuousLinearMap.id ℝ V), fun x u v => by
    change ⟪c • u, v⟫ = ⟪u, c • v⟫
    rw [real_inner_smul_left, real_inner_smul_right], contDiff_const⟩

theorem scalar_ne {c : ℝ} (hc : ∀ k : ℤ, c ≠ k * (2 * Real.pi)) (k : ℤ) : c / Real.pi ≠ 2 * k := fun h => hc k (by
  rw [div_eq_iff Real.pi_pos.ne'] at h; rw [h]; ring)

/-- For `S = c` the fundamental solution is the rotation `e^{ict}`. -/
theorem isFundamental_scalar (J : ComplexStr V) {c : ℝ} (hc : ∀ k : ℤ, c ≠ k * (2 * Real.pi)) :
    IsFundamental (jLoop J (scalarLoop V c).1) (rotArc J (c / Real.pi) (scalar_ne hc)) := by
  refine ⟨fun t => Real.cos (c * t) • (1 : V →L[ℝ] V) + Real.sin (c * t) • J.J, fun t _ => ?_, fun t => ?_⟩
  · have h0 : HasDerivAt (fun t : ℝ => c * t) c t := by simpa using (hasDerivAt_id t).const_mul c
    refine ((h0.cos.smul_const (1 : V →L[ℝ] V)).add (h0.sin.smul_const J.J)).hasDerivWithinAt.congr_deriv ?_
    ext v
    change (-Real.sin (c * t) * c) • v + (Real.cos (c * t) * c) • J.J v = J.J (c • (Real.cos (c * t) • v + Real.sin (c * t) • J.J v))
    rw [map_smul, map_add, map_smul, map_smul, J.sq]; module
  · change Real.cos (Real.pi * (c / Real.pi) * t) • (1 : V →L[ℝ] V) + Real.sin (Real.pi * (c / Real.pi) * t) • J.J = _
    rw [mul_div_cancel₀ _ Real.pi_pos.ne']

/-- `μ(e^{ict}) = m (2 ⌊c / 2π⌋ + 1)`, `m` the complex dimension. -/
theorem cz_scalar (J : ComplexStr V) {c : ℝ} (hc : ∀ k : ℤ, c ≠ k * (2 * Real.pi)) :
    SFT.cz (rotArc J (c / Real.pi) (scalar_ne hc)) = J.cdim * (2 * ⌊c / (2 * Real.pi)⌋ + 1) := by
  rw [cz_rotArc, div_div, mul_comm Real.pi 2]

/-- **The sign, on constant scalars**: for `Z → c_±` the index is `2m (⌊c_+ / 2π⌋ - ⌊c_- / 2π⌋)`.  For `c_- < 0 < c_+`, `|c_±| < 2π`, it is `2m`, in
agreement with the solutions `e^{-∫c(s)ds} v`, which decay at both ends. -/
theorem index_scalar {Z : Fin n → Fin n → ℝ × ℝ → ℝ} {cm cp : ℝ} (hm : ∀ k : ℤ, cm ≠ k * (2 * Real.pi)) (hp : ∀ k : ℤ, cp ≠ k * (2 * Real.pi))
    (h : HasEnds b (scalarLoop V cm).1 (scalarLoop V cp).1 Z) {Δ : ℝ} (hg : GapEnds J Δ (scalarLoop V cm).1 (scalarLoop V cp).1)
    (ℓ : ℕ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < Δ) :
    fredholmIndex (dOp ℓ h0.le (matJ b J) Z h.coef) = 2 * J.cdim * (⌊cp / (2 * Real.pi)⌋ - ⌊cm / (2 * Real.pi)⌋) := by
  rw [index_eq_cz h hg ℓ h0 h1 (isFundamental_scalar J hm) (isFundamental_scalar J hp), cz_scalar J hm, cz_scalar J hp]; ring

end SFT.Fredholm
