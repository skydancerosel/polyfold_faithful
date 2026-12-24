import GWMemoir.General.IndexDuality

/-!
# The canonical bundle and the tangent bundle: meromorphic sections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11): a
part of the index formula for line bundles on the closed surface `S`.  If the trivial bundle has
finite index there is a meromorphic function with poles on every component; its differential is a
meromorphic section of the canonical bundle `K`.  Hence `K` and `TS = K*` have finite index.

* `GermOrd.inverse`: the order of the inverse of a scalar germ.
* **`exists_meroFrame_of_section`**: a meromorphic section of a line bundle which is not zero near a
  point of every component is a meromorphic trivialization.
* `MeroFrame.inverse`: the inverse trivialization, of the dual bundle.
* **`exists_meroFrame_can`**: the canonical bundle has a meromorphic trivialization.
* `tanSys X`: the tangent bundle.
* **`can_tan_index`**: `K` and `TS` have finite index and
  `ind K = ind 𝒪 + d`, `ind TS = ind 𝒪 - d`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Polyfold

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. Scalar germs -/

lemma scalar_eq (A : ℂ →L[ℂ] ℂ) : A = A 1 • (1 : ℂ →L[ℂ] ℂ) := by
  ext; simp

lemma isUnit_scalar {c : ℂ} : IsUnit (c • (1 : ℂ →L[ℂ] ℂ)) ↔ c ≠ 0 := by
  constructor
  · rintro ⟨U, hU⟩ h
    have h1 := U.mul_inv
    rw [hU, h, zero_smul, zero_mul] at h1
    exact zero_ne_one h1
  · exact fun h => isUnit_one.smul (Units.mk0 c h)

lemma inverse_mul_scalar {A B : ℂ →L[ℂ] ℂ} (hA : IsUnit A) (hB : IsUnit B) :
    Ring.inverse (A * B) = Ring.inverse A * Ring.inverse B := by
  obtain ⟨U, rfl⟩ := hA
  obtain ⟨V, rfl⟩ := hB
  rw [← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev,
    Units.val_mul, scalar_mul_comm]

/-- The inverse of a scalar germ of order `d` has order `-d`. -/
theorem GermOrd.inverse {Q : ℂ → ℂ →L[ℂ] ℂ} {d : ℤ} (h : GermOrd Q d) :
    GermOrd (fun w => Ring.inverse (Q w)) (-d) := by
  induction h with
  | @unit Q h hu =>
    rw [neg_zero]
    refine .unit ?_ (isUnit_ringInverse hu)
    obtain ⟨U, hU⟩ := hu
    have h1 : AnalyticAt ℂ Ring.inverse (Q 0) := hU ▸ analyticAt_inverse U
    exact h1.comp h
  | @step Q d p hp h ih =>
    have e : -(d + rk p) = -d - rk p := by ring
    rw [e]
    refine .unstep hp (ih.congr ?_)
    filter_upwards [h.regularOff, ne_zero_nhdsNE] with w h1 h2
    have h3 := isUnit_stepC hp h2
    rw [inverse_mul_scalar h1.2 h3, mul_assoc, Ring.inverse_mul_cancel _ h3, mul_one]
  | @unstep Q d p hp h ih =>
    have e : -(d - rk p) = -d + rk p := by ring
    rw [e]
    refine (GermOrd.step hp ih).congr ?_
    filter_upwards [(h.regularOff).unstep hp, ne_zero_nhdsNE] with w h1 h2
    have h3 := isUnit_stepC hp h2
    rw [inverse_mul_scalar h1.2 h3, mul_assoc, Ring.inverse_mul_cancel _ h3, mul_one]
  | @congr Q Q' d h he ih =>
    exact ih.congr (he.mono fun w hw => by beta_reduce; rw [hw])

/-! ## 2. Meromorphic sections -/

lemma eventually_symm_ne' {y : X.S} {P : ℂ → Prop} (h : ∀ᶠ w in 𝓝[≠] (0 : ℂ), P w) :
    ∀ᶠ z in 𝓝[≠] y, P (ctr y z) := by
  rw [eventually_nhdsWithin_iff, ← ctr_self y] at h
  rw [eventually_nhdsWithin_iff]
  filter_upwards [(eventually_chart (mem_ctr y)).2 h, eventually_mem_ctr y] with z h1 h2 h3
  exact h1 (by rw [ctr_self]; exact ctr_ne_zero h2 h3)

/-- **A meromorphic section of a line bundle is a meromorphic trivialization**, if it is not zero near
a point of every component. -/
theorem exists_meroFrame_of_section {𝔤 : FrameSystem X ℂ} {a : X.S → ℂ} {q : X.S → ℂ → ℂ}
    (hq : ∀ y, MeromorphicAt (q y) 0) (hq' : ∀ y ∉ 𝔤.T, AnalyticAt ℂ (q y) 0)
    (ha : ∀ y, ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → a z = 𝔤.g y z (q y (ctr y z)))
    (hT : ∀ x : X.S, ∃ p ∈ connectedComponent x, ∀ᶠ w in 𝓝[≠] (0 : ℂ), q p w ≠ 0) :
    ∃ T' d, MeroFrame 𝔤 T' (fun z => a z • 1) (fun y w => q y w • 1) d := by
  classical
  have hiff : ∀ y, ∀ᶠ z in 𝓝[≠] y, (a z = 0 ↔ q y (ctr y z) = 0) := by
    intro y
    rw [eventually_nhdsWithin_iff]
    filter_upwards [ha y, 𝔤.unit y, eventually_notMem_of_ne 𝔤.T y] with z h1 h2 h3 h4
    rw [h1 (h3 h4)]
    exact ⟨fun h => by rw [← ringInverse_mul_apply (h2 (h3 h4)) (q y _), h, map_zero],
      fun h => by rw [h, map_zero]⟩
  have hdich : ∀ y, (∀ᶠ z in 𝓝[≠] y, a z ≠ 0) ∨ ∀ᶠ z in 𝓝[≠] y, ¬ a z ≠ 0 := by
    intro y
    rcases (hq y).eventually_eq_zero_or_eventually_ne_zero with h | h
    · right
      filter_upwards [hiff y, eventually_symm_ne' h] with z h1 h2 using not_not.2 (h1.2 h2)
    · left
      filter_upwards [hiff y, eventually_symm_ne' h] with z h1 h2 using fun h => h2 (h1.1 h)
  have hall : ∀ y, ∀ᶠ z in 𝓝[≠] y, a z ≠ 0 := by
    intro y
    obtain ⟨p, hp, h1⟩ := hT y
    refine punctured_induction hdich (p := p) ?_ y ?_
    · filter_upwards [hiff p, eventually_symm_ne' h1] with z h1 h2 using fun h => h2 (h1.1 h)
    · rw [← connectedComponent_eq hp]; exact mem_connectedComponent
  have hZ : {z | a z = 0}.Finite := finite_of_isolated hall
  have hq0 : ∀ y, ∀ᶠ w in 𝓝[≠] (0 : ℂ), q y w ≠ 0 := by
    intro y
    refine (hq y).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h => ?_
    obtain ⟨z, h1, h2, h3⟩ := ((hiff y).and ((eventually_symm_ne' h).and (hall y))).exists
    exact h3 (h1.2 h2)
  have hord : ∀ y, ∃ d, GermOrd (fun w => q y w • (1 : ℂ →L[ℂ] ℂ)) d := fun y =>
    exists_germOrd ((hq y).smul analyticAt_const.meromorphicAt)
      ((hq0 y).mono fun w hw => isUnit_scalar.2 hw)
  choose d hd using hord
  refine ⟨𝔤.T ∪ hZ.toFinset, d, Finset.subset_union_left, fun z hz => ?_, fun y => ?_,
    fun σ _ => hd σ, fun y hy => ?_⟩
  · exact isUnit_scalar.2 fun h => hz (Finset.mem_union_right _ (hZ.mem_toFinset.2 h))
  · filter_upwards [ha y] with z h1 h2
    rw [h1 fun h => h2 (Finset.mem_union_left _ h)]
    ext
    simp only [ContinuousLinearMap.mul_apply]
    rw [_root_.smul_apply, _root_.smul_apply, ContinuousLinearMap.one_apply, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one]
  · have hyT : y ∉ 𝔤.T := fun h => hy (Finset.mem_union_left _ h)
    refine ⟨(hq' y hyT).smul analyticAt_const, isUnit_scalar.2 fun h => ?_⟩
    refine hy (Finset.mem_union_right _ (hZ.mem_toFinset.2 ?_))
    change a y = 0
    rw [(ha y).self_of_nhds hyT, ctr_self, h, map_zero]

/-- **The inverse trivialization.** -/
theorem MeroFrame.inverse {𝔤 𝔤' : FrameSystem X ℂ} {T' : Finset X.S} {M : X.S → ℂ →L[ℂ] ℂ}
    {Q : X.S → ℂ → ℂ →L[ℂ] ℂ} {d : X.S → ℤ} (h : MeroFrame 𝔤 T' M Q d) (hT : 𝔤'.T ⊆ T')
    (h' : ∀ y, ∀ᶠ z in 𝓝 y, z ∉ T' → 𝔤'.g y z = Ring.inverse (𝔤.g y z)) :
    MeroFrame 𝔤' T' (fun z => Ring.inverse (M z)) (fun y w => Ring.inverse (Q y w))
      (fun σ => -d σ) where
  sub := hT
  unit z hz := isUnit_ringInverse (h.unit z hz)
  near y := by
    filter_upwards [h.near y, h' y, 𝔤.unit y] with z h1 h2 h3 h4
    have h5 := h3 fun h6 => h4 (h.sub h6)
    have h6 : IsUnit (Q y (ctr y z)) := by
      have h7 := h.unit z h4
      rw [h1 h4] at h7
      obtain ⟨U, hU⟩ := h5
      rwa [← hU, Units.isUnit_units_mul] at h7
    rw [h1 h4, h2 h4, inverse_mul_scalar h5 h6]
  ord σ hσ := (h.ord σ hσ).inverse
  reg y hy := by
    obtain ⟨h1, U, hU⟩ := h.reg y hy
    have h2 : AnalyticAt ℂ Ring.inverse (Q y 0) := hU ▸ analyticAt_inverse U
    exact ⟨h2.comp h1, isUnit_ringInverse ⟨U, hU⟩⟩

/-! ## 3. The canonical bundle -/

/-- The derivative of `w^(-N) h` is not zero near `0`, if `N > 0` and `h(0) ≠ 0`. -/
lemma deriv_pole_ne_zero {N : ℕ} (hN : 0 < N) {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 ≠ 0) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), deriv (fun w => (w ^ N)⁻¹ * h w) w ≠ 0 := by
  have h1 : ContinuousAt (fun w => -(N : ℂ) * h w + w * deriv h w) 0 :=
    (continuousAt_const.mul hh.continuousAt).add (continuousAt_id.mul hh.deriv.continuousAt)
  have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), -(N : ℂ) * h w + w * deriv h w ≠ 0 := by
    refine h1.eventually_ne ?_
    rw [zero_mul, add_zero]
    exact mul_ne_zero (neg_ne_zero.2 (Nat.cast_ne_zero.2 hN.ne')) h0
  filter_upwards [ne_zero_nhdsNE, h2.filter_mono nhdsWithin_le_nhds,
    hh.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with w hw h3 h4 h5
  have h6 := ((hasDerivAt_pow N w).inv (pow_ne_zero N hw)).mul h4.differentiableAt.hasDerivAt
  have h7 : (fun w : ℂ => (w ^ N)⁻¹ * h w) = (fun w : ℂ => w ^ N)⁻¹ * h := rfl
  rw [h7, h6.deriv] at h5
  refine h3 ?_
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have h8 := congrArg (fun x => x * w ^ (k + 1) * w) h5
  simp only [Pi.inv_apply, zero_mul, Nat.add_sub_cancel] at h8
  rw [← h8]
  field_simp
  ring

/-- **The differential of a meromorphic function is a meromorphic trivialization of the canonical
bundle.** -/
theorem exists_meroFrame_can {T : Finset X.S} (hf : (constSys X ℂ T).IsFinite)
    (hT : ∀ x : X.S, ∃ p ∈ T, p ∈ connectedComponent x) :
    ∃ T' M Q d, T ⊆ T' ∧ MeroFrame (canAt X T) T' M Q d := by
  classical
  have : FiniteDimensional ℂ ((constSys X ℂ T).frm ⧸ LinearMap.range (constSys X ℂ T).D) := hf.2
  obtain ⟨N, hN, h1⟩ := (constSys X ℂ T).exists_polar_section
  obtain ⟨f, -, h2⟩ := h1 1
  choose h hh h0 hev using h2
  let F : X.S → ℂ → ℂ := fun y w =>
    (if y ∈ T then (w ^ N)⁻¹ else 1) * h y ((ctr y).symm w)
  have hF : ∀ y, ∀ᶠ z in 𝓝 y, z ∉ T → f z = F y (ctr y z) := by
    intro y
    filter_upwards [hev y, eventually_mem_ctr y] with z h3 h4 h5
    rw [h3 h5]
    simp only [F, (ctr y).left_inv h4]
    by_cases hy : y ∈ T
    · rw [if_pos hy]
      exact congrArg (· * h y z) (FrameSystem.polarFactor_of_mem (𝔤 := constSys X ℂ T) hy z)
    · rw [if_neg hy]
      exact congrArg (· * h y z) (FrameSystem.polarFactor_of_notMem (𝔤 := constSys X ℂ T) hy z)
  have hFm : ∀ y, MeromorphicAt (F y) 0 := by
    intro y
    refine MeromorphicAt.mul ?_ (AnalyticAt.meromorphicAt (hh y))
    by_cases hy : y ∈ T
    · simp only [if_pos hy]; exact ((analyticAt_id.pow N).meromorphicAt).inv
    · simp only [if_neg hy]; exact analyticAt_const.meromorphicAt
  have hFa : ∀ y ∉ T, AnalyticAt ℂ (F y) 0 := by
    intro y hy
    simp only [F, if_neg hy]
    exact analyticAt_const.mul (hh y)
  -- `f` is holomorphic off `T`
  have hF0 : ∀ z ∉ T, ∀ᶠ x in 𝓝 z, f x = F z (ctr z x) := fun z hz => by
    filter_upwards [hF z, eventually_notMem_finset hz] with x h3 h4 using h3 h4
  obtain ⟨T', d, hM⟩ := exists_meroFrame_of_section (𝔤 := canAt X T) (a := fun z => deriv (F z) 0)
    (q := fun y => deriv (F y)) (fun y => (hFm y).deriv) (fun y hy => (hFa y hy).deriv) (fun y => by
      have h3 : ∀ᶠ z in 𝓝[≠] y, AnalyticAt ℂ (F y) (ctr y z) :=
        eventually_symm_ne' (hFm y).eventually_analyticAt
      rw [eventually_nhdsWithin_iff] at h3
      filter_upwards [eventually_eventually_nhds.2 (hF y), eventually_mem_ctr y, h3]
        with z h4 h5 h6 hz
      have h7 : AnalyticAt ℂ (F y) (ctr y z) := by
        by_cases hzy : z = y
        · subst hzy; rw [ctr_self]; exact hFa z hz
        · exact h6 hzy
      rw [canAt_g]
      have h8 := analyticAt_trans (ctr_hol y) (ctr_hol z) h5 (mem_ctr z)
      rw [ctr_self] at h8
      have h9 : HasDerivAt (fun w => F y (ctr y ((ctr z).symm w)))
          (deriv (F y) (ctr y z) * coDeriv (ctr y) z) 0 :=
        HasDerivAt.comp (h₂ := F y) (h := fun w => ctr y ((ctr z).symm w)) 0
          (by rw [ctr_symm_zero]; exact h7.differentiableAt.hasDerivAt)
          h8.differentiableAt.hasDerivAt
      rw [mul_comm, ← h9.deriv]
      refine Filter.EventuallyEq.deriv_eq ?_
      have h10 := tendsto_symm (mem_ctr z)
      rw [ctr_self] at h10
      filter_upwards [h10.eventually (hF0 z hz), h10.eventually h4,
        h10.eventually (eventually_notMem_finset hz),
        (ctr z).open_target.mem_nhds (zero_mem_ctr z)] with w h11 h12 h13 h14
      rw [← h12 h13, h11, (ctr z).right_inv h14]) (fun x => by
      obtain ⟨p, hp, hpx⟩ := hT x
      refine ⟨p, hpx, ?_⟩
      simp only [F, if_pos hp]
      exact deriv_pole_ne_zero hN (hh p) (by rw [ctr_symm_zero, h0 p hp]; exact one_ne_zero))
  exact ⟨T', _, _, d, hM.sub, hM⟩

/-! ## 4. The tangent bundle -/

variable (X) in
/-- **The tangent bundle**: the value at `z` is the coefficient of `∂/∂w`, `w = ctr z`. -/
def tanSys : FrameSystem X ℂ where
  T := ∅
  g y z := (coDeriv (ctr y) z)⁻¹ • (1 : ℂ →L[ℂ] ℂ)
  unit y := by
    filter_upwards [eventually_mem_ctr y] with z hz _
    exact isUnit_scalar.2 (inv_ne_zero (coDeriv_ne_zero (ctr_hol y) hz))
  hol y := by
    filter_upwards [eventually_mem_ctr y] with z hz _
    have h0 : (coDeriv (ctr z) z)⁻¹ * coDeriv (ctr y) z ≠ 0 :=
      mul_ne_zero (inv_ne_zero (coDeriv_ne_zero (ctr_hol z) (mem_ctr z)))
        (coDeriv_ne_zero (ctr_hol y) hz)
    refine ((HolAtW.inv (holAtW_coDeriv_ratio hz) h0).smul (HolAtW.const (1 : ℂ →L[ℂ] ℂ))).congr ?_
    filter_upwards [eventually_mem_ctr z] with x hx
    have h1 := coDeriv_ne_zero (ctr_hol z) hx
    rw [inverse_smul_scalar (inv_ne_zero h1) _ isUnit_one, Ring.inverse_one, smul_mul_smul_comm,
      one_mul, inv_inv, mul_inv, inv_inv]

lemma tanSys_g (y z : X.S) : (tanSys X).g y z = (coDeriv (ctr y) z)⁻¹ • (1 : ℂ →L[ℂ] ℂ) := rfl

/-- **The canonical bundle and the tangent bundle have finite index**, and the indices are
`ind 𝒪 + d` and `ind 𝒪 - d`. -/
theorem can_tan_index {T : Finset X.S} (hf : (constSys X ℂ T).IsFinite) :
    (canSys X).IsFinite ∧ (tanSys X).IsFinite ∧ ∃ d : ℤ,
      (canSys X).index = (constSys X ℂ T).index + d ∧
        (tanSys X).index = (constSys X ℂ T).index - d := by
  obtain ⟨T₁, hT₁, hT₁'⟩ := exists_finset_meets X T
  have h1 := (constSys X ℂ T).enlarge_index hT₁ hf
  have h1' : (constSys X ℂ T₁).IsFinite := h1.1
  obtain ⟨T', M, Q, d, hTT', hM⟩ := exists_meroFrame_can h1' hT₁'
  have h2 := (constSys X ℂ T₁).enlarge_index hTT' h1'
  have h2' : (constSys X ℂ T').IsFinite := h2.1
  have h3 : (constSys X ℂ T').index = (constSys X ℂ T).index := h2.2.trans h1.2
  obtain ⟨h4, h5⟩ := hM.index_eq
  have h6 := h4.1 h2'
  have h7 : (canSys X).IsFinite := ((canSys X).enlarge_finite_iff (Finset.empty_subset T₁)).1 h6
  have h8 := (canSys X).enlarge_index (Finset.empty_subset T₁) h7
  have hM' := hM.inverse (𝔤' := tanSys X) (Finset.empty_subset T') fun y => by
    filter_upwards [eventually_mem_ctr y] with z hz _
    have h9 : (canAt X T₁).g y z = coDeriv (ctr y) z • 1 := rfl
    rw [h9, inverse_smul_scalar (coDeriv_ne_zero (ctr_hol y) hz) _ isUnit_one, Ring.inverse_one,
      tanSys_g]
  obtain ⟨h9, h10⟩ := hM'.index_eq
  have h11 := h9.1 h2'
  refine ⟨h7, h11, ∑ σ ∈ T', d σ, ?_, ?_⟩
  · rw [← h8.2, ← h3]; exact h5 h6
  · rw [h10 h11, h3, Finset.sum_neg_distrib, sub_eq_add_neg]

end GWMemoir.General
