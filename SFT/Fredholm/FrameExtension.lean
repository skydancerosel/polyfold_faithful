import SFT.Fredholm.TwistedEnd
import SFT.Fredholm.OrbitEnd

/-!
# Complex frames over the cylinder

`V` is a finite-dimensional space and `K(s, t)`, `(s, t) ∈ ℝ × S¹`, a smooth family of endomorphisms with `K³ = -K`.  The images of `K` form a vector bundle
over the cylinder with the complex structure `K`.

* **`exists_polarLoop`**: a smooth loop `c` of invertible complex linear maps of a Hermitian space can be deformed to a smooth loop in the unitary group: the
  maps `(1 - τ) c + τ β` are invertible.
* **`exists_patchedFrame`**: complex frames `X` over `s ≤ A` and `Y` over `s ≥ B` are given.  There are a complex frame `E` over the whole cylinder and a smooth loop
  `β` in the unitary group with `E = X` for `s ≤ A - 1` and `E = Y β` for `s ≥ B + 2`.

This file contains only linear algebra and patching with cut-off functions; it is used for the frames of `v^* ξ` in `SFT.Fredholm.MapFrames`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped RealInnerProductSpace ContDiff

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : ComplexStr F}

/-! ### The square root is smooth at positive definite maps -/

/-- `X ↦ P X + X P`. -/
def sylv (P : F →L[ℝ] F) : (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F) := ContinuousLinearMap.mul ℝ (F →L[ℝ] F) P + (ContinuousLinearMap.mul ℝ (F →L[ℝ] F)).flip P

theorem sylv_apply (P X : F →L[ℝ] F) : sylv P X = P * X + X * P := rfl

theorem injective_sylv {P : F →L[ℝ] F} (hP : PSD P) (h0 : Injective P) : Injective (sylv P) := (injective_iff_map_eq_zero _).2 fun X hX => by
  have hs : (P : F →ₗ[ℝ] F).IsSymmetric := hP.symm
  let b := hs.eigenvectorBasis rfl
  have key : ∀ i, X (b i) = 0 := fun i => by
    have h1 : P (b i) = hs.eigenvalues rfl i • b i := hs.apply_eigenvectorBasis rfl i
    have h2 : P (X (b i)) + X (P (b i)) = 0 := congrArg (fun L : F →L[ℝ] F => L (b i)) hX
    have hb : ⟪b i, b i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow]
    have h3 : 0 ≤ hs.eigenvalues rfl i := by
      have := hP.nonneg (b i)
      rwa [h1, real_inner_smul_left, hb, mul_one] at this
    have h4 : hs.eigenvalues rfl i ≠ 0 := fun h => by
      rw [h, zero_smul] at h1
      have h5 : b i = 0 := h0 (h1.trans (map_zero P).symm)
      rw [h5, inner_zero_left] at hb
      exact zero_ne_one hb
    rw [h1, map_smul] at h2
    have h5 := hP.nonneg (X (b i))
    rw [eq_neg_of_add_eq_zero_left h2, inner_neg_left, real_inner_smul_left] at h5
    have h6 : ⟪X (b i), X (b i)⟫ ≤ 0 := by
      by_contra hc
      have := mul_pos (lt_of_le_of_ne h3 h4.symm) (not_le.1 hc)
      linarith
    exact inner_self_eq_zero.1 (le_antisymm h6 real_inner_self_nonneg)
  exact ContinuousLinearMap.coe_injective (b.toBasis.ext fun i => by simpa using key i)

/-- **The square root is smooth** along a smooth family of positive definite maps. -/
theorem contDiffAt_posRoot {M : ℝ → F →L[ℝ] F} (hM : ContDiff ℝ ∞ M) (hp : ∀ t, PSD (M t)) (h0 : ∀ t, Injective (M t)) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun t => posRoot (M t)) t := by
  set P := posRoot (M t) with hPdef
  have hP : PSD P := (hp t).posRoot
  have hPP : P * P = M t := (hp t).posRoot_mul_self
  have hP0 : Injective P := fun v w h => h0 t (by rw [← hPP]; exact congrArg P h)
  let e : (F →L[ℝ] F) ≃L[ℝ] (F →L[ℝ] F) := (LinearEquiv.ofInjectiveEndo (sylv P).toLinearMap (injective_sylv hP hP0)).toContinuousLinearEquiv
  have he : (e : (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F)) = sylv P := ContinuousLinearMap.ext fun X => rfl
  let f : (F →L[ℝ] F) → F →L[ℝ] F := fun X => X * X
  have hf : ContDiffAt ℝ ∞ f P := (contDiff_id.mul contDiff_id).contDiffAt
  have hf' : HasFDerivAt f (e : (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F)) P := by
    rw [he]
    refine ((hasFDerivAt_id P).mul' (hasFDerivAt_id P)).congr_fderiv (ContinuousLinearMap.ext fun X => ?_)
    rw [sylv_apply]; simp
  have hg := hf.to_localInverse hf' (by simp)
  have hl := (hf.hasStrictFDerivAt' hf' (by simp)).eventually_left_inverse
  have hfP : f P = M t := hPP
  rw [hfP] at hg
  have hc : ContinuousAt (fun t => posRoot (M t)) t := (continuousOn_posRoot.comp_continuous hM.continuous hp).continuousAt
  refine (ContDiffAt.comp t hg hM.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually hl] with r hr
  have h1 : f (posRoot (M r)) = M r := (hp r).posRoot_mul_self
  rw [h1] at hr
  exact hr.symm

/-- **A smooth loop of invertible complex linear maps can be deformed to a smooth loop in the unitary group.** -/
theorem exists_polarLoop {c : ℝ → F →L[ℝ] F} (hc : ContDiff ℝ ∞ c) (hper : ∀ t, c (t + 1) = c t) (hJ : ∀ t v, c t (J₀.J v) = J₀.J (c t v))
    (h0 : ∀ t, Injective (c t)) : ∃ β : UnitaryLoop J₀, β.IsSmooth ∧ ∀ t, ∀ τ ∈ Icc (0 : ℝ) 1, Injective ((1 - τ) • c t + τ • β.U (t : S¹)) := by
  let M : ℝ → F →L[ℝ] F := fun t => star (c t) * c t
  have hMi : ∀ t u v, ⟪M t u, v⟫ = ⟪c t u, c t v⟫ := fun t u v => ContinuousLinearMap.adjoint_inner_left (c t) v (c t u)
  have hM : ContDiff ℝ ∞ M := ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := F) (F := F)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hc).mul hc
  have hp : ∀ t, PSD (M t) := fun t => psd_star_mul_self _
  have hM0 : ∀ t, Injective (M t) := fun t => (injective_iff_map_eq_zero _).2 fun v hv => by
    have := hMi t v v
    rw [hv, inner_zero_left] at this
    exact h0 t ((inner_self_eq_zero.1 this.symm).trans (map_zero _).symm)
  let P : ℝ → F →L[ℝ] F := fun t => posRoot (M t)
  have hPs : ∀ t, PSD (P t) := fun t => (hp t).posRoot
  have hPP : ∀ t v, P t (P t v) = M t v := fun t v => congrArg (fun L : F →L[ℝ] F => L v) (hp t).posRoot_mul_self
  have hP0 : ∀ t, Injective (P t) := fun t v w h => hM0 t (by rw [← hPP, ← hPP, h])
  have hPc : ContDiff ℝ ∞ P := contDiff_iff_contDiffAt.2 (contDiffAt_posRoot hM hp hM0)
  have hMJ : ∀ t v, M t (J₀.J v) = J₀.J (M t v) := fun t v => ext_inner_right ℝ fun w => by
    rw [hMi, hJ, J₀.skew, ← hJ, ← hMi, J₀.skew]
  have hPJ : ∀ t v, P t (J₀.J v) = J₀.J (P t v) := fun t => by
    let R : F →L[ℝ] F := -(J₀.J.comp ((P t).comp J₀.J))
    have hR : ∀ v, R v = -J₀.J (P t (J₀.J v)) := fun v => rfl
    have h1 : PSD R := ⟨fun u v => by rw [hR, hR, inner_neg_left, inner_neg_right, J₀.skew, neg_neg, (hPs t).symm, J₀.skew u],
      fun v => by rw [hR, inner_neg_left, J₀.skew, neg_neg]; exact (hPs t).nonneg _⟩
    have h2 : R * R = P t * P t := ContinuousLinearMap.ext fun v => by
      change R (R v) = P t (P t v)
      rw [hR, hR, map_neg, J₀.sq, neg_neg, hPP, hPP, hMJ, J₀.sq, neg_neg]
    have h3 := h1.eq_of_sq_eq (hPs t) h2
    intro v
    have h4 : R v = P t v := by rw [h3]
    rw [← h4, hR, map_neg, J₀.sq, neg_neg]
  -- the inverse of `P`
  let eP : ℝ → F ≃L[ℝ] F := fun t => (LinearEquiv.ofInjectiveEndo (P t).toLinearMap (hP0 t)).toContinuousLinearEquiv
  have heP : ∀ t, (eP t : F →L[ℝ] F) = P t := fun t => ContinuousLinearMap.ext fun v => rfl
  let Pi : ℝ → F →L[ℝ] F := fun t => (P t).inverse
  have hPi : ∀ t, Pi t = (eP t).symm := fun t => by change (P t).inverse = _; rw [← heP, ContinuousLinearMap.inverse_equiv]
  have hPic : ContDiff ℝ ∞ Pi := contDiff_iff_contDiffAt.2 fun t => by
    have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (F →L[ℝ] F) → F →L[ℝ] F) (P t) := by rw [← heP]; exact contDiffAt_map_inverse (eP t)
    exact h1.comp t hPc.contDiffAt
  have hr : ∀ t v, P t (Pi t v) = v := fun t v => by rw [hPi]; exact (eP t).apply_symm_apply v
  let U : ℝ → F →L[ℝ] F := fun t => (c t).comp (Pi t)
  have hUc : ContDiff ℝ ∞ U := hc.clm_comp hPic
  have hUp : ∀ t, U (t + 1) = U t := fun t => by simp only [U, Pi, P, M, hper]
  have hUP : ∀ t v, U t (P t v) = c t v := fun t v => by
    change c t (Pi t (P t v)) = _
    rw [hP0 t (hr t (P t v))]
  have hUi : ∀ t u v, ⟪U t u, U t v⟫ = ⟪u, v⟫ := fun t u v => by
    change ⟪c t (Pi t u), c t (Pi t v)⟫ = _
    rw [← hMi, ← hPP, (hPs t).symm, hr, hr]
  have hUJ : ∀ t v, U t (J₀.J v) = J₀.J (U t v) := fun t v => by
    change c t (Pi t (J₀.J v)) = J₀.J (c t (Pi t v))
    rw [← hJ]; exact congrArg (c t) (hP0 t (by rw [hr, hPJ, hr]))
  let β : UnitaryLoop J₀ := ⟨mkLoop U hUc.continuous hUp, fun x v => by obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x; exact hUJ t v,
    fun x u v => by obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x; exact hUi t u v⟩
  refine ⟨β, hUc, fun t τ hτ => (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
  have h1 : U t ((1 - τ) • P t v + τ • v) = 0 := by rw [map_add, map_smul, map_smul, hUP]; exact hv
  have h2 : (1 - τ) • P t v + τ • v = 0 := by
    have := hUi t ((1 - τ) • P t v + τ • v) ((1 - τ) • P t v + τ • v)
    rw [h1, inner_zero_left] at this
    exact inner_self_eq_zero.1 this.symm
  have h3 : (1 - τ) * ⟪P t v, v⟫ + τ * ⟪v, v⟫ = 0 := by rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, h2, inner_zero_left]
  have h4 := (hPs t).nonneg v
  have h5 : 0 ≤ ⟪v, v⟫ := real_inner_self_nonneg
  rcases hτ.1.eq_or_lt with h | h
  · rw [← h, sub_zero, one_smul, zero_smul, add_zero] at h2
    exact hP0 t (h2.trans (map_zero _).symm)
  · have h6 : τ * ⟪v, v⟫ ≤ 0 := by nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) h4]
    exact inner_self_eq_zero.1 (le_antisymm (by by_contra hn; nlinarith [mul_pos h (not_le.1 hn)]) h5)

/-! ### Frames -/

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {K : ℝ × ℝ → V →L[ℝ] V}

/-- A smooth family `K` on the cylinder with `K³ = -K`. -/
structure IsCField (K : ℝ × ℝ → V →L[ℝ] V) : Prop where
  smooth : ContDiff ℝ ∞ K
  per : ∀ s t, K (s, t + 1) = K (s, t)
  cube : ∀ x v, K x (K x (K x v)) = -K x v

variable (J₀ K) in
/-- A smooth family of complex linear maps `F → im K`. -/
structure IsCMap (X : ℝ × ℝ → F →L[ℝ] V) : Prop where
  smooth : ContDiff ℝ ∞ X
  per : ∀ s t, X (s, t + 1) = X (s, t)
  complex : ∀ x v, K x (X x v) = X x (J₀.J v)

variable (J₀ K) in
/-- The complex linear part of the projection of `M : F → V` to `im K`. -/
def cpr (x : ℝ × ℝ) (M : F →L[ℝ] V) : F →L[ℝ] V := (1 / 2 : ℝ) • (-((K x).comp ((K x).comp M)) - (K x).comp (M.comp J₀.J))

theorem cpr_apply (x : ℝ × ℝ) (M : F →L[ℝ] V) (v : F) : cpr J₀ K x M v = (1 / 2 : ℝ) • (-K x (K x (M v)) - K x (M (J₀.J v))) := rfl

theorem contDiff_cpr {κ : ℝ × ℝ → V →L[ℝ] V} {M : ℝ × ℝ → F →L[ℝ] V} (hκ : ContDiff ℝ ∞ κ) (hM : ContDiff ℝ ∞ M) : ContDiff ℝ ∞ fun x => cpr J₀ κ x (M x) := by
  have h1 : ContDiff ℝ ∞ fun x => (κ x).comp ((κ x).comp (M x)) := hκ.clm_comp (hκ.clm_comp hM)
  have h2 : ContDiff ℝ ∞ fun x => (κ x).comp ((M x).comp J₀.J) := hκ.clm_comp (hM.clm_comp contDiff_const)
  exact (h1.neg.sub h2).const_smul (1 / 2 : ℝ)

theorem cpr_complex (hK : IsCField K) (x : ℝ × ℝ) (M : F →L[ℝ] V) (v : F) : K x (cpr J₀ K x M v) = cpr J₀ K x M (J₀.J v) := by
  rw [cpr_apply, cpr_apply, map_smul, map_sub, map_neg, hK.cube, J₀.sq, map_neg, map_neg, neg_neg]
  congr 1; abel

/-- `cpr` is the identity on complex linear maps to `im K`. -/
theorem cpr_eq {x : ℝ × ℝ} {M : F →L[ℝ] V} (h : ∀ v, K x (M v) = M (J₀.J v)) : cpr J₀ K x M = M := ContinuousLinearMap.ext fun v => by
  rw [cpr_apply, h, h, J₀.sq, map_neg]; module

theorem isCMap_cpr (hK : IsCField K) {M : ℝ → F →L[ℝ] V} (hM : ContDiff ℝ ∞ M) (hp : ∀ t, M (t + 1) = M t) : IsCMap J₀ K fun x => cpr J₀ K x (M x.2) where
  smooth := contDiff_cpr hK.smooth (hM.comp contDiff_snd)
  per s t := by simp only [cpr, hK.per, hp]
  complex x v := cpr_complex hK x _ v

/-- Combinations of frames. -/
theorem IsCMap.combine {X Y : ℝ × ℝ → F →L[ℝ] V} (hX : IsCMap J₀ K X) (hY : IsCMap J₀ K Y) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    IsCMap J₀ K fun x => X x + χ x.1 • (Y x - X x) where
  smooth := hX.smooth.add ((hχ.comp contDiff_fst).smul (hY.smooth.sub hX.smooth))
  per s t := by simp only [hX.per, hY.per]
  complex x v := by simp [hX.complex, hY.complex]

theorem per_fract {X : Type} {f : ℝ × ℝ → X} (h : ∀ s t, f (s, t + 1) = f (s, t)) (s t : ℝ) : f (s, t) = f (s, Int.fract t) := by
  have h1 : Periodic (fun t => f (s, t)) 1 := h s
  have h2 := h1.sub_int_mul_eq ⌊t⌋ (x := t)
  rw [mul_one] at h2
  exact h2.symm

theorem fract_mem' (t : ℝ) : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

/-- **The transition** between two frames which agree at `s = a`. -/
theorem exists_transition {X Y : ℝ × ℝ → F →L[ℝ] V} (hX : IsCMap J₀ K X) (hY : IsCMap J₀ K Y) {a r : ℝ} (hr : r < a) (e : ∀ t, X (a, t) = Y (a, t))
    (hi : ∀ s ≤ a, ∀ t, Injective (X (s, t))) : ∃ W : ℝ × ℝ → F →L[ℝ] V, IsCMap J₀ K W ∧ (∀ s ≤ r, ∀ t, W (s, t) = X (s, t)) ∧ (∀ s ≥ a, ∀ t, W (s, t) = Y (s, t)) ∧
      ∀ s ≤ a, ∀ t, Injective (W (s, t)) := by
  let g : ℝ × (ℝ × ℝ) → F →L[ℝ] V := fun p => X (p.1, p.2.1) + p.2.2 • (Y (p.1, p.2.1) - X (p.1, p.2.1))
  have hg : Continuous g := by
    have h1 : Continuous fun p : ℝ × (ℝ × ℝ) => (p.1, p.2.1) := by fun_prop
    exact (hX.smooth.continuous.comp h1).add ((continuous_snd.comp continuous_snd).smul ((hY.smooth.continuous.comp h1).sub (hX.smooth.continuous.comp h1)))
  have hN : IsOpen (g ⁻¹' {L | Injective L}) := ContinuousLinearMap.isOpen_injective.preimage hg
  obtain ⟨u, w, hu, -, hau, hw, huw⟩ := generalized_tube_lemma (s := {a}) (t := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) isCompact_singleton (isCompact_Icc.prod isCompact_Icc) hN
    (fun p hp => by
      obtain ⟨h1, h2, h3⟩ := hp
      change Injective (X (p.1, p.2.1) + p.2.2 • (Y (p.1, p.2.1) - X (p.1, p.2.1)))
      rw [mem_singleton_iff.1 h1, ← e, sub_self, smul_zero, add_zero]; exact hi a le_rfl _)
  obtain ⟨ρ', hρ', hb⟩ := Metric.isOpen_iff.1 hu a (hau rfl)
  let ρ := min (ρ' / 2) (a - r)
  have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
  let χ : ℝ → ℝ := fun s => Real.smoothTransition ((s - (a - ρ)) / ρ)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have h0 : ∀ s ≤ a - ρ, χ s = 0 := fun s hs => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le)
  have h1 : ∀ s ≥ a, χ s = 1 := fun s hs => Real.smoothTransition.one_of_one_le ((one_le_div hρ).2 (by linarith))
  refine ⟨_, hX.combine hY hχ, fun s hs t => ?_, fun s hs t => ?_, fun s hs t => ?_⟩
  · have : χ s = 0 := h0 s (by linarith [min_le_right (ρ' / 2) (a - r)])
    simp only [this, zero_smul, add_zero]
  · simp only [h1 s hs, one_smul, add_sub_cancel]
  · rcases le_or_gt s (a - ρ) with h | h
    · simp only [h0 s h, zero_smul, add_zero]; exact hi s hs t
    · have h2 : s ∈ u := hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_left (ρ' / 2) (a - r)])
      have h3 : (s, (Int.fract t, χ s)) ∈ g ⁻¹' {L | Injective L} := huw ⟨h2, hw ⟨fract_mem' t, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩
      have h4 : Injective (X (s, Int.fract t) + χ s • (Y (s, Int.fract t) - X (s, Int.fract t))) := h3
      rw [← per_fract hX.per, ← per_fract hY.per] at h4
      exact h4

/-- **The projection between nearby fibres is injective**, uniformly on compact sets. -/
theorem exists_unif (hK : IsCField K) (A B : ℝ) : ∃ η > 0, ∀ s ∈ Icc A B, ∀ s' ∈ Icc A B, |s' - s| < η → ∀ (t : ℝ) (M : F →L[ℝ] V), Injective M →
    (∀ v, K (s, t) (M v) = M (J₀.J v)) → Injective (cpr J₀ K (s', t) M) := by
  have hc : IsCompact (Icc A B ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hK.smooth.continuous.continuousOn
  have hC' : 0 ≤ |C| := abs_nonneg C
  have u1 := Metric.uniformContinuousOn_iff.1 (hc.uniformContinuousOn_of_continuous hK.smooth.continuous.continuousOn) (1 / (|C| + 1)) (by positivity)
  have hK2 : Continuous fun x => (K x).comp (K x) := hK.smooth.continuous.clm_comp hK.smooth.continuous
  have u2 := Metric.uniformContinuousOn_iff.1 (hc.uniformContinuousOn_of_continuous hK2.continuousOn) 1 one_pos
  obtain ⟨η₁, e1, u1⟩ := u1
  obtain ⟨η₂, e2, u2⟩ := u2
  refine ⟨min η₁ η₂, lt_min e1 e2, fun s hs s' hs' h t M hM hMJ => (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
  have hx : (s, Int.fract t) ∈ Icc A B ×ˢ Icc (0 : ℝ) 1 := ⟨hs, fract_mem' t⟩
  have hx' : (s', Int.fract t) ∈ Icc A B ×ˢ Icc (0 : ℝ) 1 := ⟨hs', fract_mem' t⟩
  have hd : dist (s', Int.fract t) (s, Int.fract t) = |s' - s| := by rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
  have a1 := u1 _ hx' _ hx (by rw [hd]; exact h.trans_le (min_le_left _ _))
  have a2 := u2 _ hx' _ hx (by rw [hd]; exact h.trans_le (min_le_right _ _))
  have a3 := hC _ hx
  rw [dist_eq_norm] at a1 a2
  simp only [← per_fract hK.per] at a1 a2 a3
  set w := M v
  set A₁ := K (s', t)
  set A₀ := K (s, t)
  have b1 : A₀ w = M (J₀.J v) := hMJ v
  have b2 : A₀ (A₀ w) = -w := by rw [b1, hMJ, J₀.sq, map_neg]
  have b3 : (2 : ℝ) • w = (A₁.comp A₁ - A₀.comp A₀) w + (A₁ - A₀) (A₀ w) := by
    have h1 : -A₁ (A₁ w) - A₁ (A₀ w) = 0 := by
      rw [cpr_apply, smul_eq_zero] at hv
      rw [b1]; exact hv.resolve_left (by norm_num)
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, b2]
    have h2 : A₁ (A₁ w) = -A₁ (A₀ w) := by rw [← sub_eq_zero, ← neg_eq_zero, ← h1]; abel
    rw [h2]; module
  have b4 : 2 * ‖w‖ ≤ ‖w‖ + 1 / (|C| + 1) * (|C| * ‖w‖) := by
    calc 2 * ‖w‖ = ‖(2 : ℝ) • w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_two]
      _ ≤ ‖(A₁.comp A₁ - A₀.comp A₀) w‖ + ‖(A₁ - A₀) (A₀ w)‖ := by rw [b3]; exact norm_add_le _ _
      _ ≤ 1 * ‖w‖ + 1 / (|C| + 1) * (|C| * ‖w‖) := by
        refine add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right a2.le (norm_nonneg _))) ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
        exact mul_le_mul a1.le ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (a3.trans (le_abs_self C)) (norm_nonneg _))) (norm_nonneg _) (by positivity)
      _ = _ := by rw [one_mul]
  have b5 : 1 / (|C| + 1) * (|C| * ‖w‖) = ‖w‖ - ‖w‖ / (|C| + 1) := by field_simp; ring
  have b6 : ‖w‖ / (|C| + 1) ≤ 0 := by linarith
  have b7 : ‖w‖ = 0 := by
    by_contra hn
    have : 0 < ‖w‖ / (|C| + 1) := div_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)) (by positivity)
    linarith
  exact hM ((norm_eq_zero.1 b7).trans (map_zero M).symm)

/-- **Extension of a frame** from `s ≤ A` to `s ≤ B`. -/
theorem exists_extend (hK : IsCField K) {X : ℝ × ℝ → F →L[ℝ] V} (hX : IsCMap J₀ K X) {A : ℝ} (hi : ∀ s ≤ A, ∀ t, Injective (X (s, t))) (B : ℝ) (hAB : A ≤ B) :
    ∃ W : ℝ × ℝ → F →L[ℝ] V, IsCMap J₀ K W ∧ (∀ s ≤ A - 1, ∀ t, W (s, t) = X (s, t)) ∧ ∀ s ≤ B, ∀ t, Injective (W (s, t)) := by
  obtain ⟨η, hη, hu⟩ := exists_unif (F := F) (J₀ := J₀) hK (A - 1) (B + 1)
  let ε := min (η / 2) 1
  have hε : 0 < ε := lt_min (by linarith) one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hε2 : ε < η := (min_le_left _ _).trans_lt (by linarith)
  have key : ∀ n : ℕ, ∃ W : ℝ × ℝ → F →L[ℝ] V, IsCMap J₀ K W ∧ (∀ s ≤ A - 1, ∀ t, W (s, t) = X (s, t)) ∧ ∀ s ≤ min (A + n * ε) B, ∀ t, Injective (W (s, t)) := fun n => by
    induction n with
    | zero => exact ⟨X, hX, fun _ _ _ => rfl, fun s hs t => hi s (hs.trans ((min_le_left _ _).trans (by simp))) t⟩
    | succ n ih =>
      obtain ⟨W, h1, h2, h3⟩ := ih
      set a := min (A + n * ε) B
      have ha : A ≤ a := le_min (by have : 0 ≤ n * ε := by positivity
                                    linarith) hAB
      have haB : a ≤ B := min_le_right _ _
      have hY := isCMap_cpr (J₀ := J₀) hK (M := fun t => W (a, t)) (h1.smooth.comp (contDiff_const.prodMk contDiff_id)) (h1.per a)
      obtain ⟨W', c1, c2, c3, c4⟩ := exists_transition h1 hY (a := a) (r := A - 1) (by linarith) (fun t => (cpr_eq (h1.complex (a, t))).symm) h3
      refine ⟨W', c1, fun s hs t => (c2 s hs t).trans (h2 s hs t), fun s hs t => ?_⟩
      rcases le_total s a with h | h
      · exact c4 s h t
      · rw [c3 s h t]
        have h5 : s ≤ a + ε := by
          rw [← min_add_add_right]
          refine hs.trans (min_le_min (by push_cast; linarith) (by linarith))
        exact hu a ⟨by linarith, by linarith⟩ s ⟨by linarith, by linarith⟩ (by rw [abs_of_nonneg (by linarith)]; linarith) t _ (h3 a le_rfl t) (h1.complex (a, t))
  obtain ⟨n, hn⟩ := exists_nat_ge ((B - A) / ε)
  obtain ⟨W, h1, h2, h3⟩ := key n
  have h4 : B ≤ A + n * ε := by rw [div_le_iff₀ hε] at hn; linarith
  exact ⟨W, h1, h2, fun s hs t => h3 s (by rwa [min_eq_right h4]) t⟩

/-- **The patching of two frames.** -/
theorem exists_patchedFrame (hK : IsCField K) (hd : ∀ x, finrank ℝ (LinearMap.range (K x).toLinearMap) = finrank ℝ F) {X Y : ℝ × ℝ → F →L[ℝ] V} (hX : IsCMap J₀ K X)
    (hY : IsCMap J₀ K Y) {A B : ℝ} (hAB : A ≤ B) (hiX : ∀ s ≤ A, ∀ t, Injective (X (s, t))) (hiY : ∀ s ≥ B, ∀ t, Injective (Y (s, t))) :
    ∃ (E : ℝ × ℝ → F →L[ℝ] V) (β : UnitaryLoop J₀), IsCMap J₀ K E ∧ β.IsSmooth ∧ (∀ x, Injective (E x)) ∧ (∀ s ≤ A - 1, ∀ t, E (s, t) = X (s, t)) ∧
      ∀ s ≥ B + 2, ∀ t, E (s, t) = (Y (s, t)).comp (β.U (t : S¹)) := by
  obtain ⟨W, w1, w2, w3⟩ := exists_extend hK hX hiX B hAB
  obtain ⟨U, 𝓛, l1, l2, l3, l4⟩ := exists_leftInv F V
  have rg : ∀ (Z : ℝ × ℝ → F →L[ℝ] V), IsCMap J₀ K Z → ∀ x, Injective (Z x) → LinearMap.range (Z x).toLinearMap = LinearMap.range (K x).toLinearMap := fun Z hZ x hx => by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨-Z x (J₀.J v), by
        change K x (-Z x (J₀.J v)) = Z x v
        rw [map_neg, hZ.complex, J₀.sq, map_neg, neg_neg]⟩
    · rw [hd]; exact LinearMap.finrank_range_of_inj hx
  let c : ℝ → F →L[ℝ] F := fun t => (𝓛 (Y (B, t))).comp (W (B, t))
  have hYc : ∀ t v, Y (B, t) (c t v) = W (B, t) v := fun t v => by
    have h1 : W (B, t) v ∈ LinearMap.range (Y (B, t)).toLinearMap := by
      rw [rg Y hY _ (hiY B le_rfl t), ← rg W w1 _ (w3 B le_rfl t)]; exact ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := h1
    have hw' : Y (B, t) w = W (B, t) v := hw
    change Y (B, t) (𝓛 (Y (B, t)) (W (B, t) v)) = _
    rw [← hw', l4 _ (l2 _ (hiY B le_rfl t))]
  have sB : ∀ {Z : ℝ × ℝ → F →L[ℝ] V}, IsCMap J₀ K Z → ContDiff ℝ ∞ fun t => Z (B, t) := fun hZ => hZ.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hc : ContDiff ℝ ∞ c := (l3.comp_contDiff (sB hY) fun t => l2 _ (hiY B le_rfl t)).clm_comp (sB w1)
  have hcp : ∀ t, c (t + 1) = c t := fun t => by simp only [c, hY.per, w1.per]
  have hcJ : ∀ t v, c t (J₀.J v) = J₀.J (c t v) := fun t v => hiY B le_rfl t (by rw [hYc, ← w1.complex, ← hY.complex, hYc])
  have hc0 : ∀ t, Injective (c t) := fun t v w h => w3 B le_rfl t (by rw [← hYc, ← hYc, h])
  obtain ⟨β, b1, b2⟩ := exists_polarLoop hc hcp hcJ hc0
  let χ : ℝ → ℝ := fun s => Real.smoothTransition (s - (B + 1))
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  let h : ℝ × ℝ → F →L[ℝ] F := fun x => (1 - χ x.1) • c x.2 + χ x.1 • β.U (x.2 : S¹)
  have hh : ContDiff ℝ ∞ h := ((contDiff_const.sub (hχ.comp contDiff_fst)).smul (hc.comp contDiff_snd)).add
    ((hχ.comp contDiff_fst).smul (ContDiff.comp (g := fun t : ℝ => β.U (t : S¹)) b1 contDiff_snd))
  have hZ : IsCMap J₀ K fun x => (Y x).comp (h x) := ⟨hY.smooth.clm_comp hh, fun s t => by simp only [hY.per, h, hcp, AddCircle.coe_add_period], fun x v => by
    change K x (Y x (h x v)) = Y x (h x (J₀.J v))
    rw [hY.complex]
    refine congrArg (Y x) ?_
    simp only [h, _root_.add_apply, _root_.smul_apply, map_add, map_smul, hcJ, β.complex]⟩
  obtain ⟨E, e1, e2, e3, e4⟩ := exists_transition w1 hZ (a := B) (r := A - 1) (by linarith) (fun t => ContinuousLinearMap.ext fun v => by
    have h0 : χ B = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    change W (B, t) v = Y (B, t) (h (B, t) v)
    simp only [h, h0, sub_zero, one_smul, zero_smul, add_zero, hYc]) w3
  refine ⟨E, β, e1, b1, fun ⟨s, t⟩ => ?_, fun s hs t => (e2 s hs t).trans (w2 s hs t), fun s hs t => ?_⟩
  · rcases le_total s B with hs | hs
    · exact e4 s hs t
    · rw [e3 s hs t]
      exact (hiY s hs t).comp (b2 t (χ s) ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
  · have h1 : χ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [e3 s (by linarith) t]
    simp only [h, h1, sub_self, zero_smul, one_smul, zero_add]

end SFT.Fredholm
