import SFT.Index.ConleyZehnderUnique
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Maslov index classifies loops

**Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Theorem 18.22**: `π₁(Sp(n)) ≅ ℤ`, by the Maslov index,
which is characterized by its properties.

The proof: by the retraction the loops may be taken unitary.  For complex dimension `≥ 2` let `e` be a unit vector; the loop
`α(t) e` in the unit sphere is close to a `C¹` loop, which misses a point `f` of the sphere, since the cone over it is the
image of a `C¹` map of `ℝ²`.  With the complex reflections `hhSp a b`, which map `a` to `b`, the loop `α` is changed by
null-homotopic loops into one which fixes `e`, and the dimension drops.

## Main results

* **`homotopic_const_of_maslov_eq_zero`**: a loop of index `0` is homotopic to a constant.
* `pathConnectedSpace_Sp`.
* **`maslov_eq_iff_homotopicRel`** (18.22 (1)): two loops at `Id` are homotopic, relative to the base point, iff their
  indices agree; `maslov_eq_iff_homotopic`: the same for free loops.
* **`IsMaslovFamily`**, **`theorem_18_22`**: existence and uniqueness.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module MeasureTheory
open scoped RealInnerProductSpace unitInterval

noncomputable section

namespace SFT

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => UnitAddCircle

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J : ComplexStr F}

/-! ### Null-homotopic loops -/

/-- `α` is homotopic to a constant loop. -/
def NullHom (α : C(S¹, Sp J)) : Prop := ∃ c, α.Homotopic (ContinuousMap.const S¹ c)

/-- A homotopy given as a map on `[0, 1] × S¹`. -/
theorem homotopic_of_family {α β : C(S¹, Sp J)} {H : I × S¹ → Sp J} (hH : Continuous H) (h0 : ∀ t, H (0, t) = α t)
    (h1 : ∀ t, H (1, t) = β t) : α.Homotopic β := ⟨⟨⟨H, hH⟩, h0, h1⟩⟩

theorem homotopic_mul {α α' β β' : C(S¹, Sp J)} (h : α.Homotopic α') (h' : β.Homotopic β') :
    (α * β).Homotopic (α' * β') := by
  obtain ⟨H⟩ := h
  obtain ⟨H'⟩ := h'
  refine homotopic_of_family (H := fun p => H p * H' p) (H.continuous.mul H'.continuous) (fun t => ?_) fun t => ?_
  · rw [H.apply_zero, H'.apply_zero]; rfl
  · rw [H.apply_one, H'.apply_one]; rfl

theorem homotopic_inv {α β : C(S¹, Sp J)} (h : α.Homotopic β) : (α⁻¹).Homotopic β⁻¹ := by
  obtain ⟨H⟩ := h
  refine homotopic_of_family (H := fun p => (H p)⁻¹) H.continuous.inv (fun t => ?_) fun t => ?_
  · rw [H.apply_zero]; rfl
  · rw [H.apply_one]; rfl

theorem NullHom.mul {α β : C(S¹, Sp J)} (h : NullHom α) (h' : NullHom β) : NullHom (α * β) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := h'
  exact ⟨c * d, homotopic_mul hc hd⟩

theorem NullHom.inv {α : C(S¹, Sp J)} (h : NullHom α) : NullHom α⁻¹ := by
  obtain ⟨c, ⟨H⟩⟩ := h
  refine ⟨c⁻¹, homotopic_of_family (H := fun p => (H p)⁻¹) H.continuous.inv (fun t => ?_) fun t => ?_⟩
  · rw [H.apply_zero]; rfl
  · rw [H.apply_one]; rfl

theorem nullHom_const (c : Sp J) : NullHom (ContinuousMap.const S¹ c) := ⟨c, ContinuousMap.Homotopic.refl _⟩

theorem NullHom.of_mul_left {α β : C(S¹, Sp J)} (h : NullHom (α * β)) (h' : NullHom α) : NullHom β := by
  have := h'.inv.mul h
  rwa [inv_mul_cancel_left] at this

theorem NullHom.of_homotopic {α β : C(S¹, Sp J)} (h : NullHom β) (h' : α.Homotopic β) : NullHom α := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, h'.trans hc⟩

theorem NullHom.maslov_eq {α : C(S¹, Sp J)} (h : NullHom α) : maslov α = 0 := by
  obtain ⟨c, hc⟩ := h
  rw [maslov_homotopic hc, maslov_const]

/-! ### Complex reflections -/

section Reflection

variable (J)

/-- `x ↦ ⟨u, x⟩ v`. -/
def rk (u v : F) : F →L[ℝ] F := (innerSL ℝ u).smulRight v

theorem rk_apply (u v x : F) : rk u v x = ⟪u, x⟫ • v := rfl

/-- **The complex reflection** `x ↦ x + ⟨w, x⟩/⟨w, a⟩ w`, `w = b - a`, for the Hermitian product: it maps `a` to `b`. -/
def hh (a b : F) : F →L[ℝ] F :=
  1 + (⟪b - a, a⟫ ^ 2 + ⟪J.J (b - a), a⟫ ^ 2)⁻¹ •
    (⟪b - a, a⟫ • (rk (b - a) (b - a) + rk (J.J (b - a)) (J.J (b - a))) +
      ⟪J.J (b - a), a⟫ • (rk (J.J (b - a)) (b - a) - rk (b - a) (J.J (b - a))))

theorem hh_apply (a b x : F) : hh J a b x = x + (⟪b - a, a⟫ ^ 2 + ⟪J.J (b - a), a⟫ ^ 2)⁻¹ •
    (⟪b - a, a⟫ • (⟪b - a, x⟫ • (b - a) + ⟪J.J (b - a), x⟫ • J.J (b - a)) +
      ⟪J.J (b - a), a⟫ • (⟪J.J (b - a), x⟫ • (b - a) - ⟪b - a, x⟫ • J.J (b - a))) := rfl

theorem inner_sub_ne_zero {a b : F} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : a ≠ b) : ⟪b - a, a⟫ ≠ 0 := fun h1 => h <| by
  rw [inner_sub_left, real_inner_self_eq_norm_sq, ha] at h1
  exact ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hb ha).1 (by linarith)).symm

theorem hh_self {a b : F} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : a ≠ b) : hh J a b a = b := by
  have h1 := inner_sub_ne_zero ha hb h
  rw [hh_apply]
  set d₁ := ⟪b - a, a⟫
  set d₂ := ⟪J.J (b - a), a⟫
  have hN : d₁ ^ 2 + d₂ ^ 2 ≠ 0 := by positivity
  have h2 : d₁ • (d₁ • (b - a) + d₂ • J.J (b - a)) + d₂ • (d₂ • (b - a) - d₁ • J.J (b - a)) =
      (d₁ ^ 2 + d₂ ^ 2) • (b - a) := by module
  rw [h2, smul_smul, inv_mul_cancel₀ hN, one_smul, add_sub_cancel]

theorem hh_complex (a b x : F) : hh J a b (J.J x) = J.J (hh J a b x) := by
  rw [hh_apply, hh_apply]
  have h1 : ∀ w, ⟪w, J.J x⟫ = -⟪J.J w, x⟫ := fun w => by rw [J.skew, neg_neg]
  generalize b - a = w
  simp only [map_add, map_smul, map_sub, h1, J.sq, inner_neg_left]
  module

theorem hh_isom {a b : F} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : a ≠ b) (x y : F) : ⟪hh J a b x, hh J a b y⟫ = ⟪x, y⟫ := by
  have h1 := inner_sub_ne_zero ha hb h
  have hq : ⟪b - a, b - a⟫ = -2 * ⟪b - a, a⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, ha, hb, real_inner_comm b a]; ring
  rw [hh_apply, hh_apply]
  set w := b - a
  set d₁ := ⟪w, a⟫
  set d₂ := ⟪J.J w, a⟫
  have hN : d₁ ^ 2 + d₂ ^ 2 ≠ 0 := by positivity
  have hJJ : ⟪J.J w, J.J w⟫ = -2 * d₁ := by rw [J.isom, hq]
  have h0 : ⟪J.J w, w⟫ = 0 := J.inner_self_J w
  have h0' : ⟪w, J.J w⟫ = 0 := by rw [real_inner_comm, h0]
  have c1 : ⟪x, w⟫ = ⟪w, x⟫ := real_inner_comm _ _
  have c2 : ⟪x, J.J w⟫ = ⟪J.J w, x⟫ := real_inner_comm _ _
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hq, hJJ, h0, h0', c1, c2]
  field_simp
  ring

theorem continuousOn_hh : ContinuousOn (fun p : F × F => hh J p.1 p.2) {p | ⟪p.2 - p.1, p.1⟫ ≠ 0} := by
  have hrk : ∀ {f g : F × F → F}, Continuous f → Continuous g → Continuous fun p => rk (f p) (g p) := fun hf hg => by
    exact ((ContinuousLinearMap.smulRightL ℝ F F).continuous.comp ((innerSL ℝ (E := F)).continuous.comp hf)).clm_apply hg
  intro p hp
  have hp' : ⟪p.2 - p.1, p.1⟫ ≠ 0 := hp
  have hw : Continuous fun p : F × F => p.2 - p.1 := by fun_prop
  have hJw : Continuous fun p : F × F => J.J (p.2 - p.1) := by fun_prop
  have hd1 : Continuous fun p : F × F => ⟪p.2 - p.1, p.1⟫ := by fun_prop
  have hd2 : Continuous fun p : F × F => ⟪J.J (p.2 - p.1), p.1⟫ := by fun_prop
  refine ContinuousAt.continuousWithinAt ?_
  have k0 : ⟪p.2 - p.1, p.1⟫ ^ 2 + ⟪J.J (p.2 - p.1), p.1⟫ ^ 2 ≠ 0 := by positivity
  have k1 : ContinuousAt (fun p : F × F => (⟪p.2 - p.1, p.1⟫ ^ 2 + ⟪J.J (p.2 - p.1), p.1⟫ ^ 2)⁻¹) p :=
    ((hd1.pow 2).add (hd2.pow 2)).continuousAt.inv₀ k0
  have k2 := ((hd1.smul ((hrk hw hw).add (hrk hJw hJw))).add (hd2.smul ((hrk hJw hw).sub (hrk hw hJw)))).continuousAt
    (x := p)
  exact continuousAt_const.add (k1.smul k2)

/-- The complex reflection as an element of the group, for unit vectors `a ≠ b`. -/
def hhSp (p : {p : F × F // ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ p.1 ≠ p.2}) : Sp J :=
  Sp.ofUnitary (hh J p.1.1 p.1.2) (hh_complex J _ _) (hh_isom J p.2.1 p.2.2.1 p.2.2.2)

theorem continuous_hhSp : Continuous (hhSp J) :=
  Continuous.subtype_mk ((continuousOn_hh J).comp_continuous continuous_subtype_val fun p =>
    inner_sub_ne_zero p.2.1 p.2.2.1 p.2.2.2) _

end Reflection

/-! ### Loops in the unit sphere -/

/-- The normalized vector. -/
def nrm (v : F) : F := ‖v‖⁻¹ • v

theorem norm_nrm {v : F} (h : v ≠ 0) : ‖nrm v‖ = 1 := by
  rw [nrm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem nrm_of_norm {v : F} (h : ‖v‖ = 1) : nrm v = v := by rw [nrm, h, inv_one, one_smul]

theorem continuous_nrm {X : Type*} [TopologicalSpace X] {f : X → F} (hf : Continuous f) (h : ∀ x, f x ≠ 0) :
    Continuous fun x => nrm (f x) := (hf.norm.inv₀ fun x => norm_ne_zero_iff.2 (h x)).smul hf

/-- `(1 - s) a + s b ≠ 0` and its direction is not `-a`, for unit vectors `b ≠ -a`. -/
theorem segment_aux {a b : F} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : b ≠ -a) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (1 - s) • a + s • b ≠ 0 ∧ nrm ((1 - s) • a + s • b) ≠ -a := by
  have key : ∀ r : ℝ, 0 ≤ r → (1 - s) • a + s • b ≠ -(r • a) := fun r hr h => by
    have h2 : s • b = -((r + (1 - s)) • a) := by
      calc s • b = ((1 - s) • a + s • b) - (1 - s) • a := by abel
        _ = _ := by rw [h]; module
    have h3 : s = r + (1 - s) := by
      have := congrArg norm h2
      rwa [norm_neg, norm_smul, norm_smul, ha, hb, mul_one, mul_one, Real.norm_of_nonneg h0,
        Real.norm_of_nonneg (by linarith)] at this
    have hs : s ≠ 0 := fun hs => by rw [hs] at h3; linarith
    refine hab (smul_right_injective F hs ?_)
    change s • b = s • -a
    rw [h2, ← h3, smul_neg]
  have hne : (1 - s) • a + s • b ≠ 0 := fun h => key 0 le_rfl (by rw [h, zero_smul, neg_zero])
  refine ⟨hne, fun h => key ‖(1 - s) • a + s • b‖ (norm_nonneg _) ?_⟩
  have h2 : ‖(1 - s) • a + s • b‖ • nrm ((1 - s) • a + s • b) = (1 - s) • a + s • b := by
    rw [nrm, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hne), one_smul]
  rw [h, smul_neg] at h2
  exact h2.symm

/-- **A loop close to `v` which misses a point**: in real dimension `≥ 3` there are a loop `w` of unit vectors, nowhere
opposite to `v`, and a unit vector `f` not on `w`. -/
theorem exists_missing (hF : 2 < finrank ℝ F) (v : C(S¹, F)) (hv : ∀ t, ‖v t‖ = 1) :
    ∃ (w : C(S¹, F)) (f : F), (∀ t, ‖w t‖ = 1) ∧ (∀ t, w t ≠ -v t) ∧ ‖f‖ = 1 ∧ ∀ t, w t ≠ f := by
  let V : ℝ → F := fun t => v (t : S¹)
  have hV : Continuous V := v.continuous.comp continuous_coeCircle
  -- uniform continuity
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous v.continuous)
    (1 / 2) (by norm_num)
  let h : ℝ := δ / 2
  have hh0 : 0 < h := by positivity
  have hclose : ∀ t s : ℝ, |s| ≤ h → ‖V (t + s) - V t‖ ≤ 1 / 2 := fun t s hs => by
    have h1 : dist ((t + s : ℝ) : S¹) (t : S¹) < δ := by
      rw [dist_eq_norm, ← AddCircle.coe_sub, add_sub_cancel_left]
      refine lt_of_le_of_lt (QuotientAddGroup.norm_mk_le_norm) ?_
      rw [Real.norm_eq_abs]; simp only [h] at hs; linarith
    have := hδ' h1
    rw [dist_eq_norm] at this; exact this.le
  -- the averages
  let G : ℝ → F := fun t => ∫ x in (0 : ℝ)..t, V x
  have hG : ∀ t, HasDerivAt G (V t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hV.intervalIntegrable _ _) (hV.stronglyMeasurableAtFilter _ _) hV.continuousAt
  have hG1 : ContDiff ℝ 1 G := by
    refine contDiff_one_iff_deriv.2 ⟨fun t => (hG t).differentiableAt, ?_⟩
    rw [funext fun t => (hG t).deriv]; exact hV
  let W : ℝ → F := fun t => h⁻¹ • (G (t + h) - G t)
  have hW1 : ContDiff ℝ 1 W := contDiff_const.smul ((hG1.comp (contDiff_id.add contDiff_const)).sub hG1)
  have hWi : ∀ t, W t = h⁻¹ • ∫ x in t..(t + h), V x := fun t => by
    simp only [W, G]
    rw [intervalIntegral.integral_interval_sub_left (hV.intervalIntegrable _ _) (hV.intervalIntegrable _ _)]
  have hWV : ∀ t, ‖W t - V t‖ ≤ 1 / 2 := fun t => by
    have h1 : W t - V t = h⁻¹ • ∫ x in t..(t + h), (V x - V t) := by
      rw [intervalIntegral.integral_sub (hV.intervalIntegrable _ _) (by simp), intervalIntegral.integral_const, hWi,
        smul_sub, smul_smul, add_sub_cancel_left, inv_mul_cancel₀ hh0.ne', one_smul]
    have h2 : ‖∫ x in t..(t + h), (V x - V t)‖ ≤ 1 / 2 * |t + h - t| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [uIoc_of_le (by linarith)] at hx
      have := hclose t (x - t) (by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.2])
      rwa [add_sub_cancel] at this
    rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg hh0.le]
    rw [add_sub_cancel_left, abs_of_pos hh0] at h2
    calc h⁻¹ * _ ≤ h⁻¹ * (1 / 2 * h) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1 / 2 := by field_simp
  have hWp : Periodic W 1 := fun t => by
    have hVp : Periodic V 1 := fun x => by simp only [V, coeCircle_add_one]
    rw [hWi, hWi]
    congr 1
    have := intervalIntegral.integral_comp_add_right (a := t) (b := t + h) V 1
    rw [show t + 1 + h = t + h + 1 by ring, ← this]
    exact intervalIntegral.integral_congr fun x _ => hVp x
  have hW0 : ∀ t, W t ≠ 0 := fun t h1 => by
    have := hWV t
    rw [h1, zero_sub, norm_neg, hv] at this; norm_num at this
  -- the cone
  have hcone : ContDiff ℝ 1 fun p : ℝ × ℝ => p.1 • W p.2 := contDiff_fst.smul (hW1.comp contDiff_snd)
  have hdense := hcone.dense_compl_range_of_finrank_lt_finrank (by simpa using hF)
  have : Nonempty F := ⟨0⟩
  obtain ⟨f', hf'⟩ := hdense.nonempty
  have hf0 : f' ≠ 0 := fun h1 => hf' ⟨(0, 0), by simp [h1]⟩
  let w' : C(S¹, F) := ⟨hWp.lift, continuous_of_comp_coeCircle <| by
    change Continuous W; exact hW1.continuous⟩
  have hw' : ∀ t : ℝ, w' (t : S¹) = W t := fun t => rfl
  have hw0 : ∀ t, w' t ≠ 0 := fun t => by
    obtain ⟨t, rfl⟩ := surjective_coeCircle t
    exact hW0 t
  refine ⟨⟨fun t => nrm (w' t), continuous_nrm w'.continuous hw0⟩, nrm f', fun t => norm_nrm (hw0 t), fun t => ?_,
    norm_nrm hf0, fun t => ?_⟩
  · obtain ⟨t, rfl⟩ := surjective_coeCircle t
    intro h1
    change nrm (W t) = -V t at h1
    have h2 : W t = -(‖W t‖ • V t) := by
      rw [← smul_neg, ← h1, nrm, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hW0 t)), one_smul]
    have h3 : W t - V t = -((‖W t‖ + 1) • V t) := by
      calc W t - V t = -(‖W t‖ • V t) - V t := by rw [← h2]
        _ = _ := by module
    have h4 := hWV t
    have h5 : ‖V t‖ = 1 := hv _
    rw [h3, norm_neg, norm_smul, h5, mul_one, Real.norm_of_nonneg (by positivity)] at h4
    linarith [norm_nonneg (W t)]
  · obtain ⟨t, rfl⟩ := surjective_coeCircle t
    intro h1
    change nrm (W t) = nrm f' at h1
    refine hf' ⟨(‖f'‖ * ‖W t‖⁻¹, t), ?_⟩
    change (‖f'‖ * ‖W t‖⁻¹) • W t = f'
    rw [mul_smul]
    change ‖f'‖ • nrm (W t) = f'
    rw [h1, nrm, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hf0), one_smul]

theorem ne_neg_of_norm {v : F} (hv : ‖v‖ = 1) : v ≠ -v := fun h => by
  have h2 : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel _
  have h3 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [h3, norm_zero] at hv; exact zero_ne_one hv

/-- A family of complex reflections. -/
def hhFam (J : ComplexStr F) {X : Type*} [TopologicalSpace X] (a b : X → F) (ha : ∀ x, ‖a x‖ = 1) (hb : ∀ x, ‖b x‖ = 1)
    (hab : ∀ x, a x ≠ b x) (x : X) : Sp J := hhSp J ⟨(a x, b x), ha x, hb x, hab x⟩

theorem continuous_hhFam {X : Type*} [TopologicalSpace X] {a b : X → F} (hca : Continuous a) (hcb : Continuous b)
    (ha : ∀ x, ‖a x‖ = 1) (hb : ∀ x, ‖b x‖ = 1) (hab : ∀ x, a x ≠ b x) : Continuous (hhFam J a b ha hb hab) :=
  (continuous_hhSp J).comp (Continuous.subtype_mk (hca.prodMk hcb) _)

theorem coe_hhFam {X : Type*} [TopologicalSpace X] {a b : X → F} (ha : ∀ x, ‖a x‖ = 1) (hb : ∀ x, ‖b x‖ = 1)
    (hab : ∀ x, a x ≠ b x) (x : X) : (hhFam J a b ha hb hab x : F →L[ℝ] F) = hh J (a x) (b x) := rfl

theorem hhFam_apply {X : Type*} [TopologicalSpace X] {a b : X → F} (ha : ∀ x, ‖a x‖ = 1) (hb : ∀ x, ‖b x‖ = 1)
    (hab : ∀ x, a x ≠ b x) (x : X) : (hhFam J a b ha hb hab x : F →L[ℝ] F) (a x) = b x := by
  rw [coe_hhFam]; exact hh_self J (ha x) (hb x) (hab x)

theorem isUnitary_hhFam {X : Type*} [TopologicalSpace X] {a b : X → F} (ha : ∀ x, ‖a x‖ = 1) (hb : ∀ x, ‖b x‖ = 1)
    (hab : ∀ x, a x ≠ b x) (x : X) : Sp.IsUnitary (hhFam J a b ha hb hab x) :=
  Sp.isUnitary_ofUnitary (hh_complex J _ _) (hh_isom J (ha x) (hb x) (hab x))

/-- The loop `t ↦ hh f (w t)`. -/
def hhLoop (J : ComplexStr F) (w : C(S¹, F)) {f : F} (hf : ‖f‖ = 1) (hw : ∀ t, ‖w t‖ = 1) (hfw : ∀ t, f ≠ w t) :
    C(S¹, Sp J) :=
  ⟨hhFam J (fun _ => f) w (fun _ => hf) hw hfw, continuous_hhFam continuous_const w.continuous _ _ _⟩

/-- The loop `t ↦ hh f (w t)` is null-homotopic if `f` is not on `w`. -/
theorem nullHom_hh (w : C(S¹, F)) {f : F} (hf : ‖f‖ = 1) (hw : ∀ t, ‖w t‖ = 1) (hfw : ∀ t, f ≠ w t) :
    NullHom (hhLoop J w hf hw hfw) := by
  have hs : ∀ p : I × S¹, (1 - (p.1 : ℝ)) • w p.2 + (p.1 : ℝ) • -f ≠ 0 ∧
      nrm ((1 - (p.1 : ℝ)) • w p.2 + (p.1 : ℝ) • -f) ≠ f := fun p => by
    have h1 := segment_aux (a := -f) (b := w p.2) (by rw [norm_neg, hf]) (hw p.2)
      (by rw [neg_neg]; exact (hfw p.2).symm) (s := 1 - p.1) (sub_nonneg.2 p.1.2.2) (by linarith [p.1.2.1])
    rw [sub_sub_cancel, neg_neg, add_comm] at h1
    exact h1
  have hc : Continuous fun p : I × S¹ => (1 - (p.1 : ℝ)) • w p.2 + (p.1 : ℝ) • -f := by fun_prop
  have hnf : ‖-f‖ = 1 := by rw [norm_neg, hf]
  let H := hhFam J (fun _ : I × S¹ => f) (fun p => nrm ((1 - (p.1 : ℝ)) • w p.2 + (p.1 : ℝ) • -f)) (fun _ => hf)
    (fun p => norm_nrm (hs p).1) fun p => (hs p).2.symm
  have hH : Continuous H := continuous_hhFam continuous_const (continuous_nrm hc fun p => (hs p).1) _ _ _
  refine ⟨hhFam J (fun _ : S¹ => f) (fun _ => -f) (fun _ => hf) (fun _ => hnf) (fun _ => ne_neg_of_norm hf) 0,
    homotopic_of_family hH (fun t => Subtype.ext ?_) fun t => Subtype.ext ?_⟩
  · change hh J f (nrm ((1 - ((0 : I) : ℝ)) • w t + ((0 : I) : ℝ) • -f)) = hh J f (w t)
    rw [Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, nrm_of_norm (hw t)]
  · change hh J f (nrm ((1 - ((1 : I) : ℝ)) • w t + ((1 : I) : ℝ) • -f)) = hh J f (-f)
    rw [Icc.coe_one, sub_self, one_smul, zero_smul, zero_add, nrm_of_norm hnf]

/-- `hh (-v) v ∘ hh v (-v) = 1`. -/
theorem hh_involution {v : F} (hv : ‖v‖ = 1) : hh J (-v) v * hh J v (-v) = 1 := ContinuousLinearMap.ext fun x => by
  change hh J (-v) v (hh J v (-v) x) = x
  have hvt : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hJv : ⟪J.J v, v⟫ = 0 := J.inner_self_J _
  have hvJ : ⟪v, J.J v⟫ = 0 := by rw [real_inner_comm, hJv]
  have hJJ : ⟪J.J v, J.J v⟫ = 1 := by rw [J.isom, hvt]
  have e1 : ∀ x, hh J v (-v) x = x - (2 : ℝ) • (⟪v, x⟫ • v + ⟪J.J v, x⟫ • J.J v) := fun x => by
    have e : -v - v = (-2 : ℝ) • v := by module
    rw [hh_apply, e]
    simp only [map_smul, real_inner_smul_left, hvt, hJv]
    match_scalars <;> norm_num <;> ring
  have e2 : ∀ x, hh J (-v) v x = x - (2 : ℝ) • (⟪v, x⟫ • v + ⟪J.J v, x⟫ • J.J v) := fun x => by
    have e : v - -v = (2 : ℝ) • v := by module
    rw [hh_apply, e]
    simp only [map_smul, real_inner_smul_left, inner_neg_right, hvt, hJv]
    match_scalars <;> norm_num <;> ring
  rw [e2, e1]
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, hvt, hJv, hvJ, hJJ]
  match_scalars <;> ring

/-- For loops `v`, `w` of unit vectors, nowhere opposite, there is a null-homotopic unitary loop mapping `v` to `w`. -/
theorem exists_move (J : ComplexStr F) (v w : C(S¹, F)) (hv : ∀ t, ‖v t‖ = 1) (hw : ∀ t, ‖w t‖ = 1)
    (hwv : ∀ t, w t ≠ -v t) : ∃ g : C(S¹, Sp J), (∀ t, Sp.IsUnitary (g t)) ∧ NullHom g ∧
      ∀ t, (g t : F →L[ℝ] F) (v t) = w t := by
  have hnv : ∀ t, ‖-v t‖ = 1 := fun t => by rw [norm_neg, hv]
  have hvv : ∀ t, v t ≠ -v t := fun t => ne_neg_of_norm (hv t)
  have hcn : Continuous fun t => -v t := v.continuous.neg
  let a := hhFam J v (fun t => -v t) hv hnv hvv
  have ha : Continuous a := continuous_hhFam v.continuous hcn _ _ _
  let b := hhFam J (fun t => -v t) w hnv hw fun t => (hwv t).symm
  have hb : Continuous b := continuous_hhFam hcn w.continuous _ _ _
  let g : C(S¹, Sp J) := ⟨fun t => b t * a t, hb.mul ha⟩
  have hs : ∀ p : I × S¹, (1 - (p.1 : ℝ)) • v p.2 + (p.1 : ℝ) • w p.2 ≠ 0 ∧
      nrm ((1 - (p.1 : ℝ)) • v p.2 + (p.1 : ℝ) • w p.2) ≠ -v p.2 := fun p =>
    segment_aux (hv p.2) (hw p.2) (hwv p.2) p.1.2.1 p.1.2.2
  have hc : Continuous fun p : I × S¹ => (1 - (p.1 : ℝ)) • v p.2 + (p.1 : ℝ) • w p.2 := by fun_prop
  let B := hhFam J (fun p : I × S¹ => -v p.2) (fun p => nrm ((1 - (p.1 : ℝ)) • v p.2 + (p.1 : ℝ) • w p.2))
    (fun p => hnv p.2) (fun p => norm_nrm (hs p).1) fun p => (hs p).2.symm
  have hB : Continuous B := continuous_hhFam (hcn.comp continuous_snd) (continuous_nrm hc fun p => (hs p).1) _ _ _
  refine ⟨g, fun t => (isUnitary_hhFam _ _ _ t).mul (isUnitary_hhFam _ _ _ t), ⟨1, ContinuousMap.Homotopic.symm ?_⟩,
    fun t => ?_⟩
  · refine homotopic_of_family (H := fun p => B p * a p.2) (hB.mul (ha.comp continuous_snd))
      (fun t => Subtype.ext ?_) fun t => Subtype.ext ?_
    · change hh J (-v t) (nrm ((1 - ((0 : I) : ℝ)) • v t + ((0 : I) : ℝ) • w t)) * hh J (v t) (-v t) = 1
      rw [Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, nrm_of_norm (hv t), hh_involution (hv t)]
    · change hh J (-v t) (nrm ((1 - ((1 : I) : ℝ)) • v t + ((1 : I) : ℝ) • w t)) * hh J (v t) (-v t) =
        hh J (-v t) (w t) * hh J (v t) (-v t)
      rw [Icc.coe_one, sub_self, one_smul, zero_smul, zero_add, nrm_of_norm (hw t)]
  · change hh J (-v t) (w t) (hh J (v t) (-v t) (v t)) = w t
    rw [hh_self J (hv t) (hnv t) (hvv t), hh_self J (hnv t) (hw t) (hwv t).symm]

/-- **There is a null-homotopic loop `g` of unitary maps with `g(t) f = v(t)`**, `f` some fixed unit vector. -/
theorem exists_transport (J : ComplexStr F) (hF : 2 < finrank ℝ F) (v : C(S¹, F)) (hv : ∀ t, ‖v t‖ = 1) :
    ∃ (g : C(S¹, Sp J)) (f : F), ‖f‖ = 1 ∧ (∀ t, Sp.IsUnitary (g t)) ∧ NullHom g ∧
      ∀ t, (g t : F →L[ℝ] F) f = v t := by
  obtain ⟨w, f, hw, hwv, hf, hwf⟩ := exists_missing hF v hv
  obtain ⟨g, h1, h2, h3⟩ := exists_move J v w hv hw hwv
  have hfw : ∀ t, f ≠ w t := fun t => (hwf t).symm
  have h4 := nullHom_hh (J := J) w hf hw hfw
  have h5 : ∀ t, (hhLoop J w hf hw hfw t : F →L[ℝ] F) f = w t := fun t =>
    hhFam_apply (a := fun _ : S¹ => f) (fun _ => hf) hw hfw t
  have h6 : ∀ t, Sp.IsUnitary (hhLoop J w hf hw hfw t) := fun t => isUnitary_hhFam (fun _ => hf) hw hfw t
  generalize hhLoop J w hf hw hfw = k at h4 h5 h6
  refine ⟨g⁻¹ * k, f, hf, fun t => ?_, h2.inv.mul h4, fun t => ?_⟩
  · rw [ContinuousMap.mul_apply, ContinuousMap.inv_apply]; exact (h1 t).inv.mul (h6 t)
  · rw [ContinuousMap.mul_apply, ContinuousMap.inv_apply]
    change (((g t)⁻¹ : Sp J) : F →L[ℝ] F) ((k t : F →L[ℝ] F) f) = v t
    rw [h5, ← h3 t, Sp.inv_apply_self]

/-! ### Complex subspaces -/

section Restrict

variable (J)

/-- The complex structure of a complex subspace. -/
def ComplexStr.restrict (K : Submodule ℝ F) (hK : ∀ v ∈ K, J.J v ∈ K) : ComplexStr K where
  J := (J.J.comp K.subtypeL).codRestrict K fun v => hK v v.2
  sq v := Subtype.ext (J.sq v)
  skew u v := J.skew u v

theorem orthogonal_complex {K : Submodule ℝ F} (hK : ∀ v ∈ K, J.J v ∈ K) : ∀ v ∈ Kᗮ, J.J v ∈ Kᗮ := fun v hv =>
  (Submodule.mem_orthogonal K _).2 fun u hu => by
    have h1 := (Submodule.mem_orthogonal K v).1 hv (J.J u) (hK u hu)
    rw [J.skew] at h1; linarith

/-- The decomposition `F = K ⊕ K^⊥`. -/
def restrictSplit (K : Submodule ℝ F) (hK : ∀ v ∈ K, J.J v ∈ K) :
    Splitting (J.restrict K hK) (J.restrict Kᗮ (orthogonal_complex J hK)) J where
  i₁ := K.subtypeL
  i₂ := Kᗮ.subtypeL
  isom₁ _ _ := rfl
  isom₂ _ _ := rfl
  orth u v := (Submodule.mem_orthogonal K _).1 v.2 u u.2
  span w := by
    obtain ⟨u, hu, v, hv, h⟩ := K.exists_add_mem_mem_orthogonal w
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, h⟩
  complex₁ _ := rfl
  complex₂ _ := rfl

end Restrict

section Reduce

variable {F₁ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {J₁ : ComplexStr F₁} {J₂ : ComplexStr F₂} (e : Splitting J₁ J₂ J)

/-- A unitary loop which is the identity on `F₁` is a sum `1 ⊕ β`. -/
theorem exists_sumLoop {α : C(S¹, Sp J)} (hα : ∀ t, Sp.IsUnitary (α t))
    (h : ∀ t v, (α t : F →L[ℝ] F) (e.i₁ v) = e.i₁ v) :
    ∃ β : C(S¹, Sp J₂), (∀ t, Sp.IsUnitary (β t)) ∧ α = sumLoop e 1 β := by
  let B : S¹ → F₂ →L[ℝ] F₂ := fun t => e.p₂.comp ((α t : F →L[ℝ] F).comp e.i₂)
  have hin : ∀ t u v, ⟪(α t : F →L[ℝ] F) u, (α t : F →L[ℝ] F) v⟫ = ⟪u, v⟫ := fun t =>
    (Sp.isUnitary_iff_inner _).1 (hα t)
  have h1 : ∀ t w, e.p₁ ((α t : F →L[ℝ] F) (e.i₂ w)) = 0 := fun t w => ext_inner_left ℝ fun u => by
    rw [← e.isom₁, inner_zero_right]
    have h2 : ⟪e.i₁ u, (α t : F →L[ℝ] F) (e.i₂ w)⟫ = 0 := by
      rw [← h t u, hin, e.orth]
    have h3 := e.i_p ((α t : F →L[ℝ] F) (e.i₂ w))
    rw [← h3, inner_add_right, e.orth, add_zero] at h2
    exact h2
  have h2 : ∀ t w, e.i₂ (B t w) = (α t : F →L[ℝ] F) (e.i₂ w) := fun t w => by
    have h3 := e.i_p ((α t : F →L[ℝ] F) (e.i₂ w))
    rw [h1, map_zero, zero_add] at h3; exact h3
  have hBi : ∀ t u v, ⟪B t u, B t v⟫ = ⟪u, v⟫ := fun t u v => by rw [← e.isom₂, h2, h2, hin, e.isom₂]
  have hBJ : ∀ t v, B t (J₂.J v) = J₂.J (B t v) := fun t v => by
    have h3 : (α t : F →L[ℝ] F) (J.J (e.i₂ v)) = J.J ((α t : F →L[ℝ] F) (e.i₂ v)) :=
      congrArg (fun L : F →L[ℝ] F => L (e.i₂ v)) (hα t).eq
    change e.p₂ ((α t : F →L[ℝ] F) (e.i₂ (J₂.J v))) = _
    rw [e.complex₂, h3, e.p₂_J]; rfl
  have hBc : Continuous B :=
    continuous_const.clm_comp ((continuous_subtype_val.comp α.continuous).clm_comp continuous_const)
  refine ⟨⟨fun t => Sp.ofUnitary (B t) (hBJ t) (hBi t), Continuous.subtype_mk hBc _⟩,
    fun t => Sp.isUnitary_ofUnitary (hBJ t) (hBi t), ContinuousMap.ext fun t => Subtype.ext ?_⟩
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨u, v, rfl⟩ := e.span w
  change (α t : F →L[ℝ] F) (e.i₁ u + e.i₂ v) = e.sumL 1 (B t) (e.i₁ u + e.i₂ v)
  rw [map_add, map_add, e.sumL_i₁, e.sumL_i₂, h, h2]; rfl

theorem NullHom.sumLoop {β : C(S¹, Sp J₂)} (h : NullHom β) : NullHom (sumLoop e 1 β) := by
  obtain ⟨c, ⟨H⟩⟩ := h
  refine ⟨e.sum (1, c), homotopic_of_family (H := fun p => e.sum (1, H p))
    (e.continuous_sum.comp (continuous_const.prodMk H.continuous)) (fun t => ?_) fun t => ?_⟩
  · rw [H.apply_zero]; rfl
  · rw [H.apply_one]; rfl

end Reduce

/-! ### Complex dimension one -/

theorem eq_exp_of_angle {z : ℂ} (hz : ‖z‖ = 1) {θ : ℝ} (h : angle z = θ) :
    z = Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) := by
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; exact zero_ne_one hz
  rw [angle_eq_coe] at h
  obtain ⟨n, hn⟩ := coeCircle_eq_iff.1 h
  have hp := Real.pi_pos.ne'
  have h1 : 2 * Real.pi * θ = z.arg - n * (2 * Real.pi) := by
    field_simp at hn; linear_combination -hn
  have h2 : ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I = z.arg * Complex.I - n * (2 * Real.pi * Complex.I) := by
    rw [h1]; push_cast; ring
  rw [h2, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
  have h3 := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h3
  exact h3.symm

/-- In complex dimension one a unitary loop of degree `0` is `e^{2πiℓ(t)}` with `ℓ` real, hence null-homotopic. -/
theorem nullHom_of_cdim_one (hJ : J.cdim = 1) {α : C(S¹, Sp J)} (hα : ∀ t, Sp.IsUnitary (α t)) (h : maslov α = 0) :
    NullHom α := by
  have h1 := hasDegree_maslov α
  rw [h] at h1
  obtain ⟨ℓ, hℓ⟩ := hasDegree_zero_iff.1 h1
  have h2 : ∀ t, α t = Sp.rot J (2 * Real.pi * ℓ t) := fun t => Subtype.ext <| ContinuousLinearMap.ext fun v => by
    obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hJ (cxPart J (α t : F →L[ℝ] F))
    have hdet : detC J (α t : F →L[ℝ] F) = c := by
      rw [detC, hc, LinearMap.det_smul, LinearMap.det_id, mul_one]
      change c ^ J.cdim = c
      rw [hJ, pow_one]
    have h3 : c = Complex.exp ((2 * Real.pi * ℓ t : ℝ) * Complex.I) := by
      refine eq_exp_of_angle ?_ ?_
      · rw [← hdet]; exact norm_detC_unitary (hα t)
      · rw [← hdet]; exact (hℓ t).symm
    have h4 := cxPart_apply (J := J) (α t : F →L[ℝ] F) v
    rw [clPart_of_commute (hα t), hc] at h4
    have h5 : J.toCx ((α t : F →L[ℝ] F) v) = c • J.toCx v := h4.symm
    rw [ComplexStr.cx_smul, h3, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h5
    exact J.toCx.injective h5
  refine ⟨1, homotopic_of_family (H := fun p => Sp.rot J (2 * Real.pi * ((1 - (p.1 : ℝ)) * ℓ p.2)))
    (Sp.continuous_rot.comp (by fun_prop)) (fun t => ?_) fun t => ?_⟩
  · change Sp.rot J (2 * Real.pi * ((1 - ((0 : I) : ℝ)) * ℓ t)) = _
    rw [Icc.coe_zero, sub_zero, one_mul, h2]
  · change Sp.rot J (2 * Real.pi * ((1 - ((1 : I) : ℝ)) * ℓ t)) = 1
    rw [Icc.coe_one, sub_self, zero_mul, mul_zero, Sp.rot_zero]

/-! ### The classification -/

theorem nullHom_unitary.{u} : ∀ (N : ℕ) (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (J : ComplexStr F), finrank ℝ F = N → ∀ α : C(S¹, Sp J), (∀ t, Sp.IsUnitary (α t)) →
      maslov α = 0 → NullHom α := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro F _ _ _ J hN α hα h
    have hdim := J.finrank_eq
    rcases Nat.eq_zero_or_pos J.cdim with h0 | h0
    · -- dimension zero
      rw [h0, mul_zero] at hdim
      have : Subsingleton F := finrank_zero_iff.1 hdim
      refine ⟨1, homotopic_of_family (H := fun _ => 1) continuous_const (fun t => ?_) fun _ => rfl⟩
      exact Subtype.ext (ContinuousLinearMap.ext fun v => Subsingleton.elim _ _)
    rcases (show J.cdim = 1 ∨ 2 ≤ J.cdim by omega) with h1 | h1
    · exact nullHom_of_cdim_one h1 hα h
    have : Nontrivial F := finrank_pos_iff.1 (by omega : 0 < finrank ℝ F)
    obtain ⟨e, he⟩ := exists_norm_eq F (zero_le_one (α := ℝ))
    have hαi := fun t => (Sp.isUnitary_iff_inner _).1 (hα t)
    let v : C(S¹, F) := ⟨fun t => (α t : F →L[ℝ] F) e, (continuous_subtype_val.comp α.continuous).clm_apply continuous_const⟩
    have hv : ∀ t, ‖v t‖ = 1 := fun t => by
      have h2 := hαi t e e
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he] at h2
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h2
    obtain ⟨g, f, -, hg1, hg2, hg3⟩ := exists_transport J (by omega) v hv
    -- `β = g⁻¹ α` maps `e` to `f`
    have hβu : ∀ t, Sp.IsUnitary ((g⁻¹ * α) t) := fun t => by
      rw [ContinuousMap.mul_apply, ContinuousMap.inv_apply]; exact (hg1 t).inv.mul (hα t)
    have hβ : ∀ t, ((g⁻¹ * α) t : F →L[ℝ] F) e = f := fun t => by
      rw [ContinuousMap.mul_apply, ContinuousMap.inv_apply]
      change (((g t)⁻¹ : Sp J) : F →L[ℝ] F) (v t) = f
      rw [← hg3 t, Sp.inv_apply_self]
    let c : Sp J := ((g⁻¹ * α) 0)⁻¹
    let γ : C(S¹, Sp J) := ContinuousMap.const S¹ c * (g⁻¹ * α)
    have hγu : ∀ t, Sp.IsUnitary (γ t) := fun t => (hβu 0).inv.mul (hβu t)
    have hγe : ∀ t, (γ t : F →L[ℝ] F) e = e := fun t => by
      change ((((g⁻¹ * α) 0)⁻¹ : Sp J) : F →L[ℝ] F) (((g⁻¹ * α) t : F →L[ℝ] F) e) = e
      rw [hβ, ← hβ 0, Sp.inv_apply_self]
    have hγm : maslov γ = 0 := by
      change maslov (ContinuousMap.const S¹ c * (g⁻¹ * α)) = 0
      rw [maslov_mul, maslov_const, maslov_mul, maslov_inv, hg2.maslov_eq, h]; rfl
    suffices hn : NullHom γ from (hn.of_mul_left (nullHom_const c)).of_mul_left hg2.inv
    -- the complex line of `e`
    let K : Submodule ℝ F := Submodule.span ℝ {e, J.J e}
    have hK : ∀ w ∈ K, J.J w ∈ K := fun w hw => by
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hw
      refine Submodule.mem_span_pair.2 ⟨-b, a, ?_⟩
      rw [map_add, map_smul, map_smul, J.sq]; module
    have heK : e ∈ K := Submodule.subset_span (by simp)
    have hγK : ∀ t (w : K), (γ t : F →L[ℝ] F) (w : F) = w := fun t w => by
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 w.2
      have h3 : (γ t : F →L[ℝ] F) (J.J e) = J.J e := by
        have := congrArg (fun L : F →L[ℝ] F => L e) (hγu t).eq
        change (γ t : F →L[ℝ] F) (J.J e) = J.J ((γ t : F →L[ℝ] F) e) at this
        rw [this, hγe]
      rw [← hab, map_add, map_smul, map_smul, hγe, h3]
    obtain ⟨β, hβ1, hβ2⟩ := exists_sumLoop (restrictSplit J K hK) hγu hγK
    have hdK : finrank ℝ Kᗮ < N := by
      have h3 := K.finrank_add_finrank_orthogonal
      have h4 : 0 < finrank ℝ K := by
        have : Nontrivial K := ⟨⟨e, heK⟩, 0, fun h5 => by
          have h6 : e = 0 := congrArg Subtype.val h5
          rw [h6, norm_zero] at he; exact zero_ne_one he⟩
        exact finrank_pos
      omega
    have hβm : maslov β = 0 := by
      rw [hβ2, maslov_sum, maslov_one, zero_add] at hγm; exact hγm
    rw [hβ2]
    exact (ih _ hdK Kᗮ _ rfl β hβ1 hβm).sumLoop _

/-- A loop is homotopic to its unitary part. -/
theorem homotopic_polarU (α : C(S¹, Sp J)) : α.Homotopic ⟨fun t => Sp.polarU (α t), Sp.continuous_polarU.comp α.continuous⟩ :=
  ContinuousMap.Homotopic.symm <| homotopic_of_family (H := fun p => Sp.retr p.1 (α p.2))
    (Sp.continuous_retr.comp (continuous_fst.prodMk (α.continuous.comp continuous_snd)))
    (fun _ => Sp.retr_zero _) fun _ => Sp.retr_one _

/-- **A loop of Maslov index `0` is homotopic to a constant.** -/
theorem homotopic_const_of_maslov_eq_zero {α : C(S¹, Sp J)} (h : maslov α = 0) :
    ∃ c, α.Homotopic (ContinuousMap.const S¹ c) := by
  have h1 := homotopic_polarU α
  refine NullHom.of_homotopic (nullHom_unitary _ F J rfl _ (fun t => Sp.isUnitary_polarU _) ?_) h1
  rw [← maslov_homotopic h1, h]

/-- **`Sp(n)` is path connected.** -/
theorem pathConnectedSpace_Sp (J : ComplexStr F) : PathConnectedSpace (Sp J) := by
  have key : ∀ A : Sp J, Joined 1 A := fun A => by
    have hU := Sp.isUnitary_polarU A
    have hUi := (Sp.isUnitary_iff_inner _).1 hU
    have hUJ : ∀ v, (Sp.polarU A : F →L[ℝ] F) (J.J v) = J.J ((Sp.polarU A : F →L[ℝ] F) v) := fun v =>
      congrArg (fun L : F →L[ℝ] F => L v) hU.eq
    obtain ⟨u, h1, h2, h3, h4⟩ := J.exists_unitary_path hUJ hUi
    let p : I → Sp J := fun t => Sp.ofUnitary (u t) (h2 t) (h3 t)
    have hp : Continuous p := Continuous.subtype_mk (h1.continuous.comp continuous_subtype_val) _
    have j1 : Joined (1 : Sp J) (Sp.polarU A) := by
      refine ⟨⟨⟨fun t => p t * (p 0)⁻¹, hp.mul continuous_const⟩, mul_inv_cancel _, ?_⟩⟩
      change p 1 * (p 0)⁻¹ = Sp.polarU A
      rw [mul_inv_eq_iff_eq_mul]
      refine Subtype.ext (ContinuousLinearMap.ext fun v => ?_)
      change u ((1 : I) : ℝ) v = (Sp.polarU A : F →L[ℝ] F) (u ((0 : I) : ℝ) v)
      rw [Icc.coe_one, Icc.coe_zero, ← h4, zero_add]
    have j2 : Joined (Sp.polarU A) A :=
      ⟨⟨⟨fun s => Sp.retr s A, Sp.continuous_retr.comp (continuous_id.prodMk continuous_const)⟩, Sp.retr_zero A,
        Sp.retr_one A⟩⟩
    exact j1.trans j2
  exact ⟨⟨1⟩, fun A B => (key A).symm.trans (key B)⟩

/-- **Theorem 18.22 (1)**: two loops at `Id` are homotopic (with fixed base point) iff their Maslov indices agree. -/
theorem maslov_eq_iff_homotopicRel {α β : C(S¹, Sp J)} (hα : α 0 = 1) (hβ : β 0 = 1) :
    α.HomotopicRel β {0} ↔ maslov α = maslov β := by
  refine ⟨fun h => maslov_homotopic h.homotopic, fun h => ?_⟩
  obtain ⟨c, ⟨H⟩⟩ := homotopic_const_of_maslov_eq_zero (α := α * β⁻¹) (by rw [maslov_mul, maslov_inv, h]; ring)
  have hc : Continuous fun p : I × S¹ => (H (p.1, 0))⁻¹ * H p * β p.2 :=
    ((H.continuous.comp (continuous_fst.prodMk continuous_const)).inv.mul H.continuous).mul
      (β.continuous.comp continuous_snd)
  have h0 : ∀ t, H (0, t) = α t * (β t)⁻¹ := fun t => H.apply_zero t
  have h1 : ∀ t, H (1, t) = c := fun t => H.apply_one t
  refine ⟨⟨⟨⟨fun p => (H (p.1, 0))⁻¹ * H p * β p.2, hc⟩, fun t => ?_, fun t => ?_⟩, fun s t ht => ?_⟩⟩
  · change (H (0, 0))⁻¹ * H (0, t) * β t = α t
    rw [h0, h0, hα, hβ, inv_one, mul_one, inv_one, one_mul, inv_mul_cancel_right]
  · change (H (1, 0))⁻¹ * H (1, t) * β t = β t
    rw [h1, h1, inv_mul_cancel, one_mul]
  · obtain rfl : t = 0 := ht
    change (H (s, 0))⁻¹ * H (s, 0) * β 0 = α 0
    rw [inv_mul_cancel, one_mul, hα, hβ]

/-- Two loops are freely homotopic iff their Maslov indices agree. -/
theorem maslov_eq_iff_homotopic {α β : C(S¹, Sp J)} : α.Homotopic β ↔ maslov α = maslov β := by
  refine ⟨maslov_homotopic, fun h => ?_⟩
  obtain ⟨c, hc⟩ := homotopic_const_of_maslov_eq_zero (α := α * β⁻¹) (by rw [maslov_mul, maslov_inv, h]; ring)
  have := pathConnectedSpace_Sp J
  obtain ⟨γ⟩ := PathConnectedSpace.joined c (1 : Sp J)
  have h1 : (ContinuousMap.const S¹ c : C(S¹, Sp J)).Homotopic 1 :=
    homotopic_of_family (H := fun p => γ p.1) (γ.continuous.comp continuous_fst) (fun _ => γ.source) fun _ => γ.target
  have h2 := homotopic_mul (hc.trans h1) (ContinuousMap.Homotopic.refl β)
  rwa [inv_mul_cancel_right, one_mul] at h2

/-! ### Theorem 18.22 -/

/-- **The group `G(n)` of the loops at `Id`.** -/
def basedLoops (J : ComplexStr F) : Subgroup C(S¹, Sp J) where
  carrier := {α | α 0 = 1}
  one_mem' := rfl
  mul_mem' {α β} hα hβ := by
    change α 0 * β 0 = 1
    rw [show α 0 = 1 from hα, show β 0 = 1 from hβ, one_mul]
  inv_mem' {α} hα := by
    change (α 0)⁻¹ = 1
    rw [show α 0 = 1 from hα, inv_one]

instance : Group (basedLoops J) := Subgroup.toGroup _

/-- The loop `e^{2πit} Id₂ ⊕ Id` on `ℝ² ⊕ ℝ²ᵐ`. -/
def genLoop (m : ℕ) : basedLoops (stdCS (1 + m)) := ⟨sumLoop (stdSplit 1 m) (rotLoop (stdCS 1)) 1, by
  change (stdSplit 1 m).sum (rotLoop (stdCS 1) 0, 1) = 1
  rw [rotLoop_zero]; exact map_one _⟩

/-- **The properties of Theorem 18.22** for a family `μ_n : G(n) → ℤ`, `n ≥ 1`. -/
structure IsMaslovFamily (μ : ∀ n, basedLoops (stdCS n) → ℤ) : Prop where
  /-- (1) `α₁`, `α₂` are homotopic in `G(n)` iff their indices agree -/
  homotopy : ∀ n, 1 ≤ n → ∀ α β : basedLoops (stdCS n), α.1.HomotopicRel β.1 {0} ↔ μ n α = μ n β
  /-- (2) `μ(α₁ α₂) = μ(α₁) + μ(α₂)` -/
  mul : ∀ n, 1 ≤ n → ∀ α β : basedLoops (stdCS n), μ n (α * β) = μ n α + μ n β
  /-- (3) `μ(e^{2πit} Id₂ ⊕ Id) = 1` -/
  normalization : ∀ m, μ (1 + m) (genLoop m) = 1

theorem isMaslovFamily_maslov : IsMaslovFamily fun _ α => maslov α.1 where
  homotopy _ _ α β := maslov_eq_iff_homotopicRel α.2 β.2
  mul _ _ α β := maslov_mul α.1 β.1
  normalization m := maslov_normalization (stdSplit 1 m) (cdim_stdCS 1)

/-- An additive integer function takes the value `k` on `g ^ k` if it is `1` on `g`. -/
theorem zpow_index {G : Type*} [Group G] (μ : G → ℤ) (hμ : ∀ a b, μ (a * b) = μ a + μ b) {g : G} (hg : μ g = 1)
    (k : ℤ) : μ (g ^ k) = k := by
  let f : G →* Multiplicative ℤ := MonoidHom.mk' (fun a => Multiplicative.ofAdd (μ a)) fun a b => by rw [hμ]; rfl
  have h2 := congrArg Multiplicative.toAdd (map_zpow f g k)
  change μ (g ^ k) = Multiplicative.toAdd (Multiplicative.ofAdd (μ g) ^ k) at h2
  rw [h2, hg, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one]

theorem IsMaslovFamily.eq_maslov {μ : ∀ n, basedLoops (stdCS n) → ℤ} (h : IsMaslovFamily μ) {n : ℕ} (hn : 1 ≤ n)
    (α : basedLoops (stdCS n)) : μ n α = maslov α.1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
  have hf : ∀ k : ℤ, μ (1 + m) (genLoop m ^ k) = k := zpow_index (μ (1 + m)) (h.mul _ hn) (h.normalization m)
  have hg : ∀ k : ℤ, maslov (genLoop m ^ k).1 = k :=
    zpow_index (fun α : basedLoops (stdCS (1 + m)) => maslov α.1) (isMaslovFamily_maslov.mul _ hn)
      (isMaslovFamily_maslov.normalization m)
  have h1 : α.1.HomotopicRel (genLoop m ^ maslov α.1).1 {0} :=
    (maslov_eq_iff_homotopicRel α.2 (genLoop m ^ maslov α.1).2).2 (hg _).symm
  rw [(h.homotopy _ hn _ _).1 h1, hf]

/-- **Theorem 18.22**: there is a family with the properties (1)–(3), and any two agree on `G(n)`, `n ≥ 1`. -/
theorem theorem_18_22 : (∃ μ, IsMaslovFamily μ) ∧ ∀ μ μ', IsMaslovFamily μ → IsMaslovFamily μ' →
    ∀ n, 1 ≤ n → ∀ α : basedLoops (stdCS n), μ n α = μ' n α :=
  ⟨⟨_, isMaslovFamily_maslov⟩, fun _ _ h h' _ hn α => (h.eq_maslov hn α).trans (h'.eq_maslov hn α).symm⟩

end SFT
