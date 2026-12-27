import SFT.Building.IndexGlobalMap
import SFT.Building.IndexNormalFrame
import SFT.Index.OrbitIndexExample

/-!
# Chern numbers in twisted frames, and an example with `c₁ ≠ 0`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3. The number `c₁` depends on the frames at the punctures.

* `chern_change`: for two systems of frames at the punctures, `Σ_x μ(Φ_{S_x - ε}) + 2 c₁` is the same.
* `exists_twisted_frames`: for the trivial bundle and smooth loops `β_x` in the unitary groups there are frames `𝓕` at the punctures, which are the constant frames turned by `β_x`; every global frame
  has `c₁ = Σ_x μ_M(β_x)`.
* `rotU J l`: the loop `t ↦ e^{2πilt}`.
* **`exists_chern_eq`**: over the sphere with two punctures the trivial line bundle has, for every integer `l`, frames at the punctures with `c₁ = l`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (SmLoop)
open SFT.Node (eq_zero_of_mem_specSet)

noncomputable section

namespace SFT

local notation "S¹" => AddCircle (1 : ℝ)

/-! ## 1. The change of the frames at the punctures -/

namespace EndSystem.EndBundle

section Change

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}

/-- **The indices of the ends and `2 c₁` change together.** -/
theorem chern_change [Nonempty X.S] [Fintype W.Γ] (hB : B.IsMatched) (hA : B.IsZeroOrder A) {𝓕 𝓕' : B.PunctureFrames A} (𝒢 : GlobalFrame F₀ 𝓕) (𝒢' : GlobalFrame F₀ 𝓕')
    {ε : ℝ} (hε : 0 < ε) (hε' : ∀ x ∈ W.Γ, ε < W.w 1 x) :
    ∑ x, czE (𝓕.Φ x).J₀ (𝓕.Φ x).loop ε + 2 * 𝒢.chern = ∑ x, czE (𝓕'.Φ x).J₀ (𝓕'.Φ x).loop ε + 2 * 𝒢'.chern := by
  obtain ⟨D, hD⟩ := exists_crOp hB hA (ℓ := 2) le_rfl
  have h1 := (𝒢.index_formula hB hA 0 hD hε hε').2
  have h2 := (𝒢'.index_formula hB hA 0 hD hε hε').2
  linarith

end Change

/-! ## 2. Twisted frames of the trivial bundle -/

section Twist

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (T : TrivEnds W F)
  {β : ∀ x, UnitaryLoop (T.J x)} (hβ : ∀ x, (β x).IsSmooth)

/-- **The constant frame, turned by `β_x`**, as an asymptotic form of `∂̄`. -/
def TrivEnds.twForm (x : W.Γ) : (triv W F).AsymForm (T.V x) 0 x.1 where
  φ := T.φ x
  hφ := T.hφ x
  J₀ := T.J x
  S := ((Mdl.zeroLoop (T.V x)).twist (hβ x)).1
  symm := ((Mdl.zeroLoop (T.V x)).twist (hβ x)).2.1
  smooth_S := ((Mdl.zeroLoop (T.V x)).twist (hβ x)).2.2
  gap m μ hμ h := by
    rw [SmLoop.spec_twist] at hμ
    exact h.2.ne (eq_zero_of_mem_specSet hμ (by rw [abs_of_neg h.2]; linarith [h.1, W.lt m x.1]))
  G t := (T.e x : T.V x →L[ℝ] F) ∘L (β x).U (t : S¹)
  L t := (β x).inv.U (t : S¹) ∘L ((T.e x).symm : F →L[ℝ] T.V x)
  a _ := 0
  smooth_G := contDiff_const.clm_comp (hβ x)
  smooth_L := (hβ x).inv.clm_comp contDiff_const
  smooth_a := contDiff_const
  per_G t := by rw [AddCircle.coe_add_period]
  per_L t := by rw [AddCircle.coe_add_period]
  per_a _ := rfl
  inv t v := by
    change (β x).inv.U _ ((T.e x).symm (T.e x ((β x).U _ v))) = v
    rw [(T.e x).symm_apply_apply, (β x).inv_apply]
  lim_P k m := (end_zero (W.w_pos m x.1).le).congr (s₁ := 0) fun p _ => (sub_eq_zero.2 (ContinuousLinearMap.ext fun v => by
    change v = T.e x ((β x).U _ ((β x).inv.U _ ((T.e x).symm v)))
    rw [(β x).apply_inv, (T.e x).apply_symm_apply])).symm
  lim_K k m := (end_zero (W.w_pos m x.1).le).congr (s₁ := 0) fun p _ => (sub_eq_zero.2 (ContinuousLinearMap.ext fun v => by
    change Complex.I • v = T.e x ((β x).U _ ((T.J x).J ((β x).inv.U _ ((T.e x).symm v))))
    rw [(β x).complex, (β x).apply_inv, T.cplx, (T.e x).apply_symm_apply])).symm
  lim_A k m := (end_zero (W.w_pos m x.1).le).congr (s₁ := 0) fun p _ => by ext v; simp
  eq_S t v := by
    have h1 : deriv (fun t : ℝ => (T.e x : T.V x →L[ℝ] F) ∘L (β x).U (t : S¹)) t = (T.e x : T.V x →L[ℝ] F) ∘L (β x).der t := by
      exact (((ContinuousLinearMap.compL ℝ (T.V x) (T.V x) F (T.e x : T.V x →L[ℝ] F)).hasFDerivAt.comp_hasDerivAt t ((hβ x).hasDerivAt t))).deriv
    rw [h1, SmLoop.twist_coe]
    change (T.J x).J ((β x).inv.U _ ((T.e x).symm (T.e x ((β x).der t v)))) + (2 : ℝ) • ((β x).inv.U _ ((T.e x).symm ((0 : F →L[ℝ] F) _))) = (β x).inv.U _ ((0 : T.V x →L[ℝ] T.V x) _ + (T.J x).J ((β x).der t v))
    rw [(T.e x).symm_apply_apply, zero_apply, zero_apply, map_zero, map_zero, smul_zero, add_zero, zero_add, (β x).inv.complex]

include hβ in
/-- **Turned frames of the trivial bundle**: `c₁ = Σ_x μ_M(β_x)`. -/
theorem exists_twisted_frames [Nonempty X.S] [Fintype W.Γ] (hc : ∀ z : X.S, ∃ x ∈ W.Γ, z ∈ connectedComponent x) :
    ∃ 𝓕 : (triv W F).PunctureFrames 0, Nonempty (GlobalFrame F 𝓕) ∧ ∀ 𝒢 : GlobalFrame F 𝓕, 𝒢.chern = ∑ x, maslov (spLoop (β x)) := by
  have hA := isZeroOrder_zero (triv W F)
  choose Φ h1 h2 h3 h4 using fun x : W.Γ => (T.twForm hβ x).exists_frame hA (Or.inl x.2)
  let 𝓕 : (triv W F).PunctureFrames 0 := ⟨T.V, Φ, h1, h2⟩
  have hV : Global.Values F (triv W F) := by
    refine ⟨fun x _ => ⟨fun v => ?_, ?_⟩, fun x _ _ => ?_, fun _ _ _ => rfl⟩
    · change Complex.I • Complex.I • Complex.I • v = -(Complex.I • v)
      rw [smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul]
    · rw [← finrank_real_of_complex, LinearMap.range_eq_top.2, finrank_top]
      intro v
      refine ⟨-(Complex.I • v), ?_⟩
      change Complex.I • -(Complex.I • v) = v
      rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
      exact ⟨φ, hφ, fun k m _ => .const (W.w_pos m x).le _⟩
  refine ⟨𝓕, hV.exists_globalFrame 𝓕 hc, fun 𝒢 => ?_⟩
  obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x : W.Γ, ε < W.w 1 x := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : W.Γ, ε < W.w 1 x := Filter.eventually_all.2 fun x => nhdsWithin_le_nhds (gt_mem_nhds (W.w_pos 1 x))
    obtain ⟨ε, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, h2⟩
  have k1 := chern_change (isMatched_triv W F) hA 𝒢 T.globalFrame hε fun x hx => hε' ⟨x, hx⟩
  have k2 : ∀ x : W.Γ, czE (𝓕.Φ x).J₀ (𝓕.Φ x).loop ε = czE (T.frames.Φ x).J₀ (T.frames.Φ x).loop ε - 2 * maslov (spLoop (β x)) := fun x => by
    have e1 : (𝓕.Φ x).loop = (Mdl.zeroLoop (T.V x)).twist (hβ x) := Subtype.ext (h4 x)
    have e2 : (𝓕.Φ x).J₀ = T.J x := h3 x
    rw [e1, e2]
    exact czE_twist _ (hβ x) (SmLoop.nd_shift.2 fun h => (T.frames.Φ x).gap 1 _ h ⟨neg_lt_neg (hε' x), neg_lt_zero.2 hε⟩)
  rw [Finset.sum_congr rfl fun x _ => k2 x, Finset.sum_sub_distrib, ← Finset.mul_sum, T.chern_globalFrame] at k1
  linarith

end Twist

end EndSystem.EndBundle

/-! ## 3. The loops `e^{2πilt}` -/

section Rot

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (J : ComplexStr V) (l : ℤ)

/-- `t ↦ e^{2πilt}`. -/
def rotU : UnitaryLoop J where
  U := ⟨fun x => (rotLoopPow J l x : V →L[ℝ] V), continuous_subtype_val.comp (rotLoopPow J l).continuous⟩
  complex x v := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    change (rotLoopPow J l (t : S¹) : V →L[ℝ] V) _ = J.J ((rotLoopPow J l (t : S¹) : V →L[ℝ] V) v)
    rw [rotLoopPow_coe, Sp.coe_rot]
    change Real.cos _ • J.J v + Real.sin _ • J.J (J.J v) = J.J (Real.cos _ • v + Real.sin _ • J.J v)
    rw [map_add, map_smul, map_smul]
  isom x u v := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    change ⟪(rotLoopPow J l (t : S¹) : V →L[ℝ] V) u, (rotLoopPow J l (t : S¹) : V →L[ℝ] V) v⟫ = _
    rw [rotLoopPow_coe, Sp.coe_rot]
    change ⟪Real.cos _ • u + Real.sin _ • J.J u, Real.cos _ • v + Real.sin _ • J.J v⟫ = _
    have h1 : ⟪J.J u, J.J v⟫ = ⟪u, v⟫ := by rw [J.skew, J.sq, inner_neg_right, neg_neg]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, h1, J.skew]
    simp only [conj_trivial]
    linear_combination ⟪u, v⟫ * Real.sin_sq_add_cos_sq (2 * Real.pi * (l * t))

lemma isSmooth_rotU : (rotU J l).IsSmooth := by
  have h : (fun t : ℝ => (rotU J l).U (t : S¹)) = fun t => Real.cos (2 * Real.pi * (l * t)) • (1 : V →L[ℝ] V) + Real.sin (2 * Real.pi * (l * t)) • J.J := funext fun t => by
    change (rotLoopPow J l (t : S¹) : V →L[ℝ] V) = _
    rw [rotLoopPow_coe, Sp.coe_rot]
  rw [UnitaryLoop.IsSmooth, h]
  have h1 : ContDiff ℝ ∞ fun t : ℝ => 2 * Real.pi * (l * t) := contDiff_const.mul (contDiff_const.mul contDiff_id)
  exact ((Real.contDiff_cos.comp h1).smul contDiff_const).add ((Real.contDiff_sin.comp h1).smul contDiff_const)

lemma maslov_rotU : maslov (spLoop (rotU J l)) = l * J.cdim := by
  rw [← maslov_rotLoopPow]
  exact congrArg _ (ContinuousMap.ext fun t => Subtype.ext rfl)

end Rot

/-! ## 4. The sphere with two punctures -/

section Sphere

open CylEnd EndSystem.EndBundle

variable {a b : ℕ → ℝ} (w : Weights a b)

/-- Every point of the sphere is in the component of the puncture `0`. -/
lemma sph_component (z : CylEnd.Sp.S) : ∃ x ∈ (sphEnd w).Γ, z ∈ connectedComponent x := by
  refine ⟨p0, Or.inl rfl, ?_⟩
  obtain ⟨⟨⟩, q⟩ := z
  rw [p0, component_sp]
  exact ⟨q, rfl⟩

/-- The constant frames of the trivial line bundle. -/
def sphTriv : TrivEnds (sphEnd w) (CxE 1) where
  V _ := CxE 1
  φ x := (CylEnd.Sp.exists_isHolChart x.1).choose
  hφ x := (CylEnd.Sp.exists_isHolChart x.1).choose_spec
  J _ := cxE 1
  e _ := .refl ℝ _
  cplx _ _ := rfl

/-- **Frames at the punctures with a given Chern number.** Over the sphere with two punctures the trivial line bundle has, for every `l`, frames `𝓕` at the punctures such that `c₁ = l` for every global
frame; there are global frames. For `l ≠ 0` no global frame is asymptotic to these frames with loops of total Maslov index `0`. -/
theorem exists_chern_eq [Fintype (sphEnd w).Γ] (l : ℤ) :
    ∃ 𝓕 : (triv (sphEnd w) (CxE 1)).PunctureFrames 0, Nonempty (GlobalFrame (CxE 1) 𝓕) ∧ ∀ 𝒢 : GlobalFrame (CxE 1) 𝓕, 𝒢.chern = l := by
  classical
  have : Nonempty CylEnd.Sp.S := ⟨p0⟩
  let β : ∀ x : (sphEnd w).Γ, UnitaryLoop ((sphTriv w).J x) := fun x => rotU (cxE 1) (if x.1 = p0 then l else 0)
  obtain ⟨𝓕, h1, h2⟩ := exists_twisted_frames (sphTriv w) (β := β) (fun x => isSmooth_rotU _ _) (sph_component w)
  refine ⟨𝓕, h1, fun 𝒢 => (h2 𝒢).trans ?_⟩
  have hd : (cxE 1).cdim = 1 := by
    have h1 : finrank ℝ (CxE 1) = 2 := by rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    have h2 := (cxE 1).finrank_eq
    omega
  have h3 : ∀ x : (sphEnd w).Γ, maslov (spLoop (β x)) = if x.1 = p0 then l else 0 := fun x => by
    refine (maslov_rotU (cxE 1) _).trans ?_
    rw [hd, Nat.cast_one, mul_one]
  rw [Finset.sum_congr rfl fun x _ => h3 x, Finset.sum_eq_single ⟨p0, Or.inl rfl⟩ (fun x _ hx => if_neg fun h => hx (Subtype.ext h)) fun h => absurd (Finset.mem_univ _) h]
  exact if_pos rfl

end Sphere

end SFT
