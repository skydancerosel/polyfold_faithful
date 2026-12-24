import SFT.Fredholm.TwistedEnd
import SFT.Fredholm.FrozenOperator
import SFT.Fredholm.EndLimit

/-!
# The linearized operator over an orbit cylinder, in a twisted frame

`P = ([γ], T, k)` is a periodic orbit with special coordinates `φ`, `c` a map `Φ` to `ℝ^ι`, `𝐉` a smooth extension of `J̃`
(Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §18.3; Notes II, 3.7).

* `exists_leftInv`: injective linear maps `A` have left inverses which depend smoothly on `A`.
* `OrbitChart.frameT`: the frame `t ↦ c.frame(kt + θ) ∘ (1 ⊕ β(t))`, `β` a smooth unitary loop.
* **`frameT_end`**: `𝐉 ∂_t G v + (D𝐉 G v) ∂_t γ̂ = G (0 ⊕ S^β) v`, `S^β = twOrbit`: in the frame `G` the operator over the orbit cylinder is
  `∂_s + (i ⊕ J₀) ∂_t + (0 ⊕ S^β)`.  For `β = 1` this is `SFT.Fredholm.intertwines_orbit`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module MeasureTheory
open scoped Manifold RealInnerProductSpace ContDiff
open Polyfold.CylinderSobolev GWMemoir.Neck SFT.Orbit SFT.Filler

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

/-! ### Left inverses -/

/-- **Smooth left inverses** on an open set which contains all injective maps. -/
theorem exists_leftInv (V W : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : ∃ (U : Set (V →L[ℝ] W)) (𝓛 : (V →L[ℝ] W) → W →L[ℝ] V), IsOpen U ∧ (∀ A : V →L[ℝ] W, Injective A → A ∈ U) ∧ ContDiffOn ℝ ∞ 𝓛 U ∧
      ∀ A ∈ U, ∀ v, 𝓛 A (A v) = v := by
  let b := stdOrthonormalBasis ℝ V
  let e : W ≃L[ℝ] (Fin (finrank ℝ W) → ℝ) := (finBasis ℝ W).equivFun.toContinuousLinearEquiv
  let r : Fin (finrank ℝ W) → (V →L[ℝ] W) → V := fun i A => ∑ j, e (A (b j)) i • b j
  have hr : ∀ i, ContDiff ℝ ∞ (r i) := fun i => ContDiff.sum fun j _ =>
    ((contDiff_apply ℝ ℝ i).comp (e.contDiff.comp (contDiff_id.clm_apply contDiff_const))).smul contDiff_const
  have hr1 : ∀ i A v, ⟪r i A, v⟫ = e (A v) i := fun i A v => by
    simp only [r, sum_inner, real_inner_smul_left]
    conv_rhs => rw [← b.sum_repr v, map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, b.repr_apply_apply]
  let C : (V →L[ℝ] W) → V →L[ℝ] V := fun A => ∑ i, (innerSL ℝ (r i A)).smulRight (r i A)
  have hC1 : ∀ A v, C A v = ∑ i, e (A v) i • r i A := fun A v => by
    simp only [C, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hr1]
  have hC : ContDiff ℝ ∞ C := ContDiff.sum fun i _ => ((innerSL ℝ).contDiff.comp (hr i)).smulRight (hr i)
  refine ⟨{A | IsUnit (C A)}, fun A => ∑ i, ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (finrank ℝ W) => ℝ) i).comp (e : W →L[ℝ] _)).smulRight
    (Ring.inverse (C A) (r i A)), Units.isOpen.preimage hC.continuous, fun A hA => ?_, ?_, fun A hA v => ?_⟩
  · have hinj : Injective (C A) := (injective_iff_map_eq_zero _).2 fun v hv => by
      have h1 : ⟪C A v, v⟫ = ∑ i, e (A v) i * e (A v) i := by
        rw [hC1, sum_inner]; exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, hr1]
      rw [hv, inner_zero_left] at h1
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (e (A v) i)).1 h1.symm
      refine hA (e.injective ?_)
      rw [map_zero, map_zero]; exact funext fun i => mul_self_eq_zero.1 (h2 i (Finset.mem_univ i))
    let Ce : V ≃L[ℝ] V := (LinearEquiv.ofInjectiveEndo (C A : V →ₗ[ℝ] V) hinj).toContinuousLinearEquiv
    exact ⟨ContinuousLinearEquiv.toUnit Ce, rfl⟩
  · refine ContDiffOn.sum fun i _ => contDiffOn_const.smulRight (ContDiffOn.clm_apply (fun A hA => ?_) (hr i).contDiffOn)
    obtain ⟨u, hu⟩ := (hA : IsUnit (C A))
    have h1 := contDiffAt_ringInverse (n := ∞) ℝ u
    rw [hu] at h1
    exact (h1.comp A hC.contDiffAt).contDiffWithinAt
  · have h1 : Ring.inverse (C A) (C A v) = v := by
      have := congrArg (fun L : V →L[ℝ] V => L v) (Ring.inverse_mul_cancel (C A) hA)
      exact this
    refine Eq.trans ?_ h1
    rw [hC1, map_sum]
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, map_smul]; rfl

/-! ### The frame over the orbit -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P : PeriodicOrbit E Q}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : ComplexStr F} {φ : SpecialCoord J J₀}
  {ι : Type} [Fintype ι] [DecidableEq ι]

section FrameT

variable (c : OrbitChart E φ.loop ι) (P) (θ : ℝ) (β : UnitaryLoop J₀)

/-- `1 ⊕ β(t)` on `ℂ ⊕ F`. -/
def twMap (t : ℝ) : SumV F →L[ℝ] SumV F := sumMap (ContinuousLinearMap.id ℝ ℂ) (β.U (t : S¹))

theorem sumE_twMap (t : ℝ) (v : SumV F) : sumE F (twMap β t v) = ((sumE F v).1, β.U (t : S¹) (sumE F v).2) := sumE_sumMap _ _ _

theorem hasDerivAt_twMap {β : UnitaryLoop J₀} (h : β.IsSmooth) (t : ℝ) (v : SumV F) :
    HasDerivAt (fun t => twMap β t v) ((sumE F).symm (0, β.der t (sumE F v).2)) t := by
  have h1 := (hasDerivAt_const t (sumE F v).1).prodMk ((h.hasDerivAt t).clm_apply (hasDerivAt_const t (sumE F v).2))
  have h2 := ((sumE F).symm : ℂ × F →L[ℝ] SumV F).hasFDerivAt.comp_hasDerivAt t h1
  refine h2.congr_deriv ?_
  simp

theorem contDiff_sumMap : ContDiff ℝ ∞ fun B : F →L[ℝ] F => sumMap (ContinuousLinearMap.id ℝ ℂ) B :=
  contDiff_const.clm_comp ((ContDiff.comp (ContinuousLinearMap.prodMapL ℝ ℂ ℂ F F).contDiff (contDiff_const.prodMk contDiff_id)).clm_comp contDiff_const)

theorem contDiff_twMap {β : UnitaryLoop J₀} (h : β.IsSmooth) : ContDiff ℝ ∞ (twMap β) := contDiff_sumMap.comp h

/-- **The frame at the end**: `c.frame(kt + θ) ∘ (1 ⊕ β(t))`. -/
def OrbitChart.frameT (t : ℝ) : SumV F →L[ℝ] Tgt ι := (c.frame P.minPeriod (P.k * t + θ)).comp (twMap β t)

variable {β} {P}

theorem OrbitChart.contDiff_frameT (h : β.IsSmooth) : ContDiff ℝ ∞ (c.frameT P θ β) :=
  ((c.contDiff_frame _).comp ((contDiff_const.mul contDiff_id).add contDiff_const)).clm_comp (contDiff_twMap h)

theorem OrbitChart.injective_frameT (t : ℝ) : Injective (c.frameT P θ β t) := (c.injective_frame P.minPeriod_pos.ne' _).comp fun v w h => by
  have h1 : sumE F (twMap β t v) = sumE F (twMap β t w) := congrArg (sumE F) h
  rw [sumE_twMap, sumE_twMap] at h1
  exact sumV_ext (Prod.ext_iff.1 h1).1 (β.injective _ (Prod.ext_iff.1 h1).2)

variable {θ} in
/-- **The operator over the orbit cylinder in the frame.** -/
theorem frameT_end (hP : IsReebOrbit H P) (hφ : φ.IsFor P) {A : (ι → ℝ) → Tgt ι →L[ℝ] Tgt ι} (hA : ContDiff ℝ ∞ A) (hc : c.Extends J A) (h : β.IsSmooth)
    (hsm : ContDiff ℝ ∞ fun t : ℝ => c.Φ (φ.loop (t : S¹))) (t : ℝ) (v : SumV F) :
    A (c.Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))) (deriv (c.frameT P θ β) t v) +
      fderiv ℝ A (c.Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))) (c.frameT P θ β t v).2 (0, deriv (fun t : ℝ => c.Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))) t) =
      c.frameT P θ β t (sumS (twOrbit hP hφ θ h).1 (t : S¹) v) := by
  have hk := P.k_pos.ne'
  have hγ := hφ.solves hP
  have hτ := P.minPeriod_pos.ne'
  let D : CRData ℝ ι :=
    { J := fun x => A x.2
      q := fun x => c.Φ (φ.loop ((P.k * x.2 + θ : ℝ) : S¹))
      smooth_J := hA.comp contDiff_snd
      smooth_q := hsm.comp ((contDiff_const.mul contDiff_snd).add contDiff_const)
      periodic := fun p t => by
        have : ((P.k * (t + 1) + θ : ℝ) : S¹) = ((P.k * t + θ : ℝ) : S¹) := by
          have h0 : ((P.k : ℝ) : S¹) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨P.k, by simp⟩
          rw [show P.k * (t + 1) + θ = (P.k * t + θ) + P.k by ring, AddCircle.coe_add, h0, add_zero]
        simp only [this] }
  have hD : c.IsFrozenAt J P.k D 0 θ := ⟨hc, fun t => rfl⟩
  obtain ⟨G, hG⟩ := exists_frame (c.contDiff_frameK P) (c.frameK_add_one P) (c.injective_frameK P)
  have hI := intertwines_orbit hP hφ hG hD
  have hu : P.k * (t + θ / P.k) = P.k * t + θ := by rw [mul_add, mul_div_cancel₀ _ hk]
  -- the derivative of the frame
  have hf : ∀ s : ℝ, c.frame P.minPeriod (P.k * s + θ) = (vecE ι : (Option ι → ℝ) →L[ℝ] Tgt ι).comp (c.frameK P (s + θ / P.k)) := fun s =>
    ContinuousLinearMap.ext fun w => by
      change _ = vecE ι (c.frameK P (s + θ / P.k) w)
      rw [c.vecE_frameK, mul_add, mul_div_cancel₀ _ hk]
  have h1 : HasDerivAt (fun s => c.frame P.minPeriod (P.k * s + θ)) ((vecE ι : (Option ι → ℝ) →L[ℝ] Tgt ι).comp (deriv (c.frameK P) (t + θ / P.k))) t := by
    have h2 : HasDerivAt (fun s => c.frameK P (s + θ / P.k)) (deriv (c.frameK P) (t + θ / P.k)) t :=
      HasDerivAt.comp_add_const t (θ / P.k) (((c.contDiff_frameK P).differentiable (by simp) (t + θ / P.k)).hasDerivAt)
    have h3 := (hasDerivAt_const t (vecE ι : (Option ι → ℝ) →L[ℝ] Tgt ι)).clm_comp h2
    simp only [ContinuousLinearMap.zero_comp, zero_add] at h3
    exact h3.congr_of_eventuallyEq (Eventually.of_forall hf)
  have h4 : deriv (c.frameT P θ β) t v = vecE ι (deriv (c.frameK P) (t + θ / P.k) (twMap β t v)) +
      c.frame P.minPeriod (P.k * t + θ) ((sumE F).symm (0, β.der t (sumE F v).2)) := by
    have h5 := h1.clm_apply (hasDerivAt_twMap h t v)
    have h6 := (((c.contDiff_frameT (P := P) θ h).differentiable (by simp) t).hasDerivAt).clm_apply (hasDerivAt_const t v)
    simp only [map_zero, add_zero] at h6
    exact h6.unique h5
  have h7 := hI.S_eq t (twMap β t v)
  rw [hG, app_crMatJ, app_crMatS, ← map_add] at h7
  have h8 := congrArg (vecE ι) h7
  rw [ContinuousLinearEquiv.apply_symm_apply, c.vecE_frameK, c.vecE_frameK, hu, CRData.zeroOrd_apply] at h8
  have hdJ : ∀ w, fderiv ℝ D.J (0, D.q (0, t)) (0, w) = fderiv ℝ A (D.q (0, t)) w := fun w => by
    have h9 : HasFDerivAt D.J ((fderiv ℝ A (D.q (0, t))).comp (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))) (0, D.q (0, t)) :=
      ((hA.differentiable (by simp) _).hasFDerivAt).comp (f := Prod.snd) (0, D.q (0, t)) hasFDerivAt_snd
    rw [h9.fderiv]; rfl
  have hqt : D.qt (0, t) = deriv (fun t : ℝ => c.Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))) t := (D.hasDerivAt_q 0 t).deriv.symm
  rw [hdJ, hqt] at h8
  have h10 := hc.frame hγ hτ (P.k * t + θ) ((sumE F).symm (0, β.der t (sumE F v).2))
  rw [h4, map_add, h10]
  have h11 : c.frameT P θ β t v = c.frame P.minPeriod (P.k * t + θ) (twMap β t v) := rfl
  have h12 : c.frameT P θ β t (sumS (twOrbit hP hφ θ h).1 (t : S¹) v) = c.frame P.minPeriod (P.k * t + θ) (asymS φ P ((t + θ / P.k : ℝ) : S¹) (twMap β t v)) +
      c.frame P.minPeriod (P.k * t + θ) ((sumCS J₀).J ((sumE F).symm (0, β.der t (sumE F v).2))) := by
    rw [← map_add]
    refine congrArg (c.frame P.minPeriod (P.k * t + θ)) ((sumE F).injective ?_)
    have e1 : sumE F ((sumCS J₀).J ((sumE F).symm (0, β.der t (sumE F v).2))) = (0, J₀.J (β.der t (sumE F v).2)) := by
      refine (sumE_sumMap _ _ _).trans ?_
      rw [ContinuousLinearEquiv.apply_symm_apply, map_zero]
    have e2 : sumE F (asymS φ P ((t + θ / P.k : ℝ) : S¹) (twMap β t v)) = (0, skewLoop J₀ (asymLoop φ P) ((t + θ / P.k : ℝ) : S¹) (β.U (t : S¹) (sumE F v).2)) := by
      rw [asymS, sumE_sumS, sumE_twMap]
    have e3 : sumE F (twMap β t (sumS (twOrbit hP hφ θ h).1 (t : S¹) v)) = (0, β.U (t : S¹) ((twOrbit hP hφ θ h).1 (t : S¹) (sumE F v).2)) := by
      rw [sumE_twMap, sumE_sumS]
    refine e3.trans (Eq.trans ?_ (map_add (sumE F) _ _).symm)
    rw [e2, e1]
    refine Prod.ext (by simp) ?_
    rw [twOrbit, SmLoop.twist_coe, β.apply_inv]; rfl
  rw [h11, h12, ← h8]
  change A (D.q (0, t)) _ + _ + _ = A (D.q (0, t)) _ + _ + _
  abel

end FrameT

end SFT.Fredholm
