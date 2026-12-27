import SFT.Orientation.PathGlue
import SFT.Orientation.FlatMap
import SFT.Orientation.SurfaceCompare

/-!
# Maps of bundles which are only real linear

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.

The derivative of the transition between two charts of maps is, on the sections, the multiplication by an isomorphism `g` of the bundles `u^* T(ℝ × Q)` which is only real linear; on the forms of type `(0,1)` it is a complex linear map `γ`. If `S` is the operator over the second chart, the operator over the first one is `γ⁻¹ S g`.
Its symbol belongs to the complex structure `g⁻¹ J' g`; so for `g J ≠ J' g` its difference from an operator `∂̄ + A` is of first order, and not compact. A path of operators takes the place of the compact perturbation.

* `exists_segE`: the segment from an isomorphism to an operator which is near to it consists of isomorphisms.
* `PathNear.ofMaps`: a continuous path of pairs `(A_t, Γ_t)` whose first member takes `T` to `S` up to a compact operator. **`PathNear.map_ofMaps`**: the map of the orientations along this path is the one of the first pair.
* **`exists_pathNear_of_norm_lt`**: this for the segment from `A₁` to an operator `A₀` near to it, with a bound for the path.
* `glue_eq_of_cplx`: if a pair `(A, Γ)` takes `T` to `S` up to a compact operator, and `T`, `S` commute with complex structures up to compact operators, then `(A, Γ)` may be replaced by its complex linear part.
* `RealMap`: real linear maps `g` of bundles over a surface with ends; `RealMap.exists_inv`: maps near `1` in the fibres have an inverse of the same kind.
* **`RealMap.exists_pathNear`**, **`RealMap.exists_isSurfOr`**: if `g` is uniformly near a complex linear isomorphism `γ` in the fibres, and `γ` tends to constants at the punctures, then `(g, γ)` takes the orientation of `∂̄ + A` to the one of `∂̄ + A'`, along a path of operators, without a sign.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

/-! ## 1. Paths of isomorphisms over a fixed operator -/

section Abstract

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- **The segment from an isomorphism `A₁` to an operator `A₀` which is near to it** consists of isomorphisms. -/
theorem exists_segE (A₁ : E ≃L[ℝ] G) (A₀ : E →L[ℝ] G) (h : ‖A₀ - A₁‖ * ‖(A₁.symm : G →L[ℝ] E)‖ < 1) :
    ∃ A : I → E ≃L[ℝ] G, (∀ t v, A t v = A₁ v + (t : ℝ) • (A₀ - (A₁ : E →L[ℝ] G)) v) ∧ (∀ v, A 0 v = A₁ v) ∧ ∀ v, A 1 v = A₀ v := by
  have key : ∀ t : I, ∃ B : E ≃L[ℝ] G, ∀ v, B v = A₁ v + (t : ℝ) • (A₀ - (A₁ : E →L[ℝ] G)) v := fun t => by
    let K : E →L[ℝ] E := (A₁.symm : G →L[ℝ] E) ∘L ((t : ℝ) • (A₀ - (A₁ : E →L[ℝ] G)))
    have hK : ‖-K‖ < 1 := by
      rw [norm_neg]
      refine lt_of_le_of_lt ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) h
      rw [norm_smul, Real.norm_of_nonneg t.2.1, mul_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) t.2.2) (norm_nonneg _)
    refine ⟨(ContinuousLinearEquiv.unitsEquiv ℝ E (Units.oneSub (-K) hK)).trans A₁, fun v => ?_⟩
    change A₁ (((1 : E →L[ℝ] E) - -K) v) = _
    rw [sub_neg_eq_add]
    change A₁ (v + A₁.symm ((t : ℝ) • (A₀ - (A₁ : E →L[ℝ] G)) v)) = _
    rw [map_add, A₁.apply_symm_apply]
  choose A hA using key
  refine ⟨A, hA, fun v => ?_, fun v => ?_⟩
  · rw [hA]; change _ + (0 : ℝ) • _ = _; rw [zero_smul, add_zero]
  · rw [hA]; change _ + (1 : ℝ) • (A₀ v - A₁ v) = _; rw [one_smul, add_sub_cancel]

theorem continuous_segE {A₁ A₀ : E →L[ℝ] G} {A : I → E ≃L[ℝ] G} (hA : ∀ t v, A t v = A₁ v + (t : ℝ) • (A₀ - A₁) v) : Continuous fun t => (A t : E →L[ℝ] G) := by
  have e : (fun t => (A t : E →L[ℝ] G)) = fun t : I => A₁ + (t : ℝ) • (A₀ - A₁) := funext fun t => ContinuousLinearMap.ext fun v => hA t v
  rw [e]; fun_prop

/-! ### A path of pairs of isomorphisms over a fixed operator -/

namespace PathNear

variable {T : FredholmOp E F} {S : FredholmOp G H}

/-- **A path of pairs `(A_t, Γ_t)`**, continuous in the norm, whose first member takes `T` to `S` up to a compact operator: `(A₁, Γ₁)` takes `T` to `S` along the path of operators `Γ_t⁻¹ S A_t`. -/
def ofMaps (A : I → E ≃L[ℝ] G) (Γ : I → F ≃L[ℝ] H) (hA : Continuous fun t => (A t : E →L[ℝ] G)) (hΓ : Continuous fun t => (Γ t : F →L[ℝ] H)) (h : Near (A 0) (Γ 0) T S) : PathNear (A 1) (Γ 1) T S where
  path := ⟨fun t => conjOp (A t).symm (Γ t).symm S, continuous_conjOp_family (T := fun _ : I => S) continuous_const (A := fun t => (A t).symm) (Γ := fun t => (Γ t).symm) (continuous_symm hA) (continuous_symm hΓ)⟩
  start := (show Cpt (conjOp (A 0).symm (Γ 0).symm S) T from h.symm).symm
  stop := near_of_eq fun v => by
    have h1 := conjOp_spec (A 1).symm (Γ 1).symm S (A 1 v)
    rw [(A 1).symm_apply_apply] at h1
    exact ((Γ 1).apply_symm_apply _).symm.trans (congrArg (Γ 1) h1.symm)

/-- The operators of the path: `Γ_t (T_t v) = S (A_t v)`. -/
theorem ofMaps_spec (A : I → E ≃L[ℝ] G) (Γ : I → F ≃L[ℝ] H) (hA hΓ) (h : Near (A 0) (Γ 0) T S) (t : I) (v : E) : Γ t (((ofMaps A Γ hA hΓ h).path t).1 v) = S.1 (A t v) := by
  have h1 := conjOp_spec (A t).symm (Γ t).symm S (A t v)
  rw [(A t).symm_apply_apply] at h1
  exact (congrArg (Γ t) h1).trans ((Γ t).apply_symm_apply _)

/-- **The map of the orientations along such a path is the one of the first pair**: there is no sign. -/
theorem map_ofMaps (A : I → E ≃L[ℝ] G) (Γ : I → F ≃L[ℝ] H) (hA hΓ) (h : Near (A 0) (Γ 0) T S) (r : Or T) : (ofMaps A Γ hA hΓ h).map r = glue h r := by
  have k : ∀ t, Near (A t).symm (Γ t).symm S ((ofMaps A Γ hA hΓ h).path t) := fun t => Cpt.refl _
  have ho : IsOrn (ofMaps A Γ hA hΓ h).path fun t => glue (k t) (glue h r) :=
    IsOrn.glue (T := fun _ : I => S) continuous_const (ofMaps A Γ hA hΓ h).path.continuous (continuous_symm hA) (continuous_symm hΓ) k (isOrn_const _)
  have h0 : glue (k 0) (glue h r) = tr (ofMaps A Γ hA hΓ h).start r := by
    rw [glue_glue h (k 0) (h.trans (k 0)), ← glue_refl_eq_tr]
    exact glue_congr _ _ (fun v => (A 0).symm_apply_apply v) (fun v => (Γ 0).symm_apply_apply v) r
  rw [map_eq _ ho h0, glue_glue (k 1) (ofMaps A Γ hA hΓ h).stop ((k 1).trans (ofMaps A Γ hA hΓ h).stop)]
  refine (glue_congr _ (near_refl (Cpt.refl S)) (fun v => (A 1).apply_symm_apply v) (fun v => (Γ 1).apply_symm_apply v) _).trans ?_
  exact (glue_refl_eq_tr (Cpt.refl S) _).trans (tr_self (Cpt.refl S) _)

end PathNear

/-- **A map which is near to an isomorphism.** Let `(A₁, Γ)` take `T` to `S` up to a compact operator, and let `A₀` be near to `A₁` in the norm. Then `A₀` is an isomorphism, and `(A₀, Γ)` takes `T` to `S` along the path `T_t = Γ⁻¹ S (A₁ + t (A₀ - A₁))`,
which stays near `T₀` in the norm. The map of the orientations is the one of `(A₁, Γ)`: there is no sign. The difference `S A₀ - Γ T` need not be compact. -/
theorem exists_pathNear_of_norm_lt {T : FredholmOp E F} {S : FredholmOp G H} {A₁ : E ≃L[ℝ] G} {Γ : F ≃L[ℝ] H} (h : Near A₁ Γ T S) (A₀ : E →L[ℝ] G) (hn : ‖A₀ - A₁‖ * ‖(A₁.symm : G →L[ℝ] E)‖ < 1) :
    ∃ (A : E ≃L[ℝ] G) (P : PathNear A Γ T S), (∀ v, A v = A₀ v) ∧ (∀ r, P.map r = glue h r) ∧ (∀ v, Γ ((P.path 0).1 v) = S.1 (A₁ v)) ∧ (∀ v, Γ ((P.path 1).1 v) = S.1 (A₀ v)) ∧
      ∀ s t, ‖(P.path s).1 - (P.path t).1‖ ≤ ‖(Γ.symm : H →L[ℝ] F)‖ * (‖S.1‖ * ‖A₀ - A₁‖) := by
  obtain ⟨A, a1, a2, a3⟩ := exists_segE A₁ A₀ hn
  have h0 : Near (A 0) Γ T S := by
    have e : A 0 = A₁ := ContinuousLinearEquiv.ext (funext a2)
    rw [e]; exact h
  let P := PathNear.ofMaps A (fun _ => Γ) (continuous_segE (A₁ := (A₁ : E →L[ℝ] G)) (A₀ := A₀) a1) continuous_const h0
  have hP : ∀ t v, Γ ((P.path t).1 v) = S.1 (A t v) := PathNear.ofMaps_spec A (fun _ => Γ) _ _ h0
  refine ⟨A 1, P, a3, fun r => (PathNear.map_ofMaps A (fun _ => Γ) _ _ h0 r).trans (glue_congr _ _ a2 (fun _ => rfl) r), fun v => (hP 0 v).trans (congrArg _ (a2 v)), fun v => (hP 1 v).trans (congrArg _ (a3 v)), fun s t => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have e : ((P.path s).1 - (P.path t).1) v = Γ.symm (S.1 (((s : ℝ) - t) • (A₀ - (A₁ : E →L[ℝ] G)) v)) := by
    refine Γ.injective ?_
    rw [Γ.apply_symm_apply, _root_.sub_apply, map_sub, hP, hP, ← map_sub, a1, a1, add_sub_add_left_eq_sub, sub_smul]
  rw [e]
  have hst : ‖(s : ℝ) - t‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]
  have e1 : ‖((s : ℝ) - t) • (A₀ - (A₁ : E →L[ℝ] G)) v‖ ≤ ‖A₀ - (A₁ : E →L[ℝ] G)‖ * ‖v‖ := by
    rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) hst).trans (ContinuousLinearMap.le_opNorm _ _)
  calc _ ≤ ‖(Γ.symm : H →L[ℝ] F)‖ * (‖S.1‖ * (‖A₀ - (A₁ : E →L[ℝ] G)‖ * ‖v‖)) :=
        ((Γ.symm : H →L[ℝ] F).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((S.1.le_opNorm _).trans (mul_le_mul_of_nonneg_left e1 (norm_nonneg _))) (norm_nonneg _))
    _ = _ := by ring

/-! ### The complex linear part -/

/-- **The complex linear part of a pair of isomorphisms.** Let `(A, Γ)` take `T` to `S` up to a compact operator, and let `T`, `S` commute with the complex structures up to compact operators. If `A₀ = ½ (A - J_G A J_E)` and `Γ₀ = ½ (Γ - J_H Γ J_F)` are near `A`, `Γ`, then
`(A₀, Γ₀)` also takes `T` to `S` up to a compact operator, and it gives the same map of the orientations. -/
theorem glue_eq_of_cplx {T : FredholmOp E F} {S : FredholmOp G H} {A : E ≃L[ℝ] G} {Γ : F ≃L[ℝ] H} (h : Near A Γ T S) {JE : E →L[ℝ] E} {JF : F →L[ℝ] F} {JG : G →L[ℝ] G} {JH : H →L[ℝ] H} (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (hJG : ∀ v, JG (JG v) = -v) (hJH : ∀ v, JH (JH v) = -v)
    (hT : IsCompactOperator (T.1 ∘L JE - JF ∘L T.1)) (hS : IsCompactOperator (S.1 ∘L JG - JH ∘L S.1)) {A₀ : E →L[ℝ] G} {Γ₀ : F →L[ℝ] H} (hA₀ : A₀ = (1 / 2 : ℝ) • ((A : E →L[ℝ] G) - JG ∘L (A : E →L[ℝ] G) ∘L JE)) (hΓ₀ : Γ₀ = (1 / 2 : ℝ) • ((Γ : F →L[ℝ] H) - JH ∘L (Γ : F →L[ℝ] H) ∘L JF))
    (hA : ‖A₀ - A‖ * ‖(A.symm : G →L[ℝ] E)‖ < 1) (hΓ : ‖Γ₀ - Γ‖ * ‖(Γ.symm : H →L[ℝ] F)‖ < 1) :
    ∃ (A' : E ≃L[ℝ] G) (Γ' : F ≃L[ℝ] H) (h' : Near A' Γ' T S), (∀ v, A' v = A₀ v) ∧ (∀ v, Γ' v = Γ₀ v) ∧ (∀ v, A' (JE v) = JG (A' v)) ∧ (∀ v, Γ' (JF v) = JH (Γ' v)) ∧ ∀ r, glue h r = glue h' r := by
  obtain ⟨a, a1, a2, a3⟩ := exists_segE A A₀ hA
  obtain ⟨g, g1, g2, g3⟩ := exists_segE Γ Γ₀ hΓ
  let N : E →L[ℝ] H := S.1 ∘L (A : E →L[ℝ] G) - (Γ : F →L[ℝ] H) ∘L T.1
  have hN : IsCompactOperator N := by
    have e : N = (S.1 - (conjOp A Γ T).1) ∘L (A : E →L[ℝ] G) := ContinuousLinearMap.ext fun v => by
      change S.1 (A v) - Γ (T.1 v) = S.1 (A v) - (conjOp A Γ T).1 (A v)
      rw [conjOp_spec]
    rw [e]; exact IsCompactOperator.comp_clm (show IsCompactOperator (S.1 - (conjOp A Γ T).1) from h) (A : E →L[ℝ] G)
  have hN₀ : IsCompactOperator (S.1 ∘L A₀ - Γ₀ ∘L T.1) := by
    have e : S.1 ∘L A₀ - Γ₀ ∘L T.1 = (1 / 2 : ℝ) • (N - ((S.1 ∘L JG - JH ∘L S.1) ∘L ((A : E →L[ℝ] G) ∘L JE) + JH ∘L (N ∘L JE) + (JH ∘L (Γ : F →L[ℝ] H)) ∘L (T.1 ∘L JE - JF ∘L T.1))) := ContinuousLinearMap.ext fun v => by
      rw [hA₀, hΓ₀]
      change S.1 ((1 / 2 : ℝ) • (A v - JG (A (JE v)))) - (1 / 2 : ℝ) • (Γ (T.1 v) - JH (Γ (JF (T.1 v)))) =
        (1 / 2 : ℝ) • (S.1 (A v) - Γ (T.1 v) - (S.1 (JG (A (JE v))) - JH (S.1 (A (JE v))) + JH (S.1 (A (JE v)) - Γ (T.1 (JE v))) + JH (Γ (T.1 (JE v) - JF (T.1 v)))))
      simp only [map_smul, map_sub, smul_sub, smul_add]
      abel
    rw [e]
    have k1 := hS.comp_clm ((A : E →L[ℝ] G) ∘L JE)
    have k2 := (hN.comp_clm JE).clm_comp JH
    have k3 := hT.clm_comp (JH ∘L (Γ : F →L[ℝ] H))
    exact (hN.sub ((k1.add k2).add k3)).smul (1 / 2 : ℝ)
  have hn : ∀ t : I, Near (a t) (g t) T S := fun t => near_of_isCompact (by
    have e : S.1 ∘L (a t : E →L[ℝ] G) - (g t : F →L[ℝ] H) ∘L T.1 = N + (t : ℝ) • ((S.1 ∘L A₀ - Γ₀ ∘L T.1) - N) := ContinuousLinearMap.ext fun v => by
      change S.1 (a t v) - g t (T.1 v) = S.1 (A v) - Γ (T.1 v) + (t : ℝ) • ((S.1 (A₀ v) - Γ₀ (T.1 v)) - (S.1 (A v) - Γ (T.1 v)))
      rw [a1, g1]
      change S.1 (A v + (t : ℝ) • (A₀ v - A v)) - (Γ (T.1 v) + (t : ℝ) • (Γ₀ (T.1 v) - Γ (T.1 v))) = _
      rw [map_add, map_smul, map_sub]
      simp only [smul_sub]
      abel
    rw [e]
    exact hN.add ((hN₀.sub hN).smul _))
  refine ⟨a 1, g 1, hn 1, a3, g3, fun v => ?_, fun v => ?_, fun r => ?_⟩
  · rw [a3, a3, hA₀]
    change (1 / 2 : ℝ) • (A (JE v) - JG (A (JE (JE v)))) = JG ((1 / 2 : ℝ) • (A v - JG (A (JE v))))
    rw [hJE, map_neg, map_neg, map_smul, map_sub, hJG]; congr 1; abel
  · rw [g3, g3, hΓ₀]
    change (1 / 2 : ℝ) • (Γ (JF v) - JH (Γ (JF (JF v)))) = JH ((1 / 2 : ℝ) • (Γ v - JH (Γ (JF v))))
    rw [hJF, map_neg, map_neg, map_smul, map_sub, hJH]; congr 1; abel
  · exact (glue_congr h (hn 0) (fun v => (a2 v).symm) (fun v => (g2 v).symm) r).trans (glue_eq_of_linear a g (A₀ := (A : E →L[ℝ] G)) (D := A₀ - (A : E →L[ℝ] G)) (Γ₀ := (Γ : F →L[ℝ] H)) (D' := Γ₀ - (Γ : F →L[ℝ] H)) a1 g1 hn r)

end Abstract

/-! ## 2. Real linear maps of bundles over a surface -/

section Surface

open Set Function Metric GWMemoir GWMemoir.General Polyfold.CylinderSobolev
open scoped Manifold ContDiff
open EndSystem EndSystem.EndBundle

/-- **The inverse near `1`, extended to all operators as a smooth function.** -/
theorem exists_smooth_ringInverse (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ρ : ℝ} (hρ : ρ < 1) :
    ∃ Iv : (V →L[ℝ] V) → V →L[ℝ] V, ContDiff ℝ ∞ Iv ∧ ∀ T : V →L[ℝ] V, ‖T - 1‖ ≤ ρ → IsUnit T ∧ Iv T = Ring.inverse T := by
  have hu : ∀ T : V →L[ℝ] V, ‖T - 1‖ < 1 → IsUnit T := fun T hT => by
    have h1 := (Units.oneSub (1 - T) (by rwa [norm_sub_rev])).isUnit
    rwa [Units.val_oneSub, sub_sub_cancel] at h1
  let b : ContDiffBump (1 : V →L[ℝ] V) := ⟨(2 * max ρ 0 + 1) / 3, (max ρ 0 + 2) / 3, by positivity, by linarith [max_lt hρ zero_lt_one]⟩
  have hr : b.rOut < 1 := by change (max ρ 0 + 2) / 3 < 1; linarith [max_lt hρ zero_lt_one]
  refine ⟨fun T => b T • Ring.inverse T, contDiff_iff_contDiffAt.2 fun T => ?_, fun T hT => ?_⟩
  · by_cases hT : T ∈ tsupport b
    · rw [b.tsupport_eq] at hT
      obtain ⟨u, rfl⟩ := hu T (lt_of_le_of_lt (mem_closedBall_iff_norm.1 hT) hr)
      exact b.contDiffAt.smul (contDiffAt_ringInverse ℝ u)
    · have e : (fun T => b T • Ring.inverse T) =ᶠ[𝓝 T] fun _ => (0 : V →L[ℝ] V) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hT] with R hR
        rw [hR]; exact zero_smul ℝ _
      exact contDiffAt_const.congr_of_eventuallyEq e
  · refine ⟨hu T (hT.trans_lt hρ), ?_⟩
    have h1 : b T = 1 := b.one_of_mem_closedBall (mem_closedBall_iff_norm.2 (hT.trans (by change ρ ≤ (2 * max ρ 0 + 1) / 3; linarith [max_lt hρ zero_lt_one, le_max_left ρ 0])))
    change b T • Ring.inverse T = _
    rw [h1, one_smul]

variable {X : NodedSurface} {W : EndSystem X} {F F' F'' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [NormedAddCommGroup F''] [NormedSpace ℝ F''] [FiniteDimensional ℝ F'']
  {B : W.EndBundle F} {B' : W.EndBundle F'} {B'' : W.EndBundle F''} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X.S → F' →L[ℝ] E2 →L[ℝ] F'} {ℓ m : ℕ} {hB : B.IsMatched} {hB' : B'.IsMatched} {hℓ : 2 ≤ ℓ}

variable (B B') in
/-- **A real linear map of bundles** with bounded derivatives at the ends and with limits at the nodal points, which agree at the two points of a pair. As `BunMap`, but the map need not commute with the complex structures. -/
structure RealMap where
  G : X.S → F →L[ℝ] F'
  coeff : W.IsCoeff G
  proj : ∀ y ∉ W.pts, ∀ v, G y (B.P y v) = B'.P y (G y v)
  lim : ∀ x ∈ W.pts, x ∉ W.Γ → ∃ φ, X.IsHolChart φ x ∧ ∀ k m, 2 ≤ k → EndClass k (W.w m x) (fun p => G (X.polar φ p)) (G x)
  pair : ∀ x y, s(x, y) ∈ W.D → G x = G y

/-- A complex linear map is a real linear one. -/
def BunMap.toReal (g : BunMap B B') : RealMap B B' := ⟨g.G, g.coeff, fun _ hy v => g.map_P hy v, g.lim, g.pair⟩

namespace RealMap

variable (g : RealMap B B')

lemma map_mem {h : X.S → F} (hh : h ∈ B.secs ℓ hℓ m) : (fun y => g.G y (h y)) ∈ B'.secs ℓ hℓ m :=
  ⟨mul_maps g.coeff g.lim g.pair hh.1, fun y hy => by rw [← g.proj y hy, hh.2 y hy]⟩

variable (hB hB') in
theorem exists_secMap (hℓ : 2 ≤ ℓ) : ∃ T : ScOperator (sec hB ℓ hℓ) (sec hB' ℓ hℓ), ∀ m v y, sev hB' hℓ m y (T m v) = g.G y (sev hB hℓ m y v) := by
  obtain ⟨T, hT⟩ := exists_opToSec hB' (E := sec hB ℓ hℓ) (hℓ := hℓ) (fun y => g.G y ∘L sev hB hℓ 0 y) fun m v => by
    simp only [ContinuousLinearMap.comp_apply, sev_base]; exact g.map_mem (sev_mem hB v)
  exact ⟨T, fun m v y => by rw [hT, ContinuousLinearMap.comp_apply, sev_base]⟩

variable (m hB hB') in
/-- **`h ↦ g h`** on the sections. -/
def secMap (hℓ : 2 ≤ ℓ) : (sec hB ℓ hℓ) m →L[ℝ] (sec hB' ℓ hℓ) m := (g.exists_secMap hB hB' hℓ).choose m

lemma secMap_apply (v : (sec hB ℓ hℓ) m) (y : X.S) : sev hB' hℓ m y (g.secMap m hB hB' hℓ v) = g.G y (sev hB hℓ m y v) := (g.exists_secMap hB hB' hℓ).choose_spec m v y

/-! ### Products, segments and inverses -/

/-- The limit at a nodal point, in any holomorphic coordinate. -/
theorem asy_of_lim {G : X.S → F →L[ℝ] F'} (hc : W.IsCoeff G) {x : X.S} (hx : x ∈ W.pts) (h : ∃ φ, X.IsHolChart φ x ∧ ∀ k m, 2 ≤ k → EndClass k (W.w m x) (fun p => G (X.polar φ p)) (G x)) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) :
    Asy (fun m => W.w m x) (fun p => G (X.polar φ p)) fun _ => G x := by
  obtain ⟨φ', hφ', h3⟩ := h
  exact ⟨hc.bdd x hx φ hφ, .const _, fun k m => P1WiEnd.mono (Nat.le_add_right k 2) (NodedSurface.endClass_change hφ' hφ (h3 (k + 2) m (by omega)))⟩

/-- The product of two maps. -/
def comp (q : RealMap B' B'') (g : RealMap B B') : RealMap B B'' where
  G y := q.G y ∘L g.G y
  coeff := ⟨fun y hy => (q.coeff.smooth y hy).clm_comp (g.coeff.smooth y hy), fun x hx φ hφ => (q.coeff.bdd x hx φ hφ).bilin (ContinuousLinearMap.compL ℝ F F' F'') (g.coeff.bdd x hx φ hφ)⟩
  proj y hy v := by rw [ContinuousLinearMap.comp_apply, g.proj y hy, q.proj y hy]; rfl
  lim x hx hΓ := by
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    exact ⟨φ, hφ, fun k m _ => ((asy_of_lim q.coeff hx (q.lim x hx hΓ) hφ).comp (asy_of_lim g.coeff hx (g.lim x hx hΓ) hφ)).cls k m⟩
  pair x y h := by rw [q.pair x y h, g.pair x y h]

/-- The combination `q + t (g - r)`. -/
def lin (q g r : RealMap B B') (t : ℝ) : RealMap B B' where
  G y := q.G y + t • (g.G y - r.G y)
  coeff := ⟨fun y hy => (q.coeff.smooth y hy).add ((show ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun _ => t) y from contMDiffAt_const).smul ((g.coeff.smooth y hy).sub (r.coeff.smooth y hy))), fun x hx φ hφ =>
    ((q.coeff.bdd x hx φ hφ).add (((g.coeff.bdd x hx φ hφ).add ((r.coeff.bdd x hx φ hφ).clm (-ContinuousLinearMap.id ℝ (F →L[ℝ] F')))).clm (t • ContinuousLinearMap.id ℝ (F →L[ℝ] F')))).congr (s₁ := 0) fun p _ => by
      ext v; simp [sub_eq_add_neg]⟩
  proj y hy v := by
    change q.G y (B.P y v) + t • (g.G y (B.P y v) - r.G y (B.P y v)) = B'.P y (q.G y v + t • (g.G y v - r.G y v))
    rw [q.proj y hy, g.proj y hy, r.proj y hy, map_add, map_smul, map_sub]
  lim x hx hΓ := by
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    exact ⟨φ, hφ, fun k m _ => ((asy_of_lim q.coeff hx (q.lim x hx hΓ) hφ).add (((asy_of_lim g.coeff hx (g.lim x hx hΓ) hφ).sub (asy_of_lim r.coeff hx (r.lim x hx hΓ) hφ)).smul t)).cls k m⟩
  pair x y h := by rw [q.pair x y h, g.pair x y h, r.pair x y h]

lemma lin_apply (q g r : RealMap B B') (t : ℝ) (y : X.S) (v : F) : (lin q g r t).G y v = q.G y v + t • (g.G y v - r.G y v) := rfl

variable (B) in
/-- The identity of the fibre `F`, also off the bundle. -/
def idF : RealMap B B := ⟨fun _ => 1, ⟨fun _ _ => contMDiffAt_const, fun _ _ _ _ => .const _⟩, fun _ _ _ => rfl, fun x _ _ => by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  exact ⟨φ, hφ, fun k m _ => EndClass.const (W.w_pos m x).le _⟩, fun _ _ _ => rfl⟩

/-- **The inverse of a map which is uniformly near `1` in the fibres** is again a map of the bundle, with bounded derivatives and with limits at the nodal points. -/
theorem exists_inv {ρ : ℝ} (hρ : ρ < 1) (E : RealMap B B) (hE : ∀ y ∉ W.pts, ‖E.G y - 1‖ ≤ ρ) : ∃ N : RealMap B B, ∀ y ∉ W.pts, ∀ v, N.G y (E.G y v) = v ∧ E.G y (N.G y v) = v := by
  obtain ⟨Iv, hI, hI'⟩ := exists_smooth_ringInverse F hρ
  have key : ∀ y ∉ W.pts, ∀ v, Iv (E.G y) (E.G y v) = v ∧ E.G y (Iv (E.G y) v) = v := fun y hy v => by
    obtain ⟨h1, h2⟩ := hI' _ (hE y hy)
    rw [h2]
    exact ⟨congrArg (fun M : F →L[ℝ] F => M v) (Ring.inverse_mul_cancel _ h1), congrArg (fun M : F →L[ℝ] F => M v) (Ring.mul_inverse_cancel _ h1)⟩
  refine ⟨⟨fun y => Iv (E.G y), ⟨fun y hy => hI.contMDiff.contMDiffAt.comp y (E.coeff.smooth y hy), fun x hx φ hφ => (E.coeff.bdd x hx φ hφ).comp_smooth hI⟩, fun y hy v => ?_, fun x hx hΓ => ?_, fun x y h => congrArg Iv (E.pair x y h)⟩, key⟩
  · have h1 := (key y hy (B.P y (Iv (E.G y) v))).1
    rw [E.proj y hy, (key y hy v).2] at h1
    exact h1
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    have h1 := asy_of_lim E.coeff hx (E.lim x hx hΓ) hφ
    exact ⟨φ, hφ, fun k m _ => P1WiEnd.mono (Nat.le_add_right k 3) (endClass_comp (k := k + 3) (by omega) (h1.cls (k + 3) m) (Eventually.of_forall fun y => hI.contDiffAt))⟩

/-- Two maps which are inverse to each other on the fibres. -/
def IsInv (g : RealMap B B') (g' : RealMap B' B) : Prop := ∀ y ∉ W.pts, ∀ v, B.P y v = v → g'.G y (g.G y v) = v

variable {g} {g' : RealMap B' B}

lemma secMap_secMap (h : IsInv g g') (hℓ : 2 ≤ ℓ) (v : (sec hB ℓ hℓ) m) : g'.secMap m hB' hB hℓ (g.secMap m hB hB' hℓ v) = v := BunMap.sev_ext fun y hy => by
  rw [secMap_apply, secMap_apply, h y hy _ (sev_proj hB v y)]

variable (hB hB' m) in
/-- **`h ↦ g h` as an isomorphism.** -/
def secE (h : IsInv g g') (h' : IsInv g' g) (hℓ : 2 ≤ ℓ) : (sec hB ℓ hℓ) m ≃L[ℝ] (sec hB' ℓ hℓ) m :=
  .equivOfInverse (g.secMap m hB hB' hℓ) (g'.secMap m hB' hB hℓ) (secMap_secMap h hℓ) (secMap_secMap h' hℓ)

variable {γ : BunMap B B'} {γ' : BunMap B' B}

/-- **The segment from `γ` to `g` consists of isomorphisms**, if `g` is uniformly near `γ` in the fibres. -/
theorem exists_seg_inv (i : BunMap.IsInv γ γ') (i' : BunMap.IsInv γ' γ) (hB : B.IsMatched) {ρ : ℝ} (hρ : ρ < 1) (hn : ∀ y ∉ W.pts, ‖γ'.G y ∘L (g.G y ∘L B.P y) - B.P y‖ ≤ ρ) (t : I) :
    ∃ q : RealMap B' B, IsInv (lin γ.toReal g γ.toReal t) q ∧ IsInv q (lin γ.toReal g γ.toReal t) := by
  let P₁ : RealMap B B := (BunMap.one hB).toReal
  let E : RealMap B B := lin (idF B) (γ'.toReal.comp (g.comp P₁)) P₁ t
  have hE : ∀ y v, E.G y v = v + (t : ℝ) • (γ'.G y (g.G y (B.P y v)) - B.P y v) := fun _ _ => rfl
  obtain ⟨N, hN⟩ := exists_inv hρ E fun y hy => by
    have e : E.G y - 1 = (t : ℝ) • (γ'.G y ∘L (g.G y ∘L B.P y) - B.P y) := add_sub_cancel_left _ _
    rw [e, norm_smul, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (hn y hy)
  refine ⟨N.comp γ'.toReal, fun y hy v hv => ?_, fun y hy v hv => ?_⟩
  · have h1 : γ'.G y ((lin γ.toReal g γ.toReal t).G y v) = E.G y v := by
      rw [lin_apply, hE, hv]
      change γ'.G y (γ.G y v + (t : ℝ) • (g.G y v - γ.G y v)) = _
      rw [map_add, map_smul, map_sub, i y hy v hv]
    change N.G y (γ'.G y ((lin γ.toReal g γ.toReal t).G y v)) = v
    rw [h1]; exact (hN y hy v).1
  · set w := N.G y (γ'.G y v) with hw
    have hw' : B.P y w = w := by rw [hw, ← N.proj y hy, ← γ'.map_P hy, hv]
    have hg : B'.P y (g.G y w) = g.G y w := by rw [← g.proj y hy, hw']
    have h1 : γ.G y (E.G y w) = (lin γ.toReal g γ.toReal t).G y w := by
      rw [hE, hw', map_add, map_smul, map_sub, i' y hy _ hg]; rfl
    change (lin γ.toReal g γ.toReal t).G y w = v
    rw [← h1, hw, (hN y hy _).2, i' y hy v hv]

/-- **A real linear map near a complex linear isomorphism.** Let `γ` be a complex linear isomorphism of the bundles with a decaying term `(∂̄ + A') γ - γ (∂̄ + A)`, and let `g` be uniformly near `γ` in the fibres: `‖γ⁻¹ g - 1‖ ≤ ρ < 1`. Then `h ↦ g h` is an isomorphism, and the pair (`g` on the sections, `γ` on the forms) takes
`∂̄ + A` to `∂̄ + A'` along a path of operators `T_t` with `γ (T_t h) = (∂̄ + A') (g_t h)`, `g_t = γ + t (g - γ)`. The map of the orientations is the one of `γ`: there is no sign. No bound for the derivatives of `g - γ` is assumed. -/
theorem exists_pathNear (g : RealMap B B') (i : BunMap.IsInv γ γ') (i' : BunMap.IsInv γ' γ) (hA : B.IsZeroOrder A) (hA' : B'.IsZeroOrder A') (hE hE') (hd : DecaysTo W (γ.term A A')) {ρ : ℝ} (hρ : ρ < 1) (hn : ∀ y ∉ W.pts, ‖γ'.G y ∘L (g.G y ∘L B.P y) - B.P y‖ ≤ ρ) :
    ∃ (Ag : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m ≃L[ℝ] (sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (P : PathNear Ag (BunMap.formE m i i' hℓ) (crF m hB hℓ hA hE) (crF m hB' hℓ hA' hE')),
      (∀ v, Ag v = g.secMap m hB hB' (hℓ.trans (Nat.le_succ ℓ)) v) ∧ (∀ r, P.map r = glue (BunMap.near_crF (hB' := hB') i i' hA hA' hE hE' hd) r) ∧
      ∀ (t : I) v, γ.formMap m hℓ ((P.path t).1 v) = (crF m hB' hℓ hA' hE').1 ((lin γ.toReal g γ.toReal t).secMap m hB hB' (hℓ.trans (Nat.le_succ ℓ)) v) := by
  have hl := hℓ.trans (Nat.le_succ ℓ)
  choose q q1 q2 using exists_seg_inv (g := g) i i' hB hρ hn
  let a : I → (sec hB (ℓ + 1) hl) m ≃L[ℝ] (sec hB' (ℓ + 1) hl) m := fun t => secE m hB hB' (q1 t) (q2 t) hl
  have a1 : ∀ (t : I) v, a t v = γ.secMap m hB hB' hl v + (t : ℝ) • (g.secMap m hB hB' hl - γ.secMap m hB hB' hl) v := fun t v => BunMap.sev_ext fun y _ => by
    change sev hB' hl m y ((lin γ.toReal g γ.toReal t).secMap m hB hB' hl v) = sev hB' hl m y (γ.secMap m hB hB' hl v + (t : ℝ) • (g.secMap m hB hB' hl v - γ.secMap m hB hB' hl v))
    rw [secMap_apply, map_add, map_smul, map_sub, BunMap.secMap_apply, secMap_apply]; rfl
  have h0 : Near (a 0) (BunMap.formE m i i' hℓ) (crF m hB hℓ hA hE) (crF m hB' hℓ hA' hE') := Near.congr (BunMap.near_crF (hB' := hB') i i' hA hA' hE hE' hd) (fun v => by
    rw [a1]; change _ = _ + (0 : ℝ) • _; rw [zero_smul, add_zero]; rfl) fun _ => rfl
  let Q := PathNear.ofMaps a (fun _ => BunMap.formE m i i' hℓ) (continuous_segE a1) continuous_const h0
  refine ⟨a 1, Q, fun v => ?_, fun r => ?_, fun t v => PathNear.ofMaps_spec a (fun _ => BunMap.formE m i i' hℓ) _ _ h0 t v⟩
  · rw [a1]; change _ + (1 : ℝ) • (g.secMap m hB hB' hl v - γ.secMap m hB hB' hl v) = _; rw [one_smul, add_sub_cancel]
  · exact (PathNear.map_ofMaps a (fun _ => BunMap.formE m i i' hℓ) _ _ h0 r).trans (glue_congr _ _ (fun v => by
      rw [a1]; change _ + (0 : ℝ) • _ = _; rw [zero_smul, add_zero]; rfl) (fun _ => rfl) r)

/-- **The orientations of the operators on the surface.** If in addition `γ` tends to constants `γ_x` at the punctures, which commute with the complex structures and the loops, then the pair (`g` on the sections, `γ` on the forms) takes, along this path, the orientation of `∂̄ + A` for the orientations `u_x` of the ends to the one of
`∂̄ + A'` for `γ_x u_x`, with the same order of the punctures and without a sign. -/
theorem exists_isSurfOr [DecidableEq W.Γ] [Fintype W.Γ] (g : RealMap B B') {𝓕 : B.PunctureFrames A} {𝓕' : B'.PunctureFrames A'} {e : EndIso 𝓕 𝓕'} (i : BunMap.IsInv γ γ') (i' : BunMap.IsInv γ' γ) (hl : e.Lim γ) (hA : B.IsZeroOrder A) (hA' : B'.IsZeroOrder A') (hE hE') (h : IsCxMatched B) (h' : IsCxMatched B')
    {ρ : ℝ} (hρ : ρ < 1) (hn : ∀ y ∉ W.pts, ‖γ'.G y ∘L (g.G y ∘L B.P y) - B.P y‖ ≤ ρ) :
    ∃ (Ag : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m ≃L[ℝ] (sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (P : PathNear Ag (BunMap.formE m i i' hℓ) (crF m hB hℓ hA hE) (crF m hB' hℓ hA' hE')),
      (∀ v, Ag v = g.secMap m hB hB' (hℓ.trans (Nat.le_succ ℓ)) v) ∧
      (∀ (t : I) v, γ.formMap m hℓ ((P.path t).1 v) = (crF m hB' hℓ hA' hE').1 ((lin γ.toReal g γ.toReal t).secMap m hB hB' (hℓ.trans (Nat.le_succ ℓ)) v)) ∧
      ∀ (𝒞 : Cuts 𝓕 hB hℓ m) (𝒞' : Cuts 𝓕' hB' hℓ m) (u : EndOrs 𝓕 m ℓ) (l : List W.Γ) (r : Or (crF m hB hℓ hA hE)), IsSurfOr 𝒞 h hA hE u l r → IsSurfOr 𝒞' h' hA' hE' (e.ors hℓ u) l (P.map r) := by
  obtain ⟨Ag, P, p1, p2, p3⟩ := g.exists_pathNear (hB := hB) (hB' := hB') i i' hA hA' hE hE' (hl.decays hA hA') hρ hn
  exact ⟨Ag, P, p1, p3, fun 𝒞 𝒞' u l r hr => by rw [p2]; exact hr.compare i i' hl 𝒞'⟩

end RealMap

end Surface

end SFT.Orientation
