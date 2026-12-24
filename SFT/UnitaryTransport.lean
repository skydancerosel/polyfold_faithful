import SFT.UnitaryFrames
import SFT.FlowDerivative

/-!
# Transport of unitary frames along a path of complex structures

Linear part of the existence of special coordinates (Fish–Hofer, *Lectures on Polyfolds and Symplectic Field
Theory*, Lemma 18.13).  `F` is a Hermitian space with `J₀` and `ω₀(u, v) = ⟪J₀ u, v⟫`.

## Main result

* **`exists_transport`**: let `J_t`, `t ∈ ℝ`, be a smooth path of complex structures compatible with `ω₀`, `J_0 = J₀`, and `M`
  a symplectic map with `M J_{t+1} = J_t M`.  There is a smooth path `W(t)`, `0 < t < 3`, of symplectic maps with
  `J_t W(t) = W(t) J₀` and `M W(t + 1) = W(t)`.

The path is `W = V u`, where `V' = ½ J_t J_t' V`, `V(0) = 1`, and `u` is a one-parameter group in the unitary group.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped RealInnerProductSpace

/-- Smoothness `C^∞`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

noncomputable section

namespace SFT

/-- A function with derivative zero on `[0, b]` is constant. -/
theorem eq_of_derivWithin_zero {g : ℝ → ℝ} {b : ℝ}
    (hg : ∀ t ∈ Icc 0 b, HasDerivWithinAt g 0 (Icc 0 b) t) {t : ℝ} (ht : t ∈ Icc 0 b) : g t = g 0 :=
  constant_of_has_deriv_right_zero (fun s hs => (hg s hs).continuousWithinAt)
    (fun s hs => (hg s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)) t ht

namespace ComplexStr

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (J₀ : ComplexStr F)

/-- The symplectic form `ω₀(u, v) = ⟪J₀ u, v⟫`. -/
def om (u v : F) : ℝ := ⟪J₀.J u, v⟫

theorem om_add_left (u u' v : F) : J₀.om (u + u') v = J₀.om u v + J₀.om u' v := by
  rw [om, map_add, inner_add_left]; rfl

theorem om_smul_left (c : ℝ) (u v : F) : J₀.om (c • u) v = c * J₀.om u v := by
  rw [om, map_smul, real_inner_smul_left]; rfl

theorem om_add_right (u v v' : F) : J₀.om u (v + v') = J₀.om u v + J₀.om u v' := inner_add_right _ _ _

theorem om_neg_right (u v : F) : J₀.om u (-v) = -J₀.om u v := inner_neg_right _ _

theorem om_smul_right (c : ℝ) (u v : F) : J₀.om u (c • v) = c * J₀.om u v := real_inner_smul_right _ _ _

theorem om_skew (u v : F) : J₀.om u v = -J₀.om v u := by
  rw [om, om, J₀.skew, real_inner_comm]

theorem om_J (u v : F) : J₀.om u (J₀.J v) = ⟪u, v⟫ := J₀.isom u v

/-- `ω₀` is non-degenerate. -/
theorem eq_of_om {v v' : F} (h : ∀ u, J₀.om u v = J₀.om u v') : v = v' := by
  refine ext_inner_left ℝ fun u => ?_
  have h1 := h (-J₀.J u)
  have h2 : ∀ w : F, J₀.om (-J₀.J u) w = ⟪u, w⟫ := fun w => by rw [om, map_neg, J₀.sq, neg_neg]
  rwa [h2, h2] at h1

theorem hasDerivWithinAt_om {f g : ℝ → F} {f' g' : F} {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t)
    (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun t => J₀.om (f t) (g t)) (J₀.om f' (g t) + J₀.om (f t) g') s t := by
  have h1 := (J₀.J.hasFDerivAt.comp_hasDerivWithinAt t hf).inner ℝ hg
  exact h1.congr_deriv (add_comm _ _)

/-- A linear map that preserves `ω₀` is surjective. -/
theorem surjective_of_om [FiniteDimensional ℝ F] {A : F →L[ℝ] F} (h : ∀ u v, J₀.om (A u) (A v) = J₀.om u v) :
    Surjective A := by
  refine LinearMap.surjective_of_injective (f := A.toLinearMap) ?_
  rw [injective_iff_map_eq_zero]
  intro v hv
  refine J₀.eq_of_om fun u => ?_
  rw [← h, show A v = 0 from hv, om, om, inner_zero_right, inner_zero_right]

variable [FiniteDimensional ℝ F]

/-- **Transport of unitary frames.** -/
theorem exists_transport {Jt : ℝ → F →L[ℝ] F} (hs : ContDiff ℝ ∞ Jt) (hsq : ∀ t v, Jt t (Jt t v) = -v)
    (hJ : ∀ t u v, J₀.om u (Jt t v) = J₀.om v (Jt t u)) (h0 : Jt 0 = J₀.J) {M : F →L[ℝ] F}
    (hM : ∀ u v, J₀.om (M u) (M v) = J₀.om u v) (hMJ : ∀ t v, M (Jt (t + 1) v) = Jt t (M v)) :
    ∃ W : ℝ → F →L[ℝ] F, ContDiffOn ℝ ∞ W (Ioo 0 3) ∧
      (∀ t ∈ Ioo (0 : ℝ) 3, ∀ v, Jt t (W t v) = W t (J₀.J v)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 3, ∀ u v, J₀.om (W t u) (W t v) = J₀.om u v) ∧
      ∀ t ∈ Ioo (0 : ℝ) 2, ∀ v, M (W (t + 1) v) = W t v := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  -- the coefficient `C = ½ J J'`
  let D : ℝ → F →L[ℝ] F := deriv Jt
  have hD : ∀ t, HasDerivAt Jt (D t) t := fun t => (hs.differentiable (by simp) t).hasDerivAt
  have hDs : ContDiff ℝ ∞ D := (contDiff_infty_iff_deriv.1 hs).2
  let C : ℝ → F →L[ℝ] F := fun t => (1 / 2 : ℝ) • (Jt t).comp (D t)
  have hCs : ContDiff ℝ ∞ C := (hs.clm_comp hDs).const_smul _
  have hC : ∀ t v, C t v = (1 / 2 : ℝ) • Jt t (D t v) := fun _ _ => rfl
  have hJD : ∀ t v, Jt t (D t v) = -D t (Jt t v) := fun t v => by
    have h1 := (hD t).clm_apply ((hD t).clm_apply (hasDerivAt_const t v))
    have h2 : (fun s => Jt s (Jt s v)) = fun _ => -v := funext fun s => hsq s v
    rw [h2] at h1
    have h3 := h1.unique (hasDerivAt_const t (-v))
    rw [map_zero, add_zero] at h3
    exact eq_neg_of_add_eq_zero_right h3
  have hJC : ∀ t v, Jt t (C t v) = -((1 / 2 : ℝ) • D t v) := fun t v => by
    rw [hC, map_smul, hsq, smul_neg]
  have hCJ : ∀ t v, C t (Jt t v) = (1 / 2 : ℝ) • D t v := fun t v => by
    rw [hC, hJD, hsq, map_neg, neg_neg]
  have hJom : ∀ t u v, J₀.om (Jt t u) v = -J₀.om u (Jt t v) := fun t u v => by rw [J₀.om_skew, hJ]
  have hDom : ∀ t u v, J₀.om u (D t v) = J₀.om v (D t u) := fun t u v => by
    have h1 := J₀.hasDerivWithinAt_om (hasDerivAt_const t u).hasDerivWithinAt (s := univ)
      ((hD t).clm_apply (hasDerivAt_const t v)).hasDerivWithinAt
    have h2 := J₀.hasDerivWithinAt_om (hasDerivAt_const t v).hasDerivWithinAt (s := univ)
      ((hD t).clm_apply (hasDerivAt_const t u)).hasDerivWithinAt
    simp only [hJ _ u v] at h1
    have h3 := (hasDerivWithinAt_univ.1 h1).unique (hasDerivWithinAt_univ.1 h2)
    simpa [om] using h3
  have hCom : ∀ t u v, J₀.om (C t u) v = -J₀.om u (C t v) := fun t u v => by
    rw [hC, hC, om_smul_left, om_smul_right, hJom, hJD t v, om_neg_right, hDom t u, J₀.om_skew _ (D t u)]
    ring
  -- the solution `V`
  obtain ⟨V, hV0, hV⟩ := exists_linear_solution (F := F →L[ℝ] F) (b := 3) (by norm_num)
    (A := fun t => ContinuousLinearMap.compL ℝ F F F (C t))
    ((ContinuousLinearMap.compL ℝ F F F).continuous.comp hCs.continuous).continuousOn (ContinuousLinearMap.id ℝ F)
  have hVv : ∀ t ∈ Icc (0 : ℝ) 3, ∀ v, HasDerivWithinAt (fun t => V t v) (C t (V t v)) (Icc 0 3) t :=
      fun t ht v => by
    have h1 := (hV t ht).clm_apply (hasDerivWithinAt_const t (Icc (0 : ℝ) 3) v)
    rw [map_zero, add_zero] at h1; exact h1
  have hVom : ∀ t ∈ Icc (0 : ℝ) 3, ∀ u v, J₀.om (V t u) (V t v) = J₀.om u v := fun t ht u v => by
    have h1 := eq_of_derivWithin_zero (g := fun t => J₀.om (V t u) (V t v)) (b := 3) (fun s hs =>
      (J₀.hasDerivWithinAt_om (hVv s hs u) (hVv s hs v)).congr_deriv (by rw [hCom]; ring)) ht
    simp only [hV0] at h1
    exact h1
  have hVsurj : ∀ t ∈ Icc (0 : ℝ) 3, Surjective (V t) := fun t ht => J₀.surjective_of_om (hVom t ht)
  have hVJ : ∀ t ∈ Icc (0 : ℝ) 3, ∀ v, Jt t (V t v) = V t (J₀.J v) := fun t ht v => by
    refine J₀.eq_of_om fun u' => ?_
    obtain ⟨u, rfl⟩ := hVsurj t ht u'
    have h1 := eq_of_derivWithin_zero (g := fun t => J₀.om (V t u) (Jt t (V t v))) (b := 3) (fun s hs =>
      (J₀.hasDerivWithinAt_om (hVv s hs u) ((hD s).hasDerivWithinAt.clm_apply (hVv s hs v))).congr_deriv (by
        rw [hCom, hCJ, hJC, om_add_right, om_neg_right, om_smul_right]; ring)) ht
    simp only [hV0, h0] at h1
    rw [h1, hVom t ht]; rfl
  have hVs : ContDiffOn ℝ ∞ V (Ioo 0 3) := by
    have hd : ∀ t ∈ Ioo (0 : ℝ) 3, HasDerivAt V ((C t).comp (V t)) t := fun t ht =>
      (hV t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    refine contDiffOn_infty.2 fun k => ?_
    induction k with
    | zero => exact contDiffOn_zero.2 fun t ht => (hd t ht).continuousAt.continuousWithinAt
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact ((hCs.of_le (by exact_mod_cast le_top)).contDiffOn.clm_comp ih).congr fun t ht => (hd t ht).deriv
  -- the monodromy `N`
  let N : F →L[ℝ] F := M.comp (V 1)
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 3 := by constructor <;> norm_num
  have hMC : ∀ t v, M (C (t + 1) v) = C t (M v) := fun t v => by
    have h1 : M (D (t + 1) v) = D t (M v) := by
      have a1 := (M.hasFDerivAt.comp_hasDerivAt (t + 1) ((hD (t + 1)).clm_apply (hasDerivAt_const _ v)))
        |>.comp_add_const t 1
      have a2 := (hD t).clm_apply (hasDerivAt_const t (M v))
      have a3 : (fun s => (⇑M ∘ fun s => Jt s v) (s + 1)) = fun s => Jt s (M v) := funext fun s => hMJ s v
      rw [a3] at a1
      have := a1.unique a2
      simpa using this
    rw [hC, hC, map_smul, hMJ, h1]
  have hN : ∀ t ∈ Icc (0 : ℝ) 2, ∀ v, M (V (t + 1) v) = V t (N v) := fun t ht v => by
    have hsub : ∀ s ∈ Icc (0 : ℝ) 2, s ∈ Icc (0 : ℝ) 3 := fun s hs => ⟨hs.1, by linarith [hs.2]⟩
    have hsub' : ∀ s ∈ Icc (0 : ℝ) 2, s + 1 ∈ Icc (0 : ℝ) 3 := fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine J₀.eq_of_om fun u' => ?_
    obtain ⟨u, rfl⟩ := hVsurj t (hsub t ht) u'
    have h1 := eq_of_derivWithin_zero (g := fun t => J₀.om (V t u) (M (V (t + 1) v))) (b := 2) (fun s hs => by
      have a1 := HasDerivWithinAt.scomp s (hVv (s + 1) (hsub' s hs) v)
        ((hasDerivAt_id s).add_const 1).hasDerivWithinAt hsub'
      have a2 := M.hasFDerivAt.comp_hasDerivWithinAt s a1
      refine (J₀.hasDerivWithinAt_om ((hVv s (hsub s hs) u).mono fun r hr => hsub r hr) a2).congr_deriv ?_
      rw [one_smul, hMC, hCom]; exact neg_add_cancel _) ht
    simp only [hV0, zero_add] at h1
    rw [h1, hVom t (hsub t ht)]; rfl
  have hNom : ∀ u v, J₀.om (N u) (N v) = J₀.om u v := fun u v => by
    change J₀.om (M (V 1 u)) (M (V 1 v)) = _
    rw [hM, hVom 1 h1mem]
  have hNJ : ∀ v, N (J₀.J v) = J₀.J (N v) := fun v => by
    change M (V 1 (J₀.J v)) = J₀.J (M (V 1 v))
    have := hMJ 0 (V 1 v)
    rw [zero_add, hVJ 1 h1mem, h0] at this
    exact this
  obtain ⟨u, hu1, hu2, hu3, hu4⟩ := J₀.exists_unitary_path hNJ fun u v => by
    rw [← om_J, ← om_J, ← hNJ, hNom]
  refine ⟨fun t => (V t).comp (u (-t)), ?_, fun t ht v => ?_, fun t ht v w => ?_, fun t ht v => ?_⟩
  · exact hVs.clm_comp (hu1.comp contDiff_neg).contDiffOn
  · change Jt t (V t (u (-t) v)) = V t (u (-t) (J₀.J v))
    rw [hVJ t ⟨ht.1.le, ht.2.le⟩, hu2]
  · change J₀.om (V t (u (-t) v)) (V t (u (-t) w)) = _
    rw [hVom t ⟨ht.1.le, ht.2.le⟩, om, ← hu2, hu3]; rfl
  · change M (V (t + 1) (u (-(t + 1)) v)) = V t (u (-t) v)
    rw [hN t ⟨ht.1.le, ht.2.le⟩, ← hu4]
    congr 3; ring

end ComplexStr

end SFT
