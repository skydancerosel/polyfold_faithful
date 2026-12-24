import SFT.Index.FundamentalArc
import SFT.Index.EigenvalueCount

/-!
# The Conley–Zehnder index of the fundamental solution as a function of the loop

`A : S¹ → End(F)` is a loop with `J₀ A(t)` symmetric, `Φ_A` the solution of `Φ' = A(t) Φ`, `Φ(0) = 1` on `[0, 1]`.

* `flowArc`: `A ↦ Φ_A`; **`continuous_flowArc`**: it is continuous for the `C⁰`-topology.
* `loopCz A`: the index of `Φ_A`, if `1` is not an eigenvalue of `Φ_A(1)`; **`loopCz_eq_of_family`**: it is constant on connected families of
  such loops.
* **`loopCz_crossing`**: for small `ε > 0`, `μ(Φ_{A + ε J₀}) - μ(Φ_{A - ε J₀}) = dim ker(Φ_A(1) - 1)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology RealInnerProductSpace
open Set Function Filter Module unitInterval MeasureTheory

noncomputable section

namespace SFT

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => UnitAddCircle

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J : ComplexStr F}

variable (J) in
/-- The loops `A` with `J₀ A(t)` symmetric. -/
abbrev SymmLoop : Type _ := {A : C(S¹, F →L[ℝ] F) // IsSymmLoop J A}

/-- The fundamental solution, on `[0, 1]`. -/
def flowArc (A : SymmLoop J) : C(I, Sp J) := (exists_flow A.2 zero_le_one).choose.comp ⟨Subtype.val, continuous_subtype_val⟩

/-- The fundamental solution, constant outside of `[0, 1]`. -/
def flowR (A : SymmLoop J) : C(ℝ, Sp J) := (flowArc A).comp ⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩

theorem flowR_coe (A : SymmLoop J) (t : I) : flowR A t = flowArc A t := by
  change flowArc A (projIcc 0 1 zero_le_one t) = _
  rw [projIcc_val]

theorem isFlow_flowR (A : SymmLoop J) : IsFlow A.1 1 (flowR A) := by
  have h := (exists_flow A.2 zero_le_one).choose_spec
  have e : ∀ t ∈ Icc (0 : ℝ) 1, flowR A t = (exists_flow A.2 zero_le_one).choose t := fun t ht => flowR_coe A ⟨t, ht⟩
  refine ⟨(e 0 ⟨le_rfl, zero_le_one⟩).trans h.zero, fun t ht => ?_⟩
  rw [e t ht]
  exact (h.deriv t ht).congr (fun s hs => by rw [e s hs]) (by rw [e t ht])

theorem flowArc_zero (A : SymmLoop J) : flowArc A 0 = 1 := (flowR_coe A 0).symm.trans (isFlow_flowR A).zero

/-! ### Continuity -/

theorem deriv_right {A : C(S¹, F →L[ℝ] F)} {X : C(ℝ, Sp J)} (h : IsFlow A 1 X) (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (fun t => (X t : F →L[ℝ] F)) ((A (t : S¹)).comp (X t : F →L[ℝ] F)) (Ici t) t := by
  have h1 := h.deriv t ⟨ht.1, ht.2.le⟩
  refine (h1.mono (Icc_subset_Icc_left ht.1)).mono_of_mem_nhdsWithin ?_
  exact Icc_mem_nhdsGE ht.2

theorem norm_flow_le (A : SymmLoop J) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖(flowR A t : F →L[ℝ] F)‖ ≤ Real.exp ‖A.1‖ := by
  have hX := isFlow_flowR A
  have h1 := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t => (flowR A t : F →L[ℝ] F))
    (f' := fun t => (A.1 (t : S¹)).comp (flowR A t : F →L[ℝ] F)) (δ := 1) (K := ‖A.1‖) (ε := 0) (a := 0) (b := 1)
    (continuous_subtype_val.comp (flowR A).continuous).continuousOn (deriv_right hX)
    (by rw [hX.zero]; exact ContinuousLinearMap.norm_id_le) (fun t _ => by
      rw [add_zero]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (A.1.norm_coe_le_norm _) (norm_nonneg _))) t ht
  rw [gronwallBound_ε0, one_mul, sub_zero] at h1
  exact h1.trans (Real.exp_le_exp.2 (mul_le_of_le_one_right (norm_nonneg _) ht.2))

theorem dist_flow_le (A B : SymmLoop J) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (flowR A t : F →L[ℝ] F) (flowR B t : F →L[ℝ] F) ≤ gronwallBound 0 ‖A.1‖₊ (0 + ‖B.1 - A.1‖ * Real.exp ‖B.1‖) t := by
  have hX := isFlow_flowR A
  have hY := isFlow_flowR B
  have h1 := dist_le_of_approx_trajectories_ODE (v := fun t (y : F →L[ℝ] F) => (A.1 (t : S¹)).comp y) (K := ‖A.1‖₊) (δ := 0)
    (εf := 0) (εg := ‖B.1 - A.1‖ * Real.exp ‖B.1‖) (a := 0) (b := 1)
    (f := fun t => (flowR A t : F →L[ℝ] F)) (g := fun t => (flowR B t : F →L[ℝ] F))
    (fun t => LipschitzWith.of_dist_le_mul fun y z => by
      rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (A.1.norm_coe_le_norm (t : S¹)) (norm_nonneg _)))
    (continuous_subtype_val.comp (flowR A).continuous).continuousOn (deriv_right hX) (fun t _ => by rw [dist_self])
    (continuous_subtype_val.comp (flowR B).continuous).continuousOn (deriv_right hY) (fun t ht => by
      rw [dist_eq_norm, ← ContinuousLinearMap.sub_comp]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ((B.1 - A.1).norm_coe_le_norm (t : S¹))
        (norm_flow_le B ⟨ht.1, ht.2.le⟩) (norm_nonneg _) (norm_nonneg _)))
    (by rw [hX.zero, hY.zero, dist_self]) t ht
  rwa [sub_zero] at h1

/-- **The fundamental solution depends continuously on the loop.** -/
theorem continuous_flowArc : Continuous (flowArc : SymmLoop J → C(I, Sp J)) := by
  refine continuous_iff_continuousAt.2 fun A => ContinuousMap.tendsto_iff_tendstoUniformly.2 (Metric.tendstoUniformly_iff.2 fun ε hε => ?_)
  have h1 : Continuous fun B : SymmLoop J => gronwallBound 0 ‖A.1‖₊ (0 + ‖B.1 - A.1‖ * Real.exp ‖B.1‖) 1 := by
    have h2 : Continuous fun B : SymmLoop J => B.1 := continuous_subtype_val
    exact (gronwallBound_continuous_ε _ _ _).comp (continuous_const.add ((h2.sub continuous_const).norm.mul (Real.continuous_exp.comp h2.norm)))
  have h3 := h1.tendsto A
  rw [sub_self, norm_zero, zero_mul, add_zero, gronwallBound_ε0_δ0] at h3
  filter_upwards [h3.eventually (gt_mem_nhds hε)] with B hB t
  rw [← flowR_coe, ← flowR_coe]
  refine (dist_flow_le A B t.2).trans_lt (lt_of_le_of_lt ?_ hB)
  exact gronwallBound_mono le_rfl (by positivity) (by positivity) t.2.2

/-! ### The index of a loop -/

/-- `1` is not an eigenvalue of `Φ_A(1)`. -/
def SymmLoop.Nondeg (A : SymmLoop J) : Prop := SFT.Nondeg (flowArc A 1)

/-- The arc `Φ_A`. -/
def SymmLoop.arc (A : SymmLoop J) (h : A.Nondeg) : SpArc J := ⟨flowArc A, flowArc_zero A, h⟩

theorem SymmLoop.isFundamental_arc (A : SymmLoop J) (h : A.Nondeg) : IsFundamental A.1 (A.arc h) :=
  ⟨fun t => flowR A t, (isFlow_flowR A).deriv, fun t => congrArg Subtype.val (flowR_coe A t).symm⟩

theorem IsFundamental.nondeg {A : SymmLoop J} {Φ : SpArc J} (h : IsFundamental A.1 Φ) : A.Nondeg := by
  have h1 := h.eq (X := fun t => flowR A t) (by rw [(isFlow_flowR A).zero]; rfl) (isFlow_flowR A).deriv 1
  have h2 : Φ.path 1 = flowArc A 1 := Subtype.ext (h1.trans (congrArg Subtype.val (flowR_coe A 1)))
  have h3 := Φ.nondeg
  rwa [h2] at h3

/-- **The index of the fundamental solution.** -/
def SymmLoop.cz (A : SymmLoop J) (h : A.Nondeg) : ℤ := SFT.cz (A.arc h)

theorem IsFundamental.cz_eq {A : SymmLoop J} {Φ : SpArc J} (h : IsFundamental A.1 Φ) : SFT.cz Φ = A.cz h.nondeg :=
  congrArg SFT.cz (h.unique (A.isFundamental_arc h.nondeg))

/-- **The index is constant on connected families** of loops without eigenvalue `1`. -/
theorem loopCz_eq_of_family {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {A : X → SymmLoop J} (hc : Continuous A)
    (h : ∀ x, (A x).Nondeg) (x y : X) : (A x).cz (h x) = (A y).cz (h y) := by
  have h1 : Continuous fun x => (A x).arc (h x) := continuous_induced_rng.2 (continuous_flowArc.comp hc)
  exact (isLocallyConstant_cz.comp_continuous h1).apply_eq_of_preconnectedSpace x y

/-! ### Crossing a loop with eigenvalue `1` -/

/-- The loop `A + ε J₀`. -/
def SymmLoop.shift (A : SymmLoop J) (ε : ℝ) : SymmLoop J :=
  ⟨A.1 + ContinuousMap.const _ (ε • J.J), fun x u v => by
    change ⟪J.J (A.1 x u + ε • J.J u), v⟫ = ⟪u, J.J (A.1 x v + ε • J.J v)⟫
    rw [map_add, map_add, inner_add_left, inner_add_right, map_smul, map_smul, J.sq, J.sq, real_inner_smul_left, real_inner_smul_right,
      inner_neg_left, inner_neg_right]
    exact congrArg (· + ε * -⟪u, v⟫) (A.2 x u v)⟩

theorem continuous_shift (A : SymmLoop J) : Continuous A.shift :=
  by
  have h1 : Continuous fun ε : ℝ => ContinuousMap.const S¹ (ε • J.J) :=
    ContinuousMap.continuous_const'.comp (continuous_id.smul continuous_const)
  exact Continuous.subtype_mk (continuous_const.add h1) _

theorem shift_zero (A : SymmLoop J) : A.shift 0 = A := Subtype.ext (by
  change A.1 + ContinuousMap.const _ ((0 : ℝ) • J.J) = A.1
  ext x v; simp)

/-- `Φ_A(t)⁻¹ J₀ Φ_{A + ε J₀}(t)`. -/
def duhamel (A : SymmLoop J) (ε t : ℝ) : F →L[ℝ] F := (((flowR A t)⁻¹ : Sp J) : F →L[ℝ] F) * (J.J * (flowR (A.shift ε) t : F →L[ℝ] F))

theorem continuous_duhamel (A : SymmLoop J) : Continuous fun p : ℝ × ℝ => duhamel A p.1 p.2 := by
  have h1 : Continuous fun p : ℝ × ℝ => flowR (A.shift p.1) p.2 := by
    have h2 : Continuous fun p : ℝ × ℝ => (flowArc (A.shift p.1), projIcc (0 : ℝ) 1 zero_le_one p.2) :=
      (continuous_flowArc.comp ((continuous_shift A).comp continuous_fst)).prodMk (continuous_projIcc.comp continuous_snd)
    exact ContinuousEval.continuous_eval.comp h2
  have h3 : Continuous fun p : ℝ × ℝ => ((flowR A p.2)⁻¹ : Sp J) := ((flowR A).continuous.comp continuous_snd).inv
  exact (continuous_subtype_val.comp h3).mul (continuous_const.mul (continuous_subtype_val.comp h1))

theorem continuous_duhamel_right (A : SymmLoop J) (ε : ℝ) : Continuous fun t => duhamel A ε t := by
  have h3 : Continuous fun t : ℝ => ((flowR A t)⁻¹ : Sp J) := (flowR A).continuous.inv
  exact (continuous_subtype_val.comp h3).mul (continuous_const.mul (continuous_subtype_val.comp (flowR (A.shift ε)).continuous))

/-- **`Φ_{A + ε J₀}(1) = Φ_A(1) (1 + ε ∫₀¹ Φ_A⁻¹ J₀ Φ_{A + ε J₀})`.** -/
theorem flow_shift_one (A : SymmLoop J) (ε : ℝ) : (flowR (A.shift ε) 1 : F →L[ℝ] F) =
    (flowR A 1 : F →L[ℝ] F) * (1 + ε • ∫ t in (0 : ℝ)..1, duhamel A ε t) := by
  have hc := continuous_duhamel_right A ε
  set Q : ℝ → F →L[ℝ] F := fun t => 1 + ε • ∫ s in (0 : ℝ)..t, duhamel A ε s
  have hQ : ∀ t, HasDerivAt Q (ε • duhamel A ε t) t := fun t =>
    ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) hc.aestronglyMeasurable.stronglyMeasurableAtFilter
      hc.continuousAt).const_smul ε).const_add 1
  have hinv : ∀ t, (flowR A t : F →L[ℝ] F) * (((flowR A t)⁻¹ : Sp J) : F →L[ℝ] F) = 1 := fun t =>
    congrArg Subtype.val (mul_inv_cancel (flowR A t))
  have h1 := (isFlow_flowR A).eq_comp (Y := fun t => (flowR (A.shift ε) t : F →L[ℝ] F) - (flowR A t : F →L[ℝ] F).comp (Q t)) (fun t ht => by
    have a1 := (isFlow_flowR (A.shift ε)).deriv t ht
    have a2 := ((isFlow_flowR A).deriv t ht).clm_comp (hQ t).hasDerivWithinAt
    refine (a1.sub a2).congr_deriv ?_
    have a3 : (flowR A t : F →L[ℝ] F).comp (ε • duhamel A ε t) = ε • (J.J * (flowR (A.shift ε) t : F →L[ℝ] F)) := by
      change (flowR A t : F →L[ℝ] F) * (ε • duhamel A ε t) = _
      rw [mul_smul_comm, duhamel, ← mul_assoc, hinv, one_mul]
    rw [a3]
    refine ContinuousLinearMap.ext fun v => ?_
    change (A.1 t ((flowR (A.shift ε) t : F →L[ℝ] F) v) + ε • J.J ((flowR (A.shift ε) t : F →L[ℝ] F) v)) -
      (A.1 t ((flowR A t : F →L[ℝ] F) (Q t v)) + ε • J.J ((flowR (A.shift ε) t : F →L[ℝ] F) v)) =
        A.1 t ((flowR (A.shift ε) t : F →L[ℝ] F) v - (flowR A t : F →L[ℝ] F) (Q t v))
    rw [map_sub]; abel) (t := 1) ⟨zero_le_one, le_rfl⟩
  have h2 : (flowR (A.shift ε) 0 : F →L[ℝ] F) - (flowR A 0 : F →L[ℝ] F).comp (Q 0) = 0 := by
    have : Q 0 = 1 := by simp [Q]
    rw [this, (isFlow_flowR _).zero, (isFlow_flowR _).zero]; exact sub_self _
  rw [h2, ContinuousLinearMap.comp_zero] at h1
  exact sub_eq_zero.1 h1

/-- The derivative of `Φ_{A + ε J₀}(1)` at `ε = 0`. -/
theorem hasDerivAt_flow_shift (A : SymmLoop J) : HasDerivAt (fun ε => (flowR (A.shift ε) 1 : F →L[ℝ] F))
    ((flowR A 1 : F →L[ℝ] F) * ∫ t in (0 : ℝ)..1, duhamel A 0 t) 0 := by
  have hc : Continuous fun ε => (flowR A 1 : F →L[ℝ] F) * ∫ t in (0 : ℝ)..1, duhamel A ε t :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (continuous_duhamel A) 0 1)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : ε ≠ 0 := hε
  rw [zero_add, flow_shift_one A ε, flow_shift_one A 0, zero_smul, add_zero, mul_one, mul_add, mul_one, add_sub_cancel_left, mul_smul_comm,
    smul_smul, inv_mul_cancel₀ hε, one_smul]

theorem inner_J_flow (A : SymmLoop J) {k : F} (hk : (flowR A 1 : F →L[ℝ] F) k = k) (h0 : k ≠ 0) :
    ⟪J.J (((flowR A 1 : F →L[ℝ] F) * ∫ t in (0 : ℝ)..1, duhamel A 0 t) k), k⟫ < 0 := by
  have h1 : ⟪J.J (((flowR A 1 : F →L[ℝ] F) * ∫ t in (0 : ℝ)..1, duhamel A 0 t) k), k⟫ = ⟪J.J ((∫ t in (0 : ℝ)..1, duhamel A 0 t) k), k⟫ := by
    have := mem_Sp_iff.1 (flowR A 1).2 ((∫ t in (0 : ℝ)..1, duhamel A 0 t) k) k
    rwa [hk] at this
  let L : (F →L[ℝ] F) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun B => ⟪J.J (B k), k⟫
      map_add' := fun B C => by change ⟪J.J (B k + C k), k⟫ = _; rw [map_add, inner_add_left]
      map_smul' := fun c B => by change ⟪J.J (c • B k), k⟫ = _; rw [map_smul, real_inner_smul_left]; rfl }
  have hc := continuous_duhamel_right A 0
  have h2 : ⟪J.J ((∫ t in (0 : ℝ)..1, duhamel A 0 t) k), k⟫ = ∫ t in (0 : ℝ)..1, L (duhamel A 0 t) :=
    (L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)).symm
  have h3 : ∀ t, L (duhamel A 0 t) = -‖(flowR A t : F →L[ℝ] F) k‖ ^ 2 := fun t => by
    change ⟪J.J ((((flowR A t)⁻¹ : Sp J) : F →L[ℝ] F) (J.J ((flowR (A.shift 0) t : F →L[ℝ] F) k))), k⟫ = _
    rw [shift_zero]
    have e1 := mem_Sp_iff.1 (flowR A t).2 ((((flowR A t)⁻¹ : Sp J) : F →L[ℝ] F) (J.J ((flowR A t : F →L[ℝ] F) k))) k
    have e2 : (flowR A t : F →L[ℝ] F) ((((flowR A t)⁻¹ : Sp J) : F →L[ℝ] F) (J.J ((flowR A t : F →L[ℝ] F) k))) =
        J.J ((flowR A t : F →L[ℝ] F) k) :=
      congrArg (fun B : F →L[ℝ] F => B (J.J ((flowR A t : F →L[ℝ] F) k))) (congrArg Subtype.val (mul_inv_cancel (flowR A t)))
    rw [e2, J.sq, inner_neg_left, real_inner_self_eq_norm_sq] at e1
    exact e1.symm
  rw [h1, h2]
  simp only [h3, intervalIntegral.integral_neg, neg_lt_zero]
  have hc' : Continuous fun t => ‖(flowR A t : F →L[ℝ] F) k‖ ^ 2 :=
    ((continuous_subtype_val.comp (flowR A).continuous).clm_apply continuous_const).norm.pow 2
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hc'.intervalIntegrable _ _) (fun t _ => ?_) one_pos
  refine pow_pos (norm_pos_iff.2 fun h => h0 ?_) 2
  have e2 := congrArg (fun B : F →L[ℝ] F => B k) (congrArg Subtype.val (inv_mul_cancel (flowR A t)))
  change (((flowR A t)⁻¹ : Sp J) : F →L[ℝ] F) ((flowR A t : F →L[ℝ] F) k) = k at e2
  rw [h, map_zero] at e2; exact e2.symm

/-- **The index jumps by `dim ker(Φ_A(1) - 1)`** from `A - ε J₀` to `A + ε J₀`. -/
theorem loopCz_crossing (A : SymmLoop J) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (h : (A.shift ε).Nondeg) (h' : (A.shift (-ε)).Nondeg),
    (A.shift ε).cz h - (A.shift (-ε)).cz h' = finrank ℝ (LinearMap.ker ((flowArc A 1 : F →L[ℝ] F) - 1).toLinearMap) := by
  have e1 : ∀ B : SymmLoop J, (flowR B 1 : F →L[ℝ] F) = flowArc B 1 := fun B => congrArg Subtype.val (flowR_coe B 1)
  obtain ⟨g, N, hg, h1, h2⟩ := theta_jump (J := J) (M := fun ε => (flowR (A.shift ε) 1 : F →L[ℝ] F)) (fun ε => (flowR (A.shift ε) 1).2)
    (hasDerivAt_flow_shift A) fun k hk hk0 => by
      rw [shift_zero] at hk; exact inner_J_flow A hk hk0
  rw [shift_zero] at h1
  set d := finrank ℝ (LinearMap.ker ((flowR A 1 : F →L[ℝ] F) - 1).toLinearMap) with hd
  have hd' : finrank ℝ (LinearMap.ker ((flowArc A 1 : F →L[ℝ] F) - 1).toLinearMap) = d := by rw [hd, e1]
  set W : ℝ → ℝ := fun ε => circleVar fun t => rho (flowArc (A.shift ε) t)
  have hW : Continuous W := by
    refine continuous_circleVar (H := fun p : ℝ × I => rho (flowArc (A.shift p.1) p.2)) (continuous_rho.comp ?_)
    exact ContinuousEval.continuous_eval.comp ((continuous_flowArc.comp ((continuous_shift A).comp continuous_fst)).prodMk continuous_snd)
  have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg (G := ℝ)).tendsto 0
  have h3 : Tendsto (fun ε => (2 * W ε - g ε) - (2 * W (-ε) - g (-ε))) (𝓝 0) (𝓝 0) := by
    have h4 : Tendsto (fun ε => 2 * W ε - g ε) (𝓝 0) (𝓝 (2 * W 0 - g 0)) := ((hW.tendsto 0).const_mul 2).sub hg
    simpa using h4.sub (h4.comp hneg)
  have h5 := (h3.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [h1, h2, h5] with ε a1 a2 a3 h h'
  have b1 := a1 (by rw [e1]; exact h)
  have b2 := a2 (by rw [e1]; exact h')
  rw [e1] at b1 b2
  have c1 : ((A.shift ε).cz h : ℝ) = 2 * W ε - 2 * theta (cayleyS J (flowArc (A.shift ε) 1 : F →L[ℝ] F)) := coe_cz _
  have c2 : ((A.shift (-ε)).cz h' : ℝ) = 2 * W (-ε) - 2 * theta (cayleyS J (flowArc (A.shift (-ε)) 1 : F →L[ℝ] F)) := coe_cz _
  rw [hd']
  rw [dist_zero_right, Real.norm_eq_abs] at a3
  have c3 : (((A.shift ε).cz h - (A.shift (-ε)).cz h' - d : ℤ) : ℝ) = (2 * W ε - g ε) - (2 * W (-ε) - g (-ε)) := by
    push_cast
    rw [c1, c2, b1, b2]; ring
  rw [← c3, ← Int.cast_abs] at a3
  have c4 : |(A.shift ε).cz h - (A.shift (-ε)).cz h' - d| < 1 := by exact_mod_cast a3
  linarith [Int.abs_lt_one_iff.1 c4]

end SFT
