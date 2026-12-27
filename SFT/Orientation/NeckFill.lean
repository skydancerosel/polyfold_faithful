import SFT.Orientation.NeckAlgebra

/-!
# The filled operator in the necks satisfies `FillNecks`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lemma 18.13, §18.3 and §22; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3–4.5 (for nodes).

* `FillNecks.lift`: from a space of sections to a space with finitely many more parameters.
* `exists_core_one`, `ev_cr_cut`: `D (1 - e r) h` is zero in the necks for large `s`.
* **`fillNecks_sections`**: for a family of points with all gluing parameters `≠ 0` which tend to `0`, the operators `η' N_v ρ` and `η' Q_a ρ'` in the necks satisfy `FillNecks` for `D + Z`, where `D` is the Cauchy–Riemann operator and `Z` is compact.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (IsCoef IsCoefMat IsSymm IsLoopSmooth kerLoops SmLoop)
open GWMemoir.Neck (stdCutoff isCutoff_stdCutoff IsCutoff glLength glTwist)
open SFT.Glue SFT.Filler
open SFT.Orbit (vecE CRData)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

/-! ## 1. More parameters -/

section Lift

variable {𝒩 : Type*} [Fintype 𝒩] [DecidableEq 𝒩] {X Y W : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)]
variable {E E₁ F F₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
variable {D : ∀ n, (X n × W n) →L[ℝ] Y n} {N : ∀ n, ℝ → X n →L[ℝ] Y n} {ψ : ∀ n, ℝ → X n →L[ℝ] X n} {ψ' : ∀ n, ℝ → Y n →L[ℝ] Y n} {e : ∀ n, X n →L[ℝ] E} {e' : ∀ n, Y n →L[ℝ] F} {r : ∀ n, E →L[ℝ] X n} {r' : ∀ n, F →L[ℝ] Y n}
variable {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} {A : ι → 𝒩 → E →L[ℝ] F} {Q : ι → 𝒩 → F →L[ℝ] F}

/-- **`FillNecks` for a larger space**: `j` is a map of the sections to the larger space, `q` a left inverse of `j` on the sections near the ends, `i` a change of the space of the values, and the operator `T₁` on the larger space is `i T q` up to a compact operator. -/
theorem FillNecks.lift {T : E →L[ℝ] F} (h : FillNecks T D N ψ ψ' e e' r r' l R A Q) {T₁ : E₁ →L[ℝ] F₁} (j : E →L[ℝ] E₁) (q : E₁ →L[ℝ] E) (i : F ≃L[ℝ] F₁) (hq : ∀ n x, q (j (e n x)) = e n x) (hT : IsCompactOperator (T₁ - (i : F →L[ℝ] F₁) ∘L T ∘L q)) :
    FillNecks T₁ D N ψ ψ' (fun n => j ∘L e n) (fun n => (i : F →L[ℝ] F₁) ∘L e' n) (fun n => r n ∘L q) (fun n => r' n ∘L (i.symm : F₁ →L[ℝ] F)) l R (fun k n => (i : F →L[ℝ] F₁) ∘L A k n ∘L q)
      fun k n => (i : F →L[ℝ] F₁) ∘L Q k n ∘L (i.symm : F₁ →L[ℝ] F) where
  alg := h.alg.mono fun k a => {
    idem := fun n y => by change i (Q k n (i.symm (i (Q k n (i.symm y))))) = i (Q k n (i.symm y)); rw [i.symm_apply_apply, a.idem]
    range_Q := fun n y => by change i (e' n (r' n (i.symm (i (Q k n (i.symm y)))))) = i (Q k n (i.symm y)); rw [i.symm_apply_apply, a.range_Q]
    range_A := fun n v => by change i (e' n (r' n (i.symm (i (A k n (q v)))))) = i (A k n (q v)); rw [i.symm_apply_apply, a.range_A]
    Q_A := fun n m hnm v => by change i (Q k n (i.symm (i (A k m (q v))))) = 0; rw [i.symm_apply_apply, a.Q_A n m hnm, map_zero]
    A_res := fun n v => by change i (A k n (q (j (e n (r n (q v)))))) = i (A k n (q v)); rw [hq, a.A_res]
    A_cut := fun n x => by change i (A k n (q (j (e n (ψ n (R k n) x))))) = i (A k n (q (j (e n x)))); rw [hq, hq, a.A_cut]
    cut_A := fun n v => by change ψ' n (R k n) (r' n (i.symm (i (A k n (q v))))) = r' n (i.symm (i (A k n (q v)))); rw [i.symm_apply_apply, a.cut_A]
    Q_cut := fun n y => by change i (Q k n (i.symm (i (e' n (ψ' n (R k n) y))))) = i (Q k n (i.symm (i (e' n y)))); rw [i.symm_apply_apply, i.symm_apply_apply, a.Q_cut]
    cut_Q := fun n y => by change ψ' n (R k n) (r' n (i.symm (i (Q k n (i.symm y))))) = r' n (i.symm (i (Q k n (i.symm y)))); rw [i.symm_apply_apply, a.cut_Q]
    Q_col := fun n w => by change i (Q k n (i.symm (i (e' n (D n (0, w)))))) = 0; rw [i.symm_apply_apply, a.Q_col, map_zero]
    Q_model := fun n x => by change i (Q k n (i.symm (i (e' n (D n (ψ n (R k n) x, 0)))))) = i (Q k n (i.symm (i (e' n (D n (x, 0)))))); rw [i.symm_apply_apply, i.symm_apply_apply, a.Q_model] }
  bound := by
    obtain ⟨C, hC⟩ := h.bound
    refine ⟨‖(i : F →L[ℝ] F₁)‖ * (C * ‖(i.symm : F₁ →L[ℝ] F)‖), hC.mono fun k hk n => ?_⟩
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hk n) (norm_nonneg _))) (norm_nonneg _))
  lim := fun n y => by
    have := (i.continuous.tendsto 0).comp (h.lim n (i.symm y))
    rwa [map_zero] at this
  res := fun n => by
    obtain ⟨C, hC⟩ := h.bound
    have hK : IsCompactOperator ((i.symm : F₁ →L[ℝ] F) ∘L (T₁ - (i : F →L[ℝ] F₁) ∘L T ∘L q)) := hT.clm_comp (i.symm : F₁ →L[ℝ] F)
    have t1 := tendsto_comp_compact_left (hC.mono fun k hk => hk n) (h.lim n) hK
    have t2 := ((h.res n).mul_const ‖q‖).const_mul ‖(i : F →L[ℝ] F₁)‖
    have t3 := (t1.mul_const ‖ContinuousLinearMap.id ℝ E₁ - (j ∘L e n) ∘L r n ∘L q‖).const_mul ‖(i : F →L[ℝ] F₁)‖
    have t4 := t2.add t3
    simp only [zero_mul, mul_zero, add_zero] at t4
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) t4
    have e1 : (((i : F →L[ℝ] F₁) ∘L Q k n ∘L (i.symm : F₁ →L[ℝ] F)) ∘L T₁) ∘L (ContinuousLinearMap.id ℝ E₁ - (j ∘L e n) ∘L r n ∘L q) =
        (i : F →L[ℝ] F₁) ∘L (((Q k n ∘L T) ∘L (ContinuousLinearMap.id ℝ E - e n ∘L r n)) ∘L q) +
          (i : F →L[ℝ] F₁) ∘L ((Q k n ∘L (i.symm : F₁ →L[ℝ] F) ∘L (T₁ - (i : F →L[ℝ] F₁) ∘L T ∘L q)) ∘L (ContinuousLinearMap.id ℝ E₁ - (j ∘L e n) ∘L r n ∘L q)) := ContinuousLinearMap.ext fun v => by
      set v' := v - j (e n (r n (q v))) with hv'
      have e2 : q v' = q v - e n (r n (q v)) := by rw [hv', map_sub, hq]
      change i (Q k n (i.symm (T₁ v'))) = i (Q k n (T (q v - e n (r n (q v))))) + i (Q k n (i.symm (T₁ v' - i (T (q v')))))
      rw [← e2, map_sub i.symm (T₁ v'), i.symm_apply_apply, map_sub (Q k n), map_sub i, add_sub_cancel]
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
  near := fun n => (h.near n).congr fun k => by
    refine congrArg norm (congrArg (· - _) (ContinuousLinearMap.ext fun x => ?_))
    change r' n (A k n (e n x)) = r' n (i.symm (i (A k n (q (j (e n x))))))
    rw [hq, i.symm_apply_apply]

end Lift

/-! ## 2. The operator off the ends -/

/-- The length of the neck tends to `∞` if the gluing parameter tends to `0`. -/
theorem tendsto_glLength_of {ι : Type*} {l : Filter ι} {a : ι → ℂ} (h0 : ∀ᶠ i in l, a i ≠ 0) (ha : Tendsto a l (𝓝 0)) : Tendsto (fun i => glLength (a i)) l atTop := by
  have h1 : Tendsto (fun i => ‖a i‖) l (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨by simpa using ha.norm, h0.mono fun k h => norm_pos_iff.2 h⟩
  exact tendsto_atTop_add_const_right _ (-Real.exp 1) (Real.tendsto_exp_atTop.comp (tendsto_inv_nhdsGT_zero.comp h1))

section Main

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}

/-- The operator of a function which is zero near a point. -/
theorem cr_eventually_zero {h : X.S → F} {y : X.S} (hh : h =ᶠ[𝓝 y] fun _ => 0) : B.cr A h y = 0 := by
  by_cases hy : y ∈ W.pts
  · exact B.cr_pt A h hy
  have h1 : X.d h y = 0 := (hh.mfderiv_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, F))).trans mfderiv_const
  refine ContinuousLinearMap.ext fun v => ?_
  rw [B.cr_off A h hy, _root_.add_apply, B.dbar_apply h hy, h1, hh.self_of_nhds]
  simp

variable {𝒩 : Type} [Fintype 𝒩] {ι : Type} [Fintype ι] (𝒮 : NeckSystem B A 𝒩 ι) {ℓ m : ℕ} {hℓ : 2 ≤ ℓ} {hB : B.IsMatched} (n : 𝒩)
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} (T : PairFrame B A J₀ ((𝒮.𝓔 n).x true) ((𝒮.𝓔 n).x false) ((𝒮.𝓔 n).φ true) ((𝒮.𝓔 n).φ false))
  {C₁ : T.Φ₁.EndCut} {C₂ : T.Φ₂.EndCut} (c₁ : C₁.χ.χ T.Φ₁.x = 1) (c₂ : C₂.χ.χ T.Φ₂.x = 1) {d : ℝ} {hd : 0 ≤ d}
  (T₁ : EndTriple T.Φ₁ C₁ hB hℓ m hd) (T₂ : EndTriple T.Φ₂ C₂ hB hℓ m hd) (Q₁ : EndRes T.Φ₁ C₁ hℓ m hd) (Q₂ : EndRes T.Φ₂ C₂ hℓ m hd)

include c₁ c₂ in
/-- `χ₁² + χ₂² = 1` near the points of the two discs with large `s`. -/
theorem exists_core_one : ∃ s : ℝ, ∀ b (p : ℝ × ℝ), s ≤ p.1 → ∀ᶠ z in 𝓝 (X.polar ((𝒮.𝓔 n).φ b) p), C₁.χ.χ z * C₁.χ.χ z + C₂.χ.χ z * C₂.χ.χ z = 1 := by
  have x1 : T.Φ₁.x ∈ W.pts := by rw [T.at₁]; exact (𝒮.𝓔 n).mem true
  have x2 : T.Φ₂.x ∈ W.pts := by rw [T.at₂]; exact (𝒮.𝓔 n).mem false
  have ne : T.Φ₁.x ≠ T.Φ₂.x := by rw [T.at₁, T.at₂]; exact pairEnds_ne
  have z1 : C₂.χ.χ T.Φ₁.x = 0 := image_eq_zero_of_notMem_tsupport fun h => ne (T.Φ₂.pt _ (C₂.χ.supp h) x1)
  have z2 : C₁.χ.χ T.Φ₂.x = 0 := image_eq_zero_of_notMem_tsupport fun h => ne (T.Φ₁.pt _ (C₁.χ.supp h) x2).symm
  have e1 : ∀ᶠ z in 𝓝 T.Φ₁.x, C₁.χ.χ z * C₁.χ.χ z + C₂.χ.χ z * C₂.χ.χ z = 1 := by
    filter_upwards [C₁.χ.near _ x1, C₂.χ.near _ x1] with z h1 h2
    rw [h1, h2, c₁, z1]; ring
  have e2 : ∀ᶠ z in 𝓝 T.Φ₂.x, C₁.χ.χ z * C₁.χ.χ z + C₂.χ.χ z * C₂.χ.χ z = 1 := by
    filter_upwards [C₁.χ.near _ x2, C₂.χ.near _ x2] with z h1 h2
    rw [h1, h2, c₂, z2]; ring
  obtain ⟨s₁, h₁⟩ := T.Φ₁.exists_ge (eventually_mem_nhds_iff.2 e1)
  obtain ⟨s₂, h₂⟩ := T.Φ₂.exists_ge (eventually_mem_nhds_iff.2 e2)
  refine ⟨max s₁ s₂, fun b p hp => ?_⟩
  cases b
  · have h3 := (h₂ (p.1, p.2 - T.ϑ₂) ((le_max_right _ _).trans hp)).2.1
    rw [T.chart₂, polar_rotChart] at h3
    simp only [sub_add_cancel] at h3
    exact h3
  · have h3 := (h₁ (p.1, p.2 - T.ϑ₁) ((le_max_left _ _).trans hp)).2.1
    rw [T.chart₁, polar_rotChart] at h3
    simp only [sub_add_cancel] at h3
    exact h3

variable {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)} (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)

include c₁ c₂ hD in
/-- **`D (h - e r h)` is zero in the neck** for large `s`. -/
theorem ev_cr_cut : ∃ s : ℝ, ∀ b (p : ℝ × ℝ), 0 < p.1 → s ≤ p.1 → ∀ h : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, B.ev hℓ m (X.polar ((𝒮.𝓔 n).φ b) p) (D m (h - T₁.pairE T₂ (T₁.pairR T₂ h))) = 0 := by
  obtain ⟨s, hs⟩ := exists_core_one 𝒮 n T c₁ c₂
  refine ⟨s, fun b p hp0 hp h => ?_⟩
  rw [hD]
  refine cr_eventually_zero ?_
  filter_upwards [hs b p hp, EndSystem.eventually_notMem (((𝒮.𝓔 n).disk b).polar_notMem hp0.le)] with z h1 h2
  rw [map_sub, sev_pairE_pairR T₁ T₂ h h2, h1, one_smul, sub_self]

end Main

/-! ## 3. All necks -/

section All

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {𝒩 : Type} [Fintype 𝒩] [DecidableEq 𝒩] {ι : Type} [Fintype ι] {𝒮 : NeckSystem B A 𝒩 ι} {ℓ m : ℕ} {hℓ : 2 ≤ ℓ} {hB : B.IsMatched}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V}
  (T : ∀ n, PairFrame B A J₀ ((𝒮.𝓔 n).x true) ((𝒮.𝓔 n).x false) ((𝒮.𝓔 n).φ true) ((𝒮.𝓔 n).φ false)) [∀ n, FiniteDimensional ℝ (kerLoops J₀ (T n).S.1)]
  {C₁ : ∀ n, (T n).Φ₁.EndCut} {C₂ : ∀ n, (T n).Φ₂.EndCut} (c₁ : ∀ n, (C₁ n).χ.χ (T n).Φ₁.x = 1) (c₂ : ∀ n, (C₂ n).χ.χ (T n).Φ₂.x = 1) {d : 𝒩 → ℝ} {hd : ∀ n, 0 ≤ d n}
  (T₁ : ∀ n, EndTriple (T n).Φ₁ (C₁ n) hB hℓ m (hd n)) (T₂ : ∀ n, EndTriple (T n).Φ₂ (C₂ n) hB hℓ m (hd n)) (Q₁ : ∀ n, EndRes (T n).Φ₁ (C₁ n) hℓ m (hd n)) (Q₂ : ∀ n, EndRes (T n).Φ₂ (C₂ n) hℓ m (hd n))
  (M : ∀ n, NeckMaps hB (𝒮.𝒯 n) hℓ (𝒮.h0 n) (𝒮.hmono n)) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {κ P' : 𝒩 → Type} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)] [∀ n, NormedAddCommGroup (P' n)] [∀ n, NormedSpace ℝ (P' n)] [∀ n, FiniteDimensional ℝ (P' n)] {N : ∀ n, NeckData (P' n) (Option ι) (κ n)} {Dx Dy : ∀ n, CRData (P' n) ι} (h0 : ∀ n, 0 < 𝒮.δ n 0)
  {τ : 𝒩 → ℝ} (hC : ∀ n, IsCRNeck (N n) (Dx n) (Dy n) (τ n)) (hc : ∀ n, IsNeckCoef (N n) (Dx n)) (𝔏 : ∀ n, LoopReading (N n) 0 J₀ (T n).S (-(T n).ϑ₁)) (hL : ∀ n, ReadLim (𝒮.𝒯 n) (T n) (𝔏 n).F)
  {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)} (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)

include c₁ c₂ hC hc hL hD in
/-- **The operators in the necks satisfy `FillNecks`.** `v_i` is a family of parameters of the necks which tends to `0`; all gluing parameters are `≠ 0`, the loops `X_j`, `Y_j` are those at `0`, and the rotation of the gluing is the sum of the two rotations of the frames modulo `1`. -/
theorem fillNecks_sections {I : Type*} {l : Filter I} {v : I → ∀ n, P' n} (h1 : ∀ n, (0 : P' n) ∈ (N n).D) (ha0 : ∀ n, (N n).a 0 = 0) (hv0 : ∀ n, Tendsto (fun i => v i n) l (𝓝 0))
    (hv : ∀ n, ∀ᶠ i in l, v i n ∈ (N n).D ∩ (N n).C ∧ (N n).a (v i n) ≠ 0 ∧ (∀ a b t, (N n).Xx.B a b (v i n, t) = (N n).Xx.B a b (0, t)) ∧ (∀ a b t, (N n).Yx.B a b (v i n, t) = (N n).Yx.B a b (0, t)) ∧ ∃ k : ℤ, glTwist ((N n).a (v i n)) = (T n).ϑ₁ + (T n).ϑ₂ + k)
    {Z : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] (B.sp ℓ hℓ) m} (hZ : IsCompactOperator Z) :
    FillNecks (D m + Z) (fun n => modL (J := J₀) (Mdl.bas V) (ℓ + m) (hd n) (T n).S.2.1 (T n).S.2.2)
      (fun n R => loc R (nN (k := ℓ + m) (hδ := hd n) (neckMatrix_cut hβ) (Mdl.bas V) (T n).S.2.2 ((𝔏 n).lamF (ℓ + m + 1) (by omega) (hd n))))
      (fun n => cutE (finrank ℝ V) (ℓ + m + 1) (hd n) isEndCut_endCut) (fun n => cutE (finrank ℝ V) (ℓ + m) (hd n) isEndCut_endCut) (fun n => (T₁ n).pairE (T₂ n)) (fun n => (T₁ n).pairF (T₂ n)) (fun n => (T₁ n).pairR (T₂ n)) (fun n => (Q₁ n).pairQ (Q₂ n))
      l (fun i n => glLength ((N n).a (v i n)) / 2) (fun i n => ordS 𝒮 m n (M n) hβ (N n) (Dx n) (Dy n) (h0 n) (v i n)) fun i n => chgS 𝒮 m n (M n) hβ ((N n).a (v i n)) := by
  have hR : ∀ n, Tendsto (fun i => glLength ((N n).a (v i n))) l atTop := fun n => by
    have c : ContinuousAt (N n).a 0 := (N n).smooth_a.continuousOn.continuousAt ((N n).isOpen_D.mem_nhds (h1 n))
    refine tendsto_glLength_of ((hv n).mono fun i h => h.2.1) ?_
    have := c.tendsto.comp (hv0 n)
    rwa [ha0 n] at this
  have hR2 : ∀ n, Tendsto (fun i => glLength ((N n).a (v i n)) / 2) l atTop := fun n => (hR n).atTop_div_const two_pos
  have hb : ∃ C : ℝ, ∀ᶠ i in l, ∀ n, ‖chgS (hB := hB) (hℓ := hℓ) 𝒮 m n (M n) hβ ((N n).a (v i n))‖ ≤ C := by
    choose C hC hC' using fun n => exists_chgOp_bound (ℓ := ℓ) hβ (N n) (𝒮.h0 n) (𝒮.hmono n) (h1 n) m
    refine ⟨∑ n, ‖(M n).η' m‖ * (C n * ‖(M n).ρ' m‖), (eventually_all.2 fun n => (hv0 n).eventually (hC' n)).mono fun i hi n => ?_⟩
    have h2 : ‖chgS (hB := hB) (hℓ := hℓ) 𝒮 m n (M n) hβ ((N n).a (v i n))‖ ≤ ‖(M n).η' m‖ * (C n * ‖(M n).ρ' m‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hi n) (norm_nonneg _))) (norm_nonneg _))
    exact h2.trans (Finset.single_le_sum (f := fun n => ‖(M n).η' m‖ * (C n * ‖(M n).ρ' m‖)) (fun n _ => mul_nonneg (norm_nonneg _) (mul_nonneg (hC n).le (norm_nonneg _))) (Finset.mem_univ n))
  have hlim : ∀ n (y : (B.sp ℓ hℓ) m), Tendsto (fun i => chgS (hB := hB) (hℓ := hℓ) 𝒮 m n (M n) hβ ((N n).a (v i n)) y) l (𝓝 0) := fun n y => by
    have h2 := (tendsto_chgOp (ℓ := ℓ) hβ (N n) (𝒮.h0 n) (𝒮.hmono n) (h1 n) (ha0 n) m ((M n).ρ' m y)).comp (hv0 n)
    have h3 := (((M n).η' m).continuous.tendsto 0).comp h2
    rwa [map_zero] at h3
  refine ⟨?_, hb, hlim, fun n => ?_, fun n => ?_⟩
  · choose L hL' using fun n => exists_neckAlgOne 𝒮 n (M n) hβ (h0 n) (hC n) (hc n) (T n) (c₁ n) (c₂ n) (T₁ n) (T₂ n) (Q₁ n) (Q₂ n)
    filter_upwards [eventually_all.2 hv, eventually_all.2 fun n => (hR2 n).eventually_ge_atTop (L n)] with i h2 h3
    refine neckAlg_of_one (fun n => hL' n _ (h2 n).1 (h2 n).2.1 (h3 n)) fun n k hnk w => ?_
    have h5 : ∀ y, (M n).ρ' m ((M k).η' m y) = 0 := fun y =>
      (𝒮.necks M (P := fun _ => Unit) fun _ _ => ScOperator.zeroOp _ _).disj' n k hnk m y
    refine (congrArg (fun z => (M n).η' m (chgOp (𝒮.h0 n) (𝒮.hmono n) hβ ((N n).a (v i n)) m z)) (h5 _)).trans ?_
    change (M n).η' m (chgOp (𝒮.h0 n) (𝒮.hmono n) hβ ((N n).a (v i n)) m 0) = 0
    rw [map_zero, map_zero]
  · obtain ⟨s, hs⟩ := ev_cr_cut (m := m) 𝒮 n (T n) (c₁ n) (c₂ n) (T₁ n) (T₂ n) hD
    have t1 := (tendsto_comp_compact_left (hb.choose_spec.mono fun i hi => hi n) (hlim n) hZ).mul_const ‖ContinuousLinearMap.id ℝ _ - (T₁ n).pairE (T₂ n) ∘L (T₁ n).pairR (T₂ n)‖
    rw [zero_mul] at t1
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t1
    filter_upwards [hv n, (hR2 n).eventually_ge_atTop (|s| + 6)] with i hi hRi
    refine le_trans (le_of_eq (congrArg norm (ContinuousLinearMap.ext fun h => ?_))) (ContinuousLinearMap.opNorm_comp_le _ _)
    have ha' : ‖(N n).a (v i n)‖ < 1 / 4 := (N n).small _ hi.1.1
    set h' := h - (T₁ n).pairE (T₂ n) ((T₁ n).pairR (T₂ n) h)
    have e : chgS (hB := hB) (hℓ := hℓ) 𝒮 m n (M n) hβ ((N n).a (v i n)) (D m h') = 0 := by
      refine (chg_congr 𝒮 n (M n) hβ hi.2.1 ha' (by linarith [abs_nonneg s]) (ξ' := 0) fun b p hp hp' => ?_).trans (map_zero _)
      rw [hs b p hp (by linarith [le_abs_self s]) h, map_zero]
    change chgS (hB := hB) (hℓ := hℓ) 𝒮 m n (M n) hβ ((N n).a (v i n)) (D m h' + Z h') = chgS (hB := hB) (hℓ := hℓ) 𝒮 m n (M n) hβ ((N n).a (v i n)) (Z h')
    rw [map_add, e, zero_add]
  · exact tendsto_neck_frame (h0 := h0 n) hβ (hC n) (hc n) (T n) (c₁ n) (c₂ n) (T₁ n) (T₂ n) (Q₁ n) (Q₂ n) (M n) (𝔏 n) (hL n) (hv n) (hR n)

end All

end SFT.Orientation
