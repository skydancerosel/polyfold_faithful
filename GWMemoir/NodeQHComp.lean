import GWMemoir.NcAnyCompH
import GWMemoir.AreaRClass
import GWMemoir.NodeQReg

/-!
# The class `(k, δ)` and local `H^k` do not depend on the chart of the target

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1 and 1.4
(pp. 3–4): the class `(k, δ)` of a map `u : S → Q` at a nodal point, and its local class `H^k`
at the other points, are read in a chart of `Q` around the value of `u`; the library reads them
in `extChartAt (u x)`.  For maps of the form `u = φ_q⁻¹ ∘ V`, with `V : S → E` read in the chart
`φ_q` at a given `q`, this file moves both classes from the chart `φ_q` to the chart at `u(x)`.
The transition map `τ = φ_{u(x)} ∘ φ_q⁻¹` is smooth near `V(x)`, and the classes are preserved by
the composition `w ↦ G(w)` with smooth functions of several variables, `k ≥ 3`
(`GWMemoir.NcAnyCompH`, the composition used for the Cauchy–Riemann section).

* `nodeQH_memH_comp`: for `k ≥ 3`, `δ ≥ 0`, `G : (ι → ℝ) → ℝ` smooth with `G 0 = 0` and
  continuous bounded functions `F_l` of class `H^{k,δ}`, `G(F_1, …, F_n) ∈ H^{k,δ}`.
* `nodeQH_exists_ext`: a function `g` smooth on an open `U ∋ y₀` is, near `y₀`, read through
  coordinates as a smooth bounded `G` on `ℝⁿ` with `G 0 = 0`:
  `G(L w) = g(y₀ + w) - g(y₀)` for `‖w‖ < ε`, `ε` independent of `g`.
* **`nodeQH_isClassNear`**: on any noded surface, if `V` is continuous with values in the target
  of `φ_q` and of class `(k, δ)` at `x`, `k ≥ 3`, `δ ≥ 0`, then `φ_q⁻¹ ∘ V` is of class `(k, δ)`
  at `x` in the library's sense (the chart of `Q` at `φ_q⁻¹(V(x))`).
* `nodeQH_sobInvAt_comp`: the local class `SobInvAt` of `GWMemoir.SobInvChart` is preserved by
  a map `T` smooth near the value, `k ≥ 3`: the cut-offs at scale `ε` are read from those at
  scale `√2 ε` through the dilation `Θ` of the disc (`sobInv_good_op`).
* **`nodeQH_isHlocNear`**: on a noded surface whose charts are onto `ℝ²`, if `V` is continuous
  with values in the target of `φ_q` and of class `H^k_loc` at `x`, `k ≥ 3`, then so is
  `φ_q⁻¹ ∘ V`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Composition with a smooth function of several variables -/

/-- **`G(F_1, …, F_n) ∈ H^{k,δ}`** for `k ≥ 3`, `δ ≥ 0`, `G` smooth with `G 0 = 0` and
continuous bounded `F_l ∈ H^{k,δ}`. -/
theorem nodeQH_memH_comp {ι : Type} [Fintype ι] {k : ℕ} (hk : 3 ≤ k) {δ : ℝ}
    (hδ : 0 ≤ δ) {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (hG0 : G 0 = 0)
    {F : ι → ℝ × ℝ → ℝ} (hFc : ∀ l, Continuous (F l)) (hFb : ∀ l, ∃ M, ∀ p, |F l p| ≤ M)
    (hF : ∀ l, MemH k δ (F l)) : MemH k δ fun p => G fun l => F l p := by
  classical
  have hL : ∀ l, MemLp (F l) 2 cyl := fun l =>
    AreaR.areaR_memLp hδ (hFc l) (hFb l).choose_spec (hF l)
  have hmem : ∀ l, (hL l).toLp (F l) ∈ Hsub k hδ := fun l a b hab => by
    obtain ⟨g, hg, hgw⟩ := hF l a b hab
    exact ⟨g, hg.congr_ae (hL l).coeFn_toLp.symm (ae_eq_refl _), hgw⟩
  let u : ι → H k hδ := fun l => (⟨(hL l).toLp (F l), hmem l⟩ : Hsub k hδ)
  have hu : ∀ l, (H.val (u l) : ℝ × ℝ → ℝ) =ᵐ[cyl] F l := fun l => (hL l).coeFn_toLp
  have hall : ∀ᵐ p ∂cyl, ∀ l, H.val (u l) p = F l p := ae_all_iff.2 hu
  have hw := NcAny.val_compHV hk hδ hG hG0 u
  refine memH_congr (H.toSub (NcAny.compHV hk hδ hG hG0 u)).2 ?_
  filter_upwards [hw, hall] with p h1 h2
  change H.val (NcAny.compHV hk hδ hG hG0 u) p = _
  rw [h1]
  exact congrArg G (funext h2)

/-! ## 2. Local smooth functions in coordinates -/

section Ext

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι]

/-- `∑_l y_l²`. -/
def nodeQH_sq (y : ι → ℝ) : ℝ := ∑ l, y l ^ 2

lemma nodeQH_contDiff_sq : ContDiff ℝ ∞ (nodeQH_sq (ι := ι)) := by
  unfold nodeQH_sq
  exact ContDiff.sum fun l _ => (contDiff_apply ℝ ℝ l).pow 2

lemma nodeQH_sq_le (y : ι → ℝ) (l : ι) : y l ^ 2 ≤ nodeQH_sq y :=
  Finset.single_le_sum (f := fun l => y l ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ l)

lemma nodeQH_sq_le_card (y : ι → ℝ) : nodeQH_sq y ≤ Fintype.card ι * ‖y‖ ^ 2 := by
  unfold nodeQH_sq
  calc ∑ l, y l ^ 2 ≤ ∑ _l : ι, ‖y‖ ^ 2 := Finset.sum_le_sum fun l _ => by
        calc y l ^ 2 = |y l| ^ 2 := (sq_abs _).symm
          _ ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _)
              (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y l) 2
    _ = _ := by simp

lemma nodeQH_abs_le_of_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : |a| ≤ b := by
  rw [← Real.sqrt_sq hb, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h

/-- **Local smooth functions as smooth bounded functions of the coordinates**: for an open
`U ∋ y₀` and coordinates `L : E ≃ ℝ^ι`, there is `ε > 0` with `y₀ + w ∈ U` for `‖w‖ < ε`, and
every `g` smooth on `U` agrees, near `y₀`, with a smooth bounded `G` on `ℝ^ι` with `G 0 = 0`:
`G(L w) = g(y₀ + w) - g(y₀)` for `‖w‖ < ε`. -/
theorem nodeQH_exists_ext (L : E ≃L[ℝ] (ι → ℝ)) {U : Set E} (hU : IsOpen U) {y₀ : E}
    (hy₀ : y₀ ∈ U) : ∃ ε > 0, (∀ w : E, ‖w‖ < ε → y₀ + w ∈ U) ∧
      ∀ g : E → ℝ, (∀ y ∈ U, ContDiffAt ℝ ∞ g y) → ∃ G : (ι → ℝ) → ℝ, ContDiff ℝ ∞ G ∧
        G 0 = 0 ∧ (∃ M, ∀ y, |G y| ≤ M) ∧ ∀ w : E, ‖w‖ < ε → G (L w) = g (y₀ + w) - g y₀ := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU y₀ hy₀
  set C : ℝ := ‖(L.symm : (ι → ℝ) →L[ℝ] E)‖ + 1 with hC
  have hC1 : 1 ≤ C := by have := norm_nonneg (L.symm : (ι → ℝ) →L[ℝ] E); linarith
  set ρ : ℝ := r / (2 * C) with hρ
  have hρ0 : 0 < ρ := div_pos hr (by linarith)
  set D : ℝ := ((Fintype.card ι : ℝ) + 1) * (‖(L : E →L[ℝ] (ι → ℝ))‖ + 1) with hD
  have hD1 : 1 ≤ D := by
    have h1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) + 1 := by
      have := (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _); linarith
    have h2 : (1 : ℝ) ≤ ‖(L : E →L[ℝ] (ι → ℝ))‖ + 1 := by
      have := norm_nonneg (L : E →L[ℝ] (ι → ℝ)); linarith
    rw [hD]
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul h1 h2 zero_le_one (by linarith)
  set ε : ℝ := min r (ρ / D) with hε
  have hε0 : 0 < ε := lt_min hr (div_pos hρ0 (by linarith))
  -- points of `O = {∑ y² < 3ρ²}` land in `U`
  have hO : ∀ y : ι → ℝ, nodeQH_sq y < 3 * ρ ^ 2 → y₀ + L.symm y ∈ U := fun y hy => by
    refine hrU ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hyl : ∀ l, ‖y l‖ ≤ 2 * ρ := fun l => by
      have h := nodeQH_sq_le y l
      rw [Real.norm_eq_abs]
      exact nodeQH_abs_le_of_sq (by linarith) (by nlinarith)
    have hy' : ‖y‖ ≤ 2 * ρ := (pi_norm_le_iff_of_nonneg (by linarith)).2 hyl
    calc ‖L.symm y‖ = ‖(L.symm : (ι → ℝ) →L[ℝ] E) y‖ := rfl
      _ ≤ ‖(L.symm : (ι → ℝ) →L[ℝ] E)‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C - 1) * (2 * ρ) := mul_le_mul (by linarith) hy' (norm_nonneg _) (by linarith)
      _ < C * (2 * ρ) := by nlinarith
      _ = r := by rw [hρ]; field_simp
  -- small `w` has small coordinates
  have hW : ∀ w : E, ‖w‖ < ε → nodeQH_sq (L w) < ρ ^ 2 := fun w hw => by
    have hw' : ‖w‖ < ρ / D := lt_of_lt_of_le hw (min_le_right _ _)
    have hLw : ‖L w‖ ≤ ‖(L : E →L[ℝ] (ι → ℝ))‖ * ‖w‖ := (L : E →L[ℝ] (ι → ℝ)).le_opNorm w
    have hn : 0 ≤ ‖(L : E →L[ℝ] (ι → ℝ))‖ := norm_nonneg _
    have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h1 : ‖L w‖ * D ≤ ρ * (‖(L : E →L[ℝ] (ι → ℝ))‖ + 1) := by
      have : ‖w‖ * D ≤ ρ := by
        have := (lt_div_iff₀ (by linarith : (0 : ℝ) < D)).1 hw'; linarith
      calc ‖L w‖ * D ≤ ‖(L : E →L[ℝ] (ι → ℝ))‖ * ‖w‖ * D :=
            mul_le_mul_of_nonneg_right hLw (by linarith)
        _ ≤ (‖(L : E →L[ℝ] (ι → ℝ))‖ + 1) * (‖w‖ * D) := by
            nlinarith [norm_nonneg w]
        _ ≤ (‖(L : E →L[ℝ] (ι → ℝ))‖ + 1) * ρ := mul_le_mul_of_nonneg_left this (by linarith)
        _ = _ := mul_comm _ _
    have h2 : ‖L w‖ * ((Fintype.card ι : ℝ) + 1) ≤ ρ := by
      have hpos : 0 < ‖(L : E →L[ℝ] (ι → ℝ))‖ + 1 := by linarith
      rw [hD] at h1
      have : ‖L w‖ * ((Fintype.card ι : ℝ) + 1) * (‖(L : E →L[ℝ] (ι → ℝ))‖ + 1) ≤
          ρ * (‖(L : E →L[ℝ] (ι → ℝ))‖ + 1) := by linarith
      exact le_of_mul_le_mul_right this hpos
    have h3 := nodeQH_sq_le_card (L w)
    have hLn : 0 ≤ ‖L w‖ := norm_nonneg _
    rcases hLn.lt_or_eq with hpos | h0
    · have h4 : (Fintype.card ι : ℝ) * ‖L w‖ ^ 2 < (‖L w‖ * ((Fintype.card ι : ℝ) + 1)) ^ 2 := by
        nlinarith [sq_pos_of_pos hpos]
      have h5 : (‖L w‖ * ((Fintype.card ι : ℝ) + 1)) ^ 2 ≤ ρ ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      linarith
    · rw [← h0] at h3
      have : (0 : ℝ) < ρ ^ 2 := by positivity
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h3
      linarith
  refine ⟨ε, hε0, fun w hw => hrU ?_, fun g hg => ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_lt_of_le hw (min_le_left _ _)
  set χ : (ι → ℝ) → ℝ := fun y => Real.smoothTransition (2 - nodeQH_sq y / ρ ^ 2) with hχ
  set h : (ι → ℝ) → ℝ := fun y => g (y₀ + L.symm y) - g y₀ with hh
  set K : Set (ι → ℝ) := {y | nodeQH_sq y ≤ 2 * ρ ^ 2} with hK
  have hKc : IsClosed K := isClosed_le nodeQH_contDiff_sq.continuous continuous_const
  have hχc : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub
      (nodeQH_contDiff_sq.div_const _))
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hχK : ∀ y ∉ K, χ y = 0 := fun y hy => by
    simp only [hK, mem_ofPred_eq, not_le] at hy
    refine Real.smoothTransition.zero_of_nonpos ?_
    have : 2 < nodeQH_sq y / ρ ^ 2 := (lt_div_iff₀ hρ2).2 (by linarith)
    linarith
  have hhO : ∀ y ∈ {y : ι → ℝ | nodeQH_sq y < 3 * ρ ^ 2}, ContDiffAt ℝ ∞ h y := fun y hy =>
    ((hg _ (hO y hy)).comp y (contDiff_const.add L.symm.contDiff).contDiffAt).sub
      contDiffAt_const
  have hKO : K ⊆ {y : ι → ℝ | nodeQH_sq y < 3 * ρ ^ 2} := fun y hy => by
    simp only [hK, mem_ofPred_eq] at hy ⊢; linarith
  have hGs : ContDiff ℝ ∞ fun y => χ y * h y := nodeQ_contDiff_mul hKc hKO hχc hχK hhO
  refine ⟨fun y => χ y * h y, hGs, by simp [hh], ?_, fun w hw => ?_⟩
  · have hKb : K ⊆ Metric.closedBall 0 (2 * ρ) := fun y hy => by
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun l => ?_
      have h := nodeQH_sq_le y l
      simp only [hK, mem_ofPred_eq] at hy
      rw [Real.norm_eq_abs]
      exact nodeQH_abs_le_of_sq (by linarith) (by nlinarith)
    have hKk : IsCompact K := (isCompact_closedBall 0 (2 * ρ)).of_isClosed_subset hKc hKb
    obtain ⟨M, hM⟩ := hKk.exists_bound_of_continuousOn hGs.continuous.continuousOn
    refine ⟨max M 0, fun y => ?_⟩
    by_cases hy : y ∈ K
    · rw [← Real.norm_eq_abs]; exact (hM y hy).trans (le_max_left _ _)
    · simp only [hχK y hy, zero_mul, abs_zero]; exact le_max_right _ _
  · have hs := hW w hw
    have h1 : χ (L w) = 1 := Real.smoothTransition.one_of_one_le (by
      have : nodeQH_sq (L w) / ρ ^ 2 ≤ 1 := (div_le_one hρ2).2 hs.le
      linarith)
    simp only [h1, one_mul, hh, ContinuousLinearEquiv.symm_apply_apply]

end Ext

/-! ## 3. The class `(k, δ)` at a nodal point -/

section Nodal

/-- Coordinates on a finite-dimensional space. -/
def nodeQH_L (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
  (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- The open set of `E` where the transition `φ_p ∘ φ_q⁻¹` is defined. -/
def nodeQH_U (q p : Q) : Set E :=
  (extChartAt 𝓘(ℝ, E) q).target ∩ (extChartAt 𝓘(ℝ, E) q).symm ⁻¹' (extChartAt 𝓘(ℝ, E) p).source

lemma nodeQH_isOpen_U (q p : Q) : IsOpen (nodeQH_U (E := E) q p) :=
  (continuousOn_extChartAt_symm q).isOpen_inter_preimage (isOpen_extChartAt_target q)
    (isOpen_extChartAt_source p)

/-- **The transition `φ_p ∘ φ_q⁻¹` is smooth** on `nodeQH_U q p`. -/
lemma nodeQH_contDiffAt_T (q p : Q) {y : E} (hy : y ∈ nodeQH_U q p) :
    ContDiffAt ℝ ∞ (fun y => extChartAt 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) q).symm y)) y := by
  have hs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) q).symm y :=
    ((contMDiffOn_extChartAt_symm q) y hy.1).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hy.1)
  have hp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) p)
      ((extChartAt 𝓘(ℝ, E) q).symm y) :=
    contMDiffAt_extChartAt' (by rw [← extChartAt_source (I := 𝓘(ℝ, E))]; exact hy.2)
  exact contMDiffAt_iff_contDiffAt.1 (hp.comp y hs)

lemma nodeQH_mem_U (q : Q) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    y ∈ nodeQH_U q ((extChartAt 𝓘(ℝ, E) q).symm y) :=
  ⟨hy, mem_extChartAt_source _⟩

/-- **The class `(k, δ)` at a nodal point does not depend on the chart of the target**: if
`V : S → E` is continuous, takes its values in the target of `φ_q` and is of class `(k, δ)` at
`x`, `k ≥ 3`, `δ ≥ 0`, then `φ_q⁻¹ ∘ V` is of class `(k, δ)` at `x`, read in the chart of `Q` at
`φ_q⁻¹(V(x))`. -/
theorem nodeQH_isClassNear {m : ℕ} (X : NodalSurface m) {k : ℕ} (hk : 3 ≤ k) {δ : ℝ}
    (hδ : 0 ≤ δ) (q : Q) {V : X.S → E} (hV : Continuous V)
    (hVt : ∀ y, V y ∈ (extChartAt 𝓘(ℝ, E) q).target) {x : X.S}
    (h : X.IsClassNear (E := E) k δ V x) :
    X.IsClassNear (E := E) k δ (fun y => (extChartAt 𝓘(ℝ, E) q).symm (V y)) x := by
  obtain ⟨φ, hφ, s₀, hcond, hH⟩ := h
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] at hH
  set p₀ : Q := (extChartAt 𝓘(ℝ, E) q).symm (V x) with hp₀
  set ψ := extChartAt 𝓘(ℝ, E) p₀ with hψ
  set L := nodeQH_L E with hL
  obtain ⟨ε, hε, hεU, hext⟩ :=
    nodeQH_exists_ext L (nodeQH_isOpen_U q p₀) (nodeQH_mem_U q (hVt x))
  have hx0 : φ x = 0 := hφ.2.1
  have h0t : (0 : ℂ) ∈ φ.target := by rw [← hx0]; exact φ.map_source hφ.1
  have hsymm0 : φ.symm 0 = x := by rw [← hx0]; exact φ.left_inv hφ.1
  have hS : {w : ℂ | w ∈ φ.target ∧ ‖V (φ.symm w) - V x‖ < ε} ∈ 𝓝 (0 : ℂ) := by
    have hc : ContinuousAt (fun w => V (φ.symm w)) 0 :=
      hV.continuousAt.comp (φ.continuousAt_symm h0t)
    have h1 := hc.eventually (Metric.ball_mem_nhds _ hε)
    simp only [hsymm0, dist_eq_norm] at h1
    filter_upwards [φ.open_target.mem_nhds h0t, h1] with w hw1 hw2 using ⟨hw1, hw2⟩
  obtain ⟨s₃, hs₃⟩ := AreaR.areaR_exists_s_mem hS
  set s₁ := max (s₀ + 1) s₃ with hs₁
  have hs₀₁ : s₀ + 1 ≤ s₁ := le_max_left _ _
  have hsmall : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → ‖V (X.polar φ p) - V x‖ < ε := fun p hp =>
    (hs₃ p (le_trans (le_max_right _ _) hp)).2
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (f := V) hV.continuousOn
  refine ⟨φ, hφ, s₁, fun p hp => ⟨(hcond p (by linarith)).1, ?_⟩, fun ℓ => ?_⟩
  · have := (hεU _ (hsmall p hp)).2
    rwa [add_sub_cancel] at this
  set g : E → ℝ := fun y => ℓ (ψ ((extChartAt 𝓘(ℝ, E) q).symm y)) with hg
  have hgd : ∀ y ∈ nodeQH_U q p₀, ContDiffAt ℝ ∞ g y := fun y hy =>
    ℓ.contDiff.contDiffAt.comp y (nodeQH_contDiffAt_T q p₀ hy)
  obtain ⟨G, hG, hG0, ⟨M, hM⟩, hGw⟩ := hext g hgd
  set ℓl : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun l =>
    (ContinuousLinearMap.proj l).comp (L : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)) with hℓl
  set F : Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ := fun l p =>
    Real.smoothTransition (p.1 - s₀) * ℓl l (V (X.polar φ p) - V x) with hF
  have hFc : ∀ l, Continuous (F l) := fun l =>
    AreaR.areaRRd_continuous φ.open_target (F := fun w => ℓl l (V (φ.symm w) - V x))
      ((ℓl l).continuous.comp_continuousOn
        ((hV.comp_continuousOn φ.continuousOn_symm).sub continuousOn_const))
      (fun p hp => (hcond p hp).1)
  have hFb : ∀ l, ∃ M, ∀ p, |F l p| ≤ M := fun l => ⟨‖ℓl l‖ * (C + C), fun p =>
    AreaR.areaRRd_bdd (F := fun w => ℓl l (V (φ.symm w) - V x)) (fun w => by
      rw [← Real.norm_eq_abs]
      refine ((ℓl l).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (norm_sub_le _ _).trans (add_le_add (hC _ (mem_univ _)) (hC _ (mem_univ _)))) s₀ p⟩
  have hcomp := nodeQH_memH_comp hk hδ hG hG0 hFc hFb fun l => hH (ℓl l)
  have hcont : Continuous fun p => G fun l => F l p := hG.continuous.comp (continuous_pi hFc)
  have hmul := areaQ_memH_mul hδ hcont.aestronglyMeasurable (fun p => hM _) hcomp
    (areaQ_mult_tr s₁ k)
  refine memH_congr hmul (Eventually.of_forall fun p => ?_)
  by_cases hp : p.1 ≤ s₁
  · simp only
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  · push Not at hp
    have hF1 : (fun l => F l p) = L (V (X.polar φ p) - V x) := by
      funext l
      simp only [hF, hℓl]
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
      rfl
    simp only
    rw [hF1, hGw _ (hsmall p hp.le), add_sub_cancel, map_sub]

end Nodal

/-! ## 4. Local `H^k` -/

section Local

/-- The dilation `Θ(p) = (0, 1/2) + (p - (0, 1/2)) / √2` of the disc `K`. -/
def nodeQH_Θ (p : ℝ × ℝ) : ℝ × ℝ := (p.1 / √2, 1 / 2 + (p.2 - 1 / 2) / √2)

/-- Its inverse. -/
def nodeQH_Θinv (p : ℝ × ℝ) : ℝ × ℝ := (√2 * p.1, 1 / 2 + √2 * (p.2 - 1 / 2))

lemma nodeQH_sqrt2 : √(2 : ℝ) ≠ 0 := by positivity

lemma nodeQH_Θinv_Θ (p : ℝ × ℝ) : nodeQH_Θinv (nodeQH_Θ p) = p := by
  have h := nodeQH_sqrt2
  ext
  all_goals simp only [nodeQH_Θinv, nodeQH_Θ]; field_simp
  all_goals ring

lemma nodeQH_contDiff_Θ : ContDiff ℝ ∞ nodeQH_Θ := by unfold nodeQH_Θ; fun_prop

lemma nodeQH_contDiff_Θinv : ContDiff ℝ ∞ nodeQH_Θinv := by unfold nodeQH_Θinv; fun_prop

lemma nodeQH_Θ_sq (p : ℝ × ℝ) :
    (nodeQH_Θ p).1 ^ 2 + ((nodeQH_Θ p).2 - 1 / 2) ^ 2 = (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2) / 2 := by
  have h2 : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [nodeQH_Θ, add_sub_cancel_left, div_pow, h2]
  ring

lemma nodeQH_Θ_mem_K {p : ℝ × ℝ} (hp : p ∈ sobInv_K) :
    (nodeQH_Θ p).1 ^ 2 + ((nodeQH_Θ p).2 - 1 / 2) ^ 2 ≤ 1 / 16 := by
  rw [nodeQH_Θ_sq]
  have : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8 := hp
  linarith

lemma nodeQH_χ_Θ {p : ℝ × ℝ} (hp : p ∈ sobInv_K) : sobInv_χ (nodeQH_Θ p) = 1 :=
  sobInv_χ_eq_one (nodeQH_Θ_mem_K hp)

variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

lemma nodeQH_pl_Θ (L : (ℝ × ℝ) ≃L[ℝ] V') (z : V') (ε : ℝ) (p : ℝ × ℝ) :
    sobInv_pl L z (√2 * ε) (nodeQH_Θ p) = sobInv_pl L z ε p := by
  have h := nodeQH_sqrt2
  have e : ((nodeQH_Θ p).1, (nodeQH_Θ p).2 - 1 / 2) = (√2)⁻¹ • (p.1, p.2 - 1 / 2) := by
    ext <;> simp [nodeQH_Θ, div_eq_inv_mul]
  simp only [sobInv_pl, e, map_smul, smul_smul]
  congr 2
  field_simp

/-- **Local `H^k` is preserved by a map smooth near the value**, `k ≥ 3`: if `g` is of class
`SobInvAt` at `z` and `T` is smooth on an open `U ∋ g(z)`, then `T ∘ g` is of class `SobInvAt` at
`z`.  At scale `ε` the coordinates of `g - g(z)` on the disc are read from the cut-offs at scale
`√2 ε` through `Θ`, composed with a smooth bounded function `G` (`NcAny.compHV`), and put back by
the change of disc charts `sobInv_good_op`. -/
theorem nodeQH_sobInvAt_comp {L : (ℝ × ℝ) ≃L[ℝ] V'} {k : ℕ} (hk : 3 ≤ k) {g : V' → E} {z : V'}
    (hg : SobInvAt L k g z) {T : E → F'} {U : Set E} (hU : IsOpen U) (hgz : g z ∈ U)
    (hT : ∀ y ∈ U, ContDiffAt ℝ ∞ T y) : SobInvAt L k (fun v => T (g v)) z := by
  refine ⟨(hT _ hgz).continuousAt.comp hg.1, ?_⟩
  set LE := nodeQH_L E with hLE
  obtain ⟨ε₁, hε₁, -, hext⟩ := nodeQH_exists_ext LE hU hgz
  obtain ⟨r₀, hr₀, hr₀g⟩ := Metric.continuousAt_iff.1 hg.1 ε₁ hε₁
  set c : ℝ := ‖(L : (ℝ × ℝ) →L[ℝ] V')‖ with hc
  have h1 : Tendsto (fun ε : ℝ => √2 * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall
      fun ε (hε : (0 : ℝ) < ε) => show √2 * ε ∈ Ioi (0 : ℝ) from
        mul_pos (Real.sqrt_pos.2 two_pos) hε⟩
    have : Tendsto (fun ε : ℝ => √2 * ε) (𝓝 0) (𝓝 (√2 * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * c < r₀ := by
    have : Tendsto (fun ε : ℝ => ε * c) (𝓝 0) (𝓝 (0 * c)) := tendsto_id.mul tendsto_const_nhds
    rw [zero_mul] at this
    exact (this.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hr₀)
  filter_upwards [h1.eventually hg.2, self_mem_nhdsWithin, h2] with ε hgood hε hεr ℓ'
  have hε : 0 < ε := hε
  set g' : E → ℝ := fun y => ℓ' (T y) with hg'
  obtain ⟨G, hG, hG0, -, hGw⟩ :=
    hext g' (fun y hy => ℓ'.contDiff.contDiffAt.comp y (hT y hy))
  set ℓl : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun l =>
    (ContinuousLinearMap.proj l).comp (LE : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)) with hℓl
  set Hf : Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ := fun l p =>
    sobInv_χ p * (ℓl l (g (sobInv_pl L z (√2 * ε) p)) - ℓl l (g z)) with hHf
  have hHg : ∀ l, SobInvGood k (Hf l) := fun l => by
    refine ((hgood (ℓl l)).add ((sobInvGood_smooth (k := k) (g := fun _ => (1 : ℝ))
      contDiff_const).const_mul (-(ℓl l (g z))))).congr_ae (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply, sobInv_cut, hHf]
    ring
  choose u hu using hHg
  have hcomp : SobInvGood k (fun p => G (fun l => Hf l p)) := by
    refine ⟨NcAny.compHV hk le_rfl hG hG0 u, (NcAny.val_compHV hk le_rfl hG hG0 u).trans ?_⟩
    filter_upwards [ae_all_iff.2 hu] with p hp
    exact congrArg G (funext hp)
  have hinj : InjOn nodeQH_Θ sobInv_K := fun p _ p' _ h => by
    rw [← nodeQH_Θinv_Θ p, ← nodeQH_Θinv_Θ p', h]
  have hd : ∀ p ∈ sobInv_K, Function.Injective (fderiv ℝ nodeQH_Θ p) := fun p _ =>
    sobInv_injective_fderiv (nodeQH_contDiff_Θ.differentiable (by simp) p)
      (nodeQH_contDiff_Θinv.differentiable (by simp) _)
      (Eventually.of_forall fun p => nodeQH_Θinv_Θ p)
  have hmaps : MapsTo nodeQH_Θ sobInv_K openStrip := fun p hp =>
    sobInv_K_sub (show (nodeQH_Θ p).1 ^ 2 + ((nodeQH_Θ p).2 - 1 / 2) ^ 2 ≤ 1 / 8 by
      linarith [nodeQH_Θ_mem_K hp])
  have hop := sobInv_good_op hcomp (a := fun _ => (1 : ℝ)) isOpen_univ (subset_univ _)
    nodeQH_contDiff_Θ.contDiffOn contDiffOn_const hinj hd hmaps
  have hcst : SobInvGood k (fun p => sobInv_χ p * ℓ' (T (g z))) :=
    sobInvGood_smooth (g := fun _ => ℓ' (T (g z))) contDiff_const
  refine (hop.add hcst).congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Pi.add_apply, sobInv_cut]
  by_cases hp : p ∈ sobInv_K
  · have hw : ‖g (sobInv_pl L z ε p) - g z‖ < ε₁ := by
      have := hr₀g (lt_of_le_of_lt (by rw [dist_eq_norm]; exact sobInv_norm_pl_sub L z hp hε.le)
        hεr)
      rwa [dist_eq_norm] at this
    have hfun : (fun l => Hf l (nodeQH_Θ p)) = LE (g (sobInv_pl L z ε p) - g z) := by
      funext l
      simp only [hHf, nodeQH_χ_Θ hp, nodeQH_pl_Θ, one_mul, hℓl, ContinuousLinearMap.coe_comp,
        Function.comp_apply, ContinuousLinearMap.proj_apply, map_sub]
      rfl
    rw [hfun, hGw _ hw, add_sub_cancel]
    simp only [hg']
    ring
  · rw [sobInv_χ_eq_zero hp]
    ring

end Local

section HlocQ

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **Local `H^k` does not depend on the chart of the target**: on a noded surface whose charts
are onto `ℝ²`, if `V : S → E` is continuous with values in the target of `φ_q` and of class
`H^k_loc` at `x`, `k ≥ 3`, then so is `φ_q⁻¹ ∘ V`, read in the chart of `Q` at `φ_q⁻¹(V(x))`. -/
theorem nodeQH_isHlocNear {m : ℕ} (X : NodalSurface m)
    (hX : ∀ x : X.S, (extChartAt 𝓘(ℝ, E2) x).target = univ) {k : ℕ} (hk : 3 ≤ k) (q : Q)
    {V : X.S → E} (hV : Continuous V) (hVt : ∀ y, V y ∈ (extChartAt 𝓘(ℝ, E) q).target)
    {x : X.S} (h : X.IsHlocNear (E := E) k V x) :
    X.IsHlocNear (E := E) k (fun y => (extChartAt 𝓘(ℝ, E) q).symm (V y)) x := by
  have hs := sobInvHloc_of_isHlocNear X hX hV h
  set κ := extChartAt 𝓘(ℝ, E2) x with hκdef
  set p₀ : Q := (extChartAt 𝓘(ℝ, E) q).symm (V x) with hp₀
  set ψ := extChartAt 𝓘(ℝ, E) p₀ with hψ
  have hκ : κ.symm (κ x) = x := κ.left_inv (mem_extChartAt_source x)
  have hVx : (V ∘ κ.symm) (κ x) ∈ nodeQH_U q p₀ := by
    simp only [Function.comp, hκ]; exact nodeQH_mem_U q (hVt x)
  have hc := nodeQH_sobInvAt_comp hk hs (nodeQH_isOpen_U q p₀) hVx
    (fun y hy => nodeQH_contDiffAt_T q p₀ hy)
  have hcs : Continuous κ.symm := by
    have := continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) x
    rw [hX] at this
    exact continuousOn_univ.1 this
  have hu : Continuous fun y => (extChartAt 𝓘(ℝ, E) q).symm (V y) :=
    (continuousOn_extChartAt_symm q).comp_continuous hV hVt
  have hsrc : ∀ᶠ y in 𝓝 (κ x), (extChartAt 𝓘(ℝ, E) q).symm (V (κ.symm y)) ∈ ψ.source := by
    have hcc := (hu.comp hcs).continuousAt (x := κ x)
    refine hcc.preimage_mem_nhds ((isOpen_extChartAt_source p₀).mem_nhds ?_)
    simp only [Function.comp, hκ]
    exact mem_extChartAt_source p₀
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.1 hsrc
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < r₀ := nhdsWithin_le_nhds (gt_mem_nhds hr₀)
  obtain ⟨ε, ⟨hgood, hε, hεr⟩⟩ :=
    (hc.2.and ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and hev)).exists
  have hε : 0 < ε := hε
  refine ⟨ε, hε, fun p hp => ⟨by rw [hX]; trivial, hball ?_⟩, fun ℓ => ?_⟩
  · rw [dist_eq_norm]
    refine lt_of_le_of_lt (nodeQ_norm_place_le X x ε hε.le p) ?_
    have := nodeQ_abs_add_lt (p := p) (by linarith)
    have hεr' : ε < r₀ := hεr
    nlinarith
  · have := (hgood ℓ).memH
    convert this using 1
    funext p
    rfl

end HlocQ

end GWMemoir
