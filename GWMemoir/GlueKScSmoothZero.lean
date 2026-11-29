import GWMemoir.GlueKScSmoothTermD
import GWMemoir.ScSmoothHatAllBase

/-!
# Order-zero terms `L ∘ S(c(a)) ∘ R` without loss of weight

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.11 (p. 106).

The commutator term `K_a` is itself a sum of terms `L ∘ S(c(a)) ∘ R` whose input keeps the weight
`δ_m` (`Term0K`); it is `0` at `a = 0`.  Its derivative in `a` is a sum of four terms of the class
`termFamK`, whose input has the weight `δ_{m+1}`.  As for `π̂` (`GWMemoir.ScSmoothHatAll`):

* `fam0K_famC`: `(a, x) ↦ T(a) x` is continuous on every level; at `a = 0` this uses the bound of
  `T(a)` on the weight `δ_m`, uniform in `a` (`StK.Unif`), the density of `X_{m+1}` in `X_m` and
  `‖T(a) x‖_m ≤ c |a|² ‖x‖_{m+1}` (`StK.Dec`, `decayB_le_sq`);
* `fam0K_famD`: the derivative is `der0K` (the four terms), and `0` at `a = 0`;
* **`isScFam_fam0K`**: the family is in the class `IsScFam n` for every `n`.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev Asymptotics MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

lemma norm_inclH_apply_le {m m' : ℕ} {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') (hm : m ≤ m')
    (hdd : d ≤ d') (u : H m' hd') : ‖inclH hd hd' hm hdd u‖ ≤ ‖u‖ :=
  norm_inclL_le hd hd' hm hdd u

section Zero

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "hdm" m => δ_nonneg δ h0 hmono m

/-- **An order-zero term** `L ∘ S ∘ R` (the input keeps its weight). -/
structure Term0K (X Y : ScBanach) where
  s : StK
  hdec : s.Dec δ h0 hmono
  hunif : s.Unif δ h0 hmono
  hper : s.Per
  k : ℕ
  L : ScOperator (Zs δ h0 hmono k) Y
  R : ScOperator X (Zs δ h0 hmono k)

variable {δ h0 hmono} {X Y : ScBanach}

/-- The sc-operator of an order-zero term at the gluing parameters `c`. -/
def Term0K.op (t : Term0K δ h0 hmono X Y) (c : ℝ × ℝ) : ScOperator X Y :=
  t.L.comp ((stScK δ h0 hmono t.s t.k c).comp t.R)

/-- `0 < |a| < 1/2`. -/
abbrev omgA : Set ℂ := omg (ContinuousLinearMap.id ℝ ℂ)

open scoped Classical in
/-- **The order-zero family**: `t(c(a))` for `0 < |a| < 1/2`, and `0` otherwise. -/
def fam0K (t : Term0K δ h0 hmono X Y) (a : ℂ) : ScOperator X Y :=
  if a ∈ omgA then t.op (cc a) else ScOperator.zeroOp X Y

variable (t : Term0K δ h0 hmono X Y)

lemma fam0K_of_mem {a : ℂ} (ha : a ∈ omgA) (m : ℕ) (x : X m) :
    fam0K t a m x = t.L m (stK t.s.M t.s.α t.s.γ (t.k + m) (hdm m) (cc a) (t.R m x)) := by
  simp only [fam0K, if_pos ha]; rfl

lemma fam0K_of_not {a : ℂ} (ha : a ∉ omgA) (m : ℕ) (x : X m) : fam0K t a m x = 0 := by
  simp only [fam0K, if_neg ha]; rfl

/-- The uniform bound on every level. -/
lemma fam0K_unif (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ a (x : X m), ‖fam0K t a m x‖ ≤ C * ‖x‖ := by
  obtain ⟨K, hK, hu⟩ := t.hunif m (t.k + m)
  refine ⟨‖t.L m‖ * K * ‖t.R m‖, by positivity, fun a x => ?_⟩
  by_cases ha : a ∈ omgA
  · rw [fam0K_of_mem t ha]
    refine ((t.L m).le_opNorm _).trans ?_
    have h1 := hu (cc a) (two_le_glLength ha.1 ha.2) (t.R m x)
    have h2 := (t.R m).le_opNorm x
    calc ‖t.L m‖ * ‖stK t.s.M t.s.α t.s.γ (t.k + m) (hdm m) (cc a) (t.R m x)‖
        ≤ ‖t.L m‖ * (K * (‖t.R m‖ * ‖x‖)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hK)) (norm_nonneg _)
      _ = _ := by ring
  · rw [fam0K_of_not t ha, norm_zero]; positivity

/-- The input of level `m + 1`, on level `m` with the weight `δ_{m+1}`. -/
abbrev upW (k m : ℕ) : H (k + (m + 1)) (hdm (m + 1)) →L[ℝ] H (k + m) (hdm (m + 1)) :=
  inclH (hdm (m + 1)) (hdm (m + 1)) (by omega) le_rfl

lemma val_R_incl (m : ℕ) (ξ : X (m + 1)) :
    valCLM _ _ (t.R m (X.incl m ξ)) = valCLM _ _ (upW (h0 := h0) (hmono := hmono) t.k m
      (t.R (m + 1) ξ)) := by
  rw [← t.R.incl_comm]; rfl

/-- **The loss estimate**: `‖T(a) x‖_m ≤ c |a|² ‖x‖_{m+1}`. -/
lemma fam0K_decay (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ a (ξ : X (m + 1)),
    ‖fam0K t a m (X.incl m ξ)‖ ≤ C * ‖a‖ ^ 2 * ‖ξ‖ := by
  obtain ⟨K, hK, hd⟩ := t.hdec m (t.k + m)
  obtain ⟨c, hc, hsq⟩ := decayB_le_sq δ hmono m
  refine ⟨‖t.L m‖ * K * c * ‖t.R (m + 1)‖, by positivity, fun a ξ => ?_⟩
  by_cases ha : a ∈ omgA
  · rw [fam0K_of_mem t ha]
    refine ((t.L m).le_opNorm _).trans ?_
    have h1 := hd (cc a) (two_le_glLength ha.1 ha.2) (t.R m (X.incl m ξ)) _ (val_R_incl t m ξ)
    have h2 : ‖upW (h0 := h0) (hmono := hmono) t.k m (t.R (m + 1) ξ)‖ ≤ ‖t.R (m + 1)‖ * ‖ξ‖ :=
      (norm_inclH_apply_le _ _ _ _ _).trans ((t.R (m + 1)).le_opNorm ξ)
    have h3 := hsq a ha.1
    have hdp := decayB_pos δ m (glLength a)
    calc ‖t.L m‖ * ‖stK t.s.M t.s.α t.s.γ (t.k + m) (hdm m) (cc a) (t.R m (X.incl m ξ))‖
        ≤ ‖t.L m‖ * (K * decayB δ m (glLength a) * (‖t.R (m + 1)‖ * ‖ξ‖)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
            (norm_nonneg _)
      _ ≤ ‖t.L m‖ * (K * (c * ‖a‖ ^ 2) * (‖t.R (m + 1)‖ * ‖ξ‖)) := by gcongr
      _ = _ := by ring
  · rw [fam0K_of_not t ha, norm_zero]; positivity

/-- Near `a ∈ Ω`, the twist can be replaced by a continuous local lift. -/
lemma fam0K_eventually_lift {a : ℂ} (ha : a ∈ omgA) {θ : ℂ → ℝ}
    (hθk : ∀ z : ℂ, z ≠ 0 → ∃ k : ℤ, glTwist z = θ z + k) (m : ℕ) :
    ∀ᶠ a' in 𝓝 a, ∀ x : X m, fam0K t a' m x =
      t.L m (stK t.s.M t.s.α t.s.γ (t.k + m) (hdm m) (glLength a', θ a') (t.R m x)) := by
  filter_upwards [(isOpen_omg _).mem_nhds ha] with a' ha' x
  rw [fam0K_of_mem t ha']
  obtain ⟨j, hj⟩ := hθk a' ha'.1
  have := t.hper (glLength a', θ a') j (t.k + m) _ (hdm m) (t.R m x)
  simp only at this
  rw [cc, hj, this]

/-- **Continuity of the order-zero family** on every level, also at `a = 0`. -/
theorem fam0K_famC : FamC (ballπ (ContinuousLinearMap.id ℝ ℂ)) (fam0K t) := by
  intro m
  rintro ⟨a, x₀⟩ ⟨hp, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hΩ : a ∈ omgA
  · obtain ⟨θ, hθk, hθ⟩ := exists_twist_lift_deriv hΩ.1
    have hθc : ContinuousAt θ a := hθ.self_of_nhds.continuousAt
    have hev := fam0K_eventually_lift t hΩ hθk m
    have hev' : (fun q : ℂ × X m => fam0K t q.1 m q.2) =ᶠ[𝓝 (a, x₀)]
        fun q => t.L m (stK t.s.M t.s.α t.s.γ (t.k + m) (hdm m) (glLength q.1, θ q.1)
          (t.R m q.2)) := by
      filter_upwards [continuousAt_fst.eventually hev] with q hq using hq q.2
    refine ContinuousAt.congr ?_ hev'.symm
    have hc : ContinuousAt (fun a' : ℂ => (glLength a', θ a')) a :=
      (continuousAt_glLength hΩ.1).prodMk hθc
    have hR : Continuous fun q : ℂ × X m => (t.R m q.2 : H (t.k + m) (hdm m)) :=
      (t.R m).continuous.comp continuous_snd
    have hpair : ContinuousAt (fun q : ℂ × X m => (((glLength q.1, θ q.1), t.R m q.2) :
        (ℝ × ℝ) × H (t.k + m) (hdm m))) (a, x₀) :=
      (ContinuousAt.comp (x := (a, x₀)) (g := fun a' : ℂ => (glLength a', θ a')) hc
        continuousAt_fst).prodMk hR.continuousAt
    have hS := (continuous_stK_joint (M := t.s.M) (n := t.k + m) (hd := hdm m)
      t.s.α t.s.γ).continuousAt.comp hpair
    exact (t.L m).continuous.continuousAt.comp hS
  · have ha0 : a = 0 := eq_zero_of_not_omg hp hΩ
    subst ha0
    obtain ⟨C, hC, hb⟩ := fam0K_unif t m
    obtain ⟨C', hC', hdec⟩ := fam0K_decay t m
    rw [ContinuousAt, fam0K_of_not t hΩ]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hε3 : 0 < ε / (3 * (C + 1)) := by positivity
    obtain ⟨ξ, hξ⟩ := Metric.denseRange_iff.1 (X.denseRange_incl m) x₀ _ hε3
    have hev1 : ∀ᶠ q : ℂ × X m in 𝓝 ((0 : ℂ), x₀), dist q.2 x₀ < ε / (3 * (C + 1)) :=
      continuousAt_snd.eventually (Metric.ball_mem_nhds _ hε3)
    have hlim : Tendsto (fun q : ℂ × X m => C' * ‖q.1‖ ^ 2 * ‖ξ‖) (𝓝 ((0 : ℂ), x₀)) (𝓝 0) := by
      have : Continuous fun q : ℂ × X m => C' * ‖q.1‖ ^ 2 * ‖ξ‖ := by fun_prop
      simpa using this.tendsto ((0 : ℂ), x₀)
    have hev2 := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))
    filter_upwards [hev1, hev2] with q h1 h2
    rw [dist_zero_right]
    have e : fam0K t q.1 m q.2 = fam0K t q.1 m (q.2 - X.incl m ξ) + fam0K t q.1 m (X.incl m ξ) := by
      rw [← map_add, sub_add_cancel]
    rw [e]
    have hd1 : ‖q.2 - X.incl m ξ‖ < 2 * (ε / (3 * (C + 1))) := by
      have := dist_triangle q.2 x₀ (X.incl m ξ)
      rw [← dist_eq_norm]; linarith
    have hC1 : C * (2 * (ε / (3 * (C + 1)))) ≤ 2 * ε / 3 := by
      rw [show C * (2 * (ε / (3 * (C + 1)))) = 2 * ε / 3 * (C / (C + 1)) by field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    calc ‖fam0K t q.1 m (q.2 - X.incl m ξ) + fam0K t q.1 m (X.incl m ξ)‖
        ≤ C * ‖q.2 - X.incl m ξ‖ + C' * ‖q.1‖ ^ 2 * ‖ξ‖ :=
          (norm_add_le _ _).trans (add_le_add (hb _ _) (hdec _ _))
      _ < C * (2 * (ε / (3 * (C + 1)))) + ε / 3 := by
          rcases hC.eq_or_lt with h | h
          · rw [← h, zero_mul, zero_mul, zero_add, zero_add]; exact h2
          · exact add_lt_add (mul_lt_mul_of_pos_left hd1 h) h2
      _ ≤ 2 * ε / 3 + ε / 3 := by linarith
      _ = ε := by ring

/-! ### The derivative -/

/-- The four derivative terms: `-(α e)ᵢ L ∂ᵢ S R'` and `-(γ e)ᵢ L S ∂ᵢ R''`,
`e = (dR, dϑ)(a) b`. -/
def der0K (q : ℂ × ℂ) : ScOperator X.shift Y :=
  termFamK πa (cfB ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp t.s.α))
      (⟨t.s, t.hdec, t.hper, t.k + 1, t.L.comp (dsZ δ h0 hmono t.k),
        (cstSc δ h0 hmono t.k).comp t.R.shift⟩ : TermK δ h0 hmono _ _) q +
    termFamK πa (cfB ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp t.s.α))
      (⟨t.s, t.hdec, t.hper, t.k + 1, t.L.comp (dtZ δ h0 hmono t.k),
        (cstSc δ h0 hmono t.k).comp t.R.shift⟩ : TermK δ h0 hmono _ _) q +
    termFamK πa (cfB ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp t.s.γ))
      (⟨t.s, t.hdec, t.hper, t.k, t.L, (dsW δ h0 hmono t.k).comp t.R.shift⟩ :
        TermK δ h0 hmono _ _) q +
    termFamK πa (cfB ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp t.s.γ))
      (⟨t.s, t.hdec, t.hper, t.k, t.L, (dtW δ h0 hmono t.k).comp t.R.shift⟩ :
        TermK δ h0 hmono _ _) q

theorem isScFam_der0K (n : ℕ) :
    IsScFam n (ℂ × ℂ) X.shift Y (ballπ (ContinuousLinearMap.id ℝ ℂ) ×ˢ univ) (der0K t) := by
  rw [← ballπ_πa]
  exact (((isScFam_termFamK n πa _ (coef_cfB n _)).add (isScFam_termFamK n πa _ (coef_cfB n _))).add
    (isScFam_termFamK n πa _ (coef_cfB n _))).add (isScFam_termFamK n πa _ (coef_cfB n _))

/-- `R_{m+1} ξ` on level `m`, weight `δ_m`. -/
abbrev wv0 (m : ℕ) (ξ : X (m + 1)) : H (t.k + m + 1) (hdm m) :=
  inclH (hdm m) (hdm (m + 1)) le_rfl (hmono.monotone (Nat.le_succ m)) (t.R (m + 1) ξ)

lemma der0K_of_not {q : ℂ × ℂ} (hq : q.1 ∉ omgA) (m : ℕ) (x : X.shift m) : der0K t q m x = 0 := by
  have hq' : q ∉ omg πa := hq
  simp only [der0K, ScOperator.add_apply, termFamK_of_not _ hq', add_zero]

/-- **The four terms sum to the derivative.** -/
theorem der0K_apply {a : ℂ} (ha : a ∈ omgA) (b : ℂ) (m : ℕ) (ξ : X (m + 1)) :
    der0K t (a, b) m ξ = t.L m (dStK t.s.M t.s.α t.s.γ (cc a) (wv0 t m ξ) (glD a b)) := by
  have hq : ((a, b) : ℂ × ℂ) ∈ omg πa := ha
  rw [der0K, ScOperator.add_apply, ScOperator.add_apply, ScOperator.add_apply,
    termFamK_of_mem _ hq, termFamK_of_mem _ hq, termFamK_of_mem _ hq, termFamK_of_mem _ hq]
  change cfB ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp t.s.α) (a, b) • t.L m (dsZ δ h0 hmono t.k m
        (stK t.s.M t.s.α t.s.γ (t.k + 1 + m) (hdm m) (cc a) (jSc δ h0 hmono (t.k + 1) m
          (cstSc δ h0 hmono t.k m (t.R (m + 1) ξ))))) +
      cfB ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp t.s.α) (a, b) • t.L m (dtZ δ h0 hmono t.k m
        (stK t.s.M t.s.α t.s.γ (t.k + 1 + m) (hdm m) (cc a) (jSc δ h0 hmono (t.k + 1) m
          (cstSc δ h0 hmono t.k m (t.R (m + 1) ξ))))) +
      cfB ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp t.s.γ) (a, b) • t.L m
        (stK t.s.M t.s.α t.s.γ (t.k + m) (hdm m) (cc a) (jSc δ h0 hmono t.k m
          (dsW δ h0 hmono t.k m (t.R (m + 1) ξ)))) +
      cfB ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp t.s.γ) (a, b) • t.L m
        (stK t.s.M t.s.α t.s.γ (t.k + m) (hdm m) (cc a) (jSc δ h0 hmono t.k m
          (dtW δ h0 hmono t.k m (t.R (m + 1) ξ)))) = _
  rw [dsZ_stK t.s t.k m (cc a) (jSc δ h0 hmono (t.k + 1) m (cstSc δ h0 hmono t.k m
      (t.R (m + 1) ξ))) (wv0 t m ξ) rfl,
    dtZ_stK t.s t.k m (cc a) (jSc δ h0 hmono (t.k + 1) m (cstSc δ h0 hmono t.k m
      (t.R (m + 1) ξ))) (wv0 t m ξ) rfl,
    jSc_dsW t.k m (t.R (m + 1) ξ) (wv0 t m ξ) rfl,
    jSc_dtW t.k m (t.R (m + 1) ξ) (wv0 t m ξ) rfl, dStK_apply]
  erw [map_neg (t.L m), map_add (t.L m), map_add (t.L m), map_add (t.L m), map_smul (t.L m),
    map_smul (t.L m), map_smul (t.L m), map_smul (t.L m)]
  simp only [cfB, cfD, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', one_mul]
  module

/-- At `a = 0` the derivative is `0`. -/
lemma fam0K_hasFDerivAt_zero (m : ℕ) (ξ : X (m + 1)) :
    HasFDerivAt (fun a => fam0K t a m (X.incl m ξ)) (0 : ℂ →L[ℝ] Y m) 0 := by
  obtain ⟨C, hC, hb⟩ := fam0K_decay t m
  have h0' : (0 : ℂ) ∉ omgA := fun h => h.1 rfl
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, fam0K_of_not t h0', sub_zero, zero_apply]
  refine IsBigO.trans_isLittleO (g := fun h : ℂ => ‖h‖ ^ 2) ?_ (isLittleO_norm_pow_id one_lt_two)
  refine IsBigO.of_bound (C * ‖ξ‖) (Eventually.of_forall fun h => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (hb h ξ).trans_eq (by ring)

/-- **The derivative of the order-zero family** is `der0K`. -/
theorem fam0K_famD : FamD (ballπ (ContinuousLinearMap.id ℝ ℂ)) (fam0K t) (der0K t) := by
  intro m ξ a hp
  by_cases hΩ : a ∈ omgA
  swap
  · have ha0 : a = 0 := eq_zero_of_not_omg hp hΩ
    subst ha0
    refine ⟨0, fam0K_hasFDerivAt_zero t m ξ, fun b => ?_⟩
    rw [der0K_of_not t (q := (0, b)) hΩ]; rfl
  have ha : a ≠ 0 := hΩ.1
  obtain ⟨θ₀, hθk₀, hθ₀⟩ := exists_twist_lift_deriv ha
  obtain ⟨j, hj⟩ := hθk₀ a ha
  set θ : ℂ → ℝ := fun z => θ₀ z + j with hθdef
  have hθk : ∀ z : ℂ, z ≠ 0 → ∃ k : ℤ, glTwist z = θ z + k := fun z hz => by
    obtain ⟨k, hk⟩ := hθk₀ z hz
    exact ⟨k - j, by rw [hk, hθdef]; push_cast; ring⟩
  have hθ : HasFDerivAt θ (glTwistD a) a := hθ₀.self_of_nhds.add_const _
  set ĉ : ℝ × ℝ := (glLength a, θ a)
  have hJ : t.R m (X.incl m ξ) =
      inclH (hdm m) (hdm m) (Nat.le_succ (t.k + m)) le_rfl (wv0 t m ξ) := by
    apply valCLM_injective
    change valCLM _ _ (t.R m (X.incl m ξ)) = valCLM _ _ (t.R (m + 1) ξ)
    rw [← t.R.incl_comm]; rfl
  have hev := fam0K_eventually_lift t hΩ hθk m
  have hev' : (fun a' => fam0K t a' m (X.incl m ξ)) =ᶠ[𝓝 a]
      fun a' => t.L m (stK t.s.M t.s.α t.s.γ (t.k + m) (hdm m) (glLength a', θ a')
        (inclH (hdm m) (hdm m) (Nat.le_succ (t.k + m)) le_rfl (wv0 t m ξ))) := by
    filter_upwards [hev] with a' ha'
    rw [ha', hJ]
  have hcD : HasFDerivAt (fun a' => (glLength a', θ a')) (glD a) a :=
    (hasFDerivAt_glLength ha).prodMk hθ
  have hV := (hasFDerivAt_stK (M := t.s.M) t.s.α t.s.γ (wv0 t m ξ) ĉ).comp a hcD
  have hG := (t.L m).hasFDerivAt.comp a hV
  refine ⟨_, hG.congr_of_eventuallyEq hev', fun b => ?_⟩
  have hcc : cc a = ĉ := Prod.ext rfl hj
  rw [der0K_apply t hΩ b m ξ, hcc]
  rfl

/-- **The order-zero families are in the class `IsScFam n`**, for every `n`. -/
theorem isScFam_fam0K (n : ℕ) :
    IsScFam n ℂ X Y (ballπ (ContinuousLinearMap.id ℝ ℂ)) (fam0K t) := by
  cases n with
  | zero => exact fam0K_famC t
  | succ n => exact ⟨fam0K_famC t, der0K t, fam0K_famD t, isScFam_der0K t n⟩

end Zero

end GWMemoir.Neck
