import GWMemoir.GlueKEstimate

/-!
# The glued part of the centre bound: weighted estimates after `ψ_d`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.16 (p. 110)
and the proof of Proposition 5.5 (pp. 152–160).

Proposition 4.16 at a weight `d` is stated in the picture `u = e^{d h} v`: `v = ψ_d u` with
`ψ_d = e^{-d h}` lies in the unweighted `H^k`.  For a function `u` on the glued cylinder, centred at
`R/2`, the norm of `ψ_d · u(· + R/2)` in `H^k` is controlled by `u` in the weight
`e^{-d|s - R/2|}` (`glKG_T_bound`).  Against the weights `e^{δ|s|}` and `e^{δ|s - R|}` of the two
halves this weight costs `e^{-δR/2}` for `δ ≤ d` (`glKG_main`), and on the support
`[2, 3] ∪ [R - 4, R - 3]` of the derivative of the cut-off `glCutZ` it is `e^{-d(R/2 - 4)}`
(`glKG_rem`).

* `glKG_T`: `u ↦ ψ_d · ι(τ_{R/2}(χ₁ χ₂ u))`, `H^{k,δ} → H^k`.
* `glKG_T_bound`: `‖glKG_T u‖ ≤ K M₁ M₂ ‖u‖_ϖ` when `e^{-d|s - R/2|} |χ₁^{(i)}| ≤ M₁ ϖ` and
  `|χ₂^{(i)}| ≤ M₂`.
* `glKG_main`, `glKG_rem`: the two cases, for `u` and for `u(· - R, · - ϑ)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology NNReal ENNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.NeckNeg

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. Inclusions of the same order keep the weighted norms -/

section Incl

variable {k : ℕ} {d d' : ℝ} {hd : 0 ≤ d} {hd' : 0 ≤ d'}

lemma glKG_guDv_inclH (hdd : d ≤ d') {ϖ : ℝ → ℝ} (u : H k hd') (p : CylinderSobolev.idx k) :
    guDv ϖ (inclH hd hd' le_rfl hdd u) p = guDv ϖ u p := by
  unfold guDv
  refine eLpNorm_congr_ae ?_
  filter_upwards [dv_unique (H.toSub (inclH hd hd' le_rfl hdd u)) p (dv_spec (H.toSub u) p).1
    (dv_memLp _ _)] with x hx
  rw [hx]

lemma glKG_guSum_inclH (hdd : d ≤ d') {ϖ : ℝ → ℝ} (u : H k hd') :
    guSum ϖ (inclH hd hd' le_rfl hdd u) = guSum ϖ u :=
  Finset.sum_congr rfl fun p _ => glKG_guDv_inclH hdd u p

end Incl

/-! ## 2. Uniform bounds on the multipliers -/

section Bounds

variable {β : ℝ → ℝ}

/-- The derivatives of `ψ_d` up to order `k` decay like `e^{-d|s|}`. -/
lemma glKG_negPsi_bound (hβ : IsCutoff β) {d : ℝ} (hd : 0 ≤ d) (k : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ i ≤ k, ∀ s, |iteratedDeriv i (negPsi d β) s| ≤ M * Real.exp (-d * |s|) := by
  choose M hM0 hM using fun i => negPsi_deriv_bound (δ := d) hβ hd i
  refine ⟨∑ i ∈ Finset.range (k + 1), M i, Finset.sum_nonneg fun i _ => hM0 i,
    fun i hi s => (hM i s).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact Finset.single_le_sum (f := M) (fun j _ => hM0 j) (Finset.mem_range.2 (by omega))

/-- The derivatives of `F(β_a)` are bounded independently of `R` (with `C ≥ 0`). -/
lemma glKG_Fβa_bound (hβ : IsCutoff β) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ R, ∀ i ≤ k, ∀ s, |iteratedDeriv i (fun s => F (βa β R s)) s| ≤ C :=
  bound_Fβa hβ hF k

end Bounds

/-! ## 3. The operator `ψ_d ι τ_{R/2} (χ₁ χ₂ ·)` -/

section T

variable {k : ℕ} {δ' : ℝ} {hδ' : 0 ≤ δ'} {β : ℝ → ℝ}

/-- `u ↦ ψ_d · ι(u(· + R/2) χ₁(· + R/2) χ₂(· + R/2))`, from `H^{k,δ'}` to the unweighted `H^k`. -/
def glKG_T (hβ : IsCutoff β) {d : ℝ} (hd : 0 ≤ d) (R : ℝ) {χ₁ χ₂ : ℝ → ℝ} (h₁ : Mult k χ₁)
    (h₂ : Mult k χ₂) (u : H k hδ') : H k zle :=
  mulHL (negPsi d β) (mult_negPsi hβ hd k)
    (inclH zle hδ' le_rfl hδ' (shH (-(R / 2)) 0 (mulHL χ₁ h₁ (mulHL χ₂ h₂ u))))

lemma glKG_T_add (hβ : IsCutoff β) {d : ℝ} (hd : 0 ≤ d) (R : ℝ) {χ₁ χ₂ : ℝ → ℝ}
    (h₁ : Mult k χ₁) (h₂ : Mult k χ₂) (u u' : H k hδ') :
    glKG_T hβ hd R h₁ h₂ (u + u') = glKG_T hβ hd R h₁ h₂ u + glKG_T hβ hd R h₁ h₂ u' := by
  simp only [glKG_T, map_add]

/-- **The basic estimate**: with `ϖ_R = e^{-d|s - R/2|}`, if `ϖ_R |χ₁^{(i)}| ≤ M₁ ϖ` and
`ϖ |χ₂^{(i)}| ≤ M₂ ϖ` for `i ≤ k`, then `‖ψ_d ι τ_{R/2}(χ₁ χ₂ u)‖ ≤ K M₁ M₂ ‖u‖_ϖ`. -/
theorem glKG_T_bound (hβ : IsCutoff β) {d : ℝ} (hd : 0 ≤ d) (k : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ (R : ℝ) {χ₁ χ₂ : ℝ → ℝ} (h₁ : Mult k χ₁) (h₂ : Mult k χ₂) {ϖ : ℝ → ℝ}
      (_ : Measurable ϖ) {M₁ M₂ : ℝ} (_ : 0 ≤ M₁) (_ : 0 ≤ M₂)
      (_ : ∀ i ≤ k, ∀ s, |Real.exp (-d * |s - R / 2|) * iteratedDeriv i χ₁ s| ≤ M₁ * |ϖ s|)
      (_ : ∀ i ≤ k, ∀ s, |ϖ s * iteratedDeriv i χ₂ s| ≤ M₂ * |ϖ s|) {δ' : ℝ} {hδ' : 0 ≤ δ'}
      (u : H k hδ'),
      ENNReal.ofReal ‖glKG_T hβ hd R h₁ h₂ u‖ ≤
        ENNReal.ofReal (K * multK k M₁ * multK k M₂) * guSum ϖ u := by
  obtain ⟨Mψ, hMψ0, hMψ⟩ := glKG_negPsi_bound hβ hd k
  refine ⟨multK k Mψ, multK_nonneg k hMψ0, fun R χ₁ χ₂ h₁ h₂ ϖ hϖ M₁ M₂ hM₁ hM₂ hb₁ hb₂ δ' hδ' u => ?_⟩
  have hϖ0 : Measurable fun s : ℝ => Real.exp (-d * |s|) := by fun_prop
  have hϖR : Measurable fun s : ℝ => Real.exp (-d * |s - R / 2|) := by fun_prop
  set Z := mulHL χ₁ h₁ (mulHL χ₂ h₂ u)
  have s1 := ofReal_norm_le_guSum (glKG_T hβ hd R h₁ h₂ u)
  have s2 : guSum (guE 0) (glKG_T hβ hd R h₁ h₂ u) ≤ ENNReal.ofReal (multK k Mψ) *
      guSum (fun s => Real.exp (-d * |s|)) (inclH zle hδ' le_rfl hδ' (shH (-(R / 2)) 0 Z)) := by
    refine guSum_mulHL hϖ0 (mult_negPsi hβ hd k) hMψ0 (fun i hi s => ?_) _
    rw [guE, zero_mul, Real.exp_zero, one_mul, abs_of_pos (Real.exp_pos _)]
    exact hMψ i hi s
  rw [glKG_guSum_inclH] at s2
  have s3 : guSum (fun s => Real.exp (-d * |s|)) (shH (-(R / 2)) 0 Z) ≤
      guSum (fun s => Real.exp (-d * |s - R / 2|)) Z :=
    guSum_shH hϖR (fun s => by rw [sub_neg_eq_add, add_sub_cancel_right]) 0 Z
  have s4 : guSum (fun s => Real.exp (-d * |s - R / 2|)) Z ≤
      ENNReal.ofReal (multK k M₁) * guSum ϖ (mulHL χ₂ h₂ u) :=
    guSum_mulHL hϖ h₁ hM₁ hb₁ _
  have s5 : guSum ϖ (mulHL χ₂ h₂ u) ≤ ENNReal.ofReal (multK k M₂) * guSum ϖ u :=
    guSum_mulHL hϖ h₂ hM₂ hb₂ _
  calc ENNReal.ofReal ‖glKG_T hβ hd R h₁ h₂ u‖
      ≤ ENNReal.ofReal (multK k Mψ) *
          (ENNReal.ofReal (multK k M₁) * (ENNReal.ofReal (multK k M₂) * guSum ϖ u)) := by
        refine s1.trans (s2.trans ?_)
        gcongr
        exact s3.trans (s4.trans (by gcongr))
    _ = _ := by
        have a1 := multK_nonneg k hMψ0
        have a2 := multK_nonneg k hM₁
        rw [ENNReal.ofReal_mul (mul_nonneg a1 a2), ENNReal.ofReal_mul a1]
        ring

end T

/-! ## 4. The two cases -/

section Cases

variable {k : ℕ} {β : ℝ → ℝ}

lemma glKG_ofReal_guSum_le {δ : ℝ} {hδ : 0 ≤ δ} (u : H k hδ) :
    guSum (guE δ) u ≤ ENNReal.ofReal ((Fintype.card (CylinderSobolev.idx k) : ℝ) * ‖u‖) := by
  refine (guSum_guE_le u).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- From an `ENNReal` bound to a real one. -/
lemma glKG_real_of_ennreal {x A : ℝ} (hA : 0 ≤ A) {X : ℝ≥0∞} (h : ENNReal.ofReal x ≤ X)
    (h' : X ≤ ENNReal.ofReal A) : x ≤ A :=
  (ENNReal.ofReal_le_ofReal_iff hA).1 (h.trans h')

/-- **The glued part away from the ends**: for `0 ≤ δ ≤ d`, `R ≥ 8`, `χ₁ = glCutZ R` and
`χ₂ = F(β_a)`: `‖ψ_d ι τ_{R/2}(χ₁ χ₂ u)‖ ≤ K e^{-δR/2} ‖u‖_{k,δ}` and the same for
`u(· - R, · - ϑ)`. -/
theorem glKG_main (hβ : IsCutoff β) {d δ : ℝ} (hd : 0 ≤ d) (hδ : 0 ≤ δ) (hδd : δ ≤ d)
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (k : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ R, 8 ≤ R → ∀ (h₁ : Mult k (glCutZ R)) (h₂ : Mult k fun s => F (βa β R s)),
      (∀ u : H k hδ, ‖glKG_T hβ hd R h₁ h₂ u‖ ≤ K * Real.exp (-(δ * R / 2)) * ‖u‖) ∧
      (∀ (ϑ : ℝ) (u : H k hδ),
        ‖glKG_T hβ hd R h₁ h₂ (shH R ϑ u)‖ ≤ K * Real.exp (-(δ * R / 2)) * ‖u‖) := by
  obtain ⟨K, hK, hT⟩ := glKG_T_bound hβ hd k
  obtain ⟨C₁, hC₁, hb₁⟩ := bound_glCutZ k
  obtain ⟨C₂, hC₂, hb₂⟩ := glKG_Fβa_bound hβ hF k
  set N : ℝ := (Fintype.card (CylinderSobolev.idx k) : ℝ)
  set K' := K * multK k C₁ * multK k C₂ * (Real.exp δ * N)
  have hK' : 0 ≤ K' := by
    have := multK_nonneg k hC₁; have := multK_nonneg k hC₂; positivity
  refine ⟨K', hK', fun R hR h₁ h₂ => ?_⟩
  set ϖ : ℝ → ℝ := fun s => Real.exp (-d * |s - R / 2|)
  have hϖ : Measurable ϖ := by fun_prop
  have hϖp : ∀ s, 0 < ϖ s := fun s => Real.exp_pos _
  have c1 : ∀ i ≤ k, ∀ s, |Real.exp (-d * |s - R / 2|) * iteratedDeriv i (glCutZ R) s| ≤
      C₁ * |ϖ s| := fun i hi s => by
    rw [abs_mul, abs_of_pos (hϖp s), mul_comm]
    exact mul_le_mul_of_nonneg_right (hb₁ R hR i hi s) (hϖp s).le
  have c2 : ∀ i ≤ k, ∀ s, |ϖ s * iteratedDeriv i (fun s => F (βa β R s)) s| ≤ C₂ * |ϖ s| :=
    fun i hi s => by
      rw [abs_mul, abs_of_pos (hϖp s), mul_comm]
      exact mul_le_mul_of_nonneg_right (hb₂ R i hi s) (hϖp s).le
  set e := Real.exp (-(δ * R / 2))
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hK2 : 0 ≤ K * multK k C₁ * multK k C₂ := by
    have := multK_nonneg k hC₁; have := multK_nonneg k hC₂; positivity
  have key : ∀ Z u : H k hδ, guSum ϖ Z ≤ ENNReal.ofReal (Real.exp δ * e) *
      guSum (guE δ) u → ‖glKG_T hβ hd R h₁ h₂ Z‖ ≤ K' * e * ‖u‖ := by
    intro Z u hu
    refine glKG_real_of_ennreal (by positivity) (hT R h₁ h₂ hϖ hC₁ hC₂ c1 c2 Z) ?_
    calc ENNReal.ofReal (K * multK k C₁ * multK k C₂) * guSum ϖ Z
        ≤ ENNReal.ofReal (K * multK k C₁ * multK k C₂) *
            (ENNReal.ofReal (Real.exp δ * e) * ENNReal.ofReal (N * ‖u‖)) := by
          gcongr
          exact hu.trans (by gcongr; exact glKG_ofReal_guSum_le u)
      _ = ENNReal.ofReal (K' * e * ‖u‖) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK2]
          congr 1; simp only [K']; ring
  refine ⟨fun u => key u u ?_, fun ϑ u => key _ u ?_⟩
  · refine (guSum_le_mul (by positivity) (fun s => ?_) u).trans (le_of_eq rfl)
    rw [abs_of_pos (hϖp s), abs_of_pos (guE_pos δ s)]
    have := wtC_le_guE (R := R) (s := s) hδ hδd
    simp only [ϖ, e]; linarith
  · have hm : Measurable fun s => Real.exp δ * e * guE δ s :=
        measurable_const.mul (measurable_guE δ)
    refine (guSum_shH hm (fun s => ?_) ϑ u).trans (le_of_eq ?_)
    · rw [abs_of_pos (hϖp s), abs_of_pos (by have := guE_pos δ (s - R); positivity)]
      have := wtC_le_guE_sub (R := R) (s := s) hδ hδd
      simp only [ϖ, e]; linarith
    · unfold guSum
      simp_rw [guDv_const_mul (by positivity : (0 : ℝ) ≤ Real.exp δ * e)]
      rw [Finset.mul_sum]

/-- **The cut-off remainder**: for `0 ≤ δ`, `0 ≤ d`, `R ≥ 8`, `χ₁ = glCutZ' R` and `χ₂ = F(β_a)`:
`‖ψ_d ι τ_{R/2}(χ₁ χ₂ u)‖ ≤ K e^{-d(R/2 - 4)} ‖u‖_{k,δ}` and the same for `u(· - R, · - ϑ)`. -/
theorem glKG_rem (hβ : IsCutoff β) {d δ : ℝ} (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (k : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ R, 8 ≤ R → ∀ (h₁ : Mult k (deriv (glCutZ R)))
      (h₂ : Mult k fun s => F (βa β R s)),
      (∀ u : H k hδ, ‖glKG_T hβ hd R h₁ h₂ u‖ ≤ K * Real.exp (-(d * (R / 2 - 4))) * ‖u‖) ∧
      (∀ (ϑ : ℝ) (u : H k hδ),
        ‖glKG_T hβ hd R h₁ h₂ (shH R ϑ u)‖ ≤ K * Real.exp (-(d * (R / 2 - 4))) * ‖u‖) := by
  obtain ⟨K, hK, hT⟩ := glKG_T_bound hβ hd k
  obtain ⟨C₁, hC₁, hb₁⟩ := bound_deriv_glCutZ k
  obtain ⟨C₂, hC₂, hb₂⟩ := glKG_Fβa_bound hβ hF k
  set N : ℝ := (Fintype.card (CylinderSobolev.idx k) : ℝ)
  set K' := K * multK k C₁ * multK k C₂ * N
  have hK2 : 0 ≤ K * multK k C₁ * multK k C₂ := by
    have := multK_nonneg k hC₁; have := multK_nonneg k hC₂; positivity
  have hK' : 0 ≤ K' := by positivity
  refine ⟨K', hK', fun R hR h₁ h₂ => ?_⟩
  set c := Real.exp (-(d * (R / 2 - 4)))
  have hc : 0 < c := Real.exp_pos _
  set ϖ : ℝ → ℝ := fun _ => c
  have hϖ : Measurable ϖ := measurable_const
  have c1 : ∀ i ≤ k, ∀ s, |Real.exp (-d * |s - R / 2|) * iteratedDeriv i (deriv (glCutZ R)) s| ≤
      C₁ * |ϖ s| := fun i hi s => by
    by_cases hs : s ∈ Icc 2 3 ∪ Icc (R - 4) (R - 3)
    · rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hc, mul_comm]
      exact mul_le_mul (hb₁ R hR i hi s) (wtC_le_of_mem_ends hd hR hs) (Real.exp_pos _).le hC₁
    · rw [iteratedDeriv_deriv_glCutZ_out hs, mul_zero, abs_zero]; positivity
  have c2 : ∀ i ≤ k, ∀ s, |ϖ s * iteratedDeriv i (fun s => F (βa β R s)) s| ≤ C₂ * |ϖ s| :=
    fun i hi s => by
      rw [abs_mul, abs_of_pos hc, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb₂ R i hi s) hc.le
  have hcu : ∀ u : H k hδ, guSum ϖ u ≤ ENNReal.ofReal c * guSum (guE δ) u := fun u =>
    guSum_le_mul hc.le (fun s => by
      rw [abs_of_pos hc, abs_of_pos (guE_pos δ s)]
      have : 1 ≤ guE δ s := Real.one_le_exp (mul_nonneg hδ (abs_nonneg s))
      nlinarith) u
  have key : ∀ Z u : H k hδ, guSum ϖ Z ≤ ENNReal.ofReal c * guSum (guE δ) u →
      ‖glKG_T hβ hd R h₁ h₂ Z‖ ≤ K' * c * ‖u‖ := by
    intro Z u hu
    refine glKG_real_of_ennreal (by positivity) (hT R h₁ h₂ hϖ hC₁ hC₂ c1 c2 Z) ?_
    calc ENNReal.ofReal (K * multK k C₁ * multK k C₂) * guSum ϖ Z
        ≤ ENNReal.ofReal (K * multK k C₁ * multK k C₂) *
            (ENNReal.ofReal c * ENNReal.ofReal (N * ‖u‖)) := by
          gcongr
          exact hu.trans (by gcongr; exact glKG_ofReal_guSum_le u)
      _ = ENNReal.ofReal (K' * c * ‖u‖) := by
          rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul hK2]
          congr 1; simp only [K']; ring
  refine ⟨fun u => key u u (hcu u), fun ϑ u => key _ u ((guSum_shH hϖ (fun s => le_rfl) ϑ u).trans
    (hcu u))⟩

end Cases

end GWMemoir.Neck
