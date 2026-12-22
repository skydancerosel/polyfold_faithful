import GWMemoir.P1TTa5
import GWMemoir.P1NN112

/-!
# The two moved points for charts at `D₁₂₃`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73).

Let `M_{c'} ∘ exp(η_{x₀'}) = M_c ∘ exp(η_{x₀}) ∘ D₀` on the main sphere, with a Möbius map `D₀` fixing
the node `e₂`.  The points `D(e₀)`, `D(e₁)` with `M_c(exp(η_x)(D(e_i))) = c'_i` are sc-smooth in `x`, and
with them the parameters `(σ, τ)` of the Möbius map `D : u ↦ e^{2πσ}(u + τ)`, `u = 1/χ`.

* **`p1tt_nondeg_pt`**: the derivative at `e_i` is injective below a radius, for `e_i` off the neck;
* **`p1tt_nondeg`**: the derivative at the image of a point under a Möbius map;
* `P1ttMoved`, **`p1tt_moved1`**: one moved point, at every position `≠ e₂`;
* **`p1tt_moved`**: the parameters `v(x) = (σ, τ)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (famDom)

noncomputable section

namespace GWMemoir

section Moved

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **`e₀` lies outside the neck region.** -/
theorem p1tt_pt0_not_mem_N (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1) :
    (pt 0 : S2) ∉ p1nzpN A := by
  rintro ⟨z, hz, hzp⟩
  have e : z = 1 := by
    have := congrArg nodeU_chart (hzp.trans nodeSa_chi_symm_one.symm)
    rwa [nodeSa_chi_chi_symm, nodeSa_chi_chi_symm] at this
  rw [mem_closedBall, dist_zero_right, e, norm_one] at hz
  exact absurd (lt_of_le_of_lt hz (p1nl_rho_lt_one hG h1)) (lt_irrefl _)

/-- **The derivative at `e_i` is injective below a radius.** -/
theorem p1tt_nondeg_pt (i : Fin 3) (hN : (pt i : S2) ∉ p1nzpN A) (c' : p1Conf3) :
    ∃ r > 0, ∃ (z : S2) (κ : E2), (extChartAt 𝓘(ℝ, E2) z).symm κ = pt i ∧
      ∀ x : EU 0, ‖x‖ < r →
        Injective (fderiv ℝ (p1nnF z c' (p1Pt c' i) x) κ) := by
  obtain ⟨_, z, κ, -, -, hy⟩ := p1nn_disc_of hA hN
  have hT : p1nnT z c' κ = p1Pt c' i := by rw [p1nnT, hy, p1Mob_eval]
  have hinj := p1nn_V0_inj z c' κ
  rw [hT] at hinj
  obtain ⟨L, hLc⟩ : ∃ L : E2 ≃L[ℝ] E2,
      (L : E2 →L[ℝ] E2) = fderiv ℝ (p1nnV0 z c' (p1Pt c' i)) κ :=
    ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ (p1nnV0 z c' (p1Pt c' i)) κ).toLinearMap
      hinj).toContinuousLinearEquiv, by ext y; rfl⟩
  have e0 : ∀ X, ‖X - κ‖ ≤ 0 → X = κ := fun X hX =>
    sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hX (norm_nonneg _)))
  obtain ⟨r, hr, H⟩ := p1nn_close hA δ h0 hmono hD z c' (p1Pt c' i) κ (ρ := 0)
    (fun X hX => by rw [e0 X hX, hy]; exact hN)
    (fun X hX => by rw [e0 X hX, hy, p1Mob_eval]; exact mem_extChartAt_source _)
    (p1g22K_pos L)
  refine ⟨r, hr, z, κ, hy, fun x hx => ?_⟩
  obtain ⟨-, -, -, h4⟩ := H x hx κ (by rw [sub_self, norm_zero])
  rw [← hLc] at h4
  exact p1g25_inj_of_near h4

/-- **The derivative at the moved point is injective**, for a relation by any Möbius map. -/
theorem p1tt_nondeg {z : S2} {c c' : p1Conf3} {t : S2} {x₀ x₀' : EU 0} {X₀ : E2}
    (hd : DifferentiableAt ℝ (p1nnF z c t x₀) X₀) {e : p1Conf3} {P Q : S2}
    (hPQ : p1Mob e P = Q) (hXQ : (extChartAt 𝓘(ℝ, E2) z).symm X₀ = Q)
    (hrel : ∀ y, p1nnU0 c' x₀' (Sum.inl y) = p1nnU0 c x₀ (Sum.inl (p1Mob e y)))
    {z' : S2} {κ' : E2} (hκ' : (extChartAt 𝓘(ℝ, E2) z').symm κ' = P)
    (hinj : Injective (fderiv ℝ (p1nnF z' c' t x₀') κ')) :
    Injective (fderiv ℝ (p1nnF z c t x₀) X₀) := by
  set θ : E2 → E2 := p1nnV0 z' (e) z with hθ
  have hQ' : p1Mob (e) ((extChartAt 𝓘(ℝ, E2) z').symm κ') = Q := by
    rw [hκ', hPQ]
  have hQs : p1Mob (e) ((extChartAt 𝓘(ℝ, E2) z').symm κ') ∈
      (extChartAt 𝓘(ℝ, E2) z).source := by
    rw [hQ', ← hXQ]; exact s2_symm_mem_source z X₀
  have hθ0 : θ κ' = X₀ := by
    change extChartAt 𝓘(ℝ, E2) z (p1Mob _ _) = X₀
    rw [hQ', ← hXQ]
    exact (extChartAt 𝓘(ℝ, E2) z).right_inv (s2_mem_target z X₀)
  have hθd : DifferentiableAt ℝ θ κ' :=
    (p1nn_V0_contDiffAt z' (e) z hQs).differentiableAt (by simp)
  have hFd : DifferentiableAt ℝ (p1nnF z c t x₀) (θ κ') := by
    rw [hθ0]; exact hd
  have hev : p1nnF z' c' t x₀' =ᶠ[𝓝 κ'] p1nnF z c t x₀ ∘ θ := by
    filter_upwards [(p1nn_continuous_M z' (e)).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source z).mem_nhds hQs)] with X hX
    have e' : (extChartAt 𝓘(ℝ, E2) z).symm (θ X) =
        p1Mob e ((extChartAt 𝓘(ℝ, E2) z').symm X) :=
      (extChartAt 𝓘(ℝ, E2) z).left_inv hX
    change extChartAt 𝓘(ℝ, E2) t (p1nnU0 c' x₀' (Sum.inl ((extChartAt 𝓘(ℝ, E2) z').symm X))) =
      extChartAt 𝓘(ℝ, E2) t (p1nnU0 c x₀ (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm (θ X))))
    rw [e', hrel]
  rw [hev.fderiv_eq, fderiv_comp κ' hFd hθd, hθ0] at hinj
  have hsurj : Surjective ((fderiv ℝ (p1nnF z c t x₀) X₀).comp (fderiv ℝ θ κ')) :=
    LinearMap.surjective_of_injective (f := ((fderiv ℝ (p1nnF z c t x₀) X₀).comp
      (fderiv ℝ θ κ')).toLinearMap) hinj
  have h2 : Surjective (fderiv ℝ (p1nnF z c t x₀) X₀) := fun w => by
    obtain ⟨u, hu⟩ := hsurj w
    exact ⟨_, hu⟩
  exact (LinearMap.injective_iff_surjective (f := (fderiv ℝ (p1nnF z c t x₀) X₀).toLinearMap)).2 h2

/-- **The moved point near `x₀`**, in the coordinate `u = 1/χ`: an open `U ∋ x₀`, `v` continuous and
sc-smooth on `U`, and a `C^∞` function `Z : ℝ² → ℂ` with `u⁻¹(Z(v x₀)) = Q` and
`M_c(exp(η_x)(u⁻¹(Z(v x)))) = t` for `x ∈ U`. -/
def P1ttMoved (c : p1Conf3) (t : S2) (x₀ : EU 0) (Q : S2) : Prop :=
  ∃ (U : Set (EU 0)) (v : EU 0 → E2) (Z : E2 → ℂ), IsOpen U ∧ x₀ ∈ U ∧ ContinuousOn v U ∧
    IsScSmooth (F := ScBanach.const E2) U v ∧ ContDiff ℝ ∞ Z ∧
    p1ttU (Z (v x₀)) = Q ∧
    ∀ x ∈ U, p1nnU0 c x (Sum.inl (p1ttU (Z (v x)))) = t

variable (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)

include hG h1 in
/-- **The moved point near `x₀`.** -/
theorem p1tt_moved1 {c c' : p1Conf3} {t : S2} {x₀ x₀' : EU 0} {e : p1Conf3} {P Q : S2}
    (hPQ : p1Mob e P = Q) (hQ2 : Q ≠ pt 2)
    (hrel : ∀ y, p1nnU0 c' x₀' (Sum.inl y) = p1nnU0 c x₀ (Sum.inl (p1Mob e y)))
    (ht : p1nnU0 c x₀ (Sum.inl Q) = t) {z' : S2} {κ' : E2}
    (hκ' : (extChartAt 𝓘(ℝ, E2) z').symm κ' = P)
    (hinj : Injective (fderiv ℝ (p1nnF z' c' t x₀') κ')) :
    P1ttMoved hA δ h0 hmono hD c t x₀ Q := by
  obtain ⟨H, z, B, X₀, hH1, hBo, hX₀B, hX₀Q, hBH, hRd, hRr⟩ :=
    p1ng1_exists_reading hA δ h0 hmono hD hG h1 hQ2
  set R := p1ng1RAZ hA δ h0 hmono hD H z with hR
  set Φ : E2 × E3 × E2 → E2 := fun w => extChartAt 𝓘(ℝ, E2) t (p1ng1Pz c z w) with hΦ
  have hWo := isOpen_p1ng1Wz c z t
  have hval : ∀ x, ∀ X ∈ B, p1ng1Pz c z (X, R x X) =
      p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm X)) := fun x X hX =>
    (p1ng1_retr_RAZ hA δ h0 hmono hD hH1 c z x (hBH X hX)).2
  have hW₀ : (X₀, R x₀ X₀) ∈ p1ng1Wz c z t := by
    refine ⟨(p1ng1_retr_RAZ hA δ h0 hmono hD hH1 c z x₀ (hBH X₀ hX₀B)).1, ?_⟩
    rw [hval x₀ X₀ hX₀B, hX₀Q, ht]
    exact mem_extChartAt_source t
  -- the derivative
  have hev : (fun X => Φ (X, R x₀ X)) =ᶠ[𝓝 X₀] p1nnF z c t x₀ := by
    filter_upwards [hBo.mem_nhds hX₀B] with X hX
    change extChartAt 𝓘(ℝ, E2) t _ = extChartAt 𝓘(ℝ, E2) t _
    rw [hval x₀ X hX]
  have hd : DifferentiableAt ℝ (p1nnF z c t x₀) X₀ := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev.symm
    have h2 := ((contDiffOn_p1ng1Wz c z t).contDiffAt (hWo.mem_nhds hW₀)).differentiableAt
      (by simp)
    exact DifferentiableAt.comp (g := Φ) (f := fun X => (X, R x₀ X)) X₀ h2
      (differentiableAt_id.prodMk (hRr x₀ X₀ hX₀B).1)
  have hinj₀ := p1tt_nondeg hA δ h0 hmono hD hd hPQ hX₀Q hrel hκ' hinj
  rw [← hev.fderiv_eq] at hinj₀
  -- the coordinate `1/χ` at the moved point
  have hcs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z).symm := fun X =>
    (contMDiffOn_extChartAt_symm (n := ∞) z).contMDiffAt
      ((isOpen_extChartAt_target z).mem_nhds (s2_mem_target z X))
  have hop : IsOpen {X : E2 | (extChartAt 𝓘(ℝ, E2) z).symm X ≠ pt 2} :=
    isOpen_compl_singleton.preimage hcs.continuous
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 hop X₀ (by rw [mem_setOf_eq, hX₀Q]; exact hQ2)
  have hZ : ∀ X, ‖X - X₀‖ < r →
      ContDiffAt ℝ ∞ (fun X => p1ttUi ((extChartAt 𝓘(ℝ, E2) z).symm X)) X := fun X hX => by
    have h1 : (extChartAt 𝓘(ℝ, E2) z).symm X ≠ pt 2 := hrb (by rwa [mem_ball, dist_eq_norm])
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := p1ttUi) X
      (contMDiffAt_p1ttUi h1) hcs.contMDiffAt)
  obtain ⟨O, e', v, hO, hx₀O, he, her, hv₀, hvs, -, hvc, hvsc⟩ :=
    p1ng1_sharp hBo hRd (fun x X hX => (hRr x X hX).1) (fun x X hX => (hRr x X hX).2.1)
      (fun x X hX => (hRr x X hX).2.2) hWo (contDiffOn_p1ng1Wz c z t) hX₀B hW₀ hinj₀
      (r := r / 2) (by positivity)
  have hsol : ∀ x ∈ O, p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm (v x))) = t := by
    intro x hx
    obtain ⟨-, k1, k2, k3⟩ := hvs x hx
    have k4 := k2.2
    rw [hval x _ k1] at k4
    refine (extChartAt 𝓘(ℝ, E2) t).injOn k4 (mem_extChartAt_source t) ?_
    change extChartAt 𝓘(ℝ, E2) t (p1ng1Pz c z (v x, R x (v x))) =
      extChartAt 𝓘(ℝ, E2) t (p1ng1Pz c z (X₀, R x₀ X₀)) at k3
    rwa [hval x _ k1, hval x₀ _ hX₀B, hX₀Q, ht] at k3
  have hZe : ∀ x ∈ O, p1ttU (p1nexZe X₀ r
      (fun X => p1ttUi ((extChartAt 𝓘(ℝ, E2) z).symm X)) (v x)) =
        (extChartAt 𝓘(ℝ, E2) z).symm (v x) := fun x hx => by
    have k1 : ‖v x - X₀‖ ≤ r / 2 := by
      have := mem_closedBall.1 (hvs x hx).1
      rw [dist_eq_norm] at this
      exact this.trans her.le
    rw [p1nexZe_eq hr _ k1]
    exact p1ttU_Ui (hrb (by rw [mem_ball, dist_eq_norm]; linarith))
  exact ⟨O, v, _, hO, hx₀O, hvc, hvsc, p1nex_contDiff_Ze hr hZ, by rw [hZe x₀ hx₀O, hv₀, hX₀Q],
    fun x hx => by rw [hZe x hx]; exact hsol x hx⟩

/-- Two Möbius maps with the same values at `e₀, e₁, e₂` agree. -/
lemma p1tt_mob_ext {e f : p1Conf3} (h : ∀ i, p1Mob e (pt i) = p1Mob f (pt i)) :
    p1Mob e = p1Mob f := by
  have : e = f := by
    have h' : ∀ i, p1Pt e i = p1Pt f i := fun i => by
      rw [← p1Mob_eval, ← p1Mob_eval]; exact h i
    exact Subtype.ext (Prod.ext (h' 0) (Prod.ext (h' 1) (h' 2)))
  rw [this]

/-- The domain map of the main sphere fixes the node. -/
lemma p1tt_cf_pt2 (p : ℂ × ℂ × ℂ) :
    p1Mob (p1ttCf (fun _ => 0) p1ttK2 p1ttDp p) (pt 2) = pt 2 := by
  have hLa : p ∈ p1ttLa (W := ℂ × ℂ) (fun _ => 0) p1ttK2 := by
    change (1 : ℂ) - 0 * _ * _ ≠ 0
    rw [zero_mul, zero_mul, sub_zero]; exact one_ne_zero
  have h := p1tt_cf_chi (dp := p1ttDp) hLa (z := 0) (by rw [mul_zero, add_zero]; exact one_ne_zero)
  rwa [zero_mul, zero_add, zero_div, mul_zero, nodeSa_chi_symm_zero] at h

/-! ## The parameters `(σ, τ)` -/

/-- `s₀ + ` the parameters `(σ, τ)` from the two values `u₀ = e^{2πσ}(1 + τ)`, `u₁ = e^{2πσ}(−i + τ)`. -/
def p1ttSg (s₀ : ℂ) (w : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.log s₀ / (2 * Real.pi) +
      Complex.log ((w.1 - w.2) / (1 + Complex.I) / s₀) / (2 * Real.pi),
    w.1 / ((w.1 - w.2) / (1 + Complex.I)) - 1)

lemma p1tt_one_add_I : (1 + Complex.I : ℂ) ≠ 0 := fun h => by
  have := congrArg Complex.re h; simp at this

lemma p1tt_sg {s₀ : ℂ} (hs : s₀ ≠ 0) {w : ℂ × ℂ} (hw : w.1 ≠ w.2) :
    Complex.exp (2 * Real.pi * (p1ttSg s₀ w).1) * (1 + (p1ttSg s₀ w).2) = w.1 ∧
      Complex.exp (2 * Real.pi * (p1ttSg s₀ w).1) * (-Complex.I + (p1ttSg s₀ w).2) = w.2 := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hI := p1tt_one_add_I
  have hd : w.1 - w.2 ≠ 0 := sub_ne_zero.2 hw
  have e : Complex.exp (2 * Real.pi * (p1ttSg s₀ w).1) = (w.1 - w.2) / (1 + Complex.I) := by
    rw [p1ttSg, mul_add, mul_div_cancel₀ _ hpi, mul_div_cancel₀ _ hpi, Complex.exp_add,
      Complex.exp_log hs, Complex.exp_log (div_ne_zero (div_ne_zero hd hI) hs),
      mul_div_cancel₀ _ hs]
  rw [e]
  simp only [p1ttSg]
  constructor
  · field_simp
    ring
  · field_simp
    ring

lemma p1tt_sg_contDiffAt {s₀ : ℂ} {w : ℂ × ℂ} (hw : w.1 ≠ w.2)
    (hsl : (w.1 - w.2) / (1 + Complex.I) / s₀ ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (p1ttSg s₀) w := by
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => (w.1 - w.2) / (1 + Complex.I)) w :=
    (contDiff_fst.sub contDiff_snd).contDiffAt.div_const _
  have h2 : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => (w.1 - w.2) / (1 + Complex.I) / s₀) w :=
    h1.div_const _
  have hlog : ContDiffAt ℝ ∞ Complex.log ((w.1 - w.2) / (1 + Complex.I) / s₀) :=
    (Complex.contDiffAt_log hsl).restrict_scalars ℝ
  have h3 := ContDiffAt.comp (g := Complex.log) w hlog h2
  have h4 : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => w.1 / ((w.1 - w.2) / (1 + Complex.I)) - 1) w := by
    simp only [div_eq_mul_inv (_ : ℂ) ((_ - _) / _)]
    exact (contDiff_fst.contDiffAt.mul (h1.inv
      (div_ne_zero (sub_ne_zero.2 hw) p1tt_one_add_I))).sub contDiffAt_const
  exact (contDiffAt_const.add (h3.div_const _)).prodMk h4

include hG h1 in
/-- **The parameters `v(x) = (σ, τ)` of the domain map on the main sphere are sc-smooth.** -/
theorem p1tt_moved {c c' : p1Conf3} {x₀ x₀' : EU 0} {e : p1Conf3}
    (he2 : p1Mob e (pt 2) = pt 2)
    (hrel : ∀ y, p1nnU0 c' x₀' (Sum.inl y) = p1nnU0 c x₀ (Sum.inl (p1Mob e y)))
    (ht0 : p1nnU0 c' x₀' (Sum.inl (pt 0)) = p1Pt c' 0)
    (ht1 : p1nnU0 c' x₀' (Sum.inl (pt 1)) = p1Pt c' 1)
    (hn0 : ∃ (z : S2) (κ : E2), (extChartAt 𝓘(ℝ, E2) z).symm κ = pt 0 ∧
      Injective (fderiv ℝ (p1nnF z c' (p1Pt c' 0) x₀') κ))
    (hn1 : ∃ (z : S2) (κ : E2), (extChartAt 𝓘(ℝ, E2) z).symm κ = pt 1 ∧
      Injective (fderiv ℝ (p1nnF z c' (p1Pt c' 1) x₀') κ)) :
    ∃ (U : Set (EU 0)) (v : EU 0 → ℂ × ℂ), IsOpen U ∧ x₀ ∈ U ∧ ContinuousOn v U ∧
      IsScSmooth (F := ScBanach.const (ℂ × ℂ)) U v ∧
      (∀ a y, p1Mob (p1ttCf (fun _ => 0) p1ttK2 p1ttDp (a, v x₀)) y = p1Mob e y) ∧
      ∀ x ∈ U, ∀ a,
        p1nnU0 c x (Sum.inl (p1Mob (p1ttCf (fun _ => 0) p1ttK2 p1ttDp (a, v x)) (pt 0))) =
          p1Pt c' 0 ∧
        p1nnU0 c x (Sum.inl (p1Mob (p1ttCf (fun _ => 0) p1ttK2 p1ttDp (a, v x)) (pt 1))) =
          p1Pt c' 1 := by
  have hne : ∀ i : Fin 3, i ≠ 2 → p1Mob e (pt i) ≠ pt 2 := fun i hi h =>
    hi (pt_injective (p1Mob_injective e (h.trans he2.symm)))
  obtain ⟨z₀, κ₀, hκ₀, hi₀⟩ := hn0
  obtain ⟨z₁, κ₁, hκ₁, hi₁⟩ := hn1
  obtain ⟨U₀, v₀, Z₀, hU₀, hx₀, hc₀, hs₀, hZ₀, hb₀, hv₀⟩ := p1tt_moved1 hA δ h0 hmono hD hG h1
    (P := pt 0) rfl (hne 0 (by decide)) hrel ((hrel _).symm.trans ht0) hκ₀ hi₀
  obtain ⟨U₁, v₁, Z₁, hU₁, hx₁, hc₁, hs₁, hZ₁, hb₁, hv₁⟩ := p1tt_moved1 hA δ h0 hmono hD hG h1
    (P := pt 1) rfl (hne 1 (by decide)) hrel ((hrel _).symm.trans ht1) hκ₁ hi₁
  -- the two values of the coordinate
  set om : E2 × E2 → ℂ × ℂ := fun p => (Z₀ p.1, Z₁ p.2) with hom
  have homs : ContDiff ℝ ∞ om := (hZ₀.comp contDiff_fst).prodMk (hZ₁.comp contDiff_snd)
  set p₀ : E2 × E2 := (v₀ x₀, v₁ x₀) with hp₀
  have hne01 : (om p₀).1 ≠ (om p₀).2 := fun h => by
    have h' : Z₀ (v₀ x₀) = Z₁ (v₁ x₀) := h
    have h2 : p1Mob e (pt 0) = p1Mob e (pt 1) := by rw [← hb₀, ← hb₁, h']
    exact absurd (pt_injective (p1Mob_injective e h2)) (by decide)
  set s₀ : ℂ := ((om p₀).1 - (om p₀).2) / (1 + Complex.I) with hs₀'
  have hs₀0 : s₀ ≠ 0 := div_ne_zero (sub_ne_zero.2 hne01) p1tt_one_add_I
  set O : Set (E2 × E2) := {p | (om p).1 ≠ (om p).2} ∩
    (fun p => ((om p).1 - (om p).2) / (1 + Complex.I) / s₀) ⁻¹' Complex.slitPlane with hO
  have hc1 : Continuous fun p => (om p).1 := continuous_fst.comp homs.continuous
  have hc2 : Continuous fun p => (om p).2 := continuous_snd.comp homs.continuous
  have hOo : IsOpen O := (isOpen_ne_fun hc1 hc2).inter (Complex.isOpen_slitPlane.preimage
    (((hc1.sub hc2).div_const _).div_const _))
  have hp₀O : p₀ ∈ O := ⟨hne01, by
    change s₀ / s₀ ∈ Complex.slitPlane
    rw [div_self hs₀0]; exact Complex.one_mem_slitPlane⟩
  have hgs : ContDiffOn ℝ ∞ (fun p => p1ttSg s₀ (om p)) O := fun p hp =>
    (ContDiffAt.comp (g := p1ttSg s₀) p (p1tt_sg_contDiffAt hp.1 hp.2)
      homs.contDiffAt).contDiffWithinAt
  -- the pair
  have hUo : IsOpen (U₀ ∩ U₁) := hU₀.inter hU₁
  have hpc : ContinuousOn (fun x => (v₀ x, v₁ x)) (U₀ ∩ U₁) :=
    (hc₀.mono inter_subset_left).prodMk (hc₁.mono inter_subset_right)
  set U : Set (EU 0) := (U₀ ∩ U₁) ∩ (fun x => (v₀ x, v₁ x)) ⁻¹' O with hU
  have hUo' : IsOpen U := hpc.isOpen_inter_preimage hUo hOo
  have hxU : x₀ ∈ U := ⟨⟨hx₀, hx₁⟩, hp₀O⟩
  have hUd : IsScDomain (E := EU) U := p1nsi_isScDomain hUo'
  have hps : IsScSmooth (F := (ScBanach.const E2).prod (ScBanach.const E2)) U
      (fun x => (v₀ x, v₁ x)) :=
    (hs₀.of_subset hUd fun x hx => hx.1.1).scPair hUd (hs₁.of_subset hUd fun x hx => hx.1.2)
  have hsm : IsScSmooth (E := (ScBanach.const E2).prod (ScBanach.const E2))
      (F := ScBanach.const (ℂ × ℂ)) O (fun p => p1ttSg s₀ (om p)) :=
    IsScSmooth.of_contDiffOn_finiteDimensional (p1nsi_isScDomain hOo) hgs
  have hvs := IsScSmooth.comp hUd (p1nsi_isScDomain hOo) hsm hps fun x hx => hx.2
  have hval : ∀ x ∈ U, ∀ a,
      p1Mob (p1ttCf (fun _ => 0) p1ttK2 p1ttDp (a, p1ttSg s₀ (om (v₀ x, v₁ x)))) (pt 0) =
        p1ttU (Z₀ (v₀ x)) ∧
      p1Mob (p1ttCf (fun _ => 0) p1ttK2 p1ttDp (a, p1ttSg s₀ (om (v₀ x, v₁ x)))) (pt 1) =
        p1ttU (Z₁ (v₁ x)) := fun x hx a => by
    obtain ⟨k1, k2⟩ := p1tt_sg hs₀0 hx.2.1
    constructor
    · rw [← p1ttU_one, p1tt_cf_U]; exact congrArg p1ttU k1
    · rw [← p1ttU_negI, p1tt_cf_U]; exact congrArg p1ttU k2
  refine ⟨U, fun x => p1ttSg s₀ (om (v₀ x, v₁ x)), hUo', hxU,
    hgs.continuousOn.comp (hpc.mono fun x hx => hx.1) fun x hx => hx.2, hvs, fun a y => ?_,
    fun x hx a => ?_⟩
  · obtain ⟨k1, k2⟩ := hval x₀ hxU a
    refine congrFun (p1tt_mob_ext (fun i => ?_)) y
    fin_cases i
    · exact k1.trans hb₀
    · exact k2.trans hb₁
    · exact (p1tt_cf_pt2 _).trans he2.symm
  · obtain ⟨k1, k2⟩ := hval x hx a
    rw [k1, k2]
    exact ⟨hv₀ x hx.1.1, hv₁ x hx.1.2⟩

end Moved

end GWMemoir
