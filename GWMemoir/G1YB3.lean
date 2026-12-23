import GWMemoir.G1YB2

/-!
# The isomorphisms of the tori `T_τ` are the matrices `A ∈ SL₂(ℤ)` with `A τ = τ'`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.2, 1.3
(isomorphisms of noded Riemann surfaces, stability) and Definition 3.9, for the tori
`T_τ = ℂ / (iℤ + τℤ)`, `Re τ > 0`, with the marked point `0` (`GWMemoir.G1YB1`), with the
conventions of `GWMemoir.G1YB2`.

* **`g1yb_lin`**: a holomorphic map `F : T_τ → T_{τ'}` with `F(0) = 0` is induced by `ζ ↦ c ζ`:
  `F ∘ π_τ` lifts locally to holomorphic maps, whose derivative is entire and periodic, hence
  constant.
* **`g1yb_classify`**: every isomorphism `(T_τ, 0) → (T_{τ'}, 0)` is `g1yb_iso A h` for exactly one
  `A ∈ SL₂(ℤ)`, and `A τ = τ'`.
* **`g1yb_isoEquiv`**: the bijection between the isomorphisms and `{A | A τ = τ'}`;
  `g1yb_mat f` is the matrix of `f` and **`g1yb_mult f`** the multiplier `c`;
  `g1yb_apply_mat`, `g1yb_mult_pi`: `f` is the linear map `g1yb_mat f` of `S¹ × S¹`, induced by
  `ζ ↦ c ζ`; `g1yb_mult_mfderiv`;
  `g1yb_mat_trans`, `g1yb_mult_trans`, `g1yb_mat_refl`, `g1yb_mult_refl`,
  `g1yb_mat_symm`, `g1yb_mult_symm`; **`g1yb_mult_injective`**: `f` is determined by `c`;
  `g1yb_mult_lattice`: `c Λ_τ = Λ_{τ'}`.
* **`g1yb_mult_of_lattice`**: conversely, every `c ≠ 0` with `c Λ_τ = Λ_{τ'}` is the multiplier of
  an isomorphism.
* **`g1yb_properlyDiscontinuous`**: `SL₂(ℤ)` acts properly discontinuously on the shapes.
* **`g1yb_surf_stable`**: `(T_τ, 0)` is stable; `g1yb_autEquiv`: its automorphisms are the
  stabilizer of `τ`, which contains `-1`; `g1yb_card_aut_one`, `g1yb_card_aut_rho`: there are four
  for `τ = 1` and six for `τ = √3/2 + i/2`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology MatrixGroups
open Set Function Filter

noncomputable section

namespace GWMemoir

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ
local notation "ℍ" => UpperHalfPlane

/-! ## 1. Holomorphic maps of tori -/

section Lin

variable {τ τ' : G1ybSh} (F : G1ybTor τ → G1ybTor τ')

/-- The derivative of `F` at `x`, read as a complex number (its value on `1`). -/
def g1yb_D (x : G1ybTor τ) : ℂ :=
  gwIsoT_E.symm (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x (gwIsoT_E 1))

/-- Every point of `ℂ` is congruent modulo the lattice to a point of the closed ball of radius
`|τ| + 1`. -/
lemma g1yb_reduce (τ : G1ybSh) (ζ : ℂ) : ∃ ζ' ∈ Metric.closedBall (0 : ℂ) (‖τ.1‖ + 1),
    g1yb_pi τ ζ' = g1yb_pi τ ζ := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (g1yb_uvEquiv τ).symm.surjective ζ
  change ∃ ζ' ∈ Metric.closedBall (0 : ℂ) (‖τ.1‖ + 1),
    g1yb_pi τ ζ' = g1yb_pi τ ((x : ℂ) * τ.1 + (y : ℂ) * Complex.I)
  refine ⟨((Int.fract x : ℝ) : ℂ) * τ.1 + ((Int.fract y : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Int.fract_nonneg _), Real.norm_of_nonneg (Int.fract_nonneg _)]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one x).le)
      (Int.fract_lt_one y).le
  · rw [← sub_eq_zero, ← map_sub, g1yb_pi_eq_zero_iff]
    refine ⟨-⌊x⌋, -⌊y⌋, ?_⟩
    have hx : ((Int.fract x : ℝ) : ℂ) = x - (⌊x⌋ : ℂ) := by
      rw [Int.fract]; push_cast; rfl
    have hy : ((Int.fract y : ℝ) : ℂ) = y - (⌊y⌋ : ℂ) := by
      rw [Int.fract]; push_cast; rfl
    rw [hx, hy]
    push_cast
    ring

variable {F}
  (hF : ∀ x, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x)
  (hJ : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x).comp gwIsoT_Jc =
      gwIsoT_Jc.comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x))

include hF hJ

/-- **Local lifts**: near every `ζ₀ ∈ ℂ`, `F ∘ π_τ` lifts through `π_{τ'}` to a holomorphic map
with derivative `D(π_τ ζ)`. -/
lemma g1yb_local_lift (ζ₀ : ℂ) :
    ∃ U : Set ℂ, IsOpen U ∧ ζ₀ ∈ U ∧ ∃ h : ℂ → ℂ, ∀ ζ ∈ U,
      g1yb_pi τ' (h ζ) = F (g1yb_pi τ ζ) ∧ HasDerivAt h (g1yb_D F (g1yb_pi τ ζ)) ζ := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  obtain ⟨s, V, hV, hmem, hs, hπ⟩ := (g1yb_cov τ').sec (F (g1yb_pi τ ζ₀))
  have hcont : Continuous (F ∘ g1yb_pi τ) := hFc.comp (g1yb_continuous_pi τ)
  refine ⟨(F ∘ g1yb_pi τ) ⁻¹' V, hV.preimage hcont, hmem,
    fun ζ => s (F (g1yb_pi τ ζ)), fun ζ hζ => ⟨hπ _ hζ, ?_⟩⟩
  have d1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (g1yb_pi τ) ζ :=
    ((g1yb_cov τ).smooth ζ).mdifferentiableAt (by simp)
  have d2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (F ∘ g1yb_pi τ) ζ := (hF _).comp ζ d1
  have d3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) s (F (g1yb_pi τ ζ)) :=
    (hs.contMDiffAt (hV.mem_nhds hζ)).mdifferentiableAt (by simp)
  set h : ℂ → ℂ := fun ζ => s (F (g1yb_pi τ ζ)) with hh
  have d4 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h ζ := d3.comp ζ d2
  have d5 : DifferentiableAt ℝ h ζ := d4.differentiableAt
  have d6 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (g1yb_pi τ') (h ζ) :=
    ((g1yb_cov τ').smooth _).mdifferentiableAt (by simp)
  have ev : (g1yb_pi τ' ∘ h) =ᶠ[𝓝 ζ] (F ∘ g1yb_pi τ) := by
    filter_upwards [(hV.preimage hcont).mem_nhds hζ] with z hz
    exact hπ _ hz
  have e1 := ev.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, E2))
  rw [mfderiv_comp ζ d6 d4, mfderiv_comp ζ (hF _) d1, (g1yb_cov τ').deriv, (g1yb_cov τ).deriv,
    mfderiv_eq_fderiv] at e1
  refine hasDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_of_restrictScalars ℝ d5.hasFDerivAt ?_)
  refine ContinuousLinearMap.ext fun (w : ℂ) => ?_
  have e2 : gwIsoT_E (fderiv ℝ h ζ w) = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F (g1yb_pi τ ζ) (gwIsoT_E w) :=
    congrArg (fun L : ℂ →L[ℝ] E2 => L w) e1
  have e3 : fderiv ℝ h ζ w = gwIsoT_E.symm (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F (g1yb_pi τ ζ)
      (gwIsoT_E w)) := (gwIsoT_E.symm_apply_eq.2 e2.symm).symm
  change w • g1yb_D F (g1yb_pi τ ζ) = fderiv ℝ h ζ w
  rw [e3, smul_eq_mul]
  exact (gwIsoF_mul_of_comm (hJ (g1yb_pi τ ζ)) w).symm

/-- The derivative `D ∘ π_τ` is an entire function. -/
lemma g1yb_D_differentiable : Differentiable ℂ (g1yb_D F ∘ g1yb_pi τ) := by
  intro ζ₀
  obtain ⟨U, hU, hζ₀, h, hh⟩ := g1yb_local_lift hF hJ ζ₀
  have hd : DifferentiableOn ℂ h U := fun ζ hζ =>
    (hh ζ hζ).2.differentiableAt.differentiableWithinAt
  refine (((hd.deriv hU) ζ₀ hζ₀).differentiableAt (hU.mem_nhds hζ₀)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hζ₀] with ζ hζ
  exact (hh ζ hζ).2.deriv.symm

/-- **Liouville**: the derivative `D ∘ π_τ` is periodic and entire, hence constant. -/
lemma g1yb_D_const (ζ : ℂ) : g1yb_D F (g1yb_pi τ ζ) = g1yb_D F 0 := by
  have hG := g1yb_D_differentiable hF hJ
  have h := hG.apply_eq_apply_of_bounded ?_ ζ 0
  · simpa only [comp_apply, map_zero] using h
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (‖τ.1‖ + 1)).exists_bound_of_continuousOn
    hG.continuous.continuousOn
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, ?_⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨z', hz', e⟩ := g1yb_reduce τ z
  have := hC z' hz'
  rwa [comp_apply, e] at this

/-- **A holomorphic map `T_τ → T_{τ'}` keeping `0` is induced by `ζ ↦ c ζ`**, `c = D(0)`. -/
theorem g1yb_lin (h0 : F 0 = 0) (ζ : ℂ) :
    F (g1yb_pi τ ζ) = g1yb_pi τ' (g1yb_D F 0 * ζ) := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  set c := g1yb_D F 0
  set S := {ζ : ℂ | F (g1yb_pi τ ζ) = g1yb_pi τ' (c * ζ)}
  have hcl : IsClosed S := isClosed_eq (hFc.comp (g1yb_continuous_pi τ))
    ((g1yb_continuous_pi τ').comp (continuous_const.mul continuous_id))
  have hop : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro ζ₀ hζ₀
    obtain ⟨U, hU, hζU, h, hh⟩ := g1yb_local_lift hF hJ ζ₀
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU ζ₀ hζU
    refine ⟨ε, hε, fun ζ hζ => ?_⟩
    have hderiv : ∀ z ∈ Metric.ball ζ₀ ε, HasDerivAt (fun z => h z - c * z) 0 z := by
      intro z hz
      have := (hh z (hb hz)).2.sub ((hasDerivAt_id z).const_mul c)
      rw [g1yb_D_const hF hJ z, mul_one, sub_self] at this
      exact this
    have e := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball ζ₀ ε).isPreconnected
      (fun z hz => (hderiv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hderiv z hz).deriv) hζ (Metric.mem_ball_self hε)
    change F (g1yb_pi τ ζ) = g1yb_pi τ' (c * ζ)
    have hζ₀' : F (g1yb_pi τ ζ₀) = g1yb_pi τ' (c * ζ₀) := hζ₀
    rw [← (hh ζ (hb hζ)).1, show h ζ = h ζ₀ - c * ζ₀ + c * ζ by linear_combination e,
      map_add, map_sub, (hh ζ₀ hζU).1, hζ₀', sub_self, zero_add]
  have h0S : (0 : ℂ) ∈ S := by
    change F (g1yb_pi τ 0) = g1yb_pi τ' (c * 0)
    rw [map_zero, mul_zero, map_zero, h0]
  rcases isClopen_iff.1 ⟨hcl, hop⟩ with h | h
  · rw [h] at h0S; exact absurd h0S (notMem_empty _)
  · have : ζ ∈ S := by rw [h]; trivial
    exact this

end Lin

/-! ## 2. Complex numbers mapping one lattice onto another -/

section Lattice

variable {τ τ' : G1ybSh}

lemma g1yb_pi_tau (τ : G1ybSh) : g1yb_pi τ τ.1 = 0 :=
  (g1yb_pi_eq_zero_iff τ _).2 ⟨1, 0, by simp⟩

lemma g1yb_pi_I (τ : G1ybSh) : g1yb_pi τ Complex.I = 0 :=
  (g1yb_pi_eq_zero_iff τ _).2 ⟨0, 1, by simp⟩

/-- If `c τ = p τ' + r i` and `c i = q τ' + s i` then `|c|² Re τ = (p s - q r) Re τ'`. -/
lemma g1yb_covol {c : ℂ} {p q r s : ℤ}
    (h1 : c * τ.1 = (p : ℂ) * τ'.1 + (r : ℂ) * Complex.I)
    (h2 : c * Complex.I = (q : ℂ) * τ'.1 + (s : ℂ) * Complex.I) :
    ‖c‖ ^ 2 * τ.1.re = ((p * s - q * r : ℤ) : ℝ) * τ'.1.re := by
  have e1 := congrArg Complex.re h1
  have e2 := congrArg Complex.im h1
  have e3 := congrArg Complex.re h2
  have e4 := congrArg Complex.im h2
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re,
    Complex.I_im, Complex.intCast_re, Complex.intCast_im] at e1 e2 e3 e4
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  push_cast
  linear_combination (p * τ'.1.re) * e4 - (p * τ'.1.im + r) * e3 + c.re * e1 + c.im * e2

/-- **`c, c'` with `c' c = 1`, `c Λ_τ ⊂ Λ_{τ'}` and `c' Λ_{τ'} ⊂ Λ_τ`: `c` is the multiplier of
exactly one `A ∈ SL₂(ℤ)` with `A τ = τ'`.** -/
theorem g1yb_exists_mat {c c' : ℂ} (hcc : c' * c = 1)
    (hΛ : ∀ w, g1yb_pi τ w = 0 → g1yb_pi τ' (c * w) = 0)
    (hΛ' : ∀ w, g1yb_pi τ' w = 0 → g1yb_pi τ (c' * w) = 0) :
    ∃ A : SL2, A • τ = τ' ∧ g1yb_c A τ = c := by
  obtain ⟨p, r, h1⟩ := (g1yb_pi_eq_zero_iff τ' _).1 (hΛ _ (g1yb_pi_tau τ))
  obtain ⟨q, s, h2⟩ := (g1yb_pi_eq_zero_iff τ' _).1 (hΛ _ (g1yb_pi_I τ))
  obtain ⟨p', r', h1'⟩ := (g1yb_pi_eq_zero_iff τ _).1 (hΛ' _ (g1yb_pi_tau τ'))
  obtain ⟨q', s', h2'⟩ := (g1yb_pi_eq_zero_iff τ _).1 (hΛ' _ (g1yb_pi_I τ'))
  have hc : c ≠ 0 := right_ne_zero_of_mul_eq_one hcc
  have hc' : c' ≠ 0 := left_ne_zero_of_mul_eq_one hcc
  have v := g1yb_covol h1 h2
  have v' := g1yb_covol h1' h2'
  set d : ℤ := p * s - q * r
  set d' : ℤ := p' * s' - q' * r'
  have ht := τ.2
  have ht' := τ'.2
  have hd : 0 < d := by
    have : 0 < (d : ℝ) * τ'.1.re := v ▸ mul_pos (pow_pos (norm_pos_iff.2 hc) 2) ht
    exact_mod_cast pos_of_mul_pos_left this ht'.le
  have hd' : 0 < d' := by
    have : 0 < (d' : ℝ) * τ.1.re := v' ▸ mul_pos (pow_pos (norm_pos_iff.2 hc') 2) ht'
    exact_mod_cast pos_of_mul_pos_left this ht.le
  have hdd : d' * d = 1 := by
    have hn : ‖c'‖ ^ 2 * ‖c‖ ^ 2 = 1 := by
      rw [← mul_pow, ← norm_mul, hcc, norm_one, one_pow]
    have : ((d' : ℝ) * d) * (τ.1.re * τ'.1.re) = 1 * (τ.1.re * τ'.1.re) := by
      calc ((d' : ℝ) * d) * (τ.1.re * τ'.1.re) = (d' * τ.1.re) * (d * τ'.1.re) := by ring
        _ = (‖c'‖ ^ 2 * τ'.1.re) * (‖c‖ ^ 2 * τ.1.re) := by rw [← v, ← v']
        _ = (‖c'‖ ^ 2 * ‖c‖ ^ 2) * (τ.1.re * τ'.1.re) := by ring
        _ = _ := by rw [hn]
    have := mul_right_cancel₀ (mul_pos ht ht').ne' this
    exact_mod_cast this
  have hd1 : d = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdd with h | h
    · exact h.2
    · omega
  set A : SL2 := ⟨!![p, q; r, s], by rw [Matrix.det_fin_two_of]; exact hd1⟩
  have a00 : A.1 0 0 = p := rfl
  have a01 : A.1 0 1 = q := rfl
  have a10 : A.1 1 0 = r := rfl
  have a11 : A.1 1 1 = s := rfl
  have hdC : (p : ℂ) * s - q * r = 1 := by exact_mod_cast hd1
  have hcA : g1yb_c A τ = c := by
    refine inv_eq_of_mul_eq_one_left ?_
    rw [g1yb_den, a00, a01]
    linear_combination (q * Complex.I) * h1 - (p * Complex.I) * h2 + hdC +
      (p * c - p * s + q * r) * Complex.I_sq
  refine ⟨A, ?_, hcA⟩
  have k1 := g1yb_c_tau A τ
  have k2 := g1yb_c_I A τ
  rw [hcA, a00, a10] at k1
  rw [hcA, a01, a11] at k2
  apply G1ybSh.ext
  have z1 : (p : ℂ) * ((A • τ).1 - τ'.1) = 0 := by linear_combination h1 - k1
  have z2 : (q : ℂ) * ((A • τ).1 - τ'.1) = 0 := by linear_combination h2 - k2
  have z3 : (A • τ).1 - τ'.1 = 0 := by
    linear_combination (s : ℂ) * z1 - (r : ℂ) * z2 - ((A • τ).1 - τ'.1) * hdC
  exact sub_eq_zero.1 z3

end Lattice

/-! ## 3. The classification -/

section Classify

variable {τ τ' τ'' : G1ybSh}

lemma g1yb_iso_mdiff (f : (g1yb_surf τ).Iso (g1yb_surf τ')) (x : G1ybTor τ) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f.φ : G1ybTor τ → G1ybTor τ') x := f.mdifferentiableAt x

lemma g1yb_iso_lin (f : (g1yb_surf τ).Iso (g1yb_surf τ')) :
    ∃ c : ℂ, ∀ ζ, (f.φ : G1ybTor τ → G1ybTor τ') (g1yb_pi τ ζ) = g1yb_pi τ' (c * ζ) :=
  ⟨_, g1yb_lin (F := (f.φ : G1ybTor τ → G1ybTor τ')) (g1yb_iso_mdiff f) (fun x => f.holo x)
    (f.marked 0)⟩

/-- **Every isomorphism `(T_τ, 0) → (T_{τ'}, 0)` is `A : S¹ × S¹ → S¹ × S¹` for an
`A ∈ SL₂(ℤ)` with `A τ = τ'`.** -/
theorem g1yb_classify (f : (g1yb_surf τ).Iso (g1yb_surf τ')) :
    ∃ (A : SL2) (h : A • τ = τ'), f = g1yb_iso A h := by
  obtain ⟨c, hc⟩ := g1yb_iso_lin f
  obtain ⟨c', hc'⟩ := g1yb_iso_lin f.symm
  have f0 : f.φ (0 : G1ybTor τ) = (0 : G1ybTor τ') := f.marked 0
  have f0' : f.symm.φ (0 : G1ybTor τ') = (0 : G1ybTor τ) := f.symm.marked 0
  have hff : ∀ x : G1ybTor τ, f.symm.φ (f.φ x) = x := fun x => f.φ.symm_apply_apply x
  have hcc : c' * c = 1 := by
    by_contra hd
    have hd' : c' * c - 1 ≠ 0 := sub_ne_zero.2 hd
    have hm := g1yb_m_pos τ
    set v : ℂ := ((g1yb_m τ / 2 : ℝ) : ℂ) with hv
    have hvn : ‖v‖ = g1yb_m τ / 2 := by
      rw [hv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have e : g1yb_pi τ ((c' * c - 1) * (v / (c' * c - 1))) = 0 := by
      have := hff (g1yb_pi τ (v / (c' * c - 1)))
      rw [hc, hc', ← mul_assoc] at this
      rw [sub_mul, one_mul, map_sub, this, sub_self]
    rw [mul_div_cancel₀ _ hd'] at e
    have := g1yb_le_norm τ e (norm_pos_iff.1 (by rw [hvn]; linarith))
    linarith
  obtain ⟨A, hA, hcA⟩ := g1yb_exists_mat (τ := τ) (τ' := τ') hcc
    (fun w hw => by rw [← hc, hw, f0]) (fun w hw => by rw [← hc', hw, f0'])
  refine ⟨A, hA, NodalSurface.Iso.ext fun x => ?_⟩
  obtain ⟨ζ, rfl⟩ := g1yb_pi_surjective τ x
  exact (hc ζ).trans (by rw [← hcA]; exact (g1yb_iso_pi A hA ζ).symm)

/-- **The isomorphisms `(T_τ, 0) → (T_{τ'}, 0)` are the matrices `A` with `A τ = τ'`.** -/
def g1yb_isoEquiv (τ τ' : G1ybSh) :
    {A : SL2 // A • τ = τ'} ≃ (g1yb_surf τ).Iso (g1yb_surf τ') :=
  Equiv.ofBijective (fun A => g1yb_iso A.1 A.2)
    ⟨fun A B h => Subtype.ext (g1yb_iso_injective A.2 B.2 h), fun f => by
      obtain ⟨A, h, rfl⟩ := g1yb_classify f
      exact ⟨⟨A, h⟩, rfl⟩⟩

lemma g1yb_isoEquiv_apply (A : {A : SL2 // A • τ = τ'}) :
    g1yb_isoEquiv τ τ' A = g1yb_iso A.1 A.2 := rfl

theorem g1yb_nonempty_iso_iff :
    Nonempty ((g1yb_surf τ).Iso (g1yb_surf τ')) ↔ ∃ A : SL2, A • τ = τ' :=
  ⟨fun ⟨f⟩ => let ⟨A, h, _⟩ := g1yb_classify f; ⟨A, h⟩, fun ⟨A, h⟩ => ⟨g1yb_iso A h⟩⟩

/-- **The matrix of an isomorphism.** -/
def g1yb_mat (f : (g1yb_surf τ).Iso (g1yb_surf τ')) : SL2 := ((g1yb_isoEquiv τ τ').symm f).1

/-- **The multiplier `c` of an isomorphism `ζ ↦ c ζ`.** -/
def g1yb_mult (f : (g1yb_surf τ).Iso (g1yb_surf τ')) : ℂ := g1yb_c (g1yb_mat f) τ

theorem g1yb_mat_smul (f : (g1yb_surf τ).Iso (g1yb_surf τ')) : g1yb_mat f • τ = τ' :=
  ((g1yb_isoEquiv τ τ').symm f).2

theorem g1yb_iso_mat (f : (g1yb_surf τ).Iso (g1yb_surf τ')) :
    g1yb_iso (g1yb_mat f) (g1yb_mat_smul f) = f := (g1yb_isoEquiv τ τ').apply_symm_apply f

theorem g1yb_mat_iso (A : SL2) (h : A • τ = τ') : g1yb_mat (g1yb_iso A h) = A :=
  congrArg Subtype.val ((g1yb_isoEquiv τ τ').symm_apply_apply ⟨A, h⟩)

theorem g1yb_mult_iso (A : SL2) (h : A • τ = τ') : g1yb_mult (g1yb_iso A h) = g1yb_c A τ := by
  rw [g1yb_mult, g1yb_mat_iso]

/-- `f` is the linear map `g1yb_mat f` of `S¹ × S¹`. -/
theorem g1yb_apply_mat (f : (g1yb_surf τ).Iso (g1yb_surf τ')) (x : UnitAddCircle × UnitAddCircle) :
    f.φ (x : G1ybTor τ) = g1yb_sl (g1yb_mat f) x := by
  conv_lhs => rw [← g1yb_iso_mat f]
  rfl

/-- `f` is induced by `ζ ↦ c ζ`. -/
theorem g1yb_mult_pi (f : (g1yb_surf τ).Iso (g1yb_surf τ')) (ζ : ℂ) :
    f.φ (g1yb_pi τ ζ) = g1yb_pi τ' (g1yb_mult f * ζ) := by
  conv_lhs => rw [← g1yb_iso_mat f]
  exact g1yb_iso_pi _ _ ζ

/-- The derivative of `f` in the charts is multiplication by `c`. -/
theorem g1yb_mult_mfderiv (f : (g1yb_surf τ).Iso (g1yb_surf τ')) (x : G1ybTor τ) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f.φ : G1ybTor τ → G1ybTor τ') x = gwIsoT_mulL (g1yb_mult f) :=
  (g1yb_cov τ).mfderiv_of (g1yb_cov τ') (F := (f.φ : G1ybTor τ → G1ybTor τ')) (g1yb_mult_pi f) x

theorem g1yb_mult_ne (f : (g1yb_surf τ).Iso (g1yb_surf τ')) : g1yb_mult f ≠ 0 := g1yb_c_ne _ _

/-- **An isomorphism is determined by its multiplier.** -/
theorem g1yb_mult_injective : Injective (g1yb_mult (τ := τ) (τ' := τ')) := fun f g h => by
  have e := g1yb_c_injective (g1yb_mat_smul f) (g1yb_mat_smul g) h
  exact (g1yb_isoEquiv τ τ').symm.injective (Subtype.ext e)

theorem g1yb_mat_trans (f : (g1yb_surf τ).Iso (g1yb_surf τ'))
    (g : (g1yb_surf τ').Iso (g1yb_surf τ'')) :
    g1yb_mat (f.trans g) = g1yb_mat g * g1yb_mat f := by
  conv_lhs => rw [← g1yb_iso_mat f, ← g1yb_iso_mat g, g1yb_iso_trans]
  exact g1yb_mat_iso _ _

theorem g1yb_mult_trans (f : (g1yb_surf τ).Iso (g1yb_surf τ'))
    (g : (g1yb_surf τ').Iso (g1yb_surf τ'')) :
    g1yb_mult (f.trans g) = g1yb_mult g * g1yb_mult f := by
  rw [g1yb_mult, g1yb_mat_trans, g1yb_c_mul, g1yb_mat_smul]
  rfl

theorem g1yb_mat_refl : g1yb_mat (NodalSurface.Iso.refl (g1yb_surf τ)) = 1 := by
  rw [← g1yb_iso_one, g1yb_mat_iso]

theorem g1yb_mult_refl : g1yb_mult (NodalSurface.Iso.refl (g1yb_surf τ)) = 1 := by
  rw [g1yb_mult, g1yb_mat_refl, g1yb_c_one]

theorem g1yb_mat_symm (f : (g1yb_surf τ).Iso (g1yb_surf τ')) :
    g1yb_mat f.symm = (g1yb_mat f)⁻¹ := by
  conv_lhs => rw [← g1yb_iso_mat f, g1yb_iso_symm]
  exact g1yb_mat_iso _ _

theorem g1yb_mult_symm (f : (g1yb_surf τ).Iso (g1yb_surf τ')) :
    g1yb_mult f.symm = (g1yb_mult f)⁻¹ := by
  rw [g1yb_mult, g1yb_mat_symm, g1yb_mult, ← g1yb_c_inv, g1yb_mat_smul]

/-- **`c Λ_τ = Λ_{τ'}`** for the multiplier of an isomorphism. -/
theorem g1yb_mult_lattice (f : (g1yb_surf τ).Iso (g1yb_surf τ')) (w : ℂ) :
    g1yb_pi τ' (g1yb_mult f * w) = 0 ↔ g1yb_pi τ w = 0 := by
  rw [← g1yb_mult_pi]
  have f0 : f.φ (0 : G1ybTor τ) = (0 : G1ybTor τ') := f.marked 0
  exact ⟨fun h => f.φ.injective (h.trans f0.symm), fun h => (congrArg f.φ h).trans f0⟩

/-- **Every `c ≠ 0` with `c Λ_τ = Λ_{τ'}` is the multiplier of an isomorphism**, and of exactly
one. -/
theorem g1yb_mult_of_lattice {c : ℂ} (hc : c ≠ 0)
    (h : ∀ w, g1yb_pi τ' (c * w) = 0 ↔ g1yb_pi τ w = 0) :
    ∃! f : (g1yb_surf τ).Iso (g1yb_surf τ'), g1yb_mult f = c := by
  obtain ⟨A, hA, hcA⟩ := g1yb_exists_mat (τ := τ) (τ' := τ') (inv_mul_cancel₀ hc)
    (fun w hw => (h w).2 hw) (fun w hw => (h _).1 (by rwa [mul_inv_cancel_left₀ hc]))
  exact ⟨g1yb_iso A hA, (g1yb_mult_iso A hA).trans hcA, fun g hg =>
    g1yb_mult_injective (hg.trans ((g1yb_mult_iso A hA).trans hcA).symm)⟩

end Classify

/-! ## 4. Proper discontinuity, stability -/

/-- **`SL₂(ℤ)` acts properly discontinuously on the shapes.** -/
theorem g1yb_finite_meet {K L : Set G1ybSh} (hK : IsCompact K) (hL : IsCompact L) :
    {A : SL2 | ((A • ·) '' K ∩ L).Nonempty}.Finite := by
  have H := (properlyDiscontinuousSL2ZRange).finite_disjoint_inter_image
    (hK.image g1yb_toH.continuous) (hL.image g1yb_toH.continuous)
  let ι : SL2 → 𝒮ℒ := fun A => ⟨Matrix.SpecialLinearGroup.mapGL ℝ (g1yb_sw A), ⟨_, rfl⟩⟩
  have hι : Injective ι := fun A B h => g1yb_sw.injective
    (Matrix.SpecialLinearGroup.mapGL_injective (congrArg Subtype.val h))
  refine (H.preimage hι.injOn).subset ?_
  rintro A ⟨_, ⟨τ, hτ, rfl⟩, hτ'⟩
  refine ⟨g1yb_toH (A • τ), ⟨g1yb_toH τ, ⟨τ, hτ, rfl⟩, ?_⟩, ⟨_, hτ', rfl⟩⟩
  exact (g1yb_toH_smul A τ).symm

instance g1yb_properlyDiscontinuous : ProperlyDiscontinuousSMul SL2 G1ybSh :=
  ⟨fun hK hL => g1yb_finite_meet hK hL⟩

lemma g1yb_finite_smul_eq (τ τ' : G1ybSh) : {A : SL2 | A • τ = τ'}.Finite :=
  (g1yb_finite_meet (isCompact_singleton (x := τ)) (isCompact_singleton (x := τ'))).subset
    fun _ hA => ⟨τ', ⟨τ, rfl, hA⟩, rfl⟩

instance g1yb_finite_iso (τ τ' : G1ybSh) : Finite ((g1yb_surf τ).Iso (g1yb_surf τ')) :=
  have : Finite {A : SL2 // A • τ = τ'} := (g1yb_finite_smul_eq τ τ').to_subtype
  Finite.of_equiv _ (g1yb_isoEquiv τ τ')

/-- **`(T_τ, 0)` is stable** (Memoir Definition 1.3). -/
theorem g1yb_surf_stable (τ : G1ybSh) : (g1yb_surf τ).IsStable := g1yb_finite_iso τ τ

/-- **The automorphisms of `(T_τ, 0)` are the stabilizer of `τ`.** -/
def g1yb_autEquiv (τ : G1ybSh) :
    MulAction.stabilizer SL2 τ ≃ (g1yb_surf τ).Iso (g1yb_surf τ) :=
  (Equiv.subtypeEquivRight fun _ => MulAction.mem_stabilizer_iff).trans (g1yb_isoEquiv τ τ)

lemma g1yb_autEquiv_apply (τ : G1ybSh) (A : MulAction.stabilizer SL2 τ) :
    g1yb_autEquiv τ A = g1yb_iso A.1 (MulAction.mem_stabilizer_iff.1 A.2) := rfl

/-- The product in the stabilizer is the composition: `A B` is `B` followed by `A`. -/
theorem g1yb_autEquiv_mul (τ : G1ybSh) (A B : MulAction.stabilizer SL2 τ) :
    g1yb_autEquiv τ (A * B) = (g1yb_autEquiv τ B).trans (g1yb_autEquiv τ A) := by
  rw [g1yb_autEquiv_apply, g1yb_autEquiv_apply, g1yb_autEquiv_apply, g1yb_iso_trans]
  rfl

instance g1yb_finite_stab (τ : G1ybSh) : Finite (MulAction.stabilizer SL2 τ) :=
  (g1yb_finite_smul_eq τ τ).to_subtype

theorem g1yb_neg_one_mem_stab (τ : G1ybSh) : (-1 : SL2) ∈ MulAction.stabilizer SL2 τ :=
  g1yb_neg_one_smul τ

/-- The automorphisms of `(T_τ, 0)` are counted by the stabilizer of `z = i τ` for Mathlib's
action. -/
lemma g1yb_card_aut {τ : G1ybSh} (s : Finset SL2)
    (h : ∀ g : SL2, g • g1yb_toH τ = g1yb_toH τ ↔ g ∈ s) :
    Nat.card ((g1yb_surf τ).Iso (g1yb_surf τ)) = s.card := by
  have e : {A : SL2 // A • τ = τ} ≃ s := g1yb_sw.toEquiv.subtypeEquiv fun A => by
    rw [← h]
    change A • τ = τ ↔ g1yb_sw A • g1yb_toH τ = g1yb_toH τ
    rw [← g1yb_toH_smul]
    exact g1yb_toH.injective.eq_iff.symm
  rw [Nat.card_congr ((g1yb_isoEquiv τ τ).symm.trans e), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- **The square torus `τ = 1` has four automorphisms.** -/
theorem g1yb_card_aut_one :
    Nat.card ((g1yb_surf ⟨1, by simp⟩).Iso (g1yb_surf ⟨1, by simp⟩)) = 4 := by
  have hI : g1yb_toH ⟨1, by simp⟩ = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext
    rw [g1yb_toH_coe]
    simp
  rw [g1yb_card_aut {1, -1, ModularGroup.S, -ModularGroup.S} fun g => by
    rw [hI]; exact ModularGroup.stabilizer_I]
  decide

/-- The shape `√3/2 + i/2` of the hexagonal torus. -/
def g1yb_rho : G1ybSh := ⟨⟨√3 / 2, 1 / 2⟩, by positivity⟩

/-- **The hexagonal torus `τ = √3/2 + i/2` has six automorphisms.** -/
theorem g1yb_card_aut_rho : Nat.card ((g1yb_surf g1yb_rho).Iso (g1yb_surf g1yb_rho)) = 6 := by
  have hρ : g1yb_toH g1yb_rho = UpperHalfPlane.ρ := by
    apply UpperHalfPlane.ext
    rw [g1yb_toH_coe]
    apply Complex.ext <;> simp [g1yb_rho, UpperHalfPlane.ρ]; norm_num
  rw [g1yb_card_aut {1, -1, ModularGroup.S * ModularGroup.T, -(ModularGroup.S * ModularGroup.T),
    ModularGroup.T⁻¹ * ModularGroup.S, -(ModularGroup.T⁻¹ * ModularGroup.S)} fun g => by
    rw [hρ]; exact ModularGroup.stabilizer_ρ]
  decide

end GWMemoir
