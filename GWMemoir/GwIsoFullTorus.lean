import GWMemoir.GwIsoTorusHolo

/-!
# The glued tori `S_a` at the self-node are rigid

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces
`S_a`, pp. 13–14), Definition 3.9 (isomorphisms of the glued objects) and Proposition 3.12
(their automorphisms), for the glued torus `gwIsoT_surf` at the self-node of `sphereNode`
(`GWMemoir.GwIsoTorusSurf`).

The surface `S_a` (`0 < |a| < 1/2`) is identified by `Φ_a` with the torus `T_a = ℂ/Λ_a`,
`Λ_a = iℤ + (R + 2 + iϑ)ℤ`, where `R = φ(|a|)` and `ϑ = -arg a / 2π`.  This file shows that an
isomorphism of noded Riemann surfaces `S_a → S_{a'}` (a biholomorphism keeping the marked point
`e₀`) exists only for `a = a'`, and that the automorphisms of `S_a` are `1` and `R_a`.

* **`gwIsoF_lin`**: a holomorphic map `F : T → T'` of model tori with `F(0) = 0` is induced by
  `ζ ↦ c ζ`.  Near every point, `F ∘ π` lifts through the charts of `T'` to a holomorphic map
  (`gwIsoF_lift`); its derivative `D ∘ π` is entire and periodic, hence constant by Liouville
  (`gwIsoF_D_const`); the set where `F ∘ π = π' ∘ (c ·)` is then open and closed in `ℂ`.
* **`gwIsoF_classify`**: if moreover `F` has a holomorphic inverse keeping `0` and `L' > 1`,
  then `c = ±1`: `c` maps `Λ` into `Λ'`, the inverse factor `c'` maps `Λ'` into `Λ`, `c' c = 1`,
  and for `L' > 1` the shortest nonzero vectors of `Λ'` are `±i` (`gwIsoF_short`).  The lattices
  agree, so `L = L'` and `ϑ ≡ ϑ' mod ℤ` (`gwIsoF_params`).
* **`gwIsoF_surf_eq`**: `S_a ≅ S_{a'}` forces `a = a'`: `φ` is injective and
  `arg a ∈ (-π, π]` is determined by `ϑ mod ℤ` (`gwIsoF_param_inj`).
* **`gwIsoF_aut_cases`**: every automorphism of `S_a` is `1` (`c = 1`) or `R_a` (`c = -1`, as
  `Φ_a ∘ R_a = -Φ_a`); `gwIsoF_card_aut`: there are exactly two; `gwIsoF_surf_stable`.
* `gwIsoF_torus_witness`: at `a = 1/4`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Real-linear maps commuting with `i` -/

/-- A real-linear map of `E2` commuting with `i` is multiplication by a complex number. -/
lemma gwIsoF_mul_of_comm {M : E2 →L[ℝ] E2} (hM : M.comp gwIsoT_Jc = gwIsoT_Jc.comp M) (w : ℂ) :
    gwIsoT_E.symm (M (gwIsoT_E w)) = w * gwIsoT_E.symm (M (gwIsoT_E 1)) := by
  have hI : M (gwIsoT_E Complex.I) = gwIsoT_Jc (M (gwIsoT_E 1)) := by
    have h := congrArg (fun T => T (gwIsoT_E 1)) hM
    simp only [ContinuousLinearMap.coe_comp, comp_apply] at h
    rw [← h, gwIsoT_Jc_apply, LinearIsometryEquiv.symm_apply_apply, mul_one]
  have hw : gwIsoT_E w = (w.re : ℝ) • gwIsoT_E 1 + (w.im : ℝ) • gwIsoT_E Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [hw, map_add, map_smul, map_smul, hI, gwIsoT_Jc_apply, map_add, map_smul, map_smul,
    LinearIsometryEquiv.symm_apply_apply]
  conv_rhs => rw [← Complex.re_add_im w]
  simp only [Complex.real_smul]
  ring

/-! ## 2. Local lifts of a holomorphic map of tori -/

section Lift

variable {P P' : GwIsoTP} (F : GwIsoTor P → GwIsoTor P')

/-- The derivative of `F : T → T'` at `x`, read as a complex number (its value on `1`). -/
def gwIsoF_D (x : GwIsoTor P) : ℂ :=
  gwIsoT_E.symm (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x (gwIsoT_E 1))

variable {F}

/-- **Local lifts**: near every `ζ₀ ∈ ℂ`, `F ∘ π` lifts through `π'` to a holomorphic map `h`
with complex derivative `D(π ζ)`. -/
lemma gwIsoF_lift (hF : ∀ x, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x)
    (hJ : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x).comp gwIsoT_Jc =
      gwIsoT_Jc.comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x)) (ζ₀ : ℂ) :
    ∃ U : Set ℂ, IsOpen U ∧ ζ₀ ∈ U ∧ ∃ h : ℂ → ℂ, ∀ ζ ∈ U,
      gwIsoT_pi P' (h ζ) = F (gwIsoT_pi P ζ) ∧ HasDerivAt h (gwIsoF_D F (gwIsoT_pi P ζ)) ζ := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  set y₀ := F (gwIsoT_pi P ζ₀)
  set c := chartAt E2 y₀
  refine ⟨(F ∘ gwIsoT_pi P) ⁻¹' c.source,
    c.open_source.preimage (hFc.comp (gwIsoT_continuous_pi P)), mem_chart_source E2 y₀,
    fun ζ => gwIsoT_E.symm (c (F (gwIsoT_pi P ζ))), fun ζ hζ => ⟨?_, ?_⟩⟩
  · exact (gwIsoT_chart_spec P' y₀ _ hζ).2
  have hπ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (gwIsoT_pi P) ζ
      gwIsoT_E.toContinuousLinearEquiv.toContinuousLinearMap := by
    rw [← gwIsoT_pi_mfderiv P ζ]
    exact ((gwIsoT_contMDiffAt_pi P ζ).mdifferentiableAt (by simp)).hasMFDerivAt
  have hFd := (hF (gwIsoT_pi P ζ)).hasMFDerivAt
  have hcd : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) c (F (gwIsoT_pi P ζ))
      (ContinuousLinearMap.id ℝ E2) := by
    have h1 := (mdifferentiableAt_atlas (I := 𝓘(ℝ, E2)) (chart_mem_atlas E2 y₀) hζ).hasMFDerivAt
    rwa [mfderiv_chartAt_eq_tangentCoordChange hζ,
      gwIsoT_tcc P' (mem_chart_source E2 _) hζ] at h1
  have h2 := hasMFDerivAt_iff_hasFDerivAt.1 (hcd.comp ζ (hFd.comp ζ hπ))
  have h3 := (gwIsoT_E.symm.toContinuousLinearEquiv.hasFDerivAt
    (x := c (F (gwIsoT_pi P ζ)))).comp ζ h2
  refine hasDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_of_restrictScalars ℝ h3 ?_)
  refine ContinuousLinearMap.ext fun w => ?_
  change w • gwIsoF_D F (gwIsoT_pi P ζ) = gwIsoT_E.symm (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F
    (gwIsoT_pi P ζ) (gwIsoT_E w))
  rw [smul_eq_mul]
  exact (gwIsoF_mul_of_comm (hJ (gwIsoT_pi P ζ)) w).symm

end Lift

/-- Every point of `ℂ` is congruent modulo the lattice to a point of the closed ball of radius
`L + 1`. -/
lemma gwIsoF_reduce (P : GwIsoTP) (ζ : ℂ) : ∃ ζ' ∈ Metric.closedBall (0 : ℂ) (P.L + 1),
    gwIsoT_pi P ζ' = gwIsoT_pi P ζ := by
  set n : ℤ := ⌊ζ.re / P.L⌋
  set m : ℤ := ⌊ζ.im - n * P.ϑ⌋
  refine ⟨ζ - ((n : ℂ) * ⟨P.L, P.ϑ⟩ + (m : ℂ) * Complex.I), ?_, ?_⟩
  · have hL := gwIsoT_L_pos P
    have h1 : (n : ℝ) ≤ ζ.re / P.L := Int.floor_le _
    have h2 : ζ.re / P.L < n + 1 := Int.lt_floor_add_one _
    have h3 : (m : ℝ) ≤ ζ.im - n * P.ϑ := Int.floor_le _
    have h4 : ζ.im - n * P.ϑ < m + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ hL] at h1
    rw [div_lt_iff₀ hL] at h2
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hre : (ζ - ((n : ℂ) * ⟨P.L, P.ϑ⟩ + (m : ℂ) * Complex.I)).re = ζ.re - n * P.L := by
      simp
    have him : (ζ - ((n : ℂ) * ⟨P.L, P.ϑ⟩ + (m : ℂ) * Complex.I)).im =
        ζ.im - n * P.ϑ - m := by
      simp; ring
    rw [hre, him, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [map_sub, (gwIsoT_pi_eq_zero_iff P _).2 ⟨m, n, rfl⟩, sub_zero]

section Lin

variable {P P' : GwIsoTP} {F : GwIsoTor P → GwIsoTor P'}
  (hF : ∀ x, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x)
  (hJ : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x).comp gwIsoT_Jc =
      gwIsoT_Jc.comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x))

include hF hJ

/-- The derivative `D ∘ π` is an entire function. -/
lemma gwIsoF_D_differentiable : Differentiable ℂ (gwIsoF_D F ∘ gwIsoT_pi P) := by
  intro ζ₀
  obtain ⟨U, hU, hζ₀, h, hh⟩ := gwIsoF_lift hF hJ ζ₀
  have hd : DifferentiableOn ℂ h U := fun ζ hζ =>
    (hh ζ hζ).2.differentiableAt.differentiableWithinAt
  refine (((hd.deriv hU) ζ₀ hζ₀).differentiableAt (hU.mem_nhds hζ₀)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hζ₀] with ζ hζ
  exact (hh ζ hζ).2.deriv.symm

/-- **Liouville**: the derivative `D ∘ π` is periodic and entire, hence constant. -/
lemma gwIsoF_D_const (ζ : ℂ) : gwIsoF_D F (gwIsoT_pi P ζ) = gwIsoF_D F 0 := by
  have hG := gwIsoF_D_differentiable hF hJ
  have h := hG.apply_eq_apply_of_bounded ?_ ζ 0
  · simpa only [comp_apply, map_zero] using h
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (P.L + 1)).exists_bound_of_continuousOn
    hG.continuous.continuousOn
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, ?_⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨z', hz', e⟩ := gwIsoF_reduce P z
  have := hC z' hz'
  rwa [comp_apply, e] at this

/-- **A holomorphic map of tori keeping `0` is induced by `ζ ↦ c ζ`**, `c = D(0)`. -/
theorem gwIsoF_lin (h0 : F 0 = 0) (ζ : ℂ) :
    F (gwIsoT_pi P ζ) = gwIsoT_pi P' (gwIsoF_D F 0 * ζ) := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  set c := gwIsoF_D F 0
  set S := {ζ : ℂ | F (gwIsoT_pi P ζ) = gwIsoT_pi P' (c * ζ)}
  have hcl : IsClosed S := isClosed_eq (hFc.comp (gwIsoT_continuous_pi P))
    ((gwIsoT_continuous_pi P').comp (continuous_const.mul continuous_id))
  have hop : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro ζ₀ hζ₀
    obtain ⟨U, hU, hζU, h, hh⟩ := gwIsoF_lift hF hJ ζ₀
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU ζ₀ hζU
    refine ⟨ε, hε, fun ζ hζ => ?_⟩
    have hderiv : ∀ z ∈ Metric.ball ζ₀ ε, HasDerivAt (fun z => h z - c * z) 0 z := by
      intro z hz
      have := (hh z (hb hz)).2.sub ((hasDerivAt_id z).const_mul c)
      rw [gwIsoF_D_const hF hJ z] at this
      rw [mul_one, sub_self] at this
      exact this
    have e := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball ζ₀ ε).isPreconnected
      (fun z hz => (hderiv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hderiv z hz).deriv) hζ (Metric.mem_ball_self hε)
    change F (gwIsoT_pi P ζ) = gwIsoT_pi P' (c * ζ)
    have hζ₀' : F (gwIsoT_pi P ζ₀) = gwIsoT_pi P' (c * ζ₀) := hζ₀
    rw [← (hh ζ (hb hζ)).1, show h ζ = h ζ₀ - c * ζ₀ + c * ζ by linear_combination e,
      map_add, map_sub, (hh ζ₀ hζU).1, hζ₀', sub_self, zero_add]
  have h0S : (0 : ℂ) ∈ S := by
    change F (gwIsoT_pi P 0) = gwIsoT_pi P' (c * 0)
    rw [map_zero, mul_zero, map_zero, h0]
  rcases isClopen_iff.1 ⟨hcl, hop⟩ with h | h
  · rw [h] at h0S; exact absurd h0S (notMem_empty _)
  · have : ζ ∈ S := by rw [h]; trivial
    exact this

end Lin

/-! ## 4. The lattices -/

/-- `i` lies in the lattice. -/
lemma gwIsoF_pi_I (P : GwIsoTP) : gwIsoT_pi P Complex.I = 0 :=
  (gwIsoT_pi_eq_zero_iff P _).2 ⟨1, 0, by simp⟩

/-- `L + iϑ` lies in the lattice. -/
lemma gwIsoF_pi_tau (P : GwIsoTP) : gwIsoT_pi P ⟨P.L, P.ϑ⟩ = 0 :=
  (gwIsoT_pi_eq_zero_iff P _).2 ⟨0, 1, by simp⟩

/-- **For `L > 1` the nonzero lattice vectors of norm at most one are `±i`.** -/
lemma gwIsoF_short {P : GwIsoTP} (hP : 1 < P.L) {w : ℂ} (h : gwIsoT_pi P w = 0)
    (hn : ‖w‖ ≤ 1) (h0 : w ≠ 0) : w = Complex.I ∨ w = -Complex.I := by
  obtain ⟨m, n, rfl⟩ := (gwIsoT_pi_eq_zero_iff P w).1 h
  have hre : |((n : ℂ) * ⟨P.L, P.ϑ⟩ + (m : ℂ) * Complex.I).re| = |(n : ℝ)| * P.L := by
    simp [abs_mul, abs_of_pos (gwIsoT_L_pos P)]
  have hn0 : n = 0 := by
    by_contra hn0
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hn0
    have := (Complex.abs_re_le_norm ((n : ℂ) * ⟨P.L, P.ϑ⟩ + (m : ℂ) * Complex.I)).trans hn
    rw [hre] at this
    nlinarith
  subst hn0
  have hw : (((0 : ℤ) : ℂ) * ⟨P.L, P.ϑ⟩ + (m : ℂ) * Complex.I) = (m : ℂ) * Complex.I := by simp
  rw [hw] at hn h0 ⊢
  have hm0 : m ≠ 0 := by rintro rfl; simp at h0
  have hm : |(m : ℝ)| ≤ 1 := by
    have := hn
    rwa [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast] at this
  have hm' : |m| ≤ 1 := by exact_mod_cast hm
  rcases abs_le.1 hm' with ⟨h1, h2⟩
  have : m = 1 ∨ m = -1 := by omega
  rcases this with rfl | rfl
  · left; simp
  · right; simp

/-- A lattice vector `L + iϑ` of a second lattice determines its period. -/
lemma gwIsoF_period {P P' : GwIsoTP} (h : gwIsoT_pi P' ⟨P.L, P.ϑ⟩ = 0) :
    ∃ n m : ℤ, P.L = n * P'.L ∧ P.ϑ = n * P'.ϑ + m := by
  obtain ⟨m, n, e⟩ := (gwIsoT_pi_eq_zero_iff P' _).1 h
  have hre := congrArg Complex.re e
  have him := congrArg Complex.im e
  simp at hre him
  exact ⟨n, m, by linarith, by linarith⟩

/-- **Equal lattices**: if each `L + iϑ` lies in the other lattice, the parameters agree up to
an integer shift of the twist. -/
lemma gwIsoF_params {P P' : GwIsoTP} (h : gwIsoT_pi P' ⟨P.L, P.ϑ⟩ = 0)
    (h' : gwIsoT_pi P ⟨P'.L, P'.ϑ⟩ = 0) : P.L = P'.L ∧ ∃ m : ℤ, P.ϑ = P'.ϑ + m := by
  obtain ⟨n, m, hL, hϑ⟩ := gwIsoF_period h
  obtain ⟨n', m', hL', -⟩ := gwIsoF_period h'
  have p := gwIsoT_L_pos P
  have p' := gwIsoT_L_pos P'
  have hn : (1 : ℝ) ≤ n := by
    have : (0 : ℝ) < n := by
      by_contra hc; have hc := not_lt.1 hc; nlinarith
    have : (0 : ℤ) < n := by exact_mod_cast this
    exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  have hn' : (1 : ℝ) ≤ n' := by
    have : (0 : ℝ) < n' := by
      by_contra hc; have hc := not_lt.1 hc; nlinarith
    have : (0 : ℤ) < n' := by exact_mod_cast this
    exact_mod_cast (show (1 : ℤ) ≤ n' by omega)
  have hLL : P.L = P'.L := by nlinarith
  refine ⟨hLL, m, ?_⟩
  have : (n : ℝ) = 1 := by
    have : ((n : ℝ) - 1) * P'.L = 0 := by rw [sub_mul, ← hL, hLL]; ring
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  rw [hϑ, this, one_mul]

/-! ## 5. Biholomorphisms of tori keeping `0` -/

section Classify

variable {P P' : GwIsoTP} {F : GwIsoTor P → GwIsoTor P'} {F' : GwIsoTor P' → GwIsoTor P}

/-- **The classification**: for `L' > 1`, a biholomorphism `F : T → T'` keeping `0` is
induced by `ζ ↦ ζ` or by `ζ ↦ -ζ`, and the two tori have the same `L` and the same twist `ϑ`
modulo `ℤ`. -/
theorem gwIsoF_classify (hP' : 1 < P'.L)
    (hF : ∀ x, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x)
    (hJ : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x).comp gwIsoT_Jc =
      gwIsoT_Jc.comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x)) (h0 : F 0 = 0)
    (hF' : ∀ x, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) F' x)
    (hJ' : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F' x).comp gwIsoT_Jc =
      gwIsoT_Jc.comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F' x)) (h0' : F' 0 = 0)
    (hFF : ∀ x, F' (F x) = x) :
    (P.L = P'.L ∧ ∃ m : ℤ, P.ϑ = P'.ϑ + m) ∧
      ((∀ ζ, F (gwIsoT_pi P ζ) = gwIsoT_pi P' ζ) ∨
        ∀ ζ, F (gwIsoT_pi P ζ) = gwIsoT_pi P' (-ζ)) := by
  set c := gwIsoF_D F 0
  set c' := gwIsoF_D F' 0
  have hl := gwIsoF_lin hF hJ h0
  have hl' := gwIsoF_lin hF' hJ' h0'
  -- `c' c = 1`
  have hcc : c' * c = 1 := by
    by_contra hd
    have hd' : c' * c - 1 ≠ 0 := sub_ne_zero.2 hd
    have e : gwIsoT_pi P ((c' * c - 1) * (1 / 2 / (c' * c - 1))) = 0 := by
      have := hFF (gwIsoT_pi P (1 / 2 / (c' * c - 1)))
      rw [hl, hl', ← mul_assoc] at this
      rw [sub_mul, one_mul, map_sub, this, sub_self]
    rw [mul_div_cancel₀ _ hd'] at e
    have := gwIsoT_one_le_norm P e (by norm_num)
    norm_num at this
  have hc0 : c ≠ 0 := right_ne_zero_of_mul_eq_one hcc
  have hc0' : c' ≠ 0 := left_ne_zero_of_mul_eq_one hcc
  -- the lattices are mapped into each other
  have hΛ : ∀ w, gwIsoT_pi P w = 0 → gwIsoT_pi P' (c * w) = 0 := fun w hw => by
    rw [← hl, hw, h0]
  have hΛ' : ∀ w, gwIsoT_pi P' w = 0 → gwIsoT_pi P (c' * w) = 0 := fun w hw => by
    rw [← hl', hw, h0']
  have hn1 : 1 ≤ ‖c‖ := by
    have := gwIsoT_one_le_norm P' (hΛ _ (gwIsoF_pi_I P)) (mul_ne_zero hc0 Complex.I_ne_zero)
    rwa [norm_mul, Complex.norm_I, mul_one] at this
  have hn1' : 1 ≤ ‖c'‖ := by
    have := gwIsoT_one_le_norm P (hΛ' _ (gwIsoF_pi_I P')) (mul_ne_zero hc0' Complex.I_ne_zero)
    rwa [norm_mul, Complex.norm_I, mul_one] at this
  have hn : ‖c‖ ≤ 1 := by
    have := congrArg norm hcc
    rw [norm_mul, norm_one] at this
    nlinarith
  have hpm : c = 1 ∨ c = -1 := by
    have hcI : ‖c * Complex.I‖ ≤ 1 := by rwa [norm_mul, Complex.norm_I, mul_one]
    rcases gwIsoF_short hP' (hΛ _ (gwIsoF_pi_I P)) hcI (mul_ne_zero hc0 Complex.I_ne_zero) with
      h | h
    · left
      exact mul_right_cancel₀ Complex.I_ne_zero (h.trans (one_mul _).symm)
    · right
      exact mul_right_cancel₀ Complex.I_ne_zero (h.trans (neg_one_mul _).symm)
  have hpm' : c' = c := by
    rcases hpm with h | h
    · rw [h, mul_one] at hcc; rw [hcc, h]
    · rw [h, mul_neg_one, neg_eq_iff_eq_neg] at hcc; rw [hcc, h]
  -- `c = ±1` maps each lattice onto the other
  have hsign : ∀ {Q Q' : GwIsoTP} (w : ℂ), gwIsoT_pi Q' (c * w) = 0 → gwIsoT_pi Q' w = 0 := by
    intro Q Q' w hw
    rcases hpm with h | h
    · rwa [h, one_mul] at hw
    · rwa [h, neg_one_mul, map_neg, neg_eq_zero] at hw
  refine ⟨gwIsoF_params (hsign (Q := P) _ (hΛ _ (gwIsoF_pi_tau P)))
    (hsign (Q := P') _ (hpm' ▸ hΛ' _ (gwIsoF_pi_tau P'))), ?_⟩
  rcases hpm with h | h
  · left; intro ζ; rw [hl]; change gwIsoT_pi P' (c * ζ) = _; rw [h, one_mul]
  · right; intro ζ; rw [hl]; change gwIsoT_pi P' (c * ζ) = _; rw [h, neg_one_mul]

end Classify

/-! ## 6. The glued tori `S_a` -/

/-- **The gluing parameter is determined by `(R, ϑ mod ℤ)`**: `R = φ(|a|)` determines `|a|`
(`φ` is injective), and `ϑ = -arg a / 2π` modulo `ℤ` determines `arg a ∈ (-π, π]`. -/
lemma gwIsoF_param_inj {a a' : ℂ} (hL : glLength a = glLength a')
    (hϑ : ∃ m : ℤ, glTwist a = glTwist a' + m) : a = a' := by
  have hn : ‖a‖ = ‖a'‖ := by
    unfold glLength expProfile at hL
    exact inv_injective (Real.exp_injective (by linarith))
  refine Complex.ext_norm_arg hn ?_
  obtain ⟨m, hm⟩ := hϑ
  unfold glTwist at hm
  have hpi := Real.pi_pos
  have e : Complex.arg a' - Complex.arg a = 2 * Real.pi * m := by
    field_simp at hm
    linarith
  have h1 := Complex.neg_pi_lt_arg a
  have h2 := Complex.arg_le_pi a
  have h1' := Complex.neg_pi_lt_arg a'
  have h2' := Complex.arg_le_pi a'
  have hm1 : (m : ℝ) < 1 := by nlinarith
  have hm2 : (-1 : ℝ) < m := by nlinarith
  have hm0 : m = 0 := by
    have : m < 1 := by exact_mod_cast hm1
    have : -1 < m := by exact_mod_cast hm2
    omega
  rw [hm0, Int.cast_zero, mul_zero] at e
  linarith

section Surf

variable {a a' : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {ha0' : a' ≠ 0} {ha' : ‖a'‖ < 1 / 2}

/-- **An isomorphism `S_a → S_{a'}` read in the tori**, `Φ_{a'} ∘ f ∘ Φ_a⁻¹ : T_a → T_{a'}`. -/
def gwIsoF_T (f : (gwIsoT_surf ha0 ha).Iso (gwIsoT_surf ha0' ha')) :
    GwIsoTor (gwIsoT_P a) → GwIsoTor (gwIsoT_P a') :=
  fun x => gwIsoTT_diffeo (gwIsoT_e ha0' ha') (f.φ ((gwIsoTT_diffeo (gwIsoT_e ha0 ha)).symm x))

lemma gwIsoF_T_apply (f : (gwIsoT_surf ha0 ha).Iso (gwIsoT_surf ha0' ha')) (x : gwIsoT_Sa a) :
    gwIsoF_T f (gwIsoT_e ha0 ha x) = gwIsoT_e ha0' ha' (f.φ x) := by
  change gwIsoT_e ha0' ha' (f.φ ((gwIsoT_e ha0 ha).symm (gwIsoT_e ha0 ha x))) = _
  rw [Equiv.symm_apply_apply]

/-- `f` read in the tori is smooth, holomorphic and keeps `0`. -/
lemma gwIsoF_T_spec (f : (gwIsoT_surf ha0 ha).Iso (gwIsoT_surf ha0' ha')) :
    (∀ x, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoF_T f) x) ∧
    (∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoF_T f) x).comp gwIsoT_Jc =
      gwIsoT_Jc.comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoF_T f) x)) ∧ gwIsoF_T f 0 = 0 := by
  set e := gwIsoTT_diffeo (gwIsoT_e ha0 ha)
  set e' := gwIsoTT_diffeo (gwIsoT_e ha0' ha')
  have hs : ∀ x, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (e.symm : _ → GwIsoTT (gwIsoT_e ha0 ha)) x :=
    fun x => (e.symm.contMDiff x).mdifferentiableAt (by simp)
  have hf : ∀ x, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ x := f.mdifferentiableAt
  have he : ∀ x, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (e' : GwIsoTT (gwIsoT_e ha0' ha') → _) x :=
    fun x => (e'.contMDiff x).mdifferentiableAt (by simp)
  have hd : ∀ x, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoF_T f) x := fun x =>
    (he _).comp x ((hf _).comp x (hs x))
  refine ⟨hd, fun x => ?_, ?_⟩
  · have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (e.symm : _ → GwIsoTT (gwIsoT_e ha0 ha)) x
        (ContinuousLinearMap.id ℝ E2) := by
      have := (hs x).hasMFDerivAt
      rwa [gwIsoTT_mfderiv_symm] at this
    have h3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (e' : GwIsoTT (gwIsoT_e ha0' ha') → _)
        (f.φ (e.symm x)) (ContinuousLinearMap.id ℝ E2) :=
      (he (f.φ (e.symm x))).hasMFDerivAt.congr_mfderiv (gwIsoTT_mfderiv _ _)
    have h2 := (hf (e.symm x)).hasMFDerivAt
    have H : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoF_T f) x _ := h3.comp x (h2.comp x h1)
    rw [H.mfderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    exact congrArg (fun T => T v) (f.holo (e.symm x))
  · have h0 : (gwIsoT_e ha0 ha).symm 0 = gwIsoT_mark a :=
      (Equiv.symm_apply_eq _).2 gwIsoT_Phi_mark.symm
    change gwIsoT_e ha0' ha' (f.φ ((gwIsoT_e ha0 ha).symm 0)) = 0
    rw [h0]
    have hm := f.marked 0
    change f.φ (gwIsoT_mark a) = gwIsoT_mark a' at hm
    rw [hm]
    exact gwIsoT_Phi_mark

lemma gwIsoF_T_symm (f : (gwIsoT_surf ha0 ha).Iso (gwIsoT_surf ha0' ha'))
    (x : GwIsoTor (gwIsoT_P a)) : gwIsoF_T f.symm (gwIsoF_T f x) = x := by
  have h1 : ((gwIsoT_e ha0' ha').symm (gwIsoT_e ha0' ha' (f.φ ((gwIsoT_e ha0 ha).symm x))) :
      (gwIsoT_surf ha0' ha').S) = f.φ ((gwIsoT_e ha0 ha).symm x) :=
    (gwIsoT_e ha0' ha').symm_apply_apply _
  change gwIsoT_e ha0 ha (f.φ.symm ((gwIsoT_e ha0' ha').symm
    (gwIsoT_e ha0' ha' (f.φ ((gwIsoT_e ha0 ha).symm x))))) = x
  rw [h1]
  exact (congrArg (gwIsoT_e ha0 ha) (f.φ.symm_apply_apply _)).trans (Equiv.apply_symm_apply _ x)

lemma gwIsoF_one_lt_L (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : 1 < (gwIsoT_P a).L := by
  rw [gwIsoT_P_L ha0 ha]
  linarith [four_lt_glLength ha0 ha]

/-- **An isomorphism `S_a → S_{a'}` is induced by `ζ ↦ ±ζ` on the tori, and the tori have the
same parameters.** -/
theorem gwIsoF_T_classify (f : (gwIsoT_surf ha0 ha).Iso (gwIsoT_surf ha0' ha')) :
    ((gwIsoT_P a).L = (gwIsoT_P a').L ∧ ∃ m : ℤ, (gwIsoT_P a).ϑ = (gwIsoT_P a').ϑ + m) ∧
      ((∀ ζ, gwIsoF_T f (gwIsoT_pi _ ζ) = gwIsoT_pi _ ζ) ∨
        ∀ ζ, gwIsoF_T f (gwIsoT_pi _ ζ) = gwIsoT_pi _ (-ζ)) := by
  obtain ⟨hF, hJ, h0⟩ := gwIsoF_T_spec f
  obtain ⟨hF', hJ', h0'⟩ := gwIsoF_T_spec f.symm
  exact gwIsoF_classify (gwIsoF_one_lt_L ha0' ha') hF hJ h0 hF' hJ' h0' (gwIsoF_T_symm f)

end Surf

/-- **The glued tori `S_a` are pairwise non-isomorphic**: an isomorphism of noded Riemann
surfaces `S_a → S_{a'}` (a biholomorphism keeping the marked point `e₀`) exists only for
`a = a'`.  (HWZ memoir §2.1, pp. 13–14; the isomorphisms of Definition 3.9.) -/
theorem gwIsoF_surf_eq {a a' : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (ha0' : a' ≠ 0)
    (ha' : ‖a'‖ < 1 / 2) (f : (gwIsoT_surf ha0 ha).Iso (gwIsoT_surf ha0' ha')) : a = a' := by
  obtain ⟨⟨hL, m, hϑ⟩, -⟩ := gwIsoF_T_classify f
  rw [gwIsoT_P_L ha0 ha, gwIsoT_P_L ha0' ha'] at hL
  exact gwIsoF_param_inj (by linarith) ⟨m, hϑ⟩

/-- **The automorphisms of `S_a` are `1` and `R_a`.** (HWZ memoir §2.1, p. 17; Proposition 3.12:
the isotropy of the glued surface at the self-node of `sphereNode`.) -/
theorem gwIsoF_aut_cases {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (f : (gwIsoT_surf ha0 ha).Iso (gwIsoT_surf ha0 ha)) :
    f = NodalSurface.Iso.refl _ ∨ f = gwIsoT_Rn ha0 ha := by
  obtain ⟨-, h | h⟩ := gwIsoF_T_classify f
  · left
    have hT : ∀ y, gwIsoF_T f y = y := fun y => by
      obtain ⟨ζ, rfl⟩ := gwIsoT_pi_surjective _ y
      exact h ζ
    refine NodalSurface.Iso.ext fun x => ?_
    apply (gwIsoT_e ha0 ha).injective
    exact (gwIsoF_T_apply f x).symm.trans (hT _)
  · right
    have hT : ∀ y, gwIsoF_T f y = -y := fun y => by
      obtain ⟨ζ, rfl⟩ := gwIsoT_pi_surjective _ y
      rw [h ζ, map_neg]
    refine NodalSurface.Iso.ext fun x => ?_
    rw [gwIsoT_Rn_apply]
    apply (gwIsoT_e ha0 ha).injective
    exact (gwIsoF_T_apply f x).symm.trans ((hT _).trans (gwIsoT_Phi_Rsa ha0 ha x).symm)

/-- **`S_a` has exactly two automorphisms.** -/
theorem gwIsoF_card_aut {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    Nat.card ((gwIsoT_surf ha0 ha).Iso (gwIsoT_surf ha0 ha)) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨NodalSurface.Iso.refl _, gwIsoT_Rn ha0 ha, (gwIsoT_Rn_ne_refl ha0 ha).symm, ?_⟩
  ext f
  simp only [mem_insert_iff, mem_singleton_iff, mem_univ, iff_true]
  exact gwIsoF_aut_cases ha0 ha f

/-- **`S_a` is stable** (Memoir Definition 1.3): its automorphism group is finite. -/
theorem gwIsoF_surf_stable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    (gwIsoT_surf ha0 ha).IsStable :=
  Nat.finite_of_card_ne_zero (by rw [gwIsoF_card_aut ha0 ha]; norm_num)

/-- **Witness**: at `a = 1/4`, the automorphism group of `S_{1/4}` is `{1, R_{1/4}}`, with
`R_{1/4} ≠ 1`, and `S_{1/4}` is isomorphic to `S_{a'}` (`0 < |a'| < 1/2`) only for
`a' = 1/4`. -/
theorem gwIsoF_torus_witness :
    ∃ (h0 : (1 / 4 : ℂ) ≠ 0) (h : ‖(1 / 4 : ℂ)‖ < 1 / 2),
      gwIsoT_Rn h0 h ≠ NodalSurface.Iso.refl _ ∧
      (∀ f : (gwIsoT_surf h0 h).Iso (gwIsoT_surf h0 h),
        f = NodalSurface.Iso.refl _ ∨ f = gwIsoT_Rn h0 h) ∧
      Nat.card ((gwIsoT_surf h0 h).Iso (gwIsoT_surf h0 h)) = 2 ∧
      ∀ (a' : ℂ) (h0' : a' ≠ 0) (h' : ‖a'‖ < 1 / 2),
        Nonempty ((gwIsoT_surf h0 h).Iso (gwIsoT_surf h0' h')) → a' = 1 / 4 :=
  ⟨gwIsoT_quarter_ne, gwIsoT_norm_quarter, gwIsoT_Rn_ne_refl _ _,
    gwIsoF_aut_cases gwIsoT_quarter_ne gwIsoT_norm_quarter,
    gwIsoF_card_aut gwIsoT_quarter_ne gwIsoT_norm_quarter,
    fun _ _ _ ⟨f⟩ => (gwIsoF_surf_eq _ _ _ _ f).symm⟩

end GWMemoir
