import GWMemoir.General.DomainCompactnessPullback

/-!
# Correction maps for structures which converge off a point

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Sections 4.4 and 4.5; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.9.

Let `K_n` be complex structures on a punctured disc `{0 < |z| < r₀}` which converge to `i` with all derivatives on compact subsets of the punctured disc; nothing is assumed near `0`.

* `corrE`, `corrK`: the structure which is `K_n` for `a ≤ |z| ≤ b` and `i` near `0` and far out.
* **`exists_correction`**: for `0 < a`, `b < r₀` there are diffeomorphisms `g_n` of the plane, uniformly close to the identity, which are holomorphic from `K_n` to `i` on `{a < |z| < b}`.
* `holInto_of_linear`, **`holInto_comp_symm`**: if `f : ℂ → S` is holomorphic from `K` to `j` and `g` is holomorphic from `K` to `i`, then `f ∘ g⁻¹` is holomorphic.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

variable {ι : Type*} {l : Filter ι}

/-- `χ (T - 1)` for `T = (1 - i K) / 2`; this `T` satisfies `T K = i T`. -/
def corrE (χ : ℂ → ℝ) (K : ℂ → ℂ →L[ℝ] ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ := (-(χ z / 2)) • (ContinuousLinearMap.id ℝ ℂ + nodeBel_Jc.comp (K z))

/-- The interpolated structure `T⁻¹ i T`, `T = 1 + χ (T_K - 1)`. -/
def corrK (χ : ℂ → ℝ) (K : ℂ → ℂ →L[ℝ] ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ := conjI (ContinuousLinearMap.id ℝ ℂ + corrE χ K z)

theorem Jc_comp_Jc : nodeBel_Jc.comp nodeBel_Jc = -ContinuousLinearMap.id ℝ ℂ := by
  ext1 v; exact nodeBel_Jc_sq v

/-- An operator near the identity is an isomorphism. -/
theorem exists_equiv_id_add {E : ℂ →L[ℝ] ℂ} (h : ‖E‖ < 1) : ∃ A : ℂ ≃L[ℝ] ℂ, (A : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ + E := by
  refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ ℂ (Units.oneSub (-E) (by rwa [norm_neg])), ?_⟩
  ext1 v
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquiv_apply, Units.val_oneSub, sub_neg_eq_add, add_apply, one_apply_eq_self, ContinuousLinearMap.id_apply]

theorem corrK_sq {χ : ℂ → ℝ} {K : ℂ → ℂ →L[ℝ] ℂ} {z : ℂ} (h : ‖corrE χ K z‖ < 1) (v : ℂ) : corrK χ K z (corrK χ K z v) = -v := by
  obtain ⟨A, hA⟩ := exists_equiv_id_add h
  rw [corrK, ← hA, conjI_equiv, conjI_equiv, A.apply_symm_apply, ← mul_assoc, Complex.I_mul_I, neg_one_mul, map_neg, A.symm_apply_apply]

/-- Where `χ = 1` the interpolated structure is `K`. -/
theorem corrK_of_one {χ : ℂ → ℝ} {K : ℂ → ℂ →L[ℝ] ℂ} {z : ℂ} (h : ‖corrE χ K z‖ < 1) (h1 : χ z = 1) (hsq : ∀ v, K z (K z v) = -v) : corrK χ K z = K z := by
  obtain ⟨A, hA⟩ := exists_equiv_id_add h
  have hAv : ∀ v, A v = (1 / 2 : ℝ) • (v - Complex.I * K z v) := fun v => by
    have := congrArg (fun T : ℂ →L[ℝ] ℂ => T v) hA
    refine this.trans ?_
    change v + (-(χ z / 2)) • (v + Complex.I * K z v) = _
    rw [h1]
    simp only [Complex.real_smul]; push_cast; ring
  ext1 v
  rw [corrK, ← hA, conjI_equiv, ContinuousLinearEquiv.symm_apply_eq, hAv, hAv, hsq]
  simp only [Complex.real_smul]
  linear_combination (-(1 / 2 : ℝ) : ℂ) * K z v * Complex.I_sq

theorem corrK_of_zero {χ : ℂ → ℝ} {K : ℂ → ℂ →L[ℝ] ℂ} {z : ℂ} (h : χ z = 0) : corrK χ K z = nodeBel_Jc := by
  have e : corrE χ K z = 0 := by rw [corrE, h]; simp
  rw [corrK, e, add_zero]
  ext1 v
  rw [← ContinuousLinearEquiv.coe_refl, conjI_equiv]; rfl

/-- The interpolated structures converge to `i` where `χ` is smooth and `K_n → i`. -/
theorem corrE_conv {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) {K : ι → ℂ → ℂ →L[ℝ] ℂ} {z : ℂ} (hK : PointJetConv ⊤ l K (fun _ => nodeBel_Jc) z) :
    PointJetConv ⊤ l (fun n => corrE χ (K n)) (fun _ => 0) z := by
  have h1 : PointJetConv ⊤ l (fun n z => (K n z, χ z)) (fun z => (nodeBel_Jc, χ z)) z := hK.prodMk (PointJetConv.const (Eventually.of_forall fun _ => hχ.contDiffAt))
  have h2 := h1.smooth_comp (g₂ := fun p : (ℂ →L[ℝ] ℂ) × ℝ => (-(p.2 / 2)) • (ContinuousLinearMap.id ℝ ℂ + nodeBel_Jc.comp p.1)) (Eventually.of_forall fun p => by
    exact ContDiffAt.smul (contDiffAt_snd.div_const 2).neg (contDiffAt_const.add (contDiffAt_const.clm_comp contDiffAt_fst)))
  refine h2.congr (Eventually.of_forall fun p => rfl) (Eventually.of_forall fun w => ?_)
  change 0 = (-(χ w / 2)) • (ContinuousLinearMap.id ℝ ℂ + nodeBel_Jc.comp nodeBel_Jc)
  rw [Jc_comp_Jc, add_neg_cancel, smul_zero]

theorem corrK_conv {χ : ℂ → ℝ} {K : ι → ℂ → ℂ →L[ℝ] ℂ} {z : ℂ} (h : PointJetConv ⊤ l (fun n => corrE χ (K n)) (fun _ => 0) z) :
    PointJetConv ⊤ l (fun n => corrK χ (K n)) (fun _ => nodeBel_Jc) z := by
  have h2 := h.smooth_comp (g₂ := fun E : ℂ →L[ℝ] ℂ => conjI (ContinuousLinearMap.id ℝ ℂ + E)) (by
    filter_upwards [ball_mem_nhds (0 : ℂ →L[ℝ] ℂ) one_pos] with E hE
    obtain ⟨A, hA⟩ := exists_equiv_id_add (mem_ball_zero_iff.1 hE)
    have := contDiffAt_conjI A
    rw [hA] at this
    exact ContDiffAt.comp E (g := conjI) this (contDiffAt_const.add contDiffAt_id))
  refine h2.congr (Eventually.of_forall fun p => rfl) (Eventually.of_forall fun w => ?_)
  change nodeBel_Jc = conjI (ContinuousLinearMap.id ℝ ℂ + 0)
  ext1 v
  rw [add_zero, ← ContinuousLinearEquiv.coe_refl, conjI_equiv]; rfl

/-- **Correction maps.**  Let `K_n → i` with all derivatives on `{0 < |z| < r₀}`, uniformly on compact subsets only.  For `0 < a` and `b < r₀` there are diffeomorphisms `g_n` of the plane which are holomorphic from `K_n` to `i` on `{a < |z| < b}` for large `n`, with
`|g_n(z) - z| ≤ β_n → 0` for all `z ∈ ℂ`. -/
theorem exists_correction {K : ι → ℂ → ℂ →L[ℝ] ℂ} {r₀ a b : ℝ} (hK : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₀ → PointJetConv ⊤ l K (fun _ => nodeBel_Jc) z)
    (hsq : ∀ n, ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₀ → ∀ v, K n z (K n z v) = -v) (ha : 0 < a) (hab : a < b) (hb : b < r₀) :
    ∃ g : ι → ℂ ≃ₜ ℂ, (∀ᶠ n in l, ContDiff ℝ ∞ (g n) ∧ ContDiff ℝ ∞ (g n).symm ∧ ∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → ∀ v, fderiv ℝ (g n) z (K n z v) = Complex.I * fderiv ℝ (g n) z v) ∧
      ∃ β : ι → ℝ, Tendsto β l (𝓝 0) ∧ ∀ᶠ n in l, ∀ z, ‖g n z - z‖ ≤ β n := by
  classical
  have hb0 : 0 < b := ha.trans hab
  let c : ℝ := (b + r₀) / 2
  have hbc : b < c := by change b < (b + r₀) / 2; linarith
  have hcr : c < r₀ := by change (b + r₀) / 2 < r₀; linarith
  let χ₁ : ContDiffBump (0 : ℂ) := ⟨b, c, hb0, hbc⟩
  let χ₂ : ContDiffBump (0 : ℂ) := ⟨a / 2, a, by positivity, by linarith⟩
  let χ : ℂ → ℝ := fun z => χ₁ z * (1 - χ₂ z)
  have hχ : ContDiff ℝ ∞ χ := χ₁.contDiff.mul (contDiff_const.sub χ₂.contDiff)
  have hχ1 : ∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → χ z = 1 := fun z h1 h2 => by
    change χ₁ z * (1 - χ₂ z) = 1
    rw [χ₁.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h2.le), χ₂.zero_of_le_dist (by rw [dist_zero_right]; exact h1.le)]; ring
  have hχ0 : ∀ z : ℂ, ‖z‖ ≤ a / 2 ∨ c ≤ ‖z‖ → χ z = 0 := fun z h => by
    change χ₁ z * (1 - χ₂ z) = 0
    rcases h with h | h
    · rw [χ₂.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h)]; ring
    · rw [χ₁.zero_of_le_dist (by rw [dist_zero_right]; exact h), zero_mul]
  -- the convergence of `corrE` everywhere
  have hE : ∀ z : ℂ, PointJetConv ⊤ l (fun n => corrE χ (K n)) (fun _ => 0) z := fun z => by
    by_cases h : 0 < ‖z‖ ∧ ‖z‖ < r₀
    · exact corrE_conv hχ (hK z h.1 h.2)
    · have h1 : ∀ᶠ w in 𝓝 z, χ w = 0 := by
        rcases not_and_or.1 h with h | h
        · filter_upwards [(continuous_norm.tendsto z).eventually_lt_const (show ‖z‖ < a / 2 by linarith [not_lt.1 h])] with w hw using hχ0 w (Or.inl hw.le)
        · filter_upwards [(continuous_norm.tendsto z).eventually_const_lt (show c < ‖z‖ by linarith [not_lt.1 h])] with w hw using hχ0 w (Or.inr hw.le)
      refine (PointJetConv.const (N := ⊤) (l := l) (y := z) (g := fun _ : ℂ => (0 : ℂ →L[ℝ] ℂ)) (Eventually.of_forall fun _ => contDiffAt_const)).congr ?_ (Eventually.of_forall fun _ => rfl)
      filter_upwards [eventually_snd (l := l) h1] with p hp
      rw [corrE, hp]; simp
  have hsmall : ∀ᶠ n in l, ∀ z, ‖corrE χ (K n) z‖ < 1 := by
    have h1 := tendstoUniformlyOn_of_prod (f := fun n => corrE χ (K n)) (g := fun _ => 0) (isCompact_closedBall (0 : ℂ) c) continuousOn_const fun z _ => (hE z).tendsto_zero
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h1 1 one_pos] with n hn z
    by_cases hz : z ∈ closedBall (0 : ℂ) c
    · simpa using hn z hz
    · rw [corrE, hχ0 z (Or.inr (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le)]; simp
  -- the structures for all indices
  let L : ι → ℂ → ℂ →L[ℝ] ℂ := fun n => if ∀ z, ‖corrE χ (K n) z‖ < 1 then corrK χ (K n) else fun _ => nodeBel_Jc
  have hL : ∀ᶠ n in l, L n = corrK χ (K n) := hsmall.mono fun n hn => if_pos hn
  obtain ⟨g, g1, g2⟩ := exists_normalized_solutions_jets (l := l) (K := L) (R := 2 * b) (by positivity) (fun z _ => smoothConv_iff_pointJetConv.2 ((corrK_conv (hE z)).congr (by
      filter_upwards [tendsto_fst.eventually hL] with p hp using congrFun hp p.2) (Eventually.of_forall fun _ => rfl))) (fun n z _ v => by
    by_cases hn : ∀ z, ‖corrE χ (K n) z‖ < 1
    · rw [show L n = corrK χ (K n) from if_pos hn]; exact corrK_sq (hn z) v
    · rw [show L n = fun _ => nodeBel_Jc from if_neg hn]; exact nodeBel_Jc_sq v)
  refine ⟨g, ?_, ?_⟩
  · filter_upwards [g1, hsmall, hL] with n ⟨h1, h2, h3⟩ h4 h5
    refine ⟨h1, h2, fun z hz1 hz2 v => ?_⟩
    rw [← corrK_of_one (h4 z) (hχ1 z hz1 hz2) (hsq n z (ha.trans hz1) (hz2.trans hb)), ← h5]
    exact h3 z (mem_ball_zero_iff.2 (by linarith)) v
  · obtain ⟨β, h1, h2⟩ := g2 0
    refine ⟨β, h1, h2.mono fun n hn z => ?_⟩
    simpa using hn z

/-! ## Holomorphic maps into a surface -/

variable {m : ℕ} {X : NodalSurface m}

/-- A differentiable map with complex linear differentials is holomorphic. -/
theorem holInto_of_linear {h : ℂ → X.S} {z : ℂ} (hd : ∀ᶠ w in 𝓝 z, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) h w ∧
    ∀ v : ℂ, (show E2 from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) h w (Complex.I * v)) = X.j.J (h w) (show E2 from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) h w v)) : HolInto X h z := by
  obtain ⟨ψ, hψ, hz⟩ := exists_holChart X X.j (h z)
  have hc : ContinuousAt h z := hd.self_of_nhds.1.continuousAt
  refine ⟨hc, ψ, ⟨hψ.smooth, hψ.smooth_symm, hψ.holo⟩, hz, ?_⟩
  have h1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (fun w => ψ (h w)) w := by
    filter_upwards [hd, hc.eventually (ψ.open_source.mem_nhds hz)] with w ⟨a1, a2⟩ a3
    have b1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ψ (h w) := (hψ.smooth _ a3).mdifferentiableAt (by simp)
    have b2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w => ψ (h w)) w := MDifferentiableAt.comp w b1 a1
    have b3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w => ψ (h w)) w = _ := mfderiv_comp (g := ψ) (f := h) w b1 a1
    have b4 : ∀ v : ℂ, fderiv ℝ (fun w => ψ (h w)) w v = dC ψ (h w) (show E2 from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) h w v) := fun v => by
      rw [← mfderiv_eq_fderiv, b3]; rfl
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨mdifferentiableAt_iff_differentiableAt.1 b2, ?_⟩
    have b5 := a2 1
    rw [mul_one] at b5
    rw [b4, b4, b5]
    exact hψ.holo _ a3 _
  exact Complex.analyticAt_iff_eventually_differentiableAt.2 h1

/-- **The corrected map is holomorphic.** -/
theorem holInto_comp_symm {f : ℂ → X.S} {K : ℂ → ℂ →L[ℝ] ℂ} {g : ℂ ≃ₜ ℂ} {O : Set ℂ} (hO : IsOpen O) (hf : ∀ z ∈ O, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) f z)
    (hK : ∀ z ∈ O, ∀ v : ℂ, (show E2 from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) f z (K z v)) = X.j.J (f z) (show E2 from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) f z v)) (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g.symm)
    (hgK : ∀ z ∈ O, ∀ v, fderiv ℝ g z (K z v) = Complex.I * fderiv ℝ g z v) {ζ : ℂ} (hζ : g.symm ζ ∈ O) : HolInto X (fun ζ => f (g.symm ζ)) ζ := by
  refine holInto_of_linear ?_
  filter_upwards [(g.symm.continuous.continuousAt (x := ζ)).eventually (hO.mem_nhds hζ)] with w hw
  have a1 : HasFDerivAt g.symm (fderiv ℝ g.symm w) w := (hg'.differentiable (by simp) w).hasFDerivAt
  have a2 : HasFDerivAt g (fderiv ℝ g (g.symm w)) (g.symm w) := (hg.differentiable (by simp) _).hasFDerivAt
  have a3 : ∀ v, fderiv ℝ g (g.symm w) (fderiv ℝ g.symm w v) = v := fun v => by
    have b1 := a2.comp w a1
    have b2 : (g ∘ g.symm : ℂ → ℂ) = id := funext g.apply_symm_apply
    rw [b2] at b1
    exact congrArg (fun T : ℂ →L[ℝ] ℂ => T v) (b1.unique (hasFDerivAt_id w))
  have a4 : ∀ v, fderiv ℝ g.symm w (fderiv ℝ g (g.symm w) v) = v := fun v => by
    have a2' : HasFDerivAt g.symm (fderiv ℝ g.symm w) (g (g.symm w)) := by rw [g.apply_symm_apply]; exact a1
    have b1 := a2'.comp (g.symm w) a2
    have b2 : (g.symm ∘ g : ℂ → ℂ) = id := funext g.symm_apply_apply
    rw [b2] at b1
    exact congrArg (fun T : ℂ →L[ℝ] ℂ => T v) (b1.unique (hasFDerivAt_id _))
  have a5 : ∀ v, fderiv ℝ g.symm w (Complex.I * v) = K (g.symm w) (fderiv ℝ g.symm w v) := fun v => by
    rw [← a4 (K (g.symm w) _), hgK _ hw, a3]
  have b1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g.symm w := a1.differentiableAt.mdifferentiableAt
  have b3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun ζ => f (g.symm ζ)) w = _ := mfderiv_comp (g := f) (f := g.symm) w (hf _ hw) b1
  have b4 : ∀ v : ℂ, (show E2 from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun ζ => f (g.symm ζ)) w v) = (show E2 from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) f (g.symm w) (fderiv ℝ g.symm w v)) := fun v => by
    rw [b3, mfderiv_eq_fderiv]; rfl
  refine ⟨MDifferentiableAt.comp w (hf _ hw) b1, fun v => ?_⟩
  exact (b4 _).trans ((congrArg (fun u : ℂ => (show E2 from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) f (g.symm w) u)) (a5 v)).trans ((hK _ hw _).trans (congrArg (X.j.J (f (g.symm w))) (b4 v).symm)))

end SFT
