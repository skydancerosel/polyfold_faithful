import GWMemoir.General.DomainFamilySlices
import GWMemoir.P1Sol2
import GWMemoir.NodeBelQSmooth

/-!
# Smooth families of isothermal coordinates

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1: tools for Theorems 2.13 and 2.19.

For a family `k(a, z)` of complex structures on a neighbourhood of a point `z₀` of `ℂ`, which depends
smoothly on `(a, z)`, there is a family `ζ(a, ·)` of holomorphic coordinates near `z₀` which depends
smoothly on `(a, z)`.  For `k(a₀, ·) = i` it is the normalized solution `ψ_μ = z + C h_μ` of the Beltrami
equation.  The solution of the equation with the coefficient `μ(· + b)` is the translate of `h_μ`, so
`h_{μ_a}(b)` is the value at the fixed point `0` of the solution for a smooth family with the
parameters `(a, b)`.

## Main results

* `rep_translate`: the translation of the solutions.
* **`contDiffAt_rep`**: the solutions `h_{μ_a}(z)` are smooth in `(a, z)`.
* **`exists_holCoord`**: the family of holomorphic coordinates.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped ContDiff Topology SchwartzMap NNReal
open Set Function Filter Metric MeasureTheory

noncomputable section

namespace GWMemoir.General

/-! ## 1. Translations -/

/-- The solution `h_μ` of the Beltrami equation. -/
def belRep (μ : 𝓢(ℂ, ℂ)) : ℂ → ℂ := nodeBel_rep 3 (nodeBel_hsol 3 μ)

/-- The smallness of the coefficient. -/
def BelSmall (μ : 𝓢(ℂ, ℂ)) : Prop :=
  2 ^ (((3 : ℝ≥0) : ℝ) / 2) * ‖nodeBel_mulK 3 μ‖ < 1 ∧ ∃ c < 1, ∀ z, ‖μ z‖ ≤ c

lemma BelSmall.schwL_lt {μ : 𝓢(ℂ, ℂ)} (h : BelSmall μ) : ‖nodeBel_schwL μ‖ < 1 := by
  obtain ⟨-, c, hc, h⟩ := h
  refine lt_of_le_of_lt (SchwartzMap.norm_toLp_top_le.trans
    (SchwartzMap.seminorm_le_bound ℝ 0 0 μ ((norm_nonneg _).trans (h 0)) fun z => ?_)) hc
  rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]; exact h z

lemma two_lt_three : (2 : ℝ) < ((3 : ℝ≥0) : ℝ) := by norm_num

lemma belRep_spec {μ : 𝓢(ℂ, ℂ)} (hc : HasCompactSupport μ) (h : BelSmall μ) :
    ContDiff ℝ 1 (belRep μ) ∧ HasCompactSupport (belRep μ) ∧ support (belRep μ) ⊆ tsupport μ ∧
      ∀ z, belRep μ z = μ z * (1 + nodeBel_delF (cauchyT nodeBel_Jc (belRep μ)) z) := by
  obtain ⟨h1, -, h2, h3, -, h4⟩ := nodeBel_psi_partial two_lt_three hc h.1
  obtain ⟨h5, -, h6⟩ := nodeBel_psi_beltrami_partial two_lt_three hc h.1
  refine ⟨h1, h3, h2, fun z => ?_⟩
  have h7 := h6 z
  rw [h5 z, ← nodeBel_dbar_eq, h4 z] at h7
  exact h7

/-- **Uniqueness**: a function of class `C¹` with compact support which solves the equation is the
solution. -/
theorem belRep_unique {μ : 𝓢(ℂ, ℂ)} (h : BelSmall μ) {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g)
    (he : ∀ z, g z = μ z * (1 + nodeBel_delF (cauchyT nodeBel_Jc g) z)) : g = belRep μ := by
  set G : nodeBel_L2 := (hg.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hgc).toLp g with hG
  have hGg : (G : ℂ → ℂ) =ᵐ[volume] g := MemLp.coeFn_toLp _
  have hB : (nodeBel_B G : ℂ → ℂ) =ᵐ[volume] nodeBel_delF (cauchyT nodeBel_Jc g) := by
    rw [hG, nodeBel_B_cauchyT_partial hg hgc]; exact MemLp.coeFn_toLp _
  have hμ : (nodeBel_schwL μ : ℂ → ℂ) =ᵐ[volume] μ := SchwartzMap.coeFn_toLp _ _ _
  have hμ2 : (μ.toLp 2 volume : ℂ → ℂ) =ᵐ[volume] μ := SchwartzMap.coeFn_toLp _ _ _
  have h1 : G - nodeBel_M (nodeBel_schwL μ) (nodeBel_B G) = μ.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub G (nodeBel_M (nodeBel_schwL μ) (nodeBel_B G)), hGg, hB, hμ, hμ2,
      nodeBel_M_ae (nodeBel_schwL μ) (nodeBel_B G)] with z a1 a2 a3 a4 a5 a6
    rw [a1, Pi.sub_apply, a2, a6, a3, a4, a5, he z]
    ring
  set H := nodeBel_real 3 (nodeBel_hsol 3 μ) with hH
  have h2 : H - nodeBel_M (nodeBel_schwL μ) (nodeBel_B H) = μ.toLp 2 volume := by
    have := congrArg (nodeBel_real 3) (nodeBel_hsol_spec h.1)
    rwa [map_sub, nodeBel_real_MulH_partial, ← nodeBel_real_B_partial, nodeBel_real_ofSchwartz] at this
  have h3 : G = H := (nodeBel_beltrami_unique_partial h.schwL_lt _).unique h1 h2
  have h4 : (H : ℂ → ℂ) =ᵐ[volume] belRep μ := nodeBel_real_ae_rep (by norm_num) _
  refine (Continuous.ae_eq_iff_eq volume hg.continuous (nodeBel_continuous_rep (by norm_num) _)).1 ?_
  rw [h3] at hGg
  exact hGg.symm.trans h4

lemma cauchyT_translate (g : ℂ → ℂ) (b z : ℂ) :
    cauchyT nodeBel_Jc (fun z => g (z + b)) z = cauchyT nodeBel_Jc g (z + b) := by
  rw [nodeBel_cauchyT_apply, nodeBel_cauchyT_apply]
  congr 1; funext t; rw [sub_add_eq_add_sub]

lemma delF_translate (g : ℂ → ℂ) (b z : ℂ) :
    nodeBel_delF (fun z => g (z + b)) z = nodeBel_delF g (z + b) := by
  rw [nodeBel_delF, nodeBel_delF, fderiv_comp_add_right]

/-- **The solution for a translated coefficient is the translate of the solution.** -/
theorem rep_translate {μ ν : 𝓢(ℂ, ℂ)} (hc : HasCompactSupport μ) (h : BelSmall μ) (h' : BelSmall ν)
    {b : ℂ} (hν : ∀ z, ν z = μ (z + b)) (z : ℂ) : belRep ν z = belRep μ (z + b) := by
  obtain ⟨h1, h2, -, h4⟩ := belRep_spec hc h
  have h5 : (fun z => belRep μ (z + b)) = belRep ν := belRep_unique h' (h1.comp (by fun_prop))
    (h2.comp_homeomorph (Homeomorph.addRight b)) fun z => by
      have e : cauchyT nodeBel_Jc (fun z => belRep μ (z + b)) =
          fun z => cauchyT nodeBel_Jc (belRep μ) (z + b) := funext fun z => cauchyT_translate _ b z
      rw [h4, hν, e, delF_translate]
  exact (congrFun h5 z).symm

lemma norm_mulK_translate {μ ν : 𝓢(ℂ, ℂ)} {b : ℂ} (hν : ∀ z, ν z = μ (z + b)) :
    ‖nodeBel_mulK 3 ν‖ = ‖nodeBel_mulK 3 μ‖ := by
  rw [nodeBel_norm_mulK_eq, nodeBel_norm_mulK_eq]
  congr 1; funext ξ
  rw [nodeBel_wF_apply, nodeBel_wF_apply, norm_mul, norm_mul]
  congr 1
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  have e : (⇑ν : ℂ → ℂ) = ⇑μ ∘ fun z => z + b := funext hν
  have h1 := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume (innerₗ ℂ) μ b) ξ
  rw [e]
  refine (congrArg norm h1).trans ?_
  exact Circle.norm_smul _ _

lemma BelSmall.translate {μ ν : 𝓢(ℂ, ℂ)} (h : BelSmall μ) {b : ℂ} (hν : ∀ z, ν z = μ (z + b)) :
    BelSmall ν := by
  obtain ⟨h1, c, hc, h2⟩ := h
  exact ⟨by rwa [norm_mulK_translate hν], c, hc, fun z => by rw [hν]; exact h2 _⟩

/-! ## 2. Joint smoothness -/

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {F : A × ℂ → ℂ}
  {R : ℝ}

/-- The solution at the point `0` is a smooth function of the parameter. -/
theorem contDiffAt_belRep_zero {n : ℕ} (hF : ContDiff ℝ (n + 6 : ℕ) F)
    (hFz : ∀ a, ContDiff ℝ ∞ fun z => F (a, z)) (hR : ∀ a z, R < ‖z‖ → F (a, z) = 0) {a₀ : A}
    (h : BelSmall (sliceS hFz hR a₀)) : ContDiffAt ℝ n (fun a => belRep (sliceS hFz hR a) 0) a₀ := by
  have hm : ((3 : ℝ≥0) : ℝ) + 2 < ((6 : ℕ) : ℝ) := by norm_num
  have hK : ContDiff ℝ n fun a => nodeBel_mulK 3 (sliceS hFz hR a) :=
    contDiff_slice (nodeBelQ_mulKL 3) (fun μ hμ => nodeBel_mulK_le_partial hm μ hμ) hF hFz hR
  have hg : ContDiff ℝ n fun a => nodeBel_ofSchwartz 3 (sliceS hFz hR a) :=
    contDiff_slice (nodeBelQ_ofSL 3) (fun μ hμ => nodeBel_norm_ofSchwartz_le_Cm hm μ hμ) hF hFz hR
  have h1 : ContDiffAt ℝ n (nodeBel_RH 3) (nodeBel_mulK 3 (sliceS hFz hR a₀)) :=
    (nodeBel_RH_contDiffAt_partial h.1).restrict_scalars ℝ
  have h2 : ContDiffAt ℝ n (fun a => nodeBel_RH 3 (nodeBel_mulK 3 (sliceS hFz hR a))) a₀ :=
    ContDiffAt.comp a₀ (g := nodeBel_RH 3) h1 hK.contDiffAt
  have h3 : ContDiffAt ℝ n (fun a => ((nodeBel_RH 3 (nodeBel_mulK 3
      (sliceS hFz hR a))).restrictScalars ℝ : nodeBel_H 3 →L[ℝ] nodeBel_H 3)) a₀ :=
    (ContinuousLinearMap.restrictScalarsL ℂ (nodeBel_H 3) (nodeBel_H 3) ℝ
      ℝ).contDiff.contDiffAt.comp a₀ h2
  let ev : nodeBel_H 3 →L[ℝ] ℂ := LinearMap.mkContinuous
    { toFun := fun G => nodeBel_rep 3 G 0
      map_add' := fun G G' => nodeBel_rep_add (by norm_num) G G' 0
      map_smul' := fun r G => nodeBel_rep_smul (r : ℂ) G 0 } (nodeBel_sobC 3 0)
    fun G => nodeBel_norm_rep_le (by norm_num) G 0
  exact ev.contDiff.contDiffAt.comp a₀ (h3.clm_apply hg.contDiffAt)

/-- **The solutions are smooth in the parameter and the point.** -/
theorem contDiffAt_rep {n : ℕ} (hF : ContDiff ℝ (n + 6 : ℕ) F)
    (hFz : ∀ a, ContDiff ℝ ∞ fun z => F (a, z)) (hR : ∀ a z, R < ‖z‖ → F (a, z) = 0) {a₀ : A}
    (h : ∀ᶠ a in 𝓝 a₀, BelSmall (sliceS hFz hR a)) (b₀ : ℂ) :
    ContDiffAt ℝ n (fun p : A × ℂ => belRep (sliceS hFz hR p.1) p.2) (a₀, b₀) := by
  let θ : ContDiffBump (0 : ℂ) := ⟨‖b₀‖ + 1, ‖b₀‖ + 2, by positivity, by linarith⟩
  let G : (A × ℂ) × ℂ → ℂ := fun p => θ p.1.2 • F (p.1.1, p.2 + p.1.2)
  have hG : ContDiff ℝ (n + 6 : ℕ) G :=
    (θ.contDiff.comp (contDiff_snd.comp contDiff_fst)).smul (hF.comp (by fun_prop))
  have hGz : ∀ p, ContDiff ℝ ∞ fun z => G (p, z) := fun p =>
    ContDiff.const_smul (θ p.2) ((hFz p.1).comp (g := fun z => F (p.1, z)) (f := fun z => z + p.2)
      (contDiff_id.add contDiff_const))
  have hGR : ∀ p z, R + (‖b₀‖ + 2) < ‖z‖ → G (p, z) = 0 := fun p z hz => by
    by_cases hb : ‖b₀‖ + 2 ≤ ‖p.2‖
    · have : θ p.2 = 0 := θ.zero_of_le_dist (by rw [dist_zero_right]; exact hb)
      simp only [G, this, zero_smul]
    · have h1 : R < ‖z + p.2‖ := by
        have := norm_sub_le (z + p.2) p.2
        rw [add_sub_cancel_right] at this
        linarith [not_le.1 hb]
      simp only [G, hR _ _ h1, smul_zero]
  have hθ : ∀ᶠ p : A × ℂ in 𝓝 (a₀, b₀), θ p.2 = 1 := by
    have h1 : ∀ᶠ p : A × ℂ in 𝓝 (a₀, b₀), ‖p.2‖ < ‖b₀‖ + 1 :=
      (continuous_snd.norm).continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [h1] with p hp
    exact θ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hp.le)
  have hs : ∀ p : A × ℂ, θ p.2 = 1 → ∀ z, sliceS hGz hGR p z = sliceS hFz hR p.1 (z + p.2) :=
    fun p hp z => by
      rw [sliceS_apply, sliceS_apply]; simp only [G, hp, one_smul]
  have h1 := contDiffAt_belRep_zero hG hGz hGR (a₀ := (a₀, b₀))
    (h.self_of_nhds.translate (hs _ hθ.self_of_nhds))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hθ, continuousAt_fst.eventually h] with p hp hpa
  have h2 := rep_translate (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun z hz => hR p.1 z
    (by rwa [mem_closedBall_zero_iff, not_le] at hz)) hpa (hpa.translate (hs p hp)) (hs p hp) 0
  rw [h2, zero_add]

/-! ## 3. The family of coordinates -/

/-- The normalized solution `z + C h_μ`. -/
def belPsi (hFz : ∀ a, ContDiff ℝ ∞ fun z => F (a, z)) (hR : ∀ a z, R < ‖z‖ → F (a, z) = 0)
    (p : A × ℂ) : ℂ := p.2 + cauchyT nodeBel_Jc (belRep (sliceS hFz hR p.1)) p.2

lemma sliceS_compact (hFz : ∀ a, ContDiff ℝ ∞ fun z => F (a, z)) (hR : ∀ a z, R < ‖z‖ → F (a, z) = 0)
    (a : A) : HasCompactSupport (sliceS hFz hR a) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun z hz => hR a z
    (by rwa [mem_closedBall_zero_iff, not_le] at hz)

theorem contDiffAt_belPsi {n : ℕ} (hF : ContDiff ℝ (n + 6 : ℕ) F)
    (hFz : ∀ a, ContDiff ℝ ∞ fun z => F (a, z)) (hR : ∀ a z, R < ‖z‖ → F (a, z) = 0) {a₀ : A}
    (h : ∀ᶠ a in 𝓝 a₀, BelSmall (sliceS hFz hR a)) (z₀ : ℂ) :
    ContDiffAt ℝ n (belPsi hFz hR) (a₀, z₀) := by
  obtain ⟨s, hs, hso, ha⟩ := _root_.eventually_nhds_iff.1 h
  have h1 : ContDiffOn ℝ n (uncurry fun (a : A) (z : ℂ) => belRep (sliceS hFz hR a) z) (s ×ˢ univ) :=
    fun p hp => (contDiffAt_rep hF hFz hR (hso.eventually_mem hp.1 |>.mono hs) p.2).contDiffWithinAt
  have h2 := contDiffOn_convolution_right_with_param (n := n) (cmulL nodeBel_Jc) (μ := volume)
    (f := cauchyKer) (g := fun (a : A) (z : ℂ) => belRep (sliceS hFz hR a) z) hso
    (isCompact_closedBall (0 : ℂ) R) (fun a z hz hzR => by
      by_contra h3
      exact hzR (tsupport_subset_of_far (fun z hz => hR a z hz)
        ((belRep_spec (sliceS_compact hFz hR a) (hs a hz)).2.2.1 h3))) locallyIntegrable_cauchyKer h1
  exact contDiffAt_snd.add (h2.contDiffAt ((hso.prod isOpen_univ).mem_nhds ⟨ha, mem_univ _⟩))

/-- A cut-off times a function of class `C^n` near its support. -/
lemma contDiff_cutMul {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {n : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiff ℝ n f) {g : E → V}
    (hg : ∀ z ∈ tsupport f, ContDiffAt ℝ n g z) : ContDiff ℝ n fun z => f z • g z := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport f
  · exact hf.contDiffAt.smul (hg z hz)
  · have h0 : (fun z => f z • g z) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
      rw [hy]; simp
    exact contDiffAt_const.congr_of_eventuallyEq h0

lemma contDiffAt_muK {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {k : E → ℂ →L[ℝ] ℂ} {p : E} (hk : ContDiffAt ℝ n k p) (hp : k p 1 ≠ -Complex.I) :
    ContDiffAt ℝ n (fun p => nodeBel_muK (k p)) p := by
  have h1 : ContDiffAt ℝ n (fun p => k p 1) p := hk.clm_apply contDiffAt_const
  have h2 : ContDiffAt ℝ n (fun p => Complex.I - Complex.conjCLE (k p 1)) p :=
    contDiffAt_const.sub (Complex.conjCLE.contDiff.contDiffAt.comp p h1)
  have e : (fun p => nodeBel_muK (k p)) =
      fun p => (k p 1 - Complex.I) * (Complex.I - Complex.conjCLE (k p 1))⁻¹ := by
    funext p; simp [nodeBel_muK, div_eq_mul_inv]
  rw [e]
  exact (h1.sub contDiffAt_const).mul (h2.inv (by simpa using nodeBel_conj_ne hp))

/-- **Smooth families of isothermal coordinates.**  If `k(a₀, ·) = i` near `z₀`, there is a family `ζ` of
class `C^n` of holomorphic coordinates, with `ζ(a₀, z) = z`. -/
theorem exists_holCoord (n : ℕ) {k : A × ℂ → ℂ →L[ℝ] ℂ} {a₀ : A} {z₀ : ℂ}
    (hk : ContDiffAt ℝ ∞ k (a₀, z₀))
    (hkz : ∀ᶠ p in 𝓝 (a₀, z₀), ContDiffAt ℝ ∞ (fun z => k (p.1, z)) p.2)
    (hsq : ∀ᶠ p in 𝓝 (a₀, z₀), ∀ v, k p (k p v) = -v)
    (h0 : ∀ᶠ z in 𝓝 z₀, k (a₀, z) = nodeBel_Jc) :
    ∃ ζ : A × ℂ → ℂ, ContDiffAt ℝ n ζ (a₀, z₀) ∧ (∀ z, ζ (a₀, z) = z) ∧
      ∀ᶠ p in 𝓝 (a₀, z₀), ∀ v, fderiv ℝ (fun z => ζ (p.1, z)) p.2 (k p v) =
        Complex.I * fderiv ℝ (fun z => ζ (p.1, z)) p.2 v := by
  have hne : ∀ᶠ p in 𝓝 (a₀, z₀), k p 1 ≠ -Complex.I := by
    have h1 : ContinuousAt (fun p => k p 1) (a₀, z₀) := hk.continuousAt.clm_apply continuousAt_const
    refine h1.eventually_ne ?_
    rw [h0.self_of_nhds, nodeBel_Jc_apply, mul_one]
    exact p1so_one_ne
  have hkn : ∀ᶠ p in 𝓝 (a₀, z₀), ContDiffAt ℝ (n + 6 : ℕ) k p :=
    (hk.of_le (m := ((n + 6 : ℕ) : WithTop ℕ∞)) (WithTop.coe_le_coe.2 le_top)).eventually
      (by exact_mod_cast ENat.natCast_ne_coe_top (n + 6))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hkn.and (hkz.and (hsq.and hne)))
  obtain ⟨r', hr', hball'⟩ := Metric.eventually_nhds_iff_ball.1 h0
  set ρ : ℝ := min r r' / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  let φ : ContDiffBump a₀ := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  let χ : ContDiffBump z₀ := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  have hmem : ∀ a z, dist a a₀ ≤ ρ → dist z z₀ ≤ ρ → (a, z) ∈ ball (a₀, z₀) r := fun a z h1 h2 => by
    have h3 : ρ < r := by
      have := min_le_left r r'
      rw [hρ]; linarith [min_le_left r r']
    exact mem_ball.2 (lt_of_le_of_lt (max_le h1 h2) h3)
  let F : A × ℂ → ℂ := fun p => (φ p.1 * χ p.2) • nodeBel_muK (k p)
  have hsupp : ∀ p ∈ tsupport (fun p : A × ℂ => φ p.1 * χ p.2), p ∈ ball (a₀, z₀) r := by
    intro p hp
    have h1 : tsupport (fun p : A × ℂ => φ p.1 * χ p.2) ⊆ closedBall a₀ ρ ×ˢ closedBall z₀ ρ := by
      refine closure_minimal (fun q hq => ?_) (isClosed_closedBall.prod isClosed_closedBall)
      have h2 := left_ne_zero_of_mul hq
      have h3 := right_ne_zero_of_mul hq
      exact ⟨ball_subset_closedBall (φ.support_eq ▸ h2), ball_subset_closedBall (χ.support_eq ▸ h3)⟩
    exact hmem _ _ (h1 hp).1 (h1 hp).2
  have hF : ContDiff ℝ (n + 6 : ℕ) F := contDiff_cutMul
    ((φ.contDiff.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd)) fun p hp =>
      contDiffAt_muK (hball p (hsupp p hp)).1 (hball p (hsupp p hp)).2.2.2
  have hFz : ∀ a, ContDiff ℝ ∞ fun z => F (a, z) := fun a => by
    by_cases ha : dist a a₀ ≤ ρ
    · have h1 : (fun z => F (a, z)) = fun z => φ a • (χ z • nodeBel_muK (k (a, z))) := by
        funext z; simp only [F, mul_smul]
      rw [h1]
      refine ContDiff.const_smul _ (contDiff_cutMul χ.contDiff fun z hz => ?_)
      rw [χ.tsupport_eq] at hz
      have h2 := hball _ (hmem a z ha hz)
      exact contDiffAt_muK h2.2.1 h2.2.2.2
    · have h1 : (fun z => F (a, z)) = fun _ => 0 := by
        funext z; simp only [F, φ.zero_of_le_dist (not_le.1 ha).le, zero_mul, zero_smul]
      rw [h1]; exact contDiff_const
  have hR : ∀ a z, ‖z₀‖ + ρ < ‖z‖ → F (a, z) = 0 := fun a z hz => by
    have h1 : χ z = 0 := χ.zero_of_le_dist (by
      have := norm_sub_norm_le z z₀
      rw [dist_eq_norm]; change ρ ≤ _; linarith)
    simp only [F, h1, mul_zero, zero_smul]
  have hF0 : ∀ z, F (a₀, z) = 0 := fun z => by
    by_cases hz : dist z z₀ < ρ
    · have h1 : k (a₀, z) = nodeBel_Jc := hball' z (mem_ball.2 (hz.trans (by
        rw [hρ]; linarith [min_le_right r r'])))
      simp only [F, h1, nodeBel_muK_Jc, smul_zero]
    · simp only [F, χ.zero_of_le_dist (not_lt.1 hz), mul_zero, zero_smul]
  have hS0 : sliceS hFz hR a₀ = 0 := by ext z; exact hF0 z
  have hsmall : ∀ᶠ a in 𝓝 a₀, BelSmall (sliceS hFz hR a) := by
    have h1 : Continuous fun a => 2 ^ (((3 : ℝ≥0) : ℝ) / 2) * ‖nodeBel_mulK 3 (sliceS hFz hR a)‖ :=
      continuous_const.mul (contDiff_slice (nodeBelQ_mulKL 3) (fun μ hμ =>
        nodeBel_mulK_le_partial (by norm_num) μ hμ) hF hFz hR).continuous.norm
    have hF' : ContDiff ℝ n F := hF.of_le (by exact_mod_cast Nat.le_add_right n 6)
    have h2 : Continuous (bcfS hF.continuous hR) := (contDiff_bcfS n hF' hR).continuous
    have h3 : bcfS hF.continuous hR a₀ = 0 := by ext z; exact hF0 z
    filter_upwards [h1.continuousAt.eventually_lt (continuousAt_const (y := 1)) (by
        rw [hS0, nodeBel_mulK_zero, norm_zero, mul_zero]; exact one_pos),
      h2.norm.continuousAt.eventually_lt (continuousAt_const (y := (1 / 2 : ℝ))) (by
        rw [h3, norm_zero]; norm_num)] with a h4 h5
    exact ⟨h4, 1 / 2, by norm_num, fun z =>
      ((bcfS hF.continuous hR a).norm_coe_le_norm z).trans h5.le⟩
  refine ⟨belPsi hFz hR, contDiffAt_belPsi hF hFz hR hsmall z₀, fun z => ?_, ?_⟩
  · have h1 : belRep (sliceS hFz hR a₀) = fun _ => 0 := by
      funext w
      have := (belRep_spec (sliceS_compact hFz hR a₀) hsmall.self_of_nhds).2.2.2 w
      rw [this, sliceS_apply, hF0, zero_mul]
    rw [belPsi]; dsimp only
    rw [h1, nodeBel_cauchyT_apply]; simp
  · have h1 : ∀ᶠ p : A × ℂ in 𝓝 (a₀, z₀), p ∈ ball (a₀, z₀) (min r (ρ / 2)) :=
      ball_mem_nhds _ (by positivity)
    filter_upwards [h1, continuousAt_fst.eventually hsmall] with p hp hs v
    obtain ⟨-, -, hsqp, hnep⟩ := hball p (ball_subset_ball (min_le_left _ _) hp)
    have h2 : max (dist p.1 a₀) (dist p.2 z₀) < ρ / 2 := (mem_ball.1 hp).trans_le (min_le_right _ _)
    have h3 : F p = nodeBel_muK (k p) := by
      have h4 : φ p.1 = 1 := φ.one_of_mem_closedBall ((le_max_left _ _).trans h2.le)
      have h5 : χ p.2 = 1 := χ.one_of_mem_closedBall ((le_max_right _ _).trans h2.le)
      simp only [F, h4, h5, mul_one, one_smul]
    have h4 := (nodeBel_psi_beltrami_partial two_lt_three (sliceS_compact hFz hR p.1) hs.1).2.2 p.2
    refine (nodeBel_hol_iff hsqp hnep _).2 ?_ v
    rw [← h3]
    exact h4

end GWMemoir.General
