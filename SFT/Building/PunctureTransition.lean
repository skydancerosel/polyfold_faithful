import GWMemoir.General.LiftedFormBlocks
import GWMemoir.General.TransitionBlocks
import GWMemoir.NcAnyCompC1
import SFT.Building.InterfaceTransitionLift

/-!
# The new map on the core, on the collars, and at the free punctures

Fish–Hofer, *Polyfold constructions for SFT*; the third step of the proof that the transitions are sc-smooth, away from the nodes and interfaces.  All statements are about
one disk with the coordinate `z = e^{-2π(s + it)}` and a family of domain isomorphisms which is smooth in finitely many parameters `θ`; the parameters `θ(x)`, the shift
`σ(x)` of the floor and the old map are sc-smooth in `x`.  The maps have values in `ℝ × ℝᴺ`, all weights satisfy `δ_m < 2π`.

* **`exists_log_form`**: a smooth family of holomorphic maps with `f_w(0) = 0`, `f_w'(0) ≠ 0` is `z ↦ z exp(A(w) + U(w, z))`, `U(w, 0) = 0`.
* **`scAt_newMap`**, **`surfScAt_newMap`**: on the core the new map `(-σ) ∗ (v ∘ φ_θ)` is sc-smooth.
* **`exists_collarFamily`**, **`exists_collarData`**: the remainder of the new map on the collars of the disks is an sc-smooth function `g`; this is the datum `g` in
  `interface_transition`, `exists_nodeLift`.
* `exists_joined`: two descriptions on overlapping parts of the half-cylinder are joined.
* `FreeData`, **`exists_freeLift_pos`**, **`exists_freeLift_neg`**: at a free puncture the new map is `(τ s + c', γ(κ t + m')) + h'` with sc-smooth
  `c' = c + τ Re A - σ`, `m' = m + κ Im A` and `h' ∈ H^{3,δ}` (`Re`, `Im` of `-A/2π`); `exists_freeData`: the data for a family of holomorphic maps.
* `scAt_of_isScCyl`: an sc-smooth family on the cylinder is sc-smooth near every point `z ≠ 0` of the disk.  `exists_free_example`: an example.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.General GWMemoir.Comp51

noncomputable section

namespace SFT

/-! ## 1. Families of holomorphic maps fixing a point -/

section Log

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The normal form at one puncture.**  A family `f_w` of holomorphic maps near `0 ∈ ℂ`, smooth in `(w, z)`, with `f_w(0) = 0` and `f_{w₀}'(0) ≠ 0`, is
`f_w(z) = z exp(A(w) + U(w, z))` near `(w₀, 0)`, with smooth functions `A`, `U` and `U(w, 0) = 0`. -/
theorem exists_log_form {f : W × ℂ → ℂ} {w₀ : W} (hf : ∀ᶠ y in 𝓝 (w₀, (0 : ℂ)), ContDiffAt ℝ ∞ f y)
    (hol : ∀ᶠ y : W × ℂ in 𝓝 (w₀, (0 : ℂ)), DifferentiableAt ℂ (fun z => f (y.1, z)) y.2) (h0 : ∀ᶠ w in 𝓝 w₀, f (w, 0) = 0)
    (hd : deriv (fun z => f (w₀, z)) 0 ≠ 0) :
    ∃ (A : W → ℂ) (U : W × ℂ → ℂ), (∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ A w) ∧ (∀ᶠ y in 𝓝 (w₀, (0 : ℂ)), ContDiffAt ℝ ∞ U y) ∧ (∀ w, U (w, 0) = 0) ∧
      ∀ᶠ y : W × ℂ in 𝓝 (w₀, (0 : ℂ)), f y = y.2 * Complex.exp (A y.1 + U y) := by
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_eventuallyEq hf
  have hfg : f =ᶠ[𝓝 (w₀, 0)] g := hgf.symm
  let q : W × ℂ → ℂ := fun y => ∫ s in (0 : ℝ)..1, fderiv ℝ g (y.1, (s : ℂ) * y.2) ((0 : W), (1 : ℂ))
  have hc : ContDiff ℝ ∞ fun y : (W × ℂ) × ℝ => ((y.1.1, (y.2 : ℂ) * y.1.2) : W × ℂ) :=
    (contDiff_fst.comp contDiff_fst).prodMk ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul (contDiff_snd.comp contDiff_fst))
  have hq : ContDiff ℝ ∞ q := NcAny.contDiff_integral01_infty (f := fun (y : W × ℂ) (s : ℝ) => fderiv ℝ g (y.1, (s : ℂ) * y.2) ((0 : W), (1 : ℂ)))
    (((hg.fderiv_right (m := ∞) le_rfl).comp hc).clm_apply contDiff_const)
  -- a product neighbourhood
  have hev := (hfg.eventually_nhds.and hol).and ((continuous_fst.tendsto (w₀, (0 : ℂ))).eventually h0)
  obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have mem : ∀ {w : W} {z : ℂ}, w ∈ ball w₀ ε → z ∈ ball (0 : ℂ) ε → (w, z) ∈ ball (w₀, (0 : ℂ)) ε := fun hw hz => by
    rw [← ball_prod_same]; exact ⟨hw, hz⟩
  have cl : ∀ {w : W} {ζ : ℂ}, w ∈ ball w₀ ε → ζ ∈ ball (0 : ℂ) ε → HasDerivAt (fun z => g (w, z)) (fderiv ℝ g (w, ζ) ((0 : W), (1 : ℂ))) ζ ∧
      ∀ v : ℂ, fderiv ℝ g (w, ζ) ((0 : W), v) = v * fderiv ℝ g (w, ζ) ((0 : W), (1 : ℂ)) := fun {w ζ} hw hζ => by
    obtain ⟨⟨e1, e2⟩, -⟩ := hB _ (mem hw hζ)
    have e3 : (fun z => f (w, z)) =ᶠ[𝓝 ζ] fun z => g (w, z) :=
      ((Continuous.prodMk_right w).tendsto ζ).eventually e1
    have e4 : HasDerivAt (fun z => g (w, z)) (deriv (fun z => g (w, z)) ζ) ζ := (e2.congr_of_eventuallyEq e3.symm).hasDerivAt
    have e5 : HasFDerivAt (fun z => g (w, z)) ((fderiv ℝ g (w, ζ)).comp (ContinuousLinearMap.inr ℝ W ℂ)) ζ :=
      ((hg.differentiable (by simp)) (w, ζ)).hasFDerivAt.comp ζ (hasFDerivAt_prodMk_right w ζ)
    have e6 := e5.unique (e4.hasFDerivAt.restrictScalars ℝ)
    have e7 : ∀ v : ℂ, fderiv ℝ g (w, ζ) ((0 : W), v) = v * deriv (fun z => g (w, z)) ζ := fun v => by
      simpa using congrArg (fun L : ℂ →L[ℝ] ℂ => L v) e6
    have e8 := e7 1
    rw [one_mul] at e8
    exact ⟨by rw [e8]; exact e4, fun v => by rw [e7 v, e8]⟩
  have key : ∀ {w : W} {z : ℂ}, w ∈ ball w₀ ε → z ∈ ball (0 : ℂ) ε → f (w, z) = z * q (w, z) := fun {w z} hw hz => by
    have hs : ∀ s ∈ uIcc (0 : ℝ) 1, (s : ℂ) * z ∈ ball (0 : ℂ) ε := fun s hs => by
      rw [uIcc_of_le zero_le_one] at hs
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hz
    have h1 : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => g (w, (s : ℂ) * z)) (z * fderiv ℝ g (w, (s : ℂ) * z) ((0 : W), (1 : ℂ))) s :=
      fun s h => by
        have a1 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z s := by simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const z
        have a2 := (cl hw (hs s h)).1.scomp s a1
        exact a2
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (Continuous.intervalIntegrable (continuous_const.mul
      (((hg.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const)) _ _)
    rw [intervalIntegral.integral_const_mul] at h2
    have e1 := (hB _ (mem hw hz)).1.1.self_of_nhds
    have e2 := (hB _ (mem hw (mem_ball_self hε))).1.1.self_of_nhds
    have e3 := (hB _ (mem hw (mem_ball_self hε))).2
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul] at h2
    rw [e1, ← sub_zero (g (w, z)), ← e3, e2]
    exact h2.symm
  have q0 : q (w₀, 0) ≠ 0 := by
    have h1 : q (w₀, 0) = fderiv ℝ g (w₀, 0) ((0 : W), (1 : ℂ)) := by simp [q]
    rw [h1, ← (cl (mem_ball_self hε) (mem_ball_self hε)).1.deriv]
    have e3 : (fun z => f (w₀, z)) =ᶠ[𝓝 0] fun z => g (w₀, z) :=
      ((Continuous.prodMk_right w₀).tendsto 0).eventually (hB _ (mem (mem_ball_self hε) (mem_ball_self hε))).1.1
    rwa [← e3.deriv_eq]
  let L : W × ℂ → ℂ := fun y => Complex.log (q y / q (w₀, 0)) + Complex.log (q (w₀, 0))
  have hsl : ∀ᶠ y in 𝓝 (w₀, (0 : ℂ)), q y / q (w₀, 0) ∈ Complex.slitPlane :=
    (hq.continuous.div_const _).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by
      beta_reduce; rw [div_self q0]; exact Complex.one_mem_slitPlane))
  have hL : ∀ᶠ y in 𝓝 (w₀, (0 : ℂ)), ContDiffAt ℝ ∞ L y := hsl.mono fun y hy =>
    (((Complex.contDiffAt_log hy).restrict_scalars ℝ).comp y (hq.contDiffAt.div_const _)).add contDiffAt_const
  have hLe : ∀ᶠ y in 𝓝 (w₀, (0 : ℂ)), Complex.exp (L y) = q y := hsl.mono fun y hy => by
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hy), Complex.exp_log q0, div_mul_cancel₀ _ q0]
  have hA : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ (fun w => L (w, 0)) w :=
    (((Continuous.prodMk_left (0 : ℂ)).tendsto w₀).eventually hL).mono fun w hw =>
      ContDiffAt.comp (g := L) (f := fun w => (w, (0 : ℂ))) w hw (contDiffAt_id.prodMk contDiffAt_const)
  refine ⟨fun w => L (w, 0), fun y => L y - L (y.1, 0), hA, ?_, fun w => sub_self _, ?_⟩
  · filter_upwards [hL, (continuous_fst.tendsto (w₀, (0 : ℂ))).eventually hA] with y h1 h2
    exact h1.sub (ContDiffAt.comp (g := fun w => L (w, 0)) (f := Prod.fst) y h2 contDiffAt_fst)
  · filter_upwards [hLe, Metric.ball_mem_nhds _ hε] with y h1 h2
    rw [← ball_prod_same] at h2
    rw [add_sub_cancel, h1]
    exact key h2.1 h2.2

end Log

/-! ## 2. The new map away from the punctures -/

section Core

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P]

/-- **The new map on the core** (12.1, Step 3): the composition of an sc-smooth family of maps with a smooth family of local diffeomorphisms, shifted by an
sc-smooth function, is sc-smooth, in coordinates. -/
theorem scAt_newMap {v : X 0 → ℂ → Tgt N} {x₀ : X 0} {z₀ z₁ : ℂ} (hv : ScAt δ h0 hmono v x₀ z₁) {O : Set (X 0)} (hO : IsOpen O) (hx₀ : x₀ ∈ O)
    {θ : X 0 → P} (hθ : IsScSmooth (F := ScBanach.const P) O θ) {σ : X 0 → ℝ} (hσ : IsScSmooth (F := ScBanach.const ℝ) O σ) {G : P × ℂ → ℂ}
    (hG : ∀ᶠ y in 𝓝 (θ x₀, z₀), ContDiffAt ℝ ∞ G y) (hG0 : G (θ x₀, z₀) = z₁)
    (hinj : Function.Injective (fderiv ℝ (fun z => G (θ x₀, z)) z₀)) :
    ScAt δ h0 hmono (fun x z => tShift (-σ x) (v x (G (θ x, z)))) x₀ z₀ :=
  (hv.comp hO hx₀ hθ hG hG0 hinj).smooth hO hx₀ hσ (Φ := fun y => tShift (-y.1.1) y.2)
    (Eventually.of_forall fun y => (by unfold tShift; fun_prop : ContDiff ℝ ∞ fun y : (ℝ × ℂ) × Tgt N => tShift (-y.1.1) y.2).contDiffAt)

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S] [TopologicalSpace S'] [ChartedSpace E2 S']
  [IsManifold 𝓘(ℝ, E2) ∞ S'] [Fact (Module.finrank ℝ E2 = 2)]

/-- **The new map on the core, on the surfaces**: `x ↦ (-σ(x)) ∗ (v(x) ∘ φ_{θ(x)})`, `φ_p : S' → S` a smooth family of maps, is sc-smooth near `(x₀, y₁)` if `v`
is near `(x₀, φ(y₁))` and `φ_{θ(x₀)}` is an immersion at `y₁`. -/
theorem surfScAt_newMap {v : X 0 → S → Tgt N} {x₀ : X 0} {y₁ : S'} {φ : P × S' → S} {O : Set (X 0)} (hO : IsOpen O) (hx₀ : x₀ ∈ O)
    {θ : X 0 → P} (hθ : IsScSmooth (F := ScBanach.const P) O θ) {σ : X 0 → ℝ} (hσ : IsScSmooth (F := ScBanach.const ℝ) O σ)
    (hv : SurfScAt (A := E2) (E := Tgt N) δ h0 hmono v x₀ (φ (θ x₀, y₁)))
    (hφ : ∀ᶠ y in 𝓝 (θ x₀, y₁), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ φ y)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => φ (θ x₀, y)) y₁)) :
    SurfScAt (A := E2) (E := Tgt N) δ h0 hmono (fun x y => tShift (-σ x) (v x (φ (θ x, y)))) x₀ y₁ := by
  have hp := isScSmooth_pairConst (isScDomain_open hO) hθ hσ
  have h1 : Tendsto (fun y : (P × ℝ) × S' => (y.1.1, y.2)) (𝓝 ((θ x₀, σ x₀), y₁)) (𝓝 (θ x₀, y₁)) :=
    (by fun_prop : Continuous fun y : (P × ℝ) × S' => (y.1.1, y.2)).tendsto ((θ x₀, σ x₀), y₁)
  refine hv.comp (A₁ := E2) hO hx₀ hp (G := fun y => φ (y.1.1, y.2)) (Φ := fun y => tShift (-y.1.1.2) y.2) ((h1.eventually hφ).mono fun y hy => ?_) rfl hinj
    (Eventually.of_forall fun y => ?_)
  · exact ContMDiffAt.comp (I' := 𝓘(ℝ, P).prod 𝓘(ℝ, E2)) (g := φ) (f := fun y : (P × ℝ) × S' => (y.1.1, y.2)) y hy
      ((contDiff_fst.contMDiff.contMDiffAt.comp y contMDiffAt_fst).prodMk contMDiffAt_snd)
  · have a : ContDiff ℝ ∞ fun q : ℝ × Tgt N => tShift (-q.1) q.2 := by unfold tShift; fun_prop
    exact a.contMDiff.contMDiffAt.comp y ((contDiff_snd.contMDiff.contMDiffAt.comp y (contMDiffAt_fst.comp y contMDiffAt_fst)).prodMk_space contMDiffAt_snd)

end Core

/-! ## 3. The remainder on the collars -/

section Collar

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P]

/-- `s + it ↦ e^{-2π(s + it)}` is a local diffeomorphism. -/
lemma injective_fderiv_expPolar_re_im (z : ℂ) : Function.Injective (fderiv ℝ (fun z : ℂ => expPolar (z.re, z.im)) z) := by
  have e : (fun z : ℂ => expPolar (z.re, z.im)) = fun z => Complex.exp (-2 * Real.pi * z) := funext fun z => by
    rw [expPolar]; simp only [Complex.re_add_im]
  have h1 : HasDerivAt (fun z : ℂ => Complex.exp (-2 * Real.pi * z)) (Complex.exp (-2 * Real.pi * z) * (-2 * Real.pi * 1)) z :=
    ((hasDerivAt_id z).const_mul (-2 * Real.pi : ℂ)).cexp
  rw [e, (h1.hasFDerivAt.restrictScalars ℝ).fderiv]
  have hne : Complex.exp (-2 * Real.pi * z) * (-2 * Real.pi * 1) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (by simp [Real.pi_ne_zero])
  intro v w hvw
  simp only [ContinuousLinearMap.coe_restrictScalars'] at hvw
  exact mul_right_cancel₀ hne (by simpa using hvw)

lemma expPolar_fract (p : ℝ × ℝ) : expPolar (p.1, Int.fract p.2) = expPolar p := by
  have h : Function.Periodic (fun t => expPolar (p.1, t)) 1 := expPolar_add_one p.1
  have h1 := h.sub_int_mul_eq (x := p.2) ⌊p.2⌋
  rw [mul_one] at h1
  exact h1

/-- **The remainder on the collar** (12.1, Step 3; the function `g` of 12.2).  Let `v(x)` be a family of maps of the disk which is sc-smooth near `x₀` and all `z` with
`e^{-2πS} ≤ |z| ≤ 1`, and let `Q(θ(x), ·)` be a smooth family of functions on the cylinder.  Then there is an sc-smooth family `G` of continuous functions on the
cylinder with `G(x)(s, t) = v(x)(e^{-2π(s + it)}) - Q(θ(x), s, t)` for `0 ≤ s ≤ S`. -/
theorem exists_collarFamily {v : X 0 → ℂ → Tgt N} {x₀ : X 0} {S : ℝ} (hS : 0 ≤ S)
    (hv : ∀ z : ℂ, Real.exp (-2 * Real.pi * S) ≤ ‖z‖ → ‖z‖ ≤ 1 → ScAt δ h0 hmono v x₀ z) {O : Set (X 0)} (hO : IsOpen O) (hx₀ : x₀ ∈ O)
    {θ : X 0 → P} (hθ : IsScSmooth (F := ScBanach.const P) O θ) {Q : P × (ℝ × ℝ) → Tgt N} (hQ : ContDiff ℝ ∞ Q)
    (hper : ∀ w s t, Q (w, (s, t + 1)) = Q (w, (s, t))) :
    ∃ O₁ : Set (X 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧ ∃ G : X 0 → ℝ × ℝ → Tgt N, IsScCyl δ h0 hmono 3 O₁ G ∧
      ∀ x ∈ O₁, Continuous (G x) ∧ (∀ s t, G x (s, t + 1) = G x (s, t)) ∧ ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ S → G x p = v x (expPolar p) - Q (θ x, p) := by
  let Ω : Set ℂ := {z | ScAt δ h0 hmono v x₀ z}
  have hΩ : IsOpen Ω := isOpen_iff_mem_nhds.2 fun z hz => ((Continuous.prodMk_right x₀).tendsto z).eventually (ScAt.eventually hz)
  have hpi := Real.pi_pos
  -- a larger collar
  obtain ⟨η, hη, hηs⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) S ×ˢ Icc (0 : ℝ) 1)).exists_cthickening_subset_open
    (hΩ.preimage continuous_expPolar) fun p hp => hv _ (by
      rw [General.norm_expPolar']; exact Real.exp_le_exp.2 (by nlinarith [hp.1.2])) (by
      rw [General.norm_expPolar']; exact Real.exp_le_one_iff.2 (by nlinarith [hp.1.1]))
  have big : ∀ p : ℝ × ℝ, p.1 ∈ Icc (-η) (S + η) → ScAt δ h0 hmono v x₀ (expPolar p) := fun p hp => by
    rw [← expPolar_fract]
    refine hηs ((Metric.mem_cthickening_of_dist_le _ ((max 0 (min p.1 S), Int.fract p.2) : ℝ × ℝ) η _
      ⟨⟨le_max_left _ _, max_le hS (min_le_right _ _)⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩ ?_))
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    refine max_le (abs_le.2 ?_) hη.le
    rcases le_total p.1 S with h1 | h1
    · rw [min_eq_left h1]
      rcases le_total 0 p.1 with h2 | h2
      · rw [max_eq_right h2]; constructor <;> linarith
      · rw [max_eq_left h2]; constructor <;> linarith [hp.1]
    · rw [min_eq_right h1, max_eq_right hS]; constructor <;> linarith [hp.2]
  let b : ℝ → ℝ := fun s => edge (s / η + 1) * edge ((S - s) / η + 1)
  have hb : ContDiff ℝ ∞ b := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hb1 : ∀ s, 0 ≤ s → s ≤ S → b s = 1 := fun s h1 h2 => by
    simp only [b]
    rw [edge_one (by have := div_nonneg h1 hη.le; linarith), edge_one (by have := div_nonneg (sub_nonneg.2 h2) hη.le; linarith), one_mul]
  have hbs : ∀ s, s ∉ Icc (-η) (S + η) → b s = 0 := fun s hs => by
    simp only [b]
    by_cases h1 : -η ≤ s
    · have h2 : S + η < s := by by_contra h2; exact hs ⟨h1, not_lt.1 h2⟩
      rw [edge_zero (s := (S - s) / η + 1) (by rw [div_add_one hη.ne', div_nonpos_iff]; right; constructor <;> linarith), mul_zero]
    · rw [edge_zero (by rw [div_add_one hη.ne', div_nonpos_iff]; right; constructor <;> linarith), zero_mul]
  let F : X 0 → ℝ × ℝ → Tgt N := fun x p => v x (expPolar p) - Q (θ x, p)
  have Fper : ∀ x s t, F x (s, t + 1) = F x (s, t) := fun x s t => by simp only [F, expPolar_add_one, hper]
  have hF : ∀ p : ℝ × ℝ, p.1 ∈ Icc (-η) (S + η) → ScAt δ h0 hmono (fun x z => F x (z.re, z.im)) x₀ (p.1 + p.2 * Complex.I) := fun p hp => by
    have c1 : ContDiff ℝ ∞ fun z : ℂ => ((z.re, z.im) : ℝ × ℝ) := Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff
    have h1 := (big p hp).comp (z₀ := (p.1 + p.2 * Complex.I : ℂ)) hO hx₀ hθ (G := fun y : P × ℂ => expPolar (y.2.re, y.2.im))
      (Eventually.of_forall fun y => (contDiff_expPolar.comp (c1.comp contDiff_snd)).contDiffAt) (by simp)
      (injective_fderiv_expPolar_re_im _)
    exact h1.smooth hO hx₀ hθ (Φ := fun y : (P × ℂ) × Tgt N => y.2 - Q (y.1.1, (y.1.2.re, y.1.2.im))) (Eventually.of_forall fun y =>
      (contDiff_snd.sub (hQ.comp ((contDiff_fst.comp contDiff_fst).prodMk (c1.comp (contDiff_snd.comp contDiff_fst))))).contDiffAt)
  obtain ⟨N₁, hN₁, hxN, hcyl⟩ := exists_isScCyl_of_periodic Fper (fun p hp => GWMemoir.General.ScAt.scFormAt (hF p hp)) hb hbs
  -- continuity
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ z ∈ expPolar '' (Icc (-η) (S + η) ×ˢ Icc (0 : ℝ) 1), ScAt δ h0 hmono v x z :=
    ((isCompact_Icc.prod isCompact_Icc).image continuous_expPolar).eventually_forall_of_forall_eventually (by
      rintro _ ⟨p, hp, rfl⟩; exact (big p hp.1).eventually)
  obtain ⟨O₁, hO₁s, hO₁, hx₁⟩ := _root_.mem_nhds_iff.1 ((hO.eventually_mem hx₀).and ((hN₁.eventually_mem hxN).and hev))
  have hd₁ := isScDomain_open (X := X) hO₁
  refine ⟨O₁, hO₁, hx₁, fun x hx => (hO₁s hx).1, fun x p => b p.1 • F x p, hcyl.restrict hd₁ fun x hx => (hO₁s hx).2.1, fun x hx =>
    ⟨?_, fun s t => by simp only [Fper], fun p h1 h2 => by simp only [hb1 p.1 h1 h2, one_smul, F]⟩⟩
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.1 ∈ Icc (-η) (S + η)
  · have h1 : ScAt δ h0 hmono v x (expPolar p) := 
      (hO₁s hx).2.2 _ ⟨(p.1, Int.fract p.2), ⟨hp, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, expPolar_fract p⟩
    have h2 : ContinuousAt (v x) (expPolar p) :=
      ContinuousAt.comp (g := fun y : X 0 × ℂ => v y.1 y.2) (f := fun z => (x, z)) h1.continuousAt (Continuous.prodMk_right x).continuousAt
    exact (hb.continuous.continuousAt.comp continuousAt_fst).smul ((ContinuousAt.comp (f := expPolar) h2 continuous_expPolar.continuousAt).sub
      (hQ.continuous.comp (Continuous.prodMk_right (θ x))).continuousAt)
  · have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 ∉ Icc (-η) (S + η) := continuousAt_fst.eventually (isClosed_Icc.isOpen_compl.mem_nhds hp)
    exact (continuousAt_const (y := (0 : Tgt N))).congr (h1.mono fun q hq => by simp only [hbs _ hq, zero_smul])

/-- **Two families which describe the same map on overlapping parts of the cylinder** are joined by a cut-off function. -/
lemma exists_joined {O : Set (X 0)} (hO : IsScDomain X O) {G H : X 0 → ℝ × ℝ → Tgt N} (hG : IsScCyl δ h0 hmono 3 O G) (hH : IsScCyl δ h0 hmono 3 O H)
    (cG : ∀ x ∈ O, Continuous (G x) ∧ ∀ s t, G x (s, t + 1) = G x (s, t)) (cH : ∀ x ∈ O, Continuous (H x) ∧ ∀ s t, H x (s, t + 1) = H x (s, t))
    (S : ℝ) (E : X 0 → ℝ × ℝ → Tgt N) (eG : ∀ x ∈ O, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ S + 1 → G x p = E x p) (eH : ∀ x ∈ O, ∀ p : ℝ × ℝ, S ≤ p.1 → H x p = E x p) :
    ∃ K : X 0 → ℝ × ℝ → Tgt N, IsScCyl δ h0 hmono 3 O K ∧ ∀ x ∈ O, Continuous (K x) ∧ (∀ s t, K x (s, t + 1) = K x (s, t)) ∧
      ∀ p : ℝ × ℝ, 0 ≤ p.1 → K x p = E x p := by
  have ce : Continuous fun p : ℝ × ℝ => edge (p.1 - S) := Real.smoothTransition.continuous.comp (by fun_prop)
  refine ⟨fun x p => G x p + edge (p.1 - S) • (H x p - G x p), hG.add hO ((hH.sub hO hG).mulS hO (cbdd_step.shift S)), fun x hx =>
    ⟨(cG x hx).1.add (ce.smul ((cH x hx).1.sub (cG x hx).1)), fun s t => by simp only [(cG x hx).2, (cH x hx).2], fun p hp => ?_⟩⟩
  beta_reduce
  rcases le_total p.1 S with h | h
  · rw [edge_zero (by linarith), zero_smul, add_zero, eG x hx p hp (by linarith)]
  rcases le_total p.1 (S + 1) with h' | h'
  · rw [eG x hx p hp h', eH x hx p h, sub_self, smul_zero, add_zero]
  · rw [edge_one (by linarith), one_smul, add_sub_cancel, eH x hx p h]

/-- **The datum `g` of 12.2** (12.1, Step 3): if the new map, read in the two disks as `v^x`, `v^y`, is sc-smooth near `x₀` and all points `e^{-2πS} ≤ |z| ≤ 1`, then
its remainders with respect to two smooth families `Q^x(θ, ·)`, `Q^y(θ, ·)` are given on the collars `0 ≤ s ≤ S` by one sc-smooth function `g` with values in
`H^{3,δ}`.  At an interface `Q^x`, `Q^y` are the standard maps with the new parameters; at a node both are the value at the node. -/
theorem exists_collarData {vx vy : X 0 → ℂ → Tgt N} {x₀ : X 0} {S : ℝ} (hS : 0 ≤ S)
    (hx : ∀ z : ℂ, Real.exp (-2 * Real.pi * S) ≤ ‖z‖ → ‖z‖ ≤ 1 → ScAt δ h0 hmono vx x₀ z)
    (hy : ∀ z : ℂ, Real.exp (-2 * Real.pi * S) ≤ ‖z‖ → ‖z‖ ≤ 1 → ScAt δ h0 hmono vy x₀ z) {O : Set (X 0)} (hO : IsOpen O) (hx₀ : x₀ ∈ O)
    {θ : X 0 → P} (hθ : IsScSmooth (F := ScBanach.const P) O θ) {Qx Qy : P × (ℝ × ℝ) → Tgt N} (hQx : ContDiff ℝ ∞ Qx) (hQy : ContDiff ℝ ∞ Qy)
    (px : ∀ w s t, Qx (w, (s, t + 1)) = Qx (w, (s, t))) (py : ∀ w s t, Qy (w, (s, t + 1)) = Qy (w, (s, t))) :
    ∃ O₁ : Set (X 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧ ∃ g : X 0 → (orbitSc N δ h0 hmono) 0, IsScSmooth O₁ g ∧ ∀ x ∈ O₁, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ S →
      vx x (expPolar p) = Qx (θ x, p) + valP (g x) (upP p) ∧ vy x (expPolar p) = Qy (θ x, p) + valN (g x) (dnP p) := by
  obtain ⟨O₂, hO₂, hx₂, hs₂, G, hG, hGv⟩ := exists_collarFamily hS hx hO hx₀ hθ hQx px
  obtain ⟨O₃, hO₃, hx₃, hs₃, G', hG', hGv'⟩ := exists_collarFamily hS hy hO₂ hx₂ (IsScSmooth.of_subset (isScDomain_open hO₂) hs₂ hθ) hQy py
  have hd₃ := isScDomain_open (X := X) hO₃
  obtain ⟨g, hgs, hgv⟩ := exists_sc_of_cyl hd₃ (hG.mono hd₃ hs₃ (IsScSmooth.of_subset hd₃ hs₃)) hG' (fun x hx => (hGv x (hs₃ hx)).1) (fun x hx => (hGv' x hx).1)
    (fun x hx => (hGv x (hs₃ hx)).2.1) (fun x hx => (hGv' x hx).2.1)
  refine ⟨O₃, hO₃, hx₃, hs₃.trans hs₂, g, hgs, fun x hx p h1 h2 => ⟨?_, ?_⟩⟩
  · have e1 := (hgv x hx).1 (clampP p.1) p.2
    rw [show ((clampP p.1 : Ici (0 : ℝ)) : ℝ) = p.1 from max_eq_left h1] at e1
    exact (add_sub_cancel _ _).symm.trans (congrArg (Qx (θ x, p) + ·) (e1.trans ((hGv x (hs₃ hx)).2.2 p h1 h2))).symm
  · have e1 := (hgv x hx).2 (clampN p.1) (-p.2)
    rw [show -((clampN p.1 : Iic (0 : ℝ)) : ℝ) = p.1 from (neg_neg _).trans (max_eq_left h1), neg_neg] at e1
    exact (add_sub_cancel _ _).symm.trans (congrArg (Qy (θ x, p) + ·) (e1.trans ((hGv' x hx).2.2 p h1 h2))).symm

end Collar

/-! ## 4. Free punctures -/

section Free

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The map `z ↦ z exp(A(w) + U(w, z))` in the coordinates `z = e^{-2π(s + it)}`. -/
def freeMap (A : W → ℂ) (U : W × ℂ → ℂ) (w : W) (p : ℝ × ℝ) : ℝ × ℝ := p + polL (A w + U (w, expPolar p))

lemma expPolar_freeMap (A : W → ℂ) (U : W × ℂ → ℂ) (w : W) (p : ℝ × ℝ) :
    expPolar (freeMap A U w p) = expPolar p * Complex.exp (A w + U (w, expPolar p)) := expPolar_add_polL _ _

lemma freeMap_eq_endMap (A : W → ℂ) (U : W × ℂ → ℂ) (w : W) (p : ℝ × ℝ) :
    freeMap A U w p = endMap A (fun y => U (y.1, y.2.1)) w 0 p := by rw [freeMap, endMap, map_add, add_assoc]

/-- **The data of a transition at one free puncture**: the old numbers `c`, `m` of the end `(τ s + c, γ(κ t + m)) + h`, a parameter `θ` of the domain isomorphism,
the shift `σ` of the floor, and the functions `A`, `U` of the normal form at the puncture. -/
structure FreeData (X : ScBanach) (W : Type) where
  c : X 0 → ℝ
  m : X 0 → ℝ
  θ : X 0 → W
  σ : X 0 → ℝ
  A : W → ℂ
  U : W × ℂ → ℂ

namespace FreeData

variable (d : FreeData X W) (τ : ℝ) (κ : ℤ)

/-- The new `c`. -/
def c' (x : X 0) : ℝ := d.c x + τ * (polL (d.A (d.θ x))).1 - d.σ x

/-- The new `m`. -/
def m' (x : X 0) : ℝ := d.m x + κ * (polL (d.A (d.θ x))).2

/-- The data are sc-smooth near `x₀`, and `U(w, 0) = 0`. -/
structure SmoothAt [FiniteDimensional ℝ W] (O : Set (X 0)) (x₀ : X 0) : Prop where
  isOpen : IsOpen O
  mem : x₀ ∈ O
  c : IsScSmooth (F := ScBanach.const ℝ) O d.c
  m : IsScSmooth (F := ScBanach.const ℝ) O d.m
  θ : IsScSmooth (F := ScBanach.const W) O d.θ
  σ : IsScSmooth (F := ScBanach.const ℝ) O d.σ
  A : ∀ᶠ w in 𝓝 (d.θ x₀), ContDiffAt ℝ ∞ d.A w
  U : ∀ᶠ z in 𝓝 (d.θ x₀, (0 : ℂ)), ContDiffAt ℝ ∞ d.U z
  U_zero : ∀ᶠ w in 𝓝 (d.θ x₀), d.U (w, 0) = 0

/-- **The new map at a free puncture**: near the puncture (`s̃ ≥ T₀`) the map `v` of the disk is `(-σ) ∗ (u ∘ φ⁻¹)`, `u` the old map in the coordinates `(s, t)`. -/
def IsNewMap (T₀ : ℝ) (x : X 0) (u : ℝ × ℝ → Tgt N) (v : ℂ → Tgt N) : Prop :=
  ∀ p : ℝ × ℝ, T₀ ≤ p.1 → v (expPolar p) = tShift (-d.σ x) (u (freeMap d.A d.U (d.θ x) p))

end FreeData

/-- **The new map at a free puncture, for a family of holomorphic maps** `f_w` with `f_w(0) = 0` in place of `A`, `U`: if the new map is `(-σ) ∗ (ū ∘ f_θ)` near `0`,
`ū` the old map on the disk, there are data `d` with the given `c`, `m`, `θ`, `σ`, sc-smooth near `x₀`, such that it is the new map in the sense of `IsNewMap`. -/
theorem exists_freeData [FiniteDimensional ℝ W] {O : Set (X 0)} {x₀ : X 0} (hO : IsOpen O) (hx₀ : x₀ ∈ O) {c m σ : X 0 → ℝ} {θ : X 0 → W}
    (hc : IsScSmooth (F := ScBanach.const ℝ) O c) (hm : IsScSmooth (F := ScBanach.const ℝ) O m) (hσ : IsScSmooth (F := ScBanach.const ℝ) O σ)
    (hθ : IsScSmooth (F := ScBanach.const W) O θ) {f : W × ℂ → ℂ} (hf : ∀ᶠ y in 𝓝 (θ x₀, (0 : ℂ)), ContDiffAt ℝ ∞ f y)
    (hol : ∀ᶠ y : W × ℂ in 𝓝 (θ x₀, (0 : ℂ)), DifferentiableAt ℂ (fun z => f (y.1, z)) y.2) (h0 : ∀ᶠ w in 𝓝 (θ x₀), f (w, 0) = 0)
    (hd : deriv (fun z => f (θ x₀, z)) 0 ≠ 0) :
    ∃ d : FreeData X W, d.c = c ∧ d.m = m ∧ d.σ = σ ∧ d.θ = θ ∧ d.SmoothAt O x₀ ∧ ∃ (T₀ : ℝ) (O₁ : Set (X 0)), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧
      ∀ x ∈ O₁, (∀ p : ℝ × ℝ, T₀ ≤ p.1 → f (θ x, expPolar p) = expPolar (freeMap d.A d.U (d.θ x) p)) ∧
        ∀ (ub : ℂ → Tgt N) (v : ℂ → Tgt N) (T₁ : ℝ), T₀ ≤ T₁ → (∀ p : ℝ × ℝ, T₁ ≤ p.1 → v (expPolar p) = tShift (-σ x) (ub (f (θ x, expPolar p)))) →
          d.IsNewMap T₁ x (fun q => ub (expPolar q)) v := by
  obtain ⟨A, U, hA, hU, hU0, hfe⟩ := exists_log_form hf hol h0 hd
  obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff_ball.1 hfe
  have cθ := continuousAt_of_isScSmooth hO hx₀ hθ
  obtain ⟨O₁, hO₁s, hO₁, hx₁⟩ := _root_.mem_nhds_iff.1 ((hO.eventually_mem hx₀).and (cθ.eventually (Metric.ball_mem_nhds _ hε)))
  have lim : Tendsto (fun S : ℝ => Real.exp (-2 * Real.pi * S)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos]))
  obtain ⟨T₀, hT₀⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  have key : ∀ x ∈ O₁, ∀ p : ℝ × ℝ, T₀ ≤ p.1 → f (θ x, expPolar p) = expPolar (freeMap A U (θ x) p) := fun x hx p hp => by
    rw [expPolar_freeMap]
    refine hB (θ x, expPolar p) ?_
    rw [← ball_prod_same]
    refine ⟨(hO₁s hx).2, mem_ball_zero_iff.2 ?_⟩
    rw [General.norm_expPolar']
    exact (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])).trans_lt hT₀
  exact ⟨⟨c, m, θ, σ, A, U⟩, rfl, rfl, rfl, rfl, ⟨hO, hx₀, hc, hm, hθ, hσ, hA, hU, Eventually.of_forall hU0⟩, T₀, O₁, hO₁, hx₁, fun x hx => (hO₁s hx).1,
    fun x hx => ⟨key x hx, fun ub v T₁ h1 hv p hp => by rw [hv p hp, key x hx p (h1.trans hp)]⟩⟩

variable [FiniteDimensional ℝ W] {d : FreeData X W} {O : Set (X 0)} {x₀ : X 0} {γ : ℝ → RN N} (hγ : ContDiff ℝ ∞ γ) (hper : ∀ t, γ (t + 1) = γ t)
  (τ : ℝ) (κ : ℤ)

include hγ hper in
/-- **The transition at a free puncture, on the cylinder** (12.1, Step 3).  Let the old map be `u = (τ s + c, γ(κ t + m)) + F` for `s ≥ 1`, with an sc-smooth family
`F`, let the new map `v` be `(-σ) ∗ (u ∘ φ⁻¹)` near the puncture, and let `v` be sc-smooth near `x₀` and all points `z ≠ 0` of the closed disk.  Then
`v = (τ s̃ + c', γ(κ t̃ + m')) + H` for `s̃ ≥ 0`, with an sc-smooth family `H` and sc-smooth `c'`, `m'`. -/
theorem exists_freeFamily (hδ : ∀ m, δ m < 2 * Real.pi) (hd : d.SmoothAt O x₀) {F : X 0 → ℝ × ℝ → Tgt N} (hF : IsScCyl δ h0 hmono 3 O F)
    (cF : ∀ x ∈ O, Continuous (F x)) (pF : ∀ x ∈ O, ∀ s t, F x (s, t + 1) = F x (s, t)) {u : X 0 → ℝ × ℝ → Tgt N} {v : X 0 → ℂ → Tgt N}
    (hu : ∀ x ∈ O, ∀ q : ℝ × ℝ, 1 ≤ q.1 → u x q = stdEnd γ τ κ (d.c x) (d.m x) q + F x q) (T₀ : ℝ) (hv : ∀ x ∈ O, d.IsNewMap T₀ x (u x) (v x))
    (hs : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ScAt δ h0 hmono v x₀ z) :
    ∃ O₁ : Set (X 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧ IsScSmooth (F := ScBanach.const ℝ) O₁ (d.c' τ) ∧ IsScSmooth (F := ScBanach.const ℝ) O₁ (d.m' κ) ∧
      ∃ H : X 0 → ℝ × ℝ → Tgt N, IsScCyl δ h0 hmono 3 O₁ H ∧ ∀ x ∈ O₁, Continuous (H x) ∧ (∀ s t, H x (s, t + 1) = H x (s, t)) ∧
        ∀ p : ℝ × ℝ, 0 ≤ p.1 → v x (expPolar p) = stdEnd γ τ κ (d.c' τ x) (d.m' κ x) p + H x p := by
  have cθ := continuousAt_of_isScSmooth hd.isOpen hd.mem hd.θ
  -- the new numbers
  obtain ⟨V, hVs, hV, hV0⟩ := _root_.mem_nhds_iff.1 hd.A
  have hVs' : ∀ w ∈ V, ContDiffAt ℝ ∞ d.A w := fun w hw => hVs hw
  obtain ⟨O₂, hO₂s, hO₂, hx₂⟩ := _root_.mem_nhds_iff.1 ((hd.isOpen.eventually_mem hd.mem).and (cθ.eventually (hV.mem_nhds hV0)))
  have hd₂ := isScDomain_open (X := X) hO₂
  have k₂ : O₂ ⊆ O := fun x hx => (hO₂s hx).1
  have R₂ : ∀ {F : ScBanach} {f : X 0 → F 0}, IsScSmooth O f → IsScSmooth O₂ f := fun h => IsScSmooth.of_subset hd₂ k₂ h
  have sA : IsScSmooth (F := ScBanach.const (ℝ × ℝ)) O₂ fun x => polL (d.A (d.θ x)) :=
    isScSmooth_contDiffOn_comp hd₂ (R₂ hd.θ) hV (g := fun w => polL (d.A w)) (fun w hw => (ContDiffAt.comp (g := polL) (f := d.A) w polL.contDiff.contDiffAt (hVs' w hw)).contDiffWithinAt)
      fun x hx => (hO₂s hx).2
  have hc' : IsScSmooth (F := ScBanach.const ℝ) O₂ (d.c' τ) :=
    isScSmooth_contDiff_comp hd₂ (isScSmooth_pairConst hd₂ (isScSmooth_pairConst hd₂ (R₂ hd.c) (R₂ hd.σ)) sA)
      (g := fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1 + τ * q.2.1 - q.1.2) (by fun_prop)
  have hm' : IsScSmooth (F := ScBanach.const ℝ) O₂ (d.m' κ) :=
    isScSmooth_contDiff_comp hd₂ (isScSmooth_pairConst hd₂ (R₂ hd.m) sA) (g := fun q : ℝ × (ℝ × ℝ) => q.1 + κ * q.2.2) (by fun_prop)
  -- near the puncture
  have z2 : IsScSmooth (F := ScBanach.const ℂ) O₂ fun _ : X 0 => (0 : ℂ) := isScSmooth_const_val hd₂ (0 : ℂ)
  have t1 : Tendsto (fun y : W × (ℂ × ℂ) => (y.1, y.2.1)) (𝓝 (d.θ x₀, 0)) (𝓝 (d.θ x₀, (0 : ℂ))) :=
    (by fun_prop : Continuous fun y : W × (ℂ × ℂ) => (y.1, y.2.1)).tendsto (d.θ x₀, 0)
  obtain ⟨O₃, hO₃, hx₃, hs₃, M, T₁, hT₁, H₁, hH₁, hv₁⟩ := exists_endFamily (N := N) (h0 := h0) (hmono := hmono) hδ isCutoff_stdCutoff isCutoff_stdCutoff
    hγ hper τ κ hO₂ hx₂ (a := fun _ => 0) (a' := fun _ => 0) (c := d.c) (F₁ := F) (F₂ := F) hd.A (U := fun y => d.U (y.1, y.2.1))
    ((t1.eventually hd.U).mono fun y hy => ContDiffAt.comp (g := d.U) (f := fun y : W × (ℂ × ℂ) => (y.1, y.2.1)) y hy (by fun_prop))
    hd.U_zero (R₂ hd.θ) z2 z2 (R₂ hd.m) (fun x _ => by simp) rfl 0 (hF.mono hd₂ k₂ (IsScSmooth.of_subset hd₂ k₂)) (hF.mono hd₂ k₂ (IsScSmooth.of_subset hd₂ k₂))
    (fun x hx => cF x (k₂ hx)) (fun x hx => cF x (k₂ hx)) (fun x hx => pF x (k₂ hx)) (fun x hx => pF x (k₂ hx)) 1
  set S : ℝ := max T₀ T₁ with hS
  have hS0 : 0 ≤ S + 1 := by have := le_max_right T₀ T₁; linarith
  obtain ⟨O₄, hO₄, hx₄, hs₄, G, hG, hGv⟩ := exists_collarFamily (N := N) (S := S + 1) hS0 (fun z h1 h2 => hs z (fun h => by
      rw [h, norm_zero] at h1; exact absurd h1 (not_le.2 (Real.exp_pos _))) h2) hO₃ hx₃ (θ := fun x => (d.c' τ x, d.m' κ x))
    (IsScSmooth.of_subset (isScDomain_open hO₃) hs₃ (isScSmooth_pairConst hd₂ hc' hm')) (Q := fun y => stdEnd γ τ κ y.1.1 y.1.2 y.2)
    (((contDiff_const.mul (by fun_prop)).add (by fun_prop)).prodMk (hγ.comp (by fun_prop))) (fun w s t => by
      refine Prod.ext rfl ?_
      simp only [stdEnd]
      rw [show (κ : ℝ) * (t + 1) + w.2 = κ * t + w.2 + κ by ring, periodic_int hper])
  have hd₄ := isScDomain_open (X := X) hO₄
  obtain ⟨H, hH, hHv⟩ := exists_joined hd₄ hG (hH₁.mono hd₄ hs₄ (IsScSmooth.of_subset hd₄ hs₄)) (fun x hx => ⟨(hGv x hx).1, (hGv x hx).2.1⟩)
    (fun x hx => ⟨(hv₁ x (hs₄ hx)).1, (hv₁ x (hs₄ hx)).2.1⟩) S (fun x p => v x (expPolar p) - stdEnd γ τ κ (d.c' τ x) (d.m' κ x) p)
    (fun x hx => (hGv x hx).2.2) fun x hx p hp => by
      obtain ⟨-, -, -, e⟩ := hv₁ x (hs₄ hx)
      obtain ⟨e1, e2⟩ := e p ((le_max_right _ _).trans hp)
      have e3 := (e1 fun h => absurd rfl h).1
      rw [e2, endWt, if_pos rfl, one_smul, endDiff, wideGlue, if_pos rfl, hv x (k₂ (hs₃ (hs₄ hx))) p ((le_max_left _ _).trans hp), freeMap_eq_endMap,
        hu x (k₂ (hs₃ (hs₄ hx))) _ e3]
      set q := endMap d.A (fun y => d.U (y.1, y.2.1)) (d.θ x) 0 p
      have e4 : stdEnd γ τ κ (d.c' τ x) (d.m' κ x) p = tShift (-d.σ x) (stdEnd γ τ κ (d.c x) (d.m x) (p + polL (d.A (d.θ x)))) := by
        refine Prod.ext ?_ (congrArg γ ?_)
        · simp only [stdEnd, tShift, FreeData.c', Prod.fst_add]; ring
        · simp only [FreeData.m', Prod.snd_add]; ring
      rw [e4]
      refine Prod.ext ?_ ?_
      · simp only [tShift, Prod.fst_add, Prod.fst_sub]; ring
      · simp only [tShift, Prod.snd_add, Prod.snd_sub]; abel
  exact ⟨O₄, hO₄, hx₄, hs₄.trans (hs₃.trans k₂), IsScSmooth.of_subset hd₄ (hs₄.trans hs₃) hc', IsScSmooth.of_subset hd₄ (hs₄.trans hs₃) hm', H, hH, fun x hx =>
    ⟨(hHv x hx).1, (hHv x hx).2.1, fun p hp => by rw [(hHv x hx).2.2 p hp, add_sub_cancel]⟩⟩

variable (N δ h0 hmono) in
/-- The space `H^{3,δ}(ℝ⁺ × S¹, ℝ × ℝᴺ)` at a positive end. -/
abbrev posSc : ScBanach := vecSc (Option (Fin N)) (scHalfPosOff 3 δ h0 hmono)

variable (N δ h0 hmono) in
/-- The space `H^{3,δ}(ℝ⁻ × S¹, ℝ × ℝᴺ)` at a negative end. -/
abbrev negSc : ScBanach := vecSc (Option (Fin N)) (scHalfNegOff 3 δ h0 hmono)

/-- The values on `[0,∞) × S¹`. -/
def halfP (h : (posSc N δ h0 hmono) 0) (p : HalfP) : Tgt N := ofCrd fun i => fnC (Ici 0) (modP δ h0 hmono) (two_le_three_add 0) (h i) p

/-- The values on `(-∞,0] × S¹`. -/
def halfN (h : (negSc N δ h0 hmono) 0) (p : HalfN) : Tgt N := ofCrd fun i => fnC (Iic 0) (modN δ h0 hmono) (two_le_three_add 0) (h i) p

/-- `h ↦ (h, 0)`. -/
def posOp : ScOperator (posSc N δ h0 hmono) (orbitSc N δ h0 hmono) := (swapSc N δ h0 hmono).comp (inlSc _ _)

/-- `h ↦ (0, h)`. -/
def negOp : ScOperator (negSc N δ h0 hmono) (orbitSc N δ h0 hmono) := (swapSc N δ h0 hmono).comp (inrSc _ _)

lemma valP_posOp (h : (posSc N δ h0 hmono) 0) (p : HalfP) : valP (posOp 0 h) p = halfP h p := rfl
lemma valN_negOp (h : (negSc N δ h0 hmono) 0) (p : HalfN) : valN (negOp 0 h) p = halfN h p := rfl

include hγ hper in
/-- **The transition at a positive free puncture** (12.1, Step 3).  Let the old map be `(τ s + c, γ(κ t + m)) + h`, `h ∈ H^{3,δ}(ℝ⁺ × S¹)`, with sc-smooth `c`, `m`, `h`,
let the new map `v` be `(-σ) ∗ (u ∘ φ⁻¹)` near the puncture, and let `v` be sc-smooth near `x₀` and all points `z ≠ 0` of the closed disk.  Then `v` is
`(τ s̃ + c', γ(κ t̃ + m')) + h'` on the disk, with sc-smooth `c' = c + τ Re A - σ`, `m' = m + κ Im A` and `h'` (`Re`, `Im` of `-A/2π`). -/
theorem exists_freeLift_pos (hδ : ∀ m, δ m < 2 * Real.pi) (hd : d.SmoothAt O x₀) {h : X 0 → (posSc N δ h0 hmono) 0} (hh : IsScSmooth O h)
    {u : X 0 → ℝ × ℝ → Tgt N} {v : X 0 → ℂ → Tgt N}
    (hu : ∀ x ∈ O, ∀ q : ℝ × ℝ, 0 ≤ q.1 → u x q = stdEnd γ τ κ (d.c x) (d.m x) q + halfP (h x) (upP q)) (T₀ : ℝ)
    (hv : ∀ x ∈ O, d.IsNewMap T₀ x (u x) (v x)) (hs : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ScAt δ h0 hmono v x₀ z) :
    ∃ O₁ : Set (X 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧ IsScSmooth (F := ScBanach.const ℝ) O₁ (d.c' τ) ∧ IsScSmooth (F := ScBanach.const ℝ) O₁ (d.m' κ) ∧
      ∃ h' : X 0 → (posSc N δ h0 hmono) 0, IsScSmooth O₁ h' ∧ ∀ x ∈ O₁, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
        v x (expPolar p) = stdEnd γ τ κ (d.c' τ x) (d.m' κ x) p + halfP (h' x) (upP p) := by
  have hdO := isScDomain_open (X := X) hd.isOpen
  have hh' : IsScSmooth O fun x => posOp 0 (h x) := IsScSmooth.comp hdO (isScDomain_univ _) (posOp.isScSmooth (isScDomain_univ _)) hh (mapsTo_univ _ _)
  obtain ⟨O₁, hO₁, hx₁, hs₁, hc', hm', H, hH, hHv⟩ := exists_freeFamily hγ hper τ κ hδ hd (isScCyl_cylX hdO hh') (fun x _ => continuous_cylX _)
    (fun x _ => cylX_per _) (u := u) (v := v) (fun x hx q hq => by rw [hu x hx q (by linarith), cylX_eq _ hq, valP_posOp]) T₀ hv hs
  have hd₁ := isScDomain_open (X := X) hO₁
  obtain ⟨g, hg, hgv⟩ := exists_sc_of_cyl hd₁ hH hH (fun x hx => (hHv x hx).1) (fun x hx => (hHv x hx).1) (fun x hx => (hHv x hx).2.1) (fun x hx => (hHv x hx).2.1)
  refine ⟨O₁, hO₁, hx₁, hs₁, hc', hm', fun x => ((fstSc _ _).comp (unswapSc N δ h0 hmono)) 0 (g x), IsScSmooth.comp hd₁ (isScDomain_univ _)
    (((fstSc _ _).comp (unswapSc N δ h0 hmono)).isScSmooth (isScDomain_univ _)) hg (mapsTo_univ _ _), fun x hx p hp => ?_⟩
  rw [(hHv x hx).2.2 p hp]
  refine congrArg (_ + ·) ?_
  have h1 := (hgv x hx).1 (clampP p.1) p.2
  rw [show ((clampP p.1 : Ici (0 : ℝ)) : ℝ) = p.1 from max_eq_left hp] at h1
  exact h1.symm

include hγ hper in
/-- **The transition at a negative free puncture** (12.1, Step 3), in the coordinates `(s, t) = (-s', -t')`: the old map is `(τ s + c, γ(κ t + m)) + h`,
`h ∈ H^{3,δ}(ℝ⁻ × S¹)`, `τ = -T`, `κ = -k`. -/
theorem exists_freeLift_neg (hδ : ∀ m, δ m < 2 * Real.pi) (hd : d.SmoothAt O x₀) {h : X 0 → (negSc N δ h0 hmono) 0} (hh : IsScSmooth O h)
    {u : X 0 → ℝ × ℝ → Tgt N} {v : X 0 → ℂ → Tgt N}
    (hu : ∀ x ∈ O, ∀ q : ℝ × ℝ, 0 ≤ q.1 → u x q = stdEnd γ τ κ (d.c x) (d.m x) q + halfN (h x) (dnP q)) (T₀ : ℝ)
    (hv : ∀ x ∈ O, d.IsNewMap T₀ x (u x) (v x)) (hs : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ScAt δ h0 hmono v x₀ z) :
    ∃ O₁ : Set (X 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧ IsScSmooth (F := ScBanach.const ℝ) O₁ (d.c' τ) ∧ IsScSmooth (F := ScBanach.const ℝ) O₁ (d.m' κ) ∧
      ∃ h' : X 0 → (negSc N δ h0 hmono) 0, IsScSmooth O₁ h' ∧ ∀ x ∈ O₁, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
        v x (expPolar p) = stdEnd γ τ κ (d.c' τ x) (d.m' κ x) p + halfN (h' x) (dnP p) := by
  have hdO := isScDomain_open (X := X) hd.isOpen
  have hh' : IsScSmooth O fun x => negOp 0 (h x) := IsScSmooth.comp hdO (isScDomain_univ _) (negOp.isScSmooth (isScDomain_univ _)) hh (mapsTo_univ _ _)
  obtain ⟨O₁, hO₁, hx₁, hs₁, hc', hm', H, hH, hHv⟩ := exists_freeFamily hγ hper τ κ hδ hd (isScCyl_cylY hdO hh') (fun x _ => continuous_cylY _)
    (fun x _ => cylY_per _) (u := u) (v := v) (fun x hx q hq => by rw [hu x hx q (by linarith), cylY_eq _ hq, valN_negOp]) T₀ hv hs
  have hd₁ := isScDomain_open (X := X) hO₁
  obtain ⟨g, hg, hgv⟩ := exists_sc_of_cyl hd₁ hH hH (fun x hx => (hHv x hx).1) (fun x hx => (hHv x hx).1) (fun x hx => (hHv x hx).2.1) (fun x hx => (hHv x hx).2.1)
  refine ⟨O₁, hO₁, hx₁, hs₁, hc', hm', fun x => ((sndSc _ _).comp (unswapSc N δ h0 hmono)) 0 (g x), IsScSmooth.comp hd₁ (isScDomain_univ _)
    (((sndSc _ _).comp (unswapSc N δ h0 hmono)).isScSmooth (isScDomain_univ _)) hg (mapsTo_univ _ _), fun x hx p hp => ?_⟩
  rw [(hHv x hx).2.2 p hp]
  refine congrArg (_ + ·) ?_
  have h1 := (hgv x hx).2 (clampN p.1) (-p.2)
  rw [show -((clampN p.1 : Iic (0 : ℝ)) : ℝ) = p.1 from (neg_neg _).trans (max_eq_left hp), neg_neg] at h1
  exact h1.symm

end Free

/-! ## 5. Maps on the cylinder in the coordinate of the disk, and an example -/

section Example

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **An sc-smooth family of functions on the cylinder is sc-smooth near every point `z₀ ≠ 0`** in the coordinate `z = e^{-2π(s + it)}`. -/
theorem scAt_of_isScCyl {F : X 0 → ℝ × ℝ → V} {O : Set (X 0)} (hO : IsOpen O) (hF : IsScCyl δ h0 hmono 3 O F) (cF : ∀ x ∈ O, Continuous (F x))
    (pF : ∀ x ∈ O, ∀ s t, F x (s, t + 1) = F x (s, t)) {x₀ : X 0} (hx₀ : x₀ ∈ O) {v : X 0 → ℂ → V} {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (hv : ∀ᶠ y : X 0 × ℂ in 𝓝 (x₀, z₀), ∀ p, expPolar p = y.2 → v y.1 y.2 = F y.1 p) : ScAt δ h0 hmono v x₀ z₀ := by
  obtain ⟨p₀, hp₀⟩ := General.exists_expPolar hz₀
  have hd := isScDomain_open (X := X) hO
  let g : ℂ → ℝ × ℝ := fun z => (p₀.1, 1 / 2) + polL (Complex.log (z / z₀))
  have hsl : ∀ᶠ z in 𝓝 z₀, z / z₀ ∈ Complex.slitPlane :=
    (continuousAt_id.div_const z₀).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [hz₀, Complex.one_mem_slitPlane]))
  have hg : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ g z := hsl.mono fun z hz => contDiffAt_const.add (polL.contDiff.contDiffAt.comp z
    (((Complex.contDiffAt_log hz).restrict_scalars ℝ).comp z (contDiffAt_id.div_const _)))
  have ge : ∀ {z}, z / z₀ ∈ Complex.slitPlane → expPolar (g z + (0, p₀.2 - 1 / 2)) = z := fun {z} hz => by
    have e : g z + (0, p₀.2 - 1 / 2) = p₀ + polL (Complex.log (z / z₀)) :=
      Prod.ext (by simp only [g, Prod.fst_add]; ring) (by simp only [g, Prod.snd_add]; ring)
    rw [e, expPolar_add_polL, Complex.exp_log (Complex.slitPlane_ne_zero hz), hp₀, mul_div_cancel₀ _ hz₀]
  have hinj : Function.Injective (fderiv ℝ g z₀) := by
    have h1 := hg.self_of_nhds.differentiableAt (by simp)
    have h2 : (fun z => expPolar (g z + (0, p₀.2 - 1 / 2))) =ᶠ[𝓝 z₀] id := hsl.mono fun z hz => ge hz
    have h3 : DifferentiableAt ℝ (fun p : ℝ × ℝ => expPolar (p + (0, p₀.2 - 1 / 2))) (g z₀) :=
      ((contDiff_expPolar.comp (contDiff_id.add contDiff_const)).differentiable (by simp)) _
    have h4 := (h3.hasFDerivAt.comp z₀ h1.hasFDerivAt).unique (h2.hasFDerivAt_iff.2 (hasFDerivAt_id z₀))
    exact Function.LeftInverse.injective (g := fderiv ℝ (fun p : ℝ × ℝ => expPolar (p + (0, p₀.2 - 1 / 2))) (g z₀)) fun v =>
      congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h4
  have hgz : g z₀ = (p₀.1, 1 / 2) := by simp only [g]; rw [div_self hz₀, Complex.log_one, map_zero, add_zero]
  have key := (hF.rotate hd pF (p₀.2 - 1 / 2)).scAt hO (fun x hx => ((cF x hx).comp (by fun_prop)).continuousOn) (P := ℝ) (θ := fun _ => 0)
    (isScSmooth_const_val hd (0 : ℝ)) hx₀ (g := fun w => g w.2) (z₀ := z₀) ((continuous_snd.tendsto ((0 : ℝ), z₀)).eventually hg |>.mono fun w hw =>
      ContDiffAt.comp (g := g) (f := Prod.snd) w hw contDiffAt_snd) (by rw [hgz]; exact ⟨mem_univ _, by norm_num, by norm_num⟩) hinj
  refine key.congr ?_
  filter_upwards [hv, (continuous_snd.tendsto (x₀, z₀)).eventually hsl] with y h1 h2
  rw [h1 _ (ge h2)]
  exact congrArg (F y.1) (Prod.ext (add_zero _).symm rfl)

/-- **Example** for the hypotheses of `exists_freeLift_pos` in which everything depends on the parameters: `X = ℝ² × H^{3,δ}(ℝ⁺ × S¹)` with `c`, `m`, `h` the
coordinates, `θ = c`, `σ = m`, `A(w) = -4π + i w`, `U(w, z) = w z`, near `x₀ = 0`. -/
theorem exists_free_example {N : ℕ} {γ : ℝ → RN N} (hγ : ContDiff ℝ ∞ γ) (hper : ∀ t, γ (t + 1) = γ t) (τ : ℝ) (κ : ℤ) :
    ∃ (d : FreeData ((ScBanach.const (ℝ × ℝ)).prod (posSc N δ h0 hmono)) ℝ) (O : Set (((ScBanach.const (ℝ × ℝ)).prod (posSc N δ h0 hmono)) 0))
      (u : ((ScBanach.const (ℝ × ℝ)).prod (posSc N δ h0 hmono)) 0 → ℝ × ℝ → Tgt N) (v : ((ScBanach.const (ℝ × ℝ)).prod (posSc N δ h0 hmono)) 0 → ℂ → Tgt N),
      d.SmoothAt O 0 ∧ IsScSmooth O (fun x : ((ScBanach.const (ℝ × ℝ)).prod (posSc N δ h0 hmono)) 0 => x.2) ∧
      (∀ x, d.c x = x.1.1 ∧ d.m x = x.1.2 ∧ d.σ x = x.1.2 ∧ d.θ x = x.1.1 ∧ ∀ z, d.U (d.θ x, z) = x.1.1 * z) ∧
      (∀ x ∈ O, ∀ q : ℝ × ℝ, 0 ≤ q.1 → u x q = stdEnd γ τ κ (d.c x) (d.m x) q + halfP x.2 (upP q)) ∧ (∀ x ∈ O, d.IsNewMap 0 x (u x) (v x)) ∧
      ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ScAt δ h0 hmono v 0 z := by
  set X₁ := (ScBanach.const (ℝ × ℝ)).prod (posSc N δ h0 hmono) with hX₁
  have hu := isScDomain_univ X₁
  have h1 : IsScSmooth (F := ScBanach.const (ℝ × ℝ)) univ fun q : X₁ 0 => q.1 := (fstSc _ _).isScSmooth hu
  have h2 : IsScSmooth univ fun q : X₁ 0 => q.2 := (sndSc _ _).isScSmooth hu
  have hc : ∀ {P' : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P'] {k : ℝ × ℝ → P'}, ContDiff ℝ ∞ k →
      IsScSmooth (F := ScBanach.const P') univ fun q : X₁ 0 => k q.1 := fun hk => isScSmooth_contDiff_comp hu h1 hk
  let A : ℝ → ℂ := fun w => (-(4 * Real.pi) : ℝ) + w * Complex.I
  let U : ℝ × ℂ → ℂ := fun y => y.1 * y.2
  have hA : ContDiff ℝ ∞ A := contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hU : ContDiff ℝ ∞ U := (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_snd
  let d : FreeData X₁ ℝ := ⟨fun q => q.1.1, fun q => q.1.2, fun q => q.1.1, fun q => q.1.2, A, U⟩
  let R : ℂ → ℝ × ℝ := fun z => polL (Complex.log z)
  have hR : ∀ z, z ≠ 0 → expPolar (R z) = z := fun z hz => by
    have := expPolar_add_polL 0 (Complex.log z)
    rw [zero_add, Complex.exp_log hz] at this
    exact this.trans (by simp [expPolar])
  have hR' : ∀ p, ∃ n : ℤ, R (expPolar p) = (p.1, p.2 + n) := fun p => by
    obtain ⟨n, hn⟩ := eq_add_int_of_expPolar_eq (hR _ (expPolar_ne_zero' p))
    exact ⟨n, hn⟩
  let u : X₁ 0 → ℝ × ℝ → Tgt N := fun x q => stdEnd γ τ κ x.1.1 x.1.2 q + halfP x.2 (upP q)
  have uper : ∀ x q (n : ℤ), u x (q.1, q.2 + n) = u x q := fun x q n => by
    have e1 : upP (q.1, q.2 + n) = upP q := Prod.ext rfl (by simp [upP])
    have e2 : stdEnd γ τ κ x.1.1 x.1.2 (q.1, q.2 + n) = stdEnd γ τ κ x.1.1 x.1.2 q := Prod.ext rfl (by
      simp only [stdEnd]
      rw [show (κ : ℝ) * (q.2 + n) + x.1.2 = κ * q.2 + x.1.2 + ((κ * n : ℤ) : ℝ) by push_cast; ring, periodic_int hper])
    simp only [u, e1, e2]
  let Ψ : ℝ × ℂ → ℂ := fun y => y.2 * Complex.exp (A y.1 + U y)
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_snd.mul (Complex.contDiff_exp.comp ((hA.comp contDiff_fst).add hU))
  let v : X₁ 0 → ℂ → Tgt N := fun x z => tShift (-x.1.2) (u x (R (Ψ (x.1.1, z))))
  refine ⟨d, univ, u, v, ⟨isOpen_univ, mem_univ _, hc contDiff_fst, hc contDiff_snd, hc contDiff_fst, hc contDiff_snd, Eventually.of_forall fun w => hA.contDiffAt,
    Eventually.of_forall fun w => hU.contDiffAt, Eventually.of_forall fun w => mul_zero _⟩, h2, fun x => ⟨rfl, rfl, rfl, rfl, fun z => rfl⟩, fun x _ q _ => rfl,
    fun x _ p _ => ?_, fun z hz hz1 => ?_⟩
  · have e1 : Ψ (x.1.1, expPolar p) = expPolar (freeMap A U x.1.1 p) := (expPolar_freeMap A U x.1.1 p).symm
    obtain ⟨n, hn⟩ := hR' (freeMap A U x.1.1 p)
    change tShift (-x.1.2) (u x (R (Ψ (x.1.1, expPolar p)))) = tShift (-x.1.2) (u x (freeMap A U x.1.1 p))
    rw [e1, hn, uper]
  · have e0 : ∀ z, Ψ (0, z) = z * Complex.exp (-(4 * Real.pi) : ℝ) := fun z => by simp [Ψ, A, U]
    have hz' : Ψ (0, z) ≠ 0 := by rw [e0]; exact mul_ne_zero hz (Complex.exp_ne_zero _)
    have hn : ‖Ψ (0, z)‖ < Real.exp (-2 * Real.pi * 1) := by
      rw [e0, norm_mul, Complex.norm_exp, Complex.ofReal_re]
      refine (mul_le_of_le_one_left (Real.exp_pos _).le hz1).trans_lt (Real.exp_lt_exp.2 ?_)
      nlinarith [Real.pi_pos]
    -- the old map
    have a1 : ScAt δ h0 hmono (fun x : X₁ 0 => fun z => halfP x.2 (upP (R z))) 0 (Ψ (0, z)) := by
      have hh' : IsScSmooth (univ : Set (X₁ 0)) fun x => posOp 0 x.2 :=
        IsScSmooth.comp hu (isScDomain_univ _) (posOp.isScSmooth (isScDomain_univ _)) h2 (mapsTo_univ _ _)
      refine scAt_of_isScCyl isOpen_univ (isScCyl_cylX hu hh') (fun x _ => continuous_cylX _) (fun x _ => cylX_per _) (mem_univ _) hz' ?_
      filter_upwards [(continuous_snd.norm.tendsto ((0 : X₁ 0), Ψ (0, z))).eventually (gt_mem_nhds hn)] with y hy p hp
      rw [← hp, General.norm_expPolar', Real.exp_lt_exp] at hy
      obtain ⟨n, hn⟩ := hR' p
      rw [cylX_eq _ (by nlinarith [Real.pi_pos] : 1 ≤ p.1), valP_posOp, ← hp, hn]
      exact congrArg (halfP y.1.2) (Prod.ext rfl (by simp [upP]))
    have a2 : ScAt δ h0 hmono (fun x : X₁ 0 => fun z => stdEnd γ τ κ x.1.1 x.1.2 (R z)) 0 (Ψ (0, z)) := by
      obtain ⟨p₀, hp₀⟩ := General.exists_expPolar hz'
      have hsl : ∀ᶠ w in 𝓝 (Ψ (0, z)), w / Ψ (0, z) ∈ Complex.slitPlane :=
        (continuousAt_id.div_const _).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [hz', Complex.one_mem_slitPlane]))
      let L : ℂ → ℝ × ℝ := fun w => p₀ + polL (Complex.log (w / Ψ (0, z)))
      have hL : ∀ᶠ w in 𝓝 (Ψ (0, z)), ContDiffAt ℝ ∞ L w := hsl.mono fun w hw => contDiffAt_const.add (polL.contDiff.contDiffAt.comp w
        (((Complex.contDiffAt_log hw).restrict_scalars ℝ).comp w (contDiffAt_id.div_const _)))
      have hS : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (ℝ × ℝ) => stdEnd γ τ κ q.1.1 q.1.2 q.2 :=
        ((contDiff_const.mul (by fun_prop)).add (by fun_prop)).prodMk (hγ.comp (by fun_prop))
      refine (scAt_const isOpen_univ (mem_univ (0 : X₁ 0)) h1 (Φ := fun y : (ℝ × ℝ) × ℂ => stdEnd γ τ κ y.1.1 y.1.2 (L y.2))
        ((continuous_snd.tendsto (((0 : X₁ 0).1 : ℝ × ℝ), Ψ (0, z))).eventually hL |>.mono fun y hy =>
          hS.contDiffAt.comp y (contDiffAt_fst.prodMk (ContDiffAt.comp (g := L) (f := Prod.snd) y hy contDiffAt_snd)))).congr ?_
      filter_upwards [(continuous_snd.tendsto ((0 : X₁ 0), Ψ (0, z))).eventually hsl,
        (continuous_snd.tendsto ((0 : X₁ 0), Ψ (0, z))).eventually (isOpen_ne.mem_nhds hz')] with y h3 h4
      have e : expPolar (L y.2) = y.2 := by
        rw [expPolar_add_polL, Complex.exp_log (Complex.slitPlane_ne_zero h3), hp₀, mul_div_cancel₀ _ hz']
      obtain ⟨n, hn⟩ := eq_add_int_of_expPolar_eq ((hR _ h4).trans e.symm)
      rw [hn]
      refine Prod.ext rfl ?_
      simp only [stdEnd]
      rw [show (κ : ℝ) * ((L y.2).2 + n) + y.1.1.2 = κ * (L y.2).2 + y.1.1.2 + ((κ * n : ℤ) : ℝ) by push_cast; ring, periodic_int hper]
    have a3 : ScAt δ h0 hmono (fun x : X₁ 0 => fun z => u x (R z)) 0 (Ψ (0, z)) :=
      (a2.prodMk a1).clm (ContinuousLinearMap.fst ℝ (Tgt N) (Tgt N) + ContinuousLinearMap.snd ℝ (Tgt N) (Tgt N))
    refine scAt_newMap a3 isOpen_univ (mem_univ _) (P := ℝ) (θ := fun x : X₁ 0 => x.1.1) (hc contDiff_fst) (σ := fun x : X₁ 0 => x.1.2) (hc contDiff_snd) (G := Ψ)
      (Eventually.of_forall fun y => hΨ.contDiffAt) rfl ?_
    have e1 : (fun w => Ψ ((0 : X₁ 0).1.1, w)) = fun w => w * Complex.exp (-(4 * Real.pi) : ℝ) := funext e0
    have e2 : HasDerivAt (fun w : ℂ => w * Complex.exp (-(4 * Real.pi) : ℝ)) (1 * Complex.exp (-(4 * Real.pi) : ℝ)) z :=
      (hasDerivAt_id z).mul_const _
    rw [e1, (e2.hasFDerivAt.restrictScalars ℝ).fderiv]
    intro a b hab
    simpa using hab

end Example

end SFT
