import SFT.Building.NeckLimit

/-!
# An example for the coordinates on necks

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Sections 4.4 and 4.5.

The hypotheses of `exists_curve_charts` and `exists_point_charts` can be satisfied: `Z_n` is the Riemann sphere, `ρ_n = 1 / (n + 1)`, `h_n(z) = z + ρ_n z / |z|`, `f_{0,n} = h_n` and `f_{1,n} = ρ_n² / h_n`.  Both sides converge at the puncture to the circle `|w| = ρ_n`.

* **`exists_curve_example`**, **`exists_point_example`**.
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

/-! ## 1. The map `z + ρ z / |z|` -/

/-- `h_ρ(z) = z + ρ z / |z|`. -/
def rayPush (ρ : ℝ) (z : ℂ) : ℂ := z + ρ • (‖z‖⁻¹ • z)

theorem rayPush_zero : rayPush 0 = fun z => z := funext fun z => by rw [rayPush, zero_smul, add_zero]

theorem rayPush_eq {ρ : ℝ} {z : ℂ} (hz : z ≠ 0) : rayPush ρ z = ((‖z‖ + ρ) * ‖z‖⁻¹ : ℝ) • z := by
  have h := norm_ne_zero_iff.2 hz
  rw [rayPush, smul_smul, add_mul, mul_inv_cancel₀ h, add_smul, one_smul]

theorem norm_rayPush' {ρ : ℝ} {z : ℂ} (hz : z ≠ 0) (hρ : 0 ≤ ‖z‖ + ρ) : ‖rayPush ρ z‖ = ‖z‖ + ρ := by
  have h := norm_pos_iff.2 hz
  rw [rayPush_eq hz, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

theorem norm_rayPush {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ≠ 0) : ‖rayPush ρ z‖ = ‖z‖ + ρ := norm_rayPush' hz (by positivity)

theorem rayPush_ne {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ≠ 0) : rayPush ρ z ≠ 0 := norm_pos_iff.1 (by rw [norm_rayPush hρ hz]; have := norm_pos_iff.2 hz; linarith)

/-- `h_ρ` and `h_{-ρ}` are inverse to each other. -/
theorem rayPush_neg {ρ : ℝ} {z : ℂ} (hz : z ≠ 0) (hρ : 0 < ‖z‖ + ρ) : rayPush (-ρ) (rayPush ρ z) = z := by
  have h := norm_pos_iff.2 hz
  have h1 : ‖rayPush ρ z‖ = ‖z‖ + ρ := norm_rayPush' hz hρ.le
  rw [rayPush_eq (norm_pos_iff.1 (h1 ▸ hρ)), h1, rayPush_eq hz, smul_smul]
  have h2 : (‖z‖ + ρ + -ρ) * (‖z‖ + ρ)⁻¹ * ((‖z‖ + ρ) * ‖z‖⁻¹) = 1 := by
    rw [add_neg_cancel_right, mul_assoc, inv_mul_cancel_left₀ hρ.ne', mul_inv_cancel₀ h.ne']
  rw [h2, one_smul]

theorem rayPush_mul {ρ t : ℝ} (ht : 0 < t) (θ : Circle) : rayPush ρ ((t : ℂ) * θ) = ((t + ρ : ℝ) : ℂ) * θ := by
  have h : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [rayPush_eq (mul_ne_zero h (Circle.coe_ne_zero θ)), RawSides.norm_real_mul ht.le, Complex.real_smul]
  push_cast; field_simp

theorem contDiffAt_rayPush {p : ℝ × ℂ} (hp : p.2 ≠ 0) : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => rayPush p.1 p.2) p := by
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => ‖p.2‖⁻¹) p := (contDiffAt_snd.norm ℝ hp).inv (norm_ne_zero_iff.2 hp)
  exact contDiffAt_snd.add (contDiffAt_fst.smul (h1.smul contDiffAt_snd))

theorem contDiffAt_rayPush' (ρ : ℝ) {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (rayPush ρ) z :=
  ContDiffAt.comp (g := fun p : ℝ × ℂ => rayPush p.1 p.2) z (contDiffAt_rayPush (p := (ρ, z)) hz) (contDiffAt_const.prodMk contDiffAt_id)

/-- The differential is invertible. -/
theorem isInvertible_rayPush {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ≠ 0) : (fderiv ℝ (rayPush ρ) z).IsInvertible := by
  have h1 := ((contDiffAt_rayPush' ρ hz).differentiableAt (by simp)).hasFDerivAt
  have h2 := ((contDiffAt_rayPush' (-ρ) (rayPush_ne hρ hz)).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (fun w => w) ((fderiv ℝ (rayPush (-ρ)) (rayPush ρ z)).comp (fderiv ℝ (rayPush ρ) z)) z := by
    refine (h2.comp z h1).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact (rayPush_neg hw (by have := norm_pos_iff.2 hw; linarith)).symm
  have h4 := h3.unique (hasFDerivAt_id z)
  have hi : Injective (fderiv ℝ (rayPush ρ) z : ℂ →ₗ[ℝ] ℂ) := fun v w h => by
    have h5 := congrArg (fun T : ℂ →L[ℝ] ℂ => T v) h4
    have h6 := congrArg (fun T : ℂ →L[ℝ] ℂ => T w) h4
    have h : fderiv ℝ (rayPush ρ) z v = fderiv ℝ (rayPush ρ) z w := h
    change fderiv ℝ (rayPush (-ρ)) (rayPush ρ z) (fderiv ℝ (rayPush ρ) z v) = v at h5
    change fderiv ℝ (rayPush (-ρ)) (rayPush ρ z) (fderiv ℝ (rayPush ρ) z w) = w at h6
    rw [← h5, ← h6, h]
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hi).toContinuousLinearEquiv, ContinuousLinearMap.ext fun v => rfl⟩

/-- The structure `h_ρ^* i`. -/
def pushStr (ρ : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ := (fderiv ℝ (rayPush ρ) z).inverse.comp (mulIC.comp (fderiv ℝ (rayPush ρ) z))

theorem fderiv_pushStr {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ≠ 0) (v : ℂ) : fderiv ℝ (rayPush ρ) z (pushStr ρ z v) = Complex.I * fderiv ℝ (rayPush ρ) z v := by
  obtain ⟨e, he⟩ := isInvertible_rayPush hρ hz
  rw [pushStr, ← he, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply _

theorem pointJetConv_pushStr {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) {z : ℂ} (hz : z ≠ 0) : PointJetConv ⊤ atTop (fun n => pushStr (ρ n)) (fun _ => mulIC) z := by
  have hid : PointJetConv ⊤ atTop (fun (_ : ℕ) (z : ℂ) => z) (fun z => z) z := PointJetConv.const (Eventually.of_forall fun _ => contDiffAt_id)
  have hH : ∀ᶠ p in 𝓝 ((0 : ℝ), z), ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => rayPush p.1 p.2) p := by
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds (show ((0 : ℝ), z) ∈ Prod.snd ⁻¹' {w : ℂ | w ≠ 0} from hz)] with p hp using contDiffAt_rayPush hp
  have j1 : PointJetConv ⊤ atTop (fun n z => rayPush (ρ n) z) (fun z => rayPush 0 z) z :=
    PointJetConv.smooth_comp (g := fun z : ℂ => ((0 : ℝ), z)) hH ((PointJetConv.of_const hρ).prodMk hid)
  have j2 := j1.fderiv_top
  have j3 : PointJetConv ⊤ atTop (fun n z => (fderiv ℝ (rayPush (ρ n)) z).inverse) (fun z => (fderiv ℝ (rayPush 0) z).inverse) z := by
    refine PointJetConv.smooth_comp (g := fun z => fderiv ℝ (rayPush 0) z) ?_ j2
    filter_upwards [ContinuousLinearEquiv.isOpen.mem_nhds (isInvertible_rayPush le_rfl hz)] with T hT
    obtain ⟨e, rfl⟩ := hT
    exact contDiffAt_map_inverse e
  have j4 : PointJetConv ⊤ atTop (fun (_ : ℕ) (_ : ℂ) => mulIC) (fun _ => mulIC) z := PointJetConv.const (Eventually.of_forall fun _ => contDiffAt_const)
  refine (j3.clm_comp (j4.clm_comp j2)).congr (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun w => ?_)
  have h1 : fderiv ℝ (rayPush 0) w = ContinuousLinearMap.id ℝ ℂ := by rw [rayPush_zero]; exact fderiv_id
  change mulIC = (fderiv ℝ (rayPush 0) w).inverse.comp (mulIC.comp (fderiv ℝ (rayPush 0) w))
  rw [h1, ContinuousLinearMap.inverse_id]; rfl

/-! ## 2. The sides on the sphere -/

/-- The Riemann sphere. -/
abbrev riemS : NodalSurface 0 := p1jcSph jStd

section Side

variable {φ : OpenPartialHomeomorph S2 ℂ} (hφ : P1soHolChart riemS φ) (ht : φ.target = univ) {t : ℂ} (h0 : t ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ≠ 0)

include hφ ht h0 hρ hz

theorem hasMFDerivAt_side : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (fun z => φ.symm (t * rayPush ρ z)) z ∧
    ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => φ.symm (t * rayPush ρ z)) z : ℂ →L[ℝ] E2) v = P1soHolChart.Dsymm (X := riemS) φ (t * rayPush ρ z) (t * fderiv ℝ (rayPush ρ) z v) := by
  have a1 : ContDiffAt ℝ ∞ (fun z => t * rayPush ρ z) z := contDiffAt_const.mul (contDiffAt_rayPush' ρ hz)
  have a2 := hφ.smooth_symm (t * rayPush ρ z) (ht ▸ mem_univ _)
  refine ⟨ContMDiffAt.comp (g := φ.symm) z a2 a1.contMDiffAt, fun v => ?_⟩
  have a3 := mfderiv_comp (g := φ.symm) z (a2.mdifferentiableAt (by simp)) (a1.contMDiffAt.mdifferentiableAt (by simp))
  have a4 : HasFDerivAt (fun z => t * rayPush ρ z) (t • fderiv ℝ (rayPush ρ) z) z := ((contDiffAt_rayPush' ρ hz).differentiableAt (by simp)).hasFDerivAt.const_mul t
  refine (congrArg (fun T : ℂ →L[ℝ] E2 => T v) a3).trans ?_
  rw [mfderiv_eq_fderiv, a4.fderiv]; rfl

theorem injective_side : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => φ.symm (t * rayPush ρ z)) z) := fun v w h => by
  have a1 := (hasMFDerivAt_side hφ ht h0 hρ hz).2
  have a2 : P1soHolChart.Dsymm (X := riemS) φ (t * rayPush ρ z) (t * fderiv ℝ (rayPush ρ) z v) = P1soHolChart.Dsymm (X := riemS) φ (t * rayPush ρ z) (t * fderiv ℝ (rayPush ρ) z w) := (a1 v).symm.trans (h.trans (a1 w))
  have a3 := congrArg (riemS.areaMD φ (φ.symm (t * rayPush ρ z))) a2
  rw [hφ.D_Dsymm (ht ▸ mem_univ _), hφ.D_Dsymm (ht ▸ mem_univ _)] at a3
  obtain ⟨e, he⟩ := isInvertible_rayPush hρ hz
  rw [← he] at a3
  exact e.injective (mul_left_cancel₀ h0 a3)

theorem str_side (w : ℂ) : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => φ.symm (t * rayPush ρ z)) z : ℂ →L[ℝ] E2) (pushStr ρ z w) =
    riemS.j.J (φ.symm (t * rayPush ρ z)) ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => φ.symm (t * rayPush ρ z)) z : ℂ →L[ℝ] E2) w) := by
  have a1 := (hasMFDerivAt_side hφ ht h0 hρ hz).2
  refine (a1 _).trans (Eq.trans ?_ (congrArg (riemS.j.J (φ.symm (t * rayPush ρ z))) (a1 w)).symm)
  rw [fderiv_pushStr hρ hz, ← hφ.Dsymm_I (ht ▸ mem_univ _), mul_left_comm]

end Side

theorem nodalPts_riemS : nodalPts riemS = ∅ := eq_empty_of_forall_notMem fun x hx => by
  obtain ⟨_, h, -⟩ := hx
  exact h

/-- **Sides on the sphere** in coordinates `φ_e` with factors. -/
theorem sidesSeq_riemS {N : ℕ} {φ : Fin N → OpenPartialHomeomorph S2 ℂ} (hφ : ∀ e, P1soHolChart riemS (φ e)) (ht : ∀ e, (φ e).target = univ) {t : Fin N → ℕ → ℂ} (h0 : ∀ e n, t e n ≠ 0) {ρ : ℕ → ℝ} (hρ : ∀ n, 0 ≤ ρ n)
    (hρ0 : Tendsto ρ atTop (𝓝 0)) (hi : ∀ n e e' z z', z ≠ 0 → z' ≠ 0 → (φ e).symm (t e n * rayPush (ρ n) z) = (φ e').symm (t e' n * rayPush (ρ n) z') → e = e' ∧ z = z') :
    SidesSeq (fun _ => riemS) fun e n z => (φ e).symm (t e n * rayPush (ρ n) z) where
  smooth := Eventually.of_forall fun n e z hz _ => (hasMFDerivAt_side (hφ e) (ht e) (h0 e n) (hρ n) (norm_pos_iff.1 hz)).1
  dinj := Eventually.of_forall fun n e z hz _ => injective_side (hφ e) (ht e) (h0 e n) (hρ n) (norm_pos_iff.1 hz)
  inj := Eventually.of_forall fun n e e' z z' hz _ hz' _ h => hi n e e' z z' (norm_pos_iff.1 hz) (norm_pos_iff.1 hz') h
  nodal := Eventually.of_forall fun n e z _ _ => by rw [nodalPts_riemS]; exact notMem_empty _
  marked := Eventually.of_forall fun n e z i => i.elim0
  str e z₀ hz₀ _ := by
    refine ⟨fun n => pushStr (ρ n), ?_, pointJetConv_pushStr hρ0 (norm_pos_iff.1 hz₀)⟩
    filter_upwards [tendsto_snd.eventually (isOpen_ne.mem_nhds (norm_pos_iff.1 hz₀))] with p hp w
    exact str_side (hφ e) (ht e) (h0 e p.1) (hρ p.1) hp w

theorem hol_zetaS : P1soHolChart riemS zetaS := ⟨holChart_zetaS.smooth, holChart_zetaS.smooth_symm, holChart_zetaS.holo⟩

theorem hol_etaS : P1soHolChart riemS etaS := ⟨holChart_etaS.smooth, holChart_etaS.smooth_symm, holChart_etaS.holo⟩

theorem zetaS_symm_inj : Injective zetaS.symm := fun z w h => by rw [← zetaS_symm_apply z, h, zetaS_symm_apply]

theorem continuous_zetaS_symm : Continuous zetaS.symm := continuous_iff_continuousAt.2 fun _ => zetaS.continuousAt_symm (mem_univ _)

theorem isOpen_zetaS_image {O : Set ℂ} (hO : IsOpen O) : IsOpen (zetaS.symm '' O) := zetaS.symm.isOpen_image_of_subset_source hO (subset_univ _)

/-! ## 3. The examples -/

/-- **An example with one side.** -/
theorem exists_point_example : ∃ (Z : ℕ → NodalSurface 0) (f : ∀ n, ℂ → (Z n).S) (y : ∀ n, (Z n).S), SidesSeq (N := 1) Z (fun _ => f) ∧ (∀ n, Tendsto (f n) (𝓝[≠] 0) (𝓝 (y n))) ∧ (∀ n z, 0 < ‖z‖ → ‖z‖ < 16 → f n z ≠ y n) ∧
    ∀ n, IsOpen (insert (y n) (f n '' {z | 0 < ‖z‖ ∧ ‖z‖ < 1})) := by
  have h := sidesSeq_riemS (N := 1) (φ := fun _ => zetaS) (fun _ => hol_zetaS) (fun _ => zetaS_target) (t := fun _ _ => 1) (fun _ _ => one_ne_zero) (ρ := fun _ => 0) (fun _ => le_rfl) tendsto_const_nhds
    fun n e e' z z' _ _ h => ⟨Subsingleton.elim _ _, by have := zetaS_symm_inj h; simpa [rayPush_zero] using this⟩
  have e1 : (fun (_ : Fin 1) (_ : ℕ) (z : ℂ) => zetaS.symm (1 * rayPush 0 z)) = fun _ _ z => zetaS.symm z := by
    funext _ _ z; rw [rayPush_zero, one_mul]
  refine ⟨fun _ => riemS, fun _ => zetaS.symm, fun _ => zetaS.symm 0, ?_, fun _ => ?_, fun _ z hz _ h => ?_, fun _ => ?_⟩
  · have h2 : SidesSeq (fun _ => riemS) (fun (_ : Fin 1) (_ : ℕ) (z : ℂ) => zetaS.symm (1 * rayPush 0 z)) := h
    rw [e1] at h2; exact h2
  · exact (continuous_zetaS_symm.tendsto 0).mono_left nhdsWithin_le_nhds
  · exact norm_pos_iff.1 hz (zetaS_symm_inj h)
  · rw [← image_insert_eq]
    have e2 : insert (0 : ℂ) {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} = ball 0 1 := by
      ext z
      rw [mem_ball_zero_iff]
      constructor
      · rintro (rfl | hz)
        exacts [by rw [norm_zero]; exact one_pos, hz.2]
      · intro hz
        by_cases h : z = 0
        exacts [Or.inl h, Or.inr ⟨norm_pos_iff.2 h, hz⟩]
    rw [e2]; exact isOpen_zetaS_image isOpen_ball

/-- **An example with two sides.** -/
theorem exists_curve_example : ∃ (Z : ℕ → NodalSurface 0) (f : Fin 2 → ∀ n, ℂ → (Z n).S) (Γ : ∀ n, Circle → (Z n).S) (r : ℕ → Circle), SidesSeq Z f ∧ (∀ n, Continuous (Γ n) ∧ Injective (Γ n)) ∧ (∀ n, RayLim (f 0 n) (Γ n)) ∧
    (∀ n, RayLim (f 1 n) fun θ => Γ n (r n * θ⁻¹)) ∧ (∀ n e z θ, 0 < ‖z‖ → ‖z‖ < 16 → f e n z ≠ Γ n θ) ∧ ∀ n, IsOpen (range (Γ n) ∪ ⋃ e, f e n '' {z | 0 < ‖z‖ ∧ ‖z‖ < 1}) := by
  let ρ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hρ : ∀ n, 0 < ρ n := fun n => by positivity
  have hρc : ∀ n, (ρ n : ℂ) ≠ 0 := fun n => by exact_mod_cast (hρ n).ne'
  let φ : Fin 2 → OpenPartialHomeomorph S2 ℂ := ![zetaS, etaS]
  let t : Fin 2 → ℕ → ℂ := ![fun _ => 1, fun n => ((ρ n : ℂ) ^ 2)⁻¹]
  let f : Fin 2 → ℕ → ℂ → S2 := fun e n z => (φ e).symm (t e n * rayPush (ρ n) z)
  -- both sides in the coordinate `zetaS`
  have hf0 : ∀ n z, f 0 n z = zetaS.symm (rayPush (ρ n) z) := fun n z => congrArg zetaS.symm (one_mul _)
  have hf1 : ∀ n z, z ≠ 0 → f 1 n z = zetaS.symm ((ρ n : ℂ) ^ 2 / rayPush (ρ n) z) := fun n z hz => by
    have h1 := rayPush_ne (hρ n).le hz
    refine (etaS_symm_of_ne (mul_ne_zero (inv_ne_zero (pow_ne_zero 2 (hρc n))) h1)).trans (congrArg zetaS.symm ?_)
    rw [mul_inv, inv_inv]; rfl
  have n0 : ∀ n z, z ≠ 0 → ‖rayPush (ρ n) z‖ = ‖z‖ + ρ n := fun n z hz => norm_rayPush (hρ n).le hz
  have n1 : ∀ n z, z ≠ 0 → ‖(ρ n : ℂ) ^ 2 / rayPush (ρ n) z‖ = ρ n ^ 2 / (‖z‖ + ρ n) := fun n z hz => by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hρ n).le, n0 n z hz]
  have n1' : ∀ n z, z ≠ 0 → ‖(ρ n : ℂ) ^ 2 / rayPush (ρ n) z‖ < ρ n := fun n z hz => by
    have h1 := norm_pos_iff.2 hz
    have h2 := hρ n
    rw [n1 n z hz, div_lt_iff₀ (by linarith)]; nlinarith
  have hpi : ∀ n z z', z ≠ 0 → z' ≠ 0 → rayPush (ρ n) z = rayPush (ρ n) z' → z = z' := fun n z z' hz hz' h => by
    have a := hρ n
    rw [← rayPush_neg (ρ := ρ n) hz (by have := norm_pos_iff.2 hz; linarith), h, rayPush_neg hz' (by have := norm_pos_iff.2 hz'; linarith)]
  have hinj : ∀ n e e' z z', z ≠ 0 → z' ≠ 0 → f e n z = f e' n z' → e = e' ∧ z = z' := fun n e e' z z' hz hz' h => by
    have a := norm_pos_iff.2 hz
    have a' := norm_pos_iff.2 hz'
    fin_cases e <;> fin_cases e'
    · exact ⟨rfl, hpi n z z' hz hz' (zetaS_symm_inj ((hf0 n z).symm.trans (h.trans (hf0 n z'))))⟩
    · have h1 := congrArg norm (zetaS_symm_inj ((hf0 n z).symm.trans (h.trans (hf1 n z' hz'))))
      have h2 := n1' n z' hz'
      rw [← h1, n0 n z hz] at h2; linarith
    · have h1 := congrArg norm (zetaS_symm_inj ((hf1 n z hz).symm.trans (h.trans (hf0 n z'))))
      have h2 := n1' n z hz
      rw [h1, n0 n z' hz'] at h2; linarith
    · have h1 := zetaS_symm_inj ((hf1 n z hz).symm.trans (h.trans (hf1 n z' hz')))
      have h2 := rayPush_ne (hρ n).le hz
      have h3 := rayPush_ne (hρ n).le hz'
      refine ⟨rfl, hpi n z z' hz hz' ?_⟩
      have h4 : (ρ n : ℂ) ^ 2 * rayPush (ρ n) z' = (ρ n : ℂ) ^ 2 * rayPush (ρ n) z := (div_eq_div_iff h2 h3).1 h1
      exact (mul_left_cancel₀ (pow_ne_zero 2 (hρc n)) h4).symm
  let Γ : ℕ → Circle → S2 := fun n θ => zetaS.symm ((ρ n : ℂ) * θ)
  have hΓ : ∀ n (θ : Circle), ‖(ρ n : ℂ) * (θ : ℂ)‖ = ρ n := fun n θ => RawSides.norm_real_mul (hρ n).le θ
  have hs : SidesSeq (fun _ => riemS) f := sidesSeq_riemS (φ := φ) (t := t) (ρ := ρ) (fun e => by fin_cases e; exacts [hol_zetaS, hol_etaS]) (fun e => by fin_cases e; exacts [zetaS_target, etaS_target])
    (fun e n => by fin_cases e; exacts [one_ne_zero, inv_ne_zero (pow_ne_zero 2 (hρc n))]) (fun n => (hρ n).le) tendsto_one_div_add_atTop_nhds_zero_nat hinj
  refine ⟨fun _ => riemS, f, Γ, fun _ => 1, hs, fun n => ⟨?_, fun θ θ' h => ?_⟩, fun n θ => ?_, fun n θ => ?_, fun n e z θ hz _ h => ?_, fun n => ?_⟩
  · exact continuous_zetaS_symm.comp (continuous_const.mul continuous_subtype_val)
  · exact Circle.ext (mul_left_cancel₀ (hρc n) (zetaS_symm_inj h))
  · have a1 : Tendsto (fun p : ℝ × Circle => zetaS.symm (((p.1 + ρ n : ℝ) : ℂ) * p.2)) (𝓝[>] 0 ×ˢ 𝓝 θ) (𝓝 (Γ n θ)) := by
      have a2 : Continuous fun p : ℝ × Circle => zetaS.symm (((p.1 + ρ n : ℝ) : ℂ) * p.2) := continuous_zetaS_symm.comp ((Complex.continuous_ofReal.comp (continuous_fst.add continuous_const)).mul (continuous_subtype_val.comp continuous_snd))
      have a3 := a2.tendsto (0, θ)
      rw [nhds_prod_eq] at a3
      beta_reduce at a3
      rw [zero_add] at a3
      exact a3.mono_left (Filter.prod_mono nhdsWithin_le_nhds le_rfl)
    refine a1.congr' ?_
    filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with p hp
    exact (congrArg zetaS.symm (rayPush_mul hp p.2)).symm.trans (hf0 n _).symm
  · have a1 : Tendsto (fun p : ℝ × Circle => zetaS.symm ((ρ n : ℂ) ^ 2 / (((p.1 + ρ n : ℝ) : ℂ) * p.2))) (𝓝[>] 0 ×ˢ 𝓝 θ) (𝓝 (Γ n (1 * θ⁻¹))) := by
      have b1 : ((0 + ρ n : ℝ) : ℂ) * (θ : ℂ) ≠ 0 := mul_ne_zero (by rw [zero_add]; exact hρc n) (Circle.coe_ne_zero θ)
      have a2 : ContinuousAt (fun p : ℝ × Circle => zetaS.symm ((ρ n : ℂ) ^ 2 / (((p.1 + ρ n : ℝ) : ℂ) * p.2))) (0, θ) :=
        ContinuousAt.comp (g := zetaS.symm) continuous_zetaS_symm.continuousAt (continuousAt_const.div ((Complex.continuous_ofReal.comp (continuous_fst.add continuous_const)).mul (continuous_subtype_val.comp continuous_snd)).continuousAt b1)
      have a3 := a2.tendsto
      rw [nhds_prod_eq] at a3
      have a4 : (ρ n : ℂ) ^ 2 / (((0 + ρ n : ℝ) : ℂ) * (θ : ℂ)) = (ρ n : ℂ) * ((1 * θ⁻¹ : Circle) : ℂ) := by
        have b2 := hρc n
        have b3 := Circle.coe_ne_zero θ
        rw [one_mul, Circle.coe_inv, zero_add]; field_simp
      beta_reduce at a3
      rw [a4] at a3
      exact a3.mono_left (Filter.prod_mono nhdsWithin_le_nhds le_rfl)
    refine a1.congr' ?_
    filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with p hp
    have hp : 0 < p.1 := hp
    have b4 : (p.1 : ℂ) * (p.2 : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hp.ne') (Circle.coe_ne_zero _)
    rw [hf1 n _ b4, rayPush_mul hp p.2]
  · have hz0 := norm_pos_iff.1 hz
    fin_cases e
    · have h1 := congrArg norm (zetaS_symm_inj ((hf0 n z).symm.trans h))
      rw [n0 n z hz0, hΓ] at h1; linarith
    · have h1 := congrArg norm (zetaS_symm_inj ((hf1 n z hz0).symm.trans h))
      have h2 := n1' n z hz0
      rw [h1, hΓ] at h2; exact lt_irrefl _ h2
  · have a := hρ n
    have e2 : range (Γ n) ∪ ⋃ e, f e n '' {z | 0 < ‖z‖ ∧ ‖z‖ < 1} = zetaS.symm '' {w | ρ n ^ 2 / (1 + ρ n) < ‖w‖ ∧ ‖w‖ < 1 + ρ n} := by
      have b1 : ρ n ^ 2 / (1 + ρ n) < ρ n := by rw [div_lt_iff₀ (by linarith)]; nlinarith
      -- the inverse of `h_n`
      have b2 : ∀ w : ℂ, ρ n < ‖w‖ → ‖w‖ < 1 + ρ n → ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ < 1 ∧ rayPush (ρ n) z = w := fun w h1 h2 => by
        have hw0 : w ≠ 0 := norm_pos_iff.1 (a.trans h1)
        have h3 := rayPush_neg (ρ := -ρ n) hw0 (by linarith)
        rw [neg_neg] at h3
        have h4 : ‖rayPush (-ρ n) w‖ = ‖w‖ + -ρ n := norm_rayPush' hw0 (by linarith)
        exact ⟨_, norm_pos_iff.1 (by rw [h4]; linarith), by rw [h4]; linarith, h3⟩
      ext x
      constructor
      · rintro (⟨θ, rfl⟩ | hx)
        · exact ⟨_, ⟨by rw [hΓ]; exact b1, by rw [hΓ]; linarith⟩, rfl⟩
        · obtain ⟨e, z, ⟨hz, hz'⟩, rfl⟩ := mem_iUnion.1 hx
          have hz0 := norm_pos_iff.1 hz
          fin_cases e
          · exact ⟨_, ⟨by rw [n0 n z hz0]; linarith, by rw [n0 n z hz0]; linarith⟩, (hf0 n z).symm⟩
          · exact ⟨_, ⟨by rw [n1 n z hz0]; exact div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith), (n1' n z hz0).trans (by linarith)⟩, (hf1 n z hz0).symm⟩
      · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
        have hw0 : 0 < ‖w‖ := lt_trans (by positivity) hw
        have hwn := norm_pos_iff.1 hw0
        rcases lt_trichotomy ‖w‖ (ρ n) with c | c | c
        · have c1 : ‖(ρ n : ℂ) ^ 2 / w‖ = ρ n ^ 2 / ‖w‖ := by rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg a.le]
          obtain ⟨z, d1, d2, d3⟩ := b2 ((ρ n : ℂ) ^ 2 / w) (by rw [c1, lt_div_iff₀ hw0]; nlinarith) (by
            rw [c1, div_lt_iff₀ hw0]; rw [div_lt_iff₀ (by linarith)] at hw; linarith)
          refine Or.inr (mem_iUnion.2 ⟨1, z, ⟨norm_pos_iff.2 d1, d2⟩, ?_⟩)
          rw [hf1 n z d1, d3, div_div_cancel₀ (pow_ne_zero 2 (hρc n))]
        · refine Or.inl ⟨RawSides.cdir w, congrArg zetaS.symm ?_⟩
          rw [← c]; exact RawSides.cdir_mul hwn
        · obtain ⟨z, d1, d2, d3⟩ := b2 w c hw'
          exact Or.inr (mem_iUnion.2 ⟨0, z, ⟨norm_pos_iff.2 d1, d2⟩, by rw [hf0 n z, d3]⟩)
    have hO : IsOpen {w : ℂ | ρ n ^ 2 / (1 + ρ n) < ‖w‖ ∧ ‖w‖ < 1 + ρ n} := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    exact e2 ▸ isOpen_zetaS_image hO

end SFT
