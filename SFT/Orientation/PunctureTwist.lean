import SFT.Building.EndLocalization
import SFT.Building.FamilyPull

/-!
# Rotations of a surface near the punctures

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.2 and §1.8 (the asymptotic markers); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §13 and §18.3.

A map near `(a, u)` converges at the puncture `x` to the same periodic orbit, with another phase. A diffeomorphism `ρ_ϑ` of the surface which near `x` is the rotation `(s, t) ↦ (s, t + ϑ_x)` changes it into a map with the phase of `(a, u)`. The complex structure is changed off a neighbourhood of the punctures only.

* `discTwist θ`: the map `z ↦ e^{-2πi θ χ(z)} z` of the plane, `χ = 1` for `|z| ≤ 1/2` and `χ = 0` for `|z|² ≥ 1/2`.
* `TwistDisks`: coordinates at the punctures on disjoint discs.
* **`TwistDisks.ρ`**: the maps `ρ_ϑ`; `ρ_polar`: the rotation near the punctures; `contMDiff_ρ`: they are smooth in `(ϑ, y)`; `ρD`: they are diffeomorphisms, `ρ_ϑ⁻¹ = ρ_{-ϑ}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Orientation

/-! ## 1. The plane -/

/-- The cut-off function: `1` for `|z| ≤ 1/2`, `0` for `|z|² ≥ 1/2`. -/
def twistCutoff (z : ℂ) : ℝ := Real.smoothTransition (2 - 4 * ‖z‖ ^ 2)

lemma twistCutoff_one {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : twistCutoff z = 1 := Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg z])

lemma twistCutoff_zero {z : ℂ} (h : 1 / 2 ≤ ‖z‖ ^ 2) : twistCutoff z = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

lemma contDiff_twistCutoff : ContDiff ℝ ∞ twistCutoff := Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

/-- `z ↦ e^{-2πi θ χ(z)} z`. -/
def discTwist (θ : ℝ) (z : ℂ) : ℂ := Complex.exp ((-2 * Real.pi * (θ * twistCutoff z) : ℝ) * Complex.I) * z

lemma norm_discTwist (θ : ℝ) (z : ℂ) : ‖discTwist θ z‖ = ‖z‖ := by rw [discTwist, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma twistCutoff_discTwist (θ : ℝ) (z : ℂ) : twistCutoff (discTwist θ z) = twistCutoff z := by rw [twistCutoff, twistCutoff, norm_discTwist]

lemma discTwist_add (θ θ' : ℝ) (z : ℂ) : discTwist θ (discTwist θ' z) = discTwist (θ + θ') z := by
  rw [discTwist, twistCutoff_discTwist, discTwist, discTwist, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

lemma discTwist_zero (z : ℂ) : discTwist 0 z = z := by simp [discTwist]

lemma discTwist_at_zero (θ : ℝ) : discTwist θ 0 = 0 := by simp [discTwist]

lemma discTwist_off (θ : ℝ) {z : ℂ} (h : 1 / 2 ≤ ‖z‖ ^ 2) : discTwist θ z = z := by simp [discTwist, twistCutoff_zero h]

lemma contDiff_discTwist : ContDiff ℝ ∞ fun q : ℝ × ℂ => discTwist q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ => (-2 * Real.pi * (q.1 * twistCutoff q.2) : ℝ) := contDiff_const.mul (contDiff_fst.mul (contDiff_twistCutoff.comp contDiff_snd))
  exact (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const)).mul contDiff_snd

lemma discTwist_expPolar (θ : ℝ) {p : ℝ × ℝ} (hp : 1 ≤ p.1) : discTwist θ (expPolar p) = expPolar (p.1, p.2 + θ) := by
  have h : ‖expPolar p‖ ≤ 1 / 2 := by
    rw [GWMemoir.norm_expPolar]
    have h1 : Real.exp (-2 * Real.pi * p.1) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
    have h2 := Real.exp_one_gt_d9
    rw [Real.exp_neg] at h1
    exact h1.trans (by rw [one_div]; exact inv_anti₀ two_pos (by linarith))
  rw [discTwist, twistCutoff_one h, expPolar, expPolar, ← Complex.exp_add]
  congr 1; push_cast; ring

/-! ## 2. The surface -/

variable {X : NodedSurface} {W : EndSystem X}

/-- **Coordinates at the punctures on disjoint discs.** -/
structure TwistDisks (W : EndSystem X) where
  φ : W.Γ → OpenPartialHomeomorph X.S ℂ
  disk : ∀ x : W.Γ, W.IsDisk (φ x) x
  disj : ∀ x x' : W.Γ, ∀ y, y ∈ (φ x).source → ‖φ x y‖ < 1 → y ∈ (φ x').source → ‖φ x' y‖ < 1 → x = x'

namespace TwistDisks

variable (T : TwistDisks W)

/-- The open disc at `x`. -/
def D (x : W.Γ) : Set X.S := (T.φ x).source ∩ T.φ x ⁻¹' ball 0 1

theorem isOpen_D (x : W.Γ) : IsOpen (T.D x) := (T.φ x).isOpen_inter_preimage isOpen_ball

theorem mem_D {x : W.Γ} {y : X.S} : y ∈ T.D x ↔ y ∈ (T.φ x).source ∧ ‖T.φ x y‖ < 1 := by rw [D, mem_inter_iff, mem_preimage, mem_ball_zero_iff]

theorem unique {x x' : W.Γ} {y : X.S} (h : y ∈ T.D x) (h' : y ∈ T.D x') : x = x' := T.disj x x' y (T.mem_D.1 h).1 (T.mem_D.1 h).2 (T.mem_D.1 h').1 (T.mem_D.1 h').2

open Classical in
/-- **The map `ρ_ϑ`**: on the disc at `x` the map `discTwist (ϑ_x)`, the identity off the discs. -/
def ρ (ϑ : W.Γ → ℝ) (y : X.S) : X.S := if h : ∃ x, y ∈ T.D x then (T.φ h.choose).symm (discTwist (ϑ h.choose) (T.φ h.choose y)) else y

variable {T}

theorem ρ_disc (ϑ : W.Γ → ℝ) {x : W.Γ} {y : X.S} (h : y ∈ T.D x) : T.ρ ϑ y = (T.φ x).symm (discTwist (ϑ x) (T.φ x y)) := by
  have h' : ∃ x, y ∈ T.D x := ⟨x, h⟩
  have e : h'.choose = x := T.unique h'.choose_spec h
  rw [ρ, dif_pos h', e]

theorem ρ_off (ϑ : W.Γ → ℝ) {y : X.S} (h : ∀ x, y ∈ T.D x → 1 / 2 ≤ ‖T.φ x y‖ ^ 2) : T.ρ ϑ y = y := by
  by_cases h' : ∃ x, y ∈ T.D x
  · obtain ⟨x, hx⟩ := h'
    rw [ρ_disc ϑ hx, discTwist_off _ (h x hx), (T.φ x).left_inv (T.mem_D.1 hx).1]
  · exact dif_neg h'

theorem mem_target {x : W.Γ} {z : ℂ} (h : ‖z‖ < 1) : z ∈ (T.φ x).target := (T.disk x).target (mem_closedBall_zero_iff.2 h.le)

theorem symm_mem_D {x : W.Γ} {z : ℂ} (h : ‖z‖ < 1) : (T.φ x).symm z ∈ T.D x :=
  T.mem_D.2 ⟨(T.φ x).map_target (mem_target h), by rwa [(T.φ x).right_inv (mem_target h)]⟩

theorem ρ_mem_D (ϑ : W.Γ → ℝ) {x : W.Γ} {y : X.S} (h : y ∈ T.D x) : T.ρ ϑ y ∈ T.D x := by
  rw [ρ_disc ϑ h]; exact symm_mem_D (by rw [norm_discTwist]; exact (T.mem_D.1 h).2)

/-- `ρ_ϑ` in the coordinate `φ_x`. -/
theorem φ_ρ (ϑ : W.Γ → ℝ) {x : W.Γ} {y : X.S} (h : y ∈ T.D x) : T.φ x (T.ρ ϑ y) = discTwist (ϑ x) (T.φ x y) := by
  rw [ρ_disc ϑ h, (T.φ x).right_inv (mem_target (by rw [norm_discTwist]; exact (T.mem_D.1 h).2))]

theorem ρ_add (ϑ ϑ' : W.Γ → ℝ) (y : X.S) : T.ρ ϑ (T.ρ ϑ' y) = T.ρ (ϑ + ϑ') y := by
  by_cases h : ∃ x, y ∈ T.D x
  · obtain ⟨x, hx⟩ := h
    rw [ρ_disc ϑ (ρ_mem_D ϑ' hx), φ_ρ ϑ' hx, discTwist_add, ρ_disc _ hx]; rfl
  · have h0 : ∀ θ, T.ρ θ y = y := fun θ => dif_neg h
    rw [h0, h0, h0]

theorem ρ_zero (y : X.S) : T.ρ 0 y = y := by
  by_cases h : ∃ x, y ∈ T.D x
  · obtain ⟨x, hx⟩ := h
    rw [ρ_disc _ hx]
    exact (congrArg (T.φ x).symm (discTwist_zero _)).trans ((T.φ x).left_inv (T.mem_D.1 hx).1)
  · exact dif_neg h

theorem ρ_neg (ϑ : W.Γ → ℝ) (y : X.S) : T.ρ (-ϑ) (T.ρ ϑ y) = y := by rw [ρ_add, neg_add_cancel, ρ_zero]

theorem ρ_neg' (ϑ : W.Γ → ℝ) (y : X.S) : T.ρ ϑ (T.ρ (-ϑ) y) = y := by rw [ρ_add, add_neg_cancel, ρ_zero]

/-- **Near the puncture `x` the map `ρ_ϑ` is the rotation by `ϑ_x`.** -/
theorem ρ_polar (ϑ : W.Γ → ℝ) (x : W.Γ) {p : ℝ × ℝ} (hp : 1 ≤ p.1) : T.ρ ϑ (X.polar (T.φ x) p) = X.polar (T.φ x) (p.1, p.2 + ϑ x) := by
  have h0 : ‖expPolar p‖ < 1 := by rw [GWMemoir.norm_expPolar]; rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  have h : X.polar (T.φ x) p ∈ T.D x := symm_mem_D h0
  rw [ρ_disc ϑ h, (T.disk x).apply_polar (by linarith), discTwist_expPolar _ hp]; rfl

/-- The points of `W` are fixed. -/
theorem ρ_pts (ϑ : W.Γ → ℝ) {y : X.S} (hy : y ∈ W.pts) : T.ρ ϑ y = y := by
  by_cases h : ∃ x, y ∈ T.D x
  · obtain ⟨x, hx⟩ := h
    have e : y = x := (T.disk x).sep y hy (T.mem_D.1 hx).1 (T.mem_D.1 hx).2.le
    have h0 : T.φ x y = 0 := by rw [e]; exact (T.disk x).hol.2.1
    rw [ρ_disc ϑ hx, h0, discTwist_at_zero, ← h0, (T.φ x).left_inv (T.mem_D.1 hx).1]
  · exact dif_neg h

/-- Off the discs of radius `√(1/2)` the maps are the identity on an open set. -/
theorem exists_off {y : X.S} (hy : ∀ x, y ∉ T.D x) : ∃ U : Set X.S, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U, ∀ ϑ, T.ρ ϑ z = z := by
  have : Finite W.Γ := W.finite
  let C : W.Γ → Set X.S := fun x => (T.φ x).symm '' {z : ℂ | ‖z‖ ^ 2 ≤ 1 / 2}
  have h1 : ∀ {z : ℂ}, ‖z‖ ^ 2 ≤ 1 / 2 → ‖z‖ < 1 := fun {z} hz => by nlinarith [norm_nonneg z]
  have hC : ∀ x, IsClosed (C x) := fun x => by
    have h2 : IsCompact {z : ℂ | ‖z‖ ^ 2 ≤ 1 / 2} := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_le (by fun_prop) continuous_const) fun z hz => mem_closedBall_zero_iff.2 (h1 hz).le
    exact (h2.image_of_continuousOn ((T.φ x).continuousOn_symm.mono fun z hz => mem_target (h1 hz))).isClosed
  refine ⟨(⋃ x, C x)ᶜ, (isClosed_iUnion_of_finite hC).isOpen_compl, fun h => ?_, fun z hz ϑ => ρ_off ϑ fun x hx => ?_⟩
  · obtain ⟨x, z, hz, rfl⟩ := mem_iUnion.1 h
    exact hy x (symm_mem_D (h1 hz))
  · by_contra h
    exact hz (mem_iUnion.2 ⟨x, T.φ x z, (not_le.1 h).le, (T.φ x).left_inv (T.mem_D.1 hx).1⟩)

variable [Fintype W.Γ]

/-- **The maps `ρ_ϑ(y)` are smooth in `(ϑ, y)`.** -/
theorem contMDiff_ρ : ContMDiff (𝓘(ℝ, W.Γ → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ fun q : (W.Γ → ℝ) × X.S => T.ρ q.1 q.2 := fun q => by
  by_cases h : ∃ x, q.2 ∈ T.D x
  · obtain ⟨x, hx⟩ := h
    have hn : ∀ᶠ q' : (W.Γ → ℝ) × X.S in 𝓝 q, T.ρ q'.1 q'.2 = (T.φ x).symm (discTwist (q'.1 x) (T.φ x q'.2)) :=
      (continuousAt_snd.eventually ((T.isOpen_D x).mem_nhds hx)).mono fun q' hq' => ρ_disc _ hq'
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hn
    have a1 : ContMDiffAt (𝓘(ℝ, W.Γ → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun q : (W.Γ → ℝ) × X.S => T.φ x q.2) q := ContMDiffAt.comp (g := T.φ x) q ((T.disk x).hol.smooth _ (T.mem_D.1 hx).1) contMDiffAt_snd
    have a2 : ContMDiffAt (𝓘(ℝ, W.Γ → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) ∞ (fun q : (W.Γ → ℝ) × X.S => q.1 x) q :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, W.Γ → ℝ)) (g := fun ϑ : W.Γ → ℝ => ϑ x) q (contDiff_apply ℝ ℝ x).contMDiff.contMDiffAt contMDiffAt_fst
    have a3 : ContMDiffAt (𝓘(ℝ, W.Γ → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun q : (W.Γ → ℝ) × X.S => discTwist (q.1 x) (T.φ x q.2)) q :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℂ)) (g := fun q : ℝ × ℂ => discTwist q.1 q.2) (f := fun q : (W.Γ → ℝ) × X.S => (q.1 x, T.φ x q.2)) q contDiff_discTwist.contMDiff.contMDiffAt (a2.prodMk_space a1)
    exact ContMDiffAt.comp (g := (T.φ x).symm) (f := fun q : (W.Γ → ℝ) × X.S => discTwist (q.1 x) (T.φ x q.2)) q ((T.disk x).hol.smooth_symm _ (mem_target (by rw [norm_discTwist]; exact (T.mem_D.1 hx).2))) a3
  · obtain ⟨U, hU, hy, h1⟩ := exists_off (T := T) (not_exists.1 h)
    exact contMDiffAt_snd.congr_of_eventuallyEq ((continuousAt_snd.eventually (hU.mem_nhds hy)).mono fun q' hq' => h1 _ hq' _)

theorem contMDiff_ρ_right (ϑ : W.Γ → ℝ) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (T.ρ ϑ) := fun y =>
  ContMDiffAt.comp (I' := 𝓘(ℝ, W.Γ → ℝ).prod 𝓘(ℝ, E2)) (g := fun q : (W.Γ → ℝ) × X.S => T.ρ q.1 q.2) (f := fun y => (ϑ, y)) y (contMDiff_ρ _) (contMDiffAt_const.prodMk contMDiffAt_id)

variable (T) in
/-- **`ρ_ϑ` as a diffeomorphism.** -/
def ρD (ϑ : W.Γ → ℝ) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞ where
  toFun := T.ρ ϑ
  invFun := T.ρ (-ϑ)
  left_inv := ρ_neg ϑ
  right_inv := ρ_neg' ϑ
  contMDiff_toFun := contMDiff_ρ_right ϑ
  contMDiff_invFun := contMDiff_ρ_right (-ϑ)

@[simp] theorem ρD_apply (ϑ : W.Γ → ℝ) (y : X.S) : T.ρD ϑ y = T.ρ ϑ y := rfl

@[simp] theorem ρD_symm_apply (ϑ : W.Γ → ℝ) (y : X.S) : (T.ρD ϑ).symm y = T.ρ (-ϑ) y := rfl

end TwistDisks

end SFT.Orientation
