import SFT.Examples.PantsSolution
import SFT.Examples.MappingTorusIndex

/-!
# The curve in the mapping torus

A solution `ξ` of the equation of `PantsEnergy.lean` gives a map `(t, X_v + ξ)` of `ℂ ∖ {0, 1}` to the mapping torus of a hyperbolic matrix, the lift of which to `ℝ³` changes by an element of the group at the
rays `(-∞, 0)` and `(1, ∞)`. Together with `a = (1/2π) log |z (z - 1)|` it is holomorphic for the structure `J̃` of Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §3.1.

* `EigenBasis.lineP`: the points `W + r ∂_t + A e_U + B e_S`; `EigenBasis.proj_lineP`: the action of the group on them.
* `EigenBasis.PantsLift`: the data: the shift `θ`, the vector `v` with `(1, v) ~ (0, v)`, the section `ξ`.
* `PantsLift.uM`, `aM`: the map; **`PantsLift.exists_local_lift`**: near every point off the punctures there is a smooth lift.
* **`PantsLift.hol`**: the equation; **`PantsLift.pullOm_uM`**: `u*ω` is the area form of `PantsEnergy.lean`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff MatrixGroups
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open Pants hiding dt

open MappingTorus E3 QuotientMfd

namespace EigenBasis

variable {A : SL(2, ℤ)} (e : EigenBasis A)

/-! ## 1. Lines -/

/-- The point `W + r ∂_t + a e_U + b e_S`. -/
def lineP (W : E3) (r a b : ℝ) : E3 := W + r • dt + a • e.eU + b • e.eS

theorem t_lineP {W : E3} (hW : t W = 0) (r a b : ℝ) : t (e.lineP W r a b) = r := by
  change t W + r * t dt + a * t e.eU + b * t e.eS = r
  rw [hW, t_dt, e.t_eU, e.t_eS]; ring

/-- If the line through `W` closes after the time `N`, it closes after the time `N k`. -/
theorem proj_add_mul {W : E3} {N : ℤ} (h : proj (DeckGroup A) (W + (N : ℝ) • dt) = proj _ W) (k : ℤ) : proj (DeckGroup A) (W + ((N * k : ℤ) : ℝ) • dt) = proj _ W := by
  have h1 : ∀ s : ℝ, proj (DeckGroup A) (W + (s + N) • dt) = proj (DeckGroup A) (W + s • dt) := fun s => by
    rw [add_comm s, add_smul, ← add_assoc, ← fl_proj, h, fl_proj]
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [← ih, ← h1 (((N * (i : ℤ) : ℤ) : ℝ))]; congr 3; push_cast; ring
  | pred i ih => rw [← ih, ← h1 (((N * (-(i : ℤ) - 1) : ℤ) : ℝ))]; congr 3; push_cast; ring

/-- **The action of the group on the points near two lines** which are related by an element of the group. -/
theorem proj_lineP_of_smul {W W' : E3} {g : DeckGroup A} (hg : g • W = W' + (g.k : ℝ) • dt) (r a b : ℝ) :
    proj (DeckGroup A) (e.lineP W' (r + g.k) (Real.exp (g.k * e.μ) * a) (Real.exp (-(g.k * e.μ)) * b)) = proj _ (e.lineP W r a b) := by
  refine proj_eq_iff.2 ⟨g, ?_⟩
  have h2 : ∀ w, g • (W + w) = W' + (g.k : ℝ) • dt + mapL (A ^ g.k) w := fun w => by
    rw [← hg, DeckGroup.smul_def, DeckGroup.smul_def, map_add]; abel
  rw [lineP, lineP, add_assoc, add_assoc, h2, map_add, map_smul, mapL_dt, map_add, map_smul, map_smul, e.map_zpow_eU, e.map_zpow_eS, smul_smul, smul_smul, mul_comm a, mul_comm b, add_smul]
  abel

/-- An element of the group for a closed line. -/
theorem exists_smul_of_closed {W : E3} {k : ℤ} (h : proj (DeckGroup A) (W + (k : ℝ) • dt) = proj _ W) : ∃ g : DeckGroup A, g.k = k ∧ g • W = W + (g.k : ℝ) • dt := by
  obtain ⟨g, hg⟩ := proj_eq_iff.1 h
  have hk : g.k = k := by
    have h1 : t W + g.k = t W + k * t dt := congrArg t hg
    rw [t_dt, mul_one] at h1
    exact_mod_cast add_left_cancel h1
  exact ⟨g, hk, by rw [hk, hg]⟩

/-- The points near a closed line. -/
theorem proj_lineP {W : E3} {k : ℤ} (h : proj (DeckGroup A) (W + (k : ℝ) • dt) = proj _ W) (r a b : ℝ) :
    proj (DeckGroup A) (e.lineP W (r + k) (Real.exp (k * e.μ) * a) (Real.exp (-(k * e.μ)) * b)) = proj _ (e.lineP W r a b) := by
  obtain ⟨g, rfl, hg⟩ := exists_smul_of_closed h
  exact e.proj_lineP_of_smul hg r a b

/-! ## 2. The map -/

/-- **The data of the curve**: a vector `v` with `(1, v) ~ (0, v)`, a shift `θ`, and a solution of the equation for `(e^{-μθ} U(v), e^{μθ} S(v))`. -/
structure PantsLift where
  /-- the vector -/
  v : E3
  t_v : t v = 0
  closed : proj (DeckGroup A) (v + ((1 : ℤ) : ℝ) • dt) = proj _ v
  /-- the shift -/
  θ : ℝ
  /-- the section -/
  ξ : dom.S → ℂ
  sol : IsSol e.μ (Real.exp (-e.μ * θ) * e.U v) (Real.exp (e.μ * θ) * e.S v) ξ

namespace PantsLift

variable {e} (L : e.PantsLift)

/-- The coordinate `U` of the lift for the branch `τ` of `t`. -/
def cU (τ : ℂ → ℝ) (z : ℂ) : ℝ := e.U L.v * (Real.exp (e.μ * τ z) * nf e.μ z + bx z) + Real.exp (e.μ * (τ z + L.θ)) * (L.ξ (pt z)).re

/-- The coordinate `S` of the lift for the branch `τ` of `t`. -/
def cS (τ : ℂ → ℝ) (z : ℂ) : ℝ := e.S L.v * (Real.exp (-e.μ * τ z) * nf (-e.μ) z + bx z) + Real.exp (-e.μ * (τ z + L.θ)) * (L.ξ (pt z)).im

/-- The lift for the branch `τ`. -/
def lft (τ : ℂ → ℝ) (z : ℂ) : E3 := e.lineP 0 (τ z + L.θ) (L.cU τ z) (L.cS τ z)

/-- **The map to the mapping torus.** -/
def uM (y : dom.S) : MappingTorus A := proj (DeckGroup A) (L.lft tD (Zc y))

theorem proj_zero (k : ℤ) : proj (DeckGroup A) ((0 : E3) + (k : ℝ) • dt) = proj _ 0 := by
  refine proj_eq_iff.2 ⟨⟨k, 0, 0⟩, ?_⟩
  rw [DeckGroup.smul_def, map_zero]
  refine ext' ?_ ?_ ?_
  · change 0 + (k : ℝ) = 0 + k * t dt; rw [t_dt]; ring
  · change 0 + ((0 : ℤ) : ℝ) = 0 + k * E3.x dt; rw [x_dt]; simp
  · change 0 + ((0 : ℤ) : ℝ) = 0 + k * E3.y dt; rw [y_dt]; simp

theorem proj_v (k : ℤ) : proj (DeckGroup A) (L.v + (k : ℝ) • dt) = proj _ L.v := by
  have := proj_add_mul L.closed k
  rwa [one_mul] at this

theorem lineP_v (r a b : ℝ) : e.lineP 0 r (e.U L.v + a) (e.S L.v + b) = e.lineP L.v r a b := by
  rw [lineP, lineP]
  conv_rhs => rw [e.eq_of_t_eq_zero L.t_v]
  rw [add_smul, add_smul]; abel

/-- **The lifts for the other branches** differ by elements of the group. -/
theorem exists_branch {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    ∃ τ : ℂ → ℝ, IsBranch τ z ∧ ∀ᶠ w in 𝓝 z, proj (DeckGroup A) (L.lft tD w) = proj _ (L.lft τ w) ∧ (db w = 0 ∨ τ w = tD w) := by
  have up01 : ∀ w, up w = 1 ∨ up w = 0 := fun w => by unfold up; split_ifs <;> simp
  by_cases hz : z ∈ slit
  · exact ⟨tD, isBranch_tD hz, Eventually.of_forall fun w => ⟨rfl, Or.inr rfl⟩⟩
  rw [mem_slit] at hz
  push Not at hz
  have hE : ∀ (m x y : ℝ), Real.exp (m * (x + y)) = Real.exp (y * m) * Real.exp (m * x) := fun m x y => by rw [← Real.exp_add]; congr 1; ring
  by_cases hr : z.re < 0
  · refine ⟨t0, isBranch_t0 hr, ?_⟩
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hr, db_zero (Or.inl (by linarith : z.re < 1 / 3))] with w hw hd
    refine ⟨?_, Or.inl hd⟩
    have hw' : w.re < 0 := hw
    obtain ⟨k, hk⟩ : ∃ k : ℤ, t0 w = tD w + k := by
      rcases up01 w with h | h
      · exact ⟨0, by rw [tD_eq_t0 hw, h]; simp⟩
      · exact ⟨1, by rw [tD_eq_t0 hw, h]; simp⟩
    have h2 := e.proj_lineP (W := 0) (proj_zero k) (tD w + L.θ) (L.cU tD w) (L.cS tD w)
    refine h2.symm.trans (congrArg _ ?_)
    rw [lft, hk]
    congr 1
    · ring
    · rw [cU, cU, hk, bx_zero (by linarith), hE _ (tD w) k, show tD w + k + L.θ = tD w + L.θ + k by ring, hE _ (tD w + L.θ) k]; ring
    · rw [cS, cS, hk, bx_zero (by linarith), hE _ (tD w) k, show tD w + k + L.θ = tD w + L.θ + k by ring, hE _ (tD w + L.θ) k, mul_neg]; ring
  · have hr' : 1 < z.re := by
      by_contra h3
      push Not at h3 hr
      have h4 : 0 < z.re := lt_of_le_of_ne hr fun h => h0 (Complex.ext h.symm hz.1)
      exact h1 (Complex.ext (le_antisymm h3 (hz.2 h4)) hz.1)
    refine ⟨t1, isBranch_t1 hr', ?_⟩
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hr', db_zero (Or.inr (by linarith : 2 / 3 < z.re))] with w hw hd
    refine ⟨?_, Or.inl hd⟩
    have hw' : 1 < w.re := hw
    obtain ⟨k, hk⟩ : ∃ k : ℤ, t1 w = tD w + k := by
      rcases up01 w with h | h
      · exact ⟨0, by rw [tD_eq_t1 hw, h]; simp⟩
      · exact ⟨-1, by rw [tD_eq_t1 hw, h]; simp⟩
    have hU : ∀ τ : ℂ → ℝ, L.cU τ w = e.U L.v + (e.U L.v * (Real.exp (e.μ * τ w) * nf e.μ w) + Real.exp (e.μ * (τ w + L.θ)) * (L.ξ (pt w)).re) := fun τ => by
      rw [cU, bx_one (by linarith)]; ring
    have hS : ∀ τ : ℂ → ℝ, L.cS τ w = e.S L.v + (e.S L.v * (Real.exp (-e.μ * τ w) * nf (-e.μ) w) + Real.exp (-e.μ * (τ w + L.θ)) * (L.ξ (pt w)).im) := fun τ => by
      rw [cS, bx_one (by linarith)]; ring
    rw [lft, lft, hU, hS, hU, hS, L.lineP_v, L.lineP_v]
    refine (e.proj_lineP (L.proj_v k) _ _ _).symm.trans (congrArg _ ?_)
    rw [hk]
    congr 1
    · ring
    · rw [hE _ (tD w) k, show tD w + k + L.θ = tD w + L.θ + k by ring, hE _ (tD w + L.θ) k]; ring
    · rw [hE _ (tD w) k, show tD w + k + L.θ = tD w + L.θ + k by ring, hE _ (tD w + L.θ) k, mul_neg]; ring

/-- `(dp + μ p dt + r · ff)` and the other form of the solution. -/
abbrev fα (z : ℂ) : ℂ →L[ℝ] ℝ := al e.μ (Real.exp (-e.μ * L.θ) * e.U L.v) (fun z => (L.ξ (pt z)).re) z
abbrev fγ (z : ℂ) : ℂ →L[ℝ] ℝ := al (-e.μ) (Real.exp (e.μ * L.θ) * e.S L.v) (fun z => (L.ξ (pt z)).im) z

/-- The derivative of the lift, for the value `T` of `t`. -/
def D (T : ℝ) (z : ℂ) : ℂ →L[ℝ] E3 := (Pants.dt z).smulRight MappingTorus.dt + (Real.exp (e.μ * T) • L.fα z).smulRight e.eU + (Real.exp (-e.μ * T) • L.fγ z).smulRight e.eS

theorem D_apply (T : ℝ) (z c : ℂ) : L.D T z c = e.lineP 0 (Pants.dt z c) (Real.exp (e.μ * T) * L.fα z c) (Real.exp (-e.μ * T) * L.fγ z c) := by
  rw [lineP, zero_add]; rfl

/-- **The derivative of the lift.** -/
theorem hasFDerivAt_lft {τ : ℂ → ℝ} {w : ℂ} (hτ : HasFDerivAt τ (Pants.dt w) w) (hdb : db w = 0 ∨ τ w = tD w) (hp : DifferentiableAt ℝ (fun z => L.ξ (pt z)) w) :
    HasFDerivAt (L.lft τ) (L.D (τ w + L.θ) w) w := by
  have hefdb : ∀ m : ℝ, Real.exp (m * τ w) • (ef m w • db w) = db w := fun m => by
    rcases hdb with h | h
    · rw [h, smul_zero, smul_zero]
    · rw [h, ef, smul_smul, ← Real.exp_add]; simp
  have key : ∀ (m a r : ℝ) (p : ℂ → ℝ), DifferentiableAt ℝ p w → r = Real.exp (-m * L.θ) * a →
      HasFDerivAt (fun z => a * (Real.exp (m * τ z) * nf m z + bx z) + Real.exp (m * (τ z + L.θ)) * p z) (Real.exp (m * (τ w + L.θ)) • al m r p w) w := fun m a r p hpd hr => by
    have h1 := (((hτ.const_mul m).exp.mul (hasFDerivAt_nf m w)).add (contDiff_bx.differentiable (by simp) w).hasFDerivAt).const_mul a
    have h2 := (((hτ.add_const L.θ).const_mul m).exp).mul hpd.hasFDerivAt
    refine (h1.add h2).congr_fderiv ?_
    ext v
    have h3 := congrArg (fun T : ℂ →L[ℝ] ℝ => T v) (hefdb m)
    have h4 : Real.exp (m * (τ w + L.θ)) * Real.exp (-m * L.θ) = Real.exp (m * τ w) := by rw [← Real.exp_add]; congr 1; ring
    simp only [db, al, _root_.add_apply, _root_.smul_apply, _root_.sub_apply, smul_eq_mul] at h3 ⊢
    rw [hr]
    linear_combination -a * h3 - a * ff m w v * h4
  have hre : DifferentiableAt ℝ (fun z => (L.ξ (pt z)).re) w := Complex.reCLM.differentiableAt.comp w hp
  have him : DifferentiableAt ℝ (fun z => (L.ξ (pt z)).im) w := Complex.imCLM.differentiableAt.comp w hp
  have a1 := key e.μ (e.U L.v) _ _ hre rfl
  have a2 := key (-e.μ) (e.S L.v) (Real.exp (e.μ * L.θ) * e.S L.v) _ him (by rw [neg_neg])
  exact (((hτ.add_const L.θ).smul_const MappingTorus.dt).const_add 0).add (a1.smul_const e.eU) |>.add (a2.smul_const e.eS)

theorem differentiableAt_ξ {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : DifferentiableAt ℝ (fun z => L.ξ (pt z)) z := (L.sol.contDiffAt h0 h1).differentiableAt (by simp)

/-- **Near every point off the punctures there is a smooth lift**, with the derivative `D`. -/
theorem exists_local_lift {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    ∃ (X : ℂ → E3), ContDiffAt ℝ ∞ X z ∧ HasFDerivAt X (L.D (t (X z)) z) z ∧ ∀ᶠ w in 𝓝 z, proj (DeckGroup A) (L.lft tD w) = proj _ (X w) := by
  obtain ⟨τ, hτ, h2⟩ := L.exists_branch h0 h1
  refine ⟨L.lft τ, ?_, ?_, h2.mono fun w hw => hw.1⟩
  · have hξ := L.sol.contDiffAt h0 h1
    have a1 : ContDiffAt ℝ ∞ (fun z => τ z + L.θ) z := hτ.1.add contDiffAt_const
    have k : ∀ (m a : ℝ) (p : ℂ → ℝ), ContDiffAt ℝ ∞ p z → ContDiffAt ℝ ∞ (fun z => a * (Real.exp (m * τ z) * nf m z + bx z) + Real.exp (m * (τ z + L.θ)) * p z) z := fun m a p hp =>
      (contDiffAt_const.mul (((Real.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul hτ.1)).mul (contDiff_nf m).contDiffAt).add contDiff_bx.contDiffAt)).add
        ((Real.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul a1)).mul hp)
    exact ((contDiffAt_const.add (a1.smul contDiffAt_const)).add ((k _ _ _ (Complex.reCLM.contDiff.contDiffAt.comp z hξ)).smul contDiffAt_const)).add ((k _ _ _ (Complex.imCLM.contDiff.contDiffAt.comp z hξ)).smul contDiffAt_const)
  · rw [lft, e.t_lineP rfl]
    exact L.hasFDerivAt_lft hτ.2.self_of_nhds h2.self_of_nhds.2 (L.differentiableAt_ξ h0 h1)

/-! ## 3. The map to the mapping torus -/

/-- `a = (1/2π) log |z (z - 1)|`. -/
def aM (y : dom.S) : ℝ := (Real.log ‖Zc y‖ + Real.log ‖Zc y - 1‖) / (2 * Real.pi)

theorem smooth_uM {y : dom.S} (hy : y ∉ punct) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ L.uM y := by
  obtain ⟨z, h0, h1, rfl⟩ := not_punct.1 hy
  obtain ⟨X, a1, -, a3⟩ := L.exists_local_lift h0 h1
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E3) ∞ (fun w => proj (DeckGroup A) (L.lft tD w)) z :=
    (contMDiff_proj.contMDiffAt.comp z a1.contMDiffAt).congr_of_eventuallyEq a3
  exact ContMDiffAt.comp (g := fun w => proj (DeckGroup A) (L.lft tD w)) (pt z) (by rw [Zc_pt]; exact h2) (hol_Zc.smooth _ (pt_mem z))

/-- **The derivative of `u`** in the frames of the mapping torus. -/
theorem mfderiv_uM {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : ∃ (X : E3) (g : DeckGroup A), lift (L.uM (pt z)) = g • X ∧
    ∀ v : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) L.uM (pt z) : E2 →L[ℝ] E3) v = mapL (A ^ g.k) (L.D (t X) z (dom.dφ Zc (pt z) v)) := by
  obtain ⟨X, -, a2, a3⟩ := L.exists_local_lift h0 h1
  obtain ⟨g, b1, b2⟩ := exists_hasMFDerivAt_proj (A := A) (X z)
  refine ⟨X z, g, ?_, fun v => ?_⟩
  · rw [uM, Zc_pt, a3.self_of_nhds, b1]
  · have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E3) (fun w => proj (DeckGroup A) (L.lft tD w)) z ((mapL (A ^ g.k)).comp (L.D (t (X z)) z)) :=
      (HasMFDerivAt.comp z b2 a2.hasMFDerivAt).congr_of_eventuallyEq a3
    have h3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) Zc (pt z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) Zc (pt z)) := ((hol_Zc.smooth _ (pt_mem z)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 := HasMFDerivAt.comp (g := fun w => proj (DeckGroup A) (L.lft tD w)) (pt z) (by rw [Zc_pt]; exact h2) h3
    exact congrArg (fun T : E2 →L[ℝ] E3 => T v) h4.mfderiv

/-- The derivative of `a`. -/
theorem d_aM {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ aM (pt z) ∧ ∀ v : E2, dom.d aM (pt z) v = (gz z * dom.dφ Zc (pt z) v).re := by
  have k1 : z - 1 ≠ 0 := sub_ne_zero.2 h1
  have key : ∀ (c : ℂ), z - c ≠ 0 → ContDiffAt ℝ ∞ (fun w : ℂ => Real.log ‖w - c‖) z ∧ HasFDerivAt (fun w : ℂ => Real.log ‖w - c‖) (Complex.reCLM ∘L ContinuousLinearMap.mul ℝ ℂ (z - c)⁻¹) z := fun c hc => by
    have s1 : ContDiffAt ℝ ∞ (fun w : ℂ => Real.log ‖w - c‖) z := (((contDiffAt_id.sub contDiffAt_const).norm ℝ hc).log (norm_ne_zero_iff.2 hc))
    refine ⟨s1, ?_⟩
    have h2 : ∀ v : ℂ, HasDerivAt (fun x : ℝ => Real.log ‖z + x * v - c‖) (((z - c)⁻¹ * v).re) 0 := fun v => by
      have h3 : HasDerivAt (fun x : ℝ => 1 + (x : ℂ) * ((z - c)⁻¹ * v)) ((z - c)⁻¹ * v) 0 := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const ((z - c)⁻¹ * v)).const_add 1
      have h4 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (HasDerivAt.clog_real h3 (by simp))
      have h5 : HasDerivAt (fun x : ℝ => Real.log ‖z - c‖ + (Complex.log (1 + (x : ℂ) * ((z - c)⁻¹ * v))).re) (((z - c)⁻¹ * v).re) 0 := by
        refine (HasDerivAt.const_add _ h4).congr_deriv ?_
        simp
      refine h5.congr_of_eventuallyEq ?_
      have h6 : ∀ᶠ x : ℝ in 𝓝 0, (1 : ℂ) + (x : ℂ) * ((z - c)⁻¹ * v) ≠ 0 := by
        have : ContinuousAt (fun x : ℝ => (1 : ℂ) + (x : ℂ) * ((z - c)⁻¹ * v)) 0 := by fun_prop
        exact this.eventually_ne (by simp)
      filter_upwards [h6] with x hx
      rw [Complex.log_re, ← Real.log_mul (norm_ne_zero_iff.2 hc) (norm_ne_zero_iff.2 hx), ← norm_mul]
      congr 2
      field_simp; ring
    refine (s1.differentiableAt (by simp)).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have h7 : HasDerivAt (fun x : ℝ => z + x * v) v 0 := by simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v).const_add z
    have h8 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using (s1.differentiableAt (by simp)).hasFDerivAt) h7
    exact h8.unique (h2 v)
  obtain ⟨p1, p2⟩ := key 0 (by simpa using h0)
  obtain ⟨q1, q2⟩ := key 1 k1
  simp only [sub_zero] at p1 p2
  have hG : ContDiffAt ℝ ∞ (fun w : ℂ => (Real.log ‖w‖ + Real.log ‖w - 1‖) / (2 * Real.pi)) z := (p1.add q1).div_const _
  have hG' := (p2.add q2).mul_const (2 * Real.pi)⁻¹
  refine ⟨ContMDiffAt.comp (g := fun w : ℂ => (Real.log ‖w‖ + Real.log ‖w - 1‖) / (2 * Real.pi)) (pt z) (by rw [Zc_pt]; exact hG.contMDiffAt) (hol_Zc.smooth _ (pt_mem z)), fun v => ?_⟩
  have h2 := (areaMD_comp_chart (X := Xs) (κ := Zc) (g := aM) (G := fun w : ℂ => (Real.log ‖w‖ + Real.log ‖w - 1‖) / (2 * Real.pi)) hol_Zc.holChart (pt_mem z)
    ((Zc_pt z).symm ▸ hG.differentiableAt (by simp)) (Eventually.of_forall fun y => rfl) v).trans
      (congrArg (fun u => fderiv ℝ (fun w : ℂ => (Real.log ‖w‖ + Real.log ‖w - 1‖) / (2 * Real.pi)) u (dom.dφ Zc (pt z) v)) (Zc_pt z))
  refine h2.trans ?_
  have h3 : HasFDerivAt (fun w : ℂ => (Real.log ‖w‖ + Real.log ‖w - 1‖) / (2 * Real.pi)) _ z := hG'
  rw [h3.fderiv, gz]
  generalize dom.dφ Zc (pt z) v = c
  change (2 * Real.pi)⁻¹ * ((z⁻¹ * c).re + ((z - 1)⁻¹ * c).re) = _
  rw [← Complex.add_re, ← add_mul, div_mul_eq_mul_div, show ((2 : ℂ) * Real.pi) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
  ring

/-! ## 4. The equation and the area -/

theorem JE_D (X : E3) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) (c : ℂ) :
    L.D (t X) z (Complex.I * c) = (gz z * c).re • MappingTorus.dt + e.JE X (L.D (t X) z c) := by
  obtain ⟨e1, e2⟩ := L.sol.eq z h0 h1
  have hc : ∀ T : ℂ →L[ℝ] ℝ, ∀ w : ℂ, T w = w.re * T 1 + w.im * T Complex.I := fun T w => by
    conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by apply Complex.ext <;> simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have e3 : L.fα z (Complex.I * c) = -L.fγ z c := by
    rw [hc (L.fα z) (Complex.I * c), hc (L.fγ z) c]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    linear_combination -c.im * e1 + c.re * e2
  have e4 : L.fγ z (Complex.I * c) = L.fα z c := by
    rw [hc (L.fγ z) (Complex.I * c), hc (L.fα z) c]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    linear_combination -c.re * e1 - c.im * e2
  have e5 : Pants.dt z (Complex.I * c) = (gz z * c).re := by rw [dt_apply, mul_left_comm]; simp
  have hU : e.U (L.D (t X) z c) = Real.exp (e.μ * t X) * L.fα z c := by
    rw [D_apply, lineP, zero_add, map_add, map_add, map_smul, map_smul, map_smul, U_eU, U_eS, show e.U MappingTorus.dt = 0 from e.U_bas]; simp
  have hS : e.S (L.D (t X) z c) = Real.exp (-e.μ * t X) * L.fγ z c := by
    rw [D_apply, lineP, zero_add, map_add, map_add, map_smul, map_smul, map_smul, S_eU, S_eS, show e.S MappingTorus.dt = 0 from e.S_bas]; simp
  have x1 : Real.exp (-(2 * e.μ * t X)) * Real.exp (e.μ * t X) = Real.exp (-e.μ * t X) := by rw [← Real.exp_add]; congr 1; ring
  have x2 : Real.exp (2 * e.μ * t X) * Real.exp (-e.μ * t X) = Real.exp (e.μ * t X) := by rw [← Real.exp_add]; congr 1; ring
  rw [JE_apply, hU, hS, ← mul_assoc, ← mul_assoc, x1, x2, D_apply, lineP, e3, e4, e5, mul_neg, neg_smul, zero_add]
  abel

/-- **The map is holomorphic.** -/
theorem hol {y : dom.S} (hy : y ∉ punct) (v : E2) : dom.tmap aM L.uM y (dom.j.J y v) = e.mappingTorusJ.Jtilde (L.uM y) (dom.tmap aM L.uM y v) := by
  obtain ⟨z, h0, h1, rfl⟩ := not_punct.1 hy
  obtain ⟨X, g, a1, a2⟩ := L.mfderiv_uM h0 h1
  have hj : dom.dφ Zc (pt z) (dom.j.J (pt z) v) = Complex.I * dom.dφ Zc (pt z) v := (hol_Zc.2.2 _ (pt_mem z)).2 v
  have ht : ∀ w : E2, dom.tmap aM L.uM (pt z) w = ((dom.d aM (pt z) w, mapL (A ^ g.k) (L.D (t X) z (dom.dφ Zc (pt z) w))) : ℝ × E3) := fun w => Prod.ext rfl (a2 w)
  have hlam : ∀ (q : MappingTorus A) (w : E3), (mappingTorusSH A).lam q ![w] = t w := fun q w => by rw [mappingTorusSH_lam, covec_apply]; rfl
  have hD : ∀ c, t (L.D (t X) z c) = Pants.dt z c := fun c => by rw [D_apply, e.t_lineP rfl]
  refine (ht _).trans (Eq.trans ?_ (congrArg (fun x : ℝ × E3 => e.mappingTorusJ.Jtilde (L.uM (pt z)) x) (ht v)).symm)
  beta_reduce
  rw [StableHamiltonian.CompatibleJ.Jtilde_apply, hlam, hj, mappingTorusSH_reeb, e.mappingTorusJ_J, a1, t_mapL, hD]
  refine Prod.ext ?_ ?_
  · change dom.d aM (pt z) _ = -Pants.dt z _
    rw [(d_aM h0 h1).2, hj, dt_apply, mul_left_comm]; simp
  · change mapL (A ^ g.k) _ = dom.d aM (pt z) v • bas 1 none + e.JE (g • X) (mapL (A ^ g.k) _)
    have h3 := e.isInvariantEnd_JE g X (L.D (t X) z (dom.dφ Zc (pt z) v))
    rw [DeckGroup.fderiv_smul] at h3
    rw [h3, L.JE_D X h0 h1, map_add, map_smul, mapL_dt, (d_aM h0 h1).2]

/-- **The form `u*ω`** is the area form of the solution. -/
theorem pullOm_uM {y : dom.S} (hy : y ∉ punct) : pullOm (mappingTorusSH A).om L.uM y = areaF e.μ (Real.exp (-e.μ * L.θ) * e.U L.v) (Real.exp (e.μ * L.θ) * e.S L.v) L.ξ y := by
  obtain ⟨z, h0, h1, rfl⟩ := not_punct.1 hy
  obtain ⟨X, g, a1, a2⟩ := L.mfderiv_uM h0 h1
  ext v w
  rw [L.sol.areaF_pt h0 h1]
  refine (congrArg₂ (fun a b : E3 => twoL E3 ((mappingTorusSH A).om (L.uM (pt z))) a b) (a2 v) (a2 w)).trans ?_
  beta_reduce
  rw [twoL_apply, mappingTorusSH_om, stdOm_mapL, e.stdOm_eq_US]
  change _ = wd (L.fα z) (L.fγ z) * ((dom.dφ Zc (pt z) v).re * (dom.dφ Zc (pt z) w).im - (dom.dφ Zc (pt z) w).re * (dom.dφ Zc (pt z) v).im)
  generalize dom.dφ Zc (pt z) v = c
  generalize dom.dφ Zc (pt z) w = c'
  have hU : ∀ c, e.U (L.D (t X) z c) = Real.exp (e.μ * t X) * L.fα z c := fun c => by
    rw [D_apply, lineP, zero_add, map_add, map_add, map_smul, map_smul, map_smul, U_eU, U_eS, show e.U MappingTorus.dt = 0 from e.U_bas]; simp
  have hS : ∀ c, e.S (L.D (t X) z c) = Real.exp (-e.μ * t X) * L.fγ z c := fun c => by
    rw [D_apply, lineP, zero_add, map_add, map_add, map_smul, map_smul, map_smul, S_eU, S_eS, show e.S MappingTorus.dt = 0 from e.S_bas]; simp
  have hc : ∀ T : ℂ →L[ℝ] ℝ, ∀ w : ℂ, T w = w.re * T 1 + w.im * T Complex.I := fun T w => by
    conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by apply Complex.ext <;> simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have x : Real.exp (e.μ * t X) * Real.exp (-e.μ * t X) = 1 := by rw [← Real.exp_add]; simp
  rw [hU, hU, hS, hS, hc (L.fα z) c, hc (L.fα z) c', hc (L.fγ z) c, hc (L.fγ z) c', wd]
  linear_combination ((L.fα z 1 * L.fγ z Complex.I - L.fα z Complex.I * L.fγ z 1) * (c.re * c'.im - c'.re * c.im)) * x

end PantsLift

end EigenBasis

end SFT
