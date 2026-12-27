import SFT.Orientation.SurfaceCompare
import SFT.Orientation.FrameChart

/-!
# Other coordinates at the punctures, and the rotation of an asymptotic marker

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (the orientation depends on the asymptotic markers; the rotation of a marker at a bad orbit changes it); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.

`D = ∂̄ + A` is an operator on a surface, with frames at the punctures for holomorphic coordinates `φ_x`, and orientations `u_x` of the operators of the ends with the loops `S_x`.

* `PunctureFrames.chart`: the same frames for other coordinates `φ'_x`, which differ from `φ_x` by the angles `ϑ_x`. The loops are `S_x(t + ϑ_x)`, and `rotEnds` are the orientations `R_{ϑ_x} u_x`, `(R_ϑ u)(s, t) = u(s, t + ϑ)`.
* `IsSurfOr.chart_of_loc`: a criterion for the independence of the coordinates, by the exchange at each puncture.
* `cylE c ϑ`: `(E u)(s, t) = u(s + c, t + ϑ)`; `glue_cylE`: the translation in `s` acts trivially on orientations.
* `secs_rot`, `forms_rot`: the exchange at a puncture for the coordinate `e^{2π(c + iϑ)} φ` is the one for `φ`, conjugated by `E`.
* **`IsSurfOr.rot`**: the orientation of `D` for the coordinates `φ_x` and `u_x` is the one for the coordinates `e^{2π(c_x + iϑ_x)} φ_x` and `R_{ϑ_x} u_x`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev
open SFT.Fredholm (SmLoop)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame SFT.Glue

/-! ## 1. The rotation of the functions on the cylinder -/

section Cyl

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {d : ℝ} {hd : 0 ≤ d} {J₀ : ComplexStr V}

theorem val_rtE (hk : 2 ≤ k) (ϑ : ℝ) (u : Mdl.Sp V k hd) (p : ℝ × ℝ) : Mdl.val hk (rtE _ k hd ϑ u) p = Mdl.val hk u (p.1, p.2 + ϑ) := Mdl.ext_inner fun i => by
  rw [Mdl.inner_val, Mdl.inner_val, rtE_apply, evC, SFT.repC_shH', evC, sub_zero, AddCircle.coe_neg, sub_neg_eq_add, ← AddCircle.coe_add]

/-- **`(E u)(s, t) = u(s + c, t + ϑ)`.** -/
def cylE (k : ℕ) (hd : 0 ≤ d) (c ϑ : ℝ) : Mdl.Sp V k hd ≃L[ℝ] Mdl.Sp V k hd := (rtE _ k hd ϑ).trans (shN _ k hd (-c))

theorem val_cylE (hk : 2 ≤ k) (c ϑ : ℝ) (u : Mdl.Sp V k hd) (p : ℝ × ℝ) : Mdl.val hk (cylE k hd c ϑ u) p = Mdl.val hk u (p.1 + c, p.2 + ϑ) := by
  change Mdl.val hk (shN _ k hd (-c) (rtE _ k hd ϑ u)) p = _
  rw [val_shN, val_rtE, sub_neg_eq_add]

/-- The number `e^{2π(c + iϑ)}`. -/
def cylNum (c ϑ : ℝ) : ℂ := Complex.exp (2 * Real.pi * (c + ϑ * Complex.I))

lemma cylNum_ne (c ϑ : ℝ) : cylNum c ϑ ≠ 0 := Complex.exp_ne_zero _

/-- **The coordinate `e^{2π(c + iϑ)} φ`.** -/
def expChart {X : NodedSurface} (c ϑ : ℝ) (φ : OpenPartialHomeomorph X.S ℂ) : OpenPartialHomeomorph X.S ℂ := NodedSurface.mulChart (Units.mk0 (cylNum c ϑ) (cylNum_ne c ϑ)) φ

lemma expChart_apply {X : NodedSurface} (c ϑ : ℝ) (φ : OpenPartialHomeomorph X.S ℂ) (y : X.S) : expChart c ϑ φ y = cylNum c ϑ * φ y := rfl

lemma cylNum_mul (c ϑ : ℝ) (p : ℝ × ℝ) : cylNum c ϑ * expPolar p = expPolar (p.1 - c, p.2 - ϑ) := by
  rw [cylNum, expPolar, expPolar, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma cylNum_inv_mul (c ϑ : ℝ) (p : ℝ × ℝ) : (cylNum c ϑ)⁻¹ * expPolar p = expPolar (p.1 + c, p.2 + ϑ) := by
  rw [cylNum, ← Complex.exp_neg, expPolar, expPolar, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem pval_cylE (hk : 2 ≤ k) (c ϑ : ℝ) (u : Mdl.Sp V k hd) (z : ℂ) : Mdl.pval hk (cylE k hd c ϑ u) (cylNum c ϑ * z) = Mdl.pval hk u z := by
  by_cases hz : z = 0
  · rw [hz, mul_zero, Mdl.pval_zero, Mdl.pval_zero]
  · obtain ⟨p, rfl, -⟩ := exists_expPolar_eq hz
    rw [cylNum_mul, Mdl.pval_expPolar, Mdl.pval_expPolar, val_cylE]
    simp only [sub_add_cancel]

theorem rtE_jN (hk : 2 ≤ k) (ϑ : ℝ) (u : Mdl.Sp V k hd) : rtE _ k hd ϑ (jN J₀ k hd u) = jN J₀ k hd (rtE _ k hd ϑ u) := by
  rw [jN_eq_mapL hk, jN_eq_mapL hk]; exact rtE_mapL _ _ _

/-- The complex orientation for the loop `0` is invariant. -/
theorem glue_rtE_zeroOr (hk : 2 ≤ k) (z z' : CapGap J₀ (Mdl.zeroLoop V) d) (ϑ : ℝ) (h : Near (rtE _ (k + 1) z.pos.le ϑ) (rtE _ k z.pos.le ϑ) (capF z k) (capF z' k)) : glue h (zeroOr hk z) = zeroOr hk z' :=
  glue_complex h _ _ _ _ _ _ (fun v => rtE_jN (show 2 ≤ k + 1 by omega) ϑ v) fun v => rtE_jN hk ϑ v

lemma rotS_zero (ϑ : ℝ) : rotS (Mdl.zeroLoop V) ϑ = Mdl.zeroLoop V := rfl

/-- The operators for the loops `S` and `S(· + ϑ)`. -/
theorem near_rtE {S S' : SmLoop V} (a : CapGap J₀ S d) (b : CapGap J₀ S' d) (k : ℕ) {ϑ : ℝ} (e : S' = rotS S ϑ) : Near (rtE _ (k + 1) a.pos.le ϑ) (rtE _ k a.pos.le ϑ) (capF a k) (capF b k) := near_of_eq (capF_rotS a k b e)

/-- **A translation in `s`** takes the operator to itself, up to a compact operator. -/
theorem near_shN {S : SmLoop V} (a : CapGap J₀ S d) (k : ℕ) (c : ℝ) : Near (shN _ (k + 1) a.pos.le c) (shN _ k a.pos.le c) (capF a k) (capF a k) :=
  ((near_of_eq (capAt_shift a k c)).trans (near_refl (cpt_capAt a k c).symm)).congr (fun _ => rfl) fun _ => rfl

/-- It acts trivially on the orientations. -/
theorem glue_shN {S : SmLoop V} (a : CapGap J₀ S d) (k : ℕ) (c : ℝ) (r : Or (capF a k)) : glue (near_shN a k c) r = r := by
  have h1 := near_of_eq (capAt_shift a k c)
  have h2 := near_refl (cpt_capAt a k c).symm
  refine (glue_congr _ (h1.trans h2) (fun _ => rfl) (fun _ => rfl) r).trans ?_
  rw [← glue_glue h1 h2, glue_eq_conjOr h1 (capAt_shift a k c), shift_capF, glue_refl_eq_tr (cpt_capAt a k c).symm, tr_trans _ _ (Cpt.refl _), tr_self]

theorem near_cylE {S S' : SmLoop V} (a : CapGap J₀ S d) (b : CapGap J₀ S' d) (k : ℕ) (c : ℝ) {ϑ : ℝ} (e : S' = rotS S ϑ) : Near (cylE (k + 1) a.pos.le c ϑ) (cylE k a.pos.le c ϑ) (capF a k) (capF b k) := (near_rtE a b k e).trans (near_shN b k (-c))

/-- **On orientations the translation in `s` is trivial.** -/
theorem glue_cylE {S S' : SmLoop V} (a : CapGap J₀ S d) (b : CapGap J₀ S' d) (k : ℕ) (c : ℝ) {ϑ : ℝ} (e : S' = rotS S ϑ) (r : Or (capF a k)) : glue (near_cylE a b k c e) r = glue (near_rtE a b k e) r :=
  (glue_glue (near_rtE a b k e) (near_shN b k (-c)) (near_cylE a b k c e) r).symm.trans (glue_shN b k (-c) _)

theorem glue_cylE_zeroOr (hk : 2 ≤ k) (z z' : CapGap J₀ (Mdl.zeroLoop V) d) (c ϑ : ℝ) (h : Near (cylE (k + 1) z.pos.le c ϑ) (cylE k z.pos.le c ϑ) (capF z k) (capF z' k)) : glue h (zeroOr hk z) = zeroOr hk z' :=
  (glue_cylE z z' k c (rotS_zero (V := V) ϑ).symm (zeroOr hk z)).trans (glue_rtE_zeroOr hk z z' ϑ _)

end Cyl

/-! ## 2. The coordinate vector fields -/

section Chart

variable {X : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} {x y : X.S}

lemma isHolChart_expChart (hφ : X.IsHolChart φ x) (c ϑ : ℝ) : X.IsHolChart (expChart c ϑ φ) x := (hφ.mulChart _).1

/-- `σ'(s, t) = σ(s + c, t + ϑ)`. -/
lemma polar_expChart (c ϑ : ℝ) (p : ℝ × ℝ) : X.polar (expChart c ϑ φ) p = X.polar φ (p.1 + c, p.2 + ϑ) := by
  change φ.symm (((Units.mk0 (cylNum c ϑ) (cylNum_ne c ϑ))⁻¹ : ℂˣ) * expPolar p) = _
  rw [Units.val_inv_eq_inv_val]
  exact congrArg φ.symm (cylNum_inv_mul c ϑ p)

lemma target_expChart (c ϑ : ℝ) (p : ℝ × ℝ) : expPolar p ∈ (expChart c ϑ φ).target ↔ expPolar (p.1 + c, p.2 + ϑ) ∈ φ.target := by
  rw [← cylNum_inv_mul]
  change (((Units.mk0 (cylNum c ϑ) (cylNum_ne c ϑ))⁻¹ : ℂˣ) : ℂ) * expPolar p ∈ φ.target ↔ _
  rw [Units.val_inv_eq_inv_val]
  exact Iff.rfl

/-- The vector field `∂_s` is the same for the coordinate `e^{2π(c + iϑ)} φ`. -/
theorem ds_expChart (hφ : X.IsHolChart φ x) (hy : y ∈ φ.source) (c ϑ : ℝ) : X.ds (expChart c ϑ φ) y = X.ds φ y := by
  have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (expChart c ϑ φ) y ((ContinuousLinearMap.mul ℝ ℂ (cylNum c ϑ)).comp (X.dφ φ y)) :=
    (ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.mul ℝ ℂ (cylNum c ϑ))).hasMFDerivAt.comp y (hφ.hasMFDerivAt hy)
  have h2 : X.dφ (expChart c ϑ φ) y (X.ds φ y) = -2 * Real.pi * expChart c ϑ φ y := by
    refine (congrArg (fun T : E2 →L[ℝ] ℂ => T (X.ds φ y)) h1.mfderiv).trans ?_
    change cylNum c ϑ * X.dφ φ y (X.vec φ y (-2 * Real.pi * φ y)) = _
    rw [hφ.dφ_vec hy, expChart_apply]; ring
  have h3 := (isHolChart_expChart hφ c ϑ).vec_dφ (y := y) hy (X.ds φ y)
  rw [h2] at h3
  exact h3

/-- The coordinate `e^{2π(c + iϑ)} φ` differs from `φ` by the angle `ϑ`. -/
theorem angle_expChart (hφ : X.IsHolChart φ x) (c ϑ : ℝ) : Angle φ (expChart c ϑ φ) ϑ := by
  refine ⟨Real.exp (-2 * Real.pi * c), Real.exp_pos _, ?_⟩
  have h0 : (cylNum c ϑ)⁻¹ * 0 ∈ φ.target := by rw [mul_zero, ← hφ.2.1]; exact φ.map_source hφ.1
  have h1 : (fun w => φ ((expChart c ϑ φ).symm w)) =ᶠ[𝓝 0] fun w => (cylNum c ϑ)⁻¹ * w := by
    have h2 : ContinuousAt (fun w : ℂ => (cylNum c ϑ)⁻¹ * w) 0 := by fun_prop
    filter_upwards [h2.eventually (φ.open_target.mem_nhds h0)] with w hw
    change φ (φ.symm (((Units.mk0 (cylNum c ϑ) (cylNum_ne c ϑ))⁻¹ : ℂˣ) * w)) = _
    rw [Units.val_inv_eq_inv_val]
    exact φ.right_inv hw
  rw [h1.deriv_eq, deriv_const_mul_id', cylNum, ← Complex.exp_neg, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma rd_expChart {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (c ϑ : ℝ) (g : X.S → V) (p : ℝ × ℝ) : Frame.rd (expChart c ϑ φ) g p = Frame.rd φ g (p.1 + c, p.2 + ϑ) := by
  rw [Frame.rd, Frame.rd, polar_expChart]
  by_cases h : expPolar p ∈ (expChart c ϑ φ).target
  · rw [if_pos h, if_pos ((target_expChart c ϑ p).1 h)]
  · rw [if_neg h, if_neg fun h' => h ((target_expChart c ϑ p).2 h')]

lemma mem_cyl_expChart (c ϑ : ℝ) {C : Set X.S} {p : ℝ × ℝ} : p ∈ EndBundle.cyl X (expChart c ϑ φ) C ↔ (p.1 + c, p.2 + ϑ) ∈ EndBundle.cyl X φ C := by
  rw [mem_cyl, mem_cyl, target_expChart, polar_expChart]

end Chart

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {ℓ m : ℕ} {hB : B.IsMatched} {hℓ : 2 ≤ ℓ}

/-! ## 3. The exchange at one puncture -/

section One

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Φ : B.Frame V A} {hA : B.IsZeroOrder A} {hx : Φ.x ∈ W.pts} {hU : Φ.x ∈ Φ.U}

/-- The same frame for the coordinate `e^{2π(c + iϑ)} φ`. -/
abbrev rotFrame (Φ : B.Frame V A) (hA : B.IsZeroOrder A) (hx : Φ.x ∈ W.pts) (hU : Φ.x ∈ Φ.U) (c ϑ : ℝ) : B.Frame V A := chartFrame Φ hA hx hU (isHolChart_expChart Φ.hφ c ϑ) (angle_expChart Φ.hφ c ϑ)

variable {c ϑ : ℝ}

/-- The same cut-off functions, if their supports are small enough. -/
def cutRot (C : Φ.EndCut) (hC : ∀ p ∈ EndBundle.cyl X Φ.φ (tsupport C.χ.χ), 2 + c < p.1) (hA : B.IsZeroOrder A) (hx : Φ.x ∈ W.pts) (hU : Φ.x ∈ Φ.U) (ϑ : ℝ) : (rotFrame Φ hA hx hU c ϑ).EndCut :=
  ⟨⟨C.χ.χ, C.χ.smooth, fun _ hy => ⟨C.χ.supp hy, Φ.sub (C.χ.supp hy)⟩, C.χ.near⟩, C.c, C.smooth_c, C.near_c, C.sq, C.off, C.at_x, fun p hp => by have := hC _ ((mem_cyl_expChart c ϑ).1 hp); change 2 + c < p.1 + c at this; linarith⟩

variable {C : Φ.EndCut} {hC : ∀ p ∈ EndBundle.cyl X Φ.φ (tsupport C.χ.χ), 2 + c < p.1} (M : Φ.EndMaps C hB hℓ m) (M' : (rotFrame Φ hA hx hU c ϑ).EndMaps (cutRot C hC hA hx hU ϑ) hB hℓ m)

lemma cc_cutRot (p : ℝ × ℝ) : (cutRot C hC hA hx hU ϑ).cc p = C.cc (p.1 + c, p.2 + ϑ) := by
  by_cases hp : (p.1 + c, p.2 + ϑ) ∈ EndBundle.cyl X Φ.φ Φ.U
  · have h1 : p ∈ EndBundle.cyl X (rotFrame Φ hA hx hU c ϑ).φ (rotFrame Φ hA hx hU c ϑ).U := (mem_cyl_expChart c ϑ).2 ⟨hp.1, hp.2, Φ.sub hp.2⟩
    rw [C.cc_mem hp, (cutRot C hC hA hx hU ϑ).cc_mem h1]
    exact congrArg C.c (polar_expChart (φ := Φ.φ) c ϑ p)
  · have h1 : p ∉ EndBundle.cyl X (rotFrame Φ hA hx hU c ϑ).φ (tsupport (cutRot C hC hA hx hU ϑ).χ.χ) := fun h => hp (by
      have h2 := (mem_cyl_expChart c ϑ).1 h
      exact ⟨h2.1, C.χ.supp h2.2⟩)
    rw [(cutRot C hC hA hx hU ϑ).cc_notMem h1, C.cc_notMem fun h => hp ⟨h.1, C.χ.supp h.2⟩]

lemma push_rot (χ : X.S → ℝ) {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) (u : Mdl.Sp V k hd) (y : X.S) : (rotFrame Φ hA hx hU c ϑ).push χ hk (cylE k hd c ϑ u) y = Φ.push χ hk u y := by
  rw [push, push]
  change χ y • Φ.Λ y (Mdl.pval hk (cylE k hd c ϑ u) (cylNum c ϑ * Φ.φ y)) = _
  rw [pval_cylE]

/-- **The exchange for the rotated coordinate**, on the sections. -/
theorem secs_rot (v) : ((M.spliceS.equiv v).1, cylE (ℓ + m + 1) (W.w_pos m Φ.x).le c ϑ (M.spliceS.equiv v).2) = M'.spliceS.equiv (v.1, cylE (ℓ + m + 1) (W.w_pos m Φ.x).le c ϑ v.2) := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  obtain ⟨h, u⟩ := v
  refine Prod.ext (BunMap.sev_ext fun y hy => ?_) (Mdl.val_injective hk fun p => ?_)
  · change sev hB _ m y (M.cS h - M.eS u) = sev hB _ m y (M'.cS h - M'.eS (cylE _ _ c ϑ u))
    rw [map_sub, map_sub, M.cS_apply, M.eS_apply, M'.cS_apply, M'.eS_apply]
    exact congrArg (fun q => C.c y • sev hB _ m y h - q) (push_rot C.χ.χ hk u y).symm
  · change Mdl.val hk (cylE _ _ c ϑ (M.rS h + M.kS u)) p = Mdl.val hk (M'.rS h + M'.kS (cylE _ _ c ϑ u)) p
    have a1 : ∀ p, Mdl.val hk (M.rS h + M.kS u) p = Mdl.val hk (M.rS h) p + Mdl.val hk (M.kS u) p := fun p => map_add (Mdl.valL hk p) _ _
    have a2 : Mdl.val hk (M'.rS h + M'.kS (cylE _ (W.w_pos m Φ.x).le c ϑ u)) p = Mdl.val hk (M'.rS h) p + Mdl.val hk (M'.kS (cylE _ _ c ϑ u)) p := map_add (Mdl.valL hk p) _ _
    refine (val_cylE hk c ϑ _ p).trans ((a1 _).trans (Eq.trans (congrArg₂ (· + ·) ?_ ?_) a2.symm))
    · exact (M.rS_apply h _).trans ((rd_expChart (φ := Φ.φ) c ϑ _ p).symm.trans (M'.rS_apply h p).symm)
    · exact (M.kS_apply u _).trans ((congrArg₂ (· • ·) (cc_cutRot p).symm (val_cylE hk c ϑ u p).symm).trans (M'.kS_apply (cylE _ _ c ϑ u) p).symm)

/-- **The exchange for the rotated coordinate**, on the forms. -/
theorem forms_rot (v) : ((M.spliceF.equiv v).1, cylE (ℓ + m) (W.w_pos m Φ.x).le c ϑ (M.spliceF.equiv v).2) = M'.spliceF.equiv (v.1, cylE (ℓ + m) (W.w_pos m Φ.x).le c ϑ v.2) := by
  have hk : 2 ≤ ℓ + m := by omega
  obtain ⟨h, u⟩ := v
  refine Prod.ext (B.ev_inj fun y => ?_) (Mdl.val_injective hk fun p => ?_)
  · by_cases hy : y ∈ W.pts
    · exact (ev_of_pt hy).trans (ev_of_pt hy).symm
    change B.ev hℓ m y (M.cF h - M.eF u) = B.ev hℓ m y (M'.cF h - M'.eF (cylE _ _ c ϑ u))
    rw [map_sub, map_sub, M.cF_apply, M.eF_apply, M'.cF_apply, M'.eF_apply]
    refine congrArg (fun q => C.c y • B.ev hℓ m y h - q) ?_
    by_cases hs : y ∈ tsupport C.χ.χ
    · have c1 := M.eF_apply u y
      have c2 := M'.eF_apply (cylE _ _ c ϑ u) y
      refine c1.symm.trans (Eq.trans (Φ.form_ext (B.ev_mem_forms (M.eF u)).1 (B.ev_mem_forms (M'.eF (cylE _ _ c ϑ u))).1 (C.χ.supp hs) hy ?_) c2)
      · have b1 := (rotFrame Φ hA hx hU c ϑ).pushF_ds (cutRot C hC hA hx hU ϑ).χ hk (cylE _ (W.w_pos m Φ.x).le c ϑ u) (y := y) ⟨C.χ.supp hs, Φ.sub (C.χ.supp hs)⟩ hy
        rw [show X.ds (rotFrame Φ hA hx hU c ϑ).φ y = X.ds Φ.φ y from ds_expChart Φ.hφ (Φ.sub (C.χ.supp hs)) c ϑ] at b1
        rw [c1, c2, _root_.smul_apply, _root_.smul_apply, Φ.pushF_ds C.χ hk u (C.χ.supp hs) hy]
        exact (congrArg ((1 / 2 : ℝ) • ·) (push_rot C.χ.χ hk u y).symm).trans (congrArg ((1 / 2 : ℝ) • ·) b1.symm)
    · rw [Φ.pushF_off C.χ hk _ hs, (rotFrame Φ hA hx hU c ϑ).pushF_off (cutRot C hC hA hx hU ϑ).χ hk _ hs]
  · change Mdl.val hk (cylE _ _ c ϑ (M.rF h + M.kF u)) p = Mdl.val hk (M'.rF h + M'.kF (cylE _ _ c ϑ u)) p
    have a1 : ∀ p, Mdl.val hk (M.rF h + M.kF u) p = Mdl.val hk (M.rF h) p + Mdl.val hk (M.kF u) p := fun p => map_add (Mdl.valL hk p) _ _
    have a2 : Mdl.val hk (M'.rF h + M'.kF (cylE _ (W.w_pos m Φ.x).le c ϑ u)) p = Mdl.val hk (M'.rF h) p + Mdl.val hk (M'.kF (cylE _ _ c ϑ u)) p := map_add (Mdl.valL hk p) _ _
    refine (val_cylE hk c ϑ _ p).trans ((a1 _).trans (Eq.trans (congrArg₂ (· + ·) ?_ ?_) a2.symm))
    swap
    · exact (M.kF_apply u _).trans ((congrArg₂ (· • ·) (cc_cutRot p).symm (val_cylE hk c ϑ u p).symm).trans (M'.kF_apply (cylE _ _ c ϑ u) p).symm)
    refine (M.rF_apply h _).trans ((rd_expChart (φ := Φ.φ) c ϑ _ p).symm.trans (Eq.trans ?_ (M'.rF_apply h p).symm))
    by_cases hp : p ∈ EndBundle.cyl X (rotFrame Φ hA hx hU c ϑ).φ Φ.φ.source
    · rw [show Frame.rd (expChart c ϑ Φ.φ) _ p = _ from (rotFrame Φ hA hx hU c ϑ).rd_mem hp, (rotFrame Φ hA hx hU c ϑ).rd_mem hp, show X.ds (rotFrame Φ hA hx hU c ϑ).φ _ = _ from ds_expChart Φ.hφ hp.2 c ϑ]
      rfl
    · have h0 : ∀ (g : X.S → V), (∀ y ∉ Φ.φ.source, g y = 0) → Frame.rd (rotFrame Φ hA hx hU c ϑ).φ g p = 0 := fun g hg => (rotFrame Φ hA hx hU c ϑ).rd_notMem hg hp
      have h1 : ∀ y ∉ Φ.φ.source, C.χ.χ y = 0 := fun y hy => C.chi_zero fun h => hy (Φ.sub (C.χ.supp h))
      exact (h0 _ fun y hy => by rw [h1 y hy, mul_zero, zero_smul]).trans (h0 _ fun y hy => by rw [show (cutRot C hC hA hx hU ϑ).χ.χ y = 0 from h1 y hy, mul_zero, zero_smul]).symm

end One

/-! ## 4. All punctures -/

/-- Two terms with the same frame and the same loop at a puncture have the same limit. -/
theorem decaysAt_of_frames {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {A' : X.S → F →L[ℝ] E2 →L[ℝ] F} (Φ : B.Frame V A) (Φ' : B.Frame V A') (hφ : Φ'.φ = Φ.φ) (hx : Φ'.x = Φ.x) (hΛ : Φ'.Λ' = Φ.Λ')
    (hA : B.IsZeroOrder A) (hA' : B.IsZeroOrder A') (hU : Φ.x ∈ Φ.U) (hU' : Φ'.x ∈ Φ'.U) (hW : Φ.x ∈ W.pts) (hS : Φ'.loop = Φ.loop) : DecaysAt W ((BunMap.one hB).term A A') Φ.x :=
  BunMap.decaysAt_term (g := BunMap.one hB) Φ Φ' hφ hx hA hA' hU hU' hW (γ₀ := ContinuousLinearMap.id ℝ _) (fun k m => by
    obtain ⟨s, hs⟩ := Φ.exists_ge (Φ.isOpen.mem_nhds hU)
    refine (end_zero (W.w_pos m Φ.x).le).congr (s₁ := s) fun p hp => ?_
    obtain ⟨-, h2, h3⟩ := hs p hp
    ext v
    change _ = Φ'.Λ' _ (B.P _ (Φ.Λ _ v)) - v
    rw [hΛ, Φ.proj_frame h2 h3, Φ.inv _ h2 h3, sub_self]; rfl) fun t => by
      have h1 : Φ'.S t = Φ.S t := congrArg (fun S : SmLoop V => S.1 t) hS
      rw [h1]; rfl

section All

variable (𝓕 : B.PunctureFrames A) (hA : B.IsZeroOrder A) {φ' : W.Γ → OpenPartialHomeomorph X.S ℂ} (hφ' : ∀ x, X.IsHolChart (φ' x) (𝓕.Φ x).x) {ϑ : W.Γ → ℝ} (hϑ : ∀ x, Angle (𝓕.Φ x).φ (φ' x) (ϑ x))

/-- **The same frames for other coordinates.** -/
def chartFrames : B.PunctureFrames A := ⟨𝓕.V, fun x => chartFrame (𝓕.Φ x) hA (Or.inl (𝓕.mem_Γ x)) (𝓕.mem x) (hφ' x) (hϑ x), 𝓕.at_x, fun x => ⟨𝓕.mem x, (hφ' x).1⟩⟩

/-- **The orientations `R_{ϑ_x} u_x` of the ends.** -/
def rotEnds (u : EndOrs 𝓕 m ℓ) : EndOrs (chartFrames 𝓕 hA hφ' hϑ) m ℓ := fun x =>
  glue (near_rtE (capGap_frame (S := (𝓕.Φ x).loop) m (𝓕.Φ x).gap) (capGap_frame (S := ((chartFrames 𝓕 hA hφ' hϑ).Φ x).loop) m ((chartFrames 𝓕 hA hφ' hϑ).Φ x).gap) (ℓ + m) (ϑ := ϑ x) rfl) (u x)

variable [DecidableEq W.Γ] [Fintype W.Γ] {𝓕 hA hφ' hϑ} {hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U} {h : IsCxMatched B} {l : List W.Γ} {u : EndOrs 𝓕 m ℓ} {r : Or (crF m hB hℓ hA hE)}

lemma loop_fr (𝒞 : Cuts 𝓕 hB hℓ m) (𝒞' : Cuts (chartFrames 𝓕 hA hφ' hϑ) hB hℓ m) (s : Finset W.Γ) (x : W.Γ) : (𝒞'.fr s x).loop = rotS (𝒞.fr s x).loop (ϑ x) := by
  change (if x ∈ s then rotS (𝓕.Φ x).loop (ϑ x) else Mdl.zeroLoop (𝓕.V x)) = rotS (if x ∈ s then (𝓕.Φ x).loop else Mdl.zeroLoop (𝓕.V x)) (ϑ x)
  split_ifs <;> rfl

/-- The terms for the two systems of coordinates have the same limits. -/
theorem decays_chart (𝒞 : Cuts 𝓕 hB hℓ m) (𝒞' : Cuts (chartFrames 𝓕 hA hφ' hϑ) hB hℓ m) (s : Finset W.Γ) : Decays W ((BunMap.one hB).term (𝒞.term s) (𝒞'.term s)) :=
  BunMap.decays_of_punct (𝒞.isZeroOrder hA s) (𝒞'.isZeroOrder hA s) fun x hx => by
    have h1 := decaysAt_of_frames (hB := hB) (chartFrame (𝒞.fr s ⟨x, hx⟩) (𝒞.isZeroOrder hA s) (Or.inl (𝓕.mem_Γ ⟨x, hx⟩)) (𝓕.mem ⟨x, hx⟩) (hφ' ⟨x, hx⟩) (hϑ ⟨x, hx⟩)) (𝒞'.fr s ⟨x, hx⟩) rfl rfl rfl (𝒞.isZeroOrder hA s) (𝒞'.isZeroOrder hA s)
      ⟨𝓕.mem ⟨x, hx⟩, (hφ' ⟨x, hx⟩).1⟩ ⟨𝓕.mem ⟨x, hx⟩, (hφ' ⟨x, hx⟩).1⟩ (Or.inl (𝓕.mem_Γ ⟨x, hx⟩)) (loop_fr 𝒞 𝒞' s ⟨x, hx⟩)
    have h2 : (𝒞.fr s ⟨x, hx⟩).x = x := 𝓕.at_x ⟨x, hx⟩
    change DecaysAt W _ (𝒞.fr s ⟨x, hx⟩).x at h1
    rwa [h2] at h1

/-- **A criterion for other coordinates**: maps `b_x`, `b'_x` of the functions on the cylinders, which act on the orientations like `R_{ϑ_x}`, and for which the exchange at each puncture agrees on orientations with the one for the other coordinate. -/
theorem IsSurfOr.chart_of_loc {𝒞 : Cuts 𝓕 hB hℓ m} (𝒞' : Cuts (chartFrames 𝓕 hA hφ' hϑ) hB hℓ m)
    {b : ∀ x, Mdl.Sp (𝓕.V x) (ℓ + m + 1) (W.w_pos m (𝓕.Φ x).x).le ≃L[ℝ] Mdl.Sp (𝓕.V x) (ℓ + m + 1) (W.w_pos m (𝓕.Φ x).x).le} {b' : ∀ x, Mdl.Sp (𝓕.V x) (ℓ + m) (W.w_pos m (𝓕.Φ x).x).le ≃L[ℝ] Mdl.Sp (𝓕.V x) (ℓ + m) (W.w_pos m (𝓕.Φ x).x).le}
    (hU : ∀ x, Near (b x) (b' x) ((surfEx 𝒞 hA hE).U x) ((surfEx 𝒞' hA hE).U x)) (hZ : ∀ x, Near (b x) (b' x) ((surfEx 𝒞 hA hE).Z x) ((surfEx 𝒞' hA hE).Z x))
    (hu : ∀ x (r : Or ((surfEx 𝒞 hA hE).U x)), glue (hU x) r = glue (near_rtE (capGap_frame (S := (𝓕.Φ x).loop) m (𝓕.Φ x).gap) (capGap_frame (S := ((chartFrames 𝓕 hA hφ' hϑ).Φ x).loop) m ((chartFrames 𝓕 hA hφ' hϑ).Φ x).gap) (ℓ + m) (ϑ := ϑ x) rfl) r)
    (hz : ∀ x, glue (hZ x) (zeroOr (two_le hℓ m) (capGap_frame (S := Mdl.zeroLoop (𝓕.V x)) m (𝓕.adm_zero x))) = zeroOr (two_le hℓ m) (capGap_frame (S := Mdl.zeroLoop (𝓕.V x)) m ((chartFrames 𝓕 hA hφ' hϑ).adm_zero x)))
    (hloc : ∀ s s' x (hx : x ∉ s) (e : insert x s = s') (n₁ : Near ((𝒞.M x).spliceS.equiv.trans ((ContinuousLinearEquiv.refl ℝ _).prodCongr (b x))) ((𝒞.M x).spliceF.equiv.trans ((ContinuousLinearEquiv.refl ℝ _).prodCongr (b' x)))
        (prodOp ((surfEx 𝒞 hA hE).T s) ((surfEx 𝒞 hA hE).U x)) (prodOp ((surfEx 𝒞' hA hE).T s') ((surfEx 𝒞' hA hE).Z x)))
      (n₂ : Near (((ContinuousLinearEquiv.refl ℝ _).prodCongr (b x)).trans (𝒞'.M x).spliceS.equiv) (((ContinuousLinearEquiv.refl ℝ _).prodCongr (b' x)).trans (𝒞'.M x).spliceF.equiv)
        (prodOp ((surfEx 𝒞 hA hE).T s) ((surfEx 𝒞 hA hE).U x)) (prodOp ((surfEx 𝒞' hA hE).T s') ((surfEx 𝒞' hA hE).Z x))) (q), glue n₁ q = glue n₂ q)
    (hr : IsSurfOr 𝒞 h hA hE u l r) : IsSurfOr 𝒞' h hA hE (rotEnds 𝓕 hA hφ' hϑ u) l r := by
  have hT : ∀ s, Cpt ((surfEx 𝒞 hA hE).T s) ((surfEx 𝒞' hA hE).T s) := fun s => cpt_of_decays (𝒞.isZeroOrder hA s) (𝒞'.isZeroOrder hA s) (𝒞.hasFrame hE s) (𝒞'.hasFrame hE s) (decays_chart 𝒞 𝒞' s)
  have key := EndExchange.Glued.map (𝔬 := surfStart 𝒞 h hA hE u) (𝔬₁ := surfStart 𝒞' h hA hE (rotEnds 𝓕 hA hφ' hϑ u)) (b := b) (b' := b')
    (fun s => near_refl (hT s)) hU hZ ((glue_refl_eq_tr (hT ∅) _).trans (tr_surfCx h (𝒞.isZeroOrder hA ∅) (𝒞'.isZeroOrder hA ∅) (𝒞.hasFrame hE ∅) (𝒞'.hasFrame hE ∅) 𝒞.zeroEnds 𝒞'.zeroEnds (hT ∅))) (fun x => hu x (u x)) hz (fun s s' x hx e q => hloc s s' x hx e _ _ q) hr
  rw [glue_refl_eq_tr (hT Finset.univ), tr_trans _ _ ((cpt_univ 𝒞 hA hE).trans (hT Finset.univ))] at key
  exact key

end All

/-! ## 5. Multiples of the coordinates -/

section Rot

variable (𝓕 : B.PunctureFrames A) (hA : B.IsZeroOrder A) (c ϑ : W.Γ → ℝ)

/-- **The same frames for the coordinates `e^{2π(c_x + iϑ_x)} φ_x`.** -/
abbrev rotFrames : B.PunctureFrames A := chartFrames 𝓕 hA (fun x => isHolChart_expChart (𝓕.Φ x).hφ (c x) (ϑ x)) fun x => angle_expChart (𝓕.Φ x).hφ (c x) (ϑ x)

variable [DecidableEq W.Γ] [Fintype W.Γ] {𝓕 hA} {hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U} {h : IsCxMatched B} {l : List W.Γ} {u : EndOrs 𝓕 m ℓ} {r : Or (crF m hB hℓ hA hE)}

/-- The points near the puncture where `s` is large. -/
lemma exists_far {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A) (c : ℝ) : ∃ N ∈ 𝓝 Φ.x, ∀ C ⊆ N, ∀ p ∈ EndBundle.cyl X Φ.φ C, c < p.1 := by
  refine ⟨Φ.φ.source ∩ Φ.φ ⁻¹' ball 0 (Real.exp (-2 * Real.pi * c)), (Φ.φ.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨Φ.hφ.1, by rw [mem_preimage, Φ.hφ.2.1]; exact mem_ball_self (Real.exp_pos _)⟩, fun C hC p hp => ?_⟩
  have h1 := (hC hp.2).2
  rw [mem_preimage, NodedSurface.polar, Φ.φ.right_inv hp.1, mem_ball_zero_iff, GWMemoir.General.norm_expPolar', Real.exp_lt_exp] at h1
  have := Real.pi_pos
  nlinarith

/-- Cut-off functions for the two systems of coordinates for which the exchanges correspond to each other. -/
theorem exists_cuts_rot (𝒞' : Cuts (rotFrames 𝓕 hA c ϑ) hB hℓ m) : ∃ (𝒞₁ : Cuts 𝓕 hB hℓ m) (𝒞₂ : Cuts (rotFrames 𝓕 hA c ϑ) hB hℓ m),
    (∀ x v, (((𝒞₁.M x).spliceS.equiv v).1, cylE (ℓ + m + 1) (W.w_pos m (𝓕.Φ x).x).le (c x) (ϑ x) ((𝒞₁.M x).spliceS.equiv v).2) = (𝒞₂.M x).spliceS.equiv (v.1, cylE (ℓ + m + 1) (W.w_pos m (𝓕.Φ x).x).le (c x) (ϑ x) v.2)) ∧
      ∀ x v, (((𝒞₁.M x).spliceF.equiv v).1, cylE (ℓ + m) (W.w_pos m (𝓕.Φ x).x).le (c x) (ϑ x) ((𝒞₁.M x).spliceF.equiv v).2) = (𝒞₂.M x).spliceF.equiv (v.1, cylE (ℓ + m) (W.w_pos m (𝓕.Φ x).x).le (c x) (ϑ x) v.2) := by
  choose N hN hN' using fun x : W.Γ => exists_far (𝓕.Φ x) (2 + c x)
  obtain ⟨𝒞₁, h1⟩ := exists_cuts (hB := hB) (hℓ := hℓ) (m := m) (𝓕 := 𝓕) (N := N) fun x => by rw [← 𝓕.at_x]; exact hN x
  let C' : ∀ x, ((rotFrames 𝓕 hA c ϑ).Φ x).EndCut := fun x => cutRot (𝒞₁.C x) (hN' x _ (h1 x).2) hA (Or.inl (𝓕.mem_Γ x)) (𝓕.mem x) (ϑ x)
  exact ⟨𝒞₁, ⟨𝒞'.χ, 𝒞'.one, C', fun x => (((rotFrames 𝓕 hA c ϑ).Φ x).nonempty_endMaps (C' x) hB hℓ m ((rotFrames 𝓕 hA c ϑ).mem_Γ x) ((rotFrames 𝓕 hA c ϑ).mem x)).some, 𝒞₁.pos, 𝒞₁.disj⟩,
    fun x v => secs_rot (hC := hN' x _ (h1 x).2) (𝒞₁.M x) _ v, fun x v => forms_rot (hC := hN' x _ (h1 x).2) (𝒞₁.M x) _ v⟩

/-- **Multiples of the coordinates, and the rotation of the markers.** The orientation of `D` for the coordinates `φ_x` and the orientations `u_x` of the ends is the orientation for the coordinates `e^{2π(c_x + iϑ_x)} φ_x` and `R_{ϑ_x} u_x`. -/
theorem IsSurfOr.rot {𝒞 : Cuts 𝓕 hB hℓ m} (hr : IsSurfOr 𝒞 h hA hE u l r) (𝒞' : Cuts (rotFrames 𝓕 hA c ϑ) hB hℓ m) : IsSurfOr 𝒞' h hA hE (rotEnds 𝓕 hA _ _ u) l r := by
  obtain ⟨𝒞₁, 𝒞₂, h1, h2⟩ := exists_cuts_rot c ϑ 𝒞'
  have hU : ∀ x, Near (cylE (ℓ + m + 1) (W.w_pos m (𝓕.Φ x).x).le (c x) (ϑ x)) (cylE (ℓ + m) (W.w_pos m (𝓕.Φ x).x).le (c x) (ϑ x)) ((surfEx 𝒞₁ hA hE).U x) ((surfEx 𝒞₂ hA hE).U x) := fun x => near_cylE (capGap_frame (S := (𝓕.Φ x).loop) m (𝓕.Φ x).gap) (capGap_frame (S := ((rotFrames 𝓕 hA c ϑ).Φ x).loop) m ((rotFrames 𝓕 hA c ϑ).Φ x).gap) (ℓ + m) (c x) (ϑ := ϑ x) rfl
  have hZ : ∀ x, Near (cylE (ℓ + m + 1) (W.w_pos m (𝓕.Φ x).x).le (c x) (ϑ x)) (cylE (ℓ + m) (W.w_pos m (𝓕.Φ x).x).le (c x) (ϑ x)) ((surfEx 𝒞₁ hA hE).Z x) ((surfEx 𝒞₂ hA hE).Z x) := fun x =>
    near_cylE (capGap_frame (S := Mdl.zeroLoop (𝓕.V x)) m (𝓕.adm_zero x)) (capGap_frame (S := Mdl.zeroLoop (𝓕.V x)) m ((rotFrames 𝓕 hA c ϑ).adm_zero x)) (ℓ + m) (c x) (rotS_zero (V := 𝓕.V x) (ϑ x)).symm
  have k := (hr.cuts 𝒞₁).chart_of_loc 𝒞₂ hU hZ (fun x r => glue_cylE (capGap_frame (S := (𝓕.Φ x).loop) m (𝓕.Φ x).gap) (capGap_frame (S := ((rotFrames 𝓕 hA c ϑ).Φ x).loop) m ((rotFrames 𝓕 hA c ϑ).Φ x).gap) (ℓ + m) (c x) (ϑ := ϑ x) rfl r)
    (fun x => glue_cylE_zeroOr (two_le hℓ m) (capGap_frame (S := Mdl.zeroLoop (𝓕.V x)) m (𝓕.adm_zero x)) (capGap_frame (S := Mdl.zeroLoop (𝓕.V x)) m ((rotFrames 𝓕 hA c ϑ).adm_zero x)) (c x) (ϑ x) (hZ x))
    fun s s' x hx e n₁ n₂ q => glue_congr n₁ n₂ (fun v => h1 x v) (fun v => h2 x v) q
  exact k.cuts 𝒞'

end Rot

end SFT.Orientation
