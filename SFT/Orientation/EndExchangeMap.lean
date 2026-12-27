import SFT.Orientation.PairExchange
import SFT.Orientation.SurfaceCompare
import SFT.Orientation.EndCoord
import SFT.Orientation.NeckSurf

/-!
# The exchange at an end with given cut-off functions

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15.

At a puncture of a surface the operator with the loop `0` and the operator `C_S` on the cylinder are exchanged against the operator with the loop `S` and `C_0`. In a neck one needs the exchange where the cut-off functions change before the neck begins.

* `isClosed_ccap`: the points with `s ≥ r` and the centre form a closed set. `exists_endCut_cap`: cut-off functions with support in `s > r`, which take the values `χ = 1`, `c = 0` for `s ≥ r'`.
* **`exists_endEx`**: the exchange with these functions, its values (`IsEndEx`), and its action on orientations, which is the one in `surfEx`. The weight, the complex structure and the loop at the end are given by equal ones.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold SFT.Fredholm
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev
open SFT.Fredholm (SmLoop)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {ℓ m : ℕ} {hB : B.IsMatched} {hℓ : 2 ≤ ℓ}

/-! ## 1. The cut-off functions -/

section Cut

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Φ : B.Frame V A}

/-- The points with `s ≥ r`, together with the centre, form a closed set. -/
theorem isClosed_ccap {r r' : ℝ} (h : r < r') (ht : ∀ p : ℝ × ℝ, r < p.1 → expPolar p ∈ Φ.φ.target) : IsClosed (ccap Φ r') := by
  have h1 : closedBall (0 : ℂ) (Real.exp (-2 * Real.pi * r')) ⊆ Φ.φ.target := fun w hw => by
    by_cases h0 : w = 0
    · rw [h0, ← Φ.hφ.2.1]; exact Φ.φ.map_source Φ.hφ.1
    · have h2 := mem_closedBall_zero_iff.1 hw
      rw [← expPolar_logE h0] at h2 ⊢
      rw [GWMemoir.norm_expPolar, Real.exp_le_exp] at h2
      exact ht _ (h.trans_le (by nlinarith [Real.pi_pos]))
  have h2 : ccap Φ r' = Φ.φ.symm '' closedBall (0 : ℂ) (Real.exp (-2 * Real.pi * r')) := by
    ext y
    constructor
    · exact fun hy => ⟨_, mem_closedBall_zero_iff.2 hy.2, Φ.φ.left_inv hy.1⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨Φ.φ.map_target (h1 hw), by rw [Φ.φ.right_inv (h1 hw)]; exact mem_closedBall_zero_iff.1 hw⟩
  rw [h2]
  exact ((isCompact_closedBall _ _).image_of_continuousOn (Φ.φ.symm.continuousOn.mono h1)).isClosed

/-- **Cut-off functions which change for `r < s < r'`.** -/
theorem exists_endCut_cap (hx : Φ.x ∈ W.pts) {r r' : ℝ} (hr : 2 ≤ r) (h : r < r') (ht : ∀ p : ℝ × ℝ, r < p.1 → expPolar p ∈ Φ.φ.target) (hU : cap Φ r ⊆ Φ.U) :
    ∃ C : Φ.EndCut, AnglePos C ∧ tsupport C.χ.χ ⊆ cap Φ r ∧ ∀ y ∈ ccap Φ r', C.χ.χ y = 1 ∧ C.c y = 0 := by
  obtain ⟨χ₀, h1⟩ := W.exists_cut (isClosed_ccap h ht) (isOpen_cap (Φ := Φ) r) (ccap_sub_cap h)
  let θ : ℝ → ℝ := fun r => Real.pi / 2 * Real.smoothTransition (r * r)
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.mul contDiff_id))
  have b1 : ∀ r, 0 ≤ θ r := fun r => mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)
  have b2 : ∀ r, θ r ≤ Real.pi / 2 := fun r => mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)
  have s1 : tsupport (fun y => Real.sin (θ (χ₀.χ y))) ⊆ tsupport χ₀.χ := closure_mono fun y hy h => hy (by
    change Real.sin (θ (χ₀.χ y)) = 0
    rw [h]; simp [θ])
  have one : ∀ y ∈ ccap Φ r', Real.sin (θ (χ₀.χ y)) = 1 ∧ Real.cos (θ (χ₀.χ y)) = 0 := fun y hy => by
    rw [h1 y hy]; simp [θ]
  refine ⟨⟨⟨fun y => Real.sin (θ (χ₀.χ y)), (Real.contDiff_sin.comp hθ).contMDiff.comp χ₀.smooth, s1.trans (χ₀.supp.trans hU), fun x hx => ?_⟩, fun y => Real.cos (θ (χ₀.χ y)), (Real.contDiff_cos.comp hθ).contMDiff.comp χ₀.smooth, fun x hx => ?_,
    fun y => ?_, fun y hy => ?_, (one _ (center_mem_ccap r')).2, fun p hp => ?_⟩, fun y => ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [b1 (χ₀.χ y), Real.pi_pos], b2 _⟩, Real.sin_nonneg_of_nonneg_of_le_pi (b1 _) (by linarith [b2 (χ₀.χ y), Real.pi_pos])⟩, s1.trans χ₀.supp, one⟩
  · filter_upwards [χ₀.near x hx] with y hy
    rw [hy]
  · filter_upwards [χ₀.near x hx] with y hy
    rw [hy]
  · linarith [Real.cos_sq_add_sin_sq (θ (χ₀.χ y)), _root_.sq (Real.cos (θ (χ₀.χ y))), _root_.sq (Real.sin (θ (χ₀.χ y)))]
  · have h2 : Real.sin (θ (χ₀.χ y)) = 0 := image_eq_zero_of_notMem_tsupport (f := fun y => Real.sin (θ (χ₀.χ y))) hy
    have h5 : θ (χ₀.χ y) = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [b1 (χ₀.χ y), Real.pi_pos]) (by linarith [b2 (χ₀.χ y), Real.pi_pos])).1 h2
    change Real.cos (θ (χ₀.χ y)) = 1
    rw [h5, Real.cos_zero]
  · exact hr.trans_lt ((polar_mem_cap hp.1).1 (χ₀.supp (s1 hp.2)))

end Cut

/-! ## 2. The exchange -/

variable (hB hℓ m) in
/-- **The values of the exchange at an end** with the cut-off functions `χ`, `c`: `(h, u) ↦ (c h + χ Λ u, c u - χ Λ' h)`, the same for the forms, and multiplication by `c` on the cylinder. -/
structure IsEndEx {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A) (C : Φ.EndCut) {d : ℝ} {hd : 0 ≤ d}
    (e : ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m × Mdl.Sp V (ℓ + m + 1) hd) ≃L[ℝ] ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m × Mdl.Sp V (ℓ + m + 1) hd))
    (e' : ((B.sp ℓ hℓ) m × Mdl.Sp V (ℓ + m) hd) ≃L[ℝ] ((B.sp ℓ hℓ) m × Mdl.Sp V (ℓ + m) hd)) (cc : Mdl.Sp V (ℓ + m + 1) hd →L[ℝ] Mdl.Sp V (ℓ + m + 1) hd) : Prop where
  sec₁ : ∀ q y, sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (e q).1 = C.c y • sev hB (hℓ.trans (Nat.le_succ ℓ)) m y q.1 + Φ.push C.χ.χ (show 2 ≤ ℓ + m + 1 by omega) q.2 y
  sec₂ : ∀ q p, Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (e q).2 p = C.cc p • Mdl.val (show 2 ≤ ℓ + m + 1 by omega) q.2 p - rd Φ.φ (fun y => C.χ.χ y • Φ.Λ' y (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y q.1)) p
  form₁ : ∀ q y, B.ev hℓ m y (e' q).1 = C.c y • B.ev hℓ m y q.1 + (1 / 2 : ℝ) • Φ.pushF C.χ.χ (show 2 ≤ ℓ + m by omega) q.2 y
  form₂ : ∀ q p, Mdl.val (show 2 ≤ ℓ + m by omega) (e' q).2 p = C.cc p • Mdl.val (show 2 ≤ ℓ + m by omega) q.2 p - rd Φ.φ (fun y => (2 * C.χ.χ y) • Φ.Λ' y (B.ev hℓ m y q.1 (X.ds Φ.φ y))) p
  cc : ∀ u p, Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (cc u) p = C.cc p • Mdl.val (show 2 ≤ ℓ + m + 1 by omega) u p

section Ex

variable [DecidableEq W.Γ] [Fintype W.Γ] {𝓕 : B.PunctureFrames A}

/-- **The exchange at the end `x`** with the cut-off functions `C`: its values, and its action on orientations. `c̃` is multiplication by the function `c` on the cylinder. -/
theorem exists_endEx (𝒞 : Cuts 𝓕 hB hℓ m) (h : IsCxMatched B) (hA : B.IsZeroOrder A) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) (v : EndOrs 𝓕 m ℓ) {x : W.Γ} {C : (𝓕.Φ x).EndCut} (hC : AnglePos C)
    {d : ℝ} (hd : W.w m (𝓕.Φ x).x = d) {J : ComplexStr (𝓕.V x)} (hJ : (𝓕.Φ x).J₀ = J) {S : SmLoop (𝓕.V x)} (hS : (𝓕.Φ x).loop = S) (a : CapGap J S d) (z : CapGap J (Mdl.zeroLoop (𝓕.V x)) d) :
    ∃ (e : ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m × Mdl.Sp (𝓕.V x) (ℓ + m + 1) a.pos.le) ≃L[ℝ] ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m × Mdl.Sp (𝓕.V x) (ℓ + m + 1) a.pos.le))
      (e' : ((B.sp ℓ hℓ) m × Mdl.Sp (𝓕.V x) (ℓ + m) a.pos.le) ≃L[ℝ] ((B.sp ℓ hℓ) m × Mdl.Sp (𝓕.V x) (ℓ + m) a.pos.le)) (cc : Mdl.Sp (𝓕.V x) (ℓ + m + 1) a.pos.le →L[ℝ] Mdl.Sp (𝓕.V x) (ℓ + m + 1) a.pos.le),
      IsEndEx m hB hℓ (𝓕.Φ x) C e e' cc ∧
      ∀ (s s' : Finset W.Γ) (hx : x ∉ s) (hs : insert x s = s'), ∃ n : Near e e' (prodOp ((surfEx 𝒞 hA hE).T s) (capF a (ℓ + m))) (prodOp ((surfEx 𝒞 hA hE).T s') (capF z (ℓ + m))),
        ∀ r r', spliceOr ((surfEx 𝒞 hA hE).cpt s s' x hx hs) r ((surfStart 𝒞 h hA hE v).u x) = sumRay r' ((surfStart 𝒞 h hA hE v).z x) →
          glue n (sumRay r (endCast (capGap_frame (S := (𝓕.Φ x).loop) m (𝓕.Φ x).gap) a hJ hS hd (v x))) = sumRay r' (zeroOr (by omega) z) := by
  subst hd hJ hS
  obtain ⟨M⟩ := (𝓕.Φ x).nonempty_endMaps C hB hℓ m (𝓕.mem_Γ x) (𝓕.mem x)
  have k1 : 2 ≤ ℓ + m + 1 := by omega
  have k0 : 2 ≤ ℓ + m := by omega
  refine ⟨M.spliceS.hat, M.spliceF.hat, M.kS, ⟨fun q y => ?_, fun q p => ?_, fun q y => ?_, fun q p => ?_, M.kS_apply⟩, fun s s' hx hs => ?_⟩
  · rw [Splice.hat_apply]
    change sev hB _ m y (M.cS q.1 + M.eS q.2) = _
    rw [map_add, M.cS_apply, M.eS_apply]
  · rw [Splice.hat_apply]
    refine (map_sub (Mdl.valL k1 p) (M.kS q.2) (M.rS q.1)).trans ?_
    exact congrArg₂ (· - ·) (M.kS_apply _ _) (M.rS_apply _ _)
  · rw [Splice.hat_apply]
    change B.ev hℓ m y (M.cF q.1 + M.eF q.2) = _
    rw [map_add, M.cF_apply, M.eF_apply]
  · rw [Splice.hat_apply]
    refine (map_sub (Mdl.valL k0 p) (M.kF q.2) (M.rF q.1)).trans ?_
    exact congrArg₂ (· - ·) (M.kF_apply _ _) (M.rF_apply _ _)
  · have c := 𝒞.splice hA hE hx hs M
    refine ⟨c.near_hat, fun r r' hr => glue_near_hat c (even_par_zero (by omega) _) (Eq.trans ?_ hr)⟩
    refine congrArg (sgn _) ?_
    have hn : ∀ (C : (𝓕.Φ x).EndCut) (M : (𝓕.Φ x).EndMaps C hB hℓ m), Near M.spliceS.equiv M.spliceF.equiv (prodOp ((surfEx 𝒞 hA hE).T s) ((surfEx 𝒞 hA hE).U x)) (prodOp ((surfEx 𝒞 hA hE).T s') ((surfEx 𝒞 hA hE).Z x)) := fun C M => (𝒞.splice hA hE hx hs M).near
    exact glue_eq_of_cuts (𝓕.mem_Γ x) (𝓕.mem x) hC (𝒞.pos x) M (𝒞.M x) hn _

end Ex

end SFT.Orientation
