import SFT.Building.CylRegular
import Mathlib.Analysis.Complex.Harmonic.Liouville

/-!
# Holomorphic cylinders without energy

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §3.1, the trivial cylinders. A `J̃`-holomorphic map `(a, u)` of the cylinder with `u^*ω = 0` has `Tu` in the direction of the
Reeb vector field `R`: `u_s = -a_t R(u)`, `u_t = a_s R(u)`. Hence `a` is harmonic, and if `a - T s` is bounded then `a = T s + c`, and `u` does not depend on `s`.

* `harmonic_of_flow`: `a_ss + a_tt = 0`.
* **`flat_cylinder`**: this statement, for a vector field `ρ` on a finite dimensional space.
* `eq_smul_reeb_of_om`: `ω(v, J v) = 0` implies `v = λ(v) R`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology Metric Laplacian
open scoped ContDiff

noncomputable section

namespace SFT

section Flow

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {a : ℝ × ℝ → ℝ} {v : ℝ × ℝ → V} {ρ : V → V}

/-- **`a` is harmonic**: the equality of the mixed derivatives of `v`. -/
theorem harmonic_of_flow (ha : ContDiff ℝ ∞ a) (hv : ContDiff ℝ ∞ v) (hρ : ContDiff ℝ ∞ ρ) (h1 : ∀ p, fderiv ℝ v p (1, 0) = -(fderiv ℝ a p (0, 1)) • ρ (v p))
    (h2 : ∀ p, fderiv ℝ v p (0, 1) = fderiv ℝ a p (1, 0) • ρ (v p)) (h0 : ∀ p, ρ (v p) ≠ 0) (p : ℝ × ℝ) :
    fderiv ℝ (fun p => fderiv ℝ a p (1, 0)) p (1, 0) + fderiv ℝ (fun p => fderiv ℝ a p (0, 1)) p (0, 1) = 0 := by
  have da : ∀ w : ℝ × ℝ, Differentiable ℝ fun p => fderiv ℝ a p w := fun w => ((ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
  have dv : Differentiable ℝ (fderiv ℝ v) := (hv.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have dr : HasFDerivAt (fun p => ρ (v p)) ((fderiv ℝ ρ (v p)).comp (fderiv ℝ v p)) p := (hρ.differentiable (by simp) (v p)).hasFDerivAt.comp p (hv.differentiable (by simp) p).hasFDerivAt
  have e1 : fderiv ℝ (fun p => fderiv ℝ v p (1, 0)) p (0, 1) = fderiv ℝ (fun p => fderiv ℝ v p (0, 1)) p (1, 0) := by
    have h3 : ∀ w : ℝ × ℝ, HasFDerivAt (fun p => fderiv ℝ v p w) ((fderiv ℝ (fderiv ℝ v) p).flip w) p := fun w => by
      simpa using (dv p).hasFDerivAt.clm_apply (hasFDerivAt_const w p)
    rw [(h3 _).fderiv, (h3 _).fderiv]
    exact (hv.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)).eq _ _
  rw [funext h1, funext h2] at e1
  have e2 := (((da (0, 1)) p).hasFDerivAt.neg.smul dr).fderiv
  have e3 := (((da (1, 0)) p).hasFDerivAt.smul dr).fderiv
  have e4 := (congrArg (fun L : ℝ × ℝ →L[ℝ] V => L (0, 1)) e2).symm.trans (e1.trans (congrArg (fun L : ℝ × ℝ →L[ℝ] V => L (1, 0)) e3))
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, _root_.neg_apply, Pi.neg_apply, h1, h2, map_smul, smul_smul] at e4
  have e5 : (fderiv ℝ (fun p => fderiv ℝ a p (1, 0)) p (1, 0) + fderiv ℝ (fun p => fderiv ℝ a p (0, 1)) p (0, 1)) • ρ (v p) = 0 := by
    rw [add_smul]
    rw [mul_comm] at e4
    have := sub_eq_zero.2 e4
    simp only [neg_smul] at this
    rw [← neg_eq_zero, ← this]; module
  exact (smul_eq_zero.1 e5).resolve_right (h0 p)

/-- **Cylinders tangent to a vector field.** If `v_s = -a_t ρ(v)`, `v_t = a_s ρ(v)`, `ρ(v) ≠ 0` and `a - T s` is bounded, then `a = T s + c` and `v` does not depend on `s`. -/
theorem flat_cylinder (ha : ContDiff ℝ ∞ a) (hv : ContDiff ℝ ∞ v) (hρ : ContDiff ℝ ∞ ρ) (h1 : ∀ p, fderiv ℝ v p (1, 0) = -(fderiv ℝ a p (0, 1)) • ρ (v p))
    (h2 : ∀ p, fderiv ℝ v p (0, 1) = fderiv ℝ a p (1, 0) • ρ (v p)) (h0 : ∀ p, ρ (v p) ≠ 0) {T M : ℝ} (hb : ∀ p, |a p - T * p.1| ≤ M) :
    (∃ c, ∀ p, a p = T * p.1 + c) ∧ ∀ s s' t, v (s, t) = v (s', t) := by
  let L : ℂ →L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM.toContinuousLinearMap
  have hL : ∀ z : ℂ, L z = (z.re, z.im) := fun _ => rfl
  let b : ℝ × ℝ → ℝ := fun p => a p - T * p.1
  have hbs : ContDiff ℝ ∞ b := ha.sub (contDiff_const.mul contDiff_fst)
  let f : ℂ → ℝ := fun z => b (L z)
  have hf : ContDiff ℝ ∞ f := hbs.comp L.contDiff
  have hfb : ∀ p, HasFDerivAt b (fderiv ℝ a p - T • ContinuousLinearMap.fst ℝ ℝ ℝ) p := fun p =>
    (ha.differentiable (by simp) p).hasFDerivAt.sub ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul T)
  have hf1 : ∀ z, fderiv ℝ f z = (fderiv ℝ a (L z) - T • ContinuousLinearMap.fst ℝ ℝ ℝ).comp L := fun z => ((hfb (L z)).comp z L.hasFDerivAt).fderiv
  have hf2 : ∀ (w : ℂ) (z : ℂ), fderiv ℝ (fderiv ℝ f) z w w = fderiv ℝ (fun p => fderiv ℝ a p (L w)) (L z) (L w) := fun w z => by
    have g1 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt
    have g2 := (g1.clm_apply (hasFDerivAt_const w z)).fderiv
    have g3 : (fun z => fderiv ℝ f z w) = fun z => fderiv ℝ a (L z) (L w) - T * (L w).1 := funext fun z => by rw [hf1]; simp
    have g4 : HasFDerivAt (fun p => fderiv ℝ a p (L w)) _ (L z) := (((ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp) (L z)).hasFDerivAt
    have g5 := ((g4.comp z L.hasFDerivAt).sub_const (T * (L w).1)).fderiv
    have g6 := congrArg (fun K : ℂ →L[ℝ] ℝ => K w) (g2.symm.trans ((congrArg (fun h => fderiv ℝ h z) g3).trans g5))
    simpa using g6
  have hΔ : Δ f = 0 := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    funext z
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    rw [hf2, hf2]
    exact harmonic_of_flow ha hv hρ h1 h2 h0 (L z)
  have hconst := InnerProductSpace.bounded_harmonic_on_complex_plane_is_constant f (fun z _ => ⟨hf.contDiffAt.of_le ENat.LEInfty.out, Eventually.of_forall fun z => by rw [hΔ]⟩)
    (isBounded_iff_forall_norm_le.2 ⟨M, by rintro _ ⟨z, rfl⟩; exact hb (L z)⟩)
  have hc : ∀ p, a p = T * p.1 + a 0 := fun p => by
    have := hconst ⟨p.1, p.2⟩ 0
    have h3 : a p - T * p.1 = a 0 - T * 0 := this
    linarith
  refine ⟨⟨a 0, hc⟩, fun s s' t => ?_⟩
  have ha1 : ∀ p, fderiv ℝ a p (0, 1) = 0 := fun p => by
    have : HasFDerivAt a (T • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul T).add_const (a 0)).congr_of_eventuallyEq (Eventually.of_forall hc)
    rw [this.fderiv]; simp
  have hd : ∀ s, HasDerivAt (fun s => v (s, t)) 0 s := fun s => by
    have h3 := (hv.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    have h4 : fderiv ℝ v (s, t) (1, 0) = 0 := by rw [h1, ha1, neg_zero, zero_smul]
    rwa [h4] at h3
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) s s'

end Flow

section Reeb

open scoped Manifold
open GWMemoir GWMemoir.General Polyfold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} (J : H.CompatibleJ)

include J in
/-- **A vector without `ω`-area has the direction of the Reeb vector field.** -/
theorem eq_smul_reeb_of_om {q : Q} {v : E} (r : ℝ) (h : H.om q ![v, r • H.reeb q + J.J q v] = 0) : v = H.lam q ![v] • H.reeb q := by
  have h1 : v - H.lam q ![v] • H.reeb q ∈ H.xi q := H.sub_mem_xi q v
  have h2 : J.J q v = J.J q (v - H.lam q ![v] • H.reeb q) := by rw [map_sub, map_smul, J.reeb, smul_zero, sub_zero]
  have h3 : ∀ x y : E, H.om q ![x, y] = twoL E (H.om q) x y := fun x y => (twoL_apply _ _ _).symm
  have h4 : ∀ y, twoL E (H.om q) (H.reeb q) y = 0 := fun y => (twoL_apply _ _ _).trans (H.om_reeb q y)
  have h5 : ∀ x, twoL E (H.om q) x (H.reeb q) = 0 := fun x => (twoL_apply _ _ _).trans (H.om_reeb' q x)
  by_contra hne
  have h6 := J.pos q _ h1 (sub_ne_zero.2 hne)
  rw [← h2, h3, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, h4, smul_zero, sub_zero] at h6
  rw [h3, map_add, map_smul, h5, smul_zero, zero_add] at h
  exact h6.ne' h

end Reeb

end SFT
