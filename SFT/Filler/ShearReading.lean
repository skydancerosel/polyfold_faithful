import SFT.Filler.NeckReading
import SFT.Fredholm.NeckShear

/-!
# The values of the shear of a neck

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 3.28 (the decoration `ϑ` at a periodic orbit).

A pair `(h^x, h^y)` is given by the functions `f true (s, t) = h^x(s, t)`, `f false (s, t) = h^y(-s, -t)`, `s > 0` (`IsRep`).

* `evC_shearCyl`: `(Sh_θ u)(s, t) = u(s, t + θ χ(s))` for the continuous representatives.
* **`isRep_pairShear`**: `Sh_θ (h^x, h^y)` is given by `f true` and `f false (s, t - θ χ(-s))`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.Comp51 SFT SFT.Fredholm

noncomputable section

namespace SFT.Filler

variable {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {χ : ℝ → ℝ} (h : IsShearProfile χ) {m : ℕ}

include h in
/-- **The values of the shear.** -/
theorem evC_shearCyl (hk : 2 ≤ ℓ + m) (θ : ℝ) (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    evC hk (shearCyl ℓ δ h0 hmono χ θ m u) = fun p => evC hk u (p.1, p.2 + θ * χ p.1) := by
  have hc : Continuous fun p : ℝ × ℝ => (p.1, p.2 + θ * χ p.1) :=
    continuous_fst.prodMk (continuous_snd.add (continuous_const.mul (h.smooth.continuous.comp continuous_fst)))
  refine evC_eq hk _ ((continuous_evC hk u).comp hc) (fun s t => ?_) ?_
  · change evC hk u (s, t + 1 + θ * χ s) = evC hk u (s, t + θ * χ s)
    rw [show t + 1 + θ * χ s = t + θ * χ s + 1 by ring, evC_per]
  · filter_upwards [coeFn_shearCyl (h0 := h0) (hmono := hmono) h θ m u, ae_shear h θ (evC_ae hk u)] with x e1 e2
    refine e1.trans (e2.trans ?_)
    obtain ⟨k, hk'⟩ := rot0_eq (x.2 + θ * χ x.1)
    change evC hk u (x.1, rot 0 (x.2 + θ * χ x.1)) = evC hk u (x.1, x.2 + θ * χ x.1)
    rw [hk', evC_perInt]

variable {ι : Type} [Fintype ι]

include h in
/-- **The functions of a sheared pair.** -/
theorem isRep_pairShear {hk : 2 ≤ ℓ + m} {x : (pairSc ℓ δ h0 hmono (Option ι)) m} {f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : IsRep hk x f) (θ : ℝ) :
    ∃ f', IsRep hk (pairShear ℓ δ h0 hmono (Option ι) χ θ m x) f' ∧ ∀ y : ℝ × ℝ, 0 < y.1 → f' true y = f true y ∧ f' false y = f false (y.1, y.2 - θ * χ (-y.1)) := by
  obtain ⟨u, v, rfl, h1⟩ := hf.ex
  have e : pairShear ℓ δ h0 hmono (Option ι) χ θ m (pr m u v) = pr m u fun o => shearCyl ℓ δ h0 hmono χ θ m (v o) :=
    Prod.ext rfl (funext fun o => shear_mk (h0 := h0) (hmono := hmono) (hI := measurableSet_Iio) h θ m (v o))
  refine ⟨_, e ▸ isRep_repF hk _ _, fun y hy => ⟨(h1 y hy).1.symm, ?_⟩⟩
  rw [(h1 (y.1, y.2 - θ * χ (-y.1)) hy).2]
  simp only [repF, cv, Bool.false_eq_true, if_false]
  refine congrArg _ (funext fun o => ?_)
  rw [evC_shearCyl h]
  refine congrArg _ (Prod.ext rfl ?_)
  change -y.2 + θ * χ (-y.1) = -(y.2 - θ * χ (-y.1))
  ring

end SFT.Filler
