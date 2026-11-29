import GWMemoir.AreaHSecUnif
import GWMemoir.AreaSecWitness

/-!
# A witness with a symplectic form of non-constant coefficients

On `Q = ℝ²` the form `ω_p = (1 + p₀²) dx ∧ dy` (`omVar`) is symplectic, closed (every `2`-form
on `ℝ²` is) and does not have constant coefficients (`omVar_not_isConstant`).  The slice of
`areaWitness` (`g₁ = ψ(|z|²) e₀`, `g₂ = ψ(|z|²/4) e₁`), read as a slice of class `H^{k,δ}`
(`AreaSecData.toH`), gives:

* **`memoir_polyfold_structure_areaHSec_E2`**: for every `k ≥ 3` and `δ < 2π`, the objects of
  the slice over `a = 0` and over `a = 1/4` at `η = g₁ + g₂` are stable maps into `(ℝ², omVar)`
  whose maps are not contained in any line of `ℝ²` and whose area vanishes on every component;
  and `memoir_polyfold_structure_areaHSec` holds on the category of the glued maps.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck

/-- The coefficient `1 + p₀²`. -/
def areaHCoef (p : E2) : ℝ := 1 + p 0 ^ 2

lemma areaHCoef_pos (p : E2) : 0 < areaHCoef p := by
  unfold areaHCoef; positivity

lemma hasFDerivAt_areaHCoef (y : E2) :
    HasFDerivAt areaHCoef ((2 * y 0) • (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ)) y := by
  have h0 : HasFDerivAt (fun p : E2 => p 0) (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt
  have := (h0.pow 2).const_add 1
  refine this.congr_fderiv ?_
  ext v
  simp

lemma contDiff_areaHCoef : ContDiff ℝ ∞ areaHCoef := by
  unfold areaHCoef
  exact contDiff_const.add
    ((EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff.pow 2)

/-- **The symplectic form `(1 + p₀²) dx ∧ dy` on `ℝ²`.** -/
def omVar : SymplecticForm E2 E2 where
  form p := areaHCoef p • om0
  antisymm p v w := by
    simp only [ContinuousLinearMap.smul_apply, om0_apply, smul_eq_mul]; ring
  nondeg p v h := by
    have hc := (areaHCoef_pos p).ne'
    have h0 := h (EuclideanSpace.single 1 1)
    have h1 := h (EuclideanSpace.single 0 1)
    simp [om0_apply, hc] at h0 h1
    ext i; fin_cases i <;> simp [h0, h1]
  smooth x₀ := by
    rw [inChart_model]
    exact (contDiff_areaHCoef.smul contDiff_const).contDiffOn
  closed x₀ y _ a b c := by
    rw [inChart_model]
    have h := (hasFDerivAt_areaHCoef y).smul_const om0
    have hp : ∀ v : E2, (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) v = v 0 := fun v => rfl
    rw [show fderiv ℝ (fun p => areaHCoef p • om0) y = _ from h.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, om0_apply,
      smul_eq_mul, hp]
    ring

/-- `omVar` does not have constant coefficients. -/
theorem omVar_not_isConstant : ¬ omVar.IsConstant := by
  intro h
  have := congrArg (fun L : E2 →L[ℝ] E2 →L[ℝ] ℝ => L (areaE 0) (areaE 1))
    (h (EuclideanSpace.single 0 1))
  simp [omVar, areaHCoef, om0_apply] at this

/-- The point `a = 1/4` of `B_{1/2}`. -/
def areaHQuarter : nodeGoodBall :=
  ⟨1 / 4, by
    change (1 / 4 : ℂ) ∈ Metric.ball 0 (1 / 2)
    rw [mem_ball_zero_iff, norm_div, norm_one, Complex.norm_ofNat]; norm_num⟩

/-- **Witness on `Q = ℝ²` with the non-constant form `(1 + p₀²) dx ∧ dy`**, for every `k ≥ 3`
and `δ < 2π`: the objects of the slice of `areaWitness` over `a = 0` and over `a = 1/4` at
`η = g₁ + g₂` are not contained in any line of `ℝ²`, their area vanishes on every component,
and `memoir_polyfold_structure_areaHSec` holds on the category of the glued maps. -/
theorem memoir_polyfold_structure_areaHSec_E2 (k : ℕ) (hk : 3 ≤ k) {δ : ℝ}
    (hδ : δ < 2 * Real.pi) :
    ¬ omVar.IsConstant ∧
    (∀ p w : E2, ∃ z, ∀ t : ℝ,
      (areaHSecObj omVar k hk (areaWitness.toH k hδ) nodeGoodBall0 (0, areaTheta)).u z ≠
        p + t • w) ∧
    (∀ z, (areaHSecObj omVar k hk (areaWitness.toH k hδ) nodeGoodBall0 (0, areaTheta)).dom.area
      omVar (areaHSecObj omVar k hk (areaWitness.toH k hδ) nodeGoodBall0 (0, areaTheta)).u z
        = 0) ∧
    (∀ p w : E2, ∃ z, ∀ t : ℝ,
      (areaHSecObj omVar k hk (areaWitness.toH k hδ) areaHQuarter (0, areaTheta)).u z ≠
        p + t • w) ∧
    (∀ z, (areaHSecObj omVar k hk (areaWitness.toH k hδ) areaHQuarter (0, areaTheta)).dom.area
      omVar (areaHSecObj omVar k hk (areaWitness.toH k hδ) areaHQuarter (0, areaTheta)).u z
        = 0) ∧
    ∃ (hm : @TopologicalSpace.MetrizableSpace
        (areaHSecCat omVar k hk (areaWitness.toH k hδ)).OrbitSpace
        ((basicOf (areaHSecU omVar k hk (areaWitness.toH k hδ))
          (areaHSecT omVar k hk (areaWitness.toH k hδ))).natTop
          (areaHSecU_hasClassUniformizers omVar k hk (areaWitness.toH k hδ)))),
      (basicOf (areaHSecU omVar k hk (areaWitness.toH k hδ))
        (areaHSecT omVar k hk (areaWitness.toH k hδ))).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
        Nonempty (PolyfoldClass ((basicOf (areaHSecU omVar k hk (areaWitness.toH k hδ))
          (areaHSecT omVar k hk (areaWitness.toH k hδ))).toGCTOfMetrizable
            (areaHSecU_hasClassUniformizers omVar k hk (areaWitness.toH k hδ))
              hm).toGroupoidStr.OrbitSpace) := by
  set d := areaWitness.toH k hδ with hd
  set x : d.Par := (0, areaTheta) with hx
  have W := memoir_polyfold_structure_areaSec_E2 k hδ
  obtain ⟨-, -, hline0, -, ⟨-, -, hline4, -⟩, -⟩ := W
  have h0 : ((nodeGoodBall0 : nodeGoodBall) : ℂ) = 0 := rfl
  have h4 : ((areaHQuarter : nodeGoodBall) : ℂ) ≠ 0 := by
    change (1 / 4 : ℂ) ≠ 0; norm_num
  have e0 : areaHSecObj omVar k hk d nodeGoodBall0 x = areaHGlued0 k omVar hk d.q
      (AreaHSecData.eta_sob x) (AreaHSecData.eta_nodeC1 x) (AreaHSecData.eta_match x) := by
    rw [areaHSecObj, dif_pos h0]
  have e4 : areaHSecObj omVar k hk d areaHQuarter x = areaHGluedSa k omVar d.hβ hk
      (areaHQuarter : ℂ) h4 (nodeGood_norm_lt areaHQuarter) d.q (AreaHSecData.eta_sob x) := by
    rw [areaHSecObj, dif_neg h4]
  refine ⟨omVar_not_isConstant, ?_, areaHSecObj_area nodeGoodBall0 x, ?_,
    areaHSecObj_area areaHQuarter x, memoir_polyfold_structure_areaHSec omVar k hk d⟩
  · rw [e0]
    exact hline0
  · rw [e4]
    intro p w
    obtain ⟨z, hz⟩ := hline4 p w
    exact ⟨nodeSa_Psi (1 / 4) (Sum.inl z), hz⟩

end GWMemoir
