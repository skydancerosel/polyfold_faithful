import GWMemoir.NTFormChart
import GWMemoir.NTDenseF

/-!
# The form of the linearized Cauchy–Riemann operator along the centre of a nodal chart on a tree

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and §1.2
(p. 7: the fibre of `W` over `u`), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, at a normalized
centre `c : NTCentre T` on a tree of round spheres; the generalization of
`GWMemoir.P1NCOForm` §§1–3 from `twoSpheres` to trees.

The map `c.fold` is holomorphic and `jStd` is integrable, so the linearization along `c.fold` of
the anti-linear part of the derivative of `exp_{c.fold} η` is `∂̄` on the sections of
`c.fold*TS²`.  For a section `η` along `c.fold`,

  `ntForm c η (y) = ½ (L + J L j)`,

`L` the derivative at `y` of the reading of `η` in the chart of `T.X.S` at `y` and the chart of
`S²` at `c(y)` (`ntTwAt`), `J`, `j` the readings of `jStd` and of the structure of `T.X`.  It is
anti-linear at every point; by `ntTwAt_change` its reading in the charts at `z` and `c(z)` is
`½ ntTwAt c.fold (c.fold z) z η` (the reading of `η` in those charts), at every point of the chart
at `z` mapped into the chart at `c(z)` (in particular in the discs of a chart), and where the
cut-off `χ` is `1` near `y` and `c(y)` lies in the chart at `e₂` (on the necks) it is
`χ Γ ∘ ½ (dζ + J₀ dζ j)`, `ζ = χ Γ⁻¹ η` the reading at `e₂`.

## Main results

* `ntForm`, **`ntForm_anti`**;
* **`ntForm_formAt`**: `formAt c.fold z (ntForm c η) y = ½ ntTwAt c.fold (c.fold z) z η y`;
* **`ntForm_up`**: `ntForm c η y = ntUpF c χ (projF p1ncJ0 (dForm (ntDown c χ η))) y` where
  `χ = 1` near `y`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-- `jStd` read in the chart at `q` is `jStdMap q` (at every point of the chart). -/
lemma nt_s2J_zero (q : S2) : s2J jStd q 0 = jStdMap q := by
  obtain ⟨b, -, hb⟩ := S2DegLin.s2J_rot_const q
  ext1 w
  rw [← p1nco_s2J_self q w, hb, hb]

variable {m : ℕ} {T : SphTree m} (c : NTCentre T)

/-- **The form `∂̄ η` along `c.fold`** of a section `η` along `c.fold`: `½ (L + J L j)` at `y`,
`L` the derivative of the reading of `η` in the charts at `y` and `c(y)`. -/
def ntForm (η : Section E2 T.X) : Form E2 T.X :=
  fun y => (1 / 2 : ℝ) • ntTwAt c.fold (c.fold y) y η y

/-- **The form is anti-linear at every point.** -/
theorem ntForm_anti (η : Section E2 T.X) : IsAntiOff jStd T.X c.fold (ntForm c η) := by
  intro x _
  refine (NodalSurface.mem_antiLinearForms jStd T.X).2 fun v => ?_
  set L := fderiv ℝ (ntRd c.fold (c.fold x) x η) (extChartAt 𝓘(ℝ, E2) x x) with hL
  have hJ := nt_s2J_zero (c.fold x)
  have hj := nt_jMat_self (X := T.X) x
  have hsq : ∀ w, jStdMap (c.fold x) (jStdMap (c.fold x) w) = -w := fun w => by
    rw [← hJ]; exact p1nck_s2J_sq _ 0 w
  change jStdMap (c.fold x) ((1 / 2 : ℝ) • (L v + s2J jStd (c.fold x) 0 (L (jMat x x v)))) =
    -((1 / 2 : ℝ) • (L (T.X.j.J x v) +
      s2J jStd (c.fold x) 0 (L (jMat x x (T.X.j.J x v)))))
  rw [hJ, hj, map_smul, map_add, hsq, T.X.j.J_J, map_neg, map_neg]
  module

/-- **The form read in the charts at `z` and `c(z)`** is `½ ntTwAt c.fold (c.fold z) z η`, at
every point `y` of the chart at `z` with `c(y)` in the chart at `c(z)`. -/
theorem ntForm_formAt (η : Section E2 T.X) {z y : T.X.S}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hq : c.fold y ∈ (extChartAt 𝓘(ℝ, E2) (c.fold z)).source) :
    formAt c.fold z (ntForm c η) y = (1 / 2 : ℝ) • ntTwAt c.fold (c.fold z) z η y := by
  rw [ntTwAt_change T.chartsOnto c.contMDiff_fold η c.fold_holo hy
    (mem_extChartAt_source (c.fold y)) hq]
  ext1 w
  change tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (c.fold z) (c.fold y)
      (((1 / 2 : ℝ) • ntTwAt c.fold (c.fold y) y η y) (tangentCoordChange 𝓘(ℝ, E2) z y y w)) = _
  rw [smul_apply, map_smul]
  rfl

/-- **The form where a cut-off is `1`**: if `χ = 1` near `y` and `c(y)` lies in the chart at
`e₂`, then `ntForm c η y = χ Γ ∘ ½ (dζ + J₀ dζ j)` at `y`, `ζ = χ Γ⁻¹ η`. -/
theorem ntForm_up (η : Section E2 T.X) {χ : T.X.S → ℝ} {y : T.X.S} (hχ : ∀ᶠ y' in 𝓝 y, χ y' = 1)
    (h2 : c.fold y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source) :
    ntForm c η y = ntUpF c χ (projF p1ncJ0 (dForm (ntDown c χ η))) y := by
  set ζ := ntDown c χ η with hζ
  set L := fderiv ℝ (ntRd c.fold (pt 2) y η) (extChartAt 𝓘(ℝ, E2) y y) with hL
  have hyy : y ∈ (extChartAt 𝓘(ℝ, E2) y).source := mem_extChartAt_source y
  have hev : ζ =ᶠ[𝓝 y] ntRd c.fold (pt 2) y η ∘ extChartAt 𝓘(ℝ, E2) y := by
    filter_upwards [hχ, (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) y).mem_nhds hyy]
      with y' h1 h2'
    change χ y' • tangentCoordChange 𝓘(ℝ, E2) (c.fold y') (pt 2 : S2) (c.fold y') (η y') = _
    rw [h1, one_smul]
    simp only [Function.comp_apply, ntRd, (extChartAt 𝓘(ℝ, E2) y).left_inv h2']
  have hd : dForm ζ y = L := by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ζ y = L
    rw [nt_mfderiv_chart T.chartsOnto hyy hev]
    ext1 w
    change L (tangentCoordChange 𝓘(ℝ, E2) y y y w) = L w
    rw [tangentCoordChange_self hyy]
  have hch := ntTwAt_change T.chartsOnto c.contMDiff_fold η c.fold_holo hyy h2
    (mem_extChartAt_source (c.fold y))
  have hχ1 : χ y = 1 := hχ.self_of_nhds
  ext1 w
  change ((1 / 2 : ℝ) • ntTwAt c.fold (c.fold y) y η y) w =
    χ y • ntGam c y ((1 / 2 : ℝ) • (dForm ζ y w + p1ncJ0 (dForm ζ y (T.X.j.J y w))))
  rw [hch, hχ1, one_smul, hd]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ntTwAt,
    _root_.add_apply, nt_jMat_self, tangentCoordChange_self hyy, map_smul]
  rfl

end GWMemoir
