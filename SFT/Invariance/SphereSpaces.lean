import SFT.Invariance.SpherePair

/-!
# The parameters of the chart with a constant map on the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13.2 and 14.

Let `X` be a chart which is adapted to the marked sphere, and `X_q` the chart with the constant map `q` on the sphere. The space of the parameters depends only on the punctures, the nodes and the asymptotic orbits of the building at the centre, so it is the same for `X` and `X_q`.

* `ChartData.IsSphereChart.sp_chartU`: the two sc-Banach spaces are equal.
* `ChartData.IsSphereChart.isScSmooth_rep_chartU`: the map `ρ_q` is sc-smooth as a map between the parameters of the two charts.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set
open GWMemoir GWMemoir.General Polyfold
open scoped Manifold ContDiff

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem Building ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

namespace ChartData.IsSphereChart

variable {X : ChartData δ} {i : Fin (X.B.top + 1)} (hX : X.IsSphereChart i) {q : Q}

theorem endSystem_hBS : endSystem δ (hX.hBS q) = endSystem δ X.hB := rfl

private theorem const_nPar : (haveI := (hX.hBS q).fintypeFree; ScBanach.const (NPar (X.B.withMaps (hX.aS q) (hX.uS q)))) = (haveI := X.hB.fintypeFree; ScBanach.const (NPar X.B)) := rfl

theorem zSp_hBS : ZSp δ (hX.hBS q) X.N = ZSp δ X.hB X.N :=
  congrArg₂ ScBanach.prod hX.const_nPar (congrArg (fun S : EndSystem (NodedSurface.sigma X.Y) => S.sp (ℝ × RN X.N) 3 (by norm_num)) hX.endSystem_hBS)

theorem gSp_hBS : GSp δ (hX.hBS q) X.N = GSp δ X.hB X.N := congrArg₂ ScBanach.prod rfl (congrArg₂ ScBanach.prod rfl hX.zSp_hBS)

theorem pSp_hBS : (hX.FS q).PSp X.N (hX.hBS q) = X.Sp := congrArg₂ ScBanach.prod hX.gSp_hBS rfl

variable (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q)
  {U : Set ((hX.chart q hq).Sp 0)} (u1 : IsOpen U) (u2 : (hX.chart q hq).center ∈ U) (u3 : (hX.chart q hq).𝓕.IsInvariant (hX.chart q hq).h₀ (hX.chart q hq).hP U) (u4 : U ⊆ (hX.chart q hq).U)

/-- **The two charts have the same space of parameters.** -/
theorem sp_chartU : (hX.chartU hq u1 u2 u3 u4).Sp = X.Sp := hX.pSp_hBS

private theorem isScSmooth_of_eq {F : ScBanach} (e : F = X.Sp) (f : X.Sp 0 → F 0) (hf : HEq f (hX.rep q)) : IsScSmooth (E := X.Sp) (F := F) univ f := by
  subst e; cases hf; exact hX.isScSmooth_rep q

/-- **The map `ρ_q` is sc-smooth** as a map from the parameters of `X` to those of the chart with the value `q`. -/
theorem isScSmooth_rep_chartU : IsScSmooth (E := X.Sp) (F := (hX.chartU hq u1 u2 u3 u4).Sp) univ (hX.rep q) := hX.isScSmooth_of_eq (hX.sp_chartU hq u1 u2 u3 u4) _ HEq.rfl

end ChartData.IsSphereChart

end SFT
