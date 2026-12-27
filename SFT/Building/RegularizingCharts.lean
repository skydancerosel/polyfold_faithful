import SFT.Building.SmoothPointLevels
import SFT.Filler.SectionLocal

/-!
# The regularizing property of the Cauchy–Riemann section, from the regularity of the buildings

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.16 (1); HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7; Fish–Hofer (arXiv 1808.07147), Theorem 11.4.

* `HasRegularity δ`: the regularity of the Cauchy–Riemann equation for buildings: a building of class `(3 + m, δ_m)` whose form `½ (T ũ + J̃ T ũ j)` is of class `(3 + m, δ_{m+1})` is of class `(4 + m, δ_{m+1})`.
* `ChartData.center_mem_levelSet`: if the building of the centre is on level `l`, then the centre is on level `l`.
* **`mem_levelSet_iff_isLevel`**: a point of a chart is on level `l` if and only if its building is of class `(3 + l, δ_l)`.
* `ChartData.CRData.crSection_mem_of_doubleLevel`: if the value of the section is on level `l` of the fibre, then the form is of class `(2 + l, δ_l)`.
* **`isRegularizingInCharts`**: `HasRegularity δ` gives `IsRegularizingInCharts`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.StrongBundle

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

variable (δ) in
/-- **The regularity of the Cauchy–Riemann equation for buildings** (HWZ, Memoir, Theorem 4.17 and Proposition 4.18 in the Gromov–Witten case): if `α` is of class `(3 + m, δ_m)` and `½ (T ũ + J̃ T ũ j)` is of class
`(3 + m, δ_{m+1})`, then `α` is of class `(4 + m, δ_{m+1})`. -/
def HasRegularity [T2Space Q] [HasProperEmbedding E Q] : Prop :=
  ∀ (α : Building H 3 (δ.δ 0).δ) (m : ℕ), α.IsLevel δ m → α.crSection δ ∈ α.mu δ (m + 1) → α.IsLevel δ (m + 1)

section Charts

variable [CompactSpace Q] [T2Space Q] {X : ChartData δ}

namespace ChartData

/-- **The centre is on level `l` if its building is.** -/
theorem center_mem_levelSet {l : ℕ} (hl : (bld X.hB).IsLevel δ l) : X.centerPt ∈ X.polyfold.levelSet l := by
  let _ := X.hB.fintypeFree
  refine (mem_levelSet_iff _).2 ?_
  obtain ⟨k, hk⟩ := (SFT.Filler.isMapWith_center X.h₀ hl).exists_rest X.hB
  have h1 : ZSp.rest X.v₀ = ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (by norm_num)).toBase l k := EndSystem.ev_injective fun y => by
    by_cases hy : y ∈ X.B.punct
    · exact ((EndSystem.ev_mem _).2.1 _ hy).trans ((EndSystem.ev_mem _).2.1 _ hy).symm
    · have h1 := hk y hy
      rw [mapOf_eq, mapOf_eq, ZSp.par_mk, ZSp.rest_mk] at h1
      exact (add_right_cancel h1).symm
  refine ⟨((0, 0, (ZSp.par X.v₀, k)), 0), ?_⟩
  have h2 : ∀ {A : ScBanach}, A.toBase l 0 = 0 := fun {A} => map_zero _
  refine (ScBanach.prod_toBase _ _ l _).trans (Prod.ext ?_ h2)
  refine (ScBanach.prod_toBase _ _ l _).trans (Prod.ext h2 ?_)
  refine (ScBanach.prod_toBase _ _ l _).trans (Prod.ext h2 ?_)
  exact (ScBanach.prod_toBase _ _ l _).trans (Prod.ext (ScBanach.const_toBase _ _ _) h1.symm)

/-- **If the value of the section is on level `l + 1` of the fibre, then the form is of class `(3 + l, δ_{l+1})`**, at the points on level `l`. -/
theorem CRData.crSection_mem_of_doubleLevel (D : X.CRData) {l : ℕ} {x : X.Space} (hx : x ∈ X.polyfold.levelSet l) (h : D.sec x ∈ D.bundle.doubleLevel l (l + 1)) :
    (glued x.down.1 x.down.2).crSection δ ∈ (glued x.down.1 x.down.2).mu δ (l + 1) := by
  obtain ⟨η, hη'⟩ : ∃ η : X.Fm (l + 1), X.Fm.toBase (l + 1) η = D.s x.down.1 := (h (D.model.chart ⟨_, X.center_mem⟩) (mem_singleton _) (mem_univ _)).2
  have hl := isLevel_glued x.down.2 ((mem_levelSet_iff x).1 hx)
  have h1 : η ∈ X.Fm.levelSub (D.model.fib x.down) (l + 1) := by
    rw [ScBanach.mem_levelSub, hη']; exact D.mem_fib x.down
  have h2 := D.fibreEquiv_val_eq x.down hl le_rfl (Nat.zero_le _) ⟨η, h1⟩ (D.fibLvl x ⟨D.sec x, rfl⟩) (hη'.trans (X.Fm.toBase_zero _).symm)
  have h3 : (D.fibreEquiv x.down hl (Nat.zero_le _) (D.fibLvl x ⟨D.sec x, rfl⟩)).1 = (glued x.down.1 x.down.2).crSection δ := D.toForms_sec x
  rw [← h3, ← h2]
  exact (D.fibreEquiv x.down hl le_rfl ⟨η, h1⟩).2

end ChartData

variable [HasProperEmbedding E Q] {𝒞 : ChartData δ → Prop} (𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞))

include 𝒬 in
/-- **A point of a chart is on level `l` if and only if its building is**: in a chart centred at the building the centre is on level `l`, and the transitions preserve the levels. -/
theorem mem_levelSet_iff_isLevel (h𝒞 : HoldsForSmall 𝒞) (i : CRChart δ 𝒞) (x : i.X.Space) (l : ℕ) : x ∈ i.X.polyfold.levelSet l ↔ (ChartData.glued x.down.1 x.down.2).IsLevel δ l := by
  refine ⟨fun hx => ChartData.isLevel_glued x.down.2 ((ChartData.mem_levelSet_iff x).1 hx), fun hx => ?_⟩
  obtain ⟨X', ⟨hX', h1, ⟨D'⟩⟩, -, ⟨e⟩⟩ := (h𝒞.and holdsForSmall_crData).exists_chart (ChartData.glued x.down.1 x.down.2)
  let j : CRChart δ 𝒞 := ⟨X', hX', h1, D'⟩
  obtain ⟨Φ, -⟩ := X'.exists_isoCenter
  have h2 : (buildings δ).π (ChartData.obj x) = (buildings δ).π (ChartData.obj X'.centerPt) := (namedBuildings_π_eq_iff _ _ _ _ _).2 ⟨e.symm.trans Φ⟩
  obtain ⟨φ, h3, h4⟩ := (GroupoidStr.π_eq_π_iff _).1 h2
  let a : (i.X.uniformizer i.full).Trans (j.X.uniformizer j.full) := ⟨x, φ, X'.centerPt, h3, h4⟩
  obtain ⟨S, hdS, hS, haS, h0, hs, ⟨g, hd⟩, -⟩ := 𝒬.T_germ (Ψ := i.unif) (Ψ' := j.unif) a
  have h5 : ChartData.trTgt (hX := i.full) (hX' := j.full) (𝒬.T.map i.unif j.unif a x) = X'.centerPt := congrArg (fun b => ChartData.trTgt (hX := i.full) (hX' := j.full) b) h0
  have h6 := hd.isScSmoothOn_inv.mapsTo_levelSet l ⟨hd.mapsTo haS, (congrArg (· ∈ X'.polyfold.levelSet l) h5).mpr (ChartData.center_mem_levelSet (Building.Iso.isLevel e hx))⟩
  exact (congrArg (· ∈ i.X.polyfold.levelSet l) (hd.left_inv x haS)).mp h6

include 𝒬 in
/-- **The Cauchy–Riemann section is regularizing in the charts** (HWZ, Definition 3.1.16 (1)), from the regularity of the equation for buildings. -/
theorem isRegularizingInCharts (h𝒞 : HoldsForSmall 𝒞) (hreg : HasRegularity δ) : IsRegularizingInCharts δ 𝒞 := fun i m x hx h =>
  (mem_levelSet_iff_isLevel 𝒬 h𝒞 i x (m + 1)).2 (hreg _ m ((mem_levelSet_iff_isLevel 𝒬 h𝒞 i x m).1 hx) (i.D.crSection_mem_of_doubleLevel hx h))

end Charts

end SFT
