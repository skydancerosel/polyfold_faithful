import SFT.Invariance.BlockPosition
import SFT.Invariance.SphereChartU
import SFT.Invariance.SphereVarLift

/-!
# Partners of the charts for the replacement of the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 14, 15 and 18.

* `StableHamiltonian.exists_notMem`: the manifold `Q` has points outside every finite set.
* `ChartData.IsSphereChart.exists_value`: there is a point `q` which is not a value of the map at the additional points of the chart.
* `HasSpherePairMaps δ`: the replacement of the values on the marked sphere and the operator which sets the forms to `0` there are a map from every chart `X` to the chart `X_q`, which carries `Λ ∘ r_q` to `Λ`.
* **`hasSpherePairs_of_maps`**: then every chart which is adapted to the marked sphere has a partner.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem EndSystem.EndBundle Building ChartData SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- **The manifold `Q` has points outside every finite set**: its dimension `2n - 1` is positive. -/
theorem StableHamiltonian.exists_notMem (H : StableHamiltonian E Q n) (q₀ : Q) {S : Set Q} (hS : S.Finite) : ∃ q, q ∉ S := by
  by_contra h
  push Not at h
  have h1 : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by have := H.dim; have := H.one_le; omega)
  have h2 : NeBot (𝓝[≠] (chartAt E q₀ q₀)) := Module.punctured_nhds_neBot ℝ E _
  refine infinite_of_mem_nhds (chartAt E q₀ q₀) ((chartAt E q₀).open_target.mem_nhds (mem_chart_target E q₀)) ?_
  rw [← (chartAt E q₀).image_source_eq_target]
  exact (hS.subset fun q _ => h q).image _

/-! ## The partner of a chart -/

namespace ChartData.IsSphereChart

/-- There is a point `q` which is not a value of the map at the additional points. -/
theorem exists_value {X : ChartData δ} {i : Fin (X.B.top + 1)} (hX : X.IsSphereChart i) : ∃ q : Q, ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q := by
  obtain ⟨y, -⟩ := hX.marked.nonempty_mark
  have h1 : (X.B.u '' X.P).Finite := (X.pts_eq ▸ X.K.pts.finite_toSet).image _
  obtain ⟨q, hq⟩ := H.exists_notMem (X.B.u y) h1
  exact ⟨q, fun z hz _ h => hq ⟨z, hz, h⟩⟩

/-- The building at the centre of `X_q` is the building with the constant map `q` on the marked sphere. -/
theorem nonempty_iso_chartU [CompactSpace Q] {X : ChartData δ} {i : Fin (X.B.top + 1)} (hX : X.IsSphereChart i) {q : Q} (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q)
    {U : Set ((hX.chart q hq).Sp 0)} (u1 : IsOpen U) (u2 : (hX.chart q hq).center ∈ U) (u3 : (hX.chart q hq).𝓕.IsInvariant (hX.chart q hq).h₀ (hX.chart q hq).hP U) (u4 : U ⊆ (hX.chart q hq).U) :
    Nonempty (Building.Iso ((bld X.hB).setSphere hX.marked q) (bld (hX.chartU hq u1 u2 u3 u4).hB)) :=
  ⟨Building.Iso.refl ((bld X.hB).setSphere hX.marked q)⟩

/-- The map of the parameters, with values in the space of `X_q`. -/
def repC [CompactSpace Q] {X : ChartData δ} {i : Fin (X.B.top + 1)} (hX : X.IsSphereChart i) {q : Q} (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q)
    {U : Set ((hX.chart q hq).Sp 0)} (u1 : IsOpen U) (u2 : (hX.chart q hq).center ∈ U) (u3 : (hX.chart q hq).𝓕.IsInvariant (hX.chart q hq).h₀ (hX.chart q hq).hP U) (u4 : U ⊆ (hX.chart q hq).U)
    (p : X.Sp 0) : (hX.chartU hq u1 u2 u3 u4).Sp 0 := hX.rep q p

/-- The derivative `0` for a map with values in equal spaces. -/
theorem scDeriv_eq_zero_cast {A F F' : ScBanach} (e : F' = F) {V : Set (A 0)} {g : A 0 → F 0} {g' : A 0 → F' 0} (h : HEq g' g) {v : A 0} (h0 : scDeriv (E := A) (F := F) V g 0 v = 0) : scDeriv (E := A) (F := F') V g' 0 v = 0 := by
  subst e
  obtain rfl := eq_of_heq h
  exact h0

/-- The derivative of the map of the parameters in the direction of `T_{q₀} Q` on the marked sphere is `0`. -/
theorem scDeriv_repC [CompactSpace Q] {X : ChartData δ} {i : Fin (X.B.top + 1)} (hX : X.IsSphereChart i) {q : Q} (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q)
    {U : Set ((hX.chart q hq).Sp 0)} (u1 : IsOpen U) (u2 : (hX.chart q hq).center ∈ U) (u3 : (hX.chart q hq).𝓕.IsInvariant (hX.chart q hq).h₀ (hX.chart q hq).hP U) (u4 : U ⊆ (hX.chart q hq).U)
    (hl : ∀ m, (bld X.hB).IsLevel δ m) {r : ℝ} {q₀ : Q} (ha : ∀ y ∈ X.sph, X.B.a y = r) (hu : ∀ y ∈ X.sph, X.B.u y = q₀) {V : Set (X.Var 0)} (hV : IsOpen V) (h0 : (0 : X.Var 0) ∈ V) (hs : V ⊆ X.varDom) (η : E) :
    scDeriv (E := X.Var) (F := (hX.chartU hq u1 u2 u3 u4).Sp) V (fun u => hX.repC hq u1 u2 u3 u4 (X.var u)) 0 (hX.slideOp 0 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb q₀ η)) = 0 := by
  refine scDeriv_eq_zero_cast (hX.Sp_chartU hq u1 u2 u3 u4) (HEq.refl _) (hX.scDeriv_rep_slide (hX.center_of_const ha hu).2 (ChartData.center_smooth_of_isLevel hl) q hV h0 hs η)

end ChartData.IsSphereChart

variable [CompactSpace Q] [HasProperEmbedding E Q]

variable (δ) in
/-- **The map from the chart `X` to the chart `X_q`** is `ρ_q` on the parameters, and it carries `Λ ∘ r_q` to `Λ`. -/
def HasSpherePairMaps : Prop :=
  ∀ (i : CRChart δ fun _ => True) (j : Fin (i.X.B.top + 1)) (hX : i.X.IsSphereChart j) (_ : i.X.AreaNear) (q : Q) (hq : ∀ z ∈ i.X.P, (i.X.K.type z).lev = none → i.X.B.u z ≠ q)
    (U : Set ((hX.chart q hq).Sp 0)) (u1 : IsOpen U) (u2 : (hX.chart q hq).center ∈ U) (u3 : (hX.chart q hq).𝓕.IsInvariant (hX.chart q hq).h₀ (hX.chart q hq).hP U) (u4 : U ⊆ (hX.chart q hq).U)
    (F : (hX.chartU hq u1 u2 u3 u4).IsFull) (D₂ : (hX.chartU hq u1 u2 u3 u4).CRData),
    ∃ P : ChartPair i ⟨hX.chartU hq u1 u2 u3 u4, F, trivial, D₂⟩ i.X.sph, P.m = hX.repC hq u1 u2 u3 u4 ∧ ∀ Λ : FormSpace δ → ℚ≥0, P.Carries (viaSphere q Λ) Λ

/-- **Every chart which is adapted to the marked sphere has a partner.** -/
theorem hasSpherePairs_of_maps (h : HasSpherePairMaps δ) : HasSpherePairs δ := by
  intro i j hX hA _ hl
  obtain ⟨q, hq⟩ := hX.exists_value
  obtain ⟨U, u1, u2, u3, u4, F, ⟨D₂⟩⟩ := hX.exists_chartU hq
  obtain ⟨P, hm, hP⟩ := h i j hX hA q hq U u1 u2 u3 u4 F D₂
  refine ⟨q, ⟨hX.chartU hq u1 u2 u3 u4, F, trivial, D₂⟩, P, hX.nonempty_iso_chartU hq u1 u2 u3 u4, hP, fun r q₀ ha hu U' hU' h0 hs η => ?_⟩
  rw [hm]
  exact hX.scDeriv_repC hq u1 u2 u3 u4 hl ha hu hU' h0 hs η

end SFT
