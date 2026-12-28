import SFT.Orientation.GermNeck
import SFT.Orientation.CondOnto
import SFT.Orientation.NeckNearFace

/-!
# The stabilization at the centre of a floor germ

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15, §18.3.

* `GermStab`: a stabilization `𝒮` of the operator at the centre, on the constants of the necks and the sections, by forms which vanish near the punctures of the pairs and by sums of values at points off them. Its second conditions are the levels of the two floors and the constraints on the two parts. These are the hypotheses on `𝒮` of `exists_glued_chart_read` and of `eventually_centreData`.
* **`GermNeck.nonempty_germStab`**: it exists.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option genInjectivity false
set_option genSizeOf false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop kerLoops)
open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation SFT.Orientation.NeckSurf Building Polyfold.SBLocalization ChartTriv

attribute [local instance 2000] completeSpace_kerLoops
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finParts Perturbation.marksFintype

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : a.S.A.Obj} {T : ChartTriv a x} {𝔠 : GermChart T 𝔉 hv hu M d d'} {𝒜 : Ambient J (emC T.i.X.L)}

/-- The values of the levels of the two floors and of the constraints on the two parts, the upper floor first. -/
abbrev CentCondSpace (X : ChartData δ) : Type := (ℝ × ℝ) × (PartCond X true × PartCond X false)

set_option maxHeartbeats 3200000 in
-- the statement contains the spaces of sections and forms at the centre with all their instances
/-- **A stabilization at the centre with the levels and constraints of the two floors among its conditions**, for the constants `𝔫` of the necks. `ju` and `jv` are the upper and the lower floor. -/
structure GermStab (𝔫 : GermNeck 𝔠 𝒜) where
  /-- the two floors -/
  ju : Fin (T.i.X.B.top + 1)
  jv : Fin (T.i.X.B.top + 1)
  upper : T.i.X.isUpper ju = true
  lower : T.i.X.isUpper jv = false
  /-- the stabilization; it adds `ℝ^{n₁}` and has `n₂` more conditions -/
  n₁ : ℕ
  n₂ : ℕ
  𝒮 : Stab (𝔫.K × FreeSec 𝒜 𝔠.map) (((mapBundle 𝒜 𝔠.map.free).sp 2 le_rfl) 0) (Fin n₁ → ℝ) ((Fin n₂ → ℝ) × CentCondSpace T.i.X)
  good : 𝒮.Good (colsOp 𝔫.c₀ (crF 0 (isMatched_mapBundle 𝒜 𝔠.map.free) le_rfl (isZeroOrder_mapTerm 𝒜 𝔠.map.free) (hasFrame_centre 𝔠.map 𝔠.level)))
  /-- the size of the caps on which the forms vanish -/
  r₀ : ℝ
  caps : ∀ x b i, ∀ z ∈ cap (nbF 𝔫.e 𝔫.F b i) r₀, (mapBundle 𝒜 𝔠.map.free).ev le_rfl 0 z (𝒮.c x) = 0
  /-- the points of the conditions and the conditions there -/
  ι : Type
  [fin : Fintype ι]
  z₀ : ι → (NodedSurface.sigma T.i.X.Y).S
  gc : ι → ℝ × (Fin T.i.X.N → ℝ) →L[ℝ] (Fin n₂ → ℝ) × CentCondSpace T.i.X
  pts : ∀ j, z₀ j ∉ (endSystem δ T.i.X.hB).free.pts ∧ ∀ b i, z₀ j ∉ cap (nbF 𝔫.e 𝔫.F b i) r₀
  π_eq : ∀ k ξ, 𝒮.π (k, ξ) = ∑ j, gc j (sev (isMatched_mapBundle 𝒜 𝔠.map.free) (le_rfl.trans (Nat.le_succ 2)) 0 (z₀ j) ξ + 𝔫.b₀ (z₀ j) k)
  /-- the second conditions are the levels and the constraints -/
  cond : ∀ η : (NodedSurface.sigma T.i.X.Y).S → ℝ × (Fin T.i.X.N → ℝ), (∑ j, gc j (η (z₀ j))).2 = T.i.X.centCond 𝒜 ju jv T.i.X.upperPt η

attribute [instance] GermStab.fin

/-- The points of the conditions are no punctures and no nodal points. -/
theorem GermStab.notMem_pts {𝔫 : GermNeck 𝔠 𝒜} (𝔰 : GermStab 𝔫) (j : 𝔰.ι) : 𝔰.z₀ j ∉ (endSystem δ T.i.X.hB).pts := by
  rw [← free_pts]; exact (𝔰.pts j).1

set_option maxHeartbeats 1600000 in
/-- **This stabilization exists** for all constants of the necks. -/
theorem GermNeck.nonempty_germStab (𝔫 : GermNeck 𝔠 𝒜) : Nonempty (GermStab 𝔫) := by
  have hu := (uniqueUpper T.i.X 𝔠.top true).default.2
  have hl := (uniqueUpper T.i.X 𝔠.top false).default.2
  obtain ⟨n₁, n₂, ι, i0, 𝒮, r₀, y, f, s1, s2, s3, s4, -, s6⟩ := exists_good_centre_levels (m := 0) 𝔠.level le_rfl 𝔫.c₀ 𝔫.b₀ 𝔫.near (ju := (uniqueUpper T.i.X 𝔠.top true).default.1) (jv := (uniqueUpper T.i.X 𝔠.top false).default.1)
    (fun h => by rw [h, hl] at hu; exact Bool.false_ne_true hu) T.i.X.upperPt
  exact ⟨{ ju := _, jv := _, upper := hu, lower := hl, n₁ := n₁, n₂ := n₂, 𝒮 := 𝒮, good := s1, r₀ := r₀, caps := s2, ι := ι, fin := i0, z₀ := y, gc := f, pts := s3, π_eq := s4, cond := s6 }⟩

end SFT
