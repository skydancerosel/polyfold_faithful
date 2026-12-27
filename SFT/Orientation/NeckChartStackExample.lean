import SFT.Orientation.NeckChartStack
import SFT.Orientation.FloorExample
import SFT.Orientation.LoopChart

/-!
# Charts at a building of height two based at the frames of the orbits: an example

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lemma 18.13, §8.2 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1.

* `exists_orbitData_uses`: orbit data over `𝔉` for a building of all classes.
* **`exists_pairData_ellipsoid`**: over an ellipsoid with an irrational parameter there is a chart centred at a building with two floors and an interface pair, without nodes, whose parametrizations of the orbits begin at the base points of `𝔉`. For every choice of the markers it has the orbit data and the frames which `GluedMaps.eventually_read_floors` uses.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SFT.Fredholm

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle BuildingDisks SFT.Glue NodedSurface SFT.Filler ChartData BuildingData Building Ellipsoid

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- **Orbit data over `𝔉`** for a building of all classes. -/
theorem exists_orbitData_uses {X : ChartData δ} (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) {m k : ℕ} (𝔉 : OrbitFrames (δ.δ m) k) : ∃ 𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u, 𝒪.Uses 𝔉 m := by
  choose γ hγ hγ' using 𝔉.isFor
  obtain ⟨𝒪, -, -, h2⟩ := SFT.Glue.exists_orbitData_chart (α := SFT.bld X.hB) hB (γ := γ) (ψ := 𝔉.ψ) (fun P => ⟨hγ P, hγ' P⟩) (fun x => X.𝓕.𝔅.chart x.1) (fun x => chart_hol _)
  let 𝒪' : OrbitData (endSystem δ X.hB) J X.B.a X.B.u := 𝒪
  have h3 : ∀ x (P : orbits H), X.B.orbit x.1 = some P → 𝒪'.at_ x = P ∧ 𝒪'.ψ x = 𝔉.ψ P := fun x P hP => ⟨Subtype.ext (h2 x P hP).1, (h2 x P hP).2⟩
  refine ⟨𝒪', fun x => ?_, fun x => ?_⟩
  · obtain ⟨P, hP⟩ := X.hB.exists_orbit x.2
    rw [(h3 x P hP).1, (h3 x P hP).2]
  · obtain ⟨P, hP⟩ := X.hB.exists_orbit x.2
    rw [(h3 x P hP).1, ← hP]; rfl

set_option maxHeartbeats 1600000 in
-- the statement contains the spaces of sections of a chart over the ellipsoid
/-- **An example with two floors and an interface pair**, for every choice `j` of the markers. -/
theorem exists_pairData_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (d : WeightSequence (ellCJ hb)) (𝔉 : OrbitFrames (d.δ 0) (2 + 0)) (X : ChartData d), X.B.top = 1 ∧ (∀ m, X.B.IsBuilding (2 + m + 1) (d.δ m).δ) ∧ Nonempty (IfacePair X.B) ∧ ∃ (_ : IsEmpty (FloorNode X.B)) (𝒜 : Ambient (ellCJ hb) (emC X.L)) (h : (endSystem d X.hB).IsSmoothCylMap (ellCJ hb).Jtilde X.B.a X.B.u) (M : ℕ) (e : Fin M ≃ Pr X.B),
      0 < M ∧ IsBasedAt X 𝔉 ∧ ∀ j : IfacePair X.B → ℤ, ∃ (μ : Marking X) (𝒪 : OrbitData (endSystem d X.hB).free (ellCJ hb) X.B.a X.B.u) (T : ∀ j, PairFrameAt 𝒜 h j) (L : EndFrames 𝒜 h.free 𝒪),
        μ.j = j ∧ μ.IsOf 𝔉 ∧ 𝒪.Uses 𝔉 0 ∧ IsPairData μ 𝒪 ∧ (∀ j, IsFitted 𝒜 h (T j)) ∧ IsMarked μ T ∧ ∀ b i, L.Θ (nbΓ e b i) = nbF e T b i := by
  obtain ⟨d⟩ := exists_weightSequence (ellCJ hb) (isNondegenerate_ell hb hirr)
  obtain ⟨𝔉⟩ := OrbitFrames.exists_orbitFrames (d.δ 0) (2 + 0)
  let P : orbits (ellSH hb) := ⟨circOrb hb 2 one_le_two, isReebOrbit_circle hb 2 one_le_two⟩
  let γ : EmbeddedLoop R3 S3 := ⟨circ b, isEmbeddedLoop_circ hb⟩
  have hγ : γ ∈ P.1.reps := rfl
  let α : Building (ellSH hb) 3 (d.δ 0).δ := ⟨towerSurface 1, sepFloors (γ.1 0) hγ, isBuilding_sepFloors (γ.1 0) hγ le_rfl _⟩
  have hl : ∀ m, α.IsLevel d m := fun m => isBuilding_sepFloors (γ.1 0) hγ (by omega) (d.δ m).δ
  obtain ⟨ℓ, hℓ⟩ := exists_loops_at 𝔉.isBase_basePoint
  obtain ⟨X, -, ⟨f⟩, h2, -, -, hL⟩ := Building.exists_nat_chartData_area_loops ℓ d α GWMemoir.Neck.isCutoff_stdCutoff
  have hB : ∀ m, X.B.IsBuilding (2 + m + 1) (d.δ m).δ := fun m => f.symm.isLevel_near (hl m)
  obtain ⟨z, hz⟩ := f.φ.φ.surjective (cp 0 zeroS)
  obtain ⟨z', hz'⟩ := f.φ.φ.surjective (cp 1 inftyS)
  have hz1 : X.B.IsIface z z' := (f.isIface_iff z z').1 ((congrArg₂ α.data.IsIface hz hz').mpr (isIface_sepFloors (γ.1 0) hγ))
  have hE : IsEmpty (FloorNode X.B) := ⟨fun e => by
    obtain ⟨x, hx⟩ : ∃ x, x ∈ e.1 := ⟨_, Sym2.out_fst_mem e.1⟩
    obtain ⟨y, hy⟩ := X.hB.exists_isNode (e.2.2 x hx) ⟨e.1, e.2.1, hx⟩
    exact not_isNode_sepFloors (γ.1 0) hγ _ _ (by rwa [BuildingData.IsNode, f.φ.mem_nodes_iff, f.floor, f.floor] : α.data.IsNode (f.φ.φ x) (f.φ.φ y))⟩
  have hbs : IsBasedAt X 𝔉 := fun z P hP => (congrFun (hL z P hP) 0).trans (hℓ P)
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient (ellCJ hb) (SFT.Filler.isProperEmbedding_emC X.L)
  have h : (endSystem d X.hB).IsSmoothCylMap (ellCJ hb).Jtilde X.B.a X.B.u := isSmoothCylMap (α := SFT.bld X.hB) hB
  have : Finite (Pr X.B) := by unfold Pr; infer_instance
  obtain ⟨M, ⟨e⟩⟩ := Finite.exists_equiv_fin (Pr X.B)
  obtain ⟨𝒪₀, hU₀⟩ := exists_orbitData_uses hB 𝔉
  refine ⟨d, 𝔉, X, h2, hB, ⟨⟨(z, z'), hz1⟩⟩, hE, 𝒜, h, M, e.symm, Fin.pos (e (.inl ⟨(z, z'), hz1⟩)), hbs, fun j => ?_⟩
  obtain ⟨μ, hμ, hμ'⟩ := exists_marking_frames hbs j
  obtain ⟨𝒪, hU, hp, -⟩ := exists_orbitData_pairs hB hμ' hU₀
  obtain ⟨T, hT, hj, -⟩ := exists_fitted 𝒜 h μ hB
  obtain ⟨L, hL'⟩ := exists_endFrames_pairs e.symm hp hT hj
  exact ⟨μ, 𝒪, T, L, hμ, hμ', hU, hp, hT, hj, hL'⟩

end SFT.Orientation
