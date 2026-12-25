import SFT.Building.TransitionPunctures

/-!
# The transition between two charts: the periodic orbits

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 10; blueprint for the stable buildings, 12.1 (Steps 3, 4).

* **`ChartData.orbit_eq_of_start`**: an isomorphism `Φ₀ : Ψ(p₀) → Ψ'(p₀')` preserves the periodic orbits, for the points of the two unglued domains. This is the hypothesis on the orbits in
  `Heights.exists_freeCoord'` and in the statement about the interfaces.
* `ChartData.exists_movedPoints_heights_orbit`: the data of the transition for `Φ₀`, together with this property.
* `exists_transition_ellipsoid`: the data exist for a chart around a building of height two over the boundary of an ellipsoid, at a point with all gluing parameters positive.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set
open scoped Topology Manifold ContDiff

namespace SFT

open GWMemoir Polyfold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable {X X' : ChartData δ}

/-- **Isomorphisms of glued buildings preserve the periodic orbits**: if `Φ₀[x] = [y]`, the orbit of the second building at `y` is the orbit of the first one at `x`. -/
theorem orbit_eq_of_start {p₀ : X.Sp 0} {p₀' : X'.Sp 0} (hp : p₀ ∈ X.O) (hp' : p₀' ∈ X'.O) (Φ₀ : Building.Iso (X.glued p₀ hp) (X'.glued p₀' hp'))
    {Θ : RN X.N → RN X'.N} {S : BuildingFamily.StartIso X.𝓕 X'.𝓕 X.L X'.L X.β X'.β Θ p₀ p₀'}
    (hS : ∀ c y c' y', Φ₀.φ.φ (X.pr p₀ ⟨c, y⟩) = X'.pr p₀' ⟨c', y'⟩ ↔ S.ψ.φ (X.𝓕.T.pr (X.𝓕.parO p₀) c y) = X'.𝓕.T.pr (X'.𝓕.parO p₀') c' y')
    {c : X.I} {x : (X.Y c).S} {c' : X'.I} {y : (X'.Y c').S} (hx : x ∈ (X.𝓕.S.G c).𝒟.dom (X.𝓕.T.plumb (X.𝓕.parO p₀) c)) (hy : y ∈ (X'.𝓕.S.G c').𝒟.dom (X'.𝓕.T.plumb (X'.𝓕.parO p₀') c'))
    (h : S.ψ.φ (X.𝓕.T.pr (X.𝓕.parO p₀) c x) = X'.𝓕.T.pr (X'.𝓕.parO p₀') c' y) : X'.B.orbit ⟨c', y⟩ = X.B.orbit ⟨c, x⟩ := by
  have h1 := (BuildingFamily.mem_dom_iff_member (.of_mem (mem_glueDom hp)) (goodAt hp).param).2 hx
  have h2 := (BuildingFamily.mem_dom_iff_member (.of_mem (mem_glueDom hp')) (goodAt hp').param).2 hy
  have h3 := Φ₀.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt (X.pr p₀ ⟨c, x⟩)
  rw [(hS _ _ _ _).2 h] at h3
  exact (glueBuilding_orbit (p := ⟨c', y⟩) h2).symm.trans (h3.trans (glueBuilding_orbit (p := ⟨c, x⟩) h1))

/-- **The data of the transition for `Φ₀`**, with the equality of the orbits at corresponding points. -/
theorem exists_movedPoints_heights_orbit [CompactSpace Q] [∀ c, Fintype (markedPieces X'.B X'.P c).marks] {p₀ : X.Sp 0} {p₀' : X'.Sp 0} (hp : p₀ ∈ X.O) (hp' : p₀' ∈ X'.O)
    (Φ₀ : Building.Iso (X.glued p₀ hp) (X'.glued p₀' hp')) :
    ∃ (Θ : RN X.N → RN X'.N) (S : BuildingFamily.StartIso X.𝓕 X'.𝓕 X.L X'.L X.β X'.β Θ p₀ p₀') (D : BuildingFamily.MoveData S) (M : BuildingFamily.MovedPoints D X'.K X'.pts_subset),
      Nonempty (M.Heights X'.lam) ∧ ∀ c x c' y, x ∈ (X.𝓕.S.G c).𝒟.dom (X.𝓕.T.plumb (X.𝓕.parO p₀) c) → y ∈ (X'.𝓕.S.G c').𝒟.dom (X'.𝓕.T.plumb (X'.𝓕.parO p₀') c') →
        S.ψ.φ (X.𝓕.T.pr (X.𝓕.parO p₀) c x) = X'.𝓕.T.pr (X'.𝓕.parO p₀') c' y → X'.B.orbit ⟨c', y⟩ = X.B.orbit ⟨c, x⟩ := by
  obtain ⟨Θ, S, D, -, -, h, M, hM⟩ := exists_movedPoints_heights hp hp' Φ₀
  exact ⟨Θ, S, D, M, hM, fun c x c' y hx hy hxy => orbit_eq_of_start hp hp' Φ₀ h hx hy hxy⟩

end ChartData

/-- **The data exist** in an example: a chart around a building of height two over the boundary of an ellipsoid, at a point with all gluing parameters positive. -/
theorem exists_transition_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (X : ChartData δ) (_ : ∀ c, Fintype (markedPieces X.B X.P c).marks) (p₀ : X.Sp 0) (_ : p₀ ∈ X.O), X.B.top = 1 ∧ (∀ m, 0 < p₀.1.1 m) ∧
      ∃ (Θ : RN X.N → RN X.N) (S : BuildingFamily.StartIso X.𝓕 X.𝓕 X.L X.L X.β X.β Θ p₀ p₀) (D : BuildingFamily.MoveData S) (M : BuildingFamily.MovedPoints D X.K X.pts_subset),
        Nonempty (M.Heights X.lam) := by
  classical
  obtain ⟨δ, X, htop, -, -, p, hp, hr, -⟩ := exists_chartData_ellipsoid hb hirr
  let _ : ∀ c, Fintype (markedPieces X.B X.P c).marks := fun c => Fintype.ofFinite _
  obtain ⟨Θ, S, D, M, h, -⟩ := ChartData.exists_movedPoints_heights_orbit hp hp (Building.Iso.refl _)
  exact ⟨δ, X, inferInstance, p, hp, htop, hr, Θ, S, D, M, h⟩

end SFT
