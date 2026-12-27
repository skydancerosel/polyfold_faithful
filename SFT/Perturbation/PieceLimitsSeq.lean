import SFT.Perturbation.PieceLimitsVisible

/-!
# Visible limits of the pieces of a convergent sequence of buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3 and 13; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 7 and 8; blueprint for the consistent perturbations, D1.10.

* `ChartData.eventually_exists_member`: the buildings of a sequence which converges to `p` in the space of stable buildings are isomorphic to members of a chart at `p` with parameters in a given neighbourhood of the centre.
* **`exists_visibleLim_piece`**: if `q_n → p` and `c_n` is a piece of `q_n`, then a subsequence of `(c_n)` converges visibly to a part of `p`: the building of the kept floors of a range of floors of `p`. The subsequence only serves to have the same part for all `n`, since there are finitely many.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open BuildingData NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [CompactSpace Q]

/-- **Convergence in the space of buildings, read in a chart.** -/
theorem ChartData.eventually_exists_member {p : Building H 3 (δ.δ 0).δ} {X : ChartData δ} (hX : X.IsFull) (Φ : Building.Iso p (X.glued X.center X.center_mem)) {q : ℕ → Building H 3 (δ.δ 0).δ}
    (h : Tendsto (fun i => buildingClass δ (q i)) atTop (@nhds _ (orbitTop (buildingsData δ).compatible (buildingsData δ).cover) (buildingClass δ p))) {U : Set (X.Sp 0)} (hU : U ∈ 𝓝 X.center) :
    ∀ᶠ i in atTop, ∃ x ∈ U, ∃ hx : x ∈ X.O, Nonempty (Building.Iso (q i) (X.glued x hx)) := by
  let _inst := orbitTop (buildingsData δ).compatible (buildingsData δ).cover
  let Ψ : (buildingUniformizers δ fun _ => True).Unif := ⟨X.uniformizer hX, _, ChartData.uniformizer_isAt hX X.centerPt, X, hX, trivial, rfl⟩
  have h2 : IsOpen {q : X.Space | q.down.1 ∈ interior U} := isOpen_interior.preimage (continuous_subtype_val.comp Homeomorph.ulift.continuous)
  have h3 := isOpen_image_orbitTop (buildingsData δ).compatible (buildingsData δ).cover Ψ h2
  have h4 : buildingClass δ p ∈ (fun q => (buildings δ).π (Ψ.1.obj q)) '' {q : X.Space | q.down.1 ∈ interior U} := ⟨X.centerPt, mem_interior_iff_mem_nhds.2 hU, ((buildingClass_eq_iff _).2 ⟨Φ⟩).symm⟩
  filter_upwards [h.eventually (h3.mem_nhds h4)] with i ⟨x, hx, hx'⟩
  exact ⟨x.down.1, interior_subset hx, x.down.2, (buildingClass_eq_iff _).1 hx'.symm⟩

/-- `α` agrees up to the depth `ℓ` with a member of the chart `X` with parameter in `U`. -/
def NearChart (X : ChartData δ) (U : Set (X.Sp 0)) (ℓ : ℝ) (α : Building H 3 (δ.δ 0).δ) : Prop :=
  ∃ r ∈ U, ∃ (hr : r ∈ X.O) (e : (X.glued r hr).dom.Iso α.dom), BuildingData.AgreesAlong e (X.glued r hr).data α.data (ChartData.hidden r ℓ)

/-- **Pieces of a convergent sequence converge visibly to parts of the limit**, after passing to a subsequence. Let the trivial cylinders of `p` be holomorphic and `q_n → p` in the space of stable buildings; let `c_n` be a piece of `q_n`. Then there are a part `y = p|_W` of `p` and a subsequence of `(c_n)` which converges visibly to `y`. -/
theorem exists_visibleLim_piece {p : Building H 3 (δ.δ 0).δ} (hp : p.CylHolomorphic) {q : ℕ → Building H 3 (δ.δ 0).δ}
    (h : Tendsto (fun i => buildingClass δ (q i)) atTop (@nhds _ (orbitTop (buildingsData δ).compatible (buildingsData δ).cover) (buildingClass δ p))) (c : ∀ i, (q i).floorPieces) :
    ∃ (P : PartData p) (φ : ℕ → ℕ), StrictMono φ ∧ VisibleLim (fun k => (q (φ k)).piece (c (φ k))) P.y := by
  obtain ⟨X, hX, ⟨Φ⟩⟩ := Perturbation.exists_center p
  obtain ⟨𝒞, -⟩ := exists_partCover Φ p.cls hp (fun _ _ _ => univ) (fun _ _ _ => univ_mem) fun _ _ _ => Perturbation.NearTest.empty _ _ _ _
  have := 𝒞.fin
  have h1 : ∀ k : ℕ, ∀ᶠ i in atTop, ∃ j : 𝒞.ι, NearChart (𝒞.Xc j) (ball (𝒞.Xc j).center (1 / ((k : ℝ) + 1))) k ((q i).piece (c i)) := fun k => by
    let 𝒞' : PartCover Φ p.cls := { 𝒞 with U := fun j => ball (𝒞.Xc j).center (1 / ((k : ℝ) + 1)), mem_U := fun j => ball_mem_nhds _ (by positivity) }
    filter_upwards [ChartData.eventually_exists_member hX Φ h (piecesVisiblyNear p p.cls rfl hp X Φ hX 𝒞' k)] with i ⟨x, hx, hxO, ⟨f⟩⟩
    obtain ⟨κ, -, hκ⟩ := Building.exists_piecesEquiv f
    obtain ⟨g, -⟩ := hκ (c i)
    obtain ⟨j, hj, -⟩ := hx hxO
    obtain ⟨⟨r, hr, e, hrU, he, -⟩, -⟩ := hj (κ (c i))
    exact ⟨j _, r, hrU, hr, e.trans g.symm.φ, (he.trans (g.symm.agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt ∅)).mono (union_subset subset_rfl fun _ h => h.elim)⟩
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_eventually (P := fun k i => ∃ j : 𝒞.ι, NearChart (𝒞.Xc j) (ball (𝒞.Xc j).center (1 / ((k : ℝ) + 1))) k ((q i).piece (c i))) h1
  choose j hj using h2
  obtain ⟨j₀, hj₀⟩ := Finite.exists_infinite_fiber j
  obtain ⟨ψ, hψ, hψj⟩ := extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 hj₀))
  have h3 : ∀ k, NearChart (𝒞.Xc j₀) (ball (𝒞.Xc j₀).center (1 / ((ψ k : ℝ) + 1))) (ψ k) ((q (φ (ψ k))).piece (c (φ (ψ k)))) := fun k => by
    have h4 : j (ψ k) = j₀ := hψj k
    have := hj (ψ k)
    rwa [h4] at this
  choose r hrU hrO e he using h3
  obtain ⟨Φ₀, -⟩ := (𝒞.Xc j₀).exists_isoCenter
  refine ⟨𝒞.P j₀, φ ∘ ψ, hφ.comp hψ, 𝒞.Xc j₀, r, hrO, fun k => ψ k, ⟨Φ₀.trans (𝒞.Φc j₀).symm⟩, ?_, tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop, .of_forall fun k => ⟨e k, he k⟩⟩
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => (mem_ball.1 (hrU k)).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop))

end SFT
