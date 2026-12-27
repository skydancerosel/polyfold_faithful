import SFT.Perturbation.EndDepth
import SFT.Building.BuildingConvergeParams
import SFT.Building.FiltrationLocal

/-!
# Visible limits: the definition and the statement

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 12.3 and §18.1 (perturbations which do not see the ends).

A sequence of buildings `c_n` *converges visibly* to a building `y` if `c_n` agrees with some `y_n → y` to depths `ℓ_n → ∞`: the domains are the same (surface, complex structure, nodes, marked points, punctures with their orbits, floors, angles), and the maps are the same, up to shifts of the floors,
off the parts `{s > ℓ_n}` at the free punctures and `{ℓ_n < s < R - ℓ_n}` in the necks at the interfaces of `y`. Nothing is hidden in the necks at the nodes inside the floors.

* **`VisibleLim c y`**: visible convergence, with the notion of depth of `EndDepth.lean`: `y` is the building at the centre of a chart `X`, `y_n = Ψ(p_n)`, `p_n → p₀`, and `c_n` agrees with `Ψ(p_n)` off `ChartData.deep p_n (discPart d X.B.punct ℓ_n)`, `d` the discs of the chart.
* `VisibleLim.of_tendsto`: limits in the space of stable buildings are visible limits; `VisibleLim.congr`, `VisibleLim.comp`.
* **`VisibleLimitsNear δ`**: the statement on visible limits. For a building `x` and a neighbourhood `V` of `x` there is a neighbourhood `M` of `x`, all of whose buildings have the invariants of `x` (area, Euler characteristic, number of the marked points, orbits at the free punctures), such that every visible
  limit *with the invariants of `x`* of a sequence in `M` lies in `V`.

**Remark: the condition on the invariants of the visible limit is needed.** Let `b` be a building of height one with a positive end at the orbit `P`, and `C` a cylinder of positive area from `P` to `P` (possible if `ω` is not exact; no equation is asked). Then `x = (b ; C)`, of height two, is stable. Glue `x` with
neck length `R_n → ∞`; this gives `c_n → x`. Replace the map of `c_n` beyond a depth `ℓ_n < R_n / 2 - 4`, `ℓ_n → ∞`, by the cylinder over `P`; this gives `y_n → b`, and `c_n` and `y_n` have the same domain and agree to depth `ℓ_n`. So `b` is a visible limit of `c_n`, and `c_n` lies in every neighbourhood of `x` for
large `n`; but `b` is not near `x`, since its area is smaller by the area of `C`. In the same way `(A ; C ; B)` has the visible limit `(A ; B)`; here the cylinder `C` is hidden in the neck at an interface. If the orbits at the free punctures are not counted to the domain, a cylinder `C` from `P` to another orbit will
do in the first example.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- The hidden part of `Ψ(p)` for the depth `L`: the parts `{s > L}` at the free punctures and `{L < s < R - L}` in the necks at the interfaces of the building at the centre. -/
abbrev ChartData.hidden {X : ChartData δ} (p : X.Sp 0) (L : ℝ) : Set (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S := ChartData.deep p (discPart X.𝓕.𝔅.chart X.B.punct L)

/-- **Visible convergence `c_n → y`**: `c_n` agrees with some `y_n = Ψ(p_n) → y` to depths `ℓ_n → ∞`, where `Ψ` is a chart with the building `y` at the centre. -/
def VisibleLim (c : ℕ → Building H 3 (δ.δ 0).δ) (y : Building H 3 (δ.δ 0).δ) : Prop :=
  ∃ (X : ChartData δ) (p : ℕ → X.Sp 0) (hp : ∀ i, p i ∈ X.O) (ℓ : ℕ → ℝ), Nonempty (Building.Iso (bld X.hB) y) ∧ Tendsto p atTop (𝓝 X.center) ∧ Tendsto ℓ atTop atTop ∧
    ∀ᶠ i in atTop, ∃ e : (ChartData.glued (p i) (hp i)).dom.Iso (c i).dom, BuildingData.AgreesAlong e (ChartData.glued (p i) (hp i)).data (c i).data (ChartData.hidden (p i) (ℓ i))

namespace VisibleLim

variable {c : ℕ → Building H 3 (δ.δ 0).δ} {y : Building H 3 (δ.δ 0).δ}

/-- Subsequences. -/
theorem comp (h : VisibleLim c y) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : VisibleLim (c ∘ φ) y := by
  obtain ⟨X, p, hp, ℓ, h1, h2, h3, h4⟩ := h
  exact ⟨X, p ∘ φ, fun i => hp _, ℓ ∘ φ, h1, h2.comp hφ, h3.comp hφ, hφ.eventually h4⟩

/-- Visible convergence depends on the isomorphism classes only. -/
theorem congr (h : VisibleLim c y) {c' : ℕ → Building H 3 (δ.δ 0).δ} {y' : Building H 3 (δ.δ 0).δ} (hc : ∀ᶠ i in atTop, Nonempty (Building.Iso (c i) (c' i))) (hy : Nonempty (Building.Iso y y')) : VisibleLim c' y' := by
  obtain ⟨X, p, hp, ℓ, ⟨f⟩, h2, h3, h4⟩ := h
  obtain ⟨g⟩ := hy
  refine ⟨X, p, hp, ℓ, ⟨f.trans g⟩, h2, h3, ?_⟩
  filter_upwards [h4, hc] with i ⟨e, he⟩ ⟨f'⟩
  refine ⟨e.trans f'.φ, (he.trans (f'.agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt ∅)).mono ?_⟩
  exact union_subset Subset.rfl fun _ h => absurd h (notMem_empty _)

/-- **Limits in the space of stable buildings are visible limits.** -/
theorem of_tendsto [CompactSpace Q] (h : Tendsto (fun i => buildingClass δ (c i)) atTop (@nhds _ (orbitTop (buildingsData δ).compatible (buildingsData δ).cover) (buildingClass δ y))) : VisibleLim c y := by
  obtain ⟨X, hX, ⟨g⟩, -⟩ := y.exists_full_chartData_area δ
  let _inst := orbitTop (buildingsData δ).compatible (buildingsData δ).cover
  obtain ⟨Φc, -⟩ := X.exists_isoCenter
  let Ψ : (buildingUniformizers δ fun _ => True).Unif := ⟨X.uniformizer hX, _, ChartData.uniformizer_isAt hX X.centerPt, X, hX, trivial, rfl⟩
  have h1 : ∀ k : ℕ, ∀ᶠ i in atTop, ∃ q : X.Space, q.down.1 ∈ ball X.center (1 / ((k : ℝ) + 1)) ∧ Nonempty (Building.Iso (ChartData.glued q.down.1 q.down.2) (c i)) := fun k => by
    have h2 : IsOpen {q : X.Space | q.down.1 ∈ ball X.center (1 / ((k : ℝ) + 1))} := isOpen_ball.preimage (continuous_subtype_val.comp Homeomorph.ulift.continuous)
    have h3 := isOpen_image_orbitTop (buildingsData δ).compatible (buildingsData δ).cover Ψ h2
    have h4 : buildingClass δ y ∈ (fun q => (buildings δ).π (Ψ.1.obj q)) '' {q : X.Space | q.down.1 ∈ ball X.center (1 / ((k : ℝ) + 1))} :=
      ⟨X.centerPt, mem_ball_self (by positivity), ((buildingClass_eq_iff _).2 ⟨g.symm.trans Φc⟩).symm⟩
    filter_upwards [h.eventually (h3.mem_nhds h4)] with i ⟨q, hq, hq'⟩
    obtain ⟨Θ⟩ := (buildingClass_eq_iff _).1 hq'.symm
    exact ⟨q, hq, ⟨Θ.symm⟩⟩
  obtain ⟨φ, hφ, hφ'⟩ := exists_seq_of_forall_eventually h1
  classical
  let q : ℕ → X.Space := fun i => if h : ∃ q : X.Space, q.down.1 ∈ ball X.center (1 / ((φ i : ℝ) + 1)) ∧ Nonempty (Building.Iso (ChartData.glued q.down.1 q.down.2) (c i)) then h.choose else X.centerPt
  have h5 : ∀ᶠ i in atTop, (q i).down.1 ∈ ball X.center (1 / ((φ i : ℝ) + 1)) ∧ Nonempty (Building.Iso (ChartData.glued (q i).down.1 (q i).down.2) (c i)) := by
    filter_upwards [hφ'] with i hi
    have e : q i = hi.choose := dif_pos hi
    rw [e]; exact hi.choose_spec
  refine ⟨X, fun i => (q i).down.1, fun i => (q i).down.2, fun i => (i : ℝ), ⟨g⟩, ?_, tendsto_natCast_atTop_atTop, ?_⟩
  · exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) (h5.mono fun i hi => (mem_ball.1 hi.1).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ))
  · filter_upwards [h5] with i hi
    obtain ⟨Θ⟩ := hi.2
    exact ⟨Θ.φ, Θ.agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt _⟩

/-- An example: a constant sequence. -/
theorem const [CompactSpace Q] (y : Building H 3 (δ.δ 0).δ) : VisibleLim (fun _ => y) y :=
  of_tendsto (by let _inst := orbitTop (buildingsData δ).compatible (buildingsData δ).cover; exact tendsto_const_nhds)

end VisibleLim

variable (δ) in
/-- **The statement on visible limits in one class.** For every building `x` and every open set `V` of classes with `[x] ∈ V` there is an open set `M` with `[x] ∈ M` whose buildings have the invariants of `x`, such that every visible limit `y` of a sequence in `M` which has the invariants of `x` satisfies
`[y] ∈ V`. The invariants `Building.inv` are the area, the Euler characteristic, the number of the marked points, and the orbits at the free punctures; equality of the type and of the area implies equality of the invariants. -/
def VisibleLimitsNear [CompactSpace Q] : Prop :=
  ∀ (x : Building H 3 (δ.δ 0).δ) (V : Set (buildings δ).OrbitSpace), IsOpen[orbitTop (buildingsData δ).compatible (buildingsData δ).cover] V → buildingClass δ x ∈ V →
    ∃ M : Set (buildings δ).OrbitSpace, IsOpen[orbitTop (buildingsData δ).compatible (buildingsData δ).cover] M ∧ buildingClass δ x ∈ M ∧
      (∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ M → α.inv = x.inv) ∧
      ∀ (c : ℕ → Building H 3 (δ.δ 0).δ) (y : Building H 3 (δ.δ 0).δ), (∀ i, buildingClass δ (c i) ∈ M) → VisibleLim c y → y.inv = x.inv → buildingClass δ y ∈ V

end SFT
