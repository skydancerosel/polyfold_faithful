import SFT.Orientation.RetrPathCommon

/-!
# One path and one building for all statements near a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

The statements which compare a building with the curves near it hold "for small parameters", with three meanings of "small": along the parameter `t` of a path which starts at the building (the transport of orientations), along the family `w` of the gluing parameters (the readings by stabilizations), and near the centre in the space of the chart (the comparison
of the variations and constraints). `FaceChart.exists_commonPoint` gives one path, one `t` and one member `k` of the family for which all three hold, and the building of `γ(t)` is the one at `P(w_k, v₀)`. The statement on the transport is a hypothesis for all paths, as `ChartTriv.eventually_transport_eq` gives it; so its path of operators is the one of this `γ(t)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient)
open SFT.RetractBundle (trRetr)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

variable {x : a.S.A.Obj} {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u} {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C}
  {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)}

/-- **The paths of `ChartTriv.exists_floorPath_smooth`**: from `x` in the open set `N`, with the coordinates `v`, with one floor and no nodes for `t > 0`. -/
def FaceChart.IsFloorPath (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (N : Set a.S.A.Obj) (γ : (Fin 1 → ℝ) → a.S.A.Obj) (v : (Fin 1 → ℝ) → (KSrc T.i.X 𝒜 h) 1) : Prop :=
  (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj γ ∧ (∀ q, γ q ∈ T.V) ∧ (∀ q, (T.pt (γ q)).1 ∈ Fch.N) ∧ (∀ q, γ q ∈ a.S.A.X.PObj.smoothSet) ∧
    (∀ q, projK (C.inv (T.pt (γ q)).1) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 (v q)) ∧ IsScSmooth (E := rnSc 1) (F := KSrc T.i.X 𝒜 h) univ (fun q => (KSrc T.i.X 𝒜 h).toBase 1 (v q)) ∧ v (pt1 0) = 0 ∧ (∀ t : ℝ, 0 < t → v (pt1 t) ∈ rayPts (trU Fch.r)) ∧
    γ (pt1 0) = x ∧ (∀ q, γ q ∈ N) ∧ ∀ t : ℝ, 0 < t → γ (pt1 t) ∈ floorSet a

/-- **One path and one building for all statements.** Let `R` hold for the small members of the family `w`, `S` for the points near the centre, and `Tr γ v t` for every path `γ` with coordinates `v` and all small `t > 0`. For every neighbourhood `U` of `0` there are a path `γ`, `t > 0` and a member `k` of the family with `w k ∈ U` positive, such that the building of `γ(t)` is the one at
`P(w_k, v₀)`, with the coordinates `v(t) = y(w_k)`, and `R k`, `S (P(w_k, v₀))` and `Tr γ v t` hold. -/
theorem FaceChart.exists_commonPoint (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hB : ∀ m, T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V') (hc : (T.pt x).1 = T.i.X.center) {N : Set a.S.A.Obj} (hN : IsOpen N) (hx : x ∈ N)
    {κ : Type*} {w : κ → GlPar T.i.X} (hw : ∀ᶠ u in 𝓝 (0 : GlPar T.i.X), u.Pos → u ∈ range w)
    {y : GlPar T.i.X → (KSrc T.i.X 𝒜 h) 2} (hy : ∀ᶠ u in 𝓝[{u | ∀ m, 0 ≤ u.1 m}] (0 : GlPar T.i.X), projK (C.inv (T.i.X.retr.toFun (cenP T.i.X u))) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 2 (y u))
    {R : κ → Prop} (hR : ∀ᶠ k in comap w (𝓝 0), R k) {S : T.i.X.Sp 0 → Prop} (hS : ∀ᶠ p in 𝓝 T.i.X.center, S p)
    {Tr : ((Fin 1 → ℝ) → a.S.A.Obj) → ((Fin 1 → ℝ) → (KSrc T.i.X 𝒜 h) 1) → ℝ → Prop} (hTr : ∀ γ v, Fch.IsFloorPath (x := x) N γ v → ∀ᶠ t in 𝓝[>] (0 : ℝ), Tr γ v t) {U : Set (GlPar T.i.X)} (hU : U ∈ 𝓝 0) :
    ∃ (γ : (Fin 1 → ℝ) → a.S.A.Obj) (v : (Fin 1 → ℝ) → (KSrc T.i.X 𝒜 h) 1) (t : ℝ) (k : κ), Fch.IsFloorPath (x := x) N γ v ∧ 0 < t ∧ w k ∈ U ∧ (w k).Pos ∧ (T.pt (γ (pt1 t))).1 = T.i.X.retr.toFun (cenP T.i.X (w k)) ∧
      (KSrc T.i.X 𝒜 h).incl 1 (y (w k)) = v (pt1 t) ∧ R k ∧ S (T.i.X.retr.toFun (cenP T.i.X (w k))) ∧ Tr γ v t := by
  obtain ⟨γ, v, τ, h1, h2, h3, -, h5⟩ := Fch.exists_commonPath hB hV hc hN hx hw hy
  obtain ⟨t, ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := ((((h3.eventually hR).and (h3.eventually (preimage_mem_comap hU))).and (h5.eventually hS)).and (hTr γ v h1)).and self_mem_nhdsWithin |>.exists
  obtain ⟨b1, b2, b3⟩ := h2 t a5
  exact ⟨γ, v, t, τ t, h1, a5, a2, b1, b2, b3, a1, b2 ▸ a3, a4⟩

end SFT
