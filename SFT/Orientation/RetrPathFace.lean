import SFT.Orientation.RetrPathPoint
import SFT.Orientation.GluedCentre
import SFT.Orientation.GlueConditionsRead
import SFT.Orientation.CondOnto

/-!
# One building for all inputs of the equation at a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

* **`FaceChart.exists_commonPoint_face`**: the path, the parameter `t` and the member `k` of `FaceChart.exists_commonPoint`, with the conditions on the point `p₀' = P(w_k, v₀)` which the comparison of the constraints and variations asks for: `p₀'` is in the domain of the chart and near the centre, its variation is `0`, its gluing parameters are those of `w_k` and different from `0`, and off the discs its map is that of the centre.
* `centCond_eq`: the second conditions of `exists_good_centre_levels` are `ChartData.centCond`.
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

open Perturbation BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

variable {x : a.S.A.Obj} {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u} {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C}
  {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)}

/-- The second conditions of `exists_good_centre_levels` are the levels and constraints `centCond`. -/
theorem centCond_eq (X : ChartData δ) (𝒜 : Ambient J (emC X.L)) (ju jv : Fin (X.B.top + 1)) (β : X.K.pts → Bool) (η : X.Srf.S → ℝ × (Fin X.N → ℝ)) :
    X.centCond 𝒜 ju jv β η = ((X.floorLev.lvl η ju, X.floorLev.lvl η jv), ((fun z : {z // β z = true} => (X.pointCon 𝒜).conF η z.1), (fun z : {z // β z = false} => (X.pointCon 𝒜).conF η z.1))) := rfl

/-- **One path and one building for all inputs.** `FaceChart.exists_commonPoint`, and the point `p₀' = P(w_k, v₀)` is in `O` and in the given neighbourhood `𝒱₁` of the centre, has the variation `0` and gluing parameters `≠ 0`, and off the discs its map is that of the centre. -/
theorem FaceChart.exists_commonPoint_face (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hB : ∀ m, T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V') (hc : (T.pt x).1 = T.i.X.center) {N : Set a.S.A.Obj} (hN : IsOpen N) (hx : x ∈ N)
    {κ : Type*} {w : κ → GlPar T.i.X} (hw : ∀ᶠ u in 𝓝 (0 : GlPar T.i.X), u.Pos → u ∈ range w)
    {y : GlPar T.i.X → (KSrc T.i.X 𝒜 h) 2} (hy : ∀ᶠ u in 𝓝[{u | ∀ m, 0 ≤ u.1 m}] (0 : GlPar T.i.X), projK (C.inv (T.i.X.retr.toFun (cenP T.i.X u))) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 2 (y u))
    {R : κ → Prop} (hR : ∀ᶠ k in comap w (𝓝 0), R k) {S : T.i.X.Sp 0 → Prop} (hS : ∀ᶠ p in 𝓝 T.i.X.center, S p)
    {Tr : ((Fin 1 → ℝ) → a.S.A.Obj) → ((Fin 1 → ℝ) → (KSrc T.i.X 𝒜 h) 1) → ℝ → Prop} (hTr : ∀ γ v, Fch.IsFloorPath (x := x) N γ v → ∀ᶠ t in 𝓝[>] (0 : ℝ), Tr γ v t) {U : Set (GlPar T.i.X)} (hU : U ∈ 𝓝 0) {𝒱₁ : Set (T.i.X.Sp 0)} (h𝒱₁ : 𝒱₁ ∈ 𝓝 T.i.X.center) :
    ∃ (γ : (Fin 1 → ℝ) → a.S.A.Obj) (v : (Fin 1 → ℝ) → (KSrc T.i.X 𝒜 h) 1) (t : ℝ) (k : κ), Fch.IsFloorPath (x := x) N γ v ∧ 0 < t ∧ w k ∈ U ∧ (w k).Pos ∧ (T.pt (γ (pt1 t))).1 = T.i.X.retr.toFun (cenP T.i.X (w k)) ∧
      (KSrc T.i.X 𝒜 h).incl 1 (y (w k)) = v (pt1 t) ∧ R k ∧ S (T.i.X.retr.toFun (cenP T.i.X (w k))) ∧ Tr γ v t ∧
      T.i.X.retr.toFun (cenP T.i.X (w k)) ∈ T.i.X.O ∧ T.i.X.retr.toFun (cenP T.i.X (w k)) ∈ 𝒱₁ ∧ (T.i.X.retr.toFun (cenP T.i.X (w k))).2 = 0 ∧ (T.i.X.retr.toFun (cenP T.i.X (w k))).1.1 = (w k).1 ∧ (T.i.X.retr.toFun (cenP T.i.X (w k))).1.2.1 = (w k).2 ∧
      (∀ l, (T.i.X.retr.toFun (cenP T.i.X (w k))).1.1 l ≠ 0) ∧ (∀ l, (T.i.X.retr.toFun (cenP T.i.X (w k))).1.2.1 l ≠ 0) ∧
      ∀ z, Change.OffDiscs T.i.X z → z ∉ T.i.X.B.punct → uOf (T.i.X.retr.toFun (cenP T.i.X (w k))) z = uOf T.i.X.center z := by
  have hE := tendsto_comap.eventually (f := w) (eventually_retr_cen h𝒱₁)
  obtain ⟨γ, v, t, k, h1, h2, h3, h4, h5, h6, ⟨h7, h7'⟩, h8, h9⟩ := Fch.exists_commonPoint hB hV hc hN hx hw hy (hR.and hE) hS hTr hU
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h7' fun m => (h4.1 m).le
  exact ⟨γ, v, t, k, h1, h2, h3, h4, h5, h6, h7, h8, h9, e1, e2, e3, e4, e5, fun l => by rw [e4]; exact (h4.1 l).ne', fun l => by rw [e5]; exact fun h0 => (h4.2 l).1.ne' (by rw [h0]; rfl), e6⟩


end SFT
