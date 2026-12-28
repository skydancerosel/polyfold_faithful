import SFT.Orientation.PointContinuous

/-!
# Trivializations with constant areas near the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 12.

* `ChartTriv.tendsto_pt`: the parameter of an object is continuous at the centre of a trivialization.
* **`exists_triv_area_tendsto`**: a chart centred at a given object, near whose centre the areas of the parts are constant.
* **`exists_triv_sameAreas`**: a trivialization at `x` and an open neighbourhood of `x`, for whose objects the parts of the glued building have the areas of the parts of the building at the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open Building ChartData SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

variable {𝒞 : ChartData δ → Prop} {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞} {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

/-- The parameter of an object is continuous at the centre of the trivialization. -/
theorem ChartTriv.tendsto_pt {x : a.S.A.Obj} (T : ChartTriv a x) : Tendsto (fun y => (T.pt y).1) (𝓝 x) (𝓝 (T.pt x).1) := by
  have h1 : ContinuousAt T.ψ x := T.iso.base.isScSmoothOn.continuousOn.continuousAt (T.iso.base.isOpen_source.mem_nhds T.mem)
  exact (continuous_subtype_val.comp continuous_uliftDown).continuousAt.comp h1

variable (a) in
/-- A chart centred at `x` with constant areas of the parts near the centre, and the parameters near `x` tend to the centre. -/
theorem exists_triv_area_tendsto (x : a.S.A.Obj) : ∃ T : ChartTriv a x, (T.pt x).1 = T.i.X.center ∧ T.i.X.AreaNear ∧ Tendsto (fun y => (T.pt y).1) (𝓝 x) (𝓝 T.i.X.center) := by
  obtain ⟨T, h0, hA⟩ := exists_triv_area_at a x
  have hc : (T.pt x).1 = T.i.X.center := congrArg (fun q => q.down.1) h0
  have ht := T.tendsto_pt
  rw [hc] at ht
  exact ⟨T, hc, hA, ht⟩

variable (a) in
/-- **A chart centred at `x` and an open neighbourhood `V` of `x`** in the domain of the trivialization, over which the parts of the glued buildings have the areas of the parts of the building at the centre. -/
theorem exists_triv_sameAreas (x : a.S.A.Obj) : ∃ T : ChartTriv a x, (T.pt x).1 = T.i.X.center ∧ T.i.X.AreaNear ∧ ∃ V ⊆ T.V, IsOpen V ∧ x ∈ V ∧
    ∀ y ∈ V, SameAreas (T.i.X.𝓕.agrees_parO (T.pt y).1) H T.i.X.B.u (glued (T.pt y).1 (T.pt y).2).data.u := by
  obtain ⟨T, hc, hA, ht⟩ := exists_triv_area_tendsto a x
  obtain ⟨V, h1, h2, h3⟩ := mem_nhds_iff.1 (inter_mem (ht.eventually hA) (T.iso.base.isOpen_source.mem_nhds T.mem))
  exact ⟨T, hc, hA, V, fun y hy => (h1 hy).2, h2, h3, fun y hy => (h1 hy).1 _⟩

/-- A chart centred at `x` with constant areas of the parts near the centre; the centre has no interfaces if `x` is not in the boundary. -/
theorem ChartTriv.top_eq_zero {x : a.S.A.Obj} (T : ChartTriv a x) (hT : T.ψ x = T.i.X.centerPt) (hx : x ∉ a.S.A.X.PObj.boundary) : T.i.X.B.top = 0 := by
  have h1 : ∀ (p : T.i.X.Sp 0) (hp : p ∈ T.i.X.O), p = T.i.X.center → (glued p hp).data.top = T.i.X.B.top := by
    rintro _ hp rfl
    obtain ⟨Φ, -⟩ := T.i.X.exists_isoCenter
    first | exact Φ.top | exact Φ.top.symm
  have h2 : ¬ 0 < (T.bld x).data.top := fun h => hx ((T.rep T.mem).mem_boundary_iff.2 h)
  exact (h1 _ (T.pt x).2 (congrArg (fun q => q.down.1) hT)).symm.trans (Nat.eq_zero_of_not_pos h2)

end SFT
