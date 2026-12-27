import SFT.Invariance.MarkedOpen
import SFT.Invariance.MarkedBlock
import SFT.Perturbation.OneFloorNear
import SFT.Perturbation.ProductPositionTrivAt

/-!
# The floor of the marked sphere along a stratum

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), 13.6 and §18.3.

* `ChartTriv.eventually_zero_iff`: near an object `x` the objects with the degeneracy index of `x` have the same interfaces as `x`: at an interface of the centre of the chart something is glued for `y` if and only if it is for `x`.
* **`eventually_sphereFloor`**: near an object over a building with a marked sphere the floor of the marked sphere is the same for all objects with the same degeneracy index.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology Filter
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface BuildingDisks ChartData Building SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [HasProperEmbedding E Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartTriv

variable {𝒞 : ChartData δ → Prop} {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.Obj} (T : ChartTriv a x)

/-- **The interfaces along a stratum.** -/
theorem eventually_zero_iff : ∀ᶠ y in 𝓝 x, a.S.A.X.PObj.degIndex y = a.S.A.X.PObj.degIndex x → ∀ m, (T.pt y).1.1.1 m = 0 ↔ (T.pt x).1.1.1 m = 0 := by
  have hV : T.V ∈ 𝓝 x := T.iso.base.isOpen_source.mem_nhds T.mem
  have h2 : ContinuousAt T.ψ x := T.iso.base.isScSmoothOn.continuousOn.continuousAt hV
  have h3 : ∀ m, ContinuousAt (fun y => (T.pt y).1.1.1 m) x := fun m =>
    ((continuous_apply m).comp (continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown)))).continuousAt.comp (f := T.ψ) h2
  have h4 : ∀ᶠ y in 𝓝 x, ∀ m, (T.pt x).1.1.1 m ≠ 0 → (T.pt y).1.1.1 m ≠ 0 := eventually_all.2 fun m => by
    by_cases h : (T.pt x).1.1.1 m = 0
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · exact ((h3 m).eventually_ne h).mono fun _ h' _ => h'
  filter_upwards [hV, h4] with y hy h5 hd
  rw [T.degIndex_eq hy, T.degIndex_eq T.mem, T.i.X.polyfold_isTame.2, T.i.X.polyfold_isTame.2] at hd
  have h6 : (Finset.univ.filter fun m => (T.ψ y).down.1.1.1 m = 0) = Finset.univ.filter fun m => (T.ψ x).down.1.1.1 m = 0 :=
    Finset.eq_of_subset_of_card_le (fun m hm => Finset.mem_filter.2 ⟨Finset.mem_univ _, not_not.1 fun h => h5 m h (Finset.mem_filter.1 hm).2⟩) hd.ge
  intro m
  have h7 := Finset.ext_iff.1 h6 m
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h7

/-- **The floor of the marked sphere along a stratum**, in a chart. -/
theorem eventually_sphereFloor (hx : (T.bld x).IsMarked) : ∀ᶠ y in 𝓝 x, a.S.A.X.PObj.degIndex y = a.S.A.X.PObj.degIndex x → (T.bld y).sphereFloor = (T.bld x).sphereFloor := by
  filter_upwards [T.eventually_zero_iff] with y hy hd
  have hfl : ∀ {z : a.S.A.Obj} {s}, s ∈ T.i.X.B.mark → (T.bld z).data.floor (ChartData.pr (X := T.i.X) (T.pt z).1 s) = floorIndex (T.pt z).1.1.1 (T.i.X.B.floor s) := fun {z s} hs =>
    ChartData.floor_glued (T.pt z).2 (MultiDisks.core_subset_dom (T.i.X.𝓕.𝔅.free_subset_core _ (Or.inl (Or.inr hs))))
  have hm : ∀ z : a.S.A.Obj, (T.bld z).data.mark = ChartData.pr (X := T.i.X) (T.pt z).1 '' T.i.X.B.mark := fun z => rfl
  have hne : (T.bld y).data.mark.Nonempty := by
    obtain ⟨w, hw, -⟩ := hx.exists_sphere le_rfl (δ.δ 0).pos
    obtain ⟨s, hs, -⟩ := (hm x).subset hw
    exact ⟨_, (hm y).superset ⟨s, hs, rfl⟩⟩
  obtain ⟨s, hs, hs'⟩ := (hm y).subset hne.some_mem
  rw [sphereFloor, dif_pos hne, ← hs', hfl hs, ← hx.floor_eq ((hm x).superset ⟨s, hs, rfl⟩), hfl hs]
  exact congrArg Finset.card (Finset.filter_congr fun m _ => and_congr_right fun _ => hy hd m)

end ChartTriv

/-- **The floor of the marked sphere is constant along the strata**: near an object `x` over a building with a marked sphere, all objects with the degeneracy index of `x` have the marked sphere on the same floor. -/
theorem eventually_sphereFloor {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x) (hx : R.g x ∈ markedSet δ) :
    ∀ᶠ y in 𝓝 x, R.S.A.X.PObj.degIndex y = R.S.A.X.PObj.degIndex x → (T.bld y).sphereFloor = (T.bld x).sphereFloor :=
  T.eventually_sphereFloor (mem_markedSet.1 ((buildingClass_bld T T.mem).symm ▸ hx))

end SFT
