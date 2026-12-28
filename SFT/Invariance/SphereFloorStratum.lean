import SFT.Invariance.MarkedOpen
import SFT.Invariance.MarkedBlock
import SFT.Invariance.AreaTriv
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

/-- **The floor of the marked sphere along a stratum**, in a chart in which the parts of the buildings near `x` have the areas of those at the centre. -/
theorem eventually_sphereFloor (hx : (T.bld x).IsMarked) (hA : ∀ᶠ y in 𝓝 x, SameAreas (T.i.X.𝓕.agrees_parO (T.pt y).1) H T.i.X.B.u (T.bld y).data.u) : ∀ᶠ y in 𝓝 x, a.S.A.X.PObj.degIndex y = a.S.A.X.PObj.degIndex x → (T.bld y).sphereFloor = (T.bld x).sphereFloor := by
  filter_upwards [T.eventually_zero_iff, hA] with y hy hAy hd
  have hfl : ∀ {z : a.S.A.Obj} {s}, s ∈ T.i.X.B.sphereMark → (T.bld z).data.floor (ChartData.pr (X := T.i.X) (T.pt z).1 s) = floorIndex (T.pt z).1.1.1 (T.i.X.B.floor s) := fun {z s} hs =>
    ChartData.floor_glued (T.pt z).2 (MultiDisks.core_subset_dom (T.i.X.𝓕.𝔅.free_subset_core _ (Or.inl (Or.inr hs.1))))
  have hm : ∀ {z : a.S.A.Obj}, SameAreas (T.i.X.𝓕.agrees_parO (T.pt z).1) H T.i.X.B.u (T.bld z).data.u → (T.bld z).data.sphereMark = ChartData.pr (X := T.i.X) (T.pt z).1 '' T.i.X.B.sphereMark := fun h => ChartData.sphereMark_glued _ h
  have hne : (T.bld y).data.sphereMark.Nonempty := by
    obtain ⟨w, hw, -⟩ := hx.exists_sphere le_rfl (δ.δ 0).pos
    obtain ⟨s, hs, -⟩ := (hm hA.self_of_nhds).subset hw
    exact ⟨_, (hm hAy).superset ⟨s, hs, rfl⟩⟩
  obtain ⟨s, hs, hs'⟩ := (hm hAy).subset hne.some_mem
  rw [sphereFloor, dif_pos hne, ← hs', hfl hs, ← hx.floor_eq ((hm hA.self_of_nhds).superset ⟨s, hs, rfl⟩), hfl hs]
  exact congrArg Finset.card (Finset.filter_congr fun m _ => and_congr_right fun _ => hy hd m)

end ChartTriv

/-- **The floor of the marked sphere is constant along the strata**: near an object `x` over a building with a marked sphere, all objects with the degeneracy index of `x` have the marked sphere on the same floor. -/
theorem eventually_sphereFloor {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x) (hx : R.g x ∈ markedSet δ) :
    ∀ᶠ y in 𝓝 x, R.S.A.X.PObj.degIndex y = R.S.A.X.PObj.degIndex x → (T.bld y).sphereFloor = (T.bld x).sphereFloor := by
  obtain ⟨T', -, -, V, hV, hVo, hxV, hA⟩ := exists_triv_sameAreas R x
  have key : ∀ {y : R.S.A.Obj}, y ∈ T.V → y ∈ T'.V → (T'.bld y).IsMarked → (T.bld y).sphereFloor = (T'.bld y).sphereFloor := fun {y} h1 h2 h3 => by
    obtain ⟨f⟩ := buildingClass_eq.1 ((buildingClass_bld T' h2).trans (buildingClass_bld T h1).symm)
    obtain ⟨z, hz⟩ : (T'.bld y).data.sphereMark.Nonempty := nonempty_of_ncard_ne_zero (by rw [h3.marks]; norm_num)
    rw [← (h3.iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt).floor_eq (f.sphereMark.subset ⟨z, hz, rfl⟩), ← h3.floor_eq hz, f.floor]
  have hm : (T'.bld x).IsMarked := mem_markedSet.1 ((buildingClass_bld T' T'.mem).symm ▸ hx)
  have h4 : ∀ᶠ y in 𝓝 x, (T'.bld y).IsMarked := by
    filter_upwards [((isClopen_markedSet (δ := δ)).2.preimage (continuous_g R)).mem_nhds hx, hVo.mem_nhds hxV] with y h5 h6
    exact mem_markedSet.1 ((buildingClass_bld T' (hV h6)).symm ▸ h5)
  filter_upwards [T'.eventually_sphereFloor hm (Filter.mem_of_superset (hVo.mem_nhds hxV) hA), h4, T.iso.base.isOpen_source.mem_nhds T.mem, hVo.mem_nhds hxV] with y h5 h6 h7 h8 hd
  rw [key h7 (hV h8) h6, key T.mem T'.mem hm, h5 hd]

end SFT
