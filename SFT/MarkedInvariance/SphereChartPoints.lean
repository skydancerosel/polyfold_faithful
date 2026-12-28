import SFT.MarkedInvariance.SphereParam
import SFT.Marked.PerturbationOver
import SFT.Marked.FaceFloors

/-!
# The solutions in a chart which is adapted to the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§2.4, 13.2 and 15.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13.2 and 14.

* `ChartData.measurableSet_O`: the parameters of a chart form a Borel set.
* **`ChartData.IsSphereChart.exists_const_glued`**: at a solution the map has one value `(a, ι(q))` on the sphere.
* **`ChartData.IsSphereChart.nonempty_iso_glued_rep`**: the building at the parameter with the replaced value is the building with the replaced sphere.
* `KernelBranching.pos_of_mem_M`: the points of the sheets are solutions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.SBLocalization Polyfold.MPolyfold
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 EpGroupoid

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem Building ChartData StrongPolyfoldBundle SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [T2Space Q]

/-- **The parameters of a chart form a Borel set.** -/
theorem ChartData.measurableSet_O (X : ChartData δ) : @MeasurableSet (X.Sp 0) (borel _) X.O := by
  let _ : MeasurableSpace (X.Sp 0) := borel _
  have _ : BorelSpace (X.Sp 0) := ⟨rfl⟩
  obtain ⟨W, hW, hWe⟩ := X.retr.relOpen.relOpen
  have hC : IsClosed {p : X.Sp 0 | ∀ m, 0 ≤ p.1.1 m} := by
    rw [setOf_forall]
    exact isClosed_iInter fun m => isClosed_le continuous_const ((continuous_apply m).comp (continuous_fst.comp continuous_fst))
  have hU : MeasurableSet X.retr.U := hWe ▸ hW.measurableSet.inter hC.measurableSet
  have hc : ContinuousOn (fun p => X.retr p - p) X.retr.U := (IsSc0.continuousOn_base (X.retr.isScSmooth 0)).sub continuousOn_id
  obtain ⟨F, hF, hFe⟩ := continuousOn_iff_isClosed.1 hc {0} isClosed_singleton
  have h1 : X.O = F ∩ X.retr.U := by
    rw [← hFe]
    ext p
    refine (X.retr.mem_retract_iff).trans ?_
    rw [and_comm]
    exact and_congr_left fun _ => sub_eq_zero.symm
  rw [h1]
  exact hF.measurableSet.inter hU

/-- Isomorphic buildings have the same number of floors. -/
theorem Building.Iso.top_eq [CompactSpace Q] {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) : α.data.top = β.data.top := le_antisymm f.top_le f.symm.top_le

namespace ChartData.IsSphereChart

variable {X : ChartData δ} {j : Fin (X.B.top + 1)} (hX : X.IsSphereChart j) [CompactSpace Q] [HasProperEmbedding E Q]

include hX

/-- The glued building has a marked sphere, with the image of the sphere of the chart. -/
theorem marked_glued {p : X.Sp 0} (hp : p ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (glued p hp).data.u) : (glued p hp).IsMarked := (isMarked_glued hp ha).2 hX.marked

/-- **At a solution the map has one value `(a, ι(q))` on the sphere.** -/
theorem exists_const_glued {p : X.Sp 0} (hp : p ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (glued p hp).data.u) (hz : SphereZero (glued p hp).cr) :
    ∃ q : Q, (∀ y ∈ X.sph, evCLM X y p = (hX.levCLM p, X.L.emb q)) ∧ (glued p hp).HasMarkValue q := by
  have hm := hX.marked_glued hp ha
  have hs := hX.sphereSet_glued hp ha
  obtain ⟨c, q, h1, h2⟩ := hm.exists_const hz
  have h3 : ∀ y ∈ X.sph, evCLM X y p = (c - gluedShift p.1.1 j, X.L.emb q) := fun y hy => by
    have g1 : pr p y ∈ (glued p hp).sphereSet := by rw [hs]; exact ⟨y, hy, rfl⟩
    have g2 := (glueMap_core X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) X.hβ p.1 (hX.mem_core p hy)).trans (shiftedMap_apply X.𝓕.𝔅 X.L p.1 (hX.marked.notMem_punct hy))
    have g3 := congrArg Prod.fst g2
    rw [hX.levelPart.floor y hy] at g3
    have g4 : c = (mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y).1 + gluedShift p.1.1 j := (h1 _ g1).symm.trans g3
    have g5 := (emb_glued hp (hX.mem_dom p hy) (hX.marked.notMem_punct hy)).trans (congrArg Prod.snd g2)
    rw [h2 _ g1] at g5
    rw [← hX.mapOf_eq_ev p hy]
    exact Prod.ext (eq_sub_of_add_eq g4.symm) g5.symm
  refine ⟨q, fun y hy => (h3 y hy).trans ?_, fun x hx => h2 x (mark_subset_sphereSet hx)⟩
  rw [hX.levCLM_of_const h3]

/-- The value of the sphere in the chart. -/
theorem emb_of_hasMarkValue {p : X.Sp 0} (hp : p ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (glued p hp).data.u) {q : Q} (hq : (glued p hp).HasMarkValue q) {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.sphereMark) :
    (evCLM X z p).2 = X.L.emb q := by
  have h1 : pr p z ∈ (glued p hp).data.sphereMark := by rw [sphereMark_glued hp ha]; exact ⟨z, hz, rfl⟩
  rw [← hq _ h1]
  exact (emb_glued_mark hp hz.1).symm

/-- **The building at the parameter with the replaced value** is the building with the replaced sphere. -/
theorem nonempty_iso_glued_rep {p : X.Sp 0} (hp : p ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (glued p hp).data.u) (q : Q) (hp' : hX.rep q p ∈ X.O) (h : (glued p hp).IsMarked) :
    Nonempty (Building.Iso ((glued p hp).setSphere h q) (glued (hX.rep q p) hp')) := by
  have hs := hX.sphereSet_glued hp ha
  obtain ⟨f, -⟩ := exists_iso_replL (q := q) (x := p.1) (a₁ := X.B.a) (u₁ := X.B.u) (a₂ := X.B.a) (u₂ := X.B.u) hX.levelPart X.hβ (X.𝓕.agrees_parO p) X.hB X.hB hX.exists_piece.choose_spec (fun _ _ => rfl) (isBuilding_self hp)
    (isBuilding_self hp') h hs (hX.sphereLevel_glued hp hs h)
  exact ⟨f⟩

end ChartData.IsSphereChart

/-- **The points of the sheets are solutions.** -/
theorem _root_.Polyfold.SBLocalization.KernelBranching.pos_of_mem_M {A : SEP} {f : A.Obj → A.W} {Λ : A.W → ℚ≥0} {x : A.Obj} (K : KernelBranching A f Λ x) (hf : IsSection A.P f) {i : K.ι} {z : A.Obj} (hz : z ∈ K.M i) : 0 < Λ (f z) := by
  classical
  rw [K.M_eq] at hz
  have h1 : A.P (f z) = z := hf z
  rw [K.isLocalRep.2.2.2 (f z) (by rw [h1]; exact K.U_subset hz.1)]
  refine lt_of_lt_of_le (K.isLocalRep.1 (K.idx i)) ?_
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun l => if f z = K.sAll l (A.P (f z)) then K.σAll l else 0) (fun l _ => zero_le) (Finset.mem_univ (K.idx i)))
  rw [if_pos (by rw [h1]; exact hz.2)]

end SFT
