import SFT.Orientation.VariationsFaceTheta
import SFT.Orientation.VariationsFaceCon
import SFT.Orientation.BreakSliceExample
import SFT.Orientation.GermChart

/-!
# The variations and constraints at a glued building exist

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The comparison of the orientations at a building `x` with two floors and at a building `y` with one floor near `x` (`blockInputs_of_break`) uses variations `𝒱` of the domain of `y` for the points which are kept, and coordinates `c`, `c'` on the solutions of the constraints of `y`: those which are kept, and all of them.

* **`CentreSetup.NearFaceCon.hasCuts`**: these data exist under the conditions `NearFaceCon`, and the punctures of `y` are among the marked points of both variations.
* **`ChartData.eventually_cuts`**: near a building with separated trivial cylinders and constant areas, for every glued building `y`, all choices `S` at `y` and all changes `C` of the charts, the building `y` has no trivial cylinders, and the conditions `NearFaceCon` and these data hold for every floor `j`. The neighbourhood depends only on the chart, so the condition can be used in `ChartTriv.exists_commonPoint_transport`.
* `GermChart.eventually_cuts`: the same for the choices at a germ.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section All

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}

section Point

variable {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} {S : CentreSetup a 𝔉 bp hy₀}
  {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} {C : Perturbation.Change S.T.i.X X' hp' Φ₀}
  {hc : S.T.i.X.floorLev.cyl = ∅} {j : Fin (X'.B.top + 1)} [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S]

variable (S C hc j) in
/-- **The variations and the constraints at `y`**: the punctures of `y` are among the points which are kept and among the marked points of the glued surface; there are variations `𝒱` of the domain for the points which are kept, and coordinates on the solutions of the constraints which are kept (`c`, for the variations `𝒱`) and of all constraints (`c'`, for the variations of the glued surface). -/
def CentreSetup.HasCuts : Prop :=
  (endSystem δ S.T.i.X.hB).pts ⊆ S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt ∧
  (endSystem δ S.T.i.X.hB).pts ⊆ C.glIso.φ ⁻¹' {x | x.2 ∈ ((X'.𝓕.T.F x.1).surf .exponential (X'.𝓕.parO p₀' x.1)).Z} ∧
  ∃ (k : ℕ) (_ : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt) (EuclideanSpace ℝ (Fin k)))
    (X₁ : Type) (_ : NormedAddCommGroup X₁) (_ : NormedSpace ℝ X₁) (_ : CompleteSpace X₁) (_ : ConstraintCut ((S.glCon C hc X'.keptF_subset X'.lev_keptF j).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 (EuclideanSpace ℝ (Fin k))) X₁)
    (X₂ : Type) (_ : NormedAddCommGroup X₂) (_ : NormedSpace ℝ X₂) (_ : CompleteSpace X₂),
    Nonempty (ConstraintCut (conFree (V' := NeckVars X'.𝓕 p₀') S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (S.glFree C X'.cylF X'.cylF_subset)) X₂)

set_option maxHeartbeats 1600000 in
/-- **They exist** under the conditions near the face. -/
theorem CentreSetup.NearFaceCon.hasCuts (h : S.NearFaceCon C hc j) : S.HasCuts C hc j := by
  classical
  have h0 := S.T.i.X.pts_subset_specialPts
  obtain ⟨k, ⟨𝒱⟩⟩ := exists_domainVar (X := S.T.i.X.Srf) h.finite
  obtain ⟨c, -⟩ := ConstraintCut.exists_ofKer ((S.glCon C hc X'.keptF_subset X'.lev_keptF j).conV_surjective (V := EuclideanSpace ℝ (Fin k)) S.𝒜 S.h S.D₀ (le_refl 2) 0 h.trans)
  let T : Set S.T.i.X.Srf.S := ⋃ i : Fin (X'.B.top + 1), S.glPoint C '' (X'.A.Υ i : Set (NodedSurface.sigma X'.Y).S)
  have hT : T.Finite := finite_iUnion fun i => (X'.A.Υ i).finite_toSet.image _
  have hsub : ∀ (i : Fin (X'.B.top + 1)), (((X'.A.Υ i).image (S.glPoint C) : Finset S.T.i.X.Srf.S) : Set S.T.i.X.Srf.S) ⊆ T := fun i => by
    rw [Finset.coe_image]; exact subset_iUnion (fun i : Fin (X'.B.top + 1) => S.glPoint C '' (X'.A.Υ i : Set (NodedSurface.sigma X'.Y).S)) i
  have hPT : ∀ z, (S.glFree C X'.cylF X'.cylF_subset).pt z ∉ T := fun z hz => by
    obtain ⟨i, x, h1, h2⟩ := mem_iUnion.1 hz
    have hzK := X'.cylF_subset z.2
    exact (X'.con z hzK).2.1 i (S.glPoint_injOn C (off_anchor h1).1 (off_con hzK).1 h2 ▸ h1)
  obtain ⟨c', -⟩ := ConstraintCut.exists_ofKer (conFree_surjective (V' := NeckVars X'.𝓕 p₀') S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (S.glFree C X'.cylF X'.cylF_subset)
    h.finite (fun p => Or.inr ⟨p, rfl⟩) h.notMem hT hPT (fun _ => hsub j) (fun z => hsub _) h.trans h.transFree)
  exact ⟨h0.trans subset_union_left, h.marked ▸ (h0.trans subset_union_left).trans subset_union_left, k, 𝒱, _, _, _, inferInstance, c, _, _, _, inferInstance, ⟨c'⟩⟩

end Point

/-- **The data at every glued building near the centre.** Let `X'` be a chart whose centre is smooth, with deformations chosen component by component, separated trivial cylinders and constant areas near the centre. For all `p₀'` near the centre with `r_l ≠ 0`, whose maps off the discs and deformation parameters are those of the centre, for all choices `S` at an object `y₀` and all changes `C` from the chart of `S` to `X'` at `p₀'`: the building of `S` has no trivial cylinders, and for every floor `j` the conditions `NearFaceCon` hold and the variations and constraints exist. -/
theorem ChartData.eventually_cuts (X' : ChartData δ) (h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u) (hsp : ∀ c, IsSplit (X'.𝓕.S.G c).𝔡) (hs : X'.B.CylSeparated) (hA : X'.AreaNear) :
    ∀ᶠ p₀' in 𝓝 X'.center, (∀ x, Perturbation.Change.OffDiscs X' x → x ∉ X'.B.punct → uOf p₀' x = uOf X'.center x) → p₀'.2 = 0 → (∀ l, p₀'.1.1 l ≠ 0) → ∀ {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy₀) {hp' : p₀' ∈ X'.O}
      {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀),
      ∃ (hc : S.T.i.X.floorLev.cyl = ∅) (_ : Nonempty S.T.i.X.Srf.S) (_ : Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S), ∀ j, S.NearFaceCon C hc j ∧ S.HasCuts C hc j := by
  filter_upwards [eventually_nearFaceCon (a := a) (bp := bp) (𝔉 := 𝔉) X' h' hsp hs, hA] with p₀' h1 h2 hv h0 hr y₀ hy₀ S hp' Φ₀ C
  have hc : S.T.i.X.floorLev.cyl = ∅ := floorLev_cyl_eq_empty hp' (S.T.i.X.exists_isoCenter.choose.trans Φ₀) hs hr (h2 hp')
  have i1 : Nonempty S.T.i.X.Srf.S := ⟨(S.T.i.X.A.nonempty 0).choose⟩
  have i2 : Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S := i1.map C.glIso.φ
  exact ⟨hc, i1, i2, fun j => ⟨h1 hv h0 hr S C hc j, (h1 hv h0 hr S C hc j).hasCuts⟩⟩

/-- **The same for the choices at a germ.** -/
theorem GermChart.eventually_cuts {x : a.S.A.Obj} {T : ChartTriv a x} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} (𝔠 : GermChart T 𝔉 hv hu M d d') :
    ∀ᶠ p₀' in 𝓝 T.i.X.center, (∀ x, Perturbation.Change.OffDiscs T.i.X x → x ∉ T.i.X.B.punct → uOf p₀' x = uOf T.i.X.center x) → p₀'.2 = 0 → (∀ l, p₀'.1.1 l ≠ 0) → ∀ {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy₀) {hp' : p₀' ∈ T.i.X.O}
      {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued p₀' hp')} (C : Perturbation.Change S.T.i.X T.i.X hp' Φ₀),
      ∃ (hc : S.T.i.X.floorLev.cyl = ∅) (_ : Nonempty S.T.i.X.Srf.S) (_ : Nonempty (NodedSurface.sigma (T.i.X.glPieces p₀')).S), ∀ j, S.NearFaceCon C hc j ∧ S.HasCuts C hc j :=
  T.i.X.eventually_cuts (isSmoothCylMap (α := bld T.i.X.hB) fun m => 𝔠.level m) 𝔠.split 𝔠.sep 𝔠.area

end All

end SFT
