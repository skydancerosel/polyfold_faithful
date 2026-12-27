import SFT.Orientation.BreakCorr
import SFT.Orientation.GlueLevelsAnchor
import SFT.Orientation.VariationsFree
import SFT.Orientation.KeptPoints

/-!
# The constraints and the anchors at a point near a building with several floors

Sources: J. Fish, H. Hofer, *Lectures on Polyfold Theory and Symplectic Field Theory*, arXiv 1808.07147, Lecture 9.2 and Section 18.3; Y. Eliashberg, A. Givental, H. Hofer, *Introduction to Symplectic Field Theory*, arXiv math/0010059, Section 1.8.

Let `y` be a building with one floor and without nodes, isomorphic to the member `Ψ'(p₀')` of a chart `X'` centred at a building `w` with several floors, and all gluing parameters `r_l(p₀')` different from `0`. The points of `w` off the discs are points of `y` (`CentreSetup.glPoint`). So the constraints and the anchors of `X'`
give constraints and anchors at `y`. We suppose that `y` has no trivial cylinder.

* `glPoint_notMem_special`: the constraint points of `X'` are not special points of `y`.
* **`glVar_marked`**, `glVar_marked_split`: the marked points of the glued surface are the special points of `y` and the images of the constraint points of `X'`.
* `glLevels j`: the floors of `y` with the anchors of the floor `j` of `w`; **`anchorsFrom_glLevels`**: the condition `AnchorsFrom`.
* `glCon F j`: the constraints at the points `F` of the first kind, those without a condition on the `ℝ`-component; **`conFrom_glCon`**: the condition `ConFrom`.
* `ChartData.keptF`, `ChartData.cylF`: the constraint points of `X'` which are not on trivial cylinders, and the others. The first ones are of the first kind.
* `holFields_glCon`: the special points of `y` and the points `keptF` stabilize `y`.
* **`hasLevelDiffFree_glued`**: the condition `HasLevelDiffFree` in the chart centred at `y`, where the constraints at `F` are kept and those at any other points `G` are given relative to the anchors of their floors in `w`.
* **`hasLevelDiffFree_iface`**: for one interface `l` and the element `P (a v)` which belongs to a tangent vector `v` at `y`, the difference of the levels is `φ'(r_l) ṙ_l`.
* `LevelDiffKept`, **`exists_levelDiffKept`**: all data together, with the constraints at `keptF` and the free points `cylF`. The hypotheses are that `y` has no trivial cylinder, that `r_l ≠ 0`, and the transversality to the constraints which are kept.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.Neck GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory Polyfold.GCT
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section All

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

/-! ## 1. The marked points -/

section Points

variable {X X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change X X' hp' Φ₀)

/-- The isomorphism `Φ₀` at the point `y_i` of a piece. -/
theorem _root_.SFT.Perturbation.Change.pcIso_label (hN : (NodedSurface.sigma X.Y).nodalPts = ∅) (c : X.I) (i : (markedPieces X'.B X'.P (C.D.e c)).marks) :
    (C.pcIso c).φ (C.D.y c i) = (X'.𝓕.T.F (C.D.e c)).𝒟.proj ((X'.𝓕.T.F (C.D.e c)).c .exponential (X'.𝓕.parO p₀' (C.D.e c))) i.1 := by
  have hem := Perturbation.Change.isEmpty_nodesB hN c
  refine (congrArg (C.D.χ c).φ ?_).trans ((C.D.start c).apply i)
  exact (congrArg (surfZero (F := X.𝓕.T.F c) (Perturbation.Change.parO_centerB X c)).φ.symm (surfZero_proj (F := X.𝓕.T.F c) (Perturbation.Change.parO_centerB X c) (C.D.y c i))).symm.trans
    ((surfZero (F := X.𝓕.T.F c) (Perturbation.Change.parO_centerB X c)).φ.symm_apply_apply _)

/-- The special points of `y` are the images of the free special points of `X'`. -/
theorem _root_.SFT.Perturbation.Change.special_iff (hN : (NodedSurface.sigma X.Y).nodalPts = ∅) {y : X.Srf.S} :
    y ∈ X.B.special ↔ ∃ x ∈ X'.B.neg ∪ X'.B.mark ∪ X'.B.pos, C.glIso.φ y = Perturbation.Change.toGl X' p₀' x := by
  obtain ⟨c, y⟩ := y
  constructor
  · intro hy
    have key : ∀ l, l ≠ PointLabel.extra → y ∈ (markedPieces X.B X.P c).P l → ∃ q ∈ (markedPieces X'.B X'.P (C.D.e c)).P l, C.glIso.φ ⟨c, y⟩ = Perturbation.Change.toGl X' p₀' ⟨C.D.e c, q⟩ := fun l hl h => by
      rw [← C.D.image_label c hl] at h
      obtain ⟨i, hi, rfl⟩ := h
      refine ⟨i.1, ?_, congrArg (Sigma.mk (β := fun c' => (X'.glPieces p₀' c').S) (C.D.e c)) (C.pcIso_label hN c i)⟩
      have h2 := mem_markLabel (markedPieces X'.B X'.P (C.D.e c)) i
      rwa [show markLabel _ i = l from hi] at h2
    rcases hy with ((h | h) | h) | h
    · obtain ⟨q, h1, h2⟩ := key .neg (by simp) h; exact ⟨_, Or.inl (Or.inl h1), h2⟩
    · obtain ⟨q, h1, h2⟩ := key .mark (by simp) h; exact ⟨_, Or.inl (Or.inr h1), h2⟩
    · obtain ⟨q, h1, h2⟩ := key .pos (by simp) h; exact ⟨_, Or.inr h1, h2⟩
    · exact absurd h (by rw [hN]; exact notMem_empty _)
  · rintro ⟨⟨c', q⟩, hq, h⟩
    obtain rfl : C.D.e c = c' := congrArg Sigma.fst h
    have h1 : (C.pcIso c).φ y = _ := sigma_mk_injective (β := fun c' => (X'.glPieces p₀' c').S) h
    have key : ∀ l, l ≠ PointLabel.extra → q ∈ (markedPieces X'.B X'.P (C.D.e c)).P l → y ∈ (markedPieces X.B X.P c).P l := fun l hl hq => by
      let i : (markedPieces X'.B X'.P (C.D.e c)).marks := ⟨q, mem_iUnion.2 ⟨l, hq⟩⟩
      have h3 : C.D.y c i = y := (C.pcIso c).φ.injective ((C.pcIso_label hN c i).trans h1.symm)
      rw [← C.D.image_label c hl, ← h3]
      exact ⟨i, by_contra fun hne => disjoint_left.1 ((admissible_markedPieces X'.hB X'.finite_condP X'.disjoint_condP (C.D.e c)).disjoint _ _ hne) (mem_markLabel _ i) hq, rfl⟩
    rcases hq with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl (key .neg (by simp) h)))
    · exact Or.inl (Or.inl (Or.inr (key .mark (by simp) h)))
    · exact Or.inl (Or.inr (key .pos (by simp) h))

/-- The isomorphism `Φ₀` in the notation of the glued buildings, at the points off the discs. -/
theorem _root_.SFT.Perturbation.Change.start_glIso {x : (NodedSurface.sigma X'.Y).S} {y : X.Srf.S} (hN : (NodedSurface.sigma X.Y).nodalPts = ∅) (hy : C.glIso.φ y = Perturbation.Change.toGl X' p₀' x) :
    Φ₀.φ.φ (X.pr X.center y) = X'.pr p₀' x := by
  obtain ⟨c', q⟩ := x
  obtain ⟨c, y₀⟩ := y
  have hem := Perturbation.Change.isEmpty_nodesB hN c
  obtain rfl : C.D.e c = c' := congrArg Sigma.fst hy
  have h1 : (C.pcIso c).φ y₀ = _ := sigma_mk_injective (β := fun c' => (X'.glPieces p₀' c').S) hy
  have h2 : (surfZero (F := X.𝓕.T.F c) (Perturbation.Change.parO_centerB X c)).symm.φ y₀ = (X.𝓕.T.F c).𝒟.proj ((X.𝓕.T.F c).c .exponential (X.𝓕.parO X.center c)) y₀ :=
    (congrArg (surfZero (F := X.𝓕.T.F c) (Perturbation.Change.parO_centerB X c)).φ.symm (surfZero_proj (F := X.𝓕.T.F c) (Perturbation.Change.parO_centerB X c) y₀)).symm.trans
      ((surfZero (F := X.𝓕.T.F c) (Perturbation.Change.parO_centerB X c)).φ.symm_apply_apply _)
  exact (C.start c y₀ _ q).2 ((C.D.eq c _).trans (congrArg (Sigma.mk (β := fun c' => (X'.glPieces p₀' c').S) (C.D.e c)) ((congrArg (C.D.χ c).φ h2).symm.trans h1)))

end Points

namespace ChartData

variable (X : ChartData δ)

open Classical in
/-- The constraint points which are not on trivial cylinders. -/
def keptF : Finset X.Srf.S := X.K.pts.filter fun z => ¬ X.B.IsTrivialCyl z

open Classical in
/-- The constraint points on trivial cylinders. -/
def cylF : Finset X.Srf.S := X.K.pts.filter fun z => X.B.IsTrivialCyl z

theorem keptF_subset : X.keptF ⊆ X.K.pts := by classical exact Finset.filter_subset _ _

theorem cylF_subset : X.cylF ⊆ X.K.pts := by classical exact Finset.filter_subset _ _

theorem coe_keptF : (X.keptF : Set X.Srf.S) = X.kept := by
  classical
  ext z
  refine (Finset.mem_filter).trans ?_
  change z ∈ (X.K.pts : Set X.Srf.S) ∧ _ ↔ _
  rw [X.pts_eq]; rfl

/-- The points which are not on trivial cylinders are of the first kind: there is no condition on the `ℝ`-component. -/
theorem lev_keptF : ∀ z ∈ X.keptF, (X.K.type z).lev = none := fun z hz => by
  classical
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
  rcases hl : (X.K.type z).lev with _ | r
  · rfl
  · exact absurd ((X.con z h1).2.2.1.second r hl).1 h2

theorem pts_eq_keptF_union : (X.K.pts : Set X.Srf.S) = (X.keptF : Set X.Srf.S) ∪ (X.cylF : Set X.Srf.S) := by
  classical
  ext z
  constructor
  · intro h
    by_cases h1 : X.B.IsTrivialCyl z
    · exact Or.inr (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h, h1⟩))
    · exact Or.inl (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h, h1⟩))
  · exact fun h => h.elim (fun h => X.keptF_subset h) fun h => X.cylF_subset h

theorem disjoint_keptF_cylF : Disjoint X.keptF X.cylF := by
  classical
  exact Finset.disjoint_left.2 fun z h h' => (Finset.mem_filter.1 h).2 (Finset.mem_filter.1 h').2

end ChartData

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy₀)

namespace CentreSetup

section Glued

variable {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀)

/-- **The constraint points of `X'` are not special points of `y`.** -/
theorem glPoint_notMem_special {z : (NodedSurface.sigma X'.Y).S} (hz : z ∈ X'.K.pts) : S.glPoint C z ∉ S.T.i.X.B.special := fun h => by
  have := S.top; have := S.node; have := S.iface
  obtain ⟨x, hx, h1⟩ := (C.special_iff S.T.i.X.nodalPts_eq_empty).1 h
  rw [S.glIso_glPoint] at h1
  obtain ⟨c, z⟩ := z
  obtain ⟨c', x⟩ := x
  obtain rfl : c = c' := congrArg Sigma.fst h1
  have h2 := sigma_mk_injective (β := fun c' => (X'.glPieces p₀' c').S) h1
  have hc : (⟨c, x⟩ : (NodedSurface.sigma X'.Y).S) ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1) := MultiDisks.core_subset_dom (X'.𝓕.𝔅.free_subset_core _ hx)
  have hd := (mem_dom_iff_member (.of_mem (mem_glueDom hp')) (goodAt hp').param).1 hc
  have h3 : x = z := eq_of_proj_mark hd (Perturbation.Change.mem_dom_of_offDiscs (off_con hz).1 p₀') (off_con hz).1 h2.symm
  rw [h3] at hx
  exact (X'.con _ hz).1 (Or.inl hx)

/-- **The marked points of the glued surface** are the special points of `y` and the images of the constraint points of `X'`. -/
theorem glVar_marked : C.glIso.φ ⁻¹' {x | x.2 ∈ ((X'.𝓕.T.F x.1).surf .exponential (X'.𝓕.parO p₀' x.1)).Z} = S.T.i.X.B.special ∪ S.glPoint C '' X'.K.pts := by
  have := S.top; have := S.node; have := S.iface
  have hN := S.T.i.X.nodalPts_eq_empty
  refine Subset.antisymm ?_ (union_subset (C.special_subset_glVar hN) ?_)
  · rintro ⟨c, y⟩ hy
    have hy' : (C.pcIso c).φ y ∈ ((X'.𝓕.T.F (C.D.e c)).surf .exponential (X'.𝓕.parO p₀' (C.D.e c))).Z := hy
    rcases hy' with h | h
    · obtain ⟨l, q, hq, h1⟩ := mem_iUnion.1 h
      have h2 : C.glIso.φ ⟨c, y⟩ = Perturbation.Change.toGl X' p₀' ⟨C.D.e c, q⟩ := congrArg (Sigma.mk (β := fun c' => (X'.glPieces p₀' c').S) (C.D.e c)) h1.symm
      cases l
      · exact Or.inl ((C.special_iff hN).2 ⟨_, Or.inl (Or.inl hq), h2⟩)
      · exact Or.inl ((C.special_iff hN).2 ⟨_, Or.inl (Or.inr hq), h2⟩)
      · exact Or.inl ((C.special_iff hN).2 ⟨_, Or.inr hq, h2⟩)
      · exact Or.inr ⟨⟨C.D.e c, q⟩, X'.pts_eq.symm ▸ hq, C.glIso.φ.injective ((S.glIso_glPoint C _).trans h2.symm)⟩
    · exact absurd h (by rw [C.nodalPts_glued hN c]; exact notMem_empty _)
  · rintro _ ⟨z, hz, rfl⟩
    have h1 : Perturbation.Change.toGl X' p₀' z ∈ {x : (NodedSurface.sigma (X'.glPieces p₀')).S | x.2 ∈ ((X'.𝓕.T.F x.1).surf .exponential (X'.𝓕.parO p₀' x.1)).Z} :=
      Or.inl (mem_iUnion.2 ⟨PointLabel.extra, z.2, X'.pts_eq ▸ hz, rfl⟩)
    rw [← S.glIso_glPoint C z] at h1
    exact h1

theorem range_glPoint (F : Finset (NodedSurface.sigma X'.Y).S) : range (fun z : F => S.glPoint C z) = S.glPoint C '' F := (image_eq_range _ _).symm

/-- The same with the constraint points of `X'` in two parts. -/
theorem glVar_marked_split {F G : Finset (NodedSurface.sigma X'.Y).S} (h : (X'.K.pts : Set (NodedSurface.sigma X'.Y).S) = (F : Set (NodedSurface.sigma X'.Y).S) ∪ (G : Set (NodedSurface.sigma X'.Y).S)) :
    C.glIso.φ ⁻¹' {x | x.2 ∈ ((X'.𝓕.T.F x.1).surf .exponential (X'.𝓕.parO p₀' x.1)).Z} = S.T.i.X.B.special ∪ range (fun z : F => S.glPoint C z) ∪ range fun z : G => S.glPoint C z := by
  rw [S.glVar_marked C, h, image_union, S.range_glPoint C, S.range_glPoint C, union_assoc]

/-- The points of disjoint sets of constraint points are different. -/
theorem glPoint_notMem {F G : Finset (NodedSurface.sigma X'.Y).S} (hF : F ⊆ X'.K.pts) (hG : G ⊆ X'.K.pts) (h : Disjoint F G) (z : G) : S.glPoint C z ∉ S.T.i.X.B.special ∪ range fun z : F => S.glPoint C z := by
  rintro (h1 | ⟨z', h1⟩)
  · exact S.glPoint_notMem_special C (hG z.2) h1
  · exact Finset.disjoint_left.1 h z'.2 (S.glPoint_injOn C (off_con (hF z'.2)).1 (off_con (hG z.2)).1 h1 ▸ z.2)

/-! ## 2. The anchors -/

variable (hc : S.T.i.X.floorLev.cyl = ∅)

/-- There is one floor. -/
theorem subsingleton_floor : Subsingleton (Fin (S.T.i.X.B.top + 1)) := by rw [S.top_eq]; exact inferInstanceAs (Subsingleton (Fin 1))

open Classical in
/-- **The floors of `y` with the anchors of the floor `j` of `X'`**, for a building `y` without trivial cylinders. -/
def glLevels (j : Fin (X'.B.top + 1)) : FloorLevels (endSystem δ S.T.i.X.hB) (Fin (S.T.i.X.B.top + 1)) where
  fl := S.T.i.X.floorLev.fl
  clopen := S.T.i.X.floorLev.clopen
  pair := S.T.i.X.floorLev.pair
  Υ _ := (X'.A.Υ j).image (S.glPoint C)
  nonempty _ := (X'.A.nonempty j).image _
  floor _ _ _ := S.subsingleton_floor.elim _ _
  off _ x hx := by
    obtain ⟨x, h, rfl⟩ := Finset.mem_image.1 hx
    exact Corr.notMem_pts S C (S.corrOf C (off_anchor h).1 (off_anchor h).2)
  cyl := S.T.i.X.floorLev.cyl
  cyl_clopen := S.T.i.X.floorLev.cyl_clopen
  cyl_pair := S.T.i.X.floorLev.cyl_pair
  cyl_anchor _ x _ h := by rw [hc] at h; exact h

theorem notMem_glLevels_cyl (j : Fin (X'.B.top + 1)) (y : S.T.i.X.Srf.S) : y ∉ (S.glLevels C hc j).cyl := fun h => by
  change y ∈ S.T.i.X.floorLev.cyl at h
  rw [hc] at h; exact h

/-- **The condition `AnchorsFrom`** for these anchors. -/
theorem anchorsFrom_glLevels (j : Fin (X'.B.top + 1)) (i : Fin (S.T.i.X.B.top + 1)) : S.AnchorsFrom C (S.glLevels C hc j) i j := by
  classical
  refine ⟨S.glPoint C, ⟨fun x hx => Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx), fun x hx x' hx' h => S.glPoint_injOn C (off_anchor hx).1 (off_anchor hx').1 h, fun y hy => ?_⟩, fun x _ => S.glIso_glPoint C x⟩
  obtain ⟨x, h, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
  exact ⟨x, h, rfl⟩

/-! ## 3. The constraints which are kept -/

variable {F : Finset (NodedSurface.sigma X'.Y).S} (hF : F ⊆ X'.K.pts) (hl : ∀ z ∈ F, (X'.K.type z).lev = none)

/-- **The constraints at the points of `y` which correspond to points `F` of the first kind of `X'`.** They do not depend on the levels. -/
def glCon (j : Fin (X'.B.top + 1)) : PointCon (S.glLevels C hc j) (Fin S.T.i.X.N) F fun z => RN (X'.K.type z).d × (Fin (levN X' z) → ℝ) where
  pt z := S.glPoint C z
  inj := (S.glFree C F hF).inj
  off := (S.glFree C F hF).off
  anchor z _ h := by
    classical
    obtain ⟨x, h1, h2⟩ := Finset.mem_image.1 h
    exact (X'.con z (hF z.2)).2.1 j (S.glPoint_injOn C (off_anchor h1).1 (off_con (hF z.2)).1 h2 ▸ h1)
  L z := S.glConL C z
  inv z _ := by
    have e : IsEmpty (Fin (levN X' z)) := by rw [levN, hl z z.2]; exact Fin.isEmpty
    exact Prod.ext (map_zero (trL S.𝒜.emb (X'.K.type z).H (S.T.i.X.B.u (S.glPoint C z)))) (Subsingleton.elim _ _)

/-- **The condition `ConFrom`** for these constraints. -/
theorem conFrom_glCon (j : Fin (X'.B.top + 1)) : S.ConFrom C (S.glCon C hc hF hl j) := fun z _ => by
  refine ⟨z, hF z.2, S.glIso_glPoint C z, fun s v hv => ?_⟩
  have e : IsEmpty (Fin (levN X' z)) := by rw [levN, hl z z.2]; exact Fin.isEmpty
  exact Prod.ext ((trL_tan S.𝒜.emb _ _ v).trans hv) (Subsingleton.elim _ _)

/-- **The special points of `y` and the points of `X'` which are not on trivial cylinders stabilize `y`.** -/
theorem holFields_glCon (hs : X'.B.CylSeparated) (hr : ∀ l, p₀'.1.1 l ≠ 0) : holFields S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range fun z : X'.keptF => S.glPoint C z) = ⊥ := by
  have := S.top; have := S.node; have := S.iface
  obtain ⟨e, he⟩ := S.T.i.X.exists_isoCenter
  have h1 : (e.trans Φ₀).φ.φ ⁻¹' (X'.pr p₀' '' X'.kept) = range fun z : X'.keptF => S.glPoint C z := by
    have h2 : ∀ z, (e.trans Φ₀).φ.φ (S.glPoint C z) = X'.pr p₀' z := fun z => (congrArg Φ₀.φ.φ (he _)).trans (C.start_glIso S.T.i.X.nodalPts_eq_empty (S.glIso_glPoint C z))
    rw [S.range_glPoint C, X'.coe_keptF]
    ext y
    constructor
    · rintro ⟨z, hz, h⟩
      exact ⟨z, hz, (e.trans Φ₀).φ.φ.injective ((h2 z).trans h)⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (h2 z).symm⟩
  rw [← h1]
  exact holFields_kept_iso hp' (e.trans Φ₀) hs hr

/-- The points `glFree G` and their anchors are not on trivial cylinders, and they are on the same floor. -/
theorem glFree_anchor {G : Finset (NodedSurface.sigma X'.Y).S} (hG : G ⊆ X'.K.pts) (j : Fin (X'.B.top + 1)) (z : G) : (S.glFree C G hG).pt z ∉ (S.glLevels C hc j).cyl ∧
    ∀ x ∈ (S.glFree C G hG).Υ z, x ∉ (S.glLevels C hc j).cyl ∧ (S.glLevels C hc j).fl x = (S.glLevels C hc j).fl ((S.glFree C G hG).pt z) :=
  ⟨S.notMem_glLevels_cyl C hc j _, fun _ _ => ⟨S.notMem_glLevels_cyl C hc j _, S.subsingleton_floor.elim _ _⟩⟩

/-! ## 4. The difference of the levels -/

variable {G : Finset (NodedSurface.sigma X'.Y).S} (hG : G ⊆ X'.K.pts) (D₀' : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u)

set_option maxHeartbeats 800000 in
/-- **The condition `HasLevelDiffFree`** for the element `x` of the chart centred at `y` with the variables of the direction `q`. The constraints at the points `F` of the first kind are kept, those at the points `G` of any kind are relative to the anchors of their floors in `X'`. The difference of the levels at the anchors of the
floors `j_u`, `j_v` is `ds_{j_u}(ṙ) - ds_{j_v}(ṙ)`, `s_j` the shift of the floor `j`. -/
theorem hasLevelDiffFree_glued [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S] (hr : ∀ l, p₀'.1.1 l ≠ 0) (j ju jv : Fin (X'.B.top + 1)) (ht : (S.glCon C hc hF hl j).IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u)
    (i : Fin (S.T.i.X.B.top + 1)) {N : S.Src 0 →L[ℝ] S.Src 0} (hN : ∀ q, IsVarOf S.D₀ (S.Dgc q) (S.var N q)) (q : S.Src 0)
    {x : CutKer S.c} (hx : S.c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c).incl x) = S.var N q) :
    S.HasLevelDiffFree C.glVar (S.glCon C hc hF hl j) (S.glFree C G hG) D₀' (S.glLevels C hc ju) (S.glLevels C hc jv) i x (X'.shDer p₀'.1.1 ju (S.dtrG C (S.Dgc q)).1.1 - X'.shDer p₀'.1.1 jv (S.dtrG C (S.Dgc q)).1.1) := by
  have hno := S.notMem_glLevels_cyl C hc j
  obtain ⟨w₁, -, b2, b3, b4, b5, r', -, b6⟩ := S.exists_related_glued C (𝓁 := S.glLevels C hc j) (𝒦 := S.glCon C hc hF hl j) (𝓁u := S.glLevels C hc ju) (𝓁v := S.glLevels C hc jv) rfl D₀' hr
    (fun z => S.glPoint_notMem_special C (hF z.2)) ht (fun p _ h => absurd h (hno _)) (S.conFrom_glCon C hc hF hl j) rfl rfl rfl rfl (S.anchorsFrom_glLevels C hc ju i) (S.anchorsFrom_glLevels C hc jv i) hN q
  refine ⟨w₁, by rw [hx]; exact b2.congr rfl rfl, b3, S.glFree_con C hG hr D₀' q (r := r' i) fun p => ?_, Or.inr b4, b5⟩
  rw [b6 p (hno _), S.subsingleton_floor.elim ((S.glLevels C hc j).fl p.1.2) i]

end Glued

section Iface

variable {w : a.S.A.Obj} {T : ChartTriv a w} {hyT : y₀ ∈ T.V} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y₀).1 (T.pt y₀).2)} (C : Perturbation.Change S.T.i.X T.i.X (T.pt y₀).2 Φ₀)
  (hc : S.T.i.X.floorLev.cyl = ∅) {F G : Finset (NodedSurface.sigma T.i.X.Y).S} (hF : F ⊆ T.i.X.K.pts) (hl : ∀ z ∈ F, (T.i.X.K.type z).lev = none) (hG : G ⊆ T.i.X.K.pts) (D₀' : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u)
  {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]

set_option maxHeartbeats 800000 in
/-- **The condition `HasLevelDiffFree` for `P (a v)`, for one interface.** Let `y` be an object with one floor, without nodes and without trivial cylinders near a building `w`, for which all gluing parameters `r_l` are different from `0`. For a tangent vector `v` at `y`, read by `α` in the chart near `w`, and the anchors of the floors
above and below the interface `l`, the difference of the levels is `φ'(r_l) ṙ_l`, `φ(r) = e^{1/r} - e` the gluing profile. The number `φ'(r_l)` is negative (`deriv_expProfile_neg`). -/
theorem hasLevelDiffFree_iface [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (T.i.X.glPieces (T.pt y₀).1)).S] (h : S.IsIdOf hyT Φ₀) (hr : ∀ l, (T.pt y₀).1.1.1 l ≠ 0) (j : Fin (T.i.X.B.top + 1))
    (ht : (S.glCon C hc hF hl j).IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u) (i : Fin (S.T.i.X.B.top + 1)) (l : Fin T.i.X.B.top) {P : CutKer S.c ≃L[ℝ] CutKer S.c} (hP : S.IsCorr P) (α : ↥(T.centrePt hyT hy₀).T ≃L[ℝ] X₁) (v : X₁) :
    S.HasLevelDiffFree C.glVar (S.glCon C hc hF hl j) (S.glFree C G hG) D₀' (S.glLevels C hc l.succ) (S.glLevels C hc l.castSucc) i (P (S.brkA α v)) (deriv expProfile ((T.pt y₀).1.1.1 l) * (spOf T hyT hy₀ (α.symm v)).1.1 l) := by
  obtain ⟨N, n1, n2⟩ := hP
  rw [← T.i.X.shDer_succ hr l, ← dtrG_tanChange C h α v, S.brkA_apply, n2]
  exact S.hasLevelDiffFree_glued C hc hF hl hG D₀' hr j _ _ ht i n1 _ (incl_split S.c S.𝒪.hasOrbitEnds S.cut _)

variable (hyT) in
/-- **The condition `HasLevelDiffFree` for all tangent vectors**, with the constraints at the points of `w` which are not on trivial cylinders, and with the points of `w` on trivial cylinders as free points: if the map of `y` is transversal to the constraints which are kept, then for `P (a v)` and every interface `l` the difference of
the levels is `φ'(r_l) ṙ_l`. -/
def LevelDiffKept (Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y₀).1 (T.pt y₀).2)) (P : CutKer S.c ≃L[ℝ] CutKer S.c) (X₁ : Type) [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] : Prop :=
  ∀ (C : Perturbation.Change S.T.i.X T.i.X (T.pt y₀).2 Φ₀) [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (T.i.X.glPieces (T.pt y₀).1)).S] (j : Fin (T.i.X.B.top + 1)),
    (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u →
    ∀ (D₀' : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u) (i : Fin (S.T.i.X.B.top + 1)) (l : Fin T.i.X.B.top) (α : ↥(T.centrePt hyT hy₀).T ≃L[ℝ] X₁) (v : X₁),
      S.HasLevelDiffFree C.glVar (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j) (S.glFree C T.i.X.cylF T.i.X.cylF_subset) D₀' (S.glLevels C hc l.succ) (S.glLevels C hc l.castSucc) i (P (S.brkA α v))
        (deriv expProfile ((T.pt y₀).1.1.1 l) * (spOf T hyT hy₀ (α.symm v)).1.1 l)

theorem levelDiffKept (h : S.IsIdOf hyT Φ₀) (hr : ∀ l, (T.pt y₀).1.1.1 l ≠ 0) {P : CutKer S.c ≃L[ℝ] CutKer S.c} (hP : S.IsCorr P) (X₁ : Type) [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] : S.LevelDiffKept hyT hc Φ₀ P X₁ :=
  fun C _ _ j ht D₀' i l α v => S.hasLevelDiffFree_iface C hc T.i.X.keptF_subset T.i.X.lev_keptF T.i.X.cylF_subset D₀' h hr j ht i l hP α v

variable (hyT) in
/-- **All data at `y` together.** Let `y` be an object with one floor, without nodes and without trivial cylinders near a building `w`, for which all gluing parameters `r_l` are different from `0`. Then there are the isomorphism `Φ₀`, a transition `C` and a unipotent isomorphism `P`, which acts trivially on the orientations, such that
`LevelDiffKept` holds. -/
theorem exists_levelDiffKept (hr : ∀ l, (T.pt y₀).1.1.1 l ≠ 0) (X₁ : Type) [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] :
    ∃ Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y₀).1 (T.pt y₀).2), S.IsIdOf hyT Φ₀ ∧ Nonempty (Perturbation.Change S.T.i.X T.i.X (T.pt y₀).2 Φ₀) ∧
      ∃ P : CutKer S.c ≃L[ℝ] CutKer S.c, S.IsCorr P ∧ (∃ hP : Orientation.Near P (ContinuousLinearEquiv.refl ℝ _) S.flOp S.flOp, ∀ r, glue hP r = r) ∧ S.LevelDiffKept hyT hc Φ₀ P X₁ :=
  (S.exists_isIdOf hyT).imp fun Φ₀ h => And.intro h (And.intro (Perturbation.Change.nonempty (T.pt y₀).2 Φ₀) (S.exists_isCorr.imp fun _ h1 => And.intro h1.1 (And.intro h1.2 (S.levelDiffKept hc h hr h1.1 X₁))))

end Iface

end CentreSetup

end All

end SFT
