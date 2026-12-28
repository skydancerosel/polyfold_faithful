import SFT.Orientation.UnionCoordGerm
import SFT.Orientation.FloorCoordUniqueT

/-!
# The parts of a building determine a variation

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14.1 and 18.3.

Let `F` be a system of compatible charts at a building with one floor, without nodes, and at parts of it, which can overlap (`UnionSetup`). A variation at the building restricts to the parts: the variation of the domain is the same, and the values differ on each part by one constant in the direction `∂_a`.

* `DomainVar.eq_zero_of_val`: a variation of the domain with the value `0` at all points is `0`.
* `UnionSetup.exists_common_notMem`: two parts with a common point have a common point which is no puncture and no node.
* `UnionSetup.IsRestrVar.eq_const`: if the restrictions to the parts are `0`, the variation of the domain is `0`, and the values are one constant `(r, 0)`. The constants on two parts agree since the parts have a common point.
* `CentreSetup.eq_zero_of_const`: the constant is the level of the floor, which is `0`.
* **`UnionSetup.dg_eq_zero_of_parts`**, **`UnionSetup.dg_eq_zero_of_two`**: a variation whose vectors at the parts are `0` has the vector `0` at the building, if the parts cover the building and have common points. For disjoint parts this does not hold: the shift of one of the two parts against the other one is `0` on both.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)
open SFT.Fredholm (Ambient tanMap)
open SFT.Perturbation (uOf)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization ChartTriv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace UnionSetup

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q}
  {x : a.S.A.X.PObj.Level 1} {𝒦 : Type} {F : UnionSetup a x 𝒦} {U : Set (F.X.Var 0)} {G : F.GermDom U} {ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃} {hF : IsSection a.S.A.P a.F}
  {hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet} {hyb : ∀ k, a.S.A.X.PObj.levelVal 1 (F.xb k) ∈ a.S.A.X.PObj.smoothSet}


/-! ## 1. Points and structures -/

omit [HasProperEmbedding E Q] [CompactSpace Q] in
/-- A variation of the domain with the value `0` at all points is `0`. -/
theorem _root_.SFT.DomainVar.eq_zero_of_val {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {j : AlmostComplexStructure E2 M} {Z : Set M} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (𝒱 : DomainVar j Z V) {v : V} (h : ∀ y, (𝒱.A v).val y = 0) : v = 0 := by
  have h1 : 𝒱.A v = 𝒱.A 0 := by
    rw [map_zero]
    exact Omega01.ext fun y w => congrArg (fun L : E2 →L[ℝ] E2 => L w) (h y)
  exact 𝒱.bij.1 (congrArg (General.H1.mk j Z) h1)

/-- **Two parts with a common point have a common point which is no puncture and no node**, since a component has infinitely many points. -/
theorem exists_common_notMem (k k' : 𝒦) (hc : (range (F.e k) ∩ range (F.e k')).Nonempty) : ∃ z ∉ (endSystem δ F.X.hB).pts, z ∈ range (F.e k) ∧ z ∈ range (F.e k') := by
  obtain ⟨z, hz⟩ := hc
  have h1 : range (F.e k) ∩ range (F.e k') ∈ 𝓝 z := ((F.𝔮 k).agree.emb.emb.isOpen_range.inter (F.𝔮 k').agree.emb.emb.isOpen_range).mem_nhds hz
  have i1 : (𝓝[≠] z).NeBot := NodedSurface.neBot_ne (NodedSurface.sigma F.Y) z
  have h2 : ∀ᶠ y in 𝓝[≠] z, y ∉ (endSystem δ F.X.hB).pts := by
    have h3 : IsClosed ((endSystem δ F.X.hB).pts \ {z}) := ((endSystem δ F.X.hB).finite_pts.subset sdiff_subset).isClosed
    filter_upwards [nhdsWithin_le_nhds (h3.isOpen_compl.mem_nhds fun h => h.2 rfl), self_mem_nhdsWithin] with y h4 h5 h6
    exact h4 ⟨h6, h5⟩
  obtain ⟨y, h3, h4⟩ := (@Filter.Eventually.exists _ _ _ i1 (h2.and (nhdsWithin_le_nhds h1)))
  exact ⟨y, h3, h4⟩

/-- A point of the part over a point which is no puncture and no node is no puncture and no node. -/
theorem notMem_pts_of [IsEmpty (FloorNode F.B)] (k : 𝒦) [IsEmpty (FloorNode (F.C k))] [IsEmpty (IfacePair (F.Xb k).B)] {y : (F.Xb k).Srf.S} (hy : F.e k y ∉ (endSystem δ F.X.hB).pts) : y ∉ (endSystem δ (F.Xb k).hB).pts := fun h1 => by
  have i2 : IsEmpty (FloorNode (F.Xb k).B) := ‹IsEmpty (FloorNode (F.C k))›
  rcases (mem_pts_iff (F.Xb k).hB).1 h1 with h2 | h2
  · exact hy ((mem_pts_iff F.X.hB).2 (Or.inl (((F.𝔮 k).hR.punct y).2 h2)))
  · exact (Set.ext_iff.1 (F.Xb k).nodalPts_eq_empty _).1 h2

/-! ## 2. The variables -/

/-- **An element of the floor whose restrictions to parts are `0` is constant in the direction `∂_a`, and its variation of the domain is `0`**, if the parts cover the building and have pairwise common points. -/
theorem IsRestrVar.eq_const [IsEmpty (FloorNode F.B)] [∀ k, IsEmpty (FloorNode (F.C k))] [∀ k, IsEmpty (IfacePair (F.Xb k).B)] {P : Set 𝒦} (hcov : ∀ z, ∃ k ∈ P, z ∈ range (F.e k)) (hcom : ∀ k ∈ P, ∀ k' ∈ P, (range (F.e k) ∩ range (F.e k')).Nonempty)
    {𝒜 : Ambient J (emC F.X.L)} {h : (endSystem δ F.X.hB).IsSmoothCylMap J.Jtilde F.X.B.a F.X.B.u} {D₀ : PunctChoice (endSystem δ F.X.hB) J F.X.B.a F.X.B.u}
    {𝒜' : ∀ k, Ambient J (emC (F.Xb k).L)} {h' : ∀ k, (endSystem δ (F.Xb k).hB).IsSmoothCylMap J.Jtilde (F.Xb k).B.a (F.Xb k).B.u} {D₁ : ∀ k, PunctChoice (endSystem δ (F.Xb k).hB) J (F.Xb k).B.a (F.Xb k).B.u}
    {w₁ : DomX F.X 𝒜 h} (hr : ∀ k ∈ P, IsRestrVar F k D₀ (D₁ k) w₁ (0 : DomX (F.Xb k) (𝒜' k) (h' k))) :
    w₁.1 = 0 ∧ ∃ r : ℝ, ∀ z ∉ (endSystem δ F.X.hB).pts, fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) z w₁.2 = (r, 0) := by
  constructor
  · refine F.X.𝓕.domainVar.eq_zero_of_val fun z => ?_
    obtain ⟨k, hk, y, rfl⟩ := hcov z
    have he : NodedSurface.IsEmb (X := F.X.Srf) (Y := (F.Xb k).Srf) (F.e k) := (F.𝔮 k).agree.emb
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := (hr k hk).var y (he.tinv y v)
    refine ((congrArg ((F.X.𝓕.domainVar.A w₁.1).val (F.e k y)) (he.tm_tinv y v)).symm.trans h1.symm).trans ?_
    have h2 : (F.Xb k).𝓕.domainVar.A (0 : DomX (F.Xb k) (𝒜' k) (h' k)).1 = 0 := map_zero _
    rw [h2]
    exact map_zero (tm (F.Xb k).Srf F.X.Srf (F.e k) y)
  · have h1 : ∀ k ∈ P, ∃ r : ℝ, ∀ y, F.e k y ∉ (endSystem δ F.X.hB).pts → fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) (F.e k y) w₁.2 = (r, 0) := fun k hk => by
      obtain ⟨r, hr⟩ := (hr k hk).values
      refine ⟨-r, fun y hy => ?_⟩
      have h2 := (hr y (F.notMem_pts_of k hy)).symm.trans (map_zero _)
      exact (eq_neg_of_add_eq_zero_left h2).trans (Prod.ext rfl neg_zero)
    choose! r hr using h1
    obtain ⟨z₀⟩ : Nonempty F.X.Srf.S := F.X.nonempty_srf
    obtain ⟨k₀, hk₀, -⟩ := hcov z₀
    refine ⟨r k₀, fun z hz => ?_⟩
    obtain ⟨k, hk, y, rfl⟩ := hcov z
    obtain ⟨p, hp, ⟨y₁, h1⟩, y₂, h2⟩ := F.exists_common_notMem k k₀ (hcom k hk k₀ hk₀)
    have e1 := hr k hk y₁ (h1 ▸ hp)
    have e2 := hr k₀ hk₀ y₂ (h2 ▸ hp)
    rw [h1] at e1
    rw [h2] at e2
    exact (hr k hk y hz).trans (e1.symm.trans e2)

set_option maxHeartbeats 800000 in
/-- The element of the floor for the coordinates of the vector `0` is `0`. -/
theorem _root_.SFT.CentreSetup.lam_eq_zero (S : CentreSetup a 𝔉 bp hys) (p : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 x)) (N : ↥p.T →L[ℝ] ↥p.T) {t : ↥p.T} (ht : t = 0) :
    S.lam (S.M.tan (p.transferT (S.T.centrePt S.T.mem hys) (t + N t))) = 0 := by
  have h1 : t + N t = 0 := by rw [ht, map_zero, add_zero]
  have h2 : p.transferT (S.T.centrePt S.T.mem hys) (t + N t) = 0 := (congrArg (p.transferT (S.T.centrePt S.T.mem hys)) h1).trans (map_zero (p.transferT (S.T.centrePt S.T.mem hys)))
  have h3 : S.M.tan (p.transferT (S.T.centrePt S.T.mem hys) (t + N t)) = 0 := (congrArg S.M.tan h2).trans (map_zero S.M.tan)
  exact (congrArg S.lam h3).trans (map_zero (S.T.i.X.lamOp S.𝒜 S.h))

set_option maxHeartbeats 800000 in
/-- **A vector whose variables are constant in the direction `∂_a`, without a variation of the domain, is `0`**: the constant is the level of the floor. -/
theorem _root_.SFT.CentreSetup.eq_zero_of_const (S : CentreSetup a 𝔉 bp hys) (p : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 x)) {t : ↥p.T} {w : DomX S.T.i.X S.𝒜 S.h}
    (hw : IsVarOf S.D₀ ((p.transferT (S.T.centrePt S.T.mem hys) t : ↥(S.T.centrePt S.T.mem hys).T) : (S.T.centrePt S.T.mem hys).c.φ.model.E 0) w)
    (h1 : w.1 = 0) {r : ℝ} (h2 : ∀ z ∉ (endSystem δ S.T.i.X.hB).pts, fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) z w.2 = (r, 0)) : t = 0 := by
  obtain ⟨-, h3⟩ := S.con_lev_of_isVarOf hw
  have h4 : r = 0 :=
    (S.T.i.X.floorLev.lvl_const fun x hx => congrArg Prod.fst (h2 x (S.T.i.X.floorLev.off 0 x hx))).symm.trans ((S.T.i.X.floorLev.lev_apply w.2 0).symm.trans (congrFun h3 0))
  subst h4
  have h5 : w = 0 := Prod.ext h1 (fullEv_injective S.𝒪.hasOrbitEnds h2)
  subst h5
  obtain ⟨N, -, -, hN⟩ := S.exists_unip_lam p
  exact S.eq_of_isVarOf hw (Eq.mp (congrArg (IsVarOf S.D₀ _) (S.lam_eq_zero p N rfl)) (hN 0))

variable (G) (ha hF)

set_option maxHeartbeats 1600000 in
-- the coordinates of the germ are those of the chart
/-- **A variation whose vectors at the parts of a cover are `0` has the vector `0` at the building.** -/
theorem dg_eq_zero_of_parts (S : CentreSetup a 𝔉 bp hys) (hT : S.T = F.T) (S' : ∀ k, CentreSetup a 𝔉 bp (hyb k)) (hT' : ∀ k, (S' k).T = F.Tb k) {P : Set 𝒦} (hcov : ∀ z, ∃ k ∈ P, z ∈ range (F.e k)) (hcom : ∀ k ∈ P, ∀ k' ∈ P, (range (F.e k) ∩ range (F.e k')).Nonempty)
    {w : F.X.Var 0} (hw : ∀ k ∈ P, (partGerm G ha hF).dgb hyb k w = 0) : (partGerm G ha hF).dg hys w = 0 := by
  have i1 : IsEmpty (FloorNode F.B) := (S.withT hT).node
  have i2 : ∀ k, IsEmpty (FloorNode (F.C k)) := fun k => ((S' k).withT (hT' k)).node
  have i3 : ∀ k, IsEmpty (IfacePair (F.Xb k).B) := fun k => ((S' k).withT (hT' k)).iface
  obtain ⟨N, -, -, hN⟩ := (S.withT hT).exists_unip_lam ((partGerm G ha hF).point hys)
  have h0 : ∀ k ∈ P, IsRestrVar F k (S.withT hT).D₀ ((S' k).withT (hT' k)).D₀ ((S.withT hT).lam ((S.withT hT).M.tan (((partGerm G ha hF).point hys).transferT (F.T.centrePt F.T.mem hys) ((partGerm G ha hF).dg hys w + N ((partGerm G ha hF).dg hys w))))) 0 := fun k hk =>
    Exists.elim (((S' k).withT (hT' k)).exists_unip_lam ((partGerm G ha hF).pointb hyb k)) fun N' H =>
      Eq.mp (congrArg (IsRestrVar F k (S.withT hT).D₀ ((S' k).withT (hT' k)).D₀ _) (((S' k).withT (hT' k)).lam_eq_zero ((partGerm G ha hF).pointb hyb k) N' (hw k hk))) (isRestrVar_dg G ha hF S hT k (S' k) (hT' k) w (hN _) (H.2.2 _))
  obtain ⟨h1, r, h2⟩ := IsRestrVar.eq_const hcov hcom h0
  exact (S.withT hT).eq_zero_of_const ((partGerm G ha hF).point hys) (hN _) h1 h2

variable {G ha hF}

/-- **Two parts determine the variation.** If the parts `W_k`, `W_k'` cover the building and have a common point, a variation whose vectors at both parts are `0` has the vector `0` at the building. For the parts `W₁ = b₁ ⊔ c`, `W₂ = b₂ ⊔ c` with the marked sphere `c` this is the hypothesis `hinj` of `SFT.blockSignOf_four`. -/
theorem dg_eq_zero_of_two (S : CentreSetup a 𝔉 bp hys) (hT : S.T = F.T) (S' : ∀ k, CentreSetup a 𝔉 bp (hyb k)) (hT' : ∀ k, (S' k).T = F.Tb k) {α : Building H 3 (δ.δ 0).δ} {g : Building.Iso (bld F.hB) α} {W : 𝒦 → Set α.dom.S}
    (hg : ∀ k, g.φ.φ '' range (F.e k) = W k) {k k' : 𝒦} (hcov : W k ∪ W k' = univ) (hne : (W k ∩ W k').Nonempty)
    {w : F.X.Var 0} (hw : (partGerm G ha hF).dgb hyb k w = 0) (hw' : (partGerm G ha hF).dgb hyb k' w = 0) : (partGerm G ha hF).dg hys w = 0 := by
  have hm : ∀ {k z}, g.φ.φ z ∈ W k → z ∈ range (F.e k) := fun {k z} hz => by
    obtain ⟨z', h1, h2⟩ := (hg k).superset hz
    exact g.φ.φ.injective h2 ▸ h1
  obtain ⟨p, hp, hp'⟩ := hne
  have e0 : g.φ.φ (g.φ.φ.symm p) = p := g.φ.φ.apply_symm_apply p
  have c1 : g.φ.φ.symm p ∈ range (F.e k) := hm (e0.symm ▸ hp)
  have c2 : g.φ.φ.symm p ∈ range (F.e k') := hm (e0.symm ▸ hp')
  refine dg_eq_zero_of_parts G ha hF S hT S' hT' (P := {k, k'}) (fun z => ?_) ?_ ?_
  · rcases hcov.superset (mem_univ (g.φ.φ z)) with h | h
    · exact ⟨k, Or.inl rfl, hm h⟩
    · exact ⟨k', Or.inr rfl, hm h⟩
  · rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [⟨_, c1, c1⟩, ⟨_, c1, c2⟩, ⟨_, c2, c1⟩, ⟨_, c2, c2⟩]
  · rintro _ (rfl | rfl)
    exacts [hw, hw']

end UnionSetup

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/

run_cmd
  for n in ["exists_common_notMem", "notMem_pts_of", "eq_const", "lam_eq_zero", "eq_zero_of_const", "dg_eq_zero_of_parts", "dg_eq_zero_of_two"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
