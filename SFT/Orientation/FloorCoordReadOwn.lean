import SFT.Orientation.FloorCoordRead
import SFT.Orientation.FloorCoordOwn
import SFT.Orientation.FloorCoordReadT
import SFT.Orientation.KernelTerm

/-!
# The parts of the variations of the own germ, read at the floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

`F` is a system of compatible charts at `x`, `𝔤` its germ seen from `u₀ = 0`, and `w` is a variation.

* `FaceSetup.own_dirs`: read in the charts of `F`, `Dg(0)w` and all `Dg_b(0)w` are derivatives of the compatible charts in one direction.
* `FaceSetup.read_var`, `FaceSetup.read_val`: such vectors have the same variation of the domain and, up to a constant in the direction `∂_a`, the same values over the curves of a floor.
* **`FaceSetup.floorReadT_own`**: an element of the operator of a floor which is the part of `Dg(0)w` is related to `Dg_b(0)w`.
* **`GermPieces.floorReadT_upp`**, **`GermPieces.floorReadT_low`**: the same for the two coordinates of `Dg(0)w` on the floors, at the own germ of a joined building.

In the last statements it is assumed that some element of the floor is related to `Dg_b(0)w`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
noncomputable section
namespace SFT
open SFT.Fredholm (Ambient)
open BuildingDisks CylEnd NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition ChartData SFT.Orientation Filler SecCoord RetractBundle Polyfold.SBLocalization
open Building ChartTriv Perturbation SFT.Orientation
attribute [local instance 2000] completeSpace_kerLoops
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finParts ChartData.nonempty_srf

section Read


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q]
  {R : CRRep δ} {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet}
  -- the compatible charts, their germ seen from `u₀ = 0`
  {𝒥 : Type} [Fintype 𝒥] {F : FaceSetup R x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U) {ι : Type} [Fintype ι] (Λ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))
  {u₀ : F.X.Var 0} {hu₀ : u₀ ∈ U} {h₀ : u₀ ∈ F.X.Var.smooth} {hx : R.S.A.X.PObj.levelVal 1 x = (F.germ G Λ).pt u₀} {hxb : ∀ b, R.S.A.X.PObj.levelVal 1 (F.xb b) = (F.germ G Λ).ptb b u₀}
  {𝔤 : PartGerm R.S.A R.F x F.xb fun _ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} (e : 𝔤.toVarGerm = F.germShift G Λ hu₀ h₀ hx hxb) (h0 : u₀ = 0)


variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}
  {𝔠 : GermChart F.T 𝔉 hv hu M d d'} {𝔣 : GermFace 𝔠 hys hF} {𝔩 : GermFloors 𝔣} [IsEmpty (FloorNode F.T.i.X.B)] [∀ b, IsEmpty (FloorNode (F.𝔓.C b))] [∀ i, Unique {k // F.T.i.X.isUpper k = i}]
  [∀ i j, Fintype ((F.T.i.X.partLev i).cylPart.sys j).Γ] [∀ i, Nonempty ((F.T.i.X.partLev i).cylPart.surf true).S]

set_option maxHeartbeats 3200000 in
-- the types contain the data of the chart
include e h0 in
/-- **The direction of a variation of the own germ**: read in the charts of `F`, the variation `Dg(0)w` of the own germ and its parts are the derivatives of the compatible charts in one direction `w₁`. -/
theorem FaceSetup.own_dirs (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (F.xb b) ∈ R.S.A.X.PObj.smoothSet) (w : 𝔤.V 0) : ∃ w₁ : F.X.Var 0,
    𝔣.C.tanB (𝔣.tE (𝔤.point hys) (𝔤.dg hys w)) = scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w₁ ∧
      ∀ b, (show (F.Xb b).Sp 0 from ((𝔤.pointb hyb b).transferT ((F.Tb b).centrePt (F.Tb b).mem (hyb b)) (𝔤.dgb hyb b w)).1) = scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) U (F.gb b) 0 w₁ := by
  have h1 := FaceSetup.own_dg G Λ e h0 (hys := hys) hyb w
  obtain ⟨w₁, g1, g2⟩ := h1
  have h2 := FaceSetup.tanB_tanX G (C := 𝔣.C) (Fc := 𝔣.Fc) 𝔣.Fch 𝔣.hV 𝔠.centred hys (w := w₁) (t := (𝔤.point hys).transferT (F.T.centrePt F.T.mem hys) (𝔤.dg hys w)) g1
  have h3 : 𝔣.tE (𝔤.point hys) (𝔤.dg hys w) = tanX 𝔣.Fch 𝔣.hV 𝔠.centred hys ((𝔤.point hys).transferT (F.T.centrePt F.T.mem hys) (𝔤.dg hys w)) := GermFace.tE_apply 𝔣 _ _
  have h4 := (congrArg 𝔣.C.tanB h3).trans h2
  exact ⟨w₁, h4, g2⟩

include G in
/-- **The variation of the domain**: let `q` and `q_b` be the derivatives of the compatible charts and of the part `b` in one direction. Over the curves of the floor `q` has the variation of `q_b`, taken back by `ε`. -/
theorem FaceSetup.read_var {w₁ : F.X.Var 0} (b : 𝒥) [IsEmpty (FloorNode (F.𝔓.C b))] {i : Bool} [Nonempty ((F.T.i.X.partLev i).cylPart.surf true).S] (ε : ((F.T.i.X.partLev i).cylPart.surf true).Iso (F.Tb b).i.X.Srf) (hpl : ∀ z, F.𝔓.e b (ε.φ z) = F.T.i.X.floorPart.val i ((F.T.i.X.partLev i).cylPart.val true z))
    {q : F.X.Sp 0} (hq : q = scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w₁) {qb : (F.Xb b).Sp 0} (hb : qb = scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) U (F.gb b) 0 w₁) (z) :
    (F.T.i.X.𝓕.domainVar.A q.2).val (F.T.i.X.floorPart.val i ((F.T.i.X.partLev i).cylPart.val true z)) = (((F.Tb b).i.X.𝓕.domainVar.pull ε).A qb.2).val z := by
  subst hq hb
  exact FaceSetup.part_var G b w₁ ε hpl z

set_option maxHeartbeats 1600000 in
-- the types contain the data of the chart
include G in
/-- **The values**: let `q` and `q_b` be the derivatives of the compatible charts and of the part `b` in one direction. Over the curves of the floor the values of `q_b` are those of `q` plus `(c, 0)`, with one number `c`, for all choices of the projections `𝒜`, `𝒜'` to the tangent spaces. -/
theorem FaceSetup.read_val (w₁ : F.X.Var 0) (b : 𝒥) [IsEmpty (FloorNode (F.𝔓.C b))] : ∃ c : ℝ, ∀ {i : Bool} [Nonempty ((F.T.i.X.partLev i).cylPart.surf true).S] {ε : ((F.T.i.X.partLev i).cylPart.surf true).Iso (F.Tb b).i.X.Srf} (_ : CompatOn ε ((F.T.i.X.partLev i).cylPart.sys true) (endSystem δ (F.Tb b).i.X.hB)) (_ : ∀ z, F.𝔓.e b (ε.φ z) = F.T.i.X.floorPart.val i ((F.T.i.X.partLev i).cylPart.val true z))
    (_ : ∀ z ∉ ((F.T.i.X.partLev i).cylPart.sys true).pts, F.T.i.X.B.u (F.T.i.X.floorPart.val i ((F.T.i.X.partLev i).cylPart.val true z)) = (F.Tb b).i.X.B.u (ε.φ z)) (𝒜 : Ambient J (emC F.T.i.X.L)) (𝒜' : Ambient J (emC (F.Tb b).i.X.L))
    {q : F.X.Sp 0} (_ : q = scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w₁) {qb : (F.Xb b).Sp 0} (_ : qb = scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) U (F.gb b) 0 w₁),
    ∀ z ∉ ((F.T.i.X.partLev i).cylPart.sys true).pts, 𝒜.aP (emC F.T.i.X.L (F.T.i.X.B.u (F.T.i.X.floorPart.val i ((F.T.i.X.partLev i).cylPart.val true z)))) ((cvT F.T.i.X.N).symm (derMap F.T.i.X.𝓕.𝔅 F.T.i.X.L F.T.i.X.v₀ (F.T.i.X.floorPart.val i ((F.T.i.X.partLev i).cylPart.val true z)) q.1.2.2) + (c, 0)) = (cvT F.T.i.X.N).symm (derMap F.T.i.X.𝓕.𝔅 F.T.i.X.L F.T.i.X.v₀ (F.T.i.X.floorPart.val i ((F.T.i.X.partLev i).cylPart.val true z)) q.1.2.2) + (c, 0) →
      (cvT (F.Tb b).i.X.N).symm (derMap (F.Tb b).i.X.𝓕.𝔅 (F.Tb b).i.X.L (F.Tb b).i.X.v₀ (ε.φ z) qb.1.2.2) =
      tanG ε 𝒜 𝒜' (F.Tb b).i.X.B.u z ((cvT F.T.i.X.N).symm (derMap F.T.i.X.𝓕.𝔅 F.T.i.X.L F.T.i.X.v₀ (F.T.i.X.floorPart.val i ((F.T.i.X.partLev i).cylPart.val true z)) q.1.2.2) + (c, 0)) := by
  have hx := FaceSetup.part_val G b w₁
  refine Exists.elim hx fun c hd => ⟨c, fun {i} _ {ε} hc hpl hu 𝒜 𝒜' {q} hq {qb} hb z hz h1 => ?_⟩
  subst hq hb
  exact (hd ε hpl z fun h2 => hz ((hc.pts z).2 ((mem_pts_iff (F.Tb b).i.X.hB).2 (Or.inl h2)))).trans (tanG_self 𝒜 𝒜' hu hz h1).symm

set_option maxHeartbeats 6400000 in
-- the types contain the data of the chart
include e h0 in
/-- **The part of a variation of the own germ on a floor is read as the variation of this part.** Let `x₁` be the element of the operator of the floor `i` which is the part of `Dg(0)w`. If some element is related to `Dg_b(0)w`, then `x₁` is. The isomorphism `ε` of the curves of the floor with the surface of the part `b` is inverse to the embedding of the part (`hε`). -/
theorem FaceSetup.floorReadT_own (h𝒲 : 𝔩.𝒲 = F.T.i.X.𝓕.domainVar) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (F.xb b) ∈ R.S.A.X.PObj.smoothSet) (b : 𝒥) (S₀ : CentreSetup R 𝔉 bp (hyb b)) (hT : S₀.T = F.Tb b) (i : Bool)
    {ε : ((F.T.i.X.partLev i).cylPart.surf true).Iso (S₀.withT hT).T.i.X.Srf} (hc : CompatOn ε ((F.T.i.X.partLev i).cylPart.sys true) (endSystem δ (S₀.withT hT).T.i.X.hB)) {r : ℝ}
    (ha : ∀ z ∉ ((F.T.i.X.partLev i).cylPart.sys true).pts, F.T.i.X.B.a (F.T.i.X.floorPart.val i ((F.T.i.X.partLev i).cylPart.val true z)) = (S₀.withT hT).T.i.X.B.a (ε.φ z) + (fun _ => r) z) (hu' : ∀ z ∉ ((F.T.i.X.partLev i).cylPart.sys true).pts, F.T.i.X.B.u (F.T.i.X.floorPart.val i ((F.T.i.X.partLev i).cylPart.val true z)) = (S₀.withT hT).T.i.X.B.u (ε.φ z))
    (hε : ∀ z, F.𝔓.e b (ε.φ z) = F.T.i.X.floorPart.val i ((F.T.i.X.partLev i).cylPart.val true z)) (w : 𝔤.V 0) (x₁ : PartKer 𝔩.D₀ 𝔩.𝒲 i (𝔩.b i)) (hx₁ : (𝔩.b i).incl (x₁ : 𝔩.Y i) = 𝔩.parts (𝔣.tE (𝔤.point hys) (𝔤.dg hys w)) i)
    (hex : ∃ x', (S₀.withT hT).FloorReadT (𝒪 := 𝔠.orb) 𝔣.𝒜 𝔠.map 𝔩.D₀ i (partVar 𝔩.pt 𝔩.div i) (pts_part F.T.i.X.floorPart pts_subset_markedB i) (𝔩.b i) hc ha hu' (𝔤.pointb hyb b) x' (𝔤.dgb hyb b w)) :
    (S₀.withT hT).FloorReadT (𝒪 := 𝔠.orb) 𝔣.𝒜 𝔠.map 𝔩.D₀ i (partVar 𝔩.pt 𝔩.div i) (pts_part F.T.i.X.floorPart pts_subset_markedB i) (𝔩.b i) hc ha hu' (𝔤.pointb hyb b) x₁ (𝔤.dgb hyb b w) := by
  have h1 := FaceSetup.own_dirs G Λ e h0 (𝔣 := 𝔣) hyb w
  refine Exists.elim h1 fun w₁ hg => ?_
  have hD := hg.1
  have hb := hg.2 b
  refine Exists.elim (FaceSetup.read_val G w₁ b) fun c hd => ?_
  have h2 := hd hc hε hu' 𝔣.𝒜 (S₀.withT hT).𝒜 hD hb
  have h3 := FaceSetup.read_var G b ε hε hD hb
  have h4 : ∀ z, (𝔩.𝒲.A (𝔣.tE (𝔤.point hys) (𝔤.dg hys w)).2).val (F.T.i.X.floorPart.val i ((F.T.i.X.partLev i).cylPart.val true z)) = _ := fun z => (congrArg (fun 𝒲 => (DomainVar.A 𝒲 (𝔣.tE (𝔤.point hys) (𝔤.dg hys w)).2).val (F.T.i.X.floorPart.val i ((F.T.i.X.partLev i).cylPart.val true z))) h𝒲).trans (h3 z)
  exact 𝔩.floorReadT_parts (S₀.withT hT) i hc ha hu' (𝔤.pointb hyb b) _ x₁ hx₁ _ hex h4 c h2
end Read

section Pieces

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q]
  {R : CRRep δ} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u}
  {hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} {𝔰 : GermSetup x 𝔉 hv hu M d d'}
  {𝔭 : GermPieces 𝔰} {𝔣 : GermFace 𝔰.𝔠 hys hF} {𝔩 : GermFloors 𝔣} {hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (𝔰.F.xb b) ∈ R.S.A.X.PObj.smoothSet}
  [∀ i j, Fintype ((𝔰.F.T.i.X.partLev i).cylPart.sys j).Γ] [∀ i, Nonempty ((𝔰.F.T.i.X.partLev i).cylPart.surf true).S]

set_option maxHeartbeats 12800000 in
-- the types contain the data of the chart
/-- **The upper part of a variation of the own germ is read as the variation of the upper floor.** -/
theorem GermPieces.floorReadT_upp (h𝒲 : 𝔩.𝒲 = 𝔰.F.T.i.X.𝓕.domainVar) {ε : ((𝔰.F.T.i.X.partLev true).cylPart.surf true).Iso 𝔭.Su.T.i.X.Srf} (hc : CompatOn ε ((𝔰.F.T.i.X.partLev true).cylPart.sys true) (endSystem δ 𝔭.Su.T.i.X.hB)) {r : ℝ}
    (ha : ∀ z ∉ ((𝔰.F.T.i.X.partLev true).cylPart.sys true).pts, 𝔰.F.T.i.X.B.a (𝔰.F.T.i.X.floorPart.val true ((𝔰.F.T.i.X.partLev true).cylPart.val true z)) = 𝔭.Su.T.i.X.B.a (ε.φ z) + (fun _ => r) z)
    (hu' : ∀ z ∉ ((𝔰.F.T.i.X.partLev true).cylPart.sys true).pts, 𝔰.F.T.i.X.B.u (𝔰.F.T.i.X.floorPart.val true ((𝔰.F.T.i.X.partLev true).cylPart.val true z)) = 𝔭.Su.T.i.X.B.u (ε.φ z))
    (he : ∀ z, 𝔰.F.𝔓.e 𝔰.bu (ε.φ z) = 𝔰.F.T.i.X.floorPart.val true ((𝔰.F.T.i.X.partLev true).cylPart.val true z)) (w : (𝔰.own hd hF.2.isScSmooth.1).V 0)
    (hex : ∃ x', 𝔩.ReadT true 𝔭.Su hc ha hu' ((𝔰.own hd hF.2.isScSmooth.1).pointb hyb 𝔰.bu) x' ((𝔰.own hd hF.2.isScSmooth.1).dgb hyb 𝔰.bu w)) :
    𝔩.ReadT true 𝔭.Su hc ha hu' ((𝔰.own hd hF.2.isScSmooth.1).pointb hyb 𝔰.bu) (𝔩.sE (𝔣.tE ((𝔰.own hd hF.2.isScSmooth.1).point hys) ((𝔰.own hd hF.2.isScSmooth.1).dg hys w))).2.1 ((𝔰.own hd hF.2.isScSmooth.1).dgb hyb 𝔰.bu w) := by
  have h := FaceSetup.floorReadT_own 𝔰.G 𝔰.Λ (𝔰.own_toVarGerm hd hF.2.isScSmooth.1) 𝔰.u₀_eq (𝔩 := 𝔩) h𝒲 hyb 𝔰.bu 𝔭.Su₀ 𝔭.Tu true hc ha hu' he w
  kernel_app h ((𝔩.sE (𝔣.tE ((𝔰.own hd hF.2.isScSmooth.1).point hys) ((𝔰.own hd hF.2.isScSmooth.1).dg hys w))).2.1) (𝔩.parts_true (𝔣.tE ((𝔰.own hd hF.2.isScSmooth.1).point hys) ((𝔰.own hd hF.2.isScSmooth.1).dg hys w))).symm hex

set_option maxHeartbeats 12800000 in
-- the types contain the data of the chart
/-- **The lower part of a variation of the own germ is read as the variation of the lower floor.** -/
theorem GermPieces.floorReadT_low (h𝒲 : 𝔩.𝒲 = 𝔰.F.T.i.X.𝓕.domainVar) {ε : ((𝔰.F.T.i.X.partLev false).cylPart.surf true).Iso 𝔭.Sv.T.i.X.Srf} (hc : CompatOn ε ((𝔰.F.T.i.X.partLev false).cylPart.sys true) (endSystem δ 𝔭.Sv.T.i.X.hB)) {r : ℝ}
    (ha : ∀ z ∉ ((𝔰.F.T.i.X.partLev false).cylPart.sys true).pts, 𝔰.F.T.i.X.B.a (𝔰.F.T.i.X.floorPart.val false ((𝔰.F.T.i.X.partLev false).cylPart.val true z)) = 𝔭.Sv.T.i.X.B.a (ε.φ z) + (fun _ => r) z)
    (hu' : ∀ z ∉ ((𝔰.F.T.i.X.partLev false).cylPart.sys true).pts, 𝔰.F.T.i.X.B.u (𝔰.F.T.i.X.floorPart.val false ((𝔰.F.T.i.X.partLev false).cylPart.val true z)) = 𝔭.Sv.T.i.X.B.u (ε.φ z))
    (he : ∀ z, 𝔰.F.𝔓.e 𝔰.bv (ε.φ z) = 𝔰.F.T.i.X.floorPart.val false ((𝔰.F.T.i.X.partLev false).cylPart.val true z)) (w : (𝔰.own hd hF.2.isScSmooth.1).V 0)
    (hex : ∃ x', 𝔩.ReadT false 𝔭.Sv hc ha hu' ((𝔰.own hd hF.2.isScSmooth.1).pointb hyb 𝔰.bv) x' ((𝔰.own hd hF.2.isScSmooth.1).dgb hyb 𝔰.bv w)) :
    𝔩.ReadT false 𝔭.Sv hc ha hu' ((𝔰.own hd hF.2.isScSmooth.1).pointb hyb 𝔰.bv) (𝔩.sE (𝔣.tE ((𝔰.own hd hF.2.isScSmooth.1).point hys) ((𝔰.own hd hF.2.isScSmooth.1).dg hys w))).2.2 ((𝔰.own hd hF.2.isScSmooth.1).dgb hyb 𝔰.bv w) := by
  have h := FaceSetup.floorReadT_own 𝔰.G 𝔰.Λ (𝔰.own_toVarGerm hd hF.2.isScSmooth.1) 𝔰.u₀_eq (𝔩 := 𝔩) h𝒲 hyb 𝔰.bv 𝔭.Sv₀ 𝔭.Tv false hc ha hu' he w
  kernel_app h ((𝔩.sE (𝔣.tE ((𝔰.own hd hF.2.isScSmooth.1).point hys) ((𝔰.own hd hF.2.isScSmooth.1).dg hys w))).2.2) (𝔩.parts_false (𝔣.tE ((𝔰.own hd hF.2.isScSmooth.1).point hys) ((𝔰.own hd hF.2.isScSmooth.1).dg hys w))).symm hex

end Pieces
end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/

run_cmd
  for n in ["own_dirs", "read_var", "read_val", "floorReadT_own", "floorReadT_upp", "floorReadT_low"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
