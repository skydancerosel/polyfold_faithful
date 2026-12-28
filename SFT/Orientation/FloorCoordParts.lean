import SFT.Orientation.GermPath
import SFT.Orientation.FloorCoordSign
import SFT.Orientation.CurveRelation
import SFT.Orientation.GermShiftDg
import SFT.Orientation.VariationsFaceFloors
import SFT.Perturbation.ProductPositionFaceGerm

/-!
# The parts of a tangent vector on the two floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Section 9.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `x` be a building with two floors and `e` a vector of variables at the centre of a chart at `x`. The splitting `floorS` gives an element on each floor.

* `GermFloors.parts`: these elements as a variation of the domain, constants and a section. **`GermFloors.parts_var`**, **`GermFloors.parts_values`**: their variation and their values are those of the direction which corresponds to `e`, without a shift.
* `isRelatedOnPart_of_values`: elements with the same variation and with values which differ by a constant in the direction `∂_a` describe the same variation on a part.
* `FaceSetup.own_par`: the germ of the compatible charts, seen from `u₀ = 0`, does not change the parameter of the gluing. `FaceSetup.own_dg`: its derivatives.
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
open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization ChartTriv
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finParts


section Related

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {X : NodedSurface} {W : EndSystem X} [Fintype W.Γ]
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) (𝒰 : W.Partition Bool) (i : Bool) [∀ i, Fintype (𝒰.sys i).Γ] (D₀ : PunctChoice W J a u) (D' : PunctChoice (𝒰.sys i) J (fun y => a (𝒰.val i y)) fun y => u (𝒰.val i y)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  {K : Type} (Z₀ : Set X.S) {Z : Set X.S} {Z' : Set (𝒰.surf i).S} {V₁ V' : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  (𝒱₁ : DomainVar X.j Z V₁) (𝒱' : DomainVar (𝒰.surf i).j Z' V') (𝓁 : FloorLevels W K)

/-- **Elements with the same variation on the part, whose values differ by a constant in the direction `∂_a`**, describe the same variation on the part; the vector field is `0`. -/
theorem isRelatedOnPart_of_values {x : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w : V' × Dom ((𝒰.sys i).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) hℓ}
    (hA : ∀ y, (𝒱₁.A x.1).val (𝒰.val i y) = (𝒱'.A w.1).val y) (c : ℝ) (hv : ∀ y ∉ (𝒰.sys i).pts, fullEv m (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) (D'.fields 𝒜 (𝒰.restr_map h i)) hℓ y w.2 = fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (𝒰.val i y) x.2 + (c, 0)) :
    IsRelatedOnPart 𝒜 h 𝒰 i D₀ D' hℓ m Z₀ 𝒱₁ 𝒱' 𝓁 x w := by
  refine ⟨fun _ => c, fun _ => 0, smoothVectorField_zero, fun _ _ => rfl, ?_, fun y hy => (hv y hy).trans (congrArg (_ + ·) ?_)⟩
  · refine (congrArg (IsDbar (𝒰.surf i).j fun _ => 0) (funext fun y => ?_)).mp isDbar_zero
    have e1 : ((Complex.I / 2) • 𝒱₁.A x.1).val (𝒰.val i y) = ((Complex.I / 2) • 𝒱'.A w.1).val y :=
      ContinuousLinearMap.ext fun v => smul_val_part 𝒰 i _ _ _ y v (congrArg (fun L : E2 →L[ℝ] E2 => L v) (hA y))
    rw [e1, sub_self]
  · rw [map_zero, zero_add]

end Related

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q]
  {R : CRRep δ} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}


section Values

variable {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝔠 : GermChart T 𝔉 hv hu M d d'} {𝔣 : GermFace 𝔠 hys hF} (𝔩 : GermFloors 𝔣) [IsEmpty (FloorNode T.i.X.B)]

set_option maxHeartbeats 1600000 in
-- the types contain the data of the chart
/-- **The parts of a tangent vector on the two floors**: a variation of the domain, constants and a section. -/
def GermFloors.parts (e : (KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) (i : Bool) := partsOf 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish (e + 𝔩.N e) i

set_option maxHeartbeats 1600000 in
-- the types contain the data of the chart
theorem GermFloors.parts_true (e : (KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) : 𝔩.parts e true = (𝔩.b true).incl ((𝔩.sE e).2.1 : 𝔩.Y true) := rfl

set_option maxHeartbeats 1600000 in
-- the types contain the data of the chart
theorem GermFloors.parts_false (e : (KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) : 𝔩.parts e false = (𝔩.b false).incl ((𝔩.sE e).2.2 : 𝔩.Y false) := rfl

set_option maxHeartbeats 1600000 in
-- the types contain the data of the chart
/-- The variation of a part is the variation of the vector. -/
theorem GermFloors.parts_var (e : (KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) (i : Bool) (y : (T.i.X.floorPart.surf i).S) : ((partVar 𝔩.pt 𝔩.div i).A (𝔩.parts e i).1).val y = (𝔩.𝒲.A e.2).val (T.i.X.floorPart.val i y) :=
  (DomainVar.restr_val T.i.X.floorPart 𝔩.pt 𝔩.𝒲 (DomainVar.partE 𝔩.div) (DomainVar.partE_val _) (fun i => (𝔩.parts e i).1) i y).trans
    (congrArg (fun v => (𝔩.𝒲.A v).val (T.i.X.floorPart.val i y)) ((var_part 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish (e + 𝔩.N e)).trans (unip_components 𝔩.par e).2))

set_option maxHeartbeats 1600000 in
-- the types contain the data of the chart
/-- The values of a part are the values of the direction. -/
theorem GermFloors.parts_values (e : (KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) (i : Bool) {y : (T.i.X.floorPart.surf i).S} (hy : T.i.X.floorPart.val i y ∉ (endSystem δ T.i.X.hB).pts) :
    cvT T.i.X.N (fullEv 0 (isMatched_mapBundle 𝔣.𝒜 (T.i.X.floorPart.restr_map 𝔠.map i)) ((T.i.X.floorPart.choice 𝔩.D₀ i).fields 𝔣.𝒜 (T.i.X.floorPart.restr_map 𝔠.map i)) (le_refl 2) y (𝔩.parts e i).2) = derMap T.i.X.𝓕.𝔅 T.i.X.L T.i.X.v₀ (T.i.X.floorPart.val i y) (𝔣.C.tanB e).1.2.2 :=
  derMap_part 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔩.tot e i hy

end Values

section Own

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q]
  {R : CRRep δ} {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet}
  -- the compatible charts, their germ seen from `u₀ = 0`
  {𝒥 : Type} [Fintype 𝒥] {F : FaceSetup R x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U) {ι : Type} [Fintype ι] (Λ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))
  {u₀ : F.X.Var 0} {hu₀ : u₀ ∈ U} {h₀ : u₀ ∈ F.X.Var.smooth} {xb : 𝒥 → R.S.A.X.PObj.Level 1} {hx : R.S.A.X.PObj.levelVal 1 x = (F.germ G Λ).pt u₀} {hxb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) = (F.germ G Λ).ptb b u₀}
  {𝔤 : PartGerm R.S.A R.F x xb fun _ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} (e : 𝔤.toVarGerm = F.germShift G Λ hu₀ h₀ hx hxb) (h0 : u₀ = 0)

/-- The derivatives of the germ of the compatible charts, in the coordinates of `F`: the parameters `r` are fixed. -/
theorem FaceSetup.germ_deriv_r (w₁ : (F.germ G Λ).V 0) (l : Fin F.B.top) : (show F.X.Sp 0 from scDeriv (F.germ G Λ).U (F.germ G Λ).g 0 w₁).1.1 l = 0 := G.deriv_r w₁ l

set_option maxHeartbeats 3200000 in
-- the coordinates of the germ are those of the chart
include e h0 in
/-- **The own germ does not move the gluing parameter.** -/
theorem FaceSetup.own_par (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet) (hmb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ ((F.germ G Λ).cb b).φ.source) (w : 𝔤.V 0) (l : Fin F.T.i.X.B.top) :
    (show F.T.i.X.Sp 0 from ((𝔤.point hys).transferT (F.T.centrePt F.T.mem hys) (𝔤.dg hys w)).1).1.1 l = 0 :=
  (PartGerm.dg_of_shift (F.germ G Λ) (hx := hx) (hxb := hxb) (𝔤 := 𝔤) (hu := hu₀) (h₀ := h₀) e h0 hys (F.germ G Λ).mem hyb hmb w).elim fun w₁ h =>
    (congrArg (fun q : (F.germ G Λ).c.φ.model.E 0 => (show F.X.Sp 0 from q).1.1 l) h.1).trans (F.germ_deriv_r G Λ w₁ l)

set_option maxHeartbeats 3200000 in
-- the coordinates of the germ are those of the chart
omit [Fintype 𝒥] in
/-- **The derivatives of the own germ**, read in the charts of `F`: for the building and for all parts they are the derivatives of the compatible charts in the same direction `w₁`. -/
theorem FaceSetup.own_dg {hxb : ∀ b, R.S.A.X.PObj.levelVal 1 (F.xb b) = (F.germ G Λ).ptb b u₀} {𝔤 : PartGerm R.S.A R.F x F.xb fun _ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} (e : 𝔤.toVarGerm = F.germShift G Λ hu₀ h₀ hx hxb) (h0 : u₀ = 0)
    (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (F.xb b) ∈ R.S.A.X.PObj.smoothSet) (w : 𝔤.V 0) : ∃ w₁ : F.X.Var 0,
    (show F.X.Sp 0 from ((𝔤.point hys).transferT (F.T.centrePt F.T.mem hys) (𝔤.dg hys w)).1) = scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w₁ ∧
      ∀ b, (show (F.Xb b).Sp 0 from ((𝔤.pointb hyb b).transferT ((F.Tb b).centrePt (F.Tb b).mem (hyb b)) (𝔤.dgb hyb b w)).1) = scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) U (F.gb b) 0 w₁ :=
  PartGerm.dg_of_shift (F.germ G Λ) (hx := hx) (hxb := hxb) (𝔤 := 𝔤) (hu := hu₀) (h₀ := h₀) e h0 hys (F.germ G Λ).mem hyb (F.germ G Λ).memb w

end Own

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/

run_cmd
  for n in ["parts", "parts_true", "parts_false", "parts_var", "parts_values", "isRelatedOnPart_of_values", "germ_deriv_r", "own_par", "own_dg"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
