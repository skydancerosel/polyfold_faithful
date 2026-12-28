import SFT.Orientation.GermHasCoords
import SFT.Orientation.FloorCoordUniqueT
import SFT.Orientation.FloorCoordForms
import SFT.Hamiltonian.FaceCoordinatesRel

/-!
# The relation of the elements of a floor with the tangent vectors, for the common data

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

* **`BlockData.exists_isFloorCoord_of_op`**: `BlockData.exists_isFloorCoord` with the operators of the two floors in place of the values over the trivial cylinders.
* `GermFloors.ReadT`: the relation `CentreSetup.FloorReadT` for the common data of the two floors. **`GermFloors.ReadT.unique`**: it determines the tangent vector. `GermFace.readK_unique`: the same for the forms on a floor and the vectors of the fibre.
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

/-! ## 1. The coordinates of the floors from the operators of the floors -/

section Op

variable {V T K Z : Type*} {B : Type} [Fintype B] {X W : B → Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
  [∀ b, NormedAddCommGroup (X b)] [∀ b, NormedSpace ℝ (X b)] [∀ b, CompleteSpace (X b)] [∀ b, NormedAddCommGroup (W b)] [∀ b, NormedSpace ℝ (W b)] [∀ b, CompleteSpace (W b)] [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [T1Space Z]
  {EE FF L₂ L₁ F₂ F₁ C D C' D' : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE] [NormedAddCommGroup FF] [NormedSpace ℝ FF] [CompleteSpace FF] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D] [NormedAddCommGroup C'] [NormedSpace ℝ C'] [CompleteSpace C'] [NormedAddCommGroup D'] [NormedSpace ℝ D'] [CompleteSpace D']

set_option maxHeartbeats 1600000 in
-- many spaces with their instances
/-- **`BlockData.exists_isFloorCoord` with the operators of the floors.** `P₂`, `P₁` are the operators of the two floors: for variations which are constant on the pieces the values of `S` on the floors are those of `P₂`, `P₁` (`hop`), and in the coordinates `Au`, `Gu` and `Av`, `Gv` these are `C_u`, `C_v` over the trivial cylinders. `P₂'`, `P₁'` are the same operators in another form. -/
theorem BlockData.exists_isFloorCoord_of_op (𝔅 : BlockData V T K (∀ b, X b) (∀ b, W b) Z) (u v : B) (t : T ≃L[ℝ] EE) (k : K ≃L[ℝ] FF) (s : EE ≃L[ℝ] (ℝ × (L₂ × L₁))) (sF : FF ≃L[ℝ] (PUnit.{1} × (F₂ × F₁)))
    (Au : L₂ ≃L[ℝ] (X u × C)) (Gu : F₂ ≃L[ℝ] (W u × D)) (Av : L₁ ≃L[ℝ] (X v × C')) (Gv : F₁ ≃L[ℝ] (W v × D')) (Cu : FredholmOp C D) (Cv : FredholmOp C' D') (S : T →L[ℝ] K)
    {R₂ : L₂ → X u → Prop} {R₁ : L₁ → X v → Prop} {Q₂ : F₂ → W u → Prop} {Q₁ : F₁ → W v → Prop}
    (hAu : ∀ x, R₂ x (Au x).1) (hAv : ∀ x, R₁ x (Av x).1) (hGu : ∀ f, Q₂ f (Gu f).1) (hGv : ∀ f, Q₁ f (Gv f).1)
    (uAu : ∀ x z z', R₂ x z → R₂ x z' → z = z') (uAv : ∀ x z z', R₁ x z → R₁ x z' → z = z') (uGu : ∀ f g g', Q₂ f g → Q₂ f g' → g = g') (uGv : ∀ f g g', Q₁ f g → Q₁ f g' → g = g')
    (h0 : ∀ w, (s (t (𝔅.D w))).1 = 0) (pu : ∀ w, R₂ (s (t (𝔅.D w))).2.1 (𝔅.Dp w u)) (pv : ∀ w, R₁ (s (t (𝔅.D w))).2.2 (𝔅.Dp w v)) (qu : ∀ f, Q₂ (sF (k f)).2.1 (𝔅.np f u)) (qv : ∀ f, Q₁ (sF (k f)).2.2 (𝔅.np f v))
    (P₂ P₂' : L₂ → F₂) (P₁ P₁' : L₁ → F₁) (e₂ : ∀ y, P₂' y = P₂ y) (e₁ : ∀ y, P₁' y = P₁ y) (a₂ : ∀ y, (Gu (P₂' y)).2 = Cu.1 (Au y).2) (a₁ : ∀ y, (Gv (P₁' y)).2 = Cv.1 (Av y).2)
    (hop : ∀ w, 𝔅.Dp w = 0 → (sF (k (S (𝔅.D w)))).2.1 = P₂ (s (t (𝔅.D w))).2.1 ∧ (sF (k (S (𝔅.D w)))).2.2 = P₁ (s (t (𝔅.D w))).2.2)
    {t₀ : T} (h1 : 0 < 𝔅.ρ t₀) (h2 : 0 < (s (t t₀)).1) :
    ∃ r : ℝ, 0 < r ∧ BlockData.IsFloorCoord (X := X) (W := W) (C := C × C') (D := D × D') 𝔅 u v (Orientation.faceE (E₀ := X u) (E₀' := X v) (t.trans s) Au Av) (Orientation.faceF (F₀ := W u) (F₀' := W v) (k.trans sF) Gu Gv) S (Orientation.prodOp Cu Cv).1 r :=
  𝔅.exists_isFloorCoord u v t k s sF Au Gu Av Gv Cu Cv S hAu hAv hGu hGv uAu uAv uGu uGv h0 pu pv qu qv
    (fun w hw => ⟨(congrArg (fun f => (Gu f).2) ((hop w hw).1.trans (e₂ _).symm)).trans (a₂ _), (congrArg (fun f => (Gv f).2) ((hop w hw).2.trans (e₁ _).symm)).trans (a₁ _)⟩) h1 h2

end Op

open SFT.Fredholm (Ambient SumV sumCS)
open SmallDiskStructure BuildingFamily
open Perturbation BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization ChartTriv

attribute [local instance 2000] completeSpace_kerLoops
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finParts Perturbation.marksFintype

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : a.S.A.X.PObj.Level 1} {T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x)} {𝔠 : GermChart T 𝔉 hv hu M d d'} {hx : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F}


variable {𝔣 : GermFace 𝔠 hx hF} {𝔩 : GermFloors 𝔣} {𝔫 : GermNeck 𝔠 𝔣.𝒜} [IsEmpty (FloorNode T.i.X.B)] [∀ i, Unique {k // T.i.X.isUpper k = i}] {l : ∀ i, List (T.i.X.floorPart.sys i).Γ} {hl : ∀ i, (l i).Nodup} {hl' : ∀ i y, y ∈ l i}

section Frame

variable [∀ i j, Fintype ((T.i.X.partLev i).cylPart.sys j).Γ] [∀ i, Nonempty ((T.i.X.partLev i).cylPart.surf true).S]
  {yb : a.S.A.X.PObj.Level 1} {hyb : a.S.A.X.PObj.levelVal 1 yb ∈ a.S.A.X.PObj.smoothSet}

variable (𝔩) in
/-- **The relation of the elements of the floor `i` with the tangent vectors at an object over it**, for the common data of the two floors. -/
abbrev GermFloors.ReadT (i : Bool) (Sb : CentreSetup a 𝔉 bp hyb) {ε : ((T.i.X.partLev i).cylPart.surf true).Iso Sb.T.i.X.Srf} (hc : CompatOn ε ((T.i.X.partLev i).cylPart.sys true) (endSystem δ Sb.T.i.X.hB)) {r : ℝ}
    (ha : ∀ z ∉ ((T.i.X.partLev i).cylPart.sys true).pts, T.i.X.B.a (T.i.X.floorPart.val i ((T.i.X.partLev i).cylPart.val true z)) = Sb.T.i.X.B.a (ε.φ z) + (fun _ => r) z)
    (hu : ∀ z ∉ ((T.i.X.partLev i).cylPart.sys true).pts, T.i.X.B.u (T.i.X.floorPart.val i ((T.i.X.partLev i).cylPart.val true z)) = Sb.T.i.X.B.u (ε.φ z)) (p : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 yb)) (x : PartKer 𝔩.D₀ 𝔩.𝒲 i (𝔩.b i)) (t : ↥p.T) : Prop :=
  Sb.FloorReadT (𝒪 := 𝔠.orb) 𝔣.𝒜 𝔠.map 𝔩.D₀ i (partVar 𝔩.pt 𝔩.div i) (pts_part T.i.X.floorPart pts_subset_markedB i) (𝔩.b i) hc ha hu p x t

set_option maxHeartbeats 12800000 in
/-- **At most one tangent vector is related to an element of a floor.** -/
theorem GermFloors.ReadT.unique {i : Bool} {Sb : CentreSetup a 𝔉 bp hyb} {ε : ((T.i.X.partLev i).cylPart.surf true).Iso Sb.T.i.X.Srf} {hc : CompatOn ε ((T.i.X.partLev i).cylPart.sys true) (endSystem δ Sb.T.i.X.hB)} {r : ℝ}
    {ha : ∀ z ∉ ((T.i.X.partLev i).cylPart.sys true).pts, T.i.X.B.a (T.i.X.floorPart.val i ((T.i.X.partLev i).cylPart.val true z)) = Sb.T.i.X.B.a (ε.φ z) + (fun _ => r) z}
    {huu : ∀ z ∉ ((T.i.X.partLev i).cylPart.sys true).pts, T.i.X.B.u (T.i.X.floorPart.val i ((T.i.X.partLev i).cylPart.val true z)) = Sb.T.i.X.B.u (ε.φ z)} {p : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 yb)}
    (hs : ∀ z, (ε.φ z ∈ Sb.T.i.X.B.special ↔ T.i.X.floorPart.val i ((T.i.X.partLev i).cylPart.val true z) ∈ T.i.X.B.special) ∧ ¬ Sb.T.i.X.B.IsTrivialCyl (ε.φ z)) (y : PartKer 𝔩.D₀ 𝔩.𝒲 i (𝔩.b i)) (z z' : ↥p.T) (h : 𝔩.ReadT i Sb hc ha huu p y z) (h' : 𝔩.ReadT i Sb hc ha huu p y z') : z = z' :=
  CentreSetup.FloorReadT.unique (fun z => (hs z).1) (fun z => (hs z).2) h h'

set_option maxHeartbeats 12800000 in
/-- **At most one vector of the fibre is related to a form on a floor.** -/
theorem GermFace.readK_unique (𝔣 : GermFace 𝔠 hx hF) {i : Bool} {Sb : CentreSetup a 𝔉 bp hyb} {ε : ((T.i.X.partLev i).cylPart.surf true).Iso Sb.T.i.X.Srf} (hc : CompatOn ε ((T.i.X.partLev i).cylPart.sys true) (endSystem δ Sb.T.i.X.hB)) {p : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 yb)}
    (f : PartForm 𝔣.𝒜 𝔠.map i) (g g' : ↥p.K) (h : Sb.FloorReadK 𝔣.𝒜 𝔠.map i ε p f g) (h' : Sb.FloorReadK 𝔣.𝒜 𝔠.map i ε p f g') : g = g' :=
  CentreSetup.FloorReadK.unique hc h h'

end Frame

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["exists_isFloorCoord_of_op", "ReadT", "unique", "readK_unique"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
