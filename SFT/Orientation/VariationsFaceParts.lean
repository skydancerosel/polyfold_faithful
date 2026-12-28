import SFT.Orientation.VariationsFaceInput
import SFT.Orientation.NeckSlices
import SFT.Orientation.GluedCentre

/-!
# The input for variations, constraints and levels for the two floors with common constants

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The floors are those of `NeckSlices`: the sections of a part and the constants at the interface are read by an isomorphism `T i` in the variables `(section, k)`, `k ∈ K`.

* `Orientation.exists_symm_snd`: the isomorphism of the constants which belongs to `T i`.
* **`CentreSetup.NearFaceCon.varInput_parts`**: `CentreSetup.VarInput` for these floors.
* **`CentreSetup.eventually_varInput`**: this holds at the objects `retr (cenP w)` near the building, for all small gluing parameters `w` with `r > 0`. Only the data of the chart remain as hypotheses.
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

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- **The isomorphism of the constants.** If `T` does not change the sections without constants, the constants of `T⁻¹ (v, k)` depend on `k` only, by an isomorphism `θ`. -/
theorem Orientation.exists_symm_snd {A C K : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K] (T : (A × C) ≃L[ℝ] (A × K)) (hT : ∀ v, T.symm (v, 0) = (v, 0)) : ∃ θ : K ≃L[ℝ] C, ∀ v, (T.symm v).2 = θ v.2 := by
  have hT' : ∀ v, T (v, 0) = (v, 0) := fun v => by rw [← hT v, T.apply_symm_apply]
  have h1 : ∀ v k, (T.symm (v, k)).2 = (T.symm (0, k)).2 := fun v k => by
    rw [show ((v, k) : A × K) = (v, 0) + (0, k) by simp, map_add, hT, Prod.snd_add, zero_add]
  have h2 : ∀ v c, (T (v, c)).2 = (T (0, c)).2 := fun v c => by
    rw [show ((v, c) : A × C) = (v, 0) + (0, c) by simp, map_add, hT', Prod.snd_add, zero_add]
  refine ⟨ContinuousLinearEquiv.equivOfInverse (.snd ℝ A C ∘L (T.symm : (A × K) →L[ℝ] (A × C)) ∘L .inr ℝ A K) (.snd ℝ A K ∘L (T : (A × C) →L[ℝ] (A × K)) ∘L .inr ℝ A C) (fun k => ?_) (fun c => ?_), fun v => h1 v.1 v.2⟩
  · change (T (0, (T.symm (0, k)).2)).2 = k
    rw [← h2 (T.symm (0, k)).1, Prod.mk.eta, T.apply_symm_apply]
  · change (T.symm (0, (T (0, c)).2)).2 = c
    rw [← h1 (T (0, c)).1, Prod.mk.eta, T.symm_apply_apply]

section All

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype


/-! ## 1. The floors in the variables `(section, k)` -/

namespace ChartData

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} [Fintype (endSystem δ X.hB).Γ] [∀ i, Fintype (X.floorPart.sys i).Γ] {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u}
  (ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u) (pt : ∀ i, (X.floorPart.surf i).S)
  {𝒲 : DomainVar X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar} (hs : 𝒲.IsDivided X.floorPart)
  [∀ i, Unique {k // X.isUpper k = i}]

/-- The splitting `oneSplit` has the level of the one floor of the part as its first coordinate. -/
theorem oneSplit_eq (ht : X.B.top = 1) (i : Bool) {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (b : ConstraintCut (partConV 𝒜 h D₀ 𝒲 i) Y) (x : Y) : (oneSplit ho pt hs ht i b).toE x = (((partSplit ho pt hs i b).toE x).1 default, ((partSplit ho pt hs i b).toE x).2) :=
  Prod.ext (congrArg ((partSplit ho pt hs i b).toE x).1 (Subsingleton.elim _ _)) rfl

variable {pF : ∀ i, (X.floorPart.sys i).Γ → Prop} [∀ i, DecidablePred (pF i)] {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] (Tn : ∀ i, (PartSec 𝒜 h i × ({y // pF i y} → ℝ × ℝ)) ≃L[ℝ] (PartSec 𝒜 h i × K))

/-- The variations do not change in the variables `(v, c, w, k)`. -/
theorem partCut_var (i : Bool) {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (b : ConstraintCut (partConV 𝒜 h D₀ 𝒲 i) Y) (x : Y) : ((partCut Tn i b).incl x).1.1 = (b.incl x).1 := rfl

/-- The constants of an element, in terms of the variables `(v, c, w, k)`. -/
theorem partCut_const {θ : ∀ i, K ≃L[ℝ] ({y // pF i y} → ℝ × ℝ)} (hθ : ∀ i v, ((Tn i).symm v).2 = θ i v.2) (i : Bool) {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (b : ConstraintCut (partConV 𝒜 h D₀ 𝒲 i) Y) (x : Y) :
    (b.incl x).2.1 = (endSplit (pF i)).symm (((partCut Tn i b).incl x).1.2, θ i ((partCut Tn i b).incl x).2.2) := by
  refine ((endSplit (pF i)).symm_apply_apply (b.incl x).2.1).symm.trans (congrArg (endSplit (pF i)).symm (Prod.ext rfl ?_))
  exact (congrArg Prod.snd ((Tn i).symm_apply_apply ((b.incl x).2.2, (endSplit (pF i) (b.incl x).2.1).2))).symm.trans (hθ i _)

end ChartData

/-! ## 2. The input at `y` -/

namespace CentreSetup

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x y : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet} {S : CentreSetup a 𝔉 bp hy}
  {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u} [Fintype (endSystem δ T.i.X.hB).Γ] [∀ i, Fintype (T.i.X.floorPart.sys i).Γ]
  {C₁ : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C₁} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C₁ Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V')
  (hyT : y ∈ T.V) (hyN : (T.pt y).1 ∈ Fch.N) {A : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (d : FillData A) (hp : d.p = (ChartTriv.faceData Fch hV hyT hy hyN).param.dr)
  {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y).1 (T.pt y).2)} {C : Perturbation.Change S.T.i.X T.i.X (T.pt y).2 Φ₀} (hI : S.IsIdOf hyT Φ₀)

set_option maxHeartbeats 1600000

-- the two floors at the building
variable {D₀ : PunctChoice (endSystem δ T.i.X.hB) J T.i.X.B.a T.i.X.B.u} (ho : HasOrbitEnds (endSystem δ T.i.X.hB) J T.i.X.B.a T.i.X.B.u) (pt : ∀ i, (T.i.X.floorPart.surf i).S)
  {𝒲 : DomainVar T.i.X.Srf.j {x : T.i.X.Srf.S | x.2 ∈ (markedPieces T.i.X.B T.i.X.P x.1).Z} T.i.X.𝓕.DefPar} (hs : 𝒲.IsDivided T.i.X.floorPart)
  {X₀ : Type} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀] (c₀ : ConstraintCut ((T.i.X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 T.i.X.𝓕.DefPar) X₀)
  {Y₂ Y₁ : Type} [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] (b₂ : ConstraintCut (partConV 𝒜 h D₀ 𝒲 true) Y₂) (b₁ : ConstraintCut (partConV 𝒜 h D₀ 𝒲 false) Y₁)
  [IsEmpty (FloorNode T.i.X.B)] (hD : CutVanishes D₀ T.i.X.condPts) (ht : T.i.X.B.top = 1)
  {Nx : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] (KSrc T.i.X 𝒜 h) 0} (hNx : ∀ q, Nx (Nx q) = 0) (hNp : ∀ q, (Nx q).1.1 = 0 ∧ (Nx q).2 = 0 ∧ SecSp.par (secO (Nx q)) = 0)
  [∀ i, Unique {k // T.i.X.isUpper k = i}] {pF : ∀ i, (T.i.X.floorPart.sys i).Γ → Prop} [∀ i, DecidablePred (pF i)] (hpF : ∀ i (y : (T.i.X.floorPart.sys i).Γ), pF i y ↔ T.i.X.floorPart.val i y.1 ∉ T.i.X.B.neg ∪ T.i.X.B.pos)
-- the sections of the parts with the constants in `K`, and the operators in these variables
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] {Tn : ∀ i, (PartSec 𝒜 h i × ({y // pF i y} → ℝ × ℝ)) ≃L[ℝ] (PartSec 𝒜 h i × K)} (hT0 : ∀ i v, (Tn i).symm (v, 0) = (v, 0)) {Rn : ∀ i, FredholmOp (PartSec 𝒜 h i × K) (PartForm 𝒜 h i)}
  {B₂ : (𝒲.partV T.i.X.floorPart true × ({y // ¬pF true y} → ℝ × ℝ)) →L[ℝ] PartForm 𝒜 h true} {B₁ : (𝒲.partV T.i.X.floorPart false × ({y // ¬pF false y} → ℝ × ℝ)) →L[ℝ] PartForm 𝒜 h false}
  {s₂ : ShiftSplit ((partCut Tn true b₂).op B₂ (Rn true)) ℝ (PartKer D₀ 𝒲 true b₂)} {s₁ : ShiftSplit ((partCut Tn false b₁).op B₁ (Rn false)) ℝ (PartKer D₀ 𝒲 false b₁)}
  (hs₂ : ∀ x, s₂.toE x = (((partSplit ho pt hs true b₂).toE x).1 default, ((partSplit ho pt hs true b₂).toE x).2)) (hs₁ : ∀ x, s₁.toE x = (((partSplit ho pt hs false b₁).toE x).1 default, ((partSplit ho pt hs false b₁).toE x).2))
  (ζK : K ≃L[ℝ] (IfacePair T.i.X.B → ℝ × ℝ))
  (hζ₂ : ∀ v z (y : {y // pF true y}), T.i.X.floorPart.val true y.1.1 = z.1.2 → ζK v.2 z = ((((Tn true).symm v).2 y).1, (((Tn true).symm v).2 y).2 * (T.i.X.floorPart.choice D₀ true y.1).A))
  (hζ₁ : ∀ v z (y : {y // pF false y}), T.i.X.floorPart.val false y.1.1 = z.1.1 → ζK v.2 z = ((((Tn false).symm v).2 y).1, (((Tn false).symm v).2 y).2 * (T.i.X.floorPart.choice D₀ false y.1).A))

variable {hc : S.T.i.X.floorLev.cyl = ∅} [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (T.i.X.glPieces (T.pt y).1)).S]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0).pt) V}
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  {c : ConstraintCut ((S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 V) X₁} {c' : ConstraintCut (conFree (V' := NeckVars T.i.X.𝓕 (T.pt y).1) S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0) (S.glFree C T.i.X.cylF T.i.X.cylF_subset)) X₂}
  {hW : (endSystem δ S.T.i.X.hB).pts ⊆ S.T.i.X.B.special ∪ range (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0).pt}


include ho hI hNp hT0 hs₂ hs₁ hζ₂ hζ₁ in
/-- **The input for variations, constraints and levels** for the floors of a building with two floors, with common constants at the interface. -/
theorem NearFaceCon.varInput_parts (hB : ∀ m, T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hr : ∀ l, 0 < (T.pt y).1.1.1 l)
    (hcl : ∀ v, General.H1.mk T.i.X.Srf.j {x : T.i.X.Srf.S | x.2 ∈ (markedPieces T.i.X.B T.i.X.P x.1).Z} (𝒲.A v) = General.H1.mk T.i.X.Srf.j {x : T.i.X.Srf.S | x.2 ∈ (markedPieces T.i.X.B T.i.X.P x.1).Z} (T.i.X.𝓕.domainVar.A v))
    (hA : ∀ z : FreePunct T.i.X.B, (D₀ ⟨z.1, PEnd.pt_mem (.inr (.inr z))⟩).A ≠ 0)
    (hy₀ : S.NearFaceCon C hc 0) (p : (endSystem δ S.T.i.X.hB).Γ → Prop) [DecidablePred p] (hp0 : ∀ x, ¬p x) :
    S.VarInput (C := C) (hc := hc) (j := 0) (hW := hW) (p := p) 𝒱 c c' (faceTan Fch hV hyT hyN d hp) hpF hs s₂ s₁ pt D₀ hA hp0 (.refl ℝ _) (.refl ℝ _) (.refl ℝ _) (.refl ℝ _) ζK (floorS ho pt hs c₀ b₂ b₁ hD ht hNx) d.totA := by
  exact (Classical.skolem.1 fun i => Orientation.exists_symm_snd (Tn i) (hT0 i)).elim fun θ hθ =>
    hy₀.varInput Fch hV hyT hyN d hp hI ho pt hs c₀ b₂ b₁ hD ht hNx hNp hpF (fun x => (hs₂ x).trans (oneSplit_eq (X := T.i.X) ho pt hs ht true b₂ x).symm) (fun x => (hs₁ x).trans (oneSplit_eq (X := T.i.X) ho pt hs ht false b₁ x).symm) θ
      (partCut_var (X := T.i.X) Tn true b₂) (partCut_var (X := T.i.X) Tn false b₁) (partCut_const (X := T.i.X) Tn hθ true b₂) (partCut_const (X := T.i.X) Tn hθ false b₁) ζK
      (fun k z y hy => (hζ₂ (0, k) z y hy).trans (congrArg (fun q : {y // pF true y} → ℝ × ℝ => ((q y).1, (q y).2 * (T.i.X.floorPart.choice D₀ true y.1).A)) (hθ true (0, k))))
      (fun k z y hy => (hζ₁ (0, k) z y hy).trans (congrArg (fun q : {y // pF false y} → ℝ × ℝ => ((q y).1, (q y).2 * (T.i.X.floorPart.choice D₀ false y.1).A)) (hθ false (0, k))))
      hB hr hcl hA (fun n₂ n₁ => (exists_part_values (X := T.i.X) (D₀ := D₀) (𝒱 := 𝒲) hT0 true 0 n₂).elim fun v₂ h₂ => (exists_part_values (X := T.i.X) (D₀ := D₀) (𝒱 := 𝒲) hT0 false 0 n₁).elim fun v₁ h₁ => ⟨((v₁, v₂), 0), h₂.2, h₁.2⟩) p hp0

include ho hNp hT0 hs₂ hs₁ hζ₂ hζ₁ hV in
/-- **The input for variations, constraints and levels near the building.** Let `T` be a chart centred at a building with two floors, of all classes and without nodes, which is a building with area on the floors (`hB`) and has no trivial cylinder glued from trivial cylinders (`hsep`). For all small gluing parameters `w` with positive components, at every smooth object `y` whose point in the chart is `retr (cenP w)`, the elements of the two floors are glued to the elements at `y`, with the isomorphism `deltaFloors` for the variations and the constants at the free ends, for all choices at `y`. -/
theorem eventually_varInput (hB : ∀ m, T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hsp : ∀ c, IsSplit (T.i.X.𝓕.S.G c).𝔡) (hsep : T.i.X.B.CylSeparated)
    (hcl : ∀ v, General.H1.mk T.i.X.Srf.j {x : T.i.X.Srf.S | x.2 ∈ (markedPieces T.i.X.B T.i.X.P x.1).Z} (𝒲.A v) = General.H1.mk T.i.X.Srf.j {x : T.i.X.Srf.S | x.2 ∈ (markedPieces T.i.X.B T.i.X.P x.1).Z} (T.i.X.𝓕.domainVar.A v)) :
    ∀ᶠ w in 𝓝 (0 : GlPar T.i.X), w.Pos → ∀ {y : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy) (hyT : y ∈ T.V) (_ : (T.pt y).1 = T.i.X.retr.toFun (cenP T.i.X w)) (hyN : (T.pt y).1 ∈ Fch.N)
      {A : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (d : FillData A) (hp : d.p = (ChartTriv.faceData Fch hV hyT hy hyN).param.dr)
      {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y).1 (T.pt y).2)} (C : Perturbation.Change S.T.i.X T.i.X (T.pt y).2 Φ₀) (_ : S.IsIdOf hyT Φ₀) (hc : S.T.i.X.floorLev.cyl = ∅) [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (T.i.X.glPieces (T.pt y).1)).S]
      {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0).pt) V)
      {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
      (c : ConstraintCut ((S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 V) X₁) (c' : ConstraintCut (conFree (V' := NeckVars T.i.X.𝓕 (T.pt y).1) S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0) (S.glFree C T.i.X.cylF T.i.X.cylF_subset)) X₂)
      (hW : (endSystem δ S.T.i.X.hB).pts ⊆ S.T.i.X.B.special ∪ range (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0).pt) (p : (endSystem δ S.T.i.X.hB).Γ → Prop) [DecidablePred p] (hp0 : ∀ x, ¬p x),
      S.VarInput (C := C) (hc := hc) (j := 0) (hW := hW) (p := p) 𝒱 c c' (faceTan Fch hV hyT hyN d hp) hpF hs s₂ s₁ pt D₀ (fun z => slope_ne_zero_of_orbit ho D₀ ⟨z.1, PEnd.pt_mem (.inr (.inr z))⟩) hp0 (.refl ℝ _) (.refl ℝ _) (.refl ℝ _) (.refl ℝ _) ζK (floorS ho pt hs c₀ b₂ b₁ hD ht hNx) d.totA := by
  filter_upwards [eventually_retr_cen (X := T.i.X) (eventually_nearFaceCon (a := a) (bp := bp) (𝔉 := 𝔉) T.i.X h hsp hsep)] with w hw hpos
  intro y hy S hyT hyw hyN A d hp Φ₀ C hI hc _ _ V _ _ _ _ 𝒱 X₁ X₂ _ _ _ _ _ _ c c' hW p _ hp0
  have h1 := hw fun m => (hpos.1 m).le
  rw [← hyw] at h1
  have hr : ∀ l, 0 < (T.pt y).1.1.1 l := fun l => (congrFun h1.2.2.2.1 l).symm ▸ hpos.1 l
  exact NearFaceCon.varInput_parts Fch hV hyT hyN d hp hI ho pt hs c₀ b₂ b₁ hD ht hNx hNp hpF hT0 hs₂ hs₁ ζK hζ₂ hζ₁ hB hr hcl _ (h1.2.1 h1.2.2.2.2.2 h1.2.2.1 (fun l => (hr l).ne') S C hc 0) p hp0

end CentreSetup

end All

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["oneSplit_eq", "partCut_var", "partCut_const", "varInput_parts", "eventually_varInput"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
