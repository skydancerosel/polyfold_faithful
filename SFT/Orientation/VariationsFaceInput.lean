import SFT.Orientation.VariationsFaceFloors
import SFT.Orientation.VariationsFaceData
import SFT.Orientation.FloorGluingLevels
import SFT.Orientation.FaceData
import SFT.Orientation.FloorExample

/-!
# The input for variations, constraints and levels at an object near a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `T` be a chart at a building with two floors, of all classes and without nodes, and `y` a smooth object near it with one floor and `r > 0`, at which the conditions `NearFaceCon` hold.

* `CentreSetup.lev_glueFam`, `CentreSetup.IsCoord.rel_faceDir`: the level of the glued element at `y`, and its relation to the direction `Dir x`.
* `CentreSetup.NearFaceCon.exists_lev`: the linear function `lev` of `IsFloorGluing`, the difference of the levels for the anchors of the two floors.
* `CentreSetup.NearFaceCon.varInput_of_dir`: `CentreSetup.VarInput` for all coordinates of the parameters with first coordinate `-ṙ`, if the elements of the floors correspond to the direction `Dir x`.
* **`CentreSetup.NearFaceCon.varInput`**: `CentreSetup.VarInput` for the two floors at the building. All hypotheses are on the chart at the building and the variables of its floors.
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

section All

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

namespace CentreSetup

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x y : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet} {S : CentreSetup a 𝔉 bp hy}
  {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u} [Fintype (endSystem δ T.i.X.hB).Γ] [∀ i, Fintype (T.i.X.floorPart.sys i).Γ]
  {C₁ : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C₁} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C₁ Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V')
  (hyT : y ∈ T.V) (hyN : (T.pt y).1 ∈ Fch.N) {A : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (d : FillData A) (hp : d.p = (ChartTriv.faceData Fch hV hyT hy hyN).param.dr)
  {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y).1 (T.pt y).2)} {C : Perturbation.Change S.T.i.X T.i.X (T.pt y).2 Φ₀} (hI : S.IsIdOf hyT Φ₀)

set_option maxHeartbeats 1600000

/-! ## 1. General coordinates of the parameters -/

section Abstract

-- the two floors at the building
variable {D₀ : PunctChoice (endSystem δ T.i.X.hB) J T.i.X.B.a T.i.X.B.u} (pt : ∀ i, (T.i.X.floorPart.surf i).S)
  {𝒲 : DomainVar T.i.X.Srf.j {x : T.i.X.Srf.S | x.2 ∈ (markedPieces T.i.X.B T.i.X.P x.1).Z} T.i.X.𝓕.DefPar} (hs : 𝒲.IsDivided T.i.X.floorPart)
  {pF : ∀ i, (T.i.X.floorPart.sys i).Γ → Prop} [∀ i, DecidablePred (pF i)] (hpF : ∀ i (y : (T.i.X.floorPart.sys i).Γ), pF i y ↔ T.i.X.floorPart.val i y.1 ∉ T.i.X.B.neg ∪ T.i.X.B.pos)
-- the same floors in the variables: variation, constants at the free ends, section, constants at the interface
variable {E₂ E₁ K F₂ F₁ Y₂ Y₁ L₂ L₁ : Type} [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {B₂ : (𝒲.partV T.i.X.floorPart true × ({y // ¬pF true y} → ℝ × ℝ)) →L[ℝ] F₂} {B₁ : (𝒲.partV T.i.X.floorPart false × ({y // ¬pF false y} → ℝ × ℝ)) →L[ℝ] F₁}
  {e₂ : ((𝒲.partV T.i.X.floorPart true × ({y // ¬pF true y} → ℝ × ℝ)) × (E₂ × K)) →L[ℝ] (∀ z : {z : T.i.X.K.pts // T.i.X.isUpper (T.i.X.floorLev.fl z.1) = true}, RN (T.i.X.K.type z.1).d × (Fin (levN T.i.X z.1) → ℝ))} {e₁ : ((𝒲.partV T.i.X.floorPart false × ({y // ¬pF false y} → ℝ × ℝ)) × (E₁ × K)) →L[ℝ] (∀ z : {z : T.i.X.K.pts // T.i.X.isUpper (T.i.X.floorLev.fl z.1) = false}, RN (T.i.X.K.type z.1).d × (Fin (levN T.i.X z.1) → ℝ))} {c₂ : ConstraintCut e₂ Y₂} {c₁ : ConstraintCut e₁ Y₁}
  {s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂} {s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁} {s : (KSrc T.i.X 𝒜 h) 0 ≃L[ℝ] (ℝ × (L₂ × L₁))}
  (ζK : K ≃L[ℝ] (IfacePair T.i.X.B → ℝ × ℝ)) [IsEmpty (FloorNode T.i.X.B)]

variable {hc : S.T.i.X.floorLev.cyl = ∅} [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (T.i.X.glPieces (T.pt y).1)).S]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0).pt) V}
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  {c : ConstraintCut ((S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 V) X₁} {c' : ConstraintCut (conFree (V' := NeckVars T.i.X.𝓕 (T.pt y).1) S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0) (S.glFree C T.i.X.cylF T.i.X.cylF_subset)) X₂}
  {hW : (endSystem δ S.T.i.X.hB).pts ⊆ S.T.i.X.B.special ∪ range (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0).pt}

/-- The first coordinate of `yFloor` is the level. -/
theorem yFloor_fst (ξ : X₁) : ((S.yFloor C hc 0 𝒱 hW c).toE ξ).1 = (S.glLevels C hc 0).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (c.incl ξ).2 0 :=
  congrArg ((S.glLevels C hc 0).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (c.incl ξ).2) (S.subsingleton_floor.elim _ _)

variable {κ : ℝ} {Kc : NeckVars T.i.X.𝓕 (T.pt y).1 →L[ℝ] Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)} {Θ : X₂ ≃L[ℝ] X₁} {N : S.Src 0 →L[ℝ] S.Src 0}
  {aL : rangeS d.p ≃L[ℝ] LinearMap.ker (cutLevel c ((S.glLevels C hc 0).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2)) : X₁ →ₗ[ℝ] Fin (S.T.i.X.B.top + 1) → ℝ)}

/-- The level of the glued element at `y` is the shift `t₁` of the lowest floor. -/
theorem lev_glueFam (x : Y₂ × Y₁) :
    (S.glLevels C hc 0).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (c.incl (floorGlueFam s₂ s₁ (S.yFloor C hc 0 𝒱 hW c) s d.totA aL (κ • ((S.yFloor C hc 0 𝒱 hW c).incl (aL (d.totA (s.symm (1, 0))).1))) x)).2 0 = (s₁.toE x.2).1 :=
  (yFloor_fst (𝒱 := 𝒱) (hW := hW) _).symm.trans (Orientation.lev_floorGlueFam (d := S.yFloor C hc 0 𝒱 hW c) (.fst ℝ ℝ _ ∘L (S.yFloor C hc 0 𝒱 hW c).toE.toContinuousLinearMap) (fun y => congrArg Prod.fst ((S.yFloor C hc 0 𝒱 hW c).toE_incl y)) (congrArg Prod.fst ((S.yFloor C hc 0 𝒱 hW c).toE_shift 1)) rfl x)

/-- The glued element at `y` is related to the direction `Dir x`. -/
theorem IsCoord.rel_faceDir (H : S.IsCoord 𝒱 hW c c' (faceTan Fch hV hyT hyN d hp) Kc Θ N aL) (x : Y₂ × Y₁) :
    S.RelDir C hc 0 N 𝒱 c (faceDir Fch hV hyT hyN d hp s₂ s₁ s κ x) (floorGlueFam s₂ s₁ (S.yFloor C hc 0 𝒱 hW c) s d.totA aL (κ • ((S.yFloor C hc 0 𝒱 hW c).incl (aL (d.totA (s.symm (1, 0))).1))) x) :=
  relDir_dirMap (s₂ := s₂) (s₁ := s₁) (s := s) (A := d.totA) (κ := κ) (τ := (Reads.tanChange (p' := S.T.centrePt S.T.mem hy) (faceTan Fch hV hyT hyN d hp) S.M.tan).toLinearMap) H.rel H.shift rfl x

include hI in
/-- **The level at `y`**: there is a linear function `lev` which is `0` on the glued slices and on the shift, and positive on the parameter which points away from the building. -/
theorem NearFaceCon.exists_lev (hy₀ : S.NearFaceCon C hc 0) (H : S.IsCoord 𝒱 hW c c' (faceTan Fch hV hyT hyN d hp) Kc Θ N aL) (hr : ∀ l, (T.pt y).1.1.1 l ≠ 0) (l : Fin T.i.X.B.top) (hs₀ : ∀ e : (KSrc T.i.X 𝒜 h) 0, e.1.1 l = -(s e).1) (hκ0 : 0 < κ)
    (s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂) (s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁) :
    ∃ lev : X₁ →L[ℝ] ℝ, (∀ y : L₂ × L₁, lev (sliceGlue (S.yFloor C hc 0 𝒱 hW c) s d.totA aL y).1 = 0) ∧ lev ((S.yFloor C hc 0 𝒱 hW c).shift 1) = 0 ∧ 0 < lev (κ • ((S.yFloor C hc 0 𝒱 hW c).incl (aL (d.totA (s.symm (1, 0))).1))) ∧ 0 < lev ((S.yFloor C hc 0 𝒱 hW c).incl (aL (d.totA (s.symm (1, 0))).1)) := by
  have r := faceDir_levels Fch hV hyT hyN d hp C hI (s₂ := s₂) (s₁ := s₁) hs₀ hκ0
  exact (hy₀.anchor 𝒱).elim fun R hR => (hy₀.level 𝒱 l.succ l.castSucc).elim fun μ hμ =>
    ⟨levAnchor c c' Θ (S.glLevels C hc l.succ) (S.glLevels C hc l.castSucc) R (fun v h1 => hR.2 1 zero_le_one le_rfl v (by rw [one_smul]; exact h1)) μ 0,
      hy₀.levels_floorGlueFam hr H.isVar H.elt H.con hR.1 (fun v h1 => hR.2 1 zero_le_one le_rfl v (by rw [one_smul]; exact h1)) 0 hμ (l := l) (s₂ := s₂) (s₁ := s₁) (d := S.yFloor C hc 0 𝒱 hW c) (s := s) (A := d.totA) (aL := aL) (v₀ := (κ • ((S.yFloor C hc 0 𝒱 hW c).incl (aL (d.totA (s.symm (1, 0))).1)), (0 : LinearMap.ker (d.p : (KSrc T.i.X 𝒜 h) 0 →ₗ[ℝ] (KSrc T.i.X 𝒜 h) 0))))
        (H.rel_faceDir Fch hV hyT hyN d hp) (H.rel _) r.1 r.2.1 r.2.2.1 r.2.2.2⟩

include hI in
/-- `IsFloorGluing` at `y` for a fixed second component `g₀` of the parameters, if the four relations of the levels hold for `lev`. -/
theorem NearFaceCon.exists_isFloorGluing_dir (hy₀ : S.NearFaceCon C hc 0) (H : S.IsCoord 𝒱 hW c c' (faceTan Fch hV hyT hyN d hp) Kc Θ N aL) (hB : ∀ m, T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hr : ∀ l, 0 < (T.pt y).1.1.1 l)
    (hcl : ∀ v, General.H1.mk T.i.X.Srf.j {x : T.i.X.Srf.S | x.2 ∈ (markedPieces T.i.X.B T.i.X.P x.1).Z} (𝒲.A v) = General.H1.mk T.i.X.Srf.j {x : T.i.X.Srf.S | x.2 ∈ (markedPieces T.i.X.B T.i.X.P x.1).Z} (T.i.X.𝓕.domainVar.A v))
    (hA : ∀ z : FreePunct T.i.X.B, (D₀ ⟨z.1, PEnd.pt_mem (.inr (.inr z))⟩).A ≠ 0)
    (onto : ∀ n₂ n₁, ∃ m : (E₁ × E₂) × K, e₂ (0, (m.1.2, m.2)) = n₂ ∧ e₁ (0, (m.1.1, m.2)) = n₁)
    (hvar : ∀ (x : Y₂ × Y₁), DomainVar.partE hs (boolE (fun i => 𝒲.partV T.i.X.floorPart i) ((c₂.incl x.1).1.1, (c₁.incl x.2).1.1)) = (S.dtrG C (S.Dgc (faceDir Fch hV hyT hyN d hp s₂ s₁ s κ x))).2)
    (hcst : ∀ (x : Y₂ × Y₁) (t : T.i.X.Sp 0), t = S.dtrG C (S.Dgc (faceDir Fch hV hyT hyN d hp s₂ s₁ s κ x)) →
      (∀ z, ζK ((c₂.incl x.1).2.2 - (c₁.incl x.2).2.2) z = (deriv Neck.expProfile ((T.pt y).1.1.1 (ifaceIdx T.i.X.hB z)) * t.1.1 (ifaceIdx T.i.X.hB z) + ((ifPar T.i.X.hB z t.1.2.2).2.1 - (ifPar T.i.X.hB z t.1.2.2).1), perOf T.i.X.B z.1.1 * (ifPar T.i.X.hB z t.1.2.2).2.2.2)) ∧
      (∀ z, (c₂.incl x.1).1.2 z = freeCst hpF 0 (T.pt y).1 t true z + ((s₁.toE x.2).1, 0)) ∧ ∀ z, (c₁.incl x.2).1.2 z = freeCst hpF 0 (T.pt y).1 t false z + ((s₁.toE x.2).1, 0))
    (p : (endSystem δ S.T.i.X.hB).Γ → Prop) [DecidablePred p] (hp0 : ∀ x, ¬p x) {lev : X₁ →L[ℝ] ℝ}
    (hl : (∀ y : L₂ × L₁, lev (sliceGlue (S.yFloor C hc 0 𝒱 hW c) s d.totA aL y).1 = 0) ∧ lev ((S.yFloor C hc 0 𝒱 hW c).shift 1) = 0 ∧ 0 < lev (κ • ((S.yFloor C hc 0 𝒱 hW c).incl (aL (d.totA (s.symm (1, 0))).1))) ∧ 0 < lev ((S.yFloor C hc 0 𝒱 hW c).incl (aL (d.totA (s.symm (1, 0))).1))) (g₀ : LinearMap.ker (d.p : (KSrc T.i.X 𝒜 h) 0 →ₗ[ℝ] (KSrc T.i.X 𝒜 h) 0)) :
    ∃ (γ : ((𝒲.partV T.i.X.floorPart true × 𝒲.partV T.i.X.floorPart false) × (IfacePair T.i.X.B → ℝ × ℝ)) ≃L[ℝ] NeckVars T.i.X.𝓕 (T.pt y).1) (_ : ∀ v w x, γ (((ChartData.partVar pt hs true).rot v, (ChartData.partVar pt hs false).rot w), rotK _ x) = C.glVar.rot (γ ((v, w), x)))
      (Ra : NeckVars T.i.X.𝓕 (T.pt y).1 →L[ℝ] NeckVars T.i.X.𝓕 (T.pt y).1) (_ : ∀ t : unitInterval, ∀ v, v + (t : ℝ) • Ra v = 0 → v = 0) (hi' : ∀ v, v + Ra v = 0 → v = 0) (τ : NeckVars T.i.X.𝓕 (T.pt y).1 →L[ℝ] ({x // ¬p x} → ℝ × ℝ)),
      Orientation.IsFloorGluing s₂ s₁ (S.yFloor C hc 0 𝒱 hW c) s (S.yCut C hc 0 c' p) d.totA Θ aL (S.deltaFloors C hpF D₀ hA hp0 (.refl ℝ _) (.refl ℝ _) (.refl ℝ _) (.refl ℝ _) ζK γ Ra hi' τ) lev (κ • ((S.yFloor C hc 0 𝒱 hW c).incl (aL (d.totA (s.symm (1, 0))).1)), g₀) :=
  (hy₀.isFloorGluing hpF hs hr pt hcl hB D₀ hA hp0 H.isVar (.refl ℝ _) (.refl ℝ _) (.refl ℝ _) (.refl ℝ _) (c'' := S.yCut C hc 0 c' p) (fun _ => rfl) H.elt H.con ζK
    (faceDir Fch hV hyT hyN d hp s₂ s₁ s κ) (v₀ := (κ • ((S.yFloor C hc 0 𝒱 hW c).incl (aL (d.totA (s.symm (1, 0))).1)), g₀)) (H.rel_faceDir Fch hV hyT hyN d hp) (fun x => boolE (fun i => 𝒲.partV T.i.X.floorPart i) ((c₂.incl x.1).1.1, (c₁.incl x.2).1.1)) hvar (fun _ => rfl) (fun _ => rfl) (fun x => (hcst x _ rfl).1)
    (fun x z => ((hcst x _ rfl).2.1 z).trans (congrArg (fun r : ℝ => freeCst hpF 0 (T.pt y).1 _ true z + (r, 0)) (lev_glueFam (hW := hW) d x).symm)) (fun x z => ((hcst x _ rfl).2.2 z).trans (congrArg (fun r : ℝ => freeCst hpF 0 (T.pt y).1 _ false z + (r, 0)) (lev_glueFam (hW := hW) d x).symm)) onto hl.1 hl.2.1 hl.2.2.1 hl.2.2.2).imp
    fun _ h1 => ⟨h1.1, h1.2.imp fun _ h2 => h2.2⟩

include hI in
/-- **The input for variations, constraints and levels**, for coordinates `s` of the parameters whose first coordinate is `-ṙ` (`hs₀`), if the constants and the variations of the elements of the two floors correspond to the direction `Dir x` (`hcst`, `hvar`). -/
theorem NearFaceCon.varInput_of_dir (hB : ∀ m, T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (ht : T.i.X.B.top = 1) (hr : ∀ l, 0 < (T.pt y).1.1.1 l)
    (hcl : ∀ v, General.H1.mk T.i.X.Srf.j {x : T.i.X.Srf.S | x.2 ∈ (markedPieces T.i.X.B T.i.X.P x.1).Z} (𝒲.A v) = General.H1.mk T.i.X.Srf.j {x : T.i.X.Srf.S | x.2 ∈ (markedPieces T.i.X.B T.i.X.P x.1).Z} (T.i.X.𝓕.domainVar.A v))
    (hA : ∀ z : FreePunct T.i.X.B, (D₀ ⟨z.1, PEnd.pt_mem (.inr (.inr z))⟩).A ≠ 0)
    (onto : ∀ n₂ n₁, ∃ m : (E₁ × E₂) × K, e₂ (0, (m.1.2, m.2)) = n₂ ∧ e₁ (0, (m.1.1, m.2)) = n₁)
    (hs₀ : ∀ (e : (KSrc T.i.X 𝒜 h) 0) (l : Fin T.i.X.B.top), e.1.1 l = -(s e).1)
    (hvar : ∀ (κ : ℝ) (x : Y₂ × Y₁), DomainVar.partE hs (boolE (fun i => 𝒲.partV T.i.X.floorPart i) ((c₂.incl x.1).1.1, (c₁.incl x.2).1.1)) = (S.dtrG C (S.Dgc (faceDir Fch hV hyT hyN d hp s₂ s₁ s κ x))).2)
    (hcst : ∀ (κ : ℝ), (∀ l, κ * deriv Neck.expProfile ((T.pt y).1.1.1 l) = -1) → ∀ (x : Y₂ × Y₁) (t : T.i.X.Sp 0), t = S.dtrG C (S.Dgc (faceDir Fch hV hyT hyN d hp s₂ s₁ s κ x)) →
      (∀ z, ζK ((c₂.incl x.1).2.2 - (c₁.incl x.2).2.2) z = (deriv Neck.expProfile ((T.pt y).1.1.1 (ifaceIdx T.i.X.hB z)) * t.1.1 (ifaceIdx T.i.X.hB z) + ((ifPar T.i.X.hB z t.1.2.2).2.1 - (ifPar T.i.X.hB z t.1.2.2).1), perOf T.i.X.B z.1.1 * (ifPar T.i.X.hB z t.1.2.2).2.2.2)) ∧
      (∀ z, (c₂.incl x.1).1.2 z = freeCst hpF 0 (T.pt y).1 t true z + ((s₁.toE x.2).1, 0)) ∧ ∀ z, (c₁.incl x.2).1.2 z = freeCst hpF 0 (T.pt y).1 t false z + ((s₁.toE x.2).1, 0))
    (hy₀ : S.NearFaceCon C hc 0) (p : (endSystem δ S.T.i.X.hB).Γ → Prop) [DecidablePred p] (hp0 : ∀ x, ¬p x) :
    S.VarInput (C := C) (hc := hc) (j := 0) (hW := hW) (p := p) 𝒱 c c' (faceTan Fch hV hyT hyN d hp) hpF hs s₂ s₁ pt D₀ hA hp0 (.refl ℝ _) (.refl ℝ _) (.refl ℝ _) (.refl ℝ _) ζK s d.totA :=
  fun _ _ _ _ H => (ChartData.exists_kappa ht fun l => (hr l).ne').elim fun κ hκ =>
    (hy₀.exists_lev Fch hV hyT hyN d hp hI H (fun l => (hr l).ne') ⟨0, by omega⟩ (fun e => hs₀ e _) hκ.1 s₂ s₁).elim fun lev hl =>
      ⟨lev, κ, hκ.1, fun g₀ => hy₀.exists_isFloorGluing_dir Fch hV hyT hyN d hp hI pt hs hpF ζK H hB hr hcl hA onto (hvar κ) (hcst κ hκ.2) p hp0 hl g₀⟩

end Abstract

/-! ## 2. The coordinates of the chart at the building -/

-- the two floors at the building
variable {D₀ : PunctChoice (endSystem δ T.i.X.hB) J T.i.X.B.a T.i.X.B.u} (ho : HasOrbitEnds (endSystem δ T.i.X.hB) J T.i.X.B.a T.i.X.B.u) (pt : ∀ i, (T.i.X.floorPart.surf i).S)
  {𝒲 : DomainVar T.i.X.Srf.j {x : T.i.X.Srf.S | x.2 ∈ (markedPieces T.i.X.B T.i.X.P x.1).Z} T.i.X.𝓕.DefPar} (hs : 𝒲.IsDivided T.i.X.floorPart)
  {X₀ : Type} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀] (c₀ : ConstraintCut ((T.i.X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 T.i.X.𝓕.DefPar) X₀)
  {Y₂ Y₁ : Type} [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] (b₂ : ConstraintCut (partConV 𝒜 h D₀ 𝒲 true) Y₂) (b₁ : ConstraintCut (partConV 𝒜 h D₀ 𝒲 false) Y₁)
  [IsEmpty (FloorNode T.i.X.B)] (hD : CutVanishes D₀ T.i.X.condPts) (ht : T.i.X.B.top = 1)
  {Nx : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] (KSrc T.i.X 𝒜 h) 0} (hNx : ∀ q, Nx (Nx q) = 0) (hNp : ∀ q, (Nx q).1.1 = 0 ∧ (Nx q).2 = 0 ∧ SecSp.par (secO (Nx q)) = 0)
  {pF : ∀ i, (T.i.X.floorPart.sys i).Γ → Prop} [∀ i, DecidablePred (pF i)] (hpF : ∀ i (y : (T.i.X.floorPart.sys i).Γ), pF i y ↔ T.i.X.floorPart.val i y.1 ∉ T.i.X.B.neg ∪ T.i.X.B.pos)
-- the same floors in the variables: variation, constants at the free ends, section, constants at the interface
variable {E₂ E₁ K F₂ F₁ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {B₂ : (𝒲.partV T.i.X.floorPart true × ({y // ¬pF true y} → ℝ × ℝ)) →L[ℝ] F₂} {B₁ : (𝒲.partV T.i.X.floorPart false × ({y // ¬pF false y} → ℝ × ℝ)) →L[ℝ] F₁}
  {e₂ : ((𝒲.partV T.i.X.floorPart true × ({y // ¬pF true y} → ℝ × ℝ)) × (E₂ × K)) →L[ℝ] (∀ z : {z : T.i.X.K.pts // T.i.X.isUpper (T.i.X.floorLev.fl z.1) = true}, RN (T.i.X.K.type z.1).d × (Fin (levN T.i.X z.1) → ℝ))} {e₁ : ((𝒲.partV T.i.X.floorPart false × ({y // ¬pF false y} → ℝ × ℝ)) × (E₁ × K)) →L[ℝ] (∀ z : {z : T.i.X.K.pts // T.i.X.isUpper (T.i.X.floorLev.fl z.1) = false}, RN (T.i.X.K.type z.1).d × (Fin (levN T.i.X z.1) → ℝ))} {c₂ : ConstraintCut e₂ Y₂} {c₁ : ConstraintCut e₁ Y₁}
  {s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ (CutPair.Ker b₂ ((T.i.X.floorLev.restr (𝒰 := T.i.X.floorPart) (ϖ := T.i.X.isUpper) T.i.X.mem_floorPart true).lev 0 (isMatched_mapBundle 𝒜 (T.i.X.floorPart.restr_map h true)) ((T.i.X.floorPart.choice D₀ true).fields 𝒜 (T.i.X.floorPart.restr_map h true)) (le_refl 2)))}
  {s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ (CutPair.Ker b₁ ((T.i.X.floorLev.restr (𝒰 := T.i.X.floorPart) (ϖ := T.i.X.isUpper) T.i.X.mem_floorPart false).lev 0 (isMatched_mapBundle 𝒜 (T.i.X.floorPart.restr_map h false)) ((T.i.X.floorPart.choice D₀ false).fields 𝒜 (T.i.X.floorPart.restr_map h false)) (le_refl 2)))}
  (hs₂ : ∀ x, s₂.toE x = (oneSplit ho pt hs ht true b₂).toE x) (hs₁ : ∀ x, s₁.toE x = (oneSplit ho pt hs ht false b₁).toE x)
  (θ : ∀ i, K ≃L[ℝ] ({y // pF i y} → ℝ × ℝ))
  (hv₂ : ∀ x, (c₂.incl x).1.1 = (b₂.incl x).1) (hv₁ : ∀ x, (c₁.incl x).1.1 = (b₁.incl x).1)
  (hc₂ : ∀ x, (b₂.incl x).2.1 = (endSplit (pF true)).symm ((c₂.incl x).1.2, θ true (c₂.incl x).2.2)) (hc₁ : ∀ x, (b₁.incl x).2.1 = (endSplit (pF false)).symm ((c₁.incl x).1.2, θ false (c₁.incl x).2.2))
  (ζK : K ≃L[ℝ] (IfacePair T.i.X.B → ℝ × ℝ))
  (hζ₂ : ∀ k z (y : {y // pF true y}), T.i.X.floorPart.val true y.1.1 = z.1.2 → ζK k z = ((θ true k y).1, (θ true k y).2 * (T.i.X.floorPart.choice D₀ true y.1).A))
  (hζ₁ : ∀ k z (y : {y // pF false y}), T.i.X.floorPart.val false y.1.1 = z.1.1 → ζK k z = ((θ false k y).1, (θ false k y).2 * (T.i.X.floorPart.choice D₀ false y.1).A))
  {κ : ℝ}


variable {hc : S.T.i.X.floorLev.cyl = ∅} [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (T.i.X.glPieces (T.pt y).1)).S]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0).pt) V}
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  {c : ConstraintCut ((S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 V) X₁} {c' : ConstraintCut (conFree (V' := NeckVars T.i.X.𝓕 (T.pt y).1) S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0) (S.glFree C T.i.X.cylF T.i.X.cylF_subset)) X₂}
  {hW : (endSystem δ S.T.i.X.hB).pts ⊆ S.T.i.X.B.special ∪ range (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0).pt}

include hI hNp hs₂ hs₁ hv₂ hv₁ hc₂ hc₁ hζ₂ hζ₁ in
/-- **The input for variations, constraints and levels, from the data of the chart at the building.** `T` is a chart at a building with two floors, of all classes and without nodes, `y` a smooth object near it with one floor, `r > 0`, and `NearFaceCon` holds at `y` (`eventually_nearFaceCon`).
The floors are given in the variables (variation, constants at the free ends, section, constants `k ∈ K` at the interface), with `θ`, `ζK` the two forms of `k`; `s = floorS` are the coordinates `(-ṙ, (ξ₂, ξ₁))` of the parameters. -/
theorem NearFaceCon.varInput (hB : ∀ m, T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hr : ∀ l, 0 < (T.pt y).1.1.1 l)
    (hcl : ∀ v, General.H1.mk T.i.X.Srf.j {x : T.i.X.Srf.S | x.2 ∈ (markedPieces T.i.X.B T.i.X.P x.1).Z} (𝒲.A v) = General.H1.mk T.i.X.Srf.j {x : T.i.X.Srf.S | x.2 ∈ (markedPieces T.i.X.B T.i.X.P x.1).Z} (T.i.X.𝓕.domainVar.A v))
    (hA : ∀ z : FreePunct T.i.X.B, (D₀ ⟨z.1, PEnd.pt_mem (.inr (.inr z))⟩).A ≠ 0)
    (onto : ∀ n₂ n₁, ∃ m : (E₁ × E₂) × K, e₂ (0, (m.1.2, m.2)) = n₂ ∧ e₁ (0, (m.1.1, m.2)) = n₁)
    (hy₀ : S.NearFaceCon C hc 0) (p : (endSystem δ S.T.i.X.hB).Γ → Prop) [DecidablePred p] (hp0 : ∀ x, ¬p x) :
    S.VarInput (C := C) (hc := hc) (j := 0) (hW := hW) (p := p) 𝒱 c c' (faceTan Fch hV hyT hyN d hp) hpF hs s₂ s₁ pt D₀ hA hp0 (.refl ℝ _) (.refl ℝ _) (.refl ℝ _) (.refl ℝ _) ζK (floorS ho pt hs c₀ b₂ b₁ hD ht hNx) d.totA :=
  hy₀.varInput_of_dir Fch hV hyT hyN d hp hI pt hs hpF ζK hB ht hr hcl hA onto (fun e l => floorS_r ho pt hs c₀ b₂ b₁ hD ht hNx hNp e l) (fun _ x => floors_var_dir Fch hV hyT hyN d hp hI ho pt hs c₀ b₂ b₁ hD ht hNx hNp hs₂ hs₁ hv₂ hv₁ x)
    (fun _ hκ x _ hx => floors_const_dir Fch hV hyT hyN d hp hI ho pt hs c₀ b₂ b₁ hD ht hNx hNp hpF hs₂ hs₁ θ hc₂ hc₁ ζK hζ₂ hζ₁ hB (fun l => (hr l).ne') hκ x hx) p hp0

end CentreSetup

end All

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["yFloor_fst", "lev_glueFam", "rel_faceDir", "exists_lev", "exists_isFloorGluing_dir", "varInput_of_dir", "varInput"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
